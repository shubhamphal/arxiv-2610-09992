module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace Arxiv261009992

open Finset Function

/-- Hamming distance between two Boolean vectors in `Fin n → Bool`. -/
def hammingDistBool {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

/-- The `n`-dimensional Hamming hypercube graph `Q_n` on `Fin n → Bool`, where two vertices
are adjacent if and only if they differ in exactly one coordinate. -/
def hypercubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj u v := (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card = 1
  symm := ⟨fun _ _ h =>
    (congrArg Finset.card (Finset.filter_congr (fun _ _ => ne_comm))).trans h⟩
  loopless :=
    ⟨fun _ h =>
      Nat.zero_ne_one
        ((Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr (fun _ _ hne => hne rfl))).symm.trans h)⟩

/-- Two vertices `x` and `y` in `G` lie at graph distance at most `d`. -/
def HasGraphDistLe {V : Type*} (G : SimpleGraph V) (d : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ d

/-- A subset `S` of vertices of `G` has diameter at most `D` in the graph metric of `G`. -/
def HasDiamLe {V : Type*} (G : SimpleGraph V) (D : ℕ) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, HasGraphDistLe G D x y

/-- A subset `S` of vertices of `G` is `R`-dense in `G` if every vertex of `G` has graph
distance at most `R` from some vertex in `S`. -/
def IsRDense {V : Type*} (G : SimpleGraph V) (R : ℕ) (S : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ S, HasGraphDistLe G R v u

/-- A list `C` of vertices represents a simple cycle in `G` when `C` has length at least `3`,
no duplicate vertices, and every vertex is adjacent in `G` to its cyclic successor. -/
def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
    ∀ i : Fin C.length,
      G.Adj (C.get i)
        (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)

/-- A list `C` of vertices represents an induced (chordless) cycle in `G`. -/
def IsInducedCycle {V : Type*} (G : SimpleGraph V) (C : List V) : Prop :=
  IsSimpleCycle G C ∧
    ∀ i j : Fin C.length,
      G.Adj (C.get i) (C.get j) →
        (i.1 + 1) % C.length = j.1 ∨ (j.1 + 1) % C.length = i.1

/-- A nonempty list `P` of vertices represents an induced (chordless) path in `G`. -/
def IsInducedPath {V : Type*} (G : SimpleGraph V) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧
    (∀ (i : ℕ) (hi : i + 1 < P.length),
      G.Adj (P.get ⟨i, Nat.lt_of_succ_lt hi⟩) (P.get ⟨i + 1, hi⟩)) ∧
    ∀ i j : Fin P.length, G.Adj (P.get i) (P.get j) → i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

/-- Cyclic distance between indices `i` and `j` along a cycle of length `L`. -/
def cyclicDist (L i j : ℕ) : ℕ :=
  min (max i j - min i j) (L - (max i j - min i j))

/-- The vertex set of the forward cyclic arc of `C` from index `i` to index `j`. -/
def cyclicArcVerts {V : Type*} (C : List V) (i j : Fin C.length) : Set V :=
  {w : V | ∃ k : Fin C.length,
    ((i.1 ≤ j.1 ∧ i.1 ≤ k.1 ∧ k.1 ≤ j.1) ∨ (j.1 < i.1 ∧ (i.1 ≤ k.1 ∨ k.1 ≤ j.1))) ∧
      w = C.get k}

/-- A cycle `C` in `G` is `(d, D)`-injective if for every pair of indices `i, j` whose vertices
lie at distance at most `d` in `G`, at least one of the two cyclic arcs of `C` between `i` and
`j` has diameter at most `D` in `G`. -/
def IsDDInjectiveCycle {V : Type*} (G : SimpleGraph V) (d D : ℕ) (C : List V) : Prop :=
  ∀ i j : Fin C.length,
    HasGraphDistLe G d (C.get i) (C.get j) →
      HasDiamLe G D (cyclicArcVerts C i j) ∨ HasDiamLe G D (cyclicArcVerts C j i)

/-- A simple cycle `C` in `G` is `d`-locally isometric if every pair of vertices of `C` at
distance at most `d` in `G` has intrinsic cycle distance equal to its distance in `G`. -/
def IsLocallyIsometricCycle {V : Type*} (G : SimpleGraph V) (d : ℕ) (C : List V) : Prop :=
  IsSimpleCycle G C ∧
    ∀ i j : Fin C.length,
      HasGraphDistLe G d (C.get i) (C.get j) →
        ∀ r : ℕ, HasGraphDistLe G r (C.get i) (C.get j) → cyclicDist C.length i.1 j.1 ≤ r

/-- An indexed family of graphs is weakly hamiltonian if there is a universal constant `R ∈ ℕ`
such that every member admits an `R`-dense simple cycle. -/
def IsWeaklyHamiltonian {I : Type*} {V : I → Type*} (G : ∀ i : I, SimpleGraph (V i)) : Prop :=
  ∃ R : ℕ, ∀ i : I,
    ∃ C : List (V i), IsSimpleCycle (G i) C ∧ IsRDense (G i) R {v : V i | v ∈ C}

/-- An indexed family of graphs is asymptotically hamiltonian if for every `d ∈ ℕ` there exist
`D, R ∈ ℕ` such that every member admits an `R`-dense and `(d, D)`-injective simple cycle. -/
def IsAsymptoticallyHamiltonian {I : Type*} {V : I → Type*}
    (G : ∀ i : I, SimpleGraph (V i)) : Prop :=
  ∀ d : ℕ, ∃ D R : ℕ, ∀ i : I,
    ∃ C : List (V i),
      IsSimpleCycle (G i) C ∧
        IsRDense (G i) R {v : V i | v ∈ C} ∧
          IsDDInjectiveCycle (G i) d D C

/-- A subtree `(T, H)` of `G` is `(d, D)`-injective if `H` is a tree subgraph of `G.induce T`
such that for all `x, y ∈ T` with `d_G(x, y) ≤ d`, the unique `x`--`y` path in `H` has
diameter at most `D` in `G`. -/
def IsDDInjectiveTree {V : Type*} (G : SimpleGraph V) (d D : ℕ)
    (T : Set V) (H : SimpleGraph T) : Prop :=
  H ≤ G.induce T ∧ H.IsTree ∧
    ∀ x y : T, HasGraphDistLe G d x.1 y.1 →
      ∀ p : H.Walk x y, p.IsPath → HasDiamLe G D {w : V | ∃ z ∈ p.support, w = z.1}

/-- An indexed family of graphs has an asymptotic spanning tree family if for every `d ∈ ℕ`
there exist `D, R ∈ ℕ` such that every member admits an `R`-dense and `(d, D)`-injective
subtree. -/
def HasAsymptoticSpanningTree {I : Type*} {V : I → Type*}
    (G : ∀ i : I, SimpleGraph (V i)) : Prop :=
  ∀ d : ℕ, ∃ D R : ℕ, ∀ i : I,
    ∃ (T : Set (V i)) (H : SimpleGraph T),
      IsRDense (G i) R T ∧ IsDDInjectiveTree (G i) d D T H

/-- Chvatal toughness predicate: a graph `G` is `t`-tough if removing any vertex subset `S`
whose complement has at least two connected components obeys `t · c(G - S) ≤ |S|`. -/
def IsTough {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V,
    2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent →
      t * (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) ≤ (Nat.card S : ℝ)

/-- A vertex subset `S` of `G` is `(m, d)`-bounded if `S` is the union of at most `m` subsets
each of diameter at most `d` in `G`. -/
def IsNDBounded {V : Type*} (G : SimpleGraph V) (m d : ℕ) (S : Set V) : Prop :=
  ∃ B : Fin m → Set V, S = Set.iUnion B ∧ ∀ i : Fin m, HasDiamLe G d (B i)

/-- A graph `G` is `(k, d, D)`-inseparable if for every `(k - 1, d)`-bounded separator `S`,
at most one connected component of `G - S` escapes the `D`-ball around `S`. -/
def IsKDDInseparable {V : Type*} (G : SimpleGraph V) (k d D : ℕ) : Prop :=
  k = 0 ∨
    ∀ S : Set V, IsNDBounded G (k - 1) d S →
      ∀ K₁ K₂ : (G.induce Sᶜ).ConnectedComponent,
        (∃ u ∈ K₁.supp, ∀ s ∈ S, ¬ HasGraphDistLe G D u.1 s) →
        (∃ v ∈ K₂.supp, ∀ s ∈ S, ¬ HasGraphDistLe G D v.1 s) →
          K₁ = K₂

/-- An indexed family of graphs is asymptotically `k`-connected if for every `d ∈ ℕ` there
exists `D ∈ ℕ` such that every member is `(k, d, D)`-inseparable. -/
def IsAsymptoticallyKConnected {I : Type*} {V : I → Type*}
    (G : ∀ i : I, SimpleGraph (V i)) (k : ℕ) : Prop :=
  ∀ d : ℕ, ∃ D : ℕ, ∀ i : I, IsKDDInseparable (G i) k d D

/-- An indexed family of graphs is asymptotically `t`-tough if for every `d ∈ ℕ` there exists
`D ∈ ℕ` such that for every member, every `k ∈ ℕ`, and every `(k, d)`-bounded subset `S`, at
most `k / t` connected components of `G - S` fail to lie inside the `D`-ball around `S`. -/
def IsAsymptoticallyTough {I : Type*} {V : I → Type*}
    (G : ∀ i : I, SimpleGraph (V i)) (t : ℝ) : Prop :=
  ∀ d : ℕ, ∃ D : ℕ, ∀ i : I, ∀ k : ℕ, ∀ S : Set (V i),
    IsNDBounded (G i) k d S →
      (Nat.card {K : ((G i).induce Sᶜ).ConnectedComponent //
        ∃ u ∈ K.supp, ∀ s ∈ S, ¬ HasGraphDistLe (G i) D u.1 s} : ℝ) ≤ (k : ℝ) / t

/-- The set of undirected edges traversed by a cyclic vertex list `C`. -/
def cycleEdgeSet {V : Type*} (C : List V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ i : Fin C.length,
    e = s(C.get i,
      C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩)}

/-- Iterated symmetric difference (`𝔽₂`-sum) of a finite list of sets. -/
def symmDiffList {α : Type*} : List (Set α) → Set α
  | [] => ∅
  | S :: rest => symmDiff S (symmDiffList rest)

/-- An edge subset `F ⊆ E(G)` belongs to the `𝔽₂`-cycle space (even subgraphs) of a finite
graph `G` when every vertex of `G` is incident to an even number of edges in `F`. -/
def IsCycleSpaceElem {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ∀ v : V, Even (Nat.card {w : V // s(v, w) ∈ F})

/-- A finite graph `G` is `k`-generated if its `𝔽₂`-cycle space is generated by simple cycles
of length at most `k`. -/
def IsKGenerated {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ F : Set (Sym2 V), IsCycleSpaceElem G F →
    ∃ L : List (List V),
      (∀ C ∈ L, IsSimpleCycle G C ∧ C.length ≤ k) ∧
        F = symmDiffList (L.map cycleEdgeSet)

/-- Vertex type of the iterated split-portal graph `G_r(s)` for Problem 1.8. -/
inductive SplitPortalVert : ℕ → ℕ → Type
  | leaf (s : ℕ) : SplitPortalVert 0 s
  | core {r s : ℕ} (i : Fin s) : SplitPortalVert (r + 1) s
  | portal {r s : ℕ} (j : Fin (2 * s + 1)) : SplitPortalVert (r + 1) s
  | branch {r s : ℕ} (j : Fin (2 * s + 1)) (u : SplitPortalVert r (2 * s)) :
      SplitPortalVert (r + 1) s

/-- Boundary indicator for `SplitPortalVert r s`, selecting the unique vertex when `r = 0` and
the top clique `X ∪ A` when `r ≥ 1`. -/
def isSplitBoundary : ∀ {r s : ℕ}, SplitPortalVert r s → Bool
  | 0, _, .leaf _ => true
  | _ + 1, _, .core _ => true
  | _ + 1, _, .portal _ => true
  | _ + 1, _, .branch _ _ => false

/-- Adjacency relation of the iterated split-portal graph `G_r(s)`. -/
def splitPortalAdj : ∀ {r s : ℕ}, SplitPortalVert r s → SplitPortalVert r s → Prop
  | 0, _, .leaf _, .leaf _ => False
  | _ + 1, _, .core i, .core i' => i ≠ i'
  | _ + 1, _, .portal j, .portal j' => j ≠ j'
  | _ + 1, _, .core _, .portal _ => True
  | _ + 1, _, .portal _, .core _ => True
  | _ + 1, _, .core _, .branch _ u => isSplitBoundary u = true
  | _ + 1, _, .branch _ u, .core _ => isSplitBoundary u = true
  | _ + 1, _, .portal j, .branch j' u => j = j' ∧ isSplitBoundary u = true
  | _ + 1, _, .branch j' u, .portal j => j = j' ∧ isSplitBoundary u = true
  | _ + 1, _, .branch j u, .branch j' u' => j = j' ∧ splitPortalAdj u u'

/-- The iterated split-portal graph `G_r(s)` for Problem 1.8. -/
def splitPortalGraph (r s : ℕ) : SimpleGraph (SplitPortalVert r s) where
  Adj := splitPortalAdj
  symm := ⟨
    Nat.rec
      (motive := fun r =>
        ∀ (s : ℕ) (u v : SplitPortalVert r s), splitPortalAdj u v → splitPortalAdj v u)
      (fun _ (.leaf _) (.leaf _) h => h)
      (fun _ ih s u v h => match u, v, h with
        | .core _, .core _, h => h.symm
        | .portal _, .portal _, h => h.symm
        | .core _, .portal _, h => h
        | .portal _, .core _, h => h
        | .core _, .branch _ _, h => h
        | .branch _ _, .core _, h => h
        | .portal _, .branch _ _, h => h
        | .branch _ _, .portal _, h => h
        | .branch _ u, .branch _ u', h => ⟨h.1.symm, ih (2 * s) u u' h.2⟩)
      r s⟩
  loopless := ⟨
    Nat.rec (motive := fun r => ∀ (s : ℕ) (u : SplitPortalVert r s), ¬ splitPortalAdj u u)
      (fun _ (.leaf _) h => h)
      (fun _ ih s u h => match u, h with
        | .core _, h => h rfl
        | .portal _, h => h rfl
        | .branch _ u, h => ih (2 * s) u h.2)
      r s⟩

/-- Vertex type of the triangulated open-book graph `Book(n, P)` with `n + 1` spine vertices
and `P` triangulated grid pages of height `n`. -/
inductive OpenBookVert (n P : ℕ) : Type
  | spine (x : Fin (n + 1)) : OpenBookVert n P
  | page (p : Fin P) (x : Fin (n + 1)) (y : Fin n) : OpenBookVert n P

/-- Single-step adjacency in the triangulated `(n + 1) × (n + 1)` grid with horizontal,
vertical, and main-diagonal `(x, y) -- (x + 1, y + 1)` edges. -/
def triGridAdj (x₁ y₁ x₂ y₂ : ℕ) : Prop :=
  (x₁ + 1 = x₂ ∧ y₁ = y₂) ∨ (x₂ + 1 = x₁ ∧ y₁ = y₂) ∨
    (x₁ = x₂ ∧ y₁ + 1 = y₂) ∨ (x₁ = x₂ ∧ y₂ + 1 = y₁) ∨
    (x₁ + 1 = x₂ ∧ y₁ + 1 = y₂) ∨ (x₂ + 1 = x₁ ∧ y₂ + 1 = y₁)

/-- Adjacency relation of the triangulated open-book graph `Book(n, P)`. -/
def openBookAdj {n P : ℕ} : OpenBookVert n P → OpenBookVert n P → Prop
  | .spine x₁, .spine x₂ => x₁.1 + 1 = x₂.1 ∨ x₂.1 + 1 = x₁.1
  | .spine x₁, .page _ x₂ y₂ => triGridAdj x₁.1 0 x₂.1 (y₂.1 + 1)
  | .page _ x₁ y₁, .spine x₂ => triGridAdj x₁.1 (y₁.1 + 1) x₂.1 0
  | .page p₁ x₁ y₁, .page p₂ x₂ y₂ =>
      p₁ = p₂ ∧ triGridAdj x₁.1 (y₁.1 + 1) x₂.1 (y₂.1 + 1)

/-- The triangulated open-book graph `Book(n, P)` for Problem 1.14. -/
def openBookGraph (n P : ℕ) : SimpleGraph (OpenBookVert n P) where
  Adj := openBookAdj
  symm :=
    ⟨fun u v h =>
      let ts : ∀ {a b c d : ℕ}, triGridAdj a b c d → triGridAdj c d a b
        | _, _, _, _, Or.inl g => Or.inr (Or.inl ⟨g.1, g.2.symm⟩)
        | _, _, _, _, Or.inr (Or.inl g) => Or.inl ⟨g.1, g.2.symm⟩
        | _, _, _, _, Or.inr (Or.inr (Or.inl g)) =>
            Or.inr (Or.inr (Or.inr (Or.inl ⟨g.1.symm, g.2⟩)))
        | _, _, _, _, Or.inr (Or.inr (Or.inr (Or.inl g))) =>
            Or.inr (Or.inr (Or.inl ⟨g.1.symm, g.2⟩))
        | _, _, _, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))) =>
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g))))
        | _, _, _, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g)))) =>
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g))))
      match u, v with
      | .spine _, .spine _ => h.symm
      | .spine _, .page _ _ _ => ts h
      | .page _ _ _, .spine _ => ts h
      | .page _ _ _, .page _ _ _ => ⟨h.1.symm, ts h.2⟩⟩
  loopless :=
    ⟨fun u h =>
      let ti : ∀ (a b : ℕ), ¬ triGridAdj a b a b
        | a, _, Or.inl g => Nat.succ_ne_self a g.1
        | a, _, Or.inr (Or.inl g) => Nat.succ_ne_self a g.1
        | _, b, Or.inr (Or.inr (Or.inl g)) => Nat.succ_ne_self b g.2
        | _, b, Or.inr (Or.inr (Or.inr (Or.inl g))) => Nat.succ_ne_self b g.2
        | a, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl g)))) => Nat.succ_ne_self a g.1
        | a, _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr g)))) => Nat.succ_ne_self a g.1
      match u with
      | .spine x => h.elim (Nat.succ_ne_self x.1) (Nat.succ_ne_self x.1)
      | .page _ x y => ti x.1 (y.1 + 1) h.2⟩

/-- The counterexample sequence `G_n = Book(n + 1, (n + 2)^2 + 2)` refuting the second
question of Problem 1.14 at the minimum cycle-generator threshold `k = 3`. -/
def openBookSeq (n : ℕ) : SimpleGraph (OpenBookVert (n + 1) ((n + 2) ^ 2 + 2)) :=
  openBookGraph (n + 1) ((n + 2) ^ 2 + 2)

/-- Every `d`-locally isometric cycle in a graph `G` is `(d, d)`-injective, achieving the sharp
identity injectivity control `D(d) = d`. -/
theorem isLocallyIsometricCycle_isDDInjective {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {C : List V} (hC : IsLocallyIsometricCycle G d C) : IsDDInjectiveCycle G d d C := by
  sorry

/-- A simple cycle is `1`-locally isometric if and only if it is an induced (chordless) cycle. -/
theorem isLocallyIsometricCycle_one_iff_isInducedCycle {V : Type*} (G : SimpleGraph V)
    (C : List V) : IsLocallyIsometricCycle G 1 C ↔ IsInducedCycle G C := by
  sorry

/-- Strong local-isometry resolution of Problem 1.5: for every scale `d ∈ ℕ`, there exists a
covering radius `R ∈ ℕ` such that every Hamming hypercube `Q_n` (`n > 1`) admits an `R`-dense
and `d`-locally isometric simple cycle. -/
theorem hypercube_locally_isometric_dense_cycle (d : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ, 1 < n → ∃ C : List (Fin n → Bool),
      IsLocallyIsometricCycle (hypercubeGraph n) d C ∧
        IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C} := by
  sorry

/-- Sharp `(d, d)`-injective asymptotic hamiltonicity of hypercubes: for every `d ∈ ℕ` there
exists `R ∈ ℕ` such that every `Q_n` (`n > 1`) admits an `R`-dense, `(d, d)`-injective simple
cycle. -/
theorem hypercube_asymptotically_hamiltonian_sharp (d : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ, 1 < n → ∃ C : List (Fin n → Bool), IsSimpleCycle (hypercubeGraph n) C ∧
        IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C} ∧
        IsDDInjectiveCycle (hypercubeGraph n) d d C := by
  sorry

/-- Affirmative resolution of Georgakopoulos's Problem 1.5: the family of Hamming hypercubes
`(Q_n)_{n > 1}` is asymptotically hamiltonian. -/
theorem hypercube_asymptotically_hamiltonian :
    IsAsymptoticallyHamiltonian (fun n : {k : ℕ // 1 < k} => hypercubeGraph n.1) := by
  sorry

/-- The family of Hamming hypercubes `(Q_n)_{n ≥ 1}` admits an asymptotic spanning tree family
(with the sharp identity injectivity bound `D(d) = d`), confirming the open property noted in
Section 1.7 of Georgakopoulos's paper. -/
theorem hypercube_has_asymptotic_spanning_tree :
    HasAsymptoticSpanningTree (fun n : {k : ℕ // 1 ≤ k} => hypercubeGraph n.1) := by
  sorry

/-- Non-asymptotic parameter lower bound for asymptotic hamiltonicity controls on hypercubes:
if `Q_n` (`n ≥ R + D + 1`) admits an `R`-dense and `(d, D)`-injective simple cycle, then
`d ≤ 2 * R + D` (and in particular `d ≤ 2 * (R + D)`). -/
theorem hypercube_control_lower_bound {n d D R : ℕ} (hn : R + D + 1 ≤ n)
    {C : List (Fin n → Bool)} (hC : IsSimpleCycle (hypercubeGraph n) C)
    (hR : IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C})
    (hD : IsDDInjectiveCycle (hypercubeGraph n) d D C) :
    d ≤ 2 * R + D := by
  sorry

/-- Sphere-packing lower bound for `d`-locally isometric cycles in hypercubes: if for arbitrarily
large dimensions `n`, `Q_n` admits an `R`-dense and `d`-locally isometric simple cycle, then
`d ≤ 2 * R` (equivalently `R ≥ ⌈d / 2⌉`), so `R(d)` must diverge at least linearly in `d`. -/
theorem hypercube_locally_isometric_radius_lower_bound (d R : ℕ)
    (hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ C : List (Fin n → Bool),
        IsLocallyIsometricCycle (hypercubeGraph n) d C ∧
          IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C}) :
    d ≤ 2 * R := by
  sorry

/-- `2`-dense `Q_n` cycle. -/
theorem hypercube_two_dense_induced_cycle (n : ℕ) (hn : 1 < n) :
  ∃ C : List (Fin n → Bool), IsInducedCycle (hypercubeGraph n) C ∧
  IsRDense (hypercubeGraph n) 2 {v : Fin n → Bool | v ∈ C} ∧
  (∀ m : ℕ, 3 ≤ m → 2 ^ (m - 1) < n → n ≤ 2 ^ m → C.length = 2 ^ (n - m + 1)) := by
  sorry

/-- Uniform dense cycles. -/
theorem hypercube_universal_dense_induced_cycle :
  ∃ R : ℕ, ∀ n : ℕ, 1 < n → ∃ C : List (Fin n → Bool), IsInducedCycle (hypercubeGraph n) C ∧
  IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C} := by
  sorry

/-- `1`-dense `Q_{2^m}` cycle. -/
theorem hypercube_pow_two_dominating_induced_cycle (m : ℕ) (hm : 1 ≤ m) :
  ∃ C : List (Fin (2 ^ m) → Bool), IsInducedCycle (hypercubeGraph (2 ^ m)) C ∧
  IsRDense (hypercubeGraph (2 ^ m)) 1 {v : Fin (2 ^ m) → Bool | v ∈ C} ∧
  C.length = 2 ^ (2 ^ m - m + 1) := by
  sorry

/-- `0`-dense `4`-cycle of `Q_2`. -/
theorem hypercube_two_zero_dense_induced_cycle :
  ∃ C : List (Fin 2 → Bool), IsInducedCycle (hypercubeGraph 2) C ∧
  IsRDense (hypercubeGraph 2) 0 {v : Fin 2 → Bool | v ∈ C} ∧ C.length = 4 := by
  sorry

/-- No `0`-dense cycle, `n ≥ 3`. -/
theorem hypercube_no_zero_dense_induced_cycle (n : ℕ) (hn : 3 ≤ n)
  (C : List (Fin n → Bool)) (hC : IsInducedCycle (hypercubeGraph n) C) :
  ¬ IsRDense (hypercubeGraph n) 0 {v : Fin n → Bool | v ∈ C} := by
  sorry

/-- `1`-dense cycle lower bound. -/
theorem hypercube_dominating_induced_cycle_card_lower (n : ℕ) (hn : 2 ≤ n)
  (C : List (Fin n → Bool)) (hC : IsInducedCycle (hypercubeGraph n) C)
  (hR : IsRDense (hypercubeGraph n) 1 {v : Fin n → Bool | v ∈ C}) :
  2 ^ n ≤ (n - 1) * C.length := by
  sorry

/-- `3`-dense `Q_n` path. -/
theorem hypercube_three_dense_induced_path (n : ℕ) (hn : 1 ≤ n) :
  ∃ P : List (Fin n → Bool), IsInducedPath (hypercubeGraph n) P ∧
  IsRDense (hypercubeGraph n) 3 {v : Fin n → Bool | v ∈ P} := by
  sorry

/-- `2`-dense `Q_{2^m}` path. -/
theorem hypercube_pow_two_two_dense_induced_path (m : ℕ) :
  ∃ P : List (Fin (2 ^ m) → Bool), IsInducedPath (hypercubeGraph (2 ^ m)) P ∧
  IsRDense (hypercubeGraph (2 ^ m)) 2 {v : Fin (2 ^ m) → Bool | v ∈ P} := by
  sorry

/-- The iterated split-portal graph `G_r(s)` is finite and connected for every `r ≥ 0` and
`s ≥ 1`. -/
theorem splitPortal_finite_connected (r s : ℕ) (hs : 1 ≤ s) :
    Finite (SplitPortalVert r s) ∧ (splitPortalGraph r s).Connected := by
  sorry

/-- The iterated split-portal graph `G_r(s)` (`r, s ≥ 1`) has exact Chvatal toughness
`3s / (2s + 1)`: it is `(3s / (2s + 1))`-tough and fails to be `t`-tough for every
`t > 3s / (2s + 1)`. -/
theorem splitPortal_exact_toughness (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsTough (splitPortalGraph r s) ((3 * (s : ℝ)) / (2 * (s : ℝ) + 1)) ∧
      ∀ t : ℝ, (3 * (s : ℝ)) / (2 * (s : ℝ) + 1) < t → ¬ IsTough (splitPortalGraph r s) t := by
  sorry

/-- The iterated split-portal graph `G_r(s)` (`r, s ≥ 1`) has exact minimum simple-cycle
covering radius `r`: it contains an `r`-dense simple cycle and no `(r - 1)`-dense simple
cycle. -/
theorem splitPortal_exact_cycle_radius (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (∃ C : List (SplitPortalVert r s), IsSimpleCycle (splitPortalGraph r s) C ∧
        IsRDense (splitPortalGraph r s) r {v : SplitPortalVert r s | v ∈ C}) ∧
      ¬ ∃ C : List (SplitPortalVert r s), IsSimpleCycle (splitPortalGraph r s) C ∧
          IsRDense (splitPortalGraph r s) (r - 1) {v : SplitPortalVert r s | v ∈ C} := by
  sorry

/-- For every `t < 3/2` and every `R ∈ ℕ`, there exists a finite connected `t`-tough graph
containing no `R`-dense simple cycle. -/
theorem tough_no_dense_cycle_below_three_halves (t : ℝ) (ht : t < 3 / 2) (R : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsTough G t ∧
        ¬ ∃ C : List V, IsSimpleCycle G C ∧ IsRDense G R {v : V | v ∈ C} := by
  sorry

/-- Every triangulated open-book graph `Book(n, P)` is finite and connected. -/
theorem openBook_finite_connected (n P : ℕ) :
    Finite (OpenBookVert n P) ∧ (openBookGraph n P).Connected := by
  sorry

/-- The cycle space of every triangulated open-book graph `Book(n, P)` is generated by
triangles, hence `k`-generated for every `k ≥ 3`. -/
theorem openBook_k_generated (n P k : ℕ) (hk : 3 ≤ k) : IsKGenerated (openBookGraph n P) k := by
  sorry

/-- The triangulated open-book sequence `openBookSeq` is asymptotically `k`-connected for
every `k ∈ ℕ`. -/
theorem openBook_asymptotically_k_connected (k : ℕ) : IsAsymptoticallyKConnected openBookSeq k := by
  sorry

/-- The triangulated open-book sequence `openBookSeq` is not asymptotically `t`-tough for any
`t > 0`. -/
theorem openBook_not_asymptotically_tough (t : ℝ) (ht : 0 < t) :
    ¬ IsAsymptoticallyTough openBookSeq t := by
  sorry

/-- Every graph `openBookSeq n = Book(n + 1, (n + 2)^2 + 2)` contains an `(n + 1)`-dense simple
cycle, and has no `n`-dense simple cycle. -/
theorem openBook_exact_cycle_radius (n : ℕ) : (∃ C : List (OpenBookVert (n + 1) ((n + 2) ^ 2 + 2)),
      IsSimpleCycle (openBookSeq n) C ∧ IsRDense (openBookSeq n) (n + 1) {v | v ∈ C}) ∧
    ¬ ∃ C : List (OpenBookVert (n + 1) ((n + 2) ^ 2 + 2)),
      IsSimpleCycle (openBookSeq n) C ∧ IsRDense (openBookSeq n) n {v | v ∈ C} := by
  sorry

/-- The triangulated open-book sequence `openBookSeq` is not weakly hamiltonian. -/
theorem openBook_not_weakly_hamiltonian : ¬ IsWeaklyHamiltonian openBookSeq := by
  sorry

/-- The triangulated open-book sequence `openBookSeq` is not asymptotically hamiltonian. -/
theorem openBook_not_asymptotically_hamiltonian : ¬ IsAsymptoticallyHamiltonian openBookSeq := by
  sorry

/-- The triangulated open-book sequence `openBookSeq` has an asymptotic spanning tree family
with linear control `R(d) = d` and `D(d) = 2d`. -/
theorem openBook_has_asymptotic_spanning_tree : HasAsymptoticSpanningTree openBookSeq := by
  sorry

/-- Negative resolution of the second question of Problem 1.14 at the sharp minimum cycle
generator length `k = 3`: there exists a sequence of finite connected `3`-generated graphs
that is asymptotically `k`-connected for every `k ∈ ℕ` and has an asymptotic spanning tree
family, yet fails to be asymptotically `t`-tough for every `t > 0` and is neither weakly
hamiltonian nor asymptotically hamiltonian. -/
theorem exists_three_generated_asymp_connected_not_asymp_hamiltonian :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (G : ∀ n, SimpleGraph (V n)), (∀ n, (G n).Connected) ∧
      (∀ n, IsKGenerated (G n) 3) ∧
      (∀ k : ℕ, IsAsymptoticallyKConnected G k) ∧
      HasAsymptoticSpanningTree G ∧
      (∀ t : ℝ, 0 < t → ¬ IsAsymptoticallyTough G t) ∧
      ¬ IsWeaklyHamiltonian G ∧
      ¬ IsAsymptoticallyHamiltonian G := by
  sorry

end Arxiv261009992

end
