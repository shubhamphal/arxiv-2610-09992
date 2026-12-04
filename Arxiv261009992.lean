module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Asymptotic Hamiltonicity of Hypercubes, Dominating Induced Cycles, and Coarse Toughness Thresholds

We resolve four open problems of Agelos Georgakopoulos on asymptotic connectivity,
hamiltonicity, toughness, and asymptotic spanning trees of finite graphs:

1. **Problem 1.5 (affirmative, with sharp injectivity control `D(d) = d`)**: For every `d ≥ 1`,
   there exists `R(d) ∈ ℕ` such that every Hamming hypercube `Q_n` (`n > 1`) admits an
   `R(d)`-dense, `d`-locally isometric simple cycle. Consequently, `(Q_n)_{n > 1}` is
   asymptotically hamiltonian, `(Q_n)_{n ≥ 1}` admits an asymptotic spanning tree family, and
   every control pair satisfies `2 * R + D ≥ d` (and `2 * R ≥ d` for `d`-locally isometric cycles).
2. **Problem 1.6 (affirmative, with universal `R = 2` and optimal `R = 1` on `Q_{2^m}`)**:
   Every hypercube `Q_n` (`n > 1`) contains a `2`-dense induced cycle, every `Q_n` (`n ≥ 1`)
   contains a `3`-dense induced path (`2`-dense on `Q_{2^m}`), and every power-of-two hypercube
   `Q_{2^m}` (`m ≥ 1`) contains a `1`-dense (dominating) induced cycle of length
   `2^{2^m - m + 1}`, together with `0`-density impossibility for `n ≥ 3` and the sharp degree
   bound `(n - 1) |C| ≥ 2^n` for dominating induced cycles.
3. **Problem 1.8 (toughness lower bound `3/2` for all `R ∈ ℕ`)**: The iterated split-portal
   graphs `G_r(s)` (`r, s ≥ 1`) are finite and connected with exact toughness `3s / (2s + 1)`
   and exact minimum cycle-covering radius `r`. Hence for every `t < 3/2` and every `R ∈ ℕ`,
   there exists a finite connected `t`-tough graph admitting no `R`-dense cycle.
4. **Problem 1.14, second question (negative, at the sharp minimum `k = 3`)**: The triangulated
   open-book sequence `G_n = Book(n + 1, (n + 2)^2 + 2)` is finite, connected, `3`-generated,
   and asymptotically `k`-connected for every `k ∈ ℕ`, yet has zero asymptotic toughness and
   is neither weakly hamiltonian nor asymptotically hamiltonian, while admitting an explicit
   asymptotic spanning tree family with linear control `R(d) = d` and `D(d) = 2d`.
-/

namespace Arxiv261009992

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

section P1
open Finset Function
private abbrev zGF := GaloisField 2
private abbrev zP := @Fintype.piFinset
private abbrev zM := @Fintype.mem_piFinset
private abbrev zE := @Subtype.ext
private abbrev zR := @Nat.mul_le_mul_right
private abbrev zL := @Nat.mul_le_mul_left
private abbrev zQ := @Nat.pow_le_pow_right
private lemma zC2 {R : Type*} [Ring R] [CharP R 2] (a : R) : a + a = 0 := CharTwo.add_self_eq_zero a
private lemma zCS {α : Sort*} {p : α → Prop} (h : ∃ x, p x) : p (Classical.choose h) :=
  Classical.choose_spec h
private abbrev f4 := @mem_filter
private lemma f5 {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} :
    a ∈ s.filter p → a ∈ s ∧ p a := mem_filter.mp
private lemma f6 {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} :
    a ∈ s ∧ p a → a ∈ s.filter p := mem_filter.mpr
private abbrev f8 := @mem_univ
private abbrev f9 := @Injective
private abbrev fA := @card_le_card_of_injOn
private abbrev fB := @card_image_of_injective
private abbrev fC := @mem_image_of_mem
private abbrev fD := @Nat.mod_eq_of_lt
private abbrev fE := @symmDiff_subset_union
private abbrev fF := @card_union_of_disjoint
private abbrev fG := @symmDiff_symmDiff_symmDiff_comm
private abbrev fH := MvPolynomial
private abbrev fJ := Polynomial
private abbrev fK := @Nat.mul_le_mul
private abbrev fL := @symmDiff_symmDiff_cancel_left
private abbrev fM := @Nat.exists_eq_add_of_le
private abbrev fO := @card_erase_of_mem
private abbrev fQ := @mem_union_left
private abbrev fR := @mem_union_right
private abbrev fS := @disjoint_left
private abbrev fT := @Fintype.card_fin
private abbrev fU := @card_sdiff_of_subset
private abbrev fV := @card_sdiff_add_card_inter
private abbrev fW := @exists_subset_card_eq
private lemma z0m {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {m : ℕ} (P : fH (Fin m) F), P ≠ 0 →
      (univ.filter (fun v : Fin m → F => MvPolynomial.eval v P = 0)).card ≤
        P.totalDegree * Fintype.card F ^ (m - 1)
  | 0, P, hP => by
    have hne : ∀ v : Fin 0 → F, MvPolynomial.eval v P ≠ 0 := by
      intro v hv; apply hP
      have hC : ∀ Q : fH (Fin 0) F, Q = MvPolynomial.C (MvPolynomial.eval v Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
        | mul_X p i => exact Fin.elim0 i
      rw [hC P, hv, map_zero]
    have h5 : (univ.filter (fun v : Fin 0 → F => MvPolynomial.eval v P = 0)) = ∅ :=
      filter_eq_empty_iff.mpr (fun v _ => hne v)
    rw [h5]; simp
  | m + 1, P, hP => by
    set Q : fJ (fH (Fin m) F) := MvPolynomial.finSuccEquiv F m P
    have hQ : Q ≠ 0 :=
      fun h => hP ((MvPolynomial.finSuccEquiv F m).injective (by simpa [Q] using h))
    set d : ℕ := Q.natDegree; set Lc : fH (Fin m) F := Q.leadingCoeff
    have hLc : Lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have u1 : d + Lc.totalDegree ≤ P.totalDegree := by
      have h9 : Lc.support.Nonempty := MvPolynomial.support_nonempty.mpr hLc
      obtain ⟨s, hs, hmax⟩ : ∃ s ∈ Lc.support, Lc.totalDegree = s.sum (fun _ e => e) := by
        rw [MvPolynomial.totalDegree]
        exact Finset.exists_mem_eq_sup Lc.support h9 (fun s => Finsupp.sum s (fun _ e => e))
      have h8 : Lc.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      have h3 : P.coeff (Finsupp.cons d s) ≠ 0 := by
        rwa [← MvPolynomial.finSuccEquiv_coeff_coeff]
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h3); rw [hmax]
      simpa [Finsupp.sum_cons] using hle
    have h4 : ∀ (x : F) (w : Fin m → F), MvPolynomial.eval (Fin.cons x w) P =
          Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) :=
      fun x w => by simpa [Q] using MvPolynomial.eval_eq_eval_mv_eval' w x P
    have u2 : (univ.filter (fun v : Fin (m + 1) → F => MvPolynomial.eval v P = 0)).card =
        ∑ w : Fin m → F, (univ.filter (fun x : F =>
            Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card := by
      rw [← card_sigma]
      refine card_bij (fun v _ => ⟨Fin.tail v, v 0⟩) ?_ ?_ ?_
      · intro v hv; simp only [f4, f8, true_and, mem_sigma] at hv ⊢; rwa [← h4, Fin.cons_self_tail]
      · intro v₁ _ v₂ _ h; simp only [Sigma.mk.injEq] at h
        exact funext (Fin.cases (eq_of_heq h.2) (fun j => congrFun h.1 j))
      · intro ⟨w, x⟩ h; simp only [mem_sigma, f8, f4, true_and] at h
        refine ⟨Fin.cons x w, ?_, by simp⟩
        simp [h4, h]
    rw [u2]; let Z : Finset (Fin m → F) := univ.filter (fun w => MvPolynomial.eval w Lc = 0)
    have h6 : (∑ w : Fin m → F, (univ.filter (fun x : F =>
          Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card) =
        (∑ w ∈ Z, (univ.filter (fun x : F =>
          Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card) +
        (∑ w ∈ Zᶜ, (univ.filter (fun x : F =>
          Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card) := by
      rw [← sum_add_sum_compl Z]
    rw [h6]
    have h1 : (∑ w ∈ Z, (univ.filter (fun x : F =>
        Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card) ≤
        Lc.totalDegree * Fintype.card F ^ m := by
      have u0 : (∑ w ∈ Z, (univ.filter (fun x : F =>
          Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card) ≤
          Z.card * Fintype.card F := by
        calc _ ≤ ∑ _w ∈ Z, Fintype.card F := sum_le_sum (fun _ _ => card_filter_le _ _)
          _ = Z.card * Fintype.card F := by simp
      cases m with
      | zero =>
        have hZ0 : Z.card = 0 := by
          have := z0m Lc hLc
          have htd : Lc.totalDegree = 0 := by
            rw [MvPolynomial.totalDegree]
            exact Nat.eq_zero_of_le_zero (Finset.sup_le (fun s _ =>
              le_of_eq (by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl)))
          rw [htd, zero_mul] at this; exact Nat.eq_zero_of_le_zero this
        rw [hZ0, zero_mul] at u0; omega
      | succ m' =>
        have u3 : Z.card ≤ Lc.totalDegree * Fintype.card F ^ m' := z0m Lc hLc
        calc _ ≤ Z.card * Fintype.card F := u0
          _ ≤ (Lc.totalDegree * Fintype.card F ^ m') * Fintype.card F := zR _ u3
          _ = Lc.totalDegree * Fintype.card F ^ (m' + 1) := by rw [mul_assoc, ← pow_succ]
    have h2 : (∑ w ∈ Zᶜ, (univ.filter (fun x : F =>
        Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card) ≤
        d * Fintype.card F ^ m := by
      have hpt : ∀ w ∈ Zᶜ, (univ.filter (fun x : F =>
          Polynomial.eval x (Polynomial.map (MvPolynomial.eval w) Q) = 0)).card ≤ d := by
        intro w hw; simp only [Z, mem_compl, f4, f8, true_and] at hw
        set qw : fJ F := Polynomial.map (MvPolynomial.eval w) Q
        have h7 : qw ≠ 0 := by
          intro h0; apply hw
          have := congrArg (fun p : fJ F => p.coeff d) h0; simpa [qw, d, Lc] using this
        have u4 : (univ.filter (fun x : F => Polynomial.eval x qw = 0)).val ⊆
            qw.roots := by
          intro x hx; simp only [mem_val, f4, f8, true_and] at hx
          exact (Polynomial.mem_roots h7).mpr hx
        calc (univ.filter (fun x : F => Polynomial.eval x qw = 0)).card
            ≤ qw.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup
              _)).mpr u4)
          _ ≤ qw.natDegree := Polynomial.card_roots' qw
          _ ≤ d := Polynomial.natDegree_map_le
      calc _ ≤ ∑ _w ∈ Zᶜ, d := sum_le_sum hpt
        _ = Zᶜ.card * d := by simp
        _ ≤ Fintype.card (Fin m → F) * d := zR _ (card_le_univ _)
        _ = d * Fintype.card F ^ m := by simp [mul_comm]
    simp only [Nat.add_sub_cancel]
    calc _ ≤ Lc.totalDegree * Fintype.card F ^ m + d * Fintype.card F ^ m := add_le_add h1 h2
      _ = (d + Lc.totalDegree) * Fintype.card F ^ m := by ring
      _ ≤ P.totalDegree * Fintype.card F ^ m := zR _ u1
private def z9 (L k : ℕ) : Finset ℕ := (range L).filter (fun t => k.testBit t = true)
private lemma zx : ∀ (L k : ℕ), k < 2 ^ L → ∑ t ∈ z9 L k, 2 ^ t = k
  | 0, k, hk => by
    have hk0 : k = 0 := (by simpa using hk); simp [z9, hk0]
  | L + 1, k, hk => by
    rw [z9, Finset.range_add_one, filter_insert]
    have h4 : L ∉ (range L).filter (fun t => k.testBit t = true) := by simp
    by_cases hbit : k.testBit L = true
    · rw [if_pos hbit, sum_insert h4]; have hge : 2 ^ L ≤ k := Nat.ge_two_pow_of_testBit hbit
      have hlt : k - 2 ^ L < 2 ^ L := by rw [pow_succ] at hk; omega
      have h2 : (range L).filter (fun t => k.testBit t = true) = z9 L (k - 2 ^ L) := by
        ext t; simp only [z9, f4, mem_range, and_congr_right_iff]; intro ht
        have h0 : k = (k - 2 ^ L) + 2 ^ L := by omega
        conv_lhs => rw [h0]
        have h5 : ((k - 2 ^ L) + 2 ^ L).testBit t = (k - 2 ^ L).testBit t := by
          have h6 : 2 ^ (t + 1) ∣ 2 ^ L := Nat.pow_dvd_pow 2 (by omega); obtain ⟨c, hc⟩ := h6
          have h1 : ((k - 2 ^ L) + 2 ^ L) / 2 ^ t = (k - 2 ^ L) / 2 ^ t + 2 * c := by
            have h2L : 2 ^ L = 2 ^ t * (2 * c) := by rw [hc, pow_succ]; ring
            rw [h2L, Nat.add_mul_div_left _ _ (by positivity)]
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, h1,
            Nat.add_mul_mod_self_left]
        rw [h5]
      rw [h2, zx L (k - 2 ^ L) hlt]; omega
    · rw [if_neg hbit]
      have hlt : k < 2 ^ L := by
        by_contra hge
        have hle : 2 ^ L ≤ k := Nat.le_of_not_lt hge
        have h7 : k < 2 * 2 ^ L := by rw [pow_succ] at hk; omega
        have h3 : 0 < 2 ^ L := by positivity
        have h8 : k / 2 ^ L = 1 :=
          Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h3).mpr h7))
            (Nat.div_pos hle h3)
        apply hbit; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h8]; simp
      exact zx L k hlt
private lemma z0q {L m : ℕ} (hL : 1 ≤ L) : 0 ∈ z9 L (2 * m + 1) := by
  exact f6 ⟨mem_range.mpr (by omega), by simp⟩
private lemma z0j {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    ∀ t : ℕ, (a + b) ^ (2 ^ t) = a ^ (2 ^ t) + b ^ (2 ^ t)
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ, pow_mul, z0j a b t, add_sq, show (2 : R) = 0 from CharP.cast_eq_zero R 2]
    simp [← pow_mul, ← pow_succ]
private lemma zY {R : Type*} [CommRing R] [CharP R 2] {ι : Type*}
    (s : Finset ι) (f : ι → R) (t : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ t) = ∑ i ∈ s, f i ^ (2 ^ t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : 0 < 2 ^ t := (by positivity); simp [zero_pow h0.ne']
  | @insert a s ha ih =>
    rw [sum_insert ha, z0j, ih, sum_insert ha]
private def z8 {R : Type*} [AddCommGroup R] {n : ℕ} (ε : Fin n → Bool) (h : Fin n → R) : R :=
  ∑ i : Fin n, if ε i = true then h i else 0
private def zF (n : ℕ) (S : Finset ℕ) : Finset (Fin n → ℕ) :=
  (zP (fun _ : Fin n => S)).filter (fun σ => f9 σ)
private lemma z0R {R : Type*} [CommRing R] [CharP R 2]
    {L k n : ℕ} (hk : k < 2 ^ L) (hw : (z9 L k).card < n) (h : Fin n → R) (x : R) :
    (∑ ε : Fin n → Bool, (x + z8 ε h) ^ k) = 0 := by
  classical
  let B := z9 L k
  let f : (Fin n → Bool) → Option (Fin n) → R
    | _, none => x
    | ε, some i => if ε i = true then h i else 0
  have h3 : ∀ ε : Fin n → Bool, (x + z8 ε h) ^ k =
        ∑ g ∈ zP (fun _ : B => (univ : Finset (Option (Fin n)))),
          ∏ t : B, f ε (g t) ^ (2 ^ t.1) := by
    intro ε
    have h4 : x + z8 ε h = ∑ o : Option (Fin n), f ε o := by simp [f, z8, Fintype.sum_option]
    rw [h4, ← zx L k hk, ← prod_pow_eq_pow_sum]
    have hpr : (∏ t ∈ B, (∑ o : Option (Fin n), f ε o) ^ (2 ^ t)) =
        ∏ t : B, ∑ o ∈ (univ : Finset (Option (Fin n))), f ε o ^ (2 ^ t.1) := by
      rw [← Finset.prod_attach B]; exact prod_congr rfl (fun t _ => zY _ _ _)
    rw [hpr, prod_univ_sum]
  simp_rw [h3]
  rw [sum_comm]; apply sum_eq_zero; intro g _
  have h0 : ∃ i₀ : Fin n, ∀ t : B, g t ≠ some i₀ := by
    by_contra hall
    have h1 : (univ : Finset (Fin n)).card ≤ B.card := by
      have h5 : (univ : Finset (Option (Fin n))).filter (fun o => o.isSome = true) ⊆
          univ.image g := by
        intro o ho
        cases o with
        | none => simp at ho
        | some i =>
          have : ∃ t : B, g t = some i := by
            by_contra hno
            exact hall ⟨i, fun t ht => hno ⟨t, ht⟩⟩
          obtain ⟨t, ht⟩ := this; exact mem_image.mpr ⟨t, f8 t, ht⟩
      have hc1 : ((univ : Finset (Option (Fin n))).filter (fun o => o.isSome = true)).card = n := by
        have : ((univ : Finset (Option (Fin n))).filter (fun o => o.isSome = true)) =
            (univ : Finset (Fin n)).image Option.some := by
          ext o; cases o <;> simp
        rw [this, fB _ (Option.some_injective _), card_fin]
      calc (univ : Finset (Fin n)).card = n := card_fin n
        _ = ((univ : Finset (Option (Fin n))).filter (fun o => o.isSome = true)).card := hc1.symm
        _ ≤ (univ.image g).card := card_le_card h5
        _ ≤ (univ : Finset B).card := card_image_le
        _ = B.card := Fintype.card_coe B
    simp only [card_fin] at h1; exact absurd h1 (not_le.mpr hw)
  obtain ⟨i₀, hi₀⟩ := h0; let S0 : Finset (Fin n → Bool) := univ.filter (fun ε => ε i₀ = false)
  let S1 : Finset (Fin n → Bool) := univ.filter (fun ε => ε i₀ = true)
  have h2 : (∑ ε : Fin n → Bool, ∏ t : B, f ε (g t) ^ (2 ^ t.1)) =
      (∑ ε ∈ S0, ∏ t : B, f ε (g t) ^ (2 ^ t.1)) +
      (∑ ε ∈ S1, ∏ t : B, f ε (g t) ^ (2 ^ t.1)) := by
    have : S1 = S0ᶜ := (by ext ε; simp [S0, S1]); rw [this, sum_add_sum_compl]
  have heq : (∑ ε ∈ S0, ∏ t : B, f ε (g t) ^ (2 ^ t.1)) =
      (∑ ε ∈ S1, ∏ t : B, f ε (g t) ^ (2 ^ t.1)) := by
    refine sum_bij (fun ε _ => Function.update ε i₀ true) ?_ ?_ ?_ ?_
    · intro ε _; simp [S1]
    · intro ε₁ h₁ ε₂ h₂ hup; simp only [S0, f4, f8, true_and] at h₁ h₂; ext j
      by_cases hj : j = i₀
      · rw [hj, h₁, h₂]
      · have := congrFun hup j; simpa [Function.update_of_ne hj] using this
    · intro ε hε; simp only [S1, f4, f8, true_and] at hε
      refine ⟨Function.update ε i₀ false, by simp [S0], ?_⟩
      ext j
      by_cases hj : j = i₀
      · simp [hj, hε]
      · simp [Function.update_of_ne hj]
    · intro ε _
      refine prod_congr rfl (fun t _ => ?_)
      cases hgt : g t with
      | none => rfl
      | some j =>
        have hne : j ≠ i₀ := fun hj => hi₀ t (hj ▸ hgt); simp [f, Function.update_of_ne hne]
  rw [h2, ← heq, ← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_mul]
private lemma z0L {R : Type*} [CommRing R] [CharP R 2]
    {L k n : ℕ} (hk : k < 2 ^ L) (hw : (z9 L k).card = n + 1) (h : Fin n → R) (x : R) :
    (∑ ε : Fin n → Bool, (x + z8 ε h) ^ k) = (∑ ε : Fin n → Bool, (z8 ε h) ^ k) +
      ∑ t₀ ∈ z9 L k, (∑ σ ∈ zF n ((z9 L k).erase t₀), ∏ i : Fin n, h i ^ (2 ^ σ i)) *
          x ^ (2 ^ t₀) := by
  classical
  let B := z9 L k
  let f : (Fin n → Bool) → Option (Fin n) → R
    | _, none => x
    | ε, some i => if ε i = true then h i else 0
  let f0 : (Fin n → Bool) → Option (Fin n) → R
    | _, none => 0
    | ε, some i => if ε i = true then h i else 0
  have u3 : ∀ (y : R) (fy : (Fin n → Bool) → Option (Fin n) → R), (∀ ε, fy ε none = y) → (∀ ε i,
      fy ε (some i) = if ε i = true then h i else 0) →
      (∑ ε : Fin n → Bool, (y + z8 ε h) ^ k) =
        ∑ g ∈ zP (fun _ : B => (univ : Finset (Option (Fin n)))),
          ∑ ε : Fin n → Bool, ∏ t : B, fy ε (g t) ^ (2 ^ t.1) := by
    intro y fy h0 hs
    have h1 : ∀ ε : Fin n → Bool, (y + z8 ε h) ^ k =
        ∑ g ∈ zP (fun _ : B => (univ : Finset (Option (Fin n)))),
          ∏ t : B, fy ε (g t) ^ (2 ^ t.1) := by
      intro ε
      have u9 : y + z8 ε h = ∑ o : Option (Fin n), fy ε o := by
        simp [Fintype.sum_option, h0, hs, z8]
      rw [u9, ← zx L k hk, ← prod_pow_eq_pow_sum]
      have hpr : (∏ t ∈ B, (∑ o : Option (Fin n), fy ε o) ^ (2 ^ t)) =
          ∏ t : B, ∑ o ∈ (univ : Finset (Option (Fin n))), fy ε o ^ (2 ^ t.1) := by
        rw [← Finset.prod_attach B]; exact prod_congr rfl (fun t _ => zY _ _ _)
      rw [hpr, prod_univ_sum]
    simp_rw [h1]
    rw [sum_comm]
  have h5 : ∀ (fy : (Fin n → Bool) → Option (Fin n) → R), (∀ ε₁ ε₂, fy ε₁ none = fy ε₂ none) →
      (∀ ε i, fy ε (some i) = if ε i = true then h i else 0) →
      ∀ g : B → Option (Fin n), (∃ i₀ : Fin n, ∀ t : B, g t ≠ some i₀) →
        (∑ ε : Fin n → Bool, ∏ t : B, fy ε (g t) ^ (2 ^ t.1)) = 0 := by
    intro fy h0 hs g ⟨i₀, hi₀⟩
    let S0 : Finset (Fin n → Bool) := univ.filter (fun ε => ε i₀ = false)
    have u4 : (∑ ε : Fin n → Bool, ∏ t : B, fy ε (g t) ^ (2 ^ t.1)) =
        (∑ ε ∈ S0, ∏ t : B, fy ε (g t) ^ (2 ^ t.1)) +
        (∑ ε ∈ S0ᶜ, ∏ t : B, fy ε (g t) ^ (2 ^ t.1)) := (sum_add_sum_compl S0 _).symm
    have heq : (∑ ε ∈ S0, ∏ t : B, fy ε (g t) ^ (2 ^ t.1)) =
        (∑ ε ∈ S0ᶜ, ∏ t : B, fy ε (g t) ^ (2 ^ t.1)) := by
      refine sum_bij (fun ε _ => Function.update ε i₀ true)
        (fun ε _ => by simp [S0]) ?_ ?_ ?_
      · intro ε₁ h₁ ε₂ h₂ hup; simp only [S0, f4, f8, true_and] at h₁ h₂; ext j
        by_cases hj : j = i₀
        · rw [hj, h₁, h₂]
        · simpa [Function.update_of_ne hj] using congrFun hup j
      · intro ε hε; simp only [S0, mem_compl, f4, f8, true_and, Bool.not_eq_false] at hε
        refine ⟨Function.update ε i₀ false, by simp [S0], ?_⟩
        ext j
        by_cases hj : j = i₀
        · simp [hj, hε]
        · simp [Function.update_of_ne hj]
      · intro ε _
        refine prod_congr rfl (fun t _ => ?_)
        cases hgt : g t with
        | none => rw [h0]
        | some j =>
          have hne : j ≠ i₀ := fun hj => hi₀ t (hj ▸ hgt); simp [hs, Function.update_of_ne hne]
    rw [u4, ← heq, ← two_mul, show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_mul]
  have h3 : ∀ (fy : (Fin n → Bool) → Option (Fin n) → R), (∀ ε i,
      fy ε (some i) = if ε i = true then h i else 0) →
      ∀ g : B → Option (Fin n), (∀ i : Fin n, ∃ t : B, g t = some i) →
        (∑ ε : Fin n → Bool, ∏ t : B, fy ε (g t) ^ (2 ^ t.1)) =
          ∏ t : B, fy (fun _ => true) (g t) ^ (2 ^ t.1) := by
    intro fy hs g hsurj; rw [sum_eq_single (fun _ => true)]
    · intro ε _ hne
      have hex : ∃ i : Fin n, ε i = false := by
        by_contra hall
        apply hne
        ext i
        cases hε : ε i
        · exact False.elim (hall ⟨i, hε⟩)
        · rfl
      obtain ⟨i, hi⟩ := hex; obtain ⟨t, ht⟩ := hsurj i; apply prod_eq_zero (f8 t)
      have hpos : 0 < 2 ^ t.1 := by positivity
      rw [ht, hs, if_neg (by simp [hi]), zero_pow hpos.ne']
    · intro habs; exact False.elim (habs (f8 _))
  rw [u3 x f (fun _ => rfl) (fun _ _ => rfl)]
  have v0 : (∑ ε : Fin n → Bool, (z8 ε h) ^ k) =
      ∑ g ∈ zP (fun _ : B => (univ : Finset (Option (Fin n)))),
        ∑ ε : Fin n → Bool, ∏ t : B, f0 ε (g t) ^ (2 ^ t.1) := by
    simpa using u3 0 f0 (fun _ => rfl) (fun _ _ => rfl)
  rw [v0]; let AllG := zP (fun _ : B => (univ : Finset (Option (Fin n))))
  let Cov1 := AllG.filter (fun g => (∀ i : Fin n, ∃ t : B, g t = some i) ∧ ∃ t : B, g t = none)
  have u5 : ∀ g ∈ AllG, g ∉ Cov1 → (∑ ε : Fin n → Bool, ∏ t : B, f ε (g t) ^ (2 ^ t.1)) =
      (∑ ε : Fin n → Bool, ∏ t : B, f0 ε (g t) ^ (2 ^ t.1)) := by
    intro g hg hnot
    by_cases hsurj : ∀ i : Fin n, ∃ t : B, g t = some i
    · have u6 : ∀ t : B, g t ≠ none := by
        intro t ht; exact hnot (f6 ⟨hg, hsurj, t, ht⟩)
      rw [h3 f (fun _ _ => rfl) g hsurj, h3 f0 (fun _ _ => rfl) g hsurj]
      refine prod_congr rfl (fun t _ => ?_)
      cases hgt : g t with
      | none => exact False.elim (u6 t hgt)
      | some i => rfl
    · have hex : ∃ i₀ : Fin n, ∀ t : B, g t ≠ some i₀ := by
        by_contra hno
        exact hsurj (fun i => by
          by_contra hi
          exact hno ⟨i, fun t ht => hi ⟨t, ht⟩⟩)
      rw [h5 f (fun _ _ => rfl) (fun _ _ => rfl) g hex,
        h5 f0 (fun _ _ => rfl) (fun _ _ => rfl) g hex]
  have h8 : ∀ g ∈ Cov1, (∑ ε : Fin n → Bool, ∏ t : B, f0 ε (g t) ^ (2 ^ t.1)) = 0 := by
    intro g hg; obtain ⟨_, hsurj, t, ht⟩ := f5 hg
    rw [h3 f0 (fun _ _ => rfl) g hsurj]; apply prod_eq_zero (f8 t)
    have hpos : 0 < 2 ^ t.1 := (by positivity); simp [f0, ht, zero_pow hpos.ne']
  have h4 : Cov1 ⊆ AllG := filter_subset _ _; rw [← sum_sdiff h4, ← sum_sdiff h4]
  have h6 : (∑ g ∈ AllG \ Cov1, ∑ ε, ∏ t : B, f ε (g t) ^ (2 ^ t.1)) =
      (∑ g ∈ AllG \ Cov1, ∑ ε, ∏ t : B, f0 ε (g t) ^ (2 ^ t.1)) :=
    sum_congr rfl (fun g hg => u5 g (mem_sdiff.mp hg).1 (mem_sdiff.mp hg).2)
  rw [h6, sum_eq_zero h8, add_zero]; congr 1
  simp_rw [sum_mul]
  refine Eq.trans ?_
    (Finset.sum_sigma' (z9 L k) (fun t₀ => zF n ((z9 L k).erase t₀))
      (fun t₀ σ => (∏ i : Fin n, h i ^ (2 ^ σ i)) * x ^ (2 ^ t₀))).symm
  refine Finset.sum_bij'
    (fun g hg =>
      let u7 := (f5 hg).2
      ⟨(Classical.choose u7.2).1, fun i => (Classical.choose (u7.1 i)).1⟩)
    (fun p _ => fun t =>
      if ht : t.1 = p.1 then none
      else if hex : ∃ i : Fin n, p.2 i = t.1 then some (Classical.choose hex) else none)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg; obtain ⟨_, hsurj, hexn⟩ := f5 hg
    set t₀ : B := Classical.choose hexn; have ht₀ : g t₀ = none := zCS hexn
    refine mem_sigma.mpr ⟨t₀.2, f6 ⟨zM.mpr ?_, ?_⟩⟩
    · intro i; set ti : B := Classical.choose (hsurj i); have hti : g ti = some i := zCS (hsurj i)
      have hne : ti.1 ≠ t₀.1 := fun he => by
        have : ti = t₀ := zE he; rw [this, ht₀] at hti; cases hti
      exact mem_erase.mpr ⟨hne, ti.2⟩
    · intro i₁ i₂ heq; have h1 := zCS (hsurj i₁); have h2 := zCS (hsurj i₂)
      have h9 : Classical.choose (hsurj i₁) = Classical.choose (hsurj i₂) := zE heq
      rw [h9, h2] at h1; exact Option.some.inj h1.symm
  · intro ⟨t₀, σ⟩ hp; obtain ⟨ht₀, hσ⟩ := mem_sigma.mp hp
    obtain ⟨hσmem, hσinj⟩ := f5 hσ; have hσin : ∀ i, σ i ∈ B.erase t₀ := zM.mp hσmem
    refine f6 ⟨zM.mpr (fun _ => f8 _), ?_, ?_⟩
    · intro i; have hi := mem_erase.mp (hσin i); refine ⟨⟨σ i, hi.2⟩, ?_⟩
      have hex : ∃ j : Fin n, σ j = σ i := ⟨i, rfl⟩; simp only [dif_neg hi.1, dif_pos hex]
      exact congrArg Option.some (hσinj (zCS hex))
    · exact ⟨⟨t₀, ht₀⟩, by simp⟩
  · intro g hg; obtain ⟨_, hsurj, hexn⟩ := f5 hg
    set t₀ : B := Classical.choose hexn; have ht₀ : g t₀ = none := zCS hexn
    let τ : Fin n → B := fun i => Classical.choose (hsurj i)
    have hτ : ∀ i, g (τ i) = some i := fun i => zCS (hsurj i)
    have hτinj : f9 τ := fun i₁ i₂ h => by
      have := (hτ i₁).symm.trans (h ▸ hτ i₂); exact Option.some.inj this
    have u0 : univ.image τ = univ.erase t₀ := by
      apply eq_of_subset_of_card_le
      · intro t ht; obtain ⟨i, _, rfl⟩ := mem_image.mp ht
        refine mem_erase.mpr
          ⟨fun he => by have q := hτ i; rw [he, ht₀] at q; simp at q, f8 _⟩
      · rw [fO (f8 t₀), card_univ, Fintype.card_coe, hw, Nat.add_sub_cancel, fB _ hτinj, card_fin]
    funext t
    by_cases h9 : t.1 = t₀.1
    · have : t = t₀ := zE h9; subst this; dsimp only; rw [dif_pos rfl, ht₀]
    · have u8 : t ∈ univ.image τ := by
        rw [u0]; exact mem_erase.mpr ⟨fun h => h9 (congrArg Subtype.val h), f8 _⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp u8; have hex : ∃ j : Fin n, (τ j).1 = (τ i).1 := ⟨i, rfl⟩
      dsimp only; rw [dif_neg h9, dif_pos hex]
      have hj : Classical.choose hex = i := hτinj (zE (zCS hex)); rw [hj, hτ i]
  · intro ⟨t₀, σ⟩ hp; obtain ⟨ht₀, hσ⟩ := mem_sigma.mp hp
    obtain ⟨hσmem, hσinj⟩ := f5 hσ; have hσin : ∀ i, σ i ∈ B.erase t₀ := zM.mp hσmem
    have h7 : B.erase t₀ = univ.image σ := by
      apply (eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy; obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hσin i
      · rw [fO ht₀, hw, Nat.add_sub_cancel, fB _ hσinj, card_fin]
    let g : B → Option (Fin n) := fun t =>
      if t.1 = t₀ then none
      else if hex : ∃ i : Fin n, σ i = t.1 then some (Classical.choose hex) else none
    have u1 : ∀ t : B, g t = none → t.1 = t₀ := by
      intro t hgn; by_contra hne
      have v1 : t.1 ∈ univ.image σ := by rw [← h7]; exact mem_erase.mpr ⟨hne, t.2⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp v1; have hex : ∃ j : Fin n, σ j = t.1 := ⟨i, hi⟩
      simp [g, hne, hex] at hgn
    have u2 : ∀ (t : B) (i : Fin n), g t = some i → t.1 = σ i := by
      intro t i hgs
      by_cases hne : t.1 = t₀
      · simp [g, hne] at hgs
      · by_cases hex : ∃ j : Fin n, σ j = t.1
        · simp only [g, if_neg hne, dif_pos hex, Option.some.injEq] at hgs; rw [← hgs, zCS hex]
        · simp [g, hne, hex] at hgs
    have v2 : ∃ t : B, g t = none := ⟨⟨t₀, ht₀⟩, by simp [g]⟩
    refine Sigma.ext (u1 _ (zCS v2)) (heq_of_eq ?_)
    funext i; exact u2 _ i (zCS (p := fun t : B => g t = some i) _)
  · intro g hg; obtain ⟨_, hsurj, hexn⟩ := f5 hg
    rw [h3 f (fun _ _ => rfl) g hsurj]; set t₀ : B := Classical.choose hexn
    have ht₀ : g t₀ = none := zCS hexn
    let τ : Fin n → B := fun i => Classical.choose (hsurj i)
    have hτ : ∀ i, g (τ i) = some i := fun i => zCS (hsurj i)
    have hτinj : f9 τ := fun i₁ i₂ h => Option.some.inj ((hτ i₁).symm.trans (h ▸ hτ i₂))
    have v3 : univ.erase t₀ = univ.image τ := by
      apply (eq_of_subset_of_card_le ?_ ?_).symm
      · intro t ht; obtain ⟨i, _, rfl⟩ := mem_image.mp ht
        exact mem_erase.mpr
          ⟨fun he => by have q := hτ i; rw [he, ht₀] at q; simp at q, f8 _⟩
      · rw [fO (f8 t₀), card_univ, Fintype.card_coe, hw, Nat.add_sub_cancel, fB _ hτinj, card_fin]
    rw [← mul_prod_erase univ _ (f8 t₀), mul_comm]; congr 1
    · rw [v3, prod_image (fun i _ j _ h => hτinj h)]; refine prod_congr rfl (fun i _ => ?_)
      dsimp only [f]; rw [hτ i]; rfl
    · dsimp only [f]; rw [ht₀]
private noncomputable instance gf2Fintype (r : ℕ) : Fintype (zGF r) := Fintype.ofFinite (zGF r)
private noncomputable instance gf2DecEq (r : ℕ) : DecidableEq (zGF r) := Classical.decEq (zGF r)
private noncomputable def z2 (r : ℕ) (x : zGF r) : zGF r := ∑ i ∈ range r, x ^ (2 ^ i)
private lemma zl (r : ℕ) (hr : 1 ≤ r) : Fintype.card (zGF r) = 2 ^ r := by
  have hne : r ≠ 0 := (by omega); rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 r hne
private lemma z0o (r : ℕ) (hr : 1 ≤ r) (x : zGF r) : x ^ (2 ^ r) = x := by
  rw [← zl r hr]; exact FiniteField.pow_card x
private lemma zj (r : ℕ) (x y : zGF r) : z2 r (x + y) = z2 r x + z2 r y := by
  simp only [z2, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => z0j x y i)
private lemma zZ (r : ℕ) : z2 r 0 = 0 := by
  simp only [z2]; exact sum_eq_zero (fun i _ => zero_pow (by positivity))
private lemma zq {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → zGF r) :
    z2 r (∑ i ∈ s, f i) = ∑ i ∈ s, z2 r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zZ]
  | @insert a s ha ih => rw [sum_insert ha, zj, ih, sum_insert ha]
private lemma z0u (r : ℕ) (hr : 1 ≤ r) (x : zGF r) : z2 r (x ^ 2) = z2 r x := by
  rcases r with _ | r'
  · omega
  · simp only [z2]
    have h1 : (∑ i ∈ range (r' + 1), (x ^ 2) ^ (2 ^ i)) = ∑ i ∈ range (r' + 1), x ^ (2 ^ (i + 1)) :=
      sum_congr rfl (fun i _ => by rw [← pow_mul, ← pow_succ'])
    rw [h1]
    have h2 : (∑ i ∈ range (r' + 1), x ^ (2 ^ (i + 1))) =
        (∑ i ∈ range r', x ^ (2 ^ (i + 1))) + x ^ (2 ^ (r' + 1)) :=
      sum_range_succ (fun i => x ^ (2 ^ (i + 1))) r'
    have h3 : (∑ i ∈ range (r' + 1), x ^ (2 ^ i)) =
        (∑ i ∈ range r', x ^ (2 ^ (i + 1))) + x ^ (2 ^ 0) :=
      Finset.sum_range_succ' (fun i => x ^ (2 ^ i)) r'
    rw [h2, h3, z0o (r' + 1) (by omega) x, pow_zero, pow_one]
private lemma z0e (r : ℕ) (hr : 1 ≤ r) (x : zGF r) : ∀ t : ℕ, z2 r (x ^ (2 ^ t)) = z2 r x
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ, pow_mul, z0u r hr, z0e r hr x t]
private lemma zr (r : ℕ) (hr : 1 ≤ r) (x : zGF r) : z2 r x = 0 ∨ z2 r x = 1 := by
  have hsq : (z2 r x) ^ 2 = z2 r x := by
    have : (z2 r x) ^ (2 ^ 1) = z2 r (x ^ 2) := by
      rw [z2, z2, zY]
      exact sum_congr rfl (fun i _ => by rw [pow_one, ← pow_mul, ← pow_mul, mul_comm])
    rw [pow_one] at this; rw [this, z0u r hr]
  have h2 : z2 r x * (z2 r x + 1) = 0 := by
    calc z2 r x * (z2 r x + 1) = (z2 r x) ^ 2 + z2 r x := by ring
      _ = z2 r x + z2 r x := by rw [hsq]
      _ = 2 * z2 r x := by ring
      _ = 0 := by rw [show (2 : zGF r) = 0 from CharP.cast_eq_zero _ 2, zero_mul]
  rcases mul_eq_zero.mp h2 with h0 | h1
  · exact Or.inl h0
  · right
    calc z2 r x = (z2 r x + 1) + 1 := by
          rw [add_assoc, show (1 + 1 : zGF r) = (2 : ℕ) by norm_num, CharP.cast_eq_zero, add_zero]
      _ = 1 := by rw [h1, zero_add]
private lemma zH (r : ℕ) (hr : 1 ≤ r) [DecidableEq (zGF r)] :
    (univ.filter (fun x : zGF r => z2 r x = 0)).card = 2 ^ (r - 1) := by
  let F := zGF r; let P : fJ F := ∑ i ∈ range r, Polynomial.X ^ (2 ^ i)
  have h2 : ∀ x : F, Polynomial.eval x P = z2 r x := fun x => by
    simp [P, z2, Polynomial.eval_finsetSum]
  have h3 : P.natDegree ≤ 2 ^ (r - 1) := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    rw [Polynomial.natDegree_X_pow]; exact zQ (by omega) (by rw [mem_range] at hi; omega)
  have h8 : P ≠ 0 := by
    intro h0; have := congrArg (fun q : fJ F => q.coeff (2 ^ (r - 1))) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at this
    rw [sum_eq_single (r - 1)] at this
    · simp only [if_true] at this; exact one_ne_zero this
    · intro i _ hne; exact if_neg (fun hpow => hne (Nat.pow_right_injective (by omega) hpow).symm)
    · intro habs; exact False.elim (habs (mem_range.mpr (by omega)))
  have h6 : P + 1 ≠ 0 := by
    intro h0; have := congrArg (fun q : fJ F => q.coeff 0) h0
    simp only [P, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow,
      Polynomial.coeff_one_zero, Polynomial.coeff_zero] at this
    have hs0 : (∑ i ∈ range r, if (0 : ℕ) = 2 ^ i then (1 : F) else 0) = 0 :=
      sum_eq_zero (fun _ _ => if_neg (by positivity))
    rw [hs0, zero_add] at this; exact one_ne_zero this
  have h4 : (P + 1).natDegree ≤ 2 ^ (r - 1) :=
    (Polynomial.natDegree_add_le _ _).trans (max_le h3 (by simp))
  let Z0 := univ.filter (fun x : F => z2 r x = 0); let Z1 := univ.filter (fun x : F => z2 r x = 1)
  have hZ0 : Z0.card ≤ 2 ^ (r - 1) := by
    have hsub : Z0.val ⊆ P.roots := fun x hx => by
      simp only [Z0, mem_val, f4, f8, true_and] at hx
      rw [Polynomial.mem_roots h8, Polynomial.IsRoot, h2, hx]
    exact (Multiset.card_le_card ((Multiset.le_iff_subset Z0.nodup).mpr hsub)).trans
      ((Polynomial.card_roots' P).trans h3)
  have hZ1 : Z1.card ≤ 2 ^ (r - 1) := by
    have hsub : Z1.val ⊆ (P + 1).roots := fun x hx => by
      simp only [Z1, mem_val, f4, f8, true_and] at hx
      rw [Polynomial.mem_roots h6, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_one, h2,
        hx, zC2]
    exact (Multiset.card_le_card ((Multiset.le_iff_subset Z1.nodup).mpr hsub)).trans
      ((Polynomial.card_roots' (P + 1)).trans h4)
  have h9 : Z0.card + Z1.card = 2 ^ r := by
    have h7 : Disjoint Z0 Z1 := disjoint_filter.mpr (fun _ _ h0 h1 =>
      one_ne_zero (h1.symm.trans h0))
    have h5 : Z0 ∪ Z1 = univ := by
      ext x; simp only [Z0, Z1, mem_union, f4, f8, true_and, iff_true]
      exact zr r hr x
    rw [← fF h7, h5, card_univ, zl r hr]
  have h2r : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
    have : 2 ^ r = 2 ^ (r - 1) * 2 := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      exact pow_succ 2 (r - 1)
    omega
  linarith
private noncomputable def z4 (r : ℕ) (x : zGF r) : ℤ := if z2 r x = 0 then 1 else -1
private lemma zW (r : ℕ) (hr : 1 ≤ r) (x y : zGF r) : z4 r (x + y) = z4 r x * z4 r y := by
  dsimp only [z4]; rw [zj]
  rcases zr r hr x with hx | hx <;>
    rcases zr r hr y with hy | hy
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy, zC2]
private lemma z0w {ι : Type*} (r : ℕ) (hr : 1 ≤ r) (s : Finset ι)
    (f : ι → zGF r) :
    z4 r (∑ i ∈ s, f i) = ∏ i ∈ s, z4 r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z4, zZ]
  | @insert a s ha ih => rw [sum_insert ha, zW r hr, ih, prod_insert ha]
private lemma z03 (r : ℕ) (hr : 1 ≤ r) (a : zGF r) :
    (∑ x : zGF r, z4 r (a * x)) = if a = 0 then (2 ^ r : ℤ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, z4, zZ, zl r hr]
  · rw [if_neg ha]
    have h1 : (univ.filter (fun x : zGF r => z2 r (a * x) = 0)).card = 2 ^ (r - 1) := by
      rw [← zH r hr]
      refine card_bij (fun x _ => a * x) (fun x hx => by simpa using hx)
        (fun x₁ _ x₂ _ h => mul_left_cancel₀ ha h)
        (fun y hy => ⟨a⁻¹ * y, by simpa [mul_left_comm, ha] using hy, mul_inv_cancel_left₀ ha y⟩)
    let Z0 := univ.filter (fun x : zGF r => z2 r (a * x) = 0); rw [← sum_add_sum_compl Z0]
    have hs0 : (∑ x ∈ Z0, z4 r (a * x)) = (Z0.card : ℤ) := by
      calc _ = ∑ _x ∈ Z0, (1 : ℤ) := sum_congr rfl (fun x hx => if_pos (f5 hx).2)
        _ = (Z0.card : ℤ) := by simp
    have hs1 : (∑ x ∈ Z0ᶜ, z4 r (a * x)) = -(Z0ᶜ.card : ℤ) := by
      calc _ = ∑ _x ∈ Z0ᶜ, (-1 : ℤ) := sum_congr rfl (fun x hx => if_neg (by simpa [Z0] using hx))
        _ = -(Z0ᶜ.card : ℤ) := by simp
    have h0 : Z0ᶜ.card = 2 ^ (r - 1) := by
      have := Finset.card_add_card_compl Z0; rw [zl r hr, h1] at this
      have h2r : 2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
        have : 2 ^ r = 2 ^ (r - 1) * 2 := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega]
          exact pow_succ 2 (r - 1)
        omega
      linarith
    rw [hs0, hs1, h1, h0, add_neg_cancel]
private lemma z0D {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have h0 : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℤ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℤ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      have : ∀ j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun _ => by ring
      simp_rw [this]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
      nsmul_eq_mul]
    rw [show (∑ x ∈ s, 2 * f x) = 2 * ∑ x ∈ s, f x from (mul_sum s f 2).symm]; ring
  linarith
private lemma z0z {G : Type*} [AddCommGroup G] [Fintype G] (r : ℕ) (hr : 1 ≤ r)
    (f : G → zGF r) :
    ∀ n : ℕ, |∑ x : G, z4 r (f x)| ^ (2 ^ n) ≤ (Fintype.card G : ℤ) ^ (2 ^ n - n - 1) *
          ∑ h : Fin n → G, |∑ x : G, z4 r (∑ ε : Fin n → Bool, f (x + z8 ε h))|
  | 0 => by
    simp [z8]
  | n + 1 => by
    have ih := z0z r hr f n
    have h6 : |∑ x : G, z4 r (f x)| ^ (2 ^ (n + 1)) =
        (|∑ x : G, z4 r (f x)| ^ (2 ^ n)) ^ 2 := by rw [pow_succ, pow_mul]
    rw [h6]; have hnn : 0 ≤ |∑ x : G, z4 r (f x)| ^ (2 ^ n) := pow_nonneg (abs_nonneg _) _
    have h7 : (|∑ x : G, z4 r (f x)| ^ (2 ^ n)) ^ 2 ≤ ((Fintype.card G : ℤ) ^ (2 ^ n - n - 1)) ^ 2 *
          (∑ h : Fin n → G,
            |∑ x : G, z4 r (∑ ε : Fin n → Bool, f (x + z8 ε h))|) ^ 2 := by
      calc _ ≤ ((Fintype.card G : ℤ) ^ (2 ^ n - n - 1) *
            ∑ h : Fin n → G, |∑ x : G, z4 r (∑ ε : Fin n → Bool, f (x + z8 ε h))|) ^ 2 :=
            pow_le_pow_left₀ hnn ih 2
        _ = _ := mul_pow _ _ 2
    have hcs := z0D (univ : Finset (Fin n → G))
      (fun h => |∑ x : G, z4 r (∑ ε : Fin n → Bool, f (x + z8 ε h))|)
    have h0 : ((univ : Finset (Fin n → G)).card : ℤ) = (Fintype.card G : ℤ) ^ n := by simp
    rw [h0] at hcs
    have h2 : ∀ h : Fin n → G, |∑ x : G, z4 r (∑ ε : Fin n → Bool, f (x + z8 ε h))| ^ 2 ≤
          ∑ u : G, |∑ x : G, z4 r
            (∑ ε : Fin (n + 1) → Bool, f (x + z8 ε (Fin.snoc h u)))| := by
      intro h
      let g : G → zGF r := fun x => ∑ ε : Fin n → Bool, f (x + z8 ε h)
      have heq : (∑ x : G, z4 r (g x)) ^ 2 = ∑ u : G, ∑ x : G, z4 r (g x + g (x + u)) := by
        rw [sq, sum_mul]
        simp_rw [mul_sum]
        have h4 : ∀ x : G, (∑ y : G, z4 r (g x) * z4 r (g y)) =
            ∑ u : G, z4 r (g x + g (x + u)) := fun x =>
          sum_bij (fun y _ => y - x) (fun _ _ => f8 _)
            (fun _ _ _ _ he => sub_left_inj.mp he)
            (fun u _ => ⟨x + u, f8 _, add_sub_cancel_left x u⟩)
            (fun y _ => by rw [zW r hr, add_sub_cancel])
        rw [sum_congr rfl (fun x _ => h4 x), sum_comm]
      have h5 : ∀ (u x : G), (∑ ε : Fin (n + 1) → Bool, f (x + z8 ε (Fin.snoc h u))) =
            g x + g (x + u) := by
        intro u x
        let Sf := (univ : Finset (Fin (n + 1) → Bool)).filter
          (fun ε => ε (Fin.last n) = false)
        rw [← sum_add_sum_compl Sf]; congr 1
        · refine sum_bij (fun ε _ => Fin.init ε) (fun _ _ => f8 _)
            (fun ε₁ h₁ ε₂ h₂ hi => by
              have b1 := (f5 h₁).2; have b2 := (f5 h₂).2
              ext j; refine Fin.lastCases (by rw [b1, b2]) (fun i => congrFun hi i) j)
            (fun δ _ => ⟨Fin.snoc δ false, by simp [Sf], by ext i; simp [Fin.init]⟩)
            (fun ε hε => by
              have b : ε (Fin.last n) = false := (f5 hε).2; dsimp only [g, z8, Fin.init]
              rw [Fin.sum_univ_castSucc, if_neg (by rw [b]; exact Bool.false_ne_true), add_zero]
              simp_rw [Fin.snoc_castSucc]; rfl)
        · refine sum_bij (fun ε _ => Fin.init ε) (fun _ _ => f8 _)
            (fun ε₁ h₁ ε₂ h₂ hi => by
              have b1 : ε₁ (Fin.last n) = true := by simpa [Sf] using h₁
              have b2 : ε₂ (Fin.last n) = true := by simpa [Sf] using h₂
              ext j; refine Fin.lastCases (by rw [b1, b2]) (fun i => congrFun hi i) j)
            (fun δ _ => ⟨Fin.snoc δ true, by simp [Sf], by ext i; simp [Fin.init]⟩)
            (fun ε hε => by
              have b : ε (Fin.last n) = true := by simpa [Sf] using hε
              dsimp only [g, z8, Fin.init]; rw [Fin.sum_univ_castSucc, if_pos b, Fin.snoc_last]
              simp_rw [Fin.snoc_castSucc]
              rw [← add_assoc, add_right_comm x _ u]; rfl)
      rw [sq_abs, heq]
      calc (∑ u : G, ∑ x : G, z4 r (g x + g (x + u)))
          ≤ ∑ u : G, |∑ x : G, z4 r (g x + g (x + u))| := sum_le_sum (fun u _ => le_abs_self _)
        _ = _ := sum_congr rfl (fun u _ => by simp_rw [h5])
    have h3 : (∑ h : Fin n → G, ∑ u : G, |∑ x : G, z4 r (∑ ε : Fin (n + 1) → Bool,
        f (x + z8 ε (Fin.snoc h u)))|) =
        ∑ h' : Fin (n + 1) → G,
          |∑ x : G, z4 r (∑ ε : Fin (n + 1) → Bool, f (x + z8 ε h'))| := by
      let eqv : (Fin n → G) × G ≃ (Fin (n + 1) → G) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun h' => (Fin.init h', h' (Fin.last n))
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun _ => by simp }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]; rfl
    have h1 : 2 * (2 ^ n - n - 1) + n = 2 ^ (n + 1) - (n + 1) - 1 := by
      have hge : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self; rw [pow_succ]; omega
    calc (|∑ x : G, z4 r (f x)| ^ (2 ^ n)) ^ 2
        ≤ ((Fintype.card G : ℤ) ^ (2 ^ n - n - 1)) ^ 2 * ((Fintype.card G : ℤ) ^ n *
              ∑ h : Fin n → G, ∑ u : G, |∑ x : G, z4 r
                (∑ ε : Fin (n + 1) → Bool, f (x + z8 ε (Fin.snoc h u)))|) := by
          calc (|∑ x : G, z4 r (f x)| ^ (2 ^ n)) ^ 2
              ≤ ((Fintype.card G : ℤ) ^ (2 ^ n - n - 1) * ∑ h : Fin n → G, |∑ x : G, z4 r
                    (∑ ε : Fin n → Bool, f (x + z8 ε h))|) ^ 2 :=
                pow_le_pow_left₀ (by positivity) ih 2
            _ = ((Fintype.card G : ℤ) ^ (2 ^ n - n - 1)) ^ 2 * (∑ h : Fin n → G, |∑ x : G, z4 r
                    (∑ ε : Fin n → Bool, f (x + z8 ε h))|) ^ 2 := mul_pow _ _ 2
            _ ≤ _ := mul_le_mul_of_nonneg_left
                (hcs.trans (mul_le_mul_of_nonneg_left
                  (sum_le_sum (fun h _ => h2 h)) (by positivity))) (sq_nonneg _)
      _ = (Fintype.card G : ℤ) ^ (2 * (2 ^ n - n - 1) + n) * ∑ h' : Fin (n + 1) → G,
              |∑ x : G, z4 r (∑ ε : Fin (n + 1) → Bool, f (x + z8 ε h'))| := by
          rw [h3, ← pow_mul, mul_comm (2 ^ n - n - 1) 2, ← mul_assoc, ← pow_add]
      _ = _ := by rw [h1]
private noncomputable def zN {r e : ℕ} (L n : ℕ) (topW : Finset (Fin e))
    (lam : Fin e → zGF r) : fH (Fin n) (zGF r) :=
  ∑ l ∈ topW, ∑ t₀ ∈ z9 L (2 * l.1 + 1), MvPolynomial.C (lam l ^ (2 ^ (L - 1 - t₀))) *
      ∑ σ ∈ zF n ((z9 L (2 * l.1 + 1)).erase t₀), MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm (fun i : Fin n => 2 ^ (L - 1 - t₀ + σ i))) 1
private lemma z0O {r e L w n : ℕ} (hL : 2 ≤ L)
    (hltL : ∀ l : Fin e, 2 * l.1 + 1 < 2 ^ L) (hwn : w = n + 1)
    (lam : Fin e → zGF r) (lstar : Fin e) (hlstar_ne : lam lstar ≠ 0)
    (hlstar_w : (z9 L (2 * lstar.1 + 1)).card = w)
    (topW : Finset (Fin e)) (hlstar_top : lstar ∈ topW)
    (htopW : ∀ l ∈ topW, (z9 L (2 * l.1 + 1)).card = w) :
    (zN L n topW lam).totalDegree ≤ 2 ^ (2 * L - 1) ∧ zN L n topW lam ≠ 0 := by
  let F := zGF r
  have h2 : ∀ l : Fin e, 0 ∈ z9 L (2 * l.1 + 1) := fun _ => z0q (by omega); refine ⟨?_, ?_⟩
  · unfold zN; refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (fun l _ => ?_))
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (fun t₀ ht₀ => ?_))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le (fun σ hσ => ?_))
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hσin : ∀ i, σ i ∈ (z9 L (2 * l.1 + 1)).erase t₀ := zM.mp (f5 hσ).1
    have hσinj : f9 σ := (f5 hσ).2; rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change (∑ i : Fin n, 2 ^ (L - 1 - t₀ + σ i)) ≤ 2 ^ (2 * L - 1)
    rw [show (∑ i : Fin n, 2 ^ (L - 1 - t₀ + σ i)) = 2 ^ (L - 1 - t₀) * ∑ i : Fin n, 2 ^ σ i from by
        rw [mul_sum]; exact sum_congr rfl (fun _ _ => by rw [pow_add])]
    have h3 : (∑ i : Fin n, 2 ^ σ i) ≤ 2 ^ L := by
      rw [← sum_image (fun _ _ _ _ h => hσinj h)]
      calc (∑ y ∈ univ.image σ, 2 ^ y)
          ≤ ∑ y ∈ z9 L (2 * l.1 + 1), 2 ^ y := Finset.sum_le_sum_of_subset (fun y hy => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact Finset.mem_of_mem_erase (hσin i))
        _ = 2 * l.1 + 1 := zx L _ (hltL l)
        _ ≤ 2 ^ L := Nat.le_of_lt (hltL l)
    calc 2 ^ (L - 1 - t₀) * ∑ i : Fin n, 2 ^ σ i
        ≤ 2 ^ (L - 1) * 2 ^ L := fK (zQ (by omega) (by omega)) h3
      _ = 2 ^ (2 * L - 1) := by rw [← pow_add]; congr 1; omega
  · let Bstar := (z9 L (2 * lstar.1 + 1)).erase 0
    have h0 : Bstar.card = n := by rw [fO (h2 lstar), hlstar_w]; omega
    let σstar : Fin n → ℕ := fun i => (Bstar.orderEmbOfFin h0) i
    have hσstar_mem : σstar ∈ zF n Bstar := f6
      ⟨zM.mpr (fun i => orderEmbOfFin_mem Bstar h0 i), (Bstar.orderEmbOfFin h0).injective⟩
    have hσstar_pos : ∀ i : Fin n, 1 ≤ σstar i := fun i => by
      have hne : σstar i ≠ 0 := (mem_erase.mp (orderEmbOfFin_mem Bstar h0 i)).1; omega
    let αstar : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i : Fin n => 2 ^ (L - 1 + σstar i))
    intro hP0; have hc := congrArg (fun Q => Q.coeff αstar) hP0
    simp only [zN, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hc
    rw [sum_eq_single lstar] at hc
    · rw [sum_eq_single 0] at hc
      · simp only [Nat.sub_zero] at hc; rw [sum_eq_single σstar] at hc
        · simp only [αstar, if_true, mul_one] at hc; exact pow_ne_zero _ hlstar_ne hc
        · intro σ _ hne; refine if_neg (fun heq => hne (funext fun i => ?_))
          have h1 := congrFun (congrArg Finsupp.equivFunOnFinite heq) i
          simp only [αstar, Equiv.apply_symm_apply] at h1
          have := Nat.pow_right_injective (by omega) h1; omega
        · exact fun habs => False.elim (habs hσstar_mem)
      · intro t₀ ht₀ hne0
        rw [sum_eq_zero (fun σ hσ => if_neg (fun heq => by
          obtain ⟨hσp, hσinj⟩ := f5 hσ
          have himg : univ.image σ = (z9 L (2 * lstar.1 + 1)).erase t₀ := eq_of_subset_of_card_le
              (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy
                              exact zM.mp hσp i)
              (by rw [fO ht₀, hlstar_w, hwn, Nat.add_sub_cancel, fB _ hσinj, card_fin])
          obtain ⟨i, _, hi0⟩ := mem_image.mp
            (himg.symm ▸ mem_erase.mpr ⟨hne0.symm, h2 lstar⟩)
          have h1 := congrFun (congrArg Finsupp.equivFunOnFinite heq) i
          simp only [αstar, Equiv.apply_symm_apply, hi0, add_zero] at h1
          have := Nat.pow_right_injective (by omega) h1; have := hσstar_pos i; omega)), mul_zero]
      · exact fun habs => False.elim (habs (h2 lstar))
    · intro l hl hnel; refine sum_eq_zero (fun t₀ ht₀ => ?_)
      rw [sum_eq_zero (fun σ hσ => if_neg (fun heq => by
        obtain ⟨hσp, hσinj⟩ := f5 hσ
        have himg : univ.image σ = (z9 L (2 * l.1 + 1)).erase t₀ := eq_of_subset_of_card_le
            (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy
                            exact zM.mp hσp i)
            (by rw [fO ht₀, htopW l hl, hwn, Nat.add_sub_cancel, fB _ hσinj, card_fin])
        by_cases ht₀0 : t₀ = 0
        · have hσeq : σ = σstar := funext fun i => by
            have h1 := congrFun (congrArg Finsupp.equivFunOnFinite heq) i
            simp only [αstar, Equiv.apply_symm_apply, ht₀0, Nat.sub_zero] at h1
            have := Nat.pow_right_injective (by omega) h1; omega
          have h5 : (z9 L (2 * l.1 + 1)).erase 0 = Bstar := by
            rw [← ht₀0, ← himg, hσeq]
            exact eq_of_subset_of_card_le
              (fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy
                              exact orderEmbOfFin_mem Bstar h0 i)
              (by rw [h0, fB _
                    (Bstar.orderEmbOfFin h0).injective, card_fin])
          have h4 : z9 L (2 * l.1 + 1) = z9 L (2 * lstar.1 + 1) := by
            rw [← insert_erase (h2 l), ← insert_erase (h2 lstar), h5]
          have h6 : 2 * l.1 + 1 = 2 * lstar.1 + 1 := by
            rw [← zx L _ (hltL l), ← zx L _ (hltL lstar), h4]
          exact hnel (Fin.ext (show l.1 = lstar.1 by omega))
        · obtain ⟨i, _, hi0⟩ := mem_image.mp
            (himg.symm ▸ mem_erase.mpr ⟨Ne.symm ht₀0, h2 l⟩)
          have h1 := congrFun (congrArg Finsupp.equivFunOnFinite heq) i
          simp only [αstar, Equiv.apply_symm_apply, hi0, add_zero] at h1
          have := Nat.pow_right_injective (by omega) h1; have := hσstar_pos i; omega)), mul_zero]
    · exact fun habs => False.elim (habs hlstar_top)
private lemma z0W {R : Type*} [CommRing R] [CharP R 2]
    {L k n : ℕ} (hk : k < 2 ^ L) (hw : (z9 L k).card ≤ n) (h : Fin n → R) (x : R) :
    (∑ ε : Fin n → Bool, (x + z8 ε h) ^ k) = ∑ ε : Fin n → Bool, (z8 ε h) ^ k := by
  have h1 := z0R hk (show (z9 L k).card < n + 1 by omega)
    (Fin.snoc h x) 0
  have h0 : (∑ ε : Fin (n + 1) → Bool, (0 + z8 ε (Fin.snoc h x)) ^ k) =
      (∑ ε : Fin n → Bool, (z8 ε h) ^ k) +
      (∑ ε : Fin n → Bool, (x + z8 ε h) ^ k) := by
    let eqv : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun ε => (Fin.init ε, ε (Fin.last n))
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ε => by simp }
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]
    congr 1 <;> refine sum_congr rfl (fun ε _ => ?_)
    · simp [eqv, z8, Fin.sum_univ_castSucc]
    · simp [eqv, z8, Fin.sum_univ_castSucc, add_comm]
  rw [h0] at h1; exact (CharTwo.add_eq_zero.mp h1).symm
private lemma z0s {r e L : ℕ} (he : 1 ≤ e) (hL : 2 ≤ L)
    (hexp : 2 * e - 1 < 2 ^ L) (hr : 2 * L - 1 ≤ r) (lam : Fin e → zGF r) (hlam : lam ≠ 0) :
    |∑ x : zGF r, z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1))| ^ (2 ^ (L - 1)) ≤
      (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ (L - 1) - 1) := by
  classical
  let F := zGF r
  have hr1 : 1 ≤ r := by omega
  let S : Finset (Fin e) := univ.filter (fun l => lam l ≠ 0)
  have v0 : S.Nonempty := by
    by_contra hem
    apply hlam
    ext l; by_contra hl; exact hem ⟨l, f6 ⟨f8 l, hl⟩⟩
  obtain ⟨lstar, hlstarS, hmax⟩ :=
    Finset.exists_max_image S (fun l : Fin e => (z9 L (2 * l.1 + 1)).card) v0
  set w : ℕ := (z9 L (2 * lstar.1 + 1)).card
  have h9 : ∀ l : Fin e, 2 * l.1 + 1 < 2 ^ L := fun l => by omega
  have u2 : ∀ l : Fin e, 0 ∈ z9 L (2 * l.1 + 1) := fun l => z0q (by omega)
  have v1 : 1 ≤ w := card_pos.mpr ⟨0, u2 lstar⟩
  have v7 : w ≤ L := by
    calc w ≤ (range L).card := card_filter_le _ _
      _ = L := card_range L
  by_cases hw1 : w = 1
  · have hS0 : ∀ l ∈ S, l = ⟨0, he⟩ := by
      intro l hl
      have hc1 : (z9 L (2 * l.1 + 1)).card = 1 :=
        Nat.le_antisymm (hw1 ▸ hmax l hl) (card_pos.mpr ⟨0, u2 l⟩)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      have ha0 : a = 0 := (mem_singleton.mp (ha ▸ u2 l)).symm; have v2 := zx L (2 * l.1 + 1) (h9 l)
      rw [ha, ha0, Finset.sum_singleton, pow_zero] at v2; exact Fin.ext (show l.1 = 0 by omega)
    have u5 : ∀ x : F, (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)) = lam ⟨0, he⟩ * x := by
      intro x; rw [sum_eq_single ⟨0, he⟩]
      · simp
      · intro l _ hne
        by_cases hl0 : lam l = 0
        · simp [hl0]
        · exact False.elim (hne (hS0 l (f6 ⟨f8 l, hl0⟩)))
      · intro habs; exact False.elim (habs (f8 _))
    have v3 : lam ⟨0, he⟩ ≠ 0 := by
      have := hS0 lstar hlstarS; exact this ▸ (f5 hlstarS).2
    simp_rw [u5]
    rw [z03 r hr1 (lam ⟨0, he⟩), if_neg v3, abs_zero, zero_pow (by positivity)]; positivity
  · have hw2 : 2 ≤ w := (by omega); set n : ℕ := w - 1
    have hn1 : 1 ≤ n := by omega
    have hwn : w = n + 1 := by omega
    let h2 : Finset (Fin e) := S.filter (fun l => (z9 L (2 * l.1 + 1)).card = w)
    let P := zN L n h2 lam
    obtain ⟨hPdeg, hPne⟩ := z0O hL h9 hwn lam lstar
      (f5 hlstarS).2 rfl h2 (f6 ⟨hlstarS, rfl⟩)
      (fun l hl => (f5 hl).2)
    let f : F → F := fun x => ∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)
    have u3 : ∀ h : Fin n → F, |∑ x : F, z4 r (∑ ε : Fin n → Bool, f (x + z8 ε h))| =
          if MvPolynomial.eval h P = 0 then (2 ^ r : ℤ) else 0 := by
      intro h; let ψ : F := (MvPolynomial.eval h P) ^ (2 ^ (r - (L - 1)))
      have hψpow : ψ ^ (2 ^ (L - 1)) = MvPolynomial.eval h P := by
        dsimp only [ψ]
        rw [← pow_mul, ← pow_add, show r - (L - 1) + (L - 1) = r by omega, z0o r hr1]
      let c0 : F := ∑ l : Fin e, lam l * ∑ ε : Fin n → Bool, (z8 ε h) ^ (2 * l.1 + 1)
      have u4 : ∀ x : F, z2 r (∑ ε : Fin n → Bool, f (x + z8 ε h)) = z2 r c0 + z2 r (ψ * x) := by
        intro x
        have v4 : (∑ ε : Fin n → Bool, f (x + z8 ε h)) = c0 + ∑ l ∈ h2, ∑ t₀ ∈ z9 L (2 * l.1 + 1),
              lam l * (∑ σ ∈ zF n ((z9 L (2 * l.1 + 1)).erase t₀),
                ∏ i : Fin n, h i ^ (2 ^ σ i)) * x ^ (2 ^ t₀) := by
          have hsw : (∑ ε : Fin n → Bool, f (x + z8 ε h)) =
              ∑ l : Fin e, lam l * ∑ ε : Fin n → Bool, (x + z8 ε h) ^ (2 * l.1 + 1) := by
            simp only [f]; rw [sum_comm]; simp_rw [← mul_sum]
          rw [hsw]; have v9 : h2 ⊆ univ := subset_univ _
          have h4 : ∀ g : Fin e → F, (∑ l : Fin e, g l) = (∑ l ∈ h2, g l) + (∑ l ∈ h2ᶜ, g l) :=
            fun g => (sum_add_sum_compl h2 g).symm
          rw [h4, show c0 = (∑ l ∈ h2, lam l * ∑ ε, (z8 ε h) ^ (2 * l.1 + 1)) +
              (∑ l ∈ h2ᶜ, lam l * ∑ ε, (z8 ε h) ^ (2 * l.1 + 1)) from h4 _]
          have u6 : (∑ l ∈ h2ᶜ, lam l * ∑ ε, (x + z8 ε h) ^ (2 * l.1 + 1)) =
              ∑ l ∈ h2ᶜ, lam l * ∑ ε, (z8 ε h) ^ (2 * l.1 + 1) := by
            refine sum_congr rfl (fun l hl => ?_)
            by_cases hl0 : lam l = 0
            · simp [hl0]
            · have hlS : l ∈ S := f6 ⟨f8 l, hl0⟩
              have hle : (z9 L (2 * l.1 + 1)).card ≤ w := hmax l hlS
              have hne : (z9 L (2 * l.1 + 1)).card ≠ w := fun he => (mem_compl.mp hl) (f6 ⟨hlS, he⟩)
              rw [z0W (h9 l) (by omega) h x]
          have v5 : (∑ l ∈ h2, lam l * ∑ ε, (x + z8 ε h) ^ (2 * l.1 + 1)) =
              (∑ l ∈ h2, lam l * ∑ ε, (z8 ε h) ^ (2 * l.1 + 1)) +
              ∑ l ∈ h2, ∑ t₀ ∈ z9 L (2 * l.1 + 1),
                lam l * (∑ σ ∈ zF n ((z9 L (2 * l.1 + 1)).erase t₀),
                  ∏ i : Fin n, h i ^ (2 ^ σ i)) * x ^ (2 ^ t₀) := by
            rw [← sum_add_distrib]; refine sum_congr rfl (fun l hl => ?_)
            rw [z0L (h9 l) ((f5 hl).2.trans hwn) h x, mul_add, mul_sum (z9 L (2 * l.1 + 1))]
            exact congrArg (lam l * ∑ ε, z8 ε h ^ (2 * l.1 + 1) + ·)
              (sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
          rw [u6, v5]; ring
        rw [v4, zj]
        refine congrArg (z2 r c0 + ·) ?_
        rw [← z0e r hr1 (ψ * x) (L - 1), mul_pow, hψpow]
        have v6 : MvPolynomial.eval h P * x ^ (2 ^ (L - 1)) = ∑ l ∈ h2, ∑ t₀ ∈ z9 L (2 * l.1 + 1),
              (lam l * (∑ σ ∈ zF n ((z9 L (2 * l.1 + 1)).erase t₀),
                ∏ i : Fin n, h i ^ (2 ^ σ i)) * x ^ (2 ^ t₀)) ^ (2 ^ (L - 1 - t₀)) := by
          dsimp only [P, zN]
          simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial, one_mul,
            sum_mul]
          refine sum_congr rfl (fun l _ => sum_congr rfl (fun t₀ ht₀ => ?_))
          have ht₀L : t₀ < L := mem_range.mp (f5 ht₀).1
          rw [mul_pow, mul_pow, zY, ← pow_mul, ← pow_add,
            show t₀ + (L - 1 - t₀) = L - 1 by omega]
          refine congrArg (fun z => _ * z * _) (sum_congr rfl fun σ _ => ?_)
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← prod_pow]
          refine prod_congr rfl (fun i _ => ?_)
          change h i ^ (2 ^ (L - 1 - t₀ + σ i)) = (h i ^ (2 ^ σ i)) ^ (2 ^ (L - 1 - t₀))
          rw [← pow_mul, ← pow_add, add_comm]
        rw [v6, zq, zq]; refine sum_congr rfl (fun _ _ => ?_)
        rw [zq, zq]; exact sum_congr rfl (fun _ _ => (z0e r hr1 _ _).symm)
      have hts : ∀ x : F, z4 r (∑ ε : Fin n → Bool, f (x + z8 ε h)) =
          z4 r c0 * z4 r (ψ * x) := fun x => by
        have h1 := zW r hr1 c0 (ψ * x); dsimp only [z4] at h1 ⊢; rw [u4 x, ← zj]; exact h1
      simp_rw [hts]
      rw [← mul_sum, abs_mul]
      have u0 : |z4 r c0| = 1 := by unfold z4; split_ifs <;> simp
      rw [u0, one_mul, z03 r hr1 ψ]
      have hψ0 : ψ = 0 ↔ MvPolynomial.eval h P = 0 :=
        ⟨fun h0 => by rw [← hψpow, h0, zero_pow (by positivity)], fun h0 => by simp [ψ, h0]⟩
      by_cases hev : MvPolynomial.eval h P = 0
      · rw [if_pos (hψ0.mpr hev), if_pos hev, abs_of_nonneg (by positivity)]
      · rw [if_neg (mt hψ0.mp hev), if_neg hev, abs_zero]
    have h7 := z0z r hr1 f n; rw [zl r hr1] at h7
    simp_rw [u3] at h7
    have h8 := z0m P hPne; rw [zl r hr1] at h8
    have u1 : (∑ h : Fin n → F, if MvPolynomial.eval h P = 0 then (2 ^ r : ℤ) else 0) ≤
        (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ n := by
      rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul]
      have u7 : (univ.filter (fun h : Fin n → F => MvPolynomial.eval h P = 0)).card ≤
          2 ^ (2 * L - 1) * (2 ^ r) ^ (n - 1) :=
        h8.trans (zR _ hPdeg)
      have u8 : ((univ.filter (fun h : Fin n → F => MvPolynomial.eval h P = 0)).card : ℤ) ≤
          (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (n - 1) := by exact_mod_cast u7
      calc _ ≤ ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (n - 1)) * (2 ^ r : ℤ) :=
            mul_le_mul_of_nonneg_right u8 (by positivity)
        _ = (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ n := by
            rw [mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
    have v8 : n + 1 ≤ 2 ^ n := by
      clear * -
      induction n with
      | zero => omega
      | succ k ih => rw [pow_succ]; omega
    have h6 : |∑ x : F, z4 r (f x)| ^ (2 ^ n) ≤
        (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ n - 1) := by
      calc _ ≤ ((2 ^ r : ℤ)) ^ (2 ^ n - n - 1) * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ n) :=
            h7.trans (mul_le_mul_of_nonneg_left u1 (by positivity))
        _ = (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ n - n - 1 + n) := by
            rw [mul_left_comm, ← pow_add]
        _ = (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ n - 1) := by congr 2; omega
    set s : ℕ := L - 1 - n
    have hL1 : L - 1 = n + s := by omega
    have h3 : 2 ^ (L - 1) = 2 ^ n * 2 ^ s := by rw [hL1, pow_add]
    have h5 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have u9 : (2 ^ (2 * L - 1) : ℤ) ≤ (2 ^ r : ℤ) := by exact_mod_cast zQ (by omega) hr
    rw [h3, pow_mul]
    calc (|∑ x : F, z4 r (f x)| ^ (2 ^ n)) ^ (2 ^ s)
        ≤ ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ n - 1)) ^ (2 ^ s) :=
          pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h6 _
      _ = (2 ^ (2 * L - 1) : ℤ) * (2 ^ (2 * L - 1) : ℤ) ^ (2 ^ s - 1) *
            ((2 ^ r : ℤ)) ^ ((2 ^ n - 1) * 2 ^ s) := by
          rw [mul_pow, ← pow_mul ((2 ^ r : ℤ)) (2 ^ n - 1) (2 ^ s)]; congr 1
          rw [← pow_succ', show 2 ^ s - 1 + 1 = 2 ^ s by omega]
      _ ≤ (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ s - 1) *
            ((2 ^ r : ℤ)) ^ ((2 ^ n - 1) * 2 ^ s) := by gcongr
      _ = (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ s - 1 + (2 ^ n - 1) * 2 ^ s) := by
          rw [mul_assoc, ← pow_add]
      _ = (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (2 ^ n * 2 ^ s - 1) := by
          congr 2; have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          have h12 : 1 ≤ 2 ^ n * 2 ^ s := Nat.mul_pos h2n h5
          zify [h5, h2n, h12]; ring
private def z0 {F : Type*} [CommRing F] {N : ℕ} (e : ℕ) (u : Fin N → F) : Fin e → F :=
  fun l => ∑ i : Fin N, u i ^ (2 * l.1 + 1)
private def zg {F : Type*} [CommRing F] (e : ℕ) (S : Finset F) : Fin e → F :=
  fun l => ∑ x ∈ S, x ^ (2 * l.1 + 1)
private lemma z0x {F : Type*} [Field F] [CharP F 2] {e : ℕ} (S : Finset F)
    (heven : Even S.card) (hcard : S.card ≤ 2 * e + 1) (hsyn : zg e S = 0) :
    S = ∅ := by
  classical
  by_contra hne
  have u1 : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne); obtain ⟨h, hh⟩ := heven
  have u0 : S.card ≤ 2 * e := by omega
  have u2 : 2 ≤ S.card := by omega
  have h2 : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * e → (∑ x ∈ S, x ^ k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 hk2
      by_cases hodd : k % 2 = 1
      · set l : ℕ := k / 2
        have hk_eq : k = 2 * l + 1 := (by omega); have hl : l < e := (by omega); rw [hk_eq]
        exact congrFun hsyn ⟨l, hl⟩
      · set m : ℕ := k / 2
        have hk_eq : k = m * 2 := by omega
        have hm1 : 1 ≤ m := by omega
        have hm2 : m < k := by omega
        have hsq : (∑ x ∈ S, x ^ m) ^ (2 ^ 1) = ∑ x ∈ S, x ^ k := by
          rw [zY]; exact sum_congr rfl (fun x _ => by rw [pow_one, ← pow_mul, hk_eq])
        rw [← hsq, ih m hm2 hm1 (by omega), pow_one, zero_pow (by omega)]
  obtain ⟨x₀, hx₀, hx₀_ne⟩ : ∃ x₀ ∈ S, x₀ ≠ 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    by_cases ha0 : a = 0
    · exact ⟨b, hb, fun hb0 => hab (ha0.trans hb0.symm)⟩
    · exact ⟨a, ha, ha0⟩
  let R : fJ F := ∏ y ∈ S.erase x₀, (Polynomial.X + Polynomial.C y)
  have h3 : R.natDegree < S.card := by
    have h1 : R.natDegree ≤ ∑ _y ∈ S.erase x₀, 1 := by
      refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum (fun y _ => ?_))
      rw [Polynomial.natDegree_X_add_C]
    rw [sum_const, smul_eq_mul, mul_one, fO hx₀] at h1; omega
  have h6 : (∑ x ∈ S, x * Polynomial.eval x R) = x₀ * ∏ y ∈ S.erase x₀, (x₀ + y) := by
    rw [sum_eq_single x₀]
    · simp [R, Polynomial.eval_prod]
    · intro x hx hnex; have h7 : x ∈ S.erase x₀ := mem_erase.mpr ⟨hnex, hx⟩
      have h8 : Polynomial.eval x R = 0 := by
        simp only [R, Polynomial.eval_prod]
        refine prod_eq_zero h7 ?_
        simpa using zC2 x
      rw [h8, mul_zero]
    · intro habs; exact False.elim (habs hx₀)
  have h9 : (∑ x ∈ S, x * Polynomial.eval x R) = 0 := by
    have h4 : ∀ x : F, x * Polynomial.eval x R =
        ∑ j ∈ range S.card, R.coeff j * x ^ (j + 1) := fun x => by
      rw [Polynomial.eval_eq_sum_range' h3, mul_sum]
      exact sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
    simp_rw [h4]
    rw [sum_comm]; refine sum_eq_zero (fun j hj => ?_)
    rw [← mul_sum, h2 (j + 1) (by omega) (by
      have := mem_range.mp hj; omega), mul_zero]
  have h0 : x₀ * ∏ y ∈ S.erase x₀, (x₀ + y) ≠ 0 := by
    refine mul_ne_zero hx₀_ne (Finset.prod_ne_zero_iff.mpr (fun y hy => ?_))
    intro hsum; have h5 : y ≠ x₀ := (mem_erase.mp hy).1; apply h5
    calc y = x₀ + (x₀ + y) := by rw [← add_assoc, zC2, zero_add]
      _ = x₀ := by rw [hsum, add_zero]
  exact h0 (h6.symm.trans h9)
private lemma z05 {F : Type*} [CommRing F] [CharP F 2] [DecidableEq F]
    (e : ℕ) (S T : Finset F) :
    zg e (symmDiff S T) = zg e S + zg e T := by
  ext l; simp only [zg, Pi.add_apply]
  have h1 : S = (S \ T) ∪ (S ∩ T) := by ext x; by_cases hx : x ∈ T <;> simp [hx]
  have h2 : T = (T \ S) ∪ (S ∩ T) := by ext x; by_cases hx : x ∈ S <;> simp [hx]
  have hd1 : Disjoint (S \ T) (S ∩ T) := fS.mpr (fun _ h a => (mem_sdiff.mp h).2 (mem_inter.mp a).2)
  have hd2 : Disjoint (T \ S) (S ∩ T) := fS.mpr (fun _ h a => (mem_sdiff.mp h).2 (mem_inter.mp a).1)
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have h3 : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff; rw [hsd, sum_union h3]
  have hs1 : (∑ x ∈ S, x ^ (2 * l.1 + 1)) =
      (∑ x ∈ S \ T, x ^ (2 * l.1 + 1)) + ∑ x ∈ S ∩ T, x ^ (2 * l.1 + 1) := by
    conv_lhs => rw [h1]; rw [sum_union hd1]
  have hs2 : (∑ x ∈ T, x ^ (2 * l.1 + 1)) =
      (∑ x ∈ T \ S, x ^ (2 * l.1 + 1)) + ∑ x ∈ S ∩ T, x ^ (2 * l.1 + 1) := by
    conv_lhs => rw [h2]; rw [sum_union hd2]
  rw [hs1, hs2]
  have h0 : ∀ a b c : F, (a + c) + (b + c) = a + b := fun a b c => by
    calc (a + c) + (b + c) = a + b + (c + c) := by ring
      _ = a + b := by rw [zC2, add_zero]
  rw [h0]
private lemma z0r {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {e k : ℕ} (hk : k ≤ e) (σ : Fin e → F) :
    (univ.filter (fun u : Fin k → F => f9 u ∧ z0 e u = σ)).card ≤ Nat.factorial e := by
  classical
  let A := univ.filter (fun u : Fin k → F => f9 u ∧ z0 e u = σ)
  by_cases hne : A.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨hu₀inj, hu₀syn⟩ := (f5 hu₀).2
    let S₀ : Finset F := univ.image u₀
    have h3 : ∀ u ∈ A, univ.image u = S₀ := by
      intro u hu; obtain ⟨h0, husyn⟩ := (f5 hu).2; let Su := univ.image u
      have h5 : Su.card = k := by rw [fB _ h0, card_fin]
      have h6 : S₀.card = k := by rw [fB _ hu₀inj, card_fin]
      have h4 : Even (symmDiff Su S₀).card := by
        have h1 : (Su \ S₀).card + (Su ∩ S₀).card = k := by
          rw [fV, h5]
        have h2 : (S₀ \ Su).card + (Su ∩ S₀).card = k := by
          rw [Finset.inter_comm, fV, h6]
        rw [Finset.symmDiff_def, fF disjoint_sdiff_sdiff]; exact ⟨(Su \ S₀).card, by omega⟩
      have h8 : (symmDiff Su S₀).card ≤ 2 * e + 1 := by
        calc (symmDiff Su S₀).card ≤ (Su ∪ S₀).card := card_le_card fE
          _ ≤ Su.card + S₀.card := card_union_le _ _
          _ = 2 * k := by omega
          _ ≤ 2 * e + 1 := by omega
      have h7 : zg e (symmDiff Su S₀) = 0 := by
        rw [z05]
        have hsu : zg e Su = σ := by
          ext l; simp only [zg, Su, sum_image (fun i _ j _ h => h0 h)]; exact congrFun husyn l
        have hs0 : zg e S₀ = σ := by
          ext l; simp only [zg, S₀, sum_image (fun i _ j _ h => hu₀inj h)]; exact congrFun hu₀syn l
        rw [hsu, hs0]; ext l; exact zC2 (σ l)
      have u2 := z0x (symmDiff Su S₀) h4 h8 h7; exact symmDiff_eq_bot.mp u2
    have u0 : A.card ≤ Fintype.card (Equiv.Perm (Fin k)) := by
      have h9 : ∀ u : Fin k → F, Function.Bijective (fun i : Fin k =>
          if hu : u ∈ A then if h : ∃ j : Fin k, u₀ j = u i then Classical.choose h else i
          else i) := by
        intro u
        by_cases hu : u ∈ A
        · simp only [dif_pos hu]; have u1 := h3 u hu; have h0 := (f5 hu).2.1
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ heq => ?_, rfl⟩
          have hex1 : ∃ j, u₀ j = u i₁ := by
            obtain ⟨j, _, hj⟩ := mem_image.mp
              (u1 ▸ fC u (f8 i₁))
            exact ⟨j, hj⟩
          have hex2 : ∃ j, u₀ j = u i₂ := by
            obtain ⟨j, _, hj⟩ := mem_image.mp
              (u1 ▸ fC u (f8 i₂))
            exact ⟨j, hj⟩
          simp only [dif_pos hex1, dif_pos hex2] at heq
          exact h0 ((zCS hex1).symm.trans ((congrArg u₀ heq).trans (zCS hex2)))
        · simp only [dif_neg hu]; exact Function.bijective_id
      refine fA (fun u => Equiv.ofBijective _ (h9 u))
        (fun _ _ => f8 _) (fun u₁ hu₁ u₂ hu₂ heq => ?_)
      ext i
      have hex1 : ∃ j, u₀ j = u₁ i := by
        obtain ⟨j, _, hj⟩ := mem_image.mp
          (h3 u₁ hu₁ ▸ fC u₁ (f8 i)); exact ⟨j, hj⟩
      have hex2 : ∃ j, u₀ j = u₂ i := by
        obtain ⟨j, _, hj⟩ := mem_image.mp
          (h3 u₂ hu₂ ▸ fC u₂ (f8 i)); exact ⟨j, hj⟩
      have hpi : (if hu : u₁ ∈ A then if h : ∃ j, u₀ j = u₁ i then Classical.choose h else i
          else i) = (if hu : u₂ ∈ A then if h : ∃ j, u₀ j = u₂ i then Classical.choose h else i
          else i) := Equiv.congr_fun heq i
      have m1 : u₁ ∈ A := hu₁; have m2 : u₂ ∈ A := hu₂
      rw [dif_pos m1, dif_pos m2, dif_pos hex1, dif_pos hex2] at hpi
      rw [← zCS hex1, ← zCS hex2, hpi]
    calc A.card ≤ Fintype.card (Equiv.Perm (Fin k)) := u0
      _ = Nat.factorial k := by rw [Fintype.card_perm, fT]
      _ ≤ Nat.factorial e := Nat.factorial_le hk
  · change A.card ≤ e.factorial; rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _
private lemma ze {F : Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {e N : ℕ} (σ : Fin e → F) : (univ.filter (fun u : Fin N → F => f9 u ∧ z0 e u = σ)).card ≤
      Nat.factorial e * Fintype.card F ^ (N - e) := by
  by_cases hNe : N ≤ e
  · rw [Nat.sub_eq_zero_of_le hNe, pow_zero, mul_one]; exact z0r hNe σ
  · set m : ℕ := N - e
    have h1 : e + m = N := by omega
    let h0 : Fin e ⊕ Fin m ≃ Fin N := finSumFinEquiv.trans (finCongr h1)
    have hle : (univ.filter (fun u : Fin N → F => f9 u ∧ z0 e u = σ)).card ≤
        ∑ w : Fin m → F, (univ.filter (fun v : Fin e → F => f9 v ∧ z0 e v = σ + z0 e w)).card := by
      rw [← card_sigma]
      refine fA
        (fun u => ⟨fun j => u (h0 (Sum.inr j)), fun i => u (h0 (Sum.inl i))⟩) ?_
        (fun u₁ _ u₂ _ h => by
          have hw := (Sigma.mk.inj h).1
          have hv : (fun i => u₁ (h0 (Sum.inl i))) = (fun i => u₂ (h0 (Sum.inl i))) :=
            eq_of_heq (Sigma.mk.inj h).2
          ext k; rw [← h0.apply_symm_apply k]
          rcases h0.symm k with i | j
          · exact congrFun hv i
          · exact congrFun hw j)
      intro u hu; obtain ⟨huinj, husyn⟩ := (f5 hu).2
      refine mem_sigma.mpr ⟨f8 _, f6 ⟨f8 _,
          fun i₁ i₂ h => Sum.inl.inj (h0.injective (huinj h)), ?_⟩⟩
      ext l
      have h2 : (∑ i : Fin N, u i ^ (2 * l.1 + 1)) =
          (∑ i : Fin e, u (h0 (Sum.inl i)) ^ (2 * l.1 + 1)) +
          (∑ j : Fin m, u (h0 (Sum.inr j)) ^ (2 * l.1 + 1)) := by
        rw [← Equiv.sum_comp h0, Fintype.sum_sum_type]
      have hl : ∑ i : Fin N, u i ^ (2 * l.1 + 1) = σ l := congrFun husyn l
      simp only [z0, Pi.add_apply]; rw [← hl, h2, add_assoc, zC2, add_zero]
    calc _ ≤ ∑ w : Fin m → F, (univ.filter (fun v : Fin e → F =>
            f9 v ∧ z0 e v = σ + z0 e w)).card := hle
      _ ≤ ∑ _w : Fin m → F, Nat.factorial e := sum_le_sum (fun w _ => z0r le_rfl _)
      _ = Nat.factorial e * Fintype.card F ^ m := by simp [mul_comm]
private lemma z0P {r e L m : ℕ} (he : 1 ≤ e) (hL : 2 ≤ L)
    (hexp : 2 * e - 1 < 2 ^ L) (hm : e + 2 ≤ m) (hr : m * (2 * L) + m * 2 ^ (L - 1) ≤ r)
    (σ : Fin e → zGF r) (hσ0 : z2 r (σ ⟨0, he⟩) = 0) :
    2 ^ (r * (m * 2 ^ (L - 1) - e) - m * 2 ^ (L - 1)) ≤ ((zP (fun _ : Fin (m * 2 ^ (L - 1)) =>
        univ.filter (fun x : zGF r => z2 r x = 0))).filter
          (fun u => z0 e u = σ)).card := by
  classical
  let F := zGF r; set P : ℕ := 2 ^ (L - 1); set N : ℕ := m * P
  have w2 : 2 ≤ P := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (L - 1) := zQ (by omega) (by omega)
  have hrW : 2 * L - 1 ≤ r := by
    have hm1 : 1 ≤ m := (by omega); have : 2 * L ≤ m * (2 * L) := Nat.le_mul_of_pos_left _ hm1
    omega
  have hr1 : 1 ≤ r := by omega
  let H : Finset F := univ.filter (fun x : F => z2 r x = 0)
  have h7 : H.card = 2 ^ (r - 1) := zH r hr1; let Hpi := zP (fun _ : Fin N => H)
  let WH : (Fin e → F) → ℤ := fun lam => ∑ x ∈ H, z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1))
  have v0 : ((2 ^ r : ℤ)) ^ e * ((Hpi.filter (fun u => z0 e u = σ)).card : ℤ) =
      ∑ lam : Fin e → F, z4 r (∑ l : Fin e, lam l * σ l) * (WH lam) ^ N := by
    have v1 : ∀ u : Fin N → F, (∑ lam : Fin e → F, z4 r (∑ l : Fin e, lam l * (z0 e u l + σ l))) =
          if z0 e u = σ then ((2 ^ r : ℤ)) ^ e else 0 := by
      intro u
      have v2 : (∑ lam : Fin e → F, z4 r (∑ l : Fin e, lam l * (z0 e u l + σ l))) =
          ∏ l : Fin e, ∑ a : F, z4 r (a * (z0 e u l + σ l)) := by
        simp_rw [z0w r hr1 univ]
        exact (Fintype.prod_sum (fun l a => z4 r (a * (z0 e u l + σ l)))).symm
      rw [v2]
      by_cases heq : z0 e u = σ
      · rw [if_pos heq]
        have : ∀ l : Fin e, (∑ a : F, z4 r (a * (z0 e u l + σ l))) = (2 ^ r : ℤ) := by
          intro l; rw [heq, zC2]; have := z03 r hr1 0; simpa using this
        simp [this]
      · rw [if_neg heq]
        have hex : ∃ l : Fin e, z0 e u l + σ l ≠ 0 := by
          by_contra hall; apply heq; ext l
          by_contra hne
          apply hall
          refine ⟨l, fun h0 => hne ?_⟩
          calc z0 e u l = (z0 e u l + σ l) + σ l := by
                rw [add_assoc, zC2, add_zero]
            _ = σ l := by rw [h0, zero_add]
        obtain ⟨l, hl⟩ := hex
        refine prod_eq_zero (f8 l) ?_
        have : ∀ a : F, a * (z0 e u l + σ l) = (z0 e u l + σ l) * a := fun a => mul_comm _ _
        simp_rw [this]
        rw [z03 r hr1, if_neg hl]
    have u7 : (∑ u ∈ Hpi, ∑ lam : Fin e → F, z4 r (∑ l : Fin e, lam l * (z0 e u l + σ l))) =
        ((2 ^ r : ℤ)) ^ e * ((Hpi.filter (fun u => z0 e u = σ)).card : ℤ) := by
      simp_rw [v1]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [← u7, sum_comm]; refine sum_congr rfl (fun lam _ => ?_)
    have v3 : ∀ u ∈ Hpi, z4 r (∑ l : Fin e, lam l * (z0 e u l + σ l)) =
          z4 r (∑ l : Fin e, lam l * σ l) *
            ∏ i : Fin N, z4 r (∑ l : Fin e, lam l * u i ^ (2 * l.1 + 1)) := by
      intro u _
      simp_rw [mul_add, sum_add_distrib]
      rw [zW r hr1, mul_comm]
      refine congrArg (z4 r (∑ l : Fin e, lam l * σ l) * ·) ?_
      have hsw : (∑ l : Fin e, lam l * z0 e u l) =
          ∑ i : Fin N, ∑ l : Fin e, lam l * u i ^ (2 * l.1 + 1) := by
        calc (∑ l : Fin e, lam l * z0 e u l)
            = ∑ l : Fin e, ∑ i : Fin N, lam l * u i ^ (2 * l.1 + 1) :=
              sum_congr rfl fun l _ => mul_sum _ _ _
          _ = _ := sum_comm
      rw [hsw, z0w r hr1]
    rw [sum_congr rfl v3, ← mul_sum]; congr 1
    calc (∑ u ∈ Hpi, ∏ i : Fin N, z4 r (∑ l : Fin e, lam l * u i ^ (2 * l.1 + 1)))
        = ∏ _i : Fin N, ∑ x ∈ H, z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)) :=
          (prod_univ_sum (t := fun _ : Fin N => H)
            (f := fun _ x => z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)))).symm
      _ = (WH lam) ^ N := by rw [Finset.prod_const, card_univ, fT]
  let e0 : Fin e → F := fun l => if l = ⟨0, he⟩ then 1 else 0
  have u8 : (0 : Fin e → F) ≠ e0 := fun h =>
    (one_ne_zero (α := F)) (by simpa [e0] using (congrFun h ⟨0, he⟩).symm)
  let h4 : Finset (Fin e → F) := {0, e0}
  have v6 : WH 0 = (2 ^ (r - 1) : ℤ) := by simp [WH, z4, zZ, h7]
  have v4 : WH e0 = (2 ^ (r - 1) : ℤ) := by
    have : ∀ x ∈ H, z4 r (∑ l : Fin e, e0 l * x ^ (2 * l.1 + 1)) = 1 := by
      intro x hx; have hx0 : z2 r x = 0 := (f5 hx).2; simp [e0, z4, hx0]
    rw [show WH e0 = ∑ _x ∈ H, (1 : ℤ) from sum_congr rfl this]; simp [h7]
  have v5 : (∑ lam ∈ h4, z4 r (∑ l : Fin e, lam l * σ l) * (WH lam) ^ N) =
      2 * ((2 ^ (r - 1) : ℤ)) ^ N := by
    rw [Finset.sum_pair u8, v6, v4]
    have ht0 : z4 r (∑ l : Fin e, (0 : Fin e → F) l * σ l) = 1 := by simp [z4, zZ]
    have v7 : z4 r (∑ l : Fin e, e0 l * σ l) = 1 := (by simp [e0, z4, hσ0]); rw [ht0, v7]; ring
  have h5 : ∀ lam ∈ h4ᶜ,
      |WH lam| ^ N ≤ ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m := by
    intro lam hlam; simp only [h4, mem_compl, mem_insert, mem_singleton, not_or] at hlam
    have v8 : 2 * WH lam = (∑ x : F, z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1))) +
        (∑ x : F, z4 r (∑ l : Fin e, (lam + e0) l * x ^ (2 * l.1 + 1))) := by
      have v9 : ∀ x : F, (1 : ℤ) + z4 r x = if x ∈ H then 2 else 0 := fun x => by
        by_cases hx : z2 r x = 0 <;> simp [H, z4, hx]
      have w0 : ∀ x : F, z4 r (∑ l : Fin e, (lam + e0) l * x ^ (2 * l.1 + 1)) =
          z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)) * z4 r x := fun x => by
        simp_rw [Pi.add_apply, add_mul, sum_add_distrib, zW r hr1]
        congr 1; simp [e0]
      simp_rw [w0, ← sum_add_distrib]
      have u0 : ∀ x : F, z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)) +
            z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)) * z4 r x =
            if x ∈ H then 2 * z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1)) else 0 := by
        intro x
        have : z4 r (∑ l, lam l * x ^ (2 * l.1 + 1)) +
            z4 r (∑ l, lam l * x ^ (2 * l.1 + 1)) * z4 r x =
            ((1 : ℤ) + z4 r x) * z4 r (∑ l, lam l * x ^ (2 * l.1 + 1)) := by ring
        rw [this, v9 x]; split_ifs <;> ring
      simp_rw [u0]
      rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← mul_sum]
    have u1 : lam + e0 ≠ 0 := by
      intro h0; apply hlam.2; ext l
      calc lam l = (lam l + e0 l) + e0 l := by
            rw [add_assoc, zC2, add_zero]
        _ = e0 l := by rw [show lam l + e0 l = (lam + e0) l from rfl, h0]; simp
    have hb1 := z0s he hL hexp hrW lam hlam.1; have hb2 := z0s he hL hexp hrW (lam + e0) u1
    set B0 : ℤ := (2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)
    have w1 : |WH lam| ^ P ≤ B0 := by
      set s1 := ∑ x : F, z4 r (∑ l : Fin e, lam l * x ^ (2 * l.1 + 1))
      set s2 := ∑ x : F, z4 r (∑ l : Fin e, (lam + e0) l * x ^ (2 * l.1 + 1))
      have w3 : 2 * |WH lam| ≤ 2 * max |s1| |s2| := by
        calc 2 * |WH lam| = |2 * WH lam| := by rw [abs_mul]; simp
          _ = |s1 + s2| := by rw [v8]
          _ ≤ |s1| + |s2| := abs_add_le s1 s2
          _ ≤ max |s1| |s2| + max |s1| |s2| := add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max |s1| |s2| := by ring
      have u5 : |WH lam| ≤ max |s1| |s2| := by linarith
      rcases max_cases |s1| |s2| with ⟨hm1, _⟩ | ⟨hm2, _⟩
      · exact (pow_le_pow_left₀ (abs_nonneg _) (hm1 ▸ u5) P).trans hb1
      · exact (pow_le_pow_left₀ (abs_nonneg _) (hm2 ▸ u5) P).trans hb2
    rw [show N = P * m from mul_comm m P, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) w1 m
  have w4 : |∑ lam ∈ h4ᶜ, z4 r (∑ l : Fin e, lam l * σ l) * (WH lam) ^ N| ≤
      ((2 ^ r : ℤ)) ^ e * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m := by
    calc _ ≤ ∑ lam ∈ h4ᶜ, |z4 r (∑ l : Fin e, lam l * σ l) * (WH lam) ^ N| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ lam ∈ h4ᶜ, |WH lam| ^ N := sum_congr rfl (fun lam _ => by
          rw [abs_mul, show |z4 r (∑ l, lam l * σ l)| = 1 by
            unfold z4; split_ifs <;> simp, one_mul, abs_pow])
      _ ≤ ∑ _lam ∈ h4ᶜ, ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m := sum_le_sum h5
      _ = (h4ᶜ.card : ℤ) * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (Fin e → F) : ℤ) * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ h4ᶜ)) (by positivity)
      _ = ((2 ^ r : ℤ)) ^ e * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m := by
          rw [Fintype.card_fun, fT, zl r hr1]; push_cast; rfl
  have u6 : ((2 ^ r : ℤ)) ^ e * ((Hpi.filter (fun u => z0 e u = σ)).card : ℤ) ≥
      2 * ((2 ^ (r - 1) : ℤ)) ^ N -
        ((2 ^ r : ℤ)) ^ e * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m := by
    rw [v0, ← sum_add_sum_compl h4, v5]
    have := neg_abs_le (∑ lam ∈ h4ᶜ, z4 r (∑ l : Fin e, lam l * σ l) * (WH lam) ^ N); linarith
  have u9 : ((2 ^ r : ℤ)) ^ e * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m ≤
      ((2 ^ (r - 1) : ℤ)) ^ N := by
    have h8 : ((2 ^ r : ℤ)) ^ e * ((2 ^ (2 * L - 1) : ℤ) * ((2 ^ r : ℤ)) ^ (P - 1)) ^ m =
        (2 : ℤ) ^ (r * e + m * (2 * L - 1) + r * (m * (P - 1))) := by
      simp only [← pow_mul, ← pow_add]; congr 1; ring
    have h9 : ((2 ^ (r - 1) : ℤ)) ^ N = (2 : ℤ) ^ ((r - 1) * N) := (by rw [← pow_mul]); rw [h8, h9]
    refine pow_le_pow_right₀ (by omega) ?_
    have hmP : m * (P - 1) + m = m * P := by rw [← Nat.mul_succ]; exact congrArg (m * ·) (by omega)
    have hrN : (r - 1) * N + N = r * N := by rw [← Nat.succ_mul]; exact congrArg (· * N) (by omega)
    have w5 : r * (m * (P - 1)) + r * m = r * N := by
      change r * (m * (P - 1)) + r * m = r * (m * P); rw [← Nat.mul_add, hmP]
    have hre : r * e + r * 2 ≤ r * m := by rw [← Nat.mul_add]; exact zL r hm
    have hNr : N + m * (2 * L - 1) ≤ r * 2 := by
      have : m * (2 * L - 1) ≤ m * (2 * L) := zL m (by omega)
      have : m * (2 * L) + N ≤ r := hr; omega
    omega
  have h6 : ((2 ^ r : ℤ)) ^ e * ((Hpi.filter (fun u => z0 e u = σ)).card : ℤ) ≥
      ((2 ^ (r - 1) : ℤ)) ^ N := by linarith
  have hNe : e + 2 ≤ N := hm.trans (Nat.le_mul_of_pos_right m (by omega))
  have u2 : (2 : ℤ) ^ (r * e) * (2 : ℤ) ^ (r * (N - e) - N) = (2 : ℤ) ^ ((r - 1) * N) := by
    rw [← pow_add]; congr 1
    have h1 : N ≤ r * (N - e) := (show N ≤ r * 2 by omega).trans (zL r (by omega))
    have h2 : r * e + r * (N - e) = r * N := by
      rw [← Nat.mul_add]; exact congrArg (r * ·) (by omega)
    have h3 : (r - 1) * N = r * N - N := Nat.sub_one_mul r N; omega
  have u3 : (2 : ℤ) ^ (r * e) * ((2 ^ (r * (N - e) - N) : ℕ) : ℤ) ≤
      (2 : ℤ) ^ (r * e) * ((Hpi.filter (fun u => z0 e u = σ)).card : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, u2, pow_mul 2 r e, pow_mul 2 (r - 1) N]; exact h6
  have u4 := le_of_mul_le_mul_left u3 (by positivity : (0 : ℤ) < (2 : ℤ) ^ (r * e))
  exact_mod_cast u4
private lemma z0Q {r e N : ℕ} (he : 1 ≤ e) (hr : 1 ≤ r)
    (hN : 2 * e + 2 ≤ N) (σ : Fin e → zGF r) : (univ.filter (fun u : Fin N → zGF r =>
      ¬ f9 u ∧ z0 e u = σ)).card ≤
      (N + 1) ^ (N + 1) * Nat.factorial e * (2 ^ r) ^ (N - e - 1) := by
  classical
  let F := zGF r; have hq : Fintype.card F = 2 ^ r := zl r hr
  let Bad := univ.filter (fun u : Fin N → F => ¬ f9 u ∧ z0 e u = σ)
  have u8 : 1 ≤ N := by omega
  let Target := (range (N - 1)).sigma (fun s =>
    (univ.filter (fun v : Fin s → F => f9 v ∧ z0 e v = σ)) ×ˢ
      ((univ : Finset (Fin ((N - s) / 2) → F)) ×ˢ (univ : Finset (Fin N → Fin N))))
  have u0 : Bad.card ≤ Target.card := by
    have h4 : ∀ u ∈ Bad, ∃ t ∈ Target, ∀ i : Fin N, u i =
          if h : (t.2.2.2 i).1 < t.1 then t.2.1 ⟨(t.2.2.2 i).1, h⟩
          else if h2 : (t.2.2.2 i).1 - t.1 < (N - t.1) / 2 then t.2.2.1 ⟨(t.2.2.2 i).1 - t.1, h2⟩
            else 0 := by
      intro u hu; obtain ⟨hnotinj, husyn⟩ := (f5 hu).2
      let h3 : F → ℕ := fun x => (univ.filter (fun i : Fin N => u i = x)).card
      let O : Finset F := (univ.image u).filter (fun x => h3 x % 2 = 1); set s : ℕ := O.card
      have h9 : (∑ x ∈ univ.image u, h3 x) = N := by
        simp only [h3]
        rw [← card_biUnion (fun x _ y _ hne =>
          disjoint_filter.mpr (fun _ _ hx hy => hne (hx.symm.trans hy)))]
        have : (univ.image u).biUnion
            (fun x => univ.filter (fun i : Fin N => u i = x)) = univ := by
          ext i; simp
        rw [this, card_fin]
      have h6 : (∑ x ∈ univ.image u, h3 x / 2) = (N - s) / 2 ∧
          s + 2 * (∑ x ∈ univ.image u, h3 x / 2) = N := by
        have u4 : ∀ x ∈ univ.image u, h3 x = (if x ∈ O then 1 else 0) + 2 * (h3 x / 2) := by
          intro x hx
          by_cases u7 : h3 x % 2 = 1
          · have : x ∈ O := f6 ⟨hx, u7⟩; rw [if_pos this]; omega
          · have : x ∉ O := fun hm => u7 (f5 hm).2; rw [if_neg this]; omega
        have hs1 : N = s + 2 * ∑ x ∈ univ.image u, h3 x / 2 := by
          calc N = ∑ x ∈ univ.image u, h3 x := h9.symm
            _ = ∑ x ∈ univ.image u, ((if x ∈ O then 1 else 0) + 2 * (h3 x / 2)) := sum_congr rfl u4
            _ = s + 2 * ∑ x ∈ univ.image u, h3 x / 2 := by
                rw [sum_add_distrib, ← mul_sum]; congr 1
                rw [← sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (filter_subset _ _), sum_const,
                  smul_eq_mul, mul_one]
        exact ⟨by omega, hs1.symm⟩
      have v5 : 1 ≤ ∑ x ∈ univ.image u, h3 x / 2 := by
        have ⟨i₁, i₂, heq, hne⟩ : ∃ i₁ i₂ : Fin N, u i₁ = u i₂ ∧ i₁ ≠ i₂ := by
          by_contra hall
          exact hnotinj (fun a b h => by by_contra hab; exact hall ⟨a, b, h, hab⟩)
        have w0 : 2 ≤ h3 (u i₁) := Finset.one_lt_card.mpr ⟨i₁, by simp, i₂, by simp [heq.symm], hne⟩
        have v6 : u i₁ ∈ univ.image u := fC u (f8 i₁)
        calc 1 ≤ h3 (u i₁) / 2 := by omega
          _ ≤ ∑ x ∈ univ.image u, h3 x / 2 :=
              Finset.single_le_sum (f := fun x => h3 x / 2) (fun _ _ => Nat.zero_le _) v6
      have u9 : s < N - 1 := by omega
      let eO : Fin s ≃ O := (Fintype.equivFinOfCardEq (Fintype.card_coe O)).symm
      let v : Fin s → F := fun j => (eO j).1
      have v0 : f9 v := fun a b h => eO.injective (zE h)
      have v1 : z0 e v = σ := by
        ext l; have hl := congrFun husyn l
        simp only [z0] at hl ⊢; rw [← hl]
        have v7 : (∑ i : Fin N, u i ^ (2 * l.1 + 1)) =
            ∑ x ∈ univ.image u, (h3 x : F) * x ^ (2 * l.1 + 1) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => fC u (f8 i))]
          refine sum_congr rfl (fun x _ => ?_)
          have : (∑ i ∈ univ.filter (fun i : Fin N => u i = x), u i ^ (2 * l.1 + 1)) =
              ∑ _i ∈ univ.filter (fun i : Fin N => u i = x), x ^ (2 * l.1 + 1) :=
            sum_congr rfl (fun i hi => by rw [(f5 hi).2])
          rw [this, sum_const, nsmul_eq_mul]
        have v2 : ∀ m : ℕ, (m : F) = if m % 2 = 1 then 1 else 0 := fun m => by
          have hm : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
          conv_lhs => rw [hm]
          push_cast; rw [show (2 : F) = 0 from CharP.cast_eq_zero F 2, zero_mul, zero_add]
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · simp [h0]
          · simp [h1]
        rw [v7]
        simp_rw [v2, ite_mul, one_mul, zero_mul, ← sum_filter]
        change (∑ j : Fin s, (eO j).1 ^ (2 * l.1 + 1)) = ∑ x ∈ O, x ^ (2 * l.1 + 1)
        rw [← Finset.sum_attach O]; exact Fintype.sum_equiv eO _ _ (fun _ => rfl)
      let PIdx := Σ x : (univ.image u), Fin (h3 x.1 / 2)
      have u5 : Fintype.card PIdx = (N - s) / 2 := by
        simp only [PIdx, Fintype.card_sigma, fT]
        rw [Finset.sum_coe_sort (univ.image u) (fun x => h3 x / 2)]; exact h6.1
      let eP : Fin ((N - s) / 2) ≃ PIdx := (Fintype.equivFinOfCardEq u5).symm
      let w : Fin ((N - s) / 2) → F := fun k => (eP k).1.1
      let idx : Fin N → Fin N := fun i =>
        let x := u i; let hx : x ∈ univ.image u := fC u (f8 i)
        let rk := ((univ.filter (fun j : Fin N => u j = x)).filter (fun j => j < i)).card
        if hlast : x ∈ O ∧ rk = h3 x - 1 then
          ⟨(eO.symm ⟨x, hlast.1⟩).1, Nat.lt_trans (eO.symm ⟨x, hlast.1⟩).2 (by omega)⟩
        else if h5 : rk / 2 < h3 x / 2 then
            let pk := (eP.symm ⟨⟨x, hx⟩, ⟨rk / 2, h5⟩⟩).1
            ⟨s + pk, by have := (eP.symm ⟨⟨x, hx⟩, ⟨rk / 2, h5⟩⟩).2; omega⟩
          else ⟨0, u8⟩
      refine ⟨⟨s, v, w, idx⟩, mem_sigma.mpr ⟨mem_range.mpr u9,
        mem_product.mpr ⟨f6 ⟨f8 _, v0, v1⟩, mem_product.mpr ⟨f8 _, f8 _⟩⟩⟩, ?_⟩
      intro i; let x := u i; have hx : x ∈ univ.image u := fC u (f8 i)
      let fib := univ.filter (fun j : Fin N => u j = x)
      let rk := (fib.filter (fun j => j < i)).card
      have v8 : rk < h3 x := by
        change (fib.filter (fun j => j < i)).card < fib.card
        refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
        have u6 : i ∈ fib := f6 ⟨f8 i, rfl⟩; exact (lt_irrefl i) (f5 (hsub u6)).2
      by_cases hlast : x ∈ O ∧ rk = h3 x - 1
      · have hidx : (idx i).1 = (eO.symm ⟨x, hlast.1⟩).1 := congrArg Fin.val (dif_pos hlast)
        have u3 : (idx i).1 < s := hidx ▸ (eO.symm ⟨x, hlast.1⟩).2; simp only [dif_pos u3]
        have hfin : (⟨(idx i).1, u3⟩ : Fin s) = eO.symm ⟨x, hlast.1⟩ := Fin.ext hidx; rw [hfin]
        simp [v, x]
      · have h5 : rk / 2 < h3 x / 2 := by
          by_cases hxO : x ∈ O
          · have u7 : h3 x % 2 = 1 := (f5 hxO).2
            have hne : rk ≠ h3 x - 1 := fun h => hlast ⟨hxO, h⟩; omega
          · have v9 : h3 x % 2 ≠ 1 := fun h => hxO (f6 ⟨hx, h⟩); omega
        let pk := eP.symm ⟨⟨x, hx⟩, ⟨rk / 2, h5⟩⟩
        have hidx : (idx i).1 = s + pk.1 := by
          dsimp only [idx, x, rk, fib]; rw [dif_neg hlast, dif_pos h5]
        have u1 : ¬ (idx i).1 < s := by omega
        have h7 : (idx i).1 - s < (N - s) / 2 := by have := pk.2; omega
        simp only [dif_neg u1, dif_pos h7]
        have hfin : (⟨(idx i).1 - s, h7⟩ : Fin ((N - s) / 2)) = pk := Fin.ext (by dsimp; omega)
        rw [hfin]; simp [w, pk, x]
    let h8 (u : Fin N → F) := if hu : u ∈ Bad then Classical.choose (h4 u hu)
      else ⟨0, Fin.elim0, fun _ => 0, fun i => i⟩
    refine fA h8
      (fun u hu => by
        have h : u ∈ Bad := hu; change h8 u ∈ Target; dsimp only [h8]; rw [dif_pos h]
        exact (zCS (h4 u h)).1)
      (fun u₁ h₁ u₂ h₂ heq => by
        have m1 : u₁ ∈ Bad := h₁; have m2 : u₂ ∈ Bad := h₂
        dsimp only [h8] at heq; rw [dif_pos m1, dif_pos m2] at heq; have sp1 := (zCS (h4 u₁ m1)).2
        have sp2 := (zCS (h4 u₂ m2)).2
        ext i; rw [sp1 i, sp2 i, heq])
  have v3 : Target.card ≤ (N + 1) ^ (N + 1) * Nat.factorial e * (2 ^ r) ^ (N - e - 1) := by
    simp only [Target, card_sigma, card_product, card_univ, Fintype.card_fun, hq, fT]
    have v4 : ∀ s ∈ range (N - 1), (univ.filter (fun v : Fin s → F => f9 v ∧ z0 e v = σ)).card *
          ((2 ^ r) ^ ((N - s) / 2) * N ^ N) ≤
        N ^ N * Nat.factorial e * (2 ^ r) ^ (N - e - 1) := by
      intro s hs; have w1 : s < N - 1 := mem_range.mp hs; have hv := ze (N := s) σ; rw [hq] at hv
      have u2 : (s - e) + (N - s) / 2 ≤ N - e - 1 := by omega
      calc _ ≤ (Nat.factorial e * (2 ^ r) ^ (s - e)) * ((2 ^ r) ^ ((N - s) / 2) * N ^ N) := zR _ hv
        _ = N ^ N * Nat.factorial e * ((2 ^ r) ^ (s - e) * (2 ^ r) ^ ((N - s) / 2)) := by ring
        _ = N ^ N * Nat.factorial e * (2 ^ r) ^ ((s - e) + (N - s) / 2) := by rw [← pow_add]
        _ ≤ N ^ N * Nat.factorial e * (2 ^ r) ^ (N - e - 1) := zL _ (zQ Nat.one_le_two_pow u2)
    calc _ ≤ ∑ _s ∈ range (N - 1),
            (N ^ N * Nat.factorial e * (2 ^ r) ^ (N - e - 1)) := sum_le_sum v4
      _ = (N - 1) * (N ^ N * Nat.factorial e * (2 ^ r) ^ (N - e - 1)) := by simp
      _ = ((N - 1) * N ^ N) * Nat.factorial e * (2 ^ r) ^ (N - e - 1) := by ring
      _ ≤ (N + 1) ^ (N + 1) * Nat.factorial e * (2 ^ r) ^ (N - e - 1) := by
          refine zR _ (zR _ ?_)
          calc (N - 1) * N ^ N ≤ (N + 1) * (N + 1) ^ N :=
                fK (by omega) (Nat.pow_le_pow_left (by omega) N)
            _ = (N + 1) ^ (N + 1) := (pow_succ' (N + 1) N).symm
  exact u0.trans v3
private lemma z0J {r : ℕ} (hr : 2 ≤ r) : ∃ α : zGF r,
      let H := univ.filter (fun x : zGF r => z2 r x = 0)
      let H0 := H.filter (fun x => z2 r (α * x) = 0); let H1 := H.filter (fun x => z2 r (α * x) = 1)
      H0.card = 2 ^ (r - 2) ∧ H1.card = 2 ^ (r - 2) ∧ Disjoint H0 H1 := by
  classical
  let F := zGF r; have hr1 : 1 ≤ r := (by omega); have h8 : Fintype.card F = 2 ^ r := zl r hr1
  have u7 : 2 < Fintype.card F := by
    rw [h8]
    calc 2 < 2 ^ 2 := by omega
      _ ≤ 2 ^ r := zQ (by omega) hr
  have hexα : ∃ α : F, α ≠ 0 ∧ α ≠ 1 := by
    have hlt : ({0, 1} : Finset F).card < (univ : Finset F).card := by
      calc ({0, 1} : Finset F).card ≤ 2 := Finset.card_le_two
        _ < Fintype.card F := u7
    obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hα; exact ⟨α, hα.1, hα.2⟩
  obtain ⟨α, hα0, hα1⟩ := hexα; refine ⟨α, ?_⟩
  let H := univ.filter (fun x : F => z2 r x = 0); let H0 := H.filter (fun x => z2 r (α * x) = 0)
  let H1 := H.filter (fun x => z2 r (α * x) = 1)
  have h9 : Disjoint H0 H1 := disjoint_filter.mpr (fun _ _ h0 h1 => one_ne_zero (h1.symm.trans h0))
  have h5 : H0 ∪ H1 = H := by
    ext x; simp only [H0, H1, mem_union, f4]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      rcases zr r hr1 (α * x) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have u1 : H1.Nonempty := by
    by_contra hem
    have u8 : H1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    have u2 : H0 = H := by rw [← h5, u8, Finset.union_empty]
    let K := univ.filter (fun x : F => z2 r ((α + 1) * x) = 0)
    have u9 : H ⊆ K := by
      intro x hx; have hx0 : x ∈ H0 := u2 ▸ hx; simp only [H0, H, K, f4, f8, true_and] at hx hx0 ⊢
      rw [add_mul, one_mul, zj, hx0.2, hx, add_zero]
    have h3 : α + 1 ≠ 0 := fun h => hα1 (by
      calc α = (α + 1) + 1 := by rw [add_assoc, zC2, add_zero]
        _ = 1 := by rw [h, zero_add])
    have u0 : K.card = 2 ^ (r - 1) := by
      rw [← zH r hr1]
      exact card_bij (fun x _ => (α + 1) * x)
        (fun x hx => f6 ⟨f8 _, (f5 hx).2⟩)
        (fun _ _ _ _ h => mul_left_cancel₀ h3 h)
        (fun y hy => ⟨(α + 1)⁻¹ * y, f6 ⟨f8 _, by
          rw [mul_inv_cancel_left₀ h3]; exact (f5 hy).2⟩,
          mul_inv_cancel_left₀ h3 y⟩)
    have hHK : H = K := eq_of_subset_of_card_le u9
      (by rw [u0, zH r hr1])
    have h6 : ∃ y : F, z2 r y = 1 := by
      by_contra hno
      have : H = univ := by
        ext y; simp only [H, f4, f8, true_and, iff_true]
        rcases zr r hr1 y with h0 | h1
        · exact h0
        · exact False.elim (hno ⟨y, h1⟩)
      have hc := congrArg Finset.card this; rw [zH r hr1, card_univ, h8] at hc
      have : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by omega) (by omega); omega
    obtain ⟨y, hy⟩ := h6
    have u3 : (α + 1)⁻¹ * y ∉ K := by simp [K, mul_inv_cancel_left₀ h3, hy]
    have u4 : (α + 1)⁻¹ * y ∉ H := fun hm => u3 (hHK ▸ hm)
    have v0 : z2 r ((α + 1)⁻¹ * y) = 1 := by
      rcases zr r hr1 ((α + 1)⁻¹ * y) with h0 | h1
      · exact False.elim (u4 (by simp [H, h0]))
      · exact h1
    have h7 : ∀ z : F, z2 r ((α + 1) * z) = z2 r z := by
      intro z
      rcases zr r hr1 z with hz0 | hz1
      · have : z ∈ K := hHK ▸ (by simp [H, hz0]); rw [hz0]; exact (f5 this).2
      · have u5 : z ∉ K := fun hm => by
          have : z ∈ H := hHK.symm ▸ hm; exact one_ne_zero (hz1.symm.trans (f5 this).2)
        rcases zr r hr1 ((α + 1) * z) with h0 | h1
        · exact False.elim (u5 (by simp [K, h0]))
        · rw [h1, hz1]
    have h4 : ∀ z : F, z2 r (α * z) = 0 := fun z => by
      have := h7 z; rw [add_mul, one_mul, zj] at this
      calc z2 r (α * z) = (z2 r (α * z) + z2 r z) + z2 r z := by
            rw [add_assoc, zC2, add_zero]
        _ = 0 := by rw [this, zC2]
    have := h4 (α⁻¹ * y); rw [mul_inv_cancel_left₀ hα0, hy] at this; exact one_ne_zero this
  obtain ⟨z, hz⟩ := u1; obtain ⟨hzH, hz1⟩ := f5 hz; have hz0 : z2 r z = 0 := (f5 hzH).2
  have u6 : H0.card = H1.card := by
    refine card_bij (fun x _ => x + z) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    · intro x hx; obtain ⟨hxH, hx0⟩ := f5 hx
      refine f6 ⟨f6 ⟨f8 _, ?_⟩, ?_⟩
      · rw [zj, (f5 hxH).2, hz0, add_zero]
      · rw [mul_add, zj, hx0, hz1, zero_add]
    · intro x hx; obtain ⟨hxH, hx1⟩ := f5 hx
      refine ⟨x + z, f6 ⟨f6 ⟨f8 _, ?_⟩, ?_⟩, ?_⟩
      · rw [zj, (f5 hxH).2, hz0, add_zero]
      · rw [mul_add, zj, hx1, hz1, zC2]
      · rw [add_assoc, zC2, add_zero]
  have v1 : H0.card + H1.card = 2 ^ (r - 1) := by rw [← fF h9, h5, zH r hr1]
  have h2 : 2 ^ (r - 1) = 2 ^ (r - 2) + 2 ^ (r - 2) := by
    have : 2 ^ (r - 1) = 2 ^ (r - 2) * 2 := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega]
      exact pow_succ 2 (r - 2)
    omega
  exact ⟨by linarith, by linarith, h9⟩
private lemma z08 {r e L kEnd : ℕ} (he : 2 ≤ e) (hL : 3 ≤ L)
    (hexp : 2 * e - 1 < 2 ^ L) (α : zGF r)
    (hH1card : ((univ.filter (fun x : zGF r => z2 r x = 0)).filter
      (fun x => z2 r (α * x) = 1)).card = 2 ^ (r - 2))
    (W : Finset (zGF r))
    (hr : 3 * ((e + 2) * 2 ^ (L - 1) + kEnd + 2) ^ 2 + (e + 2) * (2 * L) + W.card ≤ r)
    (σ : Fin e → zGF r) (hσ0 : z2 r (σ ⟨0, by omega⟩) = 0) :
    let A0 := (e + 2) * 2 ^ (L - 1); let A := A0 + kEnd
    let H := univ.filter (fun x : zGF r => z2 r x = 0)
    let H1 := H.filter (fun x => z2 r (α * x) = 1)
    (2 ^ r) ^ (A - e) / 2 ^ (3 * A + 2) ≤ (univ.filter (fun u : Fin A → zGF r =>
        f9 u ∧ (∀ i, u i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → u i ∈ H1) ∧
          (∀ i, u i ∉ W) ∧ z0 e u = σ)).card := by
  classical
  let F := zGF r; set P : ℕ := 2 ^ (L - 1); set A0 : ℕ := (e + 2) * P; set A : ℕ := A0 + kEnd
  have hP4 : 4 ≤ P := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (L - 1) := zQ (by omega) (by omega)
  have u4 : 3 * (A0 + kEnd + 2) ^ 2 + (e + 2) * (2 * L) + W.card ≤ r := hr
  have h5 : 1 ≤ A0 := Nat.mul_pos (by omega) (by omega)
  have u3 : 2 * (A0 + 1) ^ 2 + (W.card + kEnd) + 1 + A0 + 1 ≤ r := by
    have hsq : ∀ a k : ℕ, 1 ≤ a → 2 * (a + 1) ^ 2 + k + 1 + a + 1 ≤ 3 * (a + k + 2) ^ 2 :=
      fun a k _ => by nlinarith
    have := hsq A0 kEnd h5; omega
  have h8 : 2 * e + 2 ≤ A0 := (show 2 * e + 2 ≤ (e + 2) * 4 by omega).trans (zL _ hP4)
  have w3 : 3 * (A + 2) ^ 2 + (e + 2) * (2 * L) + W.card ≤ r := hr
  have hr1 : 1 ≤ r := (by nlinarith); have hq : Fintype.card F = 2 ^ r := zl r hr1
  let H := univ.filter (fun x : F => z2 r x = 0); let H1 := H.filter (fun x => z2 r (α * x) = 1)
  have u5 : ∀ (W' : Finset F), W'.card ≤ W.card + kEnd →
      ∀ τ : Fin e → F, z2 r (τ ⟨0, by omega⟩) = 0 → 2 ^ (r * (A0 - e) - A0 - 1) ≤
          (univ.filter (fun v : Fin A0 → F => f9 v ∧ (∀ i, v i ∈ H) ∧ (∀ i, v i ∉ W') ∧
              z0 e v = τ)).card := by
    intro W' hW' τ hτ0; let All := (zP (fun _ : Fin A0 => H)).filter (fun v => z0 e v = τ)
    let Good := univ.filter (fun v : Fin A0 → F =>
      f9 v ∧ (∀ i, v i ∈ H) ∧ (∀ i, v i ∉ W') ∧ z0 e v = τ)
    let Bad1 := univ.filter (fun v : Fin A0 → F => ¬ f9 v ∧ z0 e v = τ)
    let Bad2 := univ.filter (fun v : Fin A0 → F => f9 v ∧ (∃ i, v i ∈ W') ∧ z0 e v = τ)
    have v6 : All ⊆ Good ∪ Bad1 ∪ Bad2 := by
      intro v hv; obtain ⟨hvH, hvsyn⟩ := f5 hv; have u6 : ∀ i, v i ∈ H := zM.mp hvH
      by_cases hinj : f9 v
      · by_cases hdisj : ∀ i, v i ∉ W'
        · exact fQ _ (fQ _
            (f6 ⟨f8 _, hinj, u6, hdisj, hvsyn⟩))
        · have hex : ∃ i, v i ∈ W' := by
            by_contra hno; exact hdisj (fun i hi => hno ⟨i, hi⟩)
          exact fR _
            (f6 ⟨f8 _, hinj, hex, hvsyn⟩)
      · exact fQ _ (fR _
          (f6 ⟨f8 _, hinj, hvsyn⟩))
    have v3 : 2 ^ (r * (A0 - e) - A0) ≤ All.card := z0P (by omega) (by omega) hexp le_rfl
        (by have : A0 ≤ (A0 + kEnd + 2) ^ 2 :=
          Nat.le_trans (by omega) (Nat.le_self_pow (by omega) _)
            change (e + 2) * (2 * L) + A0 ≤ r; omega) τ hτ0
    have hB1 : Bad1.card ≤ (A0 + 1) ^ (A0 + 1) * Nat.factorial e * (2 ^ r) ^ (A0 - e - 1) :=
      z0Q (by omega) hr1 h8 τ
    have hB2 : Bad2.card ≤ A0 * W'.card * Nat.factorial e * (2 ^ r) ^ (A0 - e - 1) := by
      have v7 : Bad2 ⊆ (univ : Finset (Fin A0)).biUnion (fun i₀ =>
          W'.biUnion (fun z => univ.filter (fun v : Fin A0 → F =>
            f9 v ∧ v i₀ = z ∧ z0 e v = τ))) := by
        intro v hv; obtain ⟨hinj, ⟨i₀, hi₀⟩, hvsyn⟩ := (f5 hv).2
        exact mem_biUnion.mpr ⟨i₀, f8 _, mem_biUnion.mpr ⟨v i₀, hi₀, f6 ⟨f8 _, hinj, rfl, hvsyn⟩⟩⟩
      have h9 : ∀ (i₀ : Fin A0) (z : F), (univ.filter (fun v : Fin A0 → F =>
            f9 v ∧ v i₀ = z ∧ z0 e v = τ)).card ≤
            Nat.factorial e * (2 ^ r) ^ (A0 - e - 1) := by
        intro i₀ z; set M : ℕ := A0 - 1
        have hM : M + 1 = A0 := by omega
        let i' : Fin (M + 1) := finCongr hM.symm i₀
        have hfb : (univ.filter (fun v : Fin A0 → F => f9 v ∧ v i₀ = z ∧ z0 e v = τ)).card ≤
            (univ.filter (fun w : Fin M → F => f9 w ∧
                z0 e w = τ + fun l => z ^ (2 * l.1 + 1))).card := by
          refine fA
            (fun v => Fin.removeNth i' (v ∘ finCongr hM)) ?_ ?_
          · intro v hv; obtain ⟨hinj, hvi, hvsyn⟩ := (f5 hv).2
            refine f6 ⟨f8 _, ?_, ?_⟩
            · intro a b hab; have u7 : f9 (v ∘ finCongr hM) := hinj.comp (finCongr hM).injective
              exact (i'.succAbove_right_injective) (u7 hab)
            · ext l
              have u8 := Fin.sum_univ_succAbove (fun j : Fin (M + 1) =>
                (v (finCongr hM j)) ^ (2 * l.1 + 1)) i'
              have htot : (∑ j : Fin (M + 1), (v (finCongr hM j)) ^ (2 * l.1 + 1)) = τ l := by
                rw [Equiv.sum_comp (finCongr hM) (fun k => v k ^ (2 * l.1 + 1))]
                exact congrFun hvsyn l
              have v8 : v (finCongr hM i') = z := (by simp [i', hvi]); rw [htot, v8] at u8
              simp only [z0, Fin.removeNth, Function.comp_apply, Pi.add_apply]
              rw [u8, add_comm (z ^ _), add_assoc, zC2, add_zero]
          · intro v₁ h₁ v₂ h₂ heq
            have hv1 : v₁ (finCongr hM i') = z := by simp [i', (f5 h₁).2.2.1]
            have hv2 : v₂ (finCongr hM i') = z := (by simp [i', (f5 h₂).2.2.1]); ext j
            set j' : Fin (M + 1) := finCongr hM.symm j
            have hj : j = finCongr hM j' := (by simp [j']); rw [hj]
            by_cases hji : j' = i'
            · rw [hji, hv1, hv2]
            · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hji; rw [← ha]; exact congrFun heq a
        calc _ ≤ _ := hfb
          _ ≤ Nat.factorial e * Fintype.card F ^ (M - e) := ze (N := M) _
          _ = Nat.factorial e * (2 ^ r) ^ (A0 - e - 1) := by
            rw [hq, show M - e = A0 - e - 1 by omega]
      calc Bad2.card ≤ ∑ i₀ : Fin A0, ∑ z ∈ W', (univ.filter (fun v : Fin A0 → F =>
                f9 v ∧ v i₀ = z ∧ z0 e v = τ)).card :=
            (card_le_card v7).trans ((card_biUnion_le).trans
              (sum_le_sum (fun _ _ => card_biUnion_le)))
        _ ≤ ∑ _i₀ : Fin A0, ∑ _z ∈ W', (Nat.factorial e * (2 ^ r) ^ (A0 - e - 1)) :=
            sum_le_sum (fun i₀ _ => sum_le_sum (fun z _ => h9 i₀ z))
        _ = A0 * W'.card * Nat.factorial e * (2 ^ r) ^ (A0 - e - 1) := by simp [mul_assoc]
    have h6 : Nat.factorial e ≤ (A0 + 1) ^ e := by
      have h1 : Nat.factorial e ≤ e ^ e := Nat.factorial_le_pow e
      exact h1.trans (Nat.pow_le_pow_left (by omega) e)
    have h4 : A0 + 1 ≤ 2 ^ (A0 + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    have h0 : (A0 + 1) ^ (A0 + 1) * Nat.factorial e ≤ 2 ^ (2 * (A0 + 1) ^ 2) := by
      calc (A0 + 1) ^ (A0 + 1) * Nat.factorial e
          ≤ (A0 + 1) ^ (A0 + 1) * (A0 + 1) ^ e := zL _ h6
        _ = (A0 + 1) ^ (A0 + 1 + e) := (pow_add _ _ _).symm
        _ ≤ (2 ^ (A0 + 1)) ^ (A0 + 1 + e) := Nat.pow_le_pow_left h4 _
        _ = 2 ^ ((A0 + 1) * (A0 + 1 + e)) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ (2 * (A0 + 1) ^ 2) := zQ (by omega) (by nlinarith)
    have w4 : Bad1.card + Bad2.card ≤ 2 ^ (r * (A0 - e) - A0 - 1) := by
      have h7 : A0 * W'.card * Nat.factorial e ≤ 2 ^ (2 * (A0 + 1) ^ 2 + (W.card + kEnd)) := by
        have u0 : W'.card ≤ 2 ^ (W.card + kEnd) := hW'.trans (Nat.le_of_lt Nat.lt_two_pow_self)
        have u1 : A0 * Nat.factorial e ≤ 2 ^ (2 * (A0 + 1) ^ 2) := by
          calc A0 * Nat.factorial e ≤ (A0 + 1) ^ (A0 + 1) * Nat.factorial e := zR _ (by
                  calc A0 ≤ A0 + 1 := by omega
                    _ = (A0 + 1) ^ 1 := (pow_one _).symm
                    _ ≤ (A0 + 1) ^ (A0 + 1) := zQ (by omega) (by omega))
            _ ≤ 2 ^ (2 * (A0 + 1) ^ 2) := h0
        calc A0 * W'.card * Nat.factorial e = (A0 * Nat.factorial e) * W'.card := by ring
          _ ≤ 2 ^ (2 * (A0 + 1) ^ 2) * 2 ^ (W.card + kEnd) := fK u1 u0
          _ = 2 ^ (2 * (A0 + 1) ^ 2 + (W.card + kEnd)) := (pow_add _ _ _).symm
      have u9 : (A0 + 1) ^ (A0 + 1) * Nat.factorial e +
          A0 * W'.card * Nat.factorial e ≤ 2 ^ (r - A0 - 1) := by
        set E : ℕ := 2 * (A0 + 1) ^ 2 + (W.card + kEnd)
        have h1 : (A0 + 1) ^ (A0 + 1) * Nat.factorial e ≤ 2 ^ E :=
          h0.trans (zQ (by omega) (by omega))
        have hEr : E + 1 ≤ r - A0 - 1 := by dsimp only [E]; omega
        calc _ ≤ 2 ^ E + 2 ^ E := add_le_add h1 h7
          _ = 2 ^ (E + 1) := by rw [← two_mul, ← pow_succ']
          _ ≤ 2 ^ (r - A0 - 1) := zQ (by omega) hEr
      have w5 : A0 + 1 ≤ r := by omega
      calc Bad1.card + Bad2.card
          ≤ ((A0 + 1) ^ (A0 + 1) * Nat.factorial e + A0 * W'.card * Nat.factorial e) *
              (2 ^ r) ^ (A0 - e - 1) := by rw [add_mul]; exact add_le_add hB1 hB2
        _ ≤ 2 ^ (r - A0 - 1) * 2 ^ (r * (A0 - e - 1)) := by
            rw [← pow_mul]; exact fK u9 le_rfl
        _ = 2 ^ (r * (A0 - e) - A0 - 1) := by
            rw [← pow_add]; congr 1
            have : 2 ≤ A0 - e := by omega
            have w6 : r * (A0 - e - 1) + r = r * (A0 - e) := by
              rw [← Nat.mul_succ]; exact congrArg (r * ·) (by omega)
            omega
    have htot : All.card ≤ Good.card + Bad1.card + Bad2.card := by
      calc All.card ≤ (Good ∪ Bad1 ∪ Bad2).card := card_le_card v6
        _ ≤ (Good ∪ Bad1).card + Bad2.card := card_union_le _ _
        _ ≤ Good.card + Bad1.card + Bad2.card := Nat.add_le_add_right (card_union_le _ _) _
    have v4 : 2 ^ (r * (A0 - e) - A0) = 2 * 2 ^ (r * (A0 - e) - A0 - 1) := by
      have w7 : 1 ≤ r * (A0 - e) - A0 := by
        have h2 : 2 ≤ A0 - e := by omega
        have : A0 + 1 ≤ r * 2 := (by nlinarith); have : r * 2 ≤ r * (A0 - e) := zL r h2; omega
      have v9 : r * (A0 - e) - A0 = (r * (A0 - e) - A0 - 1) + 1 := by omega
      conv_lhs => rw [v9]
      exact pow_succ' 2 _
    linarith
  let GoodT := univ.filter (fun t : Fin kEnd → F => f9 t ∧ (∀ j, t j ∈ H1) ∧ (∀ j, t j ∉ W))
  have u2 : (2 ^ (r - 3)) ^ kEnd ≤ GoodT.card := by
    have w0 : ∀ k : ℕ, k ≤ kEnd → (2 ^ (r - 3)) ^ k ≤ (univ.filter (fun t : Fin k → F =>
          f9 t ∧ (∀ j, t j ∈ H1) ∧ (∀ j, t j ∉ W))).card := by
      intro k hk
      induction k with
      | zero =>
        have : (univ.filter (fun t : Fin 0 → F =>
          f9 t ∧ (∀ j, t j ∈ H1) ∧ (∀ j, t j ∉ W))).Nonempty :=
          ⟨Fin.elim0, f6
            ⟨f8 _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
        exact card_pos.mpr this
      | succ k' ih =>
        have ih' := ih (by omega)
        let Prev := univ.filter (fun t : Fin k' → F => f9 t ∧ (∀ j, t j ∈ H1) ∧ (∀ j, t j ∉ W))
        have v0 : ∑ t ∈ Prev, ((H1 \ W) \ univ.image t).card ≤
            (univ.filter (fun t : Fin (k' + 1) → F =>
              f9 t ∧ (∀ j, t j ∈ H1) ∧ (∀ j, t j ∉ W))).card := by
          rw [← card_sigma]
          refine fA (fun p => Fin.snoc p.1 p.2) ?_ ?_
          · rintro ⟨t, x⟩ hp; dsimp only
            obtain ⟨ht, hx⟩ := mem_sigma.mp hp; obtain ⟨htinj, h3, htW⟩ := (f5 ht).2
            obtain ⟨hxHW, hxnot⟩ := mem_sdiff.mp hx; obtain ⟨hxH1, hxW⟩ := mem_sdiff.mp hxHW
            have hne : ∀ j : Fin k', t j ≠ x := fun j h => hxnot (h ▸ fC t (f8 j))
            refine f6 ⟨f8 _, ?_, ?_, ?_⟩
            · intro a b; refine Fin.lastCases ?_ (fun ia => ?_) a
              · refine Fin.lastCases (fun _ => rfl) (fun ib h => ?_) b
                rw [Fin.snoc_last, Fin.snoc_castSucc] at h; exact False.elim (hne ib h.symm)
              · refine Fin.lastCases (fun h => ?_) (fun ib h => ?_) b
                · rw [Fin.snoc_castSucc, Fin.snoc_last] at h; exact False.elim (hne ia h)
                · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h
                  exact congrArg Fin.castSucc (htinj h)
            · intro j; exact Fin.lastCases (by simpa using hxH1) (fun i => by simpa using h3 i) j
            · intro j; exact Fin.lastCases (by simpa using hxW) (fun i => by simpa using htW i) j
          · intro ⟨t₁, x₁⟩ _ ⟨t₂, x₂⟩ _ heq
            have hx : x₁ = x₂ := by have := congrFun heq (Fin.last k'); simpa using this
            have ht : t₁ = t₂ := by ext j; have := congrFun heq j.castSucc; simpa using this
            exact Sigma.ext ht (heq_of_eq hx)
        have w1 : ∀ t ∈ Prev, 2 ^ (r - 3) ≤ ((H1 \ W) \ univ.image t).card := by
          intro t _
          have hc1 : H1.card - W.card - k' ≤ ((H1 \ W) \ univ.image t).card := by
            have a1 := le_card_sdiff W H1; have a2 := le_card_sdiff (univ.image t) (H1 \ W)
            have a3 : (univ.image t).card ≤ k' := card_image_le.trans (by simp); omega
          rw [hH1card] at hc1
          have v5 : 2 ^ (r - 3) ≤ 2 ^ (r - 2) - W.card - k' := by
            have h2 : 2 ^ (r - 2) = 2 * 2 ^ (r - 3) := by
              rw [show r - 2 = (r - 3) + 1 by omega, pow_succ']
            have hwk : W.card + k' ≤ 2 ^ (r - 3) :=
              (show W.card + k' ≤ r - 3 by omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
            omega
          omega
        calc (2 ^ (r - 3)) ^ (k' + 1) = (2 ^ (r - 3)) ^ k' * 2 ^ (r - 3) := pow_succ _ _
          _ ≤ Prev.card * 2 ^ (r - 3) := zR _ ih'
          _ = ∑ _t ∈ Prev, 2 ^ (r - 3) := by simp
          _ ≤ _ := (sum_le_sum w1).trans v0
    exact w0 kEnd le_rfl
  have v1 : ∑ t ∈ GoodT, (univ.filter (fun v : Fin A0 → F =>
      f9 v ∧ (∀ i, v i ∈ H) ∧ (∀ i, v i ∉ W ∪ univ.image t) ∧ z0 e v = σ + z0 e t)).card ≤
      (univ.filter (fun u : Fin A → F =>
        f9 u ∧ (∀ i, u i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → u i ∈ H1) ∧
          (∀ i, u i ∉ W) ∧ z0 e u = σ)).card := by
    rw [← card_sigma]
    refine fA
      (fun p => fun i => if h : i.1 < A0 then p.2 ⟨i.1, h⟩ else p.1 ⟨i.1 - A0, by omega⟩) ?_ ?_
    · rintro ⟨t, v⟩ hp; dsimp only
      obtain ⟨ht, hv⟩ := mem_sigma.mp hp; obtain ⟨htinj, h3, htW⟩ := (f5 ht).2
      obtain ⟨hvinj, hvH, hvWt, hvsyn⟩ := (f5 hv).2
      refine f6 ⟨f8 _, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; dsimp only at hab
        by_cases ha : a.1 < A0 <;> by_cases hb : b.1 < A0
        · rw [dif_pos ha, dif_pos hb] at hab
          have hij : (⟨a.1, ha⟩ : Fin A0) = ⟨b.1, hb⟩ := hvinj hab
          exact Fin.ext (congrArg (fun z : Fin A0 => z.1) hij)
        · rw [dif_pos ha, dif_neg hb] at hab
          have hm : t ⟨b.1 - A0, by omega⟩ ∈ univ.image t := fC t (f8 _)
          rw [← hab] at hm; exact False.elim (hvWt ⟨a.1, ha⟩ (fR _ hm))
        · rw [dif_neg ha, dif_pos hb] at hab
          have hm : t ⟨a.1 - A0, by omega⟩ ∈ univ.image t := fC t (f8 _)
          rw [hab] at hm; exact False.elim (hvWt ⟨b.1, hb⟩ (fR _ hm))
        · rw [dif_neg ha, dif_neg hb] at hab
          have hij : (⟨a.1 - A0, by omega⟩ : Fin kEnd) = ⟨b.1 - A0, by omega⟩ := htinj hab
          have w8 : a.1 - A0 = b.1 - A0 := congrArg Fin.val hij; exact Fin.ext (by omega)
      · intro i
        by_cases hi : i.1 < A0
        · simp only [dif_pos hi]; exact hvH _
        · simp only [dif_neg hi]; exact (f5 (h3 _)).1
      · intro i hi; simp only [dif_neg (show ¬ i.1 < A0 by omega)]; exact h3 _
      · intro i
        by_cases hi : i.1 < A0
        · simp only [dif_pos hi]; exact fun hm => hvWt _ (fQ _ hm)
        · simp only [dif_neg hi]; exact htW _
      · ext l; simp only [z0]
        let eqv : Fin A0 ⊕ Fin kEnd ≃ Fin (A0 + kEnd) := finSumFinEquiv
        rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
        have hs1 : (∑ i : Fin A0, (if h : (eqv (Sum.inl i)).1 < A0 then v ⟨_, h⟩
            else t ⟨_, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (eqv (Sum.inl i)).2⟩) ^
              (2 * l.1 + 1)) = z0 e v l := sum_congr rfl fun i _ => by
          have hi : (eqv (Sum.inl i)).1 = i.1 := Fin.val_castAdd kEnd i
          rw [dif_pos (show (eqv (Sum.inl i)).1 < A0 by omega)]
          exact congrArg (fun z => v z ^ _) (Fin.ext hi)
        have hs2 : (∑ j : Fin kEnd, (if h : (eqv (Sum.inr j)).1 < A0 then v ⟨_, h⟩
            else t ⟨_, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (eqv (Sum.inr j)).2⟩) ^
              (2 * l.1 + 1)) = z0 e t l := sum_congr rfl fun j _ => by
          have hj : (eqv (Sum.inr j)).1 = A0 + j.1 := Fin.val_natAdd A0 j
          rw [dif_neg (show ¬ (eqv (Sum.inr j)).1 < A0 by omega)]
          exact congrArg (fun z => t z ^ _) (Fin.ext (show (eqv (Sum.inr j)).1 - A0 = j.1 by omega))
        rw [hs1, hs2, congrFun hvsyn l, Pi.add_apply, add_assoc, zC2, add_zero]
    · intro ⟨t₁, v₁⟩ _ ⟨t₂, v₂⟩ _ heq
      have ht : t₁ = t₂ := by
        ext j; have := congrFun heq ⟨A0 + j.1, by omega⟩
        have w2 : ¬ A0 + j.1 < A0 := (by omega); simpa [dif_neg w2] using this
      have hv : v₁ = v₂ := by
        ext i; have := congrFun heq ⟨i.1, by omega⟩; simpa [dif_pos i.2] using this
      exact Sigma.ext ht (heq_of_eq hv)
  have v2 : ∀ t ∈ GoodT, z2 r ((σ + z0 e t) ⟨0, by omega⟩) = 0 := by
    intro t ht; have h3 := (f5 ht).2.2.1
    rw [Pi.add_apply, zj, hσ0, zero_add, z0]; simp only [mul_zero, zero_add, pow_one]; rw [zq]
    exact sum_eq_zero (fun j _ => (f5 (f5 (h3 j)).1).2)
  have hlb : (2 ^ (r - 3)) ^ kEnd * 2 ^ (r * (A0 - e) - A0 - 1) ≤ (univ.filter (fun u : Fin A → F =>
        f9 u ∧ (∀ i, u i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → u i ∈ H1) ∧
          (∀ i, u i ∉ W) ∧ z0 e u = σ)).card := by
    calc (2 ^ (r - 3)) ^ kEnd * 2 ^ (r * (A0 - e) - A0 - 1)
        ≤ GoodT.card * 2 ^ (r * (A0 - e) - A0 - 1) := zR _ u2
      _ = ∑ _t ∈ GoodT, 2 ^ (r * (A0 - e) - A0 - 1) := by simp
      _ ≤ _ := (sum_le_sum (fun t ht => u5 _
          ((card_union_le _ _).trans (Nat.add_le_add_left
            (card_image_le.trans (by simp)) _)) _ (v2 t ht))).trans v1
  refine Nat.div_le_of_le_mul ?_
  calc (2 ^ r) ^ (A - e) = 2 ^ (r * (A - e)) := (pow_mul 2 r (A - e)).symm
    _ ≤ 2 ^ (3 * A + 2) * ((2 ^ (r - 3)) ^ kEnd * 2 ^ (r * (A0 - e) - A0 - 1)) := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        refine zQ (by omega) ?_
        have hAe : r * (A - e) = r * (A0 - e) + r * kEnd := by
          rw [← Nat.mul_add]; exact congrArg (r * ·) (by omega)
        have h1 : (r - 3) * kEnd = r * kEnd - 3 * kEnd := Nat.sub_mul r 3 kEnd
        have h3k : 3 * kEnd ≤ r * kEnd := zR kEnd (by omega)
        have w9 : A0 + 1 ≤ r * (A0 - e) := (show A0 + 1 ≤ r * 2 by omega).trans (zL r (by omega))
        omega
    _ ≤ _ := zL _ hlb
private lemma zD {F : Type*} [CommRing F] [CharP F 2] {e : ℕ} (a : Fin e → F) :
    a + a = 0 := funext fun l => zC2 (a l)
private lemma zf {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (M : ℕ) (hmap : ∀ x ∈ S, f x ∈ T)
    (hfib : ∀ y ∈ T, (S.filter (fun x => f x = y)).card ≤ M) :
    S.card ≤ T.card * M := by
  calc S.card = ∑ y ∈ T, (S.filter (fun x => f x = y)).card :=
        (Finset.card_eq_sum_card_fiberwise hmap)
    _ ≤ ∑ _y ∈ T, M := sum_le_sum hfib
    _ = T.card * M := by simp
private def zb {α : Type*} {N : ℕ} (s : ℕ) (hs : s ≤ N) (u : Fin N → α) : Fin s → α :=
  fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩
private def zd {α : Type*} {N : ℕ} (s : ℕ) (hs : s ≤ N) (u : Fin N → α) : Fin (N - s) → α :=
  fun i => u ⟨s + i.1, by omega⟩
private def z5 {α : Type*} {M N : ℕ} (u : Fin M → α) (v : Fin N → α) : Fin (M + N) → α :=
  fun i => if h : i.1 < M then u ⟨i.1, h⟩ else v ⟨i.1 - M, by omega⟩
private lemma zv {α : Type*} {N : ℕ} {s : ℕ} (hs : s ≤ N)
    {u₁ u₂ : Fin N → α} (h₁ : zb s hs u₁ = zb s hs u₂)
    (h₂ : zd s hs u₁ = zd s hs u₂) : u₁ = u₂ := by
  ext i
  by_cases hi : i.1 < s
  · exact congrFun h₁ ⟨i.1, hi⟩
  · have := congrFun h₂ ⟨i.1 - s, by omega⟩
    simp only [zd, show s + (i.1 - s) = i.1 by omega] at this; exact this
private lemma zu {α : Type*} {M N : ℕ} {u₁ u₂ : Fin M → α} {v₁ v₂ : Fin N → α} :
    z5 u₁ v₁ = z5 u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h; refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · have := congrFun h ⟨i.1, by omega⟩; simpa [z5, dif_pos i.2] using this
    · have := congrFun h ⟨M + j.1, by omega⟩
      have hn : ¬ M + j.1 < M := (by omega); simpa [z5, dif_neg hn] using this
  · rintro ⟨rfl, rfl⟩; rfl
private lemma zI {α : Type*} {N s : ℕ} (hs : s ≤ N) {u : Fin N → α}
    (hu : f9 u) : f9 (zb s hs u) :=
  fun _ _ hab => Fin.ext (Fin.mk.inj (hu hab))
private lemma z00 {α : Type*} {N s : ℕ} (hs : s ≤ N) {u : Fin N → α}
    (hu : f9 u) : f9 (zd s hs u) :=
  fun _ _ hab => Fin.ext (Nat.add_left_cancel (Fin.mk.inj (hu hab)))
private lemma zk {α : Type*} {M N : ℕ} {u : Fin M → α} {v : Fin N → α}
    (hu : f9 u) (hv : f9 v)
    (hdisj : ∀ i j, u i ≠ v j) : f9 (z5 u v) := by
  intro a b hab
  by_cases ha : a.1 < M <;> by_cases hb : b.1 < M
  · simp only [z5, dif_pos ha, dif_pos hb] at hab; exact Fin.ext (Fin.mk.inj (hu hab))
  · simp only [z5, dif_pos ha, dif_neg hb] at hab; exact False.elim (hdisj _ _ hab)
  · simp only [z5, dif_neg ha, dif_pos hb] at hab; exact False.elim (hdisj _ _ hab.symm)
  · simp only [z5, dif_neg ha, dif_neg hb] at hab
    have hv' : a.1 - M = b.1 - M := Fin.mk.inj (hv hab); exact Fin.ext (by omega)
private lemma zp {F : Type*} [Field F] {e M N : ℕ}
    (u : Fin M → F) (v : Fin N → F) :
    z0 e (z5 u v) = z0 e u + z0 e v := by
  ext l; simp only [z0, Pi.add_apply]
  let eqv : Fin M ⊕ Fin N ≃ Fin (M + N) := finSumFinEquiv
  rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]; congr 1
  · refine sum_congr rfl (fun i _ => ?_)
    have hi : (eqv (Sum.inl i)).1 = i.1 := Fin.val_castAdd N i; simp [z5, hi, i.2]
  · refine sum_congr rfl (fun j _ => ?_)
    have hj : (eqv (Sum.inr j)).1 = M + j.1 := Fin.val_natAdd M j; simp [z5, hj]
private lemma zV {F : Type*} [Field F] {e N s : ℕ} (hs : s ≤ N)
    (u : Fin N → F) :
    z0 e (zb s hs u) + z0 e (zd s hs u) = z0 e u := by
  rw [← zp (e := e) (zb s hs u) (zd s hs u)]; ext l; simp only [z0]
  let eqv : Fin (s + (N - s)) ≃ Fin N := finCongr (by omega)
  rw [← Equiv.sum_comp eqv]; refine sum_congr rfl (fun i _ => ?_); have h0 : (eqv i).1 = i.1 := rfl
  by_cases hi : i.1 < s
  · rw [z5, dif_pos hi, zb]; rfl
  · rw [z5, dif_neg hi, zd]; congr 2; exact Fin.ext (by dsimp [eqv]; omega)
private def z7 {F : Type*} [Field F] (e : ℕ) {N : ℕ} (g : Fin N → F) (b : ℕ) : Fin e → F :=
  fun l => ∑ i ∈ univ.filter (fun i : Fin N => i.1 < b), g i ^ (2 * l.1 + 1)
private def zn {F : Type*} [Field F] (e : ℕ) {N : ℕ} (g : Fin N → F) (b : ℕ) : Fin e → F :=
  fun l => ∑ i ∈ univ.filter (fun i : Fin N => b ≤ i.1), g i ^ (2 * l.1 + 1)
private lemma z0a {F : Type*} [Field F] (e : ℕ) {N : ℕ}
    (g : Fin N → F) (b : ℕ) :
    z7 e g b + zn e g b = z0 e g := by
  ext l; simp only [Pi.add_apply, z7, zn, z0]
  have heq : univ.filter (fun i : Fin N => b ≤ i.1) =
      univ.filter (fun i : Fin N => ¬ i.1 < b) := by ext i; simp
  rw [heq, Finset.sum_filter_add_sum_filter_not]
private lemma z0g {F : Type*} [Field F] [CharP F 2] {e N : ℕ}
    (g : Fin N → F) (hg : z0 e g = 0) (b : ℕ) :
    z7 e g b = zn e g b := by
  ext l; have h := congrFun (z0a e g b) l; rw [hg] at h; exact CharTwo.add_eq_zero.mp h
private lemma zO {F : Type*} [Field F] {e N : ℕ} (g : Fin N → F)
    {b : ℕ} (hb : b ≤ N) :
    z7 e g b = z0 e (zb b hb g) := by
  ext l; simp only [z7, z0, zb]
  refine (sum_nbij (fun i : Fin b => (⟨i.1, Nat.lt_of_lt_of_le i.2 hb⟩ : Fin N))
    (fun i _ => f6 ⟨f8 _, i.2⟩) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun i hi => ⟨⟨i.1, (f5 hi).2⟩, f8 _, rfl⟩) (fun _ _ => rfl)).symm
private lemma z0n {F : Type*} [Field F] {e N : ℕ} (g : Fin N → F)
    {b : ℕ} (hb : b ≤ N) :
    zn e g b = z0 e (zd b hb g) := by
  ext l; simp only [zn, z0, zd]
  refine (sum_nbij (fun i : Fin (N - b) => (⟨b + i.1, by omega⟩ : Fin N))
    (fun i _ => f6 ⟨f8 _, Nat.le_add_right b i.1⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
    (fun i hi => by
      have hbi : b ≤ i.1 := (f5 hi).2; exact ⟨⟨i.1 - b, by omega⟩, f8 _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ => rfl)).symm
private lemma zG {F : Type*} [Field F] {e M N : ℕ}
    (u : Fin M → F) (v : Fin N → F) {b : ℕ} (hb : b ≤ M) :
    z7 e (z5 u v) b = z7 e u b := by
  rw [zO _ (by omega), zO _ hb]; congr 1; ext i; simp [zb, z5, dif_pos (Nat.lt_of_lt_of_le i.2 hb)]
private lemma z0c {F : Type*} [Field F] {e M N : ℕ}
    (u : Fin M → F) (v : Fin N → F) {b : ℕ} (hb : M ≤ b) :
    z7 e (z5 u v) b = z0 e u + z7 e v (b - M) := by
  ext l; simp only [z7, z0, Pi.add_apply]
  have h0 : univ.filter (fun i : Fin (M + N) => i.1 < b) =
      univ.filter (fun i : Fin (M + N) => i.1 < M) ∪
      univ.filter (fun i : Fin (M + N) => M ≤ i.1 ∧ i.1 < b) := by
    ext i; simp only [f4, f8, true_and, mem_union]; omega
  have h3 : Disjoint
      (univ.filter (fun i : Fin (M + N) => i.1 < M))
      (univ.filter (fun i : Fin (M + N) => M ≤ i.1 ∧ i.1 < b)) :=
    disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  rw [h0, sum_union h3]; congr 1
  · refine (sum_nbij (fun i : Fin M => (⟨i.1, by omega⟩ : Fin (M + N)))
      (fun i _ => f6 ⟨f8 _, i.2⟩)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun i hi => ⟨⟨i.1, (f5 hi).2⟩, f8 _, rfl⟩)
      (fun i _ => by simp [z5])).symm
  · refine (sum_nbij (fun j : Fin N => (⟨M + j.1, by omega⟩ : Fin (M + N)))
      (fun j hj => by
        have hjb : j.1 < b - M := (f5 hj).2; exact f6 ⟨f8 _, by dsimp; omega, by dsimp; omega⟩)
      (fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
      (fun i hi => by
        obtain ⟨h1, h2⟩ : M ≤ i.1 ∧ i.1 < b := (f5 hi).2
        exact ⟨⟨i.1 - M, by omega⟩, f6 ⟨f8 _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun j _ => by dsimp only [z5]; rw [dif_neg (by omega)]; simp)).symm
private lemma zC {F : Type*} [Field F] {e M N : ℕ}
    (u : Fin M → F) (v : Fin N → F) {b : ℕ} (hb : M ≤ b) :
    zn e (z5 u v) b = zn e v (b - M) := by
  ext l; simp only [zn]
  refine (sum_nbij (fun j : Fin N => (⟨M + j.1, by omega⟩ : Fin (M + N)))
    (fun j hj => by
      have hjb : b - M ≤ j.1 := (f5 hj).2; exact f6 ⟨f8 _, by dsimp; omega⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
    (fun i hi => by
      have hbi : b ≤ i.1 := (f5 hi).2
      exact ⟨⟨i.1 - M, by omega⟩, f6 ⟨f8 _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    (fun j _ => by dsimp only [z5]; rw [dif_neg (by omega)]; simp)).symm
private def zc {F : Type*} {e A : ℕ}
    (y : Fin (e + 1) → F) (Z : Fin (A + 1) → F) (p : Fin (e + A) → F) (u : Fin A → F) :
    Fin (3 * A + 2 * e + 2) → F :=
  (z5 (z5 y Z) (z5 p u)) ∘ finCongr (by omega)
private def zi {F : Type*} {e A : ℕ}
    (y y' : Fin (e + 1) → F) (V u' u : Fin A → F) :
    Fin (3 * A + 2 * e + 2) → F :=
  (z5 (z5 y y') (z5 V (z5 u' u))) ∘ finCongr (by omega)
private lemma z02 {F : Type*} [Field F] {e M N : ℕ} (h : M = N)
    (g : Fin N → F) : z0 e (g ∘ finCongr h) = z0 e g := by
  subst h; rfl
private lemma zS {F : Type*} [Field F] {e M N : ℕ} (h : M = N)
    (g : Fin N → F) (b : ℕ) : z7 e (g ∘ finCongr h) b = z7 e g b := by
  subst h; rfl
private lemma z0h {F : Type*} [Field F] {e M N : ℕ} (h : M = N)
    (g : Fin N → F) (b : ℕ) : zn e (g ∘ finCongr h) b = zn e g b := by
  subst h; rfl
private lemma z0f {F : Type*} [Fintype F] [DecidableEq F]
    {r k k0 : ℕ} (H0 H W : Finset F) (hsub : H0 ⊆ H)
    (hH0 : 2 ^ (r - 2) ≤ H0.card) (hr : W.card + k + 3 ≤ r) : (2 ^ (r - 3)) ^ k ≤
      (univ.filter (fun t : Fin k → F => f9 t ∧ (∀ j, t j ∈ H) ∧
          (∀ j : Fin k, j.1 < k0 → t j ∈ H0) ∧ (∀ j, t j ∉ W))).card := by
  have hH : 2 ^ (r - 2) ≤ H.card := hH0.trans (card_le_card hsub)
  induction k with
  | zero =>
    have hne : (univ.filter (fun t : Fin 0 → F => f9 t ∧ (∀ j, t j ∈ H) ∧
          (∀ j : Fin 0, j.1 < k0 → t j ∈ H0) ∧ (∀ j, t j ∉ W))).Nonempty :=
      ⟨Fin.elim0, f6 ⟨f8 _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    simpa using card_pos.mpr hne
  | succ k' ih =>
    have ih' := ih (by omega)
    let Prev := univ.filter (fun t : Fin k' → F =>
      f9 t ∧ (∀ j, t j ∈ H) ∧ (∀ j : Fin k', j.1 < k0 → t j ∈ H0) ∧ (∀ j, t j ∉ W))
    let Pool : Finset F := if k' < k0 then H0 else H
    have h3 : 2 ^ (r - 2) ≤ Pool.card := by dsimp only [Pool]; split_ifs <;> assumption
    have h0 : Pool ⊆ H := by
      dsimp only [Pool]; split_ifs
      · exact hsub
      · exact Finset.Subset.refl H
    have h1 : ∑ t ∈ Prev, ((Pool \ W) \ univ.image t).card ≤
        (univ.filter (fun t : Fin (k' + 1) → F => f9 t ∧ (∀ j, t j ∈ H) ∧
            (∀ j : Fin (k' + 1), j.1 < k0 → t j ∈ H0) ∧ (∀ j, t j ∉ W))).card := by
      rw [← card_sigma]
      refine fA (fun q => Fin.snoc q.1 q.2) ?_ ?_
      · rintro ⟨t, x⟩ hq; dsimp only
        obtain ⟨ht, hx⟩ := mem_sigma.mp hq; obtain ⟨htinj, htH, htH0, htW⟩ := (f5 ht).2
        obtain ⟨hxPW, hxnot⟩ := mem_sdiff.mp hx; obtain ⟨hxP, hxW⟩ := mem_sdiff.mp hxPW
        have hne : ∀ j : Fin k', t j ≠ x := fun j h => hxnot (h ▸ fC t (f8 j))
        refine f6 ⟨f8 _, ?_, ?_, ?_, ?_⟩
        · intro a b; refine Fin.lastCases ?_ (fun ia => ?_) a
          · refine Fin.lastCases (fun _ => rfl) (fun ib h => ?_) b
            rw [Fin.snoc_last, Fin.snoc_castSucc] at h; exact False.elim (hne ib h.symm)
          · refine Fin.lastCases (fun h => ?_) (fun ib h => ?_) b
            · rw [Fin.snoc_castSucc, Fin.snoc_last] at h; exact False.elim (hne ia h)
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (htinj h)
        · intro j; exact Fin.lastCases (by simpa using h0 hxP) (fun i => by simpa using htH i) j
        · intro j; refine Fin.lastCases (fun hlast => ?_) (fun i hcs => ?_) j
          · rw [Fin.snoc_last]; have hk0 : k' < k0 := hlast; simpa [Pool, if_pos hk0] using hxP
          · rw [Fin.snoc_castSucc]; exact htH0 i hcs
        · intro j; exact Fin.lastCases (by simpa using hxW) (fun i => by simpa using htW i) j
      · rintro ⟨t₁, x₁⟩ _ ⟨t₂, x₂⟩ _ heq
        have hx : x₁ = x₂ := by simpa using congrFun heq (Fin.last k')
        have ht : t₁ = t₂ := funext fun j => by simpa using congrFun heq j.castSucc
        exact Sigma.ext ht (heq_of_eq hx)
    have h4 : ∀ t ∈ Prev, 2 ^ (r - 3) ≤ ((Pool \ W) \ univ.image t).card := by
      intro t _; have a1 := le_card_sdiff W Pool; have a2 := le_card_sdiff (univ.image t) (Pool \ W)
      have a3 : (univ.image t).card ≤ k' := card_image_le.trans (by simp)
      have h2 : 2 ^ (r - 2) = 2 * 2 ^ (r - 3) := by
        rw [show r - 2 = (r - 3) + 1 by omega, pow_succ']
      have hwk : W.card + k' ≤ 2 ^ (r - 3) :=
        (show W.card + k' ≤ r - 3 by omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
      omega
    calc (2 ^ (r - 3)) ^ (k' + 1) = (2 ^ (r - 3)) ^ k' * 2 ^ (r - 3) := pow_succ _ _
      _ ≤ Prev.card * 2 ^ (r - 3) := zR _ ih'
      _ = ∑ _t ∈ Prev, 2 ^ (r - 3) := by simp
      _ ≤ _ := (sum_le_sum h4).trans h1
private lemma z0v {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {e A s : ℕ} (hA : 2 * e ≤ A) (hs : s ≤ A) (σ τ : Fin e → F) :
    (univ.filter (fun t : (Fin (e + A) → F) × (Fin A → F) =>
      f9 t.1 ∧ f9 t.2 ∧ z0 e t.2 = σ + z0 e t.1 ∧ z0 e (zd s hs t.2) = τ)).card ≤
      e.factorial ^ 2 * Fintype.card F ^ (2 * A - min e (A - s)) := by
  let q := Fintype.card F; have hq1 : 1 ≤ q := Fintype.card_pos
  let S := univ.filter (fun t : (Fin (e + A) → F) × (Fin A → F) =>
    f9 t.1 ∧ f9 t.2 ∧ z0 e t.2 = σ + z0 e t.1 ∧ z0 e (zd s hs t.2) = τ)
  let UR := univ.filter (fun r : Fin (A - s) → F => f9 r ∧ z0 e r = τ)
  have hUR : UR.card ≤ e.factorial * q ^ ((A - s) - e) := ze τ
  by_cases hte : A - s ≤ e
  · have h1 : S.card ≤ q ^ (e + A) * (UR.card * (e.factorial * q ^ (s - e))) := by
      rw [show q ^ (e + A) = (univ : Finset (Fin (e + A) → F)).card by simp [q]]
      refine zf S univ Prod.fst _ (fun _ _ => f8 _) (fun p₀ _ => ?_)
      let UL := univ.filter (fun l : Fin s → F => f9 l ∧ z0 e l = σ + z0 e p₀ + τ)
      refine (fA
        (fun t => (zd s hs t.2, zb s hs t.2)) (fun ⟨p, u⟩ ht => by
          obtain ⟨htS, hp⟩ := f5 ht; dsimp only at hp; subst hp
          obtain ⟨_, hu, hsu, hr⟩ := (f5 htS).2; have hsp := zV (e := e) hs u; rw [hr, hsu] at hsp
          exact mem_product.mpr
            ⟨f6 ⟨f8 _, z00 hs hu, hr⟩, f6 ⟨f8 _, zI hs hu, by rw [← hsp, add_assoc, zD, add_zero]⟩⟩)
        (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 he => by
          obtain ⟨e1, e2⟩ := (Prod.mk.injEq _ _ _ _).mp he
          exact Prod.ext ((f5 h1).2.trans (f5 h2).2.symm)
            (zv hs e2 e1))).trans
        ((card_product UR UL).le.trans (zL _ (ze _)))
    calc S.card ≤ q ^ (e + A) * ((e.factorial * q ^ ((A - s) - e)) * (e.factorial * q ^ (s - e))) :=
          h1.trans (zL _ (zR _ hUR))
      _ = e.factorial ^ 2 * q ^ ((e + A) + ((A - s) - e) + (s - e)) := by
        simp only [sq, pow_add]; ring
      _ ≤ e.factorial ^ 2 * q ^ (2 * A - min e (A - s)) := zL _ (zQ hq1 (by omega))
  · have h1 : S.card ≤ ((univ : Finset (Fin s → F)) ×ˢ UR).card *
        (e.factorial * q ^ ((e + A) - e)) :=
      zf S _ (fun t => (zb s hs t.2, zd s hs t.2)) _
        (fun t ht => by
          obtain ⟨_, hu, _, hr⟩ := (f5 ht).2
          exact mem_product.mpr ⟨f8 _, f6 ⟨f8 _, z00 hs hu, hr⟩⟩)
        (fun ⟨l₀, r₀⟩ _ => (fA Prod.fst (fun ⟨p, u⟩ ht => by
          obtain ⟨htS, he⟩ := f5 ht; obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq _ _ _ _).mp he
          obtain ⟨hp, _, hsu, _⟩ := (f5 htS).2
          refine f6 ⟨f8 _, hp, ?_⟩
          dsimp only at hp hsu ⊢
          rw [zV hs u, hsu, ← add_assoc, zD, zero_add])
          (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 hp => by
            have ep := (Prod.mk.injEq _ _ _ _).mp
              ((f5 h1).2.trans (f5 h2).2.symm)
            exact Prod.ext hp (zv hs ep.1 ep.2))).trans
          (ze (σ + (z0 e l₀ + z0 e r₀))))
    simp only [card_product, card_univ, Fintype.card_fun, fT] at h1
    calc S.card ≤ (q ^ s * (e.factorial * q ^ ((A - s) - e))) * (e.factorial * q ^ ((e + A) - e)) :=
          h1.trans (zR _ (zL _ hUR))
      _ = e.factorial ^ 2 * q ^ (s + ((A - s) - e) + ((e + A) - e)) := by
        simp only [sq, pow_add]; ring
      _ ≤ e.factorial ^ 2 * q ^ (2 * A - min e (A - s)) := zL _ (zQ hq1 (by omega))
private abbrev zX (F : Type*) (e A : ℕ) :=
  (Fin (e + 1) → F) × (Fin (e + 1) → F) × (Fin (e + A) → F) ×
    (Fin A → F) × (Fin A → F) × (Fin A → F)
private lemma z0A {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {e A bMin : ℕ} (hbMin1 : 1 ≤ bMin) (hbMine : bMin ≤ e) (hAe : 2 * e + 2 ≤ A)
    (Z1 : Fin (A + 1) → F) (b : ℕ) (hb1 : bMin ≤ b) (hb2 : b ≤ 3 * A + 2 * e + 2 - bMin)
    (τ : Fin e → F) : (univ.filter (fun x : (Fin (e + 1) → F) × (Fin (e + A) → F) × (Fin A → F) =>
      f9 x.1 ∧ f9 x.2.1 ∧ f9 x.2.2 ∧ (∀ i j, x.1 i ≠ x.2.1 j) ∧
        z0 e x.2.2 = z0 e x.1 + z0 e Z1 + z0 e x.2.1 ∧
        z7 e (zc x.1 Z1 x.2.1 x.2.2) b = τ)).card ≤
      e.factorial ^ 2 * Fintype.card F ^ (2 * A + e + 1 - bMin) := by
  set q := Fintype.card F; have hq1 : 1 ≤ q := Fintype.card_pos
  let S := univ.filter
    (fun x : (Fin (e + 1) → F) × (Fin (e + A) → F) × (Fin A → F) =>
      f9 x.1 ∧ f9 x.2.1 ∧ f9 x.2.2 ∧ (∀ i j, x.1 i ≠ x.2.1 j) ∧
        z0 e x.2.2 = z0 e x.1 + z0 e Z1 + z0 e x.2.1 ∧
        z7 e (zc x.1 Z1 x.2.1 x.2.2) b = τ)
  have h0 : ∀ (yp : (Fin (e + 1) → F) × (Fin (e + A) → F)),
      (S.filter (fun x => (x.1, x.2.1) = yp)).card ≤ e.factorial * q ^ (A - e) := by
    intro yp
    refine (fA (fun x => x.2.2) ?_ ?_).trans
      (ze (z0 e yp.1 + z0 e Z1 + z0 e yp.2))
    · rintro ⟨y, p, u⟩ hx; obtain ⟨hxS, hxy⟩ := f5 hx
      obtain ⟨_, _, hu, _, hsu, _⟩ := (f5 hxS).2; dsimp only at hxy; subst hxy
      exact f6 ⟨f8 _, hu, hsu⟩
    · rintro ⟨y₁, p₁, u₁⟩ h1 ⟨y₂, p₂, u₂⟩ h2 (hu : u₁ = u₂)
      have ep := (f5 h1).2.trans (f5 h2).2.symm
      dsimp only at ep; rw [Prod.mk.injEq] at ep; rw [ep.1, ep.2, hu]
  by_cases hcase1 : b ≤ e + 1
  · let T := univ.filter (fun yp : (Fin (e + 1) → F) × (Fin (e + A) → F) =>
      f9 yp.1 ∧ z0 e (zb b hcase1 yp.1) = τ)
    have hST : S.card ≤ T.card * (e.factorial * q ^ (A - e)) := by
      refine zf S T (fun x => (x.1, x.2.1)) _ ?_ (fun yp _ => h0 yp)
      rintro ⟨y, p, u⟩ hx; obtain ⟨hy, _, _, _, _, hpr⟩ := (f5 hx).2
      have hpr' : z0 e (zb b hcase1 y) = τ := by
        rw [← zO y hcase1, ← zG y Z1 hcase1, ← zG (z5 y Z1) (z5 p u) (by omega), ← zS _ _ b]
        exact hpr
      exact f6 ⟨f8 _, hy, hpr'⟩
    let Ys := univ.filter (fun yL : Fin b → F => f9 yL ∧ z0 e yL = τ)
    have hT : T.card ≤ (Ys.card * q ^ (e + 1 - b)) * q ^ (e + A) := by
      let Ty := univ.filter (fun y : Fin (e + 1) → F => f9 y ∧ z0 e (zb b hcase1 y) = τ)
      have hT1 : T.card ≤ Ty.card * q ^ (e + A) := by
        refine (zf T Ty Prod.fst (q ^ (e + A))
          (fun yp h => f6 ⟨f8 _, (f5 h).2⟩)
          (fun y _ => ?_))
        refine (fA Prod.snd (fun _ _ => f8 _) ?_).trans
          (by simp [q])
        rintro ⟨y₁, p₁⟩ h1 ⟨y₂, p₂⟩ h2 (hp : p₁ = p₂)
        have ey : y₁ = y₂ := (f5 h1).2.trans (f5 h2).2.symm; rw [ey, hp]
      have hTy : Ty.card ≤ Ys.card * q ^ (e + 1 - b) := by
        refine zf Ty Ys (zb b hcase1) (q ^ (e + 1 - b))
          (fun y h => f6 ⟨f8 _, zI hcase1 (f5 h).2.1, (f5 h).2.2⟩)
          (fun yL _ => ?_)
        refine (fA (zd b hcase1)
          (fun _ _ => f8 _) ?_).trans (by simp [q])
        intro y₁ h1 y₂ h2 hd
        exact zv hcase1
          ((f5 h1).2.trans (f5 h2).2.symm) hd
      exact hT1.trans (zR _ hTy)
    have hYs : Ys.card ≤ e.factorial * q ^ (b - e) := ze τ
    calc S.card ≤ ((e.factorial * q ^ (b - e)) * q ^ (e + 1 - b) * q ^ (e + A)) *
            (e.factorial * q ^ (A - e)) :=
          hST.trans (zR _ (hT.trans (zR _ (zR _ hYs))))
      _ = e.factorial ^ 2 * q ^ ((b - e) + (e + 1 - b) + (e + A) + (A - e)) := by
          simp only [sq, pow_add]; ring
      _ ≤ e.factorial ^ 2 * q ^ (2 * A + e + 1 - bMin) := zL _ (zQ hq1 (by omega))
  · by_cases hcase2 : b ≤ (e + 1) + (A + 1)
    · let σy := τ + z7 e Z1 (b - (e + 1))
      let T := univ.filter (fun yp : (Fin (e + 1) → F) × (Fin (e + A) → F) =>
        f9 yp.1 ∧ z0 e yp.1 = σy)
      have hST : S.card ≤ T.card * (e.factorial * q ^ (A - e)) := by
        refine zf S T (fun x => (x.1, x.2.1)) _ ?_ (fun yp _ => h0 yp)
        rintro ⟨y, p, u⟩ hx; obtain ⟨hy, _, _, _, _, hpr⟩ := (f5 hx).2
        have hpr' : z0 e y + z7 e Z1 (b - (e + 1)) = τ := by
          rw [← z0c y Z1 (by omega), ← zG (z5 y Z1) (z5 p u) hcase2, ← zS _ _ b]; exact hpr
        have hsy : z0 e y = σy := by dsimp only [σy]; rw [← hpr', add_assoc, zD, add_zero]
        exact f6 ⟨f8 _, hy, hsy⟩
      let Ty := univ.filter (fun y : Fin (e + 1) → F => f9 y ∧ z0 e y = σy)
      have hT : T.card ≤ Ty.card * q ^ (e + A) := by
        refine zf T Ty Prod.fst _
          (fun yp h => f6 ⟨f8 _, (f5 h).2⟩)
          (fun y _ => (fA Prod.snd (fun _ _ => f8 _)
            (fun a h1 c h2 hp => Prod.ext
              ((f5 h1).2.trans (f5 h2).2.symm) hp)).trans
            (by simp [q]))
      have hTy : Ty.card ≤ e.factorial * q ^ ((e + 1) - e) := ze σy
      calc S.card ≤ ((e.factorial * q ^ ((e + 1) - e)) * q ^ (e + A)) *
              (e.factorial * q ^ (A - e)) :=
            hST.trans (zR _ (hT.trans (zR _ hTy)))
        _ = e.factorial ^ 2 * q ^ (((e + 1) - e) + (e + A) + (A - e)) := by
            simp only [sq, pow_add]; ring
        _ ≤ e.factorial ^ 2 * q ^ (2 * A + e + 1 - bMin) := zL _ (zQ hq1 (by omega))
    · by_cases hcase3 : b ≤ (e + 1) + (A + 1) + (e + A)
      · set s := b - ((e + 1) + (A + 1))
        have hs : s ≤ e + A := by omega
        let σyp := τ + z0 e Z1
        let W := univ.filter (fun w : Fin ((e + 1) + s) → F => f9 w ∧ z0 e w = σyp)
        let T := univ.filter (fun yp : (Fin (e + 1) → F) × (Fin (e + A) → F) =>
          f9 (z5 yp.1 (zb s hs yp.2)) ∧ z0 e (z5 yp.1 (zb s hs yp.2)) = σyp)
        have hST : S.card ≤ T.card * (e.factorial * q ^ (A - e)) := by
          refine zf S T (fun x => (x.1, x.2.1)) _ ?_ (fun yp _ => h0 yp)
          rintro ⟨y, p, u⟩ hx; obtain ⟨hy, hp, _, hyp, _, hpr⟩ := (f5 hx).2
          have h3 : f9 (z5 y (zb s hs p)) := zk hy (zI hs hp) (fun i j => hyp i _)
          have hpr' : (z0 e y + z0 e Z1) + z0 e (zb s hs p) = τ := by
            rw [← zO p hs, ← zG p u hs, ← zp y Z1, ← z0c (z5 y Z1) (z5 p u) (by omega), ← zS _ _ b]
            exact hpr
          have hsw : z0 e (z5 y (zb s hs p)) = σyp := by
            rw [zp]; dsimp only [σyp]; rw [← hpr']; ext l; simp only [Pi.add_apply]
            have : z0 e Z1 l + z0 e Z1 l = 0 := zC2 _
            linear_combination -this
          exact f6 ⟨f8 _, h3, hsw⟩
        have hT : T.card ≤ W.card * q ^ (e + A - s) := by
          refine zf T W (fun yp => z5 yp.1 (zb s hs yp.2)) _
            (fun yp h => f6 ⟨f8 _, (f5 h).2⟩)
            (fun w _ => ?_)
          refine (fA (fun yp => zd s hs yp.2)
            (fun _ _ => f8 _) ?_).trans (by simp [q])
          rintro ⟨y₁, p₁⟩ h1 ⟨y₂, p₂⟩ h2 hd
          have hj := zu.mp
            ((f5 h1).2.trans (f5 h2).2.symm)
          exact Prod.ext hj.1 (zv hs hj.2 hd)
        have hW : W.card ≤ e.factorial * q ^ (((e + 1) + s) - e) := ze σyp
        calc S.card ≤ ((e.factorial * q ^ (((e + 1) + s) - e)) * q ^ (e + A - s)) *
                (e.factorial * q ^ (A - e)) :=
              hST.trans (zR _ (hT.trans (zR _ hW)))
          _ = e.factorial ^ 2 * q ^ ((((e + 1) + s) - e) + (e + A - s) + (A - e)) := by
              simp only [sq, pow_add]; ring
          _ ≤ e.factorial ^ 2 * q ^ (2 * A + e + 1 - bMin) := zL _ (zQ hq1 (by omega))
      · set s := b - ((e + 1) + (A + 1) + (e + A))
        have hs : s ≤ A := by omega
        have h4 : ∀ x ∈ S, z0 e (zd s hs x.2.2) = τ := by
          rintro ⟨y, p, u⟩ hx; obtain ⟨_, _, _, _, hsu, hpr⟩ := (f5 hx).2
          have hg0 : z0 e (zc y Z1 p u) = 0 := by
            simp only [zc, z02, zp, hsu]; ext l; simp only [Pi.add_apply, Pi.zero_apply]
            have c1 : z0 e y l + z0 e y l = 0 := zC2 _; have c2 : z0 e Z1 l + z0 e Z1 l = 0 := zC2 _
            have c3 : z0 e p l + z0 e p l = 0 := zC2 _
            linear_combination c1 + c2 + c3
          rw [z0g _ hg0 b, zc, z0h, zC _ _ (by omega), zC _ _ (by omega)] at hpr
          have h5 : b - ((e + 1) + (A + 1)) - (e + A) = s := (by omega); rw [h5, z0n u hs] at hpr
          exact hpr
        have h1 : S.card ≤ q ^ (e + 1) * (e.factorial ^ 2 * q ^ (2 * A - min e (A - s))) := by
          rw [show q ^ (e + 1) = (univ : Finset (Fin (e + 1) → F)).card by simp [q]]
          refine zf S univ Prod.fst _ (fun _ _ => f8 _)
            (fun y₀ _ => (fA Prod.snd (fun x hx => by
              obtain ⟨hxS, rfl⟩ := f5 hx; obtain ⟨_, hp, hu, _, hsu, _⟩ := (f5 hxS).2
              exact f6 ⟨f8 _, hp, hu, hsu, h4 x hxS⟩)
              (fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 he => Prod.ext
                ((f5 h1).2.trans (f5 h2).2.symm) he)).trans
              (z0v (by omega) hs (z0 e y₀ + z0 e Z1) τ))
        calc S.card ≤ q ^ (e + 1) * (e.factorial ^ 2 * q ^ (2 * A - min e (A - s))) := h1
          _ = e.factorial ^ 2 * q ^ ((e + 1) + (2 * A - min e (A - s))) := by rw [pow_add]; ring
          _ ≤ e.factorial ^ 2 * q ^ (2 * A + e + 1 - bMin) := zL _ (zQ hq1 (by omega))
private lemma z0U {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {e A bMin : ℕ} (hbMin1 : 1 ≤ bMin) (hbMine : bMin ≤ e) (hAe : 2 * e + 2 ≤ A)
    (Z1 Z2 : Fin (A + 1) → F) (b : ℕ) (hb1 : bMin ≤ b) (hb2 : b ≤ 3 * A + 2 * e + 2 - bMin)
    (τ : Fin e → F) : (univ.filter (fun x : zX F e A =>
      let (y, y', p, u, u', V) := x
      f9 y ∧ f9 y' ∧ f9 p ∧ f9 u ∧ f9 u' ∧ f9 V ∧
        (∀ i j, y i ≠ y' j) ∧ (∀ i j, y i ≠ V j) ∧ (∀ i j, y' i ≠ V j) ∧
        (∀ i j, y i ≠ u' j) ∧ (∀ i j, y' i ≠ u' j) ∧
        z0 e u = z0 e y + z0 e Z1 + z0 e p ∧
        z0 e u' = z0 e y' + z0 e Z2 + z0 e p ∧
        z0 e V = z0 e Z1 + z0 e Z2 ∧
        z7 e (zi y y' V u' u) b = τ)).card ≤
      e.factorial ^ 4 * Fintype.card F ^ (4 * A + 2 - bMin) := by
  set q := Fintype.card F; have hq1 : 1 ≤ q := Fintype.card_pos
  have hf1 : 1 ≤ e.factorial := Nat.factorial_pos e; let σZ := z0 e Z1 + z0 e Z2
  let Vs := univ.filter (fun V : Fin A → F => f9 V ∧ z0 e V = σZ)
  have hVs : Vs.card ≤ e.factorial * q ^ (A - e) := ze σZ
  let S := univ.filter (fun x : zX F e A =>
    let (y, y', p, u, u', V) := x
    f9 y ∧ f9 y' ∧ f9 p ∧ f9 u ∧ f9 u' ∧ f9 V ∧
      (∀ i j, y i ≠ y' j) ∧ (∀ i j, y i ≠ V j) ∧ (∀ i j, y' i ≠ V j) ∧
      (∀ i j, y i ≠ u' j) ∧ (∀ i j, y' i ≠ u' j) ∧
      z0 e u = z0 e y + z0 e Z1 + z0 e p ∧
      z0 e u' = z0 e y' + z0 e Z2 + z0 e p ∧
      z0 e V = z0 e Z1 + z0 e Z2 ∧
      z7 e (zi y y' V u' u) b = τ)
  have h5 : ∀ x ∈ S, z0 e (zi x.1 x.2.1 x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1) = 0 := by
    rintro ⟨y, y', p, u, u', V⟩ hx
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsu, hsu', hsV, _⟩ := (f5 hx).2
    simp only [zi, z02, zp, hsu, hsu', hsV]; ext l; simp only [Pi.add_apply, Pi.zero_apply]
    have c1 : z0 e y l + z0 e y l = 0 := zC2 _; have c2 : z0 e y' l + z0 e y' l = 0 := zC2 _
    have c3 : z0 e Z1 l + z0 e Z1 l = 0 := zC2 _; have c4 : z0 e Z2 l + z0 e Z2 l = 0 := zC2 _
    have c5 : z0 e p l + z0 e p l = 0 := zC2 _
    linear_combination c1 + c2 + c3 + c4 + c5
  have h4 : ∀ (yy'V : (Fin (e + 1) → F) × (Fin (e + 1) → F) × (Fin A → F)),
      (S.filter (fun x => (x.1, x.2.1, x.2.2.2.2.2) = yy'V)).card ≤
        q ^ (e + A) * ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ (A - e))) := by
    rintro ⟨y₀, y'₀, V₀⟩; let Fib := S.filter (fun x => (x.1, x.2.1, x.2.2.2.2.2) = (y₀, y'₀, V₀))
    rw [show q ^ (e + A) = (univ : Finset (Fin (e + A) → F)).card by simp [q]]
    refine zf Fib univ (fun x => x.2.2.1) _
      (fun _ _ => f8 _) (fun p₀ _ => ?_)
    let Us := univ.filter (fun u : Fin A → F => f9 u ∧ z0 e u = z0 e y₀ + z0 e Z1 + z0 e p₀)
    let U's := univ.filter (fun u' : Fin A → F => f9 u' ∧ z0 e u' = z0 e y'₀ + z0 e Z2 + z0 e p₀)
    refine (fA (fun x => (x.2.2.2.1, x.2.2.2.2.1)) ?_ ?_).trans
      ((card_product Us U's).le.trans (fK (ze _) (ze _)))
    · rintro ⟨y, y', p, u, u', V⟩ hx; obtain ⟨hxF, hp_eq⟩ := f5 hx; obtain ⟨hxS, heq⟩ := f5 hxF
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      dsimp only at hp_eq; subst hp_eq
      obtain ⟨_, _, _, hu, hu', _, _, _, _, _, _, hsu, hsu', _, _⟩ := (f5 hxS).2
      exact mem_product.mpr
        ⟨f6 ⟨f8 _, hu, hsu⟩, f6 ⟨f8 _, hu', hsu'⟩⟩
    · rintro ⟨y₁, y'₁, p₁, u₁, u'₁, V₁⟩ h1 ⟨y₂, y'₂, p₂, u₂, u'₂, V₂⟩ h2 heq
      simp only [Prod.mk.injEq] at heq; obtain ⟨h1F, hp1⟩ := f5 h1
      obtain ⟨h2F, hp2⟩ := f5 h2; dsimp only at hp1 hp2; have ep := (f5 h1F).2.trans (f5 h2F).2.symm
      simp only [Prod.mk.injEq] at ep; rw [ep.1, ep.2.1, hp1.trans hp2.symm, heq.1, heq.2, ep.2.2]
  by_cases hc1 : b ≤ (e + 1) + (e + 1)
  · let W := univ.filter (fun w : Fin b → F => f9 w ∧ z0 e w = τ)
    let T := univ.filter
      (fun t : (Fin (e + 1) → F) × (Fin (e + 1) → F) × (Fin A → F) =>
        f9 (zb b hc1 (z5 t.1 t.2.1)) ∧ z0 e (zb b hc1 (z5 t.1 t.2.1)) = τ ∧ t.2.2 ∈ Vs)
    have hST : S.card ≤ T.card *
        (q ^ (e + A) * ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ (A - e)))) := by
      refine zf S T (fun x => (x.1, x.2.1, x.2.2.2.2.2)) _ ?_ (fun t _ => h4 t)
      rintro ⟨y, y', p, u, u', V⟩ hx
      obtain ⟨hy, hy', _, _, _, hV, hyy', _, _, _, _, _, _, hsV, hpr⟩ := (f5 hx).2
      have hpr' : z0 e (zb b hc1 (z5 y y')) = τ := by
        rw [← zO _ hc1, ← zG (z5 y y') _ hc1, ← zS _ _ b]; exact hpr
      exact f6 ⟨f8 _, zI hc1 (zk hy hy' hyy'), hpr', f6 ⟨f8 _, hV, hsV⟩⟩
    have hT : T.card ≤ (W.card * Vs.card) * q ^ ((e + 1) + (e + 1) - b) := by
      rw [← card_product]
      refine zf T (W ×ˢ Vs)
        (fun t => (zb b hc1 (z5 t.1 t.2.1), t.2.2)) _
        (fun t ht => by
          obtain ⟨h1, h2, h3⟩ := (f5 ht).2; exact mem_product.mpr ⟨f6 ⟨f8 _, h1, h2⟩, h3⟩)
        (fun wv _ => (fA
          (fun t => zd b hc1 (z5 t.1 t.2.1)) (fun _ _ => f8 _)
          (fun ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 hd => by
            have ep := (f5 h1).2.trans (f5 h2).2.symm
            simp only [Prod.mk.injEq] at ep; have hj := zu.mp (zv hc1 ep.1 hd)
            rw [hj.1, hj.2, ep.2])).trans (by simp [q]))
    have hW : W.card ≤ e.factorial * q ^ (b - e) := ze τ
    calc S.card ≤ (((e.factorial * q ^ (b - e)) * (e.factorial * q ^ (A - e))) *
            q ^ ((e + 1) + (e + 1) - b)) *
            (q ^ (e + A) * ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ (A - e)))) :=
          hST.trans (zR _ (hT.trans (zR _ (fK hW hVs))))
      _ = e.factorial ^ 4 *
            q ^ ((b - e) + (A - e) + ((e + 1) + (e + 1) - b) + (e + A) + (A - e) + (A - e)) := by
          simp only [pow_add]; ring
      _ ≤ e.factorial ^ 4 * q ^ (4 * A + 2 - bMin) := zL _ (zQ hq1 (by omega))
  · by_cases hc2 : b ≤ (e + 1) + (e + 1) + A
    · set s := b - ((e + 1) + (e + 1))
      have hs : s ≤ A := by omega
      let T := univ.filter
        (fun t : (Fin (e + 1) → F) × (Fin (e + 1) → F) × (Fin A → F) =>
          f9 t.1 ∧ f9 t.2.1 ∧ f9 t.2.2 ∧
            (∀ i j, t.1 i ≠ t.2.1 j) ∧ (∀ i j, t.1 i ≠ t.2.2 j) ∧ (∀ i j, t.2.1 i ≠ t.2.2 j) ∧
            z0 e t.2.2 = σZ ∧
            z0 e (z5 (z5 t.1 t.2.1) (zb s hs t.2.2)) = τ)
      have hST : S.card ≤ T.card *
          (q ^ (e + A) * ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ (A - e)))) := by
        refine zf S T (fun x => (x.1, x.2.1, x.2.2.2.2.2)) _ ?_ (fun t _ => h4 t)
        rintro ⟨y, y', p, u, u', V⟩ hx
        obtain ⟨hy, hy', _, _, _, hV, hyy', hyV, hy'V, _, _, _, _, hsV, hpr⟩ := (f5 hx).2
        have hpr' : z0 e (z5 (z5 y y') (zb s hs V)) = τ := by
          rw [zp, ← zO V hs, ← zG V _ hs, ← z0c (z5 y y') _ (by omega), ← zS _ _ b]; exact hpr
        exact f6 ⟨f8 _, hy, hy', hV, hyy', hyV, hy'V, hsV, hpr'⟩
      have hT : T.card ≤ e.factorial ^ 2 * q ^ (e + 2 + A - e) := by
        by_cases hse : s ≤ A - e
        · let W := univ.filter
            (fun w : Fin (((e + 1) + (e + 1)) + s) → F => f9 w ∧ z0 e w = τ)
          refine (zf T W (fun t => z5 (z5 t.1 t.2.1) (zb s hs t.2.2))
            (e.factorial * q ^ ((A - s) - e))
            (fun ⟨y, y', V⟩ ht => by
              obtain ⟨hy, hy', hV, hyy', hyV, hy'V, _, hsw⟩ := (f5 ht).2
              refine f6 ⟨f8 _, zk (zk hy hy' hyy') (zI hs hV)
                  (fun i j => ?_), hsw⟩
              dsimp only [z5]; split_ifs with hi
              · exact hyV _ _
              · exact hy'V _ _)
            (fun w _ => ?_)).trans ?_
          · let vL : Fin s → F := fun j => w ⟨((e + 1) + (e + 1)) + j.1, by omega⟩
            refine (fA (fun t => zd s hs t.2.2) ?_ ?_).trans
              (ze (σZ + z0 e vL))
            · rintro ⟨y, y', V⟩ ht; obtain ⟨htT, hw⟩ := f5 ht
              obtain ⟨_, _, hV, _, _, _, hsV, _⟩ := (f5 htT).2
              have hvL : zb s hs V = vL := by
                ext j; have := congrFun hw ⟨((e + 1) + (e + 1)) + j.1, by omega⟩
                have hn : ¬ ((e + 1) + (e + 1)) + j.1 < (e + 1) + (e + 1) := by omega
                simpa [z5, dif_neg hn, vL, zb] using this
              have h6 := zV (e := e) hs V; rw [hsV, hvL] at h6
              have hvR : z0 e (zd s hs V) = σZ + z0 e vL := by
                rw [← h6, add_comm (z0 e vL), add_assoc, zD, add_zero]
              exact f6 ⟨f8 _, z00 hs hV, hvR⟩
            · rintro ⟨y₁, y'₁, V₁⟩ h1 ⟨y₂, y'₂, V₂⟩ h2 hd; have e1 := (f5 h1).2
              have e2 := (f5 h2).2; dsimp only at e1 e2 hd
              have hj := zu.mp (e1.trans e2.symm); have hyy := zu.mp hj.1
              rw [hyy.1, hyy.2, zv hs hj.2 hd]
          · calc W.card * (e.factorial * q ^ ((A - s) - e))
                ≤ (e.factorial * q ^ ((((e + 1) + (e + 1)) + s) - e)) *
                    (e.factorial * q ^ ((A - s) - e)) :=
                  zR _ (ze τ)
              _ = e.factorial ^ 2 * q ^ (((((e + 1) + (e + 1)) + s) - e) + ((A - s) - e)) := by
                  simp only [sq, pow_add]; ring
              _ ≤ e.factorial ^ 2 * q ^ (e + 2 + A - e) := zL _ (zQ hq1 (by omega))
        · have h1 : T.card ≤ q ^ (A - s) *
              ((e.factorial * q ^ (s - e)) * (e.factorial * q ^ (((e + 1) + (e + 1)) - e))) := by
            rw [show q ^ (A - s) = (univ : Finset (Fin (A - s) → F)).card by simp [q]]
            refine zf T univ (fun t => zd s hs t.2.2) _
              (fun _ _ => f8 _) (fun vR _ => ?_)
            let VLs := univ.filter (fun vL : Fin s → F => f9 vL ∧ z0 e vL = σZ + z0 e vR)
            refine (zf _ VLs (fun t => zb s hs t.2.2) (e.factorial * q ^ (((e + 1) + (e + 1)) - e))
              (fun ⟨y, y', V⟩ ht => by
                obtain ⟨htT, rfl⟩ := f5 ht; obtain ⟨_, _, hV, _, _, _, hsV, _⟩ := (f5 htT).2
                have hsp := zV (e := e) hs V; rw [hsV] at hsp
                exact f6 ⟨f8 _, zI hs hV, by rw [← hsp, add_assoc, zD, add_zero]⟩)
              (fun vL _ => (fA (fun t => z5 t.1 t.2.1)
                (fun ⟨y, y', V⟩ ht => by
                  obtain ⟨htF, hl⟩ := f5 ht; obtain ⟨htT, _⟩ := f5 htF
                  dsimp only at hl; subst hl
                  obtain ⟨hy, hy', _, hyy', _, _, _, hsw⟩ := (f5 htT).2
                  have u0 : z0 e (z5 y y') + z0 e (zb s hs V) = τ := by rw [← zp]; exact hsw
                  have u1 : z0 e (z5 y y') = τ + z0 e (zb s hs V) := by
                    ext l; have el := congrFun u0 l; simp only [Pi.add_apply] at el ⊢
                    have h0 : z0 e (zb s hs V) l + z0 e (zb s hs V) l = 0 := zC2 _; rw [← el]
                    exact ((add_assoc (z0 e (z5 y y') l) _ _).trans
                      (by rw [h0, add_zero])).symm
                  exact f6 ⟨f8 _, zk hy hy' hyy', u1⟩)
                (fun ⟨y₁, y'₁, V₁⟩ h1 ⟨y₂, y'₂, V₂⟩ h2 hj => by
                  dsimp only at hj; have hyy := zu.mp hj
                  obtain ⟨h1F, hl1⟩ := f5 h1; obtain ⟨h2F, hl2⟩ := f5 h2
                  have hd1 := (f5 h1F).2; have hd2 := (f5 h2F).2
                  dsimp only at hl1 hl2 hd1 hd2
                  rw [hyy.1, hyy.2, zv hs (hl1.trans hl2.symm) (hd1.trans hd2.symm)])).trans
                (ze (τ + z0 e vL)))).trans
              (zR _ (ze _))
          calc T.card ≤ q ^ (A - s) * ((e.factorial * q ^ (s - e)) *
                    (e.factorial * q ^ (((e + 1) + (e + 1)) - e))) := h1
            _ = e.factorial ^ 2 * q ^ ((A - s) + (s - e) + (((e + 1) + (e + 1)) - e)) := by
                simp only [sq, pow_add]; ring
            _ ≤ e.factorial ^ 2 * q ^ (e + 2 + A - e) := zL _ (zQ hq1 (by omega))
      calc S.card ≤ (e.factorial ^ 2 * q ^ (e + 2 + A - e)) *
              (q ^ (e + A) * ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ (A - e)))) :=
            hST.trans (zR _ hT)
        _ = e.factorial ^ 4 * q ^ ((e + 2 + A - e) + (e + A) + (A - e) + (A - e)) := by
            simp only [pow_add]; ring
        _ ≤ e.factorial ^ 4 * q ^ (4 * A + 2 - bMin) := zL _ (zQ hq1 (by omega))
    · by_cases hc3 : b ≤ (e + 1) + (e + 1) + A + A
      · set s := b - ((e + 1) + (e + 1) + A)
        have hs : s ≤ A := by omega
        let W := univ.filter (fun w : Fin (((e + 1) + (e + 1)) + s) → F => f9 w ∧ z0 e w = σZ + τ)
        have hW : W.card ≤ e.factorial * q ^ ((((e + 1) + (e + 1)) + s) - e) := ze (σZ + τ)
        have h7 : ∀ x ∈ S, z0 e (zd s hs x.2.2.2.2.1) + z0 e x.2.2.2.1 = τ ∧
              z5 (z5 x.1 x.2.1) (zb s hs x.2.2.2.2.1) ∈ W := by
          intro x hx; have hg0 := h5 x hx
          rcases x with ⟨y, y', p, u, u', V⟩
          obtain ⟨hy, hy', _, _, hu', _, hyy', _, _, hyu', hy'u', hsu, hsu', _, hpr⟩ := (f5 hx).2
          rw [z0g _ hg0 b, zi, z0h, zC _ _ (by omega), zC _ _ (by omega)] at hpr
          have u2 : b - ((e + 1) + (e + 1)) - A = s := (by omega); rw [u2] at hpr
          have hru : z0 e (zd s hs u') + z0 e u = τ := by
            rw [← hpr, ← z0n u' hs]; have h1 := z0a e (z5 u' u) s
            rw [zp, zG u' u hs] at h1; have h2 := z0a e u' s
            ext l; have e1 := congrFun h1 l; have e2 := congrFun h2 l
            simp only [Pi.add_apply] at e1 e2 ⊢; have c1 : z7 e u' s l + z7 e u' s l = 0 := zC2 _
            have c2 : zn e (z5 u' u) s l + zn e (z5 u' u) s l = 0 := zC2 _
            linear_combination -e1 + e2
          have u3 : f9 (z5 (z5 y y') (zb s hs u')) := zk (zk hy hy' hyy') (zI hs hu')
              (fun i j => by
                dsimp only [z5]; split_ifs
                · exact hyu' _ _
                · exact hy'u' _ _)
          have hsw : z0 e (z5 (z5 y y') (zb s hs u')) = σZ + τ := by
            simp only [zp]; have hsp := zV (e := e) hs u'; rw [hsu'] at hsp; ext l
            have e1 := congrFun hsp l; have e2 := congrFun hru l; have e3 := congrFun hsu l
            simp only [Pi.add_apply, σZ] at e1 e2 e3 ⊢; have cu : z0 e u l + z0 e u l = 0 := zC2 _
            have cy' : z0 e y' l + z0 e y' l = 0 := zC2 _
            have cZ1 : z0 e Z1 l + z0 e Z1 l = 0 := zC2 _; have ct : τ l + τ l = 0 := zC2 _
            linear_combination e1 - e2 - e3 + cu + cy' - cZ1 - ct
          exact ⟨hru, f6 ⟨f8 _, u3, hsw⟩⟩
        have h8 : ∀ x ∈ S, x.2.2.2.2.2 ∈ Vs := fun x hx => by
          obtain ⟨_, _, _, _, _, hV, _, _, _, _, _, _, _, hsV, _⟩ := (f5 hx).2
          exact f6 ⟨f8 _, hV, hsV⟩
        have huI : ∀ x ∈ S, f9 x.2.2.2.1 := fun x hx => by
          obtain ⟨_, _, _, hu, _⟩ := (f5 hx).2; exact hu
        have u4 : ∀ x ∈ S, f9 x.2.2.2.2.1 := fun x hx => by
          obtain ⟨_, _, _, _, hu', _⟩ := (f5 hx).2; exact hu'
        have hpI : ∀ x ∈ S, f9 x.2.2.1 := fun x hx => by
          obtain ⟨_, _, hp, _⟩ := (f5 hx).2; exact hp
        have h9 : ∀ x ∈ S, z0 e x.2.2.2.1 = z0 e x.1 + z0 e Z1 + z0 e x.2.2.1 := fun x hx => by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsu, _⟩ := (f5 hx).2; exact hsu
        by_cases hse : s ≤ A - e
        · let Base := (Vs ×ˢ W) ×ˢ (univ : Finset (Fin (e + A) → F))
          have hST : S.card ≤ Base.card *
              ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ ((A - s) - e))) := by
            refine zf S Base
              (fun x => ((x.2.2.2.2.2, z5 (z5 x.1 x.2.1) (zb s hs x.2.2.2.2.1)), x.2.2.1)) _
              (fun x hx => mem_product.mpr ⟨mem_product.mpr ⟨h8 x hx, (h7 x hx).2⟩, f8 _⟩)
              (fun ⟨⟨V₀, w₀⟩, p₀⟩ _ => ?_)
            let y₀ : Fin (e + 1) → F := fun i => w₀ ⟨i.1, by omega⟩
            let Us := univ.filter (fun u : Fin A → F => f9 u ∧ z0 e u = z0 e y₀ + z0 e Z1 + z0 e p₀)
            refine (zf _ Us (fun x => x.2.2.2.1) (e.factorial * q ^ ((A - s) - e))
              (fun x hx => by
                obtain ⟨hxS, heq⟩ := f5 hx; simp only [Prod.mk.injEq] at heq
                have hy : x.1 = y₀ := funext fun i => by
                  have h0 := congrFun heq.1.2 ⟨i.1, by omega⟩
                  have h1 : i.1 < (e + 1) + (e + 1) := by omega
                  dsimp only [z5, y₀] at h0 ⊢; rwa [dif_pos h1, dif_pos i.2] at h0
                exact f6 ⟨f8 _, huI x hxS, hy ▸ heq.2 ▸ h9 x hxS⟩)
              (fun u₀ _ => (fA (fun x => zd s hs x.2.2.2.2.1)
                (fun x hx => by
                  obtain ⟨hxF, hu_eq⟩ := f5 hx; have hxS := (f5 hxF).1
                  have hru := (h7 x hxS).1; rw [hu_eq] at hru
                  have hsr : z0 e (zd s hs x.2.2.2.2.1) = τ + z0 e u₀ := by
                    rw [← hru, add_assoc, zD, add_zero]
                  exact f6 ⟨f8 _, z00 hs (u4 x hxS), hsr⟩)
                (fun ⟨y₁, y'₁, p₁, u₁, u'₁, V₁⟩ h1 ⟨y₂, y'₂, p₂, u₂, u'₂, V₂⟩ h2 hd => by
                  obtain ⟨h1F, hu1⟩ := f5 h1; obtain ⟨h2F, hu2⟩ := f5 h2
                  dsimp only at hu1 hu2
                  have ep := (f5 h1F).2.trans (f5 h2F).2.symm
                  simp only [Prod.mk.injEq] at ep; have hj := zu.mp ep.1.2; have hyy := zu.mp hj.1
                  rw [hyy.1, hyy.2, ep.2, hu1.trans hu2.symm, zv hs hj.2 hd, ep.1.1])).trans
                (ze _))).trans
              (zR _ (ze _))
          have hBcard : Base.card = (Vs.card * W.card) * q ^ (e + A) := by
            simp [Base, card_product, q]
          rw [hBcard] at hST
          calc S.card ≤ (((e.factorial * q ^ (A - e)) *
                  (e.factorial * q ^ ((((e + 1) + (e + 1)) + s) - e))) * q ^ (e + A)) *
                  ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ ((A - s) - e))) :=
                hST.trans (zR _ (zR _ (fK hVs hW)))
            _ = e.factorial ^ 4 * q ^ ((A - e) + ((((e + 1) + (e + 1)) + s) - e) +
                  (e + A) + (A - e) + ((A - s) - e)) := by
                simp only [pow_add]; ring
            _ ≤ e.factorial ^ 4 * q ^ (4 * A + 2 - bMin) := zL _ (zQ hq1 (by omega))
        · let Base := (Vs ×ˢ W) ×ˢ (univ : Finset (Fin (A - s) → F))
          have hST : S.card ≤ Base.card *
              ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ ((e + A) - e))) := by
            refine zf S Base
              (fun x => ((x.2.2.2.2.2, z5 (z5 x.1 x.2.1) (zb s hs x.2.2.2.2.1)),
                zd s hs x.2.2.2.2.1)) _
              (fun x hx => mem_product.mpr ⟨mem_product.mpr ⟨h8 x hx, (h7 x hx).2⟩, f8 _⟩)
              (fun ⟨⟨V₀, w₀⟩, uR₀⟩ _ => ?_)
            let y₀ : Fin (e + 1) → F := fun i => w₀ ⟨i.1, by omega⟩
            let Us := univ.filter (fun u : Fin A → F => f9 u ∧ z0 e u = τ + z0 e uR₀)
            refine (zf _ Us (fun x => x.2.2.2.1) (e.factorial * q ^ ((e + A) - e))
              (fun x hx => by
                obtain ⟨hxS, heq⟩ := f5 hx; simp only [Prod.mk.injEq] at heq
                have hru := (h7 x hxS).1; rw [heq.2] at hru
                refine f6 ⟨f8 _, huI x hxS, ?_⟩
                rw [← hru, add_comm (z0 e uR₀), add_assoc, zD, add_zero])
              (fun u₀ _ => (fA (fun x => x.2.2.1)
                (fun x hx => by
                  obtain ⟨hxF, hu_eq⟩ := f5 hx; obtain ⟨hxS, heq⟩ := f5 hxF
                  simp only [Prod.mk.injEq] at heq
                  have hy : x.1 = y₀ := funext fun i => by
                    have h0 := congrFun heq.1.2 ⟨i.1, by omega⟩
                    have h1 : i.1 < (e + 1) + (e + 1) := by omega
                    dsimp only [z5, y₀] at h0 ⊢; rwa [dif_pos h1, dif_pos i.2] at h0
                  have hsu := h9 x hxS; rw [hy, hu_eq] at hsu
                  have hsp : z0 e x.2.2.1 = z0 e y₀ + z0 e Z1 + z0 e u₀ := by
                    rw [hsu]; ext l; simp only [Pi.add_apply]
                    have c1 : z0 e y₀ l + z0 e y₀ l = 0 := zC2 _
                    have c2 : z0 e Z1 l + z0 e Z1 l = 0 := zC2 _
                    linear_combination -c1 - c2
                  exact f6 ⟨f8 _, hpI x hxS, hsp⟩)
                (fun ⟨y₁, y'₁, p₁, u₁, u'₁, V₁⟩ h1 ⟨y₂, y'₂, p₂, u₂, u'₂, V₂⟩ h2 hp => by
                  obtain ⟨h1F, hu1⟩ := f5 h1; obtain ⟨h2F, hu2⟩ := f5 h2
                  dsimp only at hu1 hu2
                  have ep := (f5 h1F).2.trans (f5 h2F).2.symm
                  dsimp only at ep hp; simp only [Prod.mk.injEq] at ep
                  have hj := zu.mp ep.1.2; have hyy := zu.mp hj.1
                  rw [hyy.1, hyy.2, hp, hu1.trans hu2.symm, zv hs hj.2 ep.2, ep.1.1])).trans
                (ze _))).trans
              (zR _ (ze _))
          have hBcard : Base.card = (Vs.card * W.card) * q ^ (A - s) := by
            simp [Base, card_product, q]
          rw [hBcard] at hST
          calc S.card ≤ (((e.factorial * q ^ (A - e)) *
                  (e.factorial * q ^ ((((e + 1) + (e + 1)) + s) - e))) * q ^ (A - s)) *
                  ((e.factorial * q ^ (A - e)) * (e.factorial * q ^ ((e + A) - e))) :=
                hST.trans (zR _ (zR _ (fK hVs hW)))
            _ = e.factorial ^ 4 * q ^ ((A - e) + ((((e + 1) + (e + 1)) + s) - e) +
                  (A - s) + (A - e) + ((e + A) - e)) := by
                simp only [pow_add]; ring
            _ ≤ e.factorial ^ 4 * q ^ (4 * A + 2 - bMin) := zL _ (zQ hq1 (by omega))
      · set s := b - ((e + 1) + (e + 1) + A + A)
        have hs : s ≤ A := by omega
        have u5 : ∀ x ∈ S, z0 e (zd s hs x.2.2.2.1) = τ := fun x hx => by
          have hg0 := h5 x hx
          rcases x with ⟨y, y', p, u, u', V⟩
          have hpr := (f5 hx).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [z0g _ hg0 b, zi, z0h, zC _ _ (by omega), zC _ _ (by omega), zC _ _ (by omega),
            show b - ((e + 1) + (e + 1)) - A - A = s by omega,
            z0n u hs] at hpr
          exact hpr
        let B0 := ((univ : Finset (Fin (e + 1) → F)) ×ˢ (univ : Finset (Fin (e + 1) → F))) ×ˢ Vs
        have h1 : S.card ≤ B0.card * ((e.factorial ^ 2 * q ^ (2 * A - min e (A - s))) *
            (e.factorial * q ^ (A - e))) :=
          zf S B0 (fun x => ((x.1, x.2.1), x.2.2.2.2.2)) _
            (fun x hx => by
              obtain ⟨_, _, _, _, _, hV, _, _, _, _, _, _, _, hsV, _⟩ := (f5 hx).2
              exact mem_product.mpr ⟨f8 _, f6 ⟨f8 _, hV, hsV⟩⟩)
            (fun ⟨⟨y₀, y'₀⟩, V₀⟩ _ => by
              let PU := univ.filter (fun t : (Fin (e + A) → F) × (Fin A → F) =>
                f9 t.1 ∧ f9 t.2 ∧ z0 e t.2 = (z0 e y₀ + z0 e Z1) + z0 e t.1 ∧
                  z0 e (zd s hs t.2) = τ)
              refine (zf _ PU (fun x => (x.2.2.1, x.2.2.2.1))
                (e.factorial * q ^ (A - e)) (fun x hx => by
                  obtain ⟨hxS, he⟩ := f5 hx
                  have hy : x.1 = y₀ :=
                    ((Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp he).1).1
                  obtain ⟨_, _, hp, hu, _, _, _, _, _, _, _, hsu, _, _, _⟩ := (f5 hxS).2
                  exact f6 ⟨f8 _, hp, hu, hy ▸ hsu, u5 x hxS⟩)
                (fun ⟨p₀, u₀⟩ _ => (fA (fun x => x.2.2.2.2.1)
                  (fun x hx => by
                    obtain ⟨hxF, hpu⟩ := f5 hx; obtain ⟨hxS, he⟩ := f5 hxF
                    have hy' : x.2.1 = y'₀ :=
                      ((Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp he).1).2
                    have hp : x.2.2.1 = p₀ := ((Prod.mk.injEq _ _ _ _).mp hpu).1
                    obtain ⟨_, _, _, _, hu', _, _, _, _, _, _, _, hsu', _, _⟩ := (f5 hxS).2
                    exact f6 ⟨f8 _, hu', hy' ▸ hp ▸ hsu'⟩)
                  (fun ⟨_, _, _, _, _, _⟩ h1 ⟨_, _, _, _, _, _⟩ h2 hu' => by
                    obtain ⟨h1F, q1⟩ := f5 h1; obtain ⟨h2F, q2⟩ := f5 h2
                    have eq1 := (Prod.mk.injEq _ _ _ _).mp (q1.trans q2.symm)
                    have eb := (Prod.mk.injEq _ _ _ _).mp
                      ((f5 h1F).2.trans (f5 h2F).2.symm)
                    have ey := (Prod.mk.injEq _ _ _ _).mp eb.1; dsimp only at eq1 eb ey hu'
                    rw [ey.1, ey.2, eq1.1, eq1.2, hu', eb.2])).trans
                  (ze (z0 e y'₀ + z0 e Z2 + z0 e p₀)))).trans
                (zR _ (z0v (by omega) hs _ τ)))
        have hBc : B0.card = (q ^ (e + 1) * q ^ (e + 1)) * Vs.card := by simp [B0, card_product, q]
        rw [hBc] at h1
        calc S.card ≤ ((q ^ (e + 1) * q ^ (e + 1)) * (e.factorial * q ^ (A - e))) *
                ((e.factorial ^ 2 * q ^ (2 * A - min e (A - s))) * (e.factorial * q ^ (A - e))) :=
              h1.trans (zR _ (zL _ hVs))
          _ = e.factorial ^ 4 * q ^ ((e + 1) + (e + 1) + (A - e) +
                (2 * A - min e (A - s)) + (A - e)) := by simp only [pow_add]; ring
          _ ≤ e.factorial ^ 4 * q ^ (4 * A + 2 - bMin) := zL _ (zQ hq1 (by omega))
private lemma z0i {α : Type*} [Fintype α] [Nonempty α] (d : ℕ) :
    (univ.filter (fun E : Finset α => E.card ≤ d)).card ≤ (d + 1) * Fintype.card α ^ d := by
  classical
  have h0 : (univ.filter (fun E : Finset α => E.card ≤ d)).card =
      ∑ k ∈ range (d + 1), (Fintype.card α).choose k := by
    conv_rhs => arg 2; ext k; rw [← card_univ, ← card_powersetCard]
    rw [← card_biUnion]
    · congr 1; ext E
      simp only [f4, f8, true_and, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun h => ⟨E.card, by omega, subset_univ E, rfl⟩, fun ⟨k, hk, _, hc⟩ => by omega⟩
    · intro a _ b _ hab
      exact fS.mpr (fun E ha hb =>
        hab ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2))
  rw [h0]; have h1 : 0 < Fintype.card α := Fintype.card_pos
  have h2 : ∀ n k : ℕ, n.choose k ≤ n ^ k := fun n k =>
    (by rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k) :
      n.choose k ≤ n.descFactorial k).trans (Nat.descFactorial_le_pow n k)
  calc ∑ k ∈ range (d + 1), (Fintype.card α).choose k
      ≤ ∑ _k ∈ range (d + 1), Fintype.card α ^ d := sum_le_sum fun k hk => (h2 _ k).trans
          (zQ h1 (Nat.le_of_lt_succ (mem_range.mp hk)))
    _ = (d + 1) * Fintype.card α ^ d := by simp
private def z1 {α : Type*} [DecidableEq α] {N : ℕ} (u : Fin N → α) : Finset α := univ.image u
private lemma z0V {α : Type*} [DecidableEq α] {M N : ℕ}
    (u : Fin M → α) (v : Fin N → α) (x : α) :
    x ∈ z1 (z5 u v) ↔ x ∈ z1 u ∨ x ∈ z1 v := by
  simp only [z1, mem_image, f8, true_and]; constructor
  · rintro ⟨i, rfl⟩
    dsimp only [z5]; split_ifs with hi
    · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨i.1 - M, by omega⟩, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨i.1, by omega⟩, by simp [z5]⟩
    · exact ⟨⟨M + j.1, by omega⟩, by simp [z5]⟩
private lemma z0B {α : Type*} [DecidableEq α] {M N : ℕ} (h : M = N)
    (g : Fin N → α) : z1 (g ∘ finCongr h) = z1 g := by
  subst h; rfl
private lemma z0C {F : Type*} [CommRing F] [DecidableEq F] {e N : ℕ}
    {u : Fin N → F} (hu : f9 u) :
    zg e (z1 u) = z0 e u := by
  ext l; simp only [zg, z1, z0, sum_image (fun a _ b _ h => hu h)]
private lemma zi_mem {F : Type*} {e A : ℕ} {S : Finset F}
    {y y' : Fin (e + 1) → F} {V u' u : Fin A → F}
    (h1 : ∀ i, y i ∈ S) (h2 : ∀ i, y' i ∈ S) (h3 : ∀ i, V i ∈ S)
    (h4 : ∀ i, u' i ∈ S) (h5 : ∀ i, u i ∈ S) (i : Fin (3 * A + 2 * e + 2)) :
    zi y y' V u' u i ∈ S := by
  have h : ∀ {M N} {a : Fin M → F} {b : Fin N → F},
      (∀ j, a j ∈ S) → (∀ j, b j ∈ S) → ∀ j, z5 a b j ∈ S := fun ha hb j => by
    dsimp only [z5]; split_ifs
    · exact ha _
    · exact hb _
  exact h (h h1 h2) (h h3 (h h4 h5)) _
private lemma zi_head {F : Type*} {e A d : ℕ} (hd : d ≤ e) {S : Finset F}
    {y y' : Fin (e + 1) → F} {V u' u : Fin A → F}
    (hy : ∀ j : Fin (e + 1), j.1 < d + 1 → y j ∈ S) :
    ∀ (i : Fin (3 * A + 2 * e + 2)), i.1 ≤ d → zi y y' V u' u i ∈ S
  | ⟨iv, _⟩, hi => by
    change iv ≤ d at hi
    have hv : ∀ {M N} (h : M = N) (x : Fin M), (finCongr h x).1 = x.1 := fun _ _ => rfl
    dsimp only [zi, Function.comp_apply, z5]; simp only [hv]
    rw [dif_pos (by omega : iv < (e + 1) + (e + 1))]
    rw [dif_pos (by omega : iv < e + 1)]; exact hy _ (by dsimp only; omega)
private lemma zi_tail {F : Type*} {e A A0 k : ℕ} {S : Finset F}
    {y y' : Fin (e + 1) → F} {V u' u : Fin A → F}
    (hA : A = A0 + k) (hA0 : 0 < A0) (hu : ∀ j : Fin A, A0 ≤ j.1 → u j ∈ S) :
    ∀ (i : Fin (3 * A + 2 * e + 2)), 3 * A + 2 * e + 2 - k ≤ i.1 → zi y y' V u' u i ∈ S
  | ⟨iv, _⟩, hi => by
    change 3 * A + 2 * e + 2 - k ≤ iv at hi
    have hv : ∀ {M N} (h : M = N) (x : Fin M), (finCongr h x).1 = x.1 := fun _ _ => rfl
    dsimp only [zi, Function.comp_apply, z5]; simp only [hv]
    rw [dif_neg (by omega : ¬ iv < (e + 1) + (e + 1))]
    rw [dif_neg (by omega : ¬ iv - ((e + 1) + (e + 1)) < A)]
    rw [dif_neg (by omega : ¬ iv - ((e + 1) + (e + 1)) - A < A)]; exact hu _ (by dsimp only; omega)
private lemma zi_sd8 (a1 a2 ay ay' ap au au' aV : Prop)
    (q1 : a1 → ¬ a2) (q2 : ay → ¬ a1 ∧ ¬ a2) (q3 : ay' → (¬ a1 ∧ ¬ a2) ∧ ¬ ay)
    (q4 : ap → ((¬ a1 ∧ ¬ a2) ∧ ¬ ay) ∧ ¬ ay')
    (q5 : au → (((¬ a1 ∧ ¬ a2) ∧ ¬ ay) ∧ ¬ ay') ∧ ¬ ap)
    (q6 : au' → ((((¬ a1 ∧ ¬ a2) ∧ ¬ ay) ∧ ¬ ay') ∧ ¬ ap) ∧ ¬ au)
    (q7 : aV → (((((¬ a1 ∧ ¬ a2) ∧ ¬ ay) ∧ ¬ ay') ∧ ¬ ap) ∧ ¬ au) ∧ ¬ au') :
    let sx (P Q : Prop) : Prop := (P ∧ ¬ Q) ∨ (Q ∧ ¬ P)
    sx (sx ((ay ∨ a1) ∨ ap ∨ au) ((ay' ∨ a2) ∨ ap ∨ au'))
      ((ay ∨ ay') ∨ aV ∨ au' ∨ au) ↔ sx (sx a1 a2) aV := by
  intro sx; dsimp only [sx]
  by_cases b8 : aV
  · rcases q7 b8 with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩; simp [b8, h1, h2, h3, h4, h5, h6, h7]
  by_cases b7 : au'
  · rcases q6 b7 with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; simp [b8, b7, h1, h2, h3, h4, h5, h6]
  by_cases b6 : au
  · rcases q5 b6 with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; simp [b8, b7, b6, h1, h2, h3, h4, h5]
  by_cases b5 : ap
  · rcases q4 b5 with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; simp [b8, b7, b6, b5, h1, h2, h3, h4]
  by_cases b4 : ay'
  · rcases q3 b4 with ⟨⟨h1, h2⟩, h3⟩; simp [b8, b7, b6, b5, b4, h1, h2, h3]
  by_cases b3 : ay
  · rcases q2 b3 with ⟨h1, h2⟩; simp [b8, b7, b6, b5, b4, b3, h1, h2]
  by_cases b1 : a1
  · have h2 := q1 b1; simp [b8, b7, b6, b5, b4, b3, b1, h2]
  by_cases b2 : a2 <;> simp [b8, b7, b6, b5, b4, b3, b1, b2]
private lemma zi_cancel {F : Type*} [DecidableEq F] {e A : ℕ}
    (y y' : Fin (e + 1) → F) (Z1 Z2 : Fin (A + 1) → F) (p : Fin (e + A) → F)
    (u u' V : Fin A → F) (d12 : Disjoint (z1 Z1) (z1 Z2))
    (hy : ∀ i, y i ∉ z1 Z1 ∪ z1 Z2) (hy' : ∀ i, y' i ∉ (z1 Z1 ∪ z1 Z2) ∪ z1 y)
    (hp : ∀ i, p i ∉ (z1 Z1 ∪ z1 Z2) ∪ z1 y ∪ z1 y')
    (hu : ∀ i, u i ∉ (z1 Z1 ∪ z1 Z2) ∪ z1 y ∪ z1 y' ∪ z1 p)
    (hu' : ∀ i, u' i ∉ (z1 Z1 ∪ z1 Z2) ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u)
    (hV : ∀ i, V i ∉ (z1 Z1 ∪ z1 Z2) ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u ∪ z1 u') :
    symmDiff (symmDiff (z1 (zc y Z1 p u)) (z1 (zc y' Z2 p u'))) (z1 (zi y y' V u' u)) =
      symmDiff (symmDiff (z1 Z1) (z1 Z2)) (z1 V) := by
  have mW : ∀ {k} {w : Fin k → F} {U : Finset F}, (∀ i, w i ∉ U) → ∀ z ∈ z1 w, z ∉ U :=
    fun hn _ h hw => let ⟨i, _, hi⟩ := mem_image.mp h; hn i (hi.symm ▸ hw)
  ext z; simp only [zc, zi, z0B, mem_symmDiff, z0V]
  have q2 := mW hy z; have q3 := mW hy' z; have q4 := mW hp z
  have q5 := mW hu z; have q6 := mW hu' z; have q7 := mW hV z
  simp only [mem_union, not_or] at q2 q3 q4 q5 q6 q7
  exact zi_sd8 _ _ _ _ _ _ _ _ (fun h => fS.mp d12 h) q2 q3 q4 q5 q6 q7
private def zOm {r A0 kEnd : ℕ} (d e : ℕ) (α : zGF r)
    (Z1 Z2 : Fin (A0 + kEnd + 1) → zGF r) (x : zX (zGF r) e (A0 + kEnd)) : Prop :=
  let A := A0 + kEnd; let H := univ.filter (fun z : zGF r => z2 r z = 0)
  let H0 := H.filter (fun z => z2 r (α * z) = 0); let H1 := H.filter (fun z => z2 r (α * z) = 1)
  let W0 := z1 Z1 ∪ z1 Z2
    let (y, y', p, u, u', V) := x
    f9 y ∧ (∀ i, y i ∈ H) ∧ (∀ i : Fin (e + 1), i.1 < d + 1 → y i ∈ H0) ∧ (∀ i, y i ∉ W0) ∧
    f9 y' ∧ (∀ i, y' i ∈ H) ∧ (∀ i : Fin (e + 1), i.1 < d + 1 → y' i ∈ H0) ∧
      (∀ i, y' i ∉ W0 ∪ z1 y) ∧
    f9 p ∧ (∀ i, p i ∈ H) ∧ (∀ i, p i ∉ W0 ∪ z1 y ∪ z1 y') ∧
    f9 u ∧ (∀ i, u i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → u i ∈ H1) ∧
      (∀ i, u i ∉ W0 ∪ z1 y ∪ z1 y' ∪ z1 p) ∧
      z0 e u = z0 e y + z0 e Z1 + z0 e p ∧
    f9 u' ∧ (∀ i, u' i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → u' i ∈ H1) ∧
      (∀ i, u' i ∉ W0 ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u) ∧
      z0 e u' = z0 e y' + z0 e Z2 + z0 e p ∧
    f9 V ∧ (∀ i, V i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → V i ∈ H1) ∧
      (∀ i, V i ∉ W0 ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u ∪ z1 u') ∧
      z0 e V = z0 e Z1 + z0 e Z2
private lemma z0T_lb {r d e L kEnd : ℕ} (hd : 1 ≤ d) (he : 3 * d + 6 ≤ e)
    (hL : 3 ≤ L) (hexp : 2 * e - 1 < 2 ^ L) (hkEnd : d + 1 ≤ kEnd)
    (hr : 4 * (3 * ((e + 2) * 2 ^ (L - 1) + kEnd) + 2 * e + 4) ^ 2 +
      4 * e * e + (e + 2) * (2 * L) + 30 ≤ r)
    (α : zGF r) (hH0 : ((univ.filter (fun x : zGF r => z2 r x = 0)).filter
      (fun x => z2 r (α * x) = 0)).card = 2 ^ (r - 2))
    (hH1 : ((univ.filter (fun x : zGF r => z2 r x = 0)).filter
      (fun x => z2 r (α * x) = 1)).card = 2 ^ (r - 2))
    (Z1 Z2 : Fin ((e + 2) * 2 ^ (L - 1) + kEnd + 1) → zGF r)
    (hZ1tr : z2 r (∑ i, Z1 i) = 0) (hZ2tr : z2 r (∑ i, Z2 i) = 0) :
    2 ^ (r * (4 * ((e + 2) * 2 ^ (L - 1) + kEnd) + 2) -
      (12 * ((e + 2) * 2 ^ (L - 1) + kEnd) + 9 * e + 15)) ≤
      (@filter (zX (zGF r) e ((e + 2) * 2 ^ (L - 1) + kEnd)) (zOm d e α Z1 Z2)
        (Classical.decPred _) univ).card := by
  let F := zGF r; let P := 2 ^ (L - 1); let A0 := (e + 2) * P; let A := A0 + kEnd
  let B := 3 * A + 2 * e + 2; have hA0_def : A0 = (e + 2) * P := rfl
  have hA_def : A = A0 + kEnd := rfl; have hB_def : B = 3 * A + 2 * e + 2 := rfl; set bMin := d + 3
  have hr_ge : 4 * (B + 2) ^ 2 + 4 * e * e + (e + 2) * (2 * L) + 30 ≤ r := hr
  have hP4 : 4 ≤ P := (show 4 = 2 ^ 2 from rfl) ▸ zQ (by omega) (by omega)
  have hAe : 2 * e + 2 ≤ A := by
    have : 2 * e + 2 ≤ A0 := (show 2 * e + 2 ≤ (e + 2) * 4 by omega).trans (zL _ hP4); omega
  have hr1 : 1 ≤ r := by omega
  have hq : Fintype.card F = 2 ^ r := zl r hr1; let H := univ.filter (fun x : F => z2 r x = 0)
  let H0 := H.filter (fun x => z2 r (α * x) = 0); let H1 := H.filter (fun x => z2 r (α * x) = 1)
  let W0 : Finset F := z1 Z1 ∪ z1 Z2
  have hW0 : W0.card ≤ 2 * (A + 1) := by
    calc W0.card ≤ (z1 Z1).card + (z1 Z2).card := card_union_le _ _
      _ ≤ (A + 1) + (A + 1) := add_le_add
          (card_image_le.trans (by rw [card_univ, fT]))
          (card_image_le.trans (by rw [card_univ, fT]))
      _ = 2 * (A + 1) := by omega
  classical
  let Omega := @filter (zX F e A) (zOm d e α Z1 Z2) (Classical.decPred _) univ
  set M_y := (2 ^ (r - 3)) ^ (e + 1); set M_p := (2 ^ (r - 3)) ^ (e + A)
  set M_u := (2 ^ r) ^ (A - e) / 2 ^ (3 * A + 2)
  have htrH : ∀ {N : ℕ} (w : Fin N → F), (∀ i, w i ∈ H) → z2 r (z0 e w ⟨0, by omega⟩) = 0 := by
    intro N w hw; simp only [z0, mul_zero, zero_add, pow_one, zq]
    exact sum_eq_zero (fun i _ => (f5 (hw i)).2)
  have htrZ1 : z2 r (z0 e Z1 ⟨0, by omega⟩) = 0 := by
    have hs : z0 e Z1 ⟨0, by omega⟩ = ∑ i, Z1 i := sum_congr rfl fun i _ => pow_one (Z1 i)
    rw [hs]; exact hZ1tr
  have htrZ2 : z2 r (z0 e Z2 ⟨0, by omega⟩) = 0 := by
    have hs : z0 e Z2 ⟨0, by omega⟩ = ∑ i, Z2 i := sum_congr rfl fun i _ => pow_one (Z2 i)
    rw [hs]; exact hZ2tr
  have hcard_union : ∀ (U : Finset F) {N : ℕ} (w : Fin N → F),
      (U ∪ z1 w).card ≤ U.card + N := fun U {N} w =>
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by rw [card_univ, fT])) _)
  have hB_r : 4 * (B + 2) ^ 2 + (e + 2) * (2 * L) + 30 ≤ r := by
    have : 4 * (B + 2) ^ 2 + 4 * e * e + (e + 2) * (2 * L) + 30 ≤ r := hr; omega
  have hhr_u : ∀ (U : Finset F), U.card ≤ 2 * B →
      3 * (A0 + kEnd + 2) ^ 2 + (e + 2) * (2 * L) + U.card ≤ r := by
    intro U hU
    have hAB : ∀ a b : ℕ, a ≤ b → 3 * (a + 2) ^ 2 + 2 * b ≤ 4 * (b + 2) ^ 2 :=
      fun _ _ _ => by nlinarith
    have hleB : A0 + kEnd ≤ B := by
      have : A ≤ 3 * A + 2 * e + 2 := by omega
      exact this
    have := hAB (A0 + kEnd) B hleB; omega
  have hOmega_ge : M_y * M_y * M_p * M_u * M_u * M_u ≤ Omega.card := by
    have fiber_ge : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
        (S : Finset α) (P : α → Finset β) (m : ℕ),
        (∀ a ∈ S, m ≤ (P a).card) → S.card * m ≤ (S.sigma P).card := by
      intro α β _ _ S P m hm; rw [card_sigma]
      calc S.card * m = ∑ _a ∈ S, m := by simp
        _ ≤ ∑ a ∈ S, (P a).card := sum_le_sum hm
    let S1 := univ.filter (fun y : Fin (e + 1) → F => f9 y ∧ (∀ i, y i ∈ H) ∧
        (∀ i : Fin (e + 1), i.1 < d + 1 → y i ∈ H0) ∧ (∀ i, y i ∉ W0))
    let P2 (y : Fin (e + 1) → F) := univ.filter (fun y' : Fin (e + 1) → F =>
      f9 y' ∧ (∀ i, y' i ∈ H) ∧
        (∀ i : Fin (e + 1), i.1 < d + 1 → y' i ∈ H0) ∧ (∀ i, y' i ∉ W0 ∪ z1 y))
    let S2 := S1.sigma P2
    let P3 (z : Σ _ : Fin (e + 1) → F, Fin (e + 1) → F) := univ.filter (fun p : Fin (e + A) → F =>
        f9 p ∧ (∀ i, p i ∈ H) ∧ (∀ i : Fin (e + A), i.1 < 0 → p i ∈ H0) ∧
          (∀ i, p i ∉ W0 ∪ z1 z.1 ∪ z1 z.2))
    let S3 := S2.sigma P3
    let P4 (z : Σ _ : (Σ _ : Fin (e + 1) → F, Fin (e + 1) → F), Fin (e + A) → F) :=
      univ.filter (fun u : Fin A → F => f9 u ∧ (∀ i, u i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → u i ∈ H1) ∧
          (∀ i, u i ∉ W0 ∪ z1 z.1.1 ∪ z1 z.1.2 ∪ z1 z.2) ∧
          z0 e u = z0 e z.1.1 + z0 e Z1 + z0 e z.2)
    let S4 := S3.sigma P4
    let P5 (z : Σ _ : (Σ _ : (Σ _ : Fin (e + 1) → F, Fin (e + 1) → F), Fin (e + A) → F),
        Fin A → F) :=
      univ.filter (fun u' : Fin A → F =>
        f9 u' ∧ (∀ i, u' i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → u' i ∈ H1) ∧
          (∀ i, u' i ∉ W0 ∪ z1 z.1.1.1 ∪ z1 z.1.1.2 ∪ z1 z.1.2 ∪ z1 z.2) ∧
          z0 e u' = z0 e z.1.1.2 + z0 e Z2 + z0 e z.1.2)
    let S5 := S4.sigma P5
    let P6 (z : Σ _ : (Σ _ : (Σ _ : (Σ _ : Fin (e + 1) → F, Fin (e + 1) → F),
        Fin (e + A) → F), Fin A → F), Fin A → F) :=
      univ.filter (fun V : Fin A → F => f9 V ∧ (∀ i, V i ∈ H) ∧ (∀ i : Fin A, A0 ≤ i.1 → V i ∈ H1) ∧
          (∀ i, V i ∉ W0 ∪ z1 z.1.1.1.1 ∪ z1 z.1.1.1.2 ∪ z1 z.1.1.2 ∪ z1 z.1.2 ∪ z1 z.2) ∧
          z0 e V = z0 e Z1 + z0 e Z2)
    let S6 := S5.sigma P6
    have hBr : 4 * B ≤ r - 3 := by
      have : B ≤ (B + 2) ^ 2 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) _); omega
    have h1 : M_y ≤ S1.card := z0f (r := r) (k0 := d + 1) H0 H W0 (filter_subset _ _)
        (le_of_eq hH0.symm) (by omega)
    have h2 : M_y * M_y ≤ S2.card := (zR _ h1).trans
      (fiber_ge S1 P2 M_y (fun y _ => z0f (r := r) (k := e + 1) (k0 := d + 1) H0 H (W0 ∪ z1 y)
        (filter_subset _ _) (le_of_eq hH0.symm)
        (by have c1 := hcard_union W0 y; omega)))
    have h3 : M_y * M_y * M_p ≤ S3.card := (zR _ h2).trans
      (fiber_ge S2 P3 M_p (fun z _ => z0f (r := r) (k0 := 0) H0 H _
        (filter_subset _ _) (le_of_eq hH0.symm) (by
          have c1 := hcard_union W0 z.1; have c2 := hcard_union (W0 ∪ z1 z.1) z.2; omega)))
    have h4 : M_y * M_y * M_p * M_u ≤ S4.card := (zR _ h3).trans
      (fiber_ge S3 P4 M_u (fun z hz => by
        obtain ⟨hz2, hp⟩ := mem_sigma.mp hz; obtain ⟨hy, _⟩ := mem_sigma.mp hz2
        have hyH := (f5 hy).2.2.1; have hpH := (f5 hp).2.2.1
        refine z08 (by omega) hL hexp α hH1 _ (hhr_u _ ?_) _ ?_
        · have c1 := hcard_union W0 z.1.1; have c2 := hcard_union (W0 ∪ z1 z.1.1) z.1.2
          have c3 := hcard_union (W0 ∪ z1 z.1.1 ∪ z1 z.1.2) z.2; omega
        · rw [Pi.add_apply, Pi.add_apply, zj, zj, htrH _ hyH, htrZ1,
            htrH _ hpH, add_zero, add_zero]))
    have h5 : M_y * M_y * M_p * M_u * M_u ≤ S5.card := (zR _ h4).trans
      (fiber_ge S4 P5 M_u (fun z hz => by
        obtain ⟨hz3, _⟩ := mem_sigma.mp hz; obtain ⟨hz2, hp⟩ := mem_sigma.mp hz3
        obtain ⟨_, hy'⟩ := mem_sigma.mp hz2; have hy'H := (f5 hy').2.2.1; have hpH := (f5 hp).2.2.1
        refine z08 (by omega) hL hexp α hH1 _ (hhr_u _ ?_) _ ?_
        · have c1 := hcard_union W0 z.1.1.1; have c2 := hcard_union (W0 ∪ z1 z.1.1.1) z.1.1.2
          have c3 := hcard_union (W0 ∪ z1 z.1.1.1 ∪ z1 z.1.1.2) z.1.2
          have c4 := hcard_union (W0 ∪ z1 z.1.1.1 ∪ z1 z.1.1.2 ∪ z1 z.1.2) z.2; omega
        · rw [Pi.add_apply, Pi.add_apply, zj, zj, htrH _ hy'H, htrZ2,
            htrH _ hpH, add_zero, add_zero]))
    have h6 : M_y * M_y * M_p * M_u * M_u * M_u ≤ S6.card := (zR _ h5).trans
      (fiber_ge S5 P6 M_u (fun z _ => by
        refine z08 (by omega) hL hexp α hH1 _ (hhr_u _ ?_) _ ?_
        · have c1 := hcard_union W0 z.1.1.1.1; have c2 := hcard_union (W0 ∪ z1 z.1.1.1.1) z.1.1.1.2
          have c3 := hcard_union (W0 ∪ z1 z.1.1.1.1 ∪ z1 z.1.1.1.2) z.1.1.2
          have c4 := hcard_union
            (W0 ∪ z1 z.1.1.1.1 ∪ z1 z.1.1.1.2 ∪ z1 z.1.1.2) z.1.2
          have c5 := hcard_union
            (W0 ∪ z1 z.1.1.1.1 ∪ z1 z.1.1.1.2 ∪ z1 z.1.1.2 ∪ z1 z.1.2) z.2
          omega
        · simp only [Pi.add_apply, zj, htrZ1, htrZ2, add_zero]))
    refine h6.trans (fA
      (fun z => (z.1.1.1.1.1, z.1.1.1.1.2, z.1.1.1.2, z.1.1.2, z.1.2, z.2)) ?_ ?_)
    · rintro ⟨⟨⟨⟨⟨y, y'⟩, p⟩, u⟩, u'⟩, V⟩ hz; obtain ⟨hz5, hV⟩ := mem_sigma.mp hz
      obtain ⟨hz4, hu'⟩ := mem_sigma.mp hz5; obtain ⟨hz3, hu⟩ := mem_sigma.mp hz4
      obtain ⟨hz2, hp⟩ := mem_sigma.mp hz3; obtain ⟨hy, hy'⟩ := mem_sigma.mp hz2
      obtain ⟨hy1, hy2, hy3, hy4⟩ := (f5 hy).2; obtain ⟨hy'1, hy'2, hy'3, hy'4⟩ := (f5 hy').2
      obtain ⟨hp1, hp2, _, hp4⟩ := (f5 hp).2
      exact f6 ⟨f8 _, hy1, hy2, hy3, hy4, hy'1, hy'2, hy'3, hy'4, hp1, hp2, hp4,
        (f5 hu).2.1, (f5 hu).2.2.1,
        (f5 hu).2.2.2.1, (f5 hu).2.2.2.2.1,
        (f5 hu).2.2.2.2.2,
        (f5 hu').2.1, (f5 hu').2.2.1,
        (f5 hu').2.2.2.1, (f5 hu').2.2.2.2.1,
        (f5 hu').2.2.2.2.2,
        (f5 hV).2.1, (f5 hV).2.2.1,
        (f5 hV).2.2.2.1, (f5 hV).2.2.2.2.1,
        (f5 hV).2.2.2.2.2⟩
    · rintro ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ _ ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hMu_ge : 2 ^ (r * (A - e) - (3 * A + 3)) ≤ M_u := by
    dsimp only [M_u]; rw [← pow_mul]
    have hexp_ge : 3 * A + 3 ≤ r * (A - e) := by
      have hAe2 : 2 ≤ A - e := by
        have hP4 : 4 ≤ 2 ^ (L - 1) := (show 4 = 2 ^ 2 from rfl) ▸ zQ (by omega) (by omega)
        have : 2 * e + 2 ≤ A0 := (show 2 * e + 2 ≤ (e + 2) * 4 by omega).trans (zL _ hP4); omega
      calc 3 * A + 3 ≤ r * 2 := by
            have : B ≤ (B + 2) ^ 2 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) _); omega
        _ ≤ r * (A - e) := zL r hAe2
    have : 2 ^ (3 * A + 2) * 2 ^ (r * (A - e) - (3 * A + 3)) ≤ 2 ^ (r * (A - e)) := by
      rw [← pow_add]; exact zQ (by omega) (by omega)
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm])
  have hOmega_pow : 2 ^ (r * (4 * A + 2) - (12 * A + 9 * e + 15)) ≤ Omega.card := by
    calc 2 ^ (r * (4 * A + 2) - (12 * A + 9 * e + 15))
        ≤ M_y * M_y * M_p * 2 ^ (r * (A - e) - (3 * A + 3)) *
            2 ^ (r * (A - e) - (3 * A + 3)) * 2 ^ (r * (A - e) - (3 * A + 3)) := by
          dsimp only [M_y, M_p]; simp only [← pow_mul, ← pow_add]
          refine zQ (by omega) ?_
          have h1 : (r - 3) * (e + 1) = r * (e + 1) - 3 * (e + 1) := Nat.sub_mul _ _ _
          have h2 : (r - 3) * (e + A) = r * (e + A) - 3 * (e + A) := Nat.sub_mul _ _ _
          have h3 : 3 * (e + 1) ≤ r * (e + 1) := zR _ (by omega)
          have h4 : 3 * (e + A) ≤ r * (e + A) := zR _ (by omega)
          have h5 : 3 * A + 3 ≤ r * (A - e) := (show 3 * A + 3 ≤ r * 2 by
              have : B ≤ (B + 2) ^ 2 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) _)
              omega).trans (zL r (by omega))
          have h6 : r * (e + 1) + r * (e + 1) + r * (e + A) +
              r * (A - e) + r * (A - e) + r * (A - e) = r * (4 * A + 2) := by
            have : (e + 1) + (e + 1) + (e + A) + (A - e) + (A - e) + (A - e) = 4 * A + 2 := by
              omega
            linarith [show r * ((e + 1) + (e + 1) + (e + A) + (A - e) + (A - e) + (A - e)) =
              r * (e + 1) + r * (e + 1) + r * (e + A) +
                r * (A - e) + r * (A - e) + r * (A - e) from by ring,
              congrArg (r * ·) this]
          omega
      _ ≤ M_y * M_y * M_p * M_u * M_u * M_u := fK (fK (zL _ hMu_ge) hMu_ge) hMu_ge
      _ ≤ Omega.card := hOmega_ge
  exact hOmega_pow
private lemma z0T {r d e L kEnd : ℕ}
    (hd : 1 ≤ d) (he : 3 * d + 6 ≤ e) (hL : 3 ≤ L) (hexp : 2 * e - 1 < 2 ^ L)
    (hkEnd : d + 1 ≤ kEnd)
    (α : zGF r)
    (hH0 : ((univ.filter (fun x : zGF r => z2 r x = 0)).filter
      (fun x => z2 r (α * x) = 0)).card = 2 ^ (r - 2))
    (hH1 : ((univ.filter (fun x : zGF r => z2 r x = 0)).filter
      (fun x => z2 r (α * x) = 1)).card = 2 ^ (r - 2))
    (hr : 4 * (3 * ((e + 2) * 2 ^ (L - 1) + kEnd) + 2 * e + 4) ^ 2 +
      4 * e * e + (e + 2) * (2 * L) + 30 ≤ r)
    (Forb : Finset (Fin e → zGF r))
    (hForb : Forb.card ≤ (3 * ((e + 2) * 2 ^ (L - 1) + kEnd) + 2 * e + 3) *
      (d + 1) * (2 ^ r) ^ (d + 1))
    (Z1 Z2 : Fin ((e + 2) * 2 ^ (L - 1) + kEnd + 1) → zGF r)
    (hZ1inj : f9 Z1) (hZ2inj : f9 Z2)
    (hZdisj : ∀ i j, Z1 i ≠ Z2 j)
    (hZ1tr : z2 r (∑ i, Z1 i) = 0) (hZ2tr : z2 r (∑ i, Z2 i) = 0) :
    let F := zGF r; let A0 := (e + 2) * 2 ^ (L - 1); let A := A0 + kEnd; let B := 3 * A + 2 * e + 2
    let H := univ.filter (fun x : F => z2 r x = 0); let H0 := H.filter (fun x => z2 r (α * x) = 0)
    let H1 := H.filter (fun x => z2 r (α * x) = 1)
    let Valid (g : Fin B → F) : Prop := f9 g ∧ (∀ i, g i ∈ H ∪ z1 Z1 ∪ z1 Z2) ∧
        (∀ i : Fin B, i.1 ≤ d → g i ∈ H0) ∧
        (∀ i : Fin B, B - kEnd ≤ i.1 → g i ∈ H1) ∧
        z0 e g = 0 ∧
        (∀ b : ℕ, d + 3 ≤ b → b ≤ B - (d + 3) → z7 e g b ∉ Forb)
    ∃ (g1 g2 g3 : Fin B → F) (V : Fin A → F), Valid g1 ∧ Valid g2 ∧ Valid g3 ∧
        f9 V ∧ (∀ i, V i ∈ H) ∧
        (∀ i j, V i ≠ Z1 j) ∧ (∀ i j, V i ≠ Z2 j) ∧
        symmDiff (symmDiff (z1 g1) (z1 g2)) (z1 g3) =
          symmDiff (symmDiff (z1 Z1) (z1 Z2)) (z1 V) := by
  classical
  let F := zGF r; let P := 2 ^ (L - 1); let A0 := (e + 2) * P; let A := A0 + kEnd
  let B := 3 * A + 2 * e + 2; have hA0_def : A0 = (e + 2) * P := rfl
  have hA_def : A = A0 + kEnd := rfl; have hB_def : B = 3 * A + 2 * e + 2 := rfl; set bMin := d + 3
  have hr_ge : 4 * (B + 2) ^ 2 + 4 * e * e + (e + 2) * (2 * L) + 30 ≤ r := hr
  have hP4 : 4 ≤ P := (show 4 = 2 ^ 2 from rfl) ▸ zQ (by omega) (by omega)
  have hAe : 2 * e + 2 ≤ A := by
    have : 2 * e + 2 ≤ A0 := (show 2 * e + 2 ≤ (e + 2) * 4 by omega).trans (zL _ hP4); omega
  have hr1 : 1 ≤ r := by omega
  have hq : Fintype.card F = 2 ^ r := zl r hr1; let H := univ.filter (fun x : F => z2 r x = 0)
  let H0 := H.filter (fun x => z2 r (α * x) = 0); let H1 := H.filter (fun x => z2 r (α * x) = 1)
  let W0 : Finset F := z1 Z1 ∪ z1 Z2
  have hW0 : W0.card ≤ 2 * (A + 1) := by
    calc W0.card ≤ (z1 Z1).card + (z1 Z2).card := card_union_le _ _
      _ ≤ (A + 1) + (A + 1) := add_le_add
          (card_image_le.trans (by rw [card_univ, fT]))
          (card_image_le.trans (by rw [card_univ, fT]))
      _ = 2 * (A + 1) := by omega
  classical
  let Omega := @filter (zX F e A) (zOm d e α Z1 Z2) (Classical.decPred _) univ
  have hOmega_pow : 2 ^ (r * (4 * A + 2) - (12 * A + 9 * e + 15)) ≤ Omega.card :=
    z0T_lb hd he hL hexp hkEnd hr α hH0 hH1 Z1 Z2 hZ1tr hZ2tr
  let Bset : Finset ℕ := (range (B + 1)).filter (fun b => bMin ≤ b ∧ b ≤ B - bMin)
  have hsingle : ∀ b ∈ Bset, ∀ τ ∈ Forb, (Omega.filter (fun x =>
        z7 e (zc x.1 Z1 x.2.2.1 x.2.2.2.1) b = τ ∨
        z7 e (zc x.2.1 Z2 x.2.2.1 x.2.2.2.2.1) b = τ ∨
        z7 e (zi x.1 x.2.1 x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1) b = τ)).card ≤
      3 * (e.factorial ^ 4 * (2 ^ r) ^ (4 * A + 2 - bMin)) := by
    intro b hb τ _; obtain ⟨hb1, hb2⟩ := (f5 hb).2
    let M1 := e.factorial ^ 4 * (2 ^ r) ^ (4 * A + 2 - bMin)
    let E1 := Omega.filter (fun x => z7 e (zc x.1 Z1 x.2.2.1 x.2.2.2.1) b = τ)
    let E2 := Omega.filter (fun x => z7 e (zc x.2.1 Z2 x.2.2.1 x.2.2.2.2.1) b = τ)
    let E3 := Omega.filter
      (fun x => z7 e (zi x.1 x.2.1 x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1) b = τ)
    have hcov : Omega.filter (fun x => z7 e (zc x.1 Z1 x.2.2.1 x.2.2.2.1) b = τ ∨
        z7 e (zc x.2.1 Z2 x.2.2.1 x.2.2.2.2.1) b = τ ∨
        z7 e (zi x.1 x.2.1 x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1) b = τ) ⊆
        E1 ∪ E2 ∪ E3 := by
      intro x hx; obtain ⟨hxO, h1 | h2 | h3⟩ := f5 hx
      · exact fQ _ (fQ _ (f6 ⟨hxO, h1⟩))
      · exact fQ _ (fR _ (f6 ⟨hxO, h2⟩))
      · exact fR _ (f6 ⟨hxO, h3⟩)
    have hnot_mem : ∀ {N1 N2 : ℕ} {w1 : Fin N1 → F} {w2 : Fin N2 → F} {U : Finset F},
        z1 w1 ⊆ U → (∀ j, w2 j ∉ U) → ∀ i j, w1 i ≠ w2 j :=
      fun hsub hnot i j h => hnot j (hsub (h ▸ fC _ (f8 i)))
    have hlift1 : ∀ (Z : Fin (A + 1) → F) (Z' : Fin (A + 1) → F)
        (proj : zX F e A → ((Fin (e + 1) → F) × (Fin (e + A) → F) × (Fin A → F)) ×
          ((Fin (e + 1) → F) × (Fin A → F) × (Fin A → F)))
        (E : Finset (zX F e A)),
        f9 proj →
        (∀ x ∈ E,
          let a := (proj x).1; let c := (proj x).2
          f9 a.1 ∧ f9 a.2.1 ∧ f9 a.2.2 ∧ (∀ i j, a.1 i ≠ a.2.1 j) ∧
            z0 e a.2.2 = z0 e a.1 + z0 e Z + z0 e a.2.1 ∧
            z7 e (zc a.1 Z a.2.1 a.2.2) b = τ ∧
            f9 c.2.1 ∧
            z0 e c.2.1 = z0 e c.1 + z0 e Z' + z0 e a.2.1 ∧
            f9 c.2.2 ∧ z0 e c.2.2 = z0 e Z1 + z0 e Z2) →
        E.card ≤ M1 := by
      intro Z Z' proj E hinj hok
      let G1 := univ.filter
        (fun a : (Fin (e + 1) → F) × (Fin (e + A) → F) × (Fin A → F) =>
          f9 a.1 ∧ f9 a.2.1 ∧ f9 a.2.2 ∧ (∀ i j, a.1 i ≠ a.2.1 j) ∧
            z0 e a.2.2 = z0 e a.1 + z0 e Z + z0 e a.2.1 ∧
            z7 e (zc a.1 Z a.2.1 a.2.2) b = τ)
      let Vs := univ.filter (fun V : Fin A → F => f9 V ∧ z0 e V = z0 e Z1 + z0 e Z2)
      have hstep : E.card ≤ (G1 ×ˢ ((univ : Finset (Fin (e + 1) → F)) ×ˢ Vs)).card *
          (e.factorial * Fintype.card F ^ (A - e)) := by
        refine zf E _ (fun x => ((proj x).1, ((proj x).2.1, (proj x).2.2.2))) _
          (fun x hx => by
            obtain ⟨h1, h2, h3, h4, h5, h6, _, _, h9, h10⟩ := hok x hx
            exact mem_product.mpr
              ⟨f6 ⟨f8 _, h1, h2, h3, h4, h5, h6⟩, mem_product.mpr ⟨f8 _, f6 ⟨f8 _, h9, h10⟩⟩⟩)
          (fun ⟨a₀, ⟨y'₀, V₀⟩⟩ _ => (fA (fun x => (proj x).2.2.1)
            (fun x hx => by
              obtain ⟨hxE, heq⟩ := f5 hx; simp only [Prod.mk.injEq] at heq
              obtain ⟨_, _, _, _, _, _, h7, h8, _, _⟩ := hok x hxE; rw [heq.1, heq.2.1] at h8
              exact f6 ⟨f8 _, h7, h8⟩)
            (fun x₁ h1 x₂ h2 hu' => by
              have ep := (f5 h1).2.trans (f5 h2).2.symm; simp only [Prod.mk.injEq] at ep
              exact hinj (Prod.ext ep.1 (Prod.ext ep.2.1 (Prod.ext hu' ep.2.2))))).trans
            (ze _))
      have hG1 : G1.card ≤ e.factorial ^ 2 * Fintype.card F ^ (2 * A + e + 1 - bMin) :=
        z0A (by omega) (by omega) hAe Z b hb1 hb2 τ
      have hVs : Vs.card ≤ e.factorial * Fintype.card F ^ (A - e) := ze _
      simp only [card_product, card_univ, Fintype.card_fun, fT, hq]
        at hstep hG1 hVs
      calc E.card ≤ ((e.factorial ^ 2 * (2 ^ r) ^ (2 * A + e + 1 - bMin)) *
              ((2 ^ r) ^ (e + 1) * (e.factorial * (2 ^ r) ^ (A - e)))) *
              (e.factorial * (2 ^ r) ^ (A - e)) :=
            hstep.trans (zR _
              (fK hG1 (zL _ hVs)))
        _ = e.factorial ^ 4 * (2 ^ r) ^ ((2 * A + e + 1 - bMin) + (e + 1) + (A - e) + (A - e)) := by
            simp only [pow_add]; ring
        _ = M1 := by
            dsimp only [M1]; congr 2; omega
    have hE1 : E1.card ≤ M1 := by
      refine hlift1 Z1 Z2
        (fun x => ((x.1, x.2.2.1, x.2.2.2.1), (x.2.1, x.2.2.2.2.1, x.2.2.2.2.2))) E1
        (fun ⟨a1, a2, a3, a4, a5, a6⟩ ⟨b1, b2, b3, b4, b5, b6⟩ h => by
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩; rfl)
        (fun ⟨y, y', p, u, u', V⟩ hx => by
          obtain ⟨hxO, hpr⟩ := f5 hx
          obtain ⟨i1, _, _, _, i2, _, _, _, i3, _, w3, i4, _, _, _, s4, i5, _, _, _, s5,
            i6, _, _, _, s6⟩ := (f5 hxO).2
          exact ⟨i1, i3, i4, hnot_mem (subset_union_right.trans subset_union_left) w3,
            s4, hpr, i5, s5, i6, s6⟩)
    have hE2 : E2.card ≤ M1 := hlift1 Z2 Z1
      (fun x => ((x.2.1, x.2.2.1, x.2.2.2.2.1), (x.1, x.2.2.2.1, x.2.2.2.2.2))) E2
      (fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)
      (fun ⟨_, _, _, _, _, _⟩ hx => by
        obtain ⟨hxO, hpr⟩ := f5 hx
        obtain ⟨i1, _, _, _, i2, _, _, _, i3, _, w3, i4, _, _, _, s4, i5, _, _, _, s5,
          i6, _, _, _, s6⟩ := (f5 hxO).2
        exact ⟨i2, i3, i5, hnot_mem subset_union_right w3, s5, hpr, i4, s4, i6, s6⟩)
    have hE3 : E3.card ≤ M1 := by
      rw [show M1 = e.factorial ^ 4 * Fintype.card F ^ (4 * A + 2 - bMin) by rw [hq]]
      refine (card_le_card fun ⟨y, y', p, u, u', V⟩ hx => ?_).trans
        (z0U (by omega) (by omega) hAe Z1 Z2 b hb1 hb2 τ)
      obtain ⟨hxO, hpr⟩ := f5 hx
      obtain ⟨i1, _, _, _, i2, _, _, w2, i3, _, _, i4, _, _, _, s4, i5, _, _, w5, s5,
        i6, _, _, w6, s6⟩ := (f5 hxO).2
      have ul : ∀ {a b : Finset F}, a ⊆ a ∪ b := fun {_ _} => subset_union_left
      have sy : z1 y ⊆ W0 ∪ z1 y := subset_union_right
      have sy' : z1 y' ⊆ W0 ∪ z1 y ∪ z1 y' := subset_union_right
      exact f6 ⟨f8 _, i1, i2, i3, i4, i5, i6, hnot_mem sy w2,
        hnot_mem (sy.trans (ul.trans (ul.trans (ul.trans ul)))) w6,
        hnot_mem (sy'.trans (ul.trans (ul.trans ul))) w6,
        hnot_mem (sy.trans (ul.trans (ul.trans ul))) w5,
        hnot_mem (sy'.trans (ul.trans ul)) w5, s4, s5, s6, hpr⟩
    have hu := (card_le_card hcov).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  let Bad := Omega.filter (fun x => ∃ b ∈ Bset, ∃ τ ∈ Forb,
    z7 e (zc x.1 Z1 x.2.2.1 x.2.2.2.1) b = τ ∨
    z7 e (zc x.2.1 Z2 x.2.2.1 x.2.2.2.2.1) b = τ ∨
    z7 e (zi x.1 x.2.1 x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1) b = τ)
  have hBad_le : Bad.card ≤
      Bset.card * (Forb.card * (3 * (e.factorial ^ 4 * (2 ^ r) ^ (4 * A + 2 - bMin)))) := by
    have hsub : Bad ⊆ Bset.biUnion (fun b => Forb.biUnion (fun τ => Omega.filter (fun x =>
          z7 e (zc x.1 Z1 x.2.2.1 x.2.2.2.1) b = τ ∨
          z7 e (zc x.2.1 Z2 x.2.2.1 x.2.2.2.2.1) b = τ ∨
          z7 e (zi x.1 x.2.1 x.2.2.2.2.2 x.2.2.2.2.1 x.2.2.2.1) b = τ))) := by
      intro x hx; obtain ⟨hxO, b, hb, τ, hτ, hor⟩ := f5 hx
      exact mem_biUnion.mpr ⟨b, hb, mem_biUnion.mpr
        ⟨τ, hτ, f6 ⟨hxO, hor⟩⟩⟩
    calc Bad.card ≤ ∑ b ∈ Bset, (Forb.biUnion _).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ b ∈ Bset, ∑ τ ∈ Forb, (Omega.filter _).card := sum_le_sum (fun _ _ => card_biUnion_le)
      _ ≤ ∑ _b ∈ Bset, ∑ _τ ∈ Forb, 3 * (e.factorial ^ 4 * (2 ^ r) ^ (4 * A + 2 - bMin)) :=
          sum_le_sum (fun b hb => sum_le_sum (fun τ hτ => hsingle b hb τ hτ))
      _ = _ := by simp
  have hBad_lt : Bad.card < Omega.card := by
    have hBcard : Bset.card ≤ B + 1 := (card_filter_le _ _).trans (by simp)
    have hfac : e.factorial ≤ 2 ^ (e * e) := by
      calc e.factorial ≤ e ^ e := Nat.factorial_le_pow e
        _ ≤ (2 ^ e) ^ e := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) e
        _ = 2 ^ (e * e) := (pow_mul 2 e e).symm
    have hcoeff : (B + 1) * ((B + 1) * (d + 1) * 3 * e.factorial ^ 4) <
        2 ^ (2 * (B + 1) + (d + 1) + 2 + 4 * (e * e)) := by
      have c1 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
      have c2 : d + 1 ≤ 2 ^ (d + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have c3 : 3 ≤ 2 ^ 2 := by omega
      have c4 : e.factorial ^ 4 ≤ 2 ^ (4 * (e * e)) := by
        calc e.factorial ^ 4 ≤ (2 ^ (e * e)) ^ 4 := Nat.pow_le_pow_left hfac 4
          _ = 2 ^ (4 * (e * e)) := by rw [← pow_mul, mul_comm]
      have hpos : 0 < (B + 1) * (d + 1) * 3 * e.factorial ^ 4 := by
        have := Nat.factorial_pos e; positivity
      calc (B + 1) * ((B + 1) * (d + 1) * 3 * e.factorial ^ 4)
          < 2 ^ (B + 1) * ((B + 1) * (d + 1) * 3 * e.factorial ^ 4) :=
            Nat.mul_lt_mul_of_pos_right c1 hpos
        _ ≤ 2 ^ (B + 1) * (2 ^ (B + 1) * 2 ^ (d + 1) * 2 ^ 2 * 2 ^ (4 * (e * e))) := zL _ (fK
              (fK (fK c1.le c2) c3) c4)
        _ = 2 ^ (2 * (B + 1) + (d + 1) + 2 + 4 * (e * e)) := by
            simp only [← pow_add]; congr 1; omega
    have hBad_pow : Bad.card < 2 ^ (2 * (B + 1) + (d + 1) + 2 + 4 * (e * e) + r * (4 * A)) := by
      calc Bad.card
          ≤ (B + 1) * (((B + 1) * (d + 1) * (2 ^ r) ^ (d + 1)) *
              (3 * (e.factorial ^ 4 * (2 ^ r) ^ (4 * A + 2 - bMin)))) :=
            hBad_le.trans (fK hBcard (zR _ hForb))
        _ = ((B + 1) * ((B + 1) * (d + 1) * 3 * e.factorial ^ 4)) *
              (2 ^ r) ^ ((d + 1) + (4 * A + 2 - bMin)) := by
            rw [pow_add]; ring
        _ = ((B + 1) * ((B + 1) * (d + 1) * 3 * e.factorial ^ 4)) * 2 ^ (r * (4 * A)) := by
            rw [show (d + 1) + (4 * A + 2 - bMin) = 4 * A by omega, ← pow_mul]
        _ < 2 ^ (2 * (B + 1) + (d + 1) + 2 + 4 * (e * e)) * 2 ^ (r * (4 * A)) :=
            Nat.mul_lt_mul_of_pos_right hcoeff (by positivity)
        _ = 2 ^ (2 * (B + 1) + (d + 1) + 2 + 4 * (e * e) + r * (4 * A)) := (pow_add 2 _ _).symm
    refine hBad_pow.trans_le ((zQ (by omega) ?_).trans hOmega_pow)
    have h1 : 12 * A + 9 * e + 15 + 2 * (B + 1) + (d + 1) + 2 + 4 * (e * e) ≤ 2 * r := by
      have : B + 2 ≤ (B + 2) ^ 2 := Nat.le_self_pow (by omega) _
      have : 4 * e * e = 4 * (e * e) := Nat.mul_assoc 4 e e; omega
    have h2 : r * (4 * A + 2) = r * (4 * A) + 2 * r := by ring
    omega
  obtain ⟨⟨y, y', p, u, u', V⟩, hxmem⟩ : (Omega \ Bad).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun he => by
      have : Omega.card ≤ Bad.card := by
        have := sdiff_eq_empty_iff_subset.mp he; exact card_le_card this
      omega)
  obtain ⟨hxO, hxB⟩ := mem_sdiff.mp hxmem
  have hno : ∀ b : ℕ, bMin ≤ b → b ≤ B - bMin → z7 e (zc y Z1 p u) b ∉ Forb ∧
      z7 e (zc y' Z2 p u') b ∉ Forb ∧
      z7 e (zi y y' V u' u) b ∉ Forb := by
    intro b hb1 hb2; have hbB : b ∈ Bset := f6 ⟨mem_range.mpr (by omega), hb1, hb2⟩
    refine ⟨fun h => hxB (f6 ⟨hxO, b, hbB, _, h, Or.inl rfl⟩),
      fun h => hxB (f6 ⟨hxO, b, hbB, _, h, Or.inr (Or.inl rfl)⟩),
      fun h => hxB (f6 ⟨hxO, b, hbB, _, h, Or.inr (Or.inr rfl)⟩)⟩
  obtain ⟨hyI, hyH, hyH0, hyW, hy'I, hy'H, hy'H0, hy'W, hpI, hpH, hpW,
    huI, huH, huH1, huW, hsu, hu'I, hu'H, hu'H1, hu'W, hsu',
    hVI, hVH, _, hVW, hsV⟩ := (f5 hxO).2
  have dpair : ∀ {N1 N2 : ℕ} {w1 : Fin N1 → F} {w2 : Fin N2 → F} {U : Finset F},
      z1 w1 ⊆ U → (∀ j, w2 j ∉ U) → Disjoint (z1 w1) (z1 w2) :=
    fun hsub hnot => fS.mpr (fun a ha hb => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb; exact hnot j (hsub ha))
  have dZ12 : Disjoint (z1 Z1) (z1 Z2) := fS.mpr (fun a ha hb => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, hj⟩ := mem_image.mp hb; exact hZdisj i j hj.symm)
  have dZ1 : z1 Z1 ⊆ W0 := subset_union_left; have dZ2 : z1 Z2 ⊆ W0 := subset_union_right
  have dj_of : ∀ {N1 N2 : ℕ} {w1 : Fin N1 → F} {w2 : Fin N2 → F},
      Disjoint (z1 w1) (z1 w2) → ∀ i j, w1 i ≠ w2 j :=
    fun hd i j h => fS.mp hd
      (fC _ (f8 i))
      (h ▸ fC _ (f8 j))
  have sub1 : W0 ⊆ W0 ∪ z1 y := subset_union_left
  have sub2 : W0 ∪ z1 y ⊆ W0 ∪ z1 y ∪ z1 y' := subset_union_left
  have sub3 : W0 ∪ z1 y ∪ z1 y' ⊆ W0 ∪ z1 y ∪ z1 y' ∪ z1 p := subset_union_left
  have sub4 : W0 ∪ z1 y ∪ z1 y' ∪ z1 p ⊆
      W0 ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u := subset_union_left
  have sub5 : W0 ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u ⊆
      W0 ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u ∪ z1 u' := subset_union_left
  have r1 : z1 y ⊆ W0 ∪ z1 y := subset_union_right
  have r2 : z1 y' ⊆ W0 ∪ z1 y ∪ z1 y' := subset_union_right
  have r3 : z1 p ⊆ W0 ∪ z1 y ∪ z1 y' ∪ z1 p := subset_union_right
  have r4 : z1 u ⊆ W0 ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u := subset_union_right
  have r5 : z1 u' ⊆ W0 ∪ z1 y ∪ z1 y' ∪ z1 p ∪ z1 u ∪ z1 u' := subset_union_right
  have hmk1_valid : ∀ (ya : Fin (e + 1) → F) (Za : Fin (A + 1) → F) (ua : Fin A → F),
      f9 ya → (∀ i, ya i ∈ H) → (∀ i : Fin (e + 1), i.1 < d + 1 → ya i ∈ H0) →
      f9 Za → z1 Za ⊆ W0 →
      f9 ua → (∀ i, ua i ∈ H) → (∀ i : Fin A, A0 ≤ i.1 → ua i ∈ H1) →
      Disjoint (z1 Za) (z1 ya) → Disjoint (z1 Za) (z1 p) →
      Disjoint (z1 Za) (z1 ua) → Disjoint (z1 ya) (z1 p) →
      Disjoint (z1 ya) (z1 ua) → Disjoint (z1 p) (z1 ua) →
      z0 e ua = z0 e ya + z0 e Za + z0 e p →
      (∀ b : ℕ, bMin ≤ b → b ≤ B - bMin → z7 e (zc ya Za p ua) b ∉ Forb) →
      f9 (zc ya Za p ua) ∧ (∀ i, zc ya Za p ua i ∈ H ∪ z1 Z1 ∪ z1 Z2) ∧
        (∀ i : Fin B, i.1 ≤ d → zc ya Za p ua i ∈ H0) ∧
        (∀ i : Fin B, B - kEnd ≤ i.1 → zc ya Za p ua i ∈ H1) ∧
        z0 e (zc ya Za p ua) = 0 ∧
        (∀ b : ℕ, bMin ≤ b → b ≤ B - bMin → z7 e (zc ya Za p ua) b ∉ Forb) := by
    intro ya Za ua hyaI hyaH hyaH0 hZaI hZaW huaI huaH huaH1
      dZy dZp dZu dyp dyu dpu hsua hforb
    refine ⟨(zk
        (zk hyaI hZaI (dj_of dZy.symm))
        (zk hpI huaI (dj_of dpu))
        (fun i j => by
          dsimp only [z5]; split_ifs
          · exact dj_of dyp _ _
          · exact dj_of dyu _ _
          · exact dj_of dZp _ _
          · exact dj_of dZu _ _)).comp (finCongr _).injective,
      fun i => by
        have inH : ∀ z ∈ H, z ∈ H ∪ z1 Z1 ∪ z1 Z2 := fun z hz => fQ _ (fQ _ hz)
        dsimp only [zc, Function.comp_apply, finCongr_apply, Fin.cast, z5]
        split_ifs
        · exact inH _ (hyaH _)
        · rcases mem_union.mp (hZaW (fC _ (f8 _)))
            with h1 | h2
          · exact fQ _ (fR _ h1)
          · exact fR _ h2
        · exact inH _ (hpH _)
        · exact inH _ (huaH _),
      fun i hi => by
        have h1 : i.1 < (e + 1) + (A + 1) := by omega
        have h2 : i.1 < e + 1 := by omega
        simp only [zc, Function.comp_apply, finCongr_apply, Fin.cast, z5, dif_pos h1, dif_pos h2]
        exact hyaH0 _ (by dsimp only; omega),
      fun i hi => by
        have h1 : ¬ i.1 < (e + 1) + (A + 1) := by omega
        have h2 : ¬ i.1 - ((e + 1) + (A + 1)) < e + A := by omega
        simp only [zc, Function.comp_apply, finCongr_apply, Fin.cast, z5, dif_neg h1, dif_neg h2]
        exact huaH1 _ (by dsimp only [B, A] at hi ⊢; omega),
      by
        simp only [zc, z02, zp, hsua]
        ext l; simp only [Pi.add_apply, Pi.zero_apply]
        have c1 : z0 e ya l + z0 e ya l = 0 := zC2 _; have c2 : z0 e Za l + z0 e Za l = 0 := zC2 _
        have c3 : z0 e p l + z0 e p l = 0 := zC2 _
        linear_combination c1 + c2 + c3,
      hforb⟩
  refine ⟨zc y Z1 p u, zc y' Z2 p u', zi y y' V u' u, V,
    hmk1_valid y Z1 u hyI hyH hyH0 hZ1inj dZ1 huI huH huH1
      (dpair dZ1 hyW) (dpair (dZ1.trans (sub1.trans sub2)) hpW)
      (dpair (dZ1.trans (sub1.trans (sub2.trans sub3))) huW)
      (dpair (r1.trans sub2) hpW) (dpair (r1.trans (sub2.trans sub3)) huW)
      (dpair r3 huW) hsu (fun b h1 h2 => (hno b h1 h2).1),
    hmk1_valid y' Z2 u' hy'I hy'H hy'H0 hZ2inj dZ2 hu'I hu'H hu'H1
      (dpair (dZ2.trans sub1) hy'W) (dpair (dZ2.trans (sub1.trans sub2)) hpW)
      (dpair (dZ2.trans (sub1.trans (sub2.trans (sub3.trans sub4)))) hu'W)
      (dpair r2 hpW) (dpair (r2.trans (sub3.trans sub4)) hu'W)
      (dpair (r3.trans sub4) hu'W) hsu' (fun b h1 h2 => (hno b h1 h2).2.1),
    ⟨?_, ?_, ?_, ?_, ?_, fun b h1 h2 => (hno b h1 h2).2.2⟩,
    hVI, hVH,
    (dj_of (dpair (dZ1.trans (sub1.trans (sub2.trans (sub3.trans (sub4.trans sub5))))) hVW).symm),
    (dj_of (dpair (dZ2.trans (sub1.trans (sub2.trans (sub3.trans (sub4.trans sub5))))) hVW).symm),
    ?_⟩
  · refine (zk
      (zk hyI hy'I (dj_of (dpair r1 hy'W)))
      (zk hVI
        (zk hu'I huI (dj_of (dpair r4 hu'W).symm))
        (fun i j => by
          dsimp only [z5]; split_ifs
          · exact (dj_of (dpair r5 hVW) _ _).symm
          · exact (dj_of (dpair (r4.trans sub5) hVW) _ _).symm))
      (fun i j => by
        dsimp only [z5]; split_ifs
        · exact dj_of (dpair (r1.trans (sub2.trans (sub3.trans (sub4.trans sub5)))) hVW) _ _
        · exact dj_of (dpair (r1.trans (sub2.trans (sub3.trans sub4))) hu'W) _ _
        · exact dj_of (dpair (r1.trans (sub2.trans sub3)) huW) _ _
        · exact dj_of (dpair (r2.trans (sub3.trans (sub4.trans sub5))) hVW) _ _
        · exact dj_of (dpair (r2.trans (sub3.trans sub4)) hu'W) _ _
        · exact dj_of (dpair (r2.trans sub3) huW) _ _)).comp (finCongr _).injective
  · have inH : ∀ z ∈ H, z ∈ H ∪ z1 Z1 ∪ z1 Z2 := fun _ hz => fQ _ (fQ _ hz)
    exact zi_mem (fun j => inH _ (hyH j)) (fun j => inH _ (hy'H j)) (fun j => inH _ (hVH j))
      (fun j => inH _ (hu'H j)) (fun j => inH _ (huH j))
  · exact zi_head (by omega) hyH0
  · exact zi_tail rfl (Nat.mul_pos (by omega) (by omega)) huH1
  · simp only [zi, z02, zp, hsu, hsu', hsV]
    ext l; simp only [Pi.add_apply, Pi.zero_apply]
    have c1 : z0 e y l + z0 e y l = 0 := zC2 _; have c2 : z0 e y' l + z0 e y' l = 0 := zC2 _
    have c3 : z0 e Z1 l + z0 e Z1 l = 0 := zC2 _; have c4 : z0 e Z2 l + z0 e Z2 l = 0 := zC2 _
    have c5 : z0 e p l + z0 e p l = 0 := zC2 _
    linear_combination c1 + c2 + c3 + c4 + c5
  · exact zi_cancel y y' Z1 Z2 p u u' V dZ12 hyW hy'W hpW huW hu'W hVW
private def z3 {α : Type*} [DecidableEq α] {K : ℕ} (G : Fin K → Finset α)
    (c : Fin K → Bool) : Finset α :=
  (univ.filter (fun j : Fin K => c j = true)).fold symmDiff ∅ G
private lemma z0k {α : Type*} [DecidableEq α] {K : ℕ} (G : Fin K → Finset α) :
    z3 G (fun _ => false) = ∅ := by
  simp [z3]
private lemma zs {α : Type*} [DecidableEq α] {K : ℕ} (G : Fin K → Finset α)
    (c₁ c₂ : Fin K → Bool) :
    z3 G (fun j => xor (c₁ j) (c₂ j)) = symmDiff (z3 G c₁) (z3 G c₂) := by
  have h0 : ∀ (U : Finset (Fin K)),
      (U.filter (fun j => xor (c₁ j) (c₂ j) = true)).fold symmDiff ∅ G =
        symmDiff ((U.filter (fun j => c₁ j = true)).fold symmDiff ∅ G)
          ((U.filter (fun j => c₂ j = true)).fold symmDiff ∅ G) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      simp only [filter_insert]
      have na : ∀ (P : Fin K → Prop) [DecidablePred P], a ∉ U.filter P := fun _ _ h => ha (f5 h).1
      cases hc1 : c₁ a <;> cases hc2 : c₂ a
      · simp only [Bool.false_eq_true, bne_self_eq_false, ↓reduceIte, ih]
      · have hft : xor false true = true := rfl
        simp only [hft, Bool.false_eq_true, ↓reduceIte, fold_insert (na _), ih, symmDiff_left_comm]
      · have htf : xor true false = true := rfl
        simp only [htf, Bool.false_eq_true, ↓reduceIte, fold_insert (na _), ih, symmDiff_assoc]
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, fold_insert (na _), ih]
        rw [fG, symmDiff_self, bot_symmDiff]
  exact h0 univ
private lemma z0b {α : Type*} [DecidableEq α] {K : ℕ} (G : Fin K → Finset α)
    (j₀ : Fin K) :
    z3 G (fun j => if j = j₀ then true else false) = G j₀ := by
  have hf : univ.filter (fun j : Fin K => (if j = j₀ then true else false) = true) =
      {j₀} := by ext j; by_cases h : j = j₀ <;> simp [h]
  dsimp only [z3]; rw [hf]; simp
private lemma z0y {α : Type*} [DecidableEq α] {K : ℕ}
    {G : Fin K → Finset α} {X Y : Finset α} (hX : ∃ c, z3 G c = X) (hY : ∃ c, z3 G c = Y) :
    ∃ c, z3 G c = symmDiff X Y := by
  obtain ⟨c₁, rfl⟩ := hX; obtain ⟨c₂, rfl⟩ := hY; exact ⟨fun j => xor (c₁ j) (c₂ j), zs G c₁ c₂⟩
private lemma z0F {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hX : Even X.card) (hY : Even Y.card) : Even (symmDiff X Y).card := by
  have h1 : symmDiff X Y = (X \ Y) ∪ (Y \ X) := rfl
  have hd : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff; rw [h1, fF hd]
  have a1 := fV X Y; have a2 := fV Y X
  rw [Finset.inter_comm Y X] at a2; obtain ⟨k1, hk1⟩ := hX; obtain ⟨k2, hk2⟩ := hY
  exact ⟨k1 + k2 - (X ∩ Y).card, by omega⟩
private lemma z0M {F : Type*} [CommRing F] [CharP F 2] [DecidableEq F]
    {e K : ℕ} (G : Fin K → Finset F) (heven : ∀ j, Even (G j).card) (hsyn : ∀ j, zg e (G j) = 0)
    (c : Fin K → Bool) :
    Even (z3 G c).card ∧ zg e (z3 G c) = 0 := by
  have h0 : ∀ (U : Finset (Fin K)),
      Even (U.fold symmDiff ∅ G).card ∧ zg e (U.fold symmDiff ∅ G) = 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨Even.zero, ?_⟩; ext l; simp [zg]
    | @insert a U ha ih =>
      rw [fold_insert ha]; exact ⟨z0F (heven a) ih.1, by rw [z05, hsyn a, ih.2, add_zero]⟩
  exact h0 _
private lemma z01 {α : Type*} [DecidableEq α] {K : ℕ} (G : Fin K → Finset α)
    (S : Finset α) (hsub : ∀ j, G j ⊆ S) (c : Fin K → Bool) :
    z3 G c ⊆ S := by
  have h0 : ∀ (U : Finset (Fin K)), U.fold symmDiff ∅ G ⊆ S := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [fold_insert ha]; exact fE.trans (union_subset (hsub a) ih)
  exact h0 _
private lemma z0K {α : Type*} [DecidableEq α] {B : ℕ}
    (Valid : (Fin B → α) → Prop) (Sep : (Fin B → α) → (Fin B → α) → Prop)
    (S : Finset α) (hvalid_sub : ∀ g, Valid g → z1 g ⊆ S) :
    ∃ (K : ℕ) (gens : Fin K → (Fin B → α)), K ≤ S.card ∧ (∀ j, Valid (gens j)) ∧
      f9 (z3 (fun j => z1 (gens j))) ∧
      (∀ j₁ j₂ : Fin K, j₁.1 < j₂.1 → Sep (gens j₁) (gens j₂)) ∧
      (∀ g : Fin B → α, Valid g → (∀ j : Fin K, Sep (gens j) g) →
        ∃ c : Fin K → Bool, z3 (fun j => z1 (gens j)) c = z1 g) := by
  let Good (K : ℕ) : Prop := ∃ gens : Fin K → (Fin B → α), (∀ j, Valid (gens j)) ∧
      f9 (z3 (fun j => z1 (gens j))) ∧
      (∀ j₁ j₂ : Fin K, j₁.1 < j₂.1 → Sep (gens j₁) (gens j₂))
  have h8 : ∀ K, Good K → K ≤ S.card := by
    rintro K ⟨gens, hV, hinj, _⟩
    have u0 : 2 ^ K ≤ 2 ^ S.card := by
      calc 2 ^ K = Fintype.card (Fin K → Bool) := by simp
        _ ≤ S.powerset.card := by
            rw [← card_univ]
            exact fA (z3 (fun j => z1 (gens j)))
              (fun c _ => Finset.mem_powerset.mpr (z01 _ S (fun j => hvalid_sub _ (hV j)) c))
              (fun a _ b _ h => hinj h)
        _ = 2 ^ S.card := Finset.card_powerset S
    exact (Nat.pow_le_pow_iff_right (by omega)).mp u0
  have h6 : ∀ {K : ℕ} (gens : Fin K → (Fin B → α)), (∀ j, Valid (gens j)) →
      f9 (z3 (fun j => z1 (gens j))) →
      (∀ j₁ j₂ : Fin K, j₁.1 < j₂.1 → Sep (gens j₁) (gens j₂)) →
      ∀ g, Valid g → (∀ j, Sep (gens j) g) →
      (¬ ∃ c, z3 (fun j => z1 (gens j)) c = z1 g) →
      Good (K + 1) := by
    intro K gens hV hinj hS g hg hsep hnot; let h5 : Fin (K + 1) → (Fin B → α) := Fin.snoc gens g
    have hV' : ∀ j : Fin (K + 1), Valid (h5 j) := fun j =>
      Fin.lastCases (motive := fun j => Valid (h5 j))
        (by simpa [h5] using hg) (fun i => by simpa [h5] using hV i) j
    refine ⟨h5, hV', ?_, ?_⟩
    · intro c₁ c₂ heq
      have h7 : ∀ c : Fin (K + 1) → Bool, z3 (fun j => z1 (h5 j)) c = if c (Fin.last K) = true then
              symmDiff (z1 g) (z3 (fun j => z1 (gens j)) (Fin.init c))
            else z3 (fun j => z1 (gens j)) (Fin.init c) := by
        intro c; dsimp only [z3]
        have h9 : univ.filter (fun j : Fin (K + 1) => c j = true) =
            (if c (Fin.last K) = true then {Fin.last K} else ∅) ∪
            (univ.filter (fun i : Fin K => c i.castSucc = true)).map
              ⟨Fin.castSucc, Fin.castSucc_injective K⟩ := by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j
          · by_cases h : c (Fin.last K) = true <;> simp [h, Fin.castSucc_ne_last]
          · by_cases h : c (Fin.last K) = true <;> simp [h, Fin.castSucc_ne_last i]
        rw [h9]
        have u1 : ((univ.filter (fun i : Fin K => c i.castSucc = true)).map
            ⟨Fin.castSucc, Fin.castSucc_injective K⟩).fold symmDiff ∅ (fun j => z1 (h5 j)) =
            (univ.filter (fun i : Fin K => Fin.init c i = true)).fold symmDiff ∅
            (fun i => z1 (gens i)) := by
          rw [Finset.fold_map]
          have hfn : ((fun j => z1 (h5 j)) ∘
              (⟨Fin.castSucc, Fin.castSucc_injective K⟩ : Fin K ↪ Fin (K + 1))) =
              fun i => z1 (gens i) := by ext i x; simp [h5]
          rw [hfn]; rfl
        by_cases hc : c (Fin.last K) = true
        · simp only [if_pos hc, Finset.singleton_union]
          rw [fold_insert (by simp [Fin.castSucc_ne_last]), u1]; simp [h5]
        · simp only [if_neg hc, Finset.empty_union, u1]
      rw [h7 c₁, h7 c₂] at heq
      by_cases h1 : c₁ (Fin.last K) = true <;> by_cases h2 : c₂ (Fin.last K) = true
      · simp only [if_pos h1, if_pos h2] at heq
        have u3 : z3 (fun j => z1 (gens j)) (Fin.init c₁) =
            z3 (fun j => z1 (gens j)) (Fin.init c₂) := by
          rw [← fL (z1 g) (z3 _ (Fin.init c₁)), heq, fL]
        exact funext (Fin.lastCases (h1.trans h2.symm) (congrFun (hinj u3)))
      · simp only [if_pos h1, if_neg h2] at heq
        exact False.elim (hnot ⟨fun i => xor (Fin.init c₁ i) (Fin.init c₂ i), by
          rw [zs, ← heq, symmDiff_comm (z1 g), fL]⟩)
      · simp only [if_neg h1, if_pos h2] at heq
        exact False.elim (hnot ⟨fun i => xor (Fin.init c₂ i) (Fin.init c₁ i), by
          rw [zs, ← heq.symm, symmDiff_comm (z1 g), fL]⟩)
      · simp only [if_neg h1, if_neg h2] at heq; simp only [Bool.not_eq_true] at h1 h2
        exact funext (Fin.lastCases (h1.trans h2.symm) (congrFun (hinj heq)))
    · intro j₁ j₂; refine Fin.lastCases ?_ (fun i₂ => ?_) j₂
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _))
          (fun i₁ _ => by simpa [h5] using hsep i₁) j₁
      · refine Fin.lastCases (fun h => by have := i₂.2; simp at h; omega)
          (fun i₁ h => by simpa [h5] using hS i₁ i₂ (by simpa using h)) j₁
  have u4 : ∀ rem : ℕ, Good (S.card - rem) → ∃ K ≤ S.card, ∃ gens : Fin K → (Fin B → α), (∀ j,
        Valid (gens j)) ∧
        f9 (z3 (fun j => z1 (gens j))) ∧
        (∀ j₁ j₂ : Fin K, j₁.1 < j₂.1 → Sep (gens j₁) (gens j₂)) ∧
        (∀ g, Valid g → (∀ j, Sep (gens j) g) → ∃ c, z3 (fun j => z1 (gens j)) c = z1 g) := by
    intro rem
    induction rem with
    | zero =>
      rintro ⟨gens, hV, hinj, hS⟩
      refine ⟨S.card - 0, by omega, gens, hV, hinj, hS, fun g hg hsep => ?_⟩
      by_contra hnot
      have := h8 _ (h6 gens hV hinj hS g hg hsep hnot); omega
    | succ rem' ih =>
      intro hG
      by_cases hrem : S.card ≤ rem'
      · have heq : S.card - (rem' + 1) = S.card - rem' := (by omega); exact ih (heq ▸ hG)
      · obtain ⟨gens, hV, hinj, hS⟩ := hG
        by_cases hext : ∃ g, Valid g ∧ (∀ j, Sep (gens j) g) ∧
            ¬ ∃ c, z3 (fun j => z1 (gens j)) c = z1 g
        · obtain ⟨g, hg, hsep, hnot⟩ := hext
          have u2 : S.card - (rem' + 1) + 1 = S.card - rem' := by omega
          exact ih (u2 ▸ h6 gens hV hinj hS g hg hsep hnot)
        · exact ⟨S.card - (rem' + 1), by omega, gens, hV, hinj, hS,
            fun g hg hs => Classical.not_not.mp fun hn => hext ⟨g, hg, hs, hn⟩⟩
  have h0 : Good (S.card - S.card) := by
    rw [Nat.sub_self]
    exact ⟨Fin.elim0, fun i => i.elim0, fun a b _ => funext fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨K, hK, gens, h1, h2, h3, h4⟩ := u4 S.card h0; exact ⟨K, gens, hK, h1, h2, h3, h4⟩
private def zK {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool := fun i => xor (u i) (v i)
private def z09 {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) := univ.filter (fun i => u i = true)
private def zm {n : ℕ} (X : Finset (Fin n)) : Fin n → Bool := fun i => if i ∈ X then true else false
private lemma z0G {n : ℕ} (u : Fin n → Bool) : zm (z09 u) = u := by
  ext i; simp only [zm, z09, f4, f8, true_and]
  cases u i <;> simp
private lemma zT {n : ℕ} (X Y : Finset (Fin n)) :
    hammingDistBool (zm X) (zm Y) = (symmDiff X Y).card := by
  dsimp only [hammingDistBool]; congr 1; ext i
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [mem_symmDiff, zm, hx, hy]
private def za {n B : ℕ} (g : Fin B → Fin n) (b : ℕ) : Finset (Fin n) :=
  (univ.filter (fun i : Fin B => i.1 < b)).image g
private def zw {n B : ℕ} (g : Fin B → Fin n) (b : ℕ) : Finset (Fin n) :=
  (univ.filter (fun i : Fin B => b ≤ i.1)).image g
private lemma z0I {n B : ℕ} {g : Fin B → Fin n} (hg : f9 g)
    (b : ℕ) : symmDiff (z1 g) (za g b) = zw g b := by
  ext x; simp only [mem_symmDiff, z1, za, zw, mem_image, f4, f8, true_and]
  constructor
  · rintro (⟨⟨i, rfl⟩, hnot⟩ | ⟨⟨i, _, rfl⟩, hnot⟩)
    · exact ⟨i, by by_contra h; exact hnot ⟨i, by omega, rfl⟩, rfl⟩
    · exact False.elim (hnot ⟨i, rfl⟩)
  · rintro ⟨i, hbi, rfl⟩
    exact Or.inl ⟨⟨i, rfl⟩, fun ⟨j, hjb, hj⟩ => by have := hg hj; subst this; omega⟩
private lemma zz {n B : ℕ} {g : Fin B → Fin n} (hg : f9 g)
    {b : ℕ} (hb : b ≤ B) : (za g b).card = b := by
  dsimp only [za]; rw [fB _ hg]
  calc (univ.filter (fun i : Fin B => i.1 < b)).card
      = (range b).card := card_bij (fun i _ => i.1)
          (fun i hi => mem_range.mpr (f5 hi).2)
          (fun i _ j _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, Nat.lt_of_lt_of_le (mem_range.mp hk) hb⟩,
            f6 ⟨f8 _, mem_range.mp hk⟩, rfl⟩)
    _ = b := card_range b
private lemma zA {n B : ℕ} {g : Fin B → Fin n} (hg : f9 g)
    {b : ℕ} (hb : b ≤ B) : (zw g b).card = B - b := by
  dsimp only [zw]; rw [fB _ hg]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin B)))
    (fun i : Fin B => i.1 < b)
  have heq : univ.filter (fun i : Fin B => ¬ i.1 < b) =
      univ.filter (fun i : Fin B => b ≤ i.1) := by ext i; simp
  rw [heq, card_fin] at this; have hp := zz hg hb; dsimp only [za] at hp; rw [fB _ hg] at hp; omega
private lemma z0l {n B : ℕ} {g : Fin B → Fin n} (hg : f9 g)
    {b₁ b₂ : ℕ} (hb₁ : b₁ ≤ B) (hb₂ : b₂ ≤ B) :
    (symmDiff (za g b₁) (za g b₂)).card = max b₁ b₂ - min b₁ b₂ := by
  have h0 : symmDiff (za g b₁) (za g b₂) =
      (univ.filter (fun i : Fin B => min b₁ b₂ ≤ i.1 ∧ i.1 < max b₁ b₂)).image g := by
    ext x; simp only [mem_symmDiff, za, mem_image, f4, f8, true_and]
    constructor
    · rintro (⟨⟨i, h1, rfl⟩, hn⟩ | ⟨⟨i, h2, rfl⟩, hn⟩)
      · have : ¬ i.1 < b₂ := fun h => hn ⟨i, h, rfl⟩; exact ⟨i, ⟨by omega, by omega⟩, rfl⟩
      · have : ¬ i.1 < b₁ := fun h => hn ⟨i, h, rfl⟩; exact ⟨i, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      by_cases h : b₁ ≤ b₂
      · exact Or.inr ⟨⟨i, by omega, rfl⟩, fun ⟨j, hj, he⟩ => by cases hg he; omega⟩
      · exact Or.inl ⟨⟨i, by omega, rfl⟩, fun ⟨j, hj, he⟩ => by cases hg he; omega⟩
  rw [h0, fB _ hg]
  calc (univ.filter (fun i : Fin B => min b₁ b₂ ≤ i.1 ∧ i.1 < max b₁ b₂)).card
      = (range (max b₁ b₂ - min b₁ b₂)).card := card_bij (fun i _ => i.1 - min b₁ b₂)
          (fun i hi => by have := (f5 hi).2; exact mem_range.mpr (by
            omega))
          (fun i hi j hj h => by
            have := (f5 hi).2; have := (f5 hj).2; exact Fin.ext (by omega))
          (fun k hk => by
            have := mem_range.mp hk
            exact ⟨⟨min b₁ b₂ + k, by omega⟩, f6 ⟨f8 _, by dsimp; omega, by dsimp; omega⟩,
              by dsimp; omega⟩)
    _ = max b₁ b₂ - min b₁ b₂ := card_range _
private lemma z0E (d : ℕ) (hd : 1 ≤ d) : ∃ (M R0 m0 : ℕ), 3 ≤ M ∧
      ∀ m : ℕ, m0 ≤ m → ∃ (K : ℕ) (h4 : Fin K → (Fin (2 * M) → Fin m)), 2 ≤ K ∧ (∀ j, f9 (h4 j)) ∧
          (∀ j₁ j₂ : Fin K, ∀ i₁ i₂ : Fin (2 * M),
            i₁.1 ≤ d → 2 * M - (d + 1) ≤ i₂.1 → h4 j₁ i₁ ≠ h4 j₂ i₂) ∧
          f9 (z3 (fun j => z1 (h4 j))) ∧
          (∀ c : Fin K → Bool, (∃ j, c j = true) → 4 * d + 6 ≤ (z3 (fun j => z1 (h4 j)) c).card) ∧
          (∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ b₁ b₂ : ℕ, d + 3 ≤ b₁ → b₁ ≤ 2 * M - (d + 3) →
              d + 3 ≤ b₂ → b₂ ≤ 2 * M - (d + 3) →
              ∀ c : Fin K → Bool, d < (symmDiff (z3 (fun j => z1 (h4 j)) c)
                  (symmDiff (za (h4 j₁) b₁) (za (h4 j₂) b₂))).card) ∧
          (∀ X : Finset (Fin m), ∃ c : Fin K → Bool,
            (symmDiff X (z3 (fun j => z1 (h4 j)) c)).card ≤ R0) := by
  set e : ℕ := 2 * ((3 * d + 7) / 2)
  have w6 : 3 * d + 6 ≤ e := (by omega); have k9 : Even e := ⟨(3 * d + 7) / 2, by omega⟩
  set L : ℕ := Nat.log 2 (2 * e - 1) + 1
  have hexp : 2 * e - 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) _
  have hL : 3 ≤ L := by
    by_contra hlt
    have : 2 ^ L ≤ 2 ^ 2 := zQ (by omega) (by omega); omega
  set u5 : ℕ := 2 * (d / 2 + 1)
  have w7 : d + 1 ≤ u5 := (by omega); have u2 : Even u5 := ⟨d / 2 + 1, by omega⟩
  set A0 : ℕ := (e + 2) * 2 ^ (L - 1)
  have u8 : Even A0 := by
    have h2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
      rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
    exact ⟨(e + 2) * 2 ^ (L - 2), by dsimp only [A0]; rw [h2]; ring⟩
  set A : ℕ := A0 + u5; have v2 : Even A := u8.add u2; set B : ℕ := 3 * A + 2 * e + 2
  have v3 : Even B := by
    obtain ⟨a, ha⟩ := v2; exact ⟨3 * a + e + 1, by omega⟩
  set M : ℕ := B / 2
  have hBM : 2 * M = B := by obtain ⟨k, hk⟩ := v3; omega
  set r0 : ℕ := 4 * (B + 2) ^ 2 + 4 * e * e + (e + 2) * (2 * L) + 30
  refine ⟨M, 2 * A + 2, 2 ^ (r0 - 1), by omega, fun m hm => ?_⟩
  set r : ℕ := Nat.log 2 m + 1; have u9 : 0 < m := lt_of_lt_of_le Nat.one_le_two_pow hm
  have v7 : m < 2 ^ r := Nat.lt_pow_succ_log_self (by omega) m
  have w8 : 2 ^ (r - 1) ≤ m := Nat.pow_log_le_self 2 (Nat.ne_of_gt u9)
  have hr : r0 ≤ r := by
    have : 2 ^ (r0 - 1) < 2 ^ r := hm.trans_lt v7
    have := (Nat.pow_lt_pow_iff_right (by omega)).mp this; omega
  let F := zGF r
  have hr4 : 4 ≤ r := (by omega); have hq : Fintype.card F = 2 ^ r := zl r (by omega)
  let H : Finset F := univ.filter (fun x : F => z2 r x = 0)
  have u3 : H.card = 2 ^ (r - 1) := zH r (by omega)
  obtain ⟨α, hH0, hH1, hHdisj⟩ := z0J (r := r) (by omega)
  let H0 : Finset F := H.filter (fun x => z2 r (α * x) = 0)
  let H1 : Finset F := H.filter (fun x => z2 r (α * x) = 1)
  have w0 : m - H.card ≤ (univ \ H).card := by
    rw [fU (subset_univ H), card_univ, hq, u3]; omega
  obtain ⟨T, hTsub, hTcard⟩ := fW w0; let S : Finset F := H ∪ T
  have hHS : H ⊆ S := subset_union_left
  have w1 : S.card = m := by
    rw [fF
      (fS.mpr (fun x hx hxt => (mem_sdiff.mp (hTsub hxt)).2 hx)),
      u3, hTcard]; omega
  let Valid (g : Fin B → F) : Prop := f9 g ∧ (∀ i, g i ∈ S) ∧ (∀ i : Fin B, i.1 ≤ d → g i ∈ H0) ∧
      (∀ i : Fin B, B - u5 ≤ i.1 → g i ∈ H1) ∧
      z0 e g = 0
  let Sep (g₁ g₂ : Fin B → F) : Prop :=
    ∀ b₁ b₂ : ℕ, d + 3 ≤ b₁ → b₁ ≤ B - (d + 3) → d + 3 ≤ b₂ → b₂ ≤ B - (d + 3) →
      ∀ E : Finset F, E.card ≤ d → z7 e g₂ b₂ ≠ z7 e g₁ b₁ + zg e E
  obtain ⟨K, fg, hKm, hfgV, hfgInj, hfgSep, hfgMax⟩ := z0K Valid Sep S (fun g hg x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hg.2.1 i)
  let SmallE : Finset (Finset F) := univ.filter (fun E : Finset F => E.card ≤ d)
  let Bset : Finset ℕ := (range (B + 1)).filter (fun b => d + 3 ≤ b ∧ b ≤ B - (d + 3))
  let Forb : Finset (Fin e → F) := univ.biUnion (fun j : Fin K =>
    Bset.biUnion (fun b => SmallE.image (fun E => z7 e (fg j) b + zg e E)))
  have w9 : Forb.card ≤ (B + 1) * (d + 1) * (2 ^ r) ^ (d + 1) := by
    have hE : SmallE.card ≤ (d + 1) * (2 ^ r) ^ d := by simpa [SmallE, hq] using z0i (α := F) d
    have hB : Bset.card ≤ B + 1 := (card_filter_le _ _).trans (by rw [card_range])
    have hKq : K ≤ 2 ^ r := by omega
    calc Forb.card ≤ ∑ _j : Fin K, ∑ _b ∈ Bset, SmallE.card :=
          card_biUnion_le.trans (sum_le_sum (fun _ _ =>
            card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))))
      _ = K * (Bset.card * SmallE.card) := by simp only [sum_const, card_univ, fT, smul_eq_mul]
      _ ≤ (2 ^ r) * ((B + 1) * ((d + 1) * (2 ^ r) ^ d)) := fK hKq (fK hB hE)
      _ = (B + 1) * (d + 1) * (2 ^ r) ^ (d + 1) := by rw [pow_succ]; ring
  let h3 : Fin K → Finset F := fun j => z1 (fg j)
  have u4 : ∀ Z1 Z2 : Fin (A + 1) → F, f9 Z1 → f9 Z2 → (∀ i j, Z1 i ≠ Z2 j) →
      (∀ i, Z1 i ∈ S) → (∀ i, Z2 i ∈ S) →
      z2 r (∑ i, Z1 i) = 0 → z2 r (∑ i, Z2 i) = 0 →
      ∃ V : Finset F, V ⊆ H ∧ V.card = A ∧ Disjoint V (z1 Z1) ∧ Disjoint V (z1 Z2) ∧
        ∃ c : Fin K → Bool, z3 h3 c = symmDiff (symmDiff (z1 Z1) (z1 Z2)) V := by
    intro Z1 Z2 h1I h2I h12 h1S h2S h1T h2T
    obtain ⟨g1, g2, g3, V, hg1, hg2, hg3, hVI, hVH, hVZ1, hVZ2, hsd⟩ :=
      z0T hd w6 hL hexp w7 α hH0 hH1 hr Forb w9
        Z1 Z2 h1I h2I h12 h1T h2T
    have u1 : ∀ g : Fin B → F, (f9 g ∧ (∀ i, g i ∈ H ∪ z1 Z1 ∪ z1 Z2) ∧
          (∀ i : Fin B, i.1 ≤ d → g i ∈ H0) ∧ (∀ i : Fin B, B - u5 ≤ i.1 → g i ∈ H1) ∧
          z0 e g = 0 ∧ (∀ b, d + 3 ≤ b → b ≤ B - (d + 3) → z7 e g b ∉ Forb)) →
        ∃ c, z3 h3 c = z1 g := by
      intro g ⟨gI, gS, g0, g1', gsyn, gF⟩
      refine hfgMax g ⟨gI, fun i => ?_, g0, g1', gsyn⟩ (fun j b1 b2 hb11 hb12 hb21 hb22 E hE he =>
        gF b2 hb21 hb22 (mem_biUnion.mpr ⟨j, f8 _, mem_biUnion.mpr ⟨b1, f6
            ⟨mem_range.mpr (by omega), hb11, hb12⟩,
            mem_image.mpr ⟨E, f6 ⟨f8 _, hE⟩, he.symm⟩⟩⟩))
      rcases mem_union.mp (gS i) with h | h
      · rcases mem_union.mp h with h' | h'
        · exact hHS h'
        · obtain ⟨k, _, hk⟩ := mem_image.mp h'; exact hk ▸ h1S k
      · obtain ⟨k, _, hk⟩ := mem_image.mp h; exact hk ▸ h2S k
    refine ⟨z1 V, fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hVH i,
      by rw [z1, fB _ hVI, card_univ, fT],
      fS.mpr (fun x hx hy => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        obtain ⟨j, _, hj⟩ := mem_image.mp hy; exact hVZ1 i j hj.symm),
      fS.mpr (fun x hx hy => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        obtain ⟨j, _, hj⟩ := mem_image.mp hy; exact hVZ2 i j hj.symm),
      hsd ▸ z0y
        (z0y (u1 g1 hg1) (u1 g2 hg2)) (u1 g3 hg3)⟩
  have h6 : ∀ {N : ℕ} (U : Finset F), U.card = N → ∃ f : Fin N → F, f9 f ∧ z1 f = U := fun U hU =>
    let eqv : Fin _ ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU])).symm
    ⟨fun i => (eqv i).1, fun _ _ h => eqv.injective (zE h), Finset.ext fun x => by
      simp only [z1, mem_image, f8, true_and]; exact ⟨fun ⟨i, hi⟩ => hi ▸ (eqv i).2,
        fun hx => ⟨eqv.symm ⟨x, hx⟩, congrArg Subtype.val (eqv.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
  have hcov : ∀ X : Finset F, X ⊆ S →
      ∃ c : Fin K → Bool, (symmDiff X (z3 h3 c)).card ≤ 2 * A + 2 := by
    intro X hXS
    have k0 : ∀ k : ℕ, ∀ Y : Finset F, Y ⊆ S → (Y \ H).card = k →
        ∃ c, (symmDiff Y (z3 h3 c) \ H).card ≤ 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro Y hYS hk
        by_cases hk1 : k ≤ 1
        · exact ⟨fun _ => false, by rw [z0k, ← bot_eq_empty, symmDiff_bot]; omega⟩
        · obtain ⟨z₁, hz₁⟩ : (Y \ H).Nonempty := card_pos.mp (by omega)
          obtain ⟨z₂, hz₂⟩ : ((Y \ H).erase z₁).Nonempty := card_pos.mp (by rw [fO hz₁]; omega)
          have v8 : z₁ ≠ z₂ := (mem_erase.mp hz₂).1.symm
          have hz₂' : z₂ ∈ Y \ H := (mem_erase.mp hz₂).2
          have htr1 : z2 r z₁ = 1 := (zr r (by omega) z₁).resolve_left
              (fun h0 => (mem_sdiff.mp hz₁).2 (f6 ⟨f8 _, h0⟩))
          have htr2 : z2 r z₂ = 1 := (zr r (by omega) z₂).resolve_left
              (fun h0 => (mem_sdiff.mp hz₂').2 (f6 ⟨f8 _, h0⟩))
          have hHbig : 2 * A + 2 ≤ H.card := by
            rw [u3]
            have : B ≤ (B + 2) ^ 2 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) _)
            exact (show 2 * A + 2 ≤ r - 1 by omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
          obtain ⟨P1, hP1H, hP1c⟩ := fW (s := H) (n := A - 1) (by omega)
          obtain ⟨P2, hP2H, hP2c⟩ := fW (s := H \ P1) (n := A + 1)
            (by rw [fU hP1H]; omega)
          let U1 : Finset F := insert z₁ (insert z₂ P1)
          have w2 : z₁ ∉ insert z₂ P1 := by
            simp only [mem_insert, v8, false_or]; exact fun h => (mem_sdiff.mp hz₁).2 (hP1H h)
          have w3 : z₂ ∉ P1 := fun h => (mem_sdiff.mp hz₂').2 (hP1H h)
          have v4 : U1.card = A + 1 := by
            rw [card_insert_of_notMem w2, card_insert_of_notMem w3, hP1c]; omega
          obtain ⟨Z1, hZ1I, hZ1img⟩ := h6 U1 v4; obtain ⟨Z2, hZ2I, hZ2img⟩ := h6 P2 hP2c
          have hZdisj : ∀ i j, Z1 i ≠ Z2 j := by
            intro i j he; have m1 : Z1 i ∈ U1 := hZ1img ▸ fC _ (f8 i)
            have m2 : Z1 i ∈ H \ P1 := hP2H (he ▸ hZ2img ▸ fC _ (f8 j))
            rcases mem_insert.mp m1 with rfl | m1'
            · exact (mem_sdiff.mp hz₁).2 (mem_sdiff.mp m2).1
            · rcases mem_insert.mp m1' with rfl | m1''
              · exact (mem_sdiff.mp hz₂').2 (mem_sdiff.mp m2).1
              · exact (mem_sdiff.mp m2).2 m1''
          have k1 : z2 r (∑ i, Z1 i) = 0 := by
            have hs : (∑ x ∈ z1 Z1, x) = ∑ i, Z1 i := sum_image (f := id) (fun a _ b _ h => hZ1I h)
            rw [← hs, hZ1img, sum_insert w2, sum_insert w3, zj, zj, htr1, htr2, zq,
              sum_eq_zero (fun x hx => (f5 (hP1H hx)).2),
              add_zero, zC2]
          have k2 : z2 r (∑ i, Z2 i) = 0 := by
            have hs : (∑ x ∈ z1 Z2, x) = ∑ i, Z2 i := sum_image (f := id) (fun a _ b _ h => hZ2I h)
            rw [← hs, hZ2img, zq]; exact sum_eq_zero (fun x hx => (f5 (mem_sdiff.mp (hP2H hx)).1).2)
          obtain ⟨V, hVH, _, _, _, c₀, hc₀⟩ := u4 Z1 Z2 hZ1I hZ2I hZdisj
            (fun i => by
              have m1 : Z1 i ∈ U1 := hZ1img ▸ fC _ (f8 i)
              rcases mem_insert.mp m1 with rfl | m1'
              · exact hYS (mem_sdiff.mp hz₁).1
              · rcases mem_insert.mp m1' with rfl | m1''
                · exact hYS (mem_sdiff.mp hz₂').1
                · exact hHS (hP1H m1''))
            (fun i => hHS (mem_sdiff.mp (hP2H (hZ2img ▸ fC _ (f8 i)))).1)
            k1 k2
          let Y' := symmDiff Y (z3 h3 c₀)
          have v5 : Y' \ H = ((Y \ H).erase z₁).erase z₂ := by
            have hsc : ∀ W U : Finset F, U ⊆ H → symmDiff W U \ H = W \ H := fun W U hU =>
              Finset.ext fun x => ⟨fun h => mem_sdiff.mpr ⟨(mem_symmDiff.mp (mem_sdiff.mp h).1).elim
                And.left fun h2 => absurd (hU h2.1) (mem_sdiff.mp h).2, (mem_sdiff.mp h).2⟩,
                fun h => mem_sdiff.mpr ⟨mem_symmDiff.mpr (.inl ⟨(mem_sdiff.mp h).1, fun m =>
                  (mem_sdiff.mp h).2 (hU m)⟩), (mem_sdiff.mp h).2⟩⟩
            have w4 : U1 = symmDiff (insert z₁ {z₂}) P1 := by
              have k3 : Disjoint (insert z₁ ({z₂} : Finset F)) P1 := fS.mpr fun x hx hp =>
                (mem_insert.mp hx).elim (fun e => w2 (e ▸ Finset.mem_insert_of_mem hp))
                  (fun hx' => w3 (mem_singleton.mp hx' ▸ hp))
              rw [Disjoint.symmDiff_eq_sup k3, sup_eq_union, insert_union, singleton_union]
            have k4 : Y' = symmDiff (symmDiff Y (insert z₁ {z₂}))
                (symmDiff (symmDiff P1 P2) V) := by
              dsimp only [Y']
              rw [hc₀, hZ1img, hZ2img, w4, symmDiff_assoc (insert z₁ {z₂}) P1 P2,
                symmDiff_assoc (insert z₁ {z₂}) (symmDiff P1 P2) V, ← symmDiff_assoc Y]
            rw [k4, hsc _ _ (fE.trans (union_subset
              (fE.trans (union_subset hP1H
                (fun _ m => (mem_sdiff.mp (hP2H m)).1))) hVH))]
            obtain ⟨hz1Y, hz1H⟩ := mem_sdiff.mp hz₁; obtain ⟨hz2Y, hz2H⟩ := mem_sdiff.mp hz₂'
            ext x; simp only [mem_sdiff, mem_symmDiff, mem_insert, mem_singleton, mem_erase]
            exact ⟨fun ⟨h, hH⟩ => h.elim (fun ⟨hY, hn⟩ => ⟨fun e => hn (.inr e),
              fun e => hn (.inl e), hY, hH⟩) (fun ⟨he, hnY⟩ => False.elim (he.elim
              (fun e => hnY (e ▸ hz1Y)) (fun e => hnY (e ▸ hz2Y)))),
              fun ⟨e2, e1, hY, hH⟩ => ⟨.inl ⟨hY, fun h => h.elim e1 e2⟩, hH⟩⟩
          have hY'c : (Y' \ H).card = k - 2 := by
            rw [v5, fO hz₂, fO hz₁, hk]; omega
          have hY'S : Y' ⊆ S := fE.trans
            (union_subset hYS (z01 h3 S (fun j x hx => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hfgV j).2.1 i) c₀))
          obtain ⟨c₁, hc₁⟩ := ih (k - 2) (by omega) Y' hY'S hY'c
          refine ⟨fun j => xor (c₀ j) (c₁ j), ?_⟩
          rwa [zs, ← symmDiff_assoc]
    obtain ⟨cA, hcA⟩ := k0 (X \ H).card X hXS rfl
    have k5 : ∀ k : ℕ, ∀ Y : Finset F, Y ⊆ S → (Y \ H).card ≤ 1 → (Y ∩ H).card = k →
        ∃ c, (symmDiff Y (z3 h3 c)).card ≤ 2 * A + 2 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro Y hYS hYout hk
        by_cases hsmall : k ≤ 2 * A + 1
        · refine ⟨fun _ => false, ?_⟩
          rw [z0k, ← bot_eq_empty, symmDiff_bot]; have := fV Y H; omega
        · obtain ⟨U1, hU1, v4⟩ := fW (s := Y ∩ H) (n := A + 1) (by omega)
          obtain ⟨U2, hU2, hU2c⟩ := fW
            (s := (Y ∩ H) \ U1) (n := A + 1) (by rw [fU hU1]; omega)
          obtain ⟨Z1, hZ1I, hZ1img⟩ := h6 U1 v4; obtain ⟨Z2, hZ2I, hZ2img⟩ := h6 U2 hU2c
          have hZ1m : ∀ i, Z1 i ∈ U1 := fun i => hZ1img ▸ fC Z1 (f8 i)
          have hZ2m : ∀ j, Z2 j ∈ U2 := fun j => hZ2img ▸ fC Z2 (f8 j)
          have hZdisj : ∀ i j, Z1 i ≠ Z2 j := fun i j he =>
            (mem_sdiff.mp (hU2 (he ▸ hZ2m j))).2 (hZ1m i)
          have htr1 : z2 r (∑ i, Z1 i) = 0 := by
            have hs : (∑ x ∈ z1 Z1, x) = ∑ i, Z1 i := sum_image (f := id) (fun a _ b _ h => hZ1I h)
            rw [← hs, hZ1img, zq]; exact sum_eq_zero (fun x hx => (f5 (mem_inter.mp (hU1 hx)).2).2)
          have htr2 : z2 r (∑ i, Z2 i) = 0 := by
            have hs : (∑ x ∈ z1 Z2, x) = ∑ i, Z2 i := sum_image (f := id) (fun a _ b _ h => hZ2I h)
            rw [← hs, hZ2img, zq]
            exact sum_eq_zero (fun x hx => (f5 (mem_inter.mp (mem_sdiff.mp (hU2 hx)).1).2).2)
          obtain ⟨V, hVH, hVc, _, _, c₀, hc₀⟩ := u4 Z1 Z2 hZ1I hZ2I hZdisj
            (fun i => hHS (mem_inter.mp (hU1 (hZ1img ▸ fC _ (f8 i)))).2)
            (fun i => hHS (mem_inter.mp (mem_sdiff.mp
              (hU2 (hZ2img ▸ fC _ (f8 i)))).1).2)
            htr1 htr2
          let Y' := symmDiff Y (z3 h3 c₀)
          have w5 : Y' \ H = Y \ H := by
            have k6 : z3 h3 c₀ ⊆ H := by
              rw [hc₀, hZ1img, hZ2img]
              exact fE.trans (union_subset
                (fE.trans (union_subset
                  (fun _ m => (mem_inter.mp (hU1 m)).2)
                  (fun _ m => (mem_inter.mp (mem_sdiff.mp (hU2 m)).1).2))) hVH)
            exact Finset.ext fun x => ⟨fun h => mem_sdiff.mpr
              ⟨(mem_symmDiff.mp (mem_sdiff.mp h).1).elim And.left
                fun h2 => absurd (k6 h2.1) (mem_sdiff.mp h).2, (mem_sdiff.mp h).2⟩,
              fun h => mem_sdiff.mpr ⟨mem_symmDiff.mpr (.inl ⟨(mem_sdiff.mp h).1,
                fun m => (mem_sdiff.mp h).2 (k6 m)⟩), (mem_sdiff.mp h).2⟩⟩
          have u6 : Y' ∩ H ⊆ (((Y ∩ H) \ U1) \ U2) ∪ V := by
            intro x hx; obtain ⟨hxY', hxH⟩ := mem_inter.mp hx
            rw [show Y' = symmDiff (symmDiff Y (symmDiff U1 U2)) V by
              dsimp only [Y']; rw [hc₀, hZ1img, hZ2img, ← symmDiff_assoc]] at hxY'
            rcases mem_symmDiff.mp hxY' with ⟨h12, _⟩ | ⟨hxV, _⟩
            · refine fQ _ ?_
              rcases mem_symmDiff.mp h12 with ⟨hxY, hn12⟩ | ⟨h12', hnY⟩
              · refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxY, hxH⟩, ?_⟩, ?_⟩
                · exact fun h1 => hn12 (mem_symmDiff.mpr
                    (.inl ⟨h1, fun h2 => (mem_sdiff.mp (hU2 h2)).2 h1⟩))
                · exact fun h2 => hn12 (mem_symmDiff.mpr
                    (.inr ⟨h2, (mem_sdiff.mp (hU2 h2)).2⟩))
              · exact False.elim ((mem_symmDiff.mp h12').elim
                  (fun h1 => hnY (mem_inter.mp (hU1 h1.1)).1)
                  (fun h2 => hnY (mem_inter.mp (mem_sdiff.mp (hU2 h2.1)).1).1))
            · exact fR _ hxV
          have v0 : (Y' ∩ H).card < k := by
            have hc := (card_le_card u6).trans (card_union_le _ _)
            rw [fU hU2, fU hU1, hk, v4, hU2c, hVc] at hc; omega
          have hY'S : Y' ⊆ S := fE.trans
            (union_subset hYS (z01 h3 S (fun j x hx => by
              obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hfgV j).2.1 i) c₀))
          obtain ⟨c₁, hc₁⟩ := ih (Y' ∩ H).card v0 Y' hY'S (w5 ▸ hYout) rfl
          refine ⟨fun j => xor (c₀ j) (c₁ j), ?_⟩
          rwa [zs, ← symmDiff_assoc]
    have hXAS : symmDiff X (z3 h3 cA) ⊆ S := fE.trans
      (union_subset hXS (z01 h3 S (fun j x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (hfgV j).2.1 i) cA))
    obtain ⟨cB, hcB⟩ := k5 _ _ hXAS hcA rfl; refine ⟨fun j => xor (cA j) (cB j), ?_⟩
    rwa [zs, ← symmDiff_assoc]
  let eqv : Fin m ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, w1])).symm
  let emb : Fin m ↪ F := ⟨fun i => (eqv i).1, fun a b h => eqv.injective (zE h)⟩
  let h4 : Fin K → (Fin (2 * M) → Fin m) :=
    fun j i => eqv.symm ⟨fg j ⟨i.1, by omega⟩, (hfgV j).2.1 _⟩
  have v1 : ∀ j, (z1 (h4 j)).map emb = h3 j := by
    intro j; ext x; simp only [mem_map, z1, mem_image, f8, true_and, h3]; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; refine ⟨⟨i.1, by omega⟩, ?_⟩
      change fg j ⟨i.1, by omega⟩ = (eqv (eqv.symm ⟨fg j ⟨i.1, by omega⟩, _⟩)).1
      rw [Equiv.apply_symm_apply]
    · rintro ⟨i, rfl⟩; refine ⟨eqv.symm ⟨fg j i, (hfgV j).2.1 i⟩, ⟨⟨i.1, by omega⟩, rfl⟩, ?_⟩
      change (eqv (eqv.symm ⟨fg j i, _⟩)).1 = fg j i; rw [Equiv.apply_symm_apply]
  have h8 : ∀ U V : Finset (Fin m),
      (symmDiff U V).map emb = symmDiff (U.map emb) (V.map emb) := fun U V => by
    ext y; simp only [mem_symmDiff, mem_map]
    constructor
    · rintro ⟨a, (⟨h1, h2⟩ | ⟨h2, h1⟩), rfl⟩
      · exact Or.inl ⟨⟨a, h1, rfl⟩, fun ⟨a', h', e⟩ => h2 (emb.injective e ▸ h')⟩
      · exact Or.inr ⟨⟨a, h2, rfl⟩, fun ⟨a', h', e⟩ => h1 (emb.injective e ▸ h')⟩
    · rintro (⟨⟨a, h1, rfl⟩, h2⟩ | ⟨⟨a, h2, rfl⟩, h1⟩)
      · exact ⟨a, Or.inl ⟨h1, fun h => h2 ⟨a, h, rfl⟩⟩, rfl⟩
      · exact ⟨a, Or.inr ⟨h2, fun h => h1 ⟨a, h, rfl⟩⟩, rfl⟩
  have h5 : ∀ c : Fin K → Bool, (z3 (fun j => z1 (h4 j)) c).map emb = z3 h3 c := by
    intro c
    have hrec : ∀ U : Finset (Fin K),
        (U.fold symmDiff ∅ (fun j => z1 (h4 j))).map emb = U.fold symmDiff ∅ h3 := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp only [fold_empty, map_empty]
      | @insert a U ha ih =>
        rw [fold_insert ha, fold_insert ha, h8, v1, ih]
    exact hrec _
  have h9 : ∀ X : Finset (Fin m), ∃ c : Fin K → Bool,
      (symmDiff X (z3 (fun j => z1 (h4 j)) c)).card ≤ 2 * A + 2 := by
    intro X
    obtain ⟨c, hc⟩ := hcov (X.map emb) (fun y hy => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hy; exact (eqv i).2)
    refine ⟨c, ?_⟩
    rwa [← h5 c, ← h8, card_map] at hc
  have hK2 : 2 ≤ K := by
    let Ball := univ.filter (fun E : Finset (Fin m) => E.card ≤ 2 * A + 2)
    have hsp : 2 ^ m ≤ 2 ^ K * Ball.card := by
      rw [show 2 ^ m = (univ : Finset (Finset (Fin m))).card by
          rw [card_univ, Fintype.card_finset, fT],
        show 2 ^ K = (univ : Finset (Fin K → Bool)).card by
          rw [card_univ, Fintype.card_fun, Fintype.card_bool, fT], ← card_product]
      refine (card_le_card (s := univ) (t := (univ ×ˢ Ball).image (fun p =>
          symmDiff (z3 (fun j => z1 (h4 j)) p.1) p.2)) ?_).trans
        card_image_le
      intro X _; obtain ⟨c, hc⟩ := h9 X
      refine mem_image.mpr ⟨(c, symmDiff X (z3 (fun j => z1 (h4 j)) c)),
        mem_product.mpr ⟨f8 _, f6 ⟨f8 _, hc⟩⟩, ?_⟩
      rw [symmDiff_comm X, fL]
    have k7 : Ball.card ≤ (2 * A + 3) * m ^ (2 * A + 2) := by
      have : Nonempty (Fin m) := ⟨⟨0, u9⟩⟩; simpa [Ball] using z0i (α := Fin m) (2 * A + 2)
    by_contra hlt
    have hKle : 2 ^ K ≤ 2 ^ 1 := zQ (by omega) (by omega)
    have h1 : 2 ^ m ≤ 2 * ((2 * A + 3) * (2 ^ r) ^ (2 * A + 2)) := hsp.trans (fK hKle
        (k7.trans (zL _ (Nat.pow_le_pow_left v7.le _))))
    have h2 : 2 * ((2 * A + 3) * (2 ^ r) ^ (2 * A + 2)) < 2 ^ (1 + (2 * A + 3) + r * (2 * A +
      2)) := by
      have : 2 * A + 3 < 2 ^ (2 * A + 3) := Nat.lt_two_pow_self
      rw [← pow_mul, pow_add, pow_add, pow_one, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right this (by positivity)) (by omega)
    have v6 : 1 + (2 * A + 3) + r * (2 * A + 2) ≤ m := by
      have h2Ar : 2 * A + 4 ≤ r := by
        have : B ≤ (B + 2) ^ 2 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) _); omega
      have hr2 : (2 * A + 4) * r ≤ 2 ^ (r - 1) := by
        have k8 : ∀ u : ℕ, 16 ≤ u → u * u ≤ 2 ^ (u - 1) := by
          intro u hu
          induction u, hu using Nat.le_induction with
          | base => norm_num
          | succ u hu ih =>
            rw [show u + 1 - 1 = (u - 1) + 1 by omega, pow_succ']
            exact (show (u + 1) * (u + 1) ≤ 2 * (u * u) by nlinarith).trans
              (zL 2 ih)
        exact (zR r h2Ar).trans (k8 r (by omega))
      calc 1 + (2 * A + 3) + r * (2 * A + 2)
          ≤ r + r + r * (2 * A + 2) := by omega
        _ = (2 * A + 4) * r := by ring
        _ ≤ m := hr2.trans w8
    have := (h1.trans_lt h2).trans_le (zQ (by omega) v6); omega
  have u7 : ∀ j, f9 (h4 j) := fun j a b h => by
    have he := congrArg (fun x => (eqv x).1) h; simp only [h4, Equiv.apply_symm_apply] at he
    have hij : (⟨a.1, by omega⟩ : Fin B) = ⟨b.1, by omega⟩ := (hfgV j).1 he
    exact Fin.ext (congrArg (fun z : Fin B => z.1) hij)
  have h7 : ∀ c : Fin K → Bool, Even (z3 h3 c).card ∧ zg e (z3 h3 c) = 0 := z0M h3
      (fun j => by
        dsimp only [h3, z1]; rwa [fB _ (hfgV j).1, card_fin])
      (fun j => by rw [z0C (hfgV j).1, (hfgV j).2.2.2.2])
  refine ⟨K, h4, hK2, u7, ?_, ?_, ?_, ?_, h9⟩
  · intro j₁ j₂ i₁ i₂ hi₁ hi₂ heq; have := congrArg (fun x => (eqv x).1) heq
    simp only [h4, Equiv.apply_symm_apply] at this
    have m0 : fg j₁ ⟨i₁.1, by omega⟩ ∈ H0 := (hfgV j₁).2.2.1 _ hi₁
    have m1 : fg j₂ ⟨i₂.1, by omega⟩ ∈ H1 := (hfgV j₂).2.2.2.1 _
      (show B - u5 ≤ i₂.1 by omega)
    exact fS.mp hHdisj m0 (this ▸ m1)
  · intro c₁ c₂ heq; exact hfgInj (by rw [← h5 c₁, ← h5 c₂, heq])
  · intro c ⟨j, hj⟩
    have hcne : z3 h3 c ≠ ∅ := fun he => by
      have : c = fun _ => false := hfgInj (by rw [he, z0k]); rw [this] at hj; cases hj
    have hbig : 2 * e + 2 ≤ (z3 h3 c).card := by
      by_contra hlt
      exact hcne (z0x _ (h7 c).1 (by omega) (h7 c).2)
    have hcard : (z3 (fun j => z1 (h4 j)) c).card = (z3 h3 c).card := by rw [← h5 c, card_map]
    omega
  · intro j₁ j₂ hne b₁ b₂ hb11 hb12 hb21 hb22 c; by_contra hle
    let E : Finset F := (symmDiff (z3 (fun j => z1 (h4 j)) c)
      (symmDiff (za (h4 j₁) b₁) (za (h4 j₂) b₂))).map emb
    have hEc : E.card ≤ d := by rw [card_map]; omega
    have u0 : ∀ j b, zg e ((za (h4 j) b).map emb) = z7 e (fg j) b := by
      intro j b; ext l
      have hmeq : (za (h4 j) b).map emb =
          (univ.filter (fun i : Fin B => i.1 < b)).image (fg j) := by
        ext x; simp only [mem_map, za, mem_image, f4, f8, true_and]
        constructor
        · rintro ⟨_, ⟨i, hib, rfl⟩, rfl⟩; refine ⟨⟨i.1, by omega⟩, hib, ?_⟩
          change fg j ⟨i.1, by omega⟩ = (eqv (eqv.symm ⟨fg j ⟨i.1, by omega⟩, _⟩)).1
          rw [Equiv.apply_symm_apply]
        · rintro ⟨i, hib, rfl⟩
          refine ⟨eqv.symm ⟨fg j i, (hfgV j).2.1 i⟩, ⟨⟨i.1, by omega⟩, hib, rfl⟩, ?_⟩
          change (eqv (eqv.symm ⟨fg j i, _⟩)).1 = fg j i; rw [Equiv.apply_symm_apply]
      rw [hmeq]; simp only [zg, z7]; rw [sum_image (fun a _ a' _ h => (hfgV j).1 h)]
    have v9 : zg e E = z7 e (fg j₁) b₁ + z7 e (fg j₂) b₂ := by
      dsimp only [E]; rw [h8, h8, h5, z05, z05, (h7 c).2, zero_add, u0, u0]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine hfgSep j₁ j₂ hlt b₁ b₂ hb11 (by omega) hb21 (by omega) E hEc ?_
      rw [v9]; ext l; simp only [Pi.add_apply, ← add_assoc, zC2, zero_add]
    · refine hfgSep j₂ j₁ hgt b₂ b₁ hb21 (by omega) hb11 (by omega) E hEc ?_
      rw [v9, add_comm]
      ext l
      simp only [Pi.add_apply, add_assoc, zC2, add_zero]
private lemma z0d {n : ℕ} (u : Fin n → Bool) : hammingDistBool u u = 0 := by simp [hammingDistBool]
private lemma z06 {n : ℕ} (u v : Fin n → Bool) : hammingDistBool u v = hammingDistBool v u :=
  congrArg Finset.card (Finset.filter_congr (fun _ _ => ne_comm))
private lemma z04 {n : ℕ} (u v w : Fin n → Bool) :
    hammingDistBool u w ≤ hammingDistBool u v + hammingDistBool v w := by
  refine (card_le_card (t := univ.filter (fun i => u i ≠ v i) ∪
      univ.filter (fun i => v i ≠ w i)) ?_).trans (card_union_le _ _)
  intro i hi; have hne := (f5 hi).2
  by_cases h : u i = v i
  · exact fR _ (f6 ⟨f8 _, h ▸ hne⟩)
  · exact fQ _ (f6 ⟨f8 _, h⟩)
private lemma zo {n : ℕ} (r : ℕ) (u v : Fin n → Bool) :
    HasGraphDistLe (hypercubeGraph n) r u v ↔ hammingDistBool u v ≤ r := by
  constructor
  · rintro ⟨p, hp⟩
    have h4 : ∀ {a b : Fin n → Bool} (q : (hypercubeGraph n).Walk a b),
        hammingDistBool a b ≤ q.length := by
      intro a b q
      induction q with
      | nil => simp [z0d]
      | @cons a c b h3 q ih =>
        have h1 : hammingDistBool a c = 1 := h3; have ht := z04 a c b
        simp only [SimpleGraph.Walk.length_cons]; omega
    exact (h4 p).trans hp
  · intro hle
    have h2 : ∀ k : ℕ, ∀ a b : Fin n → Bool, hammingDistBool a b = k →
        HasGraphDistLe (hypercubeGraph n) k a b := by
      intro k
      induction k with
      | zero =>
        intro a b h0
        have hab : a = b := by
          ext i; have hem := card_eq_zero.mp h0; by_contra hne
          have : i ∈ (∅ : Finset (Fin n)) := hem ▸ f6 ⟨f8 _, hne⟩; exact notMem_empty i this
        subst hab; exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
      | succ k' ih =>
        intro a b hk
        obtain ⟨i₀, hi₀⟩ : (univ.filter (fun i : Fin n => a i ≠ b i)).Nonempty :=
          card_pos.mp (by dsimp only [hammingDistBool] at hk; omega)
        have hne₀ : a i₀ ≠ b i₀ := (f5 hi₀).2; let a' : Fin n → Bool := Function.update a i₀ (b i₀)
        have h3 : (hypercubeGraph n).Adj a a' := by
          change hammingDistBool a a' = 1
          have hf : univ.filter (fun i : Fin n => a i ≠ a' i) = {i₀} := by
            ext i; by_cases h : i = i₀ <;> simp [a', h, hne₀]
          simp [hammingDistBool, hf]
        have h5 : hammingDistBool a' b = k' := by
          have hf : univ.filter (fun i : Fin n => a' i ≠ b i) =
              (univ.filter (fun i : Fin n => a i ≠ b i)).erase i₀ := by
            ext i; by_cases h : i = i₀ <;> simp [a', h]
          rw [hammingDistBool, hf, fO hi₀]; change hammingDistBool a b - 1 = k'; omega
        obtain ⟨q, hq⟩ := ih a' b h5; exact ⟨SimpleGraph.Walk.cons h3 q, by simp; omega⟩
    obtain ⟨p, hp⟩ := h2 (hammingDistBool u v) u v rfl; exact ⟨p, hp.trans hle⟩
private def z6 (K t : ℕ) : Fin K → Bool := fun j => (t ^^^ (t / 2)).testBit j.1
private lemma z07 (t i : ℕ) : (t / 2).testBit i = t.testBit (i + 1) := by
  rw [show t / 2 = t >>> 1 from (Nat.shiftRight_eq_div_pow t 1).symm, Nat.testBit_shiftRight,
    add_comm]
private lemma zy {K a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K)
    (heq : z6 K a = z6 K b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : K ≤ i
  · rw [Nat.testBit_lt_two_pow (ha.trans_le (zQ (by omega) hi)),
      Nat.testBit_lt_two_pow (hb.trans_le (zQ (by omega) hi))]
  · have h1 : ∀ d : ℕ, K - d ≤ K → a.testBit (K - d) = b.testBit (K - d) := by
      intro d
      induction d with
      | zero =>
        intro _; simp [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
      | succ d' ih =>
        intro _
        by_cases hd : K ≤ d'
        · have : K - (d' + 1) = K - d' := (by omega); rw [this]; exact ih (by omega)
        · set j := K - (d' + 1)
          have hjK : j < K := by omega
          have h0 : j + 1 = K - d' := (by omega); have hg := congrFun heq ⟨j, hjK⟩
          simp only [z6, Nat.testBit_xor, z07, h0, ih (by omega)] at hg
          cases ha' : a.testBit j <;> cases hb' : b.testBit j <;>
            cases hc' : b.testBit (K - d') <;>
            first | rfl | (rw [ha', hb', hc'] at hg; exact Bool.noConfusion hg)
    simpa [show K - (K - i) = i by omega] using h1 (K - i) (by omega)
private lemma z0p (K t : ℕ) (hK : 1 ≤ K) (ht : t < 2 ^ K) : ∃ j₀ : Fin K, ∀ j : Fin K,
      xor (z6 K t j) (z6 K ((t + 1) % 2 ^ K) j) = (if j = j₀ then true else false) := by
  by_cases hlast : t + 1 = 2 ^ K
  · refine ⟨⟨K - 1, by omega⟩, fun j => ?_⟩
    have hmod : (t + 1) % 2 ^ K = 0 := by rw [hlast, Nat.mod_self]
    have u1 : t = 2 ^ K - 1 := by omega
    have htb : ∀ i, t.testBit i = if i < K then true else false := by
      intro i; rw [u1, Nat.testBit_two_pow_sub_one]
      by_cases h : i < K <;> simp [h]
    simp only [hmod, z6, Nat.zero_div, Nat.xor_zero, Nat.zero_testBit, Bool.xor_false,
      Nat.testBit_xor, z07, htb, Fin.ext_iff]
    by_cases h1 : j.1 = K - 1
    · simp only [if_pos j.2, if_neg (show ¬ j.1 + 1 < K by omega), if_pos h1]; rfl
    · simp only [if_pos j.2, if_pos (show j.1 + 1 < K by omega), if_neg h1]; rfl
  · have hmod : (t + 1) % 2 ^ K = t + 1 := fD (by omega); rw [hmod]
    have hex : ∃ k < K, t.testBit k = false := by
      by_contra hno
      have u3 : ∀ i, t.testBit i = (2 ^ K - 1).testBit i := by
        intro i; rw [Nat.testBit_two_pow_sub_one]
        by_cases hi : i < K
        · have hne : t.testBit i ≠ false := fun h => hno ⟨i, hi, h⟩
          cases htb : t.testBit i
          · exact absurd htb hne
          · simp [hi]
        · have hge : 2 ^ K ≤ 2 ^ i := zQ (by omega) (by omega)
          simp [hi, Nat.testBit_lt_two_pow (ht.trans_le hge)]
      have := Nat.eq_of_testBit_eq u3; omega
    have u0 : ∃ k < K, t.testBit k = false ∧ ∀ i < k, t.testBit i = true := by
      let k := Nat.find hex
      have hk := Nat.find_spec hex; refine ⟨k, hk.1, hk.2, fun i hi => ?_⟩
      have u4 := Nat.find_min hex hi
      cases htb : t.testBit i
      · exact False.elim (u4 ⟨Nat.lt_trans hi hk.1, htb⟩)
      · rfl
    obtain ⟨k, hkK, htk, htlow⟩ := u0
    have h7 : ∀ i, (t + 1).testBit i =
        if i < k then false else if i = k then true else t.testBit i := by
      have u2 : t % 2 ^ (k + 1) = 2 ^ k - 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
        by_cases h1 : i < k
        · have h2 : i < k + 1 := (by omega); simp [h1, h2, htlow i h1]
        · by_cases h2 : i = k
          · subst h2; simp [htk]
          · have h3 : ¬ i < k + 1 := (by omega); simp [h1, h3]
      have h9 : t = 2 ^ (k + 1) * (t / 2 ^ (k + 1)) + (2 ^ k - 1) := by
        have := Nat.div_add_mod t (2 ^ (k + 1)); omega
      have u7 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h8 : t + 1 = 2 ^ k + 2 ^ (k + 1) * (t / 2 ^ (k + 1)) := (by omega); intro i
      by_cases h1 : i < k
      · have hmul : t + 1 = (1 + 2 * (t / 2 ^ (k + 1))) * 2 ^ k := by
          rw [h8, pow_succ]; ring
        rw [hmul, Nat.testBit_mul_two_pow]; simp [h1, show ¬ k ≤ i by omega]
      · by_cases h2 : i = k
        · subst h2
          have hmul : t + 1 = (1 + 2 * (t / 2 ^ (i + 1))) * 2 ^ i := by rw [h8, pow_succ]; ring
          rw [hmul, Nat.testBit_mul_two_pow]; simp
        · have hgt : k + 1 ≤ i := by omega
          have u5 : 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
          have u6 : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
          have h0 : ∀ (q r₀ : ℕ), r₀ < 2 ^ (k + 1) →
              (r₀ + q * 2 ^ (k + 1)).testBit i = q.testBit (i - (k + 1)) := fun q r₀ hr₀ => by
            conv_lhs => rw [show i = (i - (k + 1)) + (k + 1) by omega]
            rw [Nat.testBit_add, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_zero_iff.mpr (Or.inr hr₀), zero_add]
          have tb1 : (t + 1).testBit i = (t / 2 ^ (k + 1)).testBit (i - (k + 1)) := by
            rw [h8, mul_comm (2 ^ (k + 1))]; exact h0 _ _ u5
          have tb0 : t.testBit i = (t / 2 ^ (k + 1)).testBit (i - (k + 1)) := by
            conv_lhs => rw [h9, add_comm, mul_comm (2 ^ (k + 1))]
            exact h0 (t / 2 ^ (k + 1)) (2 ^ k - 1) u6
          simp [h1, h2, tb1, tb0]
    refine ⟨⟨k, hkK⟩, fun j => ?_⟩
    simp only [z6, Nat.testBit_xor, z07, h7, Fin.ext_iff]
    by_cases h1 : j.1 + 1 < k
    · have h2 : j.1 < k := by omega
      have h3 : ¬ j.1 = k := (by omega); simp [h1, h2, h3, htlow j.1 h2, htlow (j.1 + 1) h1]
    · by_cases h2 : j.1 + 1 = k
      · have h3 : j.1 < k := by omega
        have h4 : ¬ j.1 = k := (by omega); simp [h2, h3, h4, htlow j.1 h3, htk]
      · by_cases h3 : j.1 = k
        · have h4 : ¬ j.1 < k := by omega
          have h5 : ¬ j.1 + 1 = k := by omega
          simp only [h3, lt_irrefl, ↓reduceIte, htk, show ¬ k + 1 < k by omega,
            show ¬ k + 1 = k by omega]
          cases t.testBit (k + 1) <;> rfl
        · have h4 : ¬ j.1 < k := by omega
          have h5 : ¬ j.1 + 1 < k := by omega
          have h6 : ¬ j.1 + 1 = k := (by omega); simp only [h3, h4, h5, h6, ↓reduceIte]
          cases t.testBit j.1 <;> cases t.testBit (j.1 + 1) <;> rfl
private def zh (M a : ℕ) : Fin M → Bool := fun i => if a ≤ M then (if i.1 < a then true else false)
    else (if i.1 < a - M then false else true)
private lemma zB (M lo hi : ℕ) (hhi : hi ≤ M) :
    (univ.filter (fun i : Fin M => lo ≤ i.1 ∧ i.1 < hi)).card = hi - lo := by
  by_cases hle : lo ≤ hi
  · calc (univ.filter (fun i : Fin M => lo ≤ i.1 ∧ i.1 < hi)).card
        = (range (hi - lo)).card := card_bij (fun i _ => i.1 - lo)
            (fun i h => by have := (f5 h).2; exact mem_range.mpr (by
              omega))
            (fun i h1 j h2 e => by
              have := (f5 h1).2; have := (f5 h2).2; exact Fin.ext (by omega))
            (fun k hk => by
              have := mem_range.mp hk
              exact ⟨⟨lo + k, by omega⟩, f6 ⟨f8 _, by dsimp; omega, by dsimp; omega⟩,
              by dsimp; omega⟩)
      _ = hi - lo := card_range _
  · rw [show hi - lo = 0 by omega, card_eq_zero, filter_eq_empty_iff]; intro i _; omega
private lemma zJ (M : ℕ) {a b : ℕ} (ha : a < 2 * M) (hb : b < 2 * M) :
    hammingDistBool (zh M a) (zh M b) = cyclicDist (2 * M) a b := by
  have h0 : ∀ x y : ℕ, x ≤ y → y < 2 * M →
      hammingDistBool (zh M x) (zh M y) = min (y - x) (2 * M - (y - x)) := by
    intro x y hxy hy
    by_cases hyM : y ≤ M
    · have hxM : x ≤ M := by omega
      have hf : univ.filter (fun i : Fin M => zh M x i ≠ zh M y i) =
          univ.filter (fun i : Fin M => x ≤ i.1 ∧ i.1 < y) := by
        ext i; simp only [f4, f8, true_and, zh, if_pos hxM, if_pos hyM]
        by_cases h1 : i.1 < x <;> by_cases h2 : i.1 < y <;> simp [h1, h2] <;> omega
      rw [hammingDistBool, hf, zB M x y hyM]; omega
    · by_cases hxM : x ≤ M
      · have hn : ¬ y ≤ M := hyM
        by_cases hcmp : x ≤ y - M
        · have hf : univ.filter (fun i : Fin M => zh M x i ≠ zh M y i) =
              univ.filter (fun i : Fin M => 0 ≤ i.1 ∧ i.1 < x) ∪
              univ.filter (fun i : Fin M => y - M ≤ i.1 ∧ i.1 < M) := by
            ext i; simp only [f4, f8, true_and, mem_union, zh, if_pos hxM, if_neg hn]
            by_cases h1 : i.1 < x <;> by_cases h2 : i.1 < y - M <;>
              simp [h1, h2, i.2] <;> omega
          rw [hammingDistBool, hf, fF
            (disjoint_filter.mpr (fun _ _ h1 h2 => by omega)),
            zB M 0 x hxM, zB M (y - M) M le_rfl]; omega
        · have hf : univ.filter (fun i : Fin M => zh M x i ≠ zh M y i) =
              univ.filter (fun i : Fin M => 0 ≤ i.1 ∧ i.1 < y - M) ∪
              univ.filter (fun i : Fin M => x ≤ i.1 ∧ i.1 < M) := by
            ext i; simp only [f4, f8, true_and, mem_union, zh, if_pos hxM, if_neg hn]
            by_cases h1 : i.1 < x <;> by_cases h2 : i.1 < y - M <;>
              simp [h1, h2, i.2] <;> omega
          rw [hammingDistBool, hf, fF
            (disjoint_filter.mpr (fun _ _ h1 h2 => by omega)),
            zB M 0 (y - M) (by omega), zB M x M le_rfl]; omega
      · have hf : univ.filter (fun i : Fin M => zh M x i ≠ zh M y i) =
            univ.filter (fun i : Fin M => x - M ≤ i.1 ∧ i.1 < y - M) := by
          ext i; simp only [f4, f8, true_and, zh, if_neg hxM, if_neg hyM]
          by_cases h1 : i.1 < x - M <;> by_cases h2 : i.1 < y - M <;> simp [h1, h2] <;> omega
        rw [hammingDistBool, hf, zB M (x - M) (y - M) (by omega)]; omega
  rcases le_total a b with h | h
  · rw [h0 a b h hb, cyclicDist, max_eq_right h, min_eq_left h]
  · rw [z06, h0 b a h ha, cyclicDist, max_eq_left h, min_eq_right h]
private lemma z0N (n : ℕ) (hn : 2 ≤ n) (d : ℕ) : ∃ C : List (Fin n → Bool),
      IsLocallyIsometricCycle (hypercubeGraph n) d C ∧
        IsRDense (hypercubeGraph n) n {v : Fin n → Bool | v ∈ C} := by
  let C : List (Fin n → Bool) := (List.range (2 * n)).map (zh n)
  have h1 : C.length = 2 * n := by simp [C]
  have h0 : ∀ i : Fin C.length, C.get i = zh n i.1 := by simp [C]
  have hsc : IsSimpleCycle (hypercubeGraph n) C := by
    refine ⟨by omega, List.nodup_iff_injective_get.mpr (fun i j hij => ?_), fun i => ?_⟩
    · have hd := zJ n (by omega : i.1 < 2 * n) (by omega : j.1 < 2 * n)
      rw [← h0 i, ← h0 j, hij, z0d, cyclicDist] at hd
      exact Fin.ext (by have := i.2; have := j.2; omega)
    · change hammingDistBool (C.get i) (C.get _) = 1; rw [h0, h0]
      have hi : i.1 < 2 * n := (by omega); dsimp only; simp only [h1]
      rw [zJ n hi (Nat.mod_lt _ (by omega)), cyclicDist]
      by_cases hlast : i.1 + 1 = 2 * n
      · rw [hlast, Nat.mod_self]; omega
      · rw [fD (by omega)]; omega
  refine ⟨C, ⟨hsc, fun i j _ r hr => ?_⟩, fun v => ?_⟩
  · have hi : i.1 < 2 * n := by omega
    have hj : j.1 < 2 * n := (by omega); rw [zo, h0, h0, zJ n hi hj] at hr
    simpa only [cyclicDist, h1] using hr
  · refine ⟨C.get ⟨0, by omega⟩, List.get_mem C ⟨0, by omega⟩, (zo n v _).mpr ?_⟩
    exact (card_filter_le _ _).trans (by simp)
private def zt {m M : ℕ} (u : Fin m → Bool) (w : Fin M → Bool) : Fin (m + M) → Bool :=
  fun i => if h : i.1 < m then u ⟨i.1, h⟩ else w ⟨i.1 - m, by omega⟩
private lemma zU {m M : ℕ} (u₁ u₂ : Fin m → Bool) (w₁ w₂ : Fin M → Bool) :
    hammingDistBool (zt u₁ w₁) (zt u₂ w₂) = hammingDistBool u₁ u₂ + hammingDistBool w₁ w₂ := by
  have h0 : univ.filter (fun i : Fin (m + M) => zt u₁ w₁ i ≠ zt u₂ w₂ i) =
      (univ.filter (fun i : Fin m => u₁ i ≠ u₂ i)).map
        ⟨fun i : Fin m => (⟨i.1, by omega⟩ : Fin (m + M)),
          fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩ ∪
      (univ.filter (fun j : Fin M => w₁ j ≠ w₂ j)).map
        ⟨fun j : Fin M => (⟨m + j.1, by omega⟩ : Fin (m + M)), fun a b h => Fin.ext (by
          have : m + a.1 = m + b.1 := congrArg Fin.val h; omega)⟩ := by
    ext k; simp only [f4, f8, true_and, mem_union, mem_map]
    by_cases hk : k.1 < m
    · simp only [zt, dif_pos hk]; constructor
      · intro h; exact Or.inl ⟨⟨k.1, hk⟩, h, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, _, he⟩)
        · exact hi
        · have : m + j.1 = k.1 := congrArg Fin.val he; omega
    · simp only [zt, dif_neg hk]; constructor
      · intro h; exact Or.inr ⟨⟨k.1 - m, by omega⟩, h, Fin.ext (show m + (k.1 - m) = k.1 by omega)⟩
      · rintro (⟨i, _, he⟩ | ⟨j, hj, he⟩)
        · have : i.1 = k.1 := congrArg Fin.val he; omega
        · have : k.1 - m = j.1 := by have : m + j.1 = k.1 := congrArg Fin.val he; omega
          simpa [this] using hj
  rw [hammingDistBool, h0, fF
    (fS.mpr (fun k h1 h2 => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp h1; obtain ⟨j, _, he⟩ := mem_map.mp h2
      have : m + j.1 = i.1 := congrArg Fin.val he; omega)),
    card_map, card_map]; rfl
private lemma z0H {d m M R0 K : ℕ} (hd : 1 ≤ d) (hM : 3 ≤ M) (hK : 2 ≤ K)
    (gens : Fin K → (Fin (2 * M) → Fin m)) (hginj : ∀ j, f9 (gens j))
    (hHT : ∀ j₁ j₂ : Fin K, ∀ i₁ i₂ : Fin (2 * M),
      i₁.1 ≤ d → 2 * M - (d + 1) ≤ i₂.1 → gens j₁ i₁ ≠ gens j₂ i₂)
    (_ : f9 (z3 (fun j => z1 (gens j)))) (hminw : ∀ c : Fin K → Bool, (∃ j, c j = true) →
      4 * d + 6 ≤ (z3 (fun j => z1 (gens j)) c).card)
    (hsep : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ b₁ b₂ : ℕ, d + 3 ≤ b₁ → b₁ ≤ 2 * M - (d + 3) →
        d + 3 ≤ b₂ → b₂ ≤ 2 * M - (d + 3) →
        ∀ c : Fin K → Bool, d < (symmDiff (z3 (fun j => z1 (gens j)) c)
            (symmDiff (za (gens j₁) b₁) (za (gens j₂) b₂))).card)
    (hcov : ∀ X : Finset (Fin m), ∃ c : Fin K → Bool,
      (symmDiff X (z3 (fun j => z1 (gens j)) c)).card ≤ R0) :
    ∃ C : List (Fin (m + M) → Bool), IsLocallyIsometricCycle (hypercubeGraph (m + M)) d C ∧
        IsRDense (hypercubeGraph (m + M)) (R0 + M) {v | v ∈ C} := by
  let B : ℕ := 2 * M; have u4 : B = 2 * M := rfl
  have u0 : 0 < 2 * B := by omega
  have h2K : 4 ≤ 2 ^ K := (show 4 = 2 ^ 2 from rfl) ▸ zQ (by omega) hK; set L : ℕ := 2 * B * 2 ^ K
  let Gset : Fin K → Finset (Fin m) := fun j => z1 (gens j)
  let h4 (t : ℕ) : Fin K :=
    if ht : t < 2 ^ K then Classical.choose (z0p K t (by omega) ht)
    else ⟨0, by omega⟩
  have u5 : ∀ t < 2 ^ K, symmDiff (z3 Gset (z6 K t)) (Gset (h4 t)) =
        z3 Gset (z6 K ((t + 1) % 2 ^ K)) := by
    intro t ht
    have hspec : ∀ j : Fin K, xor (z6 K t j) (z6 K ((t + 1) % 2 ^ K) j) =
        if j = h4 t then true else false := by
      simpa [h4, dif_pos ht] using zCS (z0p K t (by omega) ht)
    rw [← z0b Gset (h4 t), ← zs]; congr 1; ext j; have hspec := hspec j
    by_cases h3 : j = h4 t
    · rw [if_pos h3] at hspec ⊢
      cases h1 : z6 K t j <;> cases h2 : z6 K ((t + 1) % 2 ^ K) j <;>
        first | rfl | (rw [h1, h2] at hspec; exact absurd hspec (by simp))
    · rw [if_neg h3] at hspec ⊢
      cases h1 : z6 K t j <;> cases h2 : z6 K ((t + 1) % 2 ^ K) j <;>
        first | rfl | (rw [h1, h2] at hspec; exact absurd hspec (by simp))
  let h5 (idx : ℕ) : Finset (Fin m) :=
    let t := idx / (2 * B); let s := idx % (2 * B); let b := s / 2 + s % 2
    symmDiff (z3 Gset (z6 K t)) (za (gens (h4 t)) b)
  let u1 (idx : ℕ) : Fin M → Bool := zh M ((idx % (2 * B)) / 2)
  let h7 (idx : ℕ) : Fin (m + M) → Bool := zt (zm (h5 idx)) (u1 idx)
  let C : List (Fin (m + M) → Bool) := (List.range L).map h7
  have v5 : C.length = L := by simp [C]
  have u7 : ∀ i : Fin C.length, C.get i = h7 i.1 := by simp [C]
  have u3 : ∀ idx₁ idx₂ : ℕ, idx₁ < L → idx₂ < L →
      (idx₁ ≠ idx₂ → 1 ≤ hammingDistBool (h7 idx₁) (h7 idx₂)) ∧
      (hammingDistBool (h7 idx₁) (h7 idx₂) ≤ d →
        cyclicDist L idx₁ idx₂ ≤ hammingDistBool (h7 idx₁) (h7 idx₂)) := by
    intro idx₁ idx₂ h1L h2L; set t₁ := idx₁ / (2 * B); set s₁ := idx₁ % (2 * B)
    set a₁ := s₁ / 2; set b₁ := s₁ / 2 + s₁ % 2; set t₂ := idx₂ / (2 * B); set s₂ := idx₂ % (2 * B)
    set a₂ := s₂ / 2; set b₂ := s₂ / 2 + s₂ % 2; have hs1 : s₁ < 2 * B := Nat.mod_lt _ u0
    have hs2 : s₂ < 2 * B := Nat.mod_lt _ u0
    have ht1 : t₁ < 2 ^ K := (Nat.div_lt_iff_lt_mul u0).mpr
      (by dsimp only [L] at h1L; rwa [mul_comm (2 * B)] at h1L)
    have ht2 : t₂ < 2 ^ K := (Nat.div_lt_iff_lt_mul u0).mpr
      (by dsimp only [L] at h2L; rwa [mul_comm (2 * B)] at h2L)
    have w0 : idx₁ = 2 * B * t₁ + s₁ := (Nat.div_add_mod idx₁ (2 * B)).symm
    have w1 : idx₂ = 2 * B * t₂ + s₂ := (Nat.div_add_mod idx₂ (2 * B)).symm
    have ha1 : a₁ < B := by omega
    have ha2 : a₂ < B := by omega
    have hb1 : b₁ ≤ B := by omega
    have hb2 : b₂ ≤ B := by omega
    have k2 : a₁ + b₁ = s₁ := by omega
    have k3 : a₂ + b₂ = s₂ := by omega
    have v0 : hammingDistBool (h7 idx₁) (h7 idx₂) =
        (symmDiff (h5 idx₁) (h5 idx₂)).card + cyclicDist B a₁ a₂ := by
      dsimp only [h7, u1]; rw [zU, zT, zJ M ha1 ha2]
    have h9 : ∀ u₁ u₂ : Fin K → Bool,
        (symmDiff (z3 Gset u₁) (z3 Gset u₂)).card < 4 * d + 6 → u₁ = u₂ := by
      intro u₁ u₂ hlt; rw [← zs] at hlt; by_contra hne
      have hex : ∃ j, xor (u₁ j) (u₂ j) = true := by
        by_contra hno
        apply hne; ext j
        have w2 : xor (u₁ j) (u₂ j) ≠ true := fun h => hno ⟨j, h⟩
        cases h1 : u₁ j <;> cases h2 : u₂ j <;>
          first | rfl | (rw [h1, h2] at w2; exact False.elim (w2 rfl))
      exact absurd hlt (not_lt_of_ge (by simpa only [Gset] using hminw _ hex))
    have u9 : ∀ (X Y P Q : Finset (Fin m)), (symmDiff X Y).card ≤
          (symmDiff (symmDiff X P) (symmDiff Y Q)).card + P.card + Q.card := by
      intro X Y P Q
      have heq : symmDiff X Y =
          symmDiff (symmDiff (symmDiff X P) (symmDiff Y Q)) (symmDiff P Q) := by
        rw [fG, symmDiff_symmDiff_cancel_right, symmDiff_symmDiff_cancel_right]
      rw [heq]
      have c1 : (symmDiff (symmDiff (symmDiff X P) (symmDiff Y Q)) (symmDiff P Q)).card ≤
          (symmDiff (symmDiff X P) (symmDiff Y Q)).card + (symmDiff P Q).card :=
        (card_le_card fE).trans (card_union_le _ _)
      have c2 : (symmDiff P Q).card ≤ P.card + Q.card := (card_le_card fE).trans (card_union_le _ _)
      omega
    have v1 : t₁ = t₂ → (symmDiff (h5 idx₁) (h5 idx₂)).card = max b₁ b₂ - min b₁ b₂ := by
      intro htt
      change (symmDiff (symmDiff (z3 Gset (z6 K t₁)) (za (gens (h4 t₁)) b₁))
        (symmDiff (z3 Gset (z6 K t₂)) (za (gens (h4 t₂)) b₂))).card = _
      rw [htt, fG, symmDiff_self, bot_symmDiff, z0l (hginj (h4 t₂)) hb1 hb2]
    have h6 : ∀ idx : ℕ, idx / (2 * B) < 2 ^ K →
        h5 idx = symmDiff (z3 Gset (z6 K ((idx / (2 * B) + 1) % 2 ^ K)))
          (zw (gens (h4 (idx / (2 * B))))
            ((idx % (2 * B)) / 2 + (idx % (2 * B)) % 2)) := by
      intro idx hlt; dsimp only [h5]; rw [← u5 _ hlt, symmDiff_assoc]; dsimp only [Gset]
      rw [← z0I (hginj (h4 (idx / (2 * B)))), fL]
    have v3 : ∀ iA iB : ℕ, iA < L → iB < L → iA / (2 * B) = (iB / (2 * B) + 1) % 2 ^ K →
        (iA % (2 * B)) / 2 + (B - (iB % (2 * B)) / 2) ≤ d →
        cyclicDist L iA iB ≤ hammingDistBool (h7 iA) (h7 iB) := by
      intro iA iB hiAL hiBL htw hacyc
      set tA := iA / (2 * B); set sA := iA % (2 * B); set aA := sA / 2; set bA := sA / 2 + sA % 2
      set tB := iB / (2 * B); set sB := iB % (2 * B); set aB := sB / 2; set bB := sB / 2 + sB % 2
      have hsA : sA < 2 * B := Nat.mod_lt _ u0; have hsB : sB < 2 * B := Nat.mod_lt _ u0
      have htB : tB < 2 ^ K := (Nat.div_lt_iff_lt_mul u0).mpr
        (by dsimp only [L] at hiBL; rwa [mul_comm (2 * B)] at hiBL)
      have hbA : bA ≤ d + 1 := by omega
      have hbB : B - d ≤ bB := by omega
      have hls : symmDiff (h5 iA) (h5 iB) =
          symmDiff (za (gens (h4 tA)) bA) (zw (gens (h4 tB)) bB) := by
        rw [h6 iB htB]
        change symmDiff (symmDiff (z3 Gset (z6 K tA)) (za (gens (h4 tA)) bA))
          (symmDiff (z3 Gset (z6 K ((tB + 1) % 2 ^ K))) (zw (gens (h4 tB)) bB)) = _
        rw [← htw, fG, symmDiff_self, bot_symmDiff]
      have v4 : Disjoint (za (gens (h4 tA)) bA)
          (zw (gens (h4 tB)) bB) := by
        refine fS.mpr (fun z hz1 hz2 => ?_)
        obtain ⟨i₁, hi₁, rfl⟩ := mem_image.mp hz1; obtain ⟨i₂, hi₂, he⟩ := mem_image.mp hz2
        have h1' := (f5 hi₁).2; have h2' := (f5 hi₂).2
        exact hHT _ _ i₁ i₂ (by omega) (by omega) he.symm
      have k4 : 4 * d + 6 ≤ B := by
        have hc := hminw (fun j => if j = h4 0 then true else false) ⟨h4 0, by simp⟩; rw [z0b] at hc
        have hgc : (z1 (gens (h4 0))).card = B := by
          rw [z1, fB _ (hginj (h4 0)), card_univ, fT]
        omega
      have v6 : (symmDiff (h5 iA) (h5 iB)).card = bA + (B - bB) := by
        rw [hls, Disjoint.symmDiff_eq_sup v4, sup_eq_union, fF v4, zz (hginj (h4 tA)) (by omega),
          zA (hginj (h4 tB)) (by omega)]
      have v2 : hammingDistBool (h7 iA) (h7 iB) = (bA + (B - bB)) + cyclicDist B aA aB := by
        dsimp only [h7, u1]; rw [zU, zT, v6, zJ M (by omega) (by omega)]
      have w3 : cyclicDist B aA aB = aA + (B - aB) := by dsimp only [cyclicDist]; omega
      have k5 : hammingDistBool (h7 iA) (h7 iB) = sA + (2 * B - sB) := by rw [v2, w3]; omega
      rw [k5]; have v7 : iA = 2 * B * tA + sA := (Nat.div_add_mod iA (2 * B)).symm
      have k6 : iB = 2 * B * tB + sB := (Nat.div_add_mod iB (2 * B)).symm
      by_cases hlast : tB + 1 = 2 ^ K
      · have k7 : tA = 0 := by rw [htw, hlast, Nat.mod_self]
        have hLeq : L = 2 * B * tB + 2 * B := by dsimp only [L]; rw [← hlast, Nat.mul_succ]
        have hge2 : 2 * B ≤ 2 * B * tB := Nat.le_mul_of_pos_right _ (by omega)
        have hiA0 : iA = sA := by rw [v7, k7, Nat.mul_zero, Nat.zero_add]
        dsimp only [cyclicDist]; omega
      · have k8 : tA = tB + 1 := by rw [htw, fD (by omega)]
        have k9 : 2 * B * tA = 2 * B * tB + 2 * B := by rw [k8, Nat.mul_succ]
        have hLge : 2 * B * tB + 4 * B ≤ L := by
          have : 2 * B * (tB + 2) ≤ 2 * B * 2 ^ K := zL _ (by omega)
          rw [Nat.mul_add] at this; dsimp only [L]; omega
        dsimp only [cyclicDist]; omega
    have u8 : hammingDistBool (h7 idx₁) (h7 idx₂) ≤ d →
        cyclicDist L idx₁ idx₂ ≤ hammingDistBool (h7 idx₁) (h7 idx₂) := by
      intro hle
      have hLle : (symmDiff (h5 idx₁) (h5 idx₂)).card ≤ d := by omega
      have u6 : cyclicDist B a₁ a₂ ≤ d := by omega
      have hBbig : 4 * d + 6 ≤ B := by
        have hc := hminw (fun j => if j = h4 0 then true else false) ⟨h4 0, by simp⟩; rw [z0b] at hc
        have hgc : (z1 (gens (h4 0))).card = B := by
          rw [z1, fB _ (hginj (h4 0)), card_univ, fT]
        omega
      have h8 : t₁ = t₂ → cyclicDist L idx₁ idx₂ ≤ hammingDistBool (h7 idx₁) (h7 idx₂) := by
        intro htt; rw [v0, v1 htt]
        have w4 : max a₁ a₂ - min a₁ a₂ ≤ d := by dsimp only [cyclicDist] at u6; omega
        have v8 : cyclicDist B a₁ a₂ = max a₁ a₂ - min a₁ a₂ := by dsimp only [cyclicDist]; omega
        rw [v8, show (max b₁ b₂ - min b₁ b₂) + (max a₁ a₂ - min a₁ a₂) =
            max s₁ s₂ - min s₁ s₂ from by omega]
        rw [w0, w1, htt]; dsimp only [cyclicDist]; omega
      have u2 : ∀ (X Y P Q : Finset (Fin m)), symmDiff X P = h5 idx₁ → symmDiff Y Q = h5 idx₂ →
          (symmDiff X Y).card ≤ d + P.card + Q.card := fun X Y P Q e1 e2 => by
        have h := u9 X Y P Q; rw [e1, e2] at h; omega
      by_cases hb1_lo : b₁ < d + 3
      · have hor : b₂ ≤ 2 * d + 3 ∨ B - d ≤ a₂ := by
          dsimp only [cyclicDist] at u6; omega
        rcases hor with hb2_lo | ha2_hi
        · have hcd := u2 (z3 Gset (z6 K t₁))
            (z3 Gset (z6 K t₂)) _ _ rfl rfl
          rw [zz (hginj (h4 t₁)) hb1, zz (hginj (h4 t₂)) hb2] at hcd
          exact h8 (zy ht1 ht2 (h9 _ _ (by omega)))
        · have hcd := u2 (z3 Gset (z6 K t₁))
            (z3 Gset (z6 K ((t₂ + 1) % 2 ^ K))) _ _ rfl (h6 idx₂ ht2).symm
          rw [zz (hginj (h4 t₁)) hb1, zA (hginj (h4 t₂)) hb2, ← u4] at hcd
          have htw := zy ht1 (Nat.mod_lt _ (Nat.two_pow_pos K))
            (h9 (z6 K t₁) (z6 K ((t₂ + 1) % 2 ^ K)) (by omega))
          have hacyc : a₁ + (B - a₂) ≤ d := by dsimp only [cyclicDist] at u6; omega
          exact v3 idx₁ idx₂ h1L h2L htw hacyc
      · by_cases hb1_hi : B - (d + 3) < b₁
        · have hor : B - (2 * d + 3) ≤ b₂ ∨ a₂ ≤ d := by
            dsimp only [cyclicDist] at u6; omega
          rcases hor with hb2_hi | ha2_lo
          · have hcd := u2 (z3 Gset (z6 K ((t₁ + 1) % 2 ^ K)))
                (z3 Gset (z6 K ((t₂ + 1) % 2 ^ K))) _ _
                (h6 idx₁ ht1).symm (h6 idx₂ ht2).symm
            rw [zA (hginj (h4 t₁)) hb1, zA (hginj (h4 t₂)) hb2, ← u4] at hcd
            have heq_mod := zy (Nat.mod_lt _ (Nat.two_pow_pos K))
              (Nat.mod_lt _ (Nat.two_pow_pos K))
              (h9 (z6 K ((t₁ + 1) % 2 ^ K)) (z6 K ((t₂ + 1) % 2 ^ K)) (by omega))
            have htt : t₁ = t₂ := by
              by_cases e1 : t₁ + 1 = 2 ^ K <;> by_cases e2 : t₂ + 1 = 2 ^ K
              · omega
              · rw [e1, Nat.mod_self, fD (by omega)] at heq_mod
                exact absurd heq_mod (Nat.succ_ne_zero _).symm
              · rw [e2, Nat.mod_self, fD (by omega)] at heq_mod
                exact absurd heq_mod (Nat.succ_ne_zero _)
              · rw [fD (by omega), fD (by omega)] at heq_mod; omega
            exact h8 htt
          · have hcd := u2 (z3 Gset (z6 K ((t₁ + 1) % 2 ^ K)))
              (z3 Gset (z6 K t₂)) _ _ (h6 idx₁ ht1).symm rfl
            rw [zA (hginj (h4 t₁)) hb1, zz (hginj (h4 t₂)) hb2, ← u4] at hcd
            have htw := (zy (Nat.mod_lt _ (Nat.two_pow_pos K)) ht2
              (h9 (z6 K ((t₁ + 1) % 2 ^ K)) (z6 K t₂) (by omega))).symm
            have hacyc : a₂ + (B - a₁) ≤ d := by dsimp only [cyclicDist] at u6; omega
            rw [show cyclicDist L idx₁ idx₂ = cyclicDist L idx₂ idx₁ by
                simp [cyclicDist, max_comm, min_comm],
              z06]
            exact v3 idx₂ idx₁ h2L h1L htw hacyc
        · by_cases hb2_lo : b₂ < d + 3
          · have hb1_med : b₁ ≤ 2 * d + 3 := by dsimp only [cyclicDist] at u6; omega
            have hcd := u2 (z3 Gset (z6 K t₁))
              (z3 Gset (z6 K t₂)) _ _ rfl rfl
            rw [zz (hginj (h4 t₁)) hb1, zz (hginj (h4 t₂)) hb2] at hcd
            exact h8 (zy ht1 ht2 (h9 _ _ (by omega)))
          · by_cases hb2_hi : B - (d + 3) < b₂
            · have hb1_med : B - (2 * d + 3) ≤ b₁ := by dsimp only [cyclicDist] at u6; omega
              have hcd := u2 (z3 Gset (z6 K ((t₁ + 1) % 2 ^ K)))
                (z3 Gset (z6 K ((t₂ + 1) % 2 ^ K))) _ _
                (h6 idx₁ ht1).symm (h6 idx₂ ht2).symm
              rw [zA (hginj (h4 t₁)) hb1, zA (hginj (h4 t₂)) hb2, ← u4] at hcd
              have heq_mod := zy (Nat.mod_lt _ (Nat.two_pow_pos K))
                (Nat.mod_lt _ (Nat.two_pow_pos K))
                (h9 (z6 K ((t₁ + 1) % 2 ^ K)) (z6 K ((t₂ + 1) % 2 ^ K)) (by omega))
              have htt : t₁ = t₂ := by
                by_cases e1 : t₁ + 1 = 2 ^ K <;> by_cases e2 : t₂ + 1 = 2 ^ K
                · omega
                · rw [e1, Nat.mod_self, fD (by omega)] at heq_mod
                  exact absurd heq_mod (Nat.succ_ne_zero _).symm
                · rw [e2, Nat.mod_self, fD (by omega)] at heq_mod
                  exact absurd heq_mod (Nat.succ_ne_zero _)
                · rw [fD (by omega), fD (by omega)] at heq_mod; omega
              exact h8 htt
            · by_cases hj : h4 t₁ = h4 t₂
              · have hrew : symmDiff (h5 idx₁) (h5 idx₂) = symmDiff (symmDiff (z3 Gset (z6 K t₁))
                      (z3 Gset (z6 K t₂)))
                    (symmDiff (za (gens (h4 t₁)) b₁)
                      (za (gens (h4 t₁)) b₂)) := by
                  dsimp only [h5]
                  change symmDiff
                    (symmDiff (z3 Gset (z6 K t₁)) (za (gens (h4 t₁)) b₁))
                    (symmDiff (z3 Gset (z6 K t₂)) (za (gens (h4 t₂)) b₂)) = _
                  rw [← hj, fG]
                have hcd : (symmDiff (z3 Gset (z6 K t₁)) (z3 Gset (z6 K t₂))).card ≤
                    (symmDiff (h5 idx₁) (h5 idx₂)).card + (max b₁ b₂ - min b₁ b₂) := by
                  have h1 : symmDiff (z3 Gset (z6 K t₁))
                      (z3 Gset (z6 K t₂)) =
                      symmDiff (symmDiff (h5 idx₁) (h5 idx₂))
                        (symmDiff (za (gens (h4 t₁)) b₁)
                          (za (gens (h4 t₁)) b₂)) := by
                    rw [hrew, symmDiff_symmDiff_cancel_right]
                  rw [h1, ← z0l (hginj (h4 t₁)) hb1 hb2]
                  exact (card_le_card fE).trans
                    (card_union_le _ _)
                have hbd : max b₁ b₂ - min b₁ b₂ ≤ d + 1 := by dsimp only [cyclicDist] at u6; omega
                exact h8 (zy ht1 ht2 (h9 _ _ (by omega)))
              · exfalso
                have hbad := hsep (h4 t₁) (h4 t₂) hj b₁ b₂
                  (by omega) (by omega) (by omega) (by omega)
                  (fun k => xor (z6 K t₁ k) (z6 K t₂ k))
                have v9 : symmDiff (z3 Gset (fun k => xor (z6 K t₁ k) (z6 K t₂ k)))
                    (symmDiff (za (gens (h4 t₁)) b₁) (za (gens (h4 t₂)) b₂)) =
                    symmDiff (h5 idx₁) (h5 idx₂) := by
                  rw [zs, fG]
                rw [v9] at hbad; omega
    have hL2B : 2 * B ≤ L := by dsimp only [L]; exact Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨fun hne => ?_, u8⟩
    by_contra h0
    have hz : hammingDistBool (h7 idx₁) (h7 idx₂) = 0 := (by omega); have hcyc := u8 (by omega)
    rw [hz, cyclicDist] at hcyc; omega
  have w5 : 0 < L := Nat.mul_pos u0 (Nat.two_pow_pos K)
  have hadj : ∀ i : Fin C.length, (hypercubeGraph (m + M)).Adj (C.get i)
        (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by rw [v5]; exact w5)⟩) := by
    intro i; change hammingDistBool (C.get i) (C.get _) = 1; rw [u7, u7]; dsimp only; simp only [v5]
    have hiL : i.1 < L := (by omega); set t := i.1 / (2 * B); set s := i.1 % (2 * B)
    have hs : s < 2 * B := Nat.mod_lt _ u0
    have ht : t < 2 ^ K := (Nat.div_lt_iff_lt_mul u0).mpr
      (by dsimp only [L] at hiL; rwa [mul_comm (2 * B)] at hiL)
    have hi_dm : i.1 = 2 * B * t + s := (Nat.div_add_mod i.1 (2 * B)).symm
    by_cases hs_last : s + 1 < 2 * B
    · have hmod : (i.1 + 1) % L = i.1 + 1 := fD (by
        have h1 : 2 * B * (t + 1) ≤ L := zL _ ht; rw [Nat.mul_succ] at h1; omega)
      rw [hmod]
      have ht' : (i.1 + 1) / (2 * B) = t := by
        rw [show i.1 + 1 = (s + 1) + t * (2 * B) by rw [mul_comm t]; omega,
          Nat.add_mul_div_right _ _ u0, Nat.div_eq_of_lt hs_last, zero_add]
      have hs' : (i.1 + 1) % (2 * B) = s + 1 := by
        rw [show i.1 + 1 = (s + 1) + t * (2 * B) by rw [mul_comm t]; omega,
          Nat.add_mul_mod_self_right, fD hs_last]
      dsimp only [h7, u1]; rw [zU, zT, hs', zJ M (by omega) (by omega)]
      have hls : (symmDiff (h5 i.1) (h5 (i.1 + 1))).card =
          (s + 1) / 2 + (s + 1) % 2 - (s / 2 + s % 2) := by
        change (symmDiff (symmDiff (z3 Gset (z6 K t)) (za (gens (h4 t)) (s / 2 + s % 2)))
          (symmDiff (z3 Gset (z6 K ((i.1 + 1) / (2 * B)))) (za (gens (h4 ((i.1 + 1) / (2 * B))))
              (((i.1 + 1) % (2 * B)) / 2 + ((i.1 + 1) % (2 * B)) % 2)))).card = _
        rw [ht', hs', fG, symmDiff_self, bot_symmDiff,
          z0l (hginj (h4 t)) (by omega) (by omega)]; omega
      rw [hls]; dsimp only [cyclicDist]; omega
    · have w6 : s = 2 * B - 1 := by omega
      have w7 : (i.1 + 1) % L = 2 * B * ((t + 1) % 2 ^ K) := by
        have hi1 : i.1 + 1 = 2 * B * (t + 1) := by rw [Nat.mul_succ]; omega
        rw [hi1, show L = 2 * B * 2 ^ K from rfl, Nat.mul_mod_mul_left]
      have ht' : ((i.1 + 1) % L) / (2 * B) = (t + 1) % 2 ^ K := by rw [w7, Nat.mul_div_right _ u0]
      have hs' : ((i.1 + 1) % L) % (2 * B) = 0 := by rw [w7, Nat.mul_mod_right]
      dsimp only [h7, u1]; rw [zU, zT, hs', zJ M (by omega) (by omega)]
      have hl0 : h5 i.1 = h5 ((i.1 + 1) % L) := by
        dsimp only [h5]; rw [ht', hs']
        change symmDiff (z3 Gset (z6 K t))
          (za (gens (h4 t)) (s / 2 + s % 2)) = _
        have hbB : s / 2 + s % 2 = B := by omega
        have hpB : za (gens (h4 t)) B = Gset (h4 t) := by
          ext z; simp only [za, Gset, z1, mem_image, f4, f8, true_and]
          exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, a.2, h⟩⟩
        have hp0 : za (gens (h4 ((t + 1) % 2 ^ K))) 0 = ∅ := by simp [za]
        rw [hbB, hpB, u5 t ht, hp0, ← bot_eq_empty, symmDiff_bot]
      rw [hl0, symmDiff_self, bot_eq_empty, card_empty, zero_add]
      change cyclicDist (2 * M) (s / 2) (0 / 2) = 1; rw [w6]; dsimp only [cyclicDist]; omega
  have hL3 : 3 ≤ L := by
    calc 3 ≤ 4 * 4 := by omega
      _ ≤ (2 * B) * 2 ^ K := fK (by omega) h2K
  have hsc : IsSimpleCycle (hypercubeGraph (m + M)) C := ⟨by omega,
     List.nodup_iff_injective_get.mpr (fun i j hij => by
       by_contra hne
       have h1 := (u3 i.1 j.1 (by omega) (by omega)).1 (Fin.val_ne_of_ne hne)
       rw [← u7 i, ← u7 j, hij, z0d] at h1; omega),
     hadj⟩
  refine ⟨C, ⟨hsc, fun i j hdle r hr => ?_⟩, fun v => ?_⟩
  · rw [zo, u7, u7] at hdle hr; have hc := ((u3 i.1 j.1 (by omega) (by omega)).2 hdle).trans hr
    simpa only [cyclicDist, v5] using hc
  · let vL : Fin m → Bool := fun i => v ⟨i.1, by omega⟩
    let vR : Fin M → Bool := fun j => v ⟨m + j.1, by omega⟩
    have w8 : v = zt vL vR := by
      ext k; dsimp only [zt]; split_ifs with hk
      · rfl
      · dsimp only [vR]; congr 1; exact Fin.ext (by dsimp; omega)
    obtain ⟨c, hc⟩ := hcov (z09 vL)
    have w9 : ∃ t < 2 ^ K, z6 K t = c := by
      let img := (range (2 ^ K)).image (z6 K)
      have k0 : img.card = Fintype.card (Fin K → Bool) := by
        rw [Finset.card_image_of_injOn (fun a ha b hb h =>
          zy (mem_range.mp ha) (mem_range.mp hb) h)]
        simp
      have k1 : img = univ := Finset.eq_univ_of_card img k0
      obtain ⟨t, ht, htc⟩ := mem_image.mp (k1.symm ▸ f8 c); exact ⟨t, mem_range.mp ht, htc⟩
    obtain ⟨t, ht, htc⟩ := w9; have hidx : 2 * B * t < L := Nat.mul_lt_mul_of_pos_left ht u0
    refine ⟨C.get ⟨2 * B * t, by omega⟩, List.get_mem C _, (zo _ _ _).mpr ?_⟩
    rw [u7, w8]; dsimp only [h7, u1]; rw [zU, ← z0G vL, zT]
    have hl : h5 (2 * B * t) = z3 Gset c := by
      dsimp only [h5]; rw [Nat.mul_div_right _ u0, Nat.mul_mod_right, htc]; simp [za]
    rw [hl]; exact add_le_add hc ((card_filter_le _ _).trans (by simp))
private lemma z0t {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) (i₀ j₀ : Fin C.length) :
    HasDiamLe G (cyclicDist C.length i₀.1 j₀.1) (cyclicArcVerts C i₀ j₀) ∨
      HasDiamLe G (cyclicDist C.length i₀.1 j₀.1) (cyclicArcVerts C j₀ i₀) := by
  obtain ⟨hlen3, _, hadj⟩ := hC
  have h3 : 0 < C.length := by omega
  have h4 : ∀ (a k : ℕ), HasGraphDistLe G k
      (C.get ⟨a % C.length, Nat.mod_lt _ h3⟩)
      (C.get ⟨(a + k) % C.length, Nat.mod_lt _ h3⟩) := by
    intro a k
    induction k with
    | zero => exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ k' ih =>
      obtain ⟨p, hp⟩ := ih; have h1 := hadj ⟨(a + k') % C.length, Nat.mod_lt _ h3⟩
      have u1 : ((a + k') % C.length + 1) % C.length = (a + (k' + 1)) % C.length := by
        rw [Nat.add_mod ((a + k') % C.length), Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have h2 : G.Adj (C.get ⟨(a + k') % C.length, Nat.mod_lt _ h3⟩)
          (C.get ⟨(a + (k' + 1)) % C.length, Nat.mod_lt _ h3⟩) := by
        convert h1 using 2; exact Fin.ext (by dsimp; exact u1.symm)
      exact ⟨p.append (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), by simp; omega⟩
  have h6 : ∀ {d : ℕ} {x y : V}, HasGraphDistLe G d x y → HasGraphDistLe G d y x :=
    fun ⟨p, hp⟩ => ⟨p.reverse, by simpa using hp⟩
  have h7 : ∀ (a b : Fin C.length) (m : ℕ), (a.1 + m) % C.length = b.1 → m < C.length →
      HasDiamLe G m (cyclicArcVerts C a b) := by
    intro a b m hab hmL x hx y hy
    have h9 : ∀ w ∈ cyclicArcVerts C a b, ∃ t ≤ m,
        w = C.get ⟨(a.1 + t) % C.length, Nat.mod_lt _ h3⟩ := by
      rintro _ ⟨k, hk, rfl⟩; have ha2 := a.2; have hb2 := b.2; have hk2 := k.2
      have h5 : C.length ≤ a.1 + m → (a.1 + m) % C.length = a.1 + m - C.length := fun hge => by
          conv_lhs => rw [show a.1 + m = C.length + (a.1 + m - C.length) by omega]
          rw [Nat.add_mod_left, fD (by omega)]
      rcases hk with ⟨hab', hak, hkb⟩ | ⟨hba, hak | hkb⟩
      · have u2 : m = b.1 - a.1 := by
          by_cases hlt : a.1 + m < C.length
          · rw [fD hlt] at hab; omega
          · have := h5 (by omega); omega
        refine ⟨k.1 - a.1, by omega, congrArg C.get (Fin.ext ?_)⟩
        dsimp only; rw [show a.1 + (k.1 - a.1) = k.1 by omega, fD hk2]
      · have hge : C.length ≤ a.1 + m := by
          by_contra hlt; rw [fD (by omega)] at hab; omega
        have := h5 hge; refine ⟨k.1 - a.1, by omega, congrArg C.get (Fin.ext ?_)⟩
        dsimp only; rw [show a.1 + (k.1 - a.1) = k.1 by omega, fD hk2]
      · have hge : C.length ≤ a.1 + m := by
          by_contra hlt; rw [fD (by omega)] at hab; omega
        have := h5 hge; refine ⟨C.length - a.1 + k.1, by omega, congrArg C.get (Fin.ext ?_)⟩
        dsimp only; rw [show a.1 + (C.length - a.1 + k.1) = C.length + k.1 by omega,
          Nat.add_mod_left, fD hk2]
    obtain ⟨tx, htx, rfl⟩ := h9 x hx; obtain ⟨ty, hty, rfl⟩ := h9 y hy
    rcases le_total tx ty with hle | hle
    · have h0 := h4 (a.1 + tx) (ty - tx)
      have he : C.get ⟨(a.1 + tx + (ty - tx)) % C.length, Nat.mod_lt _ h3⟩ =
          C.get ⟨(a.1 + ty) % C.length, Nat.mod_lt _ h3⟩ :=
        congrArg C.get (Fin.ext (by dsimp; rw [show a.1 + tx + (ty - tx) = a.1 + ty by omega]))
      obtain ⟨p, hp⟩ : HasGraphDistLe G (ty - tx) _ _ := he ▸ h0; exact ⟨p, hp.trans (by omega)⟩
    · have h0 := h4 (a.1 + ty) (tx - ty)
      have he : C.get ⟨(a.1 + ty + (tx - ty)) % C.length, Nat.mod_lt _ h3⟩ =
          C.get ⟨(a.1 + tx) % C.length, Nat.mod_lt _ h3⟩ :=
        congrArg C.get (Fin.ext (by dsimp; rw [show a.1 + ty + (tx - ty) = a.1 + tx by omega]))
      obtain ⟨p, hp⟩ : HasGraphDistLe G (tx - ty) _ _ := he ▸ h0; exact h6 ⟨p, hp.trans (by omega)⟩
  have u0 : ∀ (a b : Fin C.length), a.1 ≤ b.1 →
      HasDiamLe G (cyclicDist C.length a.1 b.1) (cyclicArcVerts C a b) ∨
        HasDiamLe G (cyclicDist C.length a.1 b.1) (cyclicArcVerts C b a) := by
    intro a b hab; have := a.2; have := b.2; set δ := b.1 - a.1
    have h8 : cyclicDist C.length a.1 b.1 = min δ (C.length - δ) := by
      simp [cyclicDist, max_eq_right hab, min_eq_left hab, δ]
    by_cases hδ : δ = 0
    · left; rw [h8, hδ, min_eq_left (Nat.zero_le _)]
      exact h7 a b 0 (by rw [add_zero, fD a.2]; omega) h3
    · by_cases hshort : δ ≤ C.length - δ
      · left; rw [h8, min_eq_left hshort]
        exact h7 a b δ (by rw [show a.1 + δ = b.1 by omega, fD b.2])
          (by omega)
      · right; rw [h8, min_eq_right (by omega)]
        exact h7 b a (C.length - δ) (by
          rw [show b.1 + (C.length - δ) = C.length + a.1 by omega,
            Nat.add_mod_left, fD a.2]) (by omega)
  rcases le_total i₀.1 j₀.1 with h | h
  · exact u0 i₀ j₀ h
  · rw [show cyclicDist C.length i₀.1 j₀.1 = cyclicDist C.length j₀.1 i₀.1 by
      simp [cyclicDist, max_comm, min_comm]]
    exact (u0 j₀ i₀ h).symm
/-- Every `d`-locally isometric cycle in a graph `G` is `(d, d)`-injective, achieving the sharp
identity injectivity control `D(d) = d`. -/
theorem isLocallyIsometricCycle_isDDInjective {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {C : List V} (hC : IsLocallyIsometricCycle G d C) : IsDDInjectiveCycle G d d C := fun i j hd =>
  (z0t hC.1 i j).imp
    (fun h x hx y hy => let ⟨p, hp⟩ := h x hx y hy; ⟨p, hp.trans (hC.2 i j hd d hd)⟩)
    (fun h x hx y hy => let ⟨p, hp⟩ := h x hx y hy; ⟨p, hp.trans (hC.2 i j hd d hd)⟩)

/-- A simple cycle is `1`-locally isometric if and only if it is an induced (chordless) cycle. -/
theorem isLocallyIsometricCycle_one_iff_isInducedCycle {V : Type*} (G : SimpleGraph V)
    (C : List V) : IsLocallyIsometricCycle G 1 C ↔ IsInducedCycle G C := by
  refine ⟨fun ⟨hc, hi⟩ => ⟨hc, fun i j ha => ?_⟩,
    fun ⟨hc, hd⟩ => ⟨hc, fun i j ⟨p₀, h₀⟩ r ⟨p, hp⟩ => ?_⟩⟩
  · have h1 : HasGraphDistLe G 1 (C.get i) (C.get j) :=
      ⟨SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil, by simp⟩
    have hq : cyclicDist C.length i.1 j.1 ≤ 1 := hi i j h1 1 h1
    have hn : i.1 ≠ j.1 := fun e => G.loopless.irrefl _ (Fin.ext e ▸ ha)
    have := hc.1; have := i.2; have := j.2; dsimp only [cyclicDist] at hq
    by_cases h : i.1 < j.1
    · by_cases d1 : j.1 - i.1 = 1
      · left; rw [show i.1 + 1 = j.1 by omega, fD j.2]
      · right; rw [show j.1 + 1 = C.length by omega, Nat.mod_self]; omega
    · by_cases d1 : i.1 - j.1 = 1
      · right; rw [show j.1 + 1 = i.1 by omega, fD i.2]
      · left; rw [show i.1 + 1 = C.length by omega, Nat.mod_self]; omega
  · have hw : ∀ {u v : V} (q : G.Walk u v), q.length ≤ 1 → u = v ∨ G.Adj u v := by
      intro u v q hq; cases q with
      | nil => exact Or.inl rfl
      | cons ha q' => cases q' with
        | nil => exact Or.inr ha
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hq; omega
    have h1 : cyclicDist C.length i.1 j.1 ≤ 1 := by
      rcases hw p₀ h₀ with e | ha
      · cases List.nodup_iff_injective_get.mp hc.2.1 e; simp [cyclicDist]
      · have := hc.1; have := i.2; have := j.2; dsimp only [cyclicDist]
        rcases hd i j ha with h | h
        · by_cases hl : i.1 + 1 = C.length
          · rw [hl, Nat.mod_self] at h; omega
          · rw [fD (by omega)] at h; omega
        · by_cases hl : j.1 + 1 = C.length
          · rw [hl, Nat.mod_self] at h; omega
          · rw [fD (by omega)] at h; omega
    rcases Nat.eq_zero_or_pos r with rfl | _
    · cases List.nodup_iff_injective_get.mp hc.2.1
        (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)); simp [cyclicDist]
    · omega

/-- Strong local-isometry resolution of Problem 1.5: for every scale `d ∈ ℕ`, there exists a
covering radius `R ∈ ℕ` such that every Hamming hypercube `Q_n` (`n > 1`) admits an `R`-dense
and `d`-locally isometric simple cycle. -/
theorem hypercube_locally_isometric_dense_cycle (d : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ, 1 < n → ∃ C : List (Fin n → Bool),
      IsLocallyIsometricCycle (hypercubeGraph n) d C ∧
        IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C} := by
  let d' := max d 1; obtain ⟨M, R0, m0, hM, hb⟩ := z0E d' (Nat.le_max_right d 1)
  let R := max (R0 + M) (m0 + M)
  have mi : ∀ {n} {C : List (Fin n → Bool)}, IsLocallyIsometricCycle (hypercubeGraph n) d' C →
      IsLocallyIsometricCycle (hypercubeGraph n) d C :=
    fun ⟨hc, h⟩ => ⟨hc, fun i j ⟨p, hp⟩ => h i j ⟨p, hp.trans (Nat.le_max_left d 1)⟩⟩
  have mr : ∀ {n r} {S : Set (Fin n → Bool)}, r ≤ R → IsRDense (hypercubeGraph n) r S →
      IsRDense (hypercubeGraph n) R S :=
    fun hl hd v => let ⟨u, hu, p, hp⟩ := hd v; ⟨u, hu, p, hp.trans hl⟩
  refine ⟨R, fun n hn => ?_⟩
  by_cases hs : n < m0 + M
  · obtain ⟨C, hC, hR⟩ := z0N n (by omega) d'; exact ⟨C, mi hC, mr (by omega) hR⟩
  · obtain ⟨m, rfl⟩ := fM (show M ≤ n by omega); rw [add_comm M m]
    obtain ⟨K, g, hK, h1, h2, h3, h4, h5, h6⟩ := hb m (by omega)
    obtain ⟨C, hC, hR⟩ := z0H (Nat.le_max_right d 1) hM hK g h1 h2 h3 h4 h5 h6
    exact ⟨C, mi hC, mr (Nat.le_max_left _ _) hR⟩

/-- Sharp `(d, d)`-injective asymptotic hamiltonicity of hypercubes: for every `d ∈ ℕ` there
exists `R ∈ ℕ` such that every `Q_n` (`n > 1`) admits an `R`-dense, `(d, d)`-injective simple
cycle. -/
theorem hypercube_asymptotically_hamiltonian_sharp (d : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ, 1 < n → ∃ C : List (Fin n → Bool), IsSimpleCycle (hypercubeGraph n) C ∧
        IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C} ∧
        IsDDInjectiveCycle (hypercubeGraph n) d d C :=
  let ⟨R, hR⟩ := hypercube_locally_isometric_dense_cycle d
  ⟨R, fun n hn => let ⟨C, hC, hd⟩ := hR n hn;
    ⟨C, hC.1, hd, isLocallyIsometricCycle_isDDInjective hC⟩⟩

/-- Affirmative resolution of Georgakopoulos's Problem 1.5: the family of Hamming hypercubes
`(Q_n)_{n > 1}` is asymptotically hamiltonian. -/
theorem hypercube_asymptotically_hamiltonian :
    IsAsymptoticallyHamiltonian (fun n : {k : ℕ // 1 < k} => hypercubeGraph n.1) :=
  fun d => let ⟨R, hR⟩ := hypercube_asymptotically_hamiltonian_sharp d; ⟨d, R, fun n => hR n.1 n.2⟩
private lemma z0S {V : Type*} {G : SimpleGraph V} {d R : ℕ}
    {C : List V} (hC : IsLocallyIsometricCycle G d C) (hR : IsRDense G R {v : V | v ∈ C})
    (hlen : d + 1 ≤ C.length) :
    ∃ (T : Set V) (H : SimpleGraph T), IsRDense G (R + d) T ∧ IsDDInjectiveTree G d d T H := by
  obtain ⟨⟨hlen3, hnodup, hadj⟩, hiso⟩ := hC; let P : List V := C.drop d
  have w3 : P.length = C.length - d := List.length_drop
  have u5 : 0 < P.length := (by omega); have v6 : P.Nodup := hnodup.sublist (List.drop_sublist d C)
  have h7 : ∀ i : Fin P.length, P.get i = C.get ⟨d + i.1, by omega⟩ := fun i => by simp [P]
  have u6 : ∀ (i : ℕ) (hi : i + 1 < P.length),
      G.Adj (P.get ⟨i, Nat.lt_of_succ_lt hi⟩) (P.get ⟨i + 1, hi⟩) := by
    intro i hi; rw [h7, h7]; have ha := hadj ⟨d + i, by omega⟩
    have hm : (d + i + 1) % C.length = d + (i + 1) := by rw [fD (by omega)]; omega
    convert ha using 2; exact Fin.ext hm.symm
  set T : Set V := {v : V | v ∈ P}
  let h0 (x : T) : Fin P.length := Classical.choose (List.mem_iff_get.mp x.2)
  have h3 : ∀ x : T, P.get (h0 x) = x.1 := fun x => zCS (List.mem_iff_get.mp x.2)
  have h5 : f9 h0 := fun x y h => zE ((h3 x).symm.trans ((congrArg P.get h).trans (h3 y)))
  have u1 : Function.Surjective h0 := fun i =>
    ⟨⟨P.get i, List.get_mem P i⟩, List.nodup_iff_injective_get.mp v6 (h3 ⟨P.get i,
      List.get_mem P i⟩)⟩
  let H : SimpleGraph T :=
    { Adj := fun x y => (h0 x).1 + 1 = (h0 y).1 ∨ (h0 y).1 + 1 = (h0 x).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => by omega⟩ }
  have v1 : H ≤ G.induce T := by
    intro x y hxy; change G.Adj x.1 y.1
    rcases hxy with h | h
    · have ha := u6 (h0 x).1 (by have := (h0 y).2; omega)
      have hy : P.get ⟨(h0 x).1 + 1, by have := (h0 y).2; omega⟩ = y.1 := by
        rw [← h3 y]; congr 1; exact Fin.ext h
      rwa [h3 x, hy] at ha
    · have ha := u6 (h0 y).1 (by have := (h0 x).2; omega)
      have hx : P.get ⟨(h0 y).1 + 1, by have := (h0 x).2; omega⟩ = x.1 := by
        rw [← h3 x]; congr 1; exact Fin.ext h
      rw [h3 y, hx] at ha; exact SimpleGraph.adj_symm G ha
  have vAt : ∀ k (hk : k < P.length), ∃ x : T, (h0 x).1 = k := fun k hk =>
    let ⟨x, hx⟩ := u1 ⟨k, hk⟩; ⟨x, congrArg Fin.val hx⟩
  have h6 : ∀ (a m : ℕ) (x y : T), (h0 x).1 = a → (h0 y).1 = a + m → ∃ p : H.Walk x y, p.IsPath ∧
        ∀ z ∈ p.support, a ≤ (h0 z).1 ∧ (h0 z).1 ≤ a + m := by
    intro a m
    induction m generalizing a with
    | zero =>
      intro x y hx hy; have hxy : x = y := h5 (Fin.ext (by omega)); subst hxy
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun z hz => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz; omega⟩
    | succ m' ih =>
      intro x y hx hy; obtain ⟨w, hw⟩ := vAt (a + 1) (by have := (h0 y).2; omega)
      obtain ⟨q, hqp, hqsup⟩ := ih (a + 1) w y hw (by omega)
      have v2 : x ∉ q.support := fun hm => by have := (hqsup x hm).1; omega
      refine ⟨SimpleGraph.Walk.cons (Or.inl (by omega)) q, hqp.cons v2, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · omega
      · have := hqsup z hz'; omega
  have v3 : H.Connected := by
    obtain ⟨x₀, _⟩ := vAt 0 u5; refine @SimpleGraph.Connected.mk _ H ?_ ⟨x₀⟩; intro x y
    rcases le_total (h0 x).1 (h0 y).1 with h | h
    · obtain ⟨p, _, _⟩ := h6 (h0 x).1 ((h0 y).1 - (h0 x).1) x y rfl (by omega); exact ⟨p⟩
    · obtain ⟨p, _, _⟩ := h6 (h0 y).1 ((h0 x).1 - (h0 y).1) y x rfl (by omega); exact ⟨p.reverse⟩
  have u7 : H.IsAcyclic := by
    intro x c hc; have u9 := hc.three_le_length; let l := c.support.tail
    have v7 : l ≠ [] := by cases c with | nil => simp at u9 | cons _ _ => simp [l]
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image (univ : Finset (Fin l.length))
      (fun j => (h0 (l.get j)).1) ⟨⟨0, List.length_pos_iff.mpr v7⟩, f8 _⟩
    have v4 : l.Nodup := by simpa [l] using hc.support_nodup
    have v0 : c.length = l.length := by simp [l]
    have u2 : ∀ j : Fin l.length, l.get j = c.getVert (j.1 + 1) := by
      intro j
      have hv : j.1 + 1 < c.support.length := by rw [SimpleGraph.Walk.length_support]; omega
      have hg := congrArg (fun s => s[j.1 + 1]?) (SimpleGraph.Walk.cons_tail_support c).symm
      rw [SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
      simp only [List.getElem?_cons_succ] at hg
      have hl : l[j.1]? = some (l.get j) := List.getElem?_eq_getElem j.2
      have hr : c.support[j.1 + 1]? = some (c.support[j.1 + 1]'hv) := List.getElem?_eq_getElem hv
      exact Option.some.inj (hl.symm.trans (hg.symm.trans hr))
    have u8 : ∀ j : Fin l.length,
        H.Adj (l.get j) (l.get ⟨(j.1 + 1) % l.length, Nat.mod_lt _ (by omega)⟩) := by
      intro j; rw [u2, u2]; dsimp only
      by_cases hlast : j.1 + 1 = l.length
      · rw [hlast, Nat.mod_self, zero_add, show c.getVert l.length = c.getVert 0 by
          rw [← v0, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]]
        exact c.adj_getVert_succ (by omega)
      · rw [fD (by have := j.2; omega)]; exact c.adj_getVert_succ (by have := j.2; omega)
    have hl3 : 3 ≤ l.length := by omega
    let h4 : Fin l.length := ⟨(k.1 + l.length - 1) % l.length, Nat.mod_lt _ (by omega)⟩
    let h9 : Fin l.length := ⟨(k.1 + 1) % l.length, Nat.mod_lt _ (by omega)⟩
    have hps : (h4.1 + 1) % l.length = k.1 := by
      dsimp only [h4]; have := k.2
      by_cases hk0 : k.1 = 0
      · rw [hk0, zero_add, fD (show l.length - 1 < l.length by omega),
          show l.length - 1 + 1 = l.length by omega, Nat.mod_self]
      · rw [show k.1 + l.length - 1 = l.length + (k.1 - 1) by omega,
          Nat.add_mod_left, fD (show k.1 - 1 < l.length by omega),
          show k.1 - 1 + 1 = k.1 by omega, fD k.2]
    have ha1 : H.Adj (l.get h4) (l.get k) := by
      convert u8 h4 using 2; exact Fin.ext (by dsimp; exact hps.symm)
    have ha2 : H.Adj (l.get k) (l.get h9) := u8 k
    have hm1 := hk h4 (f8 _); have hm2 := hk h9 (f8 _)
    have v8 : h4 = h9 := List.nodup_iff_injective_get.mp v4
      (h5 (Fin.ext (by dsimp only [H] at ha1 ha2; omega)))
    have hne : h4.1 ≠ h9.1 := by
      dsimp only [h4, h9]; have := k.2
      by_cases hk0 : k.1 = 0
      · rw [hk0, zero_add, zero_add, fD (by omega), fD (by omega)]; omega
      · rw [show k.1 + l.length - 1 = l.length + (k.1 - 1) by omega,
          Nat.add_mod_left, fD (by omega)]
        by_cases hkl : k.1 + 1 = l.length
        · rw [hkl, Nat.mod_self]; omega
        · rw [fD (by omega)]; omega
    exact hne (congrArg Fin.val v8)
  have u3 : IsRDense G (R + d) T := by
    intro v; obtain ⟨u, huC, pv, hpv⟩ := hR v; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp huC
    by_cases hid : d ≤ i.1
    · refine ⟨P.get ⟨i.1 - d, by have := i.2; omega⟩, List.get_mem P _, ?_⟩
      rw [h7]; simp only [show d + (i.1 - d) = i.1 by omega]; exact ⟨pv, hpv.trans (by omega)⟩
    · have v9 : ∀ m : ℕ, ∀ a : ℕ, (ha : a + m < C.length) →
          HasGraphDistLe G m (C.get ⟨a, by omega⟩) (C.get ⟨a + m, ha⟩) := by
        intro m
        induction m with
        | zero => intro a _; exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
        | succ m' ih =>
          intro a ha; obtain ⟨q, hq⟩ := ih a (by omega); have h1 := hadj ⟨a + m', by omega⟩
          have h2 : G.Adj (C.get ⟨a + m', by omega⟩) (C.get ⟨a + (m' + 1), ha⟩) := by
            have he : a + (m' + 1) = (a + m' + 1) % C.length := by
              rw [fD (by omega)]; omega
            convert h1 using 2; exact Fin.ext he
          exact ⟨q.append (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil), by simp; omega⟩
      obtain ⟨q, hq⟩ := v9 (d - i.1) i.1 (by omega); refine ⟨P.get ⟨0, u5⟩, List.get_mem P _, ?_⟩
      rw [h7]; simp only [add_zero]
      have v5 : i.1 + (d - i.1) = d := by omega
      have hq' : HasGraphDistLe G (d - i.1) (C.get i) (C.get ⟨d, by omega⟩) := by
        have u4 : C.get ⟨i.1 + (d - i.1), by omega⟩ = C.get ⟨d, by omega⟩ :=
          congrArg C.get (Fin.ext v5)
        exact u4 ▸ ⟨q, hq⟩
      obtain ⟨q₂, hq₂⟩ := hq'; exact ⟨pv.append q₂, by rw [SimpleGraph.Walk.length_append]; omega⟩
  have u0 : ∀ m : ℕ, ∀ u v : T, (h0 v).1 = (h0 u).1 + m → HasGraphDistLe G m u.1 v.1 := by
    intro m
    induction m with
    | zero =>
      intro u v he; cases h5 (Fin.ext (by omega)); exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
    | succ m' ih =>
      intro u v he; obtain ⟨w, hw⟩ := vAt ((h0 u).1 + 1) (by have := (h0 v).2; omega)
      obtain ⟨pw, hpw⟩ := ih w v (by omega)
      exact ⟨SimpleGraph.Walk.cons (v1 (Or.inl hw.symm)) pw, Nat.succ_le_succ hpw⟩
  have h8 : ∀ a b : T, (h0 a).1 ≤ (h0 b).1 →
      ∀ q : H.Walk a b, q.IsPath → HasGraphDistLe G d a.1 b.1 →
        HasDiamLe G d {w : V | ∃ z ∈ q.support, w = z.1} := by
    intro a b hab q hqp hdab
    obtain ⟨q₀, hq₀p, hq₀sup⟩ := h6 (h0 a).1 ((h0 b).1 - (h0 a).1) a b rfl (by omega)
    have w0 : q = q₀ := congrArg Subtype.val
      (@Subsingleton.elim _ (SimpleGraph.IsAcyclic.subsingleton_path u7 a b) ⟨q, hqp⟩ ⟨q₀, hq₀p⟩)
    subst w0; let iC : Fin C.length := ⟨d + (h0 a).1, by omega⟩
    let jC : Fin C.length := ⟨d + (h0 b).1, by omega⟩
    have hdC : HasGraphDistLe G d (C.get iC) (C.get jC) := by
      have ea : C.get iC = a.1 := (h7 (h0 a)).symm.trans (h3 a)
      have eb : C.get jC = b.1 := (h7 (h0 b)).symm.trans (h3 b); rwa [ea, eb]
    have w1 : cyclicDist C.length iC.1 jC.1 ≤ d := hiso iC jC hdC d hdC
    have w4 : (h0 b).1 - (h0 a).1 ≤ d := by
      dsimp only [cyclicDist, iC, jC] at w1; have := (h0 b).2; omega
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩; have := hq₀sup z₁ hz₁; have := hq₀sup z₂ hz₂
    rcases le_total (h0 z₁).1 (h0 z₂).1 with hz | hz
    · obtain ⟨pw, hpw⟩ := u0 ((h0 z₂).1 - (h0 z₁).1) z₁ z₂ (by omega); exact ⟨pw, by omega⟩
    · obtain ⟨pw, hpw⟩ := u0 ((h0 z₁).1 - (h0 z₂).1) z₂ z₁ (by omega)
      exact ⟨pw.reverse, by simp; omega⟩
  refine ⟨T, H, u3, v1, ⟨v3, u7⟩, fun x y hd p hp => ?_⟩
  rcases le_total (h0 x).1 (h0 y).1 with h | h
  · exact h8 x y h p hp hd
  · have hd' : HasGraphDistLe G d y.1 x.1 := let ⟨w, hw⟩ := hd; ⟨w.reverse, by simpa using hw⟩
    have w2 := h8 y x h p.reverse (by simpa using hp) hd'; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    exact w2 z₁.1 ⟨z₁, by simpa using hz₁, rfl⟩ z₂.1 ⟨z₂, by simpa using hz₂, rfl⟩

/-- The family of Hamming hypercubes `(Q_n)_{n ≥ 1}` admits an asymptotic spanning tree family
(with the sharp identity injectivity bound `D(d) = d`), confirming the open property noted in
Section 1.7 of Georgakopoulos's paper. -/
theorem hypercube_has_asymptotic_spanning_tree :
    HasAsymptoticSpanningTree (fun n : {k : ℕ // 1 ≤ k} => hypercubeGraph n.1) := by
  intro d; obtain ⟨R, hR⟩ := hypercube_locally_isometric_dense_cycle d
  refine ⟨d, R + d + 2, fun ⟨n, hn⟩ => ?_⟩
  have hsingle : ∀ {n : ℕ} (v₀ : Fin n → Bool),
      IsDDInjectiveTree (hypercubeGraph n) d d {v₀} ⊥ := fun v₀ =>
    ⟨bot_le, ⟨@SimpleGraph.Connected.mk _ ⊥ (fun x y => by
        have : x = y := zE (x.2.trans y.2.symm); subst this
        exact ⟨SimpleGraph.Walk.nil⟩) ⟨⟨v₀, rfl⟩⟩,
      fun _ c hc => by cases c with | nil => simp at hc | cons h _ => exact h⟩,
      fun _ _ _ _ _ _ ⟨z₁, _, hz₁⟩ _ ⟨z₂, _, hz₂⟩ => by
        rw [hz₁, hz₂, z₁.2, z₂.2]; exact ⟨SimpleGraph.Walk.nil, Nat.zero_le d⟩⟩
  by_cases hsmall : n ≤ d + 1
  · let v₀ : Fin n → Bool := fun _ => false
    refine ⟨{v₀}, ⊥, fun v => ⟨v₀, Set.mem_singleton v₀, (zo _ _ _).mpr ?_⟩, hsingle v₀⟩
    have hc : hammingDistBool v v₀ ≤ n := (card_filter_le _ _).trans (by simp); omega
  · obtain ⟨C, hC, hCR⟩ := hR n (by omega)
    by_cases hlen : d + 1 ≤ C.length
    · obtain ⟨T, H, hTd, hTi⟩ := z0S hC hCR hlen
      exact ⟨T, H, fun v => let ⟨u, hu, p, hp⟩ := hTd v; ⟨u, hu, p, hp.trans (by omega)⟩, hTi⟩
    · let i₀ : Fin C.length := ⟨0, by have := hC.1.1; omega⟩
      refine ⟨{C.get i₀}, ⊥, fun v => ?_, hsingle (C.get i₀)⟩
      obtain ⟨u, hu, pv, hpv⟩ := hCR v; obtain ⟨iu, rfl⟩ := List.mem_iff_get.mp hu
      have hm_l : ∀ a b : Fin C.length, C.get a ∈ cyclicArcVerts C a b := fun a b =>
        ⟨a, if h : a.1 ≤ b.1 then Or.inl ⟨h, le_rfl, h⟩ else Or.inr ⟨by omega, Or.inl le_rfl⟩, rfl⟩
      have hm_r : ∀ a b : Fin C.length, C.get b ∈ cyclicArcVerts C a b := fun a b =>
        ⟨b, if h : a.1 ≤ b.1 then Or.inl ⟨h, h, le_rfl⟩ else Or.inr ⟨by omega, Or.inr le_rfl⟩, rfl⟩
      obtain ⟨q, hq⟩ : HasGraphDistLe (hypercubeGraph n) (cyclicDist C.length iu.1 i₀.1)
          (C.get iu) (C.get i₀) :=
        (z0t hC.1 iu i₀).elim
          (fun h => h _ (hm_l iu i₀) _ (hm_r iu i₀))
          (fun h => h _ (hm_r i₀ iu) _ (hm_l i₀ iu))
      have hcd : cyclicDist C.length iu.1 i₀.1 ≤ d := by
        have := iu.2; have := i₀.2; dsimp only [cyclicDist]; omega
      exact ⟨C.get i₀, rfl, pv.append q, by simp; omega⟩

/-- Non-asymptotic parameter lower bound for asymptotic hamiltonicity controls on hypercubes:
if `Q_n` (`n ≥ R + D + 1`) admits an `R`-dense and `(d, D)`-injective simple cycle, then
`d ≤ 2 * R + D` (and in particular `d ≤ 2 * (R + D)`). -/
theorem hypercube_control_lower_bound {n d D R : ℕ} (hn : R + D + 1 ≤ n)
    {C : List (Fin n → Bool)} (hC : IsSimpleCycle (hypercubeGraph n) C)
    (hR : IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C})
    (hD : IsDDInjectiveCycle (hypercubeGraph n) d D C) :
    d ≤ 2 * R + D := by
  by_contra hgt
  let i₀ : Fin C.length := ⟨0, by have := hC.1; omega⟩; let u₀ := C.get i₀
  let v : Fin n → Bool := fun k => if k.1 < R + D + 1 then !(u₀ k) else u₀ k
  have hdv : hammingDistBool u₀ v = R + D + 1 := by
    have hf : univ.filter (fun k : Fin n => u₀ k ≠ v k) =
        univ.filter (fun k : Fin n => 0 ≤ k.1 ∧ k.1 < R + D + 1) := by
      ext k; simp only [f4, f8, true_and, zero_le, v]
      split_ifs with hk
      · simp only [hk, iff_true]; cases u₀ k <;> simp
      · simp only [ne_eq, not_true_eq_false, hk]
    rw [hammingDistBool, hf, zB n 0 (R + D + 1) hn, Nat.sub_zero]
  obtain ⟨u, huC, hvu⟩ := hR v; obtain ⟨iu, rfl⟩ := List.mem_iff_get.mp huC
  have hvu' : hammingDistBool v (C.get iu) ≤ R := (zo R _ _).mp hvu
  have hu₀u : HasGraphDistLe (hypercubeGraph n) d u₀ (C.get iu) := (zo d _ _).mpr
      ((z04 u₀ v (C.get iu)).trans (by omega))
  have mem_ends : ∀ a b : Fin C.length, C.get a ∈ cyclicArcVerts C a b ∧
      C.get b ∈ cyclicArcVerts C a b := fun a b =>
    ⟨⟨a, by by_cases h : a.1 ≤ b.1
            · exact Or.inl ⟨h, le_rfl, h⟩
            · exact Or.inr ⟨by omega, Or.inl le_rfl⟩, rfl⟩,
     ⟨b, by by_cases h : a.1 ≤ b.1
            · exact Or.inl ⟨h, h, le_rfl⟩
            · exact Or.inr ⟨by omega, Or.inr le_rfl⟩, rfl⟩⟩
  have hleD : HasGraphDistLe (hypercubeGraph n) D u₀ (C.get iu) := by
    rcases hD i₀ iu hu₀u with h | h
    · exact h _ (mem_ends i₀ iu).1 _ (mem_ends i₀ iu).2
    · exact h _ (mem_ends iu i₀).2 _ (mem_ends iu i₀).1
  have hD' : hammingDistBool u₀ (C.get iu) ≤ D := (zo D _ _).mp hleD
  have htri := z04 u₀ (C.get iu) v; rw [z06 (C.get iu) v, hdv] at htri; omega

/-- Sphere-packing lower bound for `d`-locally isometric cycles in hypercubes: if for arbitrarily
large dimensions `n`, `Q_n` admits an `R`-dense and `d`-locally isometric simple cycle, then
`d ≤ 2 * R` (equivalently `R ≥ ⌈d / 2⌉`), so `R(d)` must diverge at least linearly in `d`. -/
theorem hypercube_locally_isometric_radius_lower_bound (d R : ℕ)
    (hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ C : List (Fin n → Bool),
        IsLocallyIsometricCycle (hypercubeGraph n) d C ∧
          IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C}) :
    d ≤ 2 * R := by
  by_contra hgt
  set s := R + 1; set C0 := (2 * (2 * R + 1) + 1) * (R + 1) * s.factorial
  obtain ⟨n, hn, C, ⟨hsc, hiso⟩, hR⟩ := hex (C0 * 2 ^ R + 2 * s + 1)
  have hLpos : 0 < C.length := by have := hsc.1; omega
  let i₀ : Fin C.length := ⟨0, hLpos⟩; let u₀ := C.get i₀
  let Bs := univ.filter (fun v : Fin n → Bool => hammingDistBool u₀ v ≤ s)
  let NearIdx := univ.filter (fun j : Fin C.length => cyclicDist C.length i₀.1 j.1 ≤ 2 * R + 1)
  let BallR := univ.filter (fun E : Finset (Fin n) => E.card ≤ R)
  have hBs_le : Bs.card ≤ NearIdx.card * BallR.card := by
    rw [← card_product]
    refine (card_le_card (t := (NearIdx ×ˢ BallR).image
      (fun p => zK (C.get p.1) (zm p.2))) ?_).trans card_image_le
    intro v hv; have hvs : hammingDistBool u₀ v ≤ s := (f5 hv).2
    obtain ⟨u, huC, hvu⟩ := hR v; obtain ⟨j, rfl⟩ := List.mem_iff_get.mp huC
    have hvu' : hammingDistBool v (C.get j) ≤ R := (zo R _ _).mp hvu
    have h0j : hammingDistBool u₀ (C.get j) ≤ 2 * R + 1 := (z04 u₀ v (C.get j)).trans (by omega)
    have hcyc : cyclicDist C.length i₀.1 j.1 ≤ 2 * R + 1 :=
      hiso i₀ j ((zo d _ _).mpr (h0j.trans (by omega)))
        (2 * R + 1) ((zo _ _ _).mpr h0j)
    let E := univ.filter (fun k : Fin n => C.get j k ≠ v k)
    have hEc : E.card ≤ R := by rw [z06] at hvu'; exact hvu'
    refine mem_image.mpr ⟨(j, E), mem_product.mpr ⟨f6 ⟨f8 _, hcyc⟩, f6 ⟨f8 _, hEc⟩⟩, ?_⟩
    ext k; dsimp only [zK, zm]; simp only [E, f4, f8, true_and]
    cases C.get j k <;> cases v k <;> simp
  have hNear : NearIdx.card ≤ 2 * (2 * R + 1) + 1 := by
    set K := 2 * R + 1
    let fwd : Finset (Fin C.length) := (range (K + 1)).image
      (fun t => ⟨t % C.length, Nat.mod_lt _ hLpos⟩)
    let bwd : Finset (Fin C.length) := (range K).image
      (fun t => ⟨(C.length - 1 - t) % C.length, Nat.mod_lt _ hLpos⟩)
    refine (card_le_card (t := fwd ∪ bwd) ?_).trans
      ((card_union_le _ _).trans ?_)
    · intro j hj; have hc := (f5 hj).2
      dsimp only [cyclicDist, i₀] at hc; rw [Nat.zero_max, Nat.zero_min, Nat.sub_zero] at hc
      by_cases h1 : j.1 ≤ K
      · exact fQ _ (mem_image.mpr
          ⟨j.1, mem_range.mpr (by omega), Fin.ext (fD j.2)⟩)
      · have h2 : C.length - j.1 ≤ K := by omega
        have hjpos : 1 ≤ C.length - j.1 := by have := j.2; omega
        exact fR _ (mem_image.mpr
          ⟨C.length - 1 - j.1, mem_range.mpr (by omega),
           Fin.ext (by dsimp; rw [show C.length - 1 - (C.length - 1 - j.1) = j.1 by omega,
             fD j.2])⟩)
    · have c1 : fwd.card ≤ K + 1 := card_image_le.trans (by simp)
      have c2 : bwd.card ≤ K := card_image_le.trans (by simp); omega
  have hBallR : BallR.card ≤ (R + 1) * n ^ R := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; simpa [BallR] using z0i (α := Fin n) R
  have hBs_ge : n.choose s ≤ Bs.card := by
    have hpow : ((univ : Finset (Fin n)).powersetCard s).card = n.choose s := (by simp); rw [← hpow]
    refine fA (fun E => zK u₀ (zm E)) ?_ ?_
    · intro E hE; have hEc := (mem_powersetCard.mp hE).2; refine f6 ⟨f8 _, ?_⟩
      have hf : univ.filter (fun k : Fin n => u₀ k ≠ zK u₀ (zm E) k) = E := by
        ext k; dsimp only [zK, zm]
        by_cases hk : k ∈ E <;> cases u₀ k <;> simp [hk]
      rw [hammingDistBool, hf, hEc]
    · intro E₁ _ E₂ _ heq; ext k; have := congrFun heq k; dsimp only [zK, zm] at this
      by_cases h1 : k ∈ E₁ <;> by_cases h2 : k ∈ E₂ <;> cases u₀ k <;> simp [h1, h2] at this ⊢
  have hchoose : (n - s) ^ s ≤ n.choose s * s.factorial := by
    rw [mul_comm (n.choose s), ← Nat.descFactorial_eq_factorial_mul_choose]
    have hrec : ∀ k ≤ s, (n - s) ^ k ≤ n.descFactorial k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k' ih =>
        intro hk; rw [pow_succ, Nat.descFactorial_succ, mul_comm (n - k')]
        exact fK (ih (by omega)) (by omega)
    exact hrec s le_rfl
  have hup : (n - s) ^ s ≤ C0 * n ^ R := by
    refine hchoose.trans ?_
    calc n.choose s * s.factorial ≤ Bs.card * s.factorial := zR _ hBs_ge
      _ ≤ ((2 * (2 * R + 1) + 1) * ((R + 1) * n ^ R)) * s.factorial :=
          zR _ (hBs_le.trans (fK hNear hBallR))
      _ = C0 * n ^ R := by dsimp only [C0]; ring
  have hlow : C0 * n ^ R < (n - s) ^ s := by
    have hnR : n ^ R ≤ 2 ^ R * (n - s) ^ R := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) R
    have hgt1 : C0 * 2 ^ R < n - s := by omega
    have hpos : 0 < (n - s) ^ R := Nat.pow_pos (by omega)
    calc C0 * n ^ R ≤ C0 * (2 ^ R * (n - s) ^ R) := zL _ hnR
      _ = (C0 * 2 ^ R) * (n - s) ^ R := (mul_assoc _ _ _).symm
      _ < (n - s) * (n - s) ^ R := Nat.mul_lt_mul_of_pos_right hgt1 hpos
      _ = (n - s) ^ s := (pow_succ' (n - s) R).symm
  omega
end P1

section P16
open Finset List Nat SimpleGraph
private abbrev p16_D := @testBit_xor
private abbrev p16_aD := @Finset.card_image_of_injective
private abbrev p16_a6 := @Fin.val_ne_of_ne
private abbrev p16_u := @testBit_succ
private abbrev p16_R {α l a} := (@mem_iff_getElem α a l).mp
private abbrev p16_7 := @mod_eq_of_lt
private abbrev p16_r := @xor_lt_two_pow
private abbrev p16_e := @of_not_not
private abbrev p16_a5 {b} := (Bool.eq_false_iff (b := b)).mpr
private abbrev p16_X := @eq_of_testBit_eq
private abbrev p16_g := hypercubeGraph
private abbrev p16_b N := Fin N → Bool
private abbrev p16_h r := Fin (2 ^ (r + 2))
private abbrev p16_a3 r := p16_b (2 ^ (r + 2))
private lemma p16_9 r : 0 < 2 ^ r := Nat.two_pow_pos r
private lemma p16_C {r} (h : 1 ≤ r) : 1 < 2 ^ r := Nat.one_lt_two_pow (by omega)
private lemma p16_ab {a b} (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) h
private lemma p16_a8 {a b} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
private lemma p16_H r : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; omega
private lemma p16_aL {α G a b} {S : Set α} (h : a ≤ b) (d : IsRDense G a S) : IsRDense G b S :=
 fun v => let ⟨u, m, p, q⟩ := d v; ⟨u, m, p, q.trans h⟩
private def p16_0 {N} (u v : p16_b N) : p16_b N := fun i => u i ^^ v i
private def p16_Q N : p16_b N := fun _ => false
private def p16_2 {N} (i : Fin N) : p16_b N := (· == i)
private lemma p16_am {N} (u v : p16_b N) : p16_0 u v = p16_0 v u := funext fun _ => Bool.xor_comm ..
private lemma p16_S {N} (u v w : p16_b N) : p16_0 (p16_0 u v) w = p16_0 u (p16_0 v w) :=
 funext fun _ => Bool.xor_assoc ..
private lemma p16_aK {N} (u v : p16_b N) : p16_0 (p16_0 u v) v = u := by ext; simp [p16_0]
private lemma p16_Y {N} (u v : p16_b N) : p16_0 u (p16_0 u v) = v := by ext; simp [p16_0]
private lemma p16_aw {a b} (h : (a ^^ b) = false) : a = b := by cases a <;> cases b <;> trivial
private lemma p16_af {N} {x y : Fin N} (h : x.1 ≠ y.1) : p16_2 y x = false :=
 beq_false_of_ne (Fin.ne_of_val_ne h)
private lemma p16_ax {N} {a b c d : p16_b N} (h : p16_0 a c = p16_0 b d) : p16_0 a b = p16_0 c d :=
 funext fun i => by
  have := congrFun h i; dsimp [p16_0] at *; revert this
  cases a i <;> cases b i <;> cases c i <;> cases d i <;> simp
private lemma p16_a7 {N} u (i : Fin N) : (p16_g N).Adj u (p16_0 u (p16_2 i)) := card_eq_one.mpr
 ⟨i, by ext j; rw [Finset.mem_filter, Finset.mem_singleton, p16_0, p16_2]
        by_cases h : j = i <;> cases u j <;> simp [h]⟩
private lemma p16_aO {N u v} : (p16_g N).Adj u v ↔ ∃ i, p16_0 u v = p16_2 i :=
 ⟨fun h => let ⟨i, o⟩ := card_eq_one.mp h; ⟨i, funext fun j => by
  have : u j ≠ v j ↔ j = i := by simpa using Finset.ext_iff.mp o j
  by_cases j = i <;> cases u j <;> cases v j <;> simp_all [p16_0, p16_2]⟩,
  fun ⟨i, h⟩ => (show v = p16_0 u (p16_2 i) by rw [← h, p16_Y]) ▸ p16_a7 u i⟩
private lemma p16_U {N} {S : Finset (Fin N)} a {i} (o : ∀ x ∉ S, a x = false) (m : i ∈ S) x
 (h : x ∉ S) : p16_0 a (p16_2 i) x = false := by
 simp [p16_0, o x h, p16_2, show x ≠ i from (h <| · ▸ m)]
private def p16_d {N} (P u : p16_b N) := (finRange N).foldr (fun i => ((P i && u i) ^^ ·)) false
private lemma p16_as {N} {P u : p16_b N} (o : ∀ i, (P i && u i) = false) : p16_d P u = false := by
 unfold p16_d; simp only [o]; induction (finRange N) <;> simp_all
private lemma p16_i {N} (P u v : p16_b N) : p16_d P (p16_0 u v) = (p16_d P u ^^ p16_d P v) := by
 unfold p16_d p16_0; induction (finRange N) with | nil => rfl | cons a _ h =>
  rw [foldr_cons, foldr_cons, foldr_cons, h, Bool.and_xor_distrib_left]
  simp only [Bool.xor_assoc, Bool.xor_left_comm (P a && v a)]
private lemma p16_ag {N} (P u : p16_b N) i (o : ∀ j ≠ i, (P j && u j) = false) :
 p16_d P u = (P i && u i) := by
 have f (l : List (Fin N)) (d : l.Nodup) : l.foldr (fun j => ((P j && u j) ^^ ·)) false =
  if i ∈ l then P i && u i else false := by
  induction l with | nil => rfl | cons a _ h =>
   rw [nodup_cons] at d; by_cases e : a = i <;> [simp_all; simp_all [o a e, Ne.symm e]]
 simpa [p16_d] using f _ (nodup_finRange N)
private lemma p16_p {N} (P : p16_b N) i : p16_d P (p16_2 i) = P i := by
 simpa [p16_2] using p16_ag P (p16_2 i) i fun _ h => by simp [p16_2, h]
private abbrev p16_O {N} (u : p16_b N) := p16_d (fun _ => true) u
private abbrev p16_t r (u : p16_a3 r) := p16_d (·.1 / 2 ^ r == 0) u
private def p16_o {N} (u : p16_b N) :=
 (finRange N).foldr (fun i a => if u i then i.1 ^^^ a else a) 0
private lemma p16_ar {N} (u : p16_b N) b : (p16_o u).testBit b = p16_d (·.1.testBit b) u := by
 unfold p16_o p16_d; induction (finRange N) with
 | nil => simp | cons a _ h => dsimp; cases u a <;> simp [h]
private lemma p16_G {N} (u v : p16_b N) : p16_o (p16_0 u v) = p16_o u ^^^ p16_o v :=
 p16_X fun _ => by simp [p16_ar, p16_i]
private lemma p16_K {N} (i : Fin N) : p16_o (p16_2 i) = i.1 :=
 p16_X fun _ => by simp [p16_ar, p16_p]
private lemma p16_ba {m} (u : p16_b (2 ^ m)) : p16_o u < 2 ^ m := by
 unfold p16_o; induction (finRange (2 ^ m)) with
 | nil => exact p16_9 m | cons a _ h => dsimp; split_ifs <;> [exact p16_r a.2 h; exact h]
private lemma p16_aJ {a b} (h : a ^^^ b = 0) : a = b :=
 p16_X fun i => p16_aw (by simpa using congrArg (·.testBit i) h)
private lemma p16_al (a b : ℕ) : a ^^^ b ^^^ b = a := by rw [Nat.xor_assoc, Nat.xor_self, xor_zero]
private lemma p16_aX (a b : ℕ) : a ^^^ (a ^^^ b) ^^^ b = 0 := by
 rw [← Nat.xor_assoc, Nat.xor_self, zero_xor, Nat.xor_self]
private lemma p16_aP t : (t + 1).testBit 0 = !t.testBit 0 := by
 rcases mod_two_eq_zero_or_one t with h | h <;> simp [add_mod, h]
private lemma p16_x {q c y : ℕ} (h : y < q) : (c * q + y) / q = c ∧ (c * q + y) % q = y :=
 ⟨by rw [add_comm, add_mul_div_right _ _ (by omega), div_eq_of_lt h, zero_add], by simp [p16_7 h]⟩
private lemma p16_a2 {r} c x i (h : x < 2 ^ r) :
 (c * 2 ^ r + x).testBit i = if i < r then x.testBit i else c.testBit (i - r) := by
 split_ifs with l
 · simpa [l] using ((congrArg (·.testBit i) (p16_x h).2).symm.trans (testBit_mod_two_pow ..)).symm
 · simpa [← shiftRight_eq_div_pow, add_sub_of_le (by omega : r ≤ i)] using
   congrArg (·.testBit (i - r)) (p16_x (c := c) h).1
private lemma p16_at {r c d x y} (u : x < 2 ^ r) (v : y < 2 ^ r) :
    (c * 2 ^ r + x) ^^^ (d * 2 ^ r + y) = (c ^^^ d) * 2 ^ r + (x ^^^ y) := p16_X fun i =>
  by rw [p16_D, p16_a2 _ _ i u, p16_a2 _ _ i v, p16_a2 _ _ i (p16_r u v)]
     split_ifs <;> simp
private lemma p16_V r x y : (x ^^^ y) / 2 ^ r = x / 2 ^ r ^^^ y / 2 ^ r := by
 simp only [← shiftRight_eq_div_pow, shiftRight_xor_distrib]
private lemma p16_ao {r x} (h : x < 2 ^ (r + 2)) : x / 2 ^ r < 4 :=
 (div_lt_iff_lt_mul (p16_9 r)).mpr (p16_H r ▸ h)
private abbrev p16_aa k P := (List.range k).findIdx P
private lemma p16_aR {k x y} (u : x < 2 ^ k) (v : y < 2 ^ k) (n : x ≠ y) :
 let p := p16_aa k (x ^^^ y).testBit
 p < k ∧ (x ^^^ y).testBit p = true ∧ ∀ j < p, (x ^^^ y).testBit j = false :=
 have ⟨i, m, p⟩ : ∃ i < k, (x ^^^ y).testBit i = true := p16_e fun h => n (p16_aJ <|
  p16_X fun i => (if l : i < k then p16_a5 (h ⟨i, l, ·⟩)
   else testBit_lt_two_pow ((p16_r u v).trans_le (p16_a8 (by omega)))).trans
    (zero_testBit i).symm)
 have l := findIdx_lt_length_of_exists ⟨i, List.mem_range.mpr m, p⟩
 ⟨by simpa using l, by simpa using findIdx_getElem (w := l), fun _ j => by
  simpa using not_of_lt_findIdx j⟩
private def p16_1 r x := let q := 2 ^ r; let c := x / q; let y := x % q; let b := 2 ^ log 2 y
 if y = 0 then (if c = 3 then 4 * q else if c = 1 then 4 * q + 1 else 0)
 else if c = 0 then 4 * q + 1 + y
 else if y = b then (if c = 1 ∧ 1 < y then 4 * y + 1 else if c = 3 then 4 * y + 3 else 0)
 else if c = 3 then (if y = b + 1 then 1 else 4 * y) else 4 * y + c
private def p16_6 r x := let c := x / 2 ^ r; let y := x % 2 ^ r; let b := 2 ^ log 2 y
 if y = 0 then (if c = 3 then (0, 1, 1) else (0, 0, 0)) else if c = 0 then (y, 0, 0)
 else if c = 1 then (0, y, if y = b then 1 else 0) else if c = 2 then (0, b, y)
 else if y = b then (0, y, 0) else (0, y - b, b)
private abbrev p16_A r x := (p16_6 r x).1 ^^^ (p16_6 r x).2.1 ^^^ (p16_6 r x).2.2
private def p16_w r x z := z = (p16_6 r x).1 ∨ z = 2 ^ r + (p16_6 r x).2.1 ∨
 z = 2 * 2 ^ r + (p16_6 r x).2.2 ∨ z = 3 * 2 ^ r + p16_A r x
private lemma p16_au {r} (h : 1 ≤ r) x : (p16_6 r x).1 < 2 ^ r ∧ (p16_6 r x).2.1 < 2 ^ r ∧
 (p16_6 r x).2.2 < 2 ^ r ∧ p16_A r x < 2 ^ r := by
 have := p16_C h; have := mod_lt x (p16_9 r); have := p16_9 (log 2 (x % 2 ^ r))
 suffices q : (p16_6 r x).1 < 2 ^ r ∧ (p16_6 r x).2.1 < 2 ^ r ∧ (p16_6 r x).2.2 < 2 ^ r from
  ⟨q.1, q.2.1, q.2.2, p16_r (p16_r q.1 q.2.1) q.2.2⟩
 rw [p16_6]; by_cases z : x % 2 ^ r = 0
 · simp only [z, ↓reduceIte]; split_ifs <;> [simp [show r ≠ 0 by omega]; simp]
 · have := pow_log_le_self 2 z; simp only [z, ↓reduceIte]; split_ifs <;> simp <;> omega
private lemma p16_aA {r x} (R : 1 ≤ r) (X : x < 2 ^ (r + 2)) : p16_1 r x = 0 ↔
 x = 0 ∨ x = 2 ^ r + 1 ∨ x = 2 * 2 ^ r ∨ ∃ t < r, x = 2 * 2 ^ r + 2 ^ t := by
 refine ⟨fun k => ?_, fun h => ?_⟩
 · have y := mod_lt x (p16_9 r); have := p16_ao X
   have e : x = x / 2 ^ r * 2 ^ r + x % 2 ^ r := by rw [mul_comm, div_add_mod]
   rw [p16_1] at k; generalize x / 2 ^ r = c, x % 2 ^ r = u at *
   by_cases z : u = 0
   · simp only [z, ↓reduceIte] at k
     rcases (show c = 0 ∨ c = 2 by split_ifs at k <;> omega) with rfl | rfl <;> omega
   · have c0 : c ≠ 0 := fun h => by simp [z, h] at k
     by_cases b : u = 2 ^ log 2 u
     · rw [if_neg z, if_neg c0, if_pos b] at k
       rcases (show c = 1 ∧ u = 1 ∨ c = 2 by split_ifs at k; all_goals omega) with ⟨rfl, rfl⟩ | rfl
       · omega
       · exact .inr (.inr (.inr ⟨_, p16_e fun _ =>
         y.not_ge ((p16_a8 (a := r) (by omega)).trans b.symm.le), b ▸ e⟩))
     · exfalso; rw [if_neg z, if_neg c0, if_neg b] at k; split_ifs at k; all_goals omega
 · rcases h with rfl | rfl | rfl | ⟨t, l, rfl⟩ <;> [simp [p16_1];
   (have d := p16_x (c := 1) (p16_C R); rw [one_mul] at d; simp [p16_1, d.1, d.2]); simp [p16_1];
   (have d := p16_x (c := 2) (p16_ab l); simp [p16_1, d.1, d.2, log_pow one_lt_two])]
private lemma p16_aS {r a b} (u : a < 2 ^ (r + 2)) (v : b < 2 ^ (r + 2)) (f : 4 ≤ p16_1 r a)
    (e : p16_1 r a = p16_1 r b) : a = b := by
  have g x k (l : x < 2 ^ (r + 2)) (h : 4 ≤ k) (o : p16_1 r x = k) : let q := 2 ^ r
      (x / q, x % q) = if k < 4 * q then (if 1 ≤ k % 4 ∧ k % 4 ≤ 2 then k % 4 else 3, k / 4)
        else if k = 4 * q then (3, 0) else if k = 4 * q + 1 then (1, 0) else (0, k - 4 * q - 1) :=
    by have := mod_lt x (p16_9 r); have := p16_ao l; rw [p16_1] at o; dsimp only at o ⊢
       generalize x / 2 ^ r = c, x % 2 ^ r = y at *
       split_ifs at o <;> subst o <;> first | omega | (split_ifs <;> simp only [Prod.mk.injEq] <;>
         omega)
  have q := Prod.mk.inj ((g a _ u f rfl).trans (g b _ v f e.symm).symm)
  rw [← div_add_mod a (2 ^ r), ← div_add_mod b (2 ^ r), q.1, q.2]
private lemma p16_aF {r x} (R : 1 ≤ r) (X : x < 2 ^ (r + 2)) (P : 0 < p16_1 r x) :
 p16_w r x x ∧ ∀ z, p16_w r x z → z ≠ x → p16_1 r z < p16_1 r x := by
 have := p16_H r; have q := p16_C R; have : p16_1 r (3 * 2 ^ r) = 4 * 2 ^ r := by simp [p16_1]
 have : p16_1 r (2 ^ r) = 4 * 2 ^ r + 1 := by rw [p16_1, mod_self, Nat.div_self (p16_9 r)]; simp
 have U c y (_ : 0 < y := by omega) (l : y < 2 ^ r := by omega) (_ : 1 ≤ c := by omega)
  (_ : c < 4 := by omega) : p16_1 r (c * 2 ^ r + y) ≤ 4 * y + c := by
  rw [p16_1, (p16_x l).1, (p16_x l).2]; split_ifs <;> omega
 have Z {z} h (l : z < 2 ^ (r + 2) := by omega) : p16_1 r z = 0 := (p16_aA R l).mpr h
 have := Z (.inl rfl); have A := Z (.inr (.inl rfl)); have := Z (.inr (.inr (.inl rfl)))
 have F t (l : t < r) := Z (.inr (.inr (.inr ⟨t, l, rfl⟩))) (by have := p16_ab l; omega)
 have : p16_1 r (2 * 2 ^ r + 1) = 0 := F 0 R
 have K : p16_1 r x = p16_1 r x := rfl; have T : p16_6 r x = p16_6 r x := rfl
 conv_rhs at K => dsimp only [p16_1]
 conv_rhs at T => dsimp only [p16_6]
 set c := x / 2 ^ r; set y := x % 2 ^ r; set b := 2 ^ log 2 y
 have Y : y < 2 ^ r := mod_lt x (p16_9 r); have : c < 4 := p16_ao X
 have E : x = c * 2 ^ r + y := by rw [mul_comm, div_add_mod]
 if C : c = 0 then
  have z : y ≠ 0 := fun h => by rw [if_pos h] at K; split_ifs at K <;> omega
  have := U 3 y; rw [if_neg z, if_pos C] at K T; rw [C, zero_mul, zero_add] at E
  exact ⟨.inl (by rw [T, E]), fun _ h _ => by
   simp only [p16_w, p16_A, T, xor_zero, add_zero] at h
   rcases h with rfl | rfl | rfl | rfl <;> omega⟩
 else
 have G u v (e : p16_6 r x = (0, u, v))
  (a : if c = 1 then u = y else p16_1 r (2 ^ r + u) < p16_1 r x)
  (d : if c = 2 then v = y else p16_1 r (2 * 2 ^ r + v) < p16_1 r x)
  (f : if c = 3 then u ^^^ v = y else p16_1 r (3 * 2 ^ r + (u ^^^ v)) < p16_1 r x) :
  p16_w r x x ∧ ∀ z, p16_w r x z → z ≠ x → p16_1 r z < p16_1 r x :=
  ⟨by rcases (show c = 1 ∨ c = 2 ∨ c = 3 by clear_value c; omega) with h | h | h <;>
   (rw [p16_w, p16_A, e, E, h]; simp only [h, ↓reduceIte] at a d f; simp [a, d, f]), fun _ h n => by
    simp only [p16_w, p16_A, e, zero_xor] at h; rcases h with rfl | rfl | rfl | rfl
    · omega
    · split_ifs at a with m <;> [exact (n (by rw [E, m, one_mul, a])).elim; exact a]
    · split_ifs at d with m <;> [exact (n (by rw [E, m, d])).elim; exact d]
    · split_ifs at f with m <;> [exact (n (by rw [E, m, f])).elim; exact f]⟩
 if z : y = 0 then
  rw [if_pos z] at K T; rcases (show c = 1 ∨ c = 3 by split_ifs at K <;> omega) with h | h
  · rw [h, if_neg (by omega), if_pos rfl] at K; rw [h, if_neg (by omega)] at T
    exact G 0 0 T (by simp [h, z]) (by simp [h]; omega) (by simp [h]; omega)
  · rw [if_pos h] at K T; exact G 1 1 T (by simp [h]; omega) (by simp [h]; omega) (by simp [h, z])
 else
 simp only [z, C, ↓reduceIte] at K T; have B : b ≤ y := pow_log_le_self 2 z
 have H := lt_pow_succ_log_self one_lt_two y; rw [pow_succ] at H
 have Q {s} (l : s < b) : b ^^^ s = b + s := by simpa using p16_at (c := 1) (d := 0) (p16_9 _) l
 if M : y = b then
  rw [if_pos M] at K T; if h : c = 1 then
   have : 1 < y := by split_ifs at K <;> omega
   have w : y ^^^ 1 = y + 1 := M ▸ Q (by omega); have l : y + 1 < 2 ^ r := w ▸ p16_r Y q
   rw [if_pos ⟨h, ‹_›⟩] at K; rw [if_pos h] at T
   have L : log 2 (y + 1) = log 2 y := (log_eq_iff (by simp)).mpr
    ⟨by omega, by dsimp [b] at M; rw [pow_succ, ← M]; omega⟩
   exact G y 1 T (by simp [h]) (by simp [h]; omega) (by
    rw [if_neg (by omega)]
    rw [w, p16_1, (p16_x l).1, (p16_x l).2]; dsimp [b] at M; simp [L, ← M]; omega)
  else
   have f : c = 3 := by split_ifs at K <;> clear_value c <;> omega
   have := one_mul (2 ^ r) ▸ U 1 y; rw [if_neg (by omega), if_pos f] at K
   simp only [f, M, ↓reduceIte, show (3 ≠ 1) by omega, show (3 ≠ 2) by omega] at T
   exact G y 0 (M.symm ▸ T) (by simp [f]; omega) (by simp [f]; omega) (by simp [f])
 else
  rw [if_neg M] at K; set u := y - b; have w : b ^^^ u = y := (Q (by omega)).trans (by omega)
  have := one_mul (2 ^ r) ▸ U 1 b; have := one_mul (2 ^ r) ▸ U 1 u; have := U 3 u
  rcases (show c = 1 ∨ c = 2 ∨ c = 3 by clear_value c; omega) with h | h | h
  · rw [h, if_neg (by omega)] at K; rw [if_pos h, if_neg M] at T
    exact G y 0 T (by simp [h]) (by simp [h]; omega) (by
     rw [if_neg (by omega)]
     rw [xor_zero, K, p16_1, (p16_x Y).1, (p16_x Y).2, if_neg z, if_neg (by omega), if_neg M]
     split_ifs <;> omega)
  · rw [h, if_neg (by omega)] at K; rw [h, if_neg (by omega), if_pos rfl] at T
    exact G b y T (by simp [h]; omega) (by simp [h]) (by
     rw [if_neg (by omega)]; rw [← w, ← Nat.xor_assoc, Nat.xor_self, zero_xor]; omega)
  · rw [if_pos h] at K; rw [h, if_neg (by omega), if_neg (by omega), if_neg M] at T
    have : p16_1 r (2 * 2 ^ r + b) = 0 := F _ (p16_e fun _ =>
     not_le_of_gt Y ((p16_a8 (a := r) (by omega)).trans B))
    exact G u b T (by rw [if_neg (by omega)]; split_ifs at K <;>
     [(rw [show u = 1 by omega, A]; omega); omega])
     (by simp [h]; omega) (by simp [h, Nat.xor_comm, w])
private def p16_3 r := ((List.range (2 ^ (r + 2))).filter fun x =>
 ble 1 (p16_1 r x)).mergeSort fun a b => ble (p16_1 r b) (p16_1 r a)
private lemma p16_E {r x} : x ∈ p16_3 r ↔ x < 2 ^ (r + 2) ∧ 0 < p16_1 r x := by
 simp only [p16_3, mem_mergeSort, List.mem_filter, List.mem_range, ble_eq]; omega
private lemma p16_az r : (p16_3 r).Nodup :=
 (List.Perm.nodup_iff (mergeSort_perm ..)).mpr (nodup_range.filter _)
private lemma p16_a0 r {i j} (l : i < j) (h : j < (p16_3 r).length) :
 p16_1 r (p16_3 r)[j] ≤ p16_1 r (p16_3 r)[i] :=
 ble_eq.mp (pairwise_iff_getElem.mp (pairwise_mergeSort
  (le := fun a b => ble (p16_1 r b) (p16_1 r a)) (fun _ _ _ => by simp only [ble_eq]; omega)
  (fun _ _ => by simp only [Bool.or_eq_true, ble_eq]; omega) _) i j (l.trans h) h l)
private lemma p16_a9 {r i j} (R : 1 ≤ r) (l : i < j) (h : j < (p16_3 r).length) :
 ¬ p16_w r (p16_3 r)[j] (p16_3 r)[i] := fun m => have ⟨u, p⟩ := p16_E.mp (getElem_mem h)
 not_lt_of_ge (p16_a0 r l h)
  ((p16_aF R u p).2 _ m fun e => l.ne ((p16_az r).getElem_inj_iff.mp e))
private lemma p16_T {r} (R : 1 ≤ r) :
 (p16_3 r).length = 2 ^ (r + 2) - r - 3 ∧ 2 ^ r + 1 < (p16_3 r).length := by
 have := p16_C R; have := p16_H r; have : r < 2 ^ r := Nat.lt_two_pow_self
 let P := (Finset.range r).image (2 * 2 ^ r + 2 ^ ·)
 let N := insert 0 (insert (2 ^ r + 1) (insert (2 * 2 ^ r) P))
 have f x (_ : x ≤ 2 * 2 ^ r := by omega) : x ∉ P := fun m => by
  obtain ⟨t, _, _⟩ := mem_image.mp m; have := p16_9 t; omega
 have s := card_sdiff_add_card_eq_card (s := N) (t := Finset.range (2 ^ (r + 2))) fun _ h => by
  simp only [N, P, Finset.mem_insert, mem_image, Finset.mem_range] at h ⊢
  rcases h with rfl | rfl | rfl | ⟨_, l, rfl⟩ <;> [omega; omega; omega; (have := p16_ab l; omega)]
 rw [show _ \ N = (p16_3 r).toFinset by
  ext x; simp only [mem_sdiff, Finset.mem_range, mem_toFinset, p16_E, and_congr_right_iff]
  exact fun l => by simp [N, P, ← p16_aA R l, eq_comm (b := x)], toFinset_card_of_nodup
  (p16_az r), card_insert_of_notMem (by simp [f 0]), card_insert_of_notMem
  (by simp [show 2 ^ r + 1 ≠ 2 * 2 ^ r by omega, f (2 ^ r + 1)]), card_insert_of_notMem (f _),
  p16_aD _ fun _ _ h => Nat.pow_right_injective (by omega) (add_left_cancel h), card_range,
  card_range] at s; omega
private lemma p16_b6 {r i y} (I : i < (p16_3 r).length) (Y : y < 2 ^ (r + 2))
 (F : 4 ≤ p16_1 r y) (K : p16_1 r y + 1 = p16_1 r (p16_3 r)[i]) :
 ∃ _ : i + 1 < (p16_3 r).length, (p16_3 r)[i + 1] = y := by
 obtain ⟨j, J, rfl⟩ := p16_R (p16_E.mpr ⟨Y, by omega⟩)
 have o : i + 1 ≤ j := p16_e fun _ => (lt_or_eq_of_le (by omega : j ≤ i)).elim
  (fun l => by have := p16_a0 r l I; omega) fun q => by subst q; omega
 have u : i + 1 < (p16_3 r).length := (by omega); have v := (p16_E.mp (getElem_mem u)).1
 have := lt_of_le_of_ne (p16_a0 r (lt_add_one i) u) fun q => (lt_add_one i).ne
  ((p16_az r).getElem_inj_iff.mp (p16_aS (p16_E.mp (getElem_mem I)).1 v (by omega) q.symm))
 exact ⟨u, (p16_aS Y v F (by rcases lt_or_eq_of_le o with l | rfl <;>
  [(have := p16_a0 r l J; omega); rfl])).symm⟩
private lemma p16_av {r i} (R : 1 ≤ r) (I : i ≤ 2 ^ r) :
 let z := (p16_3 r)[i]'(by have := (p16_T R).2; omega)
 z = (if i < 2 ^ r - 1 then 2 ^ r - 1 - i else if i = 2 ^ r - 1 then 2 ^ r else 3 * 2 ^ r) ∧
  p16_1 r z = 5 * 2 ^ r - i := by
 have := p16_H r; have := p16_C R; have := (p16_T R).2
 let f j := if j < 2 ^ r - 1 then 2 ^ r - 1 - j else if j = 2 ^ r - 1 then 2 ^ r else 3 * 2 ^ r
 have K j (_ : j ≤ 2 ^ r) : f j < 2 ^ (r + 2) ∧ p16_1 r (f j) = 5 * 2 ^ r - j :=
  have l : 2 ^ r - 1 - j < 2 ^ r := (by omega); ⟨by dsimp [f]; split_ifs <;> omega, by
   dsimp [f]; split_ifs <;> [simp [p16_1, div_eq_of_lt l, p16_7 l,
    show 2 ^ r - 1 - j ≠ 0 by omega]; (rw [p16_1, mod_self, Nat.div_self (p16_9 r)]; simp);
    simp [p16_1]] <;> omega⟩
 induction i with
 | zero =>
  obtain ⟨u, k⟩ := K 0 I; obtain ⟨j, J, e⟩ := p16_R (p16_E.mpr ⟨u, by omega⟩)
  have v := (p16_E.mp (getElem_mem (by omega : 0 < (p16_3 r).length))).1
  have : p16_1 r (p16_3 r)[0] ≤ 5 * 2 ^ r := by
   have := mod_lt (p16_3 r)[0] (p16_9 r); have := p16_ao v; rw [p16_1]
   generalize (p16_3 r)[0] / 2 ^ r = c, (p16_3 r)[0] % 2 ^ r = y at *; split_ifs <;> omega
  have m : p16_1 r (p16_3 r)[0] = 5 * 2 ^ r := by
   have : p16_1 r (p16_3 r)[j] = 5 * 2 ^ r := by rw [e, k]; omega
   by_cases o : 0 < j <;> [have := p16_a0 r o J; cases (by omega : j = 0)] <;> omega
  exact ⟨(p16_aS u v (by omega) (k.trans m.symm)).symm, m⟩
 | succ i h =>
  obtain ⟨u, k⟩ := K (i + 1) I
  have e := (p16_b6 (i := i) (by omega) u (by omega) (by rw [k, (h (by omega)).2]; omega)).2
  exact ⟨e, e ▸ k⟩
private lemma p16_M {r i} (R : 1 ≤ r) (I : i < 2 ^ r - 1) :
 (p16_3 r)[i]'(by have := (p16_T R).2; omega) = 2 ^ r - 1 - i ∧
  p16_6 r (2 ^ r - 1 - i) = (2 ^ r - 1 - i, 0, 0) :=
 have l : 2 ^ r - 1 - i < 2 ^ r := (by omega); ⟨by rw [(p16_av R (by omega)).1, if_pos I],
  by simp [p16_6, div_eq_of_lt l, p16_7 l, show 2 ^ r - 1 - i ≠ 0 by omega]⟩
private lemma p16_ad {r i} (R : 1 ≤ r) (o : 2 ^ r - 1 ≤ i) (I : i < (p16_3 r).length) :
 (p16_6 r (p16_3 r)[i]).1 = 0 := by
 have := p16_C R; have := (p16_av R (i := 2 ^ r - 1) (by omega)).2
 have l : p16_1 r (p16_3 r)[i] ≤ 4 * 2 ^ r + 1 := if q : 2 ^ r - 1 < i then
  (p16_a0 r q I).trans (by omega) else by cases (by omega : i = 2 ^ r - 1); omega
 rw [p16_6]; split_ifs with z _ c <;> first | rfl | (rw [p16_1, if_neg z, if_pos c] at l; omega)
private def p16_8 t := t ^^^ (t / 2)
private lemma p16_ai t i : (p16_8 t).testBit i = (t.testBit i ^^ t.testBit (i + 1)) := by
 rw [p16_8, p16_D, p16_u]
private lemma p16_ak t : p16_8 t / 2 = p16_8 (t / 2) := p16_V 1 t _
private lemma p16_a1 {k t} (h : t < 2 ^ k) : p16_8 t < 2 ^ k :=
 p16_r h (Nat.div_lt_of_lt_mul (by omega))
private lemma p16_aM : Function.Injective p16_8 := fun a b h => by
 suffices ∀ d i, a + b ≤ i + d → a.testBit i = b.testBit i from p16_X (this (a + b) · (by omega))
 intro d; induction d with
 | zero => intro i _; rw [testBit_lt_two_pow (Nat.lt_two_pow_self.trans_le' (by omega)),
  testBit_lt_two_pow (Nat.lt_two_pow_self.trans_le' (by omega))]
 | succ _ g =>
  intro i _; have q := congrArg (·.testBit i) h
  rw [p16_ai, p16_ai, g (i + 1) (by omega)] at q; exact Bool.xor_left_inj.mp q
private def p16_j x := if 0 < x ∧ x % 2 = 0 then p16_j (x / 2) + 1 else 0
private lemma p16_be {k x} (p : 0 < x) (h : x < 2 ^ k) : p16_j x < k := by
 induction k generalizing x with | zero => omega | succ _ g => rw [p16_j]; split_ifs <;>
  [(have := g (x := x / 2) (by omega) (by rw [pow_succ] at h; omega); omega); omega]
private lemma p16_aC k : p16_j (2 ^ k) = k := by
 induction k with | zero => simp [p16_j] | succ _ h =>
  rw [p16_j, if_pos ⟨p16_9 _, by rw [pow_succ]; omega⟩, pow_succ]; simp [h]
private lemma p16_b3 t : p16_8 (t + 1) = p16_8 t ^^^ 2 ^ p16_j (t + 1) := by
 induction t using Nat.strong_induction_on with | h t I => ?_
 rw [p16_j]; refine p16_X fun i => ?_; cases e : t.testBit 0
 · have d : (t + 1) / 2 = t / 2 := by simp at e; omega
   rw [if_neg (by simp at e; omega)]; cases i <;>
    [simp only [p16_D, p16_ai, p16_aP, e, p16_u, d];
     rw [p16_D, p16_u, p16_u, p16_u, p16_ak, p16_ak, d]] <;> simp
 · have : t % 2 = 1 := by simpa [testBit_zero] using e
   have d : (t + 1) / 2 = t / 2 + 1 := by omega
   rw [if_pos ⟨by omega, by omega⟩]; cases i with
   | zero =>
    simp only [p16_D, p16_ai, Nat.zero_add, p16_aP, e, p16_u, d, pow_succ]; simp
   | succ i =>
    rw [p16_D, p16_u, p16_u, p16_u, p16_ak, p16_ak, d, pow_succ, Nat.mul_div_cancel _ two_pos,
     ← p16_D]
    exact congrArg (·.testBit i) (I (t / 2) (by omega))
private def p16_a k t := min (p16_j (t + 1)) (k - 1)
private lemma p16_B {k t} (h : 1 ≤ k) : p16_a k t < k := by rw [p16_a]; omega
private lemma p16_b1 {k t} (K : 1 ≤ k) (T : t < 2 ^ k) :
 p16_8 ((t + 1) % 2 ^ k) = p16_8 t ^^^ 2 ^ p16_a k t := if h : t + 1 < 2 ^ k then by
  rw [p16_7 h, p16_a, min_eq_left (by have := p16_be (by omega) h; omega)]; exact p16_b3 t
 else by
  have e : t + 1 = 2 ^ k := (by omega); have g := e ▸ p16_b3 t
  rw [p16_aC, p16_8, show 2 ^ k / 2 = 2 ^ (k - 1) by rw [← Nat.sub_add_cancel K, pow_succ]; simp,
   Nat.xor_comm] at g
  rw [p16_a, e, mod_self, p16_aC, min_eq_right (by omega),
   ← show 2 ^ (k - 1) = p16_8 t by rw [← p16_al (2 ^ (k - 1)) (2 ^ k), g, p16_al]]; simp [p16_8]
private lemma p16_b2 {t i} (I : i < p16_j (t + 1)) :
 (p16_8 t).testBit i = (i + 1 == p16_j (t + 1)) := by
 induction i generalizing t with
 | zero =>
  rw [p16_j] at I ⊢; split_ifs at I with e; swap; · cases I
  rw [if_pos e,
   show (t + 1) / 2 = t / 2 + 1 by omega, p16_ai, testBit_zero, p16_u, p16_j]
  split_ifs <;> [simp [show t % 2 = 1 by omega, show t / 2 % 2 = 1 by omega];
   simp [show t % 2 = 1 by omega, show t / 2 % 2 = 0 by omega]]
 | succ _ h =>
  rw [p16_j] at I; split_ifs at I with e; swap; · cases I
  rw [p16_j, if_pos e]
  rw [show (t + 1) / 2 = t / 2 + 1 by omega] at I ⊢
  simpa [p16_u, p16_ak] using h (by omega)
private lemma p16_aQ {k t} (h : t.testBit 0 = false) : p16_a k t = 0 := by
 rw [p16_a, p16_j, if_neg (by simp at h; omega)]; simp
private lemma p16_bb {k t} (h : t + 1 < 2 ^ k) (o : t.testBit 0 = true) :
 0 < p16_a k t ∧ (p16_8 t).testBit (p16_a k t - 1) = true := by
 have : t % 2 = 1 := (by simpa [testBit_zero] using o); have := p16_be (by omega) h
 have p : 0 < p16_j (t + 1) := by rw [p16_j, if_pos ⟨by omega, by omega⟩]; omega
 rw [p16_a, min_eq_left (by omega)]; exact ⟨p, by rw [p16_b2 (by omega)]; simp; omega⟩
private lemma p16_ay {k t i} (h : i + 1 < p16_a k t) : (p16_8 t).testBit i = false := by
 rw [p16_a] at h; rw [p16_b2 (by omega)]; exact beq_false_of_ne (by omega)
private lemma p16_b7 {k a b} (K : 1 ≤ k) (A : a < 2 ^ k) (B : b < 2 ^ k) (n : p16_a k a ≠ p16_a k b)
 (L : ∀ i < min (p16_a k a) (p16_a k b), (p16_8 a).testBit i = (p16_8 b).testBit i) :
 a.testBit 0 ≠ b.testBit 0 := by
 wlog h : p16_a k a < p16_a k b
 · exact (this K B A n.symm (fun i l => (L i (by omega)).symm) (by omega)).symm
 have := p16_B K (t := b); cases z : a.testBit 0
 · exact fun q => by rw [p16_aQ q.symm] at h; omega
 · obtain ⟨_, g⟩ := p16_bb (k := k) (p16_e fun _ => by
   rw [p16_a, show a + 1 = 2 ^ k by omega, p16_aC] at h; omega) z
   rw [L _ (lt_min (by omega) (by omega)), p16_ay (k := k) (by omega)] at g; cases g
private lemma p16_bf {M a b} (u : a < M) (v : b < M) (h : (a + 1) % M = (b + 1) % M) : a = b := by
 have f x (_ : x < M) : (x + 1) % M = if x + 1 = M then 0 else x + 1 := by
  split_ifs with e <;> [simp [e]; exact p16_7 (by omega)]
 rw [f a u, f b v] at h; split_ifs at h <;> omega
private def p16_ac r (c x : ℕ) : p16_h r := ⟨c % 4 * 2 ^ r + x % 2 ^ r, by
 have := mod_lt x (p16_9 r); have := Nat.mul_le_mul_right (2 ^ r) (by omega : c % 4 ≤ 3)
 rw [p16_H]; omega⟩
private abbrev p16_n r p := p16_ac r 0 (p16_6 r p).1
private abbrev p16_I r p := p16_ac r 1 (p16_6 r p).2.1
private abbrev p16_Z r p := p16_ac r 2 (p16_6 r p).2.2
private abbrev p16_F r p := p16_ac r 3 (p16_A r p)
private lemma p16_z {r} (h : 1 ≤ r) p : (p16_n r p).1 = (p16_6 r p).1 ∧
 (p16_I r p).1 = 2 ^ r + (p16_6 r p).2.1 ∧ (p16_Z r p).1 = 2 * 2 ^ r + (p16_6 r p).2.2 ∧
 (p16_F r p).1 = 3 * 2 ^ r + p16_A r p := by
 obtain ⟨a, b, c, d⟩ := p16_au h p; simp [p16_ac, p16_7 a, p16_7 b, p16_7 c, p16_7 d]
private lemma p16_q r c x : (p16_ac r c x).1 / 2 ^ r = c % 4 := (p16_x (mod_lt x (p16_9 r))).1
private lemma p16_aZ {r} (R : 1 ≤ r) p :
 (p16_n r p).1 ^^^ (p16_I r p).1 ^^^ (p16_Z r p).1 ^^^ (p16_F r p).1 = 0 := by
 obtain ⟨a, b, c, d⟩ := p16_au R p; obtain ⟨u, v, w, z⟩ := p16_z R p
 have h := p16_at (c := 0) (d := 1) a b; simp only [zero_mul, zero_add, one_mul] at h
 rw [u, v, w, z, h, p16_at (p16_r a b) c, p16_at (p16_r (p16_r a b) c) d]; simp [p16_A]
private def p16_l r (p : ℕ) : p16_a3 r := p16_0 (p16_2 (p16_n r p))
 (p16_0 (p16_2 (p16_I r p)) (p16_0 (p16_2 (p16_Z r p)) (p16_2 (p16_F r p))))
private lemma p16_W {r p} (R : 1 ≤ r) x : p16_l r p x = true ↔ p16_w r p x.1 := by
 obtain ⟨_, _, _, _⟩ := p16_au R p; obtain ⟨u, v, w, z⟩ := p16_z R p
 have e (y : p16_h r) : p16_2 y x = if x.1 = y.1 then true else false := by
  by_cases h : x.1 = y.1 <;> simp [p16_2, Fin.ext_iff, h]
 simp only [p16_l, p16_0, e, p16_w, u, v, w, z]; split_ifs <;> simp_all <;> omega
private abbrev p16_f r c := (p16_3 r).drop c
private abbrev p16_4 r c := (p16_f r c).length
private lemma p16_y {r c j} (h : j < p16_4 r c) : c + j < (p16_3 r).length := by
 rw [p16_4, length_drop] at h; omega
private lemma p16_P {r c j} (h : j < p16_4 r c) :
 (p16_f r c)[j] < 2 ^ (r + 2) ∧ 0 < p16_1 r (p16_f r c)[j] :=
 p16_E.mp (mem_of_mem_drop (getElem_mem h))
private lemma p16_ae {r c} (R : 1 ≤ r) (C : c < 2 * 2 ^ r) :
 1 ≤ p16_4 r c ∧ c ≤ (p16_3 r).length := by
 have := p16_H r; have := p16_C R; have := (p16_T R).1; have : r < 2 ^ r := Nat.lt_two_pow_self
 rw [p16_4, length_drop]; omega
private def p16_J r (c : ℕ) : Finset (p16_h r) := univ.filter (·.1 ∉ (p16_3 r).take c)
private def p16_aj r c u := (∀ x ∉ p16_J r c, u x = false) ∧ p16_O u = false ∧ p16_o u = 0
private lemma p16_b4 {r c} (C : c ≤ (p16_3 r).length) : (p16_J r c).card = 2 ^ (r + 2) - c := by
 have s := card_sdiff_add_card_eq_card (s := ((p16_3 r).take c).toFinset)
  (t := Finset.range (2 ^ (r + 2))) fun _ m =>
   Finset.mem_range.mpr (p16_E.mp (mem_of_mem_take (mem_toFinset.mp m))).1
 rw [show _ \ _ = (p16_J r c).image Fin.val by ext; simp [p16_J, Fin.exists_iff, and_comm],
  p16_aD _ Fin.val_injective, toFinset_card_of_nodup (p16_az r).take, length_take_of_le C,
  card_range] at s; omega
private lemma p16_aG {r c j x} (R : 1 ≤ r) (J : j < p16_4 r c) (X : x ∉ p16_J r c) :
 p16_l r (p16_f r c)[j] x = false := by
 obtain ⟨i, l, e⟩ := p16_R (by simpa [p16_J] using X); simp only [length_take, getElem_take] at l e
 rw [Bool.eq_false_iff, ne_eq, p16_W R, ← e, getElem_drop]; exact p16_a9 R (by omega) (p16_y J)
private def p16_k r (l : List ℕ) (g : ℕ) : p16_a3 r :=
 fun x => p16_d (fun j : Fin l.length => p16_l r l[j.1] x) (g.testBit ·.1)
private lemma p16_aW {r} P (l : List ℕ) g : p16_d P (p16_k r l g) =
 p16_d (fun j : Fin l.length => g.testBit j.1) fun j => p16_d P (p16_l r l[j.1]) := by
 let B : p16_b l.length := (g.testBit ·.1)
 have c x : p16_k r l g x = p16_d B (p16_l r l[·.1] x) := by
  simp only [p16_k, p16_d, B, Bool.and_comm]
 unfold p16_d; simp only [c]
 induction (finRange (2 ^ (r + 2))) with
 | nil => exact (p16_as (P := B) (u := p16_Q _) fun _ => Bool.and_false _).symm
 | cons a _ h => simp only [foldr_cons]; rw [h]; cases P a <;>
  [simp; simpa only [p16_d, p16_0, Bool.true_and] using (p16_i B (p16_l r l[·.1] a) _).symm]
private lemma p16_aq r l a b : p16_k r l (a ^^^ b) = p16_0 (p16_k r l a) (p16_k r l b) :=
 funext fun _ => by simp only [p16_k, p16_D]; exact p16_i ..
private lemma p16_b8 r (l : List ℕ) {j} (h : j < l.length) : p16_k r l (2 ^ j) = p16_l r l[j] :=
 funext fun x => (p16_ag _ _ ⟨j, h⟩ fun i n => by simp [p16_a6 n.symm]).trans (by simp)
private lemma p16_ap {r} (R : 1 ≤ r) l g : p16_O (p16_k r l g) = false ∧ p16_o (p16_k r l g) = 0 :=
 ⟨(p16_aW _ l g).trans (p16_as fun _ => by simp [p16_l, p16_i, p16_p]), p16_X fun _ =>
  by rw [p16_ar, p16_aW, zero_testBit]; exact p16_as fun j => by rw [← p16_ar, show p16_o
   (p16_l r l[j.1]) = 0 by simpa [p16_l, p16_G, p16_K, ← Nat.xor_assoc] using p16_aZ R l[j.1],
   zero_testBit, Bool.and_false]⟩
private lemma p16_aE {r c g p} (R : 1 ≤ r) (P : p < p16_4 r c) (G : g.testBit p = true)
 (L : ∀ i < p, g.testBit i = false) :
 p16_k r (p16_f r c) g ⟨(p16_f r c)[p], (p16_P P).1⟩ = true :=
 let x : p16_h r := ⟨(p16_f r c)[p], (p16_P P).1⟩
 (p16_ag _ _ ⟨p, P⟩ fun ⟨j, J⟩ n => (lt_or_gt_of_ne (p16_a6 n)).elim
  (fun l => by simp [L j l]) fun _ : p < j => p16_a5 fun v => p16_a9 R (i := c + p)
   (by omega) (p16_y J) (by simpa [x] using (p16_W R x).mp (Bool.and_eq_true_iff.mp v).1)).trans
 (by dsimp; rw [G, Bool.and_true, p16_W R]; exact (p16_aF R (p16_P P).1 (p16_P P).2).1)
private def p16_5 r c t := p16_k r (p16_f r c) (p16_8 t)
private lemma p16_aH {r c a b} (R : 1 ≤ r) (A : a < 2 ^ p16_4 r c) (B : b < 2 ^ p16_4 r c)
 (h : p16_5 r c a = p16_5 r c b) : a = b := p16_e fun n => by
 obtain ⟨l, t, o⟩ := p16_aR (p16_a1 A) (p16_a1 B) (mt (@p16_aM a b) n)
 have q := p16_aE R l t o; rw [p16_aq, ← p16_5, ← p16_5, h] at q; simp [p16_0] at q
private lemma p16_a4 {r c t} (T : t < 2 ^ p16_4 r c) : p16_t r (p16_5 r c t) = t.testBit 0 := by
 have v p : p16_t r (p16_l r p) = true := by simp [p16_l, p16_i, p16_p, p16_q]
 suffices ∀ k t, t < 2 ^ k → (finRange k).foldr (fun j : Fin k =>
  ((p16_8 t).testBit j.1 ^^ ·)) false = t.testBit 0 by
  dsimp [p16_t] at v ⊢; rw [p16_5, p16_aW]; simp only [v]; simpa [p16_d] using this _ t T
 intro k; induction k with
 | zero => intro t h; simp [show t = 0 by simp at h; omega]
 | succ _ h =>
  intro t l; simp only [finRange_succ, foldr_cons, foldr_map, Fin.val_zero, Fin.val_succ, p16_u,
  p16_ak]; rw [h _ (by rw [pow_succ] at l; omega), p16_ai,
   ← p16_u]; cases t.testBit 0 <;> cases t.testBit 1 <;> rfl
private lemma p16_aI {r c v} (R : 1 ≤ r) (H : p16_aj r c v) :
 ∃ t < 2 ^ p16_4 r c, p16_5 r c t = v := by
 let L := p16_f r c; let K := p16_4 r c; have E s : ∀ S : s ≤ K, ∃ g < 2 ^ s, ∀ i (l : i < s),
  p16_0 v (p16_k r L g) ⟨L[i]'(l.trans_le S), (p16_P (l.trans_le S)).1⟩ = false := by
  induction s with | zero => exact fun _ => ⟨0, by simp, by omega⟩ | succ s I =>
   intro h; obtain ⟨g, G, k⟩ := I (by omega); have l : s < K := by omega
   have z := p16_ab (lt_add_one s); have m := p16_P l; cases b : p16_0 v (p16_k r L g) ⟨L[s], m.1⟩
   · exact ⟨g, G.trans z, fun i _ =>
     if q : i < s then k i q else by cases (by omega : i = s); exact b⟩
   · refine ⟨g ^^^ 2 ^ s, p16_r (G.trans z) z, fun i _ => ?_⟩
     rw [p16_aq, p16_b8 r L l, ← p16_S]; change (p16_0 v _ _ ^^ p16_l r _ _) = false
     if q : i < s then rw [k i q, show p16_l r L[s] _ = false from p16_a5 fun a =>
      p16_a9 R (i := c + i) (by omega) (p16_y l) (by simpa [L] using (p16_W R _).mp a)]; rfl
     else cases (by omega : i = s); rw [b, (p16_W R _).mpr (p16_aF R m.1 m.2).1]; rfl
 obtain ⟨g, G, k⟩ := E K le_rfl; obtain ⟨t, T⟩ := Finite.injective_iff_surjective.mp
  (show Function.Injective fun x : Fin (2 ^ K) => (⟨p16_8 x.1, p16_a1 x.2⟩ : Fin (2 ^ K)) from
   fun _ _ h => Fin.ext (p16_aM (congrArg Fin.val h))) ⟨g, G⟩
 refine ⟨t.1, t.2, (congrArg (p16_k r L ∘ Fin.val) T).trans (funext ?_)⟩
 set u := p16_0 v (p16_k r L g); obtain ⟨A, B⟩ := p16_ap R L g
 have := p16_H r; have V := p16_C R; have q := p16_9 r
 have P (x : p16_h r) (o : u x = true) := (p16_aA R x.2).mp (p16_e fun h => by
  obtain ⟨j, J, e⟩ := p16_R (p16_E.mpr ⟨x.2, by omega⟩)
  if l : j < c then
   have m : x ∉ p16_J r c := fun s =>
    (Finset.mem_filter.mp s).2 (e ▸ getElem_take ▸ getElem_mem (length_take .. ▸ lt_min l J))
   simp [u, p16_0, H.1 x m,
    show p16_k r L g x = false from p16_as fun i => by rw [p16_aG R i.2 m]; rfl] at o
  else
   simpa [show (⟨L[j - c]'(by simp [L]; omega), _⟩ : p16_h r) = x from
    Fin.ext (by simp [L, e, add_sub_of_le (by omega : c ≤ j)]), o] using
    k (j - c) (by simp [K]; omega))
 have D i (x : p16_h r) (o : ∀ y, u y = true → y.1.testBit i = (y.1 == x.1)) : u x = false := by
  have h := (p16_ar u i).trans (p16_ag _ u x fun y n => p16_a5 fun d => by
   obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp d; simp [o y b, p16_a6 n] at a)
  rw [show p16_o u = 0 by simp [u, p16_G, H.2.2, B], zero_testBit] at h
  cases m : u x <;> [rfl; simp [m, o x m] at h]
 have E {α : Prop} {w a} (m : u w = true) (f : w.1 = a) (h : ∀ o, u ⟨a, o⟩ = false) : α := by
  cases w; subst f; cases (h ‹_›).symm.trans m
 have N i : (2 * 2 ^ r).testBit i = if i < r then false else (2).testBit (i - r) := by
  simpa using p16_a2 2 0 i q
 have F o : u ⟨2 ^ r + 1, o⟩ = false := D r _ fun w m => by
  rcases P w m with f | f | f | ⟨s, l, f⟩ <;> [simp [f]; simpa [f] using p16_a2 1 1 r V;
   (rw [f, N]; simp; omega); (have := p16_9 s; rw [f, p16_a2 2 _ r (p16_ab l)]; simp; omega)]
 have Z s (l : s < r) o : u ⟨2 * 2 ^ r + 2 ^ s, o⟩ = false := D s _ fun w m => by
  have := p16_9 s; rcases P w m with f | f | f | ⟨i, d, f⟩
  exacts [by simp [f]; omega, E m f F, by rw [f, N, if_pos l]; simp, by
   rw [f, p16_a2 2 _ s (p16_ab d), if_pos l, testBit_two_pow]; by_cases e : s = i <;> [simp [e];
    simp [Ne.symm e, (Nat.pow_right_injective le_rfl).ne (Ne.symm e)]]]
 have M o : u ⟨2 * 2 ^ r, o⟩ = false := D (r + 1) _ fun w m => by
  rcases P w m with f | f | f | ⟨s, l, f⟩; exacts [by simp [f], E m f F,
   by rw [f, N, if_neg (by omega), show r + 1 - r = 1 by omega]; simp; rfl, E m f (Z s l)]
 have O (y : p16_h r) (n : y.1 ≠ 0) : u y = false := p16_a5 fun m => by
  rcases P y m with f | f | f | ⟨s, l, f⟩; exacts [n f, E m f F, E m f M, E m f (Z s l)]
 exact fun y => (p16_aw (show u y = false from if e : y = ⟨0, p16_9 _⟩ then by
  rw [e]; simpa [p16_O, u, p16_i, H.2.1, A, p16_Q] using (p16_ag (fun _ => true) u ⟨0, p16_9 _⟩
   fun z n => by simp [O z (p16_a6 n)]).symm else O y (p16_a6 e))).symm
private lemma p16_ah {r c a b x y} (R : 1 ≤ r) (A : a < 2 ^ p16_4 r c) (B : b < 2 ^ p16_4 r c)
 (h : p16_0 (p16_5 r c a) (p16_5 r c b) = p16_0 (p16_2 x) (p16_2 y)) : x = y ∧ a = b :=
 have e : x = y := Fin.ext (p16_aJ (by simpa [p16_G, p16_5, (p16_ap R _ _).2, p16_K] using
  (congrArg p16_o h).symm)); ⟨e, p16_aH R A B (funext fun i =>
  p16_aw (by simpa [e, p16_0] using congrFun h i))⟩
private def p16_v r c t :=
 if h : 1 ≤ p16_4 r c then (p16_f r c)[p16_a (p16_4 r c) t]'(p16_B h) else 0
private lemma p16_N {r c t} (h : 1 ≤ p16_4 r c) :
 p16_v r c t = (p16_f r c)[p16_a (p16_4 r c) t]'(p16_B h) := dif_pos h
private lemma p16_bg {r c t} (h : 1 ≤ p16_4 r c) (l : t < 2 ^ p16_4 r c) :
 p16_5 r c ((t + 1) % 2 ^ p16_4 r c) = p16_0 (p16_5 r c t) (p16_l r (p16_v r c t)) := by
 rw [p16_5, p16_b1 h l, p16_aq, p16_b8 _ _ (p16_B h), ← p16_N h, ← p16_5]
private def p16_c r c i := let t := i / 4; let e := p16_v r c t; match i % 4 with
 | 0 => p16_5 r c t | 1 => p16_0 (p16_5 r c t) (p16_2 (p16_n r e))
 | 2 => p16_0 (p16_5 r c t) (p16_0 (p16_2 (p16_n r e)) (p16_2 (p16_I r e)))
 | _ => p16_0 (p16_5 r c ((t + 1) % 2 ^ p16_4 r c)) (p16_2 (p16_F r e))
private def p16_m r c := (List.range (4 * 2 ^ p16_4 r c)).map (p16_c r c)
private lemma p16_aY {r c a b w} (R : 1 ≤ r) (C : c < 2 * 2 ^ r) (A : a < 2 ^ p16_4 r c)
 (B : b < 2 ^ p16_4 r c) (D : p16_0 (p16_5 r c a) (p16_5 r c b) =
  p16_0 (p16_0 (p16_2 (p16_n r (p16_v r c a))) (p16_2 (p16_n r (p16_v r c b))))
   (p16_0 (p16_2 (p16_I r (p16_v r c b))) (p16_2 w))) : a = b := by
 if e : p16_n r (p16_v r c a) = p16_n r (p16_v r c b) then
  exact (p16_ah (x := p16_I r (p16_v r c b)) (y := w) R A B (D.trans (by ext; simp [e, p16_0]))).2
 else
 exfalso; let L := p16_f r c; have K := (p16_ae R C).1; have d : w.1 / 2 ^ r ≠ 0 := fun h => by
  simpa [p16_G, p16_5, (p16_ap R _ _).2, p16_K, p16_V, p16_q, h] using congrArg (p16_o · / 2 ^ r) D
 have Q : a.testBit 0 = b.testBit 0 := p16_aw (by
  simpa [p16_i, p16_a4 A, p16_a4 B, p16_p, p16_q, beq_false_of_ne d] using congrArg (p16_t r) D)
 let u := p16_a (p16_4 r c) a; let v := p16_a (p16_4 r c) b
 have U : u < p16_4 r c := p16_B K; have V : v < p16_4 r c := p16_B K; simp only [p16_N K] at e D
 have N : (p16_6 r L[u]).1 ≠ (p16_6 r L[v]).1 := fun h =>
  e (Fin.ext ((p16_z R _).1.trans (h.trans (p16_z R _).1.symm)))
 have : c + min u v < 2 ^ r - 1 := p16_e fun _ => N (by
  simp only [L, p16_f, getElem_drop]
  rw [p16_ad R (by omega) (p16_y U), p16_ad R (by omega) (p16_y V)])
 exact p16_b7 K A B (fun h => N (by simp only [u, v, h])) (fun i I => p16_e fun n => by
  obtain ⟨l, t, m⟩ := p16_aR (p16_a1 A) (p16_a1 B) fun h => n (by rw [h])
  set p := p16_aa (p16_4 r c) (p16_8 a ^^^ p16_8 b).testBit
  have : p < min u v := p16_e fun _ => n (p16_aw (by simpa using m i (by omega)))
  have H := p16_aE R l t m; rw [p16_aq, ← p16_5, ← p16_5, D] at H
  have E : L[p] = 2 ^ r - 1 - (c + p) := by simpa [L] using (p16_M R (i := c + p) (by omega)).1
  have F {j} (o : j < p16_4 r c) (_ : p < j) : L[p] ≠ (p16_n r L[j]).1 := by
   rw [E, (p16_z R _).1]; simp only [L, p16_f, getElem_drop]
   by_cases h : c + j < 2 ^ r - 1 <;> [rw [(p16_M R h).1, (p16_M R h).2];
    rw [p16_ad R (by omega) (p16_y o)]] <;> omega
  have : 2 ^ r ≤ w.1 := p16_e fun _ => d (div_eq_of_lt (by omega))
  have g y (h : L[p] ≠ y.1) := p16_af (x := ⟨L[p], (p16_P l).1⟩) (y := y) h
  dsimp only [p16_0] at H; rw [g _ (F U (by omega)), g _ (F V (by omega)),
   g _ (by rw [E, (p16_z R L[v]).2.1]; omega), g w (by omega)] at H; cases H) Q
private lemma p16_b0 {r c} (R : 1 ≤ r) (C : c < 2 * 2 ^ r) :
 IsInducedCycle (p16_g (2 ^ (r + 2))) (p16_m r c) := by
 let L := p16_f r c; let k := p16_4 r c; have K : 1 ≤ k := (p16_ae R C).1; let M := 2 ^ k
 have : 1 < M := p16_C K; have E : (p16_m r c).length = 4 * M := by simp [p16_m, k, M]
 have W i : p16_O (p16_c r c i) = (i % 2 == 1) := by
  have s t : p16_O (p16_5 r c t) = false := (p16_ap R ..).1
  rw [p16_c, show i % 2 = i % 4 % 2 by omega]
  rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with q | q | q | q
  · rw [q]; exact s _
  all_goals simp [q, p16_i, s, p16_p]
 have D i (_ : i < 4 * M) (_ : i % 4 = 3) : (i + 1) % (4 * M) = 4 * ((i / 4 + 1) % M) :=
  if l : i + 1 < 4 * M then by rw [p16_7 l, p16_7 (by omega : i / 4 + 1 < M)]; omega
  else by simp [show i + 1 = 4 * M by omega, show i / 4 + 1 = M by omega]
 have N i (I : i < 4 * M) : (p16_g _).Adj (p16_c r c i) (p16_c r c ((i + 1) % (4 * M))) :=
  p16_aO.mpr (by
   let e := p16_v r c (i / 4)
   if s : i % 4 = 3 then exact ⟨p16_F r e, by
    simp only [p16_c, s, D i I s, mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 4), M, k]
    rw [p16_am, p16_Y]⟩
   else
   rw [p16_7 (by omega)]; have d : (i + 1) / 4 = i / 4 := by omega
   rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 by omega) with q | q | q
   · exact ⟨p16_n r e, by simp only [p16_c, q, d, show (i + 1) % 4 = 1 by omega]; rw [p16_Y]⟩
   · exact ⟨p16_I r e, by
     simp only [p16_c, q, d, show (i + 1) % 4 = 2 by omega]; rw [← p16_S (p16_5 r c _), p16_Y]⟩
   · have l : i / 4 < 2 ^ p16_4 r c := by dsimp [M, k] at I; omega
     exact ⟨p16_Z r e, by
      simp only [p16_c, q, d, show (i + 1) % 4 = 3 by omega, p16_bg K l, p16_l, e]; ext x
      simp only [p16_0]
      cases p16_5 r c (i / 4) x <;> cases p16_2 (p16_n r e) x <;> cases p16_2 (p16_I r e) x <;>
       cases p16_2 (p16_F r e) x <;> cases p16_2 (p16_Z r e) x <;> rfl⟩)
 have S a (_ : a < 4 * M) b (_ : b < 4 * M) (_ : a % 4 ≤ b % 4) (e : p16_c r c a = p16_c r c b) :
  a = b := by
  have A : a / 4 < M := (by omega); have B : b / 4 < M := by omega
  have : a % 2 = b % 2 := by
   have p := (W a).symm.trans ((congrArg p16_O e).trans (W b))
   rcases mod_two_eq_zero_or_one a with u | u <;> rcases mod_two_eq_zero_or_one b with v | v <;>
    simp [u, v] at p ⊢
  unfold p16_c at e; suffices a / 4 = b / 4 ∧ a % 4 = b % 4 by omega
  rcases (show (a % 4 = 0 ∧ b % 4 = 0) ∨ (a % 4 = 0 ∧ b % 4 = 2) ∨ (a % 4 = 1 ∧ b % 4 = 1) ∨
   (a % 4 = 1 ∧ b % 4 = 3) ∨ (a % 4 = 2 ∧ b % 4 = 2) ∨ (a % 4 = 3 ∧ b % 4 = 3) by omega) with
   ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ <;> rw [u, v] at e ⊢
  · exact ⟨p16_aH R A B e, rfl⟩
  · have z := congrArg (·.1 / 2 ^ r) (p16_ah R A B (by
    change p16_5 r c _ = p16_0 _ _ at e; rw [e, p16_am _ (p16_5 r c _), p16_Y])).1
    rw [p16_q, p16_q] at z; cases z
  · exact ⟨(p16_ah R A B (p16_ax e)).2, rfl⟩
  · have z := congrArg (·.1 / 2 ^ r) (p16_ah R A (mod_lt _ (p16_9 _)) (p16_ax e)).1
    rw [p16_q, p16_q] at z; cases z
  · exact ⟨p16_aY R C A B (w := p16_I r (p16_v r c (a / 4))) (by
    rw [p16_ax e, p16_S, p16_S, p16_am (p16_2 (p16_I r _)), p16_S]), rfl⟩
  · exact ⟨p16_bf A B (p16_ah R (mod_lt _ (p16_9 _)) (mod_lt _ (p16_9 _)) (p16_ax e)).2, rfl⟩
 have H a (_ : a < 4 * M) b (Z : b < 4 * M) (_ : a % 4 ≤ b % 4)
  (j : (p16_g _).Adj (p16_c r c a) (p16_c r c b)) :
  (a + 1) % (4 * M) = b ∨ (b + 1) % (4 * M) = a := by
  have A : a / 4 < M := (by omega); have B : b / 4 < M := by omega
  obtain ⟨g, G⟩ := p16_aO.mp j
  have : a % 2 ≠ b % 2 := fun h => by simpa [p16_i, W, p16_p, h] using congrArg p16_O G
  have F {t y} (l : t < M) (h : p16_0 (p16_5 r c (a / 4)) (p16_0 (p16_5 r c t) (p16_2 y)) =
   p16_2 g) : a / 4 = t := (p16_ah R A l (x := g) (y := y) (by symm; rw [← h, p16_S, p16_aK])).2
  have X {u v y z : p16_a3 r} (h : p16_0 (p16_0 u y) (p16_0 v z) = p16_2 g) : p16_0 u v =
   p16_0 y (p16_0 z (p16_2 g)) := p16_ax (by rw [← h, p16_am _ (p16_0 v z), ← p16_S, p16_Y])
  unfold p16_c at G; suffices a + 1 = b ∨ (b + 1) % (4 * M) = a from
   this.imp (fun h => (p16_7 (by omega)).trans h) id
  rcases (show (a % 4 = 0 ∧ b % 4 = 1) ∨ (a % 4 = 0 ∧ b % 4 = 3) ∨ (a % 4 = 1 ∧ b % 4 = 2) ∨
   (a % 4 = 2 ∧ b % 4 = 3) by omega) with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ <;>
   simp only [u, v] at G
  · have := F B G; omega
  · have := F (mod_lt _ (p16_9 _)) G; have := D b Z v; omega
  · have := p16_aY R C A B (by simpa [p16_S] using X G); omega
  · suffices a / 4 = b / 4 by omega
    have Y := X G; clear E W D N S F X u v; set m := a / 4; set n := b / 4
    let d := (n + 1) % M; have D : d < M := mod_lt _ (by omega)
    let u := p16_a k m; let v := p16_a k n; have U : u < k := p16_B K; have V : v < k := p16_B K
    simp only [p16_N K] at Y; obtain ⟨f, x, _, _⟩ := p16_z R L[u]; have z := (p16_z R L[v]).2.2.2
    have E : g.1 = (p16_n r L[u]).1 ^^^ (p16_I r L[u]).1 ^^^ (p16_F r L[v]).1 := by
     simpa only [p16_G, p16_5, (p16_ap R _ _).2, p16_K, p16_al, ← Nat.xor_assoc, Nat.xor_self,
      zero_xor] using congrArg (p16_o · ^^^ g.1) Y
    have T : g.1 / 2 ^ r = 2 := by simp [E, p16_V, p16_q]
    have P : m.testBit 0 ≠ d.testBit 0 := fun h => by
     have q := congrArg (p16_t r) Y; simp only [p16_t, p16_i] at q
     rw [show p16_d _ (p16_5 r c m) = _ from p16_a4 A, show p16_d _ _ = _ from p16_a4 D, h] at q
     simp [p16_p, p16_q, T] at q
    if J : u = v then
     have e : L[u] = L[v] := by simp only [J]
     have o : g = p16_Z r L[v] := Fin.ext (p16_aJ (by
      rw [E, e, Nat.xor_assoc, Nat.xor_comm _ (p16_Z r _).1, ← Nat.xor_assoc]; exact p16_aZ R _))
     exact p16_bf A B (p16_aH R (mod_lt _ (p16_9 _)) D (by
      rw [p16_bg K A, p16_N K]; dsimp only [L, u, v, k] at e Y
      rw [e] at Y ⊢; rw [p16_l, p16_am (p16_2 (p16_Z r _)), ← o, ← p16_S (p16_2 _), ← Y, p16_Y]))
    else
    exfalso; obtain ⟨l, t, o⟩ := p16_aR (p16_a1 A) (p16_a1 D) fun h => P (by rw [p16_aM h])
    set p := p16_aa k (p16_8 m ^^^ p16_8 d).testBit
    have F {i} (h : i ≠ v) : (p16_8 d).testBit i = (p16_8 n).testBit i := by
     dsimp only [d, M]; rw [p16_b1 K B, p16_D, testBit_two_pow_of_ne h.symm]; simp
    have I : p < u ∧ p < v := p16_e fun _ => by
     have q := p16_b7 K A B J fun i h => by
      have s := o i (by change i < min u v at h; omega); rw [p16_D, F (by omega)] at s
      exact p16_aw s
     have O : d.testBit 0 = !n.testBit 0 := by
      rw [show d = _ from rfl, testBit_mod_two_pow, p16_aP]; simp [show 0 < k by omega]
     revert q P; rw [O]; cases m.testBit 0 <;> cases n.testBit 0 <;> simp
    have S := p16_aE R l t o; rw [p16_aq, ← p16_5, ← p16_5, Y] at S
    have N : L[p]'l = g.1 := p16_e fun h => by
     have s {i} (y : i < k) (_ : p < i) : ¬ p16_w r L[i] L[p] := by
      simpa [L] using p16_a9 R (i := c + p) (by omega) (p16_y y)
     have b y := p16_af (x := ⟨L[p], (p16_P l).1⟩) (y := y)
     dsimp only [p16_0] at S; rw [b _ fun q => s U I.1 (.inl (q.trans f)), b _ fun q => s U I.1
      (.inr (.inl (q.trans x))), b _ fun q => s V I.2 (.inr (.inr (.inr (q.trans z)))),
      b g h] at S; cases S
    have X : u = p + 1 ∨ v = p + 1 := p16_e fun _ => by
     rw [p16_D, F (by omega), p16_ay (k := k) (by omega), p16_ay (k := k) (by omega)] at t
     cases t
    let w := g.1 % 2 ^ r; have W : w < 2 ^ r := mod_lt g.1 (p16_9 r)
    have := p16_H r; have := p16_C R
    have Q : g.1 = 2 * 2 ^ r + w := by have := div_add_mod g.1 (2 ^ r); rw [T] at this; omega
    have J := p16_x (c := 2) W; have s := Q ▸ N ▸ (p16_P l).2; rw [p16_1, J.1, J.2] at s
    have y : w ≠ 0 := fun q => by simp [q] at s
    have e : w ≠ 2 ^ log 2 w := fun q => by simp [y, if_pos q] at s
    have C := one_mul (2 ^ r) ▸ p16_x (c := 1) W
    have : p16_1 r (2 ^ r + w) = 4 * w + 1 := by simp [p16_1, C.1, C.2, y, if_neg e]
    have h : p16_1 r ((p16_3 r)[c + p]'(p16_y l)) = 4 * w + 2 := by
     simp [show (p16_3 r)[c + p]'(p16_y l) = g.1 by simpa [L] using N, Q, p16_1, J.1, J.2, y,
    if_neg e]
    have := (p16_av R (i := 2 ^ r) le_rfl).2; have : 2 ^ r < c + p := p16_e fun _ => by
     rcases lt_or_eq_of_le (by omega : c + p ≤ 2 ^ r) with i | i <;>
      [(have := p16_a0 r i (by have := (p16_T R).2; omega); omega); (simp only [i] at h; omega)]
    have sc {i} (q : i = p + 1) (_ : i < k) : p16_6 r L[i] = (0, w, 0) := by
     rw [show L[i] = 2 ^ r + w by simpa [L, q, ← add_assoc] using
      (p16_b6 (p16_y l) (y := 2 ^ r + w) (by omega) (by omega) (by omega)).2]
     simp [p16_6, C.1, C.2, y, if_neg e]
    rw [Q, f, show (p16_6 r L[u]).1 = 0 by simpa [L] using p16_ad R (by omega) (p16_y U), zero_xor,
     x, z, show 2 ^ r + _ = 1 * 2 ^ r + (p16_6 r L[u]).2.1 by simp,
     p16_at (p16_au R _).2.1 (p16_au R _).2.2.2] at E
    have O := congrArg (· ^^^ w) (add_left_cancel E.symm)
    have B i j (J : j < k) (_ : p < j) (_ : i ≤ 2 ^ r) (m : p16_w r L[j] ((p16_3 r)[i]'(by
     have := (p16_T R).2; omega))) := p16_a9 R (i := i) (by omega) (p16_y J) (by simpa [L] using m)
    rcases X with q | q
    · rw [show (p16_6 r L[u]).2.1 = w by simp [sc q U], Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self,
      zero_xor] at O
      exact B (2 ^ r) v V I.2 le_rfl
       (.inr (.inr (.inr (by rw [O, add_zero, (p16_av R le_rfl).1]; split_ifs <;> omega))))
    · rw [show p16_A r L[v] = w by simp [p16_A, sc q V], p16_al, Nat.xor_self] at O
      exact B (2 ^ r - 1) u U I.1 (by omega)
       (.inr (.inl (by rw [O, add_zero, (p16_av R (by omega)).1]; split_ifs <;> omega)))
 refine ⟨⟨by omega, pairwise_iff_getElem.mpr fun i j u v o e => ?_,
  fun ⟨i, l⟩ => by simpa [p16_m, M, k] using N i (E ▸ l)⟩, fun ⟨i, l⟩ ⟨j, y⟩ q => ?_⟩
 · have a : p16_c r c i = p16_c r c j := by simpa [p16_m] using e
   exact (le_total (i % 4) (j % 4)).elim (o.ne ∘ (S i (E ▸ u) j (E ▸ v) · a))
    (o.ne' ∘ (S j (E ▸ v) i (E ▸ u) · a.symm))
 · have a : (p16_g _).Adj (p16_c r c i) (p16_c r c j) := by simpa [p16_m] using q
   dsimp only; rw [E]; exact (le_total (i % 4) (j % 4)).elim (H i (E ▸ l) j (E ▸ y) · a)
    fun h => (H j (E ▸ y) i (E ▸ l) h a.symm).symm
private lemma p16_aU {r c i u} (l : i < 4 * 2 ^ p16_4 r c) (e : p16_c r c i = u) : u ∈ p16_m r c :=
 List.mem_map.mpr ⟨i, List.mem_range.mpr l, e⟩
private lemma p16_aB {r c u} (R : 1 ≤ r) (h : p16_aj r c u) : u ∈ p16_m r c :=
 let ⟨t, _, e⟩ := p16_aI R h; p16_aU (i := 4 * t) (by omega) (by simp [p16_c, e])
private lemma p16_aT {r c u a} (R : 1 ≤ r) (h : p16_aj r c u)
 (f : ∀ t < 2 ^ p16_4 r c, p16_5 r c t = u → p16_n r (p16_v r c t) = a) :
 p16_0 u (p16_2 a) ∈ p16_m r c := let ⟨t, l, e⟩ := p16_aI R h
 p16_aU (i := 4 * t + 1) (by omega) (by simp [p16_c, show (4 * t + 1) % 4 = 1 by omega,
  show (4 * t + 1) / 4 = t by omega, f t l e, e])
private lemma p16_b9 {r c u} (R : 1 ≤ r) (C : c < 2 * 2 ^ r) (h : p16_aj r c u) b
 (q : p16_t r u = b) : p16_0 u (p16_2 ((if b then p16_F r else p16_n r)
  ((p16_f r c)[0]'(p16_ae R C).1))) ∈ p16_m r c := by
 have K := (p16_ae R C).1; cases b
 · exact p16_aT R h fun _ l e => by simp [p16_N K, p16_aQ (by rwa [← p16_a4 l, e])]
 · obtain ⟨t, l, rfl⟩ := p16_aI R h
   have : t % 2 = 1 := by simpa [testBit_zero] using (p16_a4 l).symm.trans q
   exact p16_aU (i := 4 * t - 1) (by omega) (by
    have z : (t - 1).testBit 0 = false := by simp; omega
    simp only [p16_c, show (4 * t - 1) % 4 = 3 by omega, show (4 * t - 1) / 4 = t - 1 by omega,
     show t - 1 + 1 = t by omega, p16_7 l, p16_N K, p16_aQ z, ↓reduceIte])
private def p16_s n (k : ℕ) : p16_b n := fun i => ble (i.1 + 1) k ^^ ble (i.1 + 1 + n) k
private def p16_L n := (List.range (2 * n)).map (p16_s n)
private lemma p16_an {n} (N : 2 ≤ n) : IsInducedCycle (p16_g n) (p16_L n) := by
 let P a b j := (a ≤ j ∧ j < b) ↔ ¬(a ≤ j + n ∧ j + n < b)
 have D {a b} (_ : a < b) (_ : b < 2 * n) (i : Fin n) : p16_s n a i ≠ p16_s n b i ↔ P a b i.1 := by
  have B a b c d : (a ^^ b) ≠ (c ^^ d) ↔ ((a = true ↔ ¬c = true) ↔ ¬(b = true ↔ ¬d = true)) := by
   cases a <;> cases b <;> cases c <;> cases d <;> simp
  simp only [p16_s, B, ble_eq, P]; omega
 have R x (_ : x < 2 * n) : x % n = if x < n then x else x - n := by
  split_ifs <;> [exact p16_7 ‹_›; rw [mod_eq_sub_mod (by omega), p16_7 (by omega)]]
 let U a b := if b ≤ a + n then a % n else b - n
 have M {a b} (_ : a < b) (_ : b < 2 * n) : U a b < n ∧ P a b (U a b) := by
  dsimp [U, P]; rw [R a (by omega)]; split_ifs <;> omega
 have C {a b} (s : a < b) (l : b < 2 * n) (h : (p16_g n).Adj (p16_s n a) (p16_s n b)) :
  (a + 1) % (2 * n) = b ∨ (b + 1) % (2 * n) = a := if e : b = a + 1 ∨ a = 0 ∧ b + 1 = 2 * n then
   e.imp (by rw [p16_7 (by omega)]; omega) fun q => by simp [q.1, q.2]
  else by
   obtain ⟨x, H⟩ := card_eq_one.mp h; let w := if b ≤ a + n then b - 1 else a + n - 1
   have m j (g : j < n) (q : P a b j) : j = x.1 := congrArg Fin.val (Finset.mem_singleton.mp
    (H ▸ Finset.mem_filter.mpr ⟨mem_univ _, (D s l ⟨j, g⟩).mpr q⟩ : ⟨j, g⟩ ∈ _))
   have z : w < 2 * n := by dsimp [w]; split_ifs <;> omega
   have o := (m _ (M s l).1 (M s l).2).trans (m (w % n) (mod_lt _ (by omega))
    (by dsimp [P]; rw [R w z]; dsimp only [w]; split_ifs <;> omega)).symm
   rw [R w z] at o; dsimp only [U, w] at o; rw [R a (by omega)] at o; split_ifs at o <;> omega
 have L : (p16_L n).length = 2 * n := by simp [p16_L]
 refine ⟨⟨by omega, pairwise_iff_getElem.mpr fun a b _ l s e => ?_, fun ⟨i, l⟩ => card_eq_one.mpr
  ⟨⟨i % n, mod_lt _ (by omega)⟩, by
   ext ⟨j, _⟩; rw [L] at l; simp only [p16_L, get_eq_getElem, getElem_map, getElem_range,
    length_map, length_range, Finset.mem_filter, mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff, R i l]
   by_cases h : i + 1 < 2 * n <;> [rw [p16_7 h, D (lt_add_one i) h];
    rw [show i + 1 = 2 * n by omega, mod_self, ne_comm, D (by omega) l]] <;>
    dsimp only [P] <;> split_ifs <;> omega⟩⟩, fun ⟨i, l⟩ ⟨j, k⟩ q => ?_⟩
 · rw [L] at l
   exact ((D s l ⟨_, (M s l).1⟩).mpr (M s l).2) (congrFun (by simpa [p16_L] using e) _)
 · rw [L] at l k; have a : (p16_g n).Adj (p16_s n i) (p16_s n j) := by simpa [p16_L] using q
   change (i + 1) % _ = j ∨ (j + 1) % _ = i; rw [L]
   exact (lt_or_gt_of_ne (a.ne <| congrArg _ ·)).elim (C · k a) (Or.symm <| C · l a.symm)
private lemma p16_aN : IsRDense (p16_g 2) 0 {v | v ∈ p16_L 2} := fun v =>
 let k := if v 0 then (if v 1 then 2 else 1) else if v 1 then 3 else 0
 ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by dsimp [k]; split_ifs <;> omega), rfl⟩,
  (show p16_s 2 k = v from funext fun ⟨i, _⟩ => by
   rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> [change _ = v 0; change _ = v 1] <;>
    cases a : v 0 <;> cases b : v 1 <;> (simp only [k, a, b, p16_s]; rfl)) ▸
   ⟨.nil, le_rfl⟩⟩
private lemma p16_b5 {n} (N : n = 3 ∨ n = 4) : IsRDense (p16_g n) 1 {v | v ∈ p16_L n} := fun v => by
 let g m := v ⟨m % n, mod_lt _ (by omega)⟩; let x := if g 0 == g 1 then g 0 else g 2
 let i := if g 0 != x then 0 else if g 1 != x then 1 else if g 2 != x then 2 else 9
 let k := if x then (if n == 4 && g 3 then 4 else 3) else if n == 4 && g 3 then 7 else 0
 have e (j : Fin n) : (p16_s n k j ^^ (j.1 == i)) = v j := by
  rcases j with ⟨j, _⟩; rcases N with rfl | rfl
  · rw [show v ⟨j, _⟩ = g j from congrArg v (Fin.ext (p16_7 ‹_›).symm)]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> cases a : g 0 <;>
     cases b : g 1 <;> cases c : g 2 <;> (simp only [k, i, x, a, b, c, p16_s]; rfl)
  · rw [show v ⟨j, _⟩ = g j from congrArg v (Fin.ext (p16_7 ‹_›).symm)]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
     cases a : g 0 <;> cases b : g 1 <;> cases c : g 2 <;> cases d : g 3 <;>
      (simp only [k, i, x, a, b, c, d, p16_s]; rfl)
 exact ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by
  rcases N with rfl | rfl <;> dsimp only [k] <;> split_ifs <;> simp_all), rfl⟩, if o : i < n then by
   rw [show v = p16_0 (p16_s n k) (p16_2 ⟨i, o⟩) by
    ext j; rw [← e j, p16_0, p16_2]; by_cases q : j = ⟨i, o⟩ <;> [simp [q]; simp [q, p16_a6 q]]]
   exact ⟨.cons (p16_a7 _ _).symm .nil, le_rfl⟩
  else by
   rw [show v = p16_s n k by
    ext j; simpa [beq_false_of_ne (by omega : j.1 ≠ i)] using (e j).symm]
   exact ⟨.nil, Nat.zero_le 1⟩⟩
private lemma p16_bd {α G R} {C : List α} (h : IsInducedCycle G C) (d : IsRDense G R {v | v ∈ C}) :
 ∃ P : List α, IsInducedPath G P ∧ IsRDense G (R + 1) {v | v ∈ P} := by
 rcases h with ⟨⟨_, n, c⟩, I⟩; have := C.length_dropLast
 refine ⟨C.dropLast, ⟨ne_nil_of_length_pos (by omega), n.sublist C.dropLast_sublist,
  fun i _ => by simpa [p16_7 (by omega : i + 1 < C.length)] using c ⟨i, by omega⟩,
  fun i j q => ?_⟩, fun v => ?_⟩
 · have f (x : Fin C.dropLast.length) := p16_7 (by omega : x.1 + 1 < C.length)
   simpa [f i, f j] using I ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (by simpa using q)
 · obtain ⟨_, u, p, l⟩ := d v; obtain ⟨k, K, rfl⟩ := p16_R u
   exact if o : k < C.dropLast.length then
    have q : HasGraphDistLe G (R + 1) v C[k] := ⟨p, by omega⟩
    ⟨_, getElem_mem o, C.getElem_dropLast o ▸ q⟩
   else ⟨C.dropLast[0]'(by omega), getElem_mem _, p.append (.cons
    (by simpa [show k + 1 = C.length by omega] using c ⟨k, K⟩) .nil), by simpa using l⟩
/-- `2`-dense `Q_n` cycle. -/
theorem hypercube_two_dense_induced_cycle (n : ℕ) (hn : 1 < n) :
  ∃ C : List (Fin n → Bool), IsInducedCycle (hypercubeGraph n) C ∧
  IsRDense (hypercubeGraph n) 2 {v : Fin n → Bool | v ∈ C} ∧
  (∀ m : ℕ, 3 ≤ m → 2 ^ (m - 1) < n → n ≤ 2 ^ m → C.length = 2 ^ (n - m + 1)) := by
 if n ≤ 4 then
  have e {a} m (_ : 3 ≤ m) (_ : 2 ^ (m - 1) < n) (_ : n ≤ 2 ^ m) : a = 2 ^ (n - m + 1) := by
   have := p16_a8 (by omega : 2 ≤ m - 1); omega
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl | h
  · exact ⟨_, p16_an le_rfl, p16_aL (by omega) p16_aN, e⟩
  · exact ⟨_, p16_an (by omega), p16_aL (by omega) (p16_b5 h), e⟩
 else
 let r := log 2 (n - 1) - 1; let c := 2 ^ (r + 2) - n; have := p16_H r
 have R : 1 ≤ r := by have := le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n - 1); omega
 have A : 2 ^ (r + 1) < n ∧ n ≤ 2 ^ (r + 2) := by
  have := pow_log_le_self 2 (by omega : n - 1 ≠ 0); have := lt_pow_succ_log_self one_lt_two (n - 1)
  rw [show r + 1 = log 2 (n - 1) by omega, show r + 2 = log 2 (n - 1) + 1 by omega]; omega
 have H : c < 2 * 2 ^ r := by have q := A.1; rw [pow_succ] at q; omega
 obtain ⟨K, L⟩ := p16_ae R H; let S := p16_J r c; let C := p16_m r c
 have Z u (m : u ∈ C) x (X : x ∉ S) : u x = false := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp m; obtain ⟨a, b, _, d⟩ := p16_z R (p16_v r c (i / 4))
  have o (y : p16_h r) (h : p16_w r (p16_v r c (i / 4)) y.1) := p16_af (x := x) (y := y) fun q =>
   absurd ((p16_W R y).mpr (p16_N K ▸ h)) (by rw [← Fin.ext q, p16_aG R (p16_B K) X]; simp)
  have z t : p16_5 r c t x = false := p16_as fun j => by rw [p16_aG R j.2 X]; rfl
  unfold p16_c; rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
   s | s | s | s <;> rw [s] <;> [exact z _; simp [p16_0, z, o _ (.inl a)];
   simp [p16_0, z, o _ (.inl a), o _ (.inr (.inl b))];
   simp [p16_0, z, o _ (.inr (.inr (.inr d)))]]
 let e := (S.equivFinOfCardEq (by rw [p16_b4 L]; omega : S.card = n)).symm
 let f (u : p16_a3 r) : p16_b n := fun i => u (e i).1
 have J {u v} (a : ∀ x ∉ S, u x = false) (b : ∀ x ∉ S, v x = false) :
  (p16_g n).Adj (f u) (f v) ↔ (p16_g _).Adj u v :=
  Iff.of_eq (congrArg (· = 1) (card_bij (fun i _ => (e i).1) (fun _ h => by simpa [f] using h)
   (fun _ _ _ _ h => e.injective (Subtype.ext h)) fun x m => have q := (Finset.mem_filter.mp m).2
    ⟨e.symm ⟨x, p16_e fun s => q (by rw [a x s, b x s])⟩, by simpa [f] using q, by simp⟩))
 rcases p16_b0 R H with ⟨⟨M, D, N⟩, I⟩; have g i (u : i < C.length) := Z _ (C.get_mem ⟨i, u⟩)
 refine ⟨C.map f, ⟨⟨by simpa using M, (nodup_map_iff_inj_on D).mpr (fun u a v b h => funext fun x =>
  if m : x ∈ S then by simpa [f] using congrFun h (e.symm ⟨x, m⟩)
  else (Z u a x m).trans (Z v b x m).symm),
  fun ⟨i, u⟩ => ?_⟩, fun ⟨i, u⟩ ⟨j, k⟩ h => ?_⟩, fun w => ?_, fun m _ _ _ => ?_⟩
 · rw [length_map] at u; simpa using (J (g i u) (g _ (mod_lt _ (by omega)))).mpr (N ⟨i, u⟩)
 · rw [length_map] at u k
   simpa using I ⟨i, u⟩ ⟨j, k⟩ ((J (g i u) (g j k)).mp (by simpa using h))
 · clear M D N I Z g; let v : p16_a3 r := fun x => if m : x ∈ S then w (e.symm ⟨x, m⟩) else false
   have V x (m : x ∉ S) : v x = false := dif_neg m; rw [show w = f v by ext; simp [f, v]]
   have N a {i} (o : ∀ x ∉ S, a x = false) (m : i ∈ S) : (p16_g n).Adj (f a)
    (f (p16_0 a (p16_2 i))) := (J (u := a) o (p16_U a o m)).mpr (p16_a7 a i)
   have D {i j} (a : i ∈ S) (b : j ∈ S) (h : p16_0 (p16_0 v (p16_2 i)) (p16_2 j) ∈ C) :
    ∃ y ∈ {y | y ∈ C.map f}, HasGraphDistLe (p16_g n) 2 (f v) y :=
    ⟨_, List.mem_map.mpr ⟨_, h, rfl⟩, .cons (N v V a) (.cons (N _ (p16_U v V a) b) .nil),
     by rw [Walk.length_cons, Walk.length_cons, Walk.length_nil]⟩
   let s := p16_o v; have I := p16_ba v; have O := p16_9 r
   let g (u : p16_h r) : p16_h r := ⟨u.1 ^^^ s, p16_r u.2 I⟩
   have P : ∃ u ∈ S, g u ∈ S := p16_e fun h => by
    have : (S ∪ S.image g).card ≤ 2 ^ (r + 2) := by simpa using card_le_univ (S ∪ S.image g)
    rw [card_union_of_disjoint (disjoint_right.mpr fun _ m a => let ⟨u, b, q⟩ := mem_image.mp m
     h ⟨u, b, by rwa [q]⟩), p16_aD S fun _ _ q =>
      Fin.ext (by simpa [g, p16_al] using congrArg (·.1 ^^^ s) q), p16_b4 L] at this; omega
   have Z : (⟨0, p16_9 _⟩ : p16_h r) ∈ S := Finset.mem_filter.mpr ⟨mem_univ _, fun h => by
    simpa [(p16_aA R (p16_9 _)).mpr (.inl rfl)] using (p16_E.mp (mem_of_mem_take h)).2⟩
   have X a b : s ^^^ a ^^^ (a ^^^ (s ^^^ b)) ^^^ b = 0 := by
    rw [Nat.xor_assoc s, ← Nat.xor_assoc a, Nat.xor_self, zero_xor, p16_aX]
   cases W : p16_O v
   · obtain ⟨u, m, k⟩ := P; exact D m k (p16_aB R ⟨p16_U _ (p16_U v V m) k,
     by simp [p16_i, W, p16_p], by simpa [p16_G, p16_K, s] using X u.1 0⟩)
   if M : (⟨s, I⟩ : p16_h r) ∈ S then exact ⟨_, List.mem_map.mpr ⟨_, p16_aB R ⟨p16_U v V M,
    by simp [p16_i, W, p16_p], by simp [p16_G, p16_K, s]⟩, rfl⟩, .cons (N v V M) .nil,
    by rw [Walk.length_cons, Walk.length_nil]; omega⟩
   else
   let F (i p : p16_h r) : p16_h r := ⟨i.1 ^^^ (s ^^^ p.1), p16_r i.2 (p16_r I p.2)⟩
   let U i p := p16_0 (p16_0 (p16_0 v (p16_2 i)) (p16_2 (F i p))) (p16_2 p)
   have G i p (a : i ∈ S) (b : F i p ∈ S) (d : p ∈ S) (o : p16_aj r c (U i p) →
    p16_0 (U i p) (p16_2 p) ∈ C) := D a b (by
    simpa only [U, p16_aK] using o ⟨p16_U _ (p16_U _ (p16_U v V a) b)
    d, by simp [U, p16_i, W, p16_p], by simpa [U, F, p16_G, p16_K, s] using X i.1 p.1⟩)
   if 2 ^ r - 1 ≤ c then
    obtain ⟨u, m, k⟩ := P; exact G u ⟨0, by omega⟩ m (by simpa [F, g] using k) Z
     (p16_aT R · fun _ _ _ => Fin.ext (by
      simpa [p16_N K, (p16_z R _).1] using p16_ad R (by omega) (p16_y (p16_B K))))
   else
   have B (y : p16_h r) (h : y.1 ≤ 2 ^ r - 1 - c ∨ y.1 / 2 ^ r ≠ 0) : y ∈ S :=
    Finset.mem_filter.mpr ⟨mem_univ _, fun m => by
     obtain ⟨i, k, q⟩ := p16_R m; simp only [length_take, getElem_take] at k q
     rw [(p16_M R (by omega)).1] at q
     exact h.elim (fun _ => by omega) (· <| div_eq_of_lt (by omega))⟩
   have Q : s / 2 ^ r = 0 := p16_e (M <| B _ <| .inr ·)
   let q := p16_t r v; have d := Nat.div_self O
   let i : p16_h r := ⟨if q then 2 ^ r else 0, by split_ifs <;> omega⟩
   let p := (if !q then p16_F r else p16_n r) ((p16_f r c)[0]'K)
   exact G i p (by cases b : q <;> [simpa [i, b] using Z; exact B _ (.inr (by simp [i, b, d]))])
    (B _ (.inr (by cases b : q <;> simp only [F, i, p, b, p16_V, Q] <;>
     [simp [p16_q]; simp [d, p16_q]])))
    (B _ (by cases b : q <;> [exact .inr (by simp [p, b, p16_q]);
     (obtain ⟨u, y⟩ := p16_M R (i := c) (by omega); simp [p, b, (p16_z R _).1, u, y])]))
    (p16_b9 R H · (!q) (by cases b : p16_t r v <;>
     simp only [U, F, i, p, q, b, p16_i, p16_p, p16_V, Q] <;> [simp [p16_q]; simp [d, p16_q]]))
 · rcases lt_trichotomy m (r + 2) with _ | rfl | _
   · have := p16_a8 (by omega : m ≤ r + 1); omega
   · have := Nat.lt_two_pow_self (n := r + 1); have := (p16_T R).1
     rw [length_map, show C.length = 2 ^ 2 * 2 ^ p16_4 r c by simp [C, p16_m], ← pow_add, p16_4,
      length_drop]
     congr 1; omega
   · have := p16_a8 (by omega : r + 2 ≤ m - 1); omega
/-- Uniform dense cycles. -/
theorem hypercube_universal_dense_induced_cycle :
  ∃ R : ℕ, ∀ n : ℕ, 1 < n → ∃ C : List (Fin n → Bool), IsInducedCycle (hypercubeGraph n) C ∧
  IsRDense (hypercubeGraph n) R {v : Fin n → Bool | v ∈ C} :=
 ⟨2, fun n h => let ⟨C, c, d, _⟩ := hypercube_two_dense_induced_cycle n h; ⟨C, c, d⟩⟩
/-- `1`-dense `Q_{2^m}` cycle. -/
theorem hypercube_pow_two_dominating_induced_cycle (m : ℕ) (hm : 1 ≤ m) :
  ∃ C : List (Fin (2 ^ m) → Bool), IsInducedCycle (hypercubeGraph (2 ^ m)) C ∧
  IsRDense (hypercubeGraph (2 ^ m)) 1 {v : Fin (2 ^ m) → Bool | v ∈ C} ∧
  C.length = 2 ^ (2 ^ m - m + 1) := by
 rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | _
 · exact ⟨_, p16_an le_rfl, p16_aL (by omega) p16_aN, rfl⟩
 · exact ⟨_, p16_an (by omega), p16_b5 (.inr rfl), rfl⟩
 obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩; have R : 1 ≤ r := by omega
 obtain ⟨L, _⟩ := p16_T R; have := p16_C R; have := p16_H r; have C : 0 < 2 * 2 ^ r := by omega
 refine ⟨p16_m r 0, p16_b0 R C, fun v => ?_, by
  rw [show (p16_m r 0).length = 2 ^ 2 * 2 ^ p16_4 r 0 by simp [p16_m], ← pow_add]
  simp only [p16_4, p16_f, drop_zero, L]; congr 1; omega⟩
 set s := p16_o v; have S : s < _ := p16_ba v; have B : s / 2 ^ r < 4 := p16_ao S
 have K := (p16_ae R C).1
 have A {u : p16_a3 r} x (h : x ∉ p16_J r 0) : u x = false := by simp [p16_J] at h
 cases W : p16_O v
 · let U (p : p16_h r) := p16_0 (p16_0 v (p16_2 ⟨s ^^^ p.1, p16_r S p.2⟩)) (p16_2 p)
   have H p (h : p16_aj r 0 (U p) → p16_0 (U p) (p16_2 p) ∈ p16_m r 0) :
    ∃ u ∈ {u | u ∈ p16_m r 0}, HasGraphDistLe (p16_g _) 1 v u := ⟨_, p16_aK _ _ ▸ h ⟨A,
    by simp [U, p16_i, W, p16_p], by simp [U, p16_G, p16_K, s, p16_aX]⟩, .cons (p16_a7 v _) .nil,
    le_rfl⟩
   have Z b (h : (p16_t r v ^^ (s / 2 ^ r == if b then 3 else 0)) = true) :=
    H ((if b then p16_F r else p16_n r) ((p16_f r 0)[0]'K)) (p16_b9 R C · b (by
     simp only [U, p16_i, p16_p, p16_V]; generalize s / 2 ^ r = u at B h ⊢
     rcases (show u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by omega) with rfl | rfl | rfl | rfl <;>
      cases b <;> cases p16_t r v <;> simp_all [p16_q]))
   if z : s = 0 then exact ⟨v, p16_aB R ⟨A, W, z⟩, .nil, Nat.zero_le 1⟩
   else if f : (p16_t r v ^^ (s / 2 ^ r == 0)) = true then exact Z false f
   else if g : (p16_t r v ^^ (s / 2 ^ r == 3)) = true then exact Z true g
   else
   have q : p16_t r v = false := p16_a5 fun y => by
    simp only [y, Bool.true_xor, Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq] at f g
    cases f.symm.trans g
   have D : s / 2 ^ r ≠ 0 := by simpa [q] using f
   let P i := if _ : i < 2 ^ r - 1 then v ⟨2 ^ r - 1 - i, by omega⟩ else false
   let k := min (p16_aa (2 ^ r - 1) P) (2 ^ r - 1); have : k ≤ 2 ^ r - 1 := min_le_right ..
   let a : p16_h r := ⟨2 ^ r - 2 - k, by omega⟩
   have d : a.1 / 2 ^ r = 0 := div_eq_of_lt (by dsimp [a]; omega)
   refine H a (p16_aT R · fun t l e => Fin.ext ?_)
   have o : t.testBit 0 = true := by rw [← p16_a4 l, e]; simp [U, p16_i, q, p16_p, p16_V, d, D]
   set j := p16_a (p16_3 r).length t; have J : j < (p16_3 r).length := p16_B (by omega)
   have I i (u : i < 2 ^ r - 1) (n : 2 ^ r - 1 - i ≠ a.1) : (p16_8 t).testBit i = P i := by
    obtain ⟨x, y⟩ := p16_M R u; let z : p16_h r := ⟨2 ^ r - 1 - i, by omega⟩
    have M : p16_k r (p16_3 r) (p16_8 t) z = (p16_8 t).testBit i := by
     have O : i < (p16_3 r).length := by omega
     refine (p16_ag _ _ ⟨i, O⟩ fun ⟨w, E⟩ c => p16_a5 fun h => ?_).trans
      (by dsimp; rw [(p16_W R z).mpr (.inl (by dsimp [z]; rw [x, y])), Bool.true_and])
     have p := (p16_W R z).mp (Bool.and_eq_true_iff.mp h).1
     exact (lt_or_gt_of_ne (p16_a6 c)).elim (fun g : w < i => by
       obtain ⟨f, y⟩ := p16_M R (i := w) (by omega)
       rcases p with p | p | p | p <;> simp [z, f, y, p16_A] at p <;> omega)
      fun g => p16_a9 R g E (by simpa [z, x] using p)
    have f : z.1 ≠ s ^^^ a.1 := fun h => D (by
     have E := (congrArg (· / 2 ^ r) h).symm
     rwa [p16_V, d, xor_zero, div_eq_of_lt (show z.1 < 2 ^ r by simp [z]; omega)] at E)
    simp only [p16_5, p16_f, drop_zero, U] at e
    rw [← M, e]; simp [P, u, z, p16_0, p16_af (x := z) n, p16_af (x := z) (y := ⟨_, _⟩) f]
   have : k < j := p16_e fun _ => by
    obtain ⟨_, b⟩ := p16_bb (k := (p16_3 r).length) (p16_e fun _ => by
     simp only [p16_4, p16_f, drop_zero] at l
     have : j = (p16_3 r).length - 1 := by
      simp [j, p16_a, show t + 1 = 2 ^ (p16_3 r).length by omega, p16_aC]
     omega) o
    have y : j - 1 < p16_aa (2 ^ r - 1) P := by dsimp [k] at *; omega
    rw [← show j = p16_a (p16_3 r).length t from rfl] at b
    simp [I (j - 1) (by omega) (by dsimp [a]; omega),
     show P (j - 1) = false by simpa using not_of_lt_findIdx y] at b
   rw [p16_N K, (p16_z R _).1]; simp only [p16_4, p16_f, drop_zero]
   change (p16_6 r (p16_3 r)[j]).1 = _
   if h : k + 1 < 2 ^ r - 1 then
    have : p16_aa (2 ^ r - 1) P < 2 ^ r - 1 := by dsimp [k] at h; omega
    have c : j = k + 1 := p16_e fun _ => by
     have w : P k = true := by
      dsimp only [k]; rw [min_eq_left this.le]
      have q := findIdx_getElem (xs := List.range (2 ^ r - 1)) (w := by rwa [length_range])
      rwa [getElem_range] at q
     simpa [I k (by omega) (by dsimp [a]; omega), w] using
      p16_ay (k := (p16_3 r).length) (t := t) (i := k) (by omega)
    simp only [c, (p16_M R h).1, (p16_M R h).2, a]; omega
   else
    rw [p16_ad R (by omega) J]; dsimp [a]; omega
 · exact ⟨_, p16_aB R ⟨A, by simp [p16_i, W, p16_p], by simp [p16_G, p16_K, s]⟩,
   .cons (p16_a7 v ⟨s, S⟩) .nil, le_rfl⟩
/-- `0`-dense `4`-cycle of `Q_2`. -/
theorem hypercube_two_zero_dense_induced_cycle :
  ∃ C : List (Fin 2 → Bool), IsInducedCycle (hypercubeGraph 2) C ∧
  IsRDense (hypercubeGraph 2) 0 {v : Fin 2 → Bool | v ∈ C} ∧ C.length = 4 :=
 ⟨p16_L 2, p16_an le_rfl, p16_aN, rfl⟩
/-- No `0`-dense cycle, `n ≥ 3`. -/
theorem hypercube_no_zero_dense_induced_cycle (n : ℕ) (hn : 3 ≤ n)
  (C : List (Fin n → Bool)) (hC : IsInducedCycle (hypercubeGraph n) C) :
  ¬ IsRDense (hypercubeGraph n) 0 {v : Fin n → Bool | v ∈ C} := fun R => by
 rcases hC with ⟨⟨_, _, _⟩, I⟩
 let f (i : Fin 3) := p16_0 (C[0]'(by omega)) (p16_2 ⟨i.1, by omega⟩)
 have g i : f i = C[1]'(by omega) ∨ f i = C[C.length - 1]'(by omega) := by
  obtain ⟨_, m, w, p⟩ := R (f i); cases w.eq_of_length_eq_zero (Nat.le_zero.mp p)
  obtain ⟨k, K, e⟩ := p16_R m; rw [← e]
  exact (I ⟨0, by omega⟩ ⟨k, K⟩ (by simpa [e] using p16_a7 _ _)).imp
   (fun h => by dsimp at h; simp [← h, p16_7 (by omega : 1 < C.length)]) fun h => by
    dsimp at h; congr 1; by_cases q : k + 1 < C.length <;> [(rw [p16_7 q] at h; omega); omega]
 have d {i j} (h : f i = f j) : i = j := Fin.ext (p16_e fun q => by
  have e := congrFun h ⟨i.1, by omega⟩; dsimp only [f, p16_0] at e
  rw [p16_af (N := n) (x := ⟨i.1, by omega⟩) (y := ⟨j.1, by omega⟩) q,
   show p16_2 _ _ = true from beq_self_eq_true _] at e
  simp at e)
 rcases g 0 with a | a <;> rcases g 1 with b | b <;> rcases g 2 with c | c <;>
  first | cases d (a.trans b.symm) | cases d (a.trans c.symm) | cases d (b.trans c.symm)
/-- `1`-dense cycle lower bound. -/
theorem hypercube_dominating_induced_cycle_card_lower (n : ℕ) (hn : 2 ≤ n)
  (C : List (Fin n → Bool)) (hC : IsInducedCycle (hypercubeGraph n) C)
  (hR : IsRDense (hypercubeGraph n) 1 {v : Fin n → Bool | v ∈ C}) :
  2 ^ n ≤ (n - 1) * C.length := by
 rcases hC with ⟨⟨_, D, N⟩, _⟩; let g k := C[k % C.length]'(mod_lt _ (by omega))
 let B (u : p16_b n) := univ.image (p16_0 u <| p16_2 ·)
 have M {u w} (h : (p16_g n).Adj u w) : w ∈ B u :=
  let ⟨i, e⟩ := p16_aO.mp h; mem_image.mpr ⟨i, mem_univ _, by rw [← e, p16_Y]⟩
 let F k := insert (g k) (B (g k) \ {g (k + 1), g (k + C.length - 1)})
 suffices (univ : Finset (p16_b n)).card ≤ C.length * (n - 1) by simpa [mul_comm] using this
 refine (card_le_card fun v _ => ?_).trans
  ((card_biUnion_le_card_mul (Finset.range C.length) F (n - 1) fun k m => ?_).trans (by simp))
 · if c : v ∈ C then
   obtain ⟨k, h, rfl⟩ := p16_R c; exact mem_biUnion.mpr
    ⟨k, Finset.mem_range.mpr h, Finset.mem_insert.mpr (.inl (by simp [g, p16_7 h]))⟩
   else
    obtain ⟨_, u, _ | ⟨a, q⟩, p⟩ := hR v; · cases c u
    cases q.eq_of_length_eq_zero (Nat.le_zero.mp (le_of_succ_le_succ p))
    obtain ⟨k, h, rfl⟩ := p16_R u
    exact mem_biUnion.mpr ⟨k, Finset.mem_range.mpr h, Finset.mem_insert_of_mem (mem_sdiff.mpr
     ⟨by simpa [g, p16_7 h] using M a.symm,
      by simp [show ∀ x, v ≠ g x from fun _ e => c (e ▸ getElem_mem _)]⟩)⟩
 · have K := Finset.mem_range.mp m; let b := (k + C.length - 1) % C.length
   have s : (b + 1) % C.length = k := by
    rw [mod_add_mod, show k + C.length - 1 + 1 = k + C.length by omega, add_mod_right,
     p16_7 K]
   have o : g (k + 1) ≠ g b := fun h => by
    have z := D.getElem_inj_iff.mp h; rw [p16_7 (mod_lt _ (by omega))] at z
    dsimp only [b] at s; rw [← z, mod_add_mod, add_assoc] at s
    by_cases q : k + 2 < C.length <;> [rw [p16_7 q] at s;
     rw [mod_eq_sub_mod (by omega), p16_7 (by omega)] at s] <;> omega
   have d := card_sdiff_add_card_eq_card (s := {g (k + 1), g b}) (t := B (g k)) fun _ w => by
    rcases Finset.mem_insert.mp w with rfl | w
    · simpa [g, p16_7 K] using M (by simpa [g] using N ⟨k, K⟩)
    · have x : b < C.length := mod_lt _ (by omega); rw [Finset.mem_singleton.mp w]
      simpa [g, p16_7 K, p16_7 x] using
       M (by simpa [s] using N ⟨b, x⟩ : (p16_g n).Adj (C[b]'x) (C[k]'K)).symm
   rw [p16_aD _ fun i _ h => p16_e fun e => by
    simpa [p16_0, p16_2, beq_false_of_ne e] using congrFun h i, Finset.card_univ, Fintype.card_fin,
    card_pair o] at d
   rw [show g b = g (k + C.length - 1) by simp [g, b]] at d
   exact (card_insert_le _ _).trans (by omega)
private lemma p16_bc R (h : 1 ≤ R) : ∃ P, IsInducedPath (p16_g 1) P ∧
 IsRDense (p16_g 1) R {v | v ∈ P} := ⟨[p16_Q 1], ⟨by simp, by simp, by simp, fun _ _ q =>
 (q.ne (by simp)).elim⟩, fun v => ⟨p16_Q 1, by simp,
  if b : v 0 then by
   rw [← show p16_0 v (p16_2 0) = p16_Q 1 by ext i; simp [Fin.eq_zero i, p16_0, p16_2, p16_Q, b]]
   exact ⟨.cons (p16_a7 v 0) .nil, by simp [h]⟩
  else (show v = p16_Q 1 by ext i; simpa [Fin.eq_zero i, p16_Q] using b) ▸ ⟨.nil, Nat.zero_le R⟩⟩⟩
/-- `3`-dense `Q_n` path. -/
theorem hypercube_three_dense_induced_path (n : ℕ) (hn : 1 ≤ n) :
  ∃ P : List (Fin n → Bool), IsInducedPath (hypercubeGraph n) P ∧
  IsRDense (hypercubeGraph n) 3 {v : Fin n → Bool | v ∈ P} :=
 if h : n = 1 then h ▸ p16_bc 3 (by omega)
 else let ⟨_, c, d, _⟩ := hypercube_two_dense_induced_cycle n (by omega); p16_bd c d
/-- `2`-dense `Q_{2^m}` path. -/
theorem hypercube_pow_two_two_dense_induced_path (m : ℕ) :
  ∃ P : List (Fin (2 ^ m) → Bool), IsInducedPath (hypercubeGraph (2 ^ m)) P ∧
  IsRDense (hypercubeGraph (2 ^ m)) 2 {v : Fin (2 ^ m) → Bool | v ∈ P} :=
 match m with
 | 0 => p16_bc 2 (by omega)
 | m + 1 =>
  let ⟨_, c, d, _⟩ := hypercube_pow_two_dominating_induced_cycle (m + 1) (by omega); p16_bd c d
end P16

section P18
open Finset Function SimpleGraph SplitPortalVert
private def qV (r s : ℕ) : Fin s ⊕ (Fin (2 * s + 1) ⊕ Fin (2 * s + 1) × SplitPortalVert r (2 * s)) ≃
      SplitPortalVert (r + 1) s where
  toFun | .inl i => core i | .inr (.inl j) => portal j | .inr (.inr (j, u)) => branch j u
  invFun | core i => .inl i | portal j => .inr (.inl j) | branch j u => .inr (.inr (j, u))
  left_inv | .inl _ | .inr (.inl _) | .inr (.inr (_, _)) => rfl
  right_inv | core _ | portal _ | branch _ _ => rfl
private lemma qn : ∀ (r s : ℕ), Nonempty (Fintype (SplitPortalVert r s))
  | 0, s => ⟨Fintype.ofEquiv Unit
        ⟨fun _ => leaf s, fun | leaf _ => (), fun _ => rfl, fun | leaf _ => rfl⟩⟩
  | r + 1, s =>
      let ⟨ft⟩ := qn r (2 * s)
      ⟨@Fintype.ofEquiv _ _ (@instFintypeSum _ _ inferInstance
        (@instFintypeSum _ _ inferInstance (@instFintypeProd _ _ inferInstance ft)))
        (qV r s)⟩
private lemma qc (r s : ℕ) : Finite (SplitPortalVert r s) :=
  let ⟨ft⟩ := qn r s
  @Finite.of_fintype _ ft
private def ql {r s : ℕ} (j : Fin (2 * s + 1)) :
    ∀ {u v : SplitPortalVert r (2 * s)}, (splitPortalGraph r (2 * s)).Walk u v →
      (splitPortalGraph (r + 1) s).Walk (branch j u) (branch j v)
  | _, _, .nil => .nil
  | u, _, @Walk.cons _ _ _ w _ h p =>
      have h' : (splitPortalGraph (r + 1) s).Adj (branch j u) (branch j w) := ⟨rfl, h⟩
      .cons h' (ql j p)
private lemma qq {r s : ℕ} (j : Fin (2 * s + 1)) :
    ∀ {u v : SplitPortalVert r (2 * s)} (p : (splitPortalGraph r (2 * s)).Walk u v),
      (ql j p).length = p.length
  | _, _, .nil => rfl
  | _, _, .cons _ p => congrArg Nat.succ (qq j p)
private lemma qz : ∀ (r s : ℕ) (v : SplitPortalVert r s), ∃ b,
    isSplitBoundary b = true ∧ HasGraphDistLe (splitPortalGraph r s) r v b
  | 0, s, leaf _ => ⟨leaf s, rfl, .nil, le_rfl⟩
  | _ + 1, _, core i => ⟨core i, rfl, .nil, Nat.zero_le _⟩
  | _ + 1, _, portal j => ⟨portal j, rfl, .nil, Nat.zero_le _⟩
  | r + 1, s, branch j u => by
      obtain ⟨b, hb, p, hp⟩ := qz r (2 * s) u
      have h0 : (splitPortalGraph (r + 1) s).Adj (branch j b) (portal j) := ⟨rfl, hb⟩
      refine ⟨portal j, rfl, (ql j p).append (.cons h0 .nil), ?_⟩
      rw [Walk.length_append, qq]; exact Nat.succ_le_succ hp
private lemma qp (r s : ℕ) (i₀ : Fin s) (v : SplitPortalVert (r + 1) s) :
    HasGraphDistLe (splitPortalGraph (r + 1) s) (r + 1) v (core i₀) := by
  match v with
  | core i =>
      by_cases h : i = i₀
      · exact h ▸ ⟨.nil, Nat.zero_le _⟩
      · have ha : (splitPortalGraph (r + 1) s).Adj (core i) (core i₀) := h
        exact ⟨.cons ha .nil, Nat.succ_le_succ (Nat.zero_le _)⟩
  | portal j =>
      have ha : (splitPortalGraph (r + 1) s).Adj (portal j) (core i₀) := trivial
      exact ⟨.cons ha .nil, Nat.succ_le_succ (Nat.zero_le _)⟩
  | branch j u =>
      obtain ⟨b, hb, p, hp⟩ := qz r (2 * s) u
      have ha : (splitPortalGraph (r + 1) s).Adj (branch j b) (core i₀) := hb
      refine ⟨(ql j p).append (.cons ha .nil), ?_⟩
      rw [Walk.length_append, qq]; exact Nat.succ_le_succ hp

/-- The iterated split-portal graph `G_r(s)` is finite and connected for every `r ≥ 0` and
`s ≥ 1`. -/
theorem splitPortal_finite_connected (r s : ℕ) (hs : 1 ≤ s) :
    Finite (SplitPortalVert r s) ∧ (splitPortalGraph r s).Connected := by
  refine ⟨qc r s, ?_⟩
  cases r with
  | zero =>
      refine { preconnected := fun u v => ?_, nonempty := ⟨leaf s⟩ }
      cases u
      cases v
      exact Reachable.refl _
  | succ r' =>
      refine { preconnected := fun u v => ?_, nonempty := ⟨core ⟨0, hs⟩⟩ }
      obtain ⟨pu, _⟩ := qp r' s ⟨0, hs⟩ u
      obtain ⟨pv, _⟩ := qp r' s ⟨0, hs⟩ v; exact pu.reachable.trans pv.reachable.symm
private def qm : ∀ (r s : ℕ), SplitPortalVert r s
  | 0, s => leaf s
  | r + 1, s => branch ⟨0, Nat.succ_pos _⟩ (qm r (2 * s))
private def qb : ∀ {r s : ℕ}, SplitPortalVert r s → ℕ
  | 0, _, leaf _ | _ + 1, _, core _ | _ + 1, _, portal _ => 0
  | _ + 1, _, branch _ u => qb u + 1
private lemma qH : ∀ (r s : ℕ), qb (qm r s) = r
  | 0, _ => rfl
  | r + 1, s => congrArg Nat.succ (qH r (2 * s))
private lemma qI : ∀ {r s : ℕ} {v : SplitPortalVert r s}, isSplitBoundary v = true → qb v = 0
  | 0, _, leaf _, _ | _ + 1, _, core _, _ | _ + 1, _, portal _, _ => rfl
  | _ + 1, _, branch _ _, h => Bool.noConfusion h
private lemma qO : ∀ {r s : ℕ} {u v : SplitPortalVert r s}, splitPortalAdj u v → qb u ≤ qb v + 1
  | 0, _, leaf _, leaf _, h => False.elim h
  | _ + 1, _, core _, _, _ | _ + 1, _, portal _, _, _ => Nat.zero_le _
  | _ + 1, _, branch _ _, core _, h => by simp only [qb, qI h, le_refl]
  | _ + 1, _, branch _ _, portal _, h => by simp only [qb, qI h.2, le_refl]
  | _ + 1, _, branch _ _, branch _ _, h => Nat.succ_le_succ (qO h.2)
private def q9 {r s : ℕ} : SplitPortalVert (r + 1) s → Option (Fin (2 * s + 1))
  | core _ | portal _ => none
  | branch j _ => some j
private lemma qr {r s : ℕ} {j : Fin (2 * s + 1)}
    {x y : SplitPortalVert (r + 1) s} (hx : q9 x = some j)
    (hy : q9 y ≠ some j) (hadj : splitPortalAdj x y) :
    y = portal j ∨ ∃ i : Fin s, y = core i := by
  cases x with
  | core _ | portal _ => cases hx
  | branch jx _ =>
      cases Option.some.inj hx
      cases y with
      | core i => exact Or.inr ⟨i, rfl⟩
      | portal _ => exact Or.inl (congrArg portal hadj.1)
      | branch _ _ => exact absurd (congrArg Option.some hadj.1.symm) hy
private lemma qG {r s : ℕ} (j : Fin (2 * s + 1)) :
    ∀ {x y : SplitPortalVert (r + 1) s} (p : (splitPortalGraph (r + 1) s).Walk x y),
      q9 x = some j → q9 y ≠ some j → qb x ≤ p.length
  | _, _, .nil, hx, hy => absurd hx hy
  | _, _, @Walk.cons _ _ _ z _ hadj q, hx, hy => by
      have h0 := qO hadj; simp only [Walk.length_cons]
      by_cases hz : q9 z = some j
      · have hq := qG j q hz hy; omega
      · have hdz : qb z = 0 := by
          rcases qr hx hz hadj with rfl | ⟨_, rfl⟩ <;> rfl
        omega
private lemma qL {α : Type*} (hα : Finite α) (x₀ : α) :
    Nat.card {x : α // x ≠ x₀} + 1 = Nat.card α := by
  obtain ⟨n, ⟨e⟩⟩ := @Finite.exists_equiv_fin α hα; let y₀ := e x₀
  let h1 : {y : Fin n // y ≠ y₀} ⊕ Unit ≃ Fin n :=
    { toFun := fun | .inl y => y.1 | .inr () => y₀
      invFun := fun y => if h : y = y₀ then .inr () else .inl ⟨y, h⟩
      left_inv := fun | .inl ⟨_, hy⟩ => dif_neg hy | .inr () => dif_pos rfl
      right_inv := fun y => by
        dsimp only
        by_cases h : y = y₀
        · rw [dif_pos h, h]
        · rw [dif_neg h] }
  let h2 : {x : α // x ≠ x₀} ≃ {y : Fin n // y ≠ y₀} :=
    ⟨fun x => ⟨e x.1, fun h => x.2 (e.injective h)⟩, fun y => ⟨e.symm y.1,
      fun h => y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩,
      fun x => Subtype.ext (e.symm_apply_apply x.1), fun y => Subtype.ext (e.apply_symm_apply y.1)⟩
  have h0 := (Nat.card_congr h1).trans (Nat.card_fin n)
  have hu : Nat.card Unit = 1 := Nat.card_unique; rw [Nat.card_sum, hu, ← Nat.card_congr h2] at h0
  exact h0.trans ((Nat.card_congr e).trans (Nat.card_fin n)).symm
private lemma qJ {α : Type*} (hα : Finite α) {P : α → Prop}
    {x₀ : α} (hx₀ : ¬ P x₀) : Nat.card {x : α // P x} + 1 ≤ Nat.card α := by
  let f : {x : α // P x} → {x : α // x ≠ x₀} := fun x => ⟨x.1, fun h => hx₀ (h ▸ x.2)⟩
  have hle := @Nat.card_le_card_of_injective _ _ (@Subtype.finite α hα _) f
    (fun _ _ h => Subtype.ext (congrArg (Subtype.val : {x : α // x ≠ x₀} → α) h))
  rw [← qL hα x₀]; exact Nat.add_le_add_right hle 1
private lemma qg {V : Type*} (hV : Finite V) (G : SimpleGraph V) : Finite G.ConnectedComponent :=
  @Finite.of_surjective V G.ConnectedComponent hV G.connectedComponentMk Quot.exists_rep
private def qe (r s : ℕ) : Set (SplitPortalVert (r + 1) s) :=
  {v | match v with | core _ => True | portal j => j.1 < 2 * s | branch _ _ => False}
private lemma qZ (r s : ℕ) : Nat.card (qe r s) ≤ 3 * s := by
  let f : Fin (3 * s) → qe r s := fun k =>
    if hk : k.1 < s then ⟨core ⟨k.1, hk⟩, trivial⟩
    else ⟨portal ⟨k.1 - s, by omega⟩, by change k.1 - s < 2 * s; omega⟩
  have h0 : Function.Surjective f := by
    rintro ⟨v, hv⟩; cases v with
    | core i =>
        refine ⟨⟨i.1, by omega⟩, ?_⟩
        dsimp only [f]; rw [dif_pos i.2]
    | portal j =>
        have _hj : j.1 < 2 * s := hv; have hns : ¬ s + j.1 < s := by omega
        refine ⟨⟨s + j.1, by omega⟩, ?_⟩
        dsimp only [f]; rw [dif_neg hns]
        exact Subtype.ext (congrArg portal (Fin.ext (by dsimp only; omega)))
    | branch _ _ => exact False.elim hv
  exact (@Nat.card_le_card_of_surjective _ _ inferInstance f h0).trans_eq (Nat.card_fin _)
private def qk {r s : ℕ} : ((qe r s)ᶜ : Set (SplitPortalVert (r + 1) s)) → Fin (2 * s + 1)
  | ⟨core _, h⟩ => False.elim (h trivial)
  | ⟨portal j, _⟩ | ⟨branch j _, _⟩ => j
private lemma qE {r s : ℕ} : ∀ {x y : ((qe r s)ᶜ : Set (SplitPortalVert (r + 1) s))},
      ((splitPortalGraph (r + 1) s).induce (qe r s)ᶜ).Walk x y → qk x = qk y
  | _, _, .nil => rfl
  | ⟨vx, hx⟩, _, @Walk.cons _ _ _ ⟨vy, hy⟩ _ h p => by
      refine (?_ : qk ⟨vx, hx⟩ = qk ⟨vy, hy⟩).trans (qE p)
      cases vx with
      | core _ => exact False.elim (hx trivial)
      | portal jx =>
          cases vy with
          | core _ => exact False.elim (hy trivial)
          | portal jy =>
              have _hx : ¬ jx.1 < 2 * s := hx
              have _hy : ¬ jy.1 < 2 * s := hy; exact Fin.ext (show jx.1 = jy.1 by omega)
          | branch _ _ => exact h.1
      | branch _ _ =>
          cases vy with
          | core _ => exact False.elim (hy trivial)
          | portal _ => exact h.1.symm
          | branch _ _ => exact h.1
private noncomputable def q0 (s : ℕ) : ℝ := (3 * (s : ℝ)) / (2 * (s : ℝ) + 1)
private lemma qh (s : ℕ) : (0 : ℝ) < 2 * (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
private lemma qD {s : ℕ} (hs : 1 ≤ s) : (1 : ℝ) ≤ q0 s := by
  rw [q0, le_div_iff₀ (qh s)]; linarith [Nat.one_le_cast (α := ℝ).mpr hs]
private lemma qj {s : ℕ} (hs : 1 ≤ s) : (0 : ℝ) < q0 s := lt_of_lt_of_le zero_lt_one (qD hs)
private lemma qi (s : ℕ) : (2 * (s : ℝ) + 1) * q0 s = 3 * (s : ℝ) :=
  mul_div_cancel₀ (3 * (s : ℝ)) (ne_of_gt (qh s))
private lemma qB (s : ℕ) : q0 s ≤ q0 (2 * s) := by
  rw [q0, q0, div_le_div_iff₀ (qh s) (qh (2 * s))]
  have h2 : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := (by push_cast; ring); rw [h2]
  nlinarith [Nat.cast_nonneg (α := ℝ) s]
private lemma qW (r s : ℕ) (hs : 1 ≤ s) (t : ℝ) (ht : q0 s < t) :
    ¬ IsTough (splitPortalGraph (r + 1) s) t := by
  intro htough; let G' := (splitPortalGraph (r + 1) s).induce (qe r s)ᶜ
  have h0 := qg (@Subtype.finite _ (qc (r + 1) s) _) G'
  let ψ : Fin (2 * s + 1) → G'.ConnectedComponent :=
    fun j => G'.connectedComponentMk ⟨branch j (qm r (2 * s)), id⟩
  have hle : 2 * s + 1 ≤ Nat.card G'.ConnectedComponent := by
    have hc := @Nat.card_le_card_of_injective _ _ h0 ψ
      (fun _ _ h => let ⟨p⟩ := ConnectedComponent.exact h; qE p)
    rwa [Nat.card_fin] at hc
  have h3 := htough (qe r s) (show 2 ≤ Nat.card G'.ConnectedComponent by omega)
  have hSr : (Nat.card (qe r s) : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast qZ r s
  have hcr : 2 * (s : ℝ) + 1 ≤ (Nat.card G'.ConnectedComponent : ℝ) := by exact_mod_cast hle
  have h1 := mul_lt_mul_of_pos_right ht (qh s)
  have h2 := mul_le_mul_of_nonneg_left hcr (le_of_lt (lt_trans (qj hs) ht)); linarith [qi s]
private lemma qX {r s : ℕ} (S : Set (SplitPortalVert (r + 1) s)) :
    Nat.card S = Nat.card {i : Fin s // core i ∈ S} +
      Nat.card {j : Fin (2 * s + 1) // portal j ∈ S} +
      univ.sum (fun j : Fin (2 * s + 1) =>
        Nat.card {u : SplitPortalVert r (2 * s) // branch j u ∈ S}) := by
  let e : S ≃ {i : Fin s // core i ∈ S} ⊕ ({j : Fin (2 * s + 1) // portal j ∈ S} ⊕
      Σ j : Fin (2 * s + 1), {u : SplitPortalVert r (2 * s) // branch j u ∈ S}) :=
    { toFun := fun
        | ⟨core i, h⟩ => .inl ⟨i, h⟩
        | ⟨portal j, h⟩ => .inr (.inl ⟨j, h⟩)
        | ⟨branch j u, h⟩ => .inr (.inr ⟨j, ⟨u, h⟩⟩)
      invFun := fun
        | .inl ⟨i, h⟩ => ⟨core i, h⟩
        | .inr (.inl ⟨j, h⟩) => ⟨portal j, h⟩
        | .inr (.inr ⟨j, ⟨u, h⟩⟩) => ⟨branch j u, h⟩
      left_inv := fun | ⟨core _, _⟩ | ⟨portal _, _⟩ | ⟨branch _ _, _⟩ => rfl
      right_inv := fun | .inl ⟨_, _⟩ | .inr (.inl ⟨_, _⟩) | .inr (.inr ⟨_, ⟨_, _⟩⟩) => rfl }
  have hfB : ∀ j : Fin (2 * s + 1), Finite {u : SplitPortalVert r (2 * s) // branch j u ∈ S} :=
    fun _ => @Subtype.finite _ (qc r (2 * s)) _
  have h0 := @Finite.instSigma _ _ inferInstance hfB
  have hfR := @Finite.instSum {j : Fin (2 * s + 1) // portal j ∈ S} _ inferInstance h0
  rw [Nat.card_congr e, @Nat.card_sum _ _ inferInstance hfR, @Nat.card_sum _ _ inferInstance h0,
    @Nat.card_sigma _ _ inferInstance hfB, add_assoc]
private lemma qK {n : ℕ} {P : Fin n → Prop} (h : ∀ i, P i) : Nat.card {i : Fin n // P i} = n :=
  (Nat.card_congr ⟨Subtype.val, fun i => ⟨i, h i⟩, fun _ => rfl, fun _ => rfl⟩).trans
    (Nat.card_fin n)
private lemma qA {r s : ℕ}
    (hIH : r = 0 ∨ IsTough (splitPortalGraph r (2 * s)) (q0 (2 * s)))
    (T : Set (SplitPortalVert r (2 * s)))
    (hk : 2 ≤ Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent) :
    q0 s * (Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent : ℝ) ≤
      (Nat.card T : ℝ) := by
  rcases hIH with rfl | htough
  · let CC := ((splitPortalGraph 0 (2 * s)).induce Tᶜ).ConnectedComponent
    have h2 : ∀ c₁ c₂ : CC, c₁ = c₂ := fun c₁ c₂ => by
      obtain ⟨⟨v₁, _⟩, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨⟨v₂, _⟩, rfl⟩ := Quot.exists_rep c₂; cases v₁
      cases v₂
      rfl
    change 2 ≤ Nat.card CC at hk
    by_cases hne : Nonempty CC
    · obtain ⟨c₀⟩ := hne
      have h1 : Nat.card CC = 1 :=
        (Nat.card_congr ⟨fun _ => (), fun _ => c₀, fun c => h2 c₀ c, fun _ => rfl⟩).trans
          Nat.card_unique
      omega
    · have h0 : Nat.card CC = 0 := @Nat.card_of_isEmpty _ ⟨fun c => hne ⟨c⟩⟩; omega
  · exact le_trans (mul_le_mul_of_nonneg_right (qB s) (Nat.cast_nonneg _))
      (htough T hk)
private lemma qM {r s : ℕ} (hs : 1 ≤ s)
    (hIH : r = 0 ∨ IsTough (splitPortalGraph r (2 * s)) (q0 (2 * s)))
    (T : Set (SplitPortalVert r (2 * s))) :
    q0 s * (Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent : ℝ) ≤
      (Nat.card T : ℝ) + q0 s := by
  set k := Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent
  by_cases hk : 2 ≤ k
  · linarith [qA hIH T hk, qj hs]
  · have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    linarith [mul_le_mul_of_nonneg_left hk1 (le_of_lt (qj hs)),
      Nat.cast_nonneg (α := ℝ) (Nat.card T)]
private lemma qT {r s : ℕ} (T : Set (SplitPortalVert (r + 1) s))
    (hno : ¬ ∃ u, isSplitBoundary u = true ∧ u ∉ T) : 3 * s + 1 ≤ Nat.card T := by
  let f : Fin (3 * s + 1) → T := fun x =>
    if hx : x.1 < s then ⟨core ⟨x.1, hx⟩, by by_contra h; exact hno ⟨_, rfl, h⟩⟩
    else ⟨portal ⟨x.1 - s, by omega⟩, by by_contra h; exact hno ⟨_, rfl, h⟩⟩
  have h0 : Injective f := fun x₁ x₂ h => by
    dsimp only [f] at h
    by_cases h1 : x₁.1 < s <;> by_cases h2 : x₂.1 < s
    · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, core.injEq, Fin.mk.injEq] at h
      exact Fin.ext h
    · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, reduceCtorEq] at h
    · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, reduceCtorEq] at h
    · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq, portal.injEq, Fin.mk.injEq] at h
      exact Fin.ext (by omega)
  have hc := @Nat.card_le_card_of_injective _ _ (@Subtype.finite _ (qc (r + 1) s) _) f h0
  rwa [Nat.card_fin] at hc
private lemma qY {r s : ℕ} (hs : 1 ≤ s)
    (hIH : r = 0 ∨ IsTough (splitPortalGraph r (2 * s)) (q0 (2 * s)))
    (T : Set (SplitPortalVert r (2 * s))) (hno : ¬ ∃ u, isSplitBoundary u = true ∧ u ∉ T)
    (hk : 1 ≤ Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent) :
    q0 s * (Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent : ℝ) +
      q0 s ≤ (Nat.card T : ℝ) := by
  cases r with
  | zero =>
      have h3 : IsEmpty ((splitPortalGraph 0 (2 * s)).induce Tᶜ).ConnectedComponent :=
        ⟨fun c => by obtain ⟨⟨v, hv⟩, _⟩ := Quot.exists_rep c; cases v; exact hno ⟨_, rfl, hv⟩⟩
      have h0 := @Nat.card_of_isEmpty _ h3; omega
  | succ r' =>
      set k := Nat.card ((splitPortalGraph (r' + 1) (2 * s)).induce Tᶜ).ConnectedComponent
      by_cases hkle : k ≤ 4 * s + 1
      · have h1 : 6 * s + 1 ≤ Nat.card T := by have := qT T hno; omega
        have hcr : 6 * (s : ℝ) + 1 ≤ (Nat.card T : ℝ) := by exact_mod_cast h1
        have hkr : (k : ℝ) ≤ 4 * (s : ℝ) + 1 := by exact_mod_cast hkle
        linarith [mul_le_mul_of_nonneg_left hkr (le_of_lt (qj hs)), qi s]
      · have ht := hIH.resolve_left (Nat.succ_ne_zero r')
        have h2 : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
        have hd2 := qi (2 * s); rw [h2] at hd2
        have hkr : 4 * (s : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show 4 * s + 1 ≤ k by omega)
        have hm := mul_le_mul_of_nonneg_right hkr (sub_nonneg.mpr (qB s))
        linarith [ht T (by omega), qi s]
private def qa {r s : ℕ} (S : Set (SplitPortalVert (r + 1) s)) (j : Fin (2 * s + 1)) :
    ((splitPortalGraph r (2 * s)).induce {u | branch j u ∈ S}ᶜ).ConnectedComponent →
      ((splitPortalGraph (r + 1) s).induce Sᶜ).ConnectedComponent :=
  Quot.lift
    (fun x => ((splitPortalGraph (r + 1) s).induce Sᶜ).connectedComponentMk ⟨branch j x.1, x.2⟩)
    (fun _ _ h => ConnectedComponent.sound <| by
      obtain ⟨p⟩ := h; induction p with
      | nil => exact Reachable.refl _
      | @cons u w _ hadj _ ih =>
          have ha : ((splitPortalGraph (r + 1) s).induce Sᶜ).Adj
            ⟨branch j u.1, u.2⟩ ⟨branch j w.1, w.2⟩ := ⟨rfl, hadj⟩
          exact ha.reachable.trans ih)
private lemma qP {r s : ℕ} (S : Set (SplitPortalVert (r + 1) s))
    (K₀ : ((splitPortalGraph (r + 1) s).induce Sᶜ).ConnectedComponent)
    (hcore : ∀ i (hi : core i ∉ S),
      ((splitPortalGraph (r + 1) s).induce Sᶜ).connectedComponentMk ⟨core i, hi⟩ = K₀)
    (hport : ∀ j (hj : portal j ∉ S),
      ((splitPortalGraph (r + 1) s).induce Sᶜ).connectedComponentMk ⟨portal j, hj⟩ = K₀) :
    Nat.card ((splitPortalGraph (r + 1) s).induce Sᶜ).ConnectedComponent ≤
      1 + univ.sum (fun j : Fin (2 * s + 1) => Nat.card {L // qa S j L ≠ K₀}) := by
  let G' := (splitPortalGraph (r + 1) s).induce Sᶜ
  have hfG := qg (@Subtype.finite _ (qc (r + 1) s) _) G'
  have hfE : ∀ j : Fin (2 * s + 1), Finite {L // qa S j L ≠ K₀} := fun _ =>
    @Subtype.finite _ (qg (@Subtype.finite _ (qc r (2 * s)) _) _) _
  let F : (Σ j, {L // qa S j L ≠ K₀}) → {K : G'.ConnectedComponent // K ≠ K₀} :=
    fun x => ⟨qa S x.1 x.2.1, x.2.2⟩
  have h0 : Function.Surjective F := fun ⟨K, hK⟩ => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep K; cases v with
    | core i => exact absurd (hcore i hv) hK
    | portal j => exact absurd (hport j hv) hK
    | branch j u =>
        exact ⟨⟨j, ⟨((splitPortalGraph r (2 * s)).induce
          {w | branch j w ∈ S}ᶜ).connectedComponentMk ⟨u, hv⟩, hK⟩⟩, rfl⟩
  have hc := @Nat.card_le_card_of_surjective _ _ (@Finite.instSigma _ _ inferInstance hfE) F h0
  rw [@Nat.card_sigma _ _ inferInstance hfE] at hc; rw [← qL hfG K₀, add_comm 1]
  exact Nat.add_le_add_right hc 1
private lemma qo {r s : ℕ} (hs : 1 ≤ s)
    (hIH : r = 0 ∨ IsTough (splitPortalGraph r (2 * s)) (q0 (2 * s)))
    (S : Set (SplitPortalVert (r + 1) s))
    (K₀ : ((splitPortalGraph (r + 1) s).induce Sᶜ).ConnectedComponent) (j : Fin (2 * s + 1))
    (hatt : ∀ u (hu : branch j u ∉ S), isSplitBoundary u = true →
      qa S j (((splitPortalGraph r (2 * s)).induce
        {w | branch j w ∈ S}ᶜ).connectedComponentMk ⟨u, hu⟩) = K₀) :
    (1 ≤ Nat.card {L // qa S j L ≠ K₀} → q0 s * (Nat.card {L // qa S j L ≠ K₀} : ℝ) + q0 s ≤
        (Nat.card {u : SplitPortalVert r (2 * s) // branch j u ∈ S} : ℝ)) ∧
      q0 s * (Nat.card {L // qa S j L ≠ K₀} : ℝ) ≤
        (Nat.card {u : SplitPortalVert r (2 * s) // branch j u ∈ S} : ℝ) := by
  let T : Set (SplitPortalVert r (2 * s)) := {u | branch j u ∈ S}
  let H' := (splitPortalGraph r (2 * s)).induce Tᶜ
  have hfH := qg (@Subtype.finite _ (qc r (2 * s)) _) H'; set e := Nat.card {L // qa S j L ≠ K₀}
  set k := Nat.card H'.ConnectedComponent
  have htp := qj hs; have h0 : 1 ≤ e → q0 s * (e : ℝ) + q0 s ≤
      (Nat.card {u : SplitPortalVert r (2 * s) // branch j u ∈ S} : ℝ) := fun he => by
    by_cases hbd : ∃ u, isSplitBoundary u = true ∧ u ∉ T
    · obtain ⟨u₀, hbu₀, hu₀⟩ := hbd; have hek : e + 1 ≤ k := qJ hfH (not_not.mpr (hatt u₀ hu₀ hbu₀))
      have hge : q0 s * (k : ℝ) ≤
          (Nat.card {u : SplitPortalVert r (2 * s) // branch j u ∈ S} : ℝ) :=
        qA hIH T (show 2 ≤ k by omega)
      have her : (e : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hek
      linarith [mul_le_mul_of_nonneg_left her (le_of_lt htp)]
    · have hek : e ≤ k := @Nat.card_le_card_of_injective _ _ hfH Subtype.val Subtype.val_injective
      have hge : q0 s * (k : ℝ) + q0 s ≤
          (Nat.card {u : SplitPortalVert r (2 * s) // branch j u ∈ S} : ℝ) :=
        qY hs hIH T hbd (show 1 ≤ k by omega)
      have her : (e : ℝ) ≤ (k : ℝ) := by exact_mod_cast hek
      linarith [mul_le_mul_of_nonneg_left her (le_of_lt htp)]
  refine ⟨h0, ?_⟩
  by_cases he : 1 ≤ e
  · linarith [h0 he]
  · rw [show e = 0 by omega, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
private lemma qQ {c m : ℕ} {t : ℝ} (ht : 0 < t) (h : c ≤ 1 + m) :
    t * (c : ℝ) ≤ t * (1 + (m : ℝ)) := by
  have hr : (c : ℝ) ≤ ((1 + m : ℕ) : ℝ) := Nat.cast_le.mpr h; rw [Nat.cast_add, Nat.cast_one] at hr
  exact mul_le_mul_of_nonneg_left hr (le_of_lt ht)
private lemma qC (r s : ℕ) (hs : 1 ≤ s)
    (hIH : r = 0 ∨ IsTough (splitPortalGraph r (2 * s)) (q0 (2 * s))) :
    IsTough (splitPortalGraph (r + 1) s) (q0 s) := by
  intro S hc; let G' := (splitPortalGraph (r + 1) s).induce Sᶜ
  let b : Fin (2 * s + 1) → ℕ := fun j => Nat.card {u : SplitPortalVert r (2 * s) // branch j u ∈ S}
  have htp := qj hs; have hS := qX S
  by_cases hexCore : ∃ i₀ : Fin s, core i₀ ∉ S
  · obtain ⟨i₀, hi₀⟩ := hexCore
    let K₀ : G'.ConnectedComponent := G'.connectedComponentMk ⟨core i₀, hi₀⟩
    have h3 : ∀ i (hi : core i ∉ S), G'.connectedComponentMk ⟨core i, hi⟩ = K₀ := fun i _ => by
      by_cases h : i = i₀
      · subst h; rfl
      · exact ConnectedComponent.sound (Adj.reachable h)
    have hport : ∀ j (hj : portal j ∉ S), G'.connectedComponentMk ⟨portal j, hj⟩ = K₀ :=
      fun _ _ => ConnectedComponent.sound (Adj.reachable trivial)
    let e : Fin (2 * s + 1) → ℕ := fun j => Nat.card {L // qa S j L ≠ K₀}
    have hcle : Nat.card G'.ConnectedComponent ≤ 1 + univ.sum e := qP S K₀ h3 hport
    have h4 : ∀ j u (hu : branch j u ∉ S), isSplitBoundary u = true →
        qa S j (((splitPortalGraph r (2 * s)).induce
          {w | branch j w ∈ S}ᶜ).connectedComponentMk ⟨u, hu⟩) = K₀ :=
      fun _ _ _ hbu => ConnectedComponent.sound (Adj.reachable hbu)
    have hc' : 2 ≤ Nat.card G'.ConnectedComponent := hc
    obtain ⟨j₀, hj₀m, hj₀p⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show univ.sum e ≠ 0 by omega)
    have h8 := (qo hs hIH S K₀ j₀ (h4 j₀)).1 (Nat.pos_iff_ne_zero.mpr hj₀p)
    have u1 : (univ.erase j₀).sum (fun j => q0 s * (e j : ℝ)) ≤
        (univ.erase j₀).sum (fun j => (b j : ℝ)) :=
      sum_le_sum (fun j _ => (qo hs hIH S K₀ j (h4 j)).2)
    have u2 : q0 s * (e j₀ : ℝ) + (univ.erase j₀).sum (fun j => q0 s * (e j : ℝ)) =
        q0 s * ((univ.sum e : ℕ) : ℝ) := by
      rw [add_sum_erase univ (fun j => q0 s * (e j : ℝ)) hj₀m, ← mul_sum, Nat.cast_sum]
    have u3 : (b j₀ : ℝ) + (univ.erase j₀).sum (fun j => (b j : ℝ)) = ((univ.sum b : ℕ) : ℝ) := by
      rw [add_sum_erase univ (fun j => (b j : ℝ)) hj₀m, Nat.cast_sum]
    have hbS : ((univ.sum b : ℕ) : ℝ) ≤ (Nat.card S : ℝ) := by
      change Nat.card S = _ + _ + univ.sum b at hS; exact Nat.cast_le.mpr (by omega)
    linarith [qQ htp hcle]
  · have h0 : ∀ i : Fin s, core i ∈ S := fun i => by by_contra hi; exact hexCore ⟨i, hi⟩
    have h1 := qK h0
    by_cases hexPort : ∃ j₀ : Fin (2 * s + 1), portal j₀ ∉ S
    · obtain ⟨j₀, hj₀⟩ := hexPort
      let K₀ : G'.ConnectedComponent := G'.connectedComponentMk ⟨portal j₀, hj₀⟩
      have hport : ∀ j (hj : portal j ∉ S),
          G'.connectedComponentMk ⟨portal j, hj⟩ = K₀ := fun j _ => by
        by_cases h : j = j₀
        · subst h; rfl
        · exact ConnectedComponent.sound (Adj.reachable h)
      let e : Fin (2 * s + 1) → ℕ := fun j => Nat.card {L // qa S j L ≠ K₀}
      have hcle := qP S K₀ (fun i hi => absurd (h0 i) hi) hport
      let ind : Fin (2 * s + 1) → ℕ := fun j => Nat.card (PLift (portal j ∈ S))
      set q := Nat.card {j : Fin (2 * s + 1) // portal j ∈ S}
      let eqP : {j : Fin (2 * s + 1) // portal j ∈ S} ≃ Σ j, PLift (portal j ∈ S) :=
        ⟨fun x => ⟨x.1, .up x.2⟩, fun y => ⟨y.1, y.2.down⟩, fun _ => rfl, fun _ => rfl⟩
      have h5 : q = univ.sum ind := (Nat.card_congr eqP).trans Nat.card_sigma
      have h9 : (q : ℝ) ≤ 2 * (s : ℝ) := by
        have hlt := qJ
          (P := fun j : Fin (2 * s + 1) => portal j ∈ S) inferInstance hj₀
        rw [Nat.card_fin] at hlt; exact_mod_cast (show q ≤ 2 * s by omega)
      have u0 : ∀ j : Fin (2 * s + 1),
          q0 s * (e j : ℝ) ≤ (b j : ℝ) + (ind j : ℝ) + (ind j : ℝ) * (q0 s - 1) := by
        intro j
        by_cases hpj : portal j ∈ S
        · have hi1 : ind j = 1 :=
            (Nat.card_congr ⟨fun _ => (), fun _ => .up hpj, fun _ => rfl, fun _ => rfl⟩).trans
              Nat.card_unique
          rw [hi1, Nat.cast_one]; let T : Set (SplitPortalVert r (2 * s)) := {u | branch j u ∈ S}
          have hfH := qg (@Subtype.finite _ (qc r (2 * s)) _)
            ((splitPortalGraph r (2 * s)).induce Tᶜ)
          have hek : (e j : ℝ) ≤
              (Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent : ℝ) :=
            Nat.cast_le.mpr (@Nat.card_le_card_of_injective _ _ hfH Subtype.val
              Subtype.val_injective)
          have hba : q0 s *
              (Nat.card ((splitPortalGraph r (2 * s)).induce Tᶜ).ConnectedComponent : ℝ) ≤
              (b j : ℝ) + q0 s := qM hs hIH T
          linarith [mul_le_mul_of_nonneg_left hek (le_of_lt htp)]
        · have hi0 : ind j = 0 := @Nat.card_of_isEmpty _ ⟨fun x => hpj x.down⟩
          rw [hi0, Nat.cast_zero, zero_mul, add_zero, add_zero]
          refine (qo hs hIH S K₀ j (fun u hu hbu => ?_)).2
          have ha : G'.Adj ⟨branch j u, hu⟩ ⟨portal j, hpj⟩ := ⟨rfl, hbu⟩
          exact (ConnectedComponent.sound ha.reachable).trans (hport j hpj)
      have hsumPer := sum_le_sum (s := univ) (fun j _ => u0 j)
      rw [← mul_sum, ← Nat.cast_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, ← Nat.cast_sum,
        ← Nat.cast_sum, ← h5] at hsumPer
      have hSr : (Nat.card S : ℝ) = (s : ℝ) + (q : ℝ) + ((univ.sum b : ℕ) : ℝ) := by
        change Nat.card S = _ + q + univ.sum b at hS; rw [hS, h1, Nat.cast_add, Nat.cast_add]
      have hsl := mul_le_mul_of_nonneg_right h9 (sub_nonneg.mpr (qD hs))
      linarith [qQ htp hcle, qi s]
    · have h2 : ∀ j : Fin (2 * s + 1), portal j ∈ S := fun j => by
        by_contra hj; exact hexPort ⟨j, hj⟩
      let CCj : Fin (2 * s + 1) → Type :=
        fun j => ((splitPortalGraph r (2 * s)).induce {u | branch j u ∈ S}ᶜ).ConnectedComponent
      let k : Fin (2 * s + 1) → ℕ := fun j => Nat.card (CCj j)
      have h6 : ∀ j, Finite (CCj j) := fun _ => qg (@Subtype.finite _ (qc r (2 * s)) _) _
      let F : (Σ j, CCj j) → G'.ConnectedComponent := fun x => qa S x.1 x.2
      have h7 : Function.Surjective F := fun K => by
        obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep K; cases v with
        | core i => exact absurd (h0 i) hv
        | portal j => exact absurd (h2 j) hv
        | branch j u => exact ⟨⟨j, ((splitPortalGraph r (2 * s)).induce
            {w | branch j w ∈ S}ᶜ).connectedComponentMk ⟨u, hv⟩⟩, rfl⟩
      have hcle : Nat.card G'.ConnectedComponent ≤ univ.sum k := by
        have hc0 := @Nat.card_le_card_of_surjective _ _
          (@Finite.instSigma _ _ inferInstance h6) F h7
        rwa [@Nat.card_sigma _ _ inferInstance h6] at hc0
      have hsumPer : univ.sum (fun j : Fin (2 * s + 1) => q0 s * (k j : ℝ)) ≤
          univ.sum (fun j : Fin (2 * s + 1) => (b j : ℝ) + q0 s) :=
        sum_le_sum (fun j _ => qM hs hIH {u | branch j u ∈ S})
      rw [← mul_sum, ← Nat.cast_sum, sum_add_distrib, ← Nat.cast_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsumPer
      have h2s : ((2 * s + 1 : ℕ) : ℝ) = 2 * (s : ℝ) + 1 := by push_cast; ring
      rw [h2s, qi] at hsumPer
      have u4 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hcle) (le_of_lt htp)
      have hSr : (Nat.card S : ℝ) = 3 * (s : ℝ) + 1 + ((univ.sum b : ℕ) : ℝ) := by
        change Nat.card S = _ + _ + univ.sum b at hS; rw [hS, h1, qK h2]; push_cast; ring
      linarith
private lemma qF : ∀ (m s : ℕ), 1 ≤ s → IsTough (splitPortalGraph (m + 1) s) (q0 s)
  | 0, s, hs => qC 0 s hs (Or.inl rfl)
  | m + 1, s, hs => qC (m + 1) s hs (Or.inr (qF m (2 * s) (by omega)))

/-- The iterated split-portal graph `G_r(s)` (`r, s ≥ 1`) has exact Chvatal toughness
`3s / (2s + 1)`: it is `(3s / (2s + 1))`-tough and fails to be `t`-tough for every
`t > 3s / (2s + 1)`. -/
theorem splitPortal_exact_toughness (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsTough (splitPortalGraph r s) ((3 * (s : ℝ)) / (2 * (s : ℝ) + 1)) ∧
      ∀ t : ℝ, (3 * (s : ℝ)) / (2 * (s : ℝ) + 1) < t → ¬ IsTough (splitPortalGraph r s) t := by
  cases r with
  | zero => omega
  | succ m => exact ⟨qF m s hs, qW m s hs⟩
private lemma qt (P : ℕ → Prop) : ∀ n : ℕ, P n → ∃ m ≤ n, P m ∧ ∀ t < m, ¬ P t
  | 0, h0 => ⟨0, le_rfl, h0, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
      by_cases h : ∃ k ≤ n, P k
      · obtain ⟨k, hkn, hk⟩ := h; obtain ⟨m, hmk, hm, hmin⟩ := qt P k hk
        exact ⟨m, Nat.le_trans hmk (Nat.le_succ_of_le hkn), hm, hmin⟩
      · exact ⟨n + 1, le_rfl, hn, fun t ht hPt => h ⟨t, Nat.lt_succ_iff.mp ht, hPt⟩⟩
private def qf {L : ℕ} (hL : 0 < L) (k : Fin L) : Fin L := ⟨(k.1 + 1) % L, Nat.mod_lt _ hL⟩
private def qd {L : ℕ} (hL : 0 < L) (k : Fin L) : Fin L := ⟨(k.1 + L - 1) % L, Nat.mod_lt _ hL⟩
private def q8 {L : ℕ} (hL : 0 < L) (k : Fin L) (t : ℕ) : Fin L := ⟨(k.1 + t) % L, Nat.mod_lt _ hL⟩
private lemma qu {L : ℕ} (hL : 0 < L) (k x : Fin L) : q8 hL k ((x.1 + L - k.1) % L) = x :=
  Fin.ext <| by
    dsimp only [q8]
    rw [Nat.add_mod_mod, show k.1 + (x.1 + L - k.1) = x.1 + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt x.2]
private lemma qN {x L : ℕ} (h : x < 2 * L) : x % L = if x < L then x else x - L := by
  by_cases hx : x < L
  · rw [if_pos hx, Nat.mod_eq_of_lt hx]
  · rw [if_neg hx, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
private lemma qR {s : ℕ} (hs : 1 ≤ s) (j : Fin (2 * s + 1)) :
    ∃ j₁ j₂ : Fin (2 * s + 1), j₁ ≠ j ∧ j₂ ≠ j ∧ j₁ ≠ j₂ := by
  have mk : ∀ (a b : ℕ) (ha : a < 2 * s + 1) (hb : b < 2 * s + 1),
      a ≠ j.1 → b ≠ j.1 → a ≠ b → ∃ j₁ j₂ : Fin (2 * s + 1), j₁ ≠ j ∧ j₂ ≠ j ∧ j₁ ≠ j₂ :=
    fun a b ha hb h1 h2 h3 => ⟨⟨a, ha⟩, ⟨b, hb⟩, fun e => h1 (congrArg Fin.val e),
      fun e => h2 (congrArg Fin.val e), fun e => h3 (congrArg Fin.val e)⟩
  by_cases h0 : j.1 = 0
  · exact mk 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases h1 : j.1 = 1
    · exact mk 0 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact mk 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
private lemma qU {r s : ℕ} (hs : 1 ≤ s)
    {C : List (SplitPortalVert (r + 1) s)} (hC : IsSimpleCycle (splitPortalGraph (r + 1) s) C) :
    ∃ j : Fin (2 * s + 1), ∀ v ∈ C, q9 v ≠ some j := by
  rcases hC with ⟨hL3, hnodup, hadj⟩
  have hL : 0 < C.length := by omega
  have h3 : Injective C.get := List.nodup_iff_injective_get.mp hnodup; by_contra hall
  have h5 : ∀ j : Fin (2 * s + 1), ∃ k : Fin C.length, q9 (C.get k) = some j := by
    intro j; by_contra hno
    exact hall ⟨j, fun v hv hbv => let ⟨k, hk⟩ := List.mem_iff_get.mp hv; hno ⟨k, hk ▸ hbv⟩⟩
  have h6 : ∀ j : Fin (2 * s + 1), ∃ p : Fin s × Bool, ∃ k : Fin C.length, C.get k = core p.1 ∧
        q9 (C.get (if p.2 then qf hL k else qd hL k)) = some j := by
    intro j; obtain ⟨k₀, hk₀⟩ := h5 j
    obtain ⟨j₁, j₂, hj₁, hj₂, hj₁₂⟩ := qR hs j; obtain ⟨k₁, hk₁⟩ := h5 j₁; obtain ⟨k₂, hk₂⟩ := h5 j₂
    let t₁ := (k₁.1 + C.length - k₀.1) % C.length
    have ht₁L : t₁ < C.length := Nat.mod_lt _ hL; have hst₁ : q8 hL k₀ t₁ = k₁ := qu hL k₀ k₁
    have hnt₁ : q9 (C.get (q8 hL k₀ t₁)) ≠ some j := by
      rw [hst₁, hk₁]; exact fun h => hj₁ (Option.some.inj h)
    obtain ⟨m₁, hm₁le, hm₁ne, hm₁min⟩ := qt (fun m => q9 (C.get (q8 hL k₀ m)) ≠ some j) t₁ hnt₁
    have hm₁pos : 1 ≤ m₁ := by
      by_contra h0
      rw [show m₁ = 0 by omega, show q8 hL k₀ 0 = k₀ from Fin.ext (Nat.mod_eq_of_lt k₀.2)] at hm₁ne
      exact hm₁ne hk₀
    have hm₁L : m₁ < C.length := Nat.lt_of_le_of_lt hm₁le ht₁L
    have h7 : q9 (C.get (q8 hL k₀ (C.length - (C.length - t₁)))) ≠ some j :=
      by rwa [show C.length - (C.length - t₁) = t₁ by omega]
    obtain ⟨m₂, hm₂le, hm₂ne, hm₂min⟩ := qt
      (fun m => q9 (C.get (q8 hL k₀ (C.length - m))) ≠ some j)
      (C.length - t₁) h7
    have hm₂pos : 1 ≤ m₂ := by
      by_contra h0
      rw [show m₂ = 0 by omega, Nat.sub_zero, show q8 hL k₀ C.length = k₀ from
        Fin.ext (by dsimp only [q8]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k₀.2])]
        at hm₂ne
      exact hm₂ne hk₀
    have hm₂L : m₂ < C.length := by omega
    have u1 : m₁ + m₂ ≤ C.length := by by_contra hgt; exact hm₁min (C.length - m₂) (by omega) hm₂ne
    have u2 : m₁ + m₂ < C.length := by
      by_contra hge
      have h4 : ∀ t < C.length, q9 (C.get (q8 hL k₀ t)) ≠ some j → t = m₁ := fun t ht hnt => by
        by_cases hlt : t < m₁
        · exact absurd hnt (hm₁min t hlt)
        · by_cases hgt : m₁ < t
          · rw [← show C.length - (C.length - t) = t by omega] at hnt
            exact absurd hnt (hm₂min (C.length - t) (by omega))
          · omega
      let t₂ := (k₂.1 + C.length - k₀.1) % C.length; have hst₂ : q8 hL k₀ t₂ = k₂ := qu hL k₀ k₂
      have hnt₂ : q9 (C.get (q8 hL k₀ t₂)) ≠ some j := by
        rw [hst₂, hk₂]; exact fun h => hj₂ (Option.some.inj h)
      have u3 : k₁ = k₂ := by
        rw [← hst₁, ← hst₂, (h4 t₁ ht₁L hnt₁).trans (h4 t₂ (Nat.mod_lt _ hL) hnt₂).symm]
      rw [u3, hk₂] at hk₁; exact hj₁₂ (Option.some.inj hk₁.symm)
    let a' := q8 hL k₀ m₁; let b' := q8 hL k₀ (C.length - m₂)
    have hab : a' ≠ b' := fun h => by
      have hv : (k₀.1 + m₁) % C.length = (k₀.1 + (C.length - m₂)) % C.length := congrArg Fin.val h
      rw [qN (by omega), qN (by omega)] at hv; split_ifs at hv <;> omega
    have h8 : qd hL a' = q8 hL k₀ (m₁ - 1) := Fin.ext <| by
      dsimp only [qd, q8, a']
      rw [show (k₀.1 + m₁) % C.length + C.length - 1 =
          (k₀.1 + m₁) % C.length + (C.length - 1) by omega, Nat.mod_add_mod,
        show k₀.1 + m₁ + (C.length - 1) = k₀.1 + (m₁ - 1) + C.length by omega, Nat.add_mod_right]
    have h1 : q9 (C.get (qd hL a')) = some j := by
      rw [h8]; exact not_not.mp (hm₁min (m₁ - 1) (by omega))
    have h9 : splitPortalAdj (C.get (qd hL a')) (C.get a') := by
      have h := hadj (qd hL a')
      have hsp : qf hL (qd hL a') = a' := Fin.ext <| by
        dsimp only [qf, qd]
        rw [Nat.mod_add_mod, show a'.1 + C.length - 1 + 1 = a'.1 + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt a'.2]
      change splitPortalAdj _ (C.get (qf hL (qd hL a'))) at h; rwa [hsp] at h
    have u0 : qf hL b' = q8 hL k₀ (C.length - (m₂ - 1)) := Fin.ext <| by
      dsimp only [qf, q8, b']
      rw [Nat.mod_add_mod,
        show k₀.1 + (C.length - m₂) + 1 = k₀.1 + (C.length - (m₂ - 1)) by omega]
    have h2 : q9 (C.get (qf hL b')) = some j := by
      rw [u0]; exact not_not.mp (hm₂min (m₂ - 1) (by omega))
    rcases qr h1 hm₁ne h9 with hpA | ⟨i, hi⟩
    · rcases qr h2 hm₂ne ((splitPortalGraph _ s).adj_symm (hadj b')) with
        hpB | ⟨i, hi⟩
      · exact False.elim (hab (h3 (hpA.trans hpB.symm)))
      · exact ⟨(i, true), b', hi, h2⟩
    · exact ⟨(i, false), a', hi, h1⟩
  choose φ hφ using h6
  have u4 : Injective φ := fun j₁ j₂ heq => by
    obtain ⟨k₁, hk₁, hb₁⟩ := hφ j₁; obtain ⟨k₂, hk₂, hb₂⟩ := hφ j₂; rw [heq] at hk₁ hb₁
    rw [h3 (hk₁.trans hk₂.symm), hb₂] at hb₁; exact Option.some.inj hb₁.symm
  have hc := Fintype.card_le_of_injective φ u4
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc; omega
private lemma qS (r s : ℕ) (hs : 1 ≤ s) :
    ∃ C : List (SplitPortalVert (r + 1) s), IsSimpleCycle (splitPortalGraph (r + 1) s) C ∧
      IsRDense (splitPortalGraph (r + 1) s) (r + 1) {v | v ∈ C} := by
  let c₀ : SplitPortalVert (r + 1) s := core ⟨0, hs⟩
  let p₀ : SplitPortalVert (r + 1) s := portal ⟨0, by omega⟩
  let p₁ : SplitPortalVert (r + 1) s := portal ⟨1, by omega⟩
  refine ⟨[c₀, p₀, p₁], ⟨le_rfl, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr
    ⟨?_, List.nodup_singleton _⟩⟩, ?_⟩, fun v => ⟨c₀, List.mem_cons_self, qp r s ⟨0, hs⟩ v⟩⟩
  · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · change core _ = portal _ at h; cases h
    · change core _ = portal _ at h; cases h
  · exact fun h => Nat.zero_ne_one (congrArg Fin.val (portal.inj (List.mem_singleton.mp h)))
  · intro ⟨idx, hidx⟩
    match idx with
    | 0 => exact trivial
    | 1 => exact fun h => Nat.zero_ne_one (congrArg Fin.val h)
    | 2 =>
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mod_self,
          List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero]
        exact trivial
    | _ + 3 =>
        simp only [List.length_cons, List.length_nil] at hidx; omega

/-- The iterated split-portal graph `G_r(s)` (`r, s ≥ 1`) has exact minimum simple-cycle
covering radius `r`: it contains an `r`-dense simple cycle and no `(r - 1)`-dense simple
cycle. -/
theorem splitPortal_exact_cycle_radius (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (∃ C : List (SplitPortalVert r s), IsSimpleCycle (splitPortalGraph r s) C ∧
        IsRDense (splitPortalGraph r s) r {v : SplitPortalVert r s | v ∈ C}) ∧
      ¬ ∃ C : List (SplitPortalVert r s), IsSimpleCycle (splitPortalGraph r s) C ∧
          IsRDense (splitPortalGraph r s) (r - 1) {v : SplitPortalVert r s | v ∈ C} := by
  cases r with
  | zero => omega
  | succ m =>
      refine ⟨qS m s hs, fun ⟨C, hC, hdense⟩ => ?_⟩
      obtain ⟨j, hmiss⟩ := qU hs hC; let w : SplitPortalVert (m + 1) s := branch j (qm m (2 * s))
      obtain ⟨u, hu, p, hp⟩ := hdense w; have hlen := qG j p rfl (hmiss u hu)
      have hdw : qb w = m + 1 := congrArg Nat.succ (qH m (2 * s)); omega

/-- For every `t < 3/2` and every `R ∈ ℕ`, there exists a finite connected `t`-tough graph
containing no `R`-dense simple cycle. -/
theorem tough_no_dense_cycle_below_three_halves (t : ℝ) (ht : t < 3 / 2) (R : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Connected ∧ IsTough G t ∧
        ¬ ∃ C : List V, IsSimpleCycle G C ∧ IsRDense G R {v : V | v ∈ C} := by
  have hpos : 0 < 3 - 2 * t := (by linarith); obtain ⟨n, hn⟩ := exists_nat_gt (t / (3 - 2 * t))
  let s : ℕ := max n 1; have hs : 1 ≤ s := le_max_right n 1
  have hts : t ≤ (3 * (s : ℝ)) / (2 * (s : ℝ) + 1) := by
    rw [le_div_iff₀ (qh s)]
    have h1 := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hn (Nat.cast_le.mpr (le_max_left n 1)))
    linarith
  have htf := (splitPortal_exact_toughness (R + 1) s (Nat.le_add_left 1 R) hs).1
  obtain ⟨ft⟩ := qn (R + 1) s
  exact ⟨SplitPortalVert (R + 1) s, ft, splitPortalGraph (R + 1) s,
    (splitPortal_finite_connected (R + 1) s hs).2,
    fun S hS => le_trans (mul_le_mul_of_nonneg_right hts (Nat.cast_nonneg _)) (htf S hS),
    (splitPortal_exact_cycle_radius (R + 1) s (Nat.le_add_left 1 R) hs).2⟩
end P18

section P114
open SimpleGraph Nat Set List
private abbrev y1 := OpenBookVert
private abbrev y4 := openBookGraph
private def y3 (a b : ℕ) : ℕ := (a - b) + (b - a)
private def ye (n P : ℕ) : y1 n P ≃ Fin (n + 1) ⊕ (Fin P × Fin (n + 1) × Fin n) where
  toFun
    | .spine x => Sum.inl x | .page p x y => Sum.inr (p, x, y)
  invFun
    | Sum.inl x => .spine x | Sum.inr (p, x, y) => .page p x y
  left_inv u := by cases u <;> rfl
  right_inv s := by rcases s with x | ⟨p, x, y⟩ <;> rfl
private lemma yE (n P : ℕ) : Finite (y1 n P) := Finite.of_equiv _ (ye n P).symm
private def y2 {n P : ℕ} : y1 n P → Fin (n + 1)
  | .spine x => x | .page _ x _ => x
private def y0 {n P : ℕ} : y1 n P → ℕ
  | .spine _ => 0 | .page _ _ y => y.1 + 1
private lemma yu {n P : ℕ} : ∀ u : y1 n P, y0 u ≤ n
  | .spine _ => zero_le n | .page _ _ y => y.2
private def y8 {n P : ℕ} (p : Fin P) : y1 n P → Prop
  | .spine _ => False | .page q _ _ => q = p
private def y5 {n P : ℕ} (p : Fin P) (x : Fin (n + 1)) : ∀ (h : ℕ), h ≤ n → y1 n P
  | 0, _ => .spine x
  | y + 1, hh => .page p x ⟨y, lt_of_succ_le hh⟩
private lemma yi {n P : ℕ} (p : Fin P) (x : Fin (n + 1)) (h : ℕ) (hh : h ≤ n) :
    y2 (y5 p x h hh) = x := by cases h <;> rfl
private lemma y7 {n P : ℕ} (p : Fin P) (x : Fin (n + 1)) (h : ℕ) (hh : h ≤ n) :
    y0 (y5 p x h hh) = h := by cases h <;> rfl
private lemma yd {n P : ℕ} (p : Fin P) (x₁ x₂ : Fin (n + 1))
    (h₁ h₂ : ℕ) (hh₁ : h₁ ≤ n) (hh₂ : h₂ ≤ n) (ht : triGridAdj x₁.1 h₁ x₂.1 h₂) :
    (y4 n P).Adj (y5 p x₁ h₁ hh₁) (y5 p x₂ h₂ hh₂) := by
  cases h₁ <;> cases h₂
  · change x₁.1 + 1 = x₂.1 ∨ x₂.1 + 1 = x₁.1; unfold triGridAdj at ht; omega
  · exact ht
  · exact ht
  · exact ⟨rfl, ht⟩
private lemma ys {V : Type*} {G : SimpleGraph V} {d₁ d₂ : ℕ} {u v : V} :
    HasGraphDistLe G d₁ u v → d₁ ≤ d₂ → HasGraphDistLe G d₂ u v
  | ⟨w, hw⟩, hle => ⟨w, le_trans hw hle⟩
private lemma ym {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : ∀ k, k ≤ m → V)
    (hf : ∀ k (hk : k + 1 ≤ m), G.Adj (f k (le_of_succ_le hk)) (f (k + 1) hk))
    (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    ∃ w : G.Walk (f a ha) (f b hb), w.length ≤ y3 a b ∧
      ∀ z ∈ w.support, ∃ k, ∃ hk : k ≤ m, min a b ≤ k ∧ k ≤ max a b ∧ z = f k hk := by
  have up : ∀ t c (hc : c ≤ m) (hd : c + t ≤ m), ∃ w : G.Walk (f c hc) (f (c + t) hd),
      w.length ≤ t ∧ ∀ z ∈ w.support, ∃ k, ∃ hk : k ≤ m, c ≤ k ∧ k ≤ c + t ∧ z = f k hk := by
    intro t; induction t with
    | zero => exact fun c hc _ => ⟨.nil, le_rfl, fun z hz =>
        ⟨c, hc, le_rfl, le_rfl, List.mem_singleton.mp hz⟩⟩
    | succ t ih =>
      intro c hc hd; rcases ih c hc (le_of_succ_le hd) with ⟨w, hw, hs⟩
      refine ⟨w.concat (hf (c + t) hd), by rw [w.length_concat]; omega, fun z hz => ?_⟩
      rw [w.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · rcases hs z hz with ⟨k, hk, u, v, e⟩; exact ⟨k, hk, u, le_succ_of_le v, e⟩
      · exact ⟨c + t + 1, hd, by omega, le_rfl, rfl⟩
  by_cases h : a ≤ b
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h; rcases up t a ha hb with ⟨w, hw, hs⟩
    exact ⟨w, by unfold y3; omega, fun z hz =>
      let ⟨k, hk, u, v, e⟩ := hs z hz; ⟨k, hk, by omega, by omega, e⟩⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    rcases up t b hb ha with ⟨w, hw, hs⟩
    refine ⟨w.reverse, by rw [w.length_reverse]; unfold y3; omega, fun z hz => ?_⟩
    rw [w.support_reverse] at hz
    rcases hs z (mem_reverse.mp hz) with ⟨k, hk, u, v, e⟩; exact ⟨k, hk, by omega, by omega, e⟩
private lemma yt {n P : ℕ} (p : Fin P) (x₁ x₂ : Fin (n + 1)) (h : ℕ) (hh : h ≤ n) :
    ∃ w : (y4 n P).Walk (y5 p x₁ h hh) (y5 p x₂ h hh), w.length ≤ y3 x₁.1 x₂.1 ∧ ∀ z ∈ w.support,
      ∃ x : Fin (n + 1), min x₁.1 x₂.1 ≤ x.1 ∧ x.1 ≤ max x₁.1 x₂.1 ∧ z = y5 p x h hh := by
  rcases ym (G := y4 n P) (m := n) (fun k hk => y5 p ⟨k, lt_succ_of_le hk⟩ h hh)
      (fun k hk => yd p _ _ h h hh hh (Or.inl ⟨rfl, rfl⟩))
      x₁.1 x₂.1 (le_of_lt_succ x₁.2) (le_of_lt_succ x₂.2) with ⟨w, hw, hs⟩
  exact ⟨w, hw, fun z hz => let ⟨k, hk, a, b, e⟩ := hs z hz; ⟨⟨k, lt_succ_of_le hk⟩, a, b, e⟩⟩
private lemma yx {n P : ℕ} (p : Fin P) (x : Fin (n + 1))
    (h₁ h₂ : ℕ) (hh₁ : h₁ ≤ n) (hh₂ : h₂ ≤ n) :
    ∃ w : (y4 n P).Walk (y5 p x h₁ hh₁) (y5 p x h₂ hh₂), w.length ≤ y3 h₁ h₂ ∧
        ∀ z ∈ w.support, ∃ (h : ℕ) (hh : h ≤ n), min h₁ h₂ ≤ h ∧ h ≤ max h₁ h₂ ∧ z = y5 p x h hh :=
  ym (G := y4 n P) (m := n) (fun h hh => y5 p x h hh)
    (fun h hh => yd p x x h (h + 1) _ hh (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) h₁ h₂ hh₁ hh₂
private lemma yy {n P : ℕ} (u : y1 n P) : HasGraphDistLe (y4 n P) (y0 u) u (.spine (y2 u)) := by
  cases u with
  | spine x => exact ⟨.nil, le_rfl⟩
  | page p x y =>
    rcases yx p x (y.1 + 1) 0 y.2 (zero_le n) with ⟨w, hw, _⟩
    refine ⟨w, le_trans hw ?_⟩
    change y3 (y.1 + 1) 0 ≤ y.1 + 1; unfold y3; omega
private lemma yO {n P : ℕ} (u v : y1 n P) : HasGraphDistLe (y4 n P)
      (y0 u + y3 (y2 u).1 (y2 v).1 + y0 v)
      u v := by
  rcases ym (G := y4 n P) (m := n)
      (fun k hk => OpenBookVert.spine ⟨k, lt_succ_of_le hk⟩) (fun _ _ => Or.inl rfl)
      (y2 u).1 (y2 v).1
      (le_of_lt_succ (y2 u).2) (le_of_lt_succ (y2 v).2) with ⟨ws, hws, _⟩
  rcases yy u with ⟨wu, hwu⟩; rcases yy v with ⟨wv, hwv⟩
  refine ⟨(wu.append ws).append wv.reverse, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]; omega
private lemma yB {n P : ℕ} (u v : y1 n P) : HasGraphDistLe (y4 n P) (3 * n) u v := by
  refine ys (yO u v) ?_
  have hu := yu u; have hv := yu v; have hxu := (y2 u).2; have hxv := (y2 v).2; unfold y3; omega

/-- Every triangulated open-book graph `Book(n, P)` is finite and connected. -/
theorem openBook_finite_connected (n P : ℕ) :
    Finite (OpenBookVert n P) ∧ (openBookGraph n P).Connected :=
  ⟨yE n P, @Connected.mk _ _ (fun u v => let ⟨w, _⟩ := yB u v; ⟨w⟩) ⟨.spine ⟨0, zero_lt_succ n⟩⟩⟩
private lemma yC {n P : ℕ} {u v : y1 n P} (h : (y4 n P).Adj u v) :
    y3 (y2 u).1 (y2 v).1 ≤ 1 ∧ y3 (y0 u) (y0 v) ≤ 1 := by
  have tg : ∀ {a b c d}, triGridAdj a b c d → y3 a c ≤ 1 ∧ y3 b d ≤ 1 := by
    intro a b c d g; unfold triGridAdj y3 at *; omega
  rcases u with x₁ | _ <;> rcases v with x₂ | _
  · change x₁.1 + 1 = x₂.1 ∨ x₂.1 + 1 = x₁.1 at h; dsimp only [y2, y0]; unfold y3; omega
  · exact tg h
  · exact tg h
  · exact tg h.2
private lemma yk {n P : ℕ} : ∀ {u v : y1 n P} (w : (y4 n P).Walk u v),
      y3 (y2 u).1 (y2 v).1 ≤ w.length ∧ y3 (y0 u) (y0 v) ≤ w.length
  | _, _, .nil => by simp [y3]
  | _, _, .cons h w => by
    rcases yC h with ⟨a, b⟩; rcases yk w with ⟨c, d⟩
    rw [Walk.length_cons]; unfold y3 at *; exact ⟨by omega, by omega⟩
private lemma yw {n P : ℕ} {p : Fin P} {u v : y1 n P}
    (hu : y8 p u) (hv : ¬ y8 p v) (hadj : (y4 n P).Adj u v) :
    y0 u = 1 ∧ ∃ x : Fin (n + 1), v = .spine x := by
  cases u with
  | spine _ => exact False.elim hu
  | page p₁ x₁ y₁ =>
    cases v with
    | spine x₂ =>
      have hs := (yC hadj).2; simp only [y0, y3] at hs ⊢; exact ⟨by omega, x₂, rfl⟩
    | page p₂ _ _ => exact False.elim (hv (hadj.1.symm.trans hu))
private lemma yr {n P : ℕ} {p : Fin P} : ∀ {u v : y1 n P} (w : (y4 n P).Walk u v),
      y8 p u → ¬ y8 p v → y0 u + y0 v ≤ w.length
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | _, _, @Walk.cons _ _ _ u' _ hadj w, hu, hv => by
    rw [Walk.length_cons]
    by_cases hu' : y8 p u'
    · have hw := yr w hu' hv; have hs := (yC hadj).2; unfold y3 at hs; omega
    · rcases yw hu hu' hadj with ⟨h1, x, rfl⟩; have hw := (yk w).2
      have hw1 : y3 0 (y0 _) ≤ w.length := hw; rw [h1]; unfold y3 at hw1; omega
private lemma y03 {α : Type*} {A : Set α} (hA : A.Finite)
    {u w : α} (huw : u ≠ w) (he : Even A.ncard) : Even (symmDiff A ({u, w} : Set α)).ncard := by
  have s1 : ∀ {B : Set α}, B.Finite → ∀ z, Even (symmDiff B {z}).ncard ↔ ¬ Even B.ncard := by
    intro B hB z; by_cases hz : z ∈ B
    · rw [show symmDiff B {z} = B \ {z} by ext x; by_cases x = z <;> simp_all [symmDiff_def],
        ← ncard_sdiff_singleton_add_one hz hB, even_add_one]; tauto
    · rw [show symmDiff B {z} = insert z B by ext x; by_cases x = z <;> simp_all [symmDiff_def],
        ncard_insert_of_notMem hz hB, even_add_one]
  rw [show symmDiff A ({u, w} : Set α) = symmDiff (symmDiff A {u}) {w} by
      ext x; by_cases x ∈ A <;> by_cases x = u <;> by_cases x = w <;> simp_all [symmDiff_def],
    s1 (by rw [symmDiff_def]; exact hA.sdiff.union (finite_singleton u).sdiff) w, s1 hA u]
  exact fun h => h he
private lemma yF {α : Type*} (a b c : α) :
    (⟨(2 + 1) % [a, b, c].length, mod_lt _ (zero_lt_succ 2)⟩ : Fin [a, b, c].length) =
      ⟨0, zero_lt_succ 2⟩ := Fin.ext (mod_self 3)
private lemma y02 {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    IsSimpleCycle G [a, b, c] ∧ [a, b, c].length ≤ 3 := by
  refine ⟨⟨le_rfl, ?_, fun ⟨i, hi⟩ => ?_⟩, le_rfl⟩
  · simp only [nodup_cons, List.mem_cons, not_mem_nil, or_false, not_or, nodup_nil, and_true,
      not_false_eq_true]; exact ⟨⟨hab.ne, hca.ne.symm⟩, hbc.ne⟩
  · match i with
    | 0 => exact hab | 1 => exact hbc | 2 => rw [yF a b c]; exact hca
    | _ + 3 => exact absurd hi (by simp)
private lemma yl {V : Type*} (a b c : V) :
    cycleEdgeSet [a, b, c] = {s(a, b), s(b, c), s(c, a)} := by
  ext e; refine ⟨fun ⟨⟨i, hi⟩, he⟩ => ?_, ?_⟩
  · subst he; match i with
    | 0 => exact Or.inl rfl | 1 => exact Or.inr (Or.inl rfl)
    | 2 => rw [yF a b c]; exact Or.inr (Or.inr rfl) | _ + 3 => exact absurd hi (by simp)
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, zero_lt_succ 2⟩, rfl⟩
    · exact ⟨⟨1, succ_lt_succ (zero_lt_succ 1)⟩, rfl⟩
    · refine ⟨⟨2, lt_succ_self 2⟩, ?_⟩
      change s(c, a) = s([a, b, c].get ⟨2, lt_succ_self 2⟩,
        [a, b, c].get ⟨(2 + 1) % [a, b, c].length, mod_lt _ (zero_lt_succ 2)⟩)
      rw [yF a b c]; rfl
private lemma yU {V : Type*} {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (v : V) :
    {w | s(v, w) ∈ cycleEdgeSet [a, b, c]} = (∅ : Set V) ∨
      ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ {w | s(v, w) ∈ cycleEdgeSet [a, b, c]} = ({u₁, u₂} : Set V) := by
  have m : ∀ w, w ∈ ({u | s(v, u) ∈ cycleEdgeSet [a, b, c]} : Set V) ↔
      s(v, w) = s(a, b) ∨ s(v, w) = s(b, c) ∨ s(v, w) = s(c, a) := fun w => by
    rw [yl]; rfl
  have _ := hab.symm; have _ := hbc.symm; have _ := hca.symm
  by_cases ha : v = a
  · exact Or.inr ⟨b, c, hbc, Set.ext fun w => by
      subst ha; simp only [m, mem_insert_iff, mem_singleton_iff, Sym2.eq_iff]; tauto⟩
  · by_cases hb : v = b
    · exact Or.inr ⟨c, a, hca, Set.ext fun w => by
        subst hb; simp only [m, mem_insert_iff, mem_singleton_iff, Sym2.eq_iff]; tauto⟩
    · by_cases hc : v = c
      · exact Or.inr ⟨a, b, hab, Set.ext fun w => by
          subst hc; simp only [m, mem_insert_iff, mem_singleton_iff, Sym2.eq_iff]; tauto⟩
      · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun w hw => by
          rw [m] at hw; simp only [Sym2.eq_iff] at hw; tauto)
private lemma y09 {n P : ℕ} {F : Set (Sym2 (y1 n P))}
    (hF : IsCycleSpaceElem (y4 n P) F) {a b c : y1 n P}
    (hab : (y4 n P).Adj a b) (hbc : (y4 n P).Adj b c) (hca : (y4 n P).Adj c a) :
    IsCycleSpaceElem (y4 n P) (symmDiff F (cycleEdgeSet [a, b, c])) := by
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · rcases he with ⟨heF, _⟩ | ⟨heT, _⟩
    · exact hF.1 heF
    · rw [yl] at heT; rcases heT with rfl | rfl | rfl
      · exact hab
      · exact hbc
      · exact hca
  · let A : Set (y1 n P) := {w | s(v, w) ∈ F}
    have h0 : Even A.ncard := (card_coe_set_eq {w | s(v, w) ∈ F} ▸ hF.2 v)
    change Even (Nat.card ({w : y1 n P |
      s(v, w) ∈ symmDiff F (cycleEdgeSet [a, b, c])} : Set (y1 n P)))
    rw [card_coe_set_eq]
    have heq : ({w : y1 n P | s(v, w) ∈ symmDiff F (cycleEdgeSet [a, b, c])} :
        Set (y1 n P)) = symmDiff A {w | s(v, w) ∈ cycleEdgeSet [a, b, c]} := rfl
    rw [heq]; rcases yU ((y4 n P).ne_of_adj hab)
        ((y4 n P).ne_of_adj hbc) ((y4 n P).ne_of_adj hca) v with
      hB0 | ⟨u₁, u₂, hne, hB2⟩
    · have hA0 : symmDiff A ∅ = A := (by ext z; simp [symmDiff_def]); rw [hB0, hA0]; exact h0
    · rw [hB2]; exact y03 (@Set.toFinite _ A (@Subtype.finite _ (yE n P) _)) hne h0
private lemma yN {V : Type*} {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsCycleSpaceElem G F) {v : V} (w₀ : V) (hsub : ∀ w : V, s(v, w) ∈ F → w = w₀)
    (w : V) (hvw : s(v, w) ∈ F) : False := by
  have hw0 : w = w₀ := hsub w hvw; have h0 : ({u : V | s(v, u) ∈ F} : Set V) = {w₀} :=
    Set.ext fun u => ⟨hsub u, fun hu => hu.symm ▸ hw0 ▸ hvw⟩
  have hv := (card_coe_set_eq {w | s(v, w) ∈ F} ▸ hF.2 v); rw [h0, ncard_singleton] at hv
  exact not_even_one hv
private def yb {n P : ℕ} (h : ℕ) (F : Set (Sym2 (y1 n P))) : Prop :=
  ∀ u v : y1 n P, s(u, v) ∈ F → y0 u ≤ h
private def yg {n P : ℕ} (F : Set (Sym2 (y1 n P))) : Prop :=
  ∃ L : List (List (y1 n P)), (∀ C ∈ L, IsSimpleCycle (y4 n P) C ∧ C.length ≤ 3) ∧
      F = symmDiffList (L.map cycleEdgeSet)
private lemma yV {n P h : ℕ} {F : Set (Sym2 (y1 n P))}
    (hH : yb h F) {a b c : y1 n P} (ha : y0 a ≤ h) (hb : y0 b ≤ h) (hc : y0 c ≤ h) :
    yb h (symmDiff F (cycleEdgeSet [a, b, c])) := fun u v huv => by
  rcases huv with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hH u v h1
  · rw [yl] at h2
    rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      assumption
private lemma yT {n P : ℕ} {F : Set (Sym2 (y1 n P))}
    (hF : IsCycleSpaceElem (y4 n P) F) (hH : yb 0 F) :
    yg F := by
  have hno : ∀ (m : ℕ) (x : Fin (n + 1)) (w : y1 n P),
      x.1 < m → s(OpenBookVert.spine x, w) ∉ F := by
    intro m; induction m with
    | zero => intro x _ hx; exact absurd hx (not_lt_zero x.1)
    | succ m ih =>
      intro x w hxm
      by_cases hlt : x.1 < m
      · exact ih x w hlt
      · intro hxw; let w₀ : y1 n P := if hmn : m + 1 < n + 1 then .spine ⟨m + 1, hmn⟩ else .spine x
        refine yN hF w₀ (fun u hu => ?_) w hxw
        have hhu := hH u (.spine x) (Sym2.eq_swap ▸ hu)
        cases u with
        | page _ _ _ => simp only [y0] at hhu; omega
        | spine x' =>
          rcases (hF.1 hu : x.1 + 1 = x'.1 ∨ x'.1 + 1 = x.1) with h1 | h2
          · have hmn : m + 1 < n + 1 := (by have := x'.2; omega); simp only [w₀, hmn, ↓reduceDIte]
            exact congrArg OpenBookVert.spine (Fin.ext (by dsimp only; omega))
          · exact False.elim (ih x' (.spine x) (by omega) (Sym2.eq_swap ▸ hu))
  refine ⟨[], fun _ h => False.elim (not_mem_nil h), eq_empty_iff_forall_notMem.mpr ?_⟩
  intro e; induction e using Sym2.ind with
  | _ u v =>
    intro huv; have hhu := hH u v huv
    cases u with
    | spine x => exact hno (n + 1) x v x.2 huv
    | page _ _ _ => simp only [y0] at hhu; omega
private def yh {n P : ℕ} (y : ℕ) (hy : y + 1 ≤ n) (q : Fin P × Fin n) : Sym2 (y1 n P) :=
  s(.page q.1 ⟨q.2.1, lt_trans q.2.2 (lt_succ_self n)⟩ ⟨y, lt_of_succ_le hy⟩, .page q.1 ⟨q.2.1 + 1,
    succ_lt_succ q.2.2⟩ ⟨y, lt_of_succ_le hy⟩)
private def yn {n P : ℕ} (y : ℕ) (hy : y + 1 ≤ n) (q : Fin P × Fin n) : Sym2 (y1 n P) :=
  s(y5 q.1 ⟨q.2.1, lt_trans q.2.2 (lt_succ_self n)⟩ y (le_of_succ_le hy), .page q.1 ⟨q.2.1 + 1,
    succ_lt_succ q.2.2⟩ ⟨y, lt_of_succ_le hy⟩)
private lemma yj {n P : ℕ} {u₁ u₂ v₁ v₂ : y1 n P} (h : s(u₁, u₂) = s(v₁, v₂))
    (hn : y0 u₁ + y0 u₂ ≠ y0 v₁ + y0 v₂) : False :=
  (Sym2.eq_iff.mp h).elim (fun ⟨a, b⟩ => hn (by rw [a, b]))
    fun ⟨a, b⟩ => hn (by rw [a, b, add_comm])
private lemma y0a {n P y : ℕ} (hy : y + 1 ≤ n) {q₁ q₂ : Fin P × Fin n}
    (h : yh y hy q₁ = yh y hy q₂) : q₁ = q₂ := by
  rcases q₁ with ⟨p₁, a₁, ha₁⟩; rcases q₂ with ⟨p₂, a₂, ha₂⟩
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · injection h1 with hp hx _; exact Prod.ext hp (Fin.ext (congrArg Fin.val hx : a₁ = a₂))
  · injection h1 with _ hx1 _; injection h2 with _ hx2 _
    have v1 : a₁ = a₂ + 1 := congrArg Fin.val hx1; have v2 : a₁ + 1 = a₂ := congrArg Fin.val hx2
    omega
private lemma yY {n P y : ℕ} (hy : y + 1 ≤ n) {q₁ q₂ : Fin P × Fin n}
    (h : yn y hy q₁ = yn y hy q₂) : q₁ = q₂ := by
  rcases q₁ with ⟨p₁, a₁, ha₁⟩; rcases q₂ with ⟨p₂, a₂, ha₂⟩
  rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
  · injection h2 with hp hx _; have v : a₁ + 1 = a₂ + 1 := congrArg Fin.val hx
    exact Prod.ext hp (Fin.ext (Nat.succ.inj v))
  · have hh : y = y + 1 := by
      have h0 := congrArg y0 h1; rwa [y7] at h0
    omega
private lemma yz {n P h : ℕ} (edgeOf : Fin P × Fin n → Sym2 (y1 n P))
    (inv : Set (Sym2 (y1 n P)) → Prop) (hstep : ∀ q₀ : Fin P × Fin n, ∃ a b c : y1 n P,
      (y4 n P).Adj a b ∧ (y4 n P).Adj b c ∧ (y4 n P).Adj c a ∧
      y0 a ≤ h ∧ y0 b ≤ h ∧ y0 c ≤ h ∧
      (∀ F, inv F → inv (symmDiff F (cycleEdgeSet [a, b, c]))) ∧
      (∀ q, edgeOf q ∈ cycleEdgeSet [a, b, c] ↔ q = q₀))
    (hbase : ∀ F, IsCycleSpaceElem (y4 n P) F → yb h F → inv F → (∀ q, edgeOf q ∉ F) → yg F) :
    ∀ (c : ℕ) (F : Set (Sym2 (y1 n P))), IsCycleSpaceElem (y4 n P) F → yb h F → inv F →
      {q : Fin P × Fin n | edgeOf q ∈ F}.ncard = c → yg F
  | 0, F, hF, hH, hinv, hcard => by
    have h3 : {q : Fin P × Fin n | edgeOf q ∈ F} = ∅ := (ncard_eq_zero (Set.toFinite _)).mp hcard
    exact hbase F hF hH hinv fun q hq => eq_empty_iff_forall_notMem.mp h3 q hq
  | c + 1, F, hF, hH, hinv, hcard => by
    have h4 : {q : Fin P × Fin n | edgeOf q ∈ F}.Finite := Set.toFinite _
    rcases nonempty_of_ncard_ne_zero (by omega :
      {q : Fin P × Fin n | edgeOf q ∈ F}.ncard ≠ 0) with ⟨q₀, hq₀⟩
    rcases hstep q₀ with ⟨a, b, d, hab, hbd, hda, ha, hb, hd, hinvS, hhit⟩
    let T := cycleEdgeSet [a, b, d]; have h5 : {q : Fin P × Fin n | edgeOf q ∈ symmDiff F T} =
        {q : Fin P × Fin n | edgeOf q ∈ F} \ {q₀} := Set.ext fun q => by
      change (edgeOf q ∈ F ∧ edgeOf q ∉ T) ∨ (edgeOf q ∈ T ∧ edgeOf q ∉ F) ↔ edgeOf q ∈ F ∧ q ≠ q₀
      rw [hhit q]; have h0 : edgeOf q₀ ∈ F := hq₀
      exact ⟨fun h => h.elim id fun ⟨e, hn⟩ => False.elim (hn (e ▸ h0)), Or.inl⟩
    have h6 := ncard_sdiff_singleton_add_one hq₀ h4
    rcases yz edgeOf inv hstep hbase c (symmDiff F T)
      (y09 hF hab hbd hda) (yV hH ha hb hd)
      (hinvS F hinv) (by rw [h5]; omega) with ⟨L, hL, heq⟩
    refine ⟨[a, b, d] :: L, fun C hC => (List.mem_cons.mp hC).elim
      (fun e => e ▸ y02 hab hbd hda) (hL C), ?_⟩
    dsimp only [List.map, symmDiffList]; rw [← heq]; ext e
    change e ∈ F ↔ e ∈ symmDiff T (symmDiff F T)
    by_cases h1 : e ∈ F <;> by_cases h2 : e ∈ T <;> simp [symmDiff_def, h1, h2]
private lemma y04 {n P y : ℕ} (hy : y + 1 ≤ n) {F : Set (Sym2 (y1 n P))}
    (hF : IsCycleSpaceElem (y4 n P) F) (hH : yb (y + 1) F)
    (hNoH : ∀ q : Fin P × Fin n, yh y hy q ∉ F)
    (hNoD : ∀ q : Fin P × Fin n, yn y hy q ∉ F) : yb y F := by
  intro u v huv; have hle := hH u v huv
  by_cases hlt : y0 u ≤ y
  · exact hlt
  · exfalso
    cases u with
    | spine _ => simp only [y0] at hlt; omega
    | page p x yv =>
      change yv.1 + 1 ≤ y + 1 at hle; change ¬ yv.1 + 1 ≤ y at hlt
      have hyv : yv = ⟨y, lt_of_succ_le hy⟩ := Fin.ext (by dsimp only; omega)
      subst hyv; refine yN hF (y5 p x y (le_of_succ_le hy)) (fun w hw => ?_) v huv
      have hwh := hH w _ (Sym2.eq_swap ▸ hw)
      have h0 : ∃ x' : Fin (n + 1), ∃ h' : ℕ, ∃ hh' : h' ≤ n,
          h' ≤ y + 1 ∧ w = y5 p x' h' hh' ∧ triGridAdj x.1 (y + 1) x'.1 h' := by
        cases w with
        | spine x' => exact ⟨x', 0, zero_le n, zero_le _, rfl, hF.1 hw⟩
        | page p' x' y' =>
          rcases hF.1 hw with ⟨hp', htri⟩; subst hp'
          simp only [y0] at hwh; exact ⟨x', y'.1 + 1, y'.2, hwh, rfl, htri⟩
      rcases h0 with ⟨x', h', hh', hhle, rfl, htri⟩; unfold triGridAdj at htri
      have hx2 := x.2; have h1 := x'.2; have hhE : ∀ a b : Fin (n + 1), a.1 + 1 = b.1 →
          s(OpenBookVert.page p a ⟨y, lt_of_succ_le hy⟩,
            .page p b ⟨y, lt_of_succ_le hy⟩) ∉ F := fun a b hab hf => by
        have han : a.1 < n := by have := b.2; omega
        have he : yh y hy (p, ⟨a.1, han⟩) = _ :=
          congrArg (fun z => s(_, OpenBookVert.page p z _)) (Fin.ext hab)
        exact hNoH (p, ⟨a.1, han⟩) (he ▸ hf)
      rcases htri with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨_, _⟩ | ⟨hx1, _⟩ | ⟨_, _⟩ | ⟨hx1, _⟩
      · subst hy1; exact False.elim (hhE x x' hx1 hw)
      · subst hy1; exact False.elim (hhE x' x hx1 (Sym2.eq_swap ▸ hw))
      · omega
      · obtain rfl : y = h' := by omega
        exact congrArg (fun z => y5 p z y hh') (Fin.ext hx1.symm)
      · omega
      · obtain rfl : y = h' := by omega
        have hxn : x'.1 < n := by omega
        have he : yn y hy (p, ⟨x'.1, hxn⟩) =
            s(y5 p x' y hh', OpenBookVert.page p x ⟨y, lt_of_succ_le hy⟩) :=
          congrArg (fun z : Fin (n + 1) =>
            s(y5 p x' y hh', OpenBookVert.page p z ⟨y, lt_of_succ_le hy⟩)) (Fin.ext hx1)
        have he := he.trans Sym2.eq_swap; exact False.elim (hNoD (p, ⟨x'.1, hxn⟩) (he ▸ hw))
private lemma yQ {n P y : ℕ} (hy : y + 1 ≤ n) (ihY : ∀ F' : Set (Sym2 (y1 n P)),
      IsCycleSpaceElem (y4 n P) F' → yb y F' → yg F')
    (F : Set (Sym2 (y1 n P))) (hF : IsCycleSpaceElem (y4 n P) F) (hH : yb (y + 1) F) :
    yg F := by
  have hy0 : y ≤ n := le_of_succ_le hy; have h0 : ∀ Gf : Set (Sym2 (y1 n P)),
      IsCycleSpaceElem (y4 n P) Gf → yb (y + 1) Gf →
      (∀ q, yh y hy q ∉ Gf) → yg Gf := fun Gf hGf hGH hNoH =>
    yz (h := y + 1) (yn y hy) (fun E => ∀ q, yh y hy q ∉ E) (fun ⟨p, a⟩ => by
        have ha0 : a.1 < n + 1 := lt_trans a.2 (lt_succ_self n)
        have ha1 : a.1 + 1 < n + 1 := succ_lt_succ a.2; let v₀ := y5 p ⟨a.1, ha0⟩ y hy0
        let v₁ := y5 p ⟨a.1 + 1, ha1⟩ y hy0; let v₂ := y5 p ⟨a.1 + 1, ha1⟩ (y + 1) hy
        have h0h : y0 v₀ = y := y7 _ _ _ _; have h1h : y0 v₁ = y := y7 _ _ _ _
        have h2h : y0 v₂ = y + 1 := y7 _ _ _ _
        refine ⟨v₀, v₁, v₂, yd p _ _ y y hy0 hy0 (Or.inl ⟨rfl, rfl⟩),
          yd p _ _ y (y + 1) hy0 hy (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          (yd p _ _ y (y + 1) hy0 hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).symm,
          by omega, by omega, by omega, fun E hE q hq => ?_, fun q => ?_⟩
        · rcases hq with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hE q h1
          · rw [yl] at h2; rcases h2 with he | he | he
            · exact yj he (by rw [h0h, h1h]; dsimp only [y0]; omega)
            · exact yj he (by rw [h1h, h2h]; dsimp only [y0]; omega)
            · exact yj he (by rw [h2h, h0h]; dsimp only [y0]; omega)
        · rw [yl]; refine ⟨?_, fun h => h ▸ Or.inr (Or.inr Sym2.eq_swap)⟩; rintro (he | he | he)
          · exact False.elim (yj he (by
              rw [y7, h0h, h1h]; dsimp only [y0]; omega))
          · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
            · have x1 := congrArg (fun z => (y2 z).1) h1; have x2 := congrArg (fun z => (y2 z).1) h2
              dsimp only [v₁] at x1; dsimp only [v₂] at x2; rw [yi, yi] at x1; rw [yi] at x2
              change q.2.1 = a.1 + 1 at x1; change q.2.1 + 1 = a.1 + 1 at x2; omega
            · have hh := congrArg y0 h1; rw [y7, h2h] at hh; omega
          · exact yY hy (he.trans Sym2.eq_swap))
      (fun E hE hEH hEnoH hEnoD => ihY E hE (y04 hy hE hEH hEnoH hEnoD))
      _ Gf hGf hGH hNoH rfl
  exact yz (h := y + 1) (yh y hy) (fun _ => True) (fun ⟨p, a⟩ => by
      have ha0 : a.1 < n + 1 := lt_trans a.2 (lt_succ_self n)
      have ha1 : a.1 + 1 < n + 1 := succ_lt_succ a.2; let v₀ := y5 p ⟨a.1, ha0⟩ y hy0
      let v₁ := y5 p ⟨a.1, ha0⟩ (y + 1) hy; let v₂ := y5 p ⟨a.1 + 1, ha1⟩ (y + 1) hy
      have h0h : y0 v₀ = y := y7 _ _ _ _; have h1h : y0 v₁ = y + 1 := y7 _ _ _ _
      have h2h : y0 v₂ = y + 1 := y7 _ _ _ _; refine ⟨v₀, v₁, v₂,
        yd p _ _ y (y + 1) hy0 hy (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        yd p _ _ (y + 1) (y + 1) hy hy (Or.inl ⟨rfl, rfl⟩),
        (yd p _ _ y (y + 1) hy0 hy (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))).symm,
        by omega, by omega, by omega, fun _ _ => trivial, fun q => ?_⟩
      rw [yl]; constructor
      · rintro (he | he | he)
        · exact False.elim (yj he (by rw [h0h, h1h]; dsimp only [y0]; omega))
        · exact y0a hy he
        · exact False.elim (yj he (by rw [h2h, h0h]; dsimp only [y0]; omega))
      · rintro rfl; exact Or.inr (Or.inl rfl))
    (fun E hE hEH _ hEnoH => h0 E hE hEH hEnoH) _ F hF hH trivial rfl

/-- The cycle space of every triangulated open-book graph `Book(n, P)` is generated by
triangles, hence `k`-generated for every `k ≥ 3`. -/
theorem openBook_k_generated (n P k : ℕ) (hk : 3 ≤ k) : IsKGenerated (openBookGraph n P) k := by
  have go : ∀ h, h ≤ n → ∀ F, IsCycleSpaceElem (openBookGraph n P) F → yb h F → yg F := fun h => by
    induction h with
    | zero => exact fun _ _ => yT
    | succ y ih => exact fun hy => yQ hy (ih (le_of_succ_le hy))
  intro F hF; rcases go n le_rfl F hF fun u _ _ => yu u with ⟨L, hL, heq⟩
  exact ⟨L, fun C hC => ⟨(hL C hC).1, le_trans (hL C hC).2 hk⟩, heq⟩
private lemma yo {V : Type*} {G : SimpleGraph V} {T : Set V} :
    ∀ {u v : V} (w : G.Walk u v) (hu : u ∈ T) (hv : v ∈ T), (∀ z ∈ w.support,
      z ∈ T) → (G.induce T).Reachable ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => Reachable.refl _
  | _, _, .cons hadj w, hu, hv, hsup =>
    have hm := hsup _ (mem_cons_of_mem _ w.start_mem_support)
    (Adj.reachable (G := G.induce T) (u := ⟨_, hu⟩) (v := ⟨_, hm⟩) hadj).trans
      (yo w hm hv fun z hz => hsup z (mem_cons_of_mem _ hz))
private lemma yS {V : Type*} {G : SimpleGraph V} {d : ℕ} {A : Set V}
    (hA : HasDiamLe G d A) {f : V → ℕ}
    (hf : ∀ x y : V, HasGraphDistLe G d x y → y3 (f x) (f y) ≤ d) :
    (f '' A).Finite ∧ (f '' A).ncard ≤ d + 1 := by
  by_cases hne : (f '' A).Nonempty
  · let μ : ℕ := lt_wfRel.wf.min (f '' A) hne
    rcases (lt_wfRel.wf.min_mem (f '' A) hne : μ ∈ f '' A) with ⟨a₀, ha₀, hfa₀⟩
    have hsub : f '' A ⊆ ((Finset.Icc μ (μ + d) : Finset ℕ) : Set ℕ) := by
      rintro _ ⟨a, ha, rfl⟩
      have hge : μ ≤ f a := Nat.not_lt.mp (lt_wfRel.wf.not_lt_min (f '' A) ⟨a, ha, rfl⟩)
      have hle := hf a₀ a (hA a₀ ha₀ a ha)
      rw [Finset.mem_coe, Finset.mem_Icc]; unfold y3 at hle; omega
    have h0 : ((Finset.Icc μ (μ + d) : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
    have h1 := ncard_le_ncard hsub h0; rw [ncard_coe_finset, card_Icc] at h1
    exact ⟨h0.subset hsub, by omega⟩
  · rw [not_nonempty_iff_eq_empty.mp hne]; exact ⟨finite_empty, by simp only [ncard_empty, zero_le]⟩
private lemma yD {V : Type*} {G : SimpleGraph V} {d : ℕ} {f : V → ℕ}
    (hf : ∀ x y : V, HasGraphDistLe G d x y → y3 (f x) (f y) ≤ d) :
    ∀ {m : ℕ} {S : Set V}, IsNDBounded G m d S → (f '' S).Finite ∧ (f '' S).ncard ≤ m * (d + 1)
  | 0, S, ⟨_, hSB, _⟩ => by
    have h1 : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      rw [hSB, mem_iUnion] at hx; exact Fin.elim0 hx.choose
    rw [h1, image_empty]; exact ⟨finite_empty, by simp only [ncard_empty, zero_le]⟩
  | m + 1, S, ⟨B, hSB, hB⟩ => by
    let S' : Set V := Set.iUnion fun j : Fin m => B j.castSucc
    rcases yD hf ⟨fun j => B j.castSucc, rfl, fun j => hB j.castSucc⟩ with
      ⟨hfin1, hcard1⟩
    rcases yS (hB (Fin.last m)) hf with ⟨hfin2, hcard2⟩
    have h0 : S = S' ∪ B (Fin.last m) := by
      rw [hSB]; ext x; simp only [S', mem_iUnion, mem_union]; constructor
      · rintro ⟨i, hi⟩
        by_cases hil : i = Fin.last m
        · exact Or.inr (hil ▸ hi)
        · have hlt : i.1 < m := by
            have := i.2; have : i.1 ≠ m := fun he => hil (Fin.ext he); omega
          exact Or.inl ⟨⟨i.1, hlt⟩, hi⟩
      · rintro (⟨j, hj⟩ | hl)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last m, hl⟩
    rw [h0, image_union]; refine ⟨hfin1.union hfin2, le_trans (ncard_union_le _ _) ?_⟩
    rw [succ_mul]; exact Nat.add_le_add hcard1 hcard2
private lemma yH {X : Set ℕ} (hfin : X.Finite) {N : ℕ} (hlt : X.ncard < N) :
    ∃ j : ℕ, j < N ∧ j ∉ X := by
  by_contra hall; have h0 : ((Finset.range N : Finset ℕ) : Set ℕ) ⊆ X := fun j hj => by
    rw [Finset.mem_coe, Finset.mem_range] at hj; by_contra hjX; exact hall ⟨j, hj, hjX⟩
  have hle := ncard_le_ncard h0 hfin; rw [ncard_coe_finset, Finset.card_range] at hle; omega
private lemma yZ {n P : ℕ} (hP : 0 < P) (k d : ℕ) :
    IsKDDInseparable (y4 n P) k d (3 * (k - 1) * (d + 1)) := by
  by_cases hk : k = 0
  · exact Or.inl hk
  · refine Or.inr fun S hS K₁ K₂ ⟨u, huK, huD⟩ ⟨v, hvK, hvD⟩ => ?_
    let m : ℕ := k - 1; have h8 : ((y4 n P).induce Sᶜ).connectedComponentMk u = K₁ := huK
    have h9 : ((y4 n P).induce Sᶜ).connectedComponentMk v = K₂ := hvK
    rw [← h8, ← h9, ConnectedComponent.eq]
    by_cases hSemp : S.Nonempty
    · by_cases hsmall : n ≤ m * (d + 1)
      · rcases hSemp with ⟨s₀, hs₀⟩; refine False.elim (huD s₀ hs₀ (ys (yB u.1 s₀) ?_))
        rw [mul_assoc]; exact mul_le_mul_left 3 hsmall
      · have h6 : m * (d + 1) < n + 1 := by omega
        let X : Set ℕ := (fun w : y1 n P => (y2 w).1) '' S; let H : Set ℕ := y0 '' S
        rcases yD (f := fun w : y1 n P => (y2 w).1)
            (fun _ _ ⟨w, hw⟩ => le_trans ((yk w).1) hw) hS with ⟨hXfin, hXcard⟩
        rcases yD (f := y0)
            (fun _ _ ⟨w, hw⟩ => le_trans ((yk w).2) hw) hS with ⟨hHfin, hHcard⟩
        rcases yH hXfin (lt_of_le_of_lt hXcard h6) with ⟨xS, hxS, hxNot⟩
        rcases yH hHfin (lt_of_le_of_lt hHcard h6) with ⟨hS', hhS, hhNot⟩
        have h2 : hS' ≤ n := le_of_lt_succ hhS; let p₀ : Fin P := ⟨0, hP⟩
        let x₀ : Fin (n + 1) := ⟨xS, hxS⟩
        have h0 : ∀ w : y1 n P, (y2 w).1 ∉ X → w ∈ Sᶜ := fun w hx hw => hx ⟨w, hw, rfl⟩
        have h3 : ∀ w : y1 n P, y0 w ∉ H → w ∈ Sᶜ := fun w hh hw => hh ⟨w, hw, rfl⟩
        let z₀ : ↑Sᶜ := ⟨.spine x₀, h0 (.spine x₀) hxNot⟩
        have h4 : ∀ (p : Fin P) (x : Fin (n + 1)) (h : ℕ) (hh : h ≤ n)
            (hv1 : y5 p x h hh ∈ Sᶜ) (hv0 : OpenBookVert.spine x ∈ Sᶜ), x.1 ∉ X →
            ((y4 n P).induce Sᶜ).Reachable
              ⟨y5 p x h hh, hv1⟩ ⟨.spine x, hv0⟩ := fun p x h hh hv1 hv0 hxn => by
          rcases yx p x h 0 hh (zero_le n) with ⟨w, _, hsup⟩
          exact yo w hv1 hv0 fun z hz => by
            rcases hsup z hz with ⟨_, _, _, _, rfl⟩; exact h0 _ (by rwa [yi])
        have h5 : ∀ (p : Fin P) (x : Fin (n + 1)) (h : ℕ) (hh : h ≤ n)
            (hvx : y5 p x h hh ∈ Sᶜ), x.1 ∉ X →
            ((y4 n P).induce Sᶜ).Reachable ⟨y5 p x h hh, hvx⟩ z₀ := by
          intro p x h hh hvx hxn; have hsp : OpenBookVert.spine x ∈ Sᶜ := h0 (.spine x) hxn
          have ht1 : y5 p₀ x hS' h2 ∈ Sᶜ := h3 _ (by rwa [y7])
          have ht2 : y5 p₀ x₀ hS' h2 ∈ Sᶜ := h3 _ (by rwa [y7])
          rcases yt p₀ x x₀ hS' h2 with ⟨wh, _, hsup⟩
          have u0 := yo wh ht1 ht2 fun z hz => by
            rcases hsup z hz with ⟨_, _, _, rfl⟩; exact h3 _ (by rwa [y7])
          exact (h4 p x h hh hvx hsp hxn).trans ((h4 p₀ x hS' h2 ht1 hsp hxn).symm.trans
              (u0.trans (h4 p₀ x₀ hS' h2 ht2 z₀.2 hxNot)))
        have u1 : m * (d + 1) ≤ 3 * m * (d + 1) := by
          have h1 : 1 * (m * (d + 1)) ≤ 3 * (m * (d + 1)) := mul_le_mul_right _ (by omega)
          simpa only [one_mul, mul_assoc] using h1
        have h7 : ∀ q : ↑Sᶜ, (∀ s ∈ S, ¬ HasGraphDistLe (y4 n P) (3 * m * (d + 1)) q.1 s) →
            ((y4 n P).induce Sᶜ).Reachable q z₀ := by
          rintro ⟨qv, hqS⟩ hqD; have u2 : ∃ (p : Fin P) (x : Fin (n + 1)) (h : ℕ) (hh : h ≤ n),
              qv = y5 p x h hh := by
            cases qv with
            | spine x => exact ⟨p₀, x, 0, zero_le n, rfl⟩
            | page p x y => exact ⟨p, x, y.1 + 1, y.2, rfl⟩
          rcases u2 with ⟨p, x, h, hh, rfl⟩
          let J : Set ℕ := {t | ∃ b : Fin (n + 1), b.1 ∉ X ∧ y3 x.1 b.1 = t}
          rcases lt_wfRel.wf.min_mem J ⟨_, x₀, hxNot, rfl⟩ with ⟨b, hbX, hbt⟩
          have hbd : y3 x.1 b.1 ≤ X.ncard := by
            let I : Finset ℕ := if x.1 ≤ b.1 then Finset.Ico x.1 b.1 else Finset.Ioc b.1 x.1
            have u3 : (I : Set ℕ) ⊆ X := fun j hj => by
              by_contra hjX; have hlt : j < n + 1 ∧ y3 x.1 j < y3 x.1 b.1 := by
                have := x.2; have := b.2; dsimp only [I] at hj; split_ifs at hj
                · rw [Finset.mem_coe, Finset.mem_Ico] at hj; unfold y3; omega
                · rw [Finset.mem_coe, Finset.mem_Ioc] at hj; unfold y3; omega
              exact lt_wfRel.wf.not_lt_min J ⟨⟨j, hlt.1⟩, hjX, rfl⟩ (hbt ▸ hlt.2)
            have hc := ncard_le_ncard u3 hXfin
            rw [ncard_coe_finset] at hc; dsimp only [I] at hc; split_ifs at hc
            · rw [card_Ico] at hc; unfold y3; omega
            · rw [card_Ioc] at hc; unfold y3; omega
          have hvb : y5 p b h hh ∈ Sᶜ := h0 _ (by rwa [yi])
          rcases yt p x b h hh with ⟨wb, _, hsup⟩
          refine (yo wb hqS hvb fun z hz => ?_).trans (h5 p b h hh hvb hbX)
          rcases hsup z hz with ⟨x', _, _, rfl⟩
          intro hzS; rcases yt p x x' h hh with ⟨wz, hwz, _⟩
          exact hqD _ hzS ⟨wz, le_trans hwz (le_trans (by unfold y3; omega)
            (le_trans hbd (le_trans hXcard u1)))⟩
        exact (h7 u huD).trans (h7 v hvD).symm
    · have u4 : S = ∅ := not_nonempty_iff_eq_empty.mp hSemp; rcases yB u.1 v.1 with ⟨w, _⟩
      exact yo w u.2 v.2 fun _ _ hz => by rw [u4] at hz; exact hz

/-- The triangulated open-book sequence `openBookSeq` is asymptotically `k`-connected for
every `k ∈ ℕ`. -/
theorem openBook_asymptotically_k_connected (k : ℕ) : IsAsymptoticallyKConnected openBookSeq k :=
  fun d => ⟨3 * (k - 1) * (d + 1), fun _ => yZ (succ_pos _) k d⟩
private lemma yP {n P : ℕ} {p : Fin P} :
    ∀ {a b : ↑(Set.range (OpenBookVert.spine (n := n) (P := P)))ᶜ},
      ((y4 n P).induce (Set.range OpenBookVert.spine)ᶜ).Walk a b →
      y8 p a.1 → y8 p b.1
  | _, _, .nil, ha => ha
  | _, _, @Walk.cons _ _ _ a' _ hadj w, ha => yP w (by
      by_contra hna; rcases yw ha hna hadj with ⟨_, x, hx⟩; exact a'.2 ⟨x, hx.symm⟩)

/-- The triangulated open-book sequence `openBookSeq` is not asymptotically `t`-tough for any
`t > 0`. -/
theorem openBook_not_asymptotically_tough (t : ℝ) (ht : 0 < t) :
    ¬ IsAsymptoticallyTough openBookSeq t := by
  intro hTough; rcases hTough 0 with ⟨D, hD⟩; rcases exists_nat_gt (1 / t) with ⟨M, hM⟩
  let i : ℕ := max D M; let P : ℕ := (i + 2) ^ 2 + 2
  let S : Set (OpenBookVert (i + 1) P) := Set.range OpenBookVert.spine
  have hSbound : IsNDBounded (openBookSeq i) (i + 2) 0 S := ⟨fun x => {OpenBookVert.spine x}, by
      ext v; simp only [S, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff, eq_comm],
      fun _ a ha b hb => by rw [ha, hb]; exact ⟨.nil, le_rfl⟩⟩
  let Esc := {K : ((openBookSeq i).induce Sᶜ).ConnectedComponent //
    ∃ u ∈ K.supp, ∀ s ∈ S, ¬ HasGraphDistLe (openBookSeq i) D u.1 s}
  have hFinSc : Finite ↑Sᶜ := @Subtype.finite _ (yE (i + 1) P) _
  have hFinCC : Finite ((openBookSeq i).induce Sᶜ).ConnectedComponent := @Quot.finite _ hFinSc _
  have hFinEsc : Finite Esc := @Subtype.finite _ hFinCC _
  let topV : Fin P → ↑Sᶜ := fun p =>
    ⟨.page p ⟨0, succ_pos _⟩ ⟨i, lt_succ_self i⟩, by rintro ⟨_, ⟨⟩⟩⟩
  let phi : Fin P → Esc := fun p =>
    ⟨((openBookSeq i).induce Sᶜ).connectedComponentMk (topV p), topV p, rfl,
      fun s ⟨x, hx⟩ ⟨w, hw⟩ => by
        subst hx; have hlb := yr (p := p) w rfl (fun h => h)
        have hDi : D ≤ i := le_max_left D M; have htot : i + 1 + 0 ≤ D := le_trans hlb hw; omega⟩
  have hphi_inj : Function.Injective phi := fun p₁ p₂ heq => by
    rcases ConnectedComponent.eq.mp (congrArg Subtype.val heq) with ⟨w⟩
    exact (yP (p := p₁) w rfl).symm
  have hcard : P ≤ Nat.card Esc := by
    simpa only [card_fin] using @card_le_card_of_injective (Fin P) Esc hFinEsc phi hphi_inj
  have hleR : (P : ℝ) ≤ ((i + 2 : ℕ) : ℝ) / t :=
    le_trans (Nat.cast_le.mpr hcard) (hD i (i + 2) S hSbound)
  have htlt : 1 / t < ((i + 2 : ℕ) : ℝ) := lt_of_lt_of_le hM
    (Nat.cast_le.mpr (le_trans (le_max_right D M) (Nat.le_add_right i 2)))
  have hmul : ((i + 2 : ℕ) : ℝ) / t < ((i + 2 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ) := by
    rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left htlt (Nat.cast_pos.mpr (succ_pos _))
  have hPR : ((i + 2 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ) < (P : ℝ) := by
    have hnat : (i + 2) * (i + 2) < P := by
      change (i + 2) * (i + 2) < (i + 2) ^ 2 + 2; rw [sq]; omega
    have _ := ht; exact_mod_cast hnat
  exact lt_irrefl (P : ℝ) (lt_of_le_of_lt hleR (lt_trans hmul hPR))
private def yf (n : ℕ) (i : Fin (2 * (n + 2))) : y1 (n + 1) ((n + 2) ^ 2 + 2) :=
  if h : i.1 < n + 2 then .spine ⟨i.1, h⟩
  else .page ⟨0, succ_pos _⟩ ⟨2 * (n + 2) - 1 - i.1, by omega⟩ ⟨0, succ_pos _⟩
private lemma y01 (n : ℕ) : ∃ C : List (y1 (n + 1) ((n + 2) ^ 2 + 2)),
      IsSimpleCycle (openBookSeq n) C ∧ IsRDense (openBookSeq n) (n + 1) {v | v ∈ C} := by
  let C := List.ofFn (yf n)
  refine ⟨C, ⟨by simp only [C, length_ofFn]; omega, nodup_ofFn.mpr fun i j hij => ?_,
    fun i => ?_⟩, fun v => ?_⟩
  · unfold yf at hij
    by_cases hi : i.1 < n + 2 <;> by_cases hj : j.1 < n + 2 <;>
      simp only [hi, hj, ↓reduceDIte] at hij
    · injection hij with hx; injection hx with hv; exact Fin.ext hv
    · cases hij
    · cases hij
    · injection hij with _ hx _
      have hv : 2 * (n + 2) - 1 - i.1 = 2 * (n + 2) - 1 - j.1 := congrArg Fin.val hx
      exact Fin.ext (by omega)
  · simp only [C, get_ofFn, length_ofFn, Fin.cast]
    have hiL : i.1 < 2 * (n + 2) := by simpa only [C, length_ofFn] using i.2
    let jv : ℕ := (i.1 + 1) % (2 * (n + 2)); change (openBookSeq n).Adj (yf n ⟨i.1, hiL⟩)
      (yf n ⟨jv, mod_lt _ (by omega)⟩)
    have hjv : jv = if i.1 + 1 < 2 * (n + 2) then i.1 + 1 else 0 := by
      dsimp only [jv]; split_ifs with h
      · exact mod_eq_of_lt h
      · rw [show i.1 + 1 = 2 * (n + 2) by omega, mod_self]
    by_cases hlt : i.1 + 1 < 2 * (n + 2)
    · rw [if_pos hlt] at hjv; unfold yf; dsimp only; split_ifs with hi hj
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩))
      · omega
      · exact ⟨rfl, Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩)⟩
    · rw [if_neg hlt] at hjv; unfold yf; dsimp only; split_ifs with hi hj
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩)))
      · omega
  · let x := y2 v; refine ⟨.spine x, ?_, ys (yy v) (yu v)⟩
    change OpenBookVert.spine x ∈ C; rw [mem_ofFn]
    exact ⟨⟨x.1, by omega⟩, by simp only [yf, x.2, ↓reduceDIte]⟩
private lemma yG {L : ℕ} (hL : 0 < L) (Q : Fin L → Prop) :
    ∀ (t a : ℕ), Q ⟨a % L, mod_lt a hL⟩ → ¬ Q ⟨(a + t) % L, mod_lt (a + t) hL⟩ →
      ∃ k : Fin L, Q k ∧ ¬ Q ⟨(k.1 + 1) % L, mod_lt (k.1 + 1) hL⟩
  | 0, _, h0, h1 => False.elim (h1 h0)
  | t + 1, a, h0, h1 => by
    by_cases hnext : Q ⟨(a + 1) % L, mod_lt (a + 1) hL⟩
    · refine yG hL Q t (a + 1) hnext fun hq => h1 ?_
      have hfe : (⟨(a + 1 + t) % L, mod_lt _ hL⟩ : Fin L) = ⟨(a + (t + 1)) % L, mod_lt _ hL⟩ :=
        Fin.ext (show (a + 1 + t) % L = (a + (t + 1)) % L by congr 1; omega)
      exact hfe ▸ hq
    · refine ⟨⟨a % L, mod_lt a hL⟩, h0, ?_⟩
      have h2 : (a % L + 1) % L = (a + 1) % L := by rw [add_mod, mod_mod, ← add_mod]
      simpa only [h2] using hnext
private lemma y08 (n : ℕ) {C : List (y1 (n + 1) ((n + 2) ^ 2 + 2))}
    (hC : IsSimpleCycle (openBookSeq n) C) :
    ∃ p : Fin ((n + 2) ^ 2 + 2), ∀ u ∈ C, ¬ y8 p u := by
  let P : ℕ := (n + 2) ^ 2 + 2; have hP : 0 < P := succ_pos _; rcases hC with ⟨hlen, hnodup, hadj⟩
  have h1 : 0 < C.length := by omega
  have h4 : Function.Injective C.get := nodup_iff_injective_get.mp hnodup
  by_cases hsp : ∃ i₀ : Fin C.length, ∃ x₀ : Fin (n + 2), C.get i₀ = .spine x₀
  · rcases hsp with ⟨i₀, x₀, hi₀⟩; let h3 : Fin C.length → Fin C.length := fun s =>
      ⟨(s.1 + C.length - 1) % C.length, mod_lt _ h1⟩
    let Sidx : Set (Fin C.length) := {s | ∃ x : Fin (n + 2), C.get s = .spine x}
    let f : Fin C.length → Fin P := fun s => match C.get (h3 s) with
      | .spine _ => ⟨0, hP⟩ | .page p _ _ => p
    let g : Fin C.length → Fin (n + 2) := fun s => y2 (C.get s)
    have h7 : InjOn g Sidx := fun s₁ ⟨x₁, hx₁⟩ s₂ ⟨x₂, hx₂⟩ hgs => by
      have hxx : x₁ = x₂ := by dsimp only [g] at hgs; rwa [hx₁, hx₂] at hgs
      exact h4 (by rw [hx₁, hx₂, hxx])
    have h5 : Sidx.Finite := Set.toFinite Sidx; have h8 : Sidx.ncard ≤ n + 2 := by
      have h2 := ncard_le_ncard (subset_univ (g '' Sidx)) finite_univ
      rw [InjOn.ncard_image h7, ncard_univ, card_fin] at h2; exact h2
    have u2 : ∃ p : Fin P, p ∉ f '' Sidx := by
      by_contra h9; have hle := le_trans (ncard_le_ncard
        (fun p _ => of_not_not fun hp => h9 ⟨p, hp⟩ : (Set.univ : Set (Fin P)) ⊆ f '' Sidx)
        (h5.image f)) (le_trans (ncard_image_le h5) h8)
      have := le_self_pow (by omega : 2 ≠ 0) (n + 2)
      rw [ncard_univ, card_fin] at hle; change (n + 2) ^ 2 + 2 ≤ n + 2 at hle; omega
    rcases u2 with ⟨p, hpnot⟩; refine ⟨p, fun u hu hup => ?_⟩
    rcases mem_iff_get.mp hu with ⟨j, rfl⟩; let t : ℕ := i₀.1 + C.length - j.1
    have u0 : (j.1 + t) % C.length = i₀.1 := by
      have u3 : j.1 + t = i₀.1 + C.length := (by omega); rw [u3, add_mod_right, mod_eq_of_lt i₀.2]
    rcases yG h1 (fun k => y8 p (C.get k)) t j.1
        (by simpa only [mod_eq_of_lt j.2] using hup)
        (by
          have he : (⟨(j.1 + t) % C.length, mod_lt _ h1⟩ : Fin C.length) = i₀ := Fin.ext u0
          rw [he, hi₀]; exact fun h => h) with ⟨k, hk1, hk2⟩
    let s : Fin C.length := ⟨(k.1 + 1) % C.length, mod_lt _ h1⟩
    rcases yw hk1 hk2 (hadj k) with ⟨_, xs, hxs⟩; have u1 : h3 s = k := by
      apply Fin.ext; dsimp only [h3, s]
      by_cases hkl : k.1 + 1 < C.length
      · rw [mod_eq_of_lt hkl]; have heq : k.1 + 1 + C.length - 1 = k.1 + C.length := by omega
        rw [heq, add_mod_right, mod_eq_of_lt k.2]
      · have hke : k.1 + 1 = C.length := by omega
        rw [hke, mod_self, Nat.zero_add, mod_eq_of_lt (by omega)]; omega
    have hfs : f s = p := by
      dsimp only [f]; rw [u1]
      cases hck : C.get k with
      | spine _ => rw [hck] at hk1; exact False.elim hk1
      | page _ _ _ => rw [hck] at hk1; exact hk1
    exact hpnot ⟨s, ⟨xs, hxs⟩, hfs⟩
  · have h6 : ∀ i : Fin C.length, ∀ x : Fin (n + 2), C.get i ≠ .spine x :=
      fun i x h => hsp ⟨i, x, h⟩
    have h0 : ∃ p₀ : Fin P, y8 p₀ (C.get ⟨0, h1⟩) := by
      cases hc0 : C.get ⟨0, h1⟩ with
      | spine x => exact False.elim (h6 ⟨0, h1⟩ x hc0)
      | page p₀ _ _ => exact ⟨p₀, rfl⟩
    rcases h0 with ⟨p₀, hp₀⟩
    have h9 : ∀ (m : ℕ) (hm : m < C.length), y8 p₀ (C.get ⟨m, hm⟩) := by
      intro m; induction m with
      | zero => exact fun _ => hp₀
      | succ m ih =>
        intro hm; by_contra hnot
        have hfe : (⟨(m + 1) % C.length, mod_lt _ h1⟩ : Fin C.length) = ⟨m + 1, hm⟩ :=
          Fin.ext (mod_eq_of_lt hm)
        rcases yw (ih (lt_of_succ_lt hm)) (hfe.symm ▸ hnot)
          (hadj ⟨m, lt_of_succ_lt hm⟩) with ⟨_, x, hx⟩
        exact h6 ⟨m + 1, hm⟩ x (hfe ▸ hx)
    refine ⟨if p₀.1 = 0 then ⟨1, succ_lt_succ (succ_pos _)⟩ else ⟨0, hP⟩, fun u hu hup => ?_⟩
    rcases mem_iff_get.mp hu with ⟨j, rfl⟩; have hj0 := h9 j.1 j.2
    cases hcj : C.get j with
    | spine _ => rw [hcj] at hup; exact hup
    | page _ _ _ =>
      have hv := congrArg Fin.val (show p₀ = _ from (hcj ▸ hj0 : _ = p₀).symm.trans (hcj ▸ hup))
      by_cases hp0 : p₀.1 = 0
      · rw [if_pos hp0] at hv; exact absurd (hp0.symm.trans hv) Nat.zero_ne_one
      · rw [if_neg hp0] at hv; exact hp0 hv

/-- Every graph `openBookSeq n = Book(n + 1, (n + 2)^2 + 2)` contains an `(n + 1)`-dense simple
cycle, and has no `n`-dense simple cycle. -/
theorem openBook_exact_cycle_radius (n : ℕ) : (∃ C : List (OpenBookVert (n + 1) ((n + 2) ^ 2 + 2)),
      IsSimpleCycle (openBookSeq n) C ∧ IsRDense (openBookSeq n) (n + 1) {v | v ∈ C}) ∧
    ¬ ∃ C : List (OpenBookVert (n + 1) ((n + 2) ^ 2 + 2)),
      IsSimpleCycle (openBookSeq n) C ∧ IsRDense (openBookSeq n) n {v | v ∈ C} := by
  refine ⟨y01 n, fun ⟨C, hC, hDense⟩ => ?_⟩
  rcases y08 n hC with ⟨p, hmiss⟩
  rcases hDense (.page p ⟨0, succ_pos _⟩ ⟨n, lt_succ_self n⟩) with ⟨u, huC, w, hw⟩
  have htot : n + 1 + y0 u ≤ n := le_trans (yr (p := p) w rfl (hmiss u huC)) hw; omega

/-- The triangulated open-book sequence `openBookSeq` is not weakly hamiltonian. -/
theorem openBook_not_weakly_hamiltonian : ¬ IsWeaklyHamiltonian openBookSeq :=
  fun ⟨R, hR⟩ => (openBook_exact_cycle_radius R).2 (hR R)

/-- The triangulated open-book sequence `openBookSeq` is not asymptotically hamiltonian. -/
theorem openBook_not_asymptotically_hamiltonian : ¬ IsAsymptoticallyHamiltonian openBookSeq :=
  fun h => let ⟨_, R, hR⟩ := h 0; let ⟨C, hC, hD, _⟩ := hR R
    (openBook_exact_cycle_radius R).2 ⟨C, hC, hD⟩
private def y6 (n P d : ℕ) : Set (y1 n P) := {v | y0 v = 0 ∨ (d + 1) ∣ (y2 v).1}
private lemma y05 (n P d : ℕ) : IsRDense (y4 n P) d (y6 n P d) := fun v => by
  cases v with
  | spine x => exact ⟨.spine x, Or.inl rfl, ⟨.nil, zero_le d⟩⟩
  | page p x y =>
    let q : ℕ := (d + 1) * (x.1 / (d + 1))
    have h0 : q < n + 1 := lt_of_le_of_lt (mul_div_le x.1 (d + 1)) x.2
    have h1 : q + x.1 % (d + 1) = x.1 := div_add_mod x.1 (d + 1)
    have h2 : x.1 % (d + 1) < d + 1 := mod_lt x.1 (succ_pos d)
    rcases yt p x ⟨q, h0⟩ (y.1 + 1) y.2 with ⟨w, hw, _⟩
    exact ⟨.page p ⟨q, h0⟩ y, Or.inr (dvd_mul_right (d + 1) _), w,
      le_trans hw (by unfold y3; dsimp only; omega)⟩
private def yM {n P : ℕ} : y1 n P → y1 n P → Prop
  | .spine x₁, .spine x₂ => x₁.1 + 1 = x₂.1 ∨ x₂.1 + 1 = x₁.1
  | .spine x₁, .page _ x₂ y₂ => x₁ = x₂ ∧ y₂.1 = 0
  | .page _ x₁ y₁, .spine x₂ => x₁ = x₂ ∧ y₁.1 = 0
  | .page p₁ x₁ y₁, .page p₂ x₂ y₂ => p₁ = p₂ ∧ x₁ = x₂ ∧ (y₁.1 + 1 = y₂.1 ∨ y₂.1 + 1 = y₁.1)
private def y9 (n P d : ℕ) : SimpleGraph (y6 n P d) where
  Adj a b := yM a.1 b.1
  symm := ⟨fun a b h => by
    rcases a with ⟨u, _⟩; rcases b with ⟨v, _⟩; cases u <;> cases v
    · exact h.symm
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun ⟨u, _⟩ => by
    cases u with
    | spine _ => dsimp only [yM]; omega
    | page _ _ _ => rintro ⟨_, _, h⟩; omega⟩
private lemma yR (n P d : ℕ) : y9 n P d ≤ (y4 n P).induce (y6 n P d) := by
  rintro ⟨u, _⟩ ⟨v, _⟩ h; cases u <;> cases v
  · exact h
  · exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val h.1, by rw [h.2]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val h.1, by rw [h.2]⟩)))
  · rcases h with ⟨hp, hx, hy1 | hy2⟩
    · exact ⟨hp, Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val hx, by omega⟩))⟩
    · exact ⟨hp, Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val hx, by omega⟩)))⟩
private def yc {n P : ℕ} : y1 n P → ℕ
  | .spine x => x.1 | .page _ x y => x.1 + y.1 + 1
private def yq {n P d : ℕ} : y6 n P d → y6 n P d
  | ⟨.spine ⟨0, _⟩, _⟩ => ⟨.spine ⟨0, zero_lt_succ n⟩, Or.inl rfl⟩
  | ⟨.spine ⟨m + 1, hm⟩, _⟩ => ⟨.spine ⟨m, lt_of_succ_lt hm⟩, Or.inl rfl⟩
  | ⟨.page _ x ⟨0, _⟩, _⟩ => ⟨.spine x, Or.inl rfl⟩
  | ⟨.page p x ⟨m + 1, hm⟩, ha⟩ =>
      ⟨.page p x ⟨m, lt_of_succ_lt hm⟩, Or.inr (ha.resolve_left (succ_ne_zero _))⟩
private lemma yW {n P d : ℕ} {a : y6 n P d}
    (ha : a ≠ ⟨.spine ⟨0, zero_lt_succ n⟩, Or.inl rfl⟩) :
    yc (yq a).1 + 1 = yc a.1 ∧ (y9 n P d).Adj a (yq a) := by
  rcases a with ⟨u, hu⟩
  cases u with
  | spine x =>
    rcases x with ⟨_ | m, hx⟩
    · exact False.elim (ha rfl)
    · exact ⟨rfl, Or.inr rfl⟩
  | page p x y =>
    rcases y with ⟨_ | m, hy⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, Or.inr rfl⟩
private lemma yX {n P d : ℕ} {a b : y6 n P d}
    (hab : (y9 n P d).Adj a b) (hle : yc b.1 ≤ yc a.1) :
    b = yq a := by
  rcases a with ⟨_ | ⟨p₁, x₁, _ | m⟩, _⟩ <;> rcases b with ⟨_ | ⟨p₂, x₂, y₂⟩, _⟩ <;>
    dsimp only [yc] at hle
  · rename_i x₁ _ x₂ _; rcases x₁ with ⟨_ | m, _⟩
    · change 0 + 1 = x₂.1 ∨ x₂.1 + 1 = 0 at hab; dsimp only at hle; omega
    · rcases hab with h | h
      · dsimp only at h hle; omega
      · exact Subtype.ext (congrArg OpenBookVert.spine (Fin.ext (by dsimp only at h ⊢; omega)))
  · have := congrArg Fin.val hab.1; omega
  · exact Subtype.ext (congrArg OpenBookVert.spine hab.1.symm)
  · rcases hab with ⟨_, hx, _⟩; have := congrArg Fin.val hx; dsimp only at *; omega
  · exact absurd hab.2 (succ_ne_zero _)
  · rcases hab with ⟨rfl, rfl, h | h⟩
    · dsimp only at h hle; omega
    · exact Subtype.ext (congrArg (OpenBookVert.page p₁ x₁) (Fin.ext (by dsimp only at h ⊢; omega)))
private lemma yI {α : Type*} (f : α → ℕ) : ∀ {l : List α}, l ≠ [] → ∃ u ∈ l, ∀ z ∈ l, f z ≤ f u
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨x, mem_cons_self, fun _ h => (List.mem_singleton.mp h) ▸ le_rfl⟩
  | x :: y :: r, _ =>
    let ⟨u, hu, hm⟩ := yI f (cons_ne_nil y r)
    if h : f u ≤ f x then ⟨x, mem_cons_self, fun z hz => (List.mem_cons.mp hz).elim
      (fun e => e ▸ le_rfl) fun hz => le_trans (hm z hz) h⟩
    else ⟨u, mem_cons_of_mem x hu, fun z hz => (List.mem_cons.mp hz).elim
      (fun e => e ▸ le_of_lt (Nat.not_le.mp h)) (hm z)⟩
private lemma y06 (n P d : ℕ) : (y9 n P d).IsTree := by
  let H := y9 n P d; let r : y6 n P d := ⟨.spine ⟨0, zero_lt_succ n⟩, Or.inl rfl⟩
  have h8 : ∀ (m : ℕ) (a : y6 n P d), yc a.1 ≤ m → H.Reachable a r := by
    intro m; induction m with
    | zero =>
      rintro ⟨u, hu⟩ ha
      cases u with
      | spine x =>
        have hxr : (⟨.spine x, hu⟩ : y6 n P d) = r :=
          Subtype.ext (congrArg OpenBookVert.spine (Fin.ext (eq_zero_of_le_zero ha)))
        rw [hxr]
      | page _ _ _ => simp only [yc] at ha; omega
    | succ m ih =>
      intro a ha
      by_cases har : a = r
      · rw [har]
      · rcases yW har with ⟨hd, hadj⟩
        exact (Adj.reachable hadj).trans (ih (yq a) (by omega))
  let u0 : DecidableEq (y6 n P d) := fun a b => decidable_of_iff (ye n P a.1 = ye n P b.1)
      ((ye n P).injective.eq_iff.trans Subtype.ext_iff.symm)
  have h9 : ∀ {V : Type} [DecidableEq V] (K : SimpleGraph V) (dep : V → ℕ) (par : V → V),
      (∀ {a b : V}, K.Adj a b → dep b ≤ dep a → b = par a) → K.IsAcyclic := by
    intro V _ K dep par hdown v c hc; rcases yI dep c.support_ne_nil with ⟨u, hu, hmax⟩
    have h0 : ∀ z ∈ (c.rotate u hu).support, dep z ≤ dep u := fun z hz => by
      rw [Walk.rotate, Walk.support_append] at hz; rcases mem_append.mp hz with h1 | h2
      · exact hmax z (Walk.support_dropUntil_subset_support c hu h1)
      · exact hmax z (c.support_takeUntil_subset_support hu (mem_of_mem_tail h2))
    have hc' : (c.rotate u hu).IsCycle := hc.rotate hu
    have h3 : 3 ≤ (c.rotate u hu).length := hc'.three_le_length
    have h4 : (c.rotate u hu).edges.Nodup := hc'.edges_nodup
    cases hcr : c.rotate u hu with
    | nil => rw [hcr, Walk.length_nil] at h3; omega
    | @cons _ w₁ _ h1 q =>
      rw [hcr] at h3 h4 h0
      have hw1 : w₁ = par u := hdown h1 (h0 w₁ (mem_cons_of_mem u q.start_mem_support))
      have h5 : s(u, w₁) ∉ q.edges := (nodup_cons.mp h4).1
      cases hqr : q.reverse with
      | nil =>
        have hql : q.length = 0 := by rw [← Walk.length_reverse, hqr, Walk.length_nil]
        rw [Walk.length_cons, hql] at h3; omega
      | @cons _ w₂ _ h2 rest =>
        have h7 : w₂ ∈ q.support := mem_reverse.mp (by
          rw [← Walk.support_reverse, hqr]; exact mem_cons_of_mem u rest.start_mem_support)
        have hw2 : w₂ = par u := hdown h2 (h0 w₂ (mem_cons_of_mem u h7))
        have h6 : s(u, w₂) ∈ q.edges := mem_reverse.mp (by
          rw [← Walk.edges_reverse, hqr]; exact mem_cons_self)
        rw [hw2, ← hw1] at h6; exact h5 h6
  exact ⟨@Connected.mk _ _ (fun a b => (h8 _ a (le_rfl)).trans (h8 _ b (le_rfl)).symm) ⟨r⟩,
    @h9 (y6 n P d) u0 H (fun z => yc z.1) yq (fun h1 h2 => yX h1 h2)⟩
private lemma yA {n P d : ℕ} (p : Fin P) {x : Fin (n + 1)} (hx : (d + 1) ∣ x.1) :
    ∀ h (hh : h ≤ n), y5 p x h hh ∈ y6 n P d
  | 0, _ => Or.inl rfl | _ + 1, _ => Or.inr hx
private lemma yJ {n P d : ℕ} (p : Fin P) {x : Fin (n + 1)} (hxd : (d + 1) ∣ x.1)
    (h₁ h₂ : ℕ) (hh₁ : h₁ ≤ n) (hh₂ : h₂ ≤ n) :
    ∃ w : (y9 n P d).Walk ⟨y5 p x h₁ hh₁, yA p hxd h₁ hh₁⟩
        ⟨y5 p x h₂ hh₂, yA p hxd h₂ hh₂⟩,
      ∀ z ∈ w.support, ∃ (h : ℕ) (hh : h ≤ n),
        min h₁ h₂ ≤ h ∧ h ≤ max h₁ h₂ ∧ z.1 = y5 p x h hh := by
  rcases ym (G := y9 n P d) (m := n)
      (fun h hh => ⟨y5 p x h hh, yA p hxd h hh⟩)
      (fun h _ => by
        cases h with | zero => exact ⟨rfl, rfl⟩ | succ _ => exact ⟨rfl, rfl, Or.inl rfl⟩)
      h₁ h₂ hh₁ hh₂ with ⟨w, _, hsup⟩
  exact ⟨w, fun z hz => let ⟨h, hh, h1, h2, he⟩ := hsup z hz
    ⟨h, hh, h1, h2, congrArg Subtype.val he⟩⟩
private lemma yK {n P d : ℕ} (u : y6 n P d) : ∃ w : (y9 n P d).Walk u ⟨.spine (y2 u.1), Or.inl rfl⟩,
      ∀ z ∈ w.support, y2 z.1 = y2 u.1 ∧ y0 z.1 ≤ y0 u.1 := by
  rcases u with ⟨_ | ⟨p, x, y⟩, huv⟩
  · exact ⟨Walk.nil, fun z hz => by rw [List.mem_singleton.mp hz]; exact ⟨rfl, le_rfl⟩⟩
  · rcases yJ (d := d) p (huv.resolve_left (succ_ne_zero _))
        (y.1 + 1) 0 y.2 (zero_le n) with ⟨w, hs⟩
    exact ⟨w, fun z hz => let ⟨h, hh, _, h2, e⟩ := hs z hz
      by rw [e, yi, y7]; exact ⟨rfl, by change h ≤ y.1 + 1; omega⟩⟩
private lemma y07 {d a b : ℕ} :
    (d + 1) ∣ a → (d + 1) ∣ b → y3 a b ≤ d → a = b := fun ⟨k₁, e₁⟩ ⟨k₂, e₂⟩ hc => by
  subst e₁; subst e₂; unfold y3 at hc; rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · have := mul_le_mul_left (d + 1) h; rw [mul_succ] at this; omega
  · rfl
  · have := mul_le_mul_left (d + 1) h; rw [mul_succ] at this; omega
private lemma y00 (n P d : ℕ) : IsDDInjectiveTree (y4 n P) d (2 * d)
      (y6 n P d) (y9 n P d) := by
  have h5 := y06 n P d; let h6 : DecidableEq (y6 n P d) := fun a b =>
    decidable_of_iff (ye n P a.1 = ye n P b.1)
      ((ye n P).injective.eq_iff.trans Subtype.ext_iff.symm)
  have h0 : ∀ {V : Type} [DecidableEq V] {K : SimpleGraph V}, K.IsAcyclic →
      ∀ {a b : V} (q p : K.Walk a b), p.IsPath → ∀ z ∈ p.support, z ∈ q.support := by
    intro V _ K hA a b q p hp z hz; have hss := (isAcyclic_iff_subsingleton_path.mp hA) a b
    have h9 : p = q.bypass := congrArg Subtype.val
      (@Subsingleton.elim _ hss ⟨p, hp⟩ ⟨q.bypass, q.bypass_isPath⟩)
    rw [h9] at hz; exact q.support_bypass_subset_support hz
  refine ⟨yR n P d, h5, fun x y ⟨wg, hwg⟩ p hp => ?_⟩
  have hxd : y3 (y2 x.1).1 (y2 y.1).1 ≤ d := le_trans (yk wg).1 hwg
  have hhd : y3 (y0 x.1) (y0 y.1) ≤ d := le_trans (yk wg).2 hwg
  by_cases hsame : ∃ (pg : Fin P) (ax bx : Fin (n + 1)) (ay by_ : Fin n),
      x.1 = .page pg ax ay ∧ y.1 = .page pg bx by_
  · rcases hsame with ⟨pg, ax, bx, ay, by_, hxe, hye⟩
    rcases x with ⟨_, hxm⟩; rcases y with ⟨_, hym⟩
    dsimp only at hxe hye hxd hhd wg; subst hxe; subst hye
    have h7 : (d + 1) ∣ ax.1 := hxm.resolve_left (succ_ne_zero _); have hab : ax = bx :=
      Fin.ext (y07 h7 (hym.resolve_left (succ_ne_zero _)) hxd)
    subst hab; rcases yJ (d := d) pg h7 (ay.1 + 1) (by_.1 + 1) ay.2 by_.2 with ⟨q, hsup⟩
    have hpsub := @h0 (y6 n P d) h6 _ h5.2 _ _ q p hp; rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    rcases hsup z₁ (hpsub z₁ hz₁) with ⟨h₁, hh₁, hmin₁, hmax₁, hz₁e⟩
    rcases hsup z₂ (hpsub z₂ hz₂) with ⟨h₂, hh₂, hmin₂, hmax₂, hz₂e⟩; rw [hz₁e, hz₂e]
    rcases yx pg ax h₁ h₂ hh₁ hh₂ with ⟨wv, hwv, _⟩
    exact ⟨wv, by dsimp only [y0] at hhd; unfold y3 at hhd hwv; omega⟩
  · have u0 : y0 x.1 + y0 y.1 ≤ d := by
      cases hxv : x.1 with
      | spine _ =>
        rw [hxv] at hhd; change y3 0 (y0 y.1) ≤ d at hhd
        change 0 + y0 y.1 ≤ d; unfold y3 at hhd; omega
      | page p₁ ax ay =>
        cases hyv : y.1 with
        | spine _ =>
          rw [hxv, hyv] at hhd; change y3 (ay.1 + 1) 0 ≤ d at hhd
          change ay.1 + 1 + 0 ≤ d; unfold y3 at hhd; omega
        | page p₂ bx by_ =>
          have hxp : y8 p₁ x.1 := by rw [hxv]; rfl
          have hyp : ¬ y8 p₁ y.1 := by
            rw [hyv]; exact fun he => hsame ⟨p₁, ax, bx, ay, by_, hxv, he ▸ hyv⟩
          rw [← hxv, ← hyv]; exact le_trans (yr wg hxp hyp) hwg
    rcases yK x with ⟨qx, hqx⟩; rcases yK y with ⟨qy, hqy⟩
    rcases ym (G := y9 n P d) (m := n)
        (fun k hk => ⟨.spine ⟨k, lt_succ_of_le hk⟩, Or.inl rfl⟩) (fun _ _ => Or.inl rfl)
        (y2 x.1).1 (y2 y.1).1
        (le_of_lt_succ (y2 x.1).2)
        (le_of_lt_succ (y2 y.1).2) with ⟨qs, _, hqs0⟩
    have hqs : ∀ z ∈ qs.support, y0 z.1 = 0 ∧ min (y2 x.1).1 (y2 y.1).1 ≤ (y2 z.1).1 ∧
        (y2 z.1).1 ≤ max (y2 x.1).1 (y2 y.1).1 := fun z hz => by
      rcases hqs0 z hz with ⟨k, hk, h1, h2, hze⟩
      rw [congrArg Subtype.val hze]; exact ⟨rfl, h1, h2⟩
    let q := qx.append (qs.append qy.reverse); have hpsub := @h0 (y6 n P d) h6 _ h5.2 _ _ q p hp
    have h8 : ∀ z ∈ q.support, z ∈ qx.support ∨ z ∈ qs.support ∨ z ∈ qy.support := fun z hz => by
      rw [Walk.support_append] at hz; rcases mem_append.mp hz with h1 | h2
      · exact Or.inl h1
      · have h2' := mem_of_mem_tail h2; rw [Walk.support_append] at h2'
        rcases mem_append.mp h2' with h3 | h4
        · exact Or.inr (Or.inl h3)
        · have h4' := mem_of_mem_tail h4; rw [Walk.support_reverse] at h4'
          exact Or.inr (Or.inr (mem_reverse.mp h4'))
    have hqP : ∀ z ∈ q.support, ((y2 z.1).1 = (y2 x.1).1 ∧ y0 z.1 ≤ y0 x.1) ∨
        (y0 z.1 = 0 ∧ min (y2 x.1).1 (y2 y.1).1 ≤ (y2 z.1).1 ∧
          (y2 z.1).1 ≤ max (y2 x.1).1 (y2 y.1).1) ∨
        ((y2 z.1).1 = (y2 y.1).1 ∧ y0 z.1 ≤ y0 y.1) :=
      fun z hz => (h8 z hz).imp (fun h => ⟨congrArg Fin.val (hqx z h).1, (hqx z h).2⟩) fun h =>
        h.imp (hqs z) fun h => ⟨congrArg Fin.val (hqy z h).1, (hqy z h).2⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩; refine ys (yO z₁.1 z₂.1) ?_
    have _ := hqP z₁ (hpsub z₁ hz₁); have _ := hqP z₂ (hpsub z₂ hz₂); unfold y3 at hxd ⊢; omega

/-- The triangulated open-book sequence `openBookSeq` has an asymptotic spanning tree family
with linear control `R(d) = d` and `D(d) = 2d`. -/
theorem openBook_has_asymptotic_spanning_tree : HasAsymptoticSpanningTree openBookSeq :=
  fun d => ⟨2 * d, d, fun i => ⟨y6 (i + 1) ((i + 2) ^ 2 + 2) d, y9 (i + 1) ((i + 2) ^ 2 + 2) d,
     y05 (i + 1) ((i + 2) ^ 2 + 2) d, y00 (i + 1) ((i + 2) ^ 2 + 2) d⟩⟩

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
      ¬ IsAsymptoticallyHamiltonian G :=
  ⟨fun n => OpenBookVert (n + 1) ((n + 2) ^ 2 + 2),
   fun n => Fintype.ofEquiv _ (ye (n + 1) ((n + 2) ^ 2 + 2)).symm,
   openBookSeq,
   fun n => (openBook_finite_connected (n + 1) ((n + 2) ^ 2 + 2)).2,
   fun n => openBook_k_generated (n + 1) ((n + 2) ^ 2 + 2) 3 (le_rfl),
   openBook_asymptotically_k_connected,
   openBook_has_asymptotic_spanning_tree,
   openBook_not_asymptotically_tough,
   openBook_not_weakly_hamiltonian,
   openBook_not_asymptotically_hamiltonian⟩
end P114

end Arxiv261009992

end
