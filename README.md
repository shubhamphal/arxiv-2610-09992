# Asymptotic Hamiltonicity of Hypercubes, Dominating Induced Cycles, and Coarse Toughness Thresholds (arXiv:2610.09992)

Self-contained Lean 4 and Mathlib resolution of four open problems on asymptotic connectivity, hamiltonicity, toughness, and asymptotic spanning trees posed by Agelos Georgakopoulos in [arXiv:2610.09992](https://arxiv.org/abs/2610.09992) (together with [MathOverflow 514865](https://mathoverflow.net/questions/514865), posed by Agelos), accompanied by the 22-page AMS LaTeX paper in `paper/arxiv_2610_09992.tex` (`paper/arxiv_2610_09992.pdf`).

## Main Results

1. **Problem 1.5 and Section 1.7 (Locally isometric dense cycles, asymptotic hamiltonicity, and asymptotic spanning trees of hypercubes).** Using a prefix-syndrome-disjoint binary BCH splice construction and self-contained characteristic-2 Weyl differencing, every Hamming hypercube `Q_n` (`n > 1`) contains an `R(d)`-dense, `d`-locally isometric simple cycle for an explicit dimension-independent radius `R(d)` (`Arxiv261009992.hypercube_locally_isometric_dense_cycle`). Consequently `(Q_n)_{n > 1}` is asymptotically hamiltonian with sharp identity injectivity `D(d) = d` (`Arxiv261009992.hypercube_asymptotically_hamiltonian_sharp`, `Arxiv261009992.hypercube_asymptotically_hamiltonian`), and `(Q_n)_{n >= 1}` admits an asymptotic spanning tree family (`Arxiv261009992.hypercube_has_asymptotic_spanning_tree`), with matching lower bounds `d <= 2R + D` and `d <= 2R` (`Arxiv261009992.hypercube_control_lower_bound`, `Arxiv261009992.hypercube_locally_isometric_radius_lower_bound`).
2. **Problem 1.6 and MathOverflow 514865 (Universal 2-dense and power-of-two dominating induced cycles).** Using a mutation-free shortened Reed-Muller `R(m - 2, m)` ordered basis, every `Q_n` (`n > 1`) contains a `2`-dense induced cycle (`Arxiv261009992.hypercube_two_dense_induced_cycle`, `Arxiv261009992.hypercube_universal_dense_induced_cycle`), every `Q_{2^m}` (`m >= 1`) contains a `1`-dense induced cycle of length `2^{2^m - m + 1}` achieving exact minimum radius `1` for `m >= 2` and size optimality within a factor of `2` (`Arxiv261009992.hypercube_pow_two_dominating_induced_cycle`, `Arxiv261009992.hypercube_no_zero_dense_induced_cycle`, `Arxiv261009992.hypercube_dominating_induced_cycle_card_lower`), and every `Q_n` (`n >= 1`) contains a `3`-dense induced path, improved to `2`-dense on `Q_{2^m}` (`Arxiv261009992.hypercube_three_dense_induced_path`, `Arxiv261009992.hypercube_pow_two_two_dense_induced_path`).
3. **Problem 1.8 (Tough graphs avoiding `R`-dense cycles for all `t < 3/2`).** For all `r, s >= 1`, the iterated split-portal graph `splitPortalGraph r s` is finite and connected with exact Chvatal toughness `3s / (2s + 1)` and exact minimum cycle-covering radius `r` (`Arxiv261009992.splitPortal_exact_toughness`, `Arxiv261009992.splitPortal_exact_cycle_radius`), so for every `t < 3/2` and `R >= 0` there exists a finite connected `t`-tough graph admitting no `R`-dense simple cycle (`Arxiv261009992.tough_no_dense_cycle_below_three_halves`).
4. **Problem 1.14, second question (Refutation at sharp `k = 3`).** The triangulated open-book graphs `openBookSeq n = openBookGraph (n + 1) ((n + 2)^2 + 2)` are finite, connected, `3`-generated, and asymptotically `k`-connected for every `k >= 0`, and admit an asymptotic spanning tree family, yet are not asymptotically `t`-tough for any `t > 0` and have exact cycle-covering radius `n + 1`, so the sequence is neither weakly nor asymptotically hamiltonian (`Arxiv261009992.exists_three_generated_asymp_connected_not_asymp_hamiltonian`).

## Repository Layout

- `Arxiv261009992.lean` (8,399 lines): complete self-contained formalization over three Mathlib imports (`34` public definitions and inductive types, `29` exported theorems).
- `Challenge.lean` (506 lines), `Solution.lean`, and `comparator.json`: standalone problem interface and comparator specification covering all `29` exported theorems under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `paper/arxiv_2610_09992.tex` and `paper/arxiv_2610_09992.pdf`: 22-page companion AMS LaTeX paper.
- `formalization.yaml`: structured project and statement-alignment metadata.

## Verification

```sh
lake exe cache get
lake build
```

All `29` exported theorems compile without `sorry`, `decide`, `native_decide`, heartbeat overrides, or custom axioms, depending only on `propext`, `Classical.choice`, and `Quot.sound`.

## License

Apache License 2.0 (`LICENSE`).
