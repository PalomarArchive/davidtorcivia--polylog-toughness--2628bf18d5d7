# Polylogarithmic toughness, Hamilton-connectedness, and spanning linkages

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25112868.svg)](https://doi.org/10.5281/zenodo.25112868)
[![Lean 4 CI](https://github.com/davidtorcivia/polylog-toughness/actions/workflows/ci.yml/badge.svg)](https://github.com/davidtorcivia/polylog-toughness/actions/workflows/ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue)
![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)

Manuscript and complete, **100% unconditional Lean 4 formalization** (Lean `v4.33.1`, Mathlib `v4.33.1`, release `v1.0.1`, **19 Lean files / 26,638 lines**, zero `sorry`, zero custom axioms, zero probabilistic oracles, zero external black-box hypotheses) of:

> **Polylogarithmic toughness, Hamilton-connectedness, and spanning linkages**
> David Torcivia

**Status:** No human has reviewed the Lean statement or proof, and the manuscript has not been refereed.

## Abstract

Chvátal conjectured that some constant toughness forces Hamiltonicity; for general $n$-vertex graphs, the classical Chvátal–Erdős threshold was $\sqrt{n/2} + O(1)$, and an earlier preprint by the author lowered this to $n^{2/9 + o(1)}$. We prove that polylogarithmic toughness—specifically $O((\ln n)^6 (\ln\ln n)^8)$—already implies Hamilton-connectedness, and hence Hamiltonicity. At the same threshold we deduce deletion resilience, spanning $k$-linkages up to linear order $k = \Theta(\tau(G))$ (sharp up to a constant factor), prescribed path and cycle lengths, and exact generation of the binary cycle space by Hamilton cycles. We also show that toughness $O(\ln n \cdot \ln\ln n)$ guarantees paths and cycles through all but $o(n)$ vertices between any two prescribed ends, improving the $\omega(\log^3 n)$ almost-spanning bound of Christoph, Hunter, and Sudakov, together with exact Hamilton-connectedness when vertices admit bounded-size local absorbers. A matching barrier on a high-girth block-ring family shows why correlated trees, rather than independent random layers, are required. All main theorems, including their probabilistic and topological ingredients, are formally verified unconditionally in Lean 4.

## Main Certified Theorems

All main theorems of the paper — including every probabilistic, topological, and linear-algebraic lemma used in their proofs (Aharoni–Berger over $\mathbb{F}_2$, finite Christoph–Hunter–Sudakov thinning-and-sprinkling, dense-side linear-toughness $j$-linkage avoiding any dependence on Thomas–Wollan, Lovász local lemma, integer max-flow/min-cut, vertex Menger, and convex price-capacity), a bridge directly against Mathlib's `SimpleGraph.Walk.IsHamiltonian` and `SimpleGraph.IsHamiltonian`, and explicit non-vacuity witnesses via $K_n - e$ — are proved unconditionally in Lean 4 depending exclusively on `[propext, Classical.choice, Quot.sound]`:

| Paper Result | Lean Declaration(s) | Module |
|---|---|---|
| **Theorem 1.1** ($\tau(G) \ge T(n)/2^{40}$ and $\tau(G) \ge T(n) \implies$ Hamilton-connected & Hamiltonian, $T(n) = 2^{520} L^6 A^8$) | `theorem_1_1`, `theorem_1_1_at_T`, `theorem_1_1_hamiltonian` | `PolylogToughness/MainTheorem.lean` |
| **Theorem 1.1 (Mathlib bridge)** (directly in Mathlib's `Walk.IsHamiltonian` and `SimpleGraph.IsHamiltonian`) | `theorem_1_1_mathlib_hamiltonian_path`, `theorem_1_1_mathlib_hamiltonian`, `theorem_1_1_at_T_mathlib_*` | `PolylogToughness/MathlibBridge.lean` |
| **Non-vacuity witnesses** ($K_n - e$ noncomplete with $\tau = (n-2)/2$ exceeding $T(n)/2^{40}$ for $n \ge 2^{570}$, $T(n)$ for $n \ge 2^{615}$, and $2^{160} L A$ for $n \ge 2^{180}$) | `nonvacuous_theorem_1_1`, `nonvacuous_theorem_1_1_at_T`, `nonvacuous_theorem_1_3` | `PolylogToughness/MathlibBridge.lean` |
| **Theorem 1.2(1)** (Deletion resilience) | `theorem_1_2_deletion_resilience`, `theorem_1_2_deletion_resilience_le` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.2(2)** (Spanning $k$-linkages up to $\tau/65536$ & sharpness witness) | `theorem_1_2_spanning_linkages`, `theorem_1_2_spanning_linkages_complete`, `theorem_1_2_linkage_sharpness` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.2(3)** (Exact binary Hamilton-cycle span $W(G)$ & $2j$-cycle differences) | `theorem_1_2_binary_span_odd`, `theorem_1_2_binary_span_even`, `theorem_1_2_even_cycle_diff` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.2(4)** (Prescribed path and cycle lengths) | `theorem_1_2_prescribed_path`, `theorem_1_2_prescribed_cycle` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.3(1)** (Almost-spanning paths & cycles at $2^{160} L A$) | `theorem_1_3_almost_spanning`, `theorem_1_3_almost_spanning_cycle` | `PolylogToughness/LocalTheorems.lean` |
| **Theorem 1.3(2)** (Local switch lists: Hamilton-connectedness, spanning linkages, clique-partition & VT examples) | `theorem_1_3_local_hc`, `theorem_1_3_local_linkage`, `theorem_1_3_clique_partition_example`, `theorem_1_3_vt_example` | `PolylogToughness/LocalTheorems.lean` |
| **Theorem 8.1(1)–(2)** (Girth-entropy $\Omega(q^2/\ln q)$, block-ring separations $\Omega(\ell^3/\lambda^2), \Omega(\ell^3), \Omega(\ell^7/\lambda^4)$, and correlated-tree separation realization) | `theorem_8_1_part1`, `theorem_8_1_part2`, `theorem_8_1_separation_realization` (aliases of `theorem_1_4_*`) | `PolylogToughness/Barriers.lean` |

## Repository Layout

- `paper/` — 28-page LaTeX manuscript (`main.tex`, `main.pdf`, `sec_*.tex`, `references.bib`), including Appendix B reproducing the verbatim core Lean 4 definitions and headline theorem statements.
- `PolylogToughness.lean` (18 lines) + `PolylogToughness/` (18 modules, 26,620 lines) — **19 Lean 4 files, 26,638 lines total**:
  - `Defs.lean` (529 lines): graph invariants, parameters (`Lparam`, `Aparam`, `Tparam`, `Fpot`, `PhiPrice`), switches, binary cycle spaces (`ZSpace`, `Z0Space`, `WSpace`), and finite probability (`FinDist`).
  - `ParameterArith.lean` (1,026 lines): Table 2 and Lemma 5.1 exact numerical, logarithmic, exponential, and asymptotic inequalities.
  - `Elementary.lean` (1,223 lines): Proposition 2.1 (toughness basics) and Proposition 2.3(1)–(4) (convex price-capacity, exponential tails, integer max-flow/min-cut, Hall, vertex Menger, Lovász local lemma).
  - `Transversal.lean` (1,265 lines): Lemma 2.4 (self-contained $\mathbb{F}_2$-homology proof of the Aharoni–Berger transversal test, Appendix A).
  - `Thinning.lean` (2,234 lines): Lemma 3.1(1)–(2) finite thinning-and-sprinkling & stability, Lemma 3.2 seed projection & disjoint degree-64 trees, and Corollary 3.3.
  - `SwitchAndJoining.lean` (1,457 lines): simultaneous switch substitution, Lemma 3.4 tree joining, Lemma 4.2 tree compression, and Lemma 5.4(1) reflection switches.
  - `LocalTheorems.lean` (3,084 lines): Lemmas 4.1 and 4.3, and Theorem 1.3(1)–(2).
  - `ExtractionAndRoutes.lean` (1,608 lines): Lemmas 5.2 and 5.3 (one-potential extraction and two-cutoff routes/cycles).
  - `MenusAndPacking.lean` (2,210 lines): Lemma 5.4(2)–(3) menus/overlap, Lemma 5.5 deletion-pricing, and Lemma 5.6 sequential forced-run packing.
  - `CutSampling.lean` (1,149 lines): Lemma 6.1 spanning-tree mixture, independent edge-copy cut sampling, and exact product MGF.
  - `MainTheorem.lean` (3,597 lines): Lemma 6.2 fresh-pool correlated trees, Lemma 6.3 $L$-round preparation cascade, and Theorem 1.1.
  - `OrdinaryLinkage.lean` (1,161 lines): self-contained unconditional proof that every noncomplete $32j$-tough graph is $j$-linked (replacing Thomas–Wollan inside the formalization).
  - `BinarySpan.lean` (1,008 lines): Lemma 7.1 twelve-cores exact binary Hamilton-cycle span, even-cycle differences, and $K_n$.
  - `Consequences.lean` (810 lines): Theorem 1.2(1)–(4).
  - `GirthEntropy.lean` (1,013 lines): Lemma 8.2 girth-entropy $\Omega(q^2/\ln q)$ switch lower bound.
  - `BlockRing.lean` (2,276 lines): Lemmas 8.3 and 8.5 unified colored block-ring family and layer-counting lower bounds.
  - `Barriers.lean` (466 lines): Theorem 8.1(1)–(2) (`theorem_8_1_*`, aliases of `theorem_1_4_*`) and formal realization separating correlated trees from independent marginal layers.
  - `MathlibBridge.lean` (504 lines): direct restatement of Theorem 1.1 against Mathlib's `Walk.IsHamiltonian` and `SimpleGraph.IsHamiltonian`, plus non-vacuity witnesses via $K_n - e$.
- `scripts/` — 14 standalone Python 3 finite verification scripts.

## Reproducing the Build & Verification

```bash
lake build PolylogToughness
tectonic paper/main.tex
```

CI (`.github/workflows/ci.yml`) runs an automated escape-hatch scan, builds `PolylogToughness`, and verifies `#print axioms` across all **64** exported theorems and lemmas against `{propext, Classical.choice, Quot.sound}`.
