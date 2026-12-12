# Polylogarithmic toughness, Hamilton-connectedness, and spanning linkages

[![Lean 4 CI](https://github.com/davidtorcivia/polylog-toughness/actions/workflows/ci.yml/badge.svg)](https://github.com/davidtorcivia/polylog-toughness/actions/workflows/ci.yml)

Manuscript and complete, **100% unconditional Lean 4 formalization** (Lean `v4.33.1`, Mathlib `v4.33.1`, **26,128 lines**, zero `sorry`, zero custom axioms, zero probabilistic oracles, zero external black-box hypotheses) of:

> **Polylogarithmic toughness, Hamilton-connectedness, and spanning linkages**
> David Torcivia

## Main Certified Theorems

All four main theorems of the paper — including every probabilistic, topological, and linear-algebraic lemma used in their proofs (Aharoni–Berger over $\mathbb{F}_2$, finite Christoph–Hunter–Sudakov thinning-and-sprinkling, dense-side linear-toughness $j$-linkage, Lovász local lemma, integer max-flow/min-cut, vertex Menger, and convex price-capacity) — are proved unconditionally in Lean 4 depending exclusively on `[propext, Classical.choice, Quot.sound]`:

| Paper Result | Lean Declaration | Module |
|---|---|---|
| **Theorem 1.1** ($\tau(G) \ge T(n)/2^{40} \implies$ Hamilton-connected & Hamiltonian, $T(n) = 2^{520} L^6 A^8$) | `theorem_1_1`, `theorem_1_1_hamiltonian` | `PolylogToughness/MainTheorem.lean` |
| **Theorem 1.2(1)** (Deletion resilience) | `theorem_1_2_deletion_resilience`, `theorem_1_2_deletion_resilience_le` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.2(2)** (Spanning $k$-linkages up to $\tau/65536$ & sharpness witness) | `theorem_1_2_spanning_linkages`, `theorem_1_2_spanning_linkages_complete`, `theorem_1_2_linkage_sharpness` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.2(3)** (Exact binary Hamilton-cycle span $W(G)$ & $2j$-cycle differences) | `theorem_1_2_binary_span_odd`, `theorem_1_2_binary_span_even`, `theorem_1_2_even_cycle_diff` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.2(4)** (Prescribed path and cycle lengths) | `theorem_1_2_prescribed_path`, `theorem_1_2_prescribed_cycle` | `PolylogToughness/Consequences.lean` |
| **Theorem 1.3(1)** (Almost-spanning paths & cycles at $2^{160} L A$) | `theorem_1_3_almost_spanning`, `theorem_1_3_almost_spanning_cycle` | `PolylogToughness/LocalTheorems.lean` |
| **Theorem 1.3(2)** (Local switch lists: Hamilton-connectedness, spanning linkages, clique-partition & VT examples) | `theorem_1_3_local_hc`, `theorem_1_3_local_linkage`, `theorem_1_3_clique_partition_example`, `theorem_1_3_vt_example` | `PolylogToughness/LocalTheorems.lean` |
| **Theorem 1.4(1)–(2)** (Girth-entropy $\Omega(q^2/\ln q)$, block-ring separations $\Omega(\ell^3/\lambda^2), \Omega(\ell^3), \Omega(\ell^7/\lambda^4)$, and correlated-tree separation realization) | `theorem_1_4_part1`, `theorem_1_4_part2`, `theorem_1_4_separation_realization` | `PolylogToughness/Barriers.lean` |

## Repository Layout

- `paper/` — 23-page LaTeX manuscript (`main.tex`, `main.pdf`, `sec_*.tex`, `references.bib`).
- `PolylogToughness/` — 17 Lean 4 modules (plus root `PolylogToughness.lean`), totaling 26,128 lines:
  - `Defs.lean` (529 lines): graph invariants, parameters (`Lparam`, `Aparam`, `Tparam`, `Fpot`, `PhiPrice`), switches, binary cycle spaces (`ZSpace`, `Z0Space`, `WSpace`), and finite probability (`FinDist`).
  - `ParameterArith.lean` (1,026 lines): all exact numerical, logarithmic, exponential, and asymptotic inequalities.
  - `Elementary.lean` (1,223 lines): Proposition 2.1 (toughness basics) and Proposition 2.2(1)–(4) (convex price-capacity, exponential tails, integer max-flow/min-cut, Hall, vertex Menger, Lovász local lemma).
  - `Transversal.lean` (1,265 lines): Lemma 2.4 (self-contained $\mathbb{F}_2$-homology proof of the Aharoni–Berger transversal test).
  - `ExtractionAndRoutes.lean` (1,608 lines): Lemmas 3.1 and 3.2 (one-potential extraction and two-cutoff routes/cycles).
  - `SwitchAndJoining.lean` (1,457 lines): simultaneous switch substitution, Lemma 3.3(1) reflection switches, Lemma 5.2 tree joining, and Lemma 7.2 tree compression.
  - `MenusAndPacking.lean` (2,210 lines): Lemma 3.3(2)–(3) menus/overlap, Lemma 3.4 deletion-pricing, and Lemma 3.5 sequential forced-run packing.
  - `Thinning.lean` (2,234 lines): Lemma 4.1(1)–(2) finite thinning-and-sprinkling & stability, Lemma 4.2 seed projection & disjoint degree-64 trees, and Corollary 4.3.
  - `CutSampling.lean` (1,149 lines): Lemma 4.4 spanning-tree mixture, independent edge-copy cut sampling, and exact product MGF.
  - `OrdinaryLinkage.lean` (1,161 lines): self-contained unconditional proof that every noncomplete $32j$-tough graph is $j$-linked.
  - `BinarySpan.lean` (1,008 lines): Lemma 6.2 twelve-cores exact binary Hamilton-cycle span, even-cycle differences, and $K_n$.
  - `GirthEntropy.lean` (1,013 lines): Lemma 8.1 girth-entropy $\Omega(q^2/\ln q)$ switch lower bound.
  - `BlockRing.lean` (2,276 lines): Lemmas 8.2 and 8.3 unified colored block-ring family and layer-counting lower bounds.
  - `MainTheorem.lean` (3,597 lines): Lemma 4.5 fresh-pool correlated trees, Lemma 5.1 $L$-round preparation cascade, and Theorem 1.1.
  - `Consequences.lean` (810 lines): Theorem 1.2(1)–(4).
  - `LocalTheorems.lean` (3,084 lines): Lemmas 7.1 and 7.3, and Theorem 1.3(1)–(2).
  - `Barriers.lean` (461 lines): Theorem 1.4(1)–(2) and formal realization separating correlated trees from independent marginal layers.
- `scripts/` — 14 standalone Python 3 finite verification scripts.

## Reproducing the Build & Verification

```bash
lake build PolylogToughness
```

CI (`.github/workflows/ci.yml`) runs an automated escape-hatch scan, builds `PolylogToughness`, and verifies `#print axioms` across 53 exported theorems and lemmas against `{propext, Classical.choice, Quot.sound}`.
