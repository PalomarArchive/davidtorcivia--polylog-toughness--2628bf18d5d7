module

public import PolylogToughness

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

Every theorem compared by Comparator (see `comparator.json`) is already a declaration of the
`PolylogToughness` library with exactly the name and statement given in `Challenge.lean`, so this
module only imports the library. The definitions used in the statements live in
`PolylogToughness/Defs.lean` and are copied verbatim into `Challenge.lean`; Comparator checks that
every declaration used by a compared statement is identical in both environments.

| Challenge declaration | Library module |
|---|---|
| `PolylogToughness.Tparam_eq` | `PolylogToughness/Defs.lean` |
| `PolylogToughness.theorem_1_1` | `PolylogToughness/MainTheorem.lean` |
| `PolylogToughness.isHamiltonPath_iff_mathlib` | `PolylogToughness/MathlibBridge.lean` |
| `PolylogToughness.theorem_1_1_mathlib_hamiltonian_path` | `PolylogToughness/MathlibBridge.lean` |
| `PolylogToughness.theorem_1_1_mathlib_hamiltonian` | `PolylogToughness/MathlibBridge.lean` |
| `PolylogToughness.nonvacuous_theorem_1_1` | `PolylogToughness/MathlibBridge.lean` |
| `PolylogToughness.nonvacuous_theorem_1_3` | `PolylogToughness/MathlibBridge.lean` |
| `PolylogToughness.theorem_1_2_deletion_resilience` | `PolylogToughness/Consequences.lean` |
| `PolylogToughness.theorem_1_2_binary_span_odd` | `PolylogToughness/Consequences.lean` |
| `PolylogToughness.theorem_1_2_binary_span_even` | `PolylogToughness/Consequences.lean` |
| `PolylogToughness.theorem_1_2_spanning_linkages` | `PolylogToughness/Consequences.lean` |
| `PolylogToughness.theorem_1_3_almost_spanning` | `PolylogToughness/LocalTheorems.lean` |
-/
