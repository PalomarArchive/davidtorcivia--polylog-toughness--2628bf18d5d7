module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polylogarithmic toughness, Hamilton-connectedness, and spanning linkages: statements

The statement surface to audit. It imports only the Mathlib modules that
`PolylogToughness/Defs.lean` imports; each definition is copied verbatim from that file, and
Comparator checks it is identical to the library's. Proofs are `sorry`; see `Solution.lean`.

Notation (`G` a finite graph on `n` vertices):
* `c(G - S)` is the number of connected components of the induced graph on `V \ S`.
* `G` is `t`-tough if `t · c(G - S) ≤ |S|` for every vertex set `S` with `c(G - S) ≥ 2`.
  A complete graph has no such `S`, so it is `t`-tough for every `t` (Chvátal's convention
  `τ(K_n) = ∞`).
* `L(n) = 2 + ⌈log₂ n⌉`, `A(n) = 1 + ⌈log₂ L(n)⌉`, and `T(n) = 2^520 · L(n)^6 · A(n)^8`.
  So `T(n) = Θ((log n)^6 (log log n)^8)`.

The headline result (`theorem_1_1`, and its forms `theorem_1_1_mathlib_hamiltonian_path` and
`theorem_1_1_mathlib_hamiltonian`, stated with Mathlib's own Hamiltonicity predicates): every graph
on `n ≥ 3` vertices that is `T(n)/2^40`-tough is Hamilton-connected, hence Hamiltonian.
Chvátal's conjecture (1973) asks for a constant threshold; this one is polylogarithmic. A
noncomplete graph meets it only for huge `n` (`nonvacuous_theorem_1_1`: `K_n - e`, `n ≥ 2^570`).
-/

namespace PolylogToughness

open SimpleGraph Finset

section BasicGraphDefs

/-- Number of connected components of a simple graph. -/
noncomputable def numComponents {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- Induced subgraph obtained by deleting a finite vertex set `S`. -/
abbrev deleteVerts {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph {v : V // v ∉ S} :=
  G.induce {v : V | v ∉ S}

/-- `G` is `t`-tough if `t * c(G - S) ≤ |S|` whenever `c(G - S) ≥ 2`. -/
def IsTough {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Finset V, 2 ≤ numComponents (deleteVerts G S) →
    t * (numComponents (deleteVerts G S) : ℝ) ≤ (S.card : ℝ)

/-- `G` is complete (every pair of distinct vertices is adjacent). -/
def IsCompleteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → G.Adj u v

/-- Independence number `α(G)` (Mathlib's `SimpleGraph.indepNum`). -/
noncomputable abbrev indepNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.indepNum

/-- A spanning simple `u`-`v` path in `G`. -/
def IsHamiltonPath {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ ∀ x : V, x ∈ p.support

/-- `G` is Hamilton-connected if `|V| ≥ 3` and every distinct pair is joined by a spanning path. -/
def IsHamiltonConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ∀ u v : V, u ≠ v → IsHamiltonPath G u v

/-- `G` admits a spanning `k`-linkage for any `k` pairwise disjoint pairs of distinct vertices:
the `k` paths are simple, pairwise vertex-disjoint, and together cover every vertex. -/
def HasSpanningKLinkages {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  2 * k ≤ Nat.card V ∧
    ∀ (s t : Fin k → V),
      Function.Injective s → Function.Injective t →
      (∀ a b : Fin k, s a ≠ t b) →
      ∃ P : ∀ i : Fin k, G.Walk (s i) (t i),
        (∀ i : Fin k, (P i).IsPath) ∧
        Pairwise (fun a b => ∀ x : V, x ∈ (P a).support → x ∉ (P b).support) ∧
        (∀ x : V, ∃ i : Fin k, x ∈ (P i).support)

end BasicGraphDefs

/-! ## The polylogarithmic threshold -/
section Parameters

/-- `L := 2 + ⌈log₂ n⌉`. -/
def Lparam (n : ℕ) : ℕ := 2 + Nat.clog 2 n

/-- `A := 1 + ⌈log₂ L⌉`. -/
def Aparam (n : ℕ) : ℕ := 1 + Nat.clog 2 (Lparam n)

/-- `D := 2^20 L A`. -/
def Dparam (n : ℕ) : ℕ := 2 ^ 20 * Lparam n * Aparam n

/-- `g := 2^220 L D A^4`. -/
def gParam (n : ℕ) : ℕ := 2 ^ 220 * Lparam n * Dparam n * (Aparam n) ^ 4

/-- `T(n) := 2^220 L D^3 g = 2^520 L^6 A^8` (see `Tparam_eq`). -/
def Tparam (n : ℕ) : ℕ := 2 ^ 220 * Lparam n * (Dparam n) ^ 3 * gParam n

/-- The closed form of the threshold: `T(n) = 2^520 · L(n)^6 · A(n)^8`. -/
theorem Tparam_eq (n : ℕ) :
    Tparam n = 2 ^ 520 * (Lparam n) ^ 6 * (Aparam n) ^ 8 := by
  sorry

end Parameters

/-! ## Binary cycle space and Hamilton-cycle span -/
section SwitchesAndCycles

/-- The binary cycle space `Z(G) ⊆ 𝔽₂^{E(G)}` of even-degree subgraphs supported on `G.edgeSet`.
Edge vectors are functions `Sym2 V → ZMod 2` that vanish off `G.edgeSet`. -/
def ZSpace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Submodule (ZMod 2) (Sym2 V → ZMod 2) where
  carrier := {f | (∀ e, f e ≠ 0 → e ∈ G.edgeSet) ∧
    ∀ v : V, (∑ u : V, f s(v, u)) = 0}
  add_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · intro e hne
      by_cases h1 : a e = 0
      · apply hb.1; intro h2; apply hne; simp [h1, h2]
      · exact ha.1 e h1
    · intro v
      simp [Finset.sum_add_distrib, ha.2 v, hb.2 v]
  zero_mem' := by
    refine ⟨by intro e h; exact absurd rfl h, by intro v; simp⟩
  smul_mem' := by
    intro c a ha
    refine ⟨?_, ?_⟩
    · intro e hne
      apply ha.1 e
      intro h0
      apply hne
      simp [h0]
    · intro v
      show (∑ u : V, c * a s(v, u)) = 0; rw [← Finset.mul_sum, ha.2 v, mul_zero]

/-- The even-cardinality subspace `Z₀(G) ⊆ Z(G)`. -/
def Z0Space {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Submodule (ZMod 2) (Sym2 V → ZMod 2) where
  carrier := {f | f ∈ ZSpace G ∧ (∑ e : Sym2 V, f e) = 0}
  add_mem' := by
    intro a b ha hb
    exact ⟨(ZSpace G).add_mem ha.1 hb.1, by simp [Finset.sum_add_distrib, ha.2, hb.2]⟩
  zero_mem' := ⟨(ZSpace G).zero_mem, by simp⟩
  smul_mem' := by
    intro c a ha
    exact ⟨(ZSpace G).smul_mem c ha.1, by show (∑ e : Sym2 V, c * a e) = 0; rw [← Finset.mul_sum, ha.2, mul_zero]⟩

/-- The indicator vector of a walk's edge set (modulo 2, exact for simple cycles). -/
noncomputable def walkEdgeVec {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : Sym2 V → ZMod 2 := by
  classical
  exact fun e => (p.edges.count e : ZMod 2)

/-- `W(G) ⊆ 𝔽₂^{E(G)}`, the subspace spanned by the edge sets of all Hamilton cycles of `G`. -/
noncomputable def WSpace {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Submodule (ZMod 2) (Sym2 V → ZMod 2) :=
  Submodule.span (ZMod 2)
    {f | ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (∀ x : V, x ∈ c.support) ∧ f = walkEdgeVec c}

end SwitchesAndCycles

/-! ## Theorem 1.1 (library: `PolylogToughness/MainTheorem.lean`) -/

/-- **Theorem 1.1.** Every graph on `n ≥ 3` vertices that is `T(n)/2^40`-tough is
Hamilton-connected: any two distinct vertices are the ends of a Hamilton path. -/
theorem theorem_1_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40)) :
    IsHamiltonConnected G := by
  sorry

/-! ## Theorem 1.1 via Mathlib's Hamiltonicity predicates (`MathlibBridge.lean`)
These forms use only `IsTough` and `Tparam` from this file. -/

section MathlibBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The custom `IsHamiltonPath G u v` agrees with Mathlib's `SimpleGraph.Walk.IsHamiltonian`. -/
theorem isHamiltonPath_iff_mathlib (G : SimpleGraph V) (u v : V) :
    IsHamiltonPath G u v ↔ ∃ p : G.Walk u v, p.IsHamiltonian := by
  sorry

/-- **Theorem 1.1, Mathlib form (paths).** In a `T(n)/2^40`-tough graph on `n ≥ 3` vertices,
every pair of distinct vertices is joined by a Hamiltonian walk in Mathlib's sense. -/
theorem theorem_1_1_mathlib_hamiltonian_path
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40))
    (u v : V) (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  sorry

/-- **Theorem 1.1, Mathlib form (cycles).** A `T(n)/2^40`-tough graph on `n ≥ 3` vertices is
Hamiltonian in the sense of Mathlib's `SimpleGraph.IsHamiltonian`. -/
theorem theorem_1_1_mathlib_hamiltonian
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40)) :
    G.IsHamiltonian := by
  sorry

end MathlibBridge

/-! ## Non-vacuity (`MathlibBridge.lean`): the hypotheses hold for noncomplete graphs -/

/-- For every `n ≥ 2^570` there is a noncomplete `n`-vertex graph (`K_n` minus an edge) satisfying
the hypothesis of Theorem 1.1. -/
theorem nonvacuous_theorem_1_1 (n : ℕ) (hn : 2 ^ 570 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ¬ IsCompleteGraph G ∧ 3 ≤ Fintype.card (Fin n) ∧
      IsTough G ((Tparam (Fintype.card (Fin n)) : ℝ) / 2 ^ 40) := by
  sorry

/-- For every `n ≥ 2^180` there is a noncomplete `n`-vertex graph (`K_n` minus an edge) satisfying
the hypothesis of Theorem 1.3(1). -/
theorem nonvacuous_theorem_1_3 (n : ℕ) (hn : 2 ^ 180 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ¬ IsCompleteGraph G ∧ 3 ≤ Fintype.card (Fin n) ∧
      IsTough G (2 ^ 160 * (Lparam (Fintype.card (Fin n)) : ℝ) *
        (Aparam (Fintype.card (Fin n)) : ℝ)) := by
  sorry

/-! ## Theorem 1.2: consequences at the threshold `T(n)` (`Consequences.lean`) -/

section Consequences

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {n m k : ℕ} {τ p : ℝ}

/-- **Theorem 1.2 (deletion resilience).** If `G` is `(b/2 + T(n - b)/2^40)`-tough and
`n - b ≥ 3`, then deleting any `b` vertices leaves a Hamilton-connected graph. -/
theorem theorem_1_2_deletion_resilience (G : SimpleGraph V) (_hn : 3 ≤ Fintype.card V)
    {b : ℕ} (hb : 3 ≤ Fintype.card V - b)
    (ht : IsTough G ((b : ℝ) / 2 + (Tparam (Fintype.card V - b) : ℝ) / 2 ^ 40))
    (X : Finset V) (hx : X.card = b) : IsHamiltonConnected (deleteVerts G X) := by
  sorry

/-- **Theorem 1.2 (Hamilton cycles span the cycle space, `n` odd).** If `G` is `T(n)`-tough and
`n ≥ 3` is odd, the edge sets of Hamilton cycles span the binary cycle space `Z(G)`. -/
theorem theorem_1_2_binary_span_odd (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (Tparam (Fintype.card V) : ℝ)) (ho : Odd (Fintype.card V)) :
    WSpace G = ZSpace G := by
  sorry

/-- **Theorem 1.2 (Hamilton cycles span the even cycle space, `n` even).** If `G` is `T(n)`-tough
and `n ≥ 3` is even, the edge sets of Hamilton cycles span the even-cardinality subspace
`Z₀(G)`. (Every Hamilton cycle then has an even number of edges, so `Z₀(G)` is the most possible.) -/
theorem theorem_1_2_binary_span_even (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (Tparam (Fintype.card V) : ℝ)) (he : Even (Fintype.card V)) :
    WSpace G = Z0Space G := by
  sorry

/-- **Theorem 1.2 (spanning linkages).** If `G` is noncomplete and `τ`-tough with `τ ≥ T(n)`,
then for every `1 ≤ k ≤ τ/2^16`, any `k` disjoint pairs of distinct vertices are joined by `k`
vertex-disjoint paths that together cover all of `V`. -/
theorem theorem_1_2_spanning_linkages (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hc : ¬ IsCompleteGraph G) (hg : IsTough G τ)
    (ht : (Tparam (Fintype.card V) : ℝ) ≤ τ)
    (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ τ / 65536) : HasSpanningKLinkages G k := by
  sorry

end Consequences

/-! ## Theorem 1.3(1): almost-spanning paths at toughness `2^160 L A` (`LocalTheorems.lean`) -/

section Almost

open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V}

/-- **Theorem 1.3(1).** If `G` on `n ≥ 3` vertices is `2^160 · L(n) · A(n)`-tough, any two
distinct vertices are joined by a simple path missing at most `12 (256 L(n) + 2) α(G)` vertices,
where `α(G)` is the independence number. (For noncomplete `G`, `α(G) ≤ n / τ(G)` makes this
`O(n / log log n)`; for complete `G`, a spanning `u`-`v` path misses `0` vertices.) -/
theorem theorem_1_3_almost_spanning (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (2^160*(Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V)))
    (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ Fintype.card V - p.support.length ≤
      12 * (256 * Lparam (Fintype.card V) + 2) * indepNum G := by
  sorry

end Almost

end PolylogToughness
