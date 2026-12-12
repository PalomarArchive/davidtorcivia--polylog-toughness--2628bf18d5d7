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
# Core Definitions for `PolylogToughness`

Shared graph invariants, polylogarithmic parameter definitions, switch structures,
binary cycle spaces, and finite probability distributions for the formalization of
"Polylogarithmic toughness, Hamilton-connectedness, and spanning linkages".
-/

namespace PolylogToughness

open SimpleGraph Finset

universe u

/-! ## 1. Basic Graph Definitions and Invariants -/

section BasicGraphDefs

/-- Number of connected components of a simple graph. -/
noncomputable def numComponents {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- Induced subgraph obtained by deleting a finite vertex set `S`. -/
abbrev deleteVerts {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph {v : V // v ∉ S} :=
  G.induce {v : V | v ∉ S}

/-- Induced subgraph on a finite vertex set `U`. -/
abbrev induceFinset {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    SimpleGraph {v : V // v ∈ U} :=
  G.induce (U : Set V)

/-- `G` is `t`-tough if `t * c(G - S) ≤ |S|` whenever `c(G - S) ≥ 2`. -/
def IsTough {V : Type*} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Finset V, 2 ≤ numComponents (deleteVerts G S) →
    t * (numComponents (deleteVerts G S) : ℝ) ≤ (S.card : ℝ)

/-- `G` is complete (every pair of distinct vertices is adjacent). -/
def IsCompleteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → G.Adj u v

/-- An independent set in `G`. -/
abbrev IsIndepSet {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  G.IsIndepSet (I : Set V)

/-- Independence number `α(G)`. -/
noncomputable abbrev indepNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.indepNum

/-- Open neighborhood `N_G(x)` as a `Finset`. -/
noncomputable def openNbr {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.Adj x v)

/-- Closed neighborhood `N_G[x] = N_G(x) ∪ {x}` as a `Finset`. -/
noncomputable def closedNbr {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact insert x (openNbr G x)

/-- Vertex degree `deg_G(x)`. -/
noncomputable def deg {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : ℕ :=
  (openNbr G x).card

/-- Neighborhood union `Γ_G(J) = ⋃_{x ∈ J} N_G(x)`. -/
noncomputable def Gamma {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ x ∈ J, G.Adj x v)

/-- External neighborhood `N_G(X) \ X`. -/
noncomputable def extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ X ∧ ∃ x ∈ X, G.Adj x v)

/-- Number of edges `e(G)` of a finite simple graph. -/
noncomputable def edgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet

/-- A spanning simple `u`-`v` path in `G`. -/
def IsHamiltonPath {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ ∀ x : V, x ∈ p.support

/-- `G` is Hamilton-connected if `|V| ≥ 3` and every distinct pair is joined by a spanning path. -/
def IsHamiltonConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ∀ u v : V, u ≠ v → IsHamiltonPath G u v

/-- `G` is Hamiltonian if `|V| ≥ 3` and it contains a spanning cycle. -/
def IsHamiltonianCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ ∀ x : V, x ∈ c.support

/-- `G` is `k`-connected if `|V| ≥ k + 1` and deleting fewer than `k` vertices leaves a connected graph. -/
def IsKConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  k + 1 ≤ Nat.card V ∧ ∀ S : Finset V, S.card < k → (deleteVerts G S).Connected

/-- `G` is `j`-linked if `|V| ≥ 2j` and any `j` pairwise disjoint pairs of distinct vertices are
joined by pairwise vertex-disjoint simple paths. -/
def IsKLinked {V : Type*} (G : SimpleGraph V) (j : ℕ) : Prop :=
  2 * j ≤ Nat.card V ∧
    ∀ (s t : Fin j → V),
      Function.Injective s → Function.Injective t →
      (∀ a b : Fin j, s a ≠ t b) →
      ∃ P : ∀ i : Fin j, G.Walk (s i) (t i),
        (∀ i : Fin j, (P i).IsPath) ∧
        Pairwise (fun a b => ∀ x : V, x ∈ (P a).support → x ∉ (P b).support)

/-- `G` admits a spanning `k`-linkage for any `k` pairwise disjoint pairs of distinct vertices. -/
def HasSpanningKLinkages {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  2 * k ≤ Nat.card V ∧
    ∀ (s t : Fin k → V),
      Function.Injective s → Function.Injective t →
      (∀ a b : Fin k, s a ≠ t b) →
      ∃ P : ∀ i : Fin k, G.Walk (s i) (t i),
        (∀ i : Fin k, (P i).IsPath) ∧
        Pairwise (fun a b => ∀ x : V, x ∈ (P a).support → x ∉ (P b).support) ∧
        (∀ x : V, ∃ i : Fin k, x ∈ (P i).support)

/-- `G` has a simple `u`-`v` path on exactly `m` vertices (`m - 1` edges). -/
def HasPathOfOrder {V : Type*} (G : SimpleGraph V) (u v : V) (m : ℕ) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ p.support.length = m

/-- `G` is bipartite if it admits a proper `2`-coloring. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

/-- `G` is properly `k`-colorable. -/
def IsColorable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ u v : V, G.Adj u v → c u ≠ c v

/-- `G` has girth at least `q` (every simple cycle has length at least `q`). -/
def HasGirthAtLeast {V : Type*} (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → q ≤ c.length

/-- `G` is vertex-transitive (`Aut(G)` acts transitively on `V`). -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

end BasicGraphDefs

/-! ## 2. Paper 4 Global Parameters and Potential Functions -/

section Parameters

/-- `L := 2 + ⌈log₂ n⌉`. -/
def Lparam (n : ℕ) : ℕ := 2 + Nat.clog 2 n

/-- `A := 1 + ⌈log₂ L⌉`. -/
def Aparam (n : ℕ) : ℕ := 1 + Nat.clog 2 (Lparam n)

/-- `D := 2^20 L A`. -/
def Dparam (n : ℕ) : ℕ := 2 ^ 20 * Lparam n * Aparam n

/-- `H := 2^50 A^2`. -/
def Hparam (n : ℕ) : ℕ := 2 ^ 50 * (Aparam n) ^ 2

/-- `g := 2^220 L D A^4`. -/
def gParam (n : ℕ) : ℕ := 2 ^ 220 * Lparam n * Dparam n * (Aparam n) ^ 4

/-- `K := 256 g`. -/
def Kparam (n : ℕ) : ℕ := 256 * gParam n

/-- `T(n) := 2^220 L D^3 g = 2^520 L^6 A^8`. -/
def Tparam (n : ℕ) : ℕ := 2 ^ 220 * Lparam n * (Dparam n) ^ 3 * gParam n

theorem Tparam_eq (n : ℕ) :
    Tparam n = 2 ^ 520 * (Lparam n) ^ 6 * (Aparam n) ^ 8 := by
  unfold Tparam gParam Dparam
  have hpow : 2 ^ 220 * (2 ^ 20) ^ 3 * (2 ^ 220 * 2 ^ 20) = 2 ^ 520 := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  calc
    2 ^ 220 * Lparam n * (2 ^ 20 * Lparam n * Aparam n) ^ 3 *
        (2 ^ 220 * Lparam n * (2 ^ 20 * Lparam n * Aparam n) * Aparam n ^ 4)
      = (2 ^ 220 * (2 ^ 20) ^ 3 * (2 ^ 220 * 2 ^ 20)) *
          ((Lparam n) ^ 6 * (Aparam n) ^ 8) := by
          simp only [mul_pow]
          ring
    _ = 2 ^ 520 * (Lparam n) ^ 6 * (Aparam n) ^ 8 := by
          rw [hpow, mul_assoc]

/-- `η := 2^{-80} / L`. -/
noncomputable def etaParam (n : ℕ) : ℝ := (2 : ℝ) ^ (-80 : ℤ) / (Lparam n : ℝ)

/-- `ρ := 2^{-50} / D^3`. -/
noncomputable def rhoParam (n : ℕ) : ℝ := (2 : ℝ) ^ (-50 : ℤ) / ((Dparam n : ℝ) ^ 3)

/-- Separator potential `F(x) := 2 + (ln x)/L - A/(A + ln x)`. -/
noncomputable def Fpot (n : ℕ) (x : ℝ) : ℝ :=
  2 + Real.log x / (Lparam n : ℝ) - (Aparam n : ℝ) / ((Aparam n : ℝ) + Real.log x)

/-- Maximum sum of `y` over subsets of cardinality at most `j` (for `y ≥ 0`, equals the sum of the
`j` largest coordinates padded with zeros). -/
noncomputable def MTopSum {V : Type*} [Fintype V] (j : ℕ) (y : V → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.powerset.filter (fun S : Finset V => S.card ≤ j)).image
    (fun S => ∑ v ∈ S, y v)).max' (by
      refine ⟨∑ v ∈ (∅ : Finset V), y v, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
      simp)

/-- Price functional `Φ(y) := M_g(y)/g + ‖y‖₁/(g D^2)`. -/
noncomputable def PhiPrice {V : Type*} [Fintype V] (n : ℕ) (y : V → ℝ) : ℝ :=
  MTopSum (gParam n) y / (gParam n : ℝ) +
    (∑ v : V, y v) / ((gParam n : ℝ) * ((Dparam n : ℝ) ^ 2))

end Parameters

/-! ## 3. Switches, Local Switch Lists, and Binary Cycle Spaces -/

section SwitchesAndCycles

/-- A nontrivial simple path in `G` packaged with its endpoints. -/
structure NontrivialPath {V : Type*} (G : SimpleGraph V) where
  u : V
  v : V
  ne : u ≠ v
  walk : G.Walk u v
  isPath : walk.IsPath

/-- The unordered endpoint pair of a `NontrivialPath`. -/
def NontrivialPath.endPair {V : Type*} {G : SimpleGraph V} (p : NontrivialPath G) : Sym2 V :=
  s(p.u, p.v)

/-- The vertex support of a `NontrivialPath` as a `Finset`. -/
noncomputable def NontrivialPath.vertSet {V : Type*} {G : SimpleGraph V}
    (p : NontrivialPath G) : Finset V := by
  classical
  exact p.walk.support.toFinset

/-- A vertex-disjoint partition of `S : Finset V` into nontrivial simple paths. -/
structure PathPartition {V : Type*} (G : SimpleGraph V) (S : Finset V) where
  paths : List (NontrivialPath G)
  pairwise_disjoint : paths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  cover : ∀ x : V, x ∈ S ↔ ∃ p ∈ paths, x ∈ p.vertSet

/-- The set of unordered endpoint pairs of a `PathPartition` (distinct by vertex-disjointness). -/
noncomputable def PathPartition.endPairs {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (P : PathPartition G S) : Finset (Sym2 V) := by
  classical
  exact (P.paths.map NontrivialPath.endPair).toFinset

/-- Definition 2.2: A switch at `w ∈ V(G)` with support `U ⊆ V(G) \ {w}`. -/
structure Switch {V : Type*} [DecidableEq V] (G : SimpleGraph V) (w : V) where
  support : Finset V
  not_mem : w ∉ support
  base : PathPartition G support
  aug : PathPartition G (insert w support)
  same_ends : base.endPairs = aug.endPairs

/-- The local switch-list hypothesis on `V' ⊆ V(G)` with parameters `(b, Λ, m)`. -/
def LocalSwitchListHyp {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (V' : Finset V) (b Λ m : ℕ) : Prop :=
  2 ≤ b ∧ b ≤ 16 ∧ b * Λ ≤ 256 ∧ 2 ^ 12 * Lparam (Fintype.card V) ≤ m ∧
    ∃ sw : ∀ w : V, w ∈ V' → Fin m → Switch G w,
      (∀ (w : V) (hw : w ∈ V'),
        (∀ i : Fin m, (sw w hw i).support.card ≤ b) ∧
        Pairwise (fun i j : Fin m => Disjoint (sw w hw i).support (sw w hw j).support)) ∧
      (∀ v : V,
        (V'.attach.filter (fun (w : {x : V // x ∈ V'}) =>
          ∃ i : Fin m, v ∈ (sw w.1 w.2 i).support)).card ≤ Λ * m)

/-- Binary edge vector `E(G) → 𝔽₂`, represented as `Sym2 V → ZMod 2` vanishing off `G.edgeSet`. -/
def EdgeVec (V : Type*) : Type _ := Sym2 V → ZMod 2

/-- Indicator of a finite edge set `S ⊆ Sym2 V` in `EdgeVec V`. -/
noncomputable def edgeIndicator {V : Type*} (S : Finset (Sym2 V)) : EdgeVec V := by
  classical
  exact fun e => if e ∈ S then 1 else 0

/-- The binary cycle space `Z(G) ⊆ 𝔽₂^{E(G)}` of even-degree subgraphs supported on `G.edgeSet`. -/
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

/-! ## 4. Finite Probability Distributions (`FinDist`) -/

section FinProbability

/-- A probability distribution on a finite sample space `Ω`. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω : Ω, w ω = 1

namespace FinDist

variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

/-- Probability of an event `E : Ω → Prop`. -/
noncomputable def prob (μ : FinDist Ω) (E : Ω → Prop) : ℝ :=
  ∑ ω : Ω, @ite ℝ (E ω) (Classical.propDecidable (E ω)) (μ.w ω) 0

/-- Expectation of a real-valued function `f : Ω → ℝ`. -/
noncomputable def expect (μ : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.w ω * f ω

theorem prob_nonneg (μ : FinDist Ω) (E : Ω → Prop) : 0 ≤ μ.prob E := by
  unfold prob
  refine Finset.sum_nonneg (fun ω _ => ?_)
  split_ifs
  · exact μ.nonneg ω
  · exact le_rfl

theorem prob_le_one (μ : FinDist Ω) (E : Ω → Prop) : μ.prob E ≤ 1 := by
  unfold prob
  calc ∑ ω : Ω, @ite ℝ (E ω) (Classical.propDecidable (E ω)) (μ.w ω) 0
      ≤ ∑ ω : Ω, μ.w ω := by
        refine Finset.sum_le_sum (fun ω _ => ?_)
        split_ifs
        · exact le_rfl
        · exact μ.nonneg ω
    _ = 1 := μ.sum_one

theorem prob_mono (μ : FinDist Ω) {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) :
    μ.prob E₁ ≤ μ.prob E₂ := by
  unfold prob
  refine Finset.sum_le_sum (fun ω _ => ?_)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h ω h1) h2
  · exact μ.nonneg ω
  · exact le_rfl

theorem prob_compl (μ : FinDist Ω) (E : Ω → Prop) :
    μ.prob (fun ω => ¬ E ω) = 1 - μ.prob E := by
  have hsum : μ.prob (fun ω => ¬ E ω) + μ.prob E = 1 := by
    unfold prob
    rw [← Finset.sum_add_distrib]
    calc ∑ ω : Ω, (@ite ℝ (¬ E ω) (Classical.propDecidable (¬ E ω)) (μ.w ω) 0 +
            @ite ℝ (E ω) (Classical.propDecidable (E ω)) (μ.w ω) 0)
        = ∑ ω : Ω, μ.w ω := by
          refine Finset.sum_congr rfl (fun ω _ => ?_)
          split_ifs <;> simp_all
      _ = 1 := μ.sum_one
  linarith

theorem prob_union_le (μ : FinDist Ω) (E₁ E₂ : Ω → Prop) :
    μ.prob (fun ω => E₁ ω ∨ E₂ ω) ≤ μ.prob E₁ + μ.prob E₂ := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  have h0 := μ.nonneg ω
  split_ifs <;> try linarith
  · exfalso; tauto

theorem prob_biUnion_le {ι : Type*} (μ : FinDist Ω) (s : Finset ι) (E : ι → Ω → Prop) :
    μ.prob (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, μ.prob (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [prob]
  | insert a s ha ih =>
    have hEq : (fun ω => ∃ i ∈ insert a s, E i ω) =
        (fun ω => E a ω ∨ ∃ i ∈ s, E i ω) := by
      funext ω; simp [Finset.mem_insert]
    rw [hEq, Finset.sum_insert ha]
    exact (μ.prob_union_le (E a) (fun ω => ∃ i ∈ s, E i ω)).trans (by linarith)

theorem exists_of_prob_pos (μ : FinDist Ω) {E : Ω → Prop} (h : 0 < μ.prob E) :
    ∃ ω : Ω, 0 < μ.w ω ∧ E ω := by
  by_contra hnone
  have hzero : μ.prob E = 0 := by
    unfold prob
    apply Finset.sum_eq_zero
    intro ω _
    split_ifs with hω
    · by_contra hne
      exact hnone ⟨ω, lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hne), hω⟩
    · rfl
  linarith

theorem exists_of_prob_lt_one (μ : FinDist Ω) {E : Ω → Prop} (h : μ.prob E < 1) :
    ∃ ω : Ω, 0 < μ.w ω ∧ ¬ E ω := by
  apply μ.exists_of_prob_pos
  rw [μ.prob_compl]
  linarith

theorem markov (μ : FinDist Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    μ.prob (fun ω => a ≤ f ω) ≤ μ.expect f / a := by
  rw [le_div_iff₀ ha]
  unfold prob expect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  split_ifs with hω
  · exact mul_le_mul_of_nonneg_left hω (μ.nonneg ω)
  · rw [zero_mul]
    exact mul_nonneg (μ.nonneg ω) (hf ω)

theorem expect_mono (μ : FinDist Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.expect f ≤ μ.expect g := by
  unfold expect
  exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω))

theorem expect_add (μ : FinDist Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  unfold expect
  simp [mul_add, Finset.sum_add_distrib]

theorem expect_const_mul (μ : FinDist Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun ω => c * f ω) = c * μ.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  congr 1; funext ω; ring

theorem expect_const (μ : FinDist Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-- Product of two independent finite distributions. -/
def prod (μ₁ : FinDist Ω₁) (μ₂ : FinDist Ω₂) : FinDist (Ω₁ × Ω₂) where
  w := fun p => μ₁.w p.1 * μ₂.w p.2
  nonneg := fun p => mul_nonneg (μ₁.nonneg p.1) (μ₂.nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, μ₂.sum_one, mul_one]
    exact μ₁.sum_one

/-- Product of a finite family of independent distributions. -/
noncomputable def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (μ : ∀ i, FinDist (α i)) : FinDist (∀ i, α i) where
  w := fun x => ∏ i : ι, (μ i).w (x i)
  nonneg := fun x => Finset.prod_nonneg (fun i _ => (μ i).nonneg (x i))
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => (μ i).sum_one)

/-- Bernoulli(`p`) distribution on `Bool` (`true` with weight `p`, `false` with `1 - p`). -/
def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  w := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> simp <;> linarith
  sum_one := by simp

/-- Uniform distribution on a nonempty finite type. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinDist Ω where
  w := fun _ => (1 : ℝ) / (Fintype.card Ω : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos]

/-- Pushforward of a distribution along `f : Ω₁ → Ω₂`. -/
noncomputable def map (μ : FinDist Ω₁) (f : Ω₁ → Ω₂) : FinDist Ω₂ where
  w := by
    classical
    exact fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), μ.w x
  nonneg := fun y => by
    classical
    exact Finset.sum_nonneg (fun x _ => μ.nonneg x)
  sum_one := by
    classical
    simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) μ.w).trans μ.sum_one

/-- Two-stage sequential distribution (kernel composition). -/
noncomputable def bind (μ : FinDist Ω₁) (κ : Ω₁ → FinDist Ω₂) : FinDist (Ω₁ × Ω₂) where
  w := fun p => μ.w p.1 * (κ p.1).w p.2
  nonneg := fun p => mul_nonneg (μ.nonneg p.1) ((κ p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (κ _).sum_one, mul_one]
    exact μ.sum_one

end FinDist

end FinProbability

end PolylogToughness
