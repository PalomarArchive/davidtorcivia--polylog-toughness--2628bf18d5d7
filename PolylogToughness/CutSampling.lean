module

public import PolylogToughness.Elementary
public import PolylogToughness.Transversal
public import PolylogToughness.ParameterArith
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! ## Independent edge copies and cut preservation (Section 4.3) -/

noncomputable section
namespace PolylogToughness
open Finset Module SimpleGraph
open scoped Classical
local notation "𝔽" => ZMod 2

variable {V E A : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
  {S B : Finset V} {s : ℝ} {n J : ℕ}

/-- Endpoint membership is part of the type. Distinct names may have identical paths. -/
structure CutOptions (S B : Finset V) (E : Type*) where
  ends : E → S × S
  distinct : ∀ e, (ends e).1 ≠ (ends e).2
  interior : E → Finset V
  inside : ∀ e, interior e ⊆ B
  short : ∀ e, (interior e).card ≤ 2
  nonempty : S.Nonempty
  disjoint : Disjoint S B

namespace CutOptions
variable (D : CutOptions S B E)

def seeds (e : E) : Finset V := {(D.ends e).1.val, (D.ends e).2.val}

def vertices (e : E) : Finset V := D.seeds e ∪ D.interior e

def surviving (X Z : Finset V) : Finset E :=
  univ.filter fun e => Disjoint (D.seeds e) X ∧ Disjoint (D.interior e) Z

def Excess (s : ℝ) : Prop :=
  ∀ X ⊆ S, ∀ Z ⊆ B, (c_M D.ends (D.surviving X Z) : ℝ) - 1 ≤
    3 * X.card + (Z.card : ℝ) / s

/-- The two conditions are the connectedness and edge count certificates for a tree. -/
abbrev Tree := {T : Finset E // T.card = S.card - 1 ∧ c_M D.ends T = 1}

def cuts : Finset (Finset S) := univ.filter fun U => U.Nonempty ∧ U ≠ univ

def boundary (U : Finset S) : Finset E :=
  univ.filter fun e => ¬ ((D.ends e).1 ∈ U ↔ (D.ends e).2 ∈ U)

def incident (v : V) : Finset E := univ.filter fun e => v ∈ D.seeds e

def usingHelper (w : V) : Finset E := univ.filter fun e => w ∈ D.interior e

def marginal (μ : FinDist D.Tree) (e : E) : ℝ := μ.prob fun T => e ∈ T.val

def Loads (s : ℝ) (x : E → ℝ) : Prop :=
  (∀ v ∈ S, ∑ e ∈ D.incident v, x e ≤ 12) ∧
  (∀ w ∈ B, ∑ e ∈ D.usingHelper w, x e ≤ 4 / s)

omit [DecidableEq E] [Fintype E] in
private theorem seeds_sub (e : E) : D.seeds e ⊆ S := by
  intro v hv
  rcases mem_insert.mp hv with rfl | h
  · exact (D.ends e).1.property
  · rw [mem_singleton.mp h]; exact (D.ends e).2.property

omit [DecidableEq E] [Fintype E] in
private theorem vertices_card (e : E) : (D.vertices e).card ≤ 4 := by
  have h : (D.seeds e).card ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  exact (card_union_le ..).trans (by have := D.short e; omega)

end CutOptions

private theorem comp_pos [Nonempty A] [Fintype A] {I : Type*}
    (d : I → A × A) (F : Finset I) : 1 ≤ c_M d F := by
  let _ : Nonempty (namedGraph d F).ConnectedComponent :=
    ⟨(namedGraph d F).connectedComponentMk (Classical.arbitrary A)⟩
  exact Nat.card_pos

/-- Kruskal by adjoining a largest remaining edge last. The chosen columns
span every cost prefix, even when several edges have the same price. -/
private theorem kruskal [Fintype A] (d : E → A × A) (cost : E → ℝ) (F : Finset E) :
    ∃ T ⊆ F, LinearIndepOn 𝔽 (incidenceCol d) (T : Set E) ∧
      ∀ z : ℝ, ∀ e ∈ F, cost e ≤ z → incidenceCol d e ∈
        Submodule.span 𝔽 (incidenceCol d '' (↑(T.filter fun i => cost i ≤ z) : Set E)) := by
  induction F using Finset.induction_on_max_value cost with
  | empty => exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | insert a F _ hmax ih =>
    obtain ⟨T,hT,hi,hz⟩ := ih
    obtain ⟨R,hr,ht,hs,hi'⟩ := exists_linearIndepOn_extension hi
      (show (T : Set E) ⊆ ↑(insert a F) from coe_subset.mpr (hT.trans (subset_insert ..)))
    refine ⟨R.toFinset, Set.toFinset_subset.mpr hr, by rwa [Set.coe_toFinset], ?_⟩
    intro z e he hc
    by_cases ha : cost a ≤ z
    · have eq : (R.toFinset.filter fun i => cost i ≤ z) = R.toFinset := by
        apply filter_true_of_mem
        intro i h
        have hm : i ∈ insert a F := hr (Set.mem_toFinset.mp h)
        rcases mem_insert.mp hm with rfl | h'
        · exact ha
        · exact (hmax _ h').trans ha
      rw [eq, Set.coe_toFinset]
      exact hs ⟨e,he,rfl⟩
    · have h : e ∈ F := (mem_insert.mp he).resolve_left (by rintro rfl; contradiction)
      refine Submodule.span_mono (Set.image_mono (coe_subset.mpr
        (filter_subset_filter _ ?_))) (hz z e h hc)
      exact fun i h => Set.mem_toFinset.mpr (ht h)

omit [DecidableEq E] [Fintype E] in
private theorem rank_count [Fintype A] (d : E → A × A) (F : Finset E)
    (hi : LinearIndepOn 𝔽 (incidenceCol d) (F : Set E)) :
    finrank 𝔽 (Submodule.span 𝔽 (incidenceCol d '' (F : Set E))) = F.card := by
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card (b := fun x : F => incidenceCol d x) hi).trans (Fintype.card_coe F)

/-- Finite layer cake. Build a step function agreeing with the identity on
the prescribed breakpoints by adding one horizontal layer at a time. -/
private theorem layers (P : (ℝ → ℝ) → Prop) (base : P fun _ => 0)
    (step : ∀ f, P f → ∀ z : ℝ, 0 ≤ z → ∀ t : ℝ, 0 ≤ t →
      P fun x => f x + t * (if z < x then 1 else 0))
    (D : Finset ℝ) (hD : ∀ x ∈ D, 0 ≤ x) :
    ∃ f, P f ∧ (∀ x ∈ D, f x = x) ∧ ∃ z : ℝ, 0 ≤ z ∧
      (∀ x ∈ D, x ≤ z) ∧ (∀ x ≥ z, f x = z) ∧ (z = 0 ∨ z ∈ D) := by
  induction D using Finset.induction_on_max with
  | empty => exact ⟨_,base,by simp,0,le_rfl,by simp,by simp,Or.inl rfl⟩
  | insert a D ha ih =>
    obtain ⟨f,hf,he,z,hz,hb,ht,hm⟩ := ih fun x hx => hD x (mem_insert_of_mem hx)
    have hza : z ≤ a := hm.elim (fun h => h ▸ hD a (mem_insert_self ..)) (fun h => (ha z h).le)
    refine ⟨_,step f hf z hz (a-z) (sub_nonneg.mpr hza),?_,a,hD a (mem_insert_self ..),
      ?_,?_,Or.inr (mem_insert_self ..)⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · rw [ht _ hza]; split <;> linarith
      · rw [he _ h, if_neg (not_lt.mpr (hb _ h))]; ring
    · intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact le_rfl
      · exact (ha _ h).le
    · intro x hx
      rw [ht _ (hza.trans hx)]; split <;> linarith

private theorem layer_bound {I K : Type*} [Fintype K] (T : Finset I)
    (a : I → ℝ) (y c : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hy : ∀ k, 0 ≤ y k)
    (h : ∀ z : ℝ, 0 ≤ z → 4 * ((T.filter fun i => 4*z < a i).card : ℝ) ≤
      ∑ k, c k * (if z < y k then 1 else 0)) :
    ∑ i ∈ T, a i ≤ ∑ k, c k * y k := by
  let P := fun f : ℝ → ℝ => 4 * (∑ i ∈ T, f (a i / 4)) ≤ ∑ k, c k * f (y k)
  have hs (f) (hf : P f) (z : ℝ) (hz : 0 ≤ z) (t : ℝ) (ht : 0 ≤ t) :
      P fun x => f x + t * (if z < x then 1 else 0) := by
    unfold P at *
    have hh := mul_le_mul_of_nonneg_left (h z hz) ht
    simp only [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm z (4 : ℝ),
      mul_add, sum_add_distrib, ← mul_sum, sum_boole]
    simp only [mul_left_comm (c _) t, ← mul_sum]
    linarith
  obtain ⟨f,hf,he,_⟩ := layers P (by simp [P]) hs
    (T.image (fun i => a i / 4) ∪ univ.image y) (by
      intro x hx
      rcases mem_union.mp hx with h' | h'
      · obtain ⟨i,_,rfl⟩ := mem_image.mp h'
        exact div_nonneg (ha _) (by norm_num)
      · obtain ⟨k,_,rfl⟩ := mem_image.mp h'
        exact hy _)
  have he' (k) : f (y k) = y k := he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
  unfold P at hf
  simp_rw [he'] at hf
  refine le_trans (le_of_eq ?_) hf
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [he _ (mem_union_left _ (mem_image_of_mem (fun i => a i / 4) hi))]
  ring

namespace CutOptions
variable (D : CutOptions S B E)

omit [DecidableEq E] in
private theorem connected (h : D.Excess s) : c_M D.ends univ = 1 := by
  let _ : Nonempty S := D.nonempty.to_subtype
  have hp := comp_pos D.ends univ
  have he := h ∅ (empty_subset _) ∅ (empty_subset _)
  simp [surviving] at he
  exact le_antisymm he hp

private theorem greedy_tree (h : D.Excess s) (a : E → ℝ) :
    ∃ T : D.Tree, ∀ z : ℝ, ∀ F : Finset E, (∀ i ∈ F, a i ≤ z) →
      (T.val.filter fun i => z < a i).card + 1 ≤ c_M D.ends F := by
  obtain ⟨T,_,hi,hp⟩ := kruskal D.ends a univ
  have span_le (F R : Finset E) (hr : R ⊆ T)
      (hs : ∀ i ∈ F, incidenceCol D.ends i ∈
        Submodule.span 𝔽 (incidenceCol D.ends '' (R : Set E))) :
      S.card ≤ R.card + c_M D.ends F := by
    have hl : Submodule.span 𝔽 (incidenceCol D.ends '' (F : Set E)) ≤
        Submodule.span 𝔽 (incidenceCol D.ends '' (R : Set E)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi',rfl⟩
      exact hs i hi'
    have ht := Submodule.finrank_mono hl
    rw [rank_count _ _ (hi.mono (coe_subset.mpr hr))] at ht
    simpa only [incidence_rank, Fintype.card_coe] using Nat.add_le_add_right ht (c_M D.ends F)
  have ht := incidence_rank D.ends T
  rw [rank_count _ _ hi, Fintype.card_coe] at ht
  have hl := span_le univ T Subset.rfl (by
    intro i hi'
    exact Submodule.span_mono (Set.image_mono (coe_subset.mpr (filter_subset _ _)))
      (hp (a i) i hi' le_rfl))
  rw [D.connected h] at hl
  let _ : Nonempty S := D.nonempty.to_subtype
  have := comp_pos D.ends T
  refine ⟨⟨T,by omega,by omega⟩,?_⟩
  intro z F hf
  have hh := span_le F (T.filter fun i => a i ≤ z) (filter_subset _ _)
    (fun i hi' => hp z i (mem_univ i) (hf i hi'))
  have he := card_filter_add_card_filter_not (s := T) (fun i => a i ≤ z)
  simp only [not_le] at he
  change (T.filter fun i => z < a i).card + 1 ≤ _
  omega

private def capacity (S B : Finset V) (s : ℝ) (v : V) : ℝ :=
  (if v ∈ S then 12 else 0) + (if v ∈ B then 4 / s else 0)

variable [Fintype V]

private theorem price_tree (h : D.Excess s) (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) :
    ∃ T : D.Tree, ∑ e ∈ T.val, ∑ v ∈ D.vertices e, y v ≤
      ∑ v, capacity S B s v * y v := by
  let a := fun e => ∑ v ∈ D.vertices e, y v
  obtain ⟨T,ht⟩ := D.greedy_tree h a
  refine ⟨T,layer_bound T.val a y _ (fun e => sum_nonneg fun v _ => hy v) hy ?_⟩
  intro z hz
  let X := S.filter fun v => z < y v
  let Z := B.filter fun v => z < y v
  have hb := ht (4*z) (D.surviving X Z) (by
    intro e he
    obtain ⟨hx,hw⟩ := (mem_filter.mp he).2
    calc
      a e ≤ ∑ _v ∈ D.vertices e, z := by
        apply sum_le_sum
        intro v hv
        apply le_of_not_gt
        intro hv'
        rcases mem_union.mp hv with h' | h'
        · exact disjoint_left.mp hx h' (mem_filter.mpr ⟨D.seeds_sub e h',hv'⟩)
        · exact disjoint_left.mp hw h' (mem_filter.mpr ⟨D.inside e h',hv'⟩)
      _ ≤ 4*z := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.vertices_card e) hz)
  have hb' : ((T.val.filter fun i => 4*z < a i).card : ℝ) + 1 ≤
      (c_M D.ends (D.surviving X Z) : ℝ) := by exact_mod_cast hb
  have hsum (W : Finset V) (r : ℝ) :
      (∑ v, (if v ∈ W then r else 0) * (if z < y v then (1 : ℝ) else 0)) =
        r * (W.filter fun v => z < y v).card := by
    simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
      ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  simp only [capacity, add_mul, sum_add_distrib, hsum]
  have hx := h X (filter_subset _ _) Z (filter_subset _ _)
  change 4 * _ ≤ 12 * (X.card : ℝ) + 4 / s * Z.card
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

end CutOptions

namespace CutOptions
variable (D : CutOptions S B E)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
private theorem propagate (T : D.Tree) (P : S → Prop)
    (h : ∀ e ∈ T.val, P (D.ends e).1 ↔ P (D.ends e).2)
    (u v : S) : P u ↔ P v := by
  let G := namedGraph D.ends T.val
  have hc : Subsingleton G.ConnectedComponent :=
    (Nat.card_eq_one_iff_unique.mp T.property.2).1
  have adj (x y : S) (hxy : G.Adj x y) : P x ↔ P y := by
    rcases ((SimpleGraph.fromRel_adj ..).mp hxy).2 with ⟨e,he,eq⟩ | ⟨e,he,eq⟩
    · simpa [eq] using h e he
    · simpa [eq] using (h e he).symm
  obtain ⟨p⟩ : G.Reachable u v := ConnectedComponent.exact (hc.elim _ _)
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (adj _ _ ha).trans ih

private theorem crosses (T : D.Tree) {U : Finset S} (hU : U ∈ cuts) :
    1 ≤ ((D.boundary U ∩ T.val).card : ℝ) := by
  have ht := (mem_filter.mp hU).2
  obtain ⟨u,hu⟩ := ht.1
  suffices (D.boundary U ∩ T.val).Nonempty by exact_mod_cast card_pos.mpr this
  by_contra hn
  apply ht.2
  exact eq_univ_iff_forall.mpr fun v =>
    (D.propagate T (· ∈ U) (fun e he => by
      by_contra hb
      exact hn ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,he⟩⟩) u v).mp hu

omit [DecidableEq V] in
private theorem mean_count (μ : FinDist D.Tree) (F : Finset E) :
    μ.expect (fun T => ((F ∩ T.val).card : ℝ)) = ∑ e ∈ F, D.marginal μ e := by
  unfold FinDist.expect marginal FinDist.prob
  rw [sum_comm (s := F)]
  refine sum_congr rfl fun T _ => ?_
  dsimp only
  rw [← filter_mem_eq_inter (s := F) (t := T.val), ← sum_boole, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e ∈ T.val <;> simp [h]

omit [DecidableEq E] [Fintype E] in
private theorem seed_iff (v : V) (hv : v ∈ S) (e : E) :
    v ∈ D.vertices e ↔ v ∈ D.seeds e := by
  rw [vertices, mem_union, or_iff_left_iff_imp]
  exact fun h => (disjoint_left.mp D.disjoint hv (D.inside _ h)).elim

omit [DecidableEq E] [Fintype E] in
private theorem helper_iff (w : V) (hw : w ∈ B) (e : E) :
    w ∈ D.vertices e ↔ w ∈ D.interior e := by
  rw [vertices, mem_union, or_iff_right_iff_imp]
  exact fun h => (disjoint_right.mp D.disjoint hw (D.seeds_sub _ h)).elim

private theorem mixture [Fintype V] (h : D.Excess s) :
    ∃ μ : FinDist D.Tree, D.Loads s (D.marginal μ) := by
  let _ : Nonempty D.Tree := (D.greedy_tree h (fun _ => 0)).nonempty
  let L := fun v => univ.filter fun e => v ∈ D.vertices e
  obtain ⟨μ,hμ⟩ := convex_price_capacity
    (fun (T : D.Tree) v => ((L v ∩ T.val).card : ℝ)) (capacity S B s) (by
      intro y hy
      obtain ⟨T,ht⟩ := D.price_tree h y hy
      refine ⟨T,le_trans (le_of_eq ?_) ht⟩
      have he v : L v ∩ T.val = T.val.filter fun e => v ∈ D.vertices e := by
        ext; simp [L,and_comm]
      simp_rw [he, ← sum_boole, sum_mul, ite_mul, one_mul, zero_mul]
      rw [sum_comm]
      simp only [sum_ite_mem, univ_inter])
  have bound (v : V) : ∑ e ∈ L v, D.marginal μ e ≤ capacity S B s v := by
    rw [← D.mean_count]; exact hμ v
  refine ⟨μ,?_,?_⟩
  · intro v hv
    have he : L v = D.incident v := filter_congr fun e _ => D.seed_iff _ hv e
    simpa [he,capacity,hv,disjoint_left.mp D.disjoint hv] using bound v
  · intro v hv
    have he : L v = D.usingHelper v := filter_congr fun e _ => D.helper_iff _ hv e
    simpa [he,capacity,hv,disjoint_right.mp D.disjoint hv] using bound v

end CutOptions

open CutOptions

/-- Lemma 4.4(1). Every outcome is a tree on the full seed type. -/
theorem lemma_4_4_tree_mixture [Fintype V] (D : CutOptions S B E) (h : D.Excess s) :
    ∃ μ : FinDist D.Tree, D.Loads s (D.marginal μ) ∧
      (∀ e, 0 ≤ D.marginal μ e ∧ D.marginal μ e ≤ 1) ∧
      ∀ U ∈ cuts (S := S), 1 ≤ ∑ e ∈ D.boundary U, D.marginal μ e := by
  obtain ⟨μ,hμ⟩ := D.mixture h
  refine ⟨μ,hμ,fun e => ⟨μ.prob_nonneg _,μ.prob_le_one _⟩,?_⟩
  intro U hU
  rw [← D.mean_count]
  exact (μ.expect_const 1).symm.le.trans (μ.expect_mono fun T => D.crosses T hU)

/-- Encode a set by at most k distinct entries, padding with empty positions. -/
private theorem encode_subset {F T : Finset A} {k : ℕ} (hs : F ⊆ T) (hk : F.card ≤ k) :
    ∃ f : Fin k → Option T, ∀ e : T, e.val ∈ F ↔ some e ∈ Set.range f := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card F ≤ Fintype.card (Fin k) by simpa)
  let g : F → Option T := fun e => some ⟨e.val,hs e.property⟩
  refine ⟨Function.extend i g (fun _ => none),fun e => ⟨fun he => ?_,?_⟩⟩
  · exact ⟨i ⟨e.val,he⟩,i.injective.extend_apply g _ _⟩
  · rintro ⟨j,hj⟩
    by_cases h : ∃ a, i a = j
    · obtain ⟨a,rfl⟩ := h
      rw [i.injective.extend_apply] at hj
      have eq : a.val = e.val := congrArg Subtype.val (Option.some.inj hj)
      exact eq ▸ a.property
    · rw [Function.extend_apply' _ _ _ h] at hj
      contradiction

namespace CutOptions
variable (D : CutOptions S B E)

/-- A starting side and the crossing names determine an oriented cut. -/
private theorem few_cuts (T : D.Tree) (C : Finset (Finset S)) (k : ℕ)
    (hn : S.card ≤ n) (hc : ∀ U ∈ C, (D.boundary U ∩ T.val).card ≤ k) :
    C.card ≤ 2 * (2*n)^k := by
  obtain ⟨r,hr⟩ := D.nonempty
  let root : S := ⟨r,hr⟩
  choose f hf using fun U : C => encode_subset inter_subset_right (hc _ U.property)
  let code := fun U : C => (decide (root ∈ U.val),f U)
  have hi : Function.Injective code := by
    intro U W h
    have hroot := decide_eq_decide.mp (congrArg Prod.fst h :
      decide (root ∈ U.val) = decide (root ∈ W.val))
    have he : f U = f W := congrArg Prod.snd h
    apply Subtype.ext
    ext v
    refine (D.propagate T (fun x => x ∈ U.val ↔ x ∈ W.val) ?_ root v).mp hroot
    intro e ht
    have hb := hf U ⟨e,ht⟩
    rw [he, ← hf W ⟨e,ht⟩] at hb
    simp only [mem_inter, ht, and_true, boundary, mem_filter, mem_univ, true_and] at hb
    tauto
  have hh := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_option, Fintype.card_fin] at hh
  refine hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  have := T.property.1
  have := D.nonempty.card_pos
  omega

private def bucket (x : E → ℝ) (j : ℕ) : Finset (Finset S) :=
  cuts.filter fun U => (j : ℝ) ≤ ∑ e ∈ D.boundary U, x e ∧
    ∑ e ∈ D.boundary U, x e < (j : ℝ) + 1

private theorem bucket_card (μ : FinDist D.Tree) (hn : S.card ≤ n) (j : ℕ) :
    ((D.bucket (D.marginal μ) j).card : ℝ) ≤ 4 * (2 * (n : ℝ))^(2*j+2) := by
  let C := D.bucket (D.marginal μ) j
  let k := 2*j+2
  let count := fun U (T : D.Tree) => ((D.boundary U ∩ T.val).card : ℝ)
  let event := fun U T => ¬ (k : ℝ) ≤ count U T
  have low (U) (hU : U ∈ C) : 1/2 ≤ μ.prob (event U) := by
    have hk : (k : ℝ) = 2*(j : ℝ)+2 := by simp [k]
    have hk' : 0 < (k : ℝ) := by rw [hk]; positivity
    have hm := μ.markov (f := count U) (fun _ => Nat.cast_nonneg _) hk'
    have hu : μ.expect (count U) < (j : ℝ) + 1 := by
      unfold count
      rw [D.mean_count]
      exact (mem_filter.mp hU).2.2
    unfold event
    rw [FinDist.prob_compl]
    have : μ.prob (fun T => (k : ℝ) ≤ count U T) ≤ 1/2 :=
      hm.trans ((div_le_iff₀ hk').mpr (by linarith))
    linarith
  have high (T : D.Tree) :
      (∑ U ∈ C, if event U T then μ.w T else 0) ≤
        μ.w T * (2 * (2*(n : ℝ))^k) := by
    have hb := D.few_cuts T (C.filter fun U => event U T) k hn (by
      intro U hU
      have hu : ((D.boundary U ∩ T.val).card : ℝ) < k :=
        lt_of_not_ge (mem_filter.mp hU).2
      exact_mod_cast hu.le)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (μ.nonneg _)
  have hl := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at hl
  unfold FinDist.prob at hl
  rw [sum_comm] at hl
  have hh := sum_le_sum (s := univ) (fun T _ => high T)
  rw [← sum_mul, μ.sum_one] at hh
  have htotal := hl.trans (le_trans (le_of_eq (by
    refine sum_congr rfl fun T _ => sum_congr rfl fun U _ => ?_
    by_cases hu : event U T <;> simp [hu])) hh)
  change (C.card : ℝ) ≤ 4 * (2*(n : ℝ))^k
  linarith

end CutOptions

abbrev CopyOutcome (E : Type*) (J : ℕ) := E × Fin J → Bool

private def coin (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (p : E × Fin J) :=
  FinDist.bernoulli (x p.1) (hx _).1 (hx _).2

/-- Independent Bernoulli draws, one per named option and copy number. -/
def copyDist (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) :
    FinDist (CopyOutcome E J) := FinDist.pi (coin x hx)

def retained (ω : CopyOutcome E J) : Finset (E × Fin J) := univ.filter fun p => ω p

def CutOptions.helpers (D : CutOptions S B E) (ω : CopyOutcome E J) : Finset V :=
  (retained ω).biUnion fun p => D.interior p.1

omit [DecidableEq E] in
private theorem copy_sum (J : ℕ) (f : E → ℝ) :
    ∑ p : E × Fin J, f p.1 = J * ∑ e, f e := by
  rw [Fintype.sum_prod_type]
  simp [nsmul_eq_mul, mul_sum]

/-- Lemma 4.4(3), valid for every number of independent copies. -/
theorem lemma_4_4_mgf (J : ℕ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (u : E → ℝ) (hu : ∀ e, 1 ≤ u e) :
    (copyDist (J := J) x hx).expect
      (fun ω => ∏ p : E × Fin J, if ω p then u p.1 else 1) ≤
      Real.exp ((J : ℝ) * ∑ e, x e * (u e - 1)) := by
  rw [← copy_sum J (fun e => x e * (u e - 1)), Real.exp_sum]
  simp only [copyDist, FinDist.expect, FinDist.pi, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (p : E × Fin J) (b : Bool) =>
    (coin x hx p).w b * (if b then u p.1 else 1))]
  refine prod_le_prod (fun p _ => sum_nonneg fun b _ =>
    mul_nonneg ((coin x hx p).nonneg b) ?_) (fun p _ => ?_)
  · split
    · exact zero_le_one.trans (hu _)
    · exact zero_le_one
  · simp [coin, FinDist.bernoulli]
    linarith [one_add_le_exp (x p.1 * (u p.1 - 1))]

private theorem incidence_sum {I : Type*} (F : Finset I) (R : I → Finset V)
    (h : ∀ i ∈ F, R i ⊆ B) (a : I → ℝ) (y : V → ℝ) :
    ∑ i ∈ F, a i * ∑ w ∈ R i, y w =
      ∑ w ∈ B, (∑ i ∈ F with w ∈ R i, a i) * y w := by
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := B)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (h i hi), mul_sum]

private theorem union_weight {I : Type*} (F : Finset I) (R : I → Finset V)
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) :
    ∑ w ∈ F.biUnion R, y w ≤ ∑ i ∈ F, ∑ w ∈ R i, y w := by
  have he := incidence_sum (B := F.biUnion R) F R
    (fun i hi w hw => mem_biUnion.mpr ⟨i,hi,hw⟩) (fun _ => 1) y
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at he
  rw [he]
  refine sum_le_sum fun w hw => le_mul_of_one_le_left (hy w) ?_
  obtain ⟨i,hi,hw'⟩ := mem_biUnion.mp hw
  exact_mod_cast card_pos.mpr (show (F.filter fun i => w ∈ R i).Nonempty from
    ⟨i,mem_filter.mpr ⟨hi,hw'⟩⟩)

/-- Helper-set moment for Lemma 4.5. Each retained helper contributes only once. -/
theorem lemma_4_4_helper_mgf (J : ℕ) (D : CutOptions S B E) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hw : ∀ w ∈ B, ∑ e ∈ D.usingHelper w, x e ≤ 4 / s)
    (y : V → ℝ) (hy : ∀ w, 0 ≤ y w ∧ y w ≤ 1) :
    (copyDist (J := J) x hx).expect
      (fun ω => (2 : ℝ) ^ ((∑ w ∈ D.helpers ω, y w) / 2)) ≤
      Real.exp (2 * (J : ℝ) / s * ∑ w ∈ B, y w) := by
  let a := fun e => (∑ w ∈ D.interior e, y w) / 2
  have ha (e) : 0 ≤ a e := div_nonneg (sum_nonneg fun w _ => (hy w).1) (by norm_num)
  have hb (e) : a e ≤ 1 := by
    have h := sum_le_card_nsmul (D.interior e) y 1 fun w _ => (hy w).2
    simp only [nsmul_eq_mul, mul_one] at h
    have h' : ((D.interior e).card : ℝ) ≤ 2 := by exact_mod_cast D.short e
    unfold a; linarith
  refine le_trans ((copyDist (J := J) x hx).expect_mono ?_)
    ((lemma_4_4_mgf J x hx (fun e => (2 : ℝ) ^ a e)
      (fun e => Real.one_le_rpow (by norm_num) (ha e))).trans ?_)
  · intro ω
    rw [← prod_filter, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := union_weight (retained ω) (fun p => D.interior p.1) y (fun w => (hy w).1)
    simp only [a, div_eq_mul_inv, ← sum_mul]
    exact mul_le_mul_of_nonneg_right h (by norm_num)
  · apply Real.exp_le_exp.mpr
    have h := incidence_sum (B := B) univ D.interior (fun e _ => D.inside e) x y
    have hl : (∑ e, x e * ∑ w ∈ D.interior e, y w) ≤ 4 / s * ∑ w ∈ B, y w := by
      rw [h, mul_sum]
      exact sum_le_sum fun w hm => mul_le_mul_of_nonneg_right (hw w hm) (hy w).1
    calc
      _ ≤ (J : ℝ) * ∑ e, x e * a e := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left ?_ (hx e).1) (Nat.cast_nonneg _)
        linarith [two_rpow_le_one_add (ha e) (hb e)]
      _ = (J : ℝ) * ((∑ e, x e * ∑ w ∈ D.interior e, y w) * (2:ℝ)⁻¹) := by
        simp only [a, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
      _ ≤ (J : ℝ) * ((4 / s * ∑ w ∈ B, y w) * (2:ℝ)⁻¹) := by gcongr
      _ = _ := by ring

private def onCopies (P : Finset (E × Fin J)) (F : Finset E) :=
  P.filter fun p => p.1 ∈ F

private def trial (F : Finset E) (p : E × Fin J) (b : Bool) : ℝ :=
  if b then (if p.1 ∈ F then 1 else 0) else 0

omit [Fintype E] in
private theorem trial_unit (F : Finset E) (p : E × Fin J) (b : Bool) :
    trial F p b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold trial; split_ifs <;> norm_num

private theorem trial_sum (ω : CopyOutcome E J) (F : Finset E) :
    ∑ p, trial F p (ω p) = ((onCopies (retained ω) F).card : ℝ) := by
  unfold trial
  rw [← sum_filter, sum_boole]
  rfl

private theorem trial_mean (J : ℕ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (F : Finset E) :
    ∑ p : E × Fin J, (coin x hx p).expect (trial F p) = J * ∑ e ∈ F, x e := by
  have h (p : E × Fin J) : (coin x hx p).expect (trial F p) =
      if p.1 ∈ F then x p.1 else 0 := by
    simp [coin, FinDist.bernoulli, FinDist.expect, trial, mul_ite]
  simp_rw [h]
  rw [copy_sum J (fun e => if e ∈ F then x e else 0), sum_ite_mem, univ_inter]

omit [DecidableEq V] in
private theorem upper_union (J : ℕ) (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (W : Finset V) (hn : W.card ≤ n) (F : V → Finset E) (m t : ℝ)
    (hm : ∀ v ∈ W, ∑ e ∈ F v, x e ≤ m) :
    (copyDist (J := J) x hx).prob
      (fun ω => ∃ v ∈ W, t < ((onCopies (retained ω) (F v)).card : ℝ)) ≤
      n * (Real.exp (J * m) * 2 ^ (-t)) := by
  refine ((copyDist (J := J) x hx).prob_biUnion_le W (fun v ω =>
    t < ((onCopies (retained ω) (F v)).card : ℝ))).trans ?_
  calc
    _ ≤ ∑ _v ∈ W, Real.exp (J * m) * 2 ^ (-t) := by
      refine sum_le_sum fun v hv => ?_
      have hu := exp_tail_indep_upper (coin x hx) (trial (F v)) (trial_unit _)
        (trial_mean J x hx (F v)) t
      refine le_trans ((copyDist x hx).prob_mono ?_) (hu.trans ?_)
      · intro ω h
        rw [trial_sum]; exact h.le
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hm v hv) (Nat.cast_nonneg J))) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

private def cutTerm (n j : ℕ) : ℝ :=
  4 * (2 * (n : ℝ)) ^ (2 * (j + 1) + 2) *
    Real.exp (-(fresh_J n : ℝ) * ((j : ℝ) + 1) / 8)

private theorem cut_summable (hn : 3 ≤ n) : Summable (cutTerm n) := by
  let q := (2 * (n : ℝ)) ^ 2 * Real.exp (-(fresh_J n : ℝ) / 8)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : q < 1 := by
    apply (Real.log_lt_log_iff (by unfold q; positivity) (by norm_num)).mp
    have hj : (fresh_J n : ℝ) = 2 ^ 18 * (Lparam n : ℝ) := by
      unfold fresh_J; push_cast; norm_num
    have hl : 4 ≤ (Lparam n : ℝ) := by exact_mod_cast Lparam_ge_four hn
    unfold q
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_one]
    norm_num
    linarith [log_two_mul_le_Lparam hn]
  have hs := summable_geometric_of_lt_one (show 0 ≤ q by unfold q; positivity) hq
  refine (((summable_nat_add_iff 1).mpr hs).mul_left (4 * (2 * (n : ℝ)) ^ 2)).congr ?_
  intro j
  unfold cutTerm q
  rw [pow_add _ (2 * (j+1)), pow_mul, mul_pow _ (Real.exp _) _, ← Real.exp_nat_mul,
    Nat.cast_add, Nat.cast_one,
    show -(fresh_J n : ℝ) * ((j : ℝ) + 1) / 8 = (j + 1 : ℝ) * (-(fresh_J n : ℝ) / 8) by ring]
  ring

namespace CutOptions
variable (D : CutOptions S B E)

private theorem cut_union (hn : 3 ≤ n) (hc : S.card ≤ n) (μ : FinDist D.Tree)
    (hx : ∀ e, 0 ≤ D.marginal μ e ∧ D.marginal μ e ≤ 1) :
    (copyDist (J := fresh_J n) (D.marginal μ) hx).prob
      (fun ω => ∃ U ∈ cuts (S := S),
        ((onCopies (retained ω) (D.boundary U)).card : ℝ) < (fresh_J n : ℝ)/2) ≤
        ∑' j, cutTerm n j := by
  let x := D.marginal μ
  let J := fresh_J n
  let ν := copyDist (J := J) x hx
  let bad := fun U (ω : CopyOutcome E J) =>
    ((onCopies (retained ω) (D.boundary U)).card : ℝ) < (J : ℝ)/2
  let idx := fun U => ⌊∑ e ∈ D.boundary U, x e⌋₊ - 1
  let I := (cuts (S := S)).image idx
  let fail := fun j ω => ∃ U ∈ D.bucket x (j+1), bad U ω
  refine le_trans (ν.prob_mono (E₂ := fun ω => ∃ j ∈ I, fail j ω) ?_)
    ((ν.prob_biUnion_le I fail).trans ((sum_le_sum ?_).trans
      ((cut_summable hn).sum_le_tsum I (fun _ _ => by unfold cutTerm; positivity))))
  · rintro ω ⟨U,hU,hu⟩
    refine ⟨idx U,mem_image_of_mem idx hU,U,mem_filter.mpr ⟨hU,?_⟩,hu⟩
    have h1 : 1 ≤ ∑ e ∈ D.boundary U, x e := by
      unfold x
      rw [← D.mean_count]
      exact (μ.expect_const 1).symm.le.trans (μ.expect_mono fun T => D.crosses T hU)
    have h2 : 1 ≤ ⌊∑ e ∈ D.boundary U, x e⌋₊ := Nat.le_floor (by simpa)
    unfold idx
    rw [Nat.sub_add_cancel h2]
    exact ⟨Nat.floor_le (by linarith),Nat.lt_floor_add_one _⟩
  · intro j _
    let r := Real.exp (-(J : ℝ) * ((j : ℝ)+1) / 8)
    refine (ν.prob_biUnion_le (D.bucket x (j+1)) bad).trans ?_
    calc
      _ ≤ ∑ _U ∈ D.bucket x (j+1), r := by
        refine sum_le_sum fun U hu => ?_
        have hU : (j : ℝ) + 1 ≤ ∑ e ∈ D.boundary U, x e := by
          simpa only [Nat.cast_add,Nat.cast_one] using (mem_filter.mp hu).2.1
        have hm := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg (α := ℝ) J)
        obtain ⟨ht,he⟩ := exp_tail_indep_lower (coin x hx) (trial (D.boundary U))
          (trial_unit _) (trial_mean J x hx (D.boundary U))
        refine le_trans (ν.prob_mono ?_) ((ht.trans he).trans ?_)
        · intro ω hω
          rw [trial_sum]
          unfold bad at hω
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) j)]
        · exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ cutTerm n j := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (D.bucket_card μ hc _) (Real.exp_pos _).le

end CutOptions

namespace CutOptions
variable (D : CutOptions S B E)

/-- The three deterministic conditions imposed on the multiset of copies. -/
private structure Good (P : Finset (E × Fin J)) : Prop where
  cut : ∀ U ∈ cuts (S := S), (J : ℝ)/2 ≤ (onCopies P (D.boundary U)).card
  seed : ∀ v ∈ S, ((onCopies P (D.incident v)).card : ℝ) ≤ 64 * J
  helper : ∀ w ∈ B, ((onCopies P (D.usingHelper w)).card : ℝ) ≤ (J : ℝ)/128

private theorem good_prob [Fintype V] (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hs : 2^14 ≤ s) (μ : FinDist D.Tree) (hl : D.Loads s (D.marginal μ))
    (hx : ∀ e, 0 ≤ D.marginal μ e ∧ D.marginal μ e ≤ 1) :
    (copyDist (J := fresh_J n) (D.marginal μ) hx).prob
      (fun ω => ¬ D.Good (retained ω)) < (n : ℝ)^(-16 : ℤ) := by
  let J := fresh_J n
  let ν := copyDist (J := J) (D.marginal μ) hx
  let cutBad := fun ω : CopyOutcome E J => ∃ U ∈ cuts (S := S),
    ((onCopies (retained ω) (D.boundary U)).card : ℝ) < (J : ℝ)/2
  let seedBad := fun ω : CopyOutcome E J => ∃ v ∈ S,
    64 * (J : ℝ) < ((onCopies (retained ω) (D.incident v)).card : ℝ)
  let helpBad := fun ω : CopyOutcome E J => ∃ w ∈ B,
    (J : ℝ)/128 < ((onCopies (retained ω) (D.usingHelper w)).card : ℝ)
  have ht := D.cut_union hn (S.card_le_univ.trans hv) μ hx
  have hv' := upper_union J _ hx S (S.card_le_univ.trans hv) D.incident 12
    (64 * (J : ℝ)) hl.1
  have hw := upper_union J _ hx B (B.card_le_univ.trans hv) D.usingHelper (4/s)
    ((J : ℝ)/128) hl.2
  refine lt_of_le_of_lt (ν.prob_mono (E₂ := fun ω => cutBad ω ∨ seedBad ω ∨ helpBad ω) ?_)
    ((ν.prob_union_le cutBad (fun ω => seedBad ω ∨ helpBad ω)).trans_lt ?_)
  · intro ω h
    by_contra! hf
    unfold cutBad seedBad helpBad at hf
    push Not at hf
    exact h ⟨hf.1,hf.2.1,hf.2.2⟩
  · refine lt_of_le_of_lt (add_le_add ht ((ν.prob_union_le seedBad helpBad).trans
      (add_le_add hv' hw))) ?_
    rw [← mul_add, mul_comm (J : ℝ) 12, neg_mul_eq_neg_mul, ← neg_div,
      show (J : ℝ) * (4/s) = 4 * J / s by ring]
    exact lemma_4_4_error_sum hn hs

/-- Each separating copy can occur in at most two component cuts. -/
private theorem component_cuts {I : Type*} (d : I → S × S) (F : Finset I)
    (P K : Finset (E × Fin J)) (hg : D.Good P) (hc : 1 < c_M d F)
    (live : ∀ p ∈ P, p ∉ K → ∃ i ∈ F, d i = D.ends p.1) :
    (c_M d F : ℝ) * ((J : ℝ)/2) ≤ 2 * K.card := by
  let G := namedGraph d F
  let _ := Fintype.ofFinite G.ConnectedComponent
  have eq : c_M d F = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
  rw [eq] at hc ⊢
  let f := G.connectedComponentMk
  let U := fun c => univ.filter fun v => f v = c
  have surj : Function.Surjective f := by
    intro c
    exact ConnectedComponent.ind (β := fun b => ∃ v, f v = b) (fun v => ⟨v,rfl⟩) c
  have cut (c : G.ConnectedComponent) : U c ∈ cuts := by
    obtain ⟨v,hv⟩ := surj c
    obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card hc c
    obtain ⟨w,hw⟩ := surj b
    refine mem_filter.mpr ⟨mem_univ _,⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩,fun h => hb ?_⟩
    exact hw.symm.trans (mem_filter.mp (show w ∈ U c by rw [h]; exact mem_univ _)).2
  have lower (c) : (J : ℝ)/2 ≤ ((onCopies K (D.boundary (U c))).card : ℝ) := by
    apply (hg.cut _ (cut c)).trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨?_,hb⟩
    by_contra h
    obtain ⟨i,hi,he⟩ := live p hp h
    have adj : G.Adj (D.ends p.1).1 (D.ends p.1).2 :=
      (SimpleGraph.fromRel_adj ..).mpr ⟨D.distinct _,Or.inl ⟨i,hi,he⟩⟩
    have ht : f (D.ends p.1).1 = f (D.ends p.1).2 :=
      ConnectedComponent.sound adj.reachable
    exact (mem_filter.mp hb).2 (by simp [U,ht])
  have upper (p : E × Fin J) :
      (∑ c, if p.1 ∈ D.boundary (U c) then (1 : ℝ) else 0) ≤ 2 := by
    rw [sum_boole]
    have sub : (univ.filter fun c => p.1 ∈ D.boundary (U c)) ⊆
        {f (D.ends p.1).1, f (D.ends p.1).2} := by
      intro c hc'
      have hh := (mem_filter.mp (mem_filter.mp hc').2).2
      simp only [U, mem_filter, mem_univ, true_and] at hh
      simp only [mem_insert,mem_singleton]
      by_contra! h
      exact hh (iff_of_false (Ne.symm h.1) (Ne.symm h.2))
    exact_mod_cast (card_le_card sub).trans ((card_insert_le ..).trans (by simp))
  have h := sum_le_sum (s := univ) fun c _ => lower c
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  refine h.trans ?_
  simp only [onCopies, ← sum_boole]
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using
    sum_le_sum (s := K) (fun p _ => upper p)

private abbrev Slot := Fin 2048
private abbrev Resource (V : Type*) := (V × Slot) ⊕ V
private abbrev Offer (P : Finset (E × Fin J)) := P × Slot × Slot
private abbrev name {P : Finset (E × Fin J)} (i : Offer P) : E := i.1.val.1

private def claim {P : Finset (E × Fin J)} (i : Offer P) : Finset (Resource V) :=
  ({((D.ends (name i)).1.val,i.2.1), ((D.ends (name i)).2.val,i.2.2)} :
    Finset (V × Slot)).disjSum (D.interior (name i))

private def lost (P : Finset (E × Fin J)) (X Z : Finset V) :=
  X.biUnion (fun v => onCopies P (D.incident v)) ∪
    Z.biUnion (fun w => onCopies P (D.usingHelper w))

private theorem loss_bound {P : Finset (E × Fin J)} (hg : D.Good P)
    {X Z : Finset V} (hx : X ⊆ S) (hz : Z ⊆ B) :
    ((D.lost P X Z).card : ℝ) ≤ X.card * (64 * (J : ℝ)) + Z.card * ((J : ℝ)/128) := by
  have aux (W : Finset V) (a : V → Finset E) (t : ℝ)
      (h : ∀ v ∈ W, ((onCopies P (a v)).card : ℝ) ≤ t) :
      ((W.biUnion (fun v => onCopies P (a v))).card : ℝ) ≤ W.card * t := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
  refine (Nat.cast_le.mpr (card_union_le ..)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (aux X D.incident _ fun v hv => hg.seed v (hx hv))
    (aux Z D.usingHelper _ fun w hw => hg.helper w (hz hw))

private def exhausted (S : Finset V) (H : Finset (Resource V)) :=
  S.filter fun v => ∀ i : Slot, Sum.inl (v,i) ∈ H

private def blocked (B : Finset V) (H : Finset (Resource V)) :=
  B.filter fun w => Sum.inr w ∈ H

private theorem charged (S B : Finset V) (H : Finset (Resource V)) :
    2048 * (exhausted S H).card + (blocked B H).card ≤ H.card := by
  have sub : ((exhausted S H ×ˢ (univ : Finset Slot)).disjSum (blocked B H)) ⊆ H := by
    intro r hr
    rcases mem_disjSum.mp hr with ⟨⟨v,i⟩,h,rfl⟩ | ⟨w,h,rfl⟩
    · exact (mem_filter.mp (mem_product.mp h).1).2 i
    · exact (mem_filter.mp h).2
  simpa [card_disjSum, Slot, mul_comm] using card_le_card sub

private theorem surviving_offer {P : Finset (E × Fin J)} (A : Finset (Offer P))
    (H : Finset (Resource V)) (hit : ∀ i ∈ A, ¬ Disjoint (D.claim i) H)
    (p : E × Fin J) (hp : p ∈ P)
    (hk : p ∉ D.lost P (exhausted S H) (blocked B H)) :
    ∃ i ∈ univ \ A, D.ends (name i) = D.ends p.1 := by
  have avail (v : V) (hv : v ∈ D.seeds p.1) : ∃ i : Slot, Sum.inl (v,i) ∉ H := by
    by_contra! h
    apply hk
    exact mem_union_left _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨D.seeds_sub _ hv,h⟩,
      mem_filter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,hv⟩⟩⟩)
  obtain ⟨a,ha⟩ := avail _ (mem_insert_self ..)
  obtain ⟨b,hb⟩ := avail _ (mem_insert_of_mem (mem_singleton_self _))
  let i : Offer P := (⟨p,hp⟩,a,b)
  refine ⟨i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,rfl⟩
  intro hi
  obtain ⟨r,hr,hr'⟩ := not_disjoint_iff.mp (hit i hi)
  rcases mem_disjSum.mp hr with ⟨q,hq,rfl⟩ | ⟨w,hw,rfl⟩
  · rcases mem_insert.mp hq with rfl | h
    · exact ha hr'
    · rw [mem_singleton.mp h] at hr'; exact hb hr'
  · apply hk
    exact mem_union_right _ (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨D.inside _ hw,hr'⟩,
      mem_filter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,hw⟩⟩⟩)

private theorem hit_bound {P : Finset (E × Fin J)} (hg : D.Good P) (hj : 0 < J)
    (A : Finset (Offer P)) (H : Finset (Resource V)) (hit : ∀ i ∈ A, ¬ Disjoint (D.claim i) H) :
    2 * 4 * (c_M (fun i => D.ends (name i)) (univ \ A) - 1) ≤ H.card := by
  let d := fun i : Offer P => D.ends (name i)
  let c := c_M d (univ \ A)
  let X := exhausted S H
  let Z := blocked B H
  change 2 * 4 * (c - 1) ≤ _
  by_cases hc : 1 < c
  · have ht : (c : ℝ) * ((J : ℝ)/2) ≤ 2 * (D.lost P X Z).card :=
      D.component_cuts d _ P _ hg hc (D.surviving_offer A H hit)
    have hl := D.loss_bound hg (X := X) (Z := Z) (filter_subset ..) (filter_subset ..)
    have hp : 0 < (J : ℝ) := by exact_mod_cast hj
    have hb : (c : ℝ) ≤ 256 * X.card + (Z.card : ℝ) / 32 := by
      apply le_of_mul_le_mul_right _ hp
      linarith
    have h8 : 8 * c ≤ 2048 * X.card + Z.card := by
      have h : 8 * (c : ℝ) ≤ 2048 * X.card + Z.card := by linarith [Nat.cast_nonneg (α := ℝ) Z.card]
      exact_mod_cast h
    exact (Nat.mul_le_mul_left 8 (Nat.sub_le c 1)).trans (h8.trans (charged S B H))
  · omega

private theorem select_offers {P : Finset (E × Fin J)} (hg : D.Good P) (hj : 0 < J) :
    ∃ F : Finset (Offer P), F.card = S.card - 1 ∧ c_M (fun i => D.ends (name i)) F = 1 ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D.claim i) (D.claim j) := by
  let _ : Nonempty S := D.nonempty.to_subtype
  have hsize (i : Offer P) : (D.claim i).card ≤ 4 := by
    rw [claim,card_disjSum]
    have hi := D.short (name i)
    exact Nat.add_le_add ((card_insert_le ..).trans (by simp : _ ≤ 2)) hi
  simpa only [Fintype.card_coe] using lemma_2_4_resources
    (fun i : Offer P => D.ends (name i)) D.claim 4 1 (by decide) hsize
    (comp_pos _ _) (D.hit_bound hg hj)

omit [DecidableEq V] [Fintype E] in
private theorem project_tree {P : Finset (E × Fin J)} (F : Finset (Offer P))
    (hf : F.card = S.card - 1) (hc : c_M (fun i => D.ends (name i)) F = 1) :
    (F.image name).card = S.card - 1 ∧ c_M D.ends (F.image name) = 1 := by
  let d := fun i : Offer P => D.ends (name i)
  have hi := (forest_linearIndependent d F (by rw [Fintype.card_coe, hc, hf])).injOn
  have hinj : Set.InjOn name (F : Set (Offer P)) := by
    intro i hi' j hj h
    apply hi hi' hj
    change incidenceCol D.ends (name i) = incidenceCol D.ends (name j)
    rw [h]
  have eq : namedGraph D.ends (F.image name) = namedGraph d F := by
    ext u v
    simp [namedGraph,fromRel_adj,d]
  refine ⟨(card_image_iff.mpr hinj).trans hf,?_⟩
  rw [c_M,eq]
  exact hc

private theorem degree_slots {P : Finset (E × Fin J)} (F : Finset (Offer P))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (D.claim i) (D.claim j)) (v : V) :
    (D.incident v ∩ F.image name).card ≤ 2048 := by
  let I := F.filter fun i => v ∈ D.seeds (name i)
  have hsub : D.incident v ∩ F.image name ⊆ I.image name := by
    intro e he
    obtain ⟨h,h'⟩ := mem_inter.mp he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(mem_filter.mp h).2⟩,rfl⟩
  let slot := fun i : Offer P =>
    if v = (D.ends (name i)).1.val then i.2.1 else i.2.2
  have hs (i) (hi : i ∈ I) : Sum.inl (v,slot i) ∈ D.claim i := by
    have hv := (mem_filter.mp hi).2
    rw [claim,inl_mem_disjSum]
    unfold slot
    split
    · next h => rw [h]; exact mem_insert_self ..
    · next h =>
        rw [seeds,mem_insert,mem_singleton] at hv
        rw [hv.resolve_left h]; simp
  have inj : Set.InjOn slot (I : Set (Offer P)) := by
    intro i hi j hj he
    by_contra h
    have h' := hs i hi
    rw [he] at h'
    exact disjoint_left.mp (hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h) h' (hs j hj)
  have hb := card_le_univ (I.image slot)
  rw [card_image_iff.mpr inj, Fintype.card_fin] at hb
  exact (card_le_card hsub).trans (card_image_le.trans hb)

/-- A retained option tree with distinct helper uses. The final inclusion
records the precise helper set available for expanding its paths. -/
def Success (ω : CopyOutcome E J) : Prop :=
  ∃ T : D.Tree, (∀ e ∈ T.val, ∃ j : Fin J, ω (e,j) = true) ∧
    (∀ v ∈ S, (D.incident v ∩ T.val).card ≤ 2048) ∧
    (∀ e ∈ T.val, ∀ f ∈ T.val, e ≠ f → Disjoint (D.interior e) (D.interior f)) ∧
    T.val.biUnion D.interior ⊆ D.helpers ω

private theorem extract_tree {ω : CopyOutcome E J} (hg : D.Good (retained ω))
    (hj : 0 < J) : D.Success ω := by
  obtain ⟨F,hf,hc,hd⟩ := D.select_offers hg hj
  have hret (e) (he : e ∈ F.image name) : ∃ j, ω (e,j) = true := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨i.1.val.2,(mem_filter.mp i.1.property).2⟩
  refine ⟨⟨F.image name,D.project_tree F hf hc⟩,hret,fun v _ => D.degree_slots F hd v,?_,?_⟩
  · intro e he f hff hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hff
    refine disjoint_left.mpr fun w hw hw' =>
      disjoint_left.mp (hd i hi j hj' (fun h => hne (congrArg name h)))
        (inr_mem_disjSum.mpr hw) (inr_mem_disjSum.mpr hw')
  · intro w hw
    obtain ⟨e,he,hw'⟩ := mem_biUnion.mp hw
    obtain ⟨j,hj'⟩ := hret _ he
    exact mem_biUnion.mpr ⟨(e,j),mem_filter.mpr ⟨mem_univ _,hj'⟩,hw'⟩

end CutOptions

/-- Lemma 4.4(2) for any mixture meeting the two load bounds of part (1). -/
theorem lemma_4_4_cut_sampling [Fintype V] (D : CutOptions S B E) (hn : 3 ≤ n)
    (hv : Fintype.card V ≤ n) (hs : 2^14 ≤ s) (μ : FinDist D.Tree)
    (hl : D.Loads s (D.marginal μ)) :
    (copyDist (J := fresh_J n) (D.marginal μ)
      (fun _ => ⟨μ.prob_nonneg _,μ.prob_le_one _⟩)).prob
      (fun ω => ¬ D.Success ω) < (n : ℝ)^(-16 : ℤ) := by
  have hj : 0 < fresh_J n := by
    unfold fresh_J Lparam
    positivity
  refine lt_of_le_of_lt (FinDist.prob_mono _ ?_) (D.good_prob hn hv hs μ hl _)
  exact fun _ hf hg => hf (D.extract_tree hg hj)

/-! ### Expanding a selected tree in the physical graph -/

namespace CutOptions
variable (D : CutOptions S B E) {G : SimpleGraph V}

/-- Concrete realization. A simple path with this support has length
one plus the number of interior helpers, hence at most three. -/
structure Paths (G : SimpleGraph V) where
  walk : ∀ e, G.Walk (D.ends e).1.val (D.ends e).2.val
  simple : ∀ e, (walk e).IsPath
  support : ∀ e, (walk e).support.toFinset = D.vertices e

def expandedVerts (T : D.Tree) := S ∪ T.val.biUnion D.interior

def expansion (p : D.Paths G) (T : D.Tree) : SimpleGraph V :=
  ⨆ e ∈ T.val, (p.walk e).toSubgraph.spanningCoe

variable {D} (p : D.Paths G) (T : D.Tree)

omit [DecidableEq E] [Fintype E] in
private theorem expanded_adj {v w : V} :
    (D.expansion p T).Adj v w ↔ ∃ e ∈ T.val, (p.walk e).toSubgraph.Adj v w := by
  simp only [expansion, iSup_adj, Subgraph.spanningCoe_adj, exists_prop]

omit [DecidableEq E] [Fintype E] in
private theorem path_vert (e : E) (v : V) :
    v ∈ (p.walk e).toSubgraph.verts ↔ v ∈ D.vertices e := by
  rw [Walk.mem_verts_toSubgraph, ← List.mem_toFinset, p.support]

omit [DecidableEq E] [Fintype E] in
private theorem path_sub (e : E) (he : e ∈ T.val) :
    (p.walk e).toSubgraph.verts ⊆ (D.expandedVerts T : Set V) := by
  intro v hv
  rcases mem_union.mp ((path_vert p e v).mp hv) with h | h
  · exact mem_union_left _ (D.seeds_sub _ h)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,h⟩)

omit [DecidableEq E] [Fintype E] in
private theorem expanded_support : (D.expansion p T).support ⊆ (D.expandedVerts T : Set V) := by
  intro v hv
  obtain ⟨w,h⟩ := (mem_support _).mp hv
  obtain ⟨e,he,ha⟩ := (expanded_adj p T).mp h
  exact path_sub p T e he ha.fst_mem

omit [DecidableEq E] [Fintype E] in
private theorem expanded_connected :
    (induceFinset (D.expansion p T) (D.expandedVerts T)).Connected := by
  let W := D.expandedVerts T
  let H := induceFinset (D.expansion p T) W
  let seed : S → W := fun v => ⟨v.val,mem_union_left _ v.property⟩
  have along (e : E) (he : e ∈ T.val) (v : W) (hv : v.val ∈ (p.walk e).toSubgraph.verts) :
      H.Reachable (seed (D.ends e).1) v := by
    let φ : (p.walk e).toSubgraph.coe →g H :=
      ⟨fun w => ⟨w.val,path_sub p T e he w.property⟩,
        fun {_ _} h => (expanded_adj p T).mpr ⟨e,he,h⟩⟩
    exact Reachable.map φ ((p.walk e).toSubgraph_connected.coe
      ⟨_,(p.walk e).start_mem_verts_toSubgraph⟩ ⟨_,hv⟩)
  obtain ⟨u,hu⟩ := D.nonempty
  let r : S := ⟨u,hu⟩
  have allSeeds (v : S) : H.Reachable (seed r) (seed v) := by
    refine (D.propagate T (fun w => H.Reachable (seed r) (seed w)) ?_ r v).mp (.refl _)
    intro e he
    have h := along e he (seed (D.ends e).2) (p.walk e).end_mem_verts_toSubgraph
    exact ⟨fun t => t.trans h, fun t => t.trans h.symm⟩
  have allVerts (v : W) : H.Reachable (seed r) v := by
    rcases mem_union.mp v.property with h | h
    · exact allSeeds ⟨_,h⟩
    · obtain ⟨e,he,hv⟩ := mem_biUnion.mp h
      exact (allSeeds _).trans (along e he v ((path_vert p e _).mpr (mem_union_right _ hv)))
  let _ : Nonempty W := ⟨seed r⟩
  exact Connected.mk fun v w => (allVerts v).symm.trans (allVerts w)

omit [DecidableEq E] [Fintype E] in
private theorem path_length (e : E) : (p.walk e).length = 1 + (D.interior e).card := by
  have h := List.toFinset_card_of_nodup (p.simple e).support_nodup
  have hd : Disjoint (D.seeds e) (D.interior e) :=
    D.disjoint.mono (D.seeds_sub _) (D.inside _)
  rw [p.support, Walk.length_support, vertices, card_union_of_disjoint hd, seeds,
    card_pair (fun he => D.distinct e (Subtype.ext he))] at h
  omega

variable [Fintype V]

omit [DecidableEq E] [Fintype E] in
private theorem expanded_tree
    (hd : ∀ e ∈ T.val, ∀ f ∈ T.val, e ≠ f → Disjoint (D.interior e) (D.interior f)) :
    (induceFinset (D.expansion p T) (D.expandedVerts T)).IsTree := by
  have hc := expanded_connected p T
  refine isTree_iff_connected_and_card.mpr ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let edges := fun e => (p.walk e).edges.toFinset
  have hs : (D.expansion p T).edgeFinset ⊆ T.val.biUnion edges := by
    intro a
    induction a using Sym2.inductionOn with
    | _ v w =>
      intro ha
      obtain ⟨e,he,h⟩ := (expanded_adj p T).mp ((mem_edgeSet _).mp (mem_edgeFinset.mp ha))
      exact mem_biUnion.mpr ⟨e,he,List.mem_toFinset.mpr
        ((p.walk e).mem_edges_toSubgraph.mp (Subgraph.mem_edgeSet.mpr h))⟩
  have hle (e) (_ : e ∈ T.val) : (edges e).card ≤ 1 + (D.interior e).card := by
    rw [← path_length p, ← Walk.length_edges]
    exact List.toFinset_card_le _
  have hl := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum hle))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,T.property.1] at hl
  have hh : Disjoint S (T.val.biUnion D.interior) :=
    D.disjoint.mono_right (biUnion_subset.mpr fun e _ => D.inside e)
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_coe]
  change (SimpleGraph.induce (D.expandedVerts T : Set V) (D.expansion p T)).edgeFinset.card + 1 ≤ _
  have he := card_edgeFinset_induce_of_support_subset (expanded_support p T)
  have he' : (induceFinset (D.expansion p T) (D.expandedVerts T)).edgeFinset.card =
      (D.expansion p T).edgeFinset.card := by
    convert he using 1
    congr 2
    exact Subsingleton.elim _ _
  rw [he', expandedVerts,
    card_union_of_disjoint hh, card_biUnion (fun _ he _ hf h => hd _ he _ hf h)]
  have := D.nonempty.card_pos
  omega

private theorem expanded_degree
    (hdeg : ∀ v ∈ S, (D.incident v ∩ T.val).card ≤ 2048)
    (hd : ∀ e ∈ T.val, ∀ f ∈ T.val, e ≠ f → Disjoint (D.interior e) (D.interior f))
    (v : V) : deg (D.expansion p T) v ≤ 2048 := by
  by_cases hv : v ∈ S
  · let near := fun e => if v = (D.ends e).1.val then (p.walk e).snd else (p.walk e).penultimate
    have sub : openNbr (D.expansion p T) v ⊆ (D.incident v ∩ T.val).image near := by
      intro w hw
      obtain ⟨e,he,h⟩ := (expanded_adj p T).mp (mem_filter.mp hw).2
      have hs := (D.seed_iff _ hv e).mp ((path_vert p e _).mp h.fst_mem)
      refine mem_image.mpr ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,he⟩,?_⟩
      have hn : ¬(p.walk e).Nil := Walk.not_nil_of_ne fun h' => D.distinct e (Subtype.ext h')
      have hw' : w ∈ (p.walk e).toSubgraph.neighborSet v := h
      unfold near
      split
      · next eq =>
          rw [eq,(p.simple e).neighborSet_toSubgraph_startpoint hn] at hw'
          exact (Set.mem_singleton_iff.mp hw').symm
      · next ne =>
          rw [seeds, mem_insert, mem_singleton] at hs
          rw [hs.resolve_left ne,(p.simple e).neighborSet_toSubgraph_endpoint hn] at hw'
          exact (Set.mem_singleton_iff.mp hw').symm
    exact (card_le_card sub).trans (card_image_le.trans (hdeg _ hv))
  · have helper (e : E) (h : v ∈ (p.walk e).toSubgraph.verts) : v ∈ D.interior e :=
      (mem_union.mp ((path_vert p e _).mp h)).resolve_left (fun h' => hv (D.seeds_sub _ h'))
    rcases (openNbr (D.expansion p T) v).eq_empty_or_nonempty with h | ⟨w,hw⟩
    · simp [deg,h]
    obtain ⟨e,he,ha⟩ := (expanded_adj p T).mp (mem_filter.mp hw).2
    have sub : openNbr (D.expansion p T) v ⊆ D.vertices e := by
      intro z hz
      obtain ⟨f,hf,h⟩ := (expanded_adj p T).mp (mem_filter.mp hz).2
      have eq : e = f := by
        by_contra hne
        exact disjoint_left.mp (hd e he f hf hne) (helper e ha.fst_mem) (helper f h.fst_mem)
      rw [eq]; exact (path_vert p f _).mp h.snd_mem
    exact (card_le_card sub).trans ((D.vertices_card e).trans (by decide))

/-- A physical solution is the union of the chosen paths restricted to
the seeds and their used interiors. Isolated unused vertices are removed. -/
def PhysicalSuccess (ω : CopyOutcome E J) : Prop :=
  ∃ T : D.Tree, (∀ e ∈ T.val, ∃ j : Fin J, ω (e,j) = true) ∧
    S ⊆ D.expandedVerts T ∧ D.expandedVerts T ⊆ S ∪ D.helpers ω ∧
    D.expansion p T ≤ G ∧
    (induceFinset (D.expansion p T) (D.expandedVerts T)).IsTree ∧
    ∀ v, deg (induceFinset (D.expansion p T) (D.expandedVerts T)) v ≤ 2048

private theorem physical_of_success {ω : CopyOutcome E J} (h : D.Success ω) :
    PhysicalSuccess p ω := by
  obtain ⟨T,he,hdeg,hd,hs⟩ := h
  refine ⟨T,he,subset_union_left,union_subset_union_right hs,?_,expanded_tree p T hd,?_⟩
  · intro v w ha
    obtain ⟨e,_,h'⟩ := (expanded_adj p T).mp ha
    exact h'.adj_sub
  · intro v
    refine le_trans ?_ (expanded_degree p T hdeg hd v.val)
    exact card_le_card_of_injOn Subtype.val
      (fun _ hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩)
      Subtype.val_injective.injOn

end CutOptions

/-- Concrete form of Lemma 4.4(2) in the graph carrying the option paths. -/
theorem lemma_4_4_physical [Fintype V] (D : CutOptions S B E) {G : SimpleGraph V}
    (p : D.Paths G) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n) (hs : 2^14 ≤ s)
    (μ : FinDist D.Tree) (hl : D.Loads s (D.marginal μ)) :
    (copyDist (J := fresh_J n) (D.marginal μ)
      (fun _ => ⟨μ.prob_nonneg _,μ.prob_le_one _⟩)).prob
      (fun ω => ¬ PhysicalSuccess p ω) < (n : ℝ)^(-16 : ℤ) := by
  refine lt_of_le_of_lt (FinDist.prob_mono _ ?_) (lemma_4_4_cut_sampling D hn hv hs μ hl)
  exact fun _ hf h => hf (physical_of_success p h)

end PolylogToughness
end
