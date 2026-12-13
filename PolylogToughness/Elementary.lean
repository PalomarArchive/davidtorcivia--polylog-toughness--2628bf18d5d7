module

public import PolylogToughness.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Toughness and elementary tools (Section 2.1) -/

namespace PolylogToughness
open SimpleGraph Finset
open scoped Classical
noncomputable section

/-! ## Proposition 2.1 -/

section Toughness
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {t t' : ℝ}

omit [Fintype V] in
/-- Toughness is preserved when its parameter is decreased. -/
theorem IsTough.mono (hle : t' ≤ t) (h : IsTough G t) : IsTough G t' :=
  fun S hc => (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans (h S hc)

private theorem two_components {W : Type*} [Finite W] {H : SimpleGraph W} {x y : W}
    (hn : ¬ H.Reachable x y) : 2 ≤ numComponents H := by
  let := Fintype.ofFinite H.ConnectedComponent
  rw [numComponents, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨_, _, fun he => hn (ConnectedComponent.exact he)⟩

/-- Every deletion of a complete graph leaves at most one component. -/
theorem IsTough.of_complete (h : IsCompleteGraph G) : IsTough G t := by
  intro S hc
  have hp : (deleteVerts G S).Preconnected := by
    intro x y
    by_cases he : x = y
    · subst y
      exact Reachable.rfl
    exact Adj.reachable (G := deleteVerts G S) (h _ _ (mt Subtype.ext he))
  let := hp.subsingleton_connectedComponent
  let := Fintype.ofFinite (deleteVerts G S).ConnectedComponent
  rw [numComponents, Nat.card_eq_fintype_card] at hc
  have hb := Fintype.card_le_one_iff_subsingleton.mpr hp.subsingleton_connectedComponent
  omega

private theorem isolated {W : Type*} {H : SimpleGraph W} {x y : W}
    (hx : ∀ z, ¬ H.Adj x z) (hr : H.Reachable x y) : x = y := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons h _ => exact (hx _ h).elim

private theorem cut_bound (h : IsTough G t) (ht : 0 ≤ t) (S : Finset V)
    {x y : V} (hx : x ∉ S) (hy : y ∉ S) (hne : x ≠ y)
    (ha : ∀ z, G.Adj x z → z ∈ S) : 2 * t ≤ (S.card : ℝ) := by
  have hc : 2 ≤ numComponents (deleteVerts G S) := by
    apply two_components (x := ⟨x,hx⟩) (y := ⟨y,hy⟩)
    intro hr
    exact hne (congrArg Subtype.val (isolated (H := deleteVerts G S) (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) (fun z hz => z.2 (ha _ hz)) hr))
  have hc' : (2 : ℝ) ≤ numComponents (deleteVerts G S) := by exact_mod_cast hc
  nlinarith [h S hc]

/-- Keeping two nonadjacent vertices gives the lower bound on graph order. -/
theorem IsTough.card_ge (h : IsTough G t) (ht : 0 ≤ t) (hn : ¬ IsCompleteGraph G) :
    2 * t + 2 ≤ (Fintype.card V : ℝ) := by
  unfold IsCompleteGraph at hn
  push Not at hn
  obtain ⟨x,y,hne,ha⟩ := hn
  have hb := cut_bound h ht ({x,y}ᶜ : Finset V) (x := x) (y := y)
    (by simp) (by simp) hne (by
      intro z hz
      simp only [mem_compl, mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact hz.ne rfl
      · exact ha hz)
  have he := card_add_card_compl ({x,y} : Finset V)
  rw [card_pair hne] at he
  linarith [show (2 : ℝ) + (({x,y}ᶜ : Finset V).card : ℝ) = Fintype.card V by exact_mod_cast he]

/-- Every deletion of fewer than twice the toughness leaves a connected graph. -/
theorem IsTough.connected_of_card_lt (h : IsTough G t) (ht : 0 ≤ t)
    (hn : ¬ IsCompleteGraph G) (S : Finset V) (hs : (S.card : ℝ) < 2 * t) :
    (deleteVerts G S).Connected := by
  have hlt : S.card < Fintype.card V := by
    exact_mod_cast (show (S.card : ℝ) < Fintype.card V by linarith [h.card_ge ht hn])
  obtain ⟨z,hz⟩ := exists_mem_notMem_of_card_lt_card (hlt.trans_eq card_univ.symm)
  rw [connected_iff]
  refine ⟨?_, ⟨⟨z,hz.2⟩⟩⟩
  intro x y
  by_contra hxy
  have hc := two_components hxy
  nlinarith [h S hc, show (2 : ℝ) ≤ numComponents (deleteVerts G S) by exact_mod_cast hc]

/-- The integer connectivity bound, including the required lower bound on graph order. -/
theorem IsTough.kConnected_of_noncomplete (h : IsTough G t) (ht : 0 ≤ t)
    (hn : ¬ IsCompleteGraph G) : IsKConnected G ⌈2 * t⌉₊ := by
  refine ⟨?_, fun S hs => h.connected_of_card_lt ht hn S (Nat.lt_ceil.mp hs)⟩
  rw [Nat.card_eq_fintype_card]
  have hc := h.card_ge ht hn
  have hp : 1 ≤ Fintype.card V := by
    exact_mod_cast (show (1 : ℝ) ≤ Fintype.card V by linarith)
  apply (Nat.le_sub_iff_add_le hp).mp
  rw [Nat.ceil_le, Nat.cast_sub hp]
  push_cast
  linarith

/-- Each vertex has degree at least twice the toughness in a noncomplete graph. -/
theorem IsTough.min_degree_ge (h : IsTough G t) (ht : 0 ≤ t)
    (hn : ¬ IsCompleteGraph G) (x : V) : 2 * t ≤ (deg G x : ℝ) := by
  by_cases hu : ∀ y, x ≠ y → G.Adj x y
  · have he : insert x (openNbr G x) = univ := by
      ext y
      by_cases he : y = x
      · simp [he]
      simp [openNbr, hu y (Ne.symm he)]
    have hb := congrArg Finset.card he
    rw [card_insert_of_notMem (by simp [openNbr]), card_univ] at hb
    have hc : (deg G x : ℝ) + 1 = Fintype.card V := by unfold deg; exact_mod_cast hb
    linarith [h.card_ge ht hn]
  push Not at hu
  obtain ⟨y,hne,ha⟩ := hu
  exact cut_bound h ht (openNbr G x) (by simp [openNbr]) (by simp [openNbr, ha])
    hne (fun z hz => by simp [openNbr, hz])

private theorem indep_disj {I : Finset V} (hi : IsIndepSet G I) :
    Disjoint I (Gamma G I) := by
  refine disjoint_left.mpr fun v hv hvg => ?_
  obtain ⟨x,hx,hxv⟩ := (mem_filter.mp hvg).2
  exact hi hx hv hxv.ne hxv

/-- Deleting the neighborhood isolates every member of an independent set. -/
theorem IsTough.gamma_indep_ge (h : IsTough G t) (ht : 0 ≤ t)
    (hn : ¬ IsCompleteGraph G) (I : Finset V) (hi : IsIndepSet G I) :
    t * (I.card : ℝ) ≤ ((Gamma G I).card : ℝ) := by
  by_cases hl : 2 ≤ I.card
  · let H := deleteVerts G (Gamma G I)
    let f : I → {v // v ∉ Gamma G I} :=
      fun x => ⟨x, disjoint_left.mp (indep_disj hi) x.2⟩
    have hf : Function.Injective (fun x => H.connectedComponentMk (f x)) := by
      intro x y he
      have he' : f x = f y := isolated (H := H)
        (fun z hz => z.2 (mem_filter.mpr ⟨mem_univ _, x, x.2, hz⟩))
        (ConnectedComponent.exact he)
      apply Subtype.ext
      exact congrArg (fun a : {v // v ∉ Gamma G I} => a.val) he'
    have hc : I.card ≤ numComponents H := by
      have hb := Nat.card_le_card_of_injective _ hf
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hb
      exact hb
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) ht).trans (h _ (hl.trans hc))
  rcases I.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have hs : openNbr G x ⊆ Gamma G I := fun z hz =>
    mem_filter.mpr ⟨mem_univ _, x, hx, (mem_filter.mp hz).2⟩
  have hb : (I.card : ℝ) ≤ 2 := by exact_mod_cast (le_of_not_ge hl)
  exact (show t * (I.card : ℝ) ≤ deg G x by nlinarith [h.min_degree_ge ht hn x]).trans
    (Nat.cast_le.mpr (card_le_card hs))

/-- The independence number satisfies the bound in a form free of division. -/
theorem IsTough.indepNum_le (h : IsTough G t) (ht : 0 ≤ t)
    (hn : ¬ IsCompleteGraph G) : (indepNum G : ℝ) * (t + 1) ≤ Fintype.card V := by
  obtain ⟨I,hi⟩ := exists_isNIndepSet_indepNum (G := G)
  have hb := card_le_univ (I ∪ Gamma G I)
  rw [card_union_of_disjoint (indep_disj hi.isIndepSet)] at hb
  unfold indepNum
  rw [← hi.card_eq]
  linarith [h.gamma_indep_ge ht hn I hi.isIndepSet,
    show (I.card : ℝ) + (Gamma G I).card ≤ Fintype.card V by exact_mod_cast hb]

omit [Fintype V] in
/-- Deleting a set costs at most half its size in toughness. -/
theorem IsTough.of_deleteVerts (h : IsTough G t) (X : Finset V)
    (_ht : 0 ≤ t - (X.card : ℝ) / 2) :
    IsTough (deleteVerts G X) (t - (X.card : ℝ) / 2) := by
  intro S hc
  let T := X ∪ S.image Subtype.val
  have hm (x : {v // v ∉ X}) : x.val ∉ T ↔ x ∉ S := by
    simp [T, x.property]
  let e : deleteVerts (deleteVerts G X) S ≃g deleteVerts G T :=
    { toFun := fun x => ⟨x.val.val, (hm x).mpr x.2⟩
      invFun := fun x => ⟨⟨x, fun hx => x.2 (mem_union_left _ hx)⟩, (hm _).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have he : numComponents (deleteVerts (deleteVerts G X) S) = numComponents (deleteVerts G T) :=
    Nat.card_congr e.connectedComponentEquiv
  rw [he] at hc ⊢
  have hb : T.card ≤ X.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  nlinarith [h T hc, show (T.card : ℝ) ≤ X.card + (S.card : ℝ) by exact_mod_cast hb,
    show (2 : ℝ) ≤ numComponents (deleteVerts G T) by exact_mod_cast hc]

/-- Proposition 2.1, grouping the noncomplete case and the deletion rule. -/
theorem prop_toughness_basics (h : IsTough G t) (ht : 0 ≤ t) :
    (¬ IsCompleteGraph G →
      IsKConnected G ⌈2 * t⌉₊ ∧
      (∀ x : V, 2 * t ≤ (deg G x : ℝ)) ∧
      2 * t + 2 ≤ (Fintype.card V : ℝ) ∧
      ∀ I, IsIndepSet G I → t * (I.card : ℝ) ≤ ((Gamma G I).card : ℝ)) ∧
    ∀ X : Finset V, 0 ≤ t - (X.card : ℝ) / 2 →
      IsTough (deleteVerts G X) (t - (X.card : ℝ) / 2) :=
  ⟨fun hn => ⟨h.kConnected_of_noncomplete ht hn, h.min_degree_ge ht hn, h.card_ge ht hn,
    h.gamma_indep_ge ht hn⟩, h.of_deleteVerts⟩

end Toughness

/-! ## Proposition 2.2(1). Convex price-capacity rule -/

section Prices

private theorem excess_step (x c v a : ℝ) :
    max 0 (x + a * (v - x) - c) ^ 2 ≤
      max 0 (x - c) ^ 2 + 2 * a * ((v - x) * max 0 (x - c)) + a ^ 2 * (v - x) ^ 2 := by
  have hb : max 0 (x + a * (v - x) - c) ≤ |max 0 (x - c) + a * (v - x)| := by
    refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
    linarith [le_max_right (0 : ℝ) (x - c)]
  exact (pow_le_pow_left₀ (le_max_left _ _) hb 2).trans (by rw [sq_abs]; exact le_of_eq (by ring))

/-- The convex hull is parametrized by the simplex of mixing weights. -/
theorem convex_price_capacity {ι N : Type*} [Fintype ι] [Nonempty ι] [Fintype N]
    (v : ι → N → ℝ) (c : N → ℝ)
    (h : ∀ y : N → ℝ, (∀ j, 0 ≤ y j) → ∃ i, ∑ j, v i j * y j ≤ ∑ j, c j * y j) :
    ∃ w : FinDist ι, ∀ j, ∑ i, w.w i * v i j ≤ c j := by
  let X (w : ι → ℝ) (j : N) := ∑ i, w i * v i j
  let F (w : ι → ℝ) := ∑ j, max 0 (X w j - c j) ^ 2
  have hcont : Continuous F := by unfold F X; fun_prop
  obtain ⟨w,hw,hmin⟩ := (isCompact_stdSimplex ℝ ι).exists_isMinOn
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩ hcont.continuousOn
  refine ⟨⟨w,hw.1,hw.2⟩, ?_⟩
  change ∀ j, X w j ≤ c j
  intro k
  by_contra! hk
  let y (j : N) := max 0 (X w j - c j)
  obtain ⟨i,hi⟩ := h y (fun j => le_max_left _ _)
  have hf : 0 < F w := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨k, mem_univ _, pow_pos (lt_max_of_lt_right (sub_pos.mpr hk)) _⟩
  let B := ∑ j, (v i j - X w j) ^ 2
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  let a := F w / (F w + B)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < F w + B)).mpr (by linarith)
  have he : a * B ≤ F w := by
    have he' : a * (F w + B) = F w := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let u := (1 - a) • w + a • Pi.single i (1 : ℝ)
  have hu : u ∈ stdSimplex ℝ ι := convex_stdSimplex ℝ ι hw (single_mem_stdSimplex ℝ i)
    (sub_nonneg.mpr ha') ha.le (by ring)
  have hx (j : N) : X u j = X w j + a * (v i j - X w j) := by
    simp only [X, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
      mul_assoc, ← mul_sum]
    simp [Pi.single_apply, ite_mul]
    ring
  have hd : ∑ j, (v i j - X w j) * y j ≤ - F w := by
    have hy (j : N) : max 0 (X w j - c j) ^ 2 = X w j * y j - c j * y j := by
      unfold y
      rcases le_total 0 (X w j - c j) with hj | hj
      · rw [max_eq_right hj]; ring
      · rw [max_eq_left hj]; ring
    unfold F
    simp_rw [hy, sub_mul, sum_sub_distrib]
    linarith
  have hu' : F u ≤ F w + 2 * a * (∑ j, (v i j - X w j) * y j) + a ^ 2 * B := by
    unfold F B
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [hx]
    exact excess_step _ _ _ _
  have hle : F w ≤ F u := hmin hu
  nlinarith [mul_le_mul_of_nonneg_left hd ha.le, mul_le_mul_of_nonneg_left he ha.le]

end Prices

/-! ## Proposition 2.2(2). Exponential tails -/

section Tails

/-- Strict lower bound on the natural logarithm of two. -/
theorem two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
/-- Strict upper bound on the natural logarithm of two. -/
theorem log_two_lt_three_fourths : Real.log 2 < (3 : ℝ) / 4 := by linarith [Real.log_two_lt_d9]
/-- Alternative name for the lower bound on log 2. -/
theorem ln2_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := two_thirds_lt_log_two
/-- Alternative name for the upper bound on log 2. -/
theorem ln2_lt_three_fourths : Real.log 2 < (3 : ℝ) / 4 := log_two_lt_three_fourths
/-- An upper bound on the base of the natural logarithm. -/
theorem exp_one_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
/-- The exponential lies above its tangent at zero. -/
theorem one_add_le_exp (a : ℝ) : 1 + a ≤ Real.exp a := by
  rw [add_comm]; exact Real.add_one_le_exp a

private theorem exp_chord (b : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Real.exp (b * a) ≤ (1 - a) + a * Real.exp b := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ b)
    (sub_nonneg.mpr ha') ha (by ring)
  simpa [smul_eq_mul, mul_comm a b] using h

/-- On the unit interval the exponential with base two lies below its chord. -/
theorem two_rpow_le_one_add {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (2 : ℝ) ^ a ≤ 1 + a := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h := exp_chord (Real.log 2) ha ha'
  rw [Real.exp_log (by norm_num)] at h
  linarith

private theorem tail_bound {Ω : Type*} [Fintype Ω] (ν : FinDist Ω) (Z : Ω → ℝ)
    (x b : ℝ) (h : ν.expect (fun ω => (2 : ℝ) ^ Z ω) ≤ b) :
    ν.prob (fun ω => x ≤ Z ω) ≤ b * (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  exact (ν.prob_mono (E₂ := fun ω => (2 : ℝ) ^ x ≤ (2 : ℝ) ^ Z ω)
    (fun _ hz => Real.rpow_le_rpow_of_exponent_le (by norm_num) hz)).trans
    ((ν.markov (fun _ => by positivity) (by positivity)).trans
      (div_le_div_of_nonneg_right h (by positivity)))

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

/-- Histories are compared on all indices strictly before the current step.
Multiplying by the mass of each history handles histories of mass zero. -/
def PastMeanBound (ν : FinDist Ω) (X : Fin m → Ω → ℝ) (b : Fin m → ℝ) : Prop :=
  ∀ k ω₀, let S := univ.filter (fun ω => ∀ j, j < k → X j ω = X j ω₀)
          (∑ ω ∈ S, ν.w ω * X k ω) ≤ b k * ∑ ω ∈ S, ν.w ω

/-- Successive conditioning on the observed history bounds the upper tail. -/
theorem exp_tail_martingale (ν : FinDist Ω) (X : Fin m → Ω → ℝ) (b : Fin m → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (_hb : ∀ i, 0 ≤ b i)
    {μ : ℝ} (hμ : ∑ i, b i = μ) (hp : PastMeanBound ν X b) (x : ℝ) :
    ν.prob (fun ω => x ≤ ∑ i, X i ω) ≤ Real.exp μ * (2 : ℝ) ^ (-x) := by
  subst μ
  apply tail_bound ν (fun ω => ∑ i, X i ω)
  suffices h : ∀ S : Finset (Fin m),
      ν.expect (fun ω => (2 : ℝ) ^ (∑ i ∈ S, X i ω)) ≤ Real.exp (∑ i ∈ S, b i) from h _
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp [FinDist.expect_const]
  | insert k S hlt ih =>
    have hk : k ∉ S := fun h => lt_irrefl k (hlt _ h)
    simp_rw [sum_insert hk, Real.exp_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
    let g (ω : Ω) := fun j : Fin m => if j < k then X j ω else 0
    let Z (ω : Ω) := (2 : ℝ) ^ (∑ i ∈ S, X i ω)
    let T := univ.image g
    have hg : ∀ ω ∈ univ, g ω ∈ T := fun ω h => mem_image_of_mem g h
    unfold FinDist.expect
    rw [← sum_fiberwise_of_maps_to hg, ← sum_fiberwise_of_maps_to hg (fun ω => ν.w ω * Z ω),
      mul_sum]
    apply sum_le_sum
    intro y hy
    obtain ⟨ω₀,_,rfl⟩ := mem_image.mp hy
    let A := univ.filter (fun ω => g ω = g ω₀)
    have he (ω : Ω) : g ω = g ω₀ ↔ ∀ j, j < k → X j ω = X j ω₀ := by
      constructor
      · intro h j hj
        simpa [g, hj] using congrFun h j
      · intro h
        funext j
        by_cases hj : j < k
        · simp [g, hj, h j hj]
        simp [g, hj]
    have ha : (∑ ω ∈ A, ν.w ω * X k ω) ≤ b k * ∑ ω ∈ A, ν.w ω := by
      simp only [A, he]
      exact hp k ω₀
    have hz (ω : Ω) (hω : ω ∈ A) : Z ω = Z ω₀ := by
      unfold Z
      rw [sum_congr (s₂ := S) (g := fun i => X i ω₀) rfl
        (fun j hj => (he ω).mp (mem_filter.mp hω).2 j (hlt j hj))]
    have hu : (∑ ω ∈ A, ν.w ω * (2 : ℝ) ^ X k ω) ≤ Real.exp (b k) * ∑ ω ∈ A, ν.w ω := by
      calc
        _ ≤ ∑ ω ∈ A, ν.w ω * (1 + X k ω) := sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (two_rpow_le_one_add (hX k ω).1 (hX k ω).2) (ν.nonneg ω)
        _ ≤ (1 + b k) * ∑ ω ∈ A, ν.w ω := by simp only [mul_add, mul_one, sum_add_distrib]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (one_add_le_exp _) (sum_nonneg fun ω _ => ν.nonneg ω)
    change (∑ ω ∈ A, ν.w ω * ((2 : ℝ) ^ X k ω * Z ω)) ≤
      Real.exp (b k) * ∑ ω ∈ A, ν.w ω * Z ω
    calc
      _ = (∑ ω ∈ A, ν.w ω * (2 : ℝ) ^ X k ω) * Z ω₀ := by
        rw [sum_mul]
        exact sum_congr rfl fun ω hω => by rw [hz ω hω, mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hu (by unfold Z; positivity : 0 ≤ Z ω₀)).trans_eq
        (by rw [mul_assoc, sum_mul]; congr 1; exact sum_congr rfl fun ω hω => by rw [hz ω hω])

/-- The sequential bound at twice the sum of the conditional mean bounds. -/
theorem exp_tail_martingale_double (ν : FinDist Ω) (X : Fin m → Ω → ℝ) (b : Fin m → ℝ)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, 0 ≤ b i)
    {μ : ℝ} (hμ : ∑ i, b i = μ) (hp : PastMeanBound ν X b) :
    ν.prob (fun ω => 2 * μ ≤ ∑ i, X i ω) ≤ (Real.exp 1 / 4) ^ μ := by
  refine (exp_tail_martingale ν X b hX hb hμ hp _).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num),
    ← div_eq_mul_inv, Real.rpow_mul (by norm_num), ← Real.exp_mul]
  norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

private theorem product_moment (ν : ∀ i, FinDist (α i)) (X : ∀ i, α i → ℝ) (b : ι → ℝ)
    (h : ∀ i, (ν i).expect (fun a => (2 : ℝ) ^ X i a) ≤ Real.exp (b i)) :
    (FinDist.pi ν).expect (fun ω => (2 : ℝ) ^ (∑ i, X i (ω i))) ≤ Real.exp (∑ i, b i) := by
  have he (ω : ∀ i, α i) : (2 : ℝ) ^ (∑ i, X i (ω i)) = ∏ i, (2 : ℝ) ^ X i (ω i) := by
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_sum, Real.exp_sum]
  simp only [FinDist.expect, FinDist.pi, he, ← prod_mul_distrib, Real.exp_sum]
  rw [← Fintype.prod_sum (fun i a => (ν i).w a * (2 : ℝ) ^ X i a)]
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun a _ =>
    mul_nonneg ((ν i).nonneg a) (by positivity)) (fun i _ => h i)

/-- Upper tail for independent variables taking values in the unit interval. -/
theorem exp_tail_indep_upper (ν : ∀ i, FinDist (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, X i a ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hμ : ∑ i, (ν i).expect (X i) = μ) (x : ℝ) :
    (FinDist.pi ν).prob (fun ω => x ≤ ∑ i, X i (ω i)) ≤ Real.exp μ * (2 : ℝ) ^ (-x) := by
  subst μ
  apply tail_bound (FinDist.pi ν) (fun ω => ∑ i, X i (ω i))
  apply product_moment ν X (fun i => (ν i).expect (X i))
  intro i
  refine ((ν i).expect_mono (fun a => two_rpow_le_one_add (hX i a).1 (hX i a).2)).trans ?_
  rw [FinDist.expect_add, FinDist.expect_const]
  exact one_add_le_exp _

/-- Both lower-tail estimates at half the mean, valid throughout the unit interval. -/
theorem exp_tail_indep_lower (ν : ∀ i, FinDist (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, X i a ∈ Set.Icc (0 : ℝ) 1) {μ : ℝ}
    (hμ : ∑ i, (ν i).expect (X i) = μ) :
    (FinDist.pi ν).prob (fun ω => (∑ i, X i (ω i)) ≤ μ / 2) ≤
      (2 : ℝ) ^ (μ / 2) * Real.exp (-μ / 2) ∧
    (2 : ℝ) ^ (μ / 2) * Real.exp (-μ / 2) ≤ Real.exp (-μ / 8) := by
  have hp : 0 ≤ μ := hμ ▸ sum_nonneg (fun i _ =>
    sum_nonneg (fun a _ => mul_nonneg ((ν i).nonneg a) (hX i a).1))
  refine ⟨?_, ?_⟩
  · have hm := product_moment ν (fun i a => -X i a) (fun i => (-1/2) * (ν i).expect (X i))
      (by
        intro i
        have hb (a : α i) : (2 : ℝ) ^ (-X i a) ≤ 1 + (-1/2) * X i a := by
          have hc := exp_chord (-Real.log 2) (hX i a).1 (hX i a).2
          rw [Real.exp_neg, Real.exp_log (by norm_num)] at hc
          rw [Real.rpow_def_of_pos (by norm_num), mul_neg, ← neg_mul]
          linarith
        refine ((ν i).expect_mono hb).trans ?_
        rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_const_mul]
        exact one_add_le_exp _)
    simp only [sum_neg_distrib, ← mul_sum, hμ, show (-1/2 : ℝ) * μ = -μ / 2 by ring] at hm
    have h := tail_bound (FinDist.pi ν) (fun ω => -(∑ i, X i (ω i))) (-(μ/2)) _ hm
    simpa only [neg_le_neg_iff, neg_neg, mul_comm] using h
  · rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, Real.exp_le_exp]
    nlinarith [log_two_lt_three_fourths]

end Tails

/-! ## Proposition 2.2(4). Local lemma on finite product spaces -/

section LocalLemma
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  {J : Type*} [Fintype J] [DecidableEq J]

/-- Agreement on the specified coordinates determines membership in the event. -/
def EventDepends (A : Finset ι) (E : (∀ a, α a) → Prop) : Prop :=
  ∀ ω ω', (∀ a ∈ A, ω a = ω' a) → (E ω ↔ E ω')

/-- Other events sharing at least one variable with event i. -/
def depNeighbors (deps : J → Finset ι) (i : J) : Finset J :=
  univ.filter fun j => i ≠ j ∧ ¬ Disjoint (deps i) (deps j)

private theorem independent_blocks (ν : ∀ i, FinDist (α i)) (A : Finset ι)
    (E F : (∀ a, α a) → Prop) (he : EventDepends A E) (hf : EventDepends Aᶜ F) :
    (FinDist.pi ν).prob (fun ω => E ω ∧ F ω) =
      (FinDist.pi ν).prob E * (FinDist.pi ν).prob F := by
  let μ := FinDist.pi ν
  let mix (x y : ∀ i, α i) := fun i => if i ∈ A then x i else y i
  let f (p : (∀ i, α i) × (∀ i, α i)) := (mix p.1 p.2, mix p.2 p.1)
  have hinv : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ A <;> simp [f, mix, hi]
  let e := hinv.toPerm
  have hw (x y : ∀ i, α i) : μ.w x * μ.w y = μ.w (mix x y) * μ.w (mix y x) := by
    simp only [μ, FinDist.pi, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [mix, hi, mul_comm]
  let Z (P : (∀ i, α i) → Prop) (x : ∀ i, α i) := if P x then μ.w x else 0
  calc
    _ = ∑ p : (∀ i, α i) × (∀ i, α i), Z (fun x => E x ∧ F x) p.1 * μ.w p.2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, μ.sum_one, mul_one]
      rfl
    _ = ∑ p : (∀ i, α i) × (∀ i, α i), Z E p.1 * Z F p.2 := by
      apply Fintype.sum_equiv e
      rintro ⟨x,y⟩
      change Z (fun a => E a ∧ F a) x * μ.w y = Z E (mix x y) * Z F (mix y x)
      have h₁ := he (mix x y) x (fun i hi => by simp [mix, hi])
      have h₂ := hf (mix y x) x (fun i hi => by simp [mix, mem_compl.mp hi])
      by_cases hx : E x <;> by_cases hy : F x <;> simp [Z, h₁, h₂, hx, hy, hw x y]
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, ← sum_mul]; rfl

/-- The asymmetric local lemma for arbitrary finite index types, including Fin m. -/
theorem lovasz_local_lemma (ν : ∀ a, FinDist (α a)) (E : J → (∀ a, α a) → Prop)
    (deps : J → Finset ι) (_hne : ∀ i, deps i ≠ ∅)
    (hd : ∀ i, EventDepends (deps i) (E i)) (x : J → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (0 : ℝ) 1)
    (hp : ∀ i, (FinDist.pi ν).prob (E i) ≤ x i * ∏ j ∈ depNeighbors deps i, (1 - x j)) :
    0 < (FinDist.pi ν).prob (fun ω => ∀ i, ¬ E i ω) := by
  let μ := FinDist.pi ν
  let avoid (S : Finset J) (ω : ∀ a, α a) := ∀ j ∈ S, ¬ E j ω
  let P (S : Finset J) := μ.prob (avoid S)
  let q (i : J) := 1 - x i
  have hq (i : J) : 0 < q i := sub_pos.mpr (hx i).2
  have main (S : Finset J) : ∀ T ⊆ S, (∏ j ∈ S \ T, q j) * P T ≤ P S := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro T ht
      by_cases he : S ⊆ T
      · simp [Subset.antisymm he ht]
      obtain ⟨i,hi⟩ := sdiff_nonempty.mpr he
      obtain ⟨hiS,hiT⟩ := mem_sdiff.mp hi
      let R := S.erase i
      let B := R \ depNeighbors deps i
      have hr : R ⊂ S := erase_ssubset hiS
      have hf : EventDepends (deps i)ᶜ (avoid B) := by
        intro u v huv
        unfold avoid
        refine forall_congr' fun j => forall_congr' fun hj => not_congr (hd j u v ?_)
        obtain ⟨hjR,hjn⟩ := mem_sdiff.mp hj
        have hdis : Disjoint (deps i) (deps j) := by
          by_contra hh
          exact hjn (mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hjR).1.symm, hh⟩)
        exact fun a ha => huv a (mem_compl.mpr (disjoint_right.mp hdis ha))
      have hb : B ⊆ R := sdiff_subset
      have hsub : R \ B ⊆ depNeighbors deps i := by
        intro j hj
        by_contra hn
        exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, hn⟩)
      have hprod := prod_le_prod_of_subset_of_le_one₀ (f := q) hsub
        (fun j _ => (hq j).le) (fun j _ _ => sub_le_self _ (hx j).1)
      have hbad : μ.prob (fun ω => E i ω ∧ avoid B ω) ≤ x i * P R := by
        rw [independent_blocks ν _ _ _ (hd i) hf]
        calc
          _ ≤ (x i * ∏ j ∈ R \ B, q j) * P B :=
            mul_le_mul_of_nonneg_right ((hp i).trans
              (mul_le_mul_of_nonneg_left hprod (hx i).1)) (μ.prob_nonneg _)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih R hr B hb) (hx i).1
      have hun : P R ≤ P S + μ.prob (fun ω => E i ω ∧ avoid B ω) := by
        refine le_trans (μ.prob_mono ?_) (μ.prob_union_le (avoid S) _)
        intro ω hω
        by_cases h : E i ω
        · exact Or.inr ⟨h, fun j hj => hω j (hb hj)⟩
        left
        intro j hj
        by_cases heq : j = i
        · exact heq.symm ▸ h
        exact hω j (mem_erase.mpr ⟨heq,hj⟩)
      have hstep : q i * P R ≤ P S := by unfold q; linarith
      have ht' : T ⊆ R := subset_erase.mpr ⟨ht,hiT⟩
      rw [← mul_prod_erase _ q hi, ← erase_sdiff_comm, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih R hr T ht') (hq i).le).trans hstep
  have h0 : P ∅ = 1 := by simp [P, avoid, FinDist.prob, μ.sum_one]
  have hu := main univ ∅ (empty_subset _)
  rw [sdiff_empty, h0, mul_one] at hu
  simpa only [P, avoid, mem_univ, forall_const] using
    (lt_of_lt_of_le (prod_pos (fun j _ => hq j)) hu)

private theorem product_union_bound {K : Type*} (x : K → ℝ)
    (hx : ∀ j, x j ∈ Set.Ico (0 : ℝ) 1) (S : Finset K) :
    1 - ∑ j ∈ S, x j ≤ ∏ j ∈ S, (1 - x j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx i).2.le))
    nlinarith [mul_nonneg (hx i).1 (sum_nonneg (s := S) fun j _ => (hx j).1)]

/-- The per-variable criterion with weights equal to probability times two to the dependency count. -/
theorem lovasz_local_lemma_vars (ν : ∀ a, FinDist (α a)) (E : J → (∀ a, α a) → Prop)
    (deps : J → Finset ι) (hne : ∀ i, deps i ≠ ∅)
    (hd : ∀ i, EventDepends (deps i) (E i))
    (hv : ∀ a, (∑ j with a ∈ deps j, (2 : ℝ) ^ (deps j).card * (FinDist.pi ν).prob (E j))
      ≤ 1 / 8) : 0 < (FinDist.pi ν).prob (fun ω => ∀ i, ¬ E i ω) := by
  let x (i : J) := (2 : ℝ) ^ (deps i).card * (FinDist.pi ν).prob (E i)
  have h0 (i : J) : 0 ≤ x i := mul_nonneg (by positivity) (FinDist.prob_nonneg _ _)
  have hx (i : J) : x i ∈ Set.Ico (0 : ℝ) 1 := by
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr (hne i)
    exact ⟨h0 i, lt_of_le_of_lt ((single_le_sum (f := x) (fun j _ => h0 j)
      (mem_filter.mpr ⟨mem_univ i,ha⟩)).trans (hv a)) (by norm_num)⟩
  apply lovasz_local_lemma ν E deps hne hd x hx
  intro i
  let N := depNeighbors deps i
  have ha (j : J) : ∃ a ∈ deps i, j ∈ N → a ∈ deps j := by
    by_cases hj : j ∈ N
    · obtain ⟨a,h₁,h₂⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2.2
      exact ⟨a,h₁,fun _ => h₂⟩
    obtain ⟨a,h₁⟩ := nonempty_iff_ne_empty.mpr (hne i)
    exact ⟨a,h₁,fun h => (hj h).elim⟩
  choose f hf hg using ha
  have hprod : (1/2 : ℝ) ^ (deps i).card ≤ ∏ j ∈ N, (1 - x j) := by
    rw [← prod_fiberwise_of_maps_to (s := N) (t := deps i) (g := f) (fun j _ => hf j)]
    rw [← prod_const]
    refine prod_le_prod₀ (by intros; norm_num) ?_
    intro a _
    refine le_trans ?_ (product_union_bound x hx _)
    have hs : N.filter (fun j => f j = a) ⊆ univ.filter (fun j => a ∈ deps j) := by
      intro j hj
      obtain ⟨hjN,rfl⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_univ _, hg j hjN⟩
    have hb := (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => h0 j)).trans (hv a)
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (h0 i))
  unfold x
  rw [mul_comm _ ((FinDist.pi ν).prob _), mul_assoc, ← mul_pow]
  norm_num

private theorem degree_product (d : ℕ) (hd : 1 ≤ d) :
    (1 : ℝ) / 4 ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : ((1 + 1 / (d : ℝ)) ^ d) ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ (by positivity) (one_add_le_exp _) d).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_one_div, div_self hd'.ne']
  rw [show 1 - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ by field_simp; ring,
    inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [exp_one_lt_three] :
    (1 + 1 / (d : ℝ)) ^ d ≤ 4)

/-- The symmetric criterion with a uniform bound on dependency degree. -/
theorem lovasz_local_lemma_symm (ν : ∀ a, FinDist (α a)) (E : J → (∀ a, α a) → Prop)
    (deps : J → Finset ι) (hne : ∀ i, deps i ≠ ∅)
    (hd : ∀ i, EventDepends (deps i) (E i)) (d : ℕ) (hd₁ : 1 ≤ d)
    (hdeg : ∀ i, (depNeighbors deps i).card ≤ d)
    (hp : ∀ i, (FinDist.pi ν).prob (E i) ≤ 1 / (4 * ((d : ℝ) + 1))) :
    0 < (FinDist.pi ν).prob (fun ω => ∀ i, ¬ E i ω) := by
  let u := 1 / ((d : ℝ) + 1)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u < 1 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd₁
    exact (div_lt_one (by positivity : 0 < (d : ℝ) + 1)).mpr (by linarith)
  apply lovasz_local_lemma ν E deps hne hd (fun _ => u) (fun _ => ⟨hu,hu'⟩)
  intro i
  rw [prod_const]
  refine (hp i).trans ?_
  rw [show (1 : ℝ) / (4 * ((d : ℝ) + 1)) = u * (1 / 4) by unfold u; field_simp]
  exact mul_le_mul_of_nonneg_left ((degree_product d hd₁).trans
    (pow_le_pow_of_le_one (sub_nonneg.mpr hu'.le) (sub_le_self _ hu) (hdeg i))) hu

end LocalLemma

/-! ## Proposition 2.2(3). Hall, integer flows and vertex Menger -/

/-- Hall's marriage criterion, with neighborhoods given as finite sets. -/
theorem hall_injection_of_nbr_card {A B : Type*} [DecidableEq B] (N : A → Finset B) :
    (∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a) ↔
      ∀ I : Finset A, I.card ≤ (I.biUnion N).card :=
  (all_card_le_biUnion_card_iff_exists_injective N).symm

section Flow
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Net outflow is n at s, minus n at t and zero elsewhere. -/
def FlowBalance (f : V → V → ℕ) (s t : V) (n : ℕ) : Prop :=
  ∀ v, (∑ y, f v y) + (if t = v then n else 0) =
    (∑ y, f y v) + (if s = v then n else 0)

/-- A directed integer flow of specified value, with an upper bound on each arc. -/
def IsIntFlow (cap : V → V → ℕ) (s t : V) (f : V → V → ℕ) (n : ℕ) : Prop :=
  (∀ x y, f x y ≤ cap x y) ∧ FlowBalance f s t n

/-- Capacity of the arcs leaving the source side S. -/
def cutCapacity (cap : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, cap x y

/-- A simple directed path from x to t, recording its vertex set and arc counts.
The first vertex of a nonempty path is absent from its tail. -/
inductive DirectedPath (t : V) : V → Finset V → (V → V → ℕ) → Prop
  | stop : DirectedPath t t {t} (fun _ _ => 0)
  | step {x y : V} {A : Finset V} {p : V → V → ℕ} (fresh : x ∉ A)
      (tail : DirectedPath t y A p) :
      DirectedPath t x (insert x A)
        (fun u v => (if x = u then if y = v then 1 else 0 else 0) + p u v)

variable {s t : V} {n : ℕ} {f cap p : V → V → ℕ} {A : Finset V}

omit [Fintype V] in
private theorem path_bounds (h : DirectedPath t s A p) :
    ∀ u v, p u v ≤ 1 ∧ (0 < p u v → u ∈ A) := by
  induction h with
  | stop => simp
  | @step x y A p hx _ ih =>
    intro u v
    obtain ⟨hb,ha⟩ := ih u v
    by_cases he : x = u
    · subst u
      have hz : p x v = 0 := Nat.eq_zero_of_not_pos (mt ha hx)
      simp [hz]
      split <;> simp
    simp only [if_neg he, zero_add]
    exact ⟨hb, fun h => mem_insert_of_mem (ha h)⟩

/-- A simple path carries one unit from its first vertex to its last. -/
theorem DirectedPath.balance (h : DirectedPath t s A p) : FlowBalance p s t 1 := by
  induction h with
  | stop => intro v; rfl
  | @step x y A p hx _ ih =>
    intro v
    have hi := ih v
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    by_cases he : x = v
    · simp only [if_pos he, sum_ite_eq, mem_univ, if_true]; omega
    · simp only [if_neg he, sum_const_zero]; omega

/-- A relation has a simple path or a forward-closed set separating the endpoints. -/
private theorem path_or_cut (R : V → V → Prop) (s t : V) :
    (∃ A p, DirectedPath t s A p ∧ ∀ u v, 0 < p u v → R u v) ∨
      ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ ∀ u ∈ S, ∀ v ∉ S, ¬ R u v := by
  let good (x : V) := ∃ A p, DirectedPath t x A p ∧ ∀ u v, 0 < p u v → R u v
  have suffixes {x A p} (h : DirectedPath t x A p) (ha : ∀ u v, 0 < p u v → R u v) :
      ∀ z ∈ A, good z := by
    induction h with
    | stop =>
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨_,_,.stop,ha⟩
    | step hx h ih =>
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨_,_,.step hx h,ha⟩
      exact ih (fun u v huv => ha u v (Nat.add_pos_right _ huv)) z hz
  by_cases hs : good s
  · exact Or.inl hs
  have ht : good t := ⟨_,_,.stop,fun _ _ h => (Nat.lt_irrefl _ h).elim⟩
  right
  refine ⟨univ.filter (fun x => ¬ good x), by simp [hs], by simp [ht], ?_⟩
  intro x hx y hy hxy
  have hnx := (mem_filter.mp hx).2
  have gy : good y := by simpa using hy
  obtain ⟨A,p,h,ha⟩ := gy
  have hxa : x ∉ A := fun hm => hnx (suffixes h ha x hm)
  apply hnx
  refine ⟨_,_,.step hxa h,?_⟩
  intro u v huv
  by_cases hu : x = u
  · subst u
    by_cases hv : y = v
    · exact hv ▸ hxy
    exact ha _ _ (by simpa [hv] using huv)
  exact ha _ _ (by simpa [hu] using huv)

private theorem balance_cut (h : FlowBalance f s t n) (S : Finset V) (hs : s ∈ S) (ht : t ∉ S) :
    cutCapacity f S = (∑ x ∈ S, ∑ y ∈ Sᶜ, f y x) + n := by
  have he := sum_congr (s₁ := S) rfl (fun v _ => h v)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq, if_pos hs, if_neg ht] at he
  have h₁ (x : V) := (sum_add_sum_compl S (f x)).symm
  have h₂ (x : V) := (sum_add_sum_compl S (fun y => f y x)).symm
  have ho := sum_congr (s₁ := S) rfl (fun x _ => h₁ x)
  have hi := sum_congr (s₁ := S) rfl (fun x _ => h₂ x)
  rw [sum_add_distrib] at ho hi
  rw [sum_comm (s := S) (t := S)] at hi
  unfold cutCapacity
  omega

/-- Every separating cut bounds the value of a feasible flow. -/
theorem IsIntFlow.le_cut (h : IsIntFlow cap s t f n) (S : Finset V) (hs : s ∈ S)
    (ht : t ∉ S) : n ≤ cutCapacity cap S :=
  calc
    n ≤ cutCapacity f S := by rw [balance_cut h.2 S hs ht]; omega
    _ ≤ _ := sum_le_sum fun x _ => sum_le_sum fun y _ => h.1 x y

private theorem balance_add {g : V → V → ℕ} {m : ℕ}
    (h : FlowBalance f s t n) (hg : FlowBalance g s t m) :
    FlowBalance (fun x y => f x y + g x y) s t (n + m) := by
  intro v
  have a := h v
  have b := hg v
  simp only [sum_add_distrib]
  split_ifs at * <;> omega

private theorem cancel_opposites (h : FlowBalance f s t n) :
    FlowBalance (fun x y => f x y - f y x) s t n := by
  intro v
  have he := sum_congr (s₁ := univ) rfl (fun y _ =>
    show f v y - f y v + f y v = f y v - f v y + f v y by omega)
  rw [sum_add_distrib, sum_add_distrib] at he
  have hh := h v
  dsimp only
  omega

private theorem augment_or_saturate (h : IsIntFlow cap s t f n) :
    (∃ g, IsIntFlow cap s t g (n + 1)) ∨
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ cutCapacity cap S = n := by
  rcases path_or_cut (fun x y => f x y < cap x y ∨ 0 < f y x) s t with
    ⟨A,p,hp,hr⟩ | ⟨S,hs,ht,hcut⟩
  · left
    refine ⟨_, ?_, cancel_opposites (balance_add h.2 hp.balance)⟩
    intro x y
    have hb := (path_bounds hp x y).1
    have hc := h.1 x y
    have hd := hr x y
    omega
  · right
    refine ⟨S,hs,ht,?_⟩
    have he : cutCapacity cap S = cutCapacity f S := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      exact le_antisymm (le_of_not_gt (fun he => hcut x hx y (mem_compl.mp hy) (Or.inl he)))
        (h.1 x y)
    rw [he, balance_cut h.2 S hs ht]
    have hz : (∑ x ∈ S, ∑ y ∈ Sᶜ, f y x) = 0 := sum_eq_zero fun x hx =>
      sum_eq_zero fun y hy => Nat.eq_zero_of_not_pos
        (fun hpos => hcut x hx y (mem_compl.mp hy) (Or.inr hpos))
    rw [hz, zero_add]

/-- A flow and a cut attaining the same value certify both extrema. -/
theorem exists_max_int_flow_eq_min_cut (cap : V → V → ℕ) (s t : V) (hst : s ≠ t) :
    ∃ (n : ℕ) (f : V → V → ℕ) (S : Finset V), IsIntFlow cap s t f n ∧
      s ∈ S ∧ t ∉ S ∧ cutCapacity cap S = n ∧
      (∀ g m, IsIntFlow cap s t g m → m ≤ n) ∧
      (∀ T : Finset V, s ∈ T → t ∉ T → n ≤ cutCapacity cap T) := by
  let D : Set ℕ := {k | ∃ f, IsIntFlow cap s t f k}
  have hn : D.Nonempty :=
    ⟨0,fun _ _ => 0,fun _ _ => Nat.zero_le _,by intro v; simp⟩
  have hb : BddAbove D := by
    refine ⟨cutCapacity cap {s},?_⟩
    rintro k ⟨g,hg⟩
    exact hg.le_cut _ (mem_singleton_self _) (by simp [Ne.symm hst])
  obtain ⟨f,hf⟩ := Nat.sSup_mem hn hb
  have hm (g m) (hg : IsIntFlow cap s t g m) : m ≤ sSup D := le_csSup hb ⟨g,hg⟩
  rcases augment_or_saturate hf with ⟨g,hg⟩ | ⟨S,hs,ht,he⟩
  · exact (Nat.not_succ_le_self _ (hm g _ hg)).elim
  exact ⟨_,f,S,hf,hs,ht,he,hm,hf.le_cut⟩

private theorem remove_unit (h : FlowBalance f s t (n + 1)) (hp : FlowBalance p s t 1)
    (hl : ∀ x y, p x y ≤ f x y) : FlowBalance (fun x y => f x y - p x y) s t n := by
  intro v
  dsimp only
  rw [sum_tsub_distrib _ (fun y _ => hl v y), sum_tsub_distrib _ (fun x _ => hl x v)]
  have ho := sum_le_sum (s := univ) (fun y _ => hl v y)
  have hi := sum_le_sum (s := univ) (fun x _ => hl x v)
  have a := h v
  have b := hp v
  split_ifs at * <;> omega

/-- Removing a circulation leaves exactly n simple unit paths, counted with multiplicity. -/
theorem IsIntFlow.path_decomposition (h : IsIntFlow cap s t f n) :
    ∃ (P : Fin n → V → V → ℕ) (r : V → V → ℕ),
      (∀ i, ∃ A, DirectedPath t s A (P i)) ∧ FlowBalance r s t 0 ∧
      ∀ x y, f x y = (∑ i, P i x y) + r x y := by
  induction n generalizing f with
  | zero => exact ⟨Fin.elim0, f, fun i => i.elim0, h.2, by simp⟩
  | succ n ih =>
    rcases path_or_cut (fun u v => 0 < f u v) s t with ⟨A,p,hp,hr⟩ | ⟨S,hs,ht,hc⟩
    · have hl (x y : V) : p x y ≤ f x y := by
        have hb := (path_bounds hp x y).1
        have ha := hr x y
        omega
      obtain ⟨P,r,hP,hr',he⟩ := ih (f := fun x y => f x y - p x y)
        ⟨fun x y => (Nat.sub_le _ _).trans (h.1 x y), remove_unit h.2 hp.balance hl⟩
      refine ⟨Fin.cons p P, r, ?_, hr', ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨A,hp⟩
        | succ i => simpa only [Fin.cons_succ] using hP i
      · intro x y
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have h₁ := he x y
        have h₂ := hl x y
        omega
    · have he := balance_cut h.2 S hs ht
      have hz : cutCapacity f S = 0 := sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
        Nat.eq_zero_of_not_pos (hc u hu v (mem_compl.mp hv))
      omega

/-- One arc followed by a simple return path. A loop uses the trivial return path. -/
def DirectedCycle (c : V → V → ℕ) : Prop :=
  ∃ (x y : V) (A : Finset V) (p : V → V → ℕ), DirectedPath x y A p ∧
    ∀ u v, c u v = (if x = u then if y = v then 1 else 0 else 0) + p u v

private theorem split_arc {g : V → V → ℕ} {x y : V}
    (he : ∀ u v, f u v = (if x = u then if y = v then 1 else 0 else 0) + g u v)
    (v : V) :
    (∑ z, f v z) = (if x = v then 1 else 0) + ∑ z, g v z ∧
    (∑ z, f z v) = (if y = v then 1 else 0) + ∑ z, g z v := by
  simp_rw [he, sum_add_distrib]
  by_cases hv : x = v <;> simp [hv]

private theorem cycle_of_circulation (h : FlowBalance f s t 0) (x y : V) (hxy : 0 < f x y) :
    ∃ c, DirectedCycle c ∧ ∀ a b, c a b ≤ f a b := by
  let g (u v : V) := f u v - (if x = u then if y = v then 1 else 0 else 0)
  have he (u v : V) : f u v = (if x = u then if y = v then 1 else 0 else 0) + g u v := by
    unfold g
    split_ifs <;> subst_vars <;> omega
  have hg : IsIntFlow g y x g 1 := by
    refine ⟨fun _ _ => le_rfl, ?_⟩
    intro v
    have hv := h v
    simp only [ite_self, add_zero] at hv
    obtain ⟨h₁,h₂⟩ := split_arc he v
    omega
  obtain ⟨P,r,hP,_,hpr⟩ := hg.path_decomposition
  obtain ⟨A,hA⟩ := hP 0
  refine ⟨fun u v => (if x = u then if y = v then 1 else 0 else 0) + P 0 u v,
    ⟨x,y,A,P 0,hA,fun _ _ => rfl⟩,?_⟩
  intro u v
  rw [he]
  have hp := hpr u v
  rw [Fin.sum_univ_one] at hp
  exact Nat.add_le_add_left (by omega : P 0 u v ≤ g u v) _

private theorem peel_cycle {c : V → V → ℕ} (h : IsIntFlow cap s t f n)
    (hc : DirectedCycle c) (hl : ∀ a b, c a b ≤ f a b) :
    ∃ g, IsIntFlow cap s t g n ∧ (∀ a b, f a b = c a b + g a b) ∧
      (∑ a, ∑ b, g a b) < ∑ a, ∑ b, f a b := by
  obtain ⟨x,y,A,p,hp,he⟩ := hc
  let g (a b : V) := f a b - c a b
  have heq (a b : V) : f a b = c a b + g a b := (Nat.add_sub_of_le (hl a b)).symm
  refine ⟨g,⟨fun a b => (Nat.sub_le _ _).trans (h.1 a b),?_⟩,heq,?_⟩
  · intro v
    obtain ⟨h₁,h₂⟩ := split_arc he v
    have hb := hp.balance v
    have hv := h.2 v
    simp_rw [heq, sum_add_distrib] at hv
    omega
  · have hpos : 0 < ∑ a, ∑ b, c a b := sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨x,mem_univ _,sum_pos' (fun _ _ => Nat.zero_le _) ⟨y,mem_univ _,by simp [he]⟩⟩
    simp_rw [heq, sum_add_distrib]
    omega

/-- Exact arc counts split into unit cycles and n simple paths. The combined
path flow contains no directed cycle, even across different paths. -/
theorem IsIntFlow.path_cycle_decomposition (h : IsIntFlow cap s t f n) :
    ∃ (P : Fin n → V → V → ℕ) (C : List (V → V → ℕ)),
      (∀ i, ∃ A, DirectedPath t s A (P i)) ∧ (∀ c ∈ C, DirectedCycle c) ∧
      (∀ c, DirectedCycle c → ¬ ∀ a b, c a b ≤ ∑ i, P i a b) ∧
      ∀ a b, f a b = (∑ i, P i a b) + (C.map fun c => c a b).sum := by
  generalize hm : (∑ a, ∑ b, f a b) = m
  induction m using Nat.strong_induction_on generalizing f with
  | h m ih =>
    by_cases hc : ∃ c, DirectedCycle c ∧ ∀ a b, c a b ≤ f a b
    · obtain ⟨c,hc,hl⟩ := hc
      obtain ⟨g,hg,he,hlt⟩ := peel_cycle h hc hl
      obtain ⟨P,C,hP,hC,ha,heq⟩ := ih _ (hlt.trans_eq hm) hg rfl
      refine ⟨P,c :: C,hP,?_,ha,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        exact hC d hd
      · intro a b
        simp only [List.map_cons, List.sum_cons, he, heq]
        omega
    obtain ⟨P,r,hP,hr,he⟩ := h.path_decomposition
    have hl (a b : V) : ∑ i, P i a b ≤ f a b := (Nat.le_add_right _ _).trans_eq (he a b).symm
    refine ⟨P,[],hP,by simp,fun c hd hle =>
      hc ⟨c,hd,fun a b => (hle a b).trans (hl a b)⟩,?_⟩
    intro a b
    have hz : r a b = 0 := by
      by_contra! hn
      obtain ⟨c,hd,hle⟩ := cycle_of_circulation hr a b (Nat.pos_of_ne_zero hn)
      exact hc ⟨c,hd,fun u v => (hle u v).trans ((Nat.le_add_left _ _).trans_eq (he u v).symm)⟩
    simpa only [List.map_nil, List.sum_nil, hz] using he a b

end Flow

private theorem cut_sum {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℕ) (S : Finset V) :
    cutCapacity c S = ∑ x, if x ∈ S then ∑ y, (if y ∈ S then 0 else c x y) else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl
  intro x _
  simp [compl_eq_univ_sdiff, sdiff_eq_filter, sum_filter]

section Bipartite
open Sum
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A four-layer network on a source, the two shores and a sink. -/
private def bipCap (d : A → ℕ) (c : A → B → ℕ) (b : B → ℕ) :
    (Option A ⊕ Option B) → (Option A ⊕ Option B) → ℕ
  | inl none, inl (some x) => d x
  | inl (some x), inr (some y) => c x y
  | inr (some y), inr none => b y
  | _, _ => 0

private theorem bip_cut (d : A → ℕ) (c : A → B → ℕ) (b : B → ℕ)
    (S : Finset (Option A ⊕ Option B)) (hs : inl none ∈ S) (ht : inr none ∉ S)
    (h : ∀ (X : Finset A) (W : Finset B),
      ∑ x ∈ X, d x ≤ (∑ x ∈ X, ∑ y ∈ univ \ W, c x y) + ∑ y ∈ W, b y) :
    ∑ x, d x ≤ cutCapacity (bipCap d c b) S := by
  let X := univ.filter fun x : A => inl (some x) ∈ S
  let W := univ.filter fun y : B => inr (some y) ∈ S
  have he : cutCapacity (bipCap d c b) S =
      (∑ x ∈ Xᶜ, d x) + (∑ x ∈ X, ∑ y ∈ univ \ W, c x y) + ∑ y ∈ W, b y := by
    rw [cut_sum, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
    simp [Fintype.sum_sum_type, Fintype.sum_option, hs, ht, bipCap, X, W,
      compl_eq_univ_sdiff, sdiff_eq_filter, sum_filter]
  rw [he, ← sum_add_sum_compl X d]
  have := h X W
  omega

private theorem bip_extract (d : A → ℕ) (c : A → B → ℕ) (b : B → ℕ)
    {f : (Option A ⊕ Option B) → (Option A ⊕ Option B) → ℕ} {n : ℕ}
    (hf : IsIntFlow (bipCap d c b) (inl none) (inr none) f n) (hn : ∑ x, d x ≤ n) :
    ∃ g : A → B → ℕ, (∀ x y, g x y ≤ c x y) ∧ (∀ x, ∑ y, g x y = d x) ∧
      ∀ y, ∑ x, g x y ≤ b y := by
  let g (x y : Option A ⊕ Option B) := min (f x y) (bipCap d c b x y)
  have he : g = f := funext fun x => funext fun y => min_eq_left (hf.1 x y)
  have hb : FlowBalance g (inl none) (inr none) n := he.symm ▸ hf.2
  have hc (x y) : g x y ≤ bipCap d c b x y := min_le_right _ _
  have hsrc := hb (inl none)
  simp [g, Fintype.sum_sum_type, Fintype.sum_option, bipCap] at hsrc
  have hs (x : A) : g (inl none) (inl (some x)) ≤ d x := hc _ _
  have heq : ∑ x, g (inl none) (inl (some x)) = ∑ x, d x :=
    le_antisymm (sum_le_sum fun x _ => hs x) (hn.trans_eq hsrc.symm)
  have hd := (sum_eq_sum_iff_of_le (fun x _ => hs x)).mp heq
  refine ⟨fun x y => g (inl (some x)) (inr (some y)), fun x y => hc _ _, ?_, ?_⟩
  · intro x
    refine Eq.trans ?_ (hd x (mem_univ x))
    simpa [g, Fintype.sum_sum_type, Fintype.sum_option, bipCap] using hb (inl (some x))
  · intro y
    refine le_trans ?_ (hc (inr (some y)) (inr none))
    exact le_of_eq (by
      simpa [g, Fintype.sum_sum_type, Fintype.sum_option, bipCap] using (hb (inr (some y))).symm)

/-- Exact feasibility criterion for integral shipments with prescribed row sums,
individual arc capacities and bounded column sums. -/
theorem bipartite_flow_iff (dem : A → ℕ) (cap_edge : A → B → ℕ) (cap_sink : B → ℕ) :
    (∃ g : A → B → ℕ, (∀ x y, g x y ≤ cap_edge x y) ∧
      (∀ x, ∑ y, g x y = dem x) ∧ ∀ y, ∑ x, g x y ≤ cap_sink y) ↔
    ∀ (X : Finset A) (W : Finset B), ∑ x ∈ X, dem x ≤
      (∑ x ∈ X, ∑ y ∈ univ \ W, cap_edge x y) + ∑ y ∈ W, cap_sink y := by
  constructor
  · rintro ⟨g,hg,hr,hc⟩ X W
    have he (x : A) : dem x = (∑ y ∈ univ \ W, g x y) + ∑ y ∈ W, g x y := by
      rw [sum_sdiff (subset_univ W), hr]
    simp_rw [he, sum_add_distrib]
    refine Nat.add_le_add (sum_le_sum fun x _ => sum_le_sum fun y _ => hg x y) ?_
    rw [sum_comm]
    exact sum_le_sum fun y _ => (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (hc y)
  · intro h
    obtain ⟨n,f,S,hf,hs,ht,he,_⟩ := exists_max_int_flow_eq_min_cut
      (bipCap dem cap_edge cap_sink) (inl none) (inr none) (by simp)
    exact bip_extract dem cap_edge cap_sink hf ((bip_cut _ _ _ S hs ht h).trans_eq he)

end Bipartite

section Menger
open Sum
variable {V : Type*}

/-- A simple path with endpoints on the specified shores. A trivial walk is allowed. -/
structure ShorePath (G : SimpleGraph V) (U W : Finset V) where
  start : V
  finish : V
  left : start ∈ U
  right : finish ∈ W
  walk : G.Walk start finish
  simple : walk.IsPath

/-- A separator meets every simple path, possibly at an endpoint. -/
def VertexSeparator (G : SimpleGraph V) (U W S : Finset V) : Prop :=
  ∀ p : ShorePath G U W, ∃ v ∈ S, v ∈ p.walk.support

/-- A packing of k paths with disjoint vertex supports, endpoints included. -/
def HasVertexPacking (G : SimpleGraph V) (U W : Finset V) (k : ℕ) : Prop :=
  ∃ P : Fin k → ShorePath G U W,
    Pairwise fun i j => ∀ v ∈ (P i).walk.support, v ∉ (P j).walk.support

/-- Each disjoint path uses a different vertex of any separator. -/
theorem HasVertexPacking.le_separator {G : SimpleGraph V} {U W S : Finset V} {k : ℕ}
    (h : HasVertexPacking G U W k) (hs : VertexSeparator G U W S) : k ≤ S.card := by
  obtain ⟨P,hP⟩ := h
  choose f hf hm using fun i => hs (P i)
  have hi : Function.Injective (fun i => (⟨f i, hf i⟩ : S)) := by
    intro i j he
    have he' : f i = f j := congrArg Subtype.val he
    by_contra hn
    exact hP hn _ (hm i) (he'.symm ▸ hm j)
  simpa using Fintype.card_le_of_injective _ hi

variable [Fintype V] [DecidableEq V]

/-- Entrance and exit copies of each vertex, plus two terminal nodes. -/
private abbrev SplitNode (V : Type*) := Option V ⊕ Option V

/-- Only the entrance-to-exit arcs have unit capacity. Every other allowed
arc has capacity greater than the size of the entire vertex set. -/
private def splitCap (G : SimpleGraph V) (U W : Finset V) : SplitNode V → SplitNode V → ℕ
  | inl none, inl (some x) => if x ∈ U then Fintype.card V + 1 else 0
  | inl (some x), inr (some y) => if x = y then 1 else 0
  | inr (some x), inl (some y) => if G.Adj x y then Fintype.card V + 1 else 0
  | inr (some x), inr none => if x ∈ W then Fintype.card V + 1 else 0
  | _, _ => 0

private theorem flow_propagate {s t : V} {f : V → V → ℕ} (h : FlowBalance f s t 1)
    (Q : V → Prop) (ht : Q t) (hc : ∀ x y, 0 < f x y → Q y → Q x) : Q s := by
  by_contra hs
  let S := univ.filter fun v => ¬ Q v
  have he := balance_cut h S (by simp [S, hs]) (by simp [S, ht])
  have hz : cutCapacity f S = 0 := by
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => Nat.eq_zero_of_not_pos ?_
    intro hp
    exact (mem_filter.mp hx).2 (hc x y hp (by simpa [S] using hy))
  omega

private theorem split_path (G : SimpleGraph V) (U W : Finset V)
    (p : SplitNode V → SplitNode V → ℕ)
    (hp : IsIntFlow (splitCap G U W) (inl none) (inr none) p 1) :
    ∃ P : ShorePath G U W, ∀ v ∈ P.walk.support, 0 < p (inl (some v)) (inr (some v)) := by
  let live (v : V) := 0 < p (inl (some v)) (inr (some v))
  let reach (x : V) := ∃ y ∈ W, ∃ q : G.Walk x y, ∀ v ∈ q.support, live v
  let Q : SplitNode V → Prop
    | inl none => ∃ x ∈ U, reach x
    | inl (some x) => reach x
    | inr (some x) => x ∈ W ∨ ∃ y, G.Adj x y ∧ reach y
    | inr none => True
  have hc (a b : SplitNode V) (hab : 0 < p a b) (hb : Q b) : Q a := by
    have h := lt_of_lt_of_le hab (hp.1 a b)
    have pos_if (P : Prop) [Decidable P] (n : ℕ) : 0 < (if P then n else 0) ↔ P ∧ 0 < n := by
      by_cases hP : P <;> simp [hP]
    rcases a with (_ | x) | (_ | x) <;> rcases b with (_ | y) | (_ | y) <;>
      simp [splitCap, pos_if] at h
    · exact ⟨y,h,hb⟩
    · subst y
      change reach x
      change x ∈ W ∨ ∃ z, G.Adj x z ∧ reach z at hb
      rcases hb with hx | ⟨z,hxz,w,hw,q,hq⟩
      · exact ⟨x,hx,.nil,by simpa [live] using hab⟩
      refine ⟨w,hw,.cons hxz q,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hab
      exact hq _ hv
    · exact Or.inr ⟨y,h,hb⟩
    · exact Or.inl h
  have h := flow_propagate hp.2 Q trivial hc
  change ∃ x ∈ U, reach x at h
  obtain ⟨x,hx,y,hy,q,hq⟩ := h
  exact ⟨⟨x,y,hx,hy,q.toPath.val,q.toPath.property⟩,
    fun v hv => hq v (q.support_toPath_subset_support hv)⟩

private theorem split_packing (G : SimpleGraph V) (U W : Finset V)
    {f : SplitNode V → SplitNode V → ℕ} {n : ℕ}
    (hf : IsIntFlow (splitCap G U W) (inl none) (inr none) f n) :
    HasVertexPacking G U W n := by
  obtain ⟨P,r,hP,_,he⟩ := hf.path_decomposition
  have hb (x y) : ∑ i, P i x y ≤ splitCap G U W x y := by
    have hc := hf.1 x y
    rw [he] at hc
    omega
  have hp (i : Fin n) : IsIntFlow (splitCap G U W) (inl none) (inr none) (P i) 1 :=
    ⟨fun x y => (single_le_sum (f := fun j => P j x y) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans (hb x y), (hP i).choose_spec.balance⟩
  choose paths hm using fun i => split_path G U W (P i) (hp i)
  refine ⟨paths, ?_⟩
  intro i j hij v hi hj
  have hc := hb (inl (some v)) (inr (some v))
  have hpair := (sum_le_sum_of_subset (subset_univ ({i,j} : Finset (Fin n)))).trans hc
  rw [sum_pair hij, splitCap, if_pos rfl] at hpair
  have ha := hm i v hi
  have hd := hm j v hj
  omega

private theorem split_separator (G : SimpleGraph V) (U W : Finset V)
    (S : Finset (SplitNode V)) (hs : inl none ∈ S) (ht : inr none ∉ S)
    (hc : cutCapacity (splitCap G U W) S ≤ Fintype.card V) :
    ∃ T : Finset V, VertexSeparator G U W T ∧ T.card ≤ cutCapacity (splitCap G U W) S := by
  let T := univ.filter fun x : V => inl (some x) ∈ S ∧ inr (some x) ∉ S
  have large (a b : SplitNode V) (ha : a ∈ S)
      (he : splitCap G U W a b = Fintype.card V + 1) : b ∈ S := by
    by_contra hb
    have h₁ := single_le_sum (f := splitCap G U W a) (fun _ _ => Nat.zero_le _)
      (mem_compl.mpr hb)
    have h₂ := single_le_sum (f := fun v => ∑ y ∈ Sᶜ, splitCap G U W v y)
      (fun _ _ => Nat.zero_le _) ha
    exact Nat.not_succ_le_self _ (he.symm.le.trans (h₁.trans (h₂.trans hc)))
  have through (x : V) (hx : inl (some x) ∈ S) (hn : x ∉ T) : inr (some x) ∈ S :=
    by_contra fun h => hn (mem_filter.mpr ⟨mem_univ _,hx,h⟩)
  refine ⟨T,?_,?_⟩
  · have follow {x y : V} (p : G.Walk x y) (hx : inl (some x) ∈ S)
        (hn : ∀ z ∈ p.support, z ∉ T) : inr (some y) ∈ S := by
      induction p with
      | nil => exact through _ hx (hn _ (by simp))
      | @cons x z y h p ih =>
        have hz := through x hx (hn _ (by simp))
        exact ih (large _ _ hz (by simp [splitCap, h]))
          (fun v hv => hn v (by simp [hv]))
    intro p
    by_contra! hn
    have ha : inl (some p.start) ∈ S := large _ _ hs (by simp [splitCap,p.left])
    have hb := follow p.walk ha (fun z hz hm => hn z hm hz)
    exact ht (large _ _ hb (by simp [splitCap,p.right]))
  · let l : V → SplitNode V := fun v => inl (some v)
    let C (a : SplitNode V) := ∑ b ∈ Sᶜ, splitCap G U W a b
    have hl : Function.Injective l := by intro x y hxy; simpa [l] using hxy
    have hsub : T.image l ⊆ S := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hv).2.1
    calc
      T.card = ∑ _v ∈ T, 1 := by simp
      _ ≤ ∑ v ∈ T, C (l v) := by
        apply sum_le_sum
        intro v hv
        have hm : inr (some v) ∈ Sᶜ := mem_compl.mpr (mem_filter.mp hv).2.2
        have he := single_le_sum (f := splitCap G U W (l v)) (fun _ _ => Nat.zero_le _) hm
        rw [show splitCap G U W (l v) (inr (some v)) = 1 by simp [l, splitCap]] at he
        exact he
      _ = ∑ a ∈ T.image l, C a := (sum_image hl.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset hsub

omit [DecidableEq V] in
/-- Vertex Menger, with a common attained extremum for the packing and separator problems. -/
theorem vertex_menger (G : SimpleGraph V) (U W : Finset V) :
    ∃ n : ℕ, IsGreatest {k | HasVertexPacking G U W k} n ∧
      IsLeast {k | ∃ S : Finset V, VertexSeparator G U W S ∧ S.card = k} n := by
  obtain ⟨n,f,S,hf,hs,ht,he,_⟩ := exists_max_int_flow_eq_min_cut
    (splitCap G U W) (inl none) (inr none) (by simp)
  have hp := split_packing G U W hf
  have hall : VertexSeparator G U W univ :=
    fun p => ⟨p.start,mem_univ _,p.walk.start_mem_support⟩
  have hb := hp.le_separator hall
  rw [card_univ] at hb
  obtain ⟨T,hT,hc⟩ := split_separator G U W S hs ht (he.le.trans hb)
  have heq := le_antisymm (hc.trans he.le) (hp.le_separator hT)
  refine ⟨n,⟨hp,fun _ h => (HasVertexPacking.le_separator h hT).trans_eq heq⟩,
    ⟨⟨T,hT,heq⟩,?_⟩⟩
  rintro _ ⟨R,hR,rfl⟩
  exact hp.le_separator hR

end Menger

end
end PolylogToughness
