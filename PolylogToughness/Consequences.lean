module

public import PolylogToughness.MainTheorem
public import PolylogToughness.OrdinaryLinkage
public import PolylogToughness.BinarySpan

@[expose] public section

namespace PolylogToughness
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {n m k : ℕ} {τ p : ℝ}

/-! ## Deletion resilience -/

theorem theorem_1_2_deletion_resilience (G : SimpleGraph V) (_hn : 3 ≤ Fintype.card V)
    {b : ℕ} (hb : 3 ≤ Fintype.card V - b)
    (ht : IsTough G ((b : ℝ) / 2 + (Tparam (Fintype.card V - b) : ℝ) / 2 ^ 40))
    (X : Finset V) (hx : X.card = b) : IsHamiltonConnected (deleteVerts G X) := by
  subst b
  have he := Fintype.card_subtype_compl (fun x => x ∈ X)
  rw [Fintype.card_coe] at he
  apply theorem_1_1 _ (he.symm ▸ hb)
  rw [he]
  have h := ht.of_deleteVerts X (by rw [add_sub_cancel_left]; positivity)
  rwa [add_sub_cancel_left] at h

theorem theorem_1_2_deletion_resilience_le (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    {b : ℕ} (hb : 3 ≤ Fintype.card V - b)
    (ht : IsTough G ((b : ℝ) / 2 + (Tparam (Fintype.card V) : ℝ) / 2 ^ 40))
    (X : Finset V) (hx : X.card ≤ b) : IsHamiltonConnected (deleteVerts G X) := by
  apply theorem_1_2_deletion_resilience G hn (b := X.card) (by omega) _ X rfl
  exact ht.mono (add_le_add (by gcongr)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Tparam_mono (Nat.sub_le _ _))) (by positivity)))

/-! ## Sampling disjoint sets -/

section ProductLaw
variable {Ω Z I : Type*} [Fintype Ω] [Fintype Z] [Fintype I] [DecidableEq I]
private theorem probSplit (μ : FinDist Ω) (E : Ω → Prop) (f : Ω → Z) :
    μ.prob E = ∑ y, μ.prob fun w => E w ∧ f w = y := by
  unfold FinDist.prob
  rw [sum_comm (s := (univ : Finset Z))]
  apply sum_congr rfl
  intro w _
  by_cases h : E w <;> simp [h]

private theorem probLaw (μ : FinDist Ω) (ν : FinDist Z) (f : Ω → Z)
    (h : ∀ y, μ.prob (fun x => f x = y) = ν.w y) (E : Z → Prop) :
    μ.prob (fun x => E (f x)) = ν.prob E := by
  rw [probSplit μ _ f]
  unfold FinDist.prob
  apply sum_congr rfl
  intro y _
  by_cases hy : E y
  · rw [if_pos hy,← h]
    unfold FinDist.prob
    apply sum_congr rfl
    intro x _
    by_cases he : f x = y <;> simp [he,hy]
  · rw [if_neg hy]
    apply sum_eq_zero
    intro x _
    by_cases he : f x = y <;> simp [he,hy]

private theorem probAll (μ : I → FinDist Ω) (E : I → Ω → Prop) :
    (FinDist.pi μ).prob (fun w => ∀ i, E i (w i)) = ∏ i, (μ i).prob (E i) := by
  unfold FinDist.prob
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  rw [prod_ite_zero]
  simp [FinDist.pi]

private theorem iidLaw (μ : FinDist Ω) (ν : FinDist Z) (f : Ω → Z)
    (h : ∀ y, μ.prob (fun x => f x = y) = ν.w y) (E : (I → Z) → Prop) :
    (FinDist.pi (fun _ : I => μ)).prob (fun x => E (fun i => f (x i))) =
      (FinDist.pi (fun _ : I => ν)).prob E := by
  refine probLaw _ _ (fun (x : I → Ω) i => f (x i)) ?_ E
  intro y
  simp_rw [funext_iff]
  rw [probAll (fun _ => μ) (fun i x => f x = y i)]
  simp_rw [h]
  rfl
end ProductLaw

private def Sample (G : SimpleGraph V) (τ p : ℝ) (A : Finset V) : Prop :=
  IsTough (induceFinset G A) (p^2 * τ / 1024) ∧
    ∀ I, IsIndepSet G I → p * τ / 2 * I.card ≤ ((Gamma G I ∩ A).card : ℝ)

private theorem sample_error {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f : Ω → Bool)
    (hn : 3 ≤ Fintype.card V) (hc : ¬ IsCompleteGraph G) (hg : IsTough G τ)
    (ht : (Tparam (Fintype.card V) : ℝ) ≤ τ)
    (hp : 1/12 ≤ p) (hp' : p ≤ 1) (hf : μ.prob (fun x => f x = true) = p) :
    (FinDist.pi fun _ : V => μ).prob (fun a =>
      ¬ Sample G τ p (subsetOfBool fun i => f (a i))) ≤
    (Fintype.card V : ℝ)^(-12 : ℤ) + (Fintype.card V : ℝ)^(-20 : ℤ) := by
  obtain ⟨hz,hd,_⟩ := theorem_1_2_thresholds hn ht le_rfl
  have hl : (4 : ℝ) ≤ Lparam (Fintype.card V) := by exact_mod_cast Lparam_ge_four hn
  have hτ : 0 < τ := by linarith
  have h0 : 0 < p := by linarith
  have law (b : Bool) : μ.prob (fun x => f x = b) = (FinDist.bernoulli p h0.le hp').w b := by
    cases b
    · rw [show (fun x => f x = false) = fun x => ¬ f x = true by ext; simp,
        μ.prob_compl,hf]
      rfl
    exact hf
  rw [iidLaw μ _ f law (fun a : V → Bool => ¬ Sample G τ p (subsetOfBool a))]
  have h₁ := lemma_4_1_thinning hn le_rfl hτ hg h0 hp'
    (hz.trans (by
      rw [show τ / 144 = (1/12 : ℝ)^2 * τ by ring]
      gcongr))
  have h₂ := lemma_4_2_seed_dom_real le_rfl hτ (hg.gamma_indep_ge hτ.le hc) h0 hp'
    (hd.trans (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (by simpa using hp) hτ.le))
  refine le_trans (FinDist.prob_mono _ ?_) ((FinDist.prob_union_le _ _ _).trans
    (add_le_add h₁ h₂))
  exact fun _ h => not_and_or.mp h

private theorem sample_size {A : Finset V} (h : Sample G τ p A) (x : V) :
    p * τ / 2 ≤ ((Gamma G {x} ∩ A).card : ℝ) := by
  simpa using h.2 {x} (by
    intro a ha b hb hn
    exact (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim)

private theorem force_core {A : Finset V} (hn : 3 ≤ Fintype.card V)
    (ht : (Tparam (Fintype.card V) : ℝ) ≤ τ) (ha : A.Nonempty)
    (hc : IsTough (induceFinset G A) (2 * (τ / (288 * 1024))))
    (hd : ∀ I, IsIndepSet G I → 2 * (τ / (288 * 1024)) * I.card ≤
      ((Gamma G I ∩ A).card : ℝ)) : IsCore G A := by
  have h0 := (Nat.cast_nonneg _).trans ht
  refine ⟨ha,fun U hU hu => theorem_1_1 _ (by rwa [Fintype.card_coe]) ?_⟩
  apply (lemma_4_1_stability (by positivity) hc hd hU).mono
  rw [Fintype.card_coe]
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Tparam_mono
    (card_le_univ U))) (by positivity)) (theorem_1_2_thresholds hn ht le_rfl).2.2.2.2

private theorem twelve (hn : 3 ≤ Fintype.card V) (hc : ¬ IsCompleteGraph G)
    (hg : IsTough G (Tparam (Fintype.card V) : ℝ)) :
    ∃ C : Fin 12 → Finset V, (∀ i, IsCore G (C i)) ∧
      Pairwise fun i j => Disjoint (C i) (C j) := by
  let μ := FinDist.uniform (Fin 12)
  let ν := FinDist.pi fun _ : V => μ
  let C := fun (a : V → Fin 12) (i : Fin 12) => subsetOfBool fun v => decide (a v = i)
  let t := (Tparam (Fintype.card V) : ℝ)
  let E := fun i a => ¬ Sample G t (1/12) (C a i)
  have h := ν.prob_biUnion_le univ E
  have herr : ν.prob (fun a => ∃ i ∈ univ, E i a) < 1 := by
    refine h.trans_lt ((sum_le_card_nsmul _ _ _ (fun i _ =>
      sample_error μ (fun x => decide (x = i)) hn hc hg le_rfl le_rfl
        (by norm_num : (1:ℝ)/12 ≤ 1) (by simp [μ,FinDist.uniform,FinDist.prob]))).trans_lt ?_)
    simpa [nsmul_eq_mul,mul_add] using theorem_1_2_core_error hn
  obtain ⟨a,_,ha⟩ := ν.exists_of_prob_lt_one herr
  refine ⟨C a,?_,?_⟩
  · intro i
    have hi : Sample G t (1/12) (C a i) := not_not.mp fun he => ha ⟨i,mem_univ _,he⟩
    have hz := (theorem_1_2_thresholds hn (le_refl t) le_rfl).2.1
    have hl : (4 : ℝ) ≤ Lparam (Fintype.card V) := by exact_mod_cast Lparam_ge_four hn
    have ht : 0 < t := by linarith
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    refine force_core hn (le_refl t) ?_ (hi.1.mono (by linarith)) ?_
    · have hsize := sample_size hi x
      exact (card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) <
        (Gamma G {x} ∩ C a i).card by linarith))).mono inter_subset_right
    · intro I hI
      exact (mul_le_mul_of_nonneg_right (by linarith : 2 * (t / (288*1024)) ≤
        1/12*t/2) (Nat.cast_nonneg _)).trans (hi.2 I hI)
  · intro i j hij
    simp only [Finset.disjoint_left,C,subsetOfBool,mem_filter,mem_univ,true_and,decide_eq_true_eq]
    exact fun _ h₁ h₂ => hij (h₁.symm.trans h₂)


private theorem span_cases (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (Tparam (Fintype.card V) : ℝ)) :
    (Odd (Fintype.card V) → WSpace G = ZSpace G) ∧
    (Even (Fintype.card V) → WSpace G = Z0Space G) := by
  by_cases hc : IsCompleteGraph G
  · exact ⟨complete_WSpace_odd hc hn, complete_WSpace_even hc hn⟩
  obtain ⟨C,hC,hd⟩ := twelve hn hc hg
  have h : G.Connected := by
    let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    constructor
    intro u v
    by_cases he : u = v
    · subst v; exact Reachable.rfl
    obtain ⟨q,_⟩ := (theorem_1_1_at_T G hn hg).2 u v he
    exact ⟨q⟩
  exact (lemma_6_2_binary_span h hn hC hd).2

theorem theorem_1_2_binary_span_odd (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (Tparam (Fintype.card V) : ℝ)) (ho : Odd (Fintype.card V)) :
    WSpace G = ZSpace G := (span_cases hn hg).1 ho

theorem theorem_1_2_binary_span_even (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (Tparam (Fintype.card V) : ℝ)) (he : Even (Fintype.card V)) :
    WSpace G = Z0Space G := (span_cases hn hg).2 he

theorem theorem_1_2_even_cycle_diff (G : SimpleGraph V)
    (hk : ∀ j, 1 ≤ j → j ≤ k → HasSpanningKLinkages G j)
    {j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) {x : V}
    (c : G.Walk x x) (hc : c.IsCycle) (hl : c.length = 2 * j) :
    ∃ (u v : V) (h₁ : G.Walk u u) (h₂ : G.Walk v v),
      h₁.IsCycle ∧ (∀ t, t ∈ h₁.support) ∧ h₂.IsCycle ∧ (∀ t, t ∈ h₂.support) ∧
      walkEdgeVec c = walkEdgeVec h₁ + walkEdgeVec h₂ :=
  even_cycle_eq_symm_diff_of_spanning_linkage (hk j (by omega) hjk) hj c hc hl

/-! ## The binomial mode and prescribed orders -/

private def mass (n : ℕ) (p : ℝ) (i : ℕ) :=
  p^i * (1-p)^(n-i) * n.choose i

private theorem mass_step {i : ℕ} (hi : i < n) (p : ℝ) :
    mass n p (i+1) * ((i:ℝ)+1) * (1-p) = mass n p i * ((n:ℝ)-i) * p := by
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq n i)
  push_cast [Nat.cast_sub hi.le] at he
  unfold mass
  rw [pow_succ,show n-i = n-(i+1)+1 by omega,pow_succ]
  linear_combination p ^ i * p * (1 - p) ^ (n - (i + 1)) * (1 - p) * he

private theorem mode_bound (hm : 3 ≤ m) (hmn : m ≤ n)
    (hp : p = (m:ℝ)/n) :
    1 ≤ ((n:ℝ)+1) * mass n p m := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₀ : 0 < p := by rw [hp]; positivity
  have h₁ : p ≤ 1 := by rw [hp]; exact div_le_one_of_le₀ (by exact_mod_cast hmn) hn.le
  have he : (n:ℝ)*p = m := by rw [hp,mul_div_cancel₀ _ hn.ne']
  have pos (i) : 0 ≤ mass n p i := by unfold mass; have := sub_nonneg.mpr h₁; positivity
  have up (i : ℕ) (hi : i < m) : mass n p i ≤ mass n p (i+1) := by
    have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    have hle : ((i:ℝ)+1)*(1-p) ≤ ((n:ℝ)-i)*p := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)-i)*p by
      have : (i:ℝ) < n := by exact_mod_cast hi.trans_le hmn
      exact mul_pos (by linarith) h₀)
    rw [← mul_assoc,← mass_step (hi.trans_le hmn),mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (pos _)
  have down (i : ℕ) (hi : m ≤ i) (hi' : i < n) : mass n p (i+1) ≤ mass n p i := by
    have hi'' : (m:ℝ) ≤ i := by exact_mod_cast hi
    have hle : ((n:ℝ)-i)*p ≤ ((i:ℝ)+1)*(1-p) := by linarith
    apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1)*(1-p) by
      have : (i:ℝ) < n := by exact_mod_cast hi'
      have : p < 1 := (hp.trans_lt ((div_lt_one hn).mpr (hi''.trans_lt this)))
      exact mul_pos (by positivity) (by linarith))
    rw [← mul_assoc,mass_step hi',mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (pos _)
  have peak (i : ℕ) (hi : i ≤ n) : mass n p i ≤ mass n p m := by
    rcases le_total i m with him | him
    · clear hi
      exact Nat.decreasingInduction (motive := fun j _ => mass n p j ≤ mass n p m)
        (fun j h ih => (up j h).trans ih) le_rfl him
    · induction i, him using Nat.le_induction with
      | base => exact le_rfl
      | succ i h ih => exact (down i h hi).trans (ih (by omega))
  have h := sum_le_card_nsmul (range (n+1)) (mass n p) (mass n p m)
    (fun i hi => peak i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  unfold mass at h
  rw [← add_pow,add_sub_cancel,one_pow] at h
  exact h


private theorem endpoint_count {u v : V} (hne : u ≠ v) (hm : 3 ≤ m) :
    (Fintype.card V - 2).choose (m-2) ≤
      (univ.filter fun a : V → Bool => (subsetOfBool a).card = m ∧
        u ∈ subsetOfBool a ∧ v ∈ subsetOfBool a).card := by
  let D : Finset V := {u,v}
  have hd : D.card = 2 := card_pair hne
  let B := (univ \ D).powersetCard (m-2)
  let f := fun (S : Finset V) (x : V) => decide (x ∈ D ∪ S)
  have he (S) : subsetOfBool (f S) = D ∪ S := by ext; simp [subsetOfBool,f]
  have dis (S) (hS : S ∈ B) : Disjoint D S :=
    Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp ((mem_powersetCard.mp hS).1 hy)).2 hx
  have hB : B.card = (Fintype.card V - 2).choose (m-2) := by
    rw [show B = _ from rfl,card_powersetCard,card_sdiff_of_subset (subset_univ _),hd,card_univ]
  rw [← hB]
  apply card_le_card_of_injOn f
  · intro S hS
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [he,card_union_of_disjoint (dis S hS),hd,(mem_powersetCard.mp hS).2]
    exact ⟨by omega, by simp [D], by simp [D]⟩
  · intro S hS T hT e
    have eq := congrArg subsetOfBool e
    rw [he,he] at eq
    exact (union_sdiff_cancel_left (dis S hS)).symm.trans
      ((congrArg (· \ D) eq).trans (union_sdiff_cancel_left (dis T hT)))

private theorem endpoint_arith (hm : 3 ≤ m) (hmn : m ≤ n) (hp : p = (m:ℝ)/n) :
    (m:ℝ)*(m-1) / (((n:ℝ)+1)*n*(n-1)) ≤
      p^m * (1-p)^(n-m) * (n-2).choose (m-2) := by
  have hn : (3:ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hc2 (k : ℕ) (hk : 1 ≤ k) : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hmul : 2 * k.choose 2 = k * (k - 1) := by
      have := Nat.descFactorial_eq_factorial_mul_choose k 2
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      linarith
    have hcast : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have := congrArg (Nat.cast : ℕ → ℝ) hmul
      push_cast [Nat.cast_sub hk] at this
      exact this
    linarith
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul (n := n) (k := m) (s := 2) (by omega))
  rw [Nat.cast_mul,Nat.cast_mul,hc2 m (by omega),hc2 n (by omega)] at h
  have h' := mode_bound hm hmn hp
  unfold mass at h'
  rw [div_le_iff₀ (mul_pos (by positivity) (by linarith : (0:ℝ) < n-1))]
  calc
    _ ≤ ((n:ℝ)+1) * (p^m * (1-p)^(n-m) * n.choose m) * ((m:ℝ)*(m-1)) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith)) h'
    _ = _ := by linear_combination 2 * (n+1:ℝ) * p^m * (1-p)^(n-m) * h

private theorem endpoint_prob {u v : V} (hne : u ≠ v)
    (hm : 3 ≤ m) (hmn : m ≤ Fintype.card V)
    (hp : p = (m:ℝ)/Fintype.card V) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (m:ℝ)*(m-1) / (((Fintype.card V:ℝ)+1)*Fintype.card V*(Fintype.card V-1)) ≤
      (bernoulliSubsetDist V p h₀ h₁).prob (fun a => (subsetOfBool a).card = m ∧
        u ∈ subsetOfBool a ∧ v ∈ subsetOfBool a) := by
  let μ := bernoulliSubsetDist V p h₀ h₁
  have hw (a : V → Bool) (ha : (subsetOfBool a).card = m) :
      μ.w a = p^m * (1-p)^(Fintype.card V-m) := by
    change (∏ x, if a x = true then p else 1-p) = _
    rw [prod_ite,prod_const,prod_const]
    have he := card_filter_add_card_filter_not (s := univ) (fun x => a x = true)
    rw [card_univ] at he
    unfold subsetOfBool at ha
    rw [ha,show (univ.filter fun x => ¬ a x = true).card = Fintype.card V-m by omega]
  refine (endpoint_arith hm hmn hp).trans ?_
  have := sub_nonneg.mpr h₁
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (endpoint_count hne hm))
    (by positivity)).trans ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  unfold FinDist.prob
  apply sum_le_sum
  intro a _
  split_ifs with h
  · exact (hw a h.1).symm.le
  · exact le_rfl


theorem theorem_1_2_prescribed_path (G : SimpleGraph V) (hm : 3 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hz : 2^32 * (Lparam (Fintype.card V) : ℝ) + (Tparam m : ℝ) / 2^30 ≤
      ((m:ℝ) / Fintype.card V)^2 * τ)
    (hg : IsTough G τ) (u v : V) (hne : u ≠ v) : HasPathOfOrder G u v m := by
  have hn := hm.trans hmn
  let r := (m:ℝ) / Fintype.card V
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hmn) (by positivity)
  have hl : (4 : ℝ) ≤ Lparam (Fintype.card V) := by exact_mod_cast Lparam_ge_four hn
  have hz' : 2^32 * (Lparam (Fintype.card V) : ℝ) ≤ r^2 * τ :=
    le_trans (le_add_of_nonneg_right (by positivity)) hz
  have ht : 0 < τ := pos_of_mul_pos_right (by linarith : 0 < r^2 * τ) (by positivity)
  have hf := lemma_4_1_thinning hn le_rfl ht hg hr hr' hz'
  have he := (theorem_1_2_length_error hn).trans_le
    ((theorem_1_2_mode hm hmn).trans (endpoint_prob hne hm hmn rfl hr.le hr'))
  obtain ⟨A,hA,hu,hv,hg'⟩ : ∃ A : Finset V, A.card = m ∧ u ∈ A ∧ v ∈ A ∧
      IsTough (induceFinset G A) (r^2*τ/1024) := by
    by_contra h
    exact he.not_ge ((FinDist.prob_mono _ (fun a ha ht' =>
      h ⟨subsetOfBool a,ha.1,ha.2.1,ha.2.2,ht'⟩)).trans hf)
  have hc : IsHamiltonConnected (induceFinset G A) := by
    apply theorem_1_1 _ (by rwa [Fintype.card_coe,hA])
    apply hg'.mono
    rw [Fintype.card_coe,hA]
    unfold r
    linarith
  obtain ⟨q,hq,hall⟩ := hc.2 ⟨u,hu⟩ ⟨v,hv⟩ (mt (congrArg Subtype.val) hne)
  let g : induceFinset G A →g G := ⟨Subtype.val,fun h => h⟩
  refine ⟨q.map g,hq.map Subtype.val_injective,?_⟩
  rw [Walk.support_map,List.length_map,Walk.length_support,
    (hq.isHamiltonian_of_mem hall).length_eq,Fintype.card_coe,hA]
  omega

theorem theorem_1_2_prescribed_cycle (G : SimpleGraph V) (hm : 3 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hz : 2^32 * (Lparam (Fintype.card V) : ℝ) + (Tparam m : ℝ) / 2^30 ≤
      ((m:ℝ) / Fintype.card V)^2 * τ)
    (hg : IsTough G τ) {u v : V} (e : G.Adj u v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = m ∧ s(u,v) ∈ c.edges := by
  obtain ⟨q,hq,hl⟩ := theorem_1_2_prescribed_path G hm hmn hz hg v u e.ne.symm
  rw [Walk.length_support] at hl
  refine ⟨.cons e q,(q.cons_isCycle_iff e).mpr ⟨hq,?_⟩,by simpa using hl,by simp⟩
  intro he
  have := hq.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
  omega


/-! ## Spanning linkages

We sample on the full vertex type so both neighborhood estimates include all
terminals. Removing the terminals afterwards costs at most τ / 65536 in
each induced graph. The routing estimate retains the needed factor 32.
-/

omit [Fintype V] in
private theorem trim_tough {A D : Finset V} {z : ℝ}
    (hg : IsTough (induceFinset G A) τ) (hz : z + D.card / 2 ≤ τ) :
    IsTough (induceFinset G (A \ D)) z := by
  intro S hc
  let X := D ∪ S.image Subtype.val
  let T := univ.filter (fun x : A => x.val ∈ X)
  have hm (x : ↥(A \ D)) : x.val ∉ X ↔ x ∉ S := by
    simp [X,(mem_sdiff.mp x.property).2]
  let e : deleteVerts (induceFinset G (A \ D)) S ≃g deleteVerts (induceFinset G A) T :=
    { toFun := fun x => ⟨⟨x.val.val,(mem_sdiff.mp x.val.property).1⟩,
        fun h => (hm x.val).mpr x.property (mem_filter.mp h).2⟩
      invFun := fun y =>
        have h : y.val.val ∉ X := fun he => y.property (mem_filter.mpr ⟨mem_univ _,he⟩)
        ⟨⟨y.val.val,mem_sdiff.mpr ⟨y.val.property,fun hd => h (mem_union_left _ hd)⟩⟩,
          (hm _).mp h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have he : numComponents (deleteVerts (induceFinset G (A \ D)) S) =
      numComponents (deleteVerts (induceFinset G A) T) := Nat.card_congr e.connectedComponentEquiv
  rw [he] at hc ⊢
  have hb : T.card ≤ D.card + S.card :=
    (card_le_card_of_injOn Subtype.val (fun _ hx => (mem_filter.mp hx).2)
      Subtype.val_injective.injOn : T.card ≤ X.card).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hn : (2:ℝ) ≤ numComponents (deleteVerts (induceFinset G A) T) := by exact_mod_cast hc
  nlinarith [hg T hc,show (T.card : ℝ) ≤ D.card + (S.card:ℝ) by exact_mod_cast hb,
    mul_le_mul_of_nonneg_right hz (by positivity :
      (0:ℝ) ≤ numComponents (deleteVerts (induceFinset G A) T))]

private theorem trim_dom {A D : Finset V} (h : Sample G τ p A)
    {z : ℝ} (hz : z + D.card ≤ p * τ / 2) (I : Finset V) (hi : IsIndepSet G I) :
    z * I.card ≤ ((Gamma G I ∩ (A \ D)).card : ℝ) := by
  rcases I.eq_empty_or_nonempty with rfl | hn
  · simp
  have h₁ : (1:ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr hn
  have h₂ : (Gamma G I ∩ A).card ≤ (Gamma G I ∩ (A \ D)).card + D.card := by
    have hs : Gamma G I ∩ A ⊆ (Gamma G I ∩ (A \ D)) ∪ D := by
      intro x hx
      by_cases hd : x ∈ D
      · exact mem_union_right _ hd
      exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,
        mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hd⟩⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  have h₃ : ((Gamma G I ∩ A).card : ℝ) ≤ (Gamma G I ∩ (A \ D)).card + (D.card:ℝ) :=
    by exact_mod_cast h₂
  nlinarith [h.2 I hi,mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg I.card)]

private theorem split_samples (hn : 3 ≤ Fintype.card V) (hc : ¬ IsCompleteGraph G)
    (hg : IsTough G τ) (ht : (Tparam (Fintype.card V) : ℝ) ≤ τ) :
    ∃ A B, Sample G τ (3/4) A ∧ Sample G τ (1/4) B ∧ Disjoint A B := by
  let μ := FinDist.bernoulli (1/4) (by norm_num) (by norm_num)
  let ν := FinDist.pi fun _ : V => μ
  have ha := sample_error μ (fun b => !b) hn hc hg ht (p := 3/4) (by norm_num)
    (by norm_num) (by norm_num [μ,FinDist.prob,FinDist.bernoulli])
  have hb := sample_error μ id hn hc hg ht (p := 1/4) (by norm_num)
    (by norm_num) (by norm_num [μ,FinDist.prob,FinDist.bernoulli])
  have h := (ν.prob_union_le _ _).trans (add_le_add ha hb)
  obtain ⟨a,_,h'⟩ := ν.exists_of_prob_lt_one (h.trans_lt (by
    linarith only [theorem_1_2_core_error hn]))
  obtain ⟨h₁,h₂⟩ := not_or.mp h'
  refine ⟨_,_,not_not.mp h₁,not_not.mp h₂,?_⟩
  simp [Finset.disjoint_left,subsetOfBool]

private theorem reserve {D B : Finset V} (hn : 3 ≤ Fintype.card V)
    (ht : (Tparam (Fintype.card V) : ℝ) ≤ τ) (hd : (D.card : ℝ) ≤ τ / 32768)
    (hb : Sample G τ (1/4) B) : IsCore G (B \ D) := by
  have hz := (theorem_1_2_thresholds hn ht le_rfl).2.1
  have hl : (4:ℝ) ≤ Lparam (Fintype.card V) := by exact_mod_cast Lparam_ge_four hn
  have ht' : 0 < τ := by linarith
  refine force_core hn ht ?_ (trim_tough hb.1 (by linarith)) (trim_dom hb (by linarith))
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hx := sample_size hb x
  have hs : D.card < (Gamma G {x} ∩ B).card := by exact_mod_cast
    (show (D.card:ℝ) < (Gamma G {x} ∩ B).card by linarith)
  exact sdiff_nonempty.mpr (fun h => hs.not_ge (card_le_card (inter_subset_right.trans h)))


omit [Fintype V] in
private theorem attach_all {A D : Finset V}
    (hsize : ∀ x, D.card ≤ (A.filter fun y => G.Adj x y).card) :
    ∃ f : D → A, Function.Injective f ∧ ∀ x, G.Adj x.val (f x).val := by
  let N (x : D) := univ.filter fun y : A => G.Adj x.val y.val
  have h (I : Finset D) : I.card ≤ (I.biUnion N).card := by
    rcases I.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have h' : (A.filter fun y => G.Adj x.val y).card ≤ (N x).card := by
      apply card_le_card_of_surjOn Subtype.val
      intro y hy
      obtain ⟨ha,he⟩ := mem_filter.mp hy
      exact ⟨⟨y,ha⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
    have hi := card_le_univ I
    rw [Fintype.card_coe] at hi
    exact hi.trans ((hsize _).trans (h'.trans (card_le_card (subset_biUnion_of_mem N hx))))
  obtain ⟨f,hf,hn⟩ := (hall_injection_of_nbr_card N).mpr h
  exact ⟨f,hf,fun x => (mem_filter.mp (hn x)).2⟩

omit [Fintype V] in
private theorem route {A D : Finset V} (hdis : Disjoint A D)
    (hsize : ∀ x, D.card ≤ (A.filter fun y => G.Adj x y).card)
    (hg : IsTough (induceFinset G A) (32 * (k : ℝ)))
    (s t : Fin k → V) (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : ∀ i j, s i ≠ t j) (hs' : ∀ i, s i ∈ D) (ht' : ∀ i, t i ∈ D) :
    ∃ P : ∀ i, G.Walk (s i) (t i), (∀ i, (P i).IsPath) ∧
      (Pairwise fun i j => ∀ x ∈ (P i).support, x ∉ (P j).support) ∧
      ∀ i, ∀ x ∈ (P i).support, x = s i ∨ x = t i ∨ x ∈ A := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  obtain ⟨f,hf,hf'⟩ := attach_all hsize
  let a := fun i => f ⟨s i,hs' i⟩
  let b := fun i => f ⟨t i,ht' i⟩
  have ha : Function.Injective a := fun _ _ e => hs (congrArg Subtype.val (hf e))
  have hb : Function.Injective b := fun _ _ e => ht (congrArg Subtype.val (hf e))
  have hab (i j) : a i ≠ b j := fun e => hd i j (congrArg Subtype.val (hf e))
  have hL : IsKLinked (induceFinset G A) k := by
    by_cases hc : IsCompleteGraph (induceFinset G A)
    · apply isKLinked_of_complete hc
      have h : Disjoint (univ.image a) (univ.image b) := by
        apply Finset.disjoint_left.mpr
        intro y hy hy'
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        obtain ⟨j,_,he⟩ := mem_image.mp hy'
        exact hab _ _ he.symm
      have h' := card_le_univ (univ.image a ∪ univ.image b)
      rw [card_union_of_disjoint h,card_image_of_injective _ ha,card_image_of_injective _ hb,
        card_univ,Fintype.card_fin] at h'
      omega
    exact ordinary_linkage_of_tough (by omega) hc hg
  obtain ⟨Q,hq,hpair⟩ := hL.2 a b ha hb hab
  let g : induceFinset G A →g G := ⟨Subtype.val,fun h => h⟩
  let q := fun i => (Q i).map g
  have inside (i) (x) (hx : x ∈ (q i).support) : x ∈ A := by
    unfold q at hx
    rw [Walk.support_map] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.property
  have away (i) (x) (hx : x ∈ D) : x ∉ (q i).support := fun h =>
    Finset.disjoint_left.mp hdis (inside i x h) hx
  have e (i) : G.Adj (s i) (g (a i)) := hf' ⟨s i,hs' i⟩
  have e' (i) : G.Adj (t i) (g (b i)) := hf' ⟨t i,ht' i⟩
  let P (i) := Walk.cons (e i) ((q i).concat (e' i).symm)
  have mem (i x) : x ∈ (P i).support ↔ x = s i ∨ x = t i ∨ x ∈ (q i).support := by
    simp [P,Walk.support_concat,or_comm]
  refine ⟨P,?_,?_,fun i x hx => ((mem i x).mp hx).imp_right
    (fun h => h.imp_right (inside i x))⟩
  · intro i
    have hp : (q i).IsPath := (hq i).map Subtype.val_injective
    refine (hp.concat (away i _ (ht' i)) _).cons ?_
    rw [Walk.support_concat,List.mem_append,List.mem_singleton]
    exact not_or.mpr ⟨away i _ (hs' i),hd i i⟩
  · intro i j hij x hx hy
    rw [mem] at hx hy
    rcases hx with rfl|rfl|hx
    · exact hy.elim (fun e => hij (hs e)) (fun h => h.elim (hd _ _) (away j _ (hs' i)))
    · exact hy.elim (hd _ _).symm (fun h => h.elim (fun e => hij (ht e)) (away j _ (ht' i)))
    rcases hy with rfl|rfl|hy
    · exact away i _ (hs' j) hx
    · exact away i _ (ht' j) hx
    unfold q at hx hy
    rw [Walk.support_map] at hx hy
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz',he⟩ := List.mem_map.mp hy
    obtain rfl := (show Function.Injective g from Subtype.val_injective) he
    exact hpair hij _ hy' hz'


omit [Fintype V] [DecidableEq V] in
private theorem lift_span {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (hne : u ≠ v) (hc : IsHamiltonConnected (induceFinset G U)) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ w, w ∈ p.support ↔ w ∈ U := by
  obtain ⟨q,hq,hall⟩ := hc.2 ⟨u,hu⟩ ⟨v,hv⟩ (mt (congrArg Subtype.val) hne)
  let g : induceFinset G U →g G := ⟨Subtype.val,fun h => h⟩
  refine ⟨q.map g,hq.map Subtype.val_injective,fun w => ?_⟩
  rw [Walk.support_map,List.mem_map]
  constructor
  · rintro ⟨y,_,rfl⟩; exact y.property
  · intro hw; exact ⟨⟨w,hw⟩,hall _,rfl⟩

omit [Fintype V] in
private theorem finish_linkage {s t : Fin (k+1) → V}
    (P : ∀ i : Fin k, G.Walk (s i.succ) (t i.succ))
    (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun i j => ∀ x ∈ (P i).support, x ∉ (P j).support)
    (p : G.Walk (s 0) (t 0)) (hq : p.IsPath)
    (hm : ∀ w, w ∈ p.support ↔ ∀ i, w ∉ (P i).support) :
    ∃ Q : ∀ i, G.Walk (s i) (t i), (∀ i, (Q i).IsPath) ∧
      (Pairwise fun i j => ∀ x ∈ (Q i).support, x ∉ (Q j).support) ∧
        ∀ x, ∃ i, x ∈ (Q i).support := by
  let Q : ∀ i, G.Walk (s i) (t i) := Fin.cons p P
  refine ⟨Q,?_,?_,?_⟩
  · intro i; cases i using Fin.cases
    · exact hq
    · exact hp _
  · intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (h rfl).elim
      | succ j => exact fun x hx => (hm x).mp hx j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact fun x hx hy => (hm x).mp hy i hx
      | succ j => exact hd (show i ≠ j from fun e => h (congrArg Fin.succ e))
  · intro x
    by_cases h : ∃ i, x ∈ (P i).support
    · obtain ⟨i,hi⟩ := h; exact ⟨i.succ,hi⟩
    exact ⟨0,(hm x).mpr (not_exists.mp h)⟩

private theorem linkage_of_routes {s t : Fin (k+1) → V}
    (hs : Function.Injective s) (ht : Function.Injective t) (hst : ∀ i j, s i ≠ t j)
    {A : Finset V} (ha : ∀ i, s i ∉ A ∧ t i ∉ A)
    (P : ∀ i : Fin k, G.Walk (s i.succ) (t i.succ))
    (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun i j => ∀ x ∈ (P i).support, x ∉ (P j).support)
    (hP : ∀ i, ∀ x ∈ (P i).support, x = s i.succ ∨ x = t i.succ ∨ x ∈ A)
    (hrest : IsCompleteGraph G ∨ ∃ B, IsCore G B ∧ Disjoint B A ∧ ∀ i, s i ∉ B ∧ t i ∉ B) :
    ∃ Q : ∀ i, G.Walk (s i) (t i), (∀ i, (Q i).IsPath) ∧
      (Pairwise fun i j => ∀ x ∈ (Q i).support, x ∉ (Q j).support) ∧
        ∀ x, ∃ i, x ∈ (Q i).support := by
  let U := univ.filter fun x => ∀ i, x ∉ (P i).support
  have hu : s 0 ∈ U := mem_filter.mpr ⟨mem_univ _,fun i h =>
    (hP i _ h).elim (fun e => (Fin.succ_ne_zero i) (hs e).symm) (fun h' => h'.elim (hst _ _) (ha 0).1)⟩
  have hv : t 0 ∈ U := mem_filter.mpr ⟨mem_univ _,fun i h =>
    (hP i _ h).elim (hst _ _).symm (fun h' => h'.elim (fun e => (Fin.succ_ne_zero i) (ht e).symm) (ha 0).2)⟩
  have last : ∃ p : G.Walk (s 0) (t 0), p.IsPath ∧ ∀ w, w ∈ p.support ↔ w ∈ U := by
    rcases hrest with hc | ⟨B,hB,hdis,haway⟩
    · by_cases hn : 3 ≤ U.card
      · refine lift_span hu hv (hst _ _) (theorem_1_1 _ (by rwa [Fintype.card_coe])
          (IsTough.of_complete ?_))
        exact fun x y h => hc _ _ (mt Subtype.ext h)
      have he : ({s 0,t 0} : Finset V) = U :=
        eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv)) (by rw [card_pair (hst _ _)]; omega)
      refine ⟨.cons (hc _ _ (hst 0 0)) .nil,by simp [Walk.isPath_def,hst],?_⟩
      rw [← he]
      simp
    have sub : B ⊆ U := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      rcases hP i x hi with rfl|rfl|hx'
      · exact (haway _).1 hx
      · exact (haway _).2 hx
      exact Finset.disjoint_left.mp hdis hx hx'
    obtain ⟨x,hx⟩ := hB.1
    have hn := card_le_card (show insert x {s 0,t 0} ⊆ U from insert_subset (sub hx)
      (insert_subset hu (singleton_subset_iff.mpr hv)))
    have hx' : x ∉ ({s 0,t 0} : Finset V) := by
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact (haway _).1 hx
      · exact (haway _).2 hx
    rw [card_insert_of_notMem hx',card_pair (hst _ _)] at hn
    exact lift_span hu hv (hst _ _) (hB.2 _ sub hn)
  obtain ⟨p,hq,hm⟩ := last
  exact finish_linkage P hp hd p hq (by simpa [U] using hm)

theorem theorem_1_2_spanning_linkages_complete (G : SimpleGraph V)
    (hc : IsCompleteGraph G) (_hn : 3 ≤ Fintype.card V)
    (hk : 1 ≤ k) (hcard : 2*k ≤ Fintype.card V) : HasSpanningKLinkages G k := by
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨by rwa [Nat.card_eq_fintype_card],?_⟩
    intro s t hs ht hst
    let P := fun i : Fin k => Walk.cons (hc _ _ (hst i.succ i.succ)) .nil
    refine linkage_of_routes hs ht hst (A := ∅) (by simp) P ?_ ?_ ?_ (.inl hc)
    · simp [P,Walk.isPath_def,hst]
    · intro i j hij
      simp [P,hs.eq_iff,ht.eq_iff,hst,hij,(hst j.succ i.succ).symm]
    · simp [P]


theorem theorem_1_2_spanning_linkages (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hc : ¬ IsCompleteGraph G) (hg : IsTough G τ)
    (ht : (Tparam (Fintype.card V) : ℝ) ≤ τ)
    (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ τ / 65536) : HasSpanningKLinkages G k := by
  cases k with
  | zero => omega
  | succ k =>
    have hτ := (Nat.cast_nonneg _).trans ht
    have hcard : 2*(k+1) ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast (show (2:ℝ)*((k+1:ℕ):ℝ) ≤ Fintype.card V by
        linarith [hg.card_ge hτ hc])
    refine ⟨hcard,?_⟩
    intro s t hs ht' hst
    let D := univ.image s ∪ univ.image t
    have hsD (i) : s i ∈ D := mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    have htD (i) : t i ∈ D := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
    have hd : (D.card:ℝ) ≤ τ / 32768 := by
      have he : D.card ≤ 2*(k+1) := by
        refine (card_union_le _ _).trans ?_
        rw [card_image_of_injective _ hs,card_image_of_injective _ ht',card_univ,Fintype.card_fin]
        omega
      linarith [show (D.card:ℝ) ≤ 2*((k+1:ℕ):ℝ) by exact_mod_cast he]
    obtain ⟨A,B,ha,hb,hab⟩ := split_samples hn hc hg ht
    have hr : IsTough (induceFinset G (A \ D)) (32*(k:ℝ)) := by
      apply trim_tough ha.1
      push_cast at hk'
      linarith
    have hsize (x) : D.card ≤ ((A \ D).filter fun y => G.Adj x y).card := by
      have h := trim_dom (D := D) (z := D.card) ha (by linarith) {x} (by
        intro a ha b hb hn
        exact (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim)
      have he : Gamma G {x} ∩ (A \ D) = (A \ D).filter fun y => G.Adj x y := by
        ext; simp [Gamma,and_comm]
      rw [he,card_singleton,Nat.cast_one,mul_one] at h
      exact_mod_cast h
    have away (X : Finset V) (i) : s i ∉ X \ D ∧ t i ∉ X \ D := by
      simp [hsD,htD]
    obtain ⟨P,hp,hpair,hP⟩ := route (D := D)
      (Finset.disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2) hsize hr
      (fun i : Fin k => s i.succ) (fun i => t i.succ)
      (hs.comp (Fin.succ_injective k)) (ht'.comp (Fin.succ_injective k))
      (fun _ _ => hst _ _) (fun _ => hsD _) (fun _ => htD _)
    exact linkage_of_routes hs ht' hst (away A) P hp hpair hP
      (.inr ⟨_,reserve hn ht hd hb,hab.symm.mono sdiff_subset sdiff_subset,away B⟩)


/-! ## Sharpness

Vertices on the same side see one another. Every vertex of the middle
clique is universal, and every walk between opposite sides hits it.
-/

private def bridgeGraph (side : V → Bool) (M : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ∈ M ∨ y ∈ M ∨ side x = side y)
  symm := ⟨fun _ _ h => ⟨h.1.symm,by
    rcases h.2 with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [DecidableEq V] in
private theorem bridge_tough (side : V → Bool) (M : Finset V) {a : ℕ}
    (hM : M.card = 2*a) : IsTough (bridgeGraph side M) (a:ℝ) := by
  intro S hc
  let H := deleteVerts (bridgeGraph side M) S
  change 2 ≤ Nat.card H.ConnectedComponent at hc
  change (a:ℝ) * Nat.card H.ConnectedComponent ≤ _
  have sub : M ⊆ S := by
    intro x hx
    by_contra h
    let z : {y // y ∉ S} := ⟨x,h⟩
    have hz (u) : H.Reachable z u := by
      by_cases he : z = u
      · subst u; exact Reachable.rfl
      exact Adj.reachable (G := H) ⟨fun e => he (Subtype.ext e),.inl hx⟩
    have pre : H.Preconnected := fun u v => (hz u).symm.trans (hz v)
    let := Fintype.ofFinite H.ConnectedComponent
    rw [Nat.card_eq_fintype_card] at hc
    have := Fintype.card_le_one_iff_subsingleton.mpr pre.subsingleton_connectedComponent
    omega
  have reps (c : H.ConnectedComponent) : ∃ x, H.connectedComponentMk x = c := by
    induction c using ConnectedComponent.ind with
    | h x => exact ⟨x,rfl⟩
  choose r hr using reps
  have inj : Function.Injective (fun c => side (r c).val) := by
    intro c d he
    have eq : H.Reachable (r c) (r d) := by
      by_cases e : r c = r d
      · rw [e]
      exact Adj.reachable (G := H) ⟨fun h => e (Subtype.ext h),.inr (.inr he)⟩
    exact (hr c).symm.trans ((ConnectedComponent.sound eq).trans (hr d))
  have hle : Nat.card H.ConnectedComponent ≤ 2 := by
    simpa using Nat.card_le_card_of_injective _ inj
  rw [le_antisymm hle hc]
  have h := card_le_card sub
  rw [hM,mul_comm] at h
  exact_mod_cast h

omit [Fintype V] [DecidableEq V] in
private theorem bridge_walk {side : V → Bool} {M : Finset V} {x y : V}
    (p : (bridgeGraph side M).Walk x y) (h : ∀ z ∈ p.support, z ∉ M) :
    side x = side y := by
  induction p with
  | nil => rfl
  | cons e q ih =>
    have eq := (e.2.resolve_left (h _ (List.mem_cons_self ..))).resolve_left
      (h _ (List.mem_cons_of_mem _ q.start_mem_support))
    exact eq.trans (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

omit [Fintype V] [DecidableEq V] in
private theorem bridge_obstruction {side : V → Bool} {M : Finset V} (hM : M.card < k)
    (s t : Fin k → V) (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : ∀ i j, side (s i) ≠ side (t j)) : ¬ IsKLinked (bridgeGraph side M) k := by
  intro h
  obtain ⟨P,_,hpair⟩ := h.2 s t hs ht (fun i j e => hd i j (congrArg side e))
  have hits (i) : ∃ x ∈ (P i).support, x ∈ M := by
    by_contra! hn
    exact hd i i (bridge_walk (P i) hn)
  choose f hf hm using hits
  have inj : Function.Injective f := by
    intro i j he
    by_contra hne
    exact hpair hne _ (hf i) (he.symm ▸ hf j)
  have hle := card_le_card_of_injOn (s := univ) (t := M) f (fun i _ => hm i) inj.injOn
  rw [card_univ,Fintype.card_fin] at hle
  exact hM.not_ge hle

/-- Two cliques of order 2a+1 joined through a universal clique of order 2a. -/
theorem theorem_1_2_linkage_sharpness (a : ℕ) (_ha : 1 ≤ a) :
    ∃ G : SimpleGraph (Fin (2*a+1) ⊕ Fin (2*a) ⊕ Fin (2*a+1)),
      Fintype.card (Fin (2*a+1) ⊕ Fin (2*a) ⊕ Fin (2*a+1)) =
        (2*a+1) + 2*a + (2*a+1) ∧
      IsTough G (a:ℝ) ∧ ¬ HasSpanningKLinkages G (2*a+1) ∧ ¬ IsKLinked G (2*a+1) := by
  let W := Fin (2*a+1) ⊕ Fin (2*a) ⊕ Fin (2*a+1)
  let mid : Fin (2*a) → W := fun i => .inr (.inl i)
  let M := univ.image mid
  have hm : M.card = 2*a := by
    rw [card_image_of_injective _ (show Function.Injective mid by
      intro i j h; exact Sum.inl.inj (Sum.inr.inj h)),card_univ,Fintype.card_fin]
  let side : W → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hn : ¬ IsKLinked (bridgeGraph side M) (2*a+1) :=
    bridge_obstruction (by omega) Sum.inl (fun i => .inr (.inr i))
      (fun _ _ h => Sum.inl.inj h) (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)) (by simp [side])
  refine ⟨bridgeGraph side M,by simp [add_assoc],bridge_tough side M hm,?_,hn⟩
  intro h
  apply hn
  refine ⟨h.1,?_⟩
  intro s t hs ht hd
  obtain ⟨P,hp,hpair,_⟩ := h.2 s t hs ht hd
  exact ⟨P,hp,hpair⟩

end
end PolylogToughness
