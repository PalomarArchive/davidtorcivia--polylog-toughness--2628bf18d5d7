module

public import PolylogToughness.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Numerical estimates for the switch, sampling and joining arguments. -/

namespace PolylogToughness

open Real Finset Filter
noncomputable section

variable {n : ℕ}

theorem Lparam_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Lparam n₁ ≤ Lparam n₂ :=
  Nat.add_le_add_left (Nat.clog_mono_right 2 h) _

theorem Tparam_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : Tparam n₁ ≤ Tparam n₂ := by
  have hl := Lparam_mono h
  have ha : Aparam n₁ ≤ Aparam n₂ := Nat.add_le_add_left (Nat.clog_mono_right 2 hl) _
  rw [Tparam_eq, Tparam_eq]
  gcongr

theorem Lparam_ge_four (hn : 3 ≤ n) : 4 ≤ Lparam n := by
  have : 1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn
  unfold Lparam
  omega

theorem Aparam_ge_three (hn : 3 ≤ n) : 3 ≤ Aparam n := by
  have : 1 < Nat.clog 2 (Lparam n) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using
      (show 2 < Lparam n by have := Lparam_ge_four hn; omega))
  unfold Aparam
  omega

private theorem nr (hn : 3 ≤ n) : 3 ≤ (n : ℝ) := by exact_mod_cast hn
private theorem lr (hn : 3 ≤ n) : 4 ≤ (Lparam n : ℝ) := by exact_mod_cast Lparam_ge_four hn
private theorem ar (hn : 3 ≤ n) : 3 ≤ (Aparam n : ℝ) := by exact_mod_cast Aparam_ge_three hn
private theorem np (hn : 3 ≤ n) : 0 < (n : ℝ) := by linarith [nr hn]
private theorem lp (hn : 3 ≤ n) : 0 < (Lparam n : ℝ) := by linarith [lr hn]
private theorem ap (hn : 3 ≤ n) : 0 < (Aparam n : ℝ) := by linarith [ar hn]
private theorem dr (hn : 3 ≤ n) : 1 ≤ (Dparam n : ℝ) := by
  unfold Dparam
  push_cast
  have := lr hn
  have := ar hn
  nlinarith
private theorem dp (hn : 3 ≤ n) : 0 < (Dparam n : ℝ) := by linarith [dr hn]

private theorem log2lo : 2 / 3 < log 2 := by linarith [log_two_gt_d9]
private theorem log2hi : log 2 < 3 / 4 := by linarith [log_two_lt_d9]

theorem n_lt_two_pow_Lparam (_hn : 3 ≤ n) : n < 2 ^ Lparam n := by
  apply (Nat.le_pow_clog (by decide : 1 < 2) n).trans_lt
  exact pow_lt_pow_right₀ (by decide) (by unfold Lparam; omega)

theorem Lparam_le_two_pow_Aparam (_hn : 3 ≤ n) : Lparam n ≤ 2 ^ Aparam n := by
  apply (Nat.le_pow_clog (by decide : 1 < 2) (Lparam n)).trans
  exact Nat.pow_le_pow_right (by decide) (by unfold Aparam; omega)

private theorem log_clog {x : ℕ} (hx : 0 < (x : ℝ)) : log x ≤ (Nat.clog 2 x : ℝ) := by
  have h : (x : ℝ) ≤ 2 ^ Nat.clog 2 x := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) x
  apply (log_le_log hx h).trans
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [log2hi])

theorem log_two_mul_le_Lparam (hn : 3 ≤ n) : log (2 * (n : ℝ)) ≤ (Lparam n : ℝ) := by
  rw [log_mul (by norm_num) (np hn).ne']
  unfold Lparam
  push_cast
  linarith [log_clog (np hn), log2hi]

theorem log_le_Lparam (hn : 3 ≤ n) : log (n : ℝ) ≤ (Lparam n : ℝ) :=
  (log_le_log (np hn) (by linarith [np hn] : (n : ℝ) ≤ 2 * n)).trans
    (log_two_mul_le_Lparam hn)

theorem log_Lparam_le_Aparam (hn : 3 ≤ n) : log (Lparam n : ℝ) ≤ (Aparam n : ℝ) := by
  unfold Aparam
  push_cast
  linarith [log_clog (lp hn)]

theorem log_Aparam_le_Aparam (hn : 3 ≤ n) : log (Aparam n : ℝ) ≤ (Aparam n : ℝ) := by
  linarith [log_le_sub_one_of_pos (ap hn)]

theorem gParam_ge (hn : 3 ≤ n) : 2 ^ 240 * Lparam n ^ 2 ≤ gParam n := by
  have ha : 1 ≤ Aparam n ^ 5 := Nat.one_le_pow _ _ (by have := Aparam_ge_three hn; omega)
  calc
    _ ≤ 2 ^ 240 * Lparam n ^ 2 * Aparam n ^ 5 := Nat.le_mul_of_pos_right _ ha
    _ = _ := by unfold gParam Dparam; ring

private theorem gr (hn : 3 ≤ n) : 2 ^ 240 * (Lparam n : ℝ) ^ 2 ≤ (gParam n : ℝ) := by exact_mod_cast gParam_ge hn

private theorem gl (hn : 3 ≤ n) : (Lparam n : ℝ) ≤ (gParam n : ℝ) := by
  nlinarith [gr hn, lr hn]

theorem Dparam_div_16_mul_16 (n : ℕ) : 16 * (Dparam n / 16) = Dparam n :=
  Nat.mul_div_cancel' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)

theorem log_Dparam_le_7A (hn : 3 ≤ n) : log (Dparam n : ℝ) ≤ 7 * (Aparam n : ℝ) := by
  have hl := lp hn
  have ha := ap hn
  unfold Dparam
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [log_mul (by positivity) ha.ne', log_mul (by positivity) hl.ne', log_pow]
  norm_num
  linarith [log2hi, ar hn, log_Lparam_le_Aparam hn, log_Aparam_le_Aparam hn]

theorem log_2gD5_le_200A (hn : 3 ≤ n) : log (2 * (gParam n : ℝ) * (Dparam n : ℝ) ^ 5) ≤ 200 * (Aparam n : ℝ) := by
  have hl := lp hn
  have ha := ap hn
  have hd := dp hn
  unfold gParam
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  repeat rw [log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  norm_num
  linarith [log2hi, ar hn, log_Lparam_le_Aparam hn, log_Aparam_le_Aparam hn,
    log_Dparam_le_7A hn]

theorem overlap_le_eta (hn : 3 ≤ n) : 8 * (Dparam n : ℝ) * (Hparam n : ℝ) ^ 2 / (gParam n : ℝ) ≤ etaParam n := by
  have hl := lp hn
  have ha := ap hn
  have hd := dp hn
  unfold gParam Hparam etaParam
  push_cast
  norm_num
  field_simp
  norm_num


/-! ## Packing estimates -/

theorem lemma_3_5_claim1_exp (hn : 3 ≤ n) :
    exp ((35 * (Dparam n : ℝ) ^ 3 * rhoParam n - (2 : ℝ) ^ (-22 : ℤ)) / (2 * etaParam n)) <
      exp (-300 * (Lparam n : ℝ)) := by
  have hl := lp hn
  have hd := dp hn
  apply exp_lt_exp.mpr
  unfold etaParam rhoParam
  norm_num
  field_simp
  norm_num

private theorem double_exp (hn : 3 ≤ n) : 2 * exp (-300 * (Lparam n : ℝ)) < exp (-200 * (Lparam n : ℝ)) := by
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_exp]
  linarith [lr hn, log2hi]

theorem lemma_3_5_claim1_union (hn : 3 ≤ n) :
    16 * (n : ℝ) * (n + 1) * exp (-300 * (Lparam n : ℝ)) < 4 * n * exp (-100 * (Lparam n : ℝ)) := by
  have hn' := np hn
  have h : 4 * ((n : ℝ) + 1) * exp (-300 * (Lparam n : ℝ)) < exp (-100 * (Lparam n : ℝ)) := by
    apply (log_lt_iff_lt_exp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by norm_num) (by positivity)]
    have h1 := log_le_log (by positivity : 0 < (n : ℝ) + 1)
      (show (n : ℝ) + 1 ≤ 2 * n by linarith [nr hn])
    linarith [log_two_mul_le_Lparam hn, lr hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith only [mul_lt_mul_of_pos_left h (show 0 < 4 * (n : ℝ) by positivity)]

theorem lemma_3_5_claim2_exp1 (hn : 3 ≤ n) :
    exp (((2 : ℝ) ^ (-19 : ℤ) - 2 ^ (-10 : ℤ) * log 2) / etaParam n) <
      exp (-300 * (Lparam n : ℝ)) := by
  have hl := lp hn
  apply exp_lt_exp.mpr
  unfold etaParam
  norm_num
  field_simp
  linarith [log2lo, mul_lt_mul_of_pos_right log2lo hl]

theorem lemma_3_5_claim2_exp2 (hn : 3 ≤ n) :
    2 * exp (((2 : ℝ) ^ (-19 : ℤ) - 2 ^ (-10 : ℤ) * log 2) / etaParam n) <
      exp (-200 * (Lparam n : ℝ)) :=
  (mul_lt_mul_of_pos_left (lemma_3_5_claim2_exp1 hn) (by norm_num : (0 : ℝ) < 2)).trans
    (double_exp hn)

private theorem small {x : ℝ} (hx : x ≤ -10) : exp x < 1 / 1024 := by
  rw [lt_div_iff₀ (by norm_num), show (1024 : ℝ) = 2 ^ 10 by norm_num,
    ← exp_log (by norm_num : (0 : ℝ) < 2 ^ 10), ← exp_add, exp_lt_one_iff, log_pow]
  norm_num
  linarith [log2hi]

private theorem nexp (hn : 3 ≤ n) {x : ℝ} (hx : x ≤ -4 * (Lparam n : ℝ)) :
    (n : ℝ) * exp x < 1 / 1024 := by
  rw [← exp_log (np hn), ← exp_add]
  exact small (by linarith [log_le_Lparam hn, lr hn])

theorem lemma_3_5_claim2_total (hn : 3 ≤ n) :
    (n : ℝ) * exp (-300 * (Lparam n : ℝ)) + 2 * (n : ℝ) ^ 2 * exp (-200 * (Lparam n : ℝ)) < 1 := by
  have h : (n : ℝ) ^ 2 * exp (-200 * (Lparam n : ℝ)) < 1 / 1024 := by
    rw [← exp_log (np hn), ← exp_nat_mul, ← exp_add]
    apply small
    norm_num
    linarith [log_le_Lparam hn, lr hn]
  linarith [nexp hn (x := -300 * (Lparam n : ℝ)) (by linarith [lp hn])]

/-! ## Fresh pools -/

def fresh_t (n : ℕ) := Tparam n / 2 ^ 42
def fresh_R (n : ℕ) := 2 ^ 14 * Lparam n
def fresh_f (n : ℕ) : ℝ := (2 : ℝ) ^ (-16 : ℤ) / (Lparam n : ℝ)
def fresh_p (n : ℕ) : ℝ := (2 : ℝ) ^ (-80 : ℤ) / ((Lparam n : ℝ) * (Dparam n : ℝ) ^ 3)
def fresh_s (n : ℕ) : ℝ := fresh_f n ^ 2 * (fresh_t n : ℝ) / 1024
def fresh_k0 (n : ℕ) := 2 ^ 18 * Kparam n
def fresh_h (n : ℕ) := 2 ^ 40 * Kparam n
def fresh_J (n : ℕ) := 2 ^ 18 * Lparam n

theorem fresh_t_formula (n : ℕ) : fresh_t n = 2 ^ 178 * Lparam n * Dparam n ^ 3 * gParam n := by
  unfold fresh_t Tparam
  rw [show 2 ^ 220 * Lparam n * Dparam n ^ 3 * gParam n =
    2 ^ 42 * (2 ^ 178 * Lparam n * Dparam n ^ 3 * gParam n) by ring]
  exact Nat.mul_div_cancel_left _ (by positivity)

theorem fresh_t_exact (n : ℕ) : 2 ^ 42 * fresh_t n = Tparam n := by
  rw [fresh_t_formula, Tparam]
  ring

theorem fresh_t_div40 (n : ℕ) : 4 * fresh_t n = Tparam n / 2 ^ 40 := by
  conv_rhs => rw [← fresh_t_exact, show 2 ^ 42 * fresh_t n = 2 ^ 40 * (4 * fresh_t n) by ring]
  exact (Nat.mul_div_cancel_left _ (by positivity)).symm

theorem fresh_pt (hn : 3 ≤ n) : fresh_p n * (fresh_t n : ℝ) = 2 ^ 98 * (gParam n : ℝ) := by
  have hl := lp hn
  have hd := dp hn
  rw [fresh_t_formula, fresh_p]
  push_cast
  norm_num
  field_simp
  ring

theorem fresh_ps (hn : 3 ≤ n) :
    fresh_p n * fresh_s n = 2 ^ 56 * (gParam n : ℝ) / (Lparam n : ℝ) ^ 2 := by
  have hl := lp hn
  unfold fresh_s
  rw [show fresh_p n * (fresh_f n ^ 2 * (fresh_t n : ℝ) / 1024) =
    fresh_f n ^ 2 * (fresh_p n * (fresh_t n : ℝ)) / 1024 by ring, fresh_pt hn, fresh_f]
  norm_num
  field_simp
  ring

theorem fresh_ps_ge (hn : 3 ≤ n) : 32 ≤ fresh_p n * fresh_s n := by
  rw [fresh_ps hn, le_div_iff₀ (pow_pos (lp hn) 2)]
  linarith [gr hn, sq_nonneg (Lparam n : ℝ)]

theorem fresh_pt_half (hn : 3 ≤ n) : 2 * (fresh_h n : ℝ) ≤ fresh_p n * (fresh_t n : ℝ) / 2 := by
  rw [fresh_pt hn, fresh_h, Kparam]
  push_cast
  linarith [gl hn, lp hn]

theorem fresh_p_pos (hn : 3 ≤ n) : 0 < fresh_p n := by
  have hl := lp hn
  have hd := dp hn
  unfold fresh_p
  positivity

theorem fresh_p_lt_f (hn : 3 ≤ n) : fresh_p n < fresh_f n := by
  have hl := lp hn
  have hd := dp hn
  have hc := one_le_pow₀ (dr hn) (n := 3)
  unfold fresh_p fresh_f
  norm_num
  field_simp
  linarith

theorem fresh_fJ (hn : 3 ≤ n) : fresh_f n * (fresh_J n : ℝ) = 4 := by
  have hl := lp hn
  unfold fresh_f fresh_J
  push_cast
  norm_num
  field_simp
  norm_num

theorem fresh_Rf (hn : 3 ≤ n) : (fresh_R n : ℝ) * fresh_f n = 1 / 4 := by
  have hl := lp hn
  unfold fresh_f fresh_R
  push_cast
  norm_num
  field_simp
  norm_num

theorem fresh_p_lt_one (hn : 3 ≤ n) : fresh_p n < 1 := by
  apply (fresh_p_lt_f hn).trans
  unfold fresh_f
  rw [div_lt_iff₀ (lp hn)]
  norm_num
  linarith [lr hn]

theorem fresh_f2t (hn : 3 ≤ n) : 2 ^ 32 * (Lparam n : ℝ) ≤ fresh_f n ^ 2 * (fresh_t n : ℝ) := by
  have hl := lp hn
  have hg := gr hn
  have hD := one_le_pow₀ (dr hn) (n := 3)
  rw [fresh_t_formula, fresh_f]
  push_cast
  norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) (gParam n)),
    sq_nonneg (Lparam n : ℝ)]


theorem fresh_ps_ge_16 (hn : 3 ≤ n) : 16 ≤ fresh_p n * fresh_s n := by
  linarith [fresh_ps_ge hn]

theorem fresh_s_ge (hn : 3 ≤ n) : 2 ^ 14 ≤ fresh_s n := by
  unfold fresh_s
  linarith [fresh_f2t hn, lr hn]

theorem fresh_p_bounds (hn : 3 ≤ n) :
    8 * fresh_f n * (fresh_J n : ℝ) / fresh_s n ≤ fresh_p n ∧ fresh_p n ≤ fresh_f n := by
  refine ⟨(div_le_iff₀ (by linarith [fresh_s_ge hn])).mpr ?_, (fresh_p_lt_f hn).le⟩
  rw [mul_assoc, fresh_fJ hn]
  linarith [fresh_ps_ge hn]

theorem fresh_rate (hn : 3 ≤ n) : (fresh_R n : ℝ) * (fresh_p n + fresh_f n) < 1 / 2 := by
  have hr : 0 < (fresh_R n : ℝ) := by unfold fresh_R; push_cast; have := lp hn; positivity
  linarith [mul_lt_mul_of_pos_left (fresh_p_lt_f hn) hr, fresh_Rf hn]

theorem fresh_rho (hn : 3 ≤ n) : 3 * (fresh_R n : ℝ) * fresh_p n ≤ rhoParam n := by
  have hl := lp hn
  have hd := dp hn
  unfold fresh_R fresh_p rhoParam
  push_cast
  norm_num
  field_simp
  norm_num

theorem fresh_helper_bound (hn : 3 ≤ n) : 1 + 4 / fresh_p n ≤ 2 * fresh_s n := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (fresh_p_pos hn)]
  linarith [fresh_ps_ge hn, fresh_p_lt_one hn]

theorem fresh_pt_ge (hn : 3 ≤ n) : 256 * (Lparam n : ℝ) ≤ fresh_p n * (fresh_t n : ℝ) := by
  rw [fresh_pt hn]
  linarith [gl hn, lp hn]

private theorem t_large (hn : 3 ≤ n) : 256 * (Lparam n : ℝ) ≤ (fresh_t n : ℝ) :=
  (fresh_pt_ge hn).trans (mul_le_of_le_one_left (by positivity) (fresh_p_lt_one hn).le)

private theorem T_large (hn : 3 ≤ n) : 2 ^ 50 * (Lparam n : ℝ) ≤ (Tparam n : ℝ) := by
  rw [← fresh_t_exact]
  push_cast
  linarith [t_large hn]

/-! ## Thinning and sampling

Infinite sums starting at one are indexed by the successor of a natural number.
-/

theorem lemma_4_1_M (hn : 3 ≤ n) {a : ℕ} (ha : 2 ≤ a) {z : ℝ}
    (hz : 2 ^ 32 * (Lparam n : ℝ) ≤ z) : (a : ℝ) * z / 129 ≤ ⌊(a : ℝ) * z / 128⌋₊ := by
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  nlinarith [lr hn, Nat.lt_floor_add_one ((a : ℝ) * z / 128),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) a)]

theorem lemma_4_1_growth (hn : 3 ≤ n) {a M : ℕ} (ha : 2 ≤ a) {z : ℝ}
    (hz : 2 ^ 32 * (Lparam n : ℝ) ≤ z) (hM : (a : ℝ) * z / 129 ≤ M) :
    (n : ℝ) ^ a * 2 ^ M * exp (-(M : ℝ) + a * (Lparam n : ℝ)) ≤ exp (-(a : ℝ) * z / 540) := by
  have hn' := np hn
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  linarith [mul_le_mul_of_nonneg_left (log_le_Lparam hn) (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left log2hi.le (Nat.cast_nonneg (α := ℝ) M),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (lp hn).le]

theorem lemma_4_1_floor_growth (hn : 3 ≤ n) {a : ℕ} (ha : 2 ≤ a) {z : ℝ}
    (hz : 2 ^ 32 * (Lparam n : ℝ) ≤ z) :
    let M := ⌊(a : ℝ) * z / 128⌋₊
    (n : ℝ) ^ a * 2 ^ M * exp (-(M : ℝ) + a * (Lparam n : ℝ)) ≤ exp (-(a : ℝ) * z / 540) :=
  lemma_4_1_growth hn ha hz (lemma_4_1_M hn ha hz)

private theorem exp_lt_zpow (hn : 3 ≤ n) {x : ℝ} {k : ℤ}
    (hx : x < (k : ℝ) * log n) : exp x < (n : ℝ) ^ k := by
  have := np hn
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_exp, log_zpow]
  exact hx

private theorem n_mul_pow (hn : 3 ≤ n) (k : ℤ) :
    (n : ℝ) * (n : ℝ) ^ k = (n : ℝ) ^ (1 + k) := by
  rw [zpow_add₀ (np hn).ne', zpow_one]

theorem lemma_4_1_error_sum (hn : 3 ≤ n) {z : ℝ} (hz : 2 ^ 32 * (Lparam n : ℝ) ≤ z) :
    (∑ a ∈ Icc 2 n, exp (-(a : ℝ) * z / 2048)) < (n : ℝ) ^ (-12 : ℤ) := by
  have hn' := np hn
  have h : #(Icc 2 n) ≤ n := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _a ∈ Icc 2 n, exp (-z / 2048) := by
      apply sum_le_sum
      intro a ha
      have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast (mem_Icc.mp ha).1
      apply exp_le_exp.mpr
      nlinarith [lp hn]
    _ ≤ (n : ℝ) * exp (-z / 2048) := by
      rw [sum_const, nsmul_eq_mul]
      gcongr
    _ < (n : ℝ) * (n : ℝ) ^ (-13 : ℤ) := by
      apply mul_lt_mul_of_pos_left _ hn'
      apply exp_lt_zpow hn
      norm_num
      linarith [lp hn, log_le_Lparam hn]
    _ = _ := n_mul_pow hn (-13)

private theorem geom {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    (∑' j : ℕ, q ^ (j + 1)) ≤ 2 * q := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq (by linarith)]
  apply mul_le_mul_of_nonneg_right _ hq
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

private theorem geom_small (hn : 3 ≤ n) {x : ℝ} (hx : x ≤ -4 * (Lparam n : ℝ)) :
    (∑' j : ℕ, ((n : ℝ) * exp x) ^ (j + 1)) < 1 / 512 := by
  have h := nexp hn hx
  exact (geom (by positivity) (by linarith)).trans_lt (by linarith)

theorem lemma_4_2_error_sum (hn : 3 ≤ n) {pt : ℝ} (hp : 256 * (Lparam n : ℝ) ≤ pt) :
    (∑' j : ℕ, ((n : ℝ) * exp (-pt / 8)) ^ (j + 1)) < (n : ℝ) ^ (-20 : ℤ) := by
  have hn' := np hn
  have h := nexp hn (x := -pt / 8) (by linarith [lp hn])
  apply (geom (by positivity) (by linarith)).trans_lt
  rw [← mul_assoc, ← exp_log (show 0 < 2 * (n : ℝ) by positivity), ← exp_add]
  apply exp_lt_zpow hn
  norm_num
  linarith [log_two_mul_le_Lparam hn, log_le_Lparam hn, lp hn]


private theorem cut_series (hn : 3 ≤ n) :
    (∑' j : ℕ, 4 * (2 * (n : ℝ)) ^ (2 * (j + 1) + 2) *
      exp (-(fresh_J n : ℝ) * ((j : ℝ) + 1) / 8)) < (n : ℝ) ^ (-17 : ℤ) := by
  have hn' := np hn
  let q := (2 * (n : ℝ)) ^ 2 * exp (-(fresh_J n : ℝ) / 8)
  have hj : (fresh_J n : ℝ) = 2 ^ 18 * (Lparam n : ℝ) := by unfold fresh_J; push_cast; norm_num
  have hq : q ≤ 1 / 2 := by
    have e : q < 1 / 1024 := by
      unfold q
      rw [← exp_log (by positivity : 0 < (2 * (n : ℝ)) ^ 2), ← exp_add]
      apply small
      rw [log_pow]
      norm_num
      linarith [log_two_mul_le_Lparam hn, lr hn]
    linarith
  have he (j : ℕ) : 4 * (2 * (n : ℝ)) ^ (2 * (j + 1) + 2) *
      exp (-(fresh_J n : ℝ) * ((j : ℝ) + 1) / 8) = 4 * (2 * (n : ℝ)) ^ 2 * q ^ (j + 1) := by
    unfold q
    rw [pow_add, pow_mul, mul_pow _ (exp _) _, ← exp_nat_mul, Nat.cast_add, Nat.cast_one,
      show -(fresh_J n : ℝ) * ((j : ℝ) + 1) / 8 = (j + 1 : ℝ) * (-(fresh_J n : ℝ) / 8) by ring]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (geom (show 0 ≤ q by unfold q; positivity) hq)
    (by positivity : 0 ≤ 4 * (2 * (n : ℝ)) ^ 2)).trans_lt
  apply (log_lt_log_iff (by unfold q; positivity) (by positivity)).mp
  unfold q
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [log_exp, log_zpow, log_pow]
  norm_num
  linarith [log_two_mul_le_Lparam hn, log_le_Lparam hn, lr hn, log2hi,
    log_le_self (by norm_num : (0 : ℝ) ≤ 4)]

theorem lemma_4_4_log_gap {s : ℝ} (hs : 2 ^ 14 ≤ s) :
    1 / 256 < log 2 / 128 - 4 / s := by
  have h : 4 / s ≤ (4 : ℝ) / 2 ^ 14 := by gcongr
  linarith [log2lo]

private theorem cut_tails (hn : 3 ≤ n) {s : ℝ} (hs : 2 ^ 14 ≤ s) :
    exp (12 * (fresh_J n : ℝ)) * 2 ^ (-64 * (fresh_J n : ℝ)) < (n : ℝ) ^ (-18 : ℤ) ∧
    exp (4 * (fresh_J n : ℝ) / s) * 2 ^ (-(fresh_J n : ℝ) / 128) < (n : ℝ) ^ (-18 : ℤ) := by
  have hj : (fresh_J n : ℝ) = 2 ^ 18 * (Lparam n : ℝ) := by unfold fresh_J; push_cast; norm_num
  have hp : 0 < (fresh_J n : ℝ) := by linarith [lp hn]
  constructor
  · rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← exp_add]
    apply exp_lt_zpow hn
    norm_num
    linarith [log_le_Lparam hn, mul_lt_mul_of_pos_right log2lo hp]
  · rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← exp_add]
    apply exp_lt_zpow hn
    norm_num
    have gap := mul_lt_mul_of_pos_right (lemma_4_4_log_gap hs) hp
    rw [sub_mul, div_mul_eq_mul_div (4 : ℝ) s] at gap
    linarith [log_le_Lparam hn]

theorem lemma_4_4_error_sum (hn : 3 ≤ n) {s : ℝ} (hs : 2 ^ 14 ≤ s) :
    (∑' j : ℕ, 4 * (2 * (n : ℝ)) ^ (2 * (j + 1) + 2) *
      exp (-(fresh_J n : ℝ) * ((j : ℝ) + 1) / 8)) +
    n * (exp (12 * (fresh_J n : ℝ)) * 2 ^ (-64 * (fresh_J n : ℝ)) + exp (4 * (fresh_J n : ℝ) / s) * 2 ^ (-(fresh_J n : ℝ) / 128)) <
      (n : ℝ) ^ (-16 : ℤ) := by
  obtain ⟨h1,h2⟩ := cut_tails hn hs
  have h := mul_lt_mul_of_pos_left (add_lt_add h1 h2) (np hn)
  rw [mul_add (n : ℝ) ((n : ℝ) ^ (-18 : ℤ)), n_mul_pow hn] at h
  have h3 := mul_le_mul_of_nonneg_right (nr hn)
    (show 0 ≤ (n : ℝ) ^ (-17 : ℤ) by have := np hn; positivity)
  rw [n_mul_pow hn] at h3
  norm_num only [show (1 : ℤ) + -18 = -17 by decide, show (1 : ℤ) + -17 = -16 by decide] at h h3
  linarith [cut_series hn]

private theorem tiny_pow (hn : 3 ≤ n) {k : ℤ} (hk : k ≤ -8) :
    (n : ℝ) ^ k < 1 / 1024 := by
  apply (zpow_le_zpow_right₀ (by linarith [nr hn] : 1 ≤ (n : ℝ)) hk).trans_lt
  norm_num
  have h := pow_le_pow_left₀ (by norm_num) (nr hn) 8
  rw [inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem lemma_4_5_error_sum (hn : 3 ≤ n) (hr : fresh_R n ≤ n) :
    (fresh_R n : ℝ) * ((n : ℝ) ^ (-12 : ℤ) + (n : ℝ) ^ (-20 : ℤ) +
      2 * exp (-(fresh_p n * (fresh_t n : ℝ)) / 8) + (n : ℝ) ^ (-16 : ℤ)) < 1 / 16 := by
  have := np hn
  apply (mul_le_mul_of_nonneg_right (show (fresh_R n : ℝ) ≤ n by exact_mod_cast hr)
    (by positivity)).trans_lt
  simp only [mul_add, n_mul_pow hn]
  linarith [tiny_pow hn (k := 1 + -12) (by decide), tiny_pow hn (k := 1 + -20) (by decide),
    tiny_pow hn (k := 1 + -16) (by decide),
    nexp hn (x := -(fresh_p n * (fresh_t n : ℝ)) / 8) (by linarith [fresh_pt_ge hn, lp hn])]


/-! ## Preparation, joining, and the three consequences -/

theorem lemma_5_1_fraction (hn : 3 ≤ n) :
    (2 * (Kparam n : ℝ) + 2 * 2049 * (fresh_k0 n : ℝ) * (17 / 16) + 2 * 2049 * (Kparam n : ℝ)) / (fresh_h n : ℝ) +
      2 * (Kparam n : ℝ) / (fresh_k0 n : ℝ) < 1 / 4 := by
  have hk : 0 < (Kparam n : ℝ) := by rw [Kparam]; push_cast; linarith [lp hn, gl hn]
  unfold fresh_k0 fresh_h
  push_cast
  field_simp
  norm_num

private theorem rho_small (hn : 3 ≤ n) : rhoParam n ≤ 1 / 16 := by
  unfold rhoParam
  rw [div_le_iff₀ (pow_pos (dp hn) 3)]
  norm_num
  linarith [one_le_pow₀ (dr hn) (n := 3)]

theorem lemma_5_1_union_of_size (hn : 3 ≤ n) {q : ℝ} (hq : 4 * (fresh_t n : ℝ) ≤ q) :
    1 / 16 + 8 * (Lparam n : ℝ) * (n : ℝ) * exp (-100 * (Lparam n : ℝ)) + exp ((rhoParam n - 1 / 8) * q) < 1 := by
  have h : (Lparam n : ℝ) * (n : ℝ) * exp (-100 * (Lparam n : ℝ)) < 1 / 1024 := by
    rw [← exp_log (lp hn), ← exp_log (np hn), ← exp_add, ← exp_add, exp_log (lp hn)]
    apply small
    linarith [log_le_self (lp hn).le, log_le_Lparam hn, lr hn]
  have h' : (rhoParam n - 1 / 8) * q ≤ -10 := by
    nlinarith [rho_small hn, t_large hn, lr hn]
  linarith [small h']

theorem lemma_5_1_union (hn : 3 ≤ n) :
    1 / 16 + 8 * (Lparam n : ℝ) * (n : ℝ) * exp (-100 * (Lparam n : ℝ)) + exp ((rhoParam n - 1 / 8) * (4 * (fresh_t n : ℝ))) < 1 :=
  lemma_5_1_union_of_size hn le_rfl

private theorem contraction (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : (k : ℝ) * (1 - x) > 1) : (n : ℝ) * x ^ (k * Lparam n) < 1 := by
  have hn' := np hn
  apply (log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [log_mul hn'.ne' (by positivity), log_one, log_pow, Nat.cast_mul]
  linarith [log_le_Lparam hn, mul_lt_mul_of_pos_right hk (lp hn),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx)
      (show 0 ≤ (k : ℝ) * (Lparam n : ℝ) by positivity)]

theorem theorem_1_1_contraction (hn : 3 ≤ n) :
    (n : ℝ) * (1 - 1 / 4098 : ℝ) ^ (8192 * Lparam n) < 1 :=
  contraction hn (by norm_num) (by norm_num)

theorem theorem_1_1_rounds (hn : 3 ≤ n) : 8192 * Lparam n ≤ fresh_R n - Lparam n - 2 := by
  unfold fresh_R
  have := Lparam_ge_four hn
  omega

theorem theorem_1_2_linkage_error (hn : 3 ≤ n) {τ : ℝ} (ht : (Tparam n : ℝ) ≤ τ) :
    2 * (n : ℝ) ^ (-12 : ℤ) + 2 * exp (-τ / 32) +
      2 * (∑' j : ℕ, ((n : ℝ) * exp (-τ / 64)) ^ (j + 1)) < 1 := by
  have h := T_large hn
  linarith [tiny_pow hn (k := -12) (by decide), small (x := -τ / 32) (by linarith [lr hn]),
    geom_small hn (x := -τ / 64) (by linarith [lp hn])]

theorem theorem_1_2_core_error (hn : 3 ≤ n) :
    12 * ((n : ℝ) ^ (-12 : ℤ) + (n : ℝ) ^ (-20 : ℤ)) < 1 := by
  linarith [tiny_pow hn (k := -12) (by decide), tiny_pow hn (k := -20) (by decide)]

theorem theorem_1_2_length_error (hn : 3 ≤ n) : 6 / (n : ℝ) ^ 3 > (n : ℝ) ^ (-12 : ℤ) := by
  have hn' := np hn
  have h := zpow_le_zpow_right₀ (show 1 ≤ (n : ℝ) by linarith [nr hn])
    (show (-12 : ℤ) ≤ -3 by decide)
  apply h.trans_lt
  norm_num
  rw [inv_eq_one_div]
  gcongr
  norm_num

theorem theorem_1_2_mode {m : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    6 / (n : ℝ) ^ 3 ≤ (m : ℝ) * (m - 1) / ((n + 1 : ℝ) * n * (n - 1)) := by
  have hn := nr (hm.trans hmn)
  have hm' := nr hm
  have h : (0 : ℝ) < n - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : (6 : ℝ) ≤ m * (m - 1 : ℝ) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h6 (show 0 ≤ (n : ℝ) ^ 3 by positivity)]


/-! ## Local switch lists -/

private theorem local_scale (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    2 ^ 158 * (Lparam n : ℝ) ≤ t := by
  nlinarith [ar hn, lp hn]

theorem lemma_7_1_error (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    6 * (2 : ℝ) ^ (-22 : ℤ) + (n : ℝ) ^ (-12 : ℤ) +
      2 * (∑' j : ℕ, ((n : ℝ) * exp (-(2 ^ (-26 : ℤ) * t))) ^ (j + 1)) +
      (n + 2 : ℝ) * exp (-(2 ^ (-29 : ℤ) * t)) < 1 / 8 := by
  have h := local_scale hn ht
  have h1 := geom_small hn (x := -(2 ^ (-26 : ℤ) * t)) (by norm_num; linarith [lp hn])
  have h2 := nexp hn (x := -(2 ^ (-29 : ℤ) * t)) (by norm_num; linarith [lp hn])
  have h3 := small (x := -(2 ^ (-29 : ℤ) * t)) (by norm_num; linarith [lr hn])
  have h4 := tiny_pow hn (k := -12) (by decide)
  norm_num at *
  linarith

def local_r (n : ℕ) := 256 * Lparam n + 2
def local_m1 (t : ℝ) := ⌊(2 : ℝ) ^ (-28 : ℤ) * t⌋₊

private theorem local_r_le (hn : 3 ≤ n) : (local_r n : ℝ) ≤ 512 * (Lparam n : ℝ) := by
  unfold local_r
  push_cast
  linarith [lr hn]

private theorem local_r_pos (n : ℕ) : 0 < (local_r n : ℝ) := by
  unfold local_r
  positivity

theorem lemma_7_1_floor (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    (2 : ℝ) ^ (-29 : ℤ) * t ≤ local_m1 t := by
  unfold local_m1
  have h := Nat.lt_floor_add_one ((2 : ℝ) ^ (-28 : ℤ) * t)
  norm_num at h ⊢
  linarith [local_scale hn ht, lr hn]

-- Bound the logarithm at t₀, then use the tangent inequality at t/t₀ = 1.
private theorem local_log_bound (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    log (4 * (t ^ 2 * (local_r n : ℝ) + 1)) <
      400 * (Aparam n : ℝ) + 2 * (t / (2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ)) - 1) := by
  have hl := lp hn
  have ha := ap hn
  have hr := local_r_pos n
  have ht' : 1 ≤ t := by linarith [local_scale hn ht, lr hn]
  have tp : 0 < t := by linarith
  have ht0 : (0 : ℝ) < 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) := by positivity
  have hlog := log_le_sub_one_of_pos (div_pos tp ht0)
  rw [log_div tp.ne' ht0.ne', log_mul (by positivity) ha.ne',
    log_mul (by positivity) hl.ne', log_pow] at hlog
  have h : 4 * (t ^ 2 * (local_r n : ℝ) + 1) ≤ 2 ^ 12 * t ^ 2 * (Lparam n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (local_r_le hn) (sq_nonneg t)
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ ht' (n := 2)) hl.le
    linarith [lr hn]
  apply (log_le_log (by positivity) h).trans_lt
  rw [log_mul (by positivity) hl.ne', log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num at hlog ⊢
  linarith [log2hi, log_Lparam_le_Aparam hn, log_Aparam_le_Aparam hn, ar hn]

theorem lemma_7_1_lll_base (hn : 3 ≤ n) :
    log (4 * ((2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ)) ^ 2 * (local_r n : ℝ) + 1)) < 400 * (Aparam n : ℝ) := by
  have hl := lp hn
  have ha := ap hn
  have h := local_log_bound hn (t := 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ)) le_rfl
  rwa [div_self (by positivity), sub_self, mul_zero, add_zero] at h

theorem lemma_7_1_lll (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    log (4 * (t ^ 2 * (local_r n : ℝ) + 1)) < (local_m1 t : ℝ) / (16 * local_r n) := by
  have hl := lp hn
  have ha := ap hn
  have hr := local_r_pos n
  let u := t / (2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ))
  have hu : 1 ≤ u := (one_le_div (by positivity)).mpr ht
  have hu' : u * (2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ)) = t := div_mul_cancel₀ _ (by positivity)
  apply (local_log_bound hn ht).trans_le
  change 400 * (Aparam n : ℝ) + 2 * (u - 1) ≤ _
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 402 * (Aparam n : ℝ) * u * (16 * (512 * (Lparam n : ℝ))) := by
      have h : 400 * (Aparam n : ℝ) + 2 * (u - 1) ≤ 402 * (Aparam n : ℝ) * u := by nlinarith [ar hn]
      have hp : 0 ≤ 400 * (Aparam n : ℝ) + 2 * (u - 1) := by linarith
      gcongr
      exact local_r_le hn
    _ ≤ (2 : ℝ) ^ (-29 : ℤ) * t := by
      norm_num
      linarith [local_scale hn ht]
    _ ≤ _ := lemma_7_1_floor hn ht

theorem lemma_7_1_lll_nat (hn : 3 ≤ n) {t : ℕ}
    (ht : 2 ^ 158 * Lparam n * Aparam n ≤ t) :
    log (4 * ((t : ℝ) ^ 2 * local_r n + 1)) < (local_m1 t : ℝ) / (16 * local_r n) :=
  lemma_7_1_lll hn (by exact_mod_cast ht)

theorem lemma_7_3_error (hn : 3 ≤ n) {m b : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 16)
    (hm : 2 ^ 12 * (Lparam n : ℝ) ≤ m) : 2 * (n : ℝ) * exp (-m / (128 * b)) < 1 / 4 := by
  have hp := np hn
  have h : -m / (128 * b) ≤ -2 * (Lparam n : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [lp hn]
  rw [← exp_log (by positivity : 0 < 2 * (n : ℝ)), ← exp_add, lt_div_iff₀ (by norm_num),
    ← exp_log (by norm_num : (0 : ℝ) < 4), ← exp_add, exp_lt_one_iff]
  linarith [log_two_mul_le_Lparam hn, lr hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

theorem lemma_7_3_attachment (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    4 ≤ (2 : ℝ) ^ (-57 : ℤ) * t / (local_r n : ℝ) := by
  rw [le_div_iff₀ (local_r_pos n)]
  norm_num
  linarith [local_scale hn ht, local_r_le hn, lp hn]

theorem theorem_1_3_survival : (31 / 32 : ℝ) ^ 16 ≥ 1 / 2 := by norm_num

theorem theorem_1_3_contraction (hn : 3 ≤ n) :
    (n : ℝ) * (1 - 1 / 130 : ℝ) ^ (256 * Lparam n) < 1 :=
  contraction hn (by norm_num) (by norm_num)


theorem theorem_1_3_arrow_error (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    2 * (n : ℝ) * (exp 1 / 4) ^ (3 * (2 : ℝ) ^ (-22 : ℤ) * t) < 1 / 8 := by
  rw [rpow_def_of_pos (by positivity : 0 < exp 1 / 4), mul_assoc]
  have h : log (exp 1 / 4) * (3 * (2 : ℝ) ^ (-22 : ℤ) * t) ≤ -4 * (Lparam n : ℝ) := by
    rw [log_div (by positivity) (by norm_num), log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num,
      log_pow]
    have h1 := local_scale hn ht
    have h2 := mul_lt_mul_of_pos_right log2lo (show 0 < t by linarith [lp hn])
    norm_num
    linarith [lp hn]
  linarith [nexp hn h]

theorem theorem_1_3_linkage_error (hn : 3 ≤ n) {m τ : ℝ} (hm : 2 ^ 12 * (Lparam n : ℝ) ≤ m)
    (ht : 2 ^ 180 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ τ) :
    (n : ℝ) * exp (-m / 32) + 2 * (n : ℝ) ^ (-12 : ℤ) + 2 * exp (-τ / 256) +
      2 * (∑' j : ℕ, ((n : ℝ) * exp (-τ / 512)) ^ (j + 1)) < 1 := by
  have h : 2 ^ 180 * (Lparam n : ℝ) ≤ τ := by nlinarith [ar hn, lp hn]
  linarith [nexp hn (x := -m / 32) (by linarith [lp hn]), tiny_pow hn (k := -12) (by decide),
    small (x := -τ / 256) (by linarith [lr hn]),
    geom_small hn (x := -τ / 512) (by linarith [lp hn])]

theorem theorem_1_3_load_error (hn : 3 ≤ n) {m : ℝ} (hm : 2 ^ 12 * (Lparam n : ℝ) ≤ m) :
    0 < 1 - (n : ℝ) * exp (2 * m) * 2 ^ (-100 * m) := by
  rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc, ← exp_add]
  have h : 2 * m + log 2 * (-100 * m) ≤ -4 * (Lparam n : ℝ) := by
    linarith [mul_lt_mul_of_pos_right log2lo (show 0 < m by linarith [lp hn]), lp hn]
  linarith [nexp hn h]

/-! ## Separation of the two scales -/

private theorem log_ge_one (hn : 3 ≤ n) : 1 ≤ log n :=
  ((lt_log_iff_exp_lt (np hn)).mpr (exp_one_lt_three.trans_le (nr hn))).le

private theorem clog_upper (hx : 1 < n) : (Nat.clog 2 n : ℝ) ≤ 1 + 2 * log n := by
  have hc := Nat.clog_pos (by decide : 1 < 2) hx
  have h : (2 : ℝ) ^ (Nat.clog 2 n - 1) < n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx
  have h' := log_lt_log (by positivity) h
  rw [log_pow, Nat.cast_sub hc, Nat.cast_one] at h'
  have h1 : 1 ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hc
  nlinarith [log2lo]

theorem Lparam_log_upper (hn : 3 ≤ n) : (Lparam n : ℝ) ≤ 5 * log n := by
  unfold Lparam
  push_cast
  linarith [clog_upper (show 1 < n by omega), log_ge_one hn]

private theorem lambda_one (hn : 3 ≤ n) : 1 ≤ log (exp 1 * log n) := by
  have h := log_ge_one hn
  rw [log_mul (by positivity) (by linarith), log_exp]
  linarith [log_nonneg h]

theorem Aparam_log_upper (hn : 3 ≤ n) : (Aparam n : ℝ) ≤ 12 * log (exp 1 * log n) := by
  have h := log_ge_one hn
  have hL := Lparam_ge_four hn
  have h' := log_le_log (lp hn) (Lparam_log_upper hn)
  rw [log_mul (by norm_num) (by linarith)] at h'
  rw [log_mul (by positivity) (by linarith), log_exp]
  unfold Aparam
  push_cast
  linarith [clog_upper (show 1 < Lparam n by omega), log_nonneg h,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]

private def scaleConstant : ℝ := 2 ^ 520 * 5 ^ 6 * 12 ^ 8

private theorem scale_pos : 0 < scaleConstant := by unfold scaleConstant; positivity

theorem Tparam_log_upper (hn : 3 ≤ n) :
    (Tparam n : ℝ) ≤ (2 ^ 520 * 5 ^ 6 * 12 ^ 8 : ℝ) * (log n) ^ 6 * log (exp 1 * log n) ^ 8 := by
  rw [Tparam_eq]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ (2 : ℝ) ^ 520 * (5 * log n) ^ 6 * (12 * log (exp 1 * log n)) ^ 8 := by
      gcongr
      · exact Lparam_log_upper hn
      · exact Aparam_log_upper hn
    _ = _ := by
      generalize (2 : ℝ) ^ 520 = b
      ring

private theorem lambda_decay (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, scaleConstant * log (exp 1 * log n) ^ 12 ≤ C * log n := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlam : Tendsto (fun n : ℕ => log (exp 1 * log n)) atTop atTop :=
    tendsto_log_atTop.comp (hlog.const_mul_atTop (exp_pos 1))
  have hlim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 12).comp hlam
  have hc := scale_pos
  filter_upwards [eventually_ge_atTop 3,
    hlim.eventually_le_const (show 0 < C / (scaleConstant * exp 1) by positivity)] with n hn h
  change log (exp 1 * log n) ^ 12 * exp (-log (exp 1 * log n)) ≤ _ at h
  have hp : 0 < log n := by linarith [log_ge_one hn]
  rw [exp_neg, exp_log (by positivity), ← div_eq_mul_inv, div_le_div_iff₀
    (by positivity) (by positivity)] at h
  apply le_of_mul_le_mul_right _ (exp_pos 1)
  linarith only [h]

theorem Tparam_eventually_separated (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (Tparam n : ℝ) ≤ C * log n ^ 7 / log (exp 1 * log n) ^ 4 := by
  filter_upwards [eventually_ge_atTop 3, lambda_decay C hC] with n hn h
  have hp : 0 < log (exp 1 * log n) := by linarith [lambda_one hn]
  apply (Tparam_log_upper hn).trans
  rw [le_div_iff₀ (by positivity)]
  change scaleConstant * _ * _ * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ log n ^ 6 by positivity)]

theorem theorem_1_4_separation (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (Tparam (N ^ 2) : ℝ) ≤
      C * log ((N : ℝ) ^ 2) ^ 7 / log (exp 1 * log ((N : ℝ) ^ 2)) ^ 4 := by
  obtain ⟨N₀, h⟩ := eventually_atTop.mp (Tparam_eventually_separated C hC)
  refine ⟨N₀, fun N hN => ?_⟩
  simpa only [Nat.cast_pow] using h (N ^ 2) (hN.trans (Nat.le_self_pow (by decide) N))

theorem theorem_1_4_log_ten :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (Tparam (N ^ 2) : ℝ) ≤ log N ^ 10 := by
  obtain ⟨N₀, h⟩ := theorem_1_4_separation (1 / 128) (by norm_num)
  refine ⟨max N₀ 3, fun N hN => ?_⟩
  have h3 := (max_le_iff.mp hN).2
  have h1 := log_ge_one h3
  have hs := lambda_one (h3.trans (Nat.le_self_pow (by decide : 2 ≠ 0) N))
  rw [Nat.cast_pow] at hs
  apply (h N (max_le_iff.mp hN).1).trans
  have hpos : 0 < log ((N : ℝ) ^ 2) := by rw [log_pow]; norm_num; linarith
  apply (div_le_self (by positivity) (one_le_pow₀ hs)).trans
  rw [log_pow]
  norm_num
  linarith only [pow_le_pow_right₀ h1 (show 7 ≤ 10 by decide)]


/-! ## Intermediate estimates used to combine the probability bounds -/

theorem lemma_3_2_ball_decay (hn : 3 ≤ n) :
    (Lparam n : ℝ) * exp (-((Dparam n : ℝ) / 16 / 2 - 1) / (512 * (Lparam n : ℝ))) < log 2 := by
  have hl := lp hn
  have hd : (Dparam n : ℝ) = 2 ^ 20 * (Lparam n : ℝ) * (Aparam n : ℝ) := by unfold Dparam; push_cast; norm_num
  have h : -((Dparam n : ℝ) / 16 / 2 - 1) / (512 * (Lparam n : ℝ)) ≤ -(Aparam n : ℝ) - 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [ar hn, lr hn]
  apply lt_trans _ log2lo
  rw [← exp_log hl, ← exp_add, exp_log hl]
  apply lt_of_le_of_lt (exp_le_exp.mpr (show log (Lparam n : ℝ) + _ ≤ -1 by
    linarith [log_Lparam_le_Aparam hn]))
  rw [exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [exp_one_gt_two]

theorem lemma_3_2_early_gain (hn : 3 ≤ n) {a : ℝ} (ha : 1 ≤ a) (ha' : a < (gParam n : ℝ) * (Dparam n : ℝ) ^ 5) :
    (2 : ℝ) ^ (-16 : ℤ) / (Aparam n : ℝ) ≤ (Aparam n : ℝ) * log 2 / (((Aparam n : ℝ) + log a) * ((Aparam n : ℝ) + log (2 * a))) := by
  have hA := ap hn
  have h0 : 0 < a := by linarith
  have h1 := log_nonneg ha
  have h2 := log_nonneg (show 1 ≤ 2 * a by linarith)
  have h3 := log_le_log h0 (show a ≤ 2 * a by linarith)
  have h4 := (log_le_log (by positivity : 0 < 2 * a)
    (show 2 * a ≤ 2 * (gParam n : ℝ) * (Dparam n : ℝ) ^ 5 by linarith)).trans (log_2gD5_le_200A hn)
  rw [div_le_div_iff₀ hA (by positivity)]
  calc
    _ ≤ (2 : ℝ) ^ (-16 : ℤ) * ((201 * (Aparam n : ℝ)) * (201 * (Aparam n : ℝ))) := by gcongr <;> linarith
    _ ≤ _ := by
      norm_num
      linarith [mul_lt_mul_of_pos_right log2lo (pow_pos hA 2), sq_nonneg (Aparam n : ℝ)]

theorem lemma_3_2_price (hn : 3 ≤ n) : 32 * 2 ^ 36 * (Aparam n : ℝ) ^ 2 + 1 ≤ (Hparam n : ℝ) / 16 := by
  unfold Hparam
  push_cast
  nlinarith [ar hn]

theorem lemma_3_2_lengths (hn : 3 ≤ n) :
    2 * (Dparam n / 16) + 2 * Lparam n + 1 < Dparam n ∧
    4 * Dparam n < gParam n / 16 := by
  have hl := Lparam_ge_four hn
  have ha := Aparam_ge_three hn
  have hd : 2 ^ 20 * Lparam n ≤ Dparam n :=
    Nat.le_mul_of_pos_right _ (by omega : 0 < Aparam n)
  have hg : 128 * Dparam n ≤ gParam n := by
    unfold gParam
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < Aparam n ^ 4))
    gcongr
    omega
  omega

theorem lemma_3_5_mass :
    1 / 16 + (2 : ℝ) ^ (-20 : ℤ) + 2 ^ (-10 : ℤ) < 1 / 2 ∧
    1 / 2 < 1 - (2 : ℝ) ^ (-20 : ℤ) - 2 ^ (-10 : ℤ) ∧
    16 * (2 : ℝ) ^ (-10 : ℤ) < 1 / 8 := by norm_num

theorem lemma_4_1_final_hit (hn : 3 ≤ n) {a : ℕ} {z : ℝ} (hz : 2 ^ 32 * (Lparam n : ℝ) ≤ z) :
    (n : ℝ) ^ a * exp (-(a : ℝ) * z / 256) ≤ exp (-(a : ℝ) * z / 300) := by
  have hn' := np hn
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow]
  linarith only [mul_le_mul_of_nonneg_left (log_le_Lparam hn) (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) a),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (lp hn).le]

theorem lemma_4_1_combined (hn : 3 ≤ n) {a : ℕ} (ha : 2 ≤ a) {z : ℝ}
    (hz : 2 ^ 32 * (Lparam n : ℝ) ≤ z) :
    exp (-(a : ℝ) * z / 300) + exp (-(a : ℝ) * z / 540) ≤ exp (-(a : ℝ) * z / 600) := by
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  have h : 100000 ≤ (a : ℝ) * z := by nlinarith [lr hn]
  have h1 : exp (-(a : ℝ) * z / 300) ≤ exp (-(a : ℝ) * z / 540) :=
    exp_le_exp.mpr (by linarith)
  apply le_trans (show _ ≤ 2 * exp (-(a : ℝ) * z / 540) by linarith)
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_exp]
  linarith [log2hi]

theorem lemma_4_1_conditioning (hn : 3 ≤ n) {a : ℕ} {z : ℝ} (hz : 2 ^ 32 * (Lparam n : ℝ) ≤ z) :
    exp (-(a : ℝ) * z / 600) / 2 ^ (-z * a / 1024 - 2 * a) ≤ exp (-(a : ℝ) * z / 2048) := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_div (by positivity) (by positivity), log_exp, log_rpow (by norm_num)]
  have ha : 0 ≤ (a : ℝ) := by positivity
  have hz' : 100000 ≤ z := by linarith [lr hn]
  have h := mul_le_mul_of_nonneg_right hz' ha
  linarith [mul_le_mul_of_nonneg_left log2hi.le
    (by linarith : 0 ≤ z * a / 1024 + 2 * a)]

theorem fresh_t_closed (n : ℕ) : fresh_t n = 2 ^ 478 * Lparam n ^ 6 * Aparam n ^ 8 := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ 42)
  rw [fresh_t_exact, Tparam_eq, ← mul_assoc, ← mul_assoc, ← pow_add]

theorem fresh_moment_rate (hn : 3 ≤ n) : 2 * (fresh_J n : ℝ) / fresh_s n ≤ 1 / 4 := by
  have hf : 0 < fresh_f n := (fresh_p_pos hn).trans (fresh_p_lt_f hn)
  have hs : 0 < fresh_s n := by linarith [fresh_s_ge hn]
  have h := (div_le_iff₀ hs).mp ((fresh_p_bounds hn).1.trans (fresh_p_bounds hn).2)
  rw [div_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ hf
  linarith


theorem lemma_4_3_error (hn : 3 ≤ n) {r μ : ℝ} (hr : r ≤ n) (hμ : 2 ^ 30 * (Lparam n : ℝ) ≤ μ) :
    r * ((n : ℝ) ^ (-12 : ℤ) + (n : ℝ) ^ (-20 : ℤ) + (exp 1 / 4) ^ μ) < 1 := by
  have := np hn
  apply (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt
  rw [rpow_def_of_pos (by positivity : 0 < exp 1 / 4), mul_add, mul_add, n_mul_pow hn,
    n_mul_pow hn]
  have h : log (exp 1 / 4) * μ ≤ -4 * (Lparam n : ℝ) := by
    rw [log_div (by positivity) (by norm_num), log_exp,
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [lp hn, mul_lt_mul_of_pos_right log2lo (show 0 < μ by linarith [lp hn])]
  linarith [nexp hn h, tiny_pow hn (k := 1 + -12) (by decide),
    tiny_pow hn (k := 1 + -20) (by decide)]

theorem theorem_1_2_thresholds (hn : 3 ≤ n) {τ k : ℝ} (ht : (Tparam n : ℝ) ≤ τ) (hk : k ≤ τ / 65536) :
    2 ^ 32 * (Lparam n : ℝ) ≤ τ / 144 ∧ 256 * (Lparam n : ℝ) ≤ τ / 12 ∧ 32 * (k - 1) ≤ τ / 2048 ∧
    (Tparam n : ℝ) / 2 ^ 40 ≤ τ / 65536 ∧ (Tparam n : ℝ) / 2 ^ 40 ≤ τ / (288 * 1024) := by
  have := T_large hn
  have := lp hn
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem lemma_7_1_scales (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    2 ^ 32 * (Lparam n : ℝ) ≤ (2 : ℝ) ^ (-45 : ℤ) * t ∧
    2 * 2 ^ (-70 : ℤ) * t ≤ (2 : ℝ) ^ (-55 : ℤ) * t ∧
    1 + 2 ^ 31 * (local_r n : ℝ) ≤ 2 * 2 ^ (-70 : ℤ) * t ∧
    8 * (local_r n : ℝ) ≤ 2 ^ (-70 : ℤ) * t := by
  have h := local_scale hn ht
  have h' := local_r_le hn
  have hl := lr hn
  norm_num
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem lemma_7_1_helper (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    t / ((local_m1 t : ℝ) / (4 * local_r n)) ≤ 2 ^ 31 * (local_r n : ℝ) := by
  have h := lemma_7_1_floor hn ht
  have hr := local_r_pos n
  have hm : 0 < (local_m1 t : ℝ) := by
    norm_num at h
    linarith [local_scale hn ht, lp hn]
  rw [div_div_eq_mul_div, div_le_iff₀ hm]
  norm_num at h
  linarith [mul_le_mul_of_nonneg_right h hr.le]

theorem theorem_1_3_floor (hn : 3 ≤ n) {τ : ℝ} (ht : 2 ^ 160 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ τ) :
    2 ^ 158 * Lparam n * Aparam n ≤ ⌊τ - 1⌋₊ := by
  apply Nat.le_floor
  push_cast
  nlinarith [lr hn, ar hn]

theorem theorem_1_3_deficit (hn : 3 ≤ n) {t : ℝ} (ht : 2 ^ 158 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ t) :
    t / 17 ≤ (⌊t / 8⌋₊ : ℝ) - 6 * (2 : ℝ) ^ (-22 : ℤ) * t ∧
    6 * (2 : ℝ) ^ (-22 : ℤ) * t ≤ t / 17 / 16 := by
  have h := Nat.lt_floor_add_one (t / 8)
  have hl := lr hn
  have h' := local_scale hn ht
  norm_num
  constructor <;> linarith

theorem theorem_1_3_omitted (hn : 3 ≤ n) {u α : ℝ} (ha : 2 ≤ α)
    (hu : u ≤ (local_r n : ℝ) * α) :
    6 * (u + 2) + 2 * (local_r n : ℝ) * α + u / 14 < 12 * (local_r n : ℝ) * α := by
  have h : 4 ≤ (local_r n : ℝ) := by unfold local_r; push_cast; linarith [lr hn]
  nlinarith

theorem theorem_1_3_linkage_thresholds (hn : 3 ≤ n) {τ k Λ : ℝ}
    (ht : 2 ^ 180 * (Lparam n : ℝ) * (Aparam n : ℝ) ≤ τ) (hk : k ≤ τ / 2 ^ 36) (hk' : 0 ≤ k) (hΛ : Λ ≤ 128) :
    let t := ⌊τ / 2 ^ 14⌋₊
    32 * (k - 1) < τ / 2 ^ 21 ∧ 2 ^ 158 * Lparam n * Aparam n ≤ t ∧
      (t : ℝ) ≤ τ / 2 ^ 13 ∧ 4 * Λ * k ≤ (t : ℝ) / 1024 := by
  have h : 2 ^ 180 * (Lparam n : ℝ) ≤ τ := by nlinarith [ar hn, lp hn]
  have hl := lr hn
  have h0 : 0 ≤ τ / 2 ^ 14 := by linarith
  refine ⟨by linarith, Nat.le_floor ?_, ?_, ?_⟩
  · push_cast
    nlinarith [ar hn]
  · linarith [Nat.floor_le h0]
  · linarith [Nat.lt_floor_add_one (τ / 2 ^ 14), mul_le_mul_of_nonneg_right hΛ hk']

end
end PolylogToughness

