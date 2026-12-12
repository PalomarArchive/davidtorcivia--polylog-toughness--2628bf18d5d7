module

public import PolylogToughness.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace PolylogToughness
open SimpleGraph Finset
open scoped Classical

variable {W : Type*} [Fintype W] {n : ℕ} {G : SimpleGraph W}

def IsGood (n : ℕ) (G : SimpleGraph W) : Prop :=
  Fintype.card W ≤ n ∧ ∀ S U V : Finset W, S ∪ U ∪ V = univ →
    Disjoint S U → Disjoint S V → Disjoint U V → U.Nonempty → V.Nonempty →
    (∀ u ∈ U, ∀ v ∈ V, ¬ G.Adj u v) →
    let a := min U.card V.card
    (S.card : ℝ) > gParam n + (a : ℝ) * (Fpot n (Fintype.card W) - Fpot n a) / 64

def IsLocal (n : ℕ) (G : SimpleGraph W) : Prop :=
  IsGood n G ∧ (indepNum G : ℝ) < (Fintype.card W : ℝ) / (32 * gParam n)

def IsUsableForIncidence (n : ℕ) (G : SimpleGraph W) : Prop :=
  IsGood n G ∧ ∀ v, gParam n < deg G v

/-! ### Potential estimates -/

private lemma L4 (hn : 3 ≤ n) : 4 ≤ Lparam n := by
  have h : 1 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 hn
  unfold Lparam
  omega

private lemma A3 (hn : 3 ≤ n) : 3 ≤ Aparam n := by
  have h : 1 < Nat.clog 2 (Lparam n) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by have := L4 hn; omega)
  unfold Aparam
  omega

private lemma Lp (n : ℕ) : (0 : ℝ) < Lparam n := by unfold Lparam; positivity
private lemma Ap (n : ℕ) : (0 : ℝ) < Aparam n := by unfold Aparam; positivity
private lemma Dp (n : ℕ) : (0 : ℝ) < Dparam n := by
  unfold Dparam
  push_cast
  have := Lp n
  have := Ap n
  positivity

private lemma gp (n : ℕ) : (0 : ℝ) < gParam n := by
  unfold gParam
  push_cast
  have := Lp n
  have := Dp n
  have := Ap n
  positivity

private lemma log2lo : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma log2hi : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma log_clog {m : ℕ} (hm : 0 < m) : Real.log m ≤ (Nat.clog 2 m : ℝ) := by
  have h : (m : ℝ) ≤ 2 ^ Nat.clog 2 m := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  apply (Real.log_le_log (by positivity) h).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) log2hi

private lemma logL (n : ℕ) : Real.log (Lparam n) ≤ Aparam n := by
  have h := log_clog (m := Lparam n) (by unfold Lparam; omega)
  unfold Aparam
  push_cast
  linarith

private lemma logN (hn : 3 ≤ n) : Real.log n ≤ Lparam n := by
  have h := log_clog (m := n) (by omega)
  unfold Lparam
  push_cast
  linarith

private lemma logThreshold (hn : 3 ≤ n) :
    Real.log (2 * (gParam n : ℝ) * (Dparam n : ℝ) ^ 5) ≤ 160 * Aparam n := by
  have hL := Lp n
  have hA := Ap n
  have ha : (3 : ℝ) ≤ Aparam n := by exact_mod_cast A3 hn
  have hd := Dp n
  have hg := gp n
  have hl := logL n
  have ht := Real.log_le_sub_one_of_pos hA
  have hD : Real.log (Dparam n) ≤ 9 * Aparam n := by
    unfold Dparam
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    push_cast
    linarith [log2hi]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow]
  unfold gParam
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith [log2hi]

variable {x a b z : ℝ}

private noncomputable def slopeF (n : ℕ) (a b : ℝ) :=
  1 / (Lparam n : ℝ) + (Aparam n : ℝ) /
    (((Aparam n : ℝ) + Real.log a) * (Aparam n + Real.log b))

private lemma diffF (n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Fpot n b - Fpot n a = (Real.log b - Real.log a) * slopeF n a b := by
  have := Ap n
  have := Lp n
  have := Real.log_nonneg ha
  have := Real.log_nonneg hb
  unfold Fpot slopeF
  field_simp
  ring

private lemma slopeMono (n : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
    slopeF n a x ≤ slopeF n a b := by
  have := Ap n
  have := Real.log_nonneg ha
  have := Real.log_nonneg (ha.trans hab)
  unfold slopeF
  refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  gcongr
  linarith

/-- Concavity in log coordinates, expressed by comparing secants from the same left end. -/
theorem Fpot_log_concave (n : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
    (Real.log b - Real.log a) * (Fpot n x - Fpot n a) ≤
    (Real.log x - Real.log a) * (Fpot n b - Fpot n a) := by
  rw [diffF n ha (ha.trans (hab.trans hbx)), diffF n ha (ha.trans hab),
    ← mul_assoc, ← mul_assoc, mul_comm (Real.log b - _)]
  apply mul_le_mul_of_nonneg_left (slopeMono n ha hab hbx)
  exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (hab.trans hbx)))
    (sub_nonneg.mpr (Real.log_le_log (by linarith) hab))

theorem Fpot_diff_ge_log_div_L (n : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (b / a) / Lparam n ≤ Fpot n b - Fpot n a := by
  have h := Real.log_le_log (by linarith) hab
  have := Ap n
  have := Real.log_nonneg ha
  have := Real.log_nonneg (ha.trans hab)
  rw [Real.log_div (by linarith) (by linarith), diffF n ha (ha.trans hab), div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  unfold slopeF
  exact le_add_of_nonneg_right (by positivity)

theorem Fpot_strictMono (n : ℕ) : StrictMonoOn (Fpot n) (Set.Ici 1) := by
  intro a ha b _ hab
  change 1 ≤ a at ha
  have h := Real.log_pos ((one_lt_div (by linarith : 0 < a)).2 hab)
  exact sub_pos.mp ((div_pos h (Lp n)).trans_le (Fpot_diff_ge_log_div_L n ha hab.le))

private lemma monoF (n : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : Fpot n a ≤ Fpot n b :=
  (Fpot_strictMono n).monotoneOn ha (ha.trans hab) hab

theorem Fpot_ge_one (n : ℕ) (hx : 1 ≤ x) : 1 ≤ Fpot n x := by
  have h := monoF n le_rfl hx
  rwa [show Fpot n 1 = 1 by simp [Fpot, (Ap n).ne']; norm_num] at h

theorem Fpot_le_three (hn : 3 ≤ n) (hx : 1 ≤ x) (hxn : x ≤ n) : Fpot n x ≤ 3 := by
  have := Ap n
  have := Real.log_nonneg hx
  have h := (Real.log_le_log (by linarith) hxn).trans (logN hn)
  unfold Fpot
  have h' := (div_le_one (Lp n)).2 h
  exact (sub_le_self _ (by positivity)).trans (by linarith)

theorem x_mul_Fpot_lipschitz (hn : 3 ≤ n) (hx : 1 ≤ x) (hz : 0 ≤ z) (hu : x + z ≤ n) :
    (x + z) * Fpot n (x + z) ≤ x * Fpot n x + 4 * z := by
  have hx' : 0 < x := by linarith
  have h : x ≤ x + z := by linarith
  have hv := hx.trans h
  have hA : (3 : ℝ) ≤ Aparam n := by exact_mod_cast A3 hn
  have hL : (4 : ℝ) ≤ Lparam n := by exact_mod_cast L4 hn
  have hl := Real.log_nonneg hx
  have hs : slopeF n x (x+z) ≤ 1 := by
    apply (slopeMono n hx le_rfl h).trans
    unfold slopeF
    have h1 : 1 / (Lparam n : ℝ) ≤ 1/2 := (div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by linarith))
    have h2 : (Aparam n : ℝ) / ((Aparam n + Real.log x) * (Aparam n + Real.log x)) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (x+z)/x by positivity)
  rw [Real.log_div (by positivity) hx'.ne'] at hlog
  have hdiff : Fpot n (x+z) - Fpot n x ≤ z/x := by
    rw [diffF n hx hv]
    apply (mul_le_of_le_one_right (sub_nonneg.mpr (Real.log_le_log hx' h)) hs).trans
    apply hlog.trans
    field_simp
    linarith
  nlinarith [(le_div_iff₀ hx').mp hdiff, mul_le_mul_of_nonneg_left (Fpot_le_three hn hv hu) hz]

theorem Fpot_early_diff_ge (hn : 3 ≤ n) (ha : 1 ≤ a)
    (ht : a < (gParam n : ℝ) * (Dparam n : ℝ) ^ 5) (hab : 2 * a ≤ b) :
    (2 : ℝ) ^ (-16 : ℤ) / Aparam n ≤ Fpot n b - Fpot n a := by
  have ha' : 0 < a := by linarith
  have h2 : 1 ≤ 2*a := by linarith
  have hA := Ap n
  have hL := Lp n
  have hl := Real.log_nonneg ha
  have hl' := Real.log_nonneg h2
  have hu := (Real.log_le_log (by positivity : 0 < 2*a)
    (show 2*a ≤ 2 * (gParam n : ℝ) * (Dparam n : ℝ)^5 by linarith)).trans (logThreshold hn)
  have hm := Real.log_le_log ha' (show a ≤ 2*a by linarith)
  apply le_trans _ (sub_le_sub (monoF n h2 hab) (le_refl (Fpot n a)))
  rw [diffF n ha h2]
  have hd : (1 : ℝ)/2 ≤ Real.log (2*a) - Real.log a := by
    rw [Real.log_mul (by norm_num) ha'.ne']
    linarith [log2lo]
  calc
    _ ≤ 1/2 * ((Aparam n : ℝ) / ((161*Aparam n) * (161*Aparam n))) := by
      norm_num
      field_simp
      linarith
    _ ≤ _ := by
      unfold slopeF
      apply mul_le_mul hd _ (by positivity) (by linarith)
      apply le_add_of_nonneg_of_le (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr <;> linarith

/-! ### Moving a violating partition into the original vertex set -/

private structure Cut (G : SimpleGraph W) (T S U V : Finset W) : Prop where
  cover : S ∪ U ∪ V = T
  su : Disjoint S U
  sv : Disjoint S V
  uv : Disjoint U V
  left : U.Nonempty
  right : V.Nonempty
  anti : ∀ u ∈ U, ∀ v ∈ V, ¬ G.Adj u v

variable {T S U V : Finset W}

omit [Fintype W] in
private lemma Cut.size (h : Cut G T S U V) : S.card + U.card + V.card = T.card := by
  rw [← h.cover, card_union_of_disjoint (disjoint_union_left.mpr ⟨h.sv,h.uv⟩),
    card_union_of_disjoint h.su]

omit [Fintype W] in
private lemma Cut.flip (h : Cut G T S U V) : Cut G T S V U :=
  ⟨by rw [union_right_comm, h.cover], h.sv, h.su, h.uv.symm, h.right, h.left,
   fun v hv u hu e => h.anti u hu v hv e.symm⟩

omit [Fintype W] in
private lemma badCut (hT : T.card ≤ n) (h : ¬ IsGood n (induceFinset G T)) :
    ∃ S U V, Cut G T S U V ∧ U.card ≤ V.card ∧
      (S.card : ℝ) ≤ gParam n + U.card * (Fpot n T.card - Fpot n U.card) / 64 := by
  unfold IsGood at h
  rw [Fintype.card_coe] at h
  rw [and_iff_right hT] at h
  dsimp only at h
  push Not at h
  obtain ⟨S,U,V,hc,hs,ht,hu,hn,hm,ha,hb⟩ := h
  let f := Function.Embedding.subtype (· ∈ T)
  have c : Cut G T (S.map f) (U.map f) (V.map f) := by
    refine ⟨?_, (disjoint_map f).2 hs, (disjoint_map f).2 ht, (disjoint_map f).2 hu,
      hn.map, hm.map, ?_⟩
    · rw [← map_union, ← map_union]
      have he : S ∪ U ∪ V = (univ : Finset T) := by
        ext x
        have := congrArg (fun R : Finset T => x ∈ R) hc
        simpa only [mem_union, mem_univ, eq_iff_iff] using this
      rw [he]
      exact attach_map_val
    · intro u h₁ v h₂
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h₁
      obtain ⟨z,hz,rfl⟩ := mem_map.mp h₂
      exact ha x hx z hz
  rcases le_total U.card V.card with he|he
  · exact ⟨_,_,_,c,by simpa using he, by simpa [min_eq_left he] using hb⟩
  · exact ⟨_,_,_,c.flip,by simpa using he, by simpa [min_eq_right he] using hb⟩

omit [Fintype W] in
private lemma singleIndep (G : SimpleGraph W) (v : W) : IsIndepSet G {v} := by
  intro x hx z hz h
  simp only [mem_coe, mem_singleton] at hx hz
  exact (h (hx.trans hz.symm)).elim

private lemma goodDegree (h : IsGood n G) (hs : 16 * gParam n < Fintype.card W) (v : W) :
    gParam n < deg G v := by
  by_contra! hle
  let S := openNbr G v
  change S.card ≤ gParam n at hle
  have hv : v ∉ S := by simp [S,openNbr]
  have hd := disjoint_singleton_right.mpr hv
  let R := univ \ (S ∪ {v})
  have hR : R.Nonempty := by
    have hg : 0 < gParam n := by exact_mod_cast gp n
    unfold R
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ,
      card_union_of_disjoint hd, card_singleton]
    omega
  have hr : Disjoint (S ∪ {v}) R := disjoint_sdiff_self_right
  obtain ⟨hr₁,hr₂⟩ := disjoint_union_left.mp hr
  have he := h.2 S {v} R (union_sdiff_of_subset (subset_univ _)) hd hr₁ hr₂
    (singleton_nonempty _) hR (by
      intro u hu z hz e
      obtain rfl := mem_singleton.mp hu
      exact (mem_sdiff.mp hz).2 (mem_union_left _ (show z ∈ S by simp [S,openNbr,e])))
  rw [card_singleton, min_eq_left (show 1 ≤ R.card from hR.card_pos)] at he
  push_cast at he
  have hn : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast (show 1 ≤ Fintype.card W by omega)
  have hle' : (S.card : ℝ) ≤ gParam n := by exact_mod_cast hle
  linarith [monoF n le_rfl hn]

theorem IsLocal.min_deg_gt_g (h : IsLocal n G) :
    (∀ v, gParam n < deg G v) ∧ 32 * gParam n < Fintype.card W := by
  have hh := (lt_div_iff₀ (mul_pos (by norm_num) (gp n))).mp h.2
  have hp : (0 : ℝ) < Fintype.card W := (by positivity : (0 : ℝ) ≤
    (indepNum G : ℝ) * (32 * gParam n)).trans_lt hh
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by exact_mod_cast hp)
  have ha : 1 ≤ indepNum G := by simpa using (singleIndep G v).card_le_indepNum
  have h' : (32 : ℝ) * gParam n < Fintype.card W :=
    lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha)) hh
  have hs : 32 * gParam n < Fintype.card W := by exact_mod_cast h'
  exact ⟨goodDegree h.1 (by omega),hs⟩

private lemma minPart (P : Finset W → Prop) (h : P univ) :
    ∃ T, P T ∧ ∀ U, U.card < T.card → ¬ P U := by
  obtain ⟨T,hT,ht⟩ := exists_min_image (univ.filter P) card ⟨univ,by simp [h]⟩
  exact ⟨T,(mem_filter.mp hT).2,fun U hu hU => hu.not_ge (ht U (by simp [hU]))⟩

omit [Fintype W] in
private lemma unionIndependent (h : IsIndepSet G U) (k : IsIndepSet G V)
    (ha : ∀ u ∈ U, ∀ v ∈ V, ¬ G.Adj u v) : IsIndepSet G (U ∪ V) := by
  intro u hu v hv hne
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact h hu hv hne
  · exact ha _ hu _ hv
  · exact fun e => ha _ hv _ hu e.symm
  · exact k hu hv hne

/-- The split accounting is written as a minimal counterexample to the leaf bound. -/
theorem lemma_3_1_local (hn : 3 ≤ n) (hN : Fintype.card W ≤ n)
    (hα : Kparam n * indepNum G < Fintype.card W) :
    ∃ T : Finset W, T.Nonempty ∧ IsLocal n (induceFinset G T) := by
  let P := fun T : Finset W => T.Nonempty ∧ ∀ I ⊆ T, IsIndepSet G I →
    33 * (gParam n : ℝ) * I.card - gParam n + T.card * Fpot n T.card / 64 < T.card
  have hgp := gp n
  have hstart : P univ := by
    have hpos : 0 < Fintype.card W := Nat.zero_le _ |>.trans_lt hα
    refine ⟨card_pos.mp (by simpa), fun I _ hI => ?_⟩
    have hi := (Nat.mul_le_mul_left (Kparam n) hI.card_le_indepNum).trans_lt hα
    unfold Kparam at hi
    have hi' : 256 * (gParam n : ℝ) * I.card < Fintype.card W := by exact_mod_cast hi
    rw [card_univ]
    have h3 := Fpot_le_three hn (x := Fintype.card W) (by exact_mod_cast hpos)
      (by exact_mod_cast hN)
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card W))]
  obtain ⟨T,⟨hT,ht⟩,hm⟩ := minPart P hstart
  have htn := (card_le_univ T).trans hN
  have h1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
  refine ⟨T,hT,?_,?_⟩
  · by_contra h
    obtain ⟨S,U,V,c,_,hb⟩ := badCut htn h
    have hs := c.size
    have hu := c.left.card_pos
    have hv := c.right.card_pos
    have step (R : Finset W) (hr : R.Nonempty) (hl : R.card < T.card) :
        ∃ I ⊆ R, IsIndepSet G I ∧
          (R.card : ℝ) ≤ 33 * (gParam n : ℝ) * I.card - gParam n + R.card * Fpot n R.card / 64 := by
      have hh := hm R hl
      unfold P at hh
      rw [and_iff_right hr] at hh
      push Not at hh
      exact hh
    obtain ⟨I,hi,hI,hi'⟩ := step U c.left (by omega)
    obtain ⟨J,hj,hJ,hj'⟩ := step V c.right (by omega)
    have H := ht (I ∪ J) (by
      rw [← c.cover]
      exact union_subset_union (hi.trans subset_union_right) hj)
      (unionIndependent hI hJ (fun u h₁ v h₂ => c.anti u (hi h₁) v (hj h₂)))
    rw [card_union_of_disjoint ((c.uv.mono_left hi).mono_right hj), Nat.cast_add] at H
    have hv' := monoF n (a := V.card) (b := T.card) (by exact_mod_cast hv)
      (by exact_mod_cast (show V.card ≤ T.card by omega))
    have hs' : (S.card : ℝ) + U.card + V.card = T.card := by exact_mod_cast hs
    have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card)
      (show 0 ≤ Fpot n T.card by linarith [Fpot_ge_one n h1])
    linarith [congrArg (· * Fpot n T.card) hs',
      mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (α := ℝ) V.card)]
  · obtain ⟨I,hI⟩ := exists_isNIndepSet_indepNum (G := induceFinset G T)
    let f := Function.Embedding.subtype (· ∈ T)
    have hi : I.map f ⊆ T := by
      intro u hu
      obtain ⟨x,_,rfl⟩ := mem_map.mp hu
      exact x.property
    have hi' : IsIndepSet G (I.map f) := by
      intro u hu v hv hne
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
      exact hI.isIndepSet hx hz (fun e => hne (congrArg f e))
    have h := ht _ hi hi'
    rw [card_map,hI.card_eq] at h
    obtain ⟨v,hv⟩ := hT
    have hp : 1 ≤ indepNum (induceFinset G T) := by
      simpa using (singleIndep (induceFinset G T) ⟨v,hv⟩).card_le_indepNum
    have hp' : (1 : ℝ) ≤ (induceFinset G T).indepNum := by exact_mod_cast hp
    rw [Fintype.card_coe, lt_div_iff₀ (by positivity)]
    unfold indepNum
    nlinarith [Fpot_ge_one n h1]

/-! ### Edge accounting for the second extraction -/

private noncomputable def inside (G : SimpleGraph W) (T : Finset W) :=
  G.edgeFinset.filter (fun e => e.toFinset ⊆ T)

private lemma inside_bound (G : SimpleGraph W) (T : Finset W) :
    (inside G T).card ≤ T.card * T.card := by
  let f := fun p : W × W => s(p.1,p.2)
  have h : inside G T ⊆ (T ×ˢ T).image f := by
    rintro ⟨x,y⟩ he
    have hh := (mem_filter.mp he).2
    simp only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff] at hh
    exact mem_image.mpr ⟨(x,y),mem_product.mpr hh,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (card_product _ _).le)

private lemma edge_split (c : Cut G T S U V) :
    (inside G T).card ≤ (inside G (S ∪ U)).card + (inside G (S ∪ V)).card ∧
    (inside G T).card ≤ U.card * (S ∪ U).card + (inside G (S ∪ V)).card := by
  let B := (U ×ˢ (S ∪ U)).image (fun p => s(p.1,p.2))
  have hh : inside G T ⊆ (inside G (S ∪ U) ∩ B) ∪ inside G (S ∪ V) := by
    rintro ⟨x,y⟩ he
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    have e : G.Adj x y := mem_edgeFinset.mp ha
    rw [← c.cover] at hb
    simp only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, mem_union] at hb
    by_cases h : x ∈ U
    · have hy : y ∈ S ∪ U := mem_union.mpr (hb.2.resolve_right (fun hy => c.anti x h y hy e))
      exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨ha, by
        rw [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_union_right _ h,hy⟩⟩,
        mem_image.mpr ⟨(x,y),mem_product.mpr ⟨h,hy⟩,rfl⟩⟩)
    by_cases k : y ∈ U
    · have hx : x ∈ S ∪ U := mem_union.mpr (hb.1.resolve_right (fun hx => c.anti y k x hx e.symm))
      exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨ha, by
        rw [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
        exact ⟨hx,mem_union_right _ k⟩⟩,
        mem_image.mpr ⟨(y,x),mem_product.mpr ⟨k,hx⟩,Sym2.eq_swap⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ha,by
      simp only [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff, mem_union]
      tauto⟩)
  have H := (card_le_card hh).trans (card_union_le _ _)
  exact ⟨H.trans (Nat.add_le_add_right (card_le_card inter_subset_left) _),
    H.trans (Nat.add_le_add_right ((card_le_card inter_subset_right).trans
      (card_image_le.trans (card_product _ _).le)) _)⟩

private lemma shiftedPotential (hn : 3 ≤ n) {m g s : ℝ} (hm : m ≤ n)
    (hg : 0 < g) (hmg : 16*g < m) (ha : 1 ≤ a) (ham : 2*a ≤ m)
    (hs : s ≤ g + a*(Fpot n m - Fpot n a)/64) (h1 : 1 ≤ s + a - g)
    (h2 : s + a ≤ m) :
    (s+a-g)*Fpot n (s+a-g) ≤ a*Fpot n (m-g) := by
  have hw : a ≤ m-g := by linarith
  have hm' : 0 < m := by linarith
  have ha' : 0 < a := by linarith
  have hw' : 0 < m-g := by linarith
  have hlog : Real.log m - Real.log a ≤ 2 * (Real.log (m-g) - Real.log a) := by
    have hsq : m*a ≤ (m-g)^2 := by nlinarith
    have h := Real.log_le_log (by positivity) hsq
    rw [Real.log_mul hm'.ne' ha'.ne', Real.log_pow] at h
    push_cast at h
    linarith
  have hgap : Fpot n m - Fpot n a ≤ 2 * (Fpot n (m-g) - Fpot n a) := by
    have hpos := sub_pos.mpr (Real.log_lt_log ha' (by linarith : a < m))
    apply le_of_mul_le_mul_left _ hpos
    have h := Fpot_log_concave n ha hw (by linarith : m-g ≤ m)
    have h0 := sub_nonneg.mpr (monoF n ha (show a ≤ m by linarith))
    linarith [mul_le_mul_of_nonneg_right hlog h0]
  rcases le_total (s+a-g) a with h|h
  · exact mul_le_mul h (monoF n h1 (by linarith)) (by linarith [Fpot_ge_one n h1])
      ha'.le
  have hl := x_mul_Fpot_lipschitz hn ha (by linarith : 0 ≤ s-g) (by linarith)
  rw [show a + (s-g) = s+a-g by ring] at hl
  linarith [mul_le_mul_of_nonneg_left hgap ha'.le,
    mul_le_mul_of_nonneg_left (monoF n ha hw) ha'.le]

private noncomputable def quota (n : ℕ) (m : ℝ) :=
  32 * (gParam n : ℝ) * ((m - gParam n) * Fpot n (m - gParam n))

/-- Minimize the order subject to the shifted edge threshold. The elementary
edge bound by the square of the order gives order greater than `16g`, which
suffices for the comparison in `shiftedPotential`. -/
theorem lemma_3_1_incidence (hn : 3 ≤ n) (hN : Fintype.card W ≤ n)
    (he : Kparam n * Fintype.card W < edgeCount G) :
    ∃ T : Finset W, T.Nonempty ∧ IsUsableForIncidence n (induceFinset G T) := by
  let P := fun T : Finset W => 2 * gParam n < T.card ∧ quota n T.card < (inside G T).card
  have hg := gp n
  have hg' : 0 < gParam n := by exact_mod_cast hg
  have hstart : P univ := by
    have hu : (inside G univ).card = edgeCount G := by
      simp [inside,edgeCount,edgeFinset_card,Nat.card_eq_fintype_card]
    have hb := inside_bound G univ
    rw [card_univ,hu] at hb
    unfold Kparam at he
    have hl := Nat.lt_of_mul_lt_mul_right (he.trans_le hb)
    have hw : 1 ≤ (Fintype.card W : ℝ) - gParam n := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + gParam n ≤ Fintype.card W by omega)
    have h3 := Fpot_le_three hn hw (by
      have hh : (Fintype.card W : ℝ) ≤ n := by exact_mod_cast hN
      linarith)
    have hr : 256 * (gParam n : ℝ) * Fintype.card W < edgeCount G := by exact_mod_cast he
    unfold P quota
    rw [card_univ,hu]
    refine ⟨by omega,lt_of_le_of_lt ?_ hr⟩
    have ht := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ Fintype.card W - (gParam n : ℝ)
      by linarith)
    nlinarith [mul_le_mul_of_nonneg_left ht hg.le]
  obtain ⟨T,⟨ht,hq⟩,hmin⟩ := minPart P hstart
  have h1 : 1 ≤ (T.card : ℝ) - gParam n := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1 + gParam n ≤ T.card by omega)
  have h16 : 16 * gParam n < T.card := by
    have hh : ((inside G T).card : ℝ) ≤ T.card * (T.card : ℝ) := by
      exact_mod_cast inside_bound G T
    have hs := Fpot_ge_one n h1
    have hx : 2 * (gParam n : ℝ) < T.card := by exact_mod_cast ht
    have hp : 0 < (T.card : ℝ) := by linarith
    suffices h : 16 * (gParam n : ℝ) < T.card by exact_mod_cast h
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold quota at hq
    have hb := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ T.card - (gParam n : ℝ) by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hb hg.le]
  have htn := (card_le_univ T).trans hN
  have hgood : IsGood n (induceFinset G T) := by
    by_contra h
    obtain ⟨S,U,V,c,huv,hbad⟩ := badCut htn h
    have hs := c.size
    have hu := c.left.card_pos
    have hv := c.right.card_pos
    have hsu := card_union_of_disjoint c.su
    have hsv := card_union_of_disjoint c.sv
    have hm (R : Finset W) (hl : R.card < T.card) (hr : 2*gParam n < R.card) :
        ((inside G R).card : ℝ) ≤ quota n R.card :=
      le_of_not_gt fun e => hmin R hl ⟨hr,e⟩
    have h2 := hm (S ∪ V) (by omega) (by omega)
    have hsv' : ((S ∪ V).card : ℝ) = T.card - (U.card : ℝ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show (S ∪ V).card + U.card = T.card by omega)
    have h2' : ((inside G (S ∪ V)).card : ℝ) ≤
        32*gParam n * (((T.card : ℝ)-U.card-gParam n) * Fpot n (T.card - (gParam n : ℝ))) := by
      unfold quota at h2
      rw [hsv'] at h2
      have hp : 1 ≤ (T.card : ℝ)-U.card-gParam n := by
        rw [le_sub_iff_add_le,le_sub_iff_add_le]
        exact_mod_cast (show 1 + gParam n + U.card ≤ T.card by omega)
      exact h2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (monoF n hp (by linarith)) (by linarith)) (by positivity))
    suffices hh : ((inside G T).card : ℝ) ≤
        32*gParam n * ((U.card : ℝ) * Fpot n (T.card - (gParam n : ℝ))) +
          (inside G (S ∪ V)).card by
      unfold quota at hq
      linarith
    obtain ⟨e₁,e₂⟩ := edge_split c
    rcases le_or_gt (S ∪ U).card (2*gParam n) with hsmall|hlarge
    · have h : ((inside G T).card : ℝ) ≤ (U.card : ℝ) * (2*gParam n) +
          (inside G (S ∪ V)).card := by
        exact_mod_cast e₂.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsmall) _)
      have hh := mul_le_mul_of_nonneg_left (Fpot_ge_one n h1)
        (show (0 : ℝ) ≤ (gParam n : ℝ)*U.card by positivity)
      nlinarith
    · have hq₁ := hm (S ∪ U) (by omega) hlarge
      have hshift := shiftedPotential hn (m := T.card) (a := U.card) (s := S.card)
        (by exact_mod_cast htn) hg (by exact_mod_cast h16) (by exact_mod_cast hu)
        (by exact_mod_cast (show 2 * U.card ≤ T.card by omega)) hbad
        (by rw [le_sub_iff_add_le]; exact_mod_cast (show 1 + gParam n ≤ S.card + U.card by omega))
        (by exact_mod_cast (show S.card + U.card ≤ T.card by omega))
      unfold quota at hq₁
      rw [hsu,Nat.cast_add] at hq₁
      exact le_trans (by exact_mod_cast e₁ :
        ((inside G T).card : ℝ) ≤ ((inside G (S ∪ U)).card : ℝ) + (inside G (S ∪ V)).card)
        (add_le_add (hq₁.trans (mul_le_mul_of_nonneg_left hshift (by positivity))) le_rfl)
  exact ⟨T,card_pos.mp (by omega),hgood,goodDegree hgood (by rw [Fintype.card_coe]; exact h16)⟩

/-! ### Prices and the two omitted sets -/

private lemma Dlarge (hn : 3 ≤ n) : 1048576 * Lparam n ≤ Dparam n := by
  have := A3 hn
  unfold Dparam
  exact Nat.le_mul_of_pos_right _ (by omega)

private lemma gLarge (n : ℕ) : 1024 * Dparam n ≤ gParam n := by
  have hl : 1 ≤ Lparam n := by unfold Lparam; omega
  have ha : 1 ≤ Aparam n := by unfold Aparam; omega
  unfold gParam
  apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < Aparam n ^ 4 by positivity))
  exact Nat.mul_le_mul_right _ (by omega)

private lemma g16 (n : ℕ) : gParam n / 16 * 16 = gParam n := by
  apply Nat.div_mul_cancel
  unfold gParam
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _

variable {y : W → ℝ}

omit [Fintype W] in
private lemma selectHigh (y : W → ℝ) (S : Finset W) (k : ℕ) :
    ∃ B ⊆ S, B.card = min k S.card ∧ ∀ v ∈ S, v ∉ B → ∀ u ∈ B, y v ≤ y u := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; exact ⟨∅,by simp⟩
    obtain ⟨u,hu,hm⟩ := exists_max_image S y h
    obtain ⟨B,hb,hc,hp⟩ := ih (S.erase u)
    refine ⟨insert u B,insert_subset hu (hb.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem (fun he => (mem_erase.mp (hb he)).1 rfl),hc,
        card_erase_of_mem hu]
      have := h.card_pos
      omega
    · intro v hv hne x hx
      simp only [mem_insert, not_or] at hne
      rcases mem_insert.mp hx with rfl|hx
      · exact hm _ hv
      · exact hp v (mem_erase.mpr ⟨hne.1,hv⟩) hne.2 _ hx

omit [Fintype W] in
private lemma sumMono (hy : ∀ v, 0 ≤ y v) (h : S ⊆ T) :
    ∑ v ∈ S, y v ≤ ∑ v ∈ T, y v :=
  sum_le_sum_of_subset_of_nonneg h fun v _ _ => hy v

omit [Fintype W] in
private lemma sumCover (hy : ∀ v, 0 ≤ y v) (h : S ⊆ U ∪ V) :
    ∑ v ∈ S, y v ≤ (∑ v ∈ U, y v) + ∑ v ∈ V, y v := by
  rw [← sum_union_inter]
  exact (sumMono hy h).trans (le_add_of_nonneg_right (sum_nonneg fun v _ => hy v))

private lemma topBound (y : W → ℝ) (h : S.card ≤ gParam n) :
    ∑ v ∈ S, y v ≤ MTopSum (gParam n) y :=
  by
    unfold MTopSum
    apply le_max'
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩,rfl⟩

private lemma prices (n : ℕ) (hy : ∀ v, 0 ≤ y v) :
    0 ≤ PhiPrice n y ∧ MTopSum (gParam n) y ≤ (gParam n : ℝ) * PhiPrice n y ∧
    ∑ v, y v ≤ (gParam n : ℝ) * (Dparam n : ℝ)^2 * PhiPrice n y := by
  have hs : 0 ≤ ∑ v, y v := sum_nonneg fun v _ => hy v
  have ht : 0 ≤ MTopSum (gParam n) y := by simpa using topBound (n := n) y (S := ∅) (by simp)
  have := gp n
  have := Dp n
  unfold PhiPrice
  refine ⟨by positivity,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  · rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

private lemma charge (hy : ∀ v, 0 ≤ y v) {v : W} (h : ∀ u ∈ S, y v ≤ y u)
    (n : ℕ) :
    (min S.card (gParam n) : ℕ) * y v ≤ (gParam n : ℝ) * PhiPrice n y ∧
    (S.card : ℝ) * y v ≤ (gParam n : ℝ) * (Dparam n : ℝ)^2 * PhiPrice n y := by
  have aux (T : Finset W) (ht : T ⊆ S) : (T.card : ℝ) * y v ≤ ∑ u ∈ T, y u := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s := T) (f := fun _ => y v) (g := y)
      (fun u hu => h u (ht hu)))
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (min_le_left S.card (gParam n))
  obtain ⟨_,h1,h2⟩ := prices n hy
  exact ⟨by rw [← hc]; exact (aux T ht).trans ((topBound y (hc.le.trans
    (min_le_right _ _))).trans h1), (aux S Subset.rfl).trans ((sumMono hy (subset_univ _)).trans h2)⟩

private noncomputable def exempt (x z : W) (y : W → ℝ) (v : W) :=
  if v = x ∨ v = z then 0 else y v

private lemma cutoff (n : ℕ) (hy : ∀ v, 0 ≤ y v) (x z : W) (early : Prop) [Decidable early] :
    ∃ B : Finset W, x ∉ B ∧ z ∉ B ∧
      B.card ≤ (if early then gParam n / 16 else gParam n * Dparam n ^ 3) ∧
      ∀ v ∉ B, exempt x z y v ≤
        if early then 16 * PhiPrice n y else PhiPrice n y / Dparam n := by
  let k := if early then gParam n / 16 else gParam n * Dparam n ^ 3
  let S := (univ.erase x).erase z
  obtain ⟨B,hb,hc,hp⟩ := selectHigh y S k
  refine ⟨B,fun h => by simpa [S] using hb h,fun h => by simpa [S] using hb h,
    hc.le.trans (min_le_left _ _),?_⟩
  intro v hv
  have hφ := (prices n hy).1
  have hd := Dp n
  have hg := gp n
  unfold exempt
  split
  · split <;> positivity
  next he =>
    have hvs : v ∈ S := by simp [S,not_or.mp he |>.1,not_or.mp he |>.2]
    have hk : B.card = k := by
      rw [hc,min_eq_left]
      by_contra! hh
      exact hv ((eq_of_subset_of_card_le hb (by omega)).symm ▸ hvs)
    obtain ⟨h₁,h₂⟩ := charge hy (hp _ hvs hv) n
    unfold k at hk
    split
    next hearly =>
      rw [if_pos hearly] at hk
      rw [hk,min_eq_left (by omega)] at h₁
      have eq : (↑(gParam n / 16) : ℝ) * 16 = gParam n := by exact_mod_cast g16 n
      apply le_of_mul_le_mul_left _ hg
      linarith [congrArg (· * y v) eq]
    next hlate =>
      rw [if_neg hlate] at hk
      rw [hk] at h₂
      push_cast at h₂
      rw [le_div_iff₀ hd]
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (gParam n : ℝ) * (Dparam n : ℝ)^2 by positivity)
      linarith

/-! ### Claim 1. Growth outside the omitted set -/

private lemma halfGap (n : ℕ) (h : 1 ≤ a) (hb : 2*a ≤ b) :
    1/2 ≤ Real.log b - Real.log a ∧
    1/2 ≤ (Lparam n : ℝ) * (Fpot n b - Fpot n a) := by
  have ha : 0 < a := by linarith
  have hl := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by norm_num) ha.ne'] at hl
  have h1 : 1/2 ≤ Real.log b - Real.log a := by linarith [log2lo]
  have h2 := Fpot_diff_ge_log_div_L n h (by linarith : a ≤ b)
  rw [Real.log_div (by linarith) ha.ne',div_le_iff₀ (Lp n)] at h2
  exact ⟨h1,by linarith⟩

private lemma lateBound (hn : 3 ≤ n) (ha : 1 ≤ a) (hb : 2*a ≤ b)
    (ht : (gParam n : ℝ) * (Dparam n : ℝ)^5 ≤ a) :
    (gParam n : ℝ) * (Dparam n : ℝ)^3 ≤ a * (Fpot n b - Fpot n a)/256 := by
  have hl := Lp n
  have hd : 1048576 * (Lparam n : ℝ) ≤ Dparam n := by exact_mod_cast Dlarge hn
  have hl' : (4 : ℝ) ≤ Lparam n := by exact_mod_cast L4 hn
  have hsq : 512 * (Lparam n : ℝ) ≤ (Dparam n : ℝ)^2 := by nlinarith
  have := gp n
  have h1 := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ (gParam n : ℝ) * (Dparam n : ℝ)^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (halfGap n ha hb).2 (show 0 ≤ a by linarith)
  apply le_of_mul_le_mul_left _ hl
  linarith

private lemma growth (hn : 3 ≤ n) (hg : IsGood n G) {A B O : Finset W}
    (ha : 7*gParam n < 8*A.card) (hh : 2*A.card ≤ Fintype.card W)
    (hab : A ⊆ B) (hadj : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ B ∪ O)
    (ho : O.card ≤ gParam n / 16 +
      if A.card < gParam n * Dparam n ^ 5 then gParam n / 16 else gParam n * Dparam n ^ 3) :
    (A.card : ℝ) + A.card * (Fpot n (Fintype.card W) - Fpot n A.card) / 256 < B.card := by
  let S := (B ∪ O) \ A
  let R := univ \ (S ∪ A)
  have hp : 0 < A.card := by omega
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hp
  have h2 : 2 * (A.card : ℝ) ≤ Fintype.card W := by exact_mod_cast hh
  have h3 := Fpot_le_three hn (x := Fintype.card W) (by linarith) (by exact_mod_cast hg.1)
  let t := Fpot n (Fintype.card W) - Fpot n A.card
  have ht : 0 ≤ t := sub_nonneg.mpr (monoF n h1 (by linarith))
  have h4 : t ≤ 2 := by unfold t; linarith [Fpot_ge_one n h1]
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) A.card)
  have h6 := mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) ht
  have ha' : 7 * (gParam n : ℝ) < 8 * (A.card : ℝ) := by exact_mod_cast ha
  have hO : (O.card : ℝ) ≤ (gParam n : ℝ)/8 + A.card*t/256 := by
    split at ho
    · have h : 8 * O.card ≤ gParam n := by omega
      have h' : 8 * (O.card : ℝ) ≤ gParam n := by exact_mod_cast h
      linarith
    next he =>
      have h : 16 * O.card ≤ gParam n + 16 * (gParam n * Dparam n ^ 3) := by omega
      have h' : 16 * (O.card : ℝ) ≤ gParam n + 16 * ((gParam n : ℝ) * (Dparam n : ℝ)^3) :=
        by exact_mod_cast h
      have hl := lateBound hn h1 h2 (by exact_mod_cast le_of_not_gt he)
      unfold t
      linarith
  by_contra! h
  have hs : S.card + A.card ≤ B.card + O.card :=
    (card_sdiff_add_card_eq_card (hab.trans (subset_union_left (s₂ := O)))).le.trans
      (card_union_le _ _)
  have hs' : (S.card : ℝ) + A.card ≤ (B.card : ℝ) + O.card := by exact_mod_cast hs
  change (B.card : ℝ) ≤ A.card + A.card*t/256 at h
  have hs2 : 2 * S.card ≤ A.card := by
    exact_mod_cast (show 2 * (S.card : ℝ) ≤ A.card by linarith)
  have hd : Disjoint S A := sdiff_disjoint
  have hR : R.card + (S ∪ A).card = Fintype.card W :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  rw [card_union_of_disjoint hd] at hR
  have hr : Disjoint (S ∪ A) R := disjoint_sdiff_self_right
  have H := hg.2 S A R (union_sdiff_of_subset (subset_univ _)) hd
    (disjoint_union_left.mp hr).1 (disjoint_union_left.mp hr).2 (card_pos.mp hp)
    (card_pos.mp (by omega)) (by
      intro u hu v hv e
      apply (mem_sdiff.mp hv).2
      by_cases h' : v ∈ A
      · exact mem_union_right _ h'
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hadj u hu v e,h'⟩))
  let m := min A.card R.card
  have hm : 1 ≤ m := by unfold m; omega
  have hm' : (A.card : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show A.card ≤ 2*m by unfold m; omega)
  have hmono := monoF n (a := m) (b := A.card) (by exact_mod_cast hm)
    (by exact_mod_cast min_le_left A.card R.card)
  have htm := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (α := ℝ) m)
  have ht' := mul_le_mul_of_nonneg_right hm' ht
  change (S.card : ℝ) > gParam n + m * (Fpot n (Fintype.card W) - Fpot n m)/64 at H
  linarith

private lemma logGrowth (hn : 3 ≤ n) {m : ℝ} (ha : 1 ≤ a) (ham : 2*a ≤ m) (hm : m ≤ n)
    (h : a + a * (Fpot n m - Fpot n a)/256 < b) :
    Fpot n m - Fpot n a ≤ 512 * (Real.log b - Real.log a) := by
  let u := (Fpot n m - Fpot n a)/256
  have hp : 0 < a := by linarith
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (monoF n ha (by linarith))) (by norm_num)
  have hu' : u ≤ 1 := by
    unfold u
    linarith [Fpot_ge_one n ha,Fpot_le_three hn (by linarith) hm]
  have h1 : 0 < 1+u := by linarith
  have h2 : a * (1+u) ≤ b := by unfold u; linarith
  have hl := Real.log_le_log (by positivity) h2
  rw [Real.log_mul hp.ne' h1.ne'] at hl
  have h3 : u/2 ≤ 1 - (1+u)⁻¹ := by
    field_simp
    nlinarith
  have h4 := h3.trans (Real.one_sub_inv_le_log_of_pos h1)
  unfold u at *
  linarith

private lemma logDrop (n : ℕ) {m : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hm : 2*b ≤ m)
    (h : Fpot n m - Fpot n a ≤ 512 * (Real.log b - Real.log a)) :
    Real.log (Real.log m - Real.log b) + 1 / (512 * Lparam n) ≤
      Real.log (Real.log m - Real.log a) := by
  let p := Real.log m - Real.log a
  let q := Real.log m - Real.log b
  have hp : 0 < p := by
    unfold p
    linarith [(halfGap n ha (show 2*a ≤ m by linarith)).1]
  have hq : 0 < q := by unfold q; linarith [(halfGap n (ha.trans hab) hm).1]
  have hl := Lp n
  have hd := Fpot_diff_ge_log_div_L n ha (show a ≤ m by linarith)
  rw [Real.log_div (by linarith) (by linarith),div_le_iff₀ hl] at hd
  have h1 : q/p + 1/(512 * Lparam n) ≤ 1 := by
    field_simp
    unfold p q
    linarith [mul_le_mul_of_nonneg_right h hl.le]
  have h2 := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h2
  change Real.log q + _ ≤ Real.log p
  linarith

private def steps (n : ℕ) := 2^36 * Aparam n ^ 2

-- Each side pays at most 16 units per early entry and 1/D per late entry,
-- in units of the price functional. Charging the latter at every step is harmless.
private noncomputable def budget (n r : ℕ) :=
  16 * (min r (steps n) : ℕ) + (r : ℝ) / Dparam n

private lemma budget_step (n r : ℕ) (early : Prop) [Decidable early] (he : early → r < steps n)
    {p : ℝ} (hp : 0 ≤ p) :
    budget n r * p + (if early then 16 * p else p / Dparam n) ≤ budget n (r+1) * p := by
  have hd := Dp n
  unfold budget
  split
  next h =>
    rw [min_eq_left (he h).le,min_eq_left (he h)]
    push_cast
    have h1 : 0 ≤ p / Dparam n := by positivity
    linarith [show ((r : ℝ)+1) / Dparam n * p = (r : ℝ)/Dparam n * p + p/Dparam n by ring]
  next =>
    have h1 : (↑(min r (steps n)) : ℝ) ≤ ↑(min (r+1) (steps n)) := by
      exact_mod_cast (show min r (steps n) ≤ min (r+1) (steps n) by omega)
    rw [Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right h1 hp,
      show ((r : ℝ)+1) / Dparam n * p = (r : ℝ)/Dparam n * p + p/Dparam n by ring]

private def Reached (n : ℕ) (G : SimpleGraph W) (y : W → ℝ) (X : Finset W)
    (x z : W) (r : ℕ) (A : Finset W) :=
  ∀ v ∈ A, ∃ p : G.Walk v x, (∀ u ∈ p.support, u ∉ X) ∧ p.length ≤ r ∧
    ∑ u ∈ p.support.toFinset, exempt x z y u ≤ budget n r * PhiPrice n y

omit [Fintype W] in
private lemma exemptNN (hy : ∀ v, 0 ≤ y v) (x z v : W) : 0 ≤ exempt x z y v := by
  unfold exempt
  split <;> simp [hy]

variable {X : Finset W} {x₁ x₂ : W} {r : ℕ}

private lemma advance (hy : ∀ v, 0 ≤ y v) (hX : 16 * X.card ≤ gParam n)
    (h : Reached n G y X x₁ x₂ r U) (early : Prop) [Decidable early]
    (he : early → r < steps n) :
    ∃ B O : Finset W, U ⊆ B ∧ (∀ u ∈ U, ∀ v, G.Adj u v → v ∈ B ∪ O) ∧
      O.card ≤ gParam n / 16 + (if early then gParam n / 16 else gParam n * Dparam n ^ 3) ∧
      Reached n G y X x₁ x₂ (r+1) B := by
  obtain ⟨C,_,_,hc,hp⟩ := cutoff n hy x₁ x₂ early
  let O := X ∪ C
  let B := U ∪ (Gamma G U \ O)
  have hs := budget_step n r early he (prices n hy).1
  have hd := Dp n
  have hφ := (prices n hy).1
  refine ⟨B,O,subset_union_left,?_,(card_union_le _ _).trans (Nat.add_le_add (by omega) hc),?_⟩
  · intro u hu v e
    by_cases hv : v ∈ O
    · exact mem_union_right _ hv
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,u,hu,e⟩,hv⟩))
  · intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨p,ha,hl,hc'⟩ := h v hv
      exact ⟨p,ha,by omega,hc'.trans ((le_add_of_nonneg_right (by split <;> positivity)).trans hs)⟩
    obtain ⟨hv,ho⟩ := mem_sdiff.mp hv
    obtain ⟨u,hu,e⟩ := (mem_filter.mp hv).2
    obtain ⟨p,ha,hl,hc'⟩ := h u hu
    refine ⟨.cons e.symm p,?_,by simpa using hl,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact fun ht => ho (mem_union_left _ ht)
      · exact ha _ ht
    · have hu' := hp v (fun h => ho (mem_union_right _ h))
      apply le_trans _ ((add_le_add hc' hu').trans hs)
      rw [← sum_singleton (f := exempt x₁ x₂ y) v]
      apply sumCover (exemptNN hy _ _)
      simp [union_comm]

private lemma earlySteps (hn : 3 ≤ n) {m : ℕ} (ha : 1 ≤ a)
    (he : a < (gParam n : ℝ) * (Dparam n : ℝ)^5)
    (h : (m : ℝ) ≤ 2^25 * (Aparam n : ℝ) * Real.log a) : m+1 < steps n := by
  have ht := Real.log_le_log (by linarith : 0 < a)
    (show a ≤ 2 * (gParam n : ℝ) * (Dparam n : ℝ)^5 by linarith)
  have hl := ht.trans (logThreshold hn)
  have ha' : (3 : ℝ) ≤ Aparam n := by exact_mod_cast A3 hn
  unfold steps
  have h' : (m : ℝ)+1 < 2^36 * (Aparam n : ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Ap n).le]
  exact_mod_cast h'

private lemma halfBall (hn : 3 ≤ n) (hg : IsGood n G) (hdeg : ∀ v, gParam n < deg G v)
    (hy : ∀ v, 0 ≤ y v) (hX : 16*X.card ≤ gParam n) (hx : x₁ ∉ X) (x₂ : W) :
    ∃ r ≤ Dparam n / 32, ∃ A : Finset W, Fintype.card W < 2*A.card ∧ Reached n G y X x₁ x₂ r A := by
  let N := Fintype.card W
  have hd := Dlarge hn
  have hl := L4 hn
  have hA := A3 hn
  have hL := Lp n
  have hAp := Ap n
  by_contra hno
  have small (r : ℕ) (hr : r ≤ Dparam n / 32) (A : Finset W)
      (ha : Reached n G y X x₁ x₂ r A) : 2*A.card ≤ N :=
    le_of_not_gt fun h => hno ⟨r,hr,A,h,ha⟩
  -- After the first step, count m more steps. The log of the remaining
  -- log ratio controls the total time, and log cardinality controls early time.
  have aux (m : ℕ) (hm : m+1 ≤ Dparam n / 32) :
      ∃ A : Finset W, Reached n G y X x₁ x₂ (m+1) A ∧ 7*gParam n < 8*A.card ∧
      Real.log (Real.log N - Real.log A.card) + (m : ℝ)/(512 * Lparam n) ≤ Aparam n ∧
      (A.card < gParam n * Dparam n ^ 5 →
        (m : ℝ) ≤ 2^25 * (Aparam n : ℝ) * Real.log A.card) := by
    induction m with
    | zero =>
      have h0 : Reached n G y X x₁ x₂ 0 {x₁} := by
        intro v hv
        obtain rfl := mem_singleton.mp hv
        exact ⟨.nil,by simp [hx],by simp,by simp [budget,exempt]⟩
      obtain ⟨B,O,_,hadj,ho,hb⟩ := advance hy hX h0 True (by
        intro _
        unfold steps
        positivity)
      simp only [if_true] at ho
      have hsub : openNbr G x₁ ⊆ B ∪ O :=
        fun v hv => hadj _ (mem_singleton_self _) _ (mem_filter.mp hv).2
      have hsize := (card_le_card hsub).trans (card_union_le B O)
      have hv := hdeg x₁
      unfold deg at hv
      have h7 : 7*gParam n < 8*B.card := by omega
      have h1 : (1 : ℝ) ≤ B.card := by exact_mod_cast (show 1 ≤ B.card by omega)
      have hh : 2*(B.card : ℝ) ≤ N := by exact_mod_cast small 1 hm B hb
      refine ⟨B,hb,h7,?_,fun _ => ?_⟩
      · have hp := (halfGap n h1 hh).1
        have hu := (Real.log_le_log (show 0 < (N : ℝ) by linarith)
          (show (N : ℝ) ≤ n by exact_mod_cast hg.1)).trans (logN hn)
        simpa using (Real.log_le_log (by linarith : 0 < Real.log N - Real.log B.card)
          (show Real.log N - Real.log B.card ≤ Lparam n by
            linarith [Real.log_nonneg h1])).trans (logL n)
      · have := Real.log_nonneg h1
        simp only [Nat.cast_zero]
        positivity
    | succ m ih =>
      obtain ⟨A,hA',h7,hu,he⟩ := ih (by omega)
      have hh := small _ (by omega) A hA'
      have ha : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
      have hhalf : 2*(A.card : ℝ) ≤ N := by exact_mod_cast hh
      obtain ⟨B,O,hab,hadj,ho,hb⟩ := advance hy hX hA' (A.card < gParam n * Dparam n ^ 5)
        (fun h => earlySteps hn ha (by exact_mod_cast h) (he h))
      have hle := card_le_card hab
      have hle' : (A.card : ℝ) ≤ B.card := by exact_mod_cast hle
      have hgr := growth hn hg h7 hh hab hadj ho
      have hlog := logGrowth hn ha hhalf (by exact_mod_cast hg.1) hgr
      have hh' : 2*(B.card : ℝ) ≤ N := by exact_mod_cast small _ hm B hb
      refine ⟨B,hb,by omega,?_,?_⟩
      · have hdrop := logDrop n ha hle' hh' hlog
        rw [Nat.cast_succ,add_div]
        linarith
      · intro e
        have ea := hle.trans_lt e
        have hdiff := Fpot_early_diff_ge hn ha (by exact_mod_cast ea) hhalf
        norm_num at hdiff
        rw [div_le_iff₀ hAp] at hdiff
        rw [Nat.cast_succ]
        linarith [he ea,mul_le_mul_of_nonneg_left hlog hAp.le]
  let m := Dparam n / 32 - 1
  have hm : m+1 ≤ Dparam n / 32 := by unfold m; omega
  obtain ⟨A,hb,h7,hu,_⟩ := aux m hm
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
  have hh : 2*(A.card : ℝ) ≤ N := by exact_mod_cast small _ hm A hb
  have hgap := (halfGap n h1 hh).1
  have hlo : -1 ≤ Real.log (Real.log N - Real.log A.card) := by
    have h := Real.log_le_log (by norm_num) hgap
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith [log2hi]
  have hmu : (m : ℝ)/(512 * Lparam n) ≤ Aparam n + (1 : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)] at hmu
  have hml : (Dparam n : ℝ) ≤ 32 * ((m : ℝ)+2) := by
    exact_mod_cast (show Dparam n ≤ 32*(m+2) by unfold m; omega)
  unfold Dparam at hml
  push_cast at hml
  have hl' : (4 : ℝ) ≤ Lparam n := by exact_mod_cast hl
  have ha' : (3 : ℝ) ≤ Aparam n := by exact_mod_cast hA
  nlinarith

private lemma budgetBound (hn : 3 ≤ n) (hr : r ≤ Dparam n / 32) :
    budget n r ≤ (Hparam n : ℝ) / 32 := by
  have ht : (↑(min r (steps n)) : ℝ) ≤ 2^36 * (Aparam n : ℝ)^2 := by
    unfold steps
    exact_mod_cast min_le_right r (2^36 * Aparam n ^ 2)
  have hd : (r : ℝ) / Dparam n ≤ 1 := (div_le_one (Dp n)).2
    (by exact_mod_cast (show r ≤ Dparam n by omega))
  have ha : (3 : ℝ) ≤ Aparam n := by exact_mod_cast A3 hn
  unfold budget Hparam
  push_cast at ht ⊢
  nlinarith

/-- Lemma 3.2(1). Join the two balls and remove repeated vertices. -/
theorem lemma_3_2_path (hn : 3 ≤ n) (hg : IsGood n G) (hdeg : ∀ v, gParam n < deg G v)
    (hy : ∀ v, 0 ≤ y v) (hX : 16*X.card ≤ gParam n) (hx : x₁ ∉ X) (hz : x₂ ∉ X) :
    ∃ p : G.Walk x₁ x₂, p.IsPath ∧ (∀ v ∈ p.support, v ∉ X) ∧ p.length ≤ Dparam n / 16 ∧
      ∑ v ∈ (p.support.toFinset.erase x₁).erase x₂, y v ≤ (Hparam n : ℝ) * PhiPrice n y / 16 := by
  obtain ⟨r,hr,A,ha,hA⟩ := halfBall hn hg hdeg hy hX hx x₂
  obtain ⟨s,hs,B,hb,hB⟩ := halfBall hn hg hdeg hy hX hz x₁
  have hi : (A ∩ B).Nonempty := by
    have := card_union_add_card_inter A B
    have := card_le_univ (A ∪ B)
    exact card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := hi
  obtain ⟨p,hp,hl,hc⟩ := hA v (mem_inter.mp hv).1
  obtain ⟨q,hq,hk,hd⟩ := hB v (mem_inter.mp hv).2
  let t := p.reverse.append q
  have sub : ∀ u ∈ t.bypass.support, u ∈ p.support ∨ u ∈ q.support := by
    intro u hu
    simpa [t,Walk.mem_support_append_iff] using t.support_bypass_subset_support hu
  refine ⟨t.bypass,t.bypass_isPath,fun u hu => (sub u hu).elim (hp _) (hq _),
    t.length_bypass_le_length.trans ?_,?_⟩
  · simp only [t,Walk.length_append,Walk.length_reverse]
    omega
  · have he : exempt x₂ x₁ y = exempt x₁ x₂ y := by
      funext u
      simp only [exempt, or_comm]
    rw [he] at hd
    have hφ := (prices n hy).1
    have h₁ := hc.trans (mul_le_mul_of_nonneg_right (budgetBound hn hr) hφ)
    have h₂ := hd.trans (mul_le_mul_of_nonneg_right (budgetBound hn hs) hφ)
    let I := (t.bypass.support.toFinset.erase x₁).erase x₂
    have hi' : ∑ v ∈ I, y v = ∑ v ∈ I, exempt x₁ x₂ y v := by
      refine sum_congr rfl fun u hu => ?_
      simp only [I,mem_erase] at hu
      simp [exempt,hu.1,hu.2.1]
    rw [hi']
    apply le_trans (sumCover (exemptNN hy x₁ x₂)
      (U := p.support.toFinset) (V := q.support.toFinset) ?_) (by linarith)
    intro u hu
    simp only [I,mem_erase,List.mem_toFinset] at hu
    simpa only [mem_union,List.mem_toFinset] using sub u hu.2.2

/-! ### Claim 2. Breadth-first balls in induced remainders -/

-- An odd closed walk yields an edge and a simple even path between its ends.
-- When the rest of the walk repeats a vertex, keep the odd piece of the split.
omit [Fintype W] in
private lemma oddArcs {w : W} (c : G.Walk w w) (ho : c.length % 2 = 1) :
    ∃ u v : W, G.Adj u v ∧ ∃ p : G.Walk u v, p.IsPath ∧ p.length % 2 = 0 ∧
      p.length + 1 ≤ c.length ∧ ∀ t ∈ p.support, t ∈ c.support := by
  induction h : c.length using Nat.strongRec generalizing w with
  | ind m ih =>
    cases c with
    | nil => simp at ho
    | cons e p =>
      rw [Walk.length_cons] at ho h
      by_cases hp : p.IsPath
      · exact ⟨_,_,e.symm,p,hp,by omega,by omega,fun t ht => List.mem_cons_of_mem _ ht⟩
      rw [Walk.isPath_iff_isSubwalk_imp_nil] at hp
      push Not at hp
      obtain ⟨u,d,⟨l,r,rfl⟩,hd⟩ := hp
      have hd' := Walk.not_nil_iff_lt_length.mp hd
      simp only [Walk.length_append] at ho h
      by_cases he : d.length % 2 = 1
      · obtain ⟨a,b,hab,t,ht,he',hl,hs⟩ := ih _ (by omega) d he rfl
        refine ⟨a,b,hab,t,ht,he',by omega,?_⟩
        intro x hx
        simp only [Walk.support_cons,List.mem_cons,Walk.mem_support_append_iff]
        exact .inr (.inl (.inr (hs _ hx)))
      · let q := Walk.cons e (l.append r)
        have hq : q.length = l.length + r.length + 1 := by simp [q]
        obtain ⟨a,b,hab,t,ht,he',hl,hs⟩ := ih q.length (by omega) q (by omega) rfl
        refine ⟨a,b,hab,t,ht,he',by omega,?_⟩
        intro x hx
        have hh := hs _ hx
        simp only [q,Walk.support_cons,List.mem_cons,Walk.mem_support_append_iff] at hh ⊢
        tauto

private lemma bfsIndependent (G : SimpleGraph W) (T : Finset W) (R : ℕ)
    (hR : Fintype.card W ≤ 2^R) (hr : 0 < R)
    (hno : ∀ (u : W) (p : G.Walk u u), p.length % 2 = 1 → p.length ≤ 2*R+1 →
      (∀ v ∈ p.support, v ∈ T) → False) :
    ∀ S ⊆ T, ∃ I ⊆ S, IsIndepSet G I ∧ S.card ≤ 4*I.card := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
    · subst S
      exact ⟨∅,Subset.rfl,by intro u hu; simp at hu,by simp⟩
    let P := fun (i : ℕ) (v : W) (p : G.Walk v w) =>
      p.length ≤ i ∧ ∀ u ∈ p.support, u ∈ S
    let B := fun i => S.filter (fun v => ∃ p, P i v p)
    have hw' (i) : w ∈ B i := mem_filter.mpr ⟨hw,.nil,by simp [P,hw]⟩
    have hstep : ∃ i < R, (B (i+1)).card ≤ 2*(B i).card := by
      by_contra! hf
      have aux (j) (hj : j ≤ R) : 2^j ≤ (B j).card := by
        induction j with
        | zero => exact card_pos.mpr ⟨w,hw' _⟩
        | succ i hi =>
          rw [pow_succ]
          have := hi (by omega)
          have := hf i (by omega)
          omega
      have h1 := aux (R-1) (by omega)
      have h2 := hf (R-1) (by omega)
      have h3 := card_le_univ (B (R-1+1))
      have ee : R = (R-1)+1 := by omega
      rw [ee,pow_succ] at hR
      omega
    obtain ⟨i,hi,hb⟩ := hstep
    -- Under the no-odd-walk hypothesis, the two parity classes cover the
    -- inner ball and each is independent. Only the cover is needed for counting.
    let C := fun j => S.filter (fun v => ∃ p, P i v p ∧ p.length % 2 = j)
    have hc (j) : IsIndepSet G (C j) := by
      intro u hu v hv _ e
      obtain ⟨p,⟨hp,hs⟩,he⟩ := (mem_filter.mp hu).2
      obtain ⟨q,⟨hq,ht⟩,he'⟩ := (mem_filter.mp hv).2
      apply hno u (.cons e (q.append p.reverse))
      · simp only [Walk.length_cons,Walk.length_append,Walk.length_reverse]
        omega
      · simp only [Walk.length_cons,Walk.length_append,Walk.length_reverse]
        omega
      · intro z hz
        simp only [Walk.support_cons,List.mem_cons,Walk.mem_support_append_iff,
          Walk.support_reverse,List.mem_reverse] at hz
        exact hS (hz.elim (fun h => h.symm ▸ (mem_filter.mp hu).1)
          (fun h => h.elim (ht _) (hs _)))
    have hsub : B i ⊆ C 0 ∪ C 1 := by
      intro v hv
      obtain ⟨hvs,p,hp⟩ := mem_filter.mp hv
      by_cases h : p.length % 2 = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hvs,p,hp,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hvs,p,hp,by omega⟩)
    have hsize := (card_le_card hsub).trans (card_union_le _ _)
    obtain ⟨j,hj⟩ : ∃ j, (B i).card ≤ 2*(C j).card := by
      by_cases h : (B i).card ≤ 2*(C 0).card
      · exact ⟨0,h⟩
      · exact ⟨1,by omega⟩
    have hbs : B (i+1) ⊆ S := filter_subset _ _
    obtain ⟨I,hI,hind,hsz⟩ := ih _ (sdiff_ssubset hbs ⟨w,hw' _⟩)
      ((sdiff_subset).trans hS)
    have hc' : C j ⊆ B (i+1) := by
      intro u hu
      obtain ⟨h,p,⟨hl,hs⟩,_⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨h,p,hl.trans (Nat.le_succ _),hs⟩
    refine ⟨C j ∪ I,union_subset (hc'.trans hbs) (hI.trans sdiff_subset),
      unionIndependent (hc j) hind ?_,?_⟩
    · intro u hu v hv e
      obtain ⟨_,p,⟨hl,hs⟩,_⟩ := mem_filter.mp hu
      obtain ⟨hv',hne⟩ := mem_sdiff.mp (hI hv)
      apply hne
      refine mem_filter.mpr ⟨hv',.cons e.symm p,by simpa using hl,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hv'
      · exact hs _ ht
    · rw [card_union_of_disjoint ((sdiff_disjoint.symm.mono_left hc').mono_right hI)]
      have := card_sdiff_add_card_eq_card hbs
      omega

private lemma shortRadius (hn : 3 ≤ n) {N : ℕ} (hN : 1 < N)
    (hs : N ≤ gParam n * Dparam n ^ 3) :
    2 * Nat.clog 2 N + 1 ≤ 2048 * Aparam n := by
  have hd : (1 : ℝ) ≤ Dparam n := by
    exact_mod_cast (show 1 ≤ Dparam n by have := Dlarge hn; have := L4 hn; omega)
  have hN' : (N : ℝ) ≤ 2 * (gParam n : ℝ) * (Dparam n : ℝ)^5 := by
    rw [mul_assoc]
    apply le_trans (show (N : ℝ) ≤ (gParam n : ℝ) * (Dparam n : ℝ)^3 by exact_mod_cast hs)
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide)) (by positivity)
  have hu := (Real.log_le_log (by positivity) hN').trans (logThreshold hn)
  have h1 : (2 : ℝ)^((Nat.clog 2 N).pred) < N := by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hN
  have h2 := (Real.log_le_log (by positivity) h1.le).trans hu
  rw [Real.log_pow] at h2
  have h3 := mul_le_mul_of_nonneg_left log2lo (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 N).pred)
  have h4 : (Nat.clog 2 N).pred ≤ 320 * Aparam n := by
    exact_mod_cast (show (↑(Nat.clog 2 N).pred : ℝ) ≤ 320 * Aparam n by linarith)
  rw [Nat.pred_eq_sub_one] at h4
  have := A3 hn
  omega

private lemma cheapSum (hn : 3 ≤ n) (hy : ∀ v, 0 ≤ y v) (hN : Fintype.card W ≤ n)
    (h1 : 1 < Fintype.card W) (hB : gParam n ≤ S.card) (hB' : Fintype.card W ≤ 4*S.card)
    (ht : T.card ≤ 2 * Nat.clog 2 (Fintype.card W) + 1)
    (hp : ∀ v ∈ T, ∀ u ∈ S, y v ≤ y u) :
    ∑ v ∈ T, y v ≤ (Hparam n : ℝ) * PhiPrice n y / 4 := by
  have hφ := (prices n hy).1
  have hg := gp n
  have hd := Dp n
  have ha : (3 : ℝ) ≤ Aparam n := by exact_mod_cast A3 hn
  have hH : 2048 * (Aparam n : ℝ) ≤ (Hparam n : ℝ)/4 := by
    unfold Hparam
    push_cast
    nlinarith
  have h (v) (hv : v ∈ T) : (T.card : ℝ) * y v ≤ (Hparam n : ℝ) * PhiPrice n y / 4 := by
    obtain ⟨h₁,h₂⟩ := charge hy (hp v hv) n
    rw [min_eq_right hB] at h₁
    have h₃ := le_of_mul_le_mul_left h₁ hg
    by_cases hs : Fintype.card W ≤ gParam n * Dparam n ^ 3
    · have hle : (T.card : ℝ) ≤ 2048 * (Aparam n : ℝ) := by
        exact_mod_cast ht.trans (shortRadius hn h1 hs)
      linarith [mul_le_mul (hle.trans hH) h₃ (hy v) (by positivity)]
    · have hle : T.card ≤ Dparam n := by
        have hl := Nat.clog_monotone 2 hN
        have hh := Dlarge hn
        unfold Lparam at hh
        omega
      have h4 : (gParam n : ℝ) * (Dparam n : ℝ)^3 ≤ 4*S.card := by
        exact_mod_cast (le_of_not_ge hs).trans hB'
      have h5 : (Dparam n : ℝ) * y v ≤ 4 * PhiPrice n y := by
        apply le_of_mul_le_mul_left _ (show 0 < (gParam n : ℝ) * (Dparam n : ℝ)^2 by positivity)
        linarith [mul_le_mul_of_nonneg_right h4 (hy v)]
      have h6 : (T.card : ℝ) ≤ Dparam n := by exact_mod_cast hle
      linarith [mul_le_mul_of_nonneg_right h6 (hy v),
        mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ (Hparam n : ℝ)/4 by linarith) hφ]
  rcases T.eq_empty_or_nonempty with he|he
  · subst T
    rw [sum_empty]
    positivity
  obtain ⟨v,hv,hm⟩ := exists_max_image T y he
  exact le_trans (by simpa [nsmul_eq_mul] using sum_le_card_nsmul T y (y v) hm :
    ∑ u ∈ T, y u ≤ (T.card : ℝ) * y v) (h v hv)

private lemma cheapArcs (hn : 3 ≤ n) (hl : IsLocal n G) (hy : ∀ v, 0 ≤ y v) (w : W) :
    ∃ a b : W, G.Adj a b ∧ ∃ p : G.Walk a b, p.IsPath ∧ p.length % 2 = 0 ∧
      p.length+1 ≤ 2*Lparam n ∧ w ∉ p.support ∧
      ∑ u ∈ p.support.toFinset, y u ≤ (Hparam n : ℝ) * PhiPrice n y / 4 := by
  have hN := hl.min_deg_gt_g.2
  have hg := gp n
  have hg' : 0 < gParam n := by exact_mod_cast hg
  have hn' : 1 < Fintype.card W := by omega
  let R := Nat.clog 2 (Fintype.card W)
  let S := univ.erase w
  have hs : S.card = Fintype.card W - 1 := by simp [S]
  obtain ⟨B,hb,hc,hp⟩ := selectHigh y S (S.card - Fintype.card W / 2)
  let T := S \ B
  have ht : T.card = Fintype.card W / 2 := by
    unfold T
    rw [card_sdiff_of_subset hb]
    omega
  have hr : 0 < R := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by simpa)
  have hex : ∃ (u : W) (p : G.Walk u u), p.length % 2 = 1 ∧ p.length ≤ 2*R+1 ∧
      ∀ v ∈ p.support, v ∈ T := by
    by_contra! h
    have H := bfsIndependent G T R (Nat.le_pow_clog (by decide) _) hr
      (fun u p ho hle hs' => by obtain ⟨v,hv,hv'⟩ := h u p ho hle; exact hv' (hs' _ hv))
    obtain ⟨I,_,hi,hsz⟩ := H T Subset.rfl
    have hi' : I.card ≤ indepNum G := hi.card_le_indepNum
    have hh := (lt_div_iff₀ (by positivity)).mp hl.2
    have hα : indepNum G * (32*gParam n) < Fintype.card W := by exact_mod_cast hh
    have := Nat.mul_le_mul_left (indepNum G) (show 32 ≤ 32*gParam n by omega)
    omega
  obtain ⟨u,c,ho,hle,hs'⟩ := hex
  obtain ⟨a,b,e,p,hpath,he,hp',hsub⟩ := oddArcs c ho
  have hT (v) (hv : v ∈ p.support) := mem_sdiff.mp (hs' v (hsub v hv))
  refine ⟨a,b,e,p,hpath,he,?_,fun hw => (mem_erase.mp (hT w hw).1).1 rfl,?_⟩
  · have := Nat.clog_monotone 2 hl.1.1
    unfold R at hle
    unfold Lparam
    omega
  · apply cheapSum hn hy hl.1.1 hn' (S := B) (by omega) (by omega)
    · exact p.support.toFinset_card_le.trans (p.length_support.le.trans (hp'.trans hle))
    · intro v hv
      obtain ⟨hvs,hvb⟩ := hT v (List.mem_toFinset.mp hv)
      exact hp v hvs hvb

/-! ### Joining disjoint paths -/

section Join
omit [Fintype W]
variable {w u v : W}

private lemma tailNe {p : G.Walk u v} (hp : p.IsPath) (h : w ∈ p.support.tail) : w ≠ u := by
  rintro rfl
  have hh := hp.support_nodup
  rw [← p.cons_tail_support] at hh
  exact hh.notMem h

private lemma appendPath {p : G.Walk w u} {q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ t ∈ p.support, t ∈ q.support → t = u) : (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  exact ⟨hp.support_nodup,hq.support_nodup.tail,fun t ht ht' =>
    tailNe hq ht' (h _ ht (List.mem_of_mem_tail ht'))⟩

private lemma pairCycle {p q : G.Walk w u} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ t ∈ p.support, t ∈ q.support → t = w ∨ t = u)
    (hl : 3 ≤ p.length + q.length) : (p.append q.reverse).IsCycle := by
  have hq' := q.isPath_reverse_iff.mpr hq
  apply hp.isCycle_append hq'
  · intro t ht ht'
    have hv : t ∈ q.support := by simpa using List.mem_of_mem_tail ht'
    exact (h t (List.mem_of_mem_tail ht) hv).elim (tailNe hp ht) (tailNe hq' ht')
  · rw [Walk.length_reverse]
    omega

private lemma oddJoin {p : G.Walk w u} {q : G.Walk w v} {a : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (ha : a.IsPath)
    (hpa : ∀ t ∈ p.support, t ∈ a.support → t = u)
    (hqa : ∀ t ∈ q.support, t ∈ a.support → t = v)
    (hpq : ∀ t ∈ p.support, t ∈ q.support → t = w)
    (hl : 3 ≤ p.length + a.length + q.length) :
    ((p.append a).append q.reverse).IsCycle := by
  apply pairCycle (appendPath hp ha hpa) hq _ (by simpa)
  intro t ht hq'
  rcases (Walk.mem_support_append_iff ..).mp ht with h|h
  · exact Or.inl (hpq _ h hq')
  · exact Or.inr (hqa _ hq' h)

private lemma walkCard (p : G.Walk w u) : p.support.toFinset.card ≤ p.length + 1 :=
  p.support.toFinset_card_le.trans p.length_support.le

private lemma posLen {w u : W} (h : w ≠ u) (p : G.Walk w u) : 0 < p.length :=
  Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne h)

end Join

private lemma largeH (n : ℕ) : (64 : ℝ) ≤ Hparam n := by
  have ha : (1 : ℝ) ≤ Aparam n := by exact_mod_cast (show 1 ≤ Aparam n by unfold Aparam; omega)
  unfold Hparam
  push_cast
  nlinarith

/-- Lemma 3.2(2). Route to both ends of an edge of the cheap odd cycle,
then choose the arc giving odd total length. -/
theorem lemma_3_2_odd_cycle (hn : 3 ≤ n) (hl : IsLocal n G) (hy : ∀ v, 0 ≤ y v) (w : W) :
    ∃ c : G.Walk w w, c.IsCycle ∧ Odd c.length ∧ c.length ≤ Dparam n ∧
      ∑ v ∈ c.support.toFinset.erase w, y v ≤ (Hparam n : ℝ) * PhiPrice n y := by
  obtain ⟨u,v,e,t,ht,he,hlen,hw,hcost⟩ := cheapArcs hn hl hy w
  have hdeg := hl.min_deg_gt_g.1
  have hD := Dlarge hn
  have hg := gLarge n
  have hL := L4 hn
  let C := t.support.toFinset
  have hc : C.card ≤ t.length + 1 := walkCard t
  have hu : u ∈ C := List.mem_toFinset.mpr t.start_mem_support
  have hv : v ∈ C := List.mem_toFinset.mpr t.end_mem_support
  have hw' : w ∉ C := by simpa [C]
  have hwu : w ≠ u := fun h => hw' (h.symm ▸ hu)
  have hwv : w ≠ v := fun h => hw' (h.symm ▸ hv)
  have huv := e.ne
  have hx : 16*(C.erase u).card ≤ gParam n := by have : (C.erase u).card ≤ C.card := card_erase_le; omega
  obtain ⟨p,hp,hpa,hpl,hpc⟩ := lemma_3_2_path hn hl.1 hdeg hy hx
    (show w ∉ C.erase u by simp [hw']) (notMem_erase u C)
  have hpt (x) (h : x ∈ p.support) (h' : x ∈ C) : x = u :=
    by_contra fun hn' => hpa x h (mem_erase.mpr ⟨hn',h'⟩)
  let I := (p.support.toFinset.erase w).erase u
  let X := C.erase v ∪ I
  have hX : 16*X.card ≤ gParam n := by
    have h1 : I.card ≤ p.length + 1 :=
      card_erase_le.trans (card_erase_le.trans (walkCard p))
    have h2 := card_union_le (C.erase v) I
    have : (C.erase v).card ≤ C.card := card_erase_le
    unfold X
    omega
  have hwX : w ∉ X := by simp [X,I,hw']
  have hvX : v ∉ X := by
    have h : v ∉ p.support := fun h => huv (hpt v h hv).symm
    simp [X,I,h]
  obtain ⟨q,hq,hqa,hql,hqc⟩ := lemma_3_2_path hn hl.1 hdeg hy hX hwX hvX
  have hqt (x) (h : x ∈ q.support) (h' : x ∈ C) : x = v := by
    by_contra hn'
    exact hqa x h (mem_union_left _ (mem_erase.mpr ⟨hn',h'⟩))
  have hpq (x) (h : x ∈ p.support) (h' : x ∈ q.support) : x = w := by
    by_contra hn'
    have hxu : x ≠ u := by rintro rfl; exact huv (hqt _ h' hu)
    exact hqa x h' (mem_union_right _ (mem_erase.mpr
      ⟨hxu,mem_erase.mpr ⟨hn',List.mem_toFinset.mpr h⟩⟩))
  obtain ⟨a,ha,has,hal,hao⟩ : ∃ a : G.Walk u v, a.IsPath ∧ (∀ x ∈ a.support, x ∈ C) ∧
      a.length ≤ t.length+1 ∧ (p.length + a.length + q.length) % 2 = 1 := by
    by_cases h : (p.length + q.length) % 2 = 1
    · exact ⟨t,ht,fun x hx => List.mem_toFinset.mpr hx,by omega,by omega⟩
    · refine ⟨e.toWalk,e.isPath_toWalk,?_,by simp,by rw [Adj.length_toWalk]; omega⟩
      intro x hx'
      simp only [Adj.support_toWalk,List.mem_cons,List.not_mem_nil,or_false] at hx'
      rcases hx' with rfl|rfl <;> assumption
  have hc' := oddJoin hp hq ha (fun x h h' => hpt x h (has x h'))
    (fun x h h' => hqt x h (has x h')) hpq
    (by have := posLen hwu p; have := posLen hwv q; have := posLen huv a; omega)
  refine ⟨_,hc',by simpa [Nat.odd_iff] using hao,?_,?_⟩
  · simp only [Walk.length_append,Walk.length_reverse]
    omega
  · let J := (q.support.toFinset.erase w).erase v
    have hsub : ((p.append a).append q.reverse).support.toFinset.erase w ⊆ C ∪ (I ∪ J) := by
      intro x hx'
      simp only [mem_erase,List.mem_toFinset,Walk.mem_support_append_iff,Walk.support_reverse,
        List.mem_reverse] at hx'
      by_cases h : x ∈ C
      · exact mem_union_left _ h
      have hxu : x ≠ u := by rintro rfl; contradiction
      have hxv : x ≠ v := by rintro rfl; contradiction
      simp only [I,J,mem_union,mem_erase,List.mem_toFinset]
      exact .inr (hx'.2.elim (fun d => d.elim (fun k => .inl ⟨hxu,hx'.1,k⟩)
        (fun k => (h (has _ k)).elim)) (fun k => .inr ⟨hxv,hx'.1,k⟩))
    apply (sumCover hy hsub).trans
    have hi := sumCover hy (show I ∪ J ⊆ I ∪ J from Subset.rfl)
    change ∑ x ∈ I, y x ≤ _ at hpc
    change ∑ x ∈ J, y x ≤ _ at hqc
    change ∑ x ∈ C, y x ≤ _ at hcost
    have hφ := (prices n hy).1
    linarith [show 0 ≤ (Hparam n : ℝ) * PhiPrice n y by positivity]

/-! ### Three odd paths in the bipartite case -/

private lemma cheapThree (hn : 3 ≤ n) (hy : ∀ v, 0 ≤ y v) (w : W)
    (hd : gParam n < deg G w) :
    ∃ u v z, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ G.Adj w u ∧ G.Adj w v ∧ G.Adj w z ∧
      y u ≤ 2*PhiPrice n y ∧ y v ≤ 2*PhiPrice n y ∧ y z ≤ 2*PhiPrice n y := by
  have hD := Dlarge hn
  have hL := L4 hn
  have hg := gLarge n
  unfold deg at hd
  obtain ⟨B,hb,hc,hp⟩ := selectHigh (fun u => -y u) (openNbr G w) 3
  rw [min_eq_left (by omega)] at hc
  have aux (u) (hu : u ∈ B) : y u ≤ 2*PhiPrice n y := by
    let S := openNbr G w \ B
    have hs : ∀ v ∈ S, y u ≤ y v := by
      intro v hv
      obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
      exact neg_le_neg_iff.mp (hp v hv hv' u hu)
    have h1 := (charge hy hs n).1
    have hm : (gParam n : ℝ) ≤ 2 * (↑(min S.card (gParam n)) : ℝ) := by
      have hsz : S.card + B.card = (openNbr G w).card := card_sdiff_add_card_eq_card hb
      exact_mod_cast (show gParam n ≤ 2 * min S.card (gParam n) by omega)
    apply le_of_mul_le_mul_left _ (gp n)
    linarith [mul_le_mul_of_nonneg_right hm (hy u)]
  obtain ⟨u,v,z,huv,huz,hvz,rfl⟩ := card_eq_three.mp hc
  have h (x) (hx : x ∈ ({u,v,z} : Finset W)) : G.Adj w x := (mem_filter.mp (hb hx)).2
  exact ⟨u,v,z,huv,huz,hvz,h _ (by simp),h _ (by simp),h _ (by simp),
    aux _ (by simp),aux _ (by simp),aux _ (by simp)⟩

section Parity
omit [Fintype W]
variable {w u v : W}

private lemma walkParity (c : W → Bool) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (p : G.Walk w u) : p.length % 2 = 0 ↔ c w = c u := by
  induction p with
  | nil => simp
  | @cons x z t e q ih =>
    have h := hc x z e
    rw [Walk.length_cons]
    have ht : c x = c t ↔ c z ≠ c t := by
      cases hx : c x <;> cases hz : c z <;> cases h' : c t <;> simp_all
    rw [ht,Ne,← ih]
    omega

private lemma oddLeg (hb : IsBipartite G) (e : G.Adj w u) (e' : G.Adj w v)
    (hne : v ≠ u) (p : G.Walk v u) :
    3 ≤ (Walk.cons e' p).length ∧ (Walk.cons e' p).length % 2 = 1 := by
  obtain ⟨c,hc⟩ := hb
  have ho := mt (walkParity c hc (Walk.cons e' p)).mp (hc _ _ e)
  have h := posLen hne p
  rw [Walk.length_cons] at ho ⊢
  omega

end Parity

variable {w u v : W}

private def BipCycle (n : ℕ) (G : SimpleGraph W) (y : W → ℝ) (w : W) : Prop :=
  ∃ c : G.Walk w w, c.IsCycle ∧ c.length % 4 = 2 ∧ 6 ≤ c.length ∧
    c.length ≤ 2*(Dparam n/16)+2 ∧
    ∑ v ∈ c.support.toFinset.erase w, y v ≤ (Hparam n : ℝ) * PhiPrice n y

private lemma bipPair (hy : ∀ v, 0 ≤ y v) (p q : G.Walk w u) (hp : p.IsPath) (hq : q.IsPath)
    (hdis : ∀ t ∈ p.support, t ∈ q.support → t = w ∨ t = u)
    (hlen : 3 ≤ p.length + q.length) (hup : p.length + q.length ≤ 2*(Dparam n/16)+2)
    (hmod : (p.length + q.length) % 4 = 2)
    (hcost : ∑ v ∈ p.support.toFinset.erase w, y v ≤ (Hparam n : ℝ) * PhiPrice n y / 2)
    (hcost' : ∑ v ∈ q.support.toFinset.erase w, y v ≤ (Hparam n : ℝ) * PhiPrice n y / 2) :
    BipCycle n G y w := by
  refine ⟨_,pairCycle hp hq hdis hlen,by simpa,?_,by simpa,?_⟩
  · rw [Walk.length_append,Walk.length_reverse]
    omega
  · apply (sumCover hy (U := p.support.toFinset.erase w) (V := q.support.toFinset.erase w) ?_).trans
      (by linarith)
    intro x hx
    simp only [mem_union,mem_erase,List.mem_toFinset,Walk.mem_support_append_iff,
      Walk.support_reverse,List.mem_reverse] at hx ⊢
    tauto

private lemma legPrice (hy : ∀ v, 0 ≤ y v) (e : G.Adj w v) (p : G.Walk v u)
    (hv : y v ≤ 2*PhiPrice n y) (hu : y u ≤ 2*PhiPrice n y)
    (hc : ∑ x ∈ (p.support.toFinset.erase v).erase u, y x ≤
      (Hparam n : ℝ) * PhiPrice n y / 16) :
    ∑ x ∈ (Walk.cons e p).support.toFinset.erase w, y x ≤ (Hparam n : ℝ) * PhiPrice n y / 2 := by
  let I := (p.support.toFinset.erase v).erase u
  have h1 := sumCover hy (show ({u} : Finset W) ∪ {v} ⊆ {u} ∪ {v} from Subset.rfl)
  rw [sum_singleton,sum_singleton] at h1
  have h2 : (Walk.cons e p).support.toFinset.erase w ⊆ ({u} ∪ {v}) ∪ I := by
    intro x hx
    simp only [mem_erase,List.mem_toFinset,Walk.support_cons,List.mem_cons] at hx
    simp only [I,mem_union,mem_singleton,mem_erase,List.mem_toFinset]
    by_cases h : x = u
    · exact .inl (.inl h)
    by_cases h' : x = v
    · exact .inl (.inr h')
    exact .inr ⟨h,h',hx.2.resolve_left hx.1⟩
  apply (sumCover hy h2).trans
  change ∑ x ∈ I, y x ≤ _ at hc
  have hh := (prices n hy).1
  linarith [mul_le_mul_of_nonneg_right (largeH n) hh]

private lemma useEdge (hy : ∀ v, 0 ≤ y v) (e : G.Adj w u) (hu : y u ≤ 2*PhiPrice n y)
    {p : G.Walk w u} (hp : p.IsPath) (hl : 3 ≤ p.length)
    (hle : p.length ≤ Dparam n / 16 + 1) (hm : p.length % 4 = 1)
    (hc : ∑ x ∈ p.support.toFinset.erase w, y x ≤ (Hparam n : ℝ)*PhiPrice n y/2) :
    BipCycle n G y w := by
  apply bipPair hy e.toWalk p e.isPath_toWalk hp _ _ _ _ _ hc
  · intro t ht _
    simpa using ht
  · rw [Adj.length_toWalk]; omega
  · rw [Adj.length_toWalk]; omega
  · rw [Adj.length_toWalk]; omega
  · apply (sumMono hy (T := {u}) ?_).trans
    · rw [sum_singleton]
      have hh := (prices n hy).1
      linarith [mul_le_mul_of_nonneg_right (largeH n) hh]
    · intro t ht
      simp only [mem_erase,List.mem_toFinset,Adj.support_toWalk,List.mem_cons,
        List.not_mem_nil,or_false] at ht
      exact mem_singleton.mpr (ht.2.resolve_left ht.1)

/-- Lemma 3.2(3). Use the direct edge if either longer path has length
one modulo four. Otherwise both longer paths have length three modulo four. -/
theorem lemma_3_2_bipartite_cycle (hn : 3 ≤ n) (hb : IsBipartite G)
    (hg : IsUsableForIncidence n G) (hy : ∀ v, 0 ≤ y v) (w : W) :
    ∃ c : G.Walk w w, c.IsCycle ∧ c.length % 4 = 2 ∧ 6 ≤ c.length ∧
      c.length ≤ 2*(Dparam n/16)+2 ∧
      ∑ v ∈ c.support.toFinset.erase w, y v ≤ (Hparam n : ℝ) * PhiPrice n y := by
  obtain ⟨u,v,z,huv,huz,hvz,e,ev,ez,hu,hv,hz⟩ := cheapThree hn hy w (hg.2 w)
  have hD := Dlarge hn
  have hL := L4 hn
  have hG := gLarge n
  have hw := e.ne
  have hwv := ev.ne
  have hwz := ez.ne
  let X : Finset W := {w,z}
  have hX : 16*X.card ≤ gParam n := by
    have hh : X.card ≤ 2 := (card_insert_le w {z}).trans (by simp)
    omega
  obtain ⟨p,hp,hpa,hpl,hpc⟩ := lemma_3_2_path hn hg.1 hg.2 hy hX
    (show v ∉ X by simp [X,hwv.symm,hvz]) (show u ∉ X by simp [X,hw.symm,huz])
  have hpw : w ∉ p.support := fun h => hpa w h (by simp [X])
  have hpz : z ∉ p.support := fun h => hpa z h (by simp [X])
  let Y := insert w (p.support.toFinset.erase u)
  have hY : 16*Y.card ≤ gParam n := by
    have hh : Y.card ≤ p.length+1+1 := (card_insert_le _ _).trans
      (Nat.add_le_add_right (card_erase_le.trans (walkCard p)) _)
    omega
  obtain ⟨q,hq,hqa,hql,hqc⟩ := lemma_3_2_path hn hg.1 hg.2 hy hY
    (show z ∉ Y by simp [Y,hwz.symm,hpz]) (show u ∉ Y by simp [Y,hw.symm])
  have hqw : w ∉ q.support := fun h => hqa w h (mem_insert_self _ _)
  let P := Walk.cons ev p
  let Q := Walk.cons ez q
  have hP : P.IsPath := (Walk.cons_isPath_iff ..).2 ⟨hp,hpw⟩
  have hQ : Q.IsPath := (Walk.cons_isPath_iff ..).2 ⟨hq,hqw⟩
  have hdis : ∀ t ∈ P.support, t ∈ Q.support → t = w ∨ t = u := by
    intro t ht ht'
    by_cases h : t = w
    · exact .inl h
    right
    by_contra h'
    have htp := (List.mem_cons.mp ht).resolve_left h
    have htq := (List.mem_cons.mp ht').resolve_left h
    exact hqa _ htq (mem_insert_of_mem (mem_erase.mpr ⟨h',List.mem_toFinset.mpr htp⟩))
  have hlP : P.length ≤ Dparam n/16 + 1 := by simpa [P]
  have hlQ : Q.length ≤ Dparam n/16 + 1 := by simpa [Q]
  have hp' : 3 ≤ P.length ∧ P.length % 2 = 1 := oddLeg hb e ev huv.symm p
  have hq' : 3 ≤ Q.length ∧ Q.length % 2 = 1 := oddLeg hb e ez huz.symm q
  have hcP := legPrice hy ev p hv hu hpc
  have hcQ := legPrice hy ez q hz hu hqc
  by_cases hm : P.length % 4 = 1
  · exact useEdge hy e hu hP hp'.1 hlP hm hcP
  by_cases hm' : Q.length % 4 = 1
  · exact useEdge hy e hu hQ hq'.1 hlQ hm' hcQ
  exact bipPair hy P Q hP hQ hdis (by omega) (by omega) (by omega) hcP hcQ

end PolylogToughness
