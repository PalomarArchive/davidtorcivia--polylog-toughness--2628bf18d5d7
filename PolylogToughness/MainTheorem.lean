module

public import PolylogToughness.MenusAndPacking
public import PolylogToughness.Thinning
public import PolylogToughness.CutSampling

@[expose] public section

noncomputable section
namespace PolylogToughness
open Finset SimpleGraph Real
open scoped Classical

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S B : Finset V}

def PhysicalTree2048 (G : SimpleGraph V) (A : Finset V) : Prop :=
  A.Nonempty ∧ ∃ T : SimpleGraph A, T ≤ induceFinset G A ∧ T.IsTree ∧ ∀ v, deg T v ≤ 2048

namespace Fresh

omit [Fintype V] in
private lemma route (hd : Disjoint S B) (e : OptionPath G S B) :
    ∃ p : G.Walk e.x.val e.y.val, p.IsPath ∧
      p.support.toFinset = {e.x.val,e.y.val} ∪ e.inside := by
  obtain ⟨x,y,hxy,l,r,hl,hr,hm,_⟩ := e
  have hx : x.val ∉ B := disjoint_left.mp hd x.property
  have hy : y.val ∉ B := disjoint_left.mp hd y.property
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  simp only [OptionPath.inside]
  rcases hl with rfl | ⟨hl,el⟩ <;> rcases hr with rfl | ⟨hr,er⟩
  · have h := hm.resolve_left hne
    refine ⟨.cons h .nil, by simp [hxy], ?_⟩
    ext z
    simp
    tauto
  · have hxr : x.val ≠ r := fun h => hx (h.symm ▸ hr)
    have h := hm.resolve_left hxr
    refine ⟨.cons h (.cons er.symm .nil), ?_, ?_⟩
    · simp [Walk.isPath_def, hxr, hne, er.ne.symm]
    · ext z
      by_cases hz : z = r
      · simp [hz,hr]
      simp [hz]
      tauto
  · have hly : l ≠ y.val := fun h => hy (h ▸ hl)
    have h := hm.resolve_left hly
    refine ⟨.cons el (.cons h .nil), ?_, ?_⟩
    · simp [Walk.isPath_def, el.ne, hne, hly]
    · ext z
      by_cases hz : z = l
      · simp [hz,hl]
      simp [hz]
      tauto
  · have hxr : x.val ≠ r := fun h => hx (h.symm ▸ hr)
    have hly : l ≠ y.val := fun h => hy (h ▸ hl)
    rcases hm with rfl | em
    · refine ⟨.cons el (.cons er.symm .nil), ?_, ?_⟩
      · simp [Walk.isPath_def, el.ne, hne, hly]
      · ext z
        by_cases hz : z = l <;> simp [hz,hl]
    · refine ⟨.cons el (.cons em (.cons er.symm .nil)), ?_, ?_⟩
      · simp [Walk.isPath_def, el.ne, hne, hly, hxr, em.ne, er.ne.symm]
      · ext z
        by_cases hz : z = l <;> by_cases hw : z = r <;> simp [hz,hw,hl,hr]

private def options (G : SimpleGraph V) (hs : S.Nonempty) (hd : Disjoint S B) :
    CutOptions S B (OptionPath G S B) where
  ends := OptionPath.ends
  distinct e := e.ne
  interior := OptionPath.inside
  inside _ := inter_subset_right
  short e := (card_le_card inter_subset_left).trans ((card_insert_le ..).trans (by simp))
  nonempty := hs
  disjoint := hd

private def routes (G : SimpleGraph V) (hs : S.Nonempty) (hd : Disjoint S B) :
    (options G hs hd).Paths G where
  walk e := (route hd e).choose
  simple e := (route hd e).choose_spec.1
  support e := (route hd e).choose_spec.2

def SeedOK (n : ℕ) (G : SimpleGraph V) (S : Finset V) :=
  (∀ I, IsIndepSet G I → fresh_p n * fresh_t n / 2 * I.card ≤ ((Gamma G I ∩ S).card : ℝ)) ∧
  ∀ X ⊆ S, ((undominated G univ (S \ X)).card : ℝ) ≤ 4 * X.card / fresh_p n

private theorem excess (hn : 3 ≤ n) (hs : S.Nonempty) (hd : Disjoint S B)
    (h : SeedOK n G S) (hc : IsTough (induceFinset G (B ∪ S)) (fresh_s n)) :
    (options G hs hd).Excess (fresh_s n) := by
  intro X hx Z hz
  have hb (Y) (hy : Y ⊆ S) :
      ((undominated G B (S \ Y)).card : ℝ) ≤ 4 / fresh_p n * Y.card := by
    rw [div_mul_eq_mul_div]
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ B))))
      (h.2 Y hy)
  have he := lemma_4_2_comp_excess hd.symm (by linarith [fresh_s_ge hn] : 0 < fresh_s n)
    hc hb (fresh_helper_bound hn) X Z hx hz
  have eq : (options G hs hd).surviving X Z = OptionPath.remaining G S B X Z := by
    ext e
    simp [CutOptions.surviving, CutOptions.seeds, options, OptionPath.ends,
      OptionPath.remaining, and_assoc]
  rw [eq]
  exact he.1.trans he.2


variable {Ω Y I : Type*} [Fintype Ω] [Fintype Y] [Fintype I] [DecidableEq I]

private lemma mapMean (μ : FinDist Ω) (f : Ω → Y) (g : Y → ℝ) :
    (μ.map f).expect g = μ.expect (fun x => g (f x)) := by
  unfold FinDist.expect FinDist.map
  simp only [sum_mul, sum_filter]
  rw [sum_comm]
  simp

private lemma asMean (μ : FinDist Ω) (E : Ω → Prop) :
    μ.prob E = μ.expect fun w => if E w then 1 else 0 := by
  simp [FinDist.prob, FinDist.expect, mul_ite]

private lemma mapProb (μ : FinDist Ω) (f : Ω → Y) (E : Y → Prop) :
    (μ.map f).prob E = μ.prob fun w => E (f w) := by
  rw [asMean,mapMean,asMean]

def moment (y : V → ℝ) (A : Finset V) := (2 : ℝ) ^ ((∑ v ∈ A, y v) / 2)
def rate (n : ℕ) := 2 * (fresh_J n : ℝ) / fresh_s n
def budget (n : ℕ) (y : V → ℝ) (S B : Finset V) :=
  moment y S * exp (rate n * ∑ v ∈ B, y v)

omit [Fintype V] in
private lemma moment_le {y : V → ℝ} (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1)
    {A : Finset V} (h : A ⊆ S ∪ B) :
    moment y A ≤ moment y S * moment y B := by
  unfold moment
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← add_div]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have ha := sum_le_sum_of_subset_of_nonneg h (f := y) (fun v _ _ => (hy v).1)
  have hb : (∑ v ∈ S ∪ B, y v) + (∑ v ∈ S ∩ B, y v) = (∑ v ∈ S, y v) + ∑ v ∈ B, y v := sum_union_inter
  have hc : 0 ≤ ∑ v ∈ S ∩ B, y v := sum_nonneg fun v _ => (hy v).1
  linarith

def Built (G : SimpleGraph V) (S B A : Finset V) :=
  PhysicalTree2048 G A ∧ S ⊆ A ∧ A ⊆ S ∪ B

/-- A round records the proposed vertex set and all retained copies,
indexed by the directed option path and the copy number. -/
abbrev Draw (n : ℕ) (V : Type*) :=
  Finset V × Finset ((V × V × V × V) × Fin (fresh_J n))

private def pathKey (G : SimpleGraph V) (S B : Finset V) :
    OptionPath G S B ↪ V × V × V × V where
  toFun e := (e.x.val,e.l,e.r,e.y.val)
  inj' := by
    rintro ⟨x,y,h,l,r,_,_,_,_⟩ ⟨x',y',h',l',r',_,_,_,_⟩
    simp only [Prod.mk.injEq,Subtype.val_inj]
    rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

private def draw {E : Type*} [Fintype E] [DecidableEq E]
    (D : CutOptions S B E) (p : D.Paths G) (key : E ↪ V × V × V × V) (n : ℕ) (he : D.Excess (fresh_s n)) :
    FinDist (Draw n V) :=
  let μ := (lemma_4_4_tree_mixture D he).choose
  let hx := (lemma_4_4_tree_mixture D he).choose_spec.2.1
  (copyDist (J := fresh_J n) (D.marginal μ) hx).map fun w =>
    (if h : CutOptions.PhysicalSuccess p w then D.expandedVerts h.choose else ∅,
      (retained w).map (key.prodMap (Function.Embedding.refl _)))

private theorem sampling {E : Type*} [Fintype E] [DecidableEq E]
    (D : CutOptions S B E) (p : D.Paths G) (key : E ↪ V × V × V × V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (he : D.Excess (fresh_s n)) :
    let κ := draw D p key n he
    κ.prob (fun A => ¬ Built G S B A.1) ≤ (n : ℝ)^(-16 : ℤ) ∧
      ∀ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) →
        κ.expect (fun a => moment y a.1) ≤ budget n y S B := by
  let μ := (lemma_4_4_tree_mixture D he).choose
  have hl := (lemma_4_4_tree_mixture D he).choose_spec.1
  have hx := (lemma_4_4_tree_mixture D he).choose_spec.2.1
  let ν := copyDist (J := fresh_J n) (D.marginal μ) hx
  let F := fun w : CopyOutcome E (fresh_J n) =>
    if h : CutOptions.PhysicalSuccess p w then D.expandedVerts h.choose else ∅
  have sub (w) : F w ⊆ S ∪ D.helpers w := by
    unfold F
    split
    next h => exact h.choose_spec.2.2.1
    exact empty_subset _
  unfold draw
  dsimp only
  constructor
  · rw [mapProb]
    refine le_trans (ν.prob_mono ?_) (lemma_4_4_physical D p hn hv (fresh_s_ge hn) μ hl).le
    intro w hf h
    apply hf
    rw [dif_pos h]
    obtain ⟨_,hs,hu,hg,ht,hd⟩ := h.choose_spec
    refine ⟨⟨D.nonempty.mono hs,_,fun _ _ had => hg had,ht,hd⟩,hs,hu.trans ?_⟩
    apply union_subset_union_right
    exact biUnion_subset.mpr fun e _ => D.inside e.1
  · intro y hy
    rw [mapMean]
    refine le_trans (ν.expect_mono (fun w => moment_le hy (sub w))) ?_
    rw [ν.expect_const_mul]
    exact mul_le_mul_of_nonneg_left (lemma_4_4_helper_mgf _ D _ hx hl.2 y hy)
      (by unfold moment; positivity)

def Ready (n : ℕ) (G : SimpleGraph V) (U W S B : Finset V) :=
  SeedOK n G S ∧ fresh_p n * fresh_t n / 2 ≤ (U ∩ S).card ∧
    fresh_p n * fresh_t n / 2 ≤ (W ∩ S).card ∧
    IsTough (induceFinset G (B ∪ S)) (fresh_s n) ∧ Disjoint S B

private theorem tpos (hn : 3 ≤ n) : 0 < fresh_t n := by
  rw [fresh_t_closed]
  have := Lparam_ge_four hn
  have := Aparam_ge_three hn
  positivity

private theorem seed_ne (hn : 3 ≤ n) {U W : Finset V} (h : Ready n G U W S B) :
    S.Nonempty := by
  have ht := tpos hn
  have hp := fresh_p_pos hn
  have he : (0:ℝ) < (U ∩ S).card := lt_of_lt_of_le (by positivity) h.2.1
  exact (card_pos.mp (Nat.cast_pos.mp he)).mono inter_subset_right

def kernel (G : SimpleGraph V) (hn : 3 ≤ n) (_hv : Fintype.card V ≤ n)
    (U W S B : Finset V) : FinDist (Draw n V) :=
  if h : Ready n G U W S B then
    draw _ (routes G (seed_ne hn h) h.2.2.2.2) (pathKey G S B) n (excess hn _ _ h.1 h.2.2.2.1)
  else (FinDist.uniform Unit).map fun _ => (∅,∅)

private theorem kernelSpec (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W S B : Finset V) :
    let κ := kernel G hn hv U W S B
    (Ready n G U W S B → κ.prob (fun A => ¬ Built G S B A.1) ≤ (n : ℝ)^(-16 : ℤ)) ∧
      ∀ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) →
        κ.expect (fun a => moment y a.1) ≤ budget n y S B := by
  unfold kernel
  split
  next h =>
    obtain ⟨ha,hb⟩ := sampling _ (routes G (seed_ne hn h) h.2.2.2.2) (pathKey G S B) hn hv
      (excess hn _ _ h.1 h.2.2.2.1)
    exact ⟨fun _ => ha,hb⟩
  next h =>
    refine ⟨fun he => (h he).elim,?_⟩
    intro y hy
    rw [mapMean, FinDist.expect_const]
    simp only [moment,sum_empty,zero_div,Real.rpow_zero]
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_rpow (by norm_num)
        (div_nonneg (sum_nonneg fun v _ => (hy v).1) (by norm_num))
    · have hs := fresh_s_ge hn
      exact Real.one_le_exp (mul_nonneg (by unfold rate; positivity)
        (sum_nonneg fun v _ => (hy v).1))


abbrev Label (n : ℕ) := Option (Fin (fresh_R n) × Bool)
abbrev Outcome (n : ℕ) (V : Type*) := (V → Label n) × (Fin (fresh_R n) → Draw n V)

def labelLaw (hn : 3 ≤ n) : FinDist (Label n) where
  w a := match a with
    | none => 1 - fresh_R n * (fresh_p n + fresh_f n)
    | some (_,true) => fresh_p n
    | some (_,false) => fresh_f n
  nonneg := by
    rintro (_ | ⟨_,_ | _⟩)
    · linarith [fresh_rate hn]
    · exact (fresh_p_pos hn).le.trans (fresh_p_lt_f hn).le
    · exact (fresh_p_pos hn).le
  sum_one := by simp [Fintype.sum_option,Fintype.sum_prod_type]; ring

variable {U W : Finset V}
def pool (a : V → Label n) (i : Fin (fresh_R n)) (b : Bool) :=
  univ.filter fun v => a v = some (i,b)

def coins (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W : Finset V) (a : V → Label n) (i : Fin (fresh_R n)) :=
  kernel G hn hv U W (pool a i true) (pool a i false)

end Fresh

open Fresh

/-- One independent exclusive label per vertex. Conditional on the labels,
each round has its own product of copy coins. Revealing these draws in order
and discarding the proposed trees from the first failure implements stopping. -/
def freshPoolDist (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W : Finset V) : FinDist (Outcome n V) :=
  (FinDist.pi fun _ : V => labelLaw hn).bind fun a => FinDist.pi (coins G hn hv U W a)

namespace Fresh

def Pass (G : SimpleGraph V) (U W : Finset V) (w : Outcome n V) (i : Fin (fresh_R n)) :=
  Ready n G U W (pool w.1 i true) (pool w.1 i false) ∧
    Built G (pool w.1 i true) (pool w.1 i false) (w.2 i).1

/-- The vertex set of the selected physical tree, empty from the first failure. -/
def tree (G : SimpleGraph V) (U W : Finset V) (w : Outcome n V) (i : Fin (fresh_R n)) :=
  if ∀ j ≤ i, Pass G U W w j then (w.2 i).1 else ∅

/-- Union of rounds remaining after exactly k rounds have been revealed. -/
def tail (G : SimpleGraph V) (U W : Finset V) (k : ℕ) (w : Outcome n V) :=
  (univ.filter fun i : Fin (fresh_R n) => k ≤ i.val).biUnion (tree G U W w)

variable {Ω Y I : Type*} [Fintype Ω] [Fintype Y] [Fintype I] [DecidableEq I]
  {U W : Finset V}

private theorem probLaw (μ : FinDist Ω) (ν : FinDist Y) (f : Ω → Y)
    (h : ∀ y, μ.prob (fun x => f x = y) = ν.w y) (E : Y → Prop) :
    μ.prob (fun x => E (f x)) = ν.prob E := by
  have he : μ.map f = ν := by
    have hw : (μ.map f).w = ν.w := by
      funext y
      rw [← h]
      simp [FinDist.map,FinDist.prob,sum_filter]
    generalize μ.map f = d at *
    cases d; cases ν; congr
  rw [← mapProb,he]

private theorem iid (μ : FinDist Ω) (f : Ω → Bool) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1)
    (h : μ.prob (fun w => f w = true) = p) (E : (V → Bool) → Prop) :
    (FinDist.pi (fun _ : V => μ)).prob (fun a => E (fun i => f (a i))) =
      (bernoulliSubsetDist V p hp.le h1).prob E := by
  have hb (b : Bool) : μ.prob (fun w => f w = b) = (FinDist.bernoulli p hp.le h1).w b := by
    cases b
    · have he : (fun w => f w = false) = fun w => ¬ f w = true := by ext; simp
      rw [he,μ.prob_compl,h]
      rfl
    exact h
  apply probLaw _ _ (fun (a : V → Ω) i => f (a i))
  intro y
  change _ = ∏ i, (FinDist.bernoulli p hp.le h1).w (y i)
  simp_rw [← hb]
  unfold FinDist.prob
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  simp only [funext_iff]
  by_cases hw : ∀ i, f (w i) = y i
  · simp [hw,FinDist.pi]
  rw [if_neg hw]
  push Not at hw
  obtain ⟨i,hi⟩ := hw
  exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

private theorem endpoint (hn : 3 ≤ n) (hU : fresh_t n ≤ U.card) :
    (bernoulliSubsetDist V (fresh_p n) (fresh_p_pos hn).le (fresh_p_lt_one hn).le).prob
      (fun a => ¬ fresh_p n * fresh_t n / 2 ≤ ((U ∩ subsetOfBool a).card : ℝ)) ≤
        exp (-(fresh_p n * fresh_t n) / 8) := by
  have hp := fresh_p_pos hn
  let X := fun (v : V) (b : Bool) => if v ∈ U ∧ b = true then (1 : ℝ) else 0
  have hμ : (∑ v, (FinDist.bernoulli (fresh_p n) hp.le (fresh_p_lt_one hn).le).expect
      (X v)) = fresh_p n * U.card := by simp [X, FinDist.expect, FinDist.bernoulli,mul_comm]
  have hc := exp_tail_indep_lower (fun _ : V =>
    FinDist.bernoulli (fresh_p n) hp.le (fresh_p_lt_one hn).le) X
    (by intro v b; unfold X; split <;> simp) hμ
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hU) hp.le
  refine le_trans (FinDist.prob_mono _ ?_) ((hc.1.trans hc.2).trans (exp_le_exp.mpr (by linarith)))
  intro a ha
  have eq : (∑ v, X v (a v)) = ((U ∩ subsetOfBool a).card : ℝ) := by
    unfold X
    rw [sum_boole]
    congr 2
    ext
    simp [subsetOfBool]
  rw [eq]
  linarith

private theorem readyProb (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hg : IsTough G (fresh_t n)) (hnc : ¬ IsCompleteGraph G)
    (hu : fresh_t n ≤ U.card) (hw : fresh_t n ≤ W.card) (i : Fin (fresh_R n)) :
    (FinDist.pi fun _ : V => labelLaw hn).prob
      (fun a => ¬ Ready n G U W (pool a i true) (pool a i false)) ≤
      (n:ℝ)^(-12:ℤ) + (n:ℝ)^(-20:ℤ) + 2 * exp (-(fresh_p n * fresh_t n) / 8) := by
  have hp := fresh_p_pos hn
  have hp1 := (fresh_p_lt_one hn).le
  have hf := hp.trans (fresh_p_lt_f hn)
  have ht : (0:ℝ) < fresh_t n := by exact_mod_cast tpos hn
  let c := fresh_p n + fresh_f n
  have hc : 0 < c := add_pos hp hf
  have hc1 : c ≤ 1 := by
    have hr : (1:ℝ) ≤ fresh_R n := by
      exact_mod_cast (show 1 ≤ fresh_R n by unfold fresh_R; have := Lparam_ge_four hn; omega)
    have hr' := fresh_rate hn
    change (fresh_R n : ℝ) * c < 1/2 at hr'
    nlinarith
  let flag := fun (b : Bool) (a : Label n) => decide (a = some (i,b))
  let both := fun a => flag true a || flag false a
  have hflag : (labelLaw hn).prob (fun a => flag true a = true) = fresh_p n := by
    simp [FinDist.prob,flag,labelLaw]
  have hboth : (labelLaw hn).prob (fun a => both a = true) = c := by
    unfold FinDist.prob
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp [both,flag,labelLaw,c,sum_add_distrib]
  have hse := lemma_4_2_seed_proj hv (tpos hn) (hg.gamma_indep_ge ht.le hnc) hp hp1
    (fresh_pt_ge hn)
  have hz : fresh_f n ^ 2 * fresh_t n ≤ c ^ 2 * fresh_t n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf.le (by unfold c; linarith) _) ht.le
  have hth := lemma_4_1_thinning hn hv ht hg hc hc1 ((fresh_f2t hn).trans hz)
  let μ := FinDist.pi fun _ : V => labelLaw hn
  have lift (E : Finset V → Prop) :
      μ.prob (fun a => E (pool a i true)) =
      (bernoulliSubsetDist V _ hp.le hp1).prob (fun a => E (subsetOfBool a)) := by
    simpa [subsetOfBool,pool,flag,μ] using
      iid (labelLaw hn) (flag true) hp hp1 hflag (fun a : V → Bool => E (subsetOfBool a))
  have eq (a : V → Label n) : subsetOfBool (fun v => both (a v)) =
      pool a i false ∪ pool a i true := by ext; simp [subsetOfBool,pool,both,flag,or_comm]
  let E := fun a : V → Bool => ¬ IsTough (induceFinset G (subsetOfBool a)) (c^2*fresh_t n/1024)
  let bad := fun (D : Finset V) (a : V → Label n) =>
    ¬ fresh_p n * fresh_t n / 2 ≤ ((D ∩ pool a i true).card : ℝ)
  have hb (D : Finset V) (hd : fresh_t n ≤ D.card) :
      μ.prob (bad D) ≤ exp (-(fresh_p n * fresh_t n) / 8) :=
    (lift (fun S => ¬ fresh_p n * fresh_t n / 2 ≤ ((D ∩ S).card : ℝ))).le.trans (endpoint hn hd)
  have h₁ := (iid (labelLaw hn) both hc hc1 hboth E).le.trans hth
  have h₂ := (lift (fun S => ¬ SeedOK n G S)).le.trans hse
  have h₃ := (μ.prob_union_le (bad U) (bad W)).trans (add_le_add (hb U hu) (hb W hw))
  rw [two_mul]
  refine le_trans (μ.prob_mono ?_) ((μ.prob_union_le _ _).trans
    (add_le_add ((μ.prob_union_le _ _).trans (add_le_add h₁ h₂)) h₃))
  intro a ha
  by_contra! h
  apply ha
  have hthin : IsTough (induceFinset G (subsetOfBool (fun v => both (a v)))) (c^2*fresh_t n/1024) :=
    not_not.mp h.1.1
  rw [eq] at hthin
  exact ⟨h.1.2,not_not.mp h.2.1,not_not.mp h.2.2,
    IsTough.mono (by unfold fresh_s; linarith) hthin,
    disjoint_left.mpr (by simp [pool]; grind)⟩


private lemma piMean (μ : I → FinDist Ω) (f : I → Ω → ℝ) :
    (FinDist.pi μ).expect (fun a => ∏ i, f i (a i)) = ∏ i, (μ i).expect (f i) := by
  simp only [FinDist.pi, FinDist.expect, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

private lemma singleMean (μ : I → FinDist Ω) (i : I) (f : Ω → ℝ) :
    (FinDist.pi μ).expect (fun a => f (a i)) = (μ i).expect f := by
  have h := piMean μ (fun j x => if j = i then f x else 1)
  rw [prod_eq_single i] at h
  · simpa using h
  · intro j _ hj
    simp [hj, FinDist.expect_const]
  · simp

private lemma bindMean (μ : FinDist Ω) (κ : Ω → FinDist Y) (f : Ω × Y → ℝ) :
    (μ.bind κ).expect f = μ.expect fun a => (κ a).expect fun b => f (a,b) := by
  simp [FinDist.expect,FinDist.bind,Fintype.sum_prod_type,mul_sum,mul_assoc]

private lemma passProb (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hg : IsTough G (fresh_t n)) (hnc : ¬ IsCompleteGraph G)
    (hu : fresh_t n ≤ U.card) (hw : fresh_t n ≤ W.card) (i : Fin (fresh_R n)) :
    (freshPoolDist G hn hv U W).prob (fun w => ¬ Pass G U W w i) ≤
      (n:ℝ)^(-12:ℤ) + (n:ℝ)^(-20:ℤ) + 2 * exp (-(fresh_p n * fresh_t n) / 8) +
      (n:ℝ)^(-16:ℤ) := by
  let μ := FinDist.pi fun _ : V => labelLaw hn
  refine le_trans ?_ (add_le_add_left (readyProb hn hv hg hnc hu hw i) _)
  rw [freshPoolDist,asMean,bindMean,asMean,← μ.expect_const ((n:ℝ)^(-16:ℤ)),
    ← FinDist.expect_add]
  apply μ.expect_mono
  intro a
  let S := pool a i true
  let B := pool a i false
  let κ := coins G hn hv U W a
  let E := fun t : Draw n V => ¬ (Ready n G U W S B ∧ Built G S B t.1)
  erw [singleMean κ i (fun t => @ite ℝ (E t) (Classical.propDecidable _) 1 0)]
  change (κ i).expect _ ≤ (@ite ℝ (¬ Ready n G U W S B) (Classical.propDecidable _) 1 0) + _
  unfold E
  by_cases h : Ready n G U W S B
  · rw [if_neg (not_not.mpr h), zero_add]
    rw [← asMean]
    apply le_trans (FinDist.prob_mono _ _) ((kernelSpec G hn hv U W S B).1 h)
    exact fun t ht hb => ht ⟨h,hb⟩
  · simp [h,FinDist.expect_const]

def Successful (G : SimpleGraph V) (U W : Finset V) (w : Outcome n V) :=
  (∀ i, Pass G U W w i) ∧ Pairwise (fun i j => Disjoint (tree G U W w i) (tree G U W w j)) ∧
  ∀ i, let A := tree G U W w i
       let S := pool w.1 i true
       PhysicalTree2048 G A ∧ S ⊆ A ∧
       (∀ I, IsIndepSet G I → fresh_p n * fresh_t n / 2 * I.card ≤
         ((Gamma G I ∩ S).card : ℝ) ∧
         2 * fresh_h n * I.card ≤ (Gamma G I ∩ S).card ∧
         2 * fresh_h n * I.card ≤ (Gamma G I ∩ A).card) ∧
       fresh_p n * fresh_t n / 2 ≤ (U ∩ S).card ∧ fresh_p n * fresh_t n / 2 ≤ (W ∩ S).card

private theorem success (hn : 3 ≤ n) (w : Outcome n V) (h : ∀ i, Pass G U W w i) :
    Successful G U W w := by
  have eq (i) : tree G U W w i = (w.2 i).1 := if_pos fun j _ => h j
  refine ⟨h,?_,?_⟩
  · intro i j hnij
    rw [eq,eq]
    refine Disjoint.mono (h i).2.2.2 (h j).2.2.2 ?_
    simp only [Finset.disjoint_left,mem_union,pool,mem_filter,mem_univ,true_and]
    grind
  intro i
  rw [eq]
  obtain ⟨⟨hs,hu,hw,_⟩,ht,sub,_⟩ := h i
  refine ⟨ht,sub,fun I hi => ⟨hs.1 I hi,?_⟩,hu,hw⟩
  have hh := (mul_le_mul_of_nonneg_right (fresh_pt_half hn) (Nat.cast_nonneg I.card)).trans
    (hs.1 I hi)
  have hc := card_le_card (inter_subset_inter (Subset.refl (Gamma G I)) sub)
  exact ⟨by exact_mod_cast hh,le_trans (by exact_mod_cast hh : 2 * fresh_h n * I.card ≤ _) hc⟩

private theorem successProb (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hg : IsTough G (fresh_t n)) (hnc : ¬ IsCompleteGraph G)
    (hu : fresh_t n ≤ U.card) (hw : fresh_t n ≤ W.card) (hr : fresh_R n ≤ n) :
    (freshPoolDist G hn hv U W).prob (fun w => ¬ Successful G U W w) ≤ 1/16 := by
  let μ := freshPoolDist G hn hv U W
  refine (μ.prob_mono ?_).trans ((μ.prob_biUnion_le univ
    (fun i w => ¬ Pass G U W w i)).trans ?_)
  · intro w hf
    by_contra! h
    exact hf (success hn w (fun i => h i (mem_univ i)))
  · refine (sum_le_sum (fun i _ => passProb hn hv hg hnc hu hw i)).trans ?_
    simpa [mul_add] using (lemma_4_5_error_sum hn hr).le


def reveal (k : ℕ) : Label n → Label n
  | none => none
  | some (i,b) => if i.val < k then some (i,b) else none

/-- The exposed labels and copy outcomes of rounds with index less than k. -/
def history (k : ℕ) (w : Outcome n V) : Outcome n V :=
  (fun v => reveal k (w.1 v), fun i => if i.val < k then w.2 i else (∅,∅))

private def ind (P : Prop) : ℝ := if P then 1 else 0

private lemma ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp

omit [DecidableEq I] in
private lemma prodInd (P : I → Prop) : (∏ i, ind (P i)) = ind (∀ i, P i) := by
  unfold ind
  rw [prod_ite_zero]
  simp

private lemma indMean (μ : FinDist Ω) (E : Ω → Prop) :
    μ.expect (fun a => ind (E a)) = μ.prob E := (asMean μ E).symm

private def factor (i : Fin (fresh_R n)) (x : ℝ) (a : Label n) :=
  (if a = some (i,true) then (2:ℝ)^(x/2) else 1) *
  (if a = some (i,false) then exp (rate n * x) else 1)

omit [DecidableEq V] in
private lemma budgetProd (i : Fin (fresh_R n)) (y : V → ℝ) (a : V → Label n) :
    budget n y (pool a i true) (pool a i false) = ∏ v, factor i (y v) (a v) := by
  simp only [budget,moment,pool,factor,prod_mul_distrib,← prod_filter,div_eq_mul_inv,sum_mul,
    Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2), mul_sum, Real.exp_sum]

private lemma factorExcess (hn : 3 ≤ n) {x : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) :
    fresh_p n * ((2:ℝ)^(x/2) - 1) + fresh_f n * (exp (rate n * x) - 1) ≤
      3 * fresh_p n * x / 2 := by
  have hp := fresh_p_pos hn
  have hf := hp.trans (fresh_p_lt_f hn)
  have hs : 0 < fresh_s n := by linarith [fresh_s_ge hn]
  have hr : 0 ≤ rate n := by unfold rate; positivity
  have hr' : rate n ≤ 1/4 := fresh_moment_rate hn
  have ha := two_rpow_le_one_add (a := x/2) (by linarith [hx.1]) (by linarith [hx.2])
  have hz : 0 ≤ rate n * x := mul_nonneg hr hx.1
  have hz' : rate n * x ≤ 1/4 := by nlinarith [hx.2]
  have he : exp (rate n * x) - 1 ≤ 2 * (rate n * x) := by
    have hh := mul_le_mul_of_nonneg_right (one_add_le_exp (-(rate n * x)))
      (exp_pos (rate n * x)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hh
    nlinarith [mul_nonneg hz (show 0 ≤ 1/4 - rate n * x by linarith)]
  have hab : 4 * fresh_f n * rate n ≤ fresh_p n := by
    unfold rate
    convert (fresh_p_bounds hn).1 using 1
    ring
  linarith [mul_le_mul_of_nonneg_left ha hp.le, mul_le_mul_of_nonneg_left he hf.le,
    mul_le_mul_of_nonneg_right hab hx.1, mul_nonneg hp.le hx.1]

private lemma labelMean (hn : 3 ≤ n) (i : Fin (fresh_R n)) (l : Label n)
    {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) :
    let μ := labelLaw hn
    let g := fun a : Label n => ind (reveal i.val a = l)
    μ.expect (fun a => g a * factor i x a) ≤ exp (3 * fresh_p n * x) * μ.expect g := by
  intro μ g
  let c := 3 * fresh_p n * x
  have hc : 0 ≤ c := mul_nonneg (by have := fresh_p_pos hn; positivity) hx.1
  have hg : 0 ≤ μ.expect g := sum_nonneg fun a _ => mul_nonneg (μ.nonneg a) (ind_nn _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (one_add_le_exp c) hg)
  rw [add_mul,one_mul]
  by_cases hl : l = none
  · subst l
    have hlo : 1/2 ≤ μ.expect g := by
      have h := single_le_sum (f := fun a => μ.w a * g a)
        (fun a _ => mul_nonneg (μ.nonneg a) (ind_nn _)) (mem_univ none)
      refine le_trans ?_ h
      simp [μ,labelLaw,g,reveal,ind]
      linarith [fresh_rate hn]
    have eq : μ.expect (fun a => g a * factor i x a) = μ.expect g +
        (fresh_p n * ((2:ℝ)^(x/2) - 1) + fresh_f n * (exp (rate n * x) - 1)) := by
      have he (a : Label n) : μ.w a * (g a * factor i x a) =
          μ.w a * g a + ((if a = some (i,true) then fresh_p n * ((2:ℝ)^(x/2) - 1) else 0)
            + (if a = some (i,false) then fresh_f n * (exp (rate n*x) - 1) else 0)) := by
        by_cases h : a = some (i,true)
        · simp [h,g,μ,labelLaw,reveal,ind,factor]; ring
        by_cases h' : a = some (i,false)
        · simp [h',g,μ,labelLaw,reveal,ind,factor]; ring
        simp [h,h',factor]
      simp [FinDist.expect,he,sum_add_distrib]
    rw [eq]
    refine add_le_add le_rfl ((factorExcess hn hx).trans ?_)
    change c / 2 ≤ _
    nlinarith
  · have eq (a : Label n) : g a * factor i x a = g a := by
      by_cases h : a = some (i,true)
      · simp [g,h,reveal,ind,Ne.symm hl]
      by_cases h' : a = some (i,false)
      · simp [g,h',reveal,ind,Ne.symm hl]
      simp [h,h',factor]
    simp only [eq]
    exact le_add_of_nonneg_right (mul_nonneg hc hg)

private lemma labelsMean (hn : 3 ≤ n) (i : Fin (fresh_R n)) (l : V → Label n)
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1) :
    let μ := FinDist.pi fun _ : V => labelLaw hn
    let g := fun a : V → Label n => ind (∀ v, reveal i.val (a v) = l v)
    μ.expect (fun a => g a * budget n y (pool a i true) (pool a i false)) ≤
      exp (3 * fresh_p n * ∑ v, y v) * μ.expect g := by
  intro μ g
  let f := fun v (a : Label n) => ind (reveal i.val a = l v)
  have eq (a) : g a = ∏ v, f v (a v) := (prodInd _).symm
  rw [show μ.expect g = μ.expect (fun a => ∏ v, f v (a v)) from congrArg μ.expect (funext eq)]
  simp only [eq,budgetProd,← prod_mul_distrib]
  rw [piMean (fun _ : V => labelLaw hn) (fun v a => f v a * factor i (y v) a),
    piMean (fun _ : V => labelLaw hn) f, mul_sum,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod ?_ (fun v _ => labelMean hn i (l v) (hy v))
  intro v _
  apply sum_nonneg
  intro a _
  refine mul_nonneg ((labelLaw hn).nonneg a) (mul_nonneg (ind_nn _) ?_)
  unfold factor
  split_ifs <;> positivity


private lemma piPast {m : ℕ} (κ : Fin m → FinDist Ω) (t : Fin m → Ω)
    (i : Fin m) (f : Ω → ℝ) :
    (FinDist.pi κ).expect (fun b => ind (∀ j < i, b j = t j) * f (b i)) =
      (∏ j : Fin m, if j < i then (κ j).w (t j) else 1) * (κ i).expect f := by
  let g := fun j x => ind (j < i → x = t j)
  let r := fun j x => if j = i then f x else 1
  have eq (b : Fin m → Ω) : ind (∀ j < i, b j = t j) * f (b i) =
      ∏ j, (g j (b j) * r j (b j)) := by rw [prod_mul_distrib]; simp [g,r,prodInd]
  simp only [eq]
  rw [piMean κ (fun j x => g j x * r j x)]
  have he (j : Fin m) : (κ j).expect (fun x => g j x * r j x) =
      (if j < i then (κ j).w (t j) else 1) * (if j = i then (κ i).expect f else 1) := by
    by_cases hj : j = i
    · simp [hj,g,r,ind]
    by_cases hj' : j < i
    · simp [hj,hj',g,r,ind,FinDist.expect,mul_ite]
    simp [hj,hj',g,r,ind,FinDist.expect_const]
  simp only [he,prod_mul_distrib]
  simp

omit [Fintype V] [DecidableEq V] in
private lemma histEq (i : Fin (fresh_R n)) (w z : Outcome n V) :
    history i.val w = history i.val z ↔
      (∀ v, reveal i.val (w.1 v) = reveal i.val (z.1 v)) ∧ (∀ j < i, w.2 j = z.2 j) := by
  simp only [history,Prod.mk.injEq,funext_iff]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_,fun h j => ?_⟩
  · simpa [show j.val < i.val from hj] using h j
  by_cases hj : j.val < i.val
  · simp [hj,h j hj]
  simp [hj]

omit [DecidableEq V] in
private lemma samePool (k : ℕ) (a d : V → Label n)
    (h : ∀ v, reveal k (a v) = reveal k (d v))
    (j : Fin (fresh_R n)) (hj : j.val < k) (b : Bool) :
    pool a j b = pool d j b := by
  have eq (l : Label n) : reveal k l = some (j,b) ↔ l = some (j,b) := by
    cases l with
    | none => simp [reveal]
    | some p =>
      obtain ⟨i,c⟩ := p
      by_cases hi : i.val < k
      · simp [reveal,hi]
      · have hn : i ≠ j := by rintro rfl; contradiction
        simp [reveal,hi,hn]
  ext v
  simp only [pool,mem_filter,mem_univ,true_and]
  rw [← eq (a v),← eq (d v),h]

private def likelihood (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W : Finset V) (i : Fin (fresh_R n)) (z : Outcome n V) :=
  ∏ j, if j < i then (coins G hn hv U W z.1 j).w (z.2 j) else 1

private lemma splitMean (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W : Finset V) (i : Fin (fresh_R n)) (z : Outcome n V) (f : Draw n V → ℝ) :
    (freshPoolDist G hn hv U W).expect
      (fun w => ind (history i.val w = history i.val z) * f (w.2 i)) =
    likelihood G hn hv U W i z * (FinDist.pi fun _ : V => labelLaw hn).expect
      (fun a => ind (∀ v, reveal i.val (a v) = reveal i.val (z.1 v)) *
        (coins G hn hv U W a i).expect f) := by
  rw [freshPoolDist,bindMean,← FinDist.expect_const_mul]
  congr 1
  funext a
  by_cases h : ∀ v, reveal i.val (a v) = reveal i.val (z.1 v)
  · have eq : (∏ j, if j < i then (coins G hn hv U W a j).w (z.2 j) else 1) =
        likelihood G hn hv U W i z := by
      apply prod_congr rfl
      intro j _
      split
      next hj =>
        simp only [coins,samePool _ a z.1 h j hj]
      rfl
    simp only [histEq,h,implies_true,true_and,show ind True = 1 by simp [ind],one_mul]
    rw [piPast,eq]
  · simp [histEq,h,ind,FinDist.expect_const]

private lemma atomBound (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W : Finset V) (i : Fin (fresh_R n)) (z : Outcome n V)
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1) :
    let μ := freshPoolDist G hn hv U W
    μ.expect (fun w => ind (history i.val w = history i.val z) * moment y (w.2 i).1) ≤
      exp (3 * fresh_p n * ∑ v, y v) * μ.prob (fun w => history i.val w = history i.val z) := by
  intro μ
  have eq := splitMean G hn hv U W i z (fun _ => 1)
  simp only [mul_one,FinDist.expect_const,indMean] at eq
  unfold μ
  rw [splitMean G hn hv U W i z (fun a => moment y a.1),eq,mul_left_comm]
  have hl : 0 ≤ likelihood G hn hv U W i z := by
    apply prod_nonneg
    intro j _
    split
    · exact FinDist.nonneg _ _
    norm_num
  apply mul_le_mul_of_nonneg_left _ hl
  rw [← indMean]
  refine le_trans (FinDist.expect_mono _ ?_)
    (labelsMean hn i (fun v => reveal i.val (z.1 v)) y hy)
  intro a
  exact mul_le_mul_of_nonneg_left ((kernelSpec G hn hv U W _ _).2 y hy) (ind_nn _)


def givenHistory (μ : FinDist (Outcome n V)) (k : ℕ) (z : Outcome n V)
    (h : 0 < μ.prob (fun w => history k w = history k z)) : FinDist (Outcome n V) where
  w w := μ.w w * ind (history k w = history k z) / μ.prob (fun w => history k w = history k z)
  nonneg w := div_nonneg (mul_nonneg (μ.nonneg w) (ind_nn _)) h.le
  sum_one := by
    simp only [div_eq_mul_inv,← sum_mul]
    change μ.expect (fun w => ind (history k w = history k z)) * _ = _
    rw [indMean,mul_inv_cancel₀ h.ne']

private lemma givenMean (μ : FinDist (Outcome n V)) (k : ℕ) (z : Outcome n V)
    (h : 0 < μ.prob (fun w => history k w = history k z)) (f : Outcome n V → ℝ) :
    (givenHistory μ k z h).expect f =
      μ.expect (fun w => ind (history k w = history k z) * f w) /
        μ.prob (fun w => history k w = history k z) := by
  simp only [FinDist.expect,givenHistory,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype V] [DecidableEq V] in
private lemma earlier {k l : ℕ} (hkl : k ≤ l) {w z : Outcome n V}
    (h : history l w = history l z) : history k w = history k z := by
  have eq (w : Outcome n V) : history k (history l w) = history k w := by
    apply Prod.ext
    · funext v
      change reveal k (reveal l (w.1 v)) = _
      change _ = reveal k (w.1 v)
      cases w.1 v with
      | none => rfl
      | some p =>
        obtain ⟨j,b⟩ := p
        by_cases hj : j.val < l
        · simp [reveal,hj]
        simp [reveal,hj,show ¬ j.val < k by omega]
    · funext i
      by_cases hi : i.val < k
      · simp [history,hi,hi.trans_le hkl]
      simp [history,hi]
  rw [← eq w,h,eq]

omit [Fintype Y] in
private lemma weighted (μ : FinDist Ω) (d : Ω → Y) (X Z : Ω → ℝ) (b : ℝ)
    (h : ∀ z, μ.expect (fun w => ind (d w = d z) * X w) ≤
      b * μ.prob (fun w => d w = d z)) (hz : ∀ w, 0 ≤ Z w)
    (he : ∀ w z, d w = d z → Z w = Z z) :
    μ.expect (fun w => X w * Z w) ≤ b * μ.expect Z := by
  have hd : ∀ w ∈ univ, d w ∈ univ.image d := fun w hw => mem_image_of_mem d hw
  unfold FinDist.expect
  rw [← sum_fiberwise_of_maps_to hd,← sum_fiberwise_of_maps_to hd (fun w => μ.w w * Z w),
    mul_sum]
  apply sum_le_sum
  intro y hy
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  let A := univ.filter fun w => d w = d z
  have ha : (∑ w ∈ A, μ.w w * X w) ≤ b * ∑ w ∈ A, μ.w w := by
    simpa [A,FinDist.expect,FinDist.prob,ind,sum_filter,ite_mul,mul_ite] using h z
  calc
    _ = (∑ w ∈ A, μ.w w * X w) * Z z := by
      rw [sum_mul]
      exact sum_congr rfl fun w hw => by dsimp only; rw [he w z (mem_filter.mp hw).2,mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right ha (hz z)).trans_eq (by
      rw [mul_assoc,sum_mul]
      congr 1
      exact sum_congr rfl fun w hw => by rw [he w z (mem_filter.mp hw).2])

private lemma iterateMean (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W : Finset V) (k : ℕ) (z : Outcome n V)
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1)
    (s : Finset (Fin (fresh_R n))) (hs : ∀ i ∈ s, k ≤ i.val) :
    let μ := freshPoolDist G hn hv U W
    μ.expect (fun w => ind (history k w = history k z) * ∏ j ∈ s, moment y (w.2 j).1) ≤
      exp (s.card * (3 * fresh_p n * ∑ v, y v)) * μ.prob (fun w => history k w = history k z) := by
  intro μ
  induction s using Finset.induction_on_max with
  | empty => simp [indMean]
  | insert i s hlt ih =>
    have hi : i ∉ s := fun h => lt_irrefl i (hlt i h)
    have hk := hs i (mem_insert_self ..)
    let Z := fun w : Outcome n V => ind (history k w = history k z) * ∏ j ∈ s, moment y (w.2 j).1
    have hz (w) : 0 ≤ Z w := mul_nonneg (ind_nn _) (prod_nonneg fun _ _ => by
      unfold moment; positivity)
    have he (w d : Outcome n V) (h : history i.val w = history i.val d) : Z w = Z d := by
      unfold Z
      rw [earlier hk h]
      congr 1
      exact prod_congr rfl fun j hj => by rw [((histEq i w d).mp h).2 j (hlt j hj)]
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [Real.exp_add,mul_comm (exp (_ * _)) (exp _),mul_assoc]
    have ha := weighted μ (history i.val) (fun w => moment y (w.2 i).1) Z _
      (fun d => atomBound G hn hv U W i d y hy) hz he
    refine le_trans ?_ (ha.trans (mul_le_mul_of_nonneg_left
      (ih (fun j hj => hs j (mem_insert_of_mem hj))) (exp_pos _).le))
    exact μ.expect_mono fun w => (mul_left_comm ..).le

private lemma unionMoment (G : SimpleGraph V) (U W : Finset V) (w : Outcome n V)
    (y : V → ℝ) (hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (s : Finset (Fin (fresh_R n))) :
    moment y (s.biUnion (tree G U W w)) ≤ ∏ i ∈ s, moment y (w.2 i).1 := by
  induction s using Finset.induction_on with
  | empty => simp [moment]
  | insert i s hi ih =>
    rw [biUnion_insert,prod_insert hi]
    have sub : tree G U W w i ⊆ (w.2 i).1 := by unfold tree; split <;> simp
    exact (moment_le hy (union_subset_union sub (Subset.refl _))).trans
      (mul_le_mul_of_nonneg_left ih (by unfold moment; positivity))

private theorem tailBound (G : SimpleGraph V) (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (U W : Finset V) (k : ℕ) (z : Outcome n V)
    (h : 0 < (freshPoolDist G hn hv U W).prob (fun w => history k w = history k z)) :
    PackingTail n (givenHistory (freshPoolDist G hn hv U W) k z h) (tail G U W k) := by
  intro y hy t _
  let s := univ.filter fun i : Fin (fresh_R n) => k ≤ i.val
  let μ := freshPoolDist G hn hv U W
  let ν := givenHistory μ k z h
  have hm : ν.expect (fun w => moment y (tail G U W k w)) ≤ exp (rhoParam n * ∑ v, y v) := by
    refine le_trans (ν.expect_mono (fun w => unionMoment G U W w y hy s)) ?_
    unfold ν
    rw [givenMean,div_le_iff₀ h]
    refine (iterateMean G hn hv U W k z y hy s (fun _ hi => (mem_filter.mp hi).2)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) h.le)
    have hs : (s.card : ℝ) ≤ fresh_R n := by exact_mod_cast (card_le_univ s).trans_eq (Fintype.card_fin _)
    rw [← mul_assoc,← mul_assoc, mul_comm (s.card : ℝ)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (by linarith : 3 * (s.card : ℝ) ≤ 3 * fresh_R n)
        (fresh_p_pos hn).le).trans (fresh_rho hn)) (sum_nonneg fun v _ => (hy v).1)
  have ht : (0:ℝ) < 2 ^ (t/2) := by positivity
  rw [neg_div,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv]
  refine le_trans (ν.prob_mono ?_) ((ν.markov
    (f := fun w => moment y (tail G U W k w)) (by intro; unfold moment; positivity) ht).trans
      (div_le_div_of_nonneg_right hm ht.le))
  intro w hw
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right hw (by norm_num))


def Bounds (n : ℕ) (G : SimpleGraph V) (U W : Finset V) (μ : FinDist (Outcome n V)) : Prop :=
  μ.prob (fun w => ¬ Successful G U W w) ≤ 1/16 ∧
  (∀ (i : Fin (fresh_R n)) (z : Outcome n V)
    (h : 0 < μ.prob (fun w => history i.val w = history i.val z))
    (y : V → ℝ), (∀ v, 0 ≤ y v ∧ y v ≤ 1) →
    (givenHistory μ i.val z h).expect (fun w => moment y (tree G U W w i)) ≤
      exp (3 * fresh_p n * ∑ v, y v)) ∧
  ∀ k ≤ fresh_R n, ∀ (z : Outcome n V) (h : 0 < μ.prob (fun w => history k w = history k z)),
    PackingTail n (givenHistory μ k z h) (tail G U W k)

private theorem bounds (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hg : IsTough G (fresh_t n)) (hnc : ¬ IsCompleteGraph G)
    (hu : fresh_t n ≤ U.card) (hw : fresh_t n ≤ W.card) (hr : fresh_R n ≤ n) :
    Bounds n G U W (freshPoolDist G hn hv U W) := by
  refine ⟨successProb hn hv hg hnc hu hw hr,?_,fun k _ => tailBound G hn hv U W k⟩
  intro i z h y hy
  refine le_trans (FinDist.expect_mono _ (g := fun w => moment y (w.2 i).1) ?_) ?_
  · intro w
    unfold tree
    split
    · exact le_rfl
    simp only [moment,sum_empty,zero_div,rpow_zero]
    exact Real.one_le_rpow (by norm_num) (div_nonneg (sum_nonneg fun v _ => (hy v).1) (by norm_num))
  rw [givenMean,div_le_iff₀ h]
  exact atomBound G hn hv U W i z y hy

/-- An adaptive choice of weights is constant on each atom of the past.
The bound uses the total weight at that history. -/
theorem Bounds.adapted_mgf {μ : FinDist (Outcome n V)} (hb : Bounds n G U W μ)
    (i : Fin (fresh_R n)) (z : Outcome n V)
    (h : 0 < μ.prob (fun w => history i.val w = history i.val z))
    (y : Outcome n V → V → ℝ) (hy : ∀ w v, 0 ≤ y w v ∧ y w v ≤ 1)
    (hp : ∀ w w', history i.val w = history i.val w' → y w = y w') :
    (givenHistory μ i.val z h).expect (fun w => moment (y w) (tree G U W w i)) ≤
      exp (3 * fresh_p n * ∑ v, y z v) := by
  refine le_trans ?_ (hb.2.1 i z h (y z) (hy z))
  rw [givenMean,givenMean]
  refine div_le_div_of_nonneg_right (μ.expect_mono ?_) h.le
  intro w
  by_cases hw : history i.val w = history i.val z
  · rw [hp w z hw]
  simp [ind,hw]

abbrev Rest (u v : V) := {x : V // x ∉ ({u,v} : Finset V)}

def ends (G : SimpleGraph V) (u v a : V) : Finset (Rest u v) :=
  univ.filter fun x => G.Adj a x.val

theorem restLe (u v : V) : Fintype.card (Rest u v) ≤ Fintype.card V :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private lemma degreeRest (G : SimpleGraph V) (u v a : V) :
    deg G a ≤ 2 + (ends G u v a).card := by
  have sub : openNbr G a ⊆ ({u,v} : Finset V) ∪ (ends G u v a).image Subtype.val := by
    intro x hx
    by_cases h : x ∈ ({u,v} : Finset V)
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨⟨x,h⟩,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hx).2⟩,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_insert_le ..).trans (by simp)) card_image_le))

private lemma basics (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hnc : ¬ IsCompleteGraph G) (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40))
    (u v : V) (hne : u ≠ v) :
    let n := Fintype.card V
    IsTough (deleteVerts G {u,v}) (fresh_t n) ∧
    (∀ a, 2 * fresh_t n ≤ (ends G u v a).card) ∧
    4 * fresh_t n ≤ Fintype.card (Rest u v) ∧ fresh_R n ≤ n := by
  let n := Fintype.card V
  have he : (Tparam n : ℝ) / 2^40 = 4 * fresh_t n := by
    rw [← fresh_t_exact n]
    push_cast
    ring
  have hg : IsTough G (4 * fresh_t n) := he ▸ (show IsTough G ((Tparam n : ℝ) / 2^40) from ht)
  have hp : (1 : ℝ) ≤ fresh_t n := by exact_mod_cast tpos hn
  have ha : 8 * fresh_t n + 2 ≤ n := by
    exact_mod_cast (show 8 * (fresh_t n : ℝ) + 2 ≤ n by
      have := hg.card_ge (by positivity) hnc
      change _ ≤ (n:ℝ) at this
      linarith)
  have hc : 2 + Fintype.card (Rest u v) = n := by
    have h := Fintype.card_subtype_compl (fun x => x ∈ ({u,v} : Finset V))
    simp only [Fintype.card_coe,card_pair hne] at h
    change 2 + Fintype.card {x // ¬ x ∈ ({u,v} : Finset V)} = Fintype.card V
    rw [h]
    omega
  refine ⟨?_,?_,by change 4 * fresh_t n ≤ _; omega,?_⟩
  · have hcc : (({u,v} : Finset V).card : ℝ) = 2 := by simp [card_pair hne]
    exact IsTough.mono (by change (fresh_t n : ℝ) ≤ _; linarith)
      (hg.of_deleteVerts {u,v} (by linarith))
  · intro a
    have hd : 8 * fresh_t n ≤ deg G a := by
      exact_mod_cast (show 8 * (fresh_t n : ℝ) ≤ deg G a by
        linarith [hg.min_degree_ge (by positivity) hnc a])
    have := degreeRest G u v a
    have : 1 ≤ fresh_t n := tpos hn
    change 2 * fresh_t n ≤ _
    omega
  · have hl : 1 ≤ Lparam n := by unfold Lparam; omega
    have hA : 1 ≤ Aparam n ^ 8 := Nat.one_le_pow _ _ (by unfold Aparam; omega)
    have hL : Lparam n ≤ Lparam n ^ 6 := Nat.le_self_pow (by decide) _
    have hr : fresh_R n ≤ fresh_t n := by
      have aux (k : ℕ) (hk : 14 ≤ k) : fresh_R n ≤ 2 ^ k * Lparam n ^ 6 * Aparam n ^ 8 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hk) hL).trans
          (Nat.le_mul_of_pos_right _ hA)
      rw [fresh_t_closed]
      exact aux 478 (by decide)
    exact hr.trans (by omega)

end Fresh

/-- Fresh pools on the graph with the two prescribed endpoints removed.
Each conditional inequality is stated on every positive-mass history. -/
theorem lemma_4_5_fresh_pools (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hnc : ¬ IsCompleteGraph G) (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40))
    (u v : V) (hne : u ≠ v) (hq : ¬ IsCompleteGraph (deleteVerts G {u,v})) :
    let n := Fintype.card V
    let Q := deleteVerts G {u,v}
    let U := ends G u v u
    let W := ends G u v v
    IsTough Q (fresh_t n) ∧ 2 * fresh_t n ≤ U.card ∧ 2 * fresh_t n ≤ W.card ∧
      4 * fresh_t n ≤ Fintype.card (Rest u v) ∧
      Bounds n Q U W (freshPoolDist Q hn (restLe u v) U W) := by
  obtain ⟨hg,hdeg,hsize,hr⟩ := basics G hn hnc ht u v hne
  exact ⟨hg,hdeg u,hdeg v,hsize,bounds hn (restLe u v) hg hq
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (hdeg u))
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (hdeg v)) hr⟩


namespace Joining
variable {F : Finset (Segment G)} {D : Finset (NontrivialPath G)} {A : Finset V}

private def Sep (F : Finset (Segment G)) :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x y, (x = p.start ∨ x = p.finish) →
    (y = q.start ∨ y = q.finish) → ¬ G.Adj x y

omit [DecidableEq V] [Fintype V] in
private lemma concat {a b c d : V} (l : G.Walk a b) (r : G.Walk c d)
    (hl : l.IsPath) (hr : r.IsPath) (h : G.Adj b c)
    (hd : ∀ t ∈ l.support, t ∉ r.support) :
    ∃ z : G.Walk a d, z.IsPath ∧
      (∀ t, t ∈ z.support ↔ t ∈ l.support ∨ t ∈ r.support) ∧
      ∀ q, ContainsSubpath l q ∨ ContainsSubpath r q → ContainsSubpath z q := by
  let z := l.append (.cons h r)
  have hz : z.support = l.support ++ r.support := by simp [z,Walk.support_append]
  refine ⟨z,?_,by simp [hz],?_⟩
  · rw [Walk.isPath_def,hz,List.nodup_append]
    exact ⟨hl.support_nodup,hr.support_nodup,by rintro t ht _ ht' rfl; exact hd t ht ht'⟩
  · intro q hq
    unfold ContainsSubpath
    rw [hz]
    rcases hq with hq | hq
    · exact hq.imp (·.trans List.infix_append_left) (·.trans List.infix_append_left)
    exact hq.imp (·.trans List.infix_append_right) (·.trans List.infix_append_right)

omit [Fintype V] [DecidableEq V] in
private lemma bridge (p q r : Segment G)
    (hp : G.Adj p.start r.start) (hq : G.Adj q.start r.finish)
    (hd : ∀ t ∈ p.walk.support, t ∉ q.walk.support)
    (hr : ∀ t ∈ r.walk.support, t ∉ p.walk.support ∧ t ∉ q.walk.support) :
    ∃ z : Segment G, z.start = p.finish ∧ z.finish = q.finish ∧
      (∀ t, t ∈ z.walk.support ↔ (t ∈ p.walk.support ∨ t ∈ q.walk.support) ∨ t ∈ r.walk.support) ∧
      ∀ b, ContainsSubpath p.walk b ∨ ContainsSubpath q.walk b → ContainsSubpath z.walk b := by
  obtain ⟨a,ha,ma,ka⟩ := concat p.walk.reverse r.walk p.simple.reverse r.simple hp
    (fun t ht ht' => (hr t ht').1 (by simpa using ht))
  obtain ⟨b,hb,mb,kb⟩ := concat a q.walk ha q.simple hq.symm
    (fun t ht => ((ma t).mp ht).elim (fun h => hd t (by simpa using h)) (fun h => (hr t h).2))
  refine ⟨⟨_,_,b,hb⟩,rfl,rfl,?_,?_⟩
  · intro t
    simp only [mb,ma,Walk.support_reverse,List.mem_reverse]
    tauto
  intro t ht
  apply kb
  rcases ht with ht | ht
  · left
    apply ka
    left
    rcases ht with ht | ht
    · right; simpa using ht.reverse
    left; simpa using ht.reverse
  exact Or.inr ht

omit [Fintype V] in
private lemma merge (hf : IsPathForest F S D) (he : Sep F)
    (p q : Segment G) (hp : p ∈ F) (hq : q ∈ F) (hn : p ≠ q)
    (r : Segment G) (ha : G.Adj p.start r.start) (hb : G.Adj q.start r.finish)
    (hr : ∀ t ∈ r.walk.support, t ∉ S) :
    ∃ F', IsPathForest F' (S ∪ r.walk.support.toFinset) D ∧ Sep F' ∧
      F'.card + 1 ≤ F.card ∧ ∀ x ∈ F, x ≠ p → x ≠ q → x ∈ F' := by
  have off (a) (h : a ∈ F) (t) (ht : t ∈ r.walk.support) (h' : t ∈ a.walk.support) :=
    hr t ht ((hf.2.1 t).mpr ⟨a,h,h'⟩)
  obtain ⟨z,hzp,hzq,hz,hk⟩ := bridge p q r ha hb
    (fun t ht ht' => hn (hf.1 p hp q hq t ht ht'))
    (fun t ht => ⟨off p hp t ht,off q hq t ht⟩)
  let E := (F.erase p).erase q
  have md (a) : a ∈ E ↔ a ≠ q ∧ a ≠ p ∧ a ∈ F := by simp [E]
  have sub (a) (h : a ∈ E) := ((md a).mp h).2.2
  have dis (a) (h : a ∈ E) (t) (ht : t ∈ z.walk.support) (ht' : t ∈ a.walk.support) : False := by
    obtain ⟨h₁,h₂,h₃⟩ := (md a).mp h
    rcases (hz t).mp ht with (ht | ht) | ht
    · exact h₂ (hf.1 a h₃ p hp t ht' ht)
    · exact h₁ (hf.1 a h₃ q hq t ht' ht)
    exact off a h₃ t ht ht'
  have sep (a) (h : a ∈ E) (x y) (hx : x = z.start ∨ x = z.finish)
      (hy : y = a.start ∨ y = a.finish) : ¬ G.Adj x y := by
    obtain ⟨h₁,h₂,h₃⟩ := (md a).mp h
    rw [hzp,hzq] at hx
    exact hx.elim (fun h => he p hp a h₃ h₂.symm x y (.inr h) hy)
      (fun h => he q hq a h₃ h₁.symm x y (.inr h) hy)
  have keep (x) (hx : x ∈ F) (h₁ : x ≠ p) (h₂ : x ≠ q) : x ∈ insert z E :=
    mem_insert_of_mem ((md x).mpr ⟨h₂,h₁,hx⟩)
  refine ⟨insert z E,⟨?_,?_,?_⟩,?_,?_,keep⟩
  · simp only [mem_insert]
    rintro a (rfl | ha') b (rfl | hb') t ht ht'
    · rfl
    · exact (dis _ hb' t ht ht').elim
    · exact (dis _ ha' t ht' ht).elim
    exact hf.1 _ (sub _ ha') _ (sub _ hb') t ht ht'
  · intro t
    simp only [mem_union,List.mem_toFinset,hf.2.1]
    constructor
    · rintro (⟨a,ha',ht⟩ | ht)
      · by_cases h : a = p
        · subst a; exact ⟨z,mem_insert_self ..,(hz t).mpr (.inl (.inl ht))⟩
        by_cases h' : a = q
        · subst a; exact ⟨z,mem_insert_self ..,(hz t).mpr (.inl (.inr ht))⟩
        exact ⟨a,keep a ha' h h',ht⟩
      exact ⟨z,mem_insert_self ..,(hz t).mpr (.inr ht)⟩
    rintro ⟨a,ha',ht⟩
    rcases mem_insert.mp ha' with rfl | h
    · exact ((hz t).mp ht).imp (fun h => h.elim (fun k => ⟨p,hp,k⟩) (fun k => ⟨q,hq,k⟩)) id
    exact .inl ⟨a,sub a h,ht⟩
  · intro b hb'
    obtain ⟨a,ha',ht⟩ := hf.2.2 b hb'
    by_cases h : a = p
    · subst a; exact ⟨z,mem_insert_self ..,hk b (.inl ht)⟩
    by_cases h' : a = q
    · subst a; exact ⟨z,mem_insert_self ..,hk b (.inr ht)⟩
    exact ⟨a,keep a ha' h h',ht⟩
  · intro a ha' b hb' hne x y hx hy
    rcases mem_insert.mp ha' with rfl | haE <;> rcases mem_insert.mp hb' with rfl | hbE
    · contradiction
    · exact sep b hbE x y hx hy
    · exact fun h => sep a haE y x hy hx h.symm
    exact he a (sub _ haE) b (sub _ hbE) hne x y hx hy
  · have := card_insert_le z E
    have h₁ : E.card < (F.erase p).card := card_erase_lt_of_mem (mem_erase.mpr ⟨hn.symm,hq⟩)
    have h₂ := card_erase_lt_of_mem hp
    omega


omit [Fintype V] in
private lemma mergeList {T : SimpleGraph A} (ht : T ≤ induceFinset G A)
    (f : Segment G → A) (L : List (NontrivialPath T))
    (hd : L.Pairwise fun p q => Disjoint p.vertSet q.vertSet)
    (hf : IsPathForest F S D) (he : Sep F)
    (ho : ∀ r ∈ L, ∀ x ∈ r.vertSet, x.val ∉ S)
    (hm : ∀ r ∈ L, ∀ x, x = r.u ∨ x = r.v → ∃ a ∈ F, f a = x ∧ G.Adj a.start x.val) :
    ∃ F' S', IsPathForest F' S' D ∧ Sep F' ∧ F'.card + L.length ≤ F.card ∧
      S ⊆ S' ∧ S' ⊆ S ∪ A := by
  induction L generalizing F S with
  | nil => exact ⟨F,S,hf,he,le_rfl,Subset.rfl,subset_union_left⟩
  | cons r L ih =>
    obtain ⟨p,hp,ep,ap⟩ := hm r (by simp) r.u (.inl rfl)
    obtain ⟨q,hq,eq,aq⟩ := hm r (by simp) r.v (.inr rfl)
    have hn : p ≠ q := by rintro rfl; exact r.ne (ep.symm.trans eq)
    let g : T →g G := ⟨Subtype.val,fun h => ht h⟩
    let t : Segment G := ⟨_,_,r.walk.map g,Walk.IsPath.map (f := g) Subtype.val_injective r.isPath⟩
    have mt (v) : v ∈ t.walk.support ↔ ∃ x ∈ r.vertSet, x.val = v := by
      simp only [t,Walk.support_map,List.mem_map,NontrivialPath.vertSet,List.mem_toFinset]
      rfl
    have off (v) (h : v ∈ t.walk.support) : v ∉ S := by
      obtain ⟨x,hx,rfl⟩ := (mt v).mp h
      exact ho r (by simp) x hx
    obtain ⟨H,hH,hsep,hc,hk⟩ := merge hf he p q hp hq hn t ap aq off
    obtain ⟨hd₁,hd₂⟩ := List.pairwise_cons.mp hd
    have mu : r.u ∈ r.vertSet := by simp [NontrivialPath.vertSet]
    have mv : r.v ∈ r.vertSet := by simp [NontrivialPath.vertSet]
    have hnew (s) (hs : s ∈ L) (x) (hx : x ∈ s.vertSet) :
        x.val ∉ S ∪ t.walk.support.toFinset := by
      rw [mem_union,List.mem_toFinset,mt]
      rintro (h | ⟨a,ha,h⟩)
      · exact ho s (List.mem_cons_of_mem _ hs) x hx h
      exact Finset.disjoint_left.mp (hd₁ s hs) ha (Subtype.ext h ▸ hx)
    have hn' (s) (hs : s ∈ L) (x) (hx : x = s.u ∨ x = s.v) :
        ∃ a ∈ H, f a = x ∧ G.Adj a.start x.val := by
      obtain ⟨a,ha,ea,aa⟩ := hm s (List.mem_cons_of_mem _ hs) x hx
      have hex : x ∉ r.vertSet := fun h => Finset.disjoint_left.mp (hd₁ s hs) h
        (by rcases hx with rfl | rfl <;> simp [NontrivialPath.vertSet])
      refine ⟨a,hk a ha ?_ ?_,ea,aa⟩
      · rintro rfl; exact hex (ea ▸ ep.symm ▸ mu)
      rintro rfl; exact hex (ea ▸ eq.symm ▸ mv)
    obtain ⟨F',S',hf',he',hc',hs',hu⟩ := ih hd₂ hH hsep hnew hn'
    refine ⟨F',S',hf',he',by simp only [List.length_cons]; omega,subset_union_left.trans hs',
      hu.trans (union_subset (union_subset subset_union_left ?_) subset_union_right)⟩
    intro v hv
    obtain ⟨x,_,rfl⟩ := (mt v).mp (List.mem_toFinset.mp hv)
    exact mem_union_right _ x.property

private def Expands (G : SimpleGraph V) (A : Finset V) :=
  ∀ I, IsIndepSet G I → I.card ≤ (Gamma G I ∩ A).card

private lemma matchEnds (hf : IsPathForest F S D) (he : Sep F) (hx : Expands G A) :
    ∃ f : F → A, Function.Injective f ∧ ∀ a, G.Adj a.val.start (f a).val := by
  let N := fun a : F => univ.filter fun x : A => G.Adj a.val.start x.val
  have hall (J : Finset F) : J.card ≤ (J.biUnion N).card := by
    let s := fun a : F => a.val.start
    have hinj : Function.Injective s := by
      intro a b h
      exact Subtype.ext (hf.1 _ a.property _ b.property (s a) a.val.walk.start_mem_support
        (h.symm ▸ b.val.walk.start_mem_support))
    have hi : IsIndepSet G (J.image s) := by
      intro x hx' y hy hne
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx'
      obtain ⟨b,_,rfl⟩ := mem_image.mp hy
      exact he _ a.property _ b.property (fun h => hne (congrArg Segment.start h))
        _ _ (.inl rfl) (.inl rfl)
    have sub : Gamma G (J.image s) ∩ A ⊆ (J.biUnion N).image Subtype.val := by
      intro x h
      obtain ⟨hg,ha⟩ := mem_inter.mp h
      obtain ⟨v,hv,hvx⟩ := (mem_filter.mp hg).2
      obtain ⟨a,ha',rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨⟨x,ha⟩,mem_biUnion.mpr ⟨a,ha',mem_filter.mpr
        ⟨mem_univ _,hvx⟩⟩,rfl⟩
    exact (card_image_of_injective J hinj).symm.le.trans
      ((hx _ hi).trans ((card_le_card sub).trans card_image_le))
  obtain ⟨f,hi,ha⟩ := (hall_injection_of_nbr_card N).mpr hall
  exact ⟨f,hi,fun a => (mem_filter.mp (ha a)).2⟩

private lemma round (hf : IsPathForest F S D) (he : Sep F) (hc : 2 ≤ F.card)
    (ht : PhysicalTree2048 G A) (hx : Expands G A) (hd : Disjoint A S) :
    ∃ F' S', IsPathForest F' S' D ∧ Sep F' ∧
      (F'.card : ℝ) ≤ (1 - 1/4098) * F.card ∧ S ⊆ S' ∧ S' ⊆ S ∪ A := by
  obtain ⟨f,hi,ha⟩ := matchEnds hf he hx
  let M := univ.image f
  have hm : M.card = F.card := by simp [M,card_image_of_injective _ hi]
  obtain ⟨hne,T,hT,htree,hdeg⟩ := ht
  obtain ⟨L,hl,hl',hlen⟩ := lemma_5_2_tree_joining T htree 2048 (by decide) hdeg M (hm ▸ hc)
  let g := fun a : Segment G => if h : a ∈ F then f ⟨a,h⟩ else (⟨hne.choose,hne.choose_spec⟩ : A)
  have hg (r) (hr : r ∈ L) (x) (hx : x = r.u ∨ x = r.v) :
      ∃ a ∈ F, g a = x ∧ G.Adj a.start x.val := by
    have hx' : x ∈ M := by rcases hx with rfl | rfl; exact (hl' r hr).1; exact (hl' r hr).2
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx'
    exact ⟨a,a.property,by simp [g,a.property],ha a⟩
  obtain ⟨F',S',hf',he',hc',hs',hu⟩ := mergeList hT g L hl hf he
    (fun _ _ x _ => Finset.disjoint_left.mp hd x.property) hg
  rw [hm] at hlen
  refine ⟨F',S',hf',he',?_,hs',hu⟩
  have h1 : (F'.card : ℝ) + L.length ≤ F.card := by exact_mod_cast hc'
  have h2 : (F.card : ℝ) ≤ 2 * (2048 + 1) * (L.length : ℝ) := by exact_mod_cast hlen
  linarith


private lemma shrink {I : Type*} (T : I → Finset V)
    (ht : ∀ i, PhysicalTree2048 G (T i)) (hx : ∀ i, Expands G (T i))
    (hd : Pairwise fun i j => Disjoint (T i) (T j))
    (hf : IsPathForest F S D) (he : Sep F) (J : Finset I) (ho : ∀ i ∈ J, Disjoint (T i) S) :
    ∃ F' S', IsPathForest F' S' D ∧ Sep F' ∧ S ⊆ S' ∧ S' ⊆ S ∪ J.biUnion T ∧
      (F'.card ≤ 1 ∨ (F'.card : ℝ) ≤ (1 - 1/4098 : ℝ) ^ J.card * F.card) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨F,S,hf,he,Subset.rfl,subset_union_left,.inr (by simp)⟩
  | @insert i J hi ih =>
    obtain ⟨H,B,hH,hB,hs,hsub,hc⟩ := ih (fun j hj => ho j (mem_insert_of_mem hj))
    rw [biUnion_insert,card_insert_of_notMem hi]
    by_cases hc' : H.card ≤ 1
    · exact ⟨H,B,hH,hB,hs,hsub.trans (union_subset_union_right subset_union_right),.inl hc'⟩
    have dis : Disjoint (T i) B := by
      refine Disjoint.mono_right hsub (disjoint_union_right.mpr ⟨ho i (mem_insert_self ..),?_⟩)
      apply Finset.disjoint_left.mpr
      intro x h₁ h₂
      obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp h₂
      exact Finset.disjoint_left.mp (hd (show i ≠ j by rintro rfl; contradiction)) h₁ hx'
    obtain ⟨F',S',hf',he',h₁,h₂,h₃⟩ := round hH hB (by omega) (ht i) (hx i) dis
    refine ⟨F',S',hf',he',hs.trans h₂,h₃.trans ?_,.inr (h₁.trans ?_)⟩
    · exact union_subset (hsub.trans (union_subset_union_right subset_union_right))
        (subset_union_left.trans subset_union_right)
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.resolve_left hc') (by norm_num)

private lemma onePath {I : Type*} (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (T : I → Finset V) (ht : ∀ i, PhysicalTree2048 G (T i)) (hx : ∀ i, Expands G (T i))
    (hd : Pairwise fun i j => Disjoint (T i) (T j))
    (J : Finset I) (hj : 8192 * Lparam n ≤ J.card) (ho : ∀ i ∈ J, Disjoint (T i) S)
    (hs : S.Nonempty) (hb : ∀ q ∈ D, q.vertSet ⊆ S)
    (hb' : ∀ q ∈ D, ∀ r ∈ D, q ≠ r → Disjoint q.vertSet r.vertSet) :
    ∃ p : Segment G, (∀ x ∈ S, x ∈ p.walk.support) ∧
      (∀ x ∈ p.walk.support, x ∈ S ∪ J.biUnion T) ∧ ∀ q ∈ D, ContainsSubpath p.walk q := by
  obtain ⟨F,hf,_,he⟩ := exists_min_path_forest_with_bases S D hb hb'
  have hc : F.card ≤ n := by
    have hi : Function.Injective (fun a : F => a.val.start) := fun a b h =>
      Subtype.ext (hf.1 _ a.property _ b.property a.val.start a.val.walk.start_mem_support
        (by change a.val.start = b.val.start at h; rw [h]; exact b.val.walk.start_mem_support))
    simpa using (Fintype.card_le_of_injective _ hi).trans hv
  obtain ⟨H,B,hH,_,hS,hB,hc'⟩ := shrink T ht hx hd hf he J ho
  have hm : H.card ≤ 1 := by
    rcases hc' with h | h
    · exact h
    have h₁ : (1 - 1/4098 : ℝ) ^ J.card ≤ (1 - 1/4098 : ℝ) ^ (8192 * Lparam n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have h₂ := mul_le_mul h₁ (Nat.cast_le (α := ℝ) |>.mpr hc) (by positivity) (by positivity)
    rw [mul_comm _ (n:ℝ)] at h₂
    exact_mod_cast (h.trans (h₂.trans (theorem_1_1_contraction hn).le))
  obtain ⟨x,hx'⟩ := hs
  obtain ⟨p,hp,_⟩ := (hH.2.1 x).mp (hS hx')
  have eq (q) (hq : q ∈ H) := card_le_one.mp hm q hq p hp
  refine ⟨p,?_,fun y hy => hB ((hH.2.1 y).mpr ⟨p,hp,hy⟩),?_⟩
  · intro y hy
    obtain ⟨q,hq,h⟩ := (hH.2.1 y).mp (hS hy)
    rwa [eq q hq] at h
  intro r hr
  obtain ⟨q,hq,h⟩ := hH.2.2 r hr
  rwa [eq q hq] at h

private lemma access (ht : PhysicalTree2048 G A) (hx : Expands G A) (a : V)
    {U : Finset V} (hu : (U ∩ A).Nonempty) :
    ∃ p : Segment G, p.start ∈ U ∧ G.Adj a p.finish ∧ ∀ t ∈ p.walk.support, t ∈ A := by
  have h := hx {a} (by intro x hx y hy; simp at hx hy; simp [hx,hy])
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (Gamma G {a} ∩ A).card by simpa using h)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hb
  have had : G.Adj a b := by simpa [Gamma] using h₁
  obtain ⟨c,hc⟩ := hu
  obtain ⟨_,T,hT,ht',_⟩ := ht
  obtain ⟨p,hp⟩ := ht'.connected.exists_isPath ⟨c,(mem_inter.mp hc).2⟩ ⟨b,h₂⟩
  let f : T →g G := ⟨Subtype.val,fun h => hT h⟩
  refine ⟨⟨_,_,p.map f,Walk.IsPath.map (f := f) Subtype.val_injective hp⟩,(mem_inter.mp hc).1,had,?_⟩
  intro t h
  change t ∈ (p.map f).support at h
  rw [Walk.support_map] at h
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  exact z.property


private lemma bases (sw : ∀ w : A, Switch G w.val)
    (hs : ∀ w, Disjoint (sw w).support A)
    (hd : Pairwise fun i j => Disjoint (sw i).support (sw j).support) :
    ∃ D : Finset (NontrivialPath G), (∀ q ∈ D, q.vertSet ⊆ univ \ A) ∧
      (∀ q ∈ D, ∀ r ∈ D, q ≠ r → Disjoint q.vertSet r.vertSet) ∧
      ∀ w, ∀ q ∈ (sw w).base.paths, q ∈ D := by
  let D := univ.biUnion fun w : A => (sw w).base.paths.toFinset
  have mem (q) : q ∈ D ↔ ∃ w, q ∈ (sw w).base.paths := by simp [D]
  have sub (i q) (h : q ∈ (sw i).base.paths) : q.vertSet ⊆ (sw i).support :=
    fun x hx => ((sw i).base.cover x).mpr ⟨q,h,hx⟩
  refine ⟨D,?_,?_,fun w q h => (mem q).mpr ⟨w,h⟩⟩
  · intro q hq x hx
    obtain ⟨i,hi⟩ := (mem q).mp hq
    exact mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp (hs i) (sub i q hi hx)⟩
  intro q hq r hr hne
  obtain ⟨i,hi⟩ := (mem q).mp hq
  obtain ⟨j,hj⟩ := (mem r).mp hr
  by_cases h : i = j
  · subst j
    have : Std.Symm (fun p q : NontrivialPath G => Disjoint p.vertSet q.vertSet) :=
      ⟨fun _ _ h => h.symm⟩
    exact (sw i).base.pairwise_disjoint.forall hi hj hne
  exact (hd h).mono (sub i q hi) (sub j r hj)

private lemma finishPath (p : Segment G) (hc : ∀ x ∈ univ \ A, x ∈ p.walk.support)
    (sw : ∀ w : A, Switch G w.val) (hs : ∀ w, Disjoint (sw w).support A)
    (hd : Pairwise fun i j => Disjoint (sw i).support (sw j).support)
    (hb : ∀ w, ∀ q ∈ (sw w).base.paths, ContainsSubpath p.walk q) :
    IsHamiltonPath G p.start p.finish := by
  let S := p.walk.support.toFinset
  let W := A \ S
  have hS (x) : x ∈ S ↔ x ∈ p.walk.support := List.mem_toFinset
  have hA (x) (hx : x ∈ W) : x ∈ A := (mem_sdiff.mp hx).1
  have hd' : Disjoint W S := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have sub (w) : (sw w).support ⊆ S := fun x hx => (hS x).mpr (hc x (mem_sdiff.mpr
    ⟨mem_univ _,Finset.disjoint_left.mp (hs w) hx⟩))
  obtain ⟨R,hR,hr⟩ := switch_substitute_many p.walk p.simple S W hS hd'
    (fun x hx => sw ⟨x,hA x hx⟩) (fun _ _ => sub _) (fun _ _ _ _ h => hd (mt (congrArg Subtype.val) h))
    (fun _ _ => hb _)
  refine ⟨R,hR,fun x => (hr x).mp ?_⟩
  by_cases hx : x ∈ S
  · exact mem_union_left _ hx
  by_cases ha : x ∈ A
  · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hx⟩)
  exact (hx ((hS x).mpr (hc x (by simp [ha])))).elim

private lemma connect {I : Type*} (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (T : I → Finset V) (ht : ∀ i, PhysicalTree2048 G (T i)) (hx : ∀ i, Expands G (T i))
    (hd : Pairwise fun i j => Disjoint (T i) (T j))
    (J : Finset I) (hj : 8192 * Lparam n ≤ J.card) (i j : I) (hne : i ≠ j)
    (hi : i ∉ J) (hj' : j ∉ J)
    (hA : ∀ k, k ∈ J ∨ k = i ∨ k = j → T k ⊆ A)
    (hne' : (univ \ A).Nonempty) (hp : PackedSwitches G A id A)
    (U W : Finset V) (hu : (U ∩ T i).Nonempty) (hw : (W ∩ T j).Nonempty) :
    ∃ a ∈ U, ∃ b ∈ W, IsHamiltonPath G a b := by
  obtain ⟨sw,hs,hs'⟩ := hp
  obtain ⟨D,ha,hb,hc⟩ := bases (G := G) sw hs hs'
  have off (k) (h : k ∈ J ∨ k = i ∨ k = j) : Disjoint (T k) (univ \ A) :=
    Finset.disjoint_left.mpr fun _ ht' h' => (mem_sdiff.mp h').2 (hA k h ht')
  obtain ⟨p,hp',hsub,hcont⟩ := onePath hn hv T ht hx hd J hj (fun k hk => off k (.inl hk))
    hne' ha hb
  have avoid (k) (hk : k = i ∨ k = j) (h : k ∉ J) (x) (hx' : x ∈ T k)
      (hy : x ∈ p.walk.support) : False := by
    rcases mem_union.mp (hsub x hy) with h' | h'
    · exact Finset.disjoint_left.mp (off k (.inr hk)) hx' h'
    obtain ⟨l,hl,ht'⟩ := mem_biUnion.mp h'
    exact Finset.disjoint_left.mp (hd (show k ≠ l by rintro rfl; contradiction)) hx' ht'
  obtain ⟨l,hl,el,ml⟩ := access (ht i) (hx i) p.start hu
  obtain ⟨r,hr,er,mr⟩ := access (ht j) (hx j) p.finish hw
  obtain ⟨a,ha',ma,ka⟩ := concat l.walk p.walk l.simple p.simple el.symm
    (fun x h => avoid i (.inl rfl) hi x (ml x h))
  obtain ⟨b,hb',mb,kb⟩ := concat a r.walk.reverse ha' r.simple.reverse er (by
    intro x hx' hy
    have hm := mr x (by simpa using hy)
    rcases (ma x).mp hx' with h | h
    · exact Finset.disjoint_left.mp (hd hne) (ml x h) hm
    exact avoid j (.inr rfl) hj' x hm h)
  exact ⟨_,hl,_,hr,finishPath ⟨_,_,b,hb'⟩
    (fun x h => (mb x).mpr (.inl ((ma x).mpr (.inr (hp' x h))))) sw hs hs'
    (fun w q h => kb q (.inl (ka q (.inr (hcont q (hc w q h))))))⟩


end Joining

def Prepared (n : ℕ) (G : SimpleGraph V) (U W : Finset V) :=
  ∃ w : Outcome n V, Successful G U W w ∧
    let A := tail G U W (Lparam n) w
    Fintype.card V ≤ 2 * (univ \ A).card ∧ PackedSwitches G A id A

namespace Joining

private lemma usePrepared (hn : 3 ≤ n) (hv : Fintype.card V ≤ n) (hv' : 0 < Fintype.card V)
    (U W : Finset V) (h : Prepared n G U W) :
    ∃ a ∈ U, ∃ b ∈ W, IsHamiltonPath G a b := by
  obtain ⟨w,⟨_,hd,ht⟩,hsize,hpack⟩ := h
  let T := tree G U W w
  let m := fresh_R n - Lparam n - 2
  have hl := Lparam_ge_four hn
  have hr : Lparam n + 2 ≤ fresh_R n := by unfold fresh_R; omega
  let f := fun k : Fin m => (⟨Lparam n + k.val,by unfold m at *; omega⟩ : Fin (fresh_R n))
  have hf : Function.Injective f := fun a b h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let i : Fin (fresh_R n) := ⟨fresh_R n - 2,by omega⟩
  let j : Fin (fresh_R n) := ⟨fresh_R n - 1,by omega⟩
  have he (k) (hk : k ∈ univ.image f) : Lparam n ≤ k.val ∧ k.val < i.val := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    dsimp [f,i]
    have : a.val < fresh_R n - Lparam n - 2 := a.isLt
    omega
  have hij : i.val < j.val := by dsimp [i,j]; omega
  have h₀ : Lparam n ≤ i.val := by dsimp [i]; omega
  have hp := fresh_p_pos hn
  have htp := tpos hn
  have hx (k) : Expands G (T k) := by
    intro I hi
    have hh : 1 ≤ 2 * fresh_h n := by
      change 0 < 2 * fresh_h n
      unfold fresh_h Kparam gParam Dparam Lparam Aparam
      positivity
    exact (Nat.le_mul_of_pos_left _ hh).trans (((ht k).2.2.1 I hi).2.2)
  have sub (k) (hk : k ∈ univ.image f ∨ k = i ∨ k = j) :
      T k ⊆ tail G U W (Lparam n) w := by
    refine subset_biUnion_of_mem T (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rcases hk with h | rfl | rfl
    · exact (he k h).1
    · exact h₀
    exact h₀.trans hij.le
  have meet (k) (B : Finset V)
      (hb : fresh_p n * fresh_t n / 2 ≤ (B ∩ pool w.1 k true).card) :
      (B ∩ T k).Nonempty := by
    have h₁ := lt_of_lt_of_le (by positivity : 0 < fresh_p n * fresh_t n / 2) hb
    exact (card_pos.mp (Nat.cast_pos.mp h₁)).mono (inter_subset_inter (Subset.refl B) (ht k).2.1)
  exact connect hn hv T (fun k => (ht k).1) hx hd (univ.image f)
    (by rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin]; exact theorem_1_1_rounds hn)
    i j (ne_of_lt hij) (fun h => lt_irrefl _ (he _ h).2) (fun h => (he _ h).2.not_ge hij.le)
    sub (card_pos.mp (by omega)) hpack U W (meet i U (ht i).2.2.2.1) (meet j W (ht j).2.2.2.2)

omit [Fintype V] in
private lemma cliqueTrace (hc : IsCompleteGraph G) (a b : V) (hne : a ≠ b)
    (S : Finset V) (ha : a ∉ S) (hb : b ∉ S) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ x, x ∈ p.support ↔ x = a ∨ x = b ∨ x ∈ S := by
  induction S using Finset.induction_on generalizing a with
  | empty => exact ⟨(hc a b hne).toWalk,by simp [hne],by simp⟩
  | @insert c S hs ih =>
    simp only [mem_insert,not_or] at ha hb
    obtain ⟨p,hp,h⟩ := ih c (Ne.symm hb.1) hs hb.2
    refine ⟨.cons (hc a c ha.1) p,?_,?_⟩
    · simp [Walk.isPath_def,h,hp.support_nodup,ha.1,hne,ha.2]
    intro x
    simp only [Walk.support_cons,List.mem_cons,h,mem_insert]
    tauto

private lemma clique (hc : IsCompleteGraph G) (a b : V) (hne : a ≠ b) : IsHamiltonPath G a b := by
  obtain ⟨p,hp,h⟩ := cliqueTrace hc a b hne (univ \ {a,b}) (by simp) (by simp)
  exact ⟨p,hp,fun x => (h x).mpr (by simp; tauto)⟩

private lemma restore (G : SimpleGraph V) (u v : V) (hne : u ≠ v)
    (h : ∃ a ∈ ends G u v u, ∃ b ∈ ends G u v v, IsHamiltonPath (deleteVerts G {u,v}) a b) :
    IsHamiltonPath G u v := by
  obtain ⟨a,ha,b,hb,p,hp,h⟩ := h
  let f : deleteVerts G {u,v} →g G := ⟨Subtype.val,fun h => h⟩
  have hf : (p.map f).IsPath := Walk.IsPath.map (f := f) Subtype.val_injective hp
  have hm (x : V) : x ∈ (p.map f).support ↔ x ∉ ({u,v} : Finset V) := by
    rw [Walk.support_map,List.mem_map]
    exact ⟨by rintro ⟨c,_,rfl⟩; exact c.property,fun hx => ⟨⟨x,hx⟩,h _,rfl⟩⟩
  have hu : G.Adj u (f a) := (mem_filter.mp ha).2
  have hv : G.Adj v (f b) := (mem_filter.mp hb).2
  obtain ⟨q,hq,hq',_⟩ := concat (p.map f) (.nil : G.Walk v v) hf (by simp) hv.symm
    (by intro x hx; rw [hm] at hx; simp; exact fun h => hx (by simp [h]))
  refine ⟨.cons hu q,?_,?_⟩
  · rw [Walk.isPath_def, Walk.support_cons,List.nodup_cons,hq',hm]
    simp [hne,hq.support_nodup]
  intro x
  rw [Walk.support_cons,List.mem_cons,hq',hm]
  simp
  tauto

end Joining

/-- The joining argument only uses preparation on noncomplete two-vertex deletions. -/
theorem hamiltonConnected_of_preparation (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40))
    (hprep : ¬ IsCompleteGraph G → ∀ u v : V, u ≠ v → ¬ IsCompleteGraph (deleteVerts G {u,v}) →
      Prepared (Fintype.card V) (deleteVerts G {u,v}) (ends G u v u) (ends G u v v)) :
    IsHamiltonConnected G := by
  refine ⟨by rwa [Nat.card_eq_fintype_card],fun u v hne => ?_⟩
  by_cases hc : IsCompleteGraph G
  · exact Joining.clique hc u v hne
  obtain ⟨_,hdeg,hsize,_⟩ := basics G hn hc ht u v hne
  have hp := tpos hn
  apply Joining.restore G u v hne
  by_cases hq : IsCompleteGraph (deleteVerts G {u,v})
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (ends G u v u).card by have := hdeg u; omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((ends G u v v).erase a).card by
      have := hdeg v
      rw [card_erase_eq_ite]
      split <;> omega)
    exact ⟨a,ha,b,(mem_erase.mp hb).2,Joining.clique hq _ _ (mem_erase.mp hb).1.symm⟩
  exact Joining.usePrepared hn (restLe u v) (by omega) _ _ (hprep hc u v hne hq)

theorem IsHamiltonConnected.toCycle (h : IsHamiltonConnected G) : IsHamiltonianCycle G := by
  have hn : 3 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using h.1
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u,v,hne⟩ := exists_pair_ne V
  obtain ⟨p,_,_⟩ := h.2 u v hne
  cases p with
  | nil => contradiction
  | @cons _ b _ e _ =>
    obtain ⟨q,hq,hall⟩ := h.2 _ _ e.ne.symm
    refine ⟨h.1,_,.cons e q,(q.cons_isCycle_iff e).mpr ⟨hq,?_⟩,by simp [hall]⟩
    intro he
    have hl := hq.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    have ht := (hq.isHamiltonian_of_mem hall).length_eq
    omega


/- For preparation the choices of frames must be valid for every resolution
of the earlier promises. We specialize the geometry argument of MenusAndPacking
with the universal quantifier inside the realization predicate. -/
namespace Cascade
universe u v
section Geometry
variable {V : Type u} [Fintype V] [DecidableEq V]
  {Valid : V → Finset V → Prop} {w : V}
section Averages
variable {I : Type*} [Fintype I] (p : FinDist I)

private lemma avg_le {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : p.expect f ≤ c :=
  (p.expect_mono h).trans_eq (p.expect_const c)

private lemma avg_nn {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ p.expect f :=
  (p.expect_const 0).symm.trans_le (p.expect_mono h)

private lemma avg_sum {J : Type*} (s : Finset J) (f : I → J → ℝ) :
    ∑ j ∈ s, p.expect (fun i => f i j) = p.expect (fun i => ∑ j ∈ s, f i j) := by
  simp only [FinDist.expect, mul_sum]
  rw [sum_comm]

omit [DecidableEq V] in
private lemma avg_dot (f : I → V → ℝ) (y : V → ℝ) :
    ∑ v, p.expect (fun i => f i v) * y v = p.expect (fun i => ∑ v, f i v * y v) := by
  simp only [FinDist.expect, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end Averages
omit [Fintype V] in
private lemma ch_nn (S : Finset V) (v : V) : 0 ≤ charge S v := by
  unfold charge; split <;> norm_num

private lemma ch_dot (S : Finset V) (y : V → ℝ) :
    ∑ v, charge S v * y v = ∑ v ∈ S, y v := by
  simp [charge, ite_mul]

private lemma ch_mass (S : Finset V) : ∑ v, charge S v = S.card := by
  simpa using ch_dot S (fun _ => 1)

omit [DecidableEq V] in
private lemma top_max (y : V → ℝ) (k : ℕ) :
    ∃ T : Finset V, T.card ≤ k ∧ MTopSum k y = ∑ v ∈ T, y v := by
  unfold MTopSum
  generalize_proofs h
  obtain ⟨T,ht,e⟩ := mem_image.mp (max'_mem _ h)
  exact ⟨T,(mem_filter.mp ht).2,e.symm⟩

omit [DecidableEq V] in
private lemma top_le (y : V → ℝ) {T : Finset V} {k : ℕ} (h : T.card ≤ k) :
    ∑ v ∈ T, y v ≤ MTopSum k y := by
  unfold MTopSum
  apply le_max'
  exact mem_image.mpr ⟨T,by simp [h],rfl⟩

private lemma price_law (good : Finset V → Prop)
    (size : ∀ S, good S → S.card ≤ Dparam n)
    (cheap : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) →
      ∃ S, good S ∧ ∑ v ∈ S, y v ≤ Hparam n * PhiPrice n y) :
    ∃ C : ChordLaw n V, ∀ o : C.opt, good o.val := by
  let A := univ.filter good
  let B := univ.filter fun T : Finset V => T.card ≤ gParam n
  obtain ⟨S,hS,_⟩ := cheap (fun _ => 0) (fun _ => le_rfl)
  let : Nonempty (A × B) := ⟨⟨⟨S,by simp [A,hS]⟩,⟨∅,by simp [B]⟩⟩⟩
  let c := (Hparam n : ℝ) / (gParam n * (Dparam n : ℝ)^2)
  let r := (Hparam n : ℝ) / gParam n
  let f := fun (i : A × B) v => charge i.1.val v - r * charge i.2.val v
  have ident (y : V → ℝ) : Hparam n * PhiPrice n y =
      r * MTopSum (gParam n) y + c * ∑ v, y v := by
    unfold PhiPrice r c; ring
  have dot (i : A × B) (y : V → ℝ) :
      ∑ v, f i v * y v = (∑ v ∈ i.1.val, y v) - r * ∑ v ∈ i.2.val, y v := by
    simp only [f, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, ch_dot]
  obtain ⟨p,hp'⟩ := convex_price_capacity f (fun _ => c) (by
    intro y hy
    obtain ⟨U,hU,hu⟩ := cheap y hy
    obtain ⟨T,ht,he⟩ := top_max y (gParam n)
    refine ⟨(⟨U,by simp [A,hU]⟩,⟨T,by simp [B,ht]⟩),?_⟩
    rw [ident,he] at hu
    rw [dot, ← mul_sum]
    dsimp; linarith)
  let q := p.map Prod.fst
  have eq (v : V) : q.expect (fun o => charge o.val v) =
      p.expect (fun i => charge i.1.val v) := by
    exact Fresh.mapMean p Prod.fst (fun o => charge o.val v)
  have hA (o : A) : good o.val := (mem_filter.mp o.property).2
  have hs (o : A) := size _ (hA o)
  refine ⟨⟨A,q,hs,⟨fun v => avg_nn q fun o => ch_nn _ _,?_,?_⟩⟩,hA⟩
  · rw [avg_sum q univ (fun o => charge o.val)]
    apply avg_le
    intro o
    rw [ch_mass]; exact_mod_cast hs o
  · intro y hy
    simp_rw [eq]
    rw [avg_dot p (fun i => charge i.1.val),ident]
    have hh : p.expect (fun i => ∑ v, f i v * y v) ≤ c * ∑ v, y v := by
      rw [← avg_dot, mul_sum]
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hp' v) (hy v)
    have h := p.expect_mono (f := fun i => ∑ v, charge i.1.val v * y v)
      (g := fun i => r * MTopSum (gParam n) y + ∑ v, f i v * y v) (by
        intro i
        rw [dot,ch_dot]
        have ht := top_le y (T := i.2.val) (k := gParam n) (mem_filter.mp i.2.property).2
        linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ r by unfold r; positivity)])
    rw [FinDist.expect_add,FinDist.expect_const] at h
    exact h.trans (add_le_add_right hh _)

variable {G : SimpleGraph V} {T : Finset V}

private lemma restrict_price (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) :
    PhiPrice n (fun i : T => y i) ≤ PhiPrice n y := by
  unfold PhiPrice
  obtain ⟨U,hu,he⟩ := top_max (fun i : T => y i) (gParam n)
  rw [he]
  have h₁ := top_le y (T := U.image Subtype.val) (card_image_le.trans hu)
  rw [sum_image Subtype.val_injective.injOn] at h₁
  have h₂ : ∑ i : T, y i ≤ ∑ v, y v := by
    rw [← sum_subtype T (fun _ => Iff.rfl) y]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hy _
  gcongr

omit [Fintype V] in
private lemma image_route {u v : T} (p : (induceFinset G T).Walk u v) (h : p.IsPath) :
    Traces G u.val v.val (insert u.val (insert v.val
      (((p.support.toFinset.erase u).erase v).image Subtype.val))) := by
  let e : induceFinset G T ↪g G := Embedding.induce _
  refine ⟨p.map e.toHom,h.map e.injective,?_⟩
  intro z
  change z ∈ (p.map e.toHom).support ↔ _
  rw [Walk.support_map,List.mem_map]
  change (∃ x ∈ p.support, x.val = z) ↔ _
  simp only [mem_insert,mem_image,mem_erase,List.mem_toFinset]
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases a : x = u
    · exact .inl (congrArg _ a)
    by_cases b : x = v
    · exact .inr (.inl (congrArg _ b))
    exact .inr (.inr ⟨x,⟨b,a,hx⟩,rfl⟩)
  · rintro (rfl|rfl|⟨x,⟨_,_,hx⟩,rfl⟩)
    · exact ⟨u,p.start_mem_support,rfl⟩
    · exact ⟨v,p.end_mem_support,rfl⟩
    · exact ⟨x,hx,rfl⟩

private lemma chord_law (hn : 3 ≤ n) (hg : IsUsableForIncidence n (induceFinset G T))
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (C : Finset V) (hc : C.card ≤ Dparam n + 1) :
    ∃ L : ChordLaw n V, ∀ o : L.opt, o.val ⊆ T ∧ Traces G u v (insert u (insert v o.val)) ∧
      ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ Dparam n / 16 ∧
        (p.support.toFinset.erase u).erase v = o.val ∧ Disjoint o.val C := by
  let a : T := ⟨u,hu⟩
  let b : T := ⟨v,hv⟩
  let X := (univ.filter fun i : T => i.val ∈ C)
  have hX : X.card ≤ C.card := by
    rw [← card_image_of_injective X Subtype.val_injective]
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  let Z := (X.erase a).erase b
  have hz : 16 * Z.card ≤ gParam n := by
    have h : Z.card ≤ X.card := card_erase_le.trans card_erase_le
    have := (lemma_3_2_lengths hn).2
    omega
  apply price_law (fun S => S ⊆ T ∧ Traces G u v (insert u (insert v S)) ∧
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ Dparam n / 16 ∧
      (p.support.toFinset.erase u).erase v = S ∧ Disjoint S C)
  · rintro S ⟨_,_,p,_,hl,rfl,_⟩
    have h : p.support.toFinset.card ≤ p.length + 1 := by
      rw [← p.length_support]; exact List.toFinset_card_le _
    exact (card_erase_le.trans (card_erase_le.trans h)).trans (by
      have := (lemma_3_2_lengths hn).1; omega)
  intro y hy
  obtain ⟨p,hs,ha,hl,ht⟩ := lemma_3_2_path hn hg.1 hg.2 (fun i : T => hy i)
    hz (show a ∉ Z by simp [Z]) (show b ∉ Z by simp [Z])
  let U := (p.support.toFinset.erase a).erase b
  let e : induceFinset G T ↪g G := Embedding.induce _
  have he : ((p.map e.toHom).support.toFinset.erase u).erase v = U.image Subtype.val := by
    ext i
    rw [Walk.support_map]
    simp only [mem_erase,List.mem_toFinset,List.mem_map,U,mem_image]
    change (i ≠ b.val ∧ i ≠ a.val ∧ ∃ x ∈ p.support, x.val = i) ↔ _
    constructor
    · rintro ⟨h₁,h₂,x,hx,rfl⟩
      exact ⟨x,⟨fun h => h₁ (congrArg _ h),fun h => h₂ (congrArg _ h),hx⟩,rfl⟩
    · rintro ⟨x,⟨h₁,h₂,hx⟩,rfl⟩
      exact ⟨fun h => h₁ (Subtype.ext h),fun h => h₂ (Subtype.ext h),x,hx,rfl⟩
  refine ⟨U.image Subtype.val,⟨?_,image_route p hs,p.map e.toHom,hs.map e.injective,
    (Walk.length_map e.toHom p).le.trans hl,he,?_⟩,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.property
  · apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simp only [U,mem_erase,List.mem_toFinset] at hx
    exact ha x hx.2.2 (by simp [Z,X,hx.1,hx.2.1,hi'])
  · rw [sum_image Subtype.val_injective.injOn]
    have h₀ : 0 ≤ ∑ i ∈ U, y i := sum_nonneg fun i _ => hy _
    have h₁ := mul_le_mul_of_nonneg_left (restrict_price (n := n) (T := T) y hy)
      (Nat.cast_nonneg (α := ℝ) (Hparam n))
    have ht' : ∑ i ∈ U, y i ≤ Hparam n * PhiPrice n (fun i : T => y i) / 16 := by
      convert ht using 2
      ext; simp [U]
    linarith only [h₀,h₁,ht']

/-- Positions are numbered from one through the final copy of the root. -/
private structure RingData (G : SimpleGraph V) (T : Finset V) (w : V) (a d : ℕ) where
  f : ℕ → V
  pos : 1 ≤ a
  stride : d = 1 ∨ d = 2
  root : f 0 = w
  last : f (d*(2*a+1)) = w
  adj : ∀ i, i < d*(2*a+1) → G.Adj (f i) (f (i+1))
  inj : ∀ i j, 1 ≤ i → i ≤ d*(2*a+1) → 1 ≤ j → j ≤ d*(2*a+1) → f i = f j → i = j
  C : Finset V
  inside : C ⊆ T
  mem : ∀ i, f i ∈ C

variable {a d : ℕ}
private def idx (a d : ℕ) (b : Bool) (i : ℕ) :=
  if b = true ∧ i ≠ 0 then d*(2*a+1) - d*i else d*(i+1)

namespace RingData
variable (R : RingData G T w a d)
private def rail (b : Bool) (i : ℕ) := R.f (idx a d b i)

include R in
omit [Fintype V] [DecidableEq V] in
private lemma basic (b : Bool) {i : ℕ} (hi : i ≤ a) :
    1 ≤ idx a d b i ∧ idx a d b i < d*(2*a+1) := by
  have := R.pos
  rcases R.stride with rfl|rfl <;> unfold idx <;> split <;> omega

omit [Fintype V] [DecidableEq V] in
private lemma distinct {b c : Bool} {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a)
    (e : R.rail b i = R.rail c j) :
    i = j ∧ (b = c ∨ i = 0 ∨ i = a) := by
  have h := R.inj _ _ (R.basic b hi).1 (R.basic b hi).2.le
    (R.basic c hj).1 (R.basic c hj).2.le e
  rcases R.stride with rfl|rfl <;> cases b <;> cases c <;>
    simp only [idx, Bool.false_eq_true, false_and, true_and, if_false] at h ⊢ <;>
    (try split_ifs at h) <;> simp <;> omega

omit [Fintype V] [DecidableEq V] in
private lemma away (b : Bool) {i : ℕ} (hi : i ≤ a) : R.rail b i ≠ w := by
  intro e
  have h := R.basic b hi
  exact h.2.ne (R.inj _ _ h.1 h.2.le (by omega) le_rfl (e.trans R.last.symm))

private def endpoints (i : ℕ) := ({R.rail false i,R.rail true i} : Finset V)

private def extra (o : Fin (a-1) → Finset V) (i : ℕ) :=
  if h : 0 < i ∧ i < a then o ⟨i-1,by omega⟩ else ∅

private def layers (o : Fin (a-1) → Finset V)
    (ho : ∀ i, Disjoint (o i) R.C)
    (hd : Pairwise (fun i j => Disjoint (o i) (o j)))
    (ht : ∀ i, Traces G (R.rail false (i.val+1)) (R.rail true (i.val+1))
      (insert (R.rail false (i.val+1)) (insert (R.rail true (i.val+1)) (o i)))) :
    ReflectionLayers G a where
  rail := R.rail
  layer i := R.endpoints i ∪ extra o i
  zero := by simp [rail,idx]
  last := by
    have h := R.pos
    unfold rail
    congr 1
    rcases R.stride with rfl|rfl <;> simp [idx,show a ≠ 0 by omega] <;> omega
  firstLayer := by simp [endpoints,extra,rail,idx]
  lastLayer := by
    have h := R.pos
    have he : R.rail true a = R.rail false a := by
      unfold rail
      congr 1
      rcases R.stride with rfl|rfl <;> simp [idx,show a ≠ 0 by omega] <;> omega
    simp [extra,endpoints,he]
  disj := by
    intro i j hij hj
    have sub (k) : R.endpoints k ⊆ R.C := by
      simp [endpoints,rail,Finset.subset_iff,R.mem]
    have off (k) : Disjoint (extra o k) R.C := by
      unfold extra; split
      · exact ho _
      · simp
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    refine ⟨⟨?_,(off j).symm.mono_left (sub i)⟩,(off i).mono_right (sub j),?_⟩
    · have ne (b c) : R.rail b i ≠ R.rail c j := fun e =>
        hij.ne (R.distinct (by omega) hj e).1
      simp [endpoints,fun b c => (ne b c).symm]
    · unfold extra
      split_ifs <;> try simp
      apply hd
      intro h
      have := congrArg Fin.val h
      dsimp at this; omega
  chord := by
    intro i hi hj
    refine ⟨fun e => ?_,?_⟩
    · have := (R.distinct hj.le hj.le e).2
      simp [hi.ne',hj.ne] at this
    · have h := ht ⟨i-1,by omega⟩
      simpa [endpoints,extra,hi,hj,Nat.sub_add_cancel hi] using h

end RingData


private def Completes (G : SimpleGraph V) (T : Finset V) (w : V) (d : ℕ)
    (Valid : V → Finset V → Prop) :=
  ∀ a (R : RingData G T w a d) (D : ReflectionLayers G a), D.rail = R.rail →
    (∀ x ∈ D.vertices, x ∈ R.C → ∃ b i, i ≤ a ∧ x = R.rail b i) →
    ∀ S, w ∉ S → D.vertices ⊆ S → R.C.erase w ⊆ S → Valid w S

private lemma make_frame (hn : 3 ≤ n) (hg : IsUsableForIncidence n (induceFinset G T))
    (R : RingData G T w a d) (hc : R.C.card ≤ Dparam n + 1)
    (hd : a ≤ Dparam n) (ha : a ≤ n) (finish : Completes G T w d Valid) :
    ∃ F : MenuFrame n Valid w, F.skelRes = R.C.erase w ∧
      ∀ i, ∀ o : (F.req i).opt, o.val ⊆ T := by
  have ex (i : Fin (a-1)) := chord_law hn hg
    (R.inside (show R.rail false (i.val+1) ∈ R.C from R.mem _))
    (R.inside (show R.rail true (i.val+1) ∈ R.C from R.mem _)) R.C hc
  choose L hL using ex
  have hw : w ∈ R.C := by simpa [R.root] using R.mem 0
  have h := R.pos
  refine ⟨⟨R.C.erase w,notMem_erase _ _,by rw [card_erase_of_mem hw]; omega,
    a-1,by omega,by omega,L,?_⟩,rfl,fun i o => (hL i o).1⟩
  intro f ho hp'
  rw [insert_erase hw] at ho
  let D := R.layers (fun i => (f i).val) ho hp' (fun i => (hL i (f i)).2.1)
  have mem (x) (hx : x ∈ D.vertices) :
      (∃ b i, i ≤ a ∧ x = R.rail b i) ∨ ∃ i, x ∈ (f i).val := by
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hx
    have hia := Nat.le_of_lt_succ (mem_range.mp hi)
    rcases mem_union.mp hi' with e|e
    · rcases mem_insert.mp e with e|e
      · exact .inl ⟨false,i,hia,e⟩
      · exact .inl ⟨true,i,hia,mem_singleton.mp e⟩
    · change x ∈ RingData.extra (fun i => (f i).val) i at e
      unfold RingData.extra at e
      split at e
      · exact .inr ⟨_,e⟩
      · simp at e
  refine finish a R D rfl (fun x hx he => (mem x hx).resolve_right ?_) _ ?_ ?_ subset_union_left
  · rintro ⟨i,hi⟩
    exact Finset.disjoint_left.mp (ho i) hi he
  · intro e
    rcases mem_union.mp e with e|e
    · exact (notMem_erase _ _) e
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp e
    exact Finset.disjoint_left.mp (ho i) hi hw
  · intro x hx
    rcases mem x hx with ⟨b,i,hi,rfl⟩|⟨i,hi⟩
    · exact mem_union_left _ (mem_erase.mpr ⟨R.away b hi,R.mem _⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)

private lemma ring_menu (hn : 3 ≤ n) (hg : IsUsableForIncidence n (induceFinset G T))
    (r : T) (hd : d = 1 ∨ d = 2) (finish : Completes G T r.val d Valid)
    (cycles : ∀ y : T → ℝ, (∀ i, 0 ≤ y i) →
      ∃ (c : (induceFinset G T).Walk r r) (a : ℕ), c.IsCycle ∧ 1 ≤ a ∧
        c.length = d*(2*a+1) ∧ c.length ≤ Dparam n ∧
        ∑ i ∈ c.support.toFinset.erase r, y i ≤ Hparam n * PhiPrice n y) :
    ∃ M : ResourceMenu n Valid r.val, M.On T := by
  let good := fun S : Finset V => S ⊆ T ∧ ∃ F : MenuFrame n Valid r.val, F.skelRes = S ∧
    ∀ i, ∀ o : (F.req i).opt, o.val ⊆ T
  suffices h : ∃ C : ChordLaw n V, ∀ o : C.opt, good o.val by
    obtain ⟨C,hC⟩ := h
    choose F hf ho using fun o => (hC o).2
    refine ⟨⟨C.opt,C.ν,F,?_⟩,fun s => ⟨?_,ho s⟩⟩
    · simp_rw [hf]; exact C.bound
    · change (F s).skelRes ⊆ _
      rw [hf]; exact (hC s).1
  apply price_law good
  · rintro S ⟨_,F,rfl,_⟩
    exact F.small
  intro y hy
  obtain ⟨c,a,hc,ha,hl,hs,ht⟩ := cycles (fun i => y i) (fun i => hy _)
  have le : c.length ≤ Fintype.card T := by
    let f : Fin c.length → T := fun i => c.getVert (i.val+1)
    have inj : Function.Injective f := fun i j e => Fin.ext (Nat.succ.inj
      (hc.getVert_injOn (x₁ := i.val+1) (x₂ := j.val+1) ⟨by omega,i.isLt⟩ ⟨by omega,j.isLt⟩ e))
    simpa using Fintype.card_le_of_injective f inj
  let C := c.support.toFinset.image Subtype.val
  have ht' : C ⊆ T := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  let R : RingData G T r.val a d := {
    f := fun i => (c.getVert i).val
    pos := ha
    stride := hd
    root := by simp
    last := by rw [← hl,c.getVert_length]
    adj := fun i hi => c.adj_getVert_succ (hl.symm ▸ hi)
    inj := fun i j hi hj hi' hj' e => hc.getVert_injOn ⟨hi,by omega⟩ ⟨hi',by omega⟩ (Subtype.ext e)
    C := C
    inside := ht'
    mem := fun i => mem_image.mpr ⟨_,List.mem_toFinset.mpr (c.getVert_mem_support i),rfl⟩ }
  have cc : R.C.card ≤ Dparam n + 1 := card_image_le.trans
    ((List.toFinset_card_le _).trans (by rw [c.length_support]; omega))
  have hla : a ≤ c.length := by rcases hd with rfl|rfl <;> omega
  refine ⟨R.C.erase r.val,⟨(erase_subset _ _).trans ht',
    make_frame hn hg R cc (hla.trans hs) (hla.trans (le.trans hg.1.1)) finish⟩,?_⟩
  have he : R.C.erase r.val = (c.support.toFinset.erase r).image Subtype.val := by
    ext i
    change i ∈ C.erase r.val ↔ _
    simp only [C,mem_erase,mem_image]
    constructor
    · rintro ⟨e,x,hx,rfl⟩
      exact ⟨x,⟨fun h => e (congrArg _ h),hx⟩,rfl⟩
    · rintro ⟨x,⟨e,hx⟩,rfl⟩
      exact ⟨fun h => e (Subtype.ext h),x,hx,rfl⟩
  rw [he,sum_image Subtype.val_injective.injOn]
  exact ht.trans (mul_le_mul_of_nonneg_left (restrict_price y hy) (by positivity))

variable {W : Type v} [DecidableEq W] {J : SimpleGraph W}
variable (B : IncidenceModel G J)
private def restricted (S : Finset V) :
    PrivatePieces J (B.pieces ∩ S.biUnion B.bags.bag) where
  sw x hx := B.switches.sw x (mem_inter.mp hx).1
  away x hx := (B.switches.away x (mem_inter.mp hx).1).mono_right inter_subset_left
  disj _ _ _ _ h := B.switches.disj _ _ _ _ h

private lemma expand (hw : B.primary w = true) (D : ReflectionLayers G a)
    (L : ReflectionLinks D) (ha : 1 ≤ a) (h₀ : B.primary (D.rail false 0) = true)
    (h₁ : B.primary (D.rail false a) = true) (hr : w ∈ L.gap true 0)
    (route : ∀ b i, i < a → Traces G (D.rail b i) (D.rail b (i+1))
      (insert (D.rail b i) (insert (D.rail b (i+1)) (L.gap b i))))
    {S : Finset V} (hD : D.vertices ⊆ S)
    (gap : ∀ b i, i < a → ∀ j ∈ L.gap b i,
      (B.primary j = false ∧ j ∈ S) ∨ (b = true ∧ i = 0 ∧ j = w)) :
    B.Realizes w S := by
  let P := restricted B S
  have sub (i) (h : i ∈ S) (e : B.primary i = false) :
      B.bags.bag i ⊆ B.pieces ∩ S.biUnion B.bags.bag :=
    subset_inter (B.inside i e) (subset_biUnion_of_mem _ h)
  have hc (i) (h : i ∈ D.vertices) :
      B.bags.bag i ⊆ B.pieces ∩ S.biUnion B.bags.bag ∨ ∃ x, B.bags.bag i = {x} := by
    cases e : B.primary i
    · exact .inl (sub i (hD h) e)
    · exact .inr ⟨_,B.single i e⟩
  have hd : Disjoint (insert (B.vertex w) (D.vertices.biUnion B.bags.bag ∪
      (B.pieces ∩ S.biUnion B.bags.bag))) P.supports := by
    apply B.free.mono
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact mem_biUnion.mpr ⟨w,mem_univ _,by simp [B.single w hw]⟩
      rcases mem_union.mp h with h|h
      · exact biUnion_subset_biUnion_of_subset_left B.bags.bag (subset_univ _) h
      · exact biUnion_subset_biUnion_of_subset_left B.bags.bag (subset_univ _) (mem_inter.mp h).2
    · intro x hx
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨⟨y.val,(mem_inter.mp y.property).1⟩,mem_attach _ _,hy⟩
  obtain ⟨sw,hs⟩ := lemma_3_3_incidence_switch B.bags D L ha w P
    (B.single _ h₀) (B.single _ h₁) (B.single _ hw)
    (fun h => B.outside w hw (mem_inter.mp h).1) hc hr
    (fun b i hi j hj => (gap b i hi j hj).imp_left fun h => sub j h.2 h.1) route hd
  refine ⟨sw,hs.le.trans ?_⟩
  have hbag : S.biUnion B.bags.bag ⊆ S.biUnion B.block :=
    biUnion_mono fun _ _ => subset_union_left
  apply union_subset
  · exact union_subset ((biUnion_subset_biUnion_of_subset_left B.bags.bag hD).trans hbag)
      (inter_subset_right.trans hbag)
  · intro x hx
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx
    obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp (mem_inter.mp y.property).2
    exact mem_biUnion.mpr ⟨i,hi,mem_union_right _ (mem_biUnion.mpr
      ⟨⟨y.val,(mem_inter.mp y.property).1⟩,mem_filter.mpr ⟨mem_attach _ _,hyi⟩,hy⟩)⟩
private def gapPos (a : ℕ) (b : Bool) (i : ℕ) : Finset ℕ :=
  if b then (if i = 0 then {1,4*a+2,4*a+1} else {4*a+1-2*i}) else {2*i+3}

private lemma gap_cases {b : Bool} {i k : ℕ} (h : k ∈ gapPos a b i) :
    (b = false ∧ k = 2*i+3) ∨ (b = true ∧ k = 4*a+1-2*i) ∨
    (b = true ∧ i = 0 ∧ (k = 1 ∨ k = 4*a+2)) := by
  cases b <;> by_cases e : i = 0 <;> simp [gapPos,e] at h ⊢ <;> tauto

private lemma gap_limits {b : Bool} {i k : ℕ} (hi : i < a) (h : k ∈ gapPos a b i) :
    1 ≤ k ∧ k ≤ 2*(2*a+1) ∧ (k % 2 = 1 ∨ (b = true ∧ i = 0 ∧ k = 2*(2*a+1))) := by
  rcases gap_cases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨rfl,rfl,rfl|rfl⟩ <;> simp <;> omega

private lemma gap_ne {b c : Bool} {i j k : ℕ} (hi : i < a) (hj : j ≤ a)
    (h : k ∈ gapPos a b i) : k ≠ idx a 2 c j := by
  have := gap_limits hi h
  unfold idx; split <;> omega

private lemma gap_sep {b c : Bool} {i j k : ℕ} (hi : i < j) (hj : j < a)
    (h : k ∈ gapPos a b i) (h' : k ∈ gapPos a c j) : False := by
  rcases gap_cases h with h|h|h <;> rcases gap_cases h' with h'|h'|h' <;> omega

private def links (R : RingData G T w a 2) (D : ReflectionLayers G a)
    (hD : ∀ x ∈ D.vertices, x ∈ R.C → ∃ b i, i ≤ a ∧ x = R.rail b i) :
    ReflectionLinks D where
  gap b i := (gapPos a b i).image R.f
  away := by
    intro b i hi
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨c,j,hj,e⟩ := hD _ h (R.mem k)
    have hl := gap_limits hi hk
    have hr := R.basic c hj
    exact gap_ne (c := c) hi hj hk (R.inj _ _ hl.1 hl.2.1 hr.1 hr.2.le e)
  separate := by
    intro b c i j hi hj
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨l,hl,e⟩ := mem_image.mp h
    have hu := gap_limits (hi.trans hj) hk
    have hv := gap_limits hj hl
    have := R.inj _ _ hv.1 hv.2.1 hu.1 hu.2.1 e
    subst l
    exact gap_sep hi hj hk hl


omit [Fintype V] in
private lemma two_step {x y z : V} (h : G.Adj x y) (k : G.Adj y z) (e : x ≠ z) :
    Traces G x z {x,z,y} :=
  ⟨.cons h (.cons k .nil),by simp [Walk.cons_isPath_iff,h.ne,k.ne,e],
    fun _ => by simp [or_comm]⟩

omit [Fintype V] in
private lemma wrap_step (R : RingData G T w a 2) :
    Traces G (R.f 2) (R.f (4*a)) {R.f 2,R.f (4*a),R.f 1,R.f (4*a+2),R.f (4*a+1)} := by
  have ha := R.pos
  have e : R.f 0 = R.f (4*a+2) :=
    R.root.trans (by rw [show 4*a+2 = 2*(2*a+1) by omega,R.last])
  have h := R.adj 0 (by omega)
  rw [e] at h
  refine ⟨.cons (R.adj 1 (by omega)).symm (.cons h.symm
    (.cons (R.adj (4*a+1) (by omega)).symm (.cons (R.adj (4*a) (by omega)).symm .nil))),
    ?_,fun _ => by simp [or_comm,or_left_comm,or_assoc]⟩
  have ne {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 2*(2*a+1)) (hj : 1 ≤ j)
      (hj' : j ≤ 2*(2*a+1)) (h : i ≠ j) : R.f i ≠ R.f j :=
    fun eq => h (R.inj _ _ hi hi' hj hj' eq)
  simp [Walk.cons_isPath_iff]
  repeat' first | apply And.intro | apply ne <;> omega

omit [Fintype V] in
private lemma ring_route (R : RingData G T w a 2) (b : Bool) (i : ℕ) (hi : i < a) :
    Traces G (R.rail b i) (R.rail b (i+1)) (insert (R.rail b i)
      (insert (R.rail b (i+1)) ((gapPos a b i).image R.f))) := by
  have ne : R.rail b i ≠ R.rail b (i+1) :=
    fun e => (Nat.ne_of_lt (Nat.lt_succ_self i)) (R.distinct hi.le hi e).1
  cases b
  · have e : idx a 2 false i = 2*i+2 := by simp [idx]; omega
    have e' : idx a 2 false (i+1) = 2*i+4 := by simp [idx]; omega
    simp only [RingData.rail,e,e',gapPos,Bool.false_eq_true,if_false,image_singleton] at ne ⊢
    exact two_step (R.adj (2*i+2) (by omega)) (R.adj (2*i+3) (by omega)) ne
  · by_cases h : i = 0
    · subst i
      have e : idx a 2 true 1 = 4*a := by simp [idx]; omega
      simp only [RingData.rail,e,gapPos,if_true,image_insert,image_singleton]
      exact wrap_step R
    · let k := 4*a-2*i
      have e : idx a 2 true i = k+2 := by simp [idx,h,k]; omega
      have e' : idx a 2 true (i+1) = k := by simp [idx,k]; omega
      have e'' : 4*a+1-2*i = k+1 := by unfold k; omega
      simp only [RingData.rail,e,e',gapPos,h,if_true,if_false,e'',image_singleton] at ne ⊢
      exact two_step (R.adj (k+1) (by unfold k; omega)).symm
        (R.adj k (by unfold k; omega)).symm ne

omit [DecidableEq V] in
private lemma alternating (B : IncidenceModel G J) (R : RingData G T w a 2)
    (hw : B.primary w = true) (k : ℕ) (hk : k ≤ 2*(2*a+1)) :
    B.primary (R.f k) = decide (k % 2 = 0) := by
  induction k with
  | zero => simp [R.root,hw]
  | succ k ih =>
    have e := B.opposite _ _ (R.adj k hk)
    rw [ih (by omega)] at e
    by_cases h : k % 2 = 0
    · simp [h,show (k+1)%2 ≠ 0 by omega] at e ⊢; exact e
    · simp [h,show (k+1)%2 = 0 by omega] at e ⊢; exact e

private lemma incidence_finish (B : IncidenceModel G J) (hw : B.primary w = true) :
    Completes G T w 2 B.Realizes := by
  intro a R D he hv S _ hs hc
  have ha := R.pos
  have prim (i) (hi : i ≤ a) : B.primary (D.rail false i) = true := by
    rw [he,RingData.rail,alternating B R hw _ (R.basic false hi).2.le]
    simp [idx]
  apply expand B hw D (links R D hv) ha (prim 0 (by omega)) (prim a le_rfl) _ _ hs
  · intro b i hi j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have hl := gap_limits hi hk
    rcases hl.2.2 with h|⟨e,h,e'⟩
    · left
      have hf : B.primary (R.f k) = false := by rw [alternating B R hw _ hl.2.1]; simp [h]
      exact ⟨hf,hc (mem_erase.mpr ⟨fun e => by rw [e,hw] at hf; contradiction,R.mem _⟩)⟩
    · exact .inr ⟨e,h,e' ▸ R.last⟩
  · exact mem_image.mpr ⟨2*(2*a+1),by simp [gapPos,show 2*(2*a+1) = 4*a+2 by omega],R.last⟩
  · intro b i hi
    rw [he]
    exact ring_route R b i hi


private def Universal (G : SimpleGraph V) (J : SimpleGraph W) (w : V) (S : Finset V) :=
  ∀ B : IncidenceModel G J, B.primary w = true → B.Realizes w S

private lemma universalMenu (hn : 3 ≤ n) (J : SimpleGraph W) (hb : IsBipartite (induceFinset G T))
    (hg : IsUsableForIncidence n (induceFinset G T)) (hw : w ∈ T) :
    ∃ M : ResourceMenu n (Universal G J) w, M.On T := by
  have finish : Completes G T w 2 (Universal G J) := by
    intro a R D he hv S h hs hc M hm
    exact incidence_finish M hm a R D he hv S h hs hc
  refine ring_menu hn hg ⟨w,hw⟩ (.inr rfl) finish ?_
  intro y hy
  obtain ⟨c,hc,he,hl,hs,ht⟩ := lemma_3_2_bipartite_cycle hn hb hg hy ⟨w,hw⟩
  have := (lemma_3_2_lengths hn).1
  have := Lparam_ge_four hn
  refine ⟨c,c.length / 4,hc,by omega,by omega,by omega,?_⟩
  convert ht using 2
  ext; simp

end Geometry

section Chop
variable {W : Type*} {T : SimpleGraph W} {o : W}

private structure RootPaths (T : SimpleGraph W) (o : W) where
  p : ∀ x, T.Walk o x
  simple : ∀ x, (p x).IsPath
  unique : ∀ x (q : T.Walk o x), q.IsPath → q = p x

private lemma factor (R : RootPaths T o) {x y : W} (h : x ∈ (R.p y).support) :
    ∃ q : T.Walk x y, R.p y = (R.p x).append q := by
  obtain ⟨p,q,hp,_,e⟩ := (R.simple y).mem_support_iff_exists_append.mp h
  exact ⟨q,by rw [e,R.unique _ p hp]⟩

private lemma above (R : RootPaths T o) {x y z : W}
    (h : x ∈ (R.p y).support) (k : y ∈ (R.p z).support) : x ∈ (R.p z).support := by
  obtain ⟨q,eq⟩ := factor R k
  rw [eq]
  exact Walk.support_subset_support_append_left _ _ h

private lemma inBranch (R : RootPaths T o) {x y : W} (h : x ∈ (R.p y).support) :
    ∃ q : T.Walk x y, ∀ t ∈ q.support, x ∈ (R.p t).support ∧ t ∈ (R.p y).support := by
  obtain ⟨q,eq⟩ := factor R h
  have hp := R.simple y
  rw [eq] at hp
  refine ⟨q,fun t ht => ⟨?_,by rw [eq]; exact Walk.support_subset_support_append_right _ _ ht⟩⟩
  obtain ⟨l,r,_,_,e⟩ := hp.of_append_right.mem_support_iff_exists_append.mp ht
  rw [e,Walk.append_assoc] at hp
  rw [← R.unique t _ hp.of_append_left]
  exact Walk.support_subset_support_append_left _ _ (R.p x).end_mem_support

private lemma child (R : RootPaths T o) {x y : W} (h : x ∈ (R.p y).support) (hne : x ≠ y) :
    ∃ z, T.Adj x z ∧ (R.p x).length < (R.p z).length ∧ z ∈ (R.p y).support := by
  obtain ⟨q,eq⟩ := factor R h
  cases q with
  | nil => contradiction
  | @cons _ z _ h p =>
    have hp := R.simple y
    rw [eq,← Walk.cons_nil_append h p,Walk.append_assoc,← Walk.concat_eq_append] at hp
    refine ⟨z,h,?_,?_⟩
    · rw [← R.unique _ _ hp.of_append_left,Walk.length_concat]
      omega
    · rw [eq,Walk.mem_support_append_iff]
      exact .inr (by simp)

variable [Fintype W]

omit [Fintype W] in
private lemma sumCover [DecidableEq W] {I : Type*} (f : I → Finset W) (s : Finset I) (m : W → ℕ) :
    ∑ x ∈ s.biUnion f, m x ≤ ∑ i ∈ s, ∑ x ∈ f i, m x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact le_trans (Nat.le_add_right _ (∑ x ∈ f i ∩ s.biUnion f, m x))
      (sum_union_inter.le.trans (Nat.add_le_add_left ih _))

omit [Fintype W] in
private lemma depth (R : RootPaths T o) {x y : W} (h : x ∈ (R.p y).support) (hne : x ≠ y) :
    (R.p x).length < (R.p y).length := by
  obtain ⟨q,eq⟩ := factor R h
  rw [eq,Walk.length_append]
  cases q with
  | nil => contradiction
  | cons => simp

/- Process a deepest eligible vertex. Neighbors of deleted vertices and
the root have an extra credit of k so that a light remainder can close.
The actual weight of a piece always counts marks alone. -/
omit [Fintype V] in
private lemma chop [DecidableEq W] (R : RootPaths T o) (hd : ∀ x, deg T x ≤ 2048)
    (f : W ↪ V) (hf : ∀ x y, T.Adj x y → G.Adj (f x) (f y))
    (Z : Finset W) (k : ℕ) (m : W → ℕ) (hm : ∀ x, m x ≤ k)
    (A : Finset W) (ha : ∀ y ∈ A, ∀ x ∈ (R.p y).support, x ∈ A) :
    let roots := insert o (Z.biUnion (openNbr T))
    let cost := fun x => m x + if x ∈ roots then k else 0
    ∃ P : Finset (Finset V), (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      P.biUnion id = (A \ Z).map f ∧
      (∀ p ∈ P, (induceFinset G p).Connected ∧
        (∑ x ∈ A with f x ∈ p, m x) ≤ 2049 * k) ∧
      k * P.card ≤ ∑ x ∈ A, cost x := by
  intro roots cost
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hA]
      exact ⟨∅,by simp⟩
    let F := fun x => A.filter fun y => x ∈ (R.p y).support
    let U := A.filter fun x => x ∈ Z ∨ k ≤ ∑ y ∈ F x, cost y
    have hu : o ∈ U := by
      obtain ⟨a,ha'⟩ := hA
      have ho := ha a ha' o (R.p a).start_mem_support
      have h : o ∈ F o := mem_filter.mpr ⟨ho,(R.p o).start_mem_support⟩
      exact mem_filter.mpr ⟨ho,.inr ((show k ≤ cost o by simp [cost,roots]).trans
        (single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) h))⟩
    obtain ⟨x,hx,hmx⟩ := exists_max_image U (fun y => (R.p y).length) ⟨o,hu⟩
    obtain ⟨hxa,hxx⟩ := mem_filter.mp hx
    have hfx : x ∈ F x := mem_filter.mpr ⟨hxa,(R.p x).end_mem_support⟩
    have sub : F x ⊆ A := filter_subset ..
    have down (y) (hy : y ∈ A \ F x) (z) (hz : z ∈ (R.p y).support) : z ∈ A \ F x := by
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨ha _ h₁ _ hz,fun h => h₂ (mem_filter.mpr
        ⟨h₁,above R (mem_filter.mp h).2 hz⟩)⟩
    obtain ⟨P,hP,he,hp,hc⟩ := ih (A \ F x) (sdiff_ssubset sub ⟨x,hfx⟩) down
    have ht := sum_sdiff (f := cost) sub
    have small (y) (h : y ∈ A) (hl : (R.p x).length < (R.p y).length) :
        y ∉ Z ∧ (∑ z ∈ F y, cost z) < k := by
      have hn : y ∉ U := fun h' => hl.not_ge (hmx y h')
      simpa [U,h] using hn
    have dis (p) (h : p ∈ P) (y) (hy : y ∈ F x) : f y ∉ p := by
      intro h'
      have ha' : f y ∈ P.biUnion id := mem_biUnion.mpr ⟨p,h,h'⟩
      rw [he,mem_map' f] at ha'
      exact (mem_sdiff.mp (mem_sdiff.mp ha').1).2 hy
    have old (p) (h : p ∈ P) : (induceFinset G p).Connected ∧
        (∑ y ∈ A with f y ∈ p, m y) ≤ 2049 * k := by
      have eq : (A.filter fun y => f y ∈ p) = (A \ F x).filter fun y => f y ∈ p := by
        ext y
        simp only [mem_filter,mem_sdiff]
        exact ⟨fun h' => ⟨⟨h'.1,fun hy => dis p h y hy h'.2⟩,h'.2⟩, fun h' => ⟨h'.1.1,h'.2⟩⟩
      rw [eq]
      exact hp p h
    by_cases hz : x ∈ Z
    · have hsub : F x ⊆ Z := by
        intro y hy
        by_cases h : x = y
        · exact h ▸ hz
        obtain ⟨a,b⟩ := mem_filter.mp hy
        obtain ⟨c,hc',hl,hcy⟩ := child R b h
        have hca := ha _ a _ hcy
        have hcr : c ∈ roots := mem_insert_of_mem (mem_biUnion.mpr ⟨x,hz,by simp [openNbr,hc']⟩)
        have hcf : c ∈ F c := mem_filter.mpr ⟨hca,(R.p c).end_mem_support⟩
        exact ((small c hca hl).2.not_ge ((show k ≤ cost c by simp [cost,hcr]).trans
          (single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hcf))).elim
      refine ⟨P,hP,?_,old,hc.trans (sum_le_sum_of_subset sdiff_subset)⟩
      rw [he,sdiff_sdiff_left,sup_eq_right.mpr hsub]
    have clearZ : Disjoint (F x) Z := by
      apply Finset.disjoint_left.mpr
      intro y hy
      by_cases h : x = y
      · exact h ▸ hz
      exact (small y (sub hy) (depth R (mem_filter.mp hy).2 h)).1
    let p := (F x).map f
    have mx : f x ∈ p := mem_map.mpr ⟨x,hfx,rfl⟩
    have conn : (induceFinset G p).Connected := by
      have reach (a : p) : (induceFinset G p).Reachable ⟨f x,mx⟩ a := by
        obtain ⟨y,hy,ey⟩ := mem_map.mp a.property
        obtain ⟨q,hq⟩ := inBranch R (mem_filter.mp hy).2
        let g : T →g G := ⟨f,fun h => hf _ _ h⟩
        have hs (z) (h : z ∈ (q.map g).support) : z ∈ (p : Set V) := by
          rw [Walk.support_map] at h
          obtain ⟨t,ht',rfl⟩ := List.mem_map.mp h
          exact mem_map.mpr ⟨t,mem_filter.mpr ⟨ha _ (sub hy) _ (hq t ht').2,(hq t ht').1⟩,rfl⟩
        have h := ((q.map g).induce (p : Set V) hs).reachable
        exact h.trans (show (induceFinset G p).Reachable _ a from
          (Subtype.ext ey : (⟨g y,hs _ (q.map g).end_mem_support⟩ : p) = a) ▸ Reachable.refl _)
      exact (connected_iff _).mpr ⟨fun a b => (reach a).symm.trans (reach b),⟨⟨_,mx⟩⟩⟩
    have light : (∑ y ∈ A with f y ∈ p, m y) ≤ 2049*k := by
      let C := (openNbr T x).filter fun z => z ∈ A ∧ (R.p x).length < (R.p z).length
      have hc' : C.card ≤ 2048 := (card_le_card (filter_subset ..)).trans (hd x)
      have hsub : (A.filter fun y => f y ∈ p) ⊆ {x} ∪ C.biUnion F := by
        intro y hy
        obtain ⟨hya,hyp⟩ := mem_filter.mp hy
        have hfy : y ∈ F x := by simpa [p] using hyp
        by_cases h : x = y
        · simp [h]
        obtain ⟨c,hc'',hl,hcy⟩ := child R (mem_filter.mp hfy).2 h
        exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_filter.mpr
          ⟨by simp [openNbr,hc''],ha _ hya _ hcy,hl⟩,mem_filter.mpr ⟨hya,hcy⟩⟩)
      have h₁ (c) (h : c ∈ C) : (∑ y ∈ F c, m y) ≤ k := by
        obtain ⟨_,hca,hl⟩ := mem_filter.mp h
        exact (sum_le_sum (fun y _ => show m y ≤ cost y from Nat.le_add_right ..)).trans
          (small c hca hl).2.le
      have h₂ := (sumCover F C m).trans (sum_le_sum h₁)
      rw [sum_const,smul_eq_mul] at h₂
      have h₃ := h₂.trans (Nat.mul_le_mul_right k hc')
      have hu' : (∑ y ∈ ({x} : Finset W) ∪ C.biUnion F, m y) +
          (∑ y ∈ ({x} : Finset W) ∩ C.biUnion F, m y) =
          (∑ y ∈ ({x} : Finset W), m y) + ∑ y ∈ C.biUnion F, m y := sum_union_inter
      rw [sum_singleton] at hu'
      have hle := sum_le_sum_of_subset (f := m) hsub
      have := hm x
      omega
    refine ⟨insert p P,?_,?_,?_,?_⟩
    · have hdis (a) (h : a ∈ P) : Disjoint p a := by
        apply Finset.disjoint_left.mpr
        intro t ht'
        obtain ⟨y,hy,rfl⟩ := mem_map.mp ht'
        exact dis a h y hy
      intro a ha' b hb' hn
      rcases mem_insert.mp ha' with rfl | h <;> rcases mem_insert.mp hb' with rfl | h'
      · contradiction
      · exact hdis b h'
      · exact (hdis a h).symm
      exact hP h h' hn
    · rw [biUnion_insert,he]
      change (F x).map f ∪ _ = _
      rw [← map_union]
      congr 1
      ext y
      simp only [mem_union,mem_sdiff]
      have h1 := @sub y
      have h2 : y ∈ F x → y ∉ Z := fun h => Finset.disjoint_left.mp clearZ h
      tauto
    · intro a h
      rcases mem_insert.mp h with rfl | h
      · exact ⟨conn,light⟩
      exact old a h
    · have h₁ := Nat.mul_le_mul_left k (card_insert_le p P)
      rw [Nat.mul_succ] at h₁
      have h₂ := hxx.resolve_left hz
      omega
end Chop


variable {A U X : Finset V}
private def load (m : V → Finset V) (B : Finset V) (y : V) :=
  (B.filter fun x => y ∈ m x).card

omit [Fintype V] in
private lemma loadSum (m : V → Finset V) (B A : Finset V) :
    ∑ y ∈ A, load m B y = ∑ x ∈ B, (m x ∩ A).card := by
  have he (x) : m x ∩ A = A.filter fun y => y ∈ m x := by ext; simp [and_comm]
  have eq (s : Finset V) (p : V → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by simp [sum_boole]
  simp only [load,he,eq]
  rw [sum_comm]

omit [Fintype V] in
private lemma pieces (ht : PhysicalTree2048 G A) (U : Finset V) (m : V → Finset V)
    (hc : ∀ y, load m B y ≤ Kparam n)
    (hs : ∀ x ∈ B, (m x).card = fresh_h n) :
    ∃ P : Finset (Finset V), (↑P : Set (Finset V)).PairwiseDisjoint id ∧
      P.biUnion id = A \ U ∧
      (∀ p ∈ P, (induceFinset G p).Connected ∧
        (∑ y ∈ p, load m B y) ≤ 2049 * fresh_k0 n) ∧
      fresh_k0 n * P.card ≤ fresh_h n * B.card +
        fresh_k0 n * (1 + 2048 * (U ∩ A).card) := by
  obtain ⟨⟨v,hv⟩,T,hT,htr,hd⟩ := ht
  let o : A := ⟨v,hv⟩
  let R : RootPaths T o := {
    p := fun x => (htr.existsUnique_path o x).choose
    simple := fun x => (htr.existsUnique_path o x).choose_spec.1
    unique := fun x => (htr.existsUnique_path o x).choose_spec.2 }
  let f := Function.Embedding.subtype (· ∈ A)
  let Z := univ.filter fun y : A => y.val ∈ U
  let w := fun x : A => load m B x.val
  have hw (x) : w x ≤ fresh_k0 n :=
    (hc _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2 ^ 18))
  obtain ⟨P,hP,he,hp,hc'⟩ := chop (G := G) R hd f (fun _ _ h => hT h) Z (fresh_k0 n)
    w hw univ (fun _ _ _ _ => mem_univ _)
  have hmap : (univ \ Z).map f = A \ U := by
    ext y
    simp only [mem_map,mem_sdiff,mem_univ,Z,mem_filter,true_and]
    exact ⟨by rintro ⟨x,h,rfl⟩; exact ⟨x.property,h⟩,fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩⟩
  rw [hmap] at he
  refine ⟨P,hP,he,?_,hc'.trans ?_⟩
  · intro p h
    have sub : p ⊆ A := (show p ⊆ P.biUnion id from subset_biUnion_of_mem id h).trans
      (he.le.trans sdiff_subset)
    have eq : (univ.filter fun x : A => f x ∈ p).map f = p := by
      ext y
      simp only [mem_map,mem_filter,mem_univ,true_and]
      exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,fun hy => ⟨⟨y,sub hy⟩,hy,rfl⟩⟩
    refine ⟨(hp p h).1,?_⟩
    rw [← eq,sum_map]
    exact (hp p h).2
  · have hz : Z.card ≤ (U ∩ A).card := by
      apply card_le_card_of_injOn f _ f.injective.injOn
      exact fun x hx => mem_inter.mpr ⟨(mem_filter.mp hx).2,x.property⟩
    have hr : (insert o (Z.biUnion (openNbr T))).card ≤ 1 + 2048 * (U ∩ A).card := by
      have ha := card_biUnion_le (s := Z) (t := openNbr T)
      have hb := ha.trans (sum_le_sum (fun x _ => hd x))
      rw [sum_const,smul_eq_mul] at hb
      have := card_insert_le o (Z.biUnion (openNbr T))
      omega
    rw [sum_add_distrib]
    apply Nat.add_le_add
    · change ∑ x : A, load m B x.val ≤ _
      rw [← sum_subtype A (fun _ => Iff.rfl) (load m B), loadSum,mul_comm,← smul_eq_mul,
        ← sum_const]
      exact sum_le_sum fun x h => (card_le_card inter_subset_left).trans_eq (hs x h)
    simp only [← sum_filter,sum_const,smul_eq_mul,filter_mem_eq_inter,univ_inter]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hr

private def Sparse (n : ℕ) (G : SimpleGraph V) (B : Finset V) :=
  ∀ Y ⊆ B, ∃ I ⊆ Y, IsIndepSet G I ∧ Y.card ≤ Kparam n * I.card

private lemma marks (ha : ∀ I, IsIndepSet G I → 2 * fresh_h n * I.card ≤ (Gamma G I ∩ A).card)
    (hb : Sparse n G B) :
    ∃ m : V → Finset V, (∀ y, load m B y ≤ Kparam n) ∧
      (∀ x ∈ B, (m x).card = fresh_h n) ∧ (∀ x ∈ B, m x ⊆ A ∩ openNbr G x) := by
  let d := fun x => if x ∈ B then fresh_h n else 0
  let N := fun x => A ∩ openNbr G x
  let e := fun x y => if y ∈ N x then 1 else 0
  have cut (X W : Finset V) :
      ∑ x ∈ X, d x ≤ (∑ x ∈ X, ∑ y ∈ univ \ W, e x y) + ∑ _ ∈ W, Kparam n := by
    let C := X ∩ B
    let Y := C.filter fun x => (N x \ W).card < fresh_h n
    have hy : Y ⊆ C := filter_subset ..
    obtain ⟨I,hi,hI,hc⟩ := hb Y (hy.trans inter_subset_right)
    have hsub : Gamma G I ∩ A ⊆ W ∪ I.biUnion (fun x => N x \ W) := by
      intro y h
      by_cases hw : y ∈ W
      · exact mem_union_left _ hw
      obtain ⟨hg,hay⟩ := mem_inter.mp h
      obtain ⟨x,hx,hxy⟩ := (mem_filter.mp hg).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨hay,by simp [openNbr,hxy]⟩,hw⟩⟩)
    have h₁ := (ha I hI).trans ((card_le_card hsub).trans (card_union_le ..))
    have h₂ : (I.biUnion fun x => N x \ W).card ≤ I.card * fresh_h n := by
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (s := I) (fun x h => (mem_filter.mp (hi h)).2.le)
    have h₃ : fresh_h n * I.card ≤ W.card := by
      rw [mul_comm I.card] at h₂
      rw [mul_assoc] at h₁
      omega
    have h₄ : Y.card * fresh_h n ≤ W.card * Kparam n := by
      refine (Nat.mul_le_mul_right _ hc).trans ?_
      rw [mul_assoc,mul_comm I.card,mul_comm W.card]
      exact Nat.mul_le_mul_left _ h₃
    have eq (x) : (∑ y ∈ univ \ W, e x y) = (N x \ W).card := by
      unfold e
      rw [sum_boole,Nat.cast_id]
      congr 1
      ext
      simp [and_comm]
    have h₅ : (C \ Y).card * fresh_h n ≤ ∑ x ∈ X, ∑ y ∈ univ \ W, e x y := by
      refine le_trans ?_ (sum_le_sum_of_subset (show C \ Y ⊆ X from sdiff_subset.trans inter_subset_left))
      rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      rw [eq]
      exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    have eq' : ∑ x ∈ X, d x = C.card * fresh_h n := by simp [d,C]
    rw [eq',← card_sdiff_add_card_eq_card hy,add_mul,sum_const,smul_eq_mul]
    exact Nat.add_le_add h₅ h₄
  obtain ⟨g,hg,hd,hc⟩ := (bipartite_flow_iff d e (fun _ => Kparam n)).mpr cut
  let m := fun x => univ.filter fun y => g x y ≠ 0
  have eq (x y) : g x y = if y ∈ m x then 1 else 0 := by
    have h := hg x y
    simp only [m,mem_filter,mem_univ,true_and]
    unfold e at h
    split_ifs at * <;> omega
  refine ⟨m,?_,?_,?_⟩
  · intro y
    have h := hc y
    simp_rw [eq] at h
    rw [sum_boole] at h
    exact (card_le_card (filter_subset_filter _ (subset_univ B))).trans h
  · intro x hx
    simpa [eq,d,hx] using hd x
  intro x _ y hy
  have h := hg x y
  rw [eq,if_pos hy] at h
  by_contra hn
  simp [e,show y ∉ N x from hn] at h


section Transfer
variable {I J : Type*} [Fintype I] [Fintype J] {H : SimpleGraph I} {K : SimpleGraph J}

private lemma good (e : H ≃g K) (h : IsGood n H) : IsGood n K := by
  have card := Fintype.card_congr e.toEquiv
  refine ⟨card ▸ h.1,?_⟩
  intro S U W he hs ht hu ha hb hx
  let f := e.symm.toEquiv.toEmbedding
  have eq : S.map f ∪ U.map f ∪ W.map f = univ := by
    rw [← map_union,← map_union,he,map_univ_equiv]
  have hv := h.2 _ _ _ eq ((disjoint_map _).mpr hs) ((disjoint_map _).mpr ht)
    ((disjoint_map _).mpr hu) ha.map hb.map (by
      intro a h₁ b h₂
      obtain ⟨u,hu',rfl⟩ := mem_map.mp h₁
      obtain ⟨v,hv',rfl⟩ := mem_map.mp h₂
      exact fun h' => hx u hu' v hv' (e.symm.map_rel_iff.mp h'))
  simpa only [card_map,card] using hv

private lemma localIso (e : H ≃g K) (h : IsLocal n H) : IsLocal n K := by
  obtain ⟨Y,hy⟩ := exists_isNIndepSet_indepNum (G := K)
  let f := e.symm.toEquiv.toEmbedding
  have hi : IsIndepSet H (Y.map f) := by
    intro a ha b hb hne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hb
    exact fun had => hy.isIndepSet hu hv (fun h' => hne (congrArg f h')) (e.symm.map_rel_iff.mp had)
  have hc := hi.card_le_indepNum
  rw [card_map,hy.card_eq] at hc
  exact ⟨good e h.1,(Nat.cast_le.mpr hc).trans_lt (by rw [← Fintype.card_congr e.toEquiv]; exact h.2)⟩

private lemma usableIso (e : H ≃g K) (h : IsUsableForIncidence n H) :
    IsUsableForIncidence n K := by
  refine ⟨good e h.1,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  apply (h.2 x).trans_le
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mpr (mem_filter.mp hz).2⟩

private def flat (H : SimpleGraph I) (A : Finset I) (B : Finset A) :
    induceFinset (induceFinset H A) B ≃g
      induceFinset H (B.map (Function.Embedding.subtype (· ∈ A))) := by
  let f := Function.Embedding.subtype (· ∈ A)
  let g : B → B.map f := fun x => ⟨x.val.val,mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : B.map f => x.val) h))
    intro y
    obtain ⟨x,hx,he⟩ := mem_map.mp y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective g hg,by intros; rfl⟩

end Transfer

variable {Valid : V → Finset V → Prop} {w : V}

private def constrain (M : ResourceMenu n Valid w) (h : M.On S) :
    ResourceMenu n (fun i A => A ⊆ S ∧ Valid i A) w where
  Skel := M.Skel
  σ := M.σ
  frame s := {
    skelRes := (M.frame s).skelRes
    away := (M.frame s).away
    small := (M.frame s).small
    count := (M.frame s).count
    ltD := (M.frame s).ltD
    ltn := (M.frame s).ltn
    req := (M.frame s).req
    realize := fun f ha hb => ⟨union_subset (h s).1
      (biUnion_subset.mpr fun i _ => (h s).2 i (f i)),(M.frame s).realize f ha hb⟩ }
  bound := M.bound

private def Balanced (n : ℕ) (Valid : V → Finset V → Prop) (R S : Finset V) :=
  ∃ M : ∀ i : R, ResourceMenu n (fun i A => A ⊆ S ∧ Valid i A) i.val, MenuLoad n R M

private lemma price (n : ℕ) (Valid : V → Finset V → Prop) (R S : Finset V) :
    ∃ Z B : Finset V, B ⊆ R ∧ 16 * Z.card ≤ R.card ∧
      (∀ Y ⊆ B, Y.Nonempty → ∃ i ∈ Y, ∀ T ⊆ S, T ⊆ Y ∪ (univ \ (Z ∪ B)) →
        ¬ HasResourceMenu n Valid T i) ∧
      Balanced n Valid (R \ (Z ∪ B)) (S \ (Z ∪ B)) := by
  obtain ⟨Z,B,hb,_,hz,he,M,hm,hl⟩ := lemma_3_4_menus n (fun i A => A ⊆ S ∧ Valid i A) R
  refine ⟨Z,B,hb,hz,?_,?_⟩
  · intro Y hy hne
    obtain ⟨i,hi,hn⟩ := he Y hy hne
    refine ⟨i,hi,?_⟩
    rintro T hT ht ⟨N,hN⟩
    exact hn ⟨constrain N (show N.On S from fun s => ⟨(hN s).1.trans hT,
      fun j o => ((hN s).2 j o).trans hT⟩),fun s => ⟨(hN s).1.trans ht,
        fun j o => ((hN s).2 j o).trans ht⟩⟩
  · let D := univ \ (Z ∪ B)
    have hs (A : Finset V) (h : A ⊆ S) (hd : A ⊆ D) : A ⊆ S \ (Z ∪ B) :=
      fun _ ha => mem_sdiff.mpr ⟨h ha,(mem_sdiff.mp (hd ha)).2⟩
    let N := fun i => constrain (M i) (hm i)
    let L : ∀ i : ↥(R \ (Z ∪ B)), ResourceMenu n
        (fun i A => A ⊆ S \ (Z ∪ B) ∧ Valid i A) i.val := fun i => {
      Skel := (N i).Skel
      σ := (N i).σ
      frame := fun s => {
        skelRes := ((N i).frame s).skelRes
        away := ((N i).frame s).away
        small := ((N i).frame s).small
        count := ((N i).frame s).count
        ltD := ((N i).frame s).ltD
        ltn := ((N i).frame s).ltn
        req := ((N i).frame s).req
        realize := by
          intro f ha hb
          obtain ⟨h₁,h₂,h₃⟩ := ((N i).frame s).realize f ha hb
          exact ⟨hs _ h₂ h₁,h₃⟩ }
      bound := (N i).bound }
    exact ⟨L,hl⟩

private lemma localGroup (hn : 3 ≤ n) (hv : Fintype.card V ≤ n) (G : SimpleGraph V)
    (R : Finset V) :
    ∃ Z B : Finset V, B ⊆ R ∧ 16 * Z.card ≤ R.card ∧ Sparse n G B ∧
      Balanced n (LocalRealization G) (R \ (Z ∪ B)) (R \ (Z ∪ B)) := by
  obtain ⟨Z,B,hb,hz,he,hM⟩ := price n (LocalRealization G) R R
  refine ⟨Z,B,hb,hz,?_,hM⟩
  intro Y hy
  let f := Function.Embedding.subtype (· ∈ Y)
  obtain ⟨I,hI⟩ := exists_isNIndepSet_indepNum (G := induceFinset G Y)
  have sub (A : Finset Y) : A.map f ⊆ Y := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact a.property
  refine ⟨I.map f,sub I,?_,?_⟩
  · intro x hx y h' hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_map.mp h'
    exact hI.isIndepSet ha hb' (fun e => hne (congrArg f e))
  rw [card_map,hI.card_eq]
  by_contra! h
  obtain ⟨T,hT,hl⟩ := lemma_3_1_local (G := induceFinset G Y) hn
    (by simpa using (card_le_univ Y).trans hv) (by simpa using h)
  obtain ⟨i,hi,hh⟩ := he (T.map f) ((sub T).trans hy) hT.map
  exact hh _ ((sub T).trans (hy.trans hb)) subset_union_left
    (lemma_3_3_local_menu hn (localIso (flat G Y T) hl) hi)


section Incidence
variable {P : Finset (Finset V)} {m : V → Finset V}

private abbrev Index (B : Finset V) (P : Finset (Finset V)) := ↥B ⊕ ↥P

private def incidence (B : Finset V) (P : Finset (Finset V)) (m : V → Finset V) :
    SimpleGraph (Index B P) where
  Adj i j := match i,j with
    | .inl x,.inr p | .inr p,.inl x => (m x ∩ p.val).Nonempty
    | _,_ => False
  symm := by constructor; rintro (_|_) (_|_) <;> exact id
  loopless := by constructor; rintro (_|_) <;> exact id

private def lefts (R : Finset (Index B P)) :=
  B.filter fun x => ∃ hx : x ∈ B, Sum.inl (⟨x,hx⟩ : B) ∈ R

private def rights (R : Finset (Index B P)) :=
  P.filter fun p => ∃ hp : p ∈ P, Sum.inr (⟨p,hp⟩ : P) ∈ R

private def select (B : Finset V) (P : Finset (Finset V)) (S : Finset V) :=
  (univ.filter fun i : Index B P => Sum.elim (fun x : B => x.val ∈ S) (fun _ => False) i)

omit [Fintype V] in
private lemma inL (R : Finset (Index B P)) (x : B) :
    x.val ∈ lefts R ↔ Sum.inl x ∈ R := by simp [lefts,x.property]
omit [Fintype V] in
private lemma inR (R : Finset (Index B P)) (p : P) :
    p.val ∈ rights R ↔ Sum.inr p ∈ R := by simp [rights,p.property]

omit [Fintype V] in
private lemma counts (R : Finset (Index B P)) :
    R.card = (lefts R).card + (rights R).card := by
  let L := univ.filter fun x : B => Sum.inl x ∈ R
  let D := univ.filter fun p : P => Sum.inr p ∈ R
  have he : R = L.image Sum.inl ∪ D.image Sum.inr := by
    ext i
    cases i <;> simp [L,D]
  have hl : lefts R = L.image Subtype.val := by ext; simp [lefts,L]
  have hd : rights R = D.image Subtype.val := by ext; simp [rights,D]
  rw [hl,hd,he,card_union_of_disjoint (by simp [Finset.disjoint_left]),
    card_image_of_injective _ Sum.inl_injective,card_image_of_injective _ Sum.inr_injective,
    card_image_of_injective _ Subtype.val_injective,card_image_of_injective _ Subtype.val_injective]

private lemma edgeBound (R : Finset (Index B P))
    (hs : ∀ x ∈ B, ∀ p ∈ P, (m x ∩ p).card ≤ 1) :
    ∑ x ∈ lefts R, ∑ p ∈ rights R, (m x ∩ p).card ≤ edgeCount (induceFinset (incidence B P m) R) := by
  let H := induceFinset (incidence B P m) R
  let N := fun x => (rights R).filter fun p => (m x ∩ p).Nonempty
  have he (x) (hx : x ∈ lefts R) :
      ∑ p ∈ rights R, (m x ∩ p).card = (N x).card := by
    have eq (p) (hp : p ∈ rights R) :
        (m x ∩ p).card = if (m x ∩ p).Nonempty then 1 else 0 := by
      have h := hs x (mem_filter.mp hx).1 p (mem_filter.mp hp).1
      split
      next h' => exact le_antisymm h h'.card_pos
      next h' => simp [not_nonempty_iff_eq_empty.mp h']
    rw [sum_congr rfl eq,sum_boole,Nat.cast_id]
  rw [sum_congr rfl he,← card_sigma (σ := fun _ : V => Finset V)]
  let E := (lefts R).sigma (α := fun _ : V => Finset V) N
  let a := fun e : E => (⟨e.val.1,(mem_filter.mp (mem_sigma.mp e.property).1).1⟩ : B)
  let b := fun e : E => (⟨e.val.2,(mem_filter.mp (mem_filter.mp
    (mem_sigma.mp e.property).2).1).1⟩ : P)
  let l := fun e : E => (⟨Sum.inl (a e),(inL R (a e)).mp (mem_sigma.mp e.property).1⟩ : R)
  let r := fun e : E => (⟨Sum.inr (b e),(inR R (b e)).mp
    (mem_filter.mp (mem_sigma.mp e.property).2).1⟩ : R)
  let g : E → H.edgeSet := fun e =>
    ⟨s(l e,r e),(mem_filter.mp (mem_sigma.mp e.property).2).2⟩
  have hg : Function.Injective g := by
    intro e d h
    have eq : s(l e,r e) = s(l d,r d) := congrArg Subtype.val h
    simp only [Sym2.eq_iff,l,r,Subtype.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,false_and,or_false] at eq
    apply Subtype.ext
    exact Sigma.ext (congrArg Subtype.val eq.1) (heq_of_eq (congrArg Subtype.val eq.2))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    (show Nat.card ↥E ≤ edgeCount H from Nat.card_le_card_of_injective g hg)

private lemma incGroup (hn : 3 ≤ n) (hv : Fintype.card (Index B P) ≤ n)
    (G : SimpleGraph V) (m : V → Finset V) (hs : ∀ x ∈ B, ∀ p ∈ P, (m x ∩ p).card ≤ 1) :
    let L := select B P B
    ∃ Z Y : Finset (Index B P), Y ⊆ L ∧ 16 * Z.card ≤ B.card ∧
      (∑ x ∈ lefts Y, ∑ p ∈ P \ rights Z, (m x ∩ p).card) ≤
        Kparam n * ((lefts Y).card + P.card) ∧
      Balanced n (Universal (incidence B P m) G) (L \ (Z ∪ Y)) (univ \ (Z ∪ Y)) := by
  intro L
  let H := incidence B P m
  obtain ⟨Z,Y,hy,hz,he,hM⟩ := price n (Universal H G) L univ
  have no (p : P) : Sum.inr p ∉ L := by simp [L,select]
  have hL : L.card ≤ B.card := by
    rw [counts]
    have eq : rights L = ∅ := by ext p; simp [rights,no]
    rw [eq,card_empty,add_zero]
    exact card_le_card (filter_subset ..)
  refine ⟨Z,Y,hy,hz.trans hL,?_,hM⟩
  let R := Y ∪ (univ \ (Z ∪ L))
  have hl : lefts R = lefts Y := by
    ext x
    by_cases hx : x ∈ B
    · have h : Sum.inl (⟨x,hx⟩ : B) ∈ L := by simp [L,select]
      simp [lefts,R,h,hx]
    simp [lefts,hx]
  have hr : rights R = P \ rights Z := by
    ext p
    by_cases hp : p ∈ P
    · have h : Sum.inr (⟨p,hp⟩ : P) ∉ Y := fun h' => no _ (hy h')
      simp [rights,R,no,h,hp]
    simp [rights,hp]
  rw [← hl,← hr]
  refine (edgeBound R hs).trans ?_
  have hc : Fintype.card R ≤ (lefts R).card + P.card := by
    rw [Fintype.card_coe,counts]
    exact Nat.add_le_add_left (card_le_card (filter_subset ..)) _
  refine le_trans ?_ (Nat.mul_le_mul_left _ hc)
  by_contra! h
  obtain ⟨D,hD,hd⟩ := lemma_3_1_incidence (G := induceFinset H R) hn
    (by simpa using (card_le_univ R).trans hv) h
  let T := D.map (Function.Embedding.subtype (· ∈ R))
  have ht : IsUsableForIncidence n (induceFinset H T) := usableIso (flat H R D) hd
  have sub : T ⊆ R := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  have hne : (T ∩ Y).Nonempty := by
    obtain ⟨x,hx⟩ := (show T.Nonempty from hD.map)
    have hdeg := ht.2 ⟨x,hx⟩
    obtain ⟨y,hy'⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hdeg)
    have had : H.Adj x y.val := (mem_filter.mp hy').2
    have hit (z) (hz' : z ∈ T) (hzl : z ∈ L) : (T ∩ Y).Nonempty :=
      ⟨z,mem_inter.mpr ⟨hz',(mem_union.mp (sub hz')).resolve_right
        (fun e => (mem_sdiff.mp e).2 (mem_union_right _ hzl))⟩⟩
    obtain ⟨y,hy''⟩ := y
    cases x with
    | inl a => exact hit _ hx (by simp [L,select])
    | inr p =>
      cases y with
      | inl a => exact hit _ hy'' (by simp [L,select])
      | inr q => exact False.elim had
  obtain ⟨i,hi,hno⟩ := he _ inter_subset_right hne
  have sub' : T ⊆ T ∩ Y ∪ (univ \ (Z ∪ Y)) := by
    intro x hx
    rcases mem_union.mp (sub hx) with h' | h'
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h'⟩)
    exact mem_union_right _ (sdiff_subset_sdiff (Subset.refl _) (union_subset_union_right hy) h')
  apply hno T (subset_univ _) sub'
  refine universalMenu hn G ?_ ht (mem_inter.mp hi).1
  refine ⟨fun x => x.val.isLeft,?_⟩
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  cases a <;> cases b <;> simp [induceFinset,H,incidence]


end Incidence

private def Fits (G : SimpleGraph V) (R S : Finset V) :=
  ∃ sw : ∀ i : R, Switch G i.val, (∀ i, (sw i).support ⊆ S) ∧
    Pairwise fun i j => Disjoint (sw i).support (sw j).support

omit [Fintype V] in
private lemma fitsMono {R R' S S' : Finset V} (h : Fits G R S) (hr : R' ⊆ R) (hs : S ⊆ S') :
    Fits G R' S' := by
  obtain ⟨sw,ha,hb⟩ := h
  exact ⟨fun i => sw ⟨i,hr i.property⟩,fun i => (ha _).trans hs,
    fun {_ _} h => hb (fun e => h (Subtype.ext (congrArg (fun a : R => a.val) e)))⟩

omit [Fintype V] in
private lemma combine {R R' S S' : Finset V} (h : Fits G R S) (h' : Fits G R' S')
    (hd : Disjoint S S') : Fits G (R ∪ R') (S ∪ S') := by
  obtain ⟨f,hf,df⟩ := h
  obtain ⟨g,hg,dg⟩ := h'
  have other (i : ↥(R ∪ R')) (h : i.val ∉ R) := (mem_union.mp i.property).resolve_left h
  refine ⟨fun i => if h : i.val ∈ R then f ⟨i,h⟩ else g ⟨i,other i h⟩,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact (hf _).trans subset_union_left
    exact (hg _).trans subset_union_right
  intro i j h
  have ne : i.val ≠ j.val := fun e => h (Subtype.ext e)
  dsimp only
  split <;> split
  · exact df (fun e => ne (congrArg (fun x : R => x.val) e))
  · exact hd.mono (hf _) (hg _)
  · exact hd.symm.mono (hg _) (hf _)
  exact dg (fun e => ne (congrArg (fun x : R' => x.val) e))

private structure Layout (G : SimpleGraph V) (U O : Finset V) where
  g : V → Finset V
  dis : Pairwise fun i j => Disjoint (g i) (g j)
  self : ∀ x ∈ U ∪ O, x ∈ g x
  old : PrivatePieces G O
  away : Disjoint U old.supports
  sub : ∀ x hx, (old.sw x hx).support ⊆ g x

omit [Fintype V] in
private lemma liftDis {I J : Type*} [DecidableEq J] {f : I → Finset J}
    (h : Pairwise fun i j => Disjoint (f i) (f j)) {S B : Finset I} (hd : Disjoint S B) :
    Disjoint (S.biUnion f) (B.biUnion f) :=
  (disjoint_biUnion_left _ _ _).mpr fun i hi =>
    (disjoint_biUnion_right _ _ _).mpr fun j hj =>
      h (by rintro rfl; exact Finset.disjoint_left.mp hd hi hj)

variable {O : Finset V} {P : Finset (Finset V)} {m : V → Finset V}

private lemma direct (D : Layout G U O) (hx : w ∈ U) (h : Disjoint U O)
    (hp : A ⊆ O) (hc : (induceFinset G A).Connected)
    (ha : m w ⊆ openNbr G w) (ht : 2 ≤ (m w ∩ A).card) :
    Fits G {w} (A.biUnion D.g) := by
  let d : PrivatePieces G A := {
    sw := fun x hx => D.old.sw x (hp hx)
    away := fun x hx => (D.old.away x _).mono_right hp
    disj := fun _ _ _ _ h => D.old.disj _ _ _ _ h }
  have sub : d.supports ⊆ D.old.supports := by
    intro x hx'
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx'
    exact mem_biUnion.mpr ⟨⟨y.val,hp y.property⟩,mem_attach _ _,hy⟩
  obtain ⟨a,ha',b,hb',hne⟩ := one_lt_card.mp ht
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ha'
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hb'
  obtain ⟨sw,hs⟩ := direct_piece_switch d hc (fun e => Finset.disjoint_left.mp h hx (hp e))
    (fun e => Finset.disjoint_left.mp D.away hx (sub e)) h₂ h₄ hne
    (mem_filter.mp (ha h₁)).2 (mem_filter.mp (ha h₃)).2
  have he : sw.support ⊆ A.biUnion D.g := by
    rw [hs]
    apply union_subset
    · exact fun x hx' => mem_biUnion.mpr ⟨x,hx',D.self x (mem_union_right _ (hp hx'))⟩
    intro x hx'
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx'
    exact mem_biUnion.mpr ⟨y,y.property,D.sub _ (hp y.property) hy⟩
  have ex (i : ↥({w} : Finset V)) : ∃ s : Switch G i.val, s.support ⊆ A.biUnion D.g := by
    rw [mem_singleton.mp i.property]
    exact ⟨sw,he⟩
  choose s h' using ex
  exact ⟨s,h',fun {i j} h => (h (Subtype.ext ((mem_singleton.mp i.property).trans
    (mem_singleton.mp j.property).symm))).elim⟩

private lemma reserve (h : Disjoint U O) (hb : B ⊆ U)
    (hm : ∀ x ∈ B, m x ⊆ openNbr G x)
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hp : ∀ p ∈ P, p ⊆ O ∧ (induceFinset G p).Connected) :
    ∃ C ⊆ B, ∃ E ⊆ P, P.card ≤ E.card + B.card ∧
      (∀ x ∈ C, ∀ p ∈ E, (m x ∩ p).card ≤ 1) ∧
      ∀ D : Layout G U O, Fits G (B \ C) (((P \ E).biUnion id).biUnion D.g) := by
  induction B using Finset.strongInductionOn generalizing P with
  | _ B ih =>
    by_cases hsmall : ∀ x ∈ B, ∀ p ∈ P, (m x ∩ p).card ≤ 1
    · refine ⟨B,Subset.rfl,P,Subset.rfl,Nat.le_add_right ..,hsmall,fun D => ?_⟩
      rw [sdiff_self]
      exact ⟨fun i => (notMem_empty _ i.property).elim,fun i => (notMem_empty _ i.property).elim,
        fun {i _} _ => (notMem_empty _ i.property).elim⟩
    push Not at hsmall
    obtain ⟨x,hx,p,hp',ht⟩ := hsmall
    have sub : P.erase p ⊆ P := erase_subset ..
    obtain ⟨C,hc,E,he,hn,hs,hr⟩ := ih (B.erase x) (erase_ssubset hx)
      ((erase_subset ..).trans hb) (fun y hy => hm y (mem_of_mem_erase hy))
      (P := P.erase p) (fun _ ha _ hb' => hd (sub ha) (sub hb')) (fun q hq => hp q (sub hq))
    refine ⟨C,hc.trans (erase_subset ..),E,he.trans sub,?_,hs,?_⟩
    · rw [card_erase_of_mem hx,card_erase_of_mem hp'] at hn
      have := card_pos.mpr (show B.Nonempty from ⟨x,hx⟩)
      omega
    intro D
    have hdis : Disjoint p (((P.erase p) \ E).biUnion id) :=
      (disjoint_biUnion_right _ _ _).mpr fun q hq =>
        hd hp' (sub (mem_sdiff.mp hq).1) (Ne.symm (mem_erase.mp (mem_sdiff.mp hq).1).1)
    have h₁ := direct D (hb hx) h (hp p hp').1 (hp p hp').2 (hm x hx) ht
    refine fitsMono (combine h₁ (hr D) (liftDis D.dis hdis)) ?_ (union_subset ?_ ?_)
    · intro y hy
      simp only [mem_union,mem_singleton,mem_sdiff,mem_erase] at *
      tauto
    · have hpe : p ∈ P \ E := mem_sdiff.mpr ⟨hp',fun h' => (mem_erase.mp (he h')).1 rfl⟩
      exact biUnion_subset_biUnion_of_subset_left _ (subset_biUnion_of_mem id hpe)
    exact biUnion_subset_biUnion_of_subset_left _
      (biUnion_subset_biUnion_of_subset_left id (sdiff_subset_sdiff sub Subset.rfl))


section ResolveIncidence

private def bag (i : Index B P) : Finset V :=
  Sum.elim (fun x : B => {x.val}) (fun p : P => p.val) i

private lemma model (D : Layout G U O) (h : Disjoint U O) (hb : B ⊆ U)
    (hm : ∀ x ∈ B, m x ⊆ openNbr G x)
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hp : ∀ p ∈ P, p ⊆ O ∧ (induceFinset G p).Connected) :
    ∃ M : IncidenceModel (incidence B P m) G,
      (∀ x : B, M.primary (.inl x) = true ∧ M.vertex (.inl x) = x.val) ∧
      (∀ i, M.block i ⊆ (bag i).biUnion D.g) ∧
      (Pairwise fun i j : Index B P => Disjoint (bag i) (bag j)) := by
  have hd' : Pairwise fun i j : Index B P => Disjoint (bag i) (bag j) := by
    rintro (x|p) (y|q) hn
    · simp [bag,show x.val ≠ y.val from fun e => hn (congrArg Sum.inl (Subtype.ext e))]
    · exact disjoint_singleton_left.mpr fun h' =>
        Finset.disjoint_left.mp h (hb x.property) ((hp _ q.property).1 h')
    · exact disjoint_singleton_right.mpr fun h' =>
        Finset.disjoint_left.mp h (hb y.property) ((hp _ p.property).1 h')
    exact hd p.property q.property (fun e => hn (congrArg Sum.inr (Subtype.ext e)))
  have sub (i : Index B P) : bag i ⊆ U ∪ O := by
    cases i with
    | inl x => exact singleton_subset_iff.mpr (mem_union_left _ (hb x.property))
    | inr p => exact (hp _ p.property).1.trans subset_union_right
  have edge (x : B) (p : P) (ha : (m x ∩ p.val).Nonempty) :
      ∃ y ∈ p.val, G.Adj x.val y := by
    obtain ⟨y,hy⟩ := ha
    exact ⟨y,(mem_inter.mp hy).2,(mem_filter.mp (hm _ x.property (mem_inter.mp hy).1)).2⟩
  let bags : BagModel (incidence B P m) G := {
    bag := bag
    disj := fun _ _ h' => hd' h'
    conn := by
      rintro (x|p)
      · rw [connected_iff]
        refine ⟨?_,⟨⟨x.val,mem_singleton_self _⟩⟩⟩
        intro a b
        have eq : a = b := Subtype.ext ((mem_singleton.mp a.property).trans (mem_singleton.mp b.property).symm)
        rw [eq]
      exact (hp _ p.property).2
    edge := by
      rintro (x|p) (y|q) ha
      · exact False.elim ha
      · exact ⟨x.val,mem_singleton_self _,edge x q ha⟩
      · obtain ⟨z,hz,had⟩ := edge y p ha
        exact ⟨z,hz,y.val,mem_singleton_self _,had.symm⟩
      exact False.elim ha }
  let M : IncidenceModel (incidence B P m) G := {
    bags := bags
    primary := Sum.isLeft
    opposite := by rintro (_|_) (_|_) h' <;> first | exact False.elim h' | simp
    vertex := Sum.elim Subtype.val (fun p => ((hp _ p.property).2.nonempty.some).val)
    single := by rintro (x|p) h' <;> first | rfl | contradiction
    pieces := O
    inside := by
      rintro (x|p) h'
      · contradiction
      exact (hp _ p.property).1
    outside := by
      rintro (x|p) h'
      · exact Finset.disjoint_left.mp h (hb x.property)
      contradiction
    switches := D.old
    free := by
      refine Disjoint.mono_left (biUnion_subset.mpr fun i _ => sub i)
        (disjoint_union_left.mpr ⟨D.away,?_⟩)
      exact (disjoint_biUnion_right _ _ _).mpr fun x _ => (D.old.away x x.property).symm }
  refine ⟨M,fun _ => ⟨rfl,rfl⟩,?_,hd'⟩
  intro i x hx
  rcases mem_union.mp hx with h' | h'
  · exact mem_biUnion.mpr ⟨x,h',D.self x (sub i h')⟩
  obtain ⟨y,hy,hs⟩ := mem_biUnion.mp h'
  exact mem_biUnion.mpr ⟨y,(mem_filter.mp hy).2,D.sub y y.property hs⟩

private def Packed (Valid : V → Finset V → Prop) (R S X : Finset V) :=
  ExistsDisjointRealizations (fun i A => A ⊆ S ∧ Valid i A) (X ∩ R) (univ \ X)

private lemma resolveInc (D : Layout G U O) (h : Disjoint U O) (hb : B ⊆ U)
    (hm : ∀ x ∈ B, m x ⊆ openNbr G x)
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hp : ∀ p ∈ P, p ⊆ O ∧ (induceFinset G p).Connected)
    (Z : Finset (Index B P))
    (hk : Packed (Universal (incidence B P m) G) (select B P B \ Z) (univ \ Z) (select B P X)) :
    Fits G (X ∩ (B \ lefts Z)) (((B \ lefts Z) \ X ∪ P.biUnion id).biUnion D.g) := by
  obtain ⟨M,hM,hblock,hdis⟩ := model D h hb hm hd hp
  obtain ⟨F,hF,hS,hD⟩ := hk
  let R := X ∩ (B \ lefts Z)
  let L := select B P X ∩ (select B P B \ Z)
  let a := fun x : R => (⟨x.val,(mem_sdiff.mp (mem_inter.mp x.property).2).1⟩ : B)
  have ha (x : R) : Sum.inl (a x) ∈ L := by
    obtain ⟨hx,hy⟩ := mem_inter.mp x.property
    have hz : Sum.inl (a x) ∉ Z := fun e => (mem_sdiff.mp hy).2 ((inL Z _).mpr e)
    exact mem_inter.mpr ⟨by simp [select,a,hx],mem_sdiff.mpr ⟨by simp [select],hz⟩⟩
  let l := fun x : R => (⟨_,ha x⟩ : L)
  have ex (x : R) : ∃ sw : Switch G x.val,
      sw.support ⊆ ((F (l x)).biUnion bag).biUnion D.g := by
    have hh := (hF (l x)).2 M (hM (a x)).1
    change ∃ sw : Switch G (M.vertex (.inl (a x))), sw.support ⊆ _ at hh
    rw [(hM (a x)).2] at hh
    obtain ⟨sw,hs⟩ := hh
    refine ⟨sw,hs.trans (biUnion_subset.mpr fun i hi => (hblock i).trans ?_)⟩
    exact biUnion_subset_biUnion_of_subset_left _ (subset_biUnion_of_mem bag hi)
  choose sw hs using ex
  refine ⟨sw,fun x => (hs x).trans (biUnion_subset_biUnion_of_subset_left _ ?_),?_⟩
  · apply biUnion_subset.mpr
    rintro (y|p) hy
    · have hz := (mem_sdiff.mp ((hF (l x)).1 hy)).2
      have hx := (mem_sdiff.mp (hS (l x) hy)).2
      exact singleton_subset_iff.mpr (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨y.property,fun e => hz ((inL Z y).mp e)⟩,fun e => hx (by simp [select,e])⟩))
    exact (show p.val ⊆ P.biUnion id from subset_biUnion_of_mem id p.property).trans subset_union_right
  intro i j hij
  have ne : l i ≠ l j := by
    intro e
    have he : Sum.inl (a i) = (Sum.inl (a j) : Index B P) := congrArg Subtype.val e
    exact hij (Subtype.ext (congrArg (fun x : B => x.val) (Sum.inl.inj he)))
  exact (liftDis D.dis (liftDis hdis (hD ne))).mono (hs i) (hs j)

end ResolveIncidence


omit [Fintype V] in
private lemma losses {E L : Finset (Finset V)} {Y : Finset V}
    (hsub : Y ⊆ B) (he : E ⊆ P)
    (hc : ∀ y, load m B y ≤ Kparam n)
    (hs : ∀ x ∈ B, (m x).card = fresh_h n) (ha : ∀ x ∈ B, m x ⊆ A)
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hp : P.biUnion id = A \ U)
    (hlight : ∀ p ∈ P, (∑ y ∈ p, load m B y) ≤ 2049 * fresh_k0 n)
    (hedge : (∑ x ∈ Y, ∑ p ∈ E \ L, (m x ∩ p).card) ≤ Kparam n * (Y.card + E.card)) :
    fresh_h n * Y.card ≤ Kparam n * (U ∩ A).card +
      2049 * fresh_k0 n * (P \ (E \ L)).card + Kparam n * (Y.card + E.card) := by
  let f := load m Y
  have hle (y) : f y ≤ load m B y := card_le_card (filter_subset_filter _ hsub)
  have ht : ∑ y ∈ A, f y = fresh_h n * Y.card := by
    rw [loadSum]
    have eq (x) (hx : x ∈ Y) : (m x ∩ A).card = fresh_h n := by
      rw [inter_eq_left.mpr (ha _ (hsub hx)),hs _ (hsub hx)]
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,mul_comm]
  have h₀ : ∑ y ∈ U ∩ A, f y ≤ Kparam n * (U ∩ A).card := by
    simpa [mul_comm] using sum_le_sum (s := U ∩ A) (fun y _ => (hle y).trans (hc y))
  have h₁ : (∑ p ∈ P \ (E \ L), ∑ y ∈ p, f y) ≤ 2049 * fresh_k0 n * (P \ (E \ L)).card := by
    rw [mul_comm _ (P \ _).card,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun p h => (sum_le_sum fun y _ => hle y).trans (hlight p (mem_sdiff.mp h).1)
  have h₂ : (∑ p ∈ E \ L, ∑ y ∈ p, f y) ≤ Kparam n * (Y.card + E.card) := by
    simp only [f,loadSum]
    rw [sum_comm]
    exact hedge
  rw [← ht,← sum_sdiff (s₁ := U ∩ A) inter_subset_right]
  have eq : A \ (U ∩ A) = A \ U := by ext; simp
  rw [eq,← hp,sum_biUnion hd,← sum_sdiff (f := fun p => ∑ y ∈ id p, f y)
    (show E \ L ⊆ P from sdiff_subset.trans he)]
  change (∑ p ∈ P \ (E \ L), ∑ y ∈ p, f y) + (∑ p ∈ E \ L, ∑ y ∈ p, f y) + _ ≤ _
  omega

omit [Fintype V] [DecidableEq V] in
private lemma halve {b z d y r s e p : ℕ}
    (hb : b ≤ U.card) (hz : z ≤ U.card) (hd : d ≤ b + s) (he : e ≤ p)
    (hr : 16 * r ≤ U.card) (hs : 16 * s ≤ b)
    (hp : fresh_k0 n * p ≤ fresh_h n * b + fresh_k0 n * (1 + 2048 * z))
    (hy : fresh_h n * y ≤ Kparam n * z +
      2049 * fresh_k0 n * d + Kparam n * (y + e)) :
    2 * (r + s + y) ≤ U.card := by
  have hk : 0 < Kparam n := by unfold Kparam gParam Dparam Aparam Lparam; positivity
  have h₁ : Kparam n * (2^18 * p) ≤
      Kparam n * (2^40 * b + 2^18 * (1 + 2048 * z)) := by
    unfold fresh_k0 fresh_h at hp
    convert hp using 1 <;> ring
  have h₂ : Kparam n * (2^40 * y) ≤ Kparam n * (z + 2049 * 2^18 * d + (y+e)) := by
    unfold fresh_k0 fresh_h at hy
    convert hy using 1 <;> ring
  have := Nat.le_of_mul_le_mul_left h₁ hk
  have := Nat.le_of_mul_le_mul_left h₂ hk
  omega

private lemma indexSize (hv : Fintype.card V ≤ n) (hb : B ⊆ U)
    (h : Disjoint U O) (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hp : ∀ p ∈ P, p ⊆ O ∧ (induceFinset G p).Connected) :
    Fintype.card (Index B P) ≤ n := by
  have he : P.biUnion id ⊆ O := biUnion_subset.mpr fun _ h => (hp _ h).1
  have hc : P.card ≤ (P.biUnion id).card := by
    rw [card_biUnion hd,card_eq_sum_ones P]
    apply sum_le_sum
    intro p h'
    obtain ⟨x,hx⟩ := (hp _ h').2.nonempty.some
    exact card_pos.mpr ⟨x,hx⟩
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  exact (Nat.add_le_add (card_le_card hb) (hc.trans (card_le_card he))).trans
    ((card_union_of_disjoint h).symm.le.trans ((card_le_univ _).trans hv))

variable {Ω : Type*} [Fintype Ω]

private lemma selectTail (B : Finset V) (P : Finset (Finset V)) (μ : FinDist Ω)
    (X : Ω → Finset V) (ht : PackingTail n μ X) :
    PackingTail n μ (fun w => select B P (X w)) := by
  intro y hy t h
  let f := fun x : V => if hx : x ∈ B then y (.inl ⟨x,hx⟩) else 0
  have hf (x) : 0 ≤ f x ∧ f x ≤ 1 := by unfold f; split; exact hy _; simp
  have he (S : Finset V) : ∑ i ∈ select B P S, y i = ∑ x ∈ S, f x := by
    have eq : select B P S = (univ.filter fun x : B => x.val ∈ S).image Sum.inl := by
      ext i; cases i <;> simp [select]
    rw [eq,sum_image Sum.inl_injective.injOn]
    have eq' : ∑ x ∈ S, f x = ∑ x ∈ S ∩ B, f x := by
      exact (sum_subset inter_subset_left (by
        intro x hx h'
        exact dif_neg (fun h => h' (mem_inter.mpr ⟨hx,h⟩)))).symm
    rw [eq']
    exact sum_bij (fun i _ => i.val) (fun i hi => mem_inter.mpr ⟨(mem_filter.mp hi).2,i.property⟩)
      (fun _ _ _ _ => Subtype.ext)
      (fun b hb => ⟨⟨b,(mem_inter.mp hb).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hb).1⟩,rfl⟩)
      (fun i _ => by simp [f,i.property])
  simp_rw [he]
  refine (ht f hf t h).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (by unfold rhoParam; positivity))) (by positivity))
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hy i).1)


private def Promised (G : SimpleGraph V) (U O R X : Finset V) :=
  ∀ D : Layout G U O, Fits G (X ∩ R) (((R \ X) ∪ O).biUnion D.g)

private lemma resolveLocal (D : Layout G U O) (hr : B ⊆ U)
    (hk : Packed (LocalRealization G) B B X) :
    Fits G (X ∩ B) ((B \ X).biUnion D.g) := by
  obtain ⟨F,hF,hS,hd⟩ := hk
  choose sw hs using fun i => (hF i).2
  refine ⟨sw,?_,fun {i j} h => (hd h).mono (hs i) (hs j)⟩
  intro i x hx
  have h := hs i hx
  have h' := (hF i).1 h
  exact mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨h',(mem_sdiff.mp (hS i h)).2⟩,
    D.self _ (mem_union_left _ (hr h'))⟩

omit [Fintype V] in
private lemma resolveGroups {R C E : Finset V} {P' : Finset (Finset V)}
    (h : Disjoint U O) (hr : R ⊆ U) (hc : C ⊆ U) (he : E ⊆ C) (hd : Disjoint R C)
    (hP : (↑P : Set (Finset V)).PairwiseDisjoint id) (hO : P.biUnion id ⊆ O)
    (hP' : P' ⊆ P) {L : Finset V} (hl : L ⊆ E)
    (h₁ : ∀ D : Layout G U O, Fits G (X ∩ R) ((R \ X).biUnion D.g))
    (h₂ : ∀ D : Layout G U O, Fits G (C \ E) (((P \ P').biUnion id).biUnion D.g))
    (h₃ : ∀ D : Layout G U O,
      Fits G (X ∩ L) (((L \ X) ∪ P'.biUnion id).biUnion D.g)) :
    Promised G U O (R ∪ (C \ E) ∪ L) X := by
  intro D
  have hsub := (biUnion_subset_biUnion_of_subset_left id hP').trans hO
  have hsub' := (biUnion_subset_biUnion_of_subset_left id (show P \ P' ⊆ P from sdiff_subset)).trans hO
  have hdis : Disjoint ((P \ P').biUnion id) (P'.biUnion id) := by
    refine (disjoint_biUnion_left _ _ _).mpr fun p hp => (disjoint_biUnion_right _ _ _).mpr
      fun q hq => hP (mem_sdiff.mp hp).1 (hP' hq) ?_
    rintro rfl
    exact (mem_sdiff.mp hp).2 hq
  have hL : L \ X ⊆ C := sdiff_subset.trans (hl.trans he)
  have h₂₃ := combine (h₂ D) (h₃ D) (liftDis D.dis (disjoint_union_right.mpr
    ⟨h.symm.mono hsub' (hL.trans hc),hdis⟩))
  rw [← union_biUnion] at h₂₃
  have h₁₂₃ := combine (h₁ D) h₂₃ (liftDis D.dis (disjoint_union_right.mpr
    ⟨h.mono (sdiff_subset.trans hr) hsub',disjoint_union_right.mpr
      ⟨hd.mono sdiff_subset hL,h.mono (sdiff_subset.trans hr) hsub⟩⟩))
  rw [← union_biUnion] at h₁₂₃
  refine fitsMono h₁₂₃ ?_ (biUnion_subset_biUnion_of_subset_left _ ?_)
  · intro x hx
    simp only [mem_inter,mem_union,mem_sdiff] at hx ⊢
    tauto
  intro x hx
  have h' := @hsub x
  have h'' := @hsub' x
  simp only [mem_union,mem_sdiff] at hx ⊢
  tauto

omit [Fintype V] in
private lemma groupSize {R C E Z : Finset V} {P' : Finset (Finset V)} {Y Z' : Finset (Index E P')}
    (hR : R ⊆ U) (hC : C ⊆ R) (hE : E ⊆ C)
    (hz : 16 * Z.card ≤ R.card) (hz' : 16 * Z'.card ≤ E.card)
    (h₁ : P.card ≤ P'.card + C.card) (h₂ : P' ⊆ P)
    (hp : fresh_k0 n * P.card ≤ fresh_h n * C.card + fresh_k0 n * (1 + 2048 * (U ∩ A).card))
    (hy : fresh_h n * (lefts Y).card ≤ Kparam n * (U ∩ A).card +
      2049 * fresh_k0 n * (P \ (P' \ rights Z')).card +
      Kparam n * ((lefts Y).card + P'.card)) :
    2 * (R \ (R \ (Z ∪ C) ∪ (C \ E) ∪ (E \ lefts (Z' ∪ Y)))).card ≤ U.card := by
  have he : lefts (Z' ∪ Y) = lefts Z' ∪ lefts Y := by
    ext x
    simp [lefts]
    grind
  rw [he]
  have sub : R \ (R \ (Z ∪ C) ∪ (C \ E) ∪ (E \ (lefts Z' ∪ lefts Y))) ⊆
      Z ∪ lefts Z' ∪ lefts Y := by
    intro x hx
    simp only [mem_sdiff,mem_union] at hx ⊢
    tauto
  have h₃ := card_sdiff_add_card_eq_card (show P' \ rights Z' ⊆ P from sdiff_subset.trans h₂)
  have h₄ := card_sdiff_add_card_eq_card (show rights Z' ⊆ P' from filter_subset ..)
  have h₅ := counts Z'
  have hc := card_le_card hE
  have hb := card_le_card hC
  have ha := card_le_card hR
  have h₆ := halve (U := U) (r := Z.card) (s := Z'.card) (by omega : C.card ≤ U.card)
    (card_le_card (inter_subset_left (s₁ := U) (s₂ := A))) (by omega :
      (P \ (P' \ rights Z')).card ≤ C.card + Z'.card)
    (card_le_card h₂) (by omega) (by omega) hp hy
  have h₇ := card_le_card sub
  have h₈ := card_union_le (Z ∪ lefts Z') (lefts Y)
  have h₉ := card_union_le Z (lefts Z')
  omega

private def errorRate (n : ℕ) := 8 * (n : ℝ) * exp (-100 * Lparam n)

/- Both groups need their actual resource sets for the disjointness proof.
Apply the common packing theorem with the stronger realization predicates. -/
private lemma stage (hn : 3 ≤ n) (hv : Fintype.card V ≤ n) (U : Finset V)
    (ht : PhysicalTree2048 G A)
    (ha : ∀ I, IsIndepSet G I → 2 * fresh_h n * I.card ≤ (Gamma G I ∩ A).card)
    (μ : FinDist Ω) (X : Ω → Finset V) (hx : PackingTail n μ X) :
    ∃ R ⊆ U \ A, 2 * ((U \ A) \ R).card ≤ U.card ∧
      μ.prob (fun w => ¬ Promised G U (A \ U) R (X w)) ≤ errorRate n := by
  let O := A \ U
  let R := U \ A
  have hd : Disjoint U O := Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  obtain ⟨Z,C,hc,hz,hsp,M,hl⟩ := localGroup hn hv G R
  obtain ⟨m,hm,hcnt,hsub⟩ := marks ha hsp
  obtain ⟨P,hP,hO,hp,hsize⟩ := pieces ht U m hm hcnt
  have hcu : C ⊆ U := hc.trans sdiff_subset
  have had (x) (h : x ∈ C) := (hsub x h).trans inter_subset_right
  have hpiece (p) (h : p ∈ P) : p ⊆ O ∧ (induceFinset G p).Connected :=
    ⟨(show p ⊆ P.biUnion id from subset_biUnion_of_mem id h).trans hO.le,(hp p h).1⟩
  obtain ⟨E,he,P',he',hcard,hs,hr⟩ := reserve hd hcu had hP hpiece
  have hd' : (↑P' : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb => hP (he' ha) (he' hb)
  have hpiece' (p) (h : p ∈ P') := hpiece p (he' h)
  have hn' := indexSize hv (he.trans hcu) hd hd' hpiece'
  obtain ⟨Z',Y,_,hz',hedge,N,hl'⟩ := incGroup hn hn' G m hs
  let L := R \ (Z ∪ C)
  let H := E \ lefts (Z' ∪ Y)
  have hy : lefts Y ⊆ C := (filter_subset ..).trans he
  have hbound := losses hy he' hm hcnt (fun x hx' => (hsub x hx').trans inter_subset_left)
    hP hO (fun p h => (hp p h).2) hedge
  refine ⟨L ∪ (C \ E) ∪ H,union_subset (union_subset sdiff_subset (sdiff_subset.trans hc))
    (sdiff_subset.trans (he.trans hc)),groupSize sdiff_subset hc he hz hz' hcard he' hsize hbound,?_⟩
  have h₁ := lemma_3_5_packing hn hv M hl μ X hx
  have h₂ := lemma_3_5_packing hn hn' N hl' μ _ (selectTail E P' μ X hx)
  have herr : 4 * (n : ℝ) * exp (-100 * Lparam n) + 4 * n * exp (-100 * Lparam n) =
      errorRate n := by unfold errorRate; ring
  refine (μ.prob_mono ?_).trans (((μ.prob_union_le _ _).trans (add_le_add h₁ h₂)).trans_eq herr)
  intro w h
  by_contra! hh
  apply h
  refine resolveGroups hd (sdiff_subset.trans sdiff_subset) hcu he ?_ hP hO.le he' sdiff_subset
    (fun D => resolveLocal D (sdiff_subset.trans sdiff_subset) hh.1) hr
    (fun D => resolveInc D hd (he.trans hcu) (fun x hx' => had x (he hx')) hd' hpiece' _ hh.2)
  exact Finset.disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_union_right _ h₂)


private def Settled (G : SimpleGraph V) (U X : Finset V) :=
  Fits G (X \ U) (univ \ (X ∪ U))

omit [Fintype V] in
private lemma extendLayout (sw : ∀ i : ↥(O ∪ X), Switch G i.val)
    (hs : ∀ i, Disjoint (sw i).support (U ∪ O ∪ X))
    (hd : Pairwise fun i j => Disjoint (sw i).support (sw j).support) :
    ∃ D : Layout G U O, (∀ x, ∀ t ∈ D.g x, (t = x ∧ x ∈ U ∪ O) ∨ t ∉ U ∪ O ∪ X) ∧
      Fits G X (X.biUnion D.g) := by
  let g := fun x => (if x ∈ U ∪ O then {x} else ∅) ∪
    (if hx : x ∈ O ∪ X then (sw ⟨x,hx⟩).support else ∅)
  have mem (x t) : t ∈ g x ↔ (t = x ∧ x ∈ U ∪ O) ∨
      ∃ hx : x ∈ O ∪ X, t ∈ (sw ⟨x,hx⟩).support := by
    unfold g
    split_ifs <;> simp_all only [mem_union,mem_singleton,notMem_empty,and_true,
      and_false,or_false,false_or] <;> grind
  have away (x t) (hx : x ∈ O ∪ X) (ht : t ∈ (sw ⟨x,hx⟩).support) :=
    Finset.disjoint_left.mp (hs _) ht
  have dis : Pairwise fun i j => Disjoint (g i) (g j) := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro t hi hj
    rcases (mem i t).mp hi with ⟨rfl,hi⟩ | ⟨hi,hti⟩
    · rcases (mem j t).mp hj with ⟨h,_⟩ | ⟨hj,htj⟩
      · exact hne h
      exact away _ _ hj htj (mem_union_left _ hi)
    rcases (mem j t).mp hj with ⟨rfl,hj⟩ | ⟨hj,htj⟩
    · exact away _ _ hi hti (mem_union_left _ hj)
    exact Finset.disjoint_left.mp (hd (show (⟨i,hi⟩ : ↥(O ∪ X)) ≠ ⟨j,hj⟩ from
      fun h => hne (congrArg (fun a : ↥(O ∪ X) => a.val) h))) hti htj
  let old : PrivatePieces G O := {
    sw := fun x hx => sw ⟨x,mem_union_left _ hx⟩
    away := fun _ _ => (hs _).mono_right (subset_union_right.trans subset_union_left)
    disj := fun x _ y _ h => hd (fun e => h (congrArg (fun a : ↥(O ∪ X) => a.val) e)) }
  have hu : Disjoint U old.supports :=
    (disjoint_biUnion_right _ _ _).mpr fun i _ =>
      (hs ⟨i,mem_union_left _ i.property⟩).symm.mono_left
        (subset_union_left.trans subset_union_left)
  refine ⟨⟨g,dis,fun x hx => (mem x x).mpr (.inl ⟨rfl,hx⟩),old,hu,
    fun x hx t ht => (mem x t).mpr (.inr ⟨mem_union_left _ hx,ht⟩)⟩,?_,?_⟩
  · intro x t ht
    exact ((mem x t).mp ht).imp_right (by rintro ⟨hx,h⟩; exact away _ _ hx h)
  refine ⟨fun i => sw ⟨i,mem_union_right _ i.property⟩,?_,fun {i j} h => hd
    (fun e => h (Subtype.ext (congrArg (fun a : ↥(O ∪ X) => a.val) e)))⟩
  intro i t ht
  exact mem_biUnion.mpr ⟨i,i.property,(mem i t).mpr (.inr ⟨mem_union_right _ i.property,ht⟩)⟩

private lemma advance {R : Finset V} (hr : R ⊆ U \ A) (ha : Disjoint A X)
    (prev : Settled G U (A ∪ X)) (hp : Promised G U (A \ U) R X) :
    Settled G ((U \ A) \ R) X := by
  have eq : (A ∪ X) \ U = (A \ U) ∪ (X \ U) := by ext; simp; tauto
  unfold Settled at prev
  rw [eq] at prev
  obtain ⟨sw,hs,hd⟩ := prev
  have hsub : U ∪ (A \ U) ∪ (X \ U) ⊆ A ∪ X ∪ U := by
    intro x hx
    simp only [mem_union,mem_sdiff] at hx ⊢
    tauto
  obtain ⟨D,hg,hX⟩ := extendLayout (U := U) (O := A \ U) (X := X \ U) sw
    (fun i => (subset_sdiff.mp (hs i)).2.mono_right hsub) hd
  have dis : Disjoint (X \ U) (R \ X ∪ (A \ U)) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    have := Finset.disjoint_right.mp ha (mem_sdiff.mp hx).1
    simp only [mem_union,mem_sdiff] at hx h
    tauto
  refine fitsMono (combine hX (hp D) (liftDis D.dis dis)) ?_ ?_
  · intro x hx
    have := Finset.disjoint_right.mp ha (mem_sdiff.mp hx).1
    simp only [mem_union,mem_sdiff,mem_inter] at hx ⊢
    tauto
  rw [← union_biUnion]
  intro x hx
  obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
  have hn := fun h : t ∈ A => Finset.disjoint_left.mp ha h
  have hh := @hr t
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rcases hg t x hx with ⟨rfl,h⟩ | h
  · simp only [mem_union,mem_sdiff] at ht hh h ⊢
    tauto
  simp only [mem_union,mem_sdiff] at h ⊢
  tauto


variable {W : Finset V} {μ : FinDist (Outcome n V)}

private lemma conditional (μ : FinDist (Outcome n V)) (k : ℕ)
    (E : Outcome n V → Prop) (b : ℝ)
    (h : ∀ z (hz : 0 < μ.prob (fun w => history k w = history k z)),
      (givenHistory μ k z hz).prob (fun w => history k w = history k z ∧ E w) ≤ b) :
    μ.prob E ≤ b := by
  have ha (z : Outcome n V) :
      μ.expect (fun w => Fresh.ind (history k w = history k z) * Fresh.ind (E w)) ≤
        b * μ.prob (fun w => history k w = history k z) := by
    by_cases hz : 0 < μ.prob (fun w => history k w = history k z)
    · have he := h z hz
      rw [← Fresh.indMean,Fresh.givenMean,div_le_iff₀ hz] at he
      refine le_trans (μ.expect_mono ?_) he
      intro w
      by_cases hw : history k w = history k z <;> simp [hw,Fresh.ind]
    have eq := le_antisymm (le_of_not_gt hz) (μ.prob_nonneg _)
    rw [eq,mul_zero]
    refine le_trans (μ.expect_mono ?_) ((Fresh.indMean μ
      (fun w => history k w = history k z)).trans eq).le
    intro w
    unfold Fresh.ind
    split_ifs <;> norm_num
  simpa only [mul_one,FinDist.expect_const,Fresh.indMean] using
    Fresh.weighted μ (history k) (fun w => Fresh.ind (E w)) (fun _ => 1) b ha
      (fun _ => zero_le_one) (fun _ _ _ => rfl)

private lemma treeKnown (i : Fin (fresh_R n)) (w z : Outcome n V)
    (h : history (i.val+1) w = history (i.val+1) z) :
    tree G U W w i = tree G U W z i := by
  have he (j : Fin (fresh_R n)) (hj : j ≤ i) : w.2 j = z.2 j := by
    have hh := congrFun (congrArg Prod.snd h) j
    simpa [history,hj] using hh
  have hl (v) : reveal (i.val+1) (w.1 v) = reveal (i.val+1) (z.1 v) :=
    congrFun (congrArg Prod.fst h) v
  have hp (j) (hj : j ≤ i) : Pass G U W w j ↔ Pass G U W z j := by
    unfold Pass
    rw [he j hj,Fresh.samePool _ _ _ hl j (by omega) true,Fresh.samePool _ _ _ hl j (by omega) false]
  unfold tree
  simp only [he i le_rfl,show (∀ j ≤ i, Pass G U W w j) ↔ ∀ j ≤ i, Pass G U W z j from
    forall_congr' fun j => forall_congr' (hp j)]

private lemma splitTail (G : SimpleGraph V) (U W : Finset V)
    (i : Fin (fresh_R n)) (w : Outcome n V) :
    tail G U W i.val w = tree G U W w i ∪ tail G U W (i.val+1) w := by
  have eq : (univ.filter fun j : Fin (fresh_R n) => i.val ≤ j.val) =
      insert i (univ.filter fun j => i.val + 1 ≤ j.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  unfold tail
  rw [eq,biUnion_insert]

private def Fails (G : SimpleGraph V) (U W : Finset V) (k : ℕ) (A : Finset V) (w : Outcome n V) :=
  Successful G U W w ∧ ¬ Settled G A (tail G U W k w)

private lemma nextStep (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hb : Bounds n G U W μ) (i : Fin (fresh_R n)) (A : Finset V) (z : Outcome n V) :
    ∃ B : Finset V, 2 * B.card ≤ A.card ∧
      ∀ hz : 0 < μ.prob (fun w => history (i.val+1) w = history (i.val+1) z),
      (givenHistory μ (i.val+1) z hz).prob (fun w =>
        history (i.val+1) w = history (i.val+1) z ∧
        ¬ Fails G U W i.val A w ∧ Fails G U W (i.val+1) B w) ≤ errorRate n := by
  let k := i.val + 1
  let T := tree G U W z i
  by_cases hz : 0 < μ.prob (fun w => history k w = history k z)
  case neg => exact ⟨∅,by simp,fun h => (hz h).elim⟩
  let ν := givenHistory μ k z hz
  by_cases he : ∃ w, history k w = history k z ∧ Successful G U W w
  case neg =>
    refine ⟨∅,by simp,fun h => ?_⟩
    have eq : ∀ w, ¬ (history k w = history k z ∧ ¬ Fails G U W i.val A w ∧
        Fails G U W k ∅ w) := fun w h => he ⟨w,h.1,h.2.2.1⟩
    change ν.prob (fun w => history k w = history k z ∧ ¬ Fails G U W i.val A w ∧
      Fails G U W k ∅ w) ≤ _
    simp [FinDist.prob,eq]
    unfold errorRate
    positivity
  obtain ⟨v,he,hv'⟩ := he
  have ht : PhysicalTree2048 G T ∧
      ∀ I, IsIndepSet G I → 2 * fresh_h n * I.card ≤ (Gamma G I ∩ T).card := by
    unfold T
    rw [← treeKnown i v z he]
    exact ⟨(hv'.2.2 i).1,fun I hi => ((hv'.2.2 i).2.2.1 I hi).2.2⟩
  obtain ⟨R,hr,hsize,hprob⟩ := stage hn hv A ht.1 ht.2 ν _ (hb.2.2 k i.isLt z hz)
  refine ⟨(A \ T) \ R,hsize,fun h => le_trans (ν.prob_mono ?_) hprob⟩
  rintro w ⟨hw,h₁,hs,h₂⟩ hP
  have prev : Settled G A (tail G U W i.val w) := by
    by_contra h'
    exact h₁ ⟨hs,h'⟩
  have eq : tree G U W w i = T := treeKnown i w z hw
  rw [splitTail,eq] at prev
  have dis : Disjoint T (tail G U W k w) := by
    rw [← eq]
    refine (disjoint_biUnion_right _ _ _).mpr fun j hj => hs.2.1 ?_
    have : i.val + 1 ≤ j.val := (mem_filter.mp hj).2
    omega
  exact h₂ (advance hr dis prev hP)

/- Choose the next unprocessed set once per history. Only the event of
successful packing uses the unseen rounds. -/
private lemma cascade (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hb : Bounds n G U W μ) (k : ℕ) (hk : k ≤ fresh_R n) :
    ∃ F : Outcome n V → Finset V,
      (∀ w z, history k w = history k z → F w = F z) ∧
      (∀ w, 2^k * (F w).card ≤ Fintype.card V) ∧
      μ.prob (fun w => Fails G U W k (F w) w) ≤ k * errorRate n := by
  induction k with
  | zero =>
    refine ⟨fun _ => univ,fun _ _ _ => rfl,by simp,?_⟩
    have ok (w : Outcome n V) : ¬ Fails G U W 0 univ w := by
      rintro ⟨_,hf⟩
      apply hf
      unfold Settled
      rw [show tail G U W 0 w \ univ = ∅ by simp]
      exact ⟨fun i => (notMem_empty _ i.property).elim,fun i => (notMem_empty _ i.property).elim,
        fun {i _} _ => (notMem_empty _ i.property).elim⟩
    simp [FinDist.prob,ok]
  | succ k ih =>
    obtain ⟨F,hF,hc,hp⟩ := ih (by omega)
    let i : Fin (fresh_R n) := ⟨k,hk⟩
    let d := fun w : Outcome n V => history (k+1) w
    let S := univ.image d
    have rep (y : S) : ∃ z, d z = y.val := by
      obtain ⟨z,_,h⟩ := mem_image.mp y.property
      exact ⟨z,h⟩
    choose r hr using rep
    let a := fun w => (⟨d w,mem_image_of_mem d (mem_univ w)⟩ : S)
    choose B hs he using fun y => nextStep hn hv hb i (F (r y)) (r y)
    let L := fun w => B (a w)
    have hL (w z) (h : d w = d z) : L w = L z := congrArg B (Subtype.ext h)
    have hz (w) : d w = d (r (a w)) := (hr (a w)).symm
    refine ⟨L,hL,?_,?_⟩
    · intro w
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (hs (a w))).trans (hc _)
    let E := fun w => Fails G U W k (F w) w
    let E' := fun w => Fails G U W (k+1) (L w) w
    have hnew : μ.prob (fun w => ¬ E w ∧ E' w) ≤ errorRate n := by
      apply conditional μ (k+1)
      intro z h
      have hz' : 0 < μ.prob (fun w => d w = d (r (a z))) := by
        change 0 < μ.prob (fun w => d w = d z) at h
        simpa only [← hz z] using h
      have hν : givenHistory μ (k+1) z h = givenHistory μ (k+1) (r (a z)) hz' := by
        unfold givenHistory
        simp only [show history (k+1) z = history (k+1) (r (a z)) from hz z]
      rw [hν]
      refine le_trans (FinDist.prob_mono _ ?_) (he (a z) hz')
      rintro w ⟨hw,h₁,h₂⟩
      have e := (show d w = d z from hw).trans (hz z)
      have h₃ := hF w (r (a z)) (Fresh.earlier (Nat.le_succ k) e)
      unfold E at h₁
      unfold E' at h₂
      rw [h₃] at h₁
      rw [hL w z hw] at h₂
      exact ⟨e,h₁,h₂⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (μ.prob_mono ?_).trans ((μ.prob_union_le E _).trans (add_le_add hp hnew))
    exact fun w h => or_iff_not_imp_left.mpr (fun hw => ⟨hw,h⟩)


private lemma hostSize (hb : Bounds n G U W μ) (k : ℕ) (hk : k ≤ fresh_R n) :
    μ.prob (fun w => 2 * (univ \ tail G U W k w).card < Fintype.card V) ≤
      exp ((rhoParam n - 1/8) * Fintype.card V) := by
  apply conditional μ k
  intro z hz
  let ν := givenHistory μ k z hz
  let q : ℝ := Fintype.card V
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have ht := hb.2.2 k hk z hz (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    (q/2) (by positivity)
  refine (ν.prob_mono ?_).trans (ht.trans ?_)
  · rintro w ⟨_,hw⟩
    have he := card_sdiff_add_card_eq_card (subset_univ (tail G U W k w))
    rw [card_univ] at he
    rw [sum_const, nsmul_eq_mul,mul_one,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    unfold q
    exact_mod_cast (show Fintype.card V ≤ (tail G U W k w).card * 2 by omega)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← Real.exp_add,exp_le_exp]
  change rhoParam n * q + log 2 * (-(q/2)/2) ≤ (rhoParam n - 1/8) * q
  linarith [mul_le_mul_of_nonneg_right two_thirds_lt_log_two.le hq]

private lemma prepare (hn : 3 ≤ n) (hv : Fintype.card V ≤ n)
    (hq : 4 * fresh_t n ≤ Fintype.card V) (hb : Bounds n G U W μ) :
    ∃ w, 0 < μ.w w ∧ Successful G U W w ∧
      let A := tail G U W (Lparam n) w
      Fintype.card V ≤ 2 * (univ \ A).card ∧ PackedSwitches G A id A := by
  have hl : Lparam n ≤ fresh_R n := Nat.le_mul_of_pos_left _ (by decide : 0 < 2^14)
  obtain ⟨F,_,hc,hp⟩ := cascade hn hv hb _ hl
  let A := tail G U W (Lparam n) (n := n)
  let E := fun w : Outcome n V => ¬ Successful G U W w
  let D := fun w => Fails G U W (Lparam n) (F w) w
  let R := fun w => 2 * (univ \ A w).card < Fintype.card V
  have h : μ.prob (fun w => (E w ∨ D w) ∨ R w) < 1 := by
    refine lt_of_le_of_lt ((μ.prob_union_le _ _).trans
      (add_le_add ((μ.prob_union_le E D).trans (add_le_add hb.1 hp)) (hostSize hb _ hl))) ?_
    have ht := lemma_5_1_union_of_size hn (q := Fintype.card V) (by exact_mod_cast hq)
    unfold errorRate
    linarith
  obtain ⟨w,hw,h'⟩ := μ.exists_of_prob_lt_one h
  have hs : Successful G U W w := by by_contra he; exact h' (.inl (.inl he))
  have hf : F w = ∅ := by
    by_contra hne
    have h₁ := Nat.le_mul_of_pos_right (2^Lparam n) (card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
    exact (n_lt_two_pow_Lparam hn).not_ge (h₁.trans ((hc w).trans hv))
  have hh : Settled G (F w) (A w) := by by_contra he; exact h' (.inl (.inr ⟨hs,he⟩))
  unfold Settled at hh
  rw [hf,sdiff_empty,union_empty] at hh
  obtain ⟨sw,hsub,hd⟩ := hh
  exact ⟨w,hw,hs,le_of_not_gt (fun h => h' (.inr h)),sw,fun i => (subset_sdiff.mp (hsub i)).2,hd⟩

end Cascade

/-- The realized outcome has positive mass. Its joining trees are the rounds
with zero-based index at least L. The host is their complement in the deletion. -/
theorem lemma_5_1_prepare (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hnc : ¬ IsCompleteGraph G) (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40))
    (u v : V) (hne : u ≠ v) (hq : ¬ IsCompleteGraph (deleteVerts G {u,v})) :
    let n := Fintype.card V
    let Q := deleteVerts G {u,v}
    let U := ends G u v u
    let W := ends G u v v
    ∃ w : Outcome n (Rest u v), 0 < (freshPoolDist Q hn (restLe u v) U W).w w ∧
      Successful Q U W w ∧
      let A := tail Q U W (Lparam n) w
      Fintype.card (Rest u v) ≤ 2 * (univ \ A).card ∧ PackedSwitches Q A id A := by
  obtain ⟨_,_,_,hsize,hb⟩ := lemma_4_5_fresh_pools G hn hnc ht u v hne hq
  exact Cascade.prepare hn (restLe u v) hsize hb

/-- Theorem 1.1, Hamilton-connectedness at the reduced toughness threshold. -/
theorem theorem_1_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40)) :
    IsHamiltonConnected G := by
  apply hamiltonConnected_of_preparation G hn ht
  intro hnc u v hne hq
  obtain ⟨w,_,hw⟩ := lemma_5_1_prepare G hn hnc ht u v hne hq
  exact ⟨w,hw⟩

theorem theorem_1_1_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40)) :
    IsHamiltonianCycle G :=
  (theorem_1_1 G hn ht).toCycle

theorem theorem_1_1_at_T (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G (Tparam (Fintype.card V) : ℝ)) : IsHamiltonConnected G :=
  theorem_1_1 G hn (IsTough.mono (div_le_self (Nat.cast_nonneg _) (by norm_num)) ht)

theorem theorem_1_1_hamiltonian_at_T (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G (Tparam (Fintype.card V) : ℝ)) : IsHamiltonianCycle G :=
  (theorem_1_1_at_T G hn ht).toCycle

theorem theorem_1_1_at_one_add_T (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G (1 + (Tparam (Fintype.card V) : ℝ))) : IsHamiltonConnected G :=
  theorem_1_1_at_T G hn (IsTough.mono (le_add_of_nonneg_left zero_le_one) ht)

theorem theorem_1_1_hamiltonian_at_one_add_T (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G (1 + (Tparam (Fintype.card V) : ℝ))) : IsHamiltonianCycle G :=
  (theorem_1_1_at_one_add_T G hn ht).toCycle

end PolylogToughness
end

