module

public import PolylogToughness.Elementary
public import PolylogToughness.ParameterArith
public import PolylogToughness.Transversal
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Finite thinning, seed projection and disjoint trees

The proofs use finite products of Boolean coins. The sampling test for seed
projection is independent of the thinning argument. Both results are used
in the exclusive colouring at the end of the file.
-/

namespace PolylogToughness
open SimpleGraph Finset Real
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {n a : ℕ} {p t s : ℝ}

/-- Independent inclusion flags with common rate π. -/
def bernoulliSubsetDist (V : Type*) [Fintype V] [DecidableEq V]
    («π» : ℝ) (h0 : 0 ≤ «π») (h1 : «π» ≤ 1) : FinDist (V → Bool) :=
  FinDist.pi (fun _ : V => FinDist.bernoulli «π» h0 h1)

/-- Vertices whose inclusion flags are true. -/
def subsetOfBool (ω : V → Bool) : Finset V := univ.filter fun v => ω v = true

private theorem coinSum (A : Finset V) (ω : V → Bool) :
    (∑ v, if v ∈ A ∧ ω v = true then (1 : ℝ) else 0) =
      ((A ∩ subsetOfBool ω).card : ℝ) := by
  rw [sum_boole]
  congr 2
  ext
  simp [subsetOfBool]

private theorem coinMean (A : Finset V) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (∑ v, (FinDist.bernoulli p h0 h1).expect
      (fun b => if v ∈ A ∧ b = true then 1 else 0)) = p * A.card := by
  simp [FinDist.expect, FinDist.bernoulli, mul_comm]

private def SeedTest (G : SimpleGraph V) (p t : ℝ) (S : Finset V) : Prop :=
  ∀ J : Finset V, t * J.card ≤ (Gamma G J).card →
    p * (Gamma G J).card / 2 ≤ ((Gamma G J ∩ S).card : ℝ)

private theorem seedTestProbLarge (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (G : SimpleGraph V) (hp : 0 < p) (h1 : p ≤ 1) (hpt : 256 * (Lparam n : ℝ) ≤ p*t) :
    (bernoulliSubsetDist V p hp.le h1).prob
      (fun ω => ¬ SeedTest G p t (subsetOfBool ω)) ≤ (n : ℝ) ^ (-20 : ℤ) := by
  let μ := bernoulliSubsetDist V p hp.le h1
  let E := fun (J : Finset V) (ω : V → Bool) =>
    t * J.card ≤ (Gamma G J).card ∧
    ((Gamma G J ∩ subsetOfBool ω).card : ℝ) < p * (Gamma G J).card / 2
  have bound (J : Finset V) : μ.prob (E J) ≤ exp (J.card * (-(p*t)/8)) := by
    by_cases h : t * J.card ≤ (Gamma G J).card
    · let A := Gamma G J
      have H := exp_tail_indep_lower (fun _ : V => FinDist.bernoulli p hp.le h1)
        (fun v b => if v ∈ A ∧ b = true then 1 else 0)
        (by intros; split <;> simp) (coinMean A hp.le h1)
      refine le_trans (μ.prob_mono ?_) ((H.1.trans H.2).trans (exp_le_exp.mpr ?_))
      · intro ω hω
        rw [coinSum]
        exact hω.2.le
      · dsimp [A]
        linarith [mul_le_mul_of_nonneg_left h hp.le]
    · have he : E J = fun _ => False := by ext; simp [E, h]
      rw [he]
      simpa [FinDist.prob] using (exp_pos (J.card * (-(p*t)/8))).le
  let F := fun j ω => ∃ J ∈ powersetCard (j+1) (univ : Finset V), E J ω
  refine le_trans (μ.prob_mono (E₂ := fun ω => ∃ j ∈ range n, F j ω) ?_)
    ((μ.prob_biUnion_le _ F).trans ?_)
  · intro ω h
    unfold SeedTest at h
    push Not at h
    obtain ⟨J,hJ,hb⟩ := h
    have hne : 0 < J.card := by
      by_contra! he
      have := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
      subst J
      simp [Gamma] at hb
    exact ⟨J.card - 1, mem_range.mpr (by have := (card_le_univ J).trans hV; omega),
      J, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, hJ,hb⟩
  let q := (n : ℝ) * exp (-(p*t)/8)
  have hq : q < 1 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold q
    conv_lhs => lhs; rw [← exp_log hn']
    rw [← exp_add, exp_lt_one_iff]
    linarith [log_le_Lparam hn, show (4 : ℝ) ≤ Lparam n by exact_mod_cast Lparam_ge_four hn]
  have summ := (summable_geometric_of_lt_one (show 0 ≤ q by unfold q; positivity) hq)
  refine le_trans (b := ∑ j ∈ range n, q ^ (j+1)) (sum_le_sum ?_)
    (((summable_nat_add_iff 1).mpr summ).sum_le_tsum _ (by intros; unfold q; positivity)
      |>.trans (lemma_4_2_error_sum hn hpt).le)
  intro j _
  refine (μ.prob_biUnion_le _ E).trans ?_
  calc
    _ ≤ ∑ _J ∈ powersetCard (j+1) (univ : Finset V), exp (((j+1 : ℕ) : ℝ) * (-(p*t)/8)) := by
      exact sum_le_sum fun J hJ => (bound J).trans_eq (by rw [(mem_powersetCard.mp hJ).2])
    _ ≤ q ^ (j+1) := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, exp_nat_mul]
      unfold q
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Nat.choose_le_pow (Fintype.card V) (j+1)).trans (Nat.pow_le_pow_left hV _)) (by positivity)

private theorem seedTestProb (hV : Fintype.card V ≤ n)
    (G : SimpleGraph V) (hp : 0 < p) (h1 : p ≤ 1) (hpt : 256 * (Lparam n : ℝ) ≤ p*t) :
    (bernoulliSubsetDist V p hp.le h1).prob
      (fun ω => ¬ SeedTest G p t (subsetOfBool ω)) ≤ (n : ℝ) ^ (-20 : ℤ) := by
  by_cases hn : 3 ≤ n
  · exact seedTestProbLarge hn hV G hp h1 hpt
  have hl : (2 : ℝ) ≤ Lparam n := by
    exact_mod_cast (show 2 ≤ Lparam n by unfold Lparam; omega)
  have ht : 2 < t := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hp.le]
  have ok (ω : V → Bool) : SeedTest G p t (subsetOfBool ω) := by
    intro J hJ
    by_cases h : J = ∅
    · simp [h,Gamma]
    have hc : (1 : ℝ) ≤ J.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hg : ((Gamma G J).card : ℝ) ≤ 2 := by
      exact_mod_cast ((card_le_univ _).trans hV).trans (by omega : n ≤ 2)
    nlinarith
  simp only [FinDist.prob,ok,not_true,if_false,sum_const_zero]
  positivity

private theorem testDom {S : Finset V} (h : SeedTest G p t S) (hp : 0 < p)
    (hG : ∀ I, IsIndepSet G I → t * I.card ≤ (Gamma G I).card)
    (I : Finset V) (hi : IsIndepSet G I) :
    p*t/2 * I.card ≤ ((Gamma G I ∩ S).card : ℝ) := by
  linarith [h I (hG I hi), mul_le_mul_of_nonneg_left (hG I hi) hp.le]

/-- Lemma 4.2(1), domination for real expansion factors. -/
theorem lemma_4_2_seed_dom_real (hV : Fintype.card V ≤ n)
    (_ht : 0 < t) (hG : ∀ I, IsIndepSet G I → t * I.card ≤ (Gamma G I).card)
    (hp : 0 < p) (h1 : p ≤ 1) (hpt : 256 * (Lparam n : ℝ) ≤ p*t) :
    (bernoulliSubsetDist V p hp.le h1).prob (fun ω => ¬ ∀ I, IsIndepSet G I →
      p*t/2 * I.card ≤ ((Gamma G I ∩ subsetOfBool ω).card : ℝ)) ≤ (n : ℝ) ^ (-20 : ℤ) :=
  le_trans (FinDist.prob_mono _ fun _ hbad H => hbad (testDom H hp hG))
    (seedTestProb hV G hp h1 hpt)

/-- Members of B without a neighbour in A. -/
def undominated (G : SimpleGraph V) (B A : Finset V) : Finset V :=
  B.filter fun x => openNbr G x ∩ A = ∅

omit [DecidableEq V] in
private theorem gammaMem {J : Finset V} {v : V} :
    v ∈ Gamma G J ↔ ∃ x ∈ J, G.Adj x v := by simp [Gamma]

private theorem gammaSmall {S X U : Finset V} (hU : U ⊆ undominated G univ (S \ X)) :
    Gamma G U ∩ S ⊆ X := by
  intro v hv
  obtain ⟨hg,hs⟩ := mem_inter.mp hv
  obtain ⟨x,hx,ha⟩ := gammaMem.mp hg
  by_contra hn
  have hm := mem_inter.mpr ⟨show v ∈ openNbr G x by simp [openNbr,ha], mem_sdiff.mpr ⟨hs,hn⟩⟩
  rw [(mem_filter.mp (hU hx)).2] at hm
  exact notMem_empty _ hm

/-- Maximise the size of a set passing the expansion test. In the remainder
each closed neighbourhood has size at most k, so a maximal independent
set covers the remainder at a cost of at most k vertices per member. -/
private theorem greedyCover (G : SimpleGraph V) (U : Finset V) {k : ℕ} (hk : 0 < k) :
    ∃ J ⊆ U, k * J.card ≤ (Gamma G J).card ∧
      ∃ I ⊆ U, IsIndepSet G I ∧ U.card ≤ (Gamma G J).card + k * I.card := by
  let P := U.powerset.filter fun J => k * J.card ≤ (Gamma G J).card
  obtain ⟨J,hJ,hmax⟩ := exists_max_image P card ⟨∅,by simp [P]⟩
  obtain ⟨hj,hc⟩ := mem_filter.mp hJ
  have hju := mem_powerset.mp hj
  let R := U \ Gamma G J
  have small (x : V) (hx : x ∈ R) : (insert x (openNbr G x ∩ R)).card ≤ k := by
    have hsub : openNbr G x ∩ R ⊆ Gamma G (insert x J) \ Gamma G J := by
      intro y hy
      obtain ⟨hxy,hr⟩ := mem_inter.mp hy
      exact mem_sdiff.mpr ⟨gammaMem.mpr ⟨x,mem_insert_self ..,(mem_filter.mp hxy).2⟩,
        (mem_sdiff.mp hr).2⟩
    suffices (Gamma G (insert x J) \ Gamma G J).card < k by
      have := card_le_card hsub
      have := card_insert_le x (openNbr G x ∩ R)
      omega
    by_cases h : x ∈ J
    · simpa [insert_eq_of_mem h] using hk
    by_contra! hge
    have hsub' : Gamma G J ⊆ Gamma G (insert x J) := by
      intro y hy
      obtain ⟨z,hz,ha⟩ := gammaMem.mp hy
      exact gammaMem.mpr ⟨z,mem_insert_of_mem hz,ha⟩
    have H := hmax (insert x J) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mp hx).1 hju), by
        rw [card_insert_of_notMem h, mul_add, mul_one]
        have := card_sdiff_add_card_eq_card hsub'
        omega⟩)
    rw [card_insert_of_notMem h] at H
    omega
  obtain ⟨I,hI,hmi⟩ := exists_max_image (R.powerset.filter (IsIndepSet G)) card
    ⟨∅, by simp [IsIndepSet, SimpleGraph.IsIndepSet]⟩
  obtain ⟨hi,hind⟩ := mem_filter.mp hI
  have hir := mem_powerset.mp hi
  refine ⟨J,hju,hc,I,hir.trans sdiff_subset,hind,?_⟩
  have cover : R ⊆ I.biUnion fun x => insert x (openNbr G x ∩ R) := by
    intro y hy
    by_cases h : y ∈ I
    · exact mem_biUnion.mpr ⟨y,h,mem_insert_self ..⟩
    by_contra hno
    have hn (x) (hx : x ∈ I) : ¬ G.Adj x y := fun ha =>
      hno (mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem (mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hy⟩)⟩)
    have H := hmi (insert y I) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hir),by
      intro u hu v hv huv ha
      rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
      · exact huv rfl
      · exact hn _ hv' ha.symm
      · exact hn _ hu' ha
      · exact hind hu' hv' huv ha⟩)
    rw [card_insert_of_notMem h] at H
    omega
  have hr : R.card ≤ k * I.card := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    simpa [mul_comm] using sum_le_sum (s := I) (fun x hx => small x (hir hx))
  have := card_sdiff_add_card_inter U (Gamma G J)
  have := card_le_card (inter_subset_right (s₁ := U) (s₂ := Gamma G J))
  unfold R at hr
  omega

/-- Lemma 4.2(1), simultaneous domination and deletion bounds. -/
theorem lemma_4_2_seed_proj (hV : Fintype.card V ≤ n)
    {t_nat : ℕ} (ht : 0 < t_nat)
    (hG : ∀ I, IsIndepSet G I → (t_nat : ℝ) * I.card ≤ (Gamma G I).card)
    (hp : 0 < p) (h1 : p ≤ 1) (hpt : 256 * (Lparam n : ℝ) ≤ p*t_nat) :
    (bernoulliSubsetDist V p hp.le h1).prob (fun ω => ¬ (
      (∀ I, IsIndepSet G I → p*t_nat/2 * I.card ≤ ((Gamma G I ∩ subsetOfBool ω).card : ℝ)) ∧
      ∀ X ⊆ subsetOfBool ω, ((undominated G univ (subsetOfBool ω \ X)).card : ℝ) ≤
        4 * X.card / p)) ≤ (n : ℝ) ^ (-20 : ℤ) := by
  refine le_trans (FinDist.prob_mono _ ?_) (seedTestProb hV G hp h1 hpt)
  intro ω hbad H
  refine hbad ⟨testDom H hp hG, ?_⟩
  intro X _
  let U := undominated G univ (subsetOfBool ω \ X)
  obtain ⟨J,hJ,hc,I,hI,hi,hU⟩ := greedyCover G U ht
  have aux (D : Finset V) (hd : D ⊆ U) :
      ((Gamma G D ∩ subsetOfBool ω).card : ℝ) ≤ X.card := by
    exact_mod_cast card_le_card (gammaSmall hd)
  rw [le_div_iff₀ hp]
  have hu : (U.card : ℝ) ≤ (Gamma G J).card + (t_nat : ℝ) * I.card := by exact_mod_cast hU
  change (U.card : ℝ) * p ≤ _
  linarith [mul_le_mul_of_nonneg_left hu hp.le, aux J hJ, aux I hI,
    H J (by exact_mod_cast hc), testDom H hp hG I hi]

/- Reachability with a fixed set of allowed vertices. -/
private def JoinedIn {W : Type*} (H : SimpleGraph W) (A : Finset W) (x y : W) : Prop :=
  ∀ D : W → Prop, D x → (∀ u ∈ A, ∀ v ∈ A, H.Adj u v → D u → D v) → D y

section Reach
variable {W : Type*} {H : SimpleGraph W} {A A' : Finset W} {x y z : W}

private theorem JoinedIn.refl : JoinedIn H A x x := fun _ h _ => h

private theorem JoinedIn.symm (h : JoinedIn H A x y) : JoinedIn H A y x := by
  intro D hy hd
  by_contra hn
  exact h (fun i => ¬D i) hn (fun u hu v hv e hn' hv' => hn' (hd v hv u hu e.symm hv')) hy

private theorem JoinedIn.trans (h : JoinedIn H A x y) (h' : JoinedIn H A y z) :
    JoinedIn H A x z := fun D hx hd => h' D (h D hx hd) hd

private theorem JoinedIn.mono (h : JoinedIn H A x y) (hs : A ⊆ A') :
    JoinedIn H A' x y :=
  fun D hx hd => h D hx fun u hu v hv => hd u (hs hu) v (hs hv)

private theorem edgeJoin (hx : x ∈ A) (hy : y ∈ A) (e : H.Adj x y) :
    JoinedIn H A x y := fun _ hd he => he x hx y hy e hd

private theorem along {Y : Type*} {K : SimpleGraph Y} (f : Y → W)
    (hf : ∀ u v, K.Adj u v → JoinedIn H A (f u) (f v)) {u v : Y}
    (h : K.Reachable u v) : JoinedIn H A (f u) (f v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl
  | cons e _ ih => exact (hf _ _ e).trans ih

private theorem representatives (H : SimpleGraph W) [Finite W] :
    ∃ f : Fin (numComponents H) → W, Pairwise fun i j => ¬ H.Reachable (f i) (f j) := by
  let := Fintype.ofFinite H.ConnectedComponent
  have h (c : H.ConnectedComponent) : ∃ x, H.connectedComponentMk x = c :=
    ConnectedComponent.ind (fun x => ⟨x,rfl⟩) c
  choose g hg using h
  let e := (Fintype.equivFinOfCardEq (show Fintype.card H.ConnectedComponent =
    numComponents H by rw [numComponents,Nat.card_eq_fintype_card])).symm
  refine ⟨fun i => g (e i), fun i j hij h' => hij (e.injective ?_)⟩
  simpa only [hg] using ConnectedComponent.sound h'

end Reach

private def Apart {W ι : Type*} (H : SimpleGraph W) (A : Finset W) (f : ι → W) : Prop :=
  (∀ i, f i ∈ A) ∧ Pairwise fun i j => ¬ JoinedIn H A (f i) (f j)

private theorem cutReps (G : SimpleGraph V) (U : Finset V) (D : Finset ↥U) :
    ∃ X ⊆ U, X.card = D.card ∧
    ∃ f : Fin (numComponents (deleteVerts (induceFinset G U) D)) → V, Apart G (U \ X) f := by
  let H := deleteVerts (induceFinset G U) D
  let X := D.image Subtype.val
  obtain ⟨g,hg⟩ := representatives H
  have mem (x : {v : ↥U // v ∉ D}) : x.val.val ∈ U \ X := by
    simp [X,x.val.property,x.property]
  refine ⟨X, image_subset_iff.mpr (fun x _ => x.property),
    card_image_of_injective _ Subtype.val_injective, fun i => (g i).val.val,
    (fun i => mem (g i)), ?_⟩
  intro i j hij h
  apply hg hij
  have hh := h (fun y => ∃ w : {v : ↥U // v ∉ D}, w.val.val = y ∧ H.Reachable (g i) w)
    ⟨g i,rfl,.rfl⟩ (by
      rintro x _ y hy e ⟨w,rfl,hw⟩
      obtain ⟨hu,hx⟩ := mem_sdiff.mp hy
      let v : {v : ↥U // v ∉ D} := ⟨⟨y,hu⟩,fun h' => hx (mem_image.mpr ⟨_,h',rfl⟩)⟩
      exact ⟨v,rfl,hw.trans (Adj.reachable (G := H) (u := w) (v := v) e)⟩)
  obtain ⟨w,he,hw⟩ := hh
  rwa [show g j = w from Subtype.ext (Subtype.ext he.symm)]

private theorem toughApart {ι : Type*} [Fintype ι] {U X : Finset V}
    (h : IsTough (induceFinset G U) t) (ht : 0 ≤ t) (f : ι → V)
    (hf : Apart G (U \ X) f) (hi : 2 ≤ Fintype.card ι) :
    t * Fintype.card ι ≤ (X.card : ℝ) := by
  let D := U.attach.filter fun x => x.val ∈ X
  let H := deleteVerts (induceFinset G U) D
  let g : ι → {v : ↥U // v ∉ D} := fun i =>
    ⟨⟨f i,(mem_sdiff.mp (hf.1 i)).1⟩, fun he => (mem_sdiff.mp (hf.1 i)).2 (mem_filter.mp he).2⟩
  have mem (x : {v : ↥U // v ∉ D}) : x.val.val ∈ U \ X :=
    mem_sdiff.mpr ⟨x.val.property,fun he => x.property (mem_filter.mpr ⟨mem_attach _ _,he⟩)⟩
  have hc : Fintype.card ι ≤ numComponents H := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun i => H.connectedComponentMk (g i)) ?_
    intro i j he
    by_contra hn
    exact hf.2 hn (along (K := H) (fun x => x.val.val)
      (fun u v e => edgeJoin (mem u) (mem v) e) (ConnectedComponent.exact he))
  have hd : D.card ≤ X.card := card_le_card_of_injOn Subtype.val
    (fun _ hx => (mem_filter.mp hx).2) Subtype.val_injective.injOn
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) ht).trans
    ((h D (hi.trans hc)).trans (Nat.cast_le.mpr hd))


/-- Lemma 4.1(2), stability under adjoining vertices to a dominating core. -/
theorem lemma_4_1_stability {C₀ U : Finset V} (hs : 0 ≤ s)
    (hc : IsTough (induceFinset G C₀) (2*s))
    (hg : ∀ I, IsIndepSet G I → 2*s*I.card ≤ ((Gamma G I ∩ C₀).card : ℝ))
    (hu : C₀ ⊆ U) : IsTough (induceFinset G U) s := by
  intro D ha
  let m := numComponents (deleteVerts (induceFinset G U) D)
  obtain ⟨X,_,hx,f,hf⟩ := cutReps G U D
  let P := fun i => ∃ y ∈ C₀ \ X, JoinedIn G (U \ X) (f i) y
  let A := univ.filter P
  let B := univ.filter fun i => ¬ P i
  have hab : A.card + B.card = m := by
    unfold A B
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hb : 2*s*B.card ≤ (X.card : ℝ) := by
    have hfinj : Function.Injective f := by
      intro i j he
      by_contra hn
      exact hf.2 hn (he ▸ JoinedIn.refl)
    have hi : IsIndepSet G (B.image f) := by
      intro x hx' y hy hne he
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hf.2 (mt (congrArg f) hne) (edgeJoin (hf.1 i) (hf.1 j) he)
    have sub : Gamma G (B.image f) ∩ C₀ ⊆ X := by
      intro y hy
      obtain ⟨hy,hc'⟩ := mem_inter.mp hy
      obtain ⟨x,hx',he⟩ := gammaMem.mp hy
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx'
      by_contra hn
      exact (mem_filter.mp hi').2 ⟨y,mem_sdiff.mpr ⟨hc',hn⟩,
        edgeJoin (hf.1 i) (mem_sdiff.mpr ⟨hu hc',hn⟩) he⟩
    simpa only [card_image_of_injective _ hfinj] using
      (hg _ hi).trans (Nat.cast_le.mpr (card_le_card sub))
  rw [← hx]
  change s * (m : ℝ) ≤ _
  rw [← hab,Nat.cast_add]
  by_cases hA : 2 ≤ A.card
  · have hex (i : ↥A) : P i := (mem_filter.mp i.property).2
    unfold P at hex
    choose g hg' hj using hex
    have sub : C₀ \ X ⊆ U \ X := sdiff_subset_sdiff hu (Subset.refl _)
    have hgA : Apart G (C₀ \ X) g := by
      refine ⟨hg',fun i j hij h => hf.2 (mt Subtype.ext hij)
        ((hj i).trans ((h.mono sub).trans (hj j).symm))⟩
    have H := toughApart hc (by positivity) g hgA (by rw [Fintype.card_coe]; exact hA)
    rw [Fintype.card_coe] at H
    linarith
  · have hle : (A.card : ℝ) ≤ B.card := by
      change 2 ≤ m at ha
      exact_mod_cast (show A.card ≤ B.card by omega)
    linarith [mul_le_mul_of_nonneg_left hle hs]


/-- An oriented option with endpoints in S. Equal consecutive entries in
    x,l,r,y are contracted. The two middle entries can coincide at a helper. -/
structure OptionPath (G : SimpleGraph V) (S B : Finset V) where
  x : ↥S
  y : ↥S
  ne : x ≠ y
  l : V
  r : V
  left : l = x.val ∨ l ∈ B ∧ G.Adj x.val l
  right : r = y.val ∨ r ∈ B ∧ G.Adj y.val r
  middle : l = r ∨ G.Adj l r
  simple : (l ∈ B → l ∉ S) ∧ (r ∈ B → r ∉ S)

namespace OptionPath
variable {S B : Finset V}

instance : Fintype (OptionPath G S B) :=
  Fintype.ofInjective (fun e => (e.x,e.y,e.l,e.r)) (by
    rintro ⟨_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_⟩
    simp only [Prod.mk.injEq]
    rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl)

def ends (e : OptionPath G S B) := (e.x,e.y)

def inside (e : OptionPath G S B) : Finset V := {e.l,e.r} ∩ B

/-- Options avoiding deleted seeds X and helpers Z. The vertex type remains S. -/
def remaining (G : SimpleGraph V) (S B X Z : Finset V) : Finset (OptionPath G S B) :=
  univ.filter fun e => e.x.val ∉ X ∧ e.y.val ∉ X ∧ Disjoint e.inside Z

end OptionPath

omit [Fintype V] [DecidableEq V] in
private theorem liftLink {W : Type*} {K : SimpleGraph W} {A : Finset V}
    (R : V → W → Prop) (hex : ∀ x ∈ A, ∃ u, R x u)
    (hed : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∀ u v, R x u → R y v → K.Reachable u v)
    {x y : V} {u v : W} (h : JoinedIn G A x y)
    (hx : ∀ w, R x w → u = w) (hy : R y v) : K.Reachable u v := by
  apply h (fun z => ∀ w, R z w → K.Reachable u w) (fun w hw => (hx w hw) ▸ Reachable.rfl) _ v hy
  intro i hi j hj e hh w hw
  obtain ⟨b,hb⟩ := hex i hi
  exact (hh b hb).trans (hed i hi j hj e b w hb hw)

private theorem projectLink {S B X Z : Finset V} (hd : Disjoint B S) (_hz : Z ⊆ B)
    {u v : ↥S} (_hu : u.val ∉ X) (hv : v.val ∉ X)
    (h : JoinedIn G ((B ∪ S) \ (X ∪ Z ∪ undominated G B (S \ X))) u.val v.val) :
    (namedGraph OptionPath.ends (OptionPath.remaining G S B X Z)).Reachable u v := by
  let R := fun (x : V) (w : ↥S) => w.val ∉ X ∧
    (x = w.val ∨ x ∈ B ∧ G.Adj w.val x)
  refine liftLink R ?_ ?_ h ?_ ⟨hv,Or.inl rfl⟩
  · intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    rcases mem_union.mp hm with hb|hs
    · have ne : openNbr G x ∩ (S \ X) ≠ ∅ :=
        fun he => hn (mem_union_right _ (mem_filter.mpr ⟨hb,he⟩))
      obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr ne
      obtain ⟨hn',hw⟩ := mem_inter.mp hw
      obtain ⟨hs,hx'⟩ := mem_sdiff.mp hw
      exact ⟨⟨w,hs⟩,hx',Or.inr ⟨hb,(mem_filter.mp hn').2.symm⟩⟩
    · exact ⟨⟨x,hs⟩,fun he => hn (mem_union_left _ (mem_union_left _ he)),Or.inl rfl⟩
  · intro x hx y hy he w z hw hz'
    by_cases hne : w = z
    · subst z; exact .rfl
    let e : OptionPath G S B := ⟨w,z,hne,x,y,hw.2,hz'.2,Or.inr he,
      (fun h' => disjoint_left.mp hd h'),(fun h' => disjoint_left.mp hd h')⟩
    apply Adj.reachable
    refine ⟨hne,Or.inl ⟨e,mem_filter.mpr ⟨mem_univ _,hw.1,hz'.1,?_⟩,rfl⟩⟩
    apply Finset.disjoint_left.mpr
    intro b hb hZ
    have h' : b = x ∨ b = y := by simpa [OptionPath.inside,e] using (mem_inter.mp hb).1
    rcases h' with rfl|rfl
    · exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_union_right _ hZ))
    · exact (mem_sdiff.mp hy).2 (mem_union_left _ (mem_union_right _ hZ))
  · intro w hw
    exact Subtype.ext (hw.2.resolve_right fun h' => disjoint_left.mp hd h'.1 u.property)

/-- Lemma 4.2(2), component excess after resource deletions. -/
theorem lemma_4_2_comp_excess {S B : Finset V} {b₀ : ℝ}
    (hd : Disjoint B S) (hs : 0 < s) (hc : IsTough (induceFinset G (B ∪ S)) s)
    (hb : ∀ X ⊆ S, ((undominated G B (S \ X)).card : ℝ) ≤ b₀ * X.card)
    (hbs : 1 + b₀ ≤ 2*s) (X Z : Finset V) (hx : X ⊆ S) (hz : Z ⊆ B) :
    (c_M OptionPath.ends (OptionPath.remaining G S B X Z) : ℝ) - 1 ≤
      X.card + ((1+b₀)*X.card + Z.card)/s ∧
    (X.card : ℝ) + ((1+b₀)*X.card + Z.card)/s ≤ 3*X.card + Z.card/s := by
  constructor
  · let K := namedGraph OptionPath.ends (OptionPath.remaining G S B X Z)
    obtain ⟨f,hf⟩ := representatives K
    let A := univ.filter fun i => (f i).val ∈ X
    let C := univ.filter fun i => (f i).val ∉ X
    let D := X ∪ Z ∪ undominated G B (S \ X)
    have hAC : (A.card : ℝ) + C.card = numComponents K := by
      rw [← Nat.cast_add]
      unfold A C
      rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    have hA : (A.card : ℝ) ≤ X.card := by
      apply Nat.cast_le.mpr
      refine card_le_card_of_injOn (fun i => (f i).val) (fun i hi => (mem_filter.mp hi).2) ?_
      intro i _ j _ he
      by_contra hn
      exact hf hn (by rw [show f i = f j from Subtype.ext he])
    have hD : (D.card : ℝ) ≤ (1+b₀)*X.card + Z.card := by
      have hn : D.card ≤ X.card + Z.card + (undominated G B (S \ X)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      linarith [hb X hx, show (D.card : ℝ) ≤ X.card + (Z.card : ℝ) +
        (undominated G B (S \ X)).card by exact_mod_cast hn]
    change (numComponents K : ℝ) - 1 ≤ _
    rw [← sub_le_iff_le_add', le_div_iff₀ hs]
    refine le_trans ?_ hD
    by_cases hC : 2 ≤ C.card
    · have hmem (i : ↥C) : (f i).val ∉ X := (mem_filter.mp i.property).2
      have hsep : Apart G ((B ∪ S) \ D) (fun i : ↥C => (f i).val) := by
        constructor
        · intro i
          have hnb := disjoint_right.mp hd (f i).property
          refine mem_sdiff.mpr ⟨mem_union_right _ (f i).property,?_⟩
          intro hm
          rcases mem_union.mp hm with hm|hm
          · exact (mem_union.mp hm).elim (hmem i) (fun h' => hnb (hz h'))
          · exact hnb (mem_filter.mp hm).1
        · exact fun i j hij hj => hf (mt Subtype.ext hij)
            (projectLink hd hz (hmem i) (hmem j) hj)
      have H := toughApart hc hs.le _ hsep (by rw [Fintype.card_coe]; exact hC)
      rw [Fintype.card_coe] at H
      nlinarith
    · have : (C.card : ℝ) ≤ 1 := by exact_mod_cast (show C.card ≤ 1 by omega)
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le).trans (Nat.cast_nonneg _)
  · rw [add_div]
    have : (1+b₀)*X.card/s ≤ 2*X.card := (div_le_iff₀ hs).mpr (by nlinarith)
    linarith


section Blocks
variable {ι : Type*} [Fintype ι] {W E : ι → Type*}
  [∀ i, Fintype (W i)] [∀ i, Fintype (E i)]

private def sigmaEnds (d : ∀ i, E i → W i × W i) (e : Σ i, E i) :
    (Σ i, W i) × (Σ i, W i) := (⟨e.1,(d e.1 e.2).1⟩,⟨e.1,(d e.1 e.2).2⟩)

private def block (F : Finset (Σ i, E i)) (i : ι) :=
  univ.filter fun e : E i => Sigma.mk i e ∈ F

private theorem ccLift {Y Z : Type*} (H : SimpleGraph Y) (f : Y → Z)
    (he : ∀ u v, H.Adj u v → f u = f v) :
    ∃ g : H.ConnectedComponent → Z, ∀ u, g (H.connectedComponentMk u) = f u := by
  refine ⟨ConnectedComponent.lift f ?_,fun _ => rfl⟩
  intro u v p hp
  clear hp
  induction p with
  | nil => rfl
  | cons e _ ih => exact (he _ _ e).trans ih

private theorem blockCount (d : ∀ i, E i → W i × W i) (F : Finset (Σ i, E i)) :
    c_M (sigmaEnds d) F = ∑ i, c_M (d i) (block F i) := by
  let H := namedGraph (sigmaEnds d) F
  let K := fun i => namedGraph (d i) (block F i)
  let f : (Σ i, W i) → (Σ i, (K i).ConnectedComponent) :=
    fun x => ⟨x.1,(K x.1).connectedComponentMk x.2⟩
  have he (e : Σ i, E i) (h : e ∈ F) : f (sigmaEnds d e).1 = f (sigmaEnds d e).2 := by
    obtain ⟨i,a⟩ := e
    apply congrArg (Sigma.mk i)
    apply ConnectedComponent.sound
    change (K i).Reachable (d i a).1 (d i a).2
    by_cases hn : (d i a).1 = (d i a).2
    · rw [hn]
    exact Adj.reachable ⟨hn, Or.inl ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
  obtain ⟨g,hg⟩ := ccLift H f (by
    rintro u v ⟨_,⟨e,h,he'⟩|⟨e,h,he'⟩⟩
    · simpa only [he'] using he e h
    · simpa only [he'] using (he e h).symm)
  have back (i : ι) : ∃ b : (K i).ConnectedComponent → H.ConnectedComponent,
      ∀ x, b ((K i).connectedComponentMk x) = H.connectedComponentMk ⟨i,x⟩ := by
    apply ccLift
    have step (u v : W i) (hn : u ≠ v) (h : ∃ e ∈ block F i, d i e = (u,v)) :
        H.connectedComponentMk ⟨i,u⟩ = H.connectedComponentMk ⟨i,v⟩ := by
      obtain ⟨e,hm,he'⟩ := h
      exact ConnectedComponent.sound (Adj.reachable ⟨by simpa using hn,
        Or.inl ⟨⟨i,e⟩,(mem_filter.mp hm).2,by simp [sigmaEnds,he']⟩⟩)
    rintro u v ⟨hn,h|h⟩
    · exact step u v hn h
    · exact (step v u hn.symm h).symm
  choose b hb using back
  let eq : H.ConnectedComponent ≃ (Σ i, (K i).ConnectedComponent) :=
    ⟨g,fun y => b y.1 y.2, by
      intro c
      induction c using ConnectedComponent.ind with
      | _ u => rw [hg]; exact hb _ _
    ,by
      rintro ⟨i,c⟩
      induction c using ConnectedComponent.ind with
      | _ x => exact (congrArg g (hb i x)).trans (hg _)⟩
  exact (Nat.card_congr eq).trans Nat.card_sigma

private theorem namedConnected {Y A : Type*} [Fintype Y] (d : A → Y × Y)
    (F : Finset A) (hc : c_M d F = 1) :
    (namedGraph d F).Preconnected ∧ Fintype.card Y ≤ F.card + 1 := by
  have hpre : (namedGraph d F).Preconnected := by
    let := Fintype.ofFinite (namedGraph d F).ConnectedComponent
    unfold c_M numComponents at hc
    rw [Nat.card_eq_fintype_card] at hc
    let := Fintype.card_le_one_iff_subsingleton.mp hc.le
    exact fun _ _ => ConnectedComponent.exact (Subsingleton.elim _ _)
  have hr := incidence_rank d F
  have hl := (finrank_span_finset_le_card (R := ZMod 2) (F.image (incidenceCol d))).trans
    card_image_le
  rw [coe_image] at hl
  unfold Set.finrank at hl
  exact ⟨hpre,by omega⟩


/-- Apply the resource theorem on a disjoint union. The incidence rank bound
in each connected block forces equality in every block's edge count. -/
private theorem selectBlocks {R : Type*} (d : ∀ i, E i → W i × W i)
    (claim : ∀ i, E i → Finset R) (hne : ∀ i, Nonempty (W i))
    (size : ∀ i e, (claim i e).card ≤ 4)
    (hit : ∀ (F : ∀ i, Finset (E i)) (H : Finset R),
      (∀ i e, Disjoint (claim i e) H → e ∈ F i) →
      8 * ((∑ i, c_M (d i) (F i)) - Fintype.card ι) ≤ H.card) :
    ∃ F : ∀ i, Finset (E i),
      (∀ i, (namedGraph (d i) (F i)).Preconnected ∧ (F i).card + 1 = Fintype.card (W i)) ∧
      ∀ i e, e ∈ F i → ∀ j f, f ∈ F j → Sigma.mk i e ≠ Sigma.mk j f →
        Disjoint (claim i e) (claim j f) := by
  have pos (i) (A : Finset (E i)) : 1 ≤ c_M (d i) A := by
    obtain ⟨x⟩ := hne i
    let : Nonempty (namedGraph (d i) A).ConnectedComponent :=
      ⟨(namedGraph (d i) A).connectedComponentMk x⟩
    exact Nat.card_pos
  obtain ⟨T,ht,hc,hd⟩ := lemma_2_4_resources (sigmaEnds d)
    (fun e => claim e.1 e.2) 4 (Fintype.card ι) (by decide) (fun e => size _ _)
    (by rw [blockCount]; simpa using sum_le_sum (s := univ) (fun i _ => pos i (block univ i)))
    (by
      intro X H hh
      rw [blockCount]
      apply hit
      intro i e h
      exact mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨mem_univ _,fun he => hh ⟨i,e⟩ he h⟩⟩)
  rw [blockCount] at hc
  have ones (i) : c_M (d i) (block T i) = 1 :=
    ((sum_eq_sum_iff_of_le (s := univ) (fun j _ => pos j (block T j))).mp
      (by simpa using hc.symm) i (mem_univ _)).symm
  have hl (i) := namedConnected (d i) _ (ones i)
  refine ⟨block T,?_,fun i e he j f hf h => hd ⟨i,e⟩ (mem_filter.mp he).2 ⟨j,f⟩
    (mem_filter.mp hf).2 h⟩
  intro i
  refine ⟨(hl i).1, Eq.symm ((sum_eq_sum_iff_of_le (s := univ)
    (fun j _ => (hl j).2)).mp ?_ i (mem_univ _))⟩
  have count : (∑ j, (block T j).card) = T.card := by
    have he : T = univ.sigma (block T) := by
      ext ⟨j,e⟩
      simp [block]
    exact ((congrArg card he).trans (card_sigma _ _)).symm
  have lower : Fintype.card ι ≤ ∑ j, Fintype.card (W j) := by
    simpa using sum_le_sum (s := univ) (fun j _ =>
      show 1 ≤ Fintype.card (W j) from Fintype.card_pos_iff.mpr (hne j))
  rw [Fintype.card_sigma] at ht
  rw [sum_add_distrib,count,sum_const,card_univ,smul_eq_mul,mul_one]
  omega
end Blocks

private abbrev Slotted (G : SimpleGraph V) (S B : Finset V) :=
  OptionPath G S B × Fin 64 × Fin 64

private abbrev Resource (V : Type*) := (V × Fin 64) ⊕ V

section Slots
variable {S B : Finset V}

private def claims (e : Slotted G S B) : Finset (Resource V) :=
  insert (.inl (e.1.x.val,e.2.1)) (insert (.inl (e.1.y.val,e.2.2))
    (e.1.inside.image Sum.inr))

private def slotEnds (e : Slotted G S B) := e.1.ends

omit [Fintype V] in
private theorem insideSize (e : OptionPath G S B) : e.inside.card ≤ 2 :=
  (card_le_card inter_subset_left).trans (card_le_two)

omit [Fintype V] in
private theorem claimSize (e : Slotted G S B) : (claims e).card ≤ 4 := by
  unfold claims
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans (insideSize _)) _)) _)

private def spent (S : Finset V) (H : Finset (Resource V)) :=
  S.filter fun x => ∀ k, Sum.inl (x,k) ∈ H

private theorem slotBound {b : ℝ} (hd : Disjoint B S) (hs : 0 < s)
    (hc : IsTough (induceFinset G (B ∪ S)) s)
    (hb : ∀ X ⊆ S, ((undominated G B (S \ X)).card : ℝ) ≤ b * X.card)
    (hbs : 1+b ≤ 2*s) (F : Finset (Slotted G S B)) (H : Finset (Resource V))
    (hit : ∀ e, Disjoint (claims e) H → e ∈ F) :
    (c_M slotEnds F : ℝ) - 1 ≤ 3*(spent S H).card + (H.toRight.card : ℝ)/s := by
  let X := spent S H
  let Z := B ∩ H.toRight
  let A := OptionPath.remaining G S B X Z
  have incl : namedGraph OptionPath.ends A ≤ namedGraph slotEnds F := by
    have step (e : OptionPath G S B) (he : e ∈ A) : ∃ f ∈ F, slotEnds f = e.ends := by
      obtain ⟨_,hx,hy,hz⟩ := mem_filter.mp he
      obtain ⟨k,hk⟩ := not_forall.mp (fun h => hx (mem_filter.mpr ⟨e.x.property,h⟩))
      obtain ⟨l,hl⟩ := not_forall.mp (fun h => hy (mem_filter.mpr ⟨e.y.property,h⟩))
      refine ⟨(e,k,l),hit _ (Finset.disjoint_left.mpr ?_),rfl⟩
      intro u hu hu'
      rcases mem_insert.mp hu with rfl|hu
      · exact hk hu'
      rcases mem_insert.mp hu with rfl|hu
      · exact hl hu'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact Finset.disjoint_left.mp hz hv (mem_inter.mpr ⟨(mem_inter.mp hv).2,mem_toRight.mpr hu'⟩)
    rintro x y ⟨hn,⟨e,h,he⟩|⟨e,h,he⟩⟩
    · obtain ⟨f,hf,hf'⟩ := step e h
      exact ⟨hn,Or.inl ⟨f,hf,hf'.trans he⟩⟩
    · obtain ⟨f,hf,hf'⟩ := step e h
      exact ⟨hn,Or.inr ⟨f,hf,hf'.trans he⟩⟩
  have hle : c_M slotEnds F ≤ c_M OptionPath.ends A := by
    obtain ⟨g,hg⟩ := ccLift (namedGraph OptionPath.ends A)
      (namedGraph slotEnds F).connectedComponentMk
      (fun _ _ he => ConnectedComponent.sound (Adj.reachable (incl he)))
    apply Nat.card_le_card_of_surjective g
    exact ConnectedComponent.ind fun u => ⟨_,hg u⟩
  have h := lemma_4_2_comp_excess hd hs hc hb hbs X Z (filter_subset ..) inter_subset_left
  exact (sub_le_sub (Nat.cast_le.mpr hle) (le_refl (1 : ℝ))).trans ((h.1.trans h.2).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card inter_subset_right)) hs.le)))

private theorem slotHit {r : ℕ} {S : Fin r → Finset V} {b : ℝ}
    (hp : Pairwise fun i j => Disjoint (S i) (S j)) (hd : ∀ i, Disjoint B (S i))
    (hs : 0 < s) (hr : 8*(r : ℝ) ≤ s)
    (hc : ∀ i, IsTough (induceFinset G (B ∪ S i)) s)
    (hb : ∀ i, ∀ X ⊆ S i, ((undominated G B (S i \ X)).card : ℝ) ≤ b * X.card)
    (hbs : 1+b ≤ 2*s) (F : ∀ i, Finset (Slotted G (S i) B)) (H : Finset (Resource V))
    (hit : ∀ i e, Disjoint (claims e) H → e ∈ F i) :
    8 * ((∑ i, c_M slotEnds (F i)) - Fintype.card (Fin r)) ≤ H.card := by
  have h := sum_le_sum (s := univ) (fun i _ => slotBound (hd i) hs (hc i) (hb i) hbs
    (F i) H (hit i))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_one,← Nat.cast_sum,← Nat.cast_sum] at h
  have hl : (∑ i, (spent (S i) H).card)*64 ≤ H.toLeft.card := by
    let T := univ.biUnion fun i => spent (S i) H
    have ht : T.card = ∑ i, (spent (S i) H).card :=
      card_biUnion fun i _ j _ hij => (hp hij).mono (filter_subset ..) (filter_subset ..)
    rw [← ht,← show (T ×ˢ (univ : Finset (Fin 64))).card = T.card * 64 by simp]
    apply card_le_card
    rintro ⟨x,k⟩ hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_product.mp hx).1
    exact mem_toLeft.mpr ((mem_filter.mp hi).2 k)
  rw [Fintype.card_fin]
  by_cases hg : r ≤ ∑ i, c_M slotEnds (F i)
  · have hl' : ((∑ i, (spent (S i) H).card : ℕ) : ℝ)*64 ≤ H.toLeft.card := by exact_mod_cast hl
    have hr' : 8*(r : ℝ)*(H.toRight.card/s) ≤ H.toRight.card := by
      rw [← mul_div_assoc, div_le_iff₀ hs]
      nlinarith
    have he : (H.toLeft.card : ℝ) + H.toRight.card = H.card := by
      exact_mod_cast card_toLeft_add_card_toRight (u := H)
    suffices (8 : ℝ) * (((∑ i, c_M slotEnds (F i)) - r : ℕ) : ℝ) ≤ H.card by exact_mod_cast this
    rw [Nat.cast_sub hg]
    linarith [Nat.cast_nonneg (α := ℝ) H.toLeft.card]
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hg)]
end Slots

/-- A physical tree with a specified vertex set, using edges of G. -/
def PhysicalTree64 (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ T : SimpleGraph ↥A, T ≤ induceFinset G A ∧ T.IsTree ∧ ∀ x, deg T x ≤ 64

section Expand
variable {S B : Finset V}

private def vertices (F : Finset (Slotted G S B)) :=
  S ∪ F.biUnion fun e => e.1.inside

private def arc (e : OptionPath G S B) (u v : V) : Prop :=
  (u = e.x.val ∧ v = e.l) ∨ (u = e.l ∧ v = e.r) ∨ (u = e.r ∧ v = e.y.val)

private def physical (F : Finset (Slotted G S B)) : SimpleGraph ↥(vertices F) :=
  fromRel fun u v => ∃ e ∈ F, arc e.1 u.val v.val

omit [Fintype V] [DecidableEq V] in
private theorem arcEdge {e : OptionPath G S B} {u v : V} (h : arc e u v) (hne : u ≠ v) :
    G.Adj u v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (e.left.resolve_left (Ne.symm hne)).2
  · exact e.middle.resolve_left hne
  · exact (e.right.resolve_left hne).2.symm

omit [Fintype V] in
private theorem physicalConn (F : Finset (Slotted G S B)) (hne : S.Nonempty)
    (hc : (namedGraph slotEnds F).Preconnected) : (physical F).Connected := by
  let f : ↥S → ↥(vertices F) := fun x => ⟨x,mem_union_left _ x.property⟩
  have step (e : Slotted G S B) (he : e ∈ F) :
      (physical F).Reachable (f e.1.x) (f e.1.y) ∧
      ∀ u : ↥(vertices F), u.val ∈ e.1.inside → (physical F).Reachable (f e.1.x) u := by
    have hmem (x : V) (h : x ∈ S ∨ x ∈ e.1.inside) : x ∈ vertices F :=
      h.elim (mem_union_left _) (fun hi => mem_union_right _ (mem_biUnion.mpr ⟨e,he,hi⟩))
    let l : ↥(vertices F) := ⟨e.1.l,hmem _ (e.1.left.elim
      (fun h => Or.inl (h.symm ▸ e.1.x.property))
      (fun h => Or.inr (mem_inter.mpr ⟨by simp,h.1⟩)))⟩
    let r : ↥(vertices F) := ⟨e.1.r,hmem _ (e.1.right.elim
      (fun h => Or.inl (h.symm ▸ e.1.y.property))
      (fun h => Or.inr (mem_inter.mpr ⟨by simp,h.1⟩)))⟩
    have adj (x y : ↥(vertices F)) (ha : arc e.1 x y) : (physical F).Reachable x y := by
      by_cases hn : x = y
      · rw [hn]
      exact Adj.reachable ⟨hn,Or.inl ⟨e,he,ha⟩⟩
    have hl := adj (f e.1.x) l (Or.inl ⟨rfl,rfl⟩)
    have hr := hl.trans (adj l r (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    refine ⟨hr.trans (adj r (f e.1.y) (Or.inr (Or.inr ⟨rfl,rfl⟩))),?_⟩
    intro u hu
    rcases mem_insert.mp (mem_inter.mp hu).1 with h|h
    · rwa [show u = l from Subtype.ext h]
    · rwa [show u = r from Subtype.ext (mem_singleton.mp h)]
  have between (x y : ↥S) : (physical F).Reachable (f x) (f y) := by
    obtain ⟨g,hg⟩ := ccLift (namedGraph slotEnds F)
      (fun u => (physical F).connectedComponentMk (f u)) (by
        have he (e) (h : e ∈ F) :
            (physical F).connectedComponentMk (f (slotEnds e).1) =
            (physical F).connectedComponentMk (f (slotEnds e).2) :=
          ConnectedComponent.sound (step e h).1
        rintro u v ⟨_,⟨e,h,he'⟩|⟨e,h,he'⟩⟩
        · simpa only [he'] using he e h
        · simpa only [he'] using (he e h).symm)
    apply ConnectedComponent.exact
    rw [← hg,← hg,ConnectedComponent.sound (hc x y)]
  have attached (u : ↥(vertices F)) : ∃ x, (physical F).Reachable (f x) u := by
    rcases mem_union.mp u.property with h|h
    · exact ⟨⟨u,h⟩,.rfl⟩
    obtain ⟨e,he,hu⟩ := mem_biUnion.mp h
    exact ⟨e.1.x,(step e he).2 u hu⟩
  obtain ⟨x,hx⟩ := hne
  rw [connected_iff]
  refine ⟨?_,⟨f ⟨x,hx⟩⟩⟩
  intro u v
  obtain ⟨i,hi⟩ := attached u
  obtain ⟨j,hj⟩ := attached v
  exact hi.symm.trans ((between i j).trans hj)

omit [Fintype V] in
private theorem seedArc (e : Slotted G S B) (u v : V) (hu : u ∈ S) (hn : u ≠ v)
    (h : arc e.1 u v ∨ arc e.1 v u) :
    (∃ k, Sum.inl (u,k) ∈ claims e) ∧
    v = (if u = e.1.x.val then (if u = e.1.l then e.1.r else e.1.l)
      else (if u = e.1.r then e.1.l else e.1.r)) := by
  have l := e.1.left
  have r := e.1.right
  have hl := e.1.simple.1
  have hr := e.1.simple.2
  have ne : e.1.x.val ≠ e.1.y.val := mt Subtype.ext e.1.ne
  constructor
  · have h' : u = e.1.x.val ∨ u = e.1.y.val := by unfold arc at h; grind
    rcases h' with rfl|rfl
    · exact ⟨e.2.1,mem_insert_self ..⟩
    · exact ⟨e.2.2,mem_insert_of_mem (mem_insert_self ..)⟩
  · unfold arc at h
    split_ifs <;> grind

omit [Fintype V] in
private theorem helperArc (e : Slotted G S B) (u v : V) (hu : u ∉ S)
    (h : arc e.1 u v ∨ arc e.1 v u) :
    Sum.inr u ∈ claims e ∧ v ∈ ({e.1.x.val,e.1.l,e.1.r,e.1.y.val} : Finset V) := by
  have l := e.1.left
  have r := e.1.right
  have x := e.1.x.property
  have y := e.1.y.property
  unfold arc at h
  constructor
  · refine mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨u,?_,rfl⟩))
    simp only [OptionPath.inside,mem_inter,mem_insert,mem_singleton]
    grind
  · simp only [mem_insert,mem_singleton]
    grind


omit [Fintype V] in
private theorem expandTree (F : Finset (Slotted G S B)) (hne : S.Nonempty)
    (hc : (namedGraph slotEnds F).Preconnected)
    (hd : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint (claims e) (claims f)) :
    PhysicalTree64 G (vertices F) := by
  obtain ⟨T,ht,hT⟩ := (physicalConn F hne hc).exists_isTree_le
  refine ⟨T,ht.trans ?_,hT,?_⟩
  · rintro u v ⟨hn,⟨e,_,h⟩|⟨e,_,h⟩⟩
    · exact arcEdge (G := G) (u := u.val) (v := v.val) h (mt Subtype.ext hn)
    · exact (arcEdge h (mt Subtype.ext hn.symm)).symm
  intro u
  let N := openNbr T u
  have pick (v : ↥N) : ∃ e ∈ F, arc e.1 u.val v.val.val ∨ arc e.1 v.val.val u.val := by
    rcases ht (mem_filter.mp v.property).2 with ⟨_,⟨e,he,h⟩|⟨e,he,h⟩⟩
    · exact ⟨e,he,Or.inl h⟩
    · exact ⟨e,he,Or.inr h⟩
  choose f hf ha using pick
  have uniq (v w : ↥N) (c) (hv : c ∈ claims (f v)) (hw : c ∈ claims (f w)) : f v = f w :=
    by_contra fun h => Finset.disjoint_left.mp (hd _ (hf v) _ (hf w) h) hv hw
  change N.card ≤ _
  by_cases hu : u.val ∈ S
  · have h (v : ↥N) := seedArc (f v) _ _ hu
      (mt Subtype.ext (show T.Adj u v.val from (mem_filter.mp v.property).2).ne) (ha v)
    choose k hk using fun v => (h v).1
    have inj : Function.Injective k := by
      intro v w he
      have he' := uniq v w _ (hk v) (by rw [he]; exact hk w)
      apply Subtype.ext
      apply Subtype.ext
      rw [(h v).2,he',(h w).2]
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective k inj
  · by_cases hn : N.Nonempty
    · obtain ⟨w,hw⟩ := hn
      let e := f ⟨w,hw⟩
      have h (v : ↥N) := helperArc (f v) _ _ hu (ha v)
      have sub : N.image Subtype.val ⊆ {e.1.x.val,e.1.l,e.1.r,e.1.y.val} := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        have he := uniq ⟨v,hv⟩ ⟨w,hw⟩ _ (h _).1 (h _).1
        have hh := (h ⟨v,hv⟩).2
        rw [he] at hh
        exact hh
      rw [← card_image_of_injective N Subtype.val_injective]
      exact (card_le_card sub).trans ((card_insert_le ..).trans
        (Nat.add_le_add_right ((card_insert_le ..).trans
          (Nat.add_le_add_right (card_le_two.trans (by decide : 2 ≤ 62)) _)) _))
    · simp [not_nonempty_iff_eq_empty.mp hn]
end Expand

/-- Lemma 4.2(2), disjoint physical trees with at most 64 incident edges per vertex. -/
theorem lemma_4_2_disjoint_trees {r : ℕ} {S : Fin r → Finset V} {B : Finset V} {b₀ : ℝ}
    (hne : ∀ i, (S i).Nonempty) (hp : Pairwise fun i j => Disjoint (S i) (S j))
    (hd : ∀ i, Disjoint B (S i)) (hs : 0 < s) (hr : 8*(r : ℝ) ≤ s)
    (hc : ∀ i, IsTough (induceFinset G (B ∪ S i)) s)
    (hb : ∀ i, ∀ X ⊆ S i, ((undominated G B (S i \ X)).card : ℝ) ≤ b₀ * X.card)
    (hbs : 1+b₀ ≤ 2*s) :
    ∃ A : Fin r → Finset V, (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, PhysicalTree64 G (A i) ∧ S i ⊆ A i ∧ A i ⊆ S i ∪ B ∧ (A i).card ≤ 3*(S i).card := by
  obtain ⟨F,hf,hd'⟩ := selectBlocks (fun i => slotEnds (G := G) (S := S i) (B := B))
    (fun _ => claims) (fun i => (hne i).to_subtype) (fun _ => claimSize)
    (slotHit hp hd hs hr hc hb hbs)
  refine ⟨fun i => vertices (F i),?_,?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    rcases mem_union.mp hxi with hi|hi <;> rcases mem_union.mp hxj with hj|hj
    · exact Finset.disjoint_left.mp (hp hij) hi hj
    · obtain ⟨e,_,he⟩ := mem_biUnion.mp hj
      exact Finset.disjoint_left.mp (hd i) (mem_inter.mp he).2 hi
    · obtain ⟨e,_,he⟩ := mem_biUnion.mp hi
      exact Finset.disjoint_left.mp (hd j) (mem_inter.mp he).2 hj
    · obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
      obtain ⟨f,hf',hj⟩ := mem_biUnion.mp hj
      have h := hd' i e he j f hf' (mt (congrArg Sigma.fst) hij)
      exact (Finset.disjoint_left.mp h) (a := Sum.inr x)
        (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hi)))
        (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hj)))
  · intro i
    refine ⟨expandTree _ (hne i) (hf i).1 (fun e he f hf' hne' =>
      hd' i e he i f hf' (by simpa using hne')),subset_union_left,union_subset_union (Subset.refl _) (biUnion_subset.mpr fun _ _ => inter_subset_right),?_⟩
    have hcard := (hf i).2
    rw [Fintype.card_coe] at hcard
    apply (card_union_le ..).trans
    have h := sum_le_sum (s := F i) fun e _ => insideSize e.1
    rw [sum_const,smul_eq_mul] at h
    have := card_biUnion_le.trans h
    omega


/- Finite product laws and exposure of disjoint coordinates. -/
section ProductLaw
variable {Ω Y I : Type*} [Fintype Ω] [Fintype Y] [Fintype I] [DecidableEq I]

private theorem probSplit (μ : FinDist Ω) (E : Ω → Prop) (f : Ω → Y) :
    μ.prob E = ∑ y, μ.prob fun w => E w ∧ f w = y := by
  unfold FinDist.prob
  rw [sum_comm (s := (univ : Finset Y))]
  apply sum_congr rfl
  intro w _
  by_cases h : E w <;> simp [h]

private theorem probLaw (μ : FinDist Ω) (ν : FinDist Y) (f : Ω → Y)
    (h : ∀ y, μ.prob (fun x => f x = y) = ν.w y) (E : Y → Prop) :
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

private theorem iidLaw (μ : FinDist Ω) (ν : FinDist Y) (f : Ω → Y)
    (h : ∀ y, μ.prob (fun x => f x = y) = ν.w y) (E : (I → Y) → Prop) :
    (FinDist.pi (fun _ : I => μ)).prob (fun x => E (fun i => f (x i))) =
      (FinDist.pi (fun _ : I => ν)).prob E := by
  refine probLaw _ _ (fun (x : I → Ω) i => f (x i)) ?_ E
  intro y
  simp_rw [funext_iff]
  rw [probAll (fun _ => μ) (fun i x => f x = y i)]
  simp_rw [h]
  rfl

private theorem coinsLaw {J : Type*} [Fintype J] [DecidableEq J] (μ : J → FinDist Bool)
    (ν : FinDist Y) (f : (J → Bool) → Y)
    (h : ∀ y, (FinDist.pi μ).prob (fun x => f x = y) = ν.w y) (E : (I → Y) → Prop) :
    (FinDist.pi (fun p : I × J => μ p.2)).prob
      (fun x => E (fun i => f (fun j => x (i,j)))) =
      (FinDist.pi (fun _ : I => ν)).prob E := by
  rw [← iidLaw (FinDist.pi μ) ν f h]
  unfold FinDist.prob
  apply Fintype.sum_equiv (Equiv.curry I J Bool)
  intro x
  simp [Equiv.curry,Function.curry,FinDist.pi,Fintype.prod_prod_type]
  rfl

private theorem independentCoins (μ : I → FinDist Bool) (A : Finset I)
    (E F : (I → Bool) → Prop) (he : EventDepends A E) (hf : EventDepends Aᶜ F) :
    (FinDist.pi μ).prob (fun w => E w ∧ F w) =
      (FinDist.pi μ).prob E * (FinDist.pi μ).prob F := by
  let ν := FinDist.pi μ
  let mix (x y : I → Bool) i := if i ∈ A then x i else y i
  let swap := fun p : (I → Bool) × (I → Bool) => (mix p.1 p.2,mix p.2 p.1)
  have inv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ A <;> simp [swap,mix,hi]
  have weight (x y) : ν.w x * ν.w y = ν.w (mix x y) * ν.w (mix y x) := by
    simp only [ν,FinDist.pi,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [mix,hi,mul_comm]
  let Z (P : (I → Bool) → Prop) x := if P x then ν.w x else 0
  calc
    _ = ∑ p : (I → Bool) × (I → Bool), Z (fun x => E x ∧ F x) p.1 * ν.w p.2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, ν.sum_one, mul_one]
      rfl
    _ = ∑ p : (I → Bool) × (I → Bool), Z E p.1 * Z F p.2 := by
      apply Fintype.sum_equiv inv.toPerm
      rintro ⟨x,y⟩
      change Z (fun a => E a ∧ F a) x * ν.w y = Z E (mix x y) * Z F (mix y x)
      have h₁ := he (mix x y) x (fun i hi => by simp [mix,hi])
      have h₂ := hf (mix y x) x (fun i hi => by simp [mix,mem_compl.mp hi])
      by_cases hx : E x <;> by_cases hy : F x <;> simp [Z,h₁,h₂,hx,hy,weight x y]
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum,← sum_mul]; rfl

private theorem combineCoins {J : Type*} (μ : I → FinDist Bool) (T : Finset J)
    (D : J → Finset I) (P : J → (I → Bool) → Prop)
    (hd : (T : Set J).PairwiseDisjoint D)
    (hp : ∀ j ∈ T, EventDepends (D j) (P j)) :
    (FinDist.pi μ).prob (fun w => ∀ j ∈ T, P j w) =
      ∏ j ∈ T, (FinDist.pi μ).prob (P j) := by
  induction T using Finset.induction_on with
  | empty =>
    simpa [FinDist.prob] using (FinDist.pi μ).sum_one
  | insert j T hj ih =>
    have eq : (fun w => ∀ i ∈ insert j T, P i w) =
        (fun w => P j w ∧ ∀ i ∈ T, P i w) := by ext; simp
    rw [eq,prod_insert hj,independentCoins μ (D j) _ _ (hp j (mem_insert_self ..)) ?_,
      ih (fun _ hi _ hk => hd (mem_insert_of_mem hi) (mem_insert_of_mem hk)) (fun i hi => hp i (mem_insert_of_mem hi))]
    intro w w' h
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    exact hp i (mem_insert_of_mem hi) w w' fun k hk => h k (mem_compl.mpr
      (Finset.disjoint_right.mp (hd (mem_insert_self ..) (mem_insert_of_mem hi)
        (by rintro rfl; contradiction)) hk))

private theorem fixCoins (μ : I → FinDist Bool) (T : Finset I) (b : I → Bool) :
    (FinDist.pi μ).prob (fun w => ∀ i ∈ T, w i = b i) = ∏ i ∈ T, (μ i).w (b i) := by
  rw [probAll μ (fun i x => i ∈ T → x = b i)]
  have eq : T = univ.filter (fun i => i ∈ T) := by simp
  conv_rhs => rw [eq,prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · simp [FinDist.prob,hi]
  · simpa [FinDist.prob,hi] using (μ i).sum_one

end ProductLaw

/- Packing short connections and growth pairs. -/
private def near {V : Type*} (G : SimpleGraph V) (C : Finset V) (x : V) : Prop :=
  ∃ u ∈ C, u = x ∨ G.Adj u x

private def boundary {V : Type*} (G : SimpleGraph V) (C : Fin a → Finset V) (x : V) :=
  ∃ i, near G (C i) x

private def outside {V : Type*} (C : Fin a → Finset V) (x : V) := ∀ i, x ∉ C i

private def bridge {V : Type*} (G : SimpleGraph V) (C : Fin a → Finset V) (e : V × V) :=
  ∃ i j, i ≠ j ∧ near G (C i) e.1 ∧ (e.1 = e.2 ∨ G.Adj e.1 e.2) ∧ near G (C j) e.2

private def sprout {V : Type*} (G : SimpleGraph V) (C : Fin a → Finset V) (e : V × V) :=
  boundary G C e.1 ∧ G.Adj e.1 e.2 ∧ ¬ boundary G C e.2

private def pairSet {V : Type*} [DecidableEq V] (e : V × V) : Finset V := {e.1,e.2}

private def Packed {V : Type*} [DecidableEq V] (P : V × V → Prop) (A : Finset (V × V)) :=
  (∀ e ∈ A, P e) ∧ (A : Set (V × V)).PairwiseDisjoint pairSet

private def Rich (G : SimpleGraph V) (C : Fin a → Finset V) (t : ℝ) :=
  ∃ A, Packed (bridge G C) A ∧ (a : ℝ)*t/4 ≤ A.card

private theorem maximalPairs (P : V × V → Prop) :
    ∃ A, Packed P A ∧ ∀ e, P e → ¬Disjoint (pairSet e) (A.biUnion pairSet) := by
  obtain ⟨A,ha,hh⟩ := exists_max_image (univ.filter (Packed P)) card
    ⟨∅, by simp [Packed]⟩
  have h := (mem_filter.mp ha).2
  refine ⟨A,h,?_⟩
  intro e he hd
  have hn (f) (hf : f ∈ A) : Disjoint (pairSet e) (pairSet f) :=
    hd.mono_right (subset_biUnion_of_mem pairSet hf)
  have ne : e ∉ A := by
    intro hm
    exact Finset.disjoint_left.mp (hn _ hm) (mem_insert_self ..) (mem_insert_self ..)
  have H := hh (insert e A) (mem_filter.mpr ⟨mem_univ _,by
    refine ⟨by simpa only [mem_insert,or_imp,forall_and] using (show (∀ x, x = e → P x) ∧ (∀ x ∈ A, P x) from ⟨by rintro _ rfl; exact he,h.1⟩),?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · exact (hxy rfl).elim
    · exact hn _ hy'
    · exact (hn _ hx').symm
    · exact h.2 hx' hy' hxy⟩)
  rw [card_insert_of_notMem ne] at H
  omega

/-- After deleting the interiors of a maximal packing, the closed
neighbourhood of each class is closed under surviving edges. Thus no
two classes can remain joined. A pair with equal entries uses one vertex. -/
private theorem clm_th_paths (ht : 0 < t) (hg : IsTough G t) (ha : 2 ≤ a)
    (C : Fin a → Finset V) (hne : ∀ i, (C i).Nonempty)
    (sep : ∀ i j, i ≠ j → ∀ x ∈ C i, ¬ near G (C j) x) :
    ∃ A, Packed (fun e => outside C e.1 ∧ outside C e.2 ∧
      (bridge G C e ∨ sprout G C e)) A ∧ (a : ℝ)*t/2 ≤ A.card := by
  obtain ⟨A,hA,hm⟩ := maximalPairs (fun e : V × V =>
    outside C e.1 ∧ outside C e.2 ∧ (bridge G C e ∨ sprout G C e))
  let D := A.biUnion pairSet
  have safe (i) (x) (hx : x ∈ C i) : x ∉ D := by
    intro h
    obtain ⟨e,he,h⟩ := mem_biUnion.mp h
    rcases mem_insert.mp h with rfl|h
    · exact (hA.1 _ he).1 i hx
    · rw [mem_singleton.mp h] at hx
      exact (hA.1 _ he).2.1 i hx
  have prohibit (x y) (hx : x ∉ D) (hy : y ∉ D) (ox : outside C x) (oy : outside C y) :
      ¬ (bridge G C (x,y) ∨ sprout G C (x,y)) := fun h =>
    hm (x,y) ⟨ox,oy,h⟩ (by change Disjoint ({x,y} : Finset V) D; simp [Finset.disjoint_insert_left,hx,hy])
  have invariant (i) (x y) (hx : x ∉ D) (hy : y ∉ D)
      (e : G.Adj x y) (h : near G (C i) x) : near G (C i) y := by
    by_cases ox : outside C x
    · by_cases oy : outside C y
      · have hb : boundary G C y := by
          by_contra hn
          exact prohibit x y hx hy ox oy (.inr ⟨⟨i,h⟩,e,hn⟩)
        obtain ⟨j,hj⟩ := hb
        by_cases he : i = j
        · exact he.symm ▸ hj
        exact (prohibit x y hx hy ox oy (.inl ⟨i,j,he,h,.inr e,hj⟩)).elim
      · unfold outside at oy
        push Not at oy
        obtain ⟨j,hj⟩ := oy
        by_cases he : i = j
        · exact ⟨y,he.symm ▸ hj,.inl rfl⟩
        exact (prohibit x x hx hx ox ox
          (.inl ⟨i,j,he,h,.inl rfl,y,hj,.inr e.symm⟩)).elim
    · unfold outside at ox
      push Not at ox
      obtain ⟨j,hj⟩ := ox
      have : j = i := by_contra fun hn => sep j i hn x hj h
      exact ⟨x,this ▸ hj,.inr e⟩
  choose f hf using hne
  let H := deleteVerts G D
  let g : Fin a → {v // v ∉ D} := fun i => ⟨f i,safe _ _ (hf i)⟩
  have hc : a ≤ numComponents H := by
    have hinj : Function.Injective (fun i => H.connectedComponentMk (g i)) := by
      intro i j hij
      by_contra hn
      have h : JoinedIn G Dᶜ (f i) (f j) := along (K := H) (fun x => x.val)
        (fun u v e => edgeJoin (mem_compl.mpr u.property) (mem_compl.mpr v.property) e)
        (ConnectedComponent.exact hij)
      exact sep j i (Ne.symm hn) _ (hf j) (h (near G (C i)) ⟨_,hf i,.inl rfl⟩
        fun x hx y hy => invariant i x y (mem_compl.mp hx) (mem_compl.mp hy))
    simpa [numComponents] using Nat.card_le_card_of_injective _ hinj
  have hD : D.card ≤ A.card * 2 := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := A) (fun e _ => show (pairSet e).card ≤ 2 from card_le_two)
  exact ⟨A,hA,by linarith [hg D (ha.trans hc),
    mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ numComponents H by exact_mod_cast hc) ht.le,
    show (D.card : ℝ) ≤ A.card * (2 : ℝ) by exact_mod_cast hD]⟩


private def region (G : SimpleGraph V) (W : Finset V) (x : V) :=
  W.filter (JoinedIn G W x)

private def cells (G : SimpleGraph V) (W : Finset V) (f : Fin a → V) :=
  fun i => region G W (f i)

private def Valid (G : SimpleGraph V) (S W : Finset V) (f : Fin a → V) :=
  (∀ i, f i ∈ S) ∧ Apart G W f

private def gain (G : SimpleGraph V) (S : Finset V) (W : ℕ → Finset V) (x : V) (j : ℕ) :=
  ∃ y ∈ S, y ∈ region G (W (j+1)) x ∧ y ∉ region G (W j) x

private def success (G : SimpleGraph V) (t : ℝ) (S : Finset V) (W : ℕ → Finset V)
    (f : Fin a → V) (j : ℕ) :=
  ¬ Valid G S (W j) f ∨ Rich G (cells G (W j) f) t ∨ ∃ i, gain G S W (f i) j

section Regions
variable {A B S : Finset V} {f : Fin a → V} {x y : V}

omit [Fintype V] [DecidableEq V] in
private theorem regionSelf (G : SimpleGraph V) (hx : x ∈ A) : x ∈ region G A x :=
  mem_filter.mpr ⟨hx,.refl⟩

omit [Fintype V] [DecidableEq V] in
private theorem regionMono (G : SimpleGraph V) (h : A ⊆ B) (x : V) :
    region G A x ⊆ region G B x := by
  intro y hy
  obtain ⟨hm,hj⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h hm,hj.mono h⟩

omit [Fintype V] [DecidableEq V] in
private theorem regionEq (h : JoinedIn G A x y) : region G A x = region G A y := by
  ext z
  simp only [region,mem_filter]
  exact and_congr_right fun _ => ⟨fun hj => h.symm.trans hj,fun hj => h.trans hj⟩

omit [Fintype V] [DecidableEq V] in
private theorem Valid.down (h : Valid G S B f) (hs : S ⊆ A) (hab : A ⊆ B) : Valid G S A f :=
  ⟨h.1,fun i => hs (h.1 i),fun _ _ hn he => h.2.2 hn (he.mono hab)⟩

omit [Fintype V] [DecidableEq V] in
private theorem nearJoin (h : near G (region G A x) y) (hy : y ∈ B) (hs : A ⊆ B) :
    JoinedIn G B x y := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨hm,hj⟩ := mem_filter.mp hu
  rcases he with rfl|he
  · exact hj.mono hs
  · exact (hj.mono hs).trans (edgeJoin (hs hm) hy he)

private theorem manySprouts (ht : 0 < t) (hg : IsTough G t) (ha : 2 ≤ a)
    (hv : Valid G S A f) (hr : ¬Rich G (cells G A f) t) :
    ∃ T, Packed (sprout G (cells G A f)) T ∧ (a : ℝ)*t/4 ≤ T.card := by
  obtain ⟨T,hT,ht'⟩ := clm_th_paths ht hg ha (cells G A f)
    (fun i => ⟨_,regionSelf G (hv.2.1 i)⟩) (by
      intro i j hij x hx h
      obtain ⟨hm,hj⟩ := mem_filter.mp hx
      exact hv.2.2 hij (hj.trans (nearJoin h hm (Subset.refl _)).symm))
  let P := bridge G (cells G A f)
  have hsmall : ((T.filter P).card : ℝ) < a*t/4 := by
    by_contra! he
    exact hr ⟨_,⟨fun _ h => (mem_filter.mp h).2,fun _ h _ h' =>
      hT.2 (mem_filter.mp h).1 (mem_filter.mp h').1⟩,he⟩
  refine ⟨T.filter (fun e => ¬P e),⟨?_,fun _ h _ h' =>
    hT.2 (mem_filter.mp h).1 (mem_filter.mp h').1⟩,?_⟩
  · intro e he
    exact (hT.1 e (mem_filter.mp he).1).2.2.resolve_left (mem_filter.mp he).2
  · have H := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := T) P)
    rw [Nat.cast_add] at H
    linarith

omit [Fintype V] in
/-- Follow a predecessor with the fewest positive seeds. At a gain, a
second predecessor contains at least as many seeds as the chosen one. -/
private theorem traceSeed (G : SimpleGraph V) (S : Finset V) (W : ℕ → Finset V)
    (hs : ∀ j, S ⊆ W j) (hm : Monotone W) (k : ℕ) (x : V) (hx : x ∈ S) :
    ∃ y ∈ S, JoinedIn G (W k) x y ∧
      2 ^ ((range k).filter (gain G S W y)).card ≤ (S ∩ region G (W k) y).card := by
  have pos (j) (y) (hy : y ∈ S) : 1 ≤ (S ∩ region G (W j) y).card :=
    card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,regionSelf G (hs j hy)⟩⟩
  induction k generalizing x with
  | zero => exact ⟨x,hx,.refl,by simpa using pos 0 x hx⟩
  | succ k ih =>
    let R := fun y => S ∩ region G (W k) y
    let T := S ∩ region G (W (k+1)) x
    obtain ⟨z,hz,hmin⟩ := exists_min_image T (fun y => (R y).card)
      (card_pos.mp (pos _ x hx))
    obtain ⟨y,hy,hzy,hpow⟩ := ih z (mem_inter.mp hz).1
    have hxy := ((mem_filter.mp (mem_inter.mp hz).2).2).trans (hzy.mono (hm k.le_succ))
    refine ⟨y,hy,hxy,?_⟩
    have sub (v) (hv : v ∈ T) : R v ⊆ T := by
      have hj := (mem_filter.mp (mem_inter.mp hv).2).2
      unfold T
      rw [regionEq hj]
      exact inter_subset_inter (Subset.refl _) (regionMono G (hm k.le_succ) _)
    have hsub : R y ⊆ T := by unfold R; rw [← regionEq hzy]; exact sub z hz
    rw [← regionEq hxy,range_add_one]
    by_cases hg : gain G S W y k
    · rw [filter_insert,if_pos hg,card_insert_of_notMem (by simp),pow_succ]
      obtain ⟨v,hv,hv',hn⟩ := hg
      rw [← regionEq hxy] at hv'
      have hvT : v ∈ T := mem_inter.mpr ⟨hv,hv'⟩
      have hd : Disjoint (R y) (R v) := by
        apply Finset.disjoint_left.mpr
        intro u hu hu'
        have hj := ((mem_filter.mp (mem_inter.mp hu).2).2).trans
          (mem_filter.mp (mem_inter.mp hu').2).2.symm
        exact hn (mem_filter.mpr ⟨hs _ hv,hj⟩)
      have H := card_le_card (union_subset hsub (sub v hvT))
      rw [card_union_of_disjoint hd] at H
      have hle : (R y).card ≤ (R v).card := by
        unfold R; rw [← regionEq hzy]; exact hmin v hvT
      change _ ≤ (R y).card at hpow
      change _ ≤ T.card
      omega
    · rw [filter_insert,if_neg hg]
      exact hpow.trans (card_le_card hsub)
end Regions


private theorem lineage (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    {S : Finset V} {W : ℕ → Finset V} (hs : ∀ j, S ⊆ W j) (hm : Monotone W)
    {M : ℕ} {g : Fin a → V} (hv : Valid G S (W M) g)
    (hr : ¬Rich G (cells G (W M) g) t) :
    ∃ f : Fin a → V, ((range M).filter (success G t S W f)).card ≤ a * Lparam n := by
  choose f hf hj hpow using fun i => traceSeed G S W hs hm M (g i) (hv.1 i)
  have vf : Valid G S (W M) f := ⟨hf,fun i => hs _ (hf i),fun i j hij he =>
    hv.2.2 hij ((hj i).trans (he.trans (hj j).symm))⟩
  have nr (j) (hle : j ≤ M) : ¬ Rich G (cells G (W j) f) t := by
    have lift (i) (x) (h : near G (cells G (W j) f i) x) : near G (cells G (W M) g i) x := by
      obtain ⟨y,hy,he⟩ := h
      unfold cells
      rw [regionEq (hj i)]
      exact ⟨y,regionMono G (hm hle) _ hy,he⟩
    rintro ⟨A,hA,hc⟩
    apply hr
    refine ⟨A,⟨?_,hA.2⟩,hc⟩
    intro e he
    obtain ⟨i,k,hik,hx,hm',hy⟩ := hA.1 e he
    exact ⟨i,k,hik,lift i _ hx,hm',lift k _ hy⟩
  let U := fun i => (range M).filter (gain G S W (f i))
  have hU (i) : (U i).card ≤ Lparam n := by
    by_contra! h
    have hlt := (hpow i).trans ((card_le_univ _).trans hV)
    exact (n_lt_two_pow_Lparam hn).not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h.le).trans hlt)
  refine ⟨f,le_trans (b := (univ.biUnion U).card) (card_le_card ?_) (card_biUnion_le.trans ?_)⟩
  · intro j he
    obtain ⟨hj',hsuc⟩ := mem_filter.mp he
    have hle := (mem_range.mp hj').le
    obtain ⟨i,hi⟩ := (hsuc.resolve_left (not_not.mpr (vf.down (hs _) (hm hle)))).resolve_left (nr j hle)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hj',hi⟩⟩
  · simpa using sum_le_sum (s := univ) (fun i _ => hU i)

private abbrev Layer (M : ℕ) := Option (Option (Option (Fin M)))
private abbrev seedKey {M : ℕ} : Layer M := none
private abbrev lastKey {M : ℕ} : Layer M := some none
private abbrev liftKey {M : ℕ} : Layer M := some (some none)
private abbrev stepKey {M : ℕ} (i : Fin M) : Layer M := some (some (some i))
private abbrev World (V : Type*) (M : ℕ) := V × Layer M → Bool

section Exposure
variable {M : ℕ}

private def seeds (w : World V M) := subsetOfBool fun v => w (v,seedKey)
private def stage (w : World V M) (j : ℕ) : Finset V :=
  univ.filter fun v => w (v,seedKey) = true ∨ ∃ i : Fin M, i.val < j ∧ w (v,stepKey i) = true

private def lastStage (w : World V M) :=
  stage w M ∪ subsetOfBool (fun v => w (v,lastKey))

omit [DecidableEq V] in
private theorem seedSub (w : World V M) (j) : seeds w ⊆ stage w j := fun _ h =>
  mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp h).2⟩

omit [DecidableEq V] in
private theorem stageMono (w : World V M) : Monotone (stage w) := by
  intro i j hij v hv
  obtain ⟨h,hv⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨h,hv.imp_right fun ⟨k,hk,he⟩ => ⟨k,hk.trans_le hij,he⟩⟩

private def exposed (G : SimpleGraph V) (C : Fin a → Finset V) (k M : ℕ) :
    Finset (V × Layer M) :=
  univ.filter fun p => (p.2 = seedKey ∧ boundary G C p.1) ∨
    ∃ i : Fin M, i.val < k ∧ p.2 = stepKey i

omit [Fintype V] [DecidableEq V] in
private theorem localRegion {A A' : Finset V} {x : V} (hx : x ∈ A)
    (he : ∀ y, near G (region G A x) y → (y ∈ A ↔ y ∈ A')) :
    region G A x = region G A' x := by
  have sub : region G A x ⊆ A' := fun y hy =>
    (he y ⟨y,hy,.inl rfl⟩).mp (mem_filter.mp hy).1
  apply Subset.antisymm
  · intro y hy
    have h := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨sub hy,?_⟩
    exact (h (fun z => z ∈ region G A x ∧ JoinedIn G A' x z)
      ⟨regionSelf G hx,.refl⟩ (by
        rintro u hu v hv e ⟨hm,hj⟩
        have hn : v ∈ region G A x :=
          mem_filter.mpr ⟨hv,(mem_filter.mp hm).2.trans (edgeJoin hu hv e)⟩
        exact ⟨hn,hj.trans (edgeJoin (sub hm) (sub hn) e)⟩)).2
  · intro y hy
    apply (mem_filter.mp hy).2 (fun z => z ∈ region G A x) (regionSelf G hx)
    intro u _ v hv e hm
    have hv' := (he v ⟨u,hm,.inr e⟩).mpr hv
    exact mem_filter.mpr ⟨hv',(mem_filter.mp hm).2.trans (edgeJoin (mem_filter.mp hm).1 hv' e)⟩


private def past (G : SimpleGraph V) (t : ℝ) (f : Fin a → V) (T : Finset ℕ)
    (k : ℕ) (w : World V M) :=
  ∀ j ∈ T, j < k → ¬ success G t (seeds w) (stage w) f j

private def history (G : SimpleGraph V) (t : ℝ) (f : Fin a → V) (T : Finset ℕ)
    (k : ℕ) (C : Fin a → Finset V) (w : World V M) :=
  past G t f T k w ∧ Valid G (seeds w) (stage w k) f ∧
    ¬Rich G C t ∧ cells G (stage w k) f = C

/-- The current regions and their boundaries determine every earlier
exploration once the earlier additions are fixed. Changing any other
flags preserves the event of the specified previous failures. -/
private theorem keepHistory {f : Fin a → V} {T : Finset ℕ} {k : ℕ} {C : Fin a → Finset V}
    (w w' : World V M) (he : ∀ u ∈ exposed G C k M, w u = w' u)
    (h : history G t f T k C w) : history G t f T k C w' := by
  obtain ⟨hp,hv,hr,rfl⟩ := h
  have flag (x) (hx : boundary G (cells G (stage w k) f) x) :
      w (x,seedKey) = w' (x,seedKey) :=
    he _ (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨rfl,hx⟩⟩)
  have agree (j) (hj : j ≤ k) : cells G (stage w j) f = cells G (stage w' j) f := by
    funext i
    apply localRegion (seedSub w j (hv.1 i))
    intro y hy
    obtain ⟨z,hz,e⟩ := hy
    have hs := flag y ⟨i,z,regionMono G (stageMono w hj) _ hz,e⟩
    simp only [stage,mem_filter,mem_univ,true_and,hs]
    apply or_congr_right
    apply exists_congr
    intro l
    apply and_congr_right
    intro hl
    rw [he (y,stepKey l) (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨l,hl.trans_le hj,rfl⟩⟩)]
  have eq (j) (hj : j ≤ k) (i) :
      region G (stage w j) (f i) = region G (stage w' j) (f i) := congrFun (agree j hj) i
  have hf (i) : f i ∈ seeds w' := by
    have h' := flag _ ⟨i,_,regionSelf G (hv.2.1 i),.inl rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,h'.symm.trans (mem_filter.mp (hv.1 i)).2⟩
  refine ⟨?_,⟨hf,fun i => seedSub _ _ (hf i),?_⟩,hr,(agree _ le_rfl).symm⟩
  · intro j hj hlt h
    apply hp j hj hlt
    rcases h with hi|hi|⟨i,y,hy,hy',hn⟩
    · left
      intro H
      apply hi
      refine ⟨hf,fun i => seedSub _ _ (hf i),fun u v huv h' => H.2.2 huv ?_⟩
      have hm : f v ∈ region G (stage w' j) (f u) := mem_filter.mpr ⟨seedSub _ _ (hf v),h'⟩
      rw [← eq j hlt.le] at hm
      exact (mem_filter.mp hm).2
    · right; left; rw [agree j hlt.le]; exact hi
    · rw [← eq _ hlt] at hy'
      rw [← eq _ hlt.le] at hn
      have hyk := regionMono G (stageMono w hlt) _ hy'
      have hs := flag y ⟨i,y,hyk,.inl rfl⟩
      exact Or.inr (Or.inr ⟨i,y,mem_filter.mpr ⟨mem_univ _,hs.trans (mem_filter.mp hy).2⟩,hy',hn⟩)
  · intro u v huv h'
    have hm : f v ∈ region G (stage w' k) (f u) := mem_filter.mpr ⟨seedSub _ _ (hf v),h'⟩
    rw [← eq k le_rfl] at hm
    exact hv.2.2 huv (mem_filter.mp hm).2

private def draws (μ : Layer M → FinDist Bool) (V : Type*) [Fintype V] [DecidableEq V] :=
  FinDist.pi (fun p : V × Layer M => μ p.2)

private def keys (i j : Layer M) (e : V × V) : Finset (V × Layer M) :=
  {(e.1,i),(e.2,j)}

private theorem missBound (μ : Layer M → FinDist Bool) (i j : Layer M)
    (A : Finset (V × V)) (hd : (A : Set (V × V)).PairwiseDisjoint pairSet)
    (U : Finset (V × Layer M)) (E F : World V M → Prop)
    (he : EventDepends U E) (sub : ∀ w, F w → E w)
    (fresh : ∀ e ∈ A, Disjoint (keys i j e) U)
    (miss : ∀ w, F w → ∀ e ∈ A, w (e.1,i) = true → w (e.2,j) ≠ true) :
    (draws μ V).prob F ≤ (draws μ V).prob E *
      exp (-(A.card : ℝ) * ((μ i).w true * (μ j).w true)) := by
  let P := fun e (w : World V M) => ¬∀ x ∈ keys i j e, w x = true
  let D := fun q : V × Layer M => μ q.2
  have dep (e) : EventDepends (keys i j e) (P e) := by
    intro w w' h
    unfold P
    apply not_congr
    exact forall_congr' fun x => forall_congr' fun hx => by rw [h x hx]
  have dis : (A : Set (V × V)).PairwiseDisjoint (keys i j) := by
    have fst (e : V × V) (x) (h : x ∈ keys i j e) : x.1 ∈ pairSet e := by
      simp [keys] at h
      rcases h with rfl|rfl <;> simp [pairSet]
    intro e he f hf h
    exact Finset.disjoint_left.mpr fun x hx hx' =>
      Finset.disjoint_left.mp (hd he hf h) (fst _ x hx) (fst _ x hx')
  let Q := fun w => ∀ e ∈ A, P e w
  have hq : EventDepends Uᶜ Q := by
    intro w w' h
    exact forall_congr' fun e => forall_congr' fun he' =>
      dep e w w' fun x hx => h x (mem_compl.mpr (Finset.disjoint_left.mp (fresh e he') hx))
  refine le_trans (FinDist.prob_mono _ (E₂ := fun w => E w ∧ Q w) ?_) ?_
  · intro w hw
    exact ⟨sub w hw,fun e he' h => miss w hw e he' (h _ (mem_insert_self ..))
      (h _ (mem_insert_of_mem (mem_singleton_self _)))⟩
  unfold draws
  rw [independentCoins D U E Q he hq]
  apply mul_le_mul_of_nonneg_left _ (FinDist.prob_nonneg _ _)
  unfold Q
  rw [combineCoins D A (keys i j) P dis (fun e _ => dep e),neg_mul,← mul_neg,exp_nat_mul,
    ← prod_const]
  apply prod_le_prod₀ (fun _ _ => FinDist.prob_nonneg _ _)
  intro e _
  unfold P
  rw [FinDist.prob_compl,fixCoins D _ (fun _ => true)]
  apply le_trans _ (one_add_le_exp _)
  rw [← sub_eq_add_neg]
  apply sub_le_sub_left
  by_cases h : (e.1,i) = (e.2,j)
  · simp only [keys,h,insert_eq_of_mem,mem_singleton,prod_singleton,D]
    have hw : (μ i).w true ≤ 1 := by
      simpa [FinDist.prob] using (μ i).prob_le_one (fun x => x = true)
    exact mul_le_of_le_one_left ((μ j).nonneg _) hw
  · rw [keys,prod_insert (by simpa using h),prod_singleton]


private theorem fiberBound {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    (μ : FinDist Ω) (E F : Ω → Prop) (f : Ω → Y) (c : ℝ)
    (h : ∀ y, μ.prob (fun w => F w ∧ f w = y) ≤ μ.prob (fun w => E w ∧ f w = y) * c) :
    μ.prob F ≤ μ.prob E * c := by
  rw [probSplit μ F f,probSplit μ E f,sum_mul]
  exact sum_le_sum fun y _ => h y

private theorem growStep (ht : 0 < t) (hg : IsTough G t) (ha : 2 ≤ a)
    (μ : Layer M → FinDist Bool) (k : Fin M)
    (rate : (a : ℝ)*t/4 * ((μ (stepKey k)).w true * (μ seedKey).w true) = 1)
    (f : Fin a → V) (T : Finset ℕ) (hk : k.val ∈ T) :
    (draws μ V).prob (past G t f T (k.val+1)) ≤
      (draws μ V).prob (past G t f T k.val) * exp (-1) := by
  apply fiberBound _ _ _ (fun w => cells G (stage w k.val) f)
  intro C
  let E := history G t f T k.val C (M := M)
  let F := fun w : World V M => past G t f T (k.val+1) w ∧ cells G (stage w k.val) f = C
  have sub (w) (hw : F w) : E w := by
    have h := hw.1 k.val hk k.val.lt_succ_self
    exact ⟨fun j hj hj' => hw.1 j hj (by omega),by_contra fun hn => h (.inl hn),
      fun hr => h (.inr (.inl (hw.2.symm ▸ hr))),hw.2⟩
  by_cases h : ∃ w, F w
  · obtain ⟨w,hw⟩ := h
    have hex := manySprouts ht hg ha (sub w hw).2.1
      (by rw [hw.2]; exact (sub w hw).2.2.1)
    rw [hw.2] at hex
    obtain ⟨A,hA,hc⟩ := hex
    refine (missBound μ (stepKey k) seedKey A hA.2 (exposed G C k.val M) E F
      (fun x y he => ⟨keepHistory x y he,keepHistory y x (fun u hu => (he u hu).symm)⟩)
      sub ?_ ?_).trans ?_
    · intro e he
      apply Finset.disjoint_left.mpr
      intro u hu hu'
      rcases mem_insert.mp hu with rfl|hu
      · simp [exposed,seedKey,stepKey] at hu'
      · rw [mem_singleton.mp hu] at hu'
        exact (hA.1 _ he).2.2 (by simpa [exposed,seedKey,stepKey] using hu')
    · intro u hu e he hx hy
      have hs := hA.1 e he
      rw [← hu.2] at hs
      obtain ⟨⟨i,hi⟩,hadj,hno⟩ := hs
      have hm : e.1 ∈ stage u (k.val+1) :=
        mem_filter.mpr ⟨mem_univ _,Or.inr ⟨k,k.val.lt_succ_self,hx⟩⟩
      have hseed : e.2 ∈ seeds u := mem_filter.mpr ⟨mem_univ _,hy⟩
      have hn := seedSub u (k.val+1) hseed
      have hj := nearJoin hi hm (stageMono u k.val.le_succ)
      exact hu.1 k.val hk k.val.lt_succ_self (.inr (.inr ⟨i,e.2,hseed,
        mem_filter.mpr ⟨hn,hj.trans (edgeJoin hm hn hadj)⟩,
        fun h' => hno ⟨i,_,h',.inl rfl⟩⟩))
    · apply mul_le_mul (FinDist.prob_mono _ (fun u hu => ⟨hu.1,hu.2.2.2⟩)) _
        (exp_pos _).le (FinDist.prob_nonneg _ _)
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hc
        (mul_nonneg ((μ (stepKey k)).nonneg true) ((μ seedKey).nonneg true))]
  · have h' : F = fun _ => False := by ext u; simp [not_exists.mp h u]
    change (draws μ V).prob F ≤ _
    rw [h']
    simp only [FinDist.prob,if_false,sum_const_zero]
    exact mul_nonneg (FinDist.prob_nonneg _ _) (exp_pos _).le

private theorem pastBound (ht : 0 < t) (hg : IsTough G t) (ha : 2 ≤ a)
    (μ : Layer M → FinDist Bool)
    (rate : ∀ k, (a : ℝ)*t/4 * ((μ (stepKey k)).w true * (μ seedKey).w true) = 1)
    (f : Fin a → V) (T : Finset ℕ) (k : ℕ) (hk : k ≤ M) :
    (draws μ V).prob (past G t f T k) ≤ exp (-(((range k ∩ T).card : ℝ))) := by
  induction k with
  | zero => simpa using (draws μ V).prob_le_one (past G t f T 0)
  | succ k ih =>
    have h := ih (by omega)
    rw [range_add_one]
    by_cases hmem : k ∈ T
    · rw [insert_inter_of_mem hmem,card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one,
        neg_add,exp_add]
      exact (growStep ht hg ha μ ⟨k,hk⟩ (rate _) f T hmem).trans
        (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    · rw [insert_inter_of_notMem hmem]
      exact (FinDist.prob_mono _ fun w hw j hj hj' => hw j hj (by omega)).trans h

private def slow (G : SimpleGraph V) (t : ℝ) (a n : ℕ) (w : World V M) :=
  ∃ f : Fin a → V, ((range M).filter (success G t (seeds w) (stage w) f)).card ≤ a * Lparam n

/-- Union over ordered tuples and the possible sets of failed rounds. -/
private theorem clm_th_grow {z : ℝ} (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 0 < t) (hg : IsTough G t) (ha : 2 ≤ a) (hz : 2^32*(Lparam n : ℝ) ≤ z)
    (hM : (a : ℝ)*z/129 ≤ M) (μ : Layer M → FinDist Bool)
    (rate : ∀ k, (a : ℝ)*t/4 * ((μ (stepKey k)).w true * (μ seedKey).w true) = 1) :
    (draws μ V).prob (slow G t a n) ≤ exp (-(a : ℝ)*z/540) := by
  let P := fun (f : Fin a → V) (T : Finset ℕ) (w : World V M) =>
    M ≤ T.card + a * Lparam n ∧ past G t f T M w
  let Q := fun f w => ∃ T ∈ (range M).powerset, P f T w
  refine le_trans (FinDist.prob_mono _ (E₂ := fun w => ∃ f ∈ univ, Q f w) ?_)
    (((draws μ V).prob_biUnion_le _ Q).trans (le_trans ?_ (lemma_4_1_growth hn ha hz hM)))
  · rintro w ⟨f,hf⟩
    let S := success G t (seeds w) (stage w) f
    refine ⟨f,mem_univ _,(range M).filter (fun j => ¬ S j),
      mem_powerset.mpr (filter_subset ..),?_,fun _ h _ => (mem_filter.mp h).2⟩
    have H := card_filter_add_card_filter_not (s := range M) S
    rw [card_range] at H
    change ((range M).filter S).card ≤ _ at hf
    omega
  let c := exp (-(M : ℝ) + a*(Lparam n : ℝ))
  have hq (f) : (draws μ V).prob (Q f) ≤ 2^M*c := by
    apply ((draws μ V).prob_biUnion_le _ (P f)).trans
    have eq : 2^M*c = ∑ _T ∈ (range M).powerset, c := by simp
    rw [eq]
    apply sum_le_sum
    intro T hT
    by_cases he : M ≤ T.card + a*Lparam n
    · have h := pastBound ht hg ha μ rate f T M le_rfl
      rw [inter_eq_right.mpr (mem_powerset.mp hT)] at h
      refine (FinDist.prob_mono _ (fun _ hw => hw.2)).trans (h.trans (exp_le_exp.mpr ?_))
      linarith [show (M : ℝ) ≤ T.card + (a : ℝ)*Lparam n by exact_mod_cast he]
    · simpa [P,he,FinDist.prob] using (exp_pos (-(M : ℝ) + a*(Lparam n : ℝ))).le
  apply (sum_le_sum (s := univ) (fun f _ => hq f)).trans
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hV) _)
    (by unfold c; positivity)


private theorem finalBound (μ : Layer M → FinDist Bool)
    (rate : (μ lastKey).w true = p/8) (f : Fin a → V) (G : SimpleGraph V) (t : ℝ) :
    (draws μ V).prob (fun w => Valid G (seeds w) (lastStage w) f ∧
      Rich G (cells G (stage w M) f) t) ≤ exp (-(a : ℝ)*(p^2*t)/256) := by
  let U := univ.filter fun x : V × Layer M => x.2 ≠ lastKey
  let E := fun (C : Fin a → Finset V) (w : World V M) => cells G (stage w M) f = C
  have dep (C) : EventDepends U (E C) := by
    intro w w' he
    have hst : stage w M = stage w' M := by
      ext x
      have hs := he (x,seedKey) (by simp [U,seedKey,lastKey])
      have hj (j : Fin M) := he (x,stepKey j) (by simp [U,stepKey,lastKey])
      simp [stage,hs,hj]
    unfold E
    rw [hst]
  apply le_trans (b := (draws μ V).prob (fun _ => True) * exp (-(a : ℝ)*(p^2*t)/256))
    _ (mul_le_of_le_one_left (exp_pos _).le ((draws μ V).prob_le_one _))
  apply fiberBound _ _ _ (fun w => cells G (stage w M) f)
  intro C
  by_cases hr : Rich G C t
  · obtain ⟨A,hA,hc⟩ := hr
    simp only [true_and]
    refine (missBound μ lastKey lastKey A hA.2 U (E C) _ (dep C)
      (fun _ hw => hw.2) ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ (FinDist.prob_nonneg _ _))
    · intro e _
      simp [keys,U,Finset.disjoint_insert_left]
    · rintro w ⟨⟨hv,_⟩,rfl⟩ e he hx hy
      obtain ⟨i,j,hij,hl,hm,hr⟩ := hA.1 _ he
      have left : e.1 ∈ lastStage w := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
      have right : e.2 ∈ lastStage w := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩)
      have mid : JoinedIn G (lastStage w) e.1 e.2 := by
        rcases hm with h|h
        · rw [h]; exact .refl
        exact edgeJoin left right h
      exact hv.2.2 hij ((nearJoin hl left subset_union_left).trans
        (mid.trans (nearJoin hr right subset_union_left).symm))
    · rw [rate]
      exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg p)])
  · have hzero (w : World V M) :
        ¬ ((Valid G (seeds w) (lastStage w) f ∧ Rich G (cells G (stage w M) f) t) ∧
          cells G (stage w M) f = C) := fun h => hr (h.2 ▸ h.1.2)
    apply le_trans _ (mul_nonneg (FinDist.prob_nonneg _ _) (exp_pos _).le)
    simp [FinDist.prob,hzero]

private def Seeded (G : SimpleGraph V) (a : ℕ) (S W : Finset V) :=
  ∃ f : Fin a → V, Valid G S W f

private theorem sprinkle (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 0 < t) (hg : IsTough G t) (ha : 2 ≤ a)
    (hz : 2^32*(Lparam n : ℝ) ≤ p^2*t) (hM : (a : ℝ)*(p^2*t)/129 ≤ M)
    (μ : Layer M → FinDist Bool) (last : (μ lastKey).w true = p/8)
    (rate : ∀ k, (a : ℝ)*t/4 * ((μ (stepKey k)).w true * (μ seedKey).w true) = 1) :
    (draws μ V).prob (fun w => Seeded G a (seeds w) (lastStage w)) ≤
      exp (-(a : ℝ)*(p^2*t)/600) := by
  let E := fun (f : Fin a → V) (w : World V M) => Valid G (seeds w) (lastStage w) f ∧
    Rich G (cells G (stage w M) f) t
  let ν := draws μ V
  refine le_trans (ν.prob_mono (E₂ := fun w => (∃ f ∈ univ, E f w) ∨ slow G t a n w) ?_)
    ((ν.prob_union_le _ _).trans ((add_le_add ?_ (clm_th_grow hn hV ht hg ha hz hM μ rate)).trans
      (lemma_4_1_combined hn ha hz)))
  · rintro w ⟨f,hf⟩
    by_cases h : Rich G (cells G (stage w M) f) t
    · exact Or.inl ⟨f,mem_univ _,hf,h⟩
    exact Or.inr (lineage hn hV (seedSub w) (stageMono w)
      (hf.down (seedSub w M) subset_union_left) h)
  · apply (ν.prob_biUnion_le _ E).trans
    apply (sum_le_sum (s := univ) (fun f _ => finalBound μ last f G t)).trans
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hV) _) (exp_pos _).le).trans
        (lemma_4_1_final_hit hn hz)
end Exposure


/- The three states of a vertex are absent, middle only, and seeded. -/
private def stateLaw (hp : 0 < p) (h1 : p ≤ 1) : FinDist (Option Bool) where
  w := fun x => if x = none then 1-p/2 else p/4
  nonneg := by intro x; split <;> linarith
  sum_one := by simp [Fintype.sum_option]; ring

private def status (A B : Prop) : Option Bool :=
  if A then some true else if B then some false else none

private def flagged (P : V → Prop) := univ.filter P

omit [DecidableEq V] in
private theorem memFlag {P : V → Prop} {v : V} : v ∈ flagged P ↔ P v := by simp [flagged]

private theorem stateCoins {J : Type*} [Fintype J] [DecidableEq J]
    (hp : 0 < p) (h1 : p ≤ 1) (μ : J → FinDist Bool)
    (A B : (J → Bool) → Prop) (hab : ∀ w, A w → B w)
    (ha : (FinDist.pi μ).prob A = p/4) (hb : (FinDist.pi μ).prob B = p/2)
    (G : SimpleGraph V) (a : ℕ) :
    (FinDist.pi (fun q : V × J => μ q.2)).prob (fun w => Seeded G a
      (flagged fun x => A (fun j => w (x,j)))
      (flagged fun x => B (fun j => w (x,j)))) =
    (FinDist.pi (fun _ : V => stateLaw hp h1)).prob (fun w => Seeded G a
      (univ.filter fun x => w x = some true) (univ.filter fun x => w x ≠ none)) := by
  let f := fun w => status (A w) (B w)
  have h (y) : (FinDist.pi μ).prob (fun w => f w = y) = (stateLaw hp h1).w y := by
    have ht : (fun w => f w = some true) = A := by ext; simp [f,status]
    have hn : (fun w => f w = none) = fun w => ¬ B w := by
      ext w
      have := hab w
      unfold f status
      split_ifs <;> simp_all
    cases y with
    | none => rw [hn,FinDist.prob_compl,hb]; rfl
    | some b =>
      cases b with
      | true => rw [ht,ha]; rfl
      | false =>
        have H := probSplit (FinDist.pi μ) (fun _ => True) f
        rw [Fintype.sum_option,Fintype.sum_bool] at H
        simp only [true_and,ht,hn,ha,FinDist.prob_compl,hb] at H
        rw [show (FinDist.pi μ).prob (fun _ => True) = 1 by
          simpa [FinDist.prob] using (FinDist.pi μ).sum_one] at H
        change _ = p/4
        linarith
  rw [← coinsLaw μ (stateLaw hp h1) f h]
  congr 1
  funext w
  congr 1
  · ext x
    rw [memFlag,mem_filter]
    simp only [mem_univ,true_and,f,status]
    split_ifs <;> simp_all
  · ext x
    have := hab (fun j => w (x,j))
    rw [memFlag,mem_filter]
    simp only [mem_univ,true_and,f,status]
    split_ifs <;> simp_all

/-- If d is the probability of missing the seed and all additions, the
last independent correction coin leaves mass exactly 1 - p/2 absent. -/
private theorem liftRate {M : ℕ} {q : ℝ} (hp : 0 < p) (h1 : p ≤ 1)
    (hq : 0 ≤ q) (hsmall : (M : ℝ)*q + p/8 ≤ p/4) (hq1 : q ≤ 1) :
    ∃ μ : Layer M → FinDist Bool, (μ seedKey).w true = p/4 ∧
      (μ lastKey).w true = p/8 ∧ (∀ i, (μ (stepKey i)).w true = q) ∧
      (FinDist.pi μ).prob (fun w => ∃ j, w j = true) = p/2 := by
  let d := (1-p/4)*(1-p/8)*(1-q)^M
  have hd : 1-p/2 ≤ d := by
    have hpow : 1-(M : ℝ)*q ≤ (1-q)^M := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -q) (by linarith) M
    have hb : 1-p/4-p/8 ≤ (1-p/4)*(1-p/8) := by nlinarith
    have hm := mul_nonneg (Nat.cast_nonneg M) hq
    have hprod := mul_le_mul hb hpow (by linarith) (mul_nonneg (by linarith) (by linarith))
    unfold d
    linarith [mul_nonneg (show 0 ≤ p/4+p/8 by positivity) hm]
  have hd0 : 0 < d := by linarith
  let r := 1-(1-p/2)/d
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hd0).mpr hd)
  have hr1 : r ≤ 1 := sub_le_self _ (div_nonneg (by linarith) hd0.le)
  let μ : Layer M → FinDist Bool
    | none => FinDist.bernoulli (p/4) (by positivity) (by linarith)
    | some none => FinDist.bernoulli (p/8) (by positivity) (by linarith)
    | some (some none) => FinDist.bernoulli r hr hr1
    | some (some (some _)) => FinDist.bernoulli q hq hq1
  refine ⟨μ,rfl,rfl,fun _ => rfl,?_⟩
  have eq : (fun w : Layer M → Bool => ∃ j, w j = true) =
      fun w => ¬∀ j ∈ (univ : Finset (Layer M)), w j = false := by ext; simp
  rw [eq,FinDist.prob_compl,fixCoins μ _ (fun _ => false)]
  unfold Layer
  rw [Fintype.prod_option,Fintype.prod_option,Fintype.prod_option]
  change 1-((1-p/4)*((1-p/8)*((1-r)*∏ _i : Fin M, (1-q)))) = p/2
  rw [prod_const,card_univ,Fintype.card_fin]
  have he : d*(1-r) = 1-p/2 := by unfold r; rw [sub_sub_cancel,mul_div_cancel₀ _ hd0.ne']
  unfold d at he
  linarith

private def midError (hp : 0 < p) (h1 : p ≤ 1) (G : SimpleGraph V) (a : ℕ) :=
  (FinDist.pi (fun _ : V => stateLaw hp h1)).prob (fun w => Seeded G a
    (univ.filter fun x => w x = some true) (univ.filter fun x => w x ≠ none))

private theorem coupleUpper (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 0 < t) (hg : IsTough G t) (ha : 2 ≤ a) (hp : 0 < p) (h1 : p ≤ 1)
    (hz : 2^32*(Lparam n : ℝ) ≤ p^2*t) :
    midError hp h1 G a ≤ exp (-(a : ℝ)*(p^2*t)/600) := by
  let M := ⌊(a : ℝ)*(p^2*t)/128⌋₊
  let q := 16 / ((a : ℝ)*p*t)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hq : 0 < q := by unfold q; positivity
  have hsmall : (M : ℝ)*q + p/8 ≤ p/4 := by
    have hM : (M : ℝ) ≤ (a : ℝ)*(p^2*t)/128 := Nat.floor_le (by positivity)
    have he : (a : ℝ)*(p^2*t)/128*q = p/8 := by unfold q; field_simp; ring
    linarith [mul_le_mul_of_nonneg_right hM hq.le]
  have hm : (a : ℝ)*(p^2*t)/129 ≤ M := lemma_4_1_M hn ha hz
  have hq1 : q ≤ 1 := by
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hl : (4 : ℝ) ≤ Lparam n := by exact_mod_cast Lparam_ge_four hn
    have hm' : (1 : ℝ) ≤ M := by nlinarith
    nlinarith
  obtain ⟨μ,hs,hl,hq',hmid⟩ := liftRate hp h1 hq.le hsmall hq1
  have hseed : (FinDist.pi μ).prob (fun w => w seedKey = true) = p/4 := by
    simpa [hs] using fixCoins μ {seedKey} (fun _ => true)
  unfold midError
  rw [← stateCoins hp h1 μ (fun w => w seedKey = true) (fun w => ∃ j, w j = true)
    (fun w h => ⟨_,h⟩) hseed hmid G a]
  refine le_trans (FinDist.prob_mono _ ?_) (sprinkle hn hV ht hg ha hz hm μ hl ?_)
  · rintro w ⟨f,hf⟩
    have hseed' : ∀ i, f i ∈ seeds w := by
      intro i
      have h := hf.1 i
      rw [memFlag] at h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    refine ⟨f,hseed',fun i => mem_union_left _ (seedSub w M (hseed' i)),?_⟩
    intro i j hij hj
    apply hf.2.2 hij
    apply hj.mono
    intro x hx
    apply memFlag.mpr
    rcases mem_union.mp hx with hx|hx
    · rcases (mem_filter.mp hx).2 with h|⟨i,_,h⟩
      · exact ⟨seedKey,h⟩
      · exact ⟨stepKey i,h⟩
    · exact ⟨lastKey,(mem_filter.mp hx).2⟩
  · intro i
    rw [hs,hq']
    unfold q
    field_simp
    ring


private def thinCoin (hp : 0 < p) (h1 : p ≤ 1) (i : Fin 3) : FinDist Bool :=
  if i = 0 then FinDist.bernoulli p hp.le h1 else
    FinDist.bernoulli (1/2) (by norm_num) (by norm_num)

private def both (w : Fin 3 → Bool) := w 0 = true ∧ w 1 = true
private def triple (w : Fin 3 → Bool) := both w ∧ w 2 = true

private theorem thinLaw (hp : 0 < p) (h1 : p ≤ 1) (G : SimpleGraph V) (a : ℕ) :
    (FinDist.pi (fun x : V × Fin 3 => thinCoin hp h1 x.2)).prob (fun w => Seeded G a
      (flagged fun x => triple (fun j => w (x,j)))
      (flagged fun x => both (fun j => w (x,j)))) = midError hp h1 G a := by
  apply stateCoins hp h1 _ _ _ (fun _ h => h.1)
  · have h := fixCoins (thinCoin hp h1) {0,1,2} (fun _ => true)
    have he : triple = (fun w : Fin 3 → Bool => ∀ i ∈ ({0,1,2} : Finset (Fin 3)), w i = true) := by
      ext; simp [triple,both,and_assoc]
    rw [he,h,prod_insert (by decide),prod_pair (by decide)]
    norm_num [thinCoin,FinDist.bernoulli,show (2 : Fin 3) ≠ 0 by decide]
    ring
  · have h := fixCoins (thinCoin hp h1) {0,1} (fun _ => true)
    have he : both = (fun w : Fin 3 → Bool => ∀ i ∈ ({0,1} : Finset (Fin 3)), w i = true) := by
      ext; simp [both]
    rw [he,h,prod_pair (by decide)]
    norm_num [thinCoin,FinDist.bernoulli]
    ring

private def CutAt (G : SimpleGraph V) (a : ℕ) (z : ℝ) (W : Finset V) :=
  ∃ X : Finset V, (X.card : ℝ) < z*a/1024 ∧ ∃ f : Fin a → V, Apart G (W \ X) f

/-- In each fibre of the original sample, force one fair flag for each
cut vertex and two for each chosen representative. -/
private theorem thinLower (hp : 0 < p) (h1 : p ≤ 1) (G : SimpleGraph V) (a : ℕ) (z : ℝ) :
    (bernoulliSubsetDist V p hp.le h1).prob (fun ω => CutAt G a z (subsetOfBool ω)) *
      (2 : ℝ)^(-z*a/1024 - 2*a) ≤ midError hp h1 G a := by
  let μ := thinCoin hp h1
  let ν := FinDist.pi (fun x : V × Fin 3 => μ x.2)
  let W := fun (w : V × Fin 3 → Bool) (x : V) => w (x,0)
  let E := fun w : V × Fin 3 → Bool => Seeded G a (flagged fun x => triple (fun j => w (x,j)))
      (flagged fun x => both (fun j => w (x,j)))
  have h0 (b : Bool) : (FinDist.pi μ).prob (fun w => w 0 = b) =
      (FinDist.bernoulli p hp.le h1).w b := by
    simpa [μ,thinCoin] using fixCoins μ {0} (fun _ => b)
  have law := coinsLaw μ (FinDist.bernoulli p hp.le h1) (fun w => w 0) h0
    (fun ω : V → Bool => CutAt G a z (subsetOfBool ω))
  unfold bernoulliSubsetDist
  rw [← law,← thinLaw hp h1 G a]
  change ν.prob (fun w => CutAt G a z (subsetOfBool (W w))) * _ ≤ ν.prob E
  rw [probSplit ν _ W,probSplit ν E W,sum_mul]
  apply sum_le_sum
  intro ω _
  by_cases h : CutAt G a z (subsetOfBool ω)
  · obtain ⟨X,hx,f,hf⟩ := h
    let R := univ.image f
    let T : Finset (V × Fin 3) := (X ×ˢ {1}) ∪ (R ×ˢ {1,2})
    let b := fun q : V × Fin 3 => decide (q.1 ∉ X)
    let D := univ.filter (fun q : V × Fin 3 => q.2 = 0)
    let A := fun w => W w = ω
    let F := fun w : V × Fin 3 → Bool => ∀ q ∈ T, w q = b q
    have hD (q : V × Fin 3) (hq : q ∈ T) : q.2 ≠ 0 := by
      simp only [T,mem_union,mem_product,mem_insert,mem_singleton] at hq
      rcases hq with ⟨_,h⟩|⟨_,h|h⟩ <;> rw [h] <;> decide
    have ha : EventDepends D A := by
      intro w w' he
      have hw : W w = W w' := funext fun x => he (x,0) (by simp [D])
      unfold A
      rw [hw]
    have hF : EventDepends Dᶜ F := by
      intro w w' he
      exact forall_congr' fun q => forall_congr' fun hq => by
        rw [he q (mem_compl.mpr fun h' => hD q hq (mem_filter.mp h').2)]
    have prob : (2 : ℝ)^(-z*a/1024 - 2*a) ≤ ν.prob F := by
      have hc : T.card ≤ X.card + a*2 := by
        have hr : R.card ≤ a := card_image_le.trans (by simp)
        apply (card_union_le ..).trans
        rw [card_product,card_product,card_singleton,card_pair (by decide),mul_one]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
      have he : ν.prob F = (1/2 : ℝ)^T.card := by
        unfold F ν
        rw [fixCoins,← prod_const]
        refine prod_congr rfl ?_
        intro q hq
        simp [μ,thinCoin,hD q hq,FinDist.bernoulli]
        norm_num
      rw [he,one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith [show (T.card : ℝ) ≤ X.card + (a : ℝ)*2 by exact_mod_cast hc]
    refine le_trans (b := ν.prob A * ν.prob F) (mul_le_mul
      (ν.prob_mono fun _ hw => hw.2) prob (by positivity) (ν.prob_nonneg _)) ?_
    unfold ν
    rw [← independentCoins _ D A F ha hF]
    apply FinDist.prob_mono
    rintro w ⟨hw,hw'⟩
    refine ⟨⟨f,?_,?_,?_⟩,hw⟩
    · intro i
      rw [memFlag]
      obtain ⟨hω,hn⟩ := mem_sdiff.mp (hf.1 i)
      have hi : f i ∈ R := mem_image_of_mem _ (mem_univ _)
      have hz : w (f i,0) = true := (congrFun hw (f i)).trans (mem_filter.mp hω).2
      have h1' := hw' (f i,1) (by simp [T,hi])
      have h2' := hw' (f i,2) (by simp [T,hi])
      simp [triple,both,hz,h1',h2',b,hn]
    · intro i
      rw [memFlag]
      obtain ⟨hω,hn⟩ := mem_sdiff.mp (hf.1 i)
      have hi : f i ∈ R := mem_image_of_mem _ (mem_univ _)
      exact ⟨(congrFun hw (f i)).trans (mem_filter.mp hω).2,
        (hw' (f i,1) (by simp [T,hi])).trans (by simp [b,hn])⟩
    · intro i j hij hj
      apply hf.2 hij
      apply hj.mono
      intro x hx'
      rw [memFlag] at hx'
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(congrFun hw x).symm.trans hx'.1⟩,?_⟩
      intro hX
      have he := hw' (x,1) (by simp [T,hX])
      have ht : w (x,1) = true := hx'.2
      simp [ht,b,hX] at he
  · have he (w) : ¬(CutAt G a z (subsetOfBool (W w)) ∧ W w = ω) :=
      fun h' => h (h'.2 ▸ h'.1)
    apply le_trans _ (ν.prob_nonneg _)
    simp [FinDist.prob,he]


/-- Lemma 4.1(1), finite thinning and sprinkling. -/
theorem lemma_4_1_thinning (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 0 < t) (hg : IsTough G t) (hp : 0 < p) (h1 : p ≤ 1)
    (hz : 2^32*(Lparam n : ℝ) ≤ p^2*t) :
    (bernoulliSubsetDist V p hp.le h1).prob (fun ω =>
      ¬ IsTough (induceFinset G (subsetOfBool ω)) (p^2*t/1024)) ≤ (n : ℝ)^(-12 : ℤ) := by
  let ν := bernoulliSubsetDist V p hp.le h1
  let E := fun a ω => CutAt G a (p^2*t) (subsetOfBool ω)
  refine le_trans (ν.prob_mono (E₂ := fun ω => ∃ a ∈ Icc 2 n, E a ω) ?_)
    ((ν.prob_biUnion_le _ E).trans ((sum_le_sum ?_).trans (lemma_4_1_error_sum hn hz).le))
  · intro ω h
    unfold IsTough at h
    push Not at h
    obtain ⟨D,ha,hcut⟩ := h
    obtain ⟨X,_,hx,f,hf⟩ := cutReps G (subsetOfBool ω) D
    have inj : Function.Injective f := by
      intro i j he
      by_contra hn'
      exact hf.2 hn' (he ▸ JoinedIn.refl)
    have hle := (Fintype.card_le_of_injective f inj).trans hV
    rw [Fintype.card_fin] at hle
    exact ⟨_,mem_Icc.mpr ⟨ha,hle⟩,X,by rw [hx]; linarith,f,hf⟩
  · intro a ha
    refine le_trans ?_ (lemma_4_1_conditioning (a := a) hn hz)
    rw [le_div_iff₀ (by positivity)]
    exact (thinLower hp h1 G a _).trans
      (coupleUpper hn hV ht hg (mem_Icc.mp ha).1 hp h1 hz)


/- Exclusive seed colours for Corollary 4.3. -/
private theorem sizeTail (V : Type*) [Fintype V] [DecidableEq V] (hp : 0 < p) (h1 : p ≤ 1) :
    (bernoulliSubsetDist V p hp.le h1).prob
      (fun w => 2*(p*Fintype.card V) ≤ ((subsetOfBool w).card : ℝ)) ≤
        (exp 1 / 4) ^ (p*Fintype.card V) := by
  let m := p*Fintype.card V
  have h := exp_tail_indep_upper (fun _ : V => FinDist.bernoulli p hp.le h1)
    (fun v b => if v ∈ (univ : Finset V) ∧ b = true then 1 else 0)
    (by intros; split <;> simp) (coinMean univ hp.le h1) (2*m)
  rw [card_univ] at h
  refine le_trans (FinDist.prob_mono _ ?_) (h.trans_eq ?_)
  · intro w hw
    rw [coinSum,univ_inter]
    exact hw
  · unfold m
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num),
      ← div_eq_mul_inv,Real.rpow_mul (by norm_num),← Real.exp_mul]
    norm_num

section Colours
variable {r : ℕ}

private def colours (hp : 0 < p) (hrp : (r : ℝ)*p ≤ 1/2) : FinDist (Option (Fin r)) where
  w := fun x => if x = none then 1-r*p else p
  nonneg := by intro x; split <;> linarith
  sum_one := by simp [Fintype.sum_option]

private def seedColour (i : Fin r) (x : Option (Fin r)) := decide (x = some i)
private def coreColour (i : Fin r) (x : Option (Fin r)) := decide (x = none ∨ x = some i)

private def seedClass (i : Fin r) (w : V → Option (Fin r)) :=
  subsetOfBool (fun x => seedColour i (w x))

private def helpers (w : V → Option (Fin r)) := univ.filter (fun x => w x = none)

private theorem colourMarginal {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (f : Ω → Bool) (hp : 0 < p) (h1 : p ≤ 1) (h : μ.prob (fun w => f w = true) = p)
    (b : Bool) : μ.prob (fun w => f w = b) = (FinDist.bernoulli p hp.le h1).w b := by
  cases b
  · have he : (fun w => f w = false) = fun w => ¬ f w = true := by ext; simp
    rw [he,μ.prob_compl,h]
    rfl
  · exact h

private def Projected (G : SimpleGraph V) (p : ℝ) (k : ℕ) (S : Finset V) :=
  (∀ I, IsIndepSet G I → p*k/2 * I.card ≤ ((Gamma G I ∩ S).card : ℝ)) ∧
    ∀ X ⊆ S, ((undominated G univ (S \ X)).card : ℝ) ≤ 4 * X.card / p

private def Suitable (G : SimpleGraph V) (t p : ℝ) (i : Fin r) (w : V → Option (Fin r)) :=
  IsTough (induceFinset G (helpers w ∪ seedClass i w)) (t/4096) ∧
  Projected G p ⌊t⌋₊ (seedClass i w) ∧
  ((seedClass i w).card : ℝ) ≤ 2*(p*Fintype.card V)

private theorem colourError (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 0 < t) (hg : IsTough G t) (hnc : ¬IsCompleteGraph G)
    (ht' : 2^32*(Lparam n : ℝ) ≤ t/4)
    (hp : 0 < p) (hrp : (r : ℝ)*p ≤ 1/2) (hpt : 256*(Lparam n : ℝ) ≤ p*⌊t⌋₊)
    (i : Fin r) :
    (FinDist.pi (fun _ : V => colours hp hrp)).prob (fun w => ¬Suitable G t p i w) ≤
      (n : ℝ)^(-12 : ℤ) + (n : ℝ)^(-20 : ℤ) + (exp 1 / 4) ^ (p*Fintype.card V) := by
  let μ := colours hp hrp
  let ν := FinDist.pi (fun _ : V => μ)
  let q := 1-r*p+p
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := i.isLt; omega)
  have hp1 : p ≤ 1 := by nlinarith
  have hq : 1/2 ≤ q := by unfold q; linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by unfold q; nlinarith
  have seedLaw := colourMarginal μ (seedColour i) hp hp1
    (by simp [μ,FinDist.prob,colours,seedColour])
  have coreLaw := colourMarginal μ (coreColour i) hq0 hq1
    (by simp [μ,FinDist.prob,colours,Fintype.sum_option,coreColour,q])
  let A := fun w : V → Option (Fin r) =>
    ¬IsTough (induceFinset G (helpers w ∪ seedClass i w)) (t/4096)
  let B := fun w : V → Option (Fin r) => ¬Projected G p ⌊t⌋₊ (seedClass i w)
  let C := fun w : V → Option (Fin r) => 2*(p*Fintype.card V) ≤ ((seedClass i w).card : ℝ)
  have hA : ν.prob A ≤ (n : ℝ)^(-12 : ℤ) := by
    have hle : t/4 ≤ q^2*t := by
      have : 1/4 ≤ q^2 := by nlinarith
      nlinarith
    have H := lemma_4_1_thinning hn hV ht hg hq0 hq1 (ht'.trans hle)
    unfold bernoulliSubsetDist at H
    rw [← iidLaw μ _ (coreColour i) coreLaw] at H
    refine le_trans (ν.prob_mono ?_) H
    intro w hw h
    apply hw
    have he : helpers w ∪ seedClass i w = subsetOfBool (fun x => coreColour i (w x)) := by
      ext x
      simp [helpers,seedClass,subsetOfBool,seedColour,coreColour]
    rw [he]
    exact h.mono (by linarith)
  have hB : ν.prob B ≤ (n : ℝ)^(-20 : ℤ) := by
    have hk : 0 < ⌊t⌋₊ := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hpt
      have : (4 : ℝ) ≤ Lparam n := by exact_mod_cast Lparam_ge_four hn
      norm_num at hpt
      linarith
    have H := lemma_4_2_seed_proj hV hk (G := G) (fun I hi =>
      (mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) (Nat.cast_nonneg _)).trans
        (hg.gamma_indep_ge ht.le hnc I hi)) hp hp1 hpt
    unfold bernoulliSubsetDist at H
    rw [← iidLaw μ _ (seedColour i) seedLaw] at H
    exact H
  have hC : ν.prob C ≤ (exp 1 / 4) ^ (p*Fintype.card V) := by
    have H := sizeTail V hp hp1
    unfold bernoulliSubsetDist at H
    rw [← iidLaw μ _ (seedColour i) seedLaw] at H
    exact H
  refine le_trans (ν.prob_mono ?_) ((ν.prob_union_le (fun w => A w ∨ B w) C).trans
    (add_le_add ((ν.prob_union_le A B).trans (add_le_add hA hB)) hC))
  intro w h
  by_contra! h'
  exact h ⟨not_not.mp h'.1.1,not_not.mp h'.1.2,le_of_not_ge h'.2⟩


private theorem colourTrees (ht : 0 < t) (_hp : 0 < p) (hpt : 16384 ≤ p*⌊t⌋₊)
    (hbs : 1+4/p ≤ 2*(t/4096)) (hrs : 8*(r : ℝ) ≤ t/4096) (hne : Nonempty V)
    (w : V → Option (Fin r)) (hw : ∀ i, Suitable G t p i w) :
    ∃ A : Fin r → Finset V, (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, PhysicalTree64 G (A i) ∧ ((A i).card : ℝ) ≤ 6*p*Fintype.card V ∧
        ∀ I, IsIndepSet G I → 2*(I.card : ℝ) ≤ (Gamma G I ∩ A i).card := by
  let S := fun i => seedClass i w
  have dom (i) (I) (hi : IsIndepSet G I) :
      2*(I.card : ℝ) ≤ (Gamma G I ∩ S i).card :=
    (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ p*⌊t⌋₊/2) (Nat.cast_nonneg _)).trans
      ((hw i).2.1.1 I hi)
  have nonempty (i) : (S i).Nonempty := by
    obtain ⟨x⟩ := hne
    have hi : IsIndepSet G {x} := by
      intro u hu v hv hn
      simp only [mem_coe,mem_singleton] at hu hv
      exact (hn (hu.trans hv.symm)).elim
    have hd := dom i _ hi
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hd
    norm_num at hd
  have pair : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j h
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    simp [S,seedClass,subsetOfBool,seedColour] at hx hx'
    exact h (Option.some.inj (hx.symm.trans hx'))
  have dis (i) : Disjoint (helpers w) (S i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    simp [S,seedClass,subsetOfBool,seedColour,helpers] at hx hx'
    simp [hx] at hx'
  have helper (i) (X) (hx : X ⊆ S i) :
      ((undominated G (helpers w) (S i \ X)).card : ℝ) ≤ (4/p)*X.card := by
    have sub : undominated G (helpers w) (S i \ X) ⊆ undominated G univ (S i \ X) :=
      fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    rw [div_mul_eq_mul_div]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans ((hw i).2.1.2 X hx)
  obtain ⟨A,hA,h⟩ := lemma_4_2_disjoint_trees nonempty pair dis (by positivity) hrs
    (fun i => (hw i).1) helper hbs
  refine ⟨A,hA,fun i => ⟨(h i).1,?_,?_⟩⟩
  · have hsize : ((A i).card : ℝ) ≤ 3*(S i).card := by exact_mod_cast (h i).2.2.2
    have h' : ((S i).card : ℝ) ≤ 2*(p*Fintype.card V) := (hw i).2.2
    linarith
  · intro I hi
    exact (dom i I hi).trans (Nat.cast_le.mpr (card_le_card
      (inter_subset_inter (Subset.refl _) (h i).2.1)))

/-- Corollary 4.3, small disjoint trees dominating every independent set. -/
theorem corollary_4_3_disjoint_trees (hV : Fintype.card V ≤ n)
    (hr : 1 ≤ r) (hg : IsTough G t) (hnc : ¬IsCompleteGraph G)
    (ht : 2^50*(r : ℝ)*Lparam n ≤ t) :
    let p₀ := 2^30*(Lparam n : ℝ)/t
    ∃ A : Fin r → Finset V, (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, PhysicalTree64 G (A i) ∧ ((A i).card : ℝ) ≤ 6*p₀*Fintype.card V ∧
        ∀ I, IsIndepSet G I → 2*(I.card : ℝ) ≤ (Gamma G I ∩ A i).card := by
  have hn : 3 ≤ n := by
    have hl : (2 : ℝ) ≤ Lparam n := by
      exact_mod_cast (show 2 ≤ Lparam n by unfold Lparam; omega)
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have ht' : 1 ≤ t := by nlinarith
    have hc := hg.card_ge (by linarith) hnc
    exact (show 3 ≤ Fintype.card V by exact_mod_cast
      (show (3 : ℝ) ≤ Fintype.card V by linarith)).trans hV
  let p := 2^30*(Lparam n : ℝ)/t
  have hl : (4 : ℝ) ≤ Lparam n := by exact_mod_cast Lparam_ge_four hn
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have htL : 2^50*(Lparam n : ℝ) ≤ t := by nlinarith
  have htr : 2^50*(r : ℝ) ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have hp : 0 < p := div_pos (by linarith) ht0
  have hpt : p*t = 2^30*Lparam n := div_mul_cancel₀ _ ht0.ne'
  have hrp : (r : ℝ)*p ≤ 1/2 := by
    unfold p
    rw [← mul_div_assoc,div_le_iff₀ ht0]
    linarith
  have hp1 : p ≤ 1 := by nlinarith
  have hf := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one t).le hp.le
  have hpt' : 256*(Lparam n : ℝ) ≤ p*⌊t⌋₊ := by linarith
  have hN := hg.card_ge ht0.le hnc
  have hnr : (r : ℝ) ≤ n := by
    linarith [show (Fintype.card V : ℝ) ≤ n by exact_mod_cast hV]
  have hμ : 2^30*(Lparam n : ℝ) ≤ p*Fintype.card V := by
    rw [← hpt]
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  let ν := FinDist.pi (fun _ : V => colours hp hrp)
  let E := fun i w => ¬Suitable G t p (r := r) i w
  have hprob : ν.prob (fun w => ∃ i ∈ univ, E i w) < 1 := by
    refine lt_of_le_of_lt ((ν.prob_biUnion_le _ E).trans
      (sum_le_sum (fun i _ => colourError hn hV ht0 hg hnc (by linarith) hp hrp hpt' i))) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact lemma_4_3_error hn hnr hμ
  obtain ⟨w,_,hw⟩ := ν.exists_of_prob_lt_one hprob
  have hbs : 1+4/p ≤ 2*(t/4096) := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    linarith
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show 0 < (Fintype.card V : ℝ) by linarith))
  exact colourTrees (p := p) ht0 hp (by linarith) hbs (by linarith) hne w
    (fun i => by_contra fun h => hw ⟨i,mem_univ _,h⟩)

end Colours
end
end PolylogToughness

