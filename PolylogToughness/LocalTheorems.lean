module

public import PolylogToughness.Thinning
public import PolylogToughness.SwitchAndJoining
public import PolylogToughness.OrdinaryLinkage

@[expose] public section

/-! # Bounded indegree, coloured seeds and local switch lists -/
namespace PolylogToughness
open Finset SimpleGraph Real
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {n t m b Λ : ℕ}

omit [Fintype V] in
private theorem maxIndependent (G : SimpleGraph V) (R : Finset V) :
    ∃ I ⊆ R, IsIndepSet G I ∧ ∀ J ⊆ R, IsIndepSet G J → J.card ≤ I.card := by
  obtain ⟨I,hI,hmi⟩ := exists_max_image (R.powerset.filter (IsIndepSet G)) card
    ⟨∅, by simp [IsIndepSet, SimpleGraph.IsIndepSet]⟩
  obtain ⟨hi,hind⟩ := mem_filter.mp hI
  exact ⟨I,mem_powerset.mp hi,hind,fun J hJ hj =>
    hmi J (mem_filter.mpr ⟨mem_powerset.mpr hJ,hj⟩)⟩

private theorem sparseShore (hG : IsTough G t) (hnc : ¬ IsCompleteGraph G)
    (ht : 8 ≤ t) (D W : Finset V)
    (hD : ∀ x ∈ D, (openNbr G x \ W).card < t/8) : D.card ≤ 2 * W.card := by
  let R := D \ W
  obtain ⟨I,hir,hind,hmi⟩ := maxIndependent G R
  have bound : (Gamma G I \ W).card ≤ I.card * (t/8-1) := by
    have sub : Gamma G I \ W ⊆ I.biUnion fun x => openNbr G x \ W := by
      intro y hy
      obtain ⟨h,hw⟩ := mem_sdiff.mp hy
      obtain ⟨x,hx,ha⟩ := (mem_filter.mp h).2
      exact mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hw⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    simpa using sum_le_sum (s := I) (fun x hx =>
      Nat.le_sub_one_of_lt (hD x (mem_sdiff.mp (hir hx)).1))
  have hsub : R ⊆ I ∪ (Gamma G I \ W) := by
    intro y hy
    by_cases h : y ∈ I
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_sdiff.mpr ⟨?_,(mem_sdiff.mp hy).2⟩)
    by_contra hno
    have hn (x) (hx : x ∈ I) : ¬ G.Adj x y := fun ha =>
      hno (mem_filter.mpr ⟨mem_univ _,x,hx,ha⟩)
    have H := hmi (insert y I) (insert_subset hy hir) (by
      intro u hu v hv huv ha
      rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
      · exact huv rfl
      · exact hn _ hv' ha.symm
      · exact hn _ hu' ha
      · exact hind hu' hv' huv ha)
    rw [card_insert_of_notMem h] at H
    omega
  have hg : t * I.card ≤ (Gamma G I).card := by
    exact_mod_cast hG.gamma_indep_ge (by positivity) hnc I hind
  have hi : I.card * (t/8-1) + I.card ≤ I.card * (t/8) := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      (show I.card * ((t/8-1)+1) ≤ I.card * (t/8) by rw [Nat.sub_add_cancel (by omega)])
  have hh : 2 * (I.card * (t/8)) ≤ t * I.card := by
    rw [← mul_assoc, mul_comm 2, mul_assoc, mul_comm t]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr := (card_le_card hsub).trans (card_union_le _ _)
  have := card_le_card (inter_subset_right (s₁ := Gamma G I) (s₂ := W))
  have := card_sdiff_add_card_inter (Gamma G I) W
  have := card_sdiff_add_card_inter D W
  have := card_le_card (inter_subset_right (s₁ := D) (s₂ := W))
  unfold R at hr
  omega

/-- The row and column conditions on a system of arrows. -/
structure LocalArrows (G : SimpleGraph V) (t : ℕ) (A : V → Finset V) : Prop where
  adj : ∀ x, A x ⊆ openNbr G x
  outdeg : ∀ x, (A x).card = t/8
  indeg : ∀ y, (univ.filter fun x => y ∈ A x).card ≤ t

private theorem arrowCut (hG : IsTough G t) (hnc : ¬ IsCompleteGraph G)
    (ht : 8 ≤ t) (X W : Finset V) :
    ∑ _x ∈ X, t/8 ≤
      (∑ x ∈ X, ∑ y ∈ univ \ W, if G.Adj x y then 1 else 0) + ∑ _y ∈ W, t := by
  let D := X.filter fun x => (openNbr G x \ W).card < t/8
  have hd := sparseShore hG hnc ht D W (fun _ h => (mem_filter.mp h).2)
  rw [← sum_sdiff (show D ⊆ X from filter_subset ..)]
  apply Nat.add_le_add
  · refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (sdiff_subset (s := X) (t := D)))
    intro x hx
    rw [sum_boole, Nat.cast_id]
    have he : ((univ \ W).filter fun y => G.Adj x y) = openNbr G x \ W := by
      ext; simp [openNbr,and_comm]
    rw [he]
    exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  · simp only [sum_const,smul_eq_mul]
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Lemma 7.1(1). Each selected edge carries one unit of integral flow. -/
theorem lemma_7_1_arrows (hG : IsTough G t) (hnc : ¬ IsCompleteGraph G) :
    ∃ A : V → Finset V, LocalArrows G t A := by
  by_cases ht : 8 ≤ t
  · obtain ⟨g,hg,ho,hi⟩ := (bipartite_flow_iff (fun _ : V => t/8)
      (fun x y => if G.Adj x y then 1 else 0) (fun _ : V => t)).mpr (arrowCut hG hnc ht)
    have he (x y) : (if 0 < g x y then 1 else 0) = g x y := by
      have := hg x y
      split_ifs at * <;> omega
    refine ⟨fun x => univ.filter fun y => 0 < g x y, ?_,?_,?_⟩
    · intro x y hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra h
      have := hg x y
      rw [if_neg h] at this
      exact (mem_filter.mp hy).2.not_ge this
    · intro x
      rw [← ho x, ← Nat.cast_id ((univ.filter fun y => 0 < g x y).card), ← sum_boole]
      exact sum_congr rfl fun y _ => he x y
    · intro y
      simp only [mem_filter,mem_univ,true_and]
      refine le_trans (le_of_eq ?_) (hi y)
      rw [← Nat.cast_id ((univ.filter fun x => 0 < g x y).card), ← sum_boole]
      exact sum_congr rfl fun x _ => he x y
  · exact ⟨fun _ => ∅,fun _ => empty_subset _,by intro; simp; omega,by simp⟩

private theorem localScale (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t) :
    2^158 * (Lparam n : ℝ) * Aparam n ≤ t ∧ 2^158 * (Lparam n : ℝ) ≤ t ∧
    2^158 ≤ (t : ℝ) ∧ 4 ≤ (local_m1 t : ℝ) := by
  have h : 2^158 * (Lparam n : ℝ) * Aparam n ≤ t := by exact_mod_cast ht
  have h' := (Nat.mul_le_mul_left (2^158 * Lparam n)
    (show 1 ≤ Aparam n by have := Aparam_ge_three hn; omega))
  rw [mul_one] at h'
  have h'' : 2^158 * (Lparam n : ℝ) ≤ t := by exact_mod_cast h'.trans ht
  have hl : (4 : ℝ) ≤ Lparam n := by exact_mod_cast Lparam_ge_four hn
  have hf := lemma_7_1_floor hn h
  norm_num at hf
  exact ⟨h,h'',by linarith,by linarith⟩

private theorem countLoads {I J : Type*} (X : Finset I) (Y : Finset J)
    (R : I → J → Prop) [∀ i j, Decidable (R i j)] {l u : ℝ}
    (h : ∀ x ∈ X, l ≤ (Y.filter (R x)).card)
    (k : ∀ y ∈ Y, ((X.filter fun x => R x y).card : ℝ) ≤ u) :
    l * X.card ≤ u * Y.card := by
  have he : (∑ x ∈ X, (Y.filter (R x)).card) = ∑ y ∈ Y, (X.filter fun x => R x y).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have he' := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  push_cast at he'
  simpa [mul_comm] using (sum_le_sum h).trans (he'.le.trans (sum_le_sum k))

private theorem colourTail {r : ℕ} [NeZero r] (D : Finset V) (i : Fin r)
    (hm : (m : ℝ) / 2 ≤ D.card) :
    (FinDist.pi fun _ : V => FinDist.uniform (Fin r)).prob (fun c =>
      ((D.filter fun y => c y = i).card : ℝ) < m / (4 * (r : ℝ))) ≤
        exp (-(m : ℝ) / (16 * r)) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  let X := fun (y : V) (j : Fin r) => if y ∈ D ∧ j = i then (1 : ℝ) else 0
  have hμ : ∑ y, (FinDist.uniform (Fin r)).expect (X y) = (D.card : ℝ) / r := by
    simp [X,FinDist.uniform,FinDist.expect,ite_and,div_eq_mul_inv]
  have H := exp_tail_indep_lower (fun _ : V => FinDist.uniform (Fin r)) X
    (by intros; unfold X; split <;> simp) hμ
  refine le_trans (FinDist.prob_mono _ ?_) ((H.1.trans H.2).trans (exp_le_exp.mpr ?_))
  · intro c hc
    have he : (univ.filter fun y => y ∈ D ∧ c y = i) = D.filter fun y => c y = i := by
      ext; simp
    unfold X
    rw [sum_boole, he]
    refine hc.le.trans ?_
    field_simp
    linarith
  · field_simp
    linarith

private theorem colourLLL (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    {A : V → Finset V} (ha : LocalArrows G t A)
    (D : V → Finset V) (hd : ∀ x, D x ⊆ A x)
    (hl : ∀ x, (local_m1 t : ℝ) / 2 ≤ (D x).card) :
    ∃ c : V → Fin (local_r n), ∀ x i,
      (local_m1 t : ℝ) / (4 * local_r n) ≤ ((D x).filter fun y => c y = i).card := by
  let r := local_r n
  have hr : 0 < r := by unfold r local_r; omega
  let : NeZero r := ⟨hr.ne'⟩
  let E := fun (j : V × Fin r) (c : V → Fin r) =>
    (((D j.1).filter fun y => c y = j.2).card : ℝ) < (local_m1 t : ℝ) / (4 * r)
  let deps := fun j : V × Fin r => D j.1
  let d := t^2*r
  have ht' := localScale hn ht
  have ht0 : 0 < t := by by_contra! h; have := ht'.2.2.1; norm_num [Nat.eq_zero_of_le_zero h] at this
  have hne (j) : deps j ≠ ∅ := by
    intro h
    have h' := hl j.1
    change D j.1 = ∅ at h
    rw [h,card_empty,Nat.cast_zero] at h'
    linarith [ht'.2.2.2]
  have hdep (j) : EventDepends (deps j) (E j) := by
    intro c c' he
    unfold E
    rw [filter_congr (s := D j.1) (p := fun y => c y = j.2)
      (q := fun y => c' y = j.2) (fun y hy => by rw [he y hy])]
  have hdeg (j) : (depNeighbors deps j).card ≤ d := by
    let F := fun y => (univ.filter fun x => y ∈ A x) ×ˢ (univ : Finset (Fin r))
    have sub : depNeighbors deps j ⊆ (D j.1).biUnion F := by
      intro k hk
      obtain ⟨y,hy,hk'⟩ := not_disjoint_iff.mp (mem_filter.mp hk).2.2
      exact mem_biUnion.mpr ⟨y,hy,mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hd k.1 hk'⟩,mem_univ _⟩⟩
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ F (t*r) ?_).trans ?_)
    · intro y _
      rw [show F y = _ from rfl,card_product,card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (ha.indeg y)
    · unfold d
      rw [sq,mul_assoc]
      exact Nat.mul_le_mul_right _ ((card_le_card (hd _)).trans
        ((ha.outdeg _).le.trans (Nat.div_le_self ..)))
  have hp (j) : (FinDist.pi fun _ : V => FinDist.uniform (Fin r)).prob (E j)
      ≤ 1 / (4 * ((d : ℝ) + 1)) := by
    refine (colourTail _ _ (hl j.1)).trans ?_
    rw [neg_div,exp_neg,one_div,inv_le_inv₀ (by positivity) (by positivity),
      ← log_le_iff_le_exp (by positivity)]
    unfold d r
    push_cast
    exact (lemma_7_1_lll hn ht'.1).le
  obtain ⟨c,_,hc⟩ := FinDist.exists_of_prob_pos _ (lovasz_local_lemma_symm
    (fun _ : V => FinDist.uniform (Fin r)) E deps hne hdep d
    (show 0 < d by unfold d; positivity) hdeg hp)
  exact ⟨c,fun x i => le_of_not_gt (hc (x,i))⟩

/-- The three tests in Lemma 7.1(2). The two finsets encode the
neighbourhoods of the two endpoints in the graph. -/
structure LocalSample (G : SimpleGraph V) (t : ℕ) (A : V → Finset V)
    (N₁ N₂ B S Y : Finset V) : Prop where
  disj : Disjoint B S
  away : Disjoint (B ∪ S) Y
  core : ∀ U, B ⊆ U → IsTough (induceFinset G U) ((2 : ℝ)^(-70 : ℤ)*t)
  arrows : ∀ x, local_m1 t ≤ (A x ∩ S).card
  expand : ∀ I, IsIndepSet G I → (2 : ℝ)^(-25 : ℤ)*t*I.card ≤ (Gamma G I ∩ Y).card
  ends : ∃ u ∈ N₁ ∩ S, ∃ v ∈ N₂ ∩ S, u ≠ v
  size : Fintype.card V ≤ 2 * (univ \ (B ∪ S ∪ Y)).card

def localLeft (n : ℕ) : Fin (local_r n) := ⟨256 * Lparam n, by unfold local_r; omega⟩
def localRight (n : ℕ) : Fin (local_r n) := ⟨256 * Lparam n + 1, by unfold local_r; omega⟩

structure LocalColours (n t : ℕ) (A : V → Finset V) (S : Finset V) (u v : V)
    (C : Fin (local_r n) → Finset V) : Prop where
  cover : univ.biUnion C = S
  disj : Pairwise fun i j => Disjoint (C i) (C j)
  ne : ∀ i, (C i).Nonempty
  left : u ∈ C (localLeft n)
  right : v ∈ C (localRight n)
  hits : ∀ x i, (local_m1 t : ℝ) / (4 * local_r n) ≤ (A x ∩ (C i \ {u,v})).card

variable {A : V → Finset V} {N₁ N₂ B S Y : Finset V} {u v : V}

private theorem localColouring (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (hs : ∀ x, local_m1 t ≤ (A x ∩ S).card)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ C, LocalColours n t A S u v C := by
  let D := fun x => (A x ∩ S) \ {u,v}
  have hl (x) : (local_m1 t : ℝ) / 2 ≤ (D x).card := by
    have hm : 4 ≤ local_m1 t := by exact_mod_cast (localScale hn ht).2.2.2
    rw [div_le_iff₀ (by norm_num)]
    norm_cast
    unfold D
    have := le_card_sdiff ({u,v} : Finset V) (A x ∩ S)
    have := card_insert_le u ({v} : Finset V)
    have := card_singleton v
    have := hs x
    omega
  obtain ⟨c,hc⟩ := colourLLL hn ht ha D (fun _ => sdiff_subset.trans inter_subset_left) hl
  let f := fun x => if x = u then localLeft n else if x = v then localRight n else c x
  let C := fun i => S.filter fun x => f x = i
  have hits (x i) : (local_m1 t : ℝ) / (4 * local_r n) ≤ (A x ∩ (C i \ {u,v})).card := by
    refine (hc x i).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro y hy
    simp only [D,mem_filter,mem_sdiff,mem_inter,mem_insert,mem_singleton,not_or] at hy
    obtain ⟨⟨⟨ha',hs'⟩,hyu,hyv⟩,he⟩ := hy
    simp [C,f,hyu,hyv,ha',hs',he]
  refine ⟨C,?_,?_,?_,by simp [C,f,hu],by simp [C,f,hne.symm,hv],hits⟩
  · ext; simp [C]
  · intro i j hij
    exact disjoint_left.mpr fun _ h k => hij ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  · intro i
    have hr : 0 < local_r n := by unfold local_r; omega
    have hm := (localScale hn ht).2.2.2
    have hm' : 0 < (local_m1 t : ℝ) := by linarith
    have hp := lt_of_lt_of_le (by positivity) (hits u i)
    exact (card_pos.mp (Nat.cast_pos.mp hp)).mono (inter_subset_right.trans sdiff_subset)

private theorem colourCapacity (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (X W : Finset V)
    (h : ∀ x ∈ X, (local_m1 t : ℝ) / (4 * local_r n) ≤ (A x ∩ W).card) :
    (X.card : ℝ) ≤ 2^31 * (local_r n : ℝ) * W.card := by
  have hm := (localScale hn ht).2.2.2
  have hm' : 0 < (local_m1 t : ℝ) := by linarith
  have hr : 0 < local_r n := by unfold local_r; omega
  have H := countLoads X W (fun x y => y ∈ A x)
    (l := (local_m1 t : ℝ) / (4 * local_r n)) (u := t)
    (fun x hx => (h x hx).trans (Nat.cast_le.mpr (card_le_card fun y hy =>
      mem_filter.mpr ⟨(mem_inter.mp hy).2,(mem_inter.mp hy).1⟩)))
    (fun y _ => Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ (subset_univ X))).trans
      (ha.indeg y)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (lemma_7_1_helper hn (localScale hn ht).1) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (X.card : ℝ)]
  exact H

/-- Lemma 7.1(3). The colouring is fixed before choosing the extra seeds. -/
theorem lemma_7_1_colored_trees (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (hs : LocalSample G t A N₁ N₂ B S Y)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ∃ C, LocalColours n t A S u v C ∧
    ∀ U : Fin (local_r n) → Finset V, (Pairwise fun i j => Disjoint (U i) (U j)) →
      (∀ i, U i ⊆ univ \ (B ∪ S ∪ Y)) →
      ∃ T : Fin (local_r n) → Finset V, (Pairwise fun i j => Disjoint (T i) (T j)) ∧
        ∀ i, PhysicalTree64 G (T i) ∧ C i ∪ U i ⊆ T i ∧ T i ⊆ (C i ∪ U i) ∪ B ∧
          Disjoint (T i) Y := by
  obtain ⟨C,hc⟩ := localColouring hn ht ha hs.arrows hu hv hne
  refine ⟨C,hc,?_⟩
  intro U hp hU
  let R := fun i => C i ∪ U i
  have sub (i) : C i ⊆ S := by
    rw [← hc.cover]
    exact subset_biUnion_of_mem C (mem_univ i)
  have away (i) : Disjoint (B ∪ S) (U i) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (hU i k)).2 (mem_union_left _ h)
  have pair : Pairwise fun i j => Disjoint (R i) (R j) := by
    intro i j hij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hc.disj hij,
      (away j).mono_left ((sub i).trans subset_union_right)⟩,
      disjoint_union_right.mpr ⟨(away i).symm.mono_right ((sub j).trans subset_union_right),hp hij⟩⟩
  have dis (i) : Disjoint B (R i) :=
    disjoint_union_right.mpr ⟨hs.disj.mono_right (sub i),(away i).mono_left subset_union_left⟩
  have helper (i) (X) (_hx : X ⊆ R i) :
      ((undominated G B (R i \ X)).card : ℝ) ≤ 2^31*(local_r n : ℝ)*X.card := by
    apply colourCapacity hn ht ha
    intro x hx
    refine (hc.hits x i).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro y hy
    obtain ⟨hy',hcy⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨hy',?_⟩
    by_contra h
    have hmem := mem_inter.mpr ⟨ha.adj x hy',
      mem_sdiff.mpr ⟨show y ∈ R i from mem_union_left _ (mem_sdiff.mp hcy).1,h⟩⟩
    rw [(mem_filter.mp hx).2] at hmem
    exact notMem_empty _ hmem
  obtain ⟨_,_,hb,hr⟩ := lemma_7_1_scales hn (localScale hn ht).1
  have ht0 : (0 : ℝ) < t := by linarith [(localScale hn ht).2.2.1]
  obtain ⟨T,hT,h⟩ := lemma_4_2_disjoint_trees
    (fun i => (hc.ne i).mono (show C i ⊆ R i from subset_union_left)) pair dis
    (by positivity) hr (fun _ => hs.core _ subset_union_left) helper (by rwa [← mul_assoc])
  refine ⟨T,hT,fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1,?_⟩⟩
  have huy : Disjoint (U i) Y := Finset.disjoint_left.mpr fun _ hu hy =>
    (mem_sdiff.mp (hU i hu)).2 (mem_union_right _ hy)
  exact (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hs.away.mono_left ((sub i).trans subset_union_right),huy⟩,
    hs.away.mono_left subset_union_left⟩).mono_left (h i).2.2.1

/- Product events and the seed test, adapted from the thinning argument to
allow the coordinate set to be smaller than the graph's vertex set. -/
section Sampling
variable {p z : ℝ}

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
variable {W : Type*} [Fintype W] [DecidableEq W]
private def SeedTest (N : Finset V → Finset W) (p t : ℝ) (S : Finset W) : Prop :=
  ∀ J : Finset V, t * J.card ≤ (N J).card →
    p * (N J).card / 2 ≤ ((N J ∩ S).card : ℝ)

omit [DecidableEq V] in
private theorem seedTestProbLarge (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (N : Finset V → Finset W) (h0 : N ∅ = ∅) (hp : 0 < p) (h1 : p ≤ 1) {t : ℝ} (hpt : 256 * (Lparam n : ℝ) ≤ p*t) :
    (bernoulliSubsetDist W p hp.le h1).prob
      (fun ω => ¬ SeedTest N p t (subsetOfBool ω)) ≤ (n : ℝ) ^ (-20 : ℤ) := by
  let μ := bernoulliSubsetDist W p hp.le h1
  let E := fun (J : Finset V) (ω : W → Bool) =>
    t * J.card ≤ (N J).card ∧
    ((N J ∩ subsetOfBool ω).card : ℝ) < p * (N J).card / 2
  have bound (J : Finset V) : μ.prob (E J) ≤ exp (J.card * (-(p*t)/8)) := by
    by_cases h : t * J.card ≤ (N J).card
    · let A := N J
      have H := exp_tail_indep_lower (fun _ : W => FinDist.bernoulli p hp.le h1)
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
      simp [h0] at hb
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

abbrev Eligible (D : Finset V) := {x : V // x ∉ D}

private def restrictTo (D X : Finset V) : Finset (Eligible D) :=
  univ.filter fun x => x.val ∈ X

private def liftSet {D : Finset V} (X : Finset (Eligible D)) := X.image Subtype.val

variable {D : Finset V}

private theorem restrictedCard (D X : Finset V) :
    X.card ≤ (restrictTo D X).card + D.card := by
  have h : X \ D ⊆ liftSet (restrictTo D X) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    exact mem_image.mpr ⟨⟨x,hb⟩,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have := (card_le_card h).trans card_image_le
  have := le_card_sdiff D X
  omega

private theorem interLift (X : Finset V) (R : Finset (Eligible D)) :
    (restrictTo D X ∩ R).card = (X ∩ liftSet R).card := by
  have he : X ∩ liftSet R = liftSet (restrictTo D X ∩ R) := by
    ext x
    simp only [mem_inter,liftSet,mem_image,restrictTo,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hx,y,hy,rfl⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    · rintro ⟨y,⟨hx,hy⟩,rfl⟩
      exact ⟨hx,y,hy,rfl⟩
  rw [he,liftSet,card_image_of_injective _ Subtype.val_injective]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private theorem transportTough {H : SimpleGraph W} (e : G ≃g H) (h : IsTough G z) :
    IsTough H z := by
  intro S hc
  let T := S.image e.symm
  have hm (x : V) : x ∉ T ↔ e x ∉ S := by
    simp [T,show ∀ y, e.symm y = x ↔ y = e x from fun y => e.toEquiv.symm_apply_eq]
  let f : deleteVerts G T ≃g deleteVerts H S :=
    { toFun := fun x => ⟨e x,(hm _).mp x.2⟩
      invFun := fun y => ⟨e.symm y,(hm _).mpr (by simpa using y.property)⟩
      left_inv := by intro; ext; simp
      right_inv := by intro; ext; simp
      map_rel_iff' := e.map_rel_iff }
  have he : numComponents (deleteVerts G T) = numComponents (deleteVerts H S) :=
    Nat.card_congr f.connectedComponentEquiv
  rw [← he] at hc ⊢
  exact (h T hc).trans (Nat.cast_le.mpr card_image_le)

omit [Fintype V] in
private theorem liftTough (R : Finset (Eligible D))
    (h : IsTough (induceFinset (deleteVerts G D) R) z) :
    IsTough (induceFinset G (liftSet R)) z := by
  let f : R → liftSet R := fun x => ⟨x.val.val,mem_image_of_mem _ x.property⟩
  have hb : Function.Bijective f := by
    constructor
    · exact fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : liftSet R => z.val) he))
    · rintro ⟨x,hx⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact ⟨⟨y,hy⟩,rfl⟩
  exact transportTough { toEquiv := Equiv.ofBijective f hb, map_rel_iff' := Iff.rfl } h

private theorem sampleExpand (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (hG : IsTough G z) (hnc : ¬ IsCompleteGraph G) (hz : 0 ≤ z)
    (hd : (D.card : ℝ) ≤ z/2) (hp : 0 < p) (hp1 : p ≤ 1)
    (hs : 256 * (Lparam n : ℝ) ≤ p*(z/2)) :
    (bernoulliSubsetDist (Eligible D) p hp.le hp1).prob
      (fun ω => ¬ ∀ I, IsIndepSet G I →
        p*z/4 * I.card ≤ (Gamma G I ∩ liftSet (subsetOfBool ω)).card) ≤
      (n : ℝ)^(-20 : ℤ) := by
  let N := fun I => restrictTo D (Gamma G I)
  refine le_trans (FinDist.prob_mono _ ?_)
    (seedTestProbLarge hn hV N (by ext; simp [N,restrictTo,Gamma]) hp hp1 hs)
  intro ω hbad H
  apply hbad
  intro I hi
  by_cases he : I = ∅
  · simp [he]
  have hI : (1 : ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hb : ((Gamma G I).card : ℝ) ≤ (N I).card + (D.card : ℝ) := by
    exact_mod_cast restrictedCard D (Gamma G I)
  have hh : z / 2 * I.card ≤ (N I).card := by
    nlinarith [hG.gamma_indep_ge hz hnc I hi]
  have h := H I hh
  unfold N at h
  rw [interLift] at h
  unfold N at hh
  linarith [mul_le_mul_of_nonneg_left hh hp.le]

private theorem lowerSample (X : Finset V) (hp : 0 < p) (hp1 : p ≤ 1)
    {a e : ℝ} (ha : 2*a ≤ p*(restrictTo D X).card)
    (he : 8*e ≤ p*(restrictTo D X).card) :
    (bernoulliSubsetDist (Eligible D) p hp.le hp1).prob
      (fun ω => ((X ∩ liftSet (subsetOfBool ω)).card : ℝ) < a) ≤ exp (-e) := by
  let R := restrictTo D X
  have H := exp_tail_indep_lower (fun _ : Eligible D => FinDist.bernoulli p hp.le hp1)
    (fun v b => if v ∈ R ∧ b = true then 1 else 0)
    (by intros; split <;> simp) (coinMean R hp.le hp1)
  refine le_trans (FinDist.prob_mono _ ?_) ((H.1.trans H.2).trans (exp_le_exp.mpr ?_))
  · intro ω hω
    rw [coinSum,interLift]
    unfold R
    linarith
  · unfold R; linarith

def localRate : ℝ := (2 : ℝ)^(-22 : ℤ)

def localCoin : FinDist (Option (Fin 3)) where
  w := fun x => if x = none then 1-3*localRate else localRate
  nonneg := by intro; split <;> norm_num [localRate]
  sum_one := by simp [Fintype.sum_option]

def localLaw (D : Finset V) := FinDist.pi (fun _ : Eligible D => localCoin)

def localClass (i : Fin 3) (ω : Eligible D → Option (Fin 3)) :=
  liftSet (subsetOfBool (fun x => decide (ω x = some i)))

private theorem marginal (i : Fin 3) (E : Finset V → Prop) :
    (localLaw D).prob (fun ω => E (localClass i ω)) =
      (bernoulliSubsetDist (Eligible D) localRate (by norm_num [localRate])
        (by norm_num [localRate])).prob (fun ω => E (liftSet (subsetOfBool ω))) := by
  refine iidLaw localCoin _ (fun x => decide (x = some i)) ?_
    (fun ω => E (liftSet (subsetOfBool ω)))
  intro b
  have h : localCoin.prob (fun x => decide (x = some i) = true) = localRate := by
    simp [FinDist.prob,localCoin]
  cases b
  · have he : (fun x => decide (x = some i) = false) =
        fun x => ¬ decide (x = some i) = true := by ext; simp
    rw [he,FinDist.prob_compl,h]
    rfl
  · exact h

private theorem probAnd {Ω : Type*} [Fintype Ω] {μ : FinDist Ω}
    {E F : Ω → Prop} {a b : ℝ} (h : μ.prob (fun ω => ¬ E ω) ≤ a)
    (k : μ.prob (fun ω => ¬ F ω) ≤ b) :
    μ.prob (fun ω => ¬ (E ω ∧ F ω)) ≤ a+b :=
  (μ.prob_mono fun _ he => not_and_or.mp he).trans
    ((μ.prob_union_le _ _).trans (add_le_add h k))

private theorem probAllBound {Ω I : Type*} [Fintype Ω] [Fintype I] (μ : FinDist Ω)
    (E : I → Ω → Prop) {a : ℝ} (h : ∀ i, μ.prob (fun ω => ¬ E i ω) ≤ a) :
    μ.prob (fun ω => ¬ ∀ i, E i ω) ≤ Fintype.card I * a := by
  refine le_trans (μ.prob_mono ?_) ((μ.prob_biUnion_le univ
    (fun i ω => ¬ E i ω)).trans ?_)
  · intro ω he
    obtain ⟨i,hi⟩ := not_forall.mp he
    exact ⟨i,mem_univ _,hi⟩
  · simpa using sum_le_sum (s := univ) (fun i _ => h i)

private theorem coinSize (W : Type*) [Fintype W] [DecidableEq W]
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliSubsetDist W p hp hp1).expect
      (fun ω => ((subsetOfBool ω).card : ℝ)) = Fintype.card W * p := by
  let μ := bernoulliSubsetDist W p hp hp1
  have he (x : W) : μ.prob (fun ω => ω x = true) = p := by
    have h := probAll (fun _ : W => FinDist.bernoulli p hp hp1)
      (fun y a => y = x → a = true)
    have h' (y : W) : (FinDist.bernoulli p hp hp1).prob
        (fun a => y = x → a = true) = if y = x then p else 1 := by
      by_cases h : y = x <;> simp [h,FinDist.prob,FinDist.bernoulli]
    simpa [h',μ,bernoulliSubsetDist] using h
  calc
    _ = ∑ x, μ.prob (fun ω => ω x = true) := by
      unfold FinDist.expect FinDist.prob
      rw [sum_comm (s := (univ : Finset W))]
      apply sum_congr rfl
      intro ω _
      simp [subsetOfBool,μ,← sum_filter,mul_comm]
    _ = _ := by simp [he]

private theorem smallClass (i : Fin 3) (hV : 0 < Fintype.card V) :
    (localLaw D).prob (fun ω => ¬ ((localClass i ω).card : ℝ) <
      Fintype.card V / 6) ≤ 6*localRate := by
  rw [marginal i (fun X => ¬ (X.card : ℝ) < Fintype.card V / 6)]
  have h : (0 : ℝ) < Fintype.card V / 6 := by positivity
  refine le_trans (FinDist.prob_mono _ ?_) ((FinDist.markov _
    (f := fun ω : Eligible D → Bool => ((subsetOfBool ω).card : ℝ))
    (by intro; positivity) h).trans ?_)
  · intro ω hw
    exact (le_of_not_gt hw).trans (Nat.cast_le.mpr card_image_le)
  · rw [coinSize,div_le_iff₀ h]
    have hc : (Fintype.card (Eligible D) : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.card_subtype_le _
    linarith [mul_le_mul_of_nonneg_right hc (by norm_num [localRate] : 0 ≤ localRate)]

private theorem classExpand (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (hG : IsTough G t) (hnc : ¬ IsCompleteGraph G) (hd : 1024*D.card ≤ t) (i : Fin 3) :
    (localLaw D).prob (fun ω => ¬ ∀ I, IsIndepSet G I →
      (2 : ℝ)^(-25 : ℤ)*t*I.card ≤ (Gamma G I ∩ localClass i ω).card) ≤
        (n : ℝ)^(-20 : ℤ) := by
  rw [marginal i (fun X => ¬ ∀ I, IsIndepSet G I →
      (2 : ℝ)^(-25 : ℤ)*t*I.card ≤ (Gamma G I ∩ X).card)]
  have hd' : 1024*(D.card : ℝ) ≤ t := by exact_mod_cast hd
  refine le_trans (FinDist.prob_mono _ ?_) (sampleExpand hn hV hG hnc
    (by positivity) (D := D) (by linarith) (p := localRate)
    (by norm_num [localRate]) (by norm_num [localRate]) ?_)
  · intro ω hb h
    exact hb fun I hi => le_trans (mul_le_mul_of_nonneg_right
      (by norm_num [localRate]; linarith : (2 : ℝ)^(-25 : ℤ)*t ≤ localRate*t/4)
        (Nat.cast_nonneg _)) (h I hi)
  · norm_num [localRate]
    linarith [(localScale hn ht).2.1]

private theorem classTough (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (hG : IsTough G t) (hd : 1024*D.card ≤ t) :
    (localLaw D).prob (fun ω => ¬ IsTough (induceFinset G (localClass 0 ω))
      (2*((2 : ℝ)^(-70 : ℤ)*t))) ≤ (n : ℝ)^(-12 : ℤ) := by
  rw [marginal 0 (fun X => ¬ IsTough (induceFinset G X) (2*((2 : ℝ)^(-70 : ℤ)*t)))]
  have hd' : 1024*(D.card : ℝ) ≤ t := by exact_mod_cast hd
  have ht' := (localScale hn ht).2.2.1
  have hg : IsTough (deleteVerts G D) ((t : ℝ)/2) :=
    (hG.of_deleteVerts D (by linarith)).mono (by linarith)
  refine le_trans (FinDist.prob_mono _ ?_) (lemma_4_1_thinning hn
    ((Fintype.card_subtype_le _).trans hV) (by linarith) hg
    (p := localRate) (by norm_num [localRate]) (by norm_num [localRate]) ?_)
  · intro ω hbad h
    exact hbad ((liftTough _ h).mono (by norm_num [localRate]; linarith))
  · norm_num [localRate]; linarith [(localScale hn ht).2.1]

private theorem classHits (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (hd : 1024*D.card ≤ t) (X : Finset V) (hx : t/8 ≤ X.card) :
    (localLaw D).prob (fun ω => ¬ local_m1 t ≤ (X ∩ localClass 1 ω).card) ≤
      exp (-((2 : ℝ)^(-29 : ℤ)*t)) := by
  rw [marginal 1 (fun R => ¬ local_m1 t ≤ (X ∩ R).card)]
  have hh : (t : ℝ) ≤ 8 * ((restrictTo D X).card + (D.card : ℝ)) + 8 := by
    exact_mod_cast (show t ≤ 8*((restrictTo D X).card + D.card)+8 by
      have := restrictedCard D X; omega)
  have hd' : 1024*(D.card : ℝ) ≤ t := by exact_mod_cast hd
  have ht' := (localScale hn ht).2.2.1
  refine le_trans (FinDist.prob_mono _ ?_) (lowerSample (D := D) X
    (p := localRate) (by norm_num [localRate]) (by norm_num [localRate])
    (a := local_m1 t) ?_ ?_)
  · exact fun _ h => Nat.cast_lt.mpr (lt_of_not_ge h)
  · have hf : (local_m1 t : ℝ) ≤ (2 : ℝ)^(-28 : ℤ)*t := Nat.floor_le (by positivity)
    norm_num [localRate] at hf ⊢
    linarith
  · norm_num [localRate]; linarith

private theorem smallPower (hn : 3 ≤ n) :
    (n : ℝ)^(-12 : ℤ) ≤ 1/1000 ∧ (n : ℝ)^(-20 : ℤ) ≤ 1/1000 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · norm_num; rw [← one_div]; exact (one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (1000 : ℝ) ≤ 3^12).trans (pow_le_pow_left₀ (by norm_num) h 12)))
  · norm_num; rw [← one_div]; exact (one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (1000 : ℝ) ≤ 3^20).trans (pow_le_pow_left₀ (by norm_num) h 20)))

private theorem smallExp (hn : 3 ≤ n) {a : ℝ} (ha : 8*(Lparam n : ℝ) ≤ a) :
    (n : ℝ) * exp (-a) ≤ 1/1000 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← exp_log hn',← exp_add]
  have h : log n + -a ≤ -10 * log 2 := by
    linarith [log_le_Lparam hn,ln2_lt_three_fourths,
      show (4 : ℝ) ≤ Lparam n by exact_mod_cast Lparam_ge_four hn]
  refine (exp_le_exp.mpr h).trans ?_
  rw [neg_mul,exp_neg,show (10 : ℝ) = (↑(10 : ℕ) : ℝ) by norm_num,exp_nat_mul,
    exp_log (by norm_num)]
  norm_num

omit [Fintype V] in
private theorem chooseEnds (h₁ : local_m1 t ≤ (N₁ ∩ S).card)
    (h₂ : local_m1 t ≤ (N₂ ∩ S).card) (hm : 4 ≤ (local_m1 t : ℝ)) :
    ∃ u ∈ N₁ ∩ S, ∃ v ∈ N₂ ∩ S, u ≠ v := by
  have hm' : 4 ≤ local_m1 t := by exact_mod_cast hm
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (N₁ ∩ S).card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((N₂ ∩ S) \ {u}).card by
    have := le_card_sdiff ({u} : Finset V) (N₂ ∩ S)
    rw [card_singleton] at this; omega)
  exact ⟨u,hu,v,(mem_sdiff.mp hv).1,fun he => (mem_sdiff.mp hv).2 (mem_singleton.mpr he.symm)⟩

private theorem ampleRemainder (h : ∀ i : Fin 3,
    ((localClass i (D := D) ω).card : ℝ) < Fintype.card V / 6) :
    Fintype.card V ≤ 2*(univ \ (localClass 0 ω ∪ localClass 1 ω ∪ localClass 2 ω)).card := by
  have h' : 2 * (localClass 0 ω ∪ localClass 1 ω ∪ localClass 2 ω).card ≤ Fintype.card V := by
    have hh : (2 : ℝ) * ((localClass 0 ω).card + (localClass 1 ω).card +
        ((localClass 2 ω).card : ℝ)) ≤ Fintype.card V := by linarith [h 0,h 1,h 2]
    norm_cast at hh
    have := card_union_le (localClass 0 ω) (localClass 1 ω)
    have := card_union_le (localClass 0 ω ∪ localClass 1 ω) (localClass 2 ω)
    omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

/-- Each outcome is a partition of the eligible vertices into three
sampled classes and the unused vertices. -/
theorem localClass_disjoint (D : Finset V) (ω : Eligible D → Option (Fin 3)) :
    (Pairwise fun i j => Disjoint (localClass i ω) (localClass j ω)) ∧
    ∀ i, Disjoint D (localClass i ω) := by
  constructor
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,he⟩ := mem_image.mp hj
    obtain rfl := Subtype.ext he
    simp [subsetOfBool] at ha hb
    exact hij (Option.some.inj (ha.symm.trans hb))
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.property hx

/-- Lemma 7.1(2), with the law of the exclusive sample explicit. -/
theorem lemma_7_1_sample (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t) (hG : IsTough G t)
    (hnc : ¬ IsCompleteGraph G) (ha : LocalArrows G t A) (hd : 1024*D.card ≤ t)
    (h₁ : t ≤ N₁.card) (h₂ : t ≤ N₂.card) :
    (localLaw D).prob (fun ω => ¬ LocalSample G t A N₁ N₂
      (localClass 0 ω) (localClass 1 ω) (localClass 2 ω)) ≤ 1/8 := by
  have hs := localScale hn ht
  have hpos : 0 < Fintype.card V := by
    have := hG.card_ge (by positivity) hnc
    exact Nat.cast_pos.mp (show (0 : ℝ) < Fintype.card V by linarith)
  have H := probAnd (classTough hn hV ht hG hd)
    (probAnd (classExpand hn hV ht hG hnc hd 0)
    (probAnd (classExpand hn hV ht hG hnc hd 2)
    (probAnd (probAllBound (localLaw D) (fun x ω => local_m1 t ≤ (A x ∩ localClass 1 ω).card)
      (fun x => classHits hn ht hd _ (ha.outdeg x).ge))
    (probAnd (classHits hn ht hd _ ((Nat.div_le_self ..).trans h₁))
    (probAnd (classHits hn ht hd _ ((Nat.div_le_self ..).trans h₂))
      (probAllBound (localLaw D) (fun i ω => ((localClass i ω).card : ℝ) < Fintype.card V / 6)
        (fun i => smallClass i hpos)))))))
  refine le_trans (FinDist.prob_mono _ ?_) (H.trans ?_)
  · rintro ω hbad ⟨hc,hb,hy,har,hl,hr,hsize⟩
    have hdis := (localClass_disjoint D ω).1
    refine hbad ⟨hdis (by decide),disjoint_union_left.mpr ⟨hdis (by decide),hdis (by decide)⟩,
      ?_,har,hy,chooseEnds hl hr hs.2.2.2,ampleRemainder hsize⟩
    intro U hu
    refine lemma_4_1_stability (by positivity) hc (fun I hi => ?_) hu
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num; linarith)
      (Nat.cast_nonneg _)) (hb I hi)
  · have h := smallExp hn (a := (2 : ℝ)^(-29 : ℤ)*t)
      (by norm_num; linarith [hs.2.1])
    rw [Fintype.card_fin,Nat.cast_ofNat]
    have hv' : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hV
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hr : localRate ≤ 1/10000 := by norm_num [localRate]
    have he := exp_pos (-((2 : ℝ)^(-29 : ℤ)*t))
    have h1 := (mul_le_mul_of_nonneg_right hv' he.le).trans h
    have h2 := (mul_le_mul_of_nonneg_right hn' he.le).trans h
    rw [one_mul] at h2
    exact le_trans (add_le_add (smallPower hn).1 (add_le_add (smallPower hn).2
      (add_le_add (smallPower hn).2 (add_le_add h1 (add_le_add h2 (add_le_add h2
        (show 3*(6*localRate) ≤ 1/100 by linarith only [hr]))))))) (by norm_num)

end Sampling

section Examples

omit [Fintype V] in
private theorem triangleSwitch {w x y : V} (hx : G.Adj w x) (hy : G.Adj w y)
    (h : G.Adj x y) : ∃ s : Switch G w, s.support = {x,y} := by
  let p : NontrivialPath G := ⟨x,y,h.ne,.cons h .nil,by simp [Walk.cons_isPath_iff,h.ne]⟩
  let q : NontrivialPath G := ⟨x,y,h.ne,.cons hx.symm (.cons hy .nil),
    by simp [Walk.cons_isPath_iff,h.ne,hx.ne.symm,hy.ne]⟩
  let P : PathPartition G {x,y} := ⟨[p],by simp,by simp [NontrivialPath.vertSet,p]⟩
  let Q : PathPartition G (insert w {x,y}) :=
    ⟨[q],by simp,by simp [NontrivialPath.vertSet,q,or_left_comm]⟩
  exact ⟨⟨{x,y},by simp [hx.ne,hy.ne],P,Q,rfl⟩,rfl⟩

private def pairA (i : Fin m) : Fin (2*m) := ⟨2*i.val,by omega⟩
private def pairB (i : Fin m) : Fin (2*m) := ⟨2*i.val+1,by omega⟩

private theorem triangleLists (hm : 2^12 * Lparam (Fintype.card V) ≤ m)
    (hΛ : 2*Λ ≤ 256) (f : V → Fin (2*m) → V)
    (hi : ∀ w, Function.Injective (f w)) (ha : ∀ w j, G.Adj w (f w j))
    (he : ∀ w i, G.Adj (f w (pairA i)) (f w (pairB i)))
    (hl : ∀ v, (univ.filter fun w => ∃ j, f w j = v).card ≤ Λ*m) :
    LocalSwitchListHyp G univ 2 Λ m := by
  choose s hs using fun w i => triangleSwitch (ha w _) (ha w _) (he w i)
  refine ⟨le_rfl,by decide,hΛ,hm,fun w _ => s w,?_,?_⟩
  · intro w _
    constructor
    · intro i; rw [hs]; exact (card_insert_le ..).trans (by simp)
    · intro i j hne
      rw [hs,hs]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with h|h <;>
        have he := congrArg Fin.val (hi w h) <;> simp [pairA,pairB] at he <;> omega
  · intro v
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (hl v)
    intro w hw
    obtain ⟨i,hi⟩ := (mem_filter.mp hw).2
    rw [hs] at hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hi with h | h
    · exact ⟨_,h.symm⟩
    · exact ⟨_,(mem_singleton.mp h).symm⟩

omit [Fintype V] in
private theorem rotateBag (C : Finset V) (hc : 2*m+1 ≤ C.card) :
    ∃ f : V → Fin (2*m) → V, (∀ w ∈ C, ∀ j, f w j ∈ C ∧ w ≠ f w j) ∧
      (∀ w ∈ C, Function.Injective (f w)) ∧
      ∀ j, Set.InjOn (fun w => f w j) (C : Set V) := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  have : NeZero C.card := ⟨by omega⟩
  let d := fun j : Fin (2*m) => (⟨j.val+1,by omega⟩ : Fin C.card)
  let f := fun (w : V) j => if h : w ∈ C then (e.symm (e ⟨w,h⟩ + d j)).val else w
  refine ⟨f,?_,?_,?_⟩
  · intro w hw j
    simp only [f,dif_pos hw]
    refine ⟨Subtype.property _,?_⟩
    intro he
    have H := congrArg e (show (⟨w,hw⟩ : C) = _ from Subtype.ext he)
    rw [Equiv.apply_symm_apply] at H
    have hz : d j = 0 := add_left_cancel ((H.symm).trans (add_zero _).symm)
    have := congrArg Fin.val hz
    simp [d] at this
  · intro w hw i j he
    simp only [f,dif_pos hw] at he
    have h := congrArg Fin.val (add_left_cancel (e.symm.injective (Subtype.ext he)))
    exact Fin.ext (Nat.succ.inj h)
  · intro j w hw x hx he
    simp only [mem_coe] at hw hx
    simp only [f,dif_pos hw,dif_pos hx] at he
    exact congrArg Subtype.val (e.injective (add_right_cancel
      (e.symm.injective (Subtype.ext he))))

/-- Cyclic offsets within the unique bag of each vertex. -/
theorem theorem_1_3_clique_partition_example (hm : 2^12 * Lparam (Fintype.card V) ≤ m)
    (bags : Finset (Finset V)) (part : ∀ w, ∃! C, C ∈ bags ∧ w ∈ C)
    (size : ∀ C ∈ bags, 2*m+1 ≤ C.card) (cl : ∀ C ∈ bags, G.IsClique (C : Set V)) :
    LocalSwitchListHyp G univ 2 2 m := by
  choose c hc using fun w => (part w).exists
  choose g hg hrow hcol using fun i : bags => rotateBag i.val (size _ i.property)
  let a := fun w => (⟨c w,(hc w).1⟩ : bags)
  let f := fun w => g (a w) w
  have hf (w j) : f w j ∈ c w ∧ w ≠ f w j := hg (a w) _ (hc w).2 j
  have hi (w) : Function.Injective (f w) := hrow (a w) _ (hc w).2
  refine triangleLists hm (by decide) f hi (fun w j =>
    cl _ (hc w).1 (hc w).2 (hf w j).1 (hf w j).2) ?_ ?_
  · intro w i
    exact cl _ (hc w).1 (hf w _).1 (hf w _).1
      (fun h => by have := congrArg Fin.val (hi w h); simp [pairA,pairB] at this)
  · intro v
    have hinj (j) : Function.Injective fun w => f w j := by
      intro x y he
      have eq : a x = a y := Subtype.ext ((part (f x j)).unique
        ⟨(hc x).1,(hf x j).1⟩ ⟨(hc y).1,by rw [show f x j = f y j from he]; exact (hf y j).1⟩)
      change g (a x) x j = g (a y) y j at he
      rw [eq] at he
      exact hcol (a y) j (show x ∈ (a y).val by rw [← eq]; exact (hc x).2) (hc y).2 he
    let F := fun j => univ.filter fun w => f w j = v
    refine le_trans (card_le_card (t := univ.biUnion F) ?_)
      ((card_biUnion_le_card_mul _ F 1 ?_).trans (by simp))
    · intro x hx
      obtain ⟨j,hj⟩ := (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    · intro j _
      exact card_le_one.mpr fun x hx y hy => hinj j
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

private def translated (f : V → Fin (2*m) → V) (w : V) (φ : G ≃g G) (i : Fin (2*m)) :=
  φ (f (φ.symm w) i)

private def loadIndicator (f : V → Fin (2*m) → V) (v w : V) (φ : G ≃g G) : ℝ :=
  if ∃ i, translated f w φ i = v then 1 else 0

private theorem translatedMean [Fintype (G ≃g G)] [Nonempty (G ≃g G)] (ht : IsVertexTransitive G)
    (f : V → Fin (2*m) → V) (hi : ∀ w, Function.Injective (f w)) (v : V) :
    ∑ w, (FinDist.uniform (G ≃g G)).expect (loadIndicator f v w) = 2 * (m : ℝ) := by
  let μ := FinDist.uniform (G ≃g G)
  let L := fun u => ∑ w, μ.expect (loadIndicator f u w)
  have const (u) : L v = L u := by
    obtain ⟨g,hg⟩ := ht v u
    let e : (G ≃g G) ≃ (G ≃g G) :=
      { toFun := fun a => a.trans g
        invFun := fun a => a.trans g.symm
        left_inv := by intro a; ext; simp
        right_inv := by intro a; ext; simp }
    refine Fintype.sum_equiv g.toEquiv _ _ fun w => ?_
    refine Fintype.sum_equiv e _ _ fun a => ?_
    change μ.w a * loadIndicator f v w a =
      μ.w (a.trans g) * loadIndicator f u (g w) (a.trans g)
    rw [← hg]
    simp [μ,FinDist.uniform,loadIndicator,translated, g.injective.eq_iff]
    split_ifs <;> simp_all only [ite_true,ite_false,mul_one,mul_zero]
  have single (w : V) (φ : G ≃g G) : ∑ u, loadIndicator f u w φ = 2 * (m : ℝ) := by
    have eq : (univ.filter fun u => ∃ i, translated f w φ i = u) =
        univ.image (translated f w φ) := by ext; simp
    unfold loadIndicator
    rw [sum_boole,eq,card_image_of_injective _ (show Function.Injective (translated f w φ) from φ.injective.comp (hi _))]
    simp
  have total : ∑ u, L u = Fintype.card V * (2 * (m : ℝ)) := by
    unfold L
    rw [sum_comm]
    have h (w : V) : ∑ u, μ.expect (loadIndicator f u w) = 2*(m : ℝ) := by
      unfold FinDist.expect
      rw [sum_comm]
      simp_rw [← mul_sum,single]
      rw [← sum_mul, μ.sum_one,one_mul]
    simp [h]
  simp_rw [← const] at total
  rw [sum_const,card_univ,nsmul_eq_mul] at total
  have : Nonempty V := ⟨v⟩
  exact mul_left_cancel₀ (by positivity : (Fintype.card V : ℝ) ≠ 0) total

/-- A matching is indexed by its distinct endpoints, paired consecutively.
Each root uses an independent automorphism to translate a neighbourhood matching. -/
theorem theorem_1_3_vt_example (ht : IsVertexTransitive G)
    (hm : 2^12 * Lparam (Fintype.card V) ≤ m)
    (w₀ : V) (M : Fin (2*m) → V) (hi : Function.Injective M)
    (ha : ∀ i, M i ∈ openNbr G w₀) (he : ∀ i : Fin m,
      G.Adj (M ⟨2*i.val,by omega⟩) (M ⟨2*i.val+1,by omega⟩)) :
    LocalSwitchListHyp G univ 2 100 m := by
  let : Fintype (G ≃g G) := Fintype.ofInjective (fun φ => (φ : V → V))
    (fun _ _ h => by ext x; exact congrFun h x)
  have : Nonempty (G ≃g G) := ⟨RelIso.refl _⟩
  choose g hg using ht w₀
  let f := fun w i => g w (M i)
  have hf (w) : Function.Injective (f w) := (g w).injective.comp hi
  let μ := FinDist.pi fun _ : V => FinDist.uniform (G ≃g G)
  let E := fun v (ω : V → G ≃g G) =>
    (univ.filter fun w => ∃ j, translated f w (ω w) j = v).card ≤ 100*m
  have hn : 3 ≤ Fintype.card V := by
    have h := Fintype.card_le_of_injective M hi
    rw [Fintype.card_fin] at h
    unfold Lparam at hm
    omega
  have tail (v) : μ.prob (fun ω => ¬ E v ω) ≤ exp (2*(m : ℝ))*2^(-100*(m : ℝ)) := by
    have H := exp_tail_indep_upper (fun _ : V => FinDist.uniform (G ≃g G))
      (loadIndicator f v) (by intros; unfold loadIndicator; split <;> simp)
      (translatedMean ht f hf v) (100*m)
    rw [neg_mul]
    refine le_trans (μ.prob_mono ?_) H
    intro ω hb
    unfold loadIndicator
    rw [sum_boole]
    exact_mod_cast (lt_of_not_ge hb).le
  have good : μ.prob (fun ω => ¬ ∀ v, E v ω) < 1 := by
    refine lt_of_le_of_lt (probAllBound μ E tail) ?_
    rw [← mul_assoc]
    linarith only [theorem_1_3_load_error hn (m := m) (by exact_mod_cast hm)]
  obtain ⟨ω,_,hω⟩ := μ.exists_of_prob_lt_one good
  refine triangleLists hm (by decide) (fun w => translated f w (ω w))
    (fun w => (ω w).injective.comp (hf _)) ?_ ?_ (not_not.mp hω)
  · intro w j
    let x := (ω w).symm w
    have h := (g x).map_adj_iff.mpr (show G.Adj w₀ (M j) from (mem_filter.mp (ha j)).2)
    rw [hg] at h
    have h' := (ω w).map_adj_iff.mpr h
    rw [show ω w x = w from (ω w).apply_symm_apply w] at h'
    exact h'
  · exact fun w i => (ω w).map_adj_iff.mpr ((g _).map_adj_iff.mpr (he i))

end Examples

section Merging

private def Ends (p : Segment G) (x : V) := x = p.start ∨ x = p.finish

private def Separated (F : Finset (Segment G)) :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x y, Ends p x → Ends q y → ¬ G.Adj x y

private structure Stage (F : Finset (Segment G)) (S W X : Finset V)
    (K : Finset (NontrivialPath G)) : Prop where
  dis : ∀ p ∈ F, ∀ q ∈ F, ∀ x, x ∈ p.walk.support → x ∈ q.walk.support → p = q
  cover : ∀ x ∈ S, ∃ p ∈ F, x ∈ p.walk.support
  keep : ∀ r ∈ K, ∃ p ∈ F, ContainsSubpath p.walk r
  within : ∀ p ∈ F, ∀ x ∈ p.walk.support, x ∈ W
  ends : ∀ p ∈ F, ∀ x, Ends p x → x ∈ X
  sep : Separated F

variable {W X : Finset V} {K : Finset (NontrivialPath G)} {F : Finset (Segment G)}

omit [Fintype V] [DecidableEq V] in
private theorem reverseKeep {p : G.Walk u v} {r : NontrivialPath G}
    (h : ContainsSubpath p r) : ContainsSubpath p.reverse r := by
  rcases h with h | h
  · right; simpa using h.reverse
  · left; simpa using h.reverse

omit [Fintype V] [DecidableEq V] in
private theorem splicePath {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : p.IsPath) (hq : q.IsPath) (h : G.Adj b c)
    (hd : ∀ x ∈ p.support, x ∉ q.support) :
    ∃ z : G.Walk a d, z.IsPath ∧ (∀ x, x ∈ z.support ↔ x ∈ p.support ∨ x ∈ q.support) ∧
      ∀ r, ContainsSubpath p r ∨ ContainsSubpath q r → ContainsSubpath z r := by
  let z := p.append (Walk.cons h q)
  have hz : z.support = p.support ++ q.support := by simp [z,Walk.support_append]
  refine ⟨z,?_,by simp [hz],?_⟩
  · rw [Walk.isPath_def,hz,List.nodup_append]
    exact ⟨hp.support_nodup,hq.support_nodup,fun x hx y hy he => hd x hx (he ▸ hy)⟩
  · intro r hr
    unfold ContainsSubpath
    rw [hz]
    rcases hr with hr|hr
    · exact hr.imp (·.trans List.infix_append_left) (·.trans List.infix_append_left)
    · exact hr.imp (·.trans List.infix_append_right) (·.trans List.infix_append_right)

omit [Fintype V] [DecidableEq V] in
private theorem mergePath (p q : Segment G) {a b : V} (c : G.Walk a b) (hc : c.IsPath)
    (ha : G.Adj p.start a) (hb : G.Adj q.start b)
    (hd : ∀ x ∈ p.walk.support, x ∉ q.walk.support)
    (hpc : ∀ x ∈ c.support, x ∉ p.walk.support)
    (hqc : ∀ x ∈ c.support, x ∉ q.walk.support) :
    ∃ z : G.Walk p.finish q.finish, z.IsPath ∧
      (∀ x, x ∈ z.support ↔ (x ∈ p.walk.support ∨ x ∈ c.support) ∨ x ∈ q.walk.support) ∧
      ∀ r, ContainsSubpath p.walk r ∨ ContainsSubpath q.walk r → ContainsSubpath z r := by
  obtain ⟨l,hl,ml,kl⟩ := splicePath p.simple.reverse hc ha
    (fun x hx h => hpc x h (by simpa using hx))
  obtain ⟨z,hz,mz,kz⟩ := splicePath hl q.simple hb.symm (by
    intro x hx
    rcases (ml x).mp hx with h|h
    · exact hd x (by simpa using h)
    · exact hqc x h)
  refine ⟨z,hz,by simp [mz,ml],fun r h => kz r ?_⟩
  exact h.imp (fun h' => kl r (.inl (reverseKeep h'))) id

omit [Fintype V] in
private theorem replacePair (h : Stage F S W X K) {p q : Segment G}
    (hp : p ∈ F) (hq : q ∈ F) (hn : p ≠ q)
    {R : Finset V} (hr : Disjoint W R) {a b : V} (c : G.Walk a b) (hc : c.IsPath)
    (ha : G.Adj p.start a) (hb : G.Adj q.start b) (hm : ∀ x ∈ c.support, x ∈ R) :
    ∃ F', Stage F' S (W ∪ R) X K ∧ F'.card + 1 ≤ F.card ∧
      ∀ r ∈ F, r ≠ p → r ≠ q → r ∈ F' := by
  obtain ⟨z,hz,mz,kz⟩ := mergePath p q c hc ha hb
    (fun x hx hy => hn (h.dis p hp q hq x hx hy))
    (fun x hx hy => Finset.disjoint_left.mp hr (h.within p hp x hy) (hm x hx))
    (fun x hx hy => Finset.disjoint_left.mp hr (h.within q hq x hy) (hm x hx))
  let Z : Segment G := ⟨_,_,z,hz⟩
  let D := (F.erase p).erase q
  have md (r) : r ∈ D ↔ r ≠ q ∧ r ≠ p ∧ r ∈ F := by simp [D]
  have sub (r) (hr : r ∈ D) := ((md r).mp hr).2.2
  have away (r) (hr' : r ∈ D) (x) (hx : x ∈ z.support) (hy : x ∈ r.walk.support) : False := by
    obtain ⟨h₁,h₂,h₃⟩ := (md r).mp hr'
    rcases (mz x).mp hx with (h'|h')|h'
    · exact h₂ (h.dis r h₃ p hp x hy h')
    · exact Finset.disjoint_left.mp hr (h.within r h₃ x hy) (hm x h')
    · exact h₁ (h.dis r h₃ q hq x hy h')
  have liftP (r) (hr : r ∈ F) : ∃ d ∈ insert Z D,
      (∀ x ∈ r.walk.support, x ∈ d.walk.support) ∧
      ∀ b, ContainsSubpath r.walk b → ContainsSubpath d.walk b := by
    by_cases e : r = p
    · subst r; exact ⟨Z,mem_insert_self ..,fun x hx => (mz x).mpr (.inl (.inl hx)),
        fun b hb => kz b (.inl hb)⟩
    by_cases e' : r = q
    · subst r; exact ⟨Z,mem_insert_self ..,fun x hx => (mz x).mpr (.inr hx),
        fun b hb => kz b (.inr hb)⟩
    exact ⟨r,mem_insert_of_mem ((md r).mpr ⟨e',e,hr⟩),fun _ => id,fun _ => id⟩
  have sep (r) (hr : r ∈ D) (x y) (hx : Ends Z x) (hy : Ends r y) : ¬ G.Adj x y := by
    obtain ⟨h₁,h₂,h₃⟩ := (md r).mp hr
    rcases hx with hx|hx
    · exact h.sep p hp r h₃ h₂.symm x y (.inr hx) hy
    · exact h.sep q hq r h₃ h₁.symm x y (.inr hx) hy
  refine ⟨insert Z D,⟨?_,?_,?_,?_,?_,?_⟩,?_,fun r hr e e' =>
    mem_insert_of_mem ((md r).mpr ⟨e',e,hr⟩)⟩
  · simp only [mem_insert]
    rintro r (rfl|hr) d (rfl|hd) x hx hy
    · rfl
    · exact (away _ hd x hx hy).elim
    · exact (away _ hr x hy hx).elim
    · exact h.dis _ (sub _ hr) _ (sub _ hd) x hx hy
  · intro x hx
    obtain ⟨r,hr,ht⟩ := h.cover x hx
    obtain ⟨d,hd,hd',_⟩ := liftP r hr
    exact ⟨d,hd,hd' x ht⟩
  · intro b hb
    obtain ⟨r,hr,ht⟩ := h.keep b hb
    obtain ⟨d,hd,_,hm⟩ := liftP r hr
    exact ⟨d,hd,hm b ht⟩
  · intro r hr x hx
    rcases mem_insert.mp hr with rfl|hr
    · rcases (mz x).mp hx with (h'|h')|h'
      · exact mem_union_left _ (h.within _ hp x h')
      · exact mem_union_right _ (hm x h')
      · exact mem_union_left _ (h.within _ hq x h')
    · exact mem_union_left _ (h.within _ (sub _ hr) x hx)
  · intro r hr x hx
    rcases mem_insert.mp hr with rfl|hr
    · exact hx.elim (fun e => h.ends p hp x (.inr e)) (fun e => h.ends q hq x (.inr e))
    · exact h.ends r (sub _ hr) x hx
  · intro r hr d hd he x y hx hy
    rcases mem_insert.mp hr with rfl|hr <;> rcases mem_insert.mp hd with rfl|hd
    · exact (he rfl).elim
    · exact sep d hd x y hx hy
    · exact fun ha => sep r hr y x hy hx ha.symm
    · exact h.sep _ (sub _ hr) _ (sub _ hd) he x y hx hy
  · have := card_insert_le Z D
    have : D.card < (F.erase p).card := card_erase_lt_of_mem (mem_erase.mpr ⟨hn.symm,hq⟩)
    have := card_erase_lt_of_mem hp
    omega

private structure PortMap (G : SimpleGraph V) (T R : Finset V) (f : T → V) : Prop where
  near : ∀ x, f x = x.val ∨ (G.Adj (f x) x.val ∧ f x ∉ T)
  inside : ∀ x, f x ∈ R
  inj : Function.Injective f

private structure Layer (G : SimpleGraph V) (X T R : Finset V) : Prop where
  tree : PhysicalTree64 G T
  sub : T ⊆ R
  access : ∀ I ⊆ X, IsIndepSet G I → ∃ (m : I → T) (f : T → V),
    Function.Injective m ∧ PortMap G T R f ∧ ∀ x, G.Adj x.val (f (m x))

variable {T R : Finset V} {H : SimpleGraph T} {f : T → V}

private theorem memVert {J : Type*} {Q : SimpleGraph J} {p : NontrivialPath Q}
    {x : J} (h : x ∈ p.walk.support) : x ∈ p.vertSet := List.mem_toFinset.mpr h

private def zone (f : T → V) (p : NontrivialPath H) :=
  p.vertSet.biUnion fun x => ({x.val,f x} : Finset V)

omit [Fintype V] in
private theorem zoneDisj (hf : PortMap G T R f) {p q : NontrivialPath H}
    (hd : Disjoint p.vertSet q.vertSet) : Disjoint (zone f p) (zone f q) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  have hn : i ≠ j := fun e => Finset.disjoint_left.mp hd hi (e ▸ hj)
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with h|h
  · exact hn (Subtype.ext h)
  · rcases hf.near j with he|he
    · exact hn (Subtype.ext (h.trans he))
    · exact he.2 (h ▸ i.property)
  · rcases hf.near i with he|he
    · exact hn (Subtype.ext (he.symm.trans h))
    · exact he.2 (h.symm ▸ j.property)
  · exact hn (hf.inj h)

omit [Fintype V] [DecidableEq V] in
private theorem portWalk (hle : H ≤ induceFinset G T) (hf : PortMap G T R f)
    {a b : T} (p : H.Walk a b) (hp : p.IsPath) :
    ∃ z : G.Walk (f a) b.val, z.IsPath ∧ ∀ y ∈ z.support,
      y = f a ∨ ∃ x ∈ p.support, x.val = y := by
  let g : H →g G := ⟨Subtype.val,fun h => hle h⟩
  have h := hp.map (f := g) Subtype.val_injective
  have hm (y) (hy : y ∈ (p.map g).support) : ∃ x ∈ p.support, x.val = y := by
    rw [Walk.support_map] at hy
    exact List.mem_map.mp hy
  rcases hf.near a with he|⟨he,hn⟩
  · rw [he]
    exact ⟨_,h,fun y hy => .inr (hm y hy)⟩
  · refine ⟨.cons he (p.map g),h.cons ?_,?_⟩
    · intro ha
      obtain ⟨x,_,he'⟩ := hm _ ha
      exact hn (he' ▸ x.property)
    · intro y hy
      exact (List.mem_cons.mp hy).imp id (hm y)

omit [Fintype V] in
private theorem zoneWalk (hle : H ≤ induceFinset G T) (hf : PortMap G T R f)
    (p : NontrivialPath H) : ∃ z : G.Walk (f p.u) (f p.v), z.IsPath ∧
      ∀ y ∈ z.support, y ∈ zone f p := by
  obtain ⟨z,hz,h⟩ := portWalk hle hf p.walk p.isPath
  have hm (y) (hy : y ∈ z.support) : y ∈ zone f p := by
    rcases h y hy with rfl|⟨x,hx,rfl⟩
    · exact mem_biUnion.mpr ⟨p.u,memVert p.walk.start_mem_support,by simp⟩
    · exact mem_biUnion.mpr ⟨x,memVert hx,mem_insert_self ..⟩
  rcases hf.near p.v with he|⟨he,hn⟩
  · rw [he]; exact ⟨_,hz,hm⟩
  · refine ⟨z.concat he.symm,hz.concat ?_ _,?_⟩
    · intro hv
      rcases h _ hv with he'|⟨x,_,he'⟩
      · exact p.ne (hf.inj he'.symm)
      · exact hn (he' ▸ x.property)
    · intro y hy
      rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hy
      rcases hy with hy|rfl
      · exact hm y hy
      · exact mem_biUnion.mpr ⟨p.v,memVert p.walk.end_mem_support,by simp⟩

omit [Fintype V] in
private theorem runBatch (hle : H ≤ induceFinset G T) (hf : PortMap G T R f)
    (sub : T ⊆ R) (g : T → Segment G) (L : List (NontrivialPath H))
    (hd : L.Pairwise fun p q => Disjoint p.vertSet q.vertSet)
    (h : Stage F S W X K)
    (hw : ∀ p ∈ L, Disjoint W (zone f p))
    (ok : ∀ p ∈ L, ∀ x, x = p.u ∨ x = p.v → g x ∈ F ∧ G.Adj (g x).start (f x))
    (inj : ∀ p ∈ L, ∀ x, x = p.u ∨ x = p.v → ∀ q ∈ L, ∀ y, y = q.u ∨ y = q.v →
      g x = g y → x = y) :
    ∃ F', Stage F' S (W ∪ R) X K ∧ F'.card + L.length ≤ F.card := by
  induction L generalizing F W with
  | nil =>
    exact ⟨F,{h with within := fun _ hp _ hx => mem_union_left _ (h.within _ hp _ hx)},by simp⟩
  | cons p L ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp hd
    have a := ok p (by simp) p.u (.inl rfl)
    have b := ok p (by simp) p.v (.inr rfl)
    have hn : g p.u ≠ g p.v :=
      fun e => p.ne (inj p (by simp) _ (.inl rfl) p (by simp) _ (.inr rfl) e)
    obtain ⟨z,hz,hm⟩ := zoneWalk hle hf p
    obtain ⟨F',h',hc,hk⟩ := replacePair h a.1 b.1 hn (hw p (by simp)) z hz a.2 b.2 hm
    have later (q) (hq : q ∈ L) (x) (hx : x = q.u ∨ x = q.v) :
        g x ∈ F' ∧ G.Adj (g x).start (f x) := by
      have H := ok q (List.mem_cons_of_mem _ hq) x hx
      have hx' : x ∈ q.vertSet := by
        rcases hx with rfl|rfl
        · exact memVert q.walk.start_mem_support
        · exact memVert q.walk.end_mem_support
      have hne (y) (hy : y = p.u ∨ y = p.v) (hy' : y ∈ p.vertSet) : g x ≠ g y := by
        intro he
        have e := inj q (by simp [hq]) x hx p (by simp) y hy he
        exact Finset.disjoint_left.mp (hp q hq) hy' (e ▸ hx')
      exact ⟨hk _ H.1 (hne _ (.inl rfl) (memVert p.walk.start_mem_support))
        (hne _ (.inr rfl) (memVert p.walk.end_mem_support)),H.2⟩
    obtain ⟨F'',h'',hc'⟩ := ih hl h'
      (fun q hq => disjoint_union_left.mpr ⟨hw q (by simp [hq]),zoneDisj hf (hp q hq)⟩)
      later (fun q hq x hx r hr => inj q (by simp [hq]) x hx r (by simp [hr]))
    have eq : W ∪ zone f p ∪ R = W ∪ R := by
      rw [union_assoc]
      congr 1
      apply union_eq_right.mpr
      intro x hx
      obtain ⟨y,_,hy⟩ := mem_biUnion.mp hx
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact sub y.property
      · exact hf.inside y
    rw [eq] at h''
    exact ⟨F'',h'',by simp; omega⟩

omit [Fintype V] in
private theorem starts (h : Stage F S W X K) :
    (F.image Segment.start).card = F.card ∧
    F.image Segment.start ⊆ X ∧ IsIndepSet G (F.image Segment.start) := by
  refine ⟨card_image_iff.mpr ?_,?_,?_⟩
  · intro p hp q hq he
    exact h.dis p hp q hq p.start p.walk.start_mem_support
      (by rw [he]; exact q.walk.start_mem_support)
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact h.ends p hp _ (.inl rfl)
  · intro x hx y hy hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact h.sep _ hp _ hq (fun e => hn (congrArg Segment.start e)) _ _ (.inl rfl) (.inl rfl)

omit [Fintype V] in
private theorem oneRound (h : Stage F S W X K) (hL : Layer G X T R)
    (hd : Disjoint W R) (hc : 2 ≤ F.card) :
    ∃ F', Stage F' S (W ∪ R) X K ∧ 130*F'.card ≤ 129*F.card := by
  obtain ⟨hi,hx,hi'⟩ := starts h
  let I := F.image Segment.start
  obtain ⟨m,f,hm,hf,ha⟩ := hL.access I hx hi'
  obtain ⟨H,hle,hT,hdeg⟩ := hL.tree
  let M := (univ : Finset I).image m
  have hM : M.card = F.card := by
    rw [show M = univ.image m from rfl,card_image_of_injective _ hm,card_univ,
      Fintype.card_coe,hi]
  obtain ⟨L,hpair,hends,hc'⟩ := lemma_5_2_tree_joining H hT 64 (by decide) hdeg M
    (by rwa [hM])
  have ex (y : T) (hy : y ∈ M) : ∃ p ∈ F, ∃ x : I, p.start = x.val ∧ m x = y := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨p,hp,he⟩ := mem_image.mp x.property
    exact ⟨p,hp,x,he,rfl⟩
  have : Nonempty (Segment G) := (card_pos.mp (by omega : 0 < F.card)).to_subtype.map
    Subtype.val
  choose! g hg hg' using ex
  have ends (p) (hp : p ∈ L) (x) (he : x = p.u ∨ x = p.v) : x ∈ M :=
    he.elim (fun h => h.symm ▸ (hends p hp).1) (fun h => h.symm ▸ (hends p hp).2)
  obtain ⟨F',h',hk⟩ := runBatch hle hf hL.sub g L hpair h (by
    intro p _
    apply hd.mono_right
    intro y hy
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hL.sub x.property
    · exact hf.inside x) (by
    intro p hp x hx
    obtain ⟨a,he,he'⟩ := hg' x (ends p hp x hx)
    refine ⟨hg x (ends p hp x hx),?_⟩
    rw [he,← he']
    exact ha a) (by
    intro p hp x hx q hq y hy he
    obtain ⟨a,h₁,h₂⟩ := hg' x (ends p hp x hx)
    obtain ⟨b,h₃,h₄⟩ := hg' y (ends q hq y hy)
    exact h₂.symm.trans ((congrArg m (Subtype.ext
      (h₁.symm.trans ((congrArg Segment.start he).trans h₃)))).trans h₄))
  rw [hM] at hc'
  exact ⟨_,h',by omega⟩

private def rounds (n : ℕ) := 256 * Lparam n
private def spent (R : Fin (local_r n) → Finset V) (k : ℕ) :=
  (univ.filter fun i : Fin (local_r n) => i.val < k).biUnion R

omit [Fintype V] in
private theorem spentAway {R : Fin (local_r n) → Finset V}
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (hw : ∀ i, Disjoint W (R i))
    {k : ℕ} (j : Fin (local_r n)) (hj : k ≤ j.val) :
    Disjoint (W ∪ spent R k) (R j) := by
  refine disjoint_union_left.mpr ⟨hw j,?_⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (hd (show i ≠ j by
    intro e; subst i; exact (mem_filter.mp hi).2.not_ge hj)) hx hy

omit [Fintype V] in
private theorem iterateRounds {T R : Fin (local_r n) → Finset V}
    (h : Stage F S W X K) (layers : ∀ i, Layer G X (T i) (R i))
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (hw : ∀ i, Disjoint W (R i))
    (k : ℕ) (hk : k ≤ rounds n) :
    ∃ F', Stage F' S (W ∪ spent R k) X K ∧
      (F'.card ≤ 1 ∨ (F'.card : ℝ) ≤ F.card * (1-1/130 : ℝ)^k) := by
  induction k with
  | zero => exact ⟨F,by simpa [spent],.inr (by simp)⟩
  | succ k ih =>
    obtain ⟨D,hD,hc⟩ := ih (by omega)
    let i : Fin (local_r n) := ⟨k,by unfold rounds at hk; unfold local_r; omega⟩
    have eq : W ∪ spent R (k+1) = W ∪ spent R k ∪ R i := by
      have he : (univ.filter fun j : Fin (local_r n) => j.val < k+1) =
          insert i (univ.filter fun j => j.val < k) := by
        ext j; simp [Fin.ext_iff,i]; omega
      rw [spent,he,biUnion_insert,union_comm (R i),← union_assoc]; rfl
    rw [eq]
    by_cases hb : D.card ≤ 1
    · exact ⟨D,{hD with within := fun _ hp _ hx => mem_union_left _ (hD.within _ hp _ hx)},.inl hb⟩
    obtain ⟨D',hD',hc'⟩ := oneRound hD (layers i) (spentAway hd hw i le_rfl) (by omega)
    refine ⟨D',hD',.inr ?_⟩
    have h' : (130 : ℝ)*D'.card ≤ 129*(D.card : ℝ) := by exact_mod_cast hc'
    rw [pow_succ,← mul_assoc]
    linarith only [h',hc.resolve_left hb]

omit [Fintype V] [DecidableEq V] in
private theorem endPort (h : Layer G X T R) (hu : u ∈ T) (hx : v ∈ X) :
    ∃ a, G.Adj v a ∧ ∃ z : G.Walk a u, z.IsPath ∧ ∀ y ∈ z.support, y ∈ R := by
  classical
  obtain ⟨m,f,_,hf,ha⟩ := h.access {v} (singleton_subset_iff.mpr hx) (by
    intro a h₁ b h₂ hn
    exact (hn ((mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm)).elim)
  obtain ⟨H,hle,ht,_⟩ := h.tree
  let x : ({v} : Finset V) := ⟨v,mem_singleton_self _⟩
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath (m x) ⟨u,hu⟩
  obtain ⟨z,hz,hm⟩ := portWalk hle hf p hp
  refine ⟨_,ha x,z,hz,?_⟩
  intro y hy
  rcases hm _ hy with rfl|⟨w,_,rfl⟩
  · exact hf.inside _
  · exact h.sub w.property

omit [Fintype V] [DecidableEq V] in
private theorem finishStage (h : Stage F S W X K) (hs : S.Nonempty) (hc : F.card ≤ 1)
    {T' R' : Finset V} (l : Layer G X T R) (r : Layer G X T' R')
    (hu : u ∈ T) (hv : v ∈ T') (hl : Disjoint W R) (hr : Disjoint W R')
    (hd : Disjoint R R') :
    ∃ p : G.Walk u v, p.IsPath ∧ (∀ x ∈ S, x ∈ p.support) ∧
      ∀ q ∈ K, ContainsSubpath p q := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨p,hp,_⟩ := h.cover x hx
  obtain ⟨a,ha,A,hA,mA⟩ := endPort l hu (h.ends _ hp _ (.inl rfl))
  obtain ⟨b,hb,B,hB,mB⟩ := endPort r hv (h.ends _ hp _ (.inr rfl))
  obtain ⟨z,hz,mz,kz⟩ := splicePath hA.reverse p.simple ha.symm
    (fun y hy hy' => Finset.disjoint_left.mp hl (h.within _ hp y hy') (mA y (by simpa using hy)))
  obtain ⟨w,hw,mw,kw⟩ := splicePath hz hB hb (by
    intro y hy hy'
    rcases (mz y).mp hy with h'|h'
    · exact Finset.disjoint_left.mp hd (mA y (by simpa using h')) (mB y hy')
    · exact Finset.disjoint_left.mp hr (h.within _ hp y h') (mB y hy'))
  refine ⟨w,hw,?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,hm⟩ := h.cover y hy
    obtain rfl := card_le_one.mp hc _ hp _ hq
    exact (mw y).mpr (.inl ((mz y).mpr (.inr hm)))
  · intro s hs
    obtain ⟨q,hq,hm⟩ := h.keep s hs
    obtain rfl := card_le_one.mp hc _ hp _ hq
    exact kw s (.inl (kz s (.inr hm)))

private theorem joinLayers (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    {T R : Fin (local_r n) → Finset V}
    (h : Stage F S W X K) (hs : S.Nonempty) (layers : ∀ i, Layer G X (T i) (R i))
    (hd : Pairwise fun i j => Disjoint (R i) (R j)) (hw : ∀ i, Disjoint W (R i))
    (hu : u ∈ T (localLeft n)) (hv : v ∈ T (localRight n)) :
    ∃ p : G.Walk u v, p.IsPath ∧ (∀ x ∈ S, x ∈ p.support) ∧
      ∀ q ∈ K, ContainsSubpath p q := by
  obtain ⟨D,hD,hc⟩ := iterateRounds h layers hd hw (rounds n) le_rfl
  have hc' : D.card ≤ 1 := by
    rcases hc with hc|hc
    · exact hc
    have hb : F.card ≤ n := (starts h).1.ge.trans ((card_le_univ _).trans hV)
    have hh := hc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb)
      (pow_nonneg (by norm_num) _))
    have hh' : (D.card : ℝ) < 1 := hh.trans_lt (theorem_1_3_contraction hn)
    exact (Nat.cast_le.mp (by simpa using hh'.le : (D.card : ℝ) ≤ ↑(1 : ℕ)))
  exact finishStage hD hs hc' (layers _) (layers _) hu hv
    (spentAway hd hw _ le_rfl) (spentAway hd hw _ (Nat.le_succ _))
    (hd (by simp [localLeft,localRight]))

end Merging

section Attachments

private def endpoints (F : Finset (Segment G)) : Finset V :=
  F.image Segment.start ∪ F.image Segment.finish

omit [Fintype V] in
private theorem denseEnds {F : Finset (Segment G)} (h : Separated F)
    (U : Finset V) (hu : U ⊆ endpoints F) :
    ∃ I ⊆ U, IsIndepSet G I ∧ U.card ≤ 2*I.card := by
  let A := U ∩ F.image Segment.start
  let B := U ∩ F.image Segment.finish
  have hb : U.card ≤ A.card + B.card := by
    refine (card_le_card ?_).trans (card_union_le A B)
    intro x hx
    exact mem_union.mpr ((mem_union.mp (hu hx)).imp
      (fun h => mem_inter.mpr ⟨hx,h⟩) (fun h => mem_inter.mpr ⟨hx,h⟩))
  by_cases H : B.card ≤ A.card
  · refine ⟨A,inter_subset_left,?_,by omega⟩
    intro x hx y hy hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_inter.mp hy).2
    exact h _ hp _ hq (fun e => hn (congrArg Segment.start e)) _ _ (.inl rfl) (.inl rfl)
  · refine ⟨B,inter_subset_left,?_,by omega⟩
    intro x hx y hy hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_inter.mp hy).2
    exact h _ hp _ hq (fun e => hn (congrArg Segment.finish e)) _ _ (.inr rfl) (.inr rfl)

private def offers (G : SimpleGraph V) (A : V → Finset V) (Y C : Finset V) (x : V) :=
  (Y ×ˢ C).filter fun e => G.Adj x e.1 ∧ e.2 ∈ A e.1

variable {C : Fin (local_r n) → Finset V} {F : Finset (Segment G)}

private theorem hitColour (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (hs : LocalSample G t A N₁ N₂ B S Y)
    (hc : LocalColours n t A S u v C) (hF : Separated F)
    (H : Finset V) (i : Fin (local_r n)) (U : Finset V) (hU : U ⊆ endpoints F)
    (hit : ∀ x ∈ U, ∀ e ∈ offers G A Y (C i \ {u,v}) x, ¬ Disjoint {e.1,e.2} H) :
    (2 : ℝ)^(-26 : ℤ)*t*U.card ≤ H.card + 2^31*(local_r n : ℝ)*(C i ∩ H).card := by
  obtain ⟨I,hi,hind,hsize⟩ := denseEnds hF U hU
  let D := Gamma G I ∩ Y
  have hb : (2 : ℝ)^(-26 : ℤ)*t*U.card ≤ D.card := by
    have h' : (U.card : ℝ) ≤ 2*(I.card : ℝ) := by exact_mod_cast hsize
    refine le_trans (mul_le_mul_of_nonneg_left h' (by positivity)) (le_trans ?_ (hs.expand I hind))
    norm_num; exact le_of_eq (by ring)
  have hd := colourCapacity hn ht ha (D \ H) (C i ∩ H) (by
    intro y hy
    obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
    obtain ⟨hg,hy⟩ := mem_inter.mp hy
    obtain ⟨x,hx,hxy⟩ := (mem_filter.mp hg).2
    refine (hc.hits y i).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro z hz
    obtain ⟨hz,hc'⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨hz,mem_inter.mpr ⟨(mem_sdiff.mp hc').1,?_⟩⟩
    have h := hit x (hi hx) (y,z) (mem_filter.mpr
      ⟨mem_product.mpr ⟨hy,hc'⟩,hxy,hz⟩)
    simp [Finset.disjoint_insert_left,hno] at h
    exact h)
  have hd' : (D.card : ℝ) ≤ (D \ H).card + (H.card : ℝ) := by
    exact_mod_cast (show D.card ≤ (D \ H).card + H.card by have := le_card_sdiff H D; omega)
  linarith only [hb,hd,hd']

private theorem attachments (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (hs : LocalSample G t A N₁ N₂ B S Y)
    (hc : LocalColours n t A S u v C) (hF : Separated F) :
    ∃ g : endpoints F × Fin (local_r n) → V × V,
      (∀ j, g j ∈ offers G A Y (C j.2 \ {u,v}) j.1.val) ∧
      Pairwise fun i j => Disjoint ({(g i).1,(g i).2} : Finset V) {(g j).1,(g j).2} := by
  apply lemma_2_4_representatives
    (fun j : endpoints F × Fin (local_r n) => offers G A Y (C j.2 \ {u,v}) j.1.val)
    (fun e => ({e.1,e.2} : Finset V)) 2 (by decide) (by intros; exact (card_insert_le ..).trans (by simp))
  intro I H hit
  let D := fun i => I.filter fun j => j.2 = i
  let U := fun i => (D i).image fun j => j.1.val
  have bound (i) : (2 : ℝ)^(-26 : ℤ)*t*(D i).card ≤ H.card +
      2^31*(local_r n : ℝ)*(C i ∩ H).card := by
    have he : (U i).card = (D i).card := by
      refine card_image_iff.mpr ?_
      intro a ha b hb he
      exact Prod.ext (Subtype.ext he) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    rw [← he]
    apply hitColour hn ht ha hs hc hF
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact j.1.property
    · intro x hx e he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact hit j (mem_filter.mp hj).1 e (by rw [(mem_filter.mp hj).2]; exact he)
  have sumD : ∑ i, (D i).card = I.card :=
    (card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (s := I)
      (fun _ _ => mem_univ _)).symm
  have sumC : ∑ i, (C i ∩ H).card ≤ H.card := by
    rw [← card_biUnion (fun i _ j _ h => (hc.disj h).mono inter_subset_left inter_subset_left)]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have h := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Nat.cast_sum,← Nat.cast_sum,sumD] at h
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sumC : (↑(∑ i, (C i ∩ H).card) : ℝ) ≤ H.card)
    (by positivity : (0 : ℝ) ≤ 2^31*(local_r n : ℝ))
  have hr : (0 : ℝ) < local_r n := by exact_mod_cast (show 0 < local_r n by unfold local_r; omega)
  have hscale := (localScale hn ht).2.1
  have hL : (4 : ℝ) ≤ Lparam n := by exact_mod_cast Lparam_ge_four hn
  have big : (2 : ℝ)^(-26 : ℤ)*t ≥ 4*(1+2^31)*local_r n := by
    unfold local_r; push_cast; norm_num; linarith
  have hc' := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) I.card)
  have hfin : (2 : ℝ)*2*I.card ≤ H.card := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (1+2^31)*(local_r n : ℝ))
    linarith only [h,h',hc']
  exact_mod_cast hfin

omit [Fintype V] in
private theorem extendedLayer {X T : Finset V} (tree : PhysicalTree64 G T)
    (a : X → V) (d : X → T) (hi : Function.Injective a) (hj : Function.Injective d)
    (hr : ∀ x, a x ∉ T) (ha : ∀ x, G.Adj x.val (a x))
    (hb : ∀ x, G.Adj (a x) (d x).val) :
    Layer G X T (T ∪ univ.image a) := by
  let f := fun z : T => if h : ∃ x, d x = z then a h.choose else z.val
  have hf (x) : f (d x) = a x := by
    have h : ∃ y, d y = d x := ⟨x,rfl⟩
    unfold f; rw [dif_pos h,hj h.choose_spec]
  have hcase (z : T) : f z = z.val ∨ ∃ x, d x = z ∧ f z = a x := by
    by_cases h : ∃ x, d x = z
    · obtain ⟨x,rfl⟩ := h; exact .inr ⟨x,rfl,hf _⟩
    · left; unfold f; rw [dif_neg h]
  refine ⟨tree,subset_union_left,?_⟩
  intro I his _
  refine ⟨fun x => d ⟨x,his x.property⟩,f,fun _ _ he =>
    Subtype.ext (congrArg (fun z : X => z.val) (hj he)),⟨?_,?_,?_⟩,?_⟩
  · intro x
    rcases hcase x with h|⟨y,rfl,he⟩
    · exact .inl h
    · rw [he]; exact .inr ⟨hb _,hr _⟩
  · intro x
    rcases hcase x with h|⟨y,rfl,he⟩
    · rw [h]; exact mem_union_left _ x.property
    · rw [he]; exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  · intro x y e
    rcases hcase x with hx|⟨i,rfl,hx⟩ <;> rcases hcase y with hy|⟨j,rfl,hy⟩ <;> rw [hx,hy] at e
    · exact Subtype.ext e
    · exact (hr j (e ▸ x.property)).elim
    · exact (hr i (e.symm ▸ y.property)).elim
    · exact congrArg d (hi e)
  · intro x; rw [hf]; exact ha ⟨x,his x.property⟩

private theorem joinWithAttachments (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (hs : LocalSample G t A N₁ N₂ B S Y)
    (hc : LocalColours n t A S u v C) {T : Fin (local_r n) → Finset V}
    (hT : Pairwise fun i j => Disjoint (T i) (T j))
    (trees : ∀ i, PhysicalTree64 G (T i) ∧ C i ⊆ T i ∧ T i ⊆ C i ∪ B)
    (hy : Disjoint (B ∪ S) Y)
    {K : Finset (NontrivialPath G)} (hne : W.Nonempty) (hw : Disjoint W (B ∪ S ∪ Y))
    (hf : IsPathForest F W K) (sep : Separated F) :
    ∃ p : G.Walk u v, p.IsPath ∧ (∀ x ∈ W, x ∈ p.support) ∧
      ∀ q ∈ K, ContainsSubpath p q := by
  obtain ⟨g,hg,hd⟩ := attachments hn ht ha hs hc sep
  let X := endpoints F
  let a := fun i (x : X) => (g (x,i)).1
  have ay (i x) : a i x ∈ Y := (mem_product.mp (mem_filter.mp (hg (x,i))).1).1
  have ts (i) : T i ⊆ B ∪ S := by
    intro y hy
    rcases mem_union.mp ((trees i).2.2 hy) with h|h
    · exact mem_union_right _ (hc.cover ▸ mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    · exact mem_union_left _ h
  have at' (i j) : Disjoint (T i) (univ.image (a j)) :=
    hy.mono (ts i) (image_subset_iff.mpr fun x _ => ay j x)
  let R := fun i => T i ∪ univ.image (a i)
  have dis : Pairwise fun i j => Disjoint (R i) (R j) := by
    intro i j hij
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hT hij,at' i j⟩,
      disjoint_union_right.mpr ⟨(at' j i).symm,?_⟩⟩
    apply Finset.disjoint_left.mpr
    intro y h₁ h₂
    obtain ⟨x,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨z,_,he⟩ := mem_image.mp h₂
    exact Finset.disjoint_left.mp (hd (show (x,i) ≠ (z,j) by simp [hij]))
      (mem_insert_self ..) (mem_insert.mpr (.inl he.symm))
  have layers (i) : Layer G X (T i) (R i) := by
    let d : X → T i := fun x => ⟨(g (x,i)).2,(trees i).2.1
      (mem_sdiff.mp (mem_product.mp (mem_filter.mp (hg (x,i))).1).2).1⟩
    refine extendedLayer (trees i).1 (a i) d ?_ ?_
      (fun x h => Finset.disjoint_left.mp hy (ts i h) (ay i x))
      (fun x => (mem_filter.mp (hg (x,i))).2.1)
      (fun x => (mem_filter.mp (ha.adj _ (mem_filter.mp (hg (x,i))).2.2)).2)
    · intro x y he
      by_contra hn
      exact Finset.disjoint_left.mp (hd (show (x,i) ≠ (y,i) by simp [hn]))
        (mem_insert_self ..) (mem_insert.mpr (.inl he))
    · intro x y he
      by_contra hn
      exact Finset.disjoint_left.mp (hd (show (x,i) ≠ (y,i) by simp [hn]))
        (mem_insert_of_mem (mem_singleton_self _))
        (mem_insert_of_mem (mem_singleton.mpr (congrArg Subtype.val he)))
  have st : Stage F W W X K := by
    refine ⟨hf.1,fun x hx => (hf.2.1 x).mp hx,hf.2.2,
      fun p hp x hx => (hf.2.1 x).mpr ⟨p,hp,hx⟩,?_,sep⟩
    intro p hp x hx
    rcases hx with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ hp)
    · exact mem_union_right _ (mem_image_of_mem _ hp)
  exact joinLayers hn hV st hne layers dis (fun i =>
    hw.mono_right (union_subset_union (ts i) (image_subset_iff.mpr fun x _ => ay i x)))
    ((trees _).2.1 hc.left) ((trees _).2.1 hc.right)

end Attachments

section PrivateLists

variable {D : Finset V}

/-- Switches available after deletions. Only the first ceiling of m/8
entries of each surviving list are needed. -/
structure LocalLists (G : SimpleGraph V) (D : Finset V) (b Λ m : ℕ) where
  sw : ∀ x : Eligible D, Fin ((m+7)/8) → Switch G x.val
  size : ∀ x i, (sw x i).support.card ≤ b
  dis : ∀ x, Pairwise fun i j => Disjoint (sw x i).support (sw x j).support
  load : ∀ y, (univ.filter fun x => ∃ i, y ∈ (sw x i).support).card ≤ Λ*m

private def pool (ω : Eligible D → Option (Fin 3)) : Finset V :=
  localClass 0 ω ∪ localClass 1 ω ∪ localClass 2 ω

private theorem inPool (ω : Eligible D → Option (Fin 3)) (x : Eligible D) :
    x.val ∈ pool ω ↔ ω x ≠ none := by
  have h (i) : x.val ∈ localClass i ω ↔ ω x = some i := by
    simp only [localClass,liftSet,mem_image]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain rfl := Subtype.ext he
      simpa [subsetOfBool] using hy
    · intro he; exact ⟨x,by simp [subsetOfBool,he],rfl⟩
  simp only [pool,mem_union,h]
  cases ω x with
  | none => simp
  | some i => fin_cases i <;> simp

private theorem poolAway (ω : Eligible D → Option (Fin 3)) : Disjoint D (pool ω) :=
  disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨(localClass_disjoint D ω).2 0,
    (localClass_disjoint D ω).2 1⟩,(localClass_disjoint D ω).2 2⟩

private theorem poolUpper (X : Finset (Eligible D)) {a e : ℝ} (ha : 0 ≤ a)
    (h : 3*localRate*X.card + e ≤ 2/3*a) :
    (localLaw D).prob (fun ω => ¬ ((X.filter fun x => x.val ∈ pool ω).card : ℝ) < a) ≤
      exp (-e) := by
  let Z := fun x : Eligible D => fun c : Option (Fin 3) =>
    if x ∈ X ∧ c ≠ none then (1 : ℝ) else 0
  have hμ : ∑ x, localCoin.expect (Z x) = 3*localRate*X.card := by
    have he (x) : localCoin.expect (Z x) = if x ∈ X then 3*localRate else 0 := by
      by_cases hx : x ∈ X <;> simp [localCoin,Z,FinDist.expect,Fintype.sum_option,hx]
    simp [he,mul_comm]
  refine le_trans (FinDist.prob_mono _ ?_) ((exp_tail_indep_upper
    (fun _ : Eligible D => localCoin) Z (by intros; unfold Z; split <;> simp) hμ a).trans ?_)
  · intro ω hw
    have eq : (univ.filter fun x => x ∈ X ∧ ω x ≠ none) =
        X.filter fun x => x.val ∈ pool ω := by ext; simp [inPool]
    unfold Z
    rw [sum_boole,eq]
    exact le_of_not_gt hw
  · rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ln2_gt_two_thirds.le ha]

private def used (L : LocalLists G D b Λ m) (x : Eligible D) :=
  univ.biUnion fun i => (L.sw x i).support

private def GoodPool (L : LocalLists G D b Λ m) (P : Finset V) :=
  (∀ y, (((univ.filter fun x => y ∈ used L x).filter fun x => x.val ∈ P).card : ℝ)
      < m/(64*(b : ℝ))) ∧
  ∀ x, ((used L x ∩ P).card : ℝ) < m/16

private theorem poolTests (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (hb : 2 ≤ b) (hb' : b ≤ 16) (hl : b*Λ ≤ 256)
    (hm : 2^12 * Lparam n ≤ m) (L : LocalLists G D b Λ m) :
    (localLaw D).prob (fun ω => ¬ GoodPool L (pool ω)) ≤ 1/4 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb2 : (b : ℝ) ≤ 16 := by exact_mod_cast hb'
  let e := (m : ℝ)/(128*b)
  have load (y) := show (localLaw D).prob (fun ω =>
      ¬ (((univ.filter fun x => y ∈ used L x).filter fun x => x.val ∈ pool ω).card : ℝ)
        < m/(64*(b : ℝ))) ≤ exp (-e) from by
    apply poolUpper _ (by positivity)
    have h : b*(univ.filter fun x => y ∈ used L x).card ≤ 256*m := by
      have h' : (univ.filter fun x => y ∈ used L x).card ≤ Λ*m := by
        simpa [used] using L.load y
      exact (Nat.mul_le_mul_left b h').trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hl)
    have hh : (b : ℝ)*(univ.filter fun x => y ∈ used L x).card ≤ 256*(m : ℝ) := by
      exact_mod_cast h
    unfold e
    norm_num [localRate]
    field_simp
    linarith
  have roots (x) : (localLaw D).prob (fun ω =>
      ¬ ((used L x ∩ pool ω).card : ℝ) < m/16) ≤ exp (-e) := by
    let X := restrictTo D (used L x)
    refine le_trans (FinDist.prob_mono _ ?_) (poolUpper X (a := (m : ℝ)/16) (by positivity) ?_)
    · intro ω hbad h
      refine hbad (lt_of_le_of_lt (Nat.cast_le.mpr ?_) h)
      apply card_le_card_of_surjOn Subtype.val
      intro y hy
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
      exact ⟨⟨y,Finset.disjoint_right.mp (poolAway ω) h₂⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩,rfl⟩
    · have hX : X.card ≤ m*16 := by
        have h : X.card ≤ (used L x).card := card_le_card_of_injOn Subtype.val
          (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn
        refine h.trans ((card_biUnion_le_card_mul _ _ b (fun i _ => L.size x i)).trans ?_)
        rw [card_univ,Fintype.card_fin]
        exact Nat.mul_le_mul (by omega) hb'
      have hX' : (X.card : ℝ) ≤ (m : ℝ)*16 := by exact_mod_cast hX
      have he : e ≤ (m : ℝ)/256 := div_le_div_of_nonneg_left (by positivity)
        (by norm_num) (by linarith)
      norm_num [localRate]; linarith
  have h := probAnd (probAllBound _ _ load) (probAllBound _ _ roots)
  have hv : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hV
  have hd : (Fintype.card (Eligible D) : ℝ) ≤ n := by
    exact_mod_cast (Fintype.card_subtype_le _).trans hV
  refine h.trans (le_trans ?_ (lemma_7_3_error hn hb1 hb2 (m := m) (by exact_mod_cast hm)).le)
  rw [← add_mul,neg_div]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

omit [Fintype V] in
private theorem disjointHit {I : Type*} [Fintype I] (s : I → Finset V)
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) (Z : Finset V)
    (h : ∀ i, ¬ Disjoint (s i) Z) :
    Fintype.card I ≤ (univ.biUnion s ∩ Z).card := by
  have hs : (univ.biUnion fun i => s i ∩ Z) ⊆ univ.biUnion s ∩ Z := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hx).1⟩,(mem_inter.mp hx).2⟩
  rw [← card_univ]
  refine le_trans (card_le_card_biUnion ?_ ?_) (card_le_card hs)
  · exact fun i _ j _ hn => (hd hn).mono inter_subset_left inter_subset_left
  · intro i _
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (h i)
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩

private theorem privateChoice (hb : 2 ≤ b) (hm : 0 < m)
    (L : LocalLists G D b Λ m) {P : Finset V} (hd : Disjoint D P)
    (h : GoodPool L P) : Nonempty (PrivatePieces G P) := by
  let a : P → Eligible D := fun x => ⟨x,Finset.disjoint_right.mp hd x.property⟩
  let opts := fun x : P => (univ.image fun i => (L.sw (a x) i).support).filter
    fun U => Disjoint U P
  have size (x) (U) (hU : U ∈ opts x) : U.card ≤ b := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hU).1
    exact L.size _ _
  have hit (I : Finset P) (H : Finset V) (hh : ∀ x ∈ I, ∀ U ∈ opts x, ¬ Disjoint U H) :
      2*b*I.card ≤ H.card := by
    have lo (x) (hx : x ∈ I) :
        (m : ℝ)/16 ≤ (H.filter fun y => y ∈ used L (a x)).card := by
      have hhit (i) : ¬Disjoint (L.sw (a x) i).support (P ∪ H) := by
        rw [disjoint_union_right]
        exact fun h' => hh x hx _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),h'.1⟩) h'.2
      have hc := disjointHit _ (L.dis (a x)) _ hhit
      rw [Fintype.card_fin] at hc
      have sub : used L (a x) ∩ (P ∪ H) ⊆
          (used L (a x) ∩ P) ∪ H.filter (fun y => y ∈ used L (a x)) := by
        intro y hy
        obtain ⟨hy,hh'⟩ := mem_inter.mp hy
        exact mem_union.mpr ((mem_union.mp hh').imp (fun h' => mem_inter.mpr ⟨hy,h'⟩)
          fun h' => mem_filter.mpr ⟨h',hy⟩)
      have hk := hc.trans ((card_le_card sub).trans (card_union_le _ _))
      have hr : (m : ℝ) ≤ 8*(((used L (a x) ∩ P).card : ℝ) +
          (H.filter fun y => y ∈ used L (a x)).card) := by
        norm_cast; omega
      linarith [h.2 (a x)]
    have hi (y) (_ : y ∈ H) : ((I.filter fun x => y ∈ used L (a x)).card : ℝ)
        ≤ m/(64*(b : ℝ)) := by
      refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn a ?_ ?_)) (h.1 y).le
      · intro x hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,x.property⟩
      · exact fun _ _ _ _ he => Subtype.ext (congrArg (fun z : Eligible D => z.val) he)
    have h' := countLoads I H (fun x y => y ∈ used L (a x)) lo hi
    have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hm' : (0 : ℝ) < m := by positivity
    field_simp at h'
    norm_cast at h'
    nlinarith
  obtain ⟨f,hf,hpair⟩ := lemma_2_4_representatives opts id b (by omega) size hit
  choose i _ hi using fun x => mem_image.mp (mem_filter.mp (hf x)).1
  refine ⟨⟨fun x hx => L.sw (a ⟨x,hx⟩) (i ⟨x,hx⟩),?_,?_⟩⟩
  · intro x hx
    rw [hi]; exact (mem_filter.mp (hf _)).2
  · intro x hx y hy hn
    rw [hi,hi]
    exact hpair (show (⟨x,hx⟩ : P) ≠ ⟨y,hy⟩ from fun e => hn (congrArg Subtype.val e))

private def bases {P : Finset V} (d : PrivatePieces G P) :=
  P.attach.biUnion fun x => (d.sw x x.property).base.paths.toFinset

private theorem baseForest {P : Finset V} (d : PrivatePieces G P) :
    ∃ F, IsPathForest F (univ \ P) (bases d) ∧ Separated F := by
  have sub (x : P) (q) (hq : q ∈ (d.sw x x.property).base.paths.toFinset) :
      q.vertSet ⊆ (d.sw x x.property).support :=
    fun y hy => ((d.sw x x.property).base.cover y).mpr ⟨q,List.mem_toFinset.mp hq,hy⟩
  have hs (q) (hq : q ∈ bases d) : q.vertSet ⊆ univ \ P := by
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hq
    exact fun y hy => mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp
      (d.away x x.property) (sub x q hx hy)⟩
  have hd (q) (hq : q ∈ bases d) (r) (hr : r ∈ bases d) (hn : q ≠ r) :
      Disjoint q.vertSet r.vertSet := by
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hq
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hr
    by_cases e : x.val = y.val
    · obtain rfl := Subtype.ext e
      let J := (d.sw x x.property).base
      let rel := fun a b : NontrivialPath G => a ≠ b → Disjoint a.vertSet b.vertSet
      have h : J.paths.Pairwise rel := by
        apply List.Pairwise.imp _ J.pairwise_disjoint; exact fun h _ => h
      have h' : J.paths.Pairwise (flip rel) := by
        apply List.Pairwise.imp _ J.pairwise_disjoint; exact fun h _ => h.symm
      exact List.Pairwise.forall_of_forall_of_flip (fun _ _ he => (he rfl).elim)
        h h' (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hn
    · exact (d.disj _ x.property _ y.property e).mono (sub x q hx) (sub y r hy)
  obtain ⟨F,hF,_,h⟩ := exists_min_path_forest_with_bases _ _ hs hd
  exact ⟨F,hF,h⟩

private theorem fillOmissions {P : Finset V} (d : PrivatePieces G P)
    (p : G.Walk u v) (hp : p.IsPath) (h : ∀ x ∈ univ \ P, x ∈ p.support)
    (hk : ∀ q ∈ bases d, ContainsSubpath p q) : IsHamiltonPath G u v := by
  let S := p.support.toFinset
  let W := univ \ S
  have sub : W ⊆ P := by
    intro x hx
    by_contra hn
    exact (mem_sdiff.mp hx).2 (List.mem_toFinset.mpr (h _ (mem_sdiff.mpr ⟨mem_univ _,hn⟩)))
  obtain ⟨z,hz,hm⟩ := switch_substitute_many p hp S W (by simp [S])
    (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    (fun x hx => d.sw x (sub hx)) (by
      intro x hx y hy
      exact List.mem_toFinset.mpr (h y (mem_sdiff.mpr
        ⟨mem_univ _,Finset.disjoint_left.mp (d.away _ _) hy⟩)))
    (fun _ _ _ _ hn => d.disj _ _ _ _ hn) (by
      intro x hx q hq
      exact hk q (mem_biUnion.mpr ⟨⟨x,sub hx⟩,mem_attach ..,List.mem_toFinset.mpr hq⟩))
  exact ⟨z,hz,fun x => (hm x).mp (by simp [W])⟩

/-- Lemma 7.3. The two endpoints are specified by their neighbour sets. -/
theorem lemma_7_3_local_switches (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t) (hG : IsTough G t)
    (hnc : ¬ IsCompleteGraph G) (hd : 1024*D.card ≤ t)
    (h₁ : t ≤ N₁.card) (h₂ : t ≤ N₂.card)
    (hb : 2 ≤ b) (hb' : b ≤ 16) (hl : b*Λ ≤ 256)
    (hm : 2^12 * Lparam n ≤ m) (L : LocalLists G D b Λ m) :
    ∃ x ∈ N₁, ∃ y ∈ N₂, x ≠ y ∧ IsHamiltonPath G x y := by
  obtain ⟨A,ha⟩ := lemma_7_1_arrows hG hnc
  have h := probAnd (lemma_7_1_sample hn hV ht hG hnc ha hd h₁ h₂)
    (poolTests hn hV hb hb' hl hm L)
  obtain ⟨ω,_,hw⟩ := (localLaw D).exists_of_prob_lt_one (h.trans_lt (by norm_num))
  obtain ⟨hs,hp⟩ := not_not.mp hw
  obtain ⟨x,hx,y,hy,hne⟩ := hs.ends
  obtain ⟨C,hc,tree⟩ := lemma_7_1_colored_trees hn ht ha hs
    (mem_inter.mp hx).2 (mem_inter.mp hy).2 hne
  obtain ⟨T,hT,htree⟩ := tree (fun _ => ∅) (by intro; simp) (by simp)
  simp only [union_empty] at htree
  obtain ⟨d⟩ := privateChoice hb (by have := Lparam_ge_four hn; omega) L (poolAway ω) hp
  obtain ⟨F,hF,sep⟩ := baseForest d
  have hpos : (univ \ pool ω).Nonempty := by
    have hh := hs.size
    have hh' := hG.card_ge (by positivity) hnc
    have hpos : 0 < Fintype.card V := Nat.cast_pos.mp (show (0 : ℝ) < Fintype.card V by linarith)
    apply card_pos.mp; unfold pool; omega
  obtain ⟨p,hp,hm,hk⟩ := joinWithAttachments hn hV ht ha hs hc hT
    (fun i => ⟨(htree i).1,(htree i).2.1,(htree i).2.2.1⟩) hs.away hpos
    (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2) hF sep
  exact ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,hne,fillOmissions d p hp hm hk⟩

end PrivateLists

section Deletion

variable {D : Finset V}

omit [Fintype V] in
private theorem restrictPartition {U : Finset V} (P : PathPartition G U)
    (h : Disjoint U D) (S : Finset (Eligible D)) (hs : ∀ x : Eligible D, x ∈ S ↔ x.val ∈ U) :
    ∃ P' : PathPartition (deleteVerts G D) S,
      P'.endPairs.image (Sym2.map Subtype.val) = P.endPairs := by
  let ok := fun q : NontrivialPath G => ∀ x ∈ q.walk.support, x ∉ D
  have good (q) (hq : q ∈ P.paths) : ok q := fun x hx =>
    Finset.disjoint_left.mp h ((P.cover x).mpr ⟨q,hq,memVert hx⟩)
  let f : ∀ q, ok q → NontrivialPath (deleteVerts G D) := fun q hq =>
    ⟨⟨q.u,hq _ q.walk.start_mem_support⟩,⟨q.v,hq _ q.walk.end_mem_support⟩,
      fun e => q.ne (congrArg Subtype.val e),q.walk.induce {x | x ∉ D} hq,
      Walk.IsPath.of_map (f := (Embedding.induce {x | x ∉ D}).toHom)
        (by exact (Walk.map_induce (s := {x | x ∉ D}) q.walk hq).symm ▸ q.isPath)⟩
  have mem (q hq) (x : Eligible D) : x ∈ (f q hq).vertSet ↔ x.val ∈ q.vertSet := by
    simp only [f,NontrivialPath.vertSet,List.mem_toFinset]
    exact (iff_of_eq (congrArg (fun l : List (Eligible D) => x ∈ l)
      (Walk.support_induce (s := {x | x ∉ D}) q.walk hq))).trans
      (List.mem_attachWith _ x)
  let L := P.paths.pmap f good
  have dis : L.Pairwise fun p q => Disjoint p.vertSet q.vertSet := by
    refine (List.pairwise_pmap good).mpr ?_
    apply List.Pairwise.imp _ P.pairwise_disjoint
    intro p q hd hp hq
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp hd ((mem _ _ x).mp hx) ((mem _ _ x).mp hy)
  have cov (x) : x ∈ S ↔ ∃ q ∈ L, x ∈ q.vertSet := by
    rw [hs,P.cover]
    constructor
    · rintro ⟨q,hq,hx⟩
      exact ⟨_,List.mem_pmap.mpr ⟨q,hq,rfl⟩,(mem q _ x).mpr hx⟩
    · rintro ⟨p,hp,hx⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_pmap.mp hp
      exact ⟨q,hq,(mem _ _ x).mp hx⟩
  refine ⟨⟨L,dis,cov⟩,?_⟩
  ext e
  simp only [PathPartition.endPairs,mem_image,List.mem_toFinset,List.mem_map,L,List.mem_pmap]
  constructor
  · rintro ⟨_,⟨_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
    exact ⟨q,hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_,⟨_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩

private theorem restrictSwitch (x : Eligible D) (s : Switch G x.val) (h : Disjoint s.support D) :
    ∃ z : Switch (deleteVerts G D) x, z.support = restrictTo D s.support := by
  let U := restrictTo D s.support
  obtain ⟨P,hp⟩ := restrictPartition s.base h U (by simp [U,restrictTo])
  obtain ⟨Q,hq⟩ := restrictPartition s.aug
    (Finset.disjoint_insert_left.mpr ⟨x.property,h⟩) (insert x U) (by
      intro y; simp [U,restrictTo,Subtype.val_inj])
  have he : P.endPairs = Q.endPairs :=
    image_injective (Sym2.map.injective Subtype.val_injective) (hp.trans (s.same_ends.trans hq.symm))
  exact ⟨⟨U,by simp [U,restrictTo,s.not_mem],P,Q,he⟩,rfl⟩

private def survives {w : V} (s : Fin m → Switch G w) (D : Finset V) :=
  univ.filter fun i => Disjoint (s i).support D

private theorem transferLists {U : Finset V}
    (s : ∀ w, w ∈ U → Fin m → Switch G w)
    (h : ∀ w hw, (∀ i, (s w hw i).support.card ≤ b) ∧
      Pairwise fun i j => Disjoint (s w hw i).support (s w hw j).support)
    (hl : ∀ y, (U.attach.filter fun x => ∃ i, y ∈ (s x.val x.property i).support).card ≤ Λ*m)
    (D : Finset V) (E : Finset (Eligible D))
    (hg : ∀ x : Eligible D, x ∉ E → ∃ hx : x.val ∈ U,
      (m+7)/8 ≤ (survives (s x.val hx) D).card) :
    Nonempty (LocalLists (deleteVerts G D) E b Λ m) := by
  choose hx hc using fun x : Eligible E => hg x x.property
  let F := fun x : Eligible E => survives (s x.val.val (hx x)) D
  have he (x) : Nonempty (Fin ((m+7)/8) ↪ F x) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact hc x)
  let f := fun x => (he x).some
  let a := fun x i => s x.val.val (hx x) (f x i).val
  have ha (x i) : Disjoint (a x i).support D := (mem_filter.mp (f x i).property).2
  choose z hz using fun x i => restrictSwitch x.val (a x i) (ha x i)
  refine ⟨⟨z,?_,?_,?_⟩⟩
  · intro x i
    rw [hz]
    exact le_trans (card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      Subtype.val_injective.injOn) ((h _ (hx x)).1 _)
  · intro x i j he
    rw [hz,hz]
    apply Finset.disjoint_left.mpr
    intro y hi hj
    exact Finset.disjoint_left.mp ((h _ (hx x)).2
      (show (f x i).val ≠ (f x j).val from fun e => he ((f x).injective (Subtype.ext e))))
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · intro y
    refine le_trans (card_le_card_of_injOn (fun x => (⟨x.val.val,hx x⟩ : U)) ?_ ?_) (hl y.val)
    · intro x hx'
      obtain ⟨i,hi⟩ := (mem_filter.mp hx').2
      rw [hz] at hi
      exact mem_filter.mpr ⟨mem_attach ..,(f x i).val,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ he => Subtype.ext (Subtype.ext (congrArg (fun x : U => x.val) he))

omit [Fintype V] in
private theorem lossBound {I : Type*} [Fintype I] (s : I → Finset V)
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) (D : Finset V) :
    (univ.filter fun i => ¬ Disjoint (s i) D).card ≤ (univ.biUnion s ∩ D).card := by
  let F := univ.filter fun i => ¬ Disjoint (s i) D
  have h := disjointHit (fun i : F => s i.val)
    (fun _ _ he => hd (fun e => he (Subtype.ext e))) D (fun i => (mem_filter.mp i.property).2)
  rw [Fintype.card_coe] at h
  refine h.trans (card_le_card (inter_subset_inter ?_ (Subset.refl _)))
  exact biUnion_subset.mpr fun i _ => subset_biUnion_of_mem s (mem_univ i.val)

private theorem cliquePath (h : IsCompleteGraph G) (hne : u ≠ v) : IsHamiltonPath G u v := by
  suffices ∀ X : Finset V, ∀ a ∉ X, v ∉ X → a ≠ v →
      ∃ p : G.Walk a v, p.IsPath ∧ ∀ x, x ∈ p.support ↔ x = a ∨ x = v ∨ x ∈ X by
    obtain ⟨p,hp,hm⟩ := this (univ \ {u,v}) u (by simp) (by simp) hne
    exact ⟨p,hp,fun x => (hm x).mpr (by simp; tauto)⟩
  intro X
  induction X using Finset.induction_on with
  | empty =>
    intro a _ _ hn
    exact ⟨.cons (h _ _ hn) .nil,by simp [Walk.cons_isPath_iff,hn],by simp⟩
  | @insert x X hx ih =>
    intro a ha hv hn
    simp only [mem_insert,not_or] at ha hv
    obtain ⟨p,hp,hm⟩ := ih x hx hv.2 (Ne.symm hv.1)
    exact ⟨.cons (h _ _ ha.1) p,hp.cons (by simp [hm,ha.1,ha.2,hn]),
      by simp [hm,or_left_comm]⟩

private theorem extendEnds (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v)
    {x y : Eligible D} (hx : x ∈ restrictTo D (openNbr G u))
    (hy : y ∈ restrictTo D (openNbr G v)) (p : (deleteVerts G D).Walk x y) (hp : p.IsPath) :
    ∃ z : G.Walk u v, z.IsPath ∧ z.support.length = p.support.length + 2 ∧
      ∀ w, w ∈ z.support ↔ w = u ∨ w = v ∨ ∃ a ∈ p.support, a.val = w := by
  let g : deleteVerts G D →g G := ⟨Subtype.val,fun h => h⟩
  let q := p.map g
  have hq := hp.map (f := g) Subtype.val_injective
  have hm (w) : w ∈ q.support ↔ ∃ a ∈ p.support, a.val = w := by
    rw [show q = p.map g from rfl,Walk.support_map]; exact List.mem_map
  have hn (w) (hw : w ∈ D) : w ∉ q.support := by
    intro h
    obtain ⟨a,_,rfl⟩ := (hm w).mp h
    exact a.property hw
  have a : G.Adj u (g x) := (mem_filter.mp (mem_filter.mp hx).2).2
  have b : G.Adj v (g y) := (mem_filter.mp (mem_filter.mp hy).2).2
  refine ⟨.cons a (q.concat b.symm),(hq.concat (hn v hv) _).cons ?_,?_,?_⟩
  · rw [Walk.support_concat,List.mem_append,List.mem_singleton]; exact not_or.mpr ⟨hn u hu,hne⟩
  · simp [q,Walk.support_concat]
  · simp only [Walk.support_cons,Walk.support_concat,List.mem_cons,List.mem_append,hm,
      List.not_mem_nil,or_false]; intro; exact or_congr Iff.rfl or_comm

private theorem spanningEnds {N₁ N₂ : Finset V} (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (hG : IsTough G t) (hd : 1024*D.card ≤ t)
    (h₁ : t ≤ N₁.card) (h₂ : t ≤ N₂.card)
    (hb : 2 ≤ b) (hb' : b ≤ 16) (hl : b*Λ ≤ 256)
    (hm : 2^12 * Lparam n ≤ m) (L : LocalLists G D b Λ m) :
    ∃ x ∈ N₁, ∃ y ∈ N₂, x ≠ y ∧ IsHamiltonPath G x y := by
  by_cases hc : IsCompleteGraph G
  · have ht' : 2 ≤ t := by have := (localScale hn ht).2.2.1; exact_mod_cast
      (show (2 : ℝ) ≤ t by linarith)
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < N₁.card)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N₂ \ {x}).card by
      have := le_card_sdiff ({x} : Finset V) N₂
      rw [card_singleton] at this; omega)
    have he : x ≠ y := fun e => (mem_sdiff.mp hy).2 (mem_singleton.mpr e.symm)
    exact ⟨x,hx,y,(mem_sdiff.mp hy).1,he,cliquePath hc he⟩
  exact lemma_7_3_local_switches hn hV ht hG hc hd h₁ h₂ hb hb' hl hm L

private theorem endData {τ : ℝ} (hn : 3 ≤ Fintype.card V)
    (ht : 2^160 * (Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V) ≤ τ)
    (hg : IsTough G τ) (hc : ¬ IsCompleteGraph G) (hne : u ≠ v) :
    IsTough (deleteVerts G {u,v}) (⌊τ-1⌋₊ : ℝ) ∧
    ∀ x, ⌊τ-1⌋₊ ≤ (restrictTo {u,v} (openNbr G x)).card := by
  have he : ({u,v} : Finset V).card = 2 := by simp [hne]
  have hτ : 1 ≤ τ := by
    have h := theorem_1_3_floor hn ht
    have hp := (localScale hn h).2.2.1
    by_contra! h'
    rw [Nat.floor_of_nonpos (by linarith)] at hp
    norm_num at hp
  have hf := Nat.floor_le (by linarith : 0 ≤ τ-1)
  constructor
  · refine (hg.of_deleteVerts _ ?_).mono ?_ <;> rw [he] <;> push_cast <;> linarith
  · intro x
    have h := hg.min_degree_ge (by linarith) hc x
    unfold deg at h
    have hr := restrictedCard {u,v} (openNbr G x)
    rw [he] at hr
    have hr' : ((openNbr G x).card : ℝ) ≤ (restrictTo {u,v} (openNbr G x)).card + (2 : ℝ) :=
      by exact_mod_cast hr
    exact Nat.cast_le.mp (by linarith : (⌊τ-1⌋₊ : ℝ) ≤ (restrictTo {u,v} (openNbr G x)).card)

/-- Theorem 1.3(2), Hamilton-connectedness allowing exceptional roots. -/
theorem theorem_1_3_local_hc {τ : ℝ} {U : Finset V} (hn : 3 ≤ Fintype.card V)
    (ht : 2^160 * (Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V) ≤ τ)
    (hg : IsTough G τ) (bad : (univ \ U).card ≤ ⌊(τ-1)/1024⌋₊)
    (lists : LocalSwitchListHyp G U b Λ m) : IsHamiltonConnected G := by
  refine ⟨by rwa [Nat.card_eq_fintype_card],?_⟩
  intro u v hne
  by_cases hc : IsCompleteGraph G
  · exact cliquePath hc hne
  obtain ⟨hb,hb',hl,hm,s,hs,load⟩ := lists
  let D : Finset V := {u,v}
  let E : Finset (Eligible D) := univ.filter fun x => x.val ∉ U
  have ht' := theorem_1_3_floor hn ht
  have hE : 1024*E.card ≤ ⌊τ-1⌋₊ := by
    have he : E.card ≤ (univ \ U).card := card_le_card_of_injOn Subtype.val
      (fun _ h => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩) Subtype.val_injective.injOn
    by_cases h : 0 ≤ τ-1
    · apply Nat.le_floor
      have h' := (Nat.le_floor_iff (by positivity : 0 ≤ (τ-1)/1024)).mp (he.trans bad)
      push_cast; linarith
    · rw [Nat.floor_of_nonpos (by linarith)] at bad; omega
  obtain ⟨L⟩ := transferLists s hs load D E (by
    intro x hx
    have hx' : x.val ∈ U := by by_contra h; exact hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine ⟨hx',?_⟩
    have h := (lossBound _ (hs _ hx').2 D).trans (card_le_card inter_subset_right)
    have h' := card_filter_add_card_filter_not (s := univ)
      (fun i => Disjoint (s x.val hx' i).support D)
    rw [card_univ,Fintype.card_fin] at h'
    have := Lparam_ge_four hn
    have hd : D.card = 2 := by simp [D,hne]
    unfold survives; omega)
  obtain ⟨hq,hN⟩ := endData hn ht hg hc hne
  obtain ⟨x,hx,y,hy,_,p,hp,hcov⟩ := spanningEnds hn (Fintype.card_subtype_le _)
    ht' hq hE (hN u) (hN v) hb hb' hl hm L
  obtain ⟨q,hq',_,hm'⟩ := extendEnds (by simp [D] : u ∈ D) (by simp [D] : v ∈ D) hne hx hy p hp
  refine ⟨q,hq',fun w => (hm' w).mpr ?_⟩
  by_cases h : w ∈ D
  · simp [D] at h; tauto
  · exact .inr (.inr ⟨⟨w,h⟩,hcov _,rfl⟩)

end Deletion

section Almost

private theorem arrowSample (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (X : Finset V) (hx : X.card ≤ t) :
    (localLaw (∅ : Finset V)).prob (fun ω =>
      ¬ ((X ∩ pool ω).card : ℝ) < (t : ℝ)/512) ≤ exp (-(8*(Lparam n : ℝ))) := by
  let D := restrictTo ∅ X
  refine le_trans (FinDist.prob_mono _ ?_)
    (poolUpper D (a := (t : ℝ)/512) (by positivity) ?_)
  · intro ω hb h
    refine hb (lt_of_le_of_lt (Nat.cast_le.mpr ?_) h)
    apply card_le_card_of_surjOn Subtype.val
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    exact ⟨⟨y,notMem_empty _⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩,rfl⟩
  · have hh : (D.card : ℝ) ≤ t := Nat.cast_le.mpr
      ((card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
        Subtype.val_injective.injOn).trans hx)
    norm_num [localRate]; linarith [(localScale hn ht).2.1]

private def Deficit (G : SimpleGraph V) (P : Finset V) :=
  ∀ Z ⊆ P, 16*Z.card ≤ (Gamma G Z \ P).card

private theorem sampleDeficit (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (P : Finset V)
    (ho : ∀ x, ((A x ∩ P).card : ℝ) < (t : ℝ)/512)
    (hi : ∀ y, (((univ.filter fun x => y ∈ A x) ∩ P).card : ℝ) < (t : ℝ)/512) :
    Deficit G P := by
  intro Z hz
  let Y := Gamma G Z \ P
  have hl (x) (hx : x ∈ Z) : (t : ℝ)/32 ≤ (Y.filter fun y => y ∈ A x).card := by
    have h : A x \ P ⊆ Y.filter fun y => y ∈ A x := by
      intro y hy
      obtain ⟨hy,hp⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,x,hx,(mem_filter.mp (ha.adj x hy)).2⟩,hp⟩,hy⟩
    have he := card_sdiff_add_card_inter (A x) P
    rw [ha.outdeg] at he
    have h' : (t : ℝ) ≤ 8*(((A x \ P).card : ℝ)+(A x ∩ P).card)+8 := by
      norm_cast; omega
    exact le_trans (by linarith [ho x,(localScale hn ht).2.2.1]) (Nat.cast_le.mpr (card_le_card h))
  have hu (y) (_ : y ∈ Y) : ((Z.filter fun x => y ∈ A x).card : ℝ) ≤ (t : ℝ)/512 :=
    le_trans (Nat.cast_le.mpr (card_le_card fun x hx => mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,hz (mem_filter.mp hx).1⟩)) (hi y).le
  have h := countLoads Z Y (fun x y => y ∈ A x) hl hu
  have ht0 : (0 : ℝ) < t := by linarith [(localScale hn ht).2.2.1]
  have : 16*(Z.card : ℝ) ≤ Y.card := by
    apply le_of_mul_le_mul_left _ ht0; linarith only [h]
  exact_mod_cast this

private theorem almostSample (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t) (hG : IsTough G t)
    (hnc : ¬ IsCompleteGraph G) (ha : LocalArrows G t A)
    (h₁ : t ≤ N₁.card) (h₂ : t ≤ N₂.card) :
    ∃ B S Y, LocalSample G t A N₁ N₂ B S Y ∧ Deficit G (B ∪ S ∪ Y) := by
  have H := probAnd (lemma_7_1_sample hn hV ht hG hnc ha (D := ∅) (by simp) h₁ h₂)
    (probAnd (probAllBound _ _ (fun x => arrowSample hn ht (A x)
      ((ha.outdeg x).le.trans (Nat.div_le_self ..))))
      (probAllBound _ _ (fun y => arrowSample hn ht _ (ha.indeg y))))
  have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hV)
    (exp_pos _).le).trans (smallExp hn le_rfl)
  obtain ⟨ω,_,hw⟩ := FinDist.exists_of_prob_lt_one _ (H.trans_lt (by linarith only [h]))
  obtain ⟨hs,ho,hi⟩ := not_not.mp hw
  exact ⟨_,_,_,hs,sampleDeficit hn ht ha _ ho hi⟩

/-- The arrow count controls arbitrary subsets. Maximizing the size of a
set failing strict expansion therefore suffices for the two-copy Hall test. -/
private theorem trimPool {P U : Finset V} (hd : Deficit G P) (R : Finset V) (hr : R ⊆ P) :
    ∃ Z ⊆ R, Z.card ≤ U.card ∧
      ∀ J ⊆ R \ Z, 2*J.card ≤ (Gamma G J \ (P ∪ U)).card := by
  let N := fun I => Gamma G I \ (P ∪ U)
  obtain ⟨Z,hz,hmax⟩ := exists_max_image (R.powerset.filter fun I => (N I).card ≤ 2*I.card)
    card ⟨∅,mem_filter.mpr ⟨by simp,by simp [N,Gamma]⟩⟩
  obtain ⟨hz,hb⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz
  refine ⟨Z,hsub,?_,?_⟩
  · have h : Gamma G Z \ P ⊆ N Z ∪ U := by
      intro x hx
      simp only [N,mem_union,mem_sdiff] at *
      tauto
    have := (hd _ (hsub.trans hr)).trans ((card_le_card h).trans (card_union_le _ _))
    omega
  · intro J hj
    by_contra! hf
    have h : N (J ∪ Z) ⊆ N J ∪ N Z := by
      intro x hx
      obtain ⟨hg,hn⟩ := mem_sdiff.mp hx
      obtain ⟨y,hy,ha⟩ := (mem_filter.mp hg).2
      rcases mem_union.mp hy with h|h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,y,h,ha⟩,hn⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,y,h,ha⟩,hn⟩)
    have he := card_union_of_disjoint (show Disjoint J Z from
      Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (hj h)).2)
    have := (card_le_card h).trans (card_union_le _ _)
    change 2*J.card > (N J).card at hf
    have := hmax (J ∪ Z) (mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (hj.trans sdiff_subset) hsub),by omega⟩)
    omega

private theorem independentHall {W U I : Finset V}
    (hu : U ⊆ W) (hind : IsIndepSet G U)
    (hmax : ∀ J ⊆ W, IsIndepSet G J → J.card ≤ U.card)
    (hi : I ⊆ W) (hd : Disjoint I U) (hI : IsIndepSet G I) :
    I.card ≤ (Gamma G I ∩ U).card := by
  let R := U \ Gamma G I
  have h : IsIndepSet G (I ∪ R) := by
    have hn (x) (hx : x ∈ I) (y) (hy : y ∈ R) (ha : G.Adj x y) :=
      (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,x,hx,ha⟩)
    intro x hx y hy he ha
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hI hx hy he ha
    · exact hn x hx y hy ha
    · exact hn y hy x hx ha.symm
    · exact hind (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 he ha
  have hb := hmax _ (union_subset hi (sdiff_subset.trans hu)) h
  rw [card_union_of_disjoint (hd.mono_right sdiff_subset)] at hb
  rw [inter_comm]
  have := card_sdiff_add_card_inter U (Gamma G I)
  omega

private theorem seedSets (G : SimpleGraph V) (r : ℕ) (W : Finset V) :
    ∃ U : Fin r → Finset V, (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      (∀ i, U i ⊆ W) ∧ (∀ i, (U i).card ≤ indepNum G) ∧
      ∀ I ⊆ W, (∀ i, Disjoint I (U i)) → IsIndepSet G I →
        ∀ i, I.card ≤ (Gamma G I ∩ U i).card := by
  induction r generalizing W with
  | zero =>
    exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
      fun _ _ _ _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨A,hs,ha,hmax⟩ := maxIndependent G W
    obtain ⟨U,hp,hu,hc,hh⟩ := ih (W \ A)
    have d (i) : Disjoint (U i) A := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp (hu i h)).2
    refine ⟨Fin.cons A U,?_,?_,?_,?_⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_inj,ne_eq] at *
      · contradiction
      · exact (d _).symm
      · exact d _
      · exact hp hij
    · intro i; cases i using Fin.cases
      · exact hs
      · exact (hu _).trans sdiff_subset
    · intro i; cases i using Fin.cases
      · exact SimpleGraph.IsIndepSet.card_le_indepNum ha
      · exact hc _
    · intro I hi hd hI i
      have h0 : Disjoint I A := hd 0
      cases i using Fin.cases with
      | zero => exact independentHall hs ha hmax hi h0 hI
      | succ i =>
        exact hh I (fun _ h => mem_sdiff.mpr ⟨hi h,Finset.disjoint_left.mp h0 h⟩)
          (fun j => hd j.succ) hI i

private theorem matchInto (G : SimpleGraph V) (I T : Finset V)
    (h : ∀ J ⊆ I, J.card ≤ (Gamma G J ∩ T).card) :
    ∃ m : I → T, Function.Injective m ∧ ∀ x, G.Adj x.val (m x).val := by
  let N := fun x : I => (univ : Finset T).filter fun y => G.Adj x.val y.val
  obtain ⟨f,hf,ha⟩ := (hall_injection_of_nbr_card N).mpr (by
    intro J
    have hj := h (J.image Subtype.val) (image_subset_iff.mpr fun x _ => x.property)
    rw [card_image_of_injective _ Subtype.val_injective] at hj
    refine hj.trans (card_le_card_of_surjOn Subtype.val ?_)
    intro y hy
    obtain ⟨hy,ht⟩ := mem_inter.mp hy
    obtain ⟨x,hx,he⟩ := (mem_filter.mp hy).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨⟨y,ht⟩,mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,he⟩⟩,rfl⟩)
  exact ⟨f,hf,fun x => (mem_filter.mp (ha x)).2⟩

private theorem directLayer {W T : Finset V} (tree : PhysicalTree64 G T)
    (h : ∀ I ⊆ W, IsIndepSet G I → I.card ≤ (Gamma G I ∩ T).card) :
    Layer G W T T := by
  refine ⟨tree,Subset.refl _,?_⟩
  intro I hi hI
  obtain ⟨m,hm,ha⟩ := matchInto G I T (fun J hj => h _ (hj.trans hi)
    (fun _ hx _ hy he => hI (hj hx) (hj hy) he))
  exact ⟨m,Subtype.val,hm,⟨fun _ => .inl rfl,Subtype.property,Subtype.val_injective⟩,ha⟩

private theorem compressed {T U : Finset V} (ht : PhysicalTree64 G T)
    (hs : U ⊆ T) (hu : U.card ≤ indepNum G) (x : V) (hx : x ∈ T) :
    ∃ T' ⊆ T, insert x U ⊆ T' ∧ PhysicalTree64 G T' ∧
      T'.card ≤ 6*(indepNum G+1)+2*indepNum G := by
  let R := (univ : Finset T).filter fun y => y.val ∈ insert x U
  have hr : 1 ≤ R.card := card_pos.mpr ⟨⟨x,hx⟩,by simp [R]⟩
  have hb : R.card ≤ indepNum G+1 := by
    refine le_trans (card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      Subtype.val_injective.injOn) ((card_insert_le ..).trans (by omega))
  obtain ⟨H,hle,hH,hd⟩ := ht
  obtain ⟨T',hsub,hR,ht',hc⟩ := lemma_7_2_tree_compression G T H hle hH hd R hr
  exact ⟨T',hsub,fun y hy => hR ⟨y,insert_subset hx hs hy⟩
    (mem_filter.mpr ⟨mem_univ _,hy⟩),ht',by omega⟩

private theorem doubleMatch {P W R : Finset V}
    (h : ∀ J ⊆ R, 2*J.card ≤ (Gamma G J \ (P ∪ W)).card) :
    ∃ f : R × Bool → V, Function.Injective f ∧
      ∀ a, G.Adj a.1.val (f a) ∧ f a ∉ P ∪ W := by
  let N := fun a : R × Bool => openNbr G a.1.val \ (P ∪ W)
  obtain ⟨f,hf,ha⟩ := (hall_injection_of_nbr_card N).mpr (by
    intro I
    let J := I.image Prod.fst
    have hcard : I.card ≤ 2*(J.image Subtype.val).card := by
      rw [card_image_of_injective _ Subtype.val_injective,mul_comm]
      refine le_trans (card_le_card (t := J ×ˢ (univ : Finset Bool))
        (fun a h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩)) ?_
      simp
    refine hcard.trans ((h _ (image_subset_iff.mpr fun x _ => x.property)).trans (card_le_card ?_))
    intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,ha⟩ := (mem_filter.mp hy).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨a,h',rfl⟩ := mem_image.mp hz
    exact mem_biUnion.mpr ⟨a,h',mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,hn⟩⟩)
  exact ⟨f,hf,fun a => ⟨(mem_filter.mp (mem_sdiff.mp (ha a)).1).2,(mem_sdiff.mp (ha a)).2⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem internalPoint {a b x : V} {p : G.Walk u v} (hp : p.IsPath)
    (h : [a,x,b] <:+: p.support) : x ≠ u ∧ x ≠ v := by
  have aux {c d y z : V} {q : G.Walk c d} (hq : q.IsPath) (hi : [y,x,z] <:+: q.support) :
      x ≠ c := by
    have hh := hq.support_nodup
    rw [← q.cons_tail_support,List.nodup_cons] at hh
    intro he
    apply hh.1
    obtain ⟨l,r,hl⟩ := hi
    rw [← hl,← he]
    cases l <;> simp
  exact ⟨aux hp h,aux hp.reverse (by simpa using h.reverse)⟩

private theorem matchedForest {P W R : Finset V} (hr : R ⊆ P)
    (h : ∀ J ⊆ R, 2*J.card ≤ (Gamma G J \ (P ∪ W)).card) :
    let X := univ \ (P ∪ W)
    ∃ F : Finset (Segment G), Stage F (X ∪ R) (X ∪ R) X ∅ := by
  intro X
  obtain ⟨f,hf,ha⟩ := doubleMatch h
  have sep (a) (x : R) : f a ≠ x.val := by
    intro e
    exact (ha a).2 (mem_union_left _ (e.symm ▸ hr x.property))
  let p := fun x : R => (⟨f (x,false),f (x,true),fun e => by have := hf e; simp at this,
    .cons (ha (x,false)).1.symm (.cons (ha (x,true)).1 .nil),
    by simp [Walk.cons_isPath_iff,sep,hf.eq_iff, (ha (x,true)).1.ne]⟩ : NontrivialPath G)
  have mem (x : R) (y : V) : y ∈ (p x).vertSet ↔
      y = f (x,false) ∨ y = x.val ∨ y = f (x,true) := by simp [p,NontrivialPath.vertSet]
  let K := univ.image p
  have hs (q) (hq : q ∈ K) : q.vertSet ⊆ X ∪ R := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    intro y hy
    have hh (a) : f a ∈ X := mem_sdiff.mpr ⟨mem_univ _,(ha a).2⟩
    rcases (mem x y).mp hy with rfl|rfl|rfl
    · exact mem_union_left _ (hh _)
    · exact mem_union_right _ x.property
    · exact mem_union_left _ (hh _)
  have hd (q) (hq : q ∈ K) (r) (hr : r ∈ K) (hne : q ≠ r) :
      Disjoint q.vertSet r.vertSet := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    obtain ⟨y,_,rfl⟩ := mem_image.mp hr
    have hn : x ≠ y := fun e => hne (congrArg p e)
    apply Finset.disjoint_left.mpr
    intro z hx hy
    rw [mem] at hx hy
    rcases hx with rfl|rfl|rfl <;>
      simp [hf.eq_iff,hn,sep,Ne.symm (sep _ x)] at hy
  obtain ⟨F,hF,_,hsep⟩ := exists_min_path_forest_with_bases _ _ hs hd
  have inside := fun q hq y hy => (hF.2.1 y).mpr ⟨q,hq,hy⟩
  refine ⟨F,hF.1,fun x hx => (hF.2.1 _).mp hx,by simp,inside,?_,hsep⟩
  intro q hq x hx
  have hm : x ∈ q.walk.support := hx.elim
    (fun e => e.symm ▸ q.walk.start_mem_support) (fun e => e.symm ▸ q.walk.end_mem_support)
  rcases mem_union.mp (inside q hq _ hm) with h|h
  · exact h
  let a : R := ⟨x,h⟩
  obtain ⟨r,hr,hc⟩ := hF.2.2 (p a) (mem_image_of_mem _ (mem_univ _))
  have hmid {y z} (hi : [y,x,z] <:+: r.walk.support) : False := by
    have he := hF.1 q hq r hr x hm (hi.subset (by simp))
    have hn := internalPoint r.simple hi
    exact hx.elim (fun e => hn.1 (e.trans (congrArg Segment.start he)))
      (fun e => hn.2 (e.trans (congrArg Segment.finish he)))
  rcases hc with hc|hc
  · exact (hmid (y := f (a,false)) (z := f (a,true)) hc).elim
  · exact (hmid (y := f (a,true)) (z := f (a,false)) (by simpa [p,a] using hc)).elim

omit [Fintype V] in
private theorem alphaTwo (hc : ¬ IsCompleteGraph G) [Finite V] : 2 ≤ indepNum G := by
  unfold IsCompleteGraph at hc
  push Not at hc
  obtain ⟨x,y,hn,ha⟩ := hc
  have hi : IsIndepSet G {x,y} := by
    intro a h b k e
    simp only [mem_coe,mem_insert,mem_singleton] at h k
    rcases h with rfl|rfl <;> rcases k with rfl|rfl
    · exact (e rfl).elim
    · exact ha
    · exact fun h => ha h.symm
    · exact (e rfl).elim
  simpa [hn] using SimpleGraph.IsIndepSet.card_le_indepNum hi

/-- Retain one colour representative in every compressed tree, choosing the
prescribed neighbours in the two closing trees. This also handles empty extra seeds. -/
private theorem smallTrees (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (ha : LocalArrows G t A) (hs : LocalSample G t A N₁ N₂ B S Y)
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    let P := B ∪ S ∪ Y
    ∃ W : Finset V, W.card ≤ local_r n * indepNum G ∧
    ∃ T : Fin (local_r n) → Finset V, (Pairwise fun i j => Disjoint (T i) (T j)) ∧
      u ∈ T (localLeft n) ∧ v ∈ T (localRight n) ∧ W ⊆ univ.biUnion T ∧
      ∀ i, Layer G (univ \ (P ∪ W)) (T i) (T i) ∧ T i ⊆ P ∪ W ∧
        (T i).card ≤ 6*(indepNum G+1)+2*indepNum G := by
  intro P
  obtain ⟨C,hc,trees⟩ := lemma_7_1_colored_trees hn ht ha hs hu hv hne
  obtain ⟨U,hp,hU,hu',hh⟩ := seedSets G (local_r n) (univ \ P)
  obtain ⟨T,hT,htree⟩ := trees U hp hU
  let W := univ.biUnion U
  have hw : W.card ≤ local_r n * indepNum G := by
    simpa using card_biUnion_le_card_mul univ U _ (fun i _ => hu' i)
  choose c hmem using hc.ne
  let x := fun i => if i = localLeft n then u else if i = localRight n then v else c i
  have hx (i) : x i ∈ C i := by
    unfold x
    split_ifs with e e'
    · rw [e]; exact hc.left
    · rw [e']; exact hc.right
    · exact hmem _
  choose D hD hsub htr hsize using fun i => compressed (htree i).1
    (subset_union_right.trans (htree i).2.1) (hu' i) (x i)
    ((htree i).2.1 (mem_union_left _ (hx i)))
  have huD (i) : U i ⊆ D i := (subset_insert ..).trans (hsub i)
  refine ⟨W,hw,D,fun i j hij => (hT hij).mono (hD _) (hD _),?_,?_,?_,?_⟩
  · simpa [x] using hsub (localLeft n) (mem_insert_self ..)
  · simpa [x,localRight,localLeft] using hsub (localRight n) (mem_insert_self ..)
  · exact biUnion_subset.mpr fun i _ => (huD i).trans (subset_biUnion_of_mem D (mem_univ _))
  · intro i
    refine ⟨directLayer (htr i) ?_,(hD i).trans ((htree i).2.2.1.trans ?_),hsize i⟩
    · intro I hi hI
      have k (z) (hz : z ∈ I) := mem_sdiff.mp (hi hz)
      refine (hh I ?_ ?_ hI i).trans (card_le_card (inter_subset_inter (Subset.refl _) (huD i)))
      · exact fun z hz => mem_sdiff.mpr ⟨mem_univ _,fun h => (k z hz).2 (mem_union_left _ h)⟩
      · exact fun j => Finset.disjoint_left.mpr fun z hz hj =>
          (k z hz).2 (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩))
    · intro z hz
      rcases mem_union.mp hz with hz|hz
      · rcases mem_union.mp hz with h|h
        · have hS : z ∈ S := hc.cover ▸ mem_biUnion.mpr ⟨i,mem_univ _,h⟩
          exact mem_union_left _ (mem_union_left _ (mem_union_right _ hS))
        · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hz))

private theorem enoughRest (hn : 3 ≤ n) (ht : 2^158 * Lparam n * Aparam n ≤ t)
    (hg : IsTough G t) (hc : ¬ IsCompleteGraph G) {P W : Finset V}
    (hp : Fintype.card V ≤ 2*(univ \ P).card) (hw : W.card ≤ local_r n * indepNum G) :
    (univ \ (P ∪ W)).Nonempty := by
  have hr : 4*local_r n ≤ t := by
    have hl := Lparam_ge_four hn
    have h : 2^158 * Lparam n ≤ t := by exact_mod_cast (localScale hn ht).2.1
    unfold local_r; omega
  have h : indepNum G * (t+1) ≤ Fintype.card V := by
    exact_mod_cast hg.indepNum_le (by positivity) hc
  have ha := alphaTwo hc
  have h' := Nat.mul_le_mul_right (indepNum G) hr
  rw [mul_assoc,mul_comm t] at h'
  rw [mul_add,mul_one] at h
  have sub : univ \ P ⊆ (univ \ (P ∪ W)) ∪ W := by
    intro y hy
    simp only [mem_sdiff,mem_union] at hy ⊢; tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  apply card_pos.mp; omega

private theorem almostInner (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^158 * Lparam n * Aparam n ≤ t) (hG : IsTough G t)
    (hnc : ¬ IsCompleteGraph G) (h₁ : t ≤ N₁.card) (h₂ : t ≤ N₂.card) :
    ∃ x ∈ N₁, ∃ y ∈ N₂, ∃ p : G.Walk x y, p.IsPath ∧
      Fintype.card V - p.support.length ≤ 12 * local_r n * indepNum G := by
  obtain ⟨A,ha⟩ := lemma_7_1_arrows hG hnc
  obtain ⟨B,S,Y,hs,defic⟩ := almostSample hn hV ht hG hnc ha h₁ h₂
  obtain ⟨x,hx,y,hy,hne⟩ := hs.ends
  obtain ⟨W,hw,T,hT,hu,hv,hsub,hl⟩ := smallTrees hn ht ha hs
    (mem_inter.mp hx).2 (mem_inter.mp hy).2 hne
  let P := B ∪ S ∪ Y
  let D := univ.biUnion T
  let X := univ \ (P ∪ W)
  obtain ⟨Z,hz,hzc,hh⟩ := trimPool (U := W) defic (P \ D) sdiff_subset
  let R := (P \ D) \ Z
  obtain ⟨F,hF⟩ := matchedForest (sdiff_subset.trans sdiff_subset) hh
  have hd' (i) : Disjoint (X ∪ R) (T i) := by
    apply Finset.disjoint_left.mpr
    intro z h hi
    rcases mem_union.mp h with h|h
    · exact (mem_sdiff.mp h).2 ((hl i).2.1 hi)
    · exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  obtain ⟨p,hp,hcov,_⟩ := joinLayers hn hV hF
    ((enoughRest hn ht hG hnc hs.size hw).mono subset_union_left)
    (fun i => (hl i).1) hT hd' hu hv
  refine ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,p,hp,?_⟩
  have cover : univ ⊆ p.support.toFinset ∪ (D ∪ Z) := by
    intro z _
    by_cases h : z ∈ D ∪ Z
    · exact mem_union_right _ h
    simp only [mem_union,not_or] at h
    refine mem_union_left _ (List.mem_toFinset.mpr (hcov z ?_))
    by_cases he : z ∈ P
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,h.1⟩,h.2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,fun hh =>
        (mem_union.mp hh).elim he (fun hw => h.1 (hsub hw))⟩)
  have hcard := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at hcard
  have hD := card_biUnion_le_card_mul univ T _ (fun i _ => (hl i).2.2)
  rw [card_univ,Fintype.card_fin] at hD
  have hbound : D.card ≤ 11*local_r n*indepNum G := by
    rw [mul_comm 11, mul_assoc]
    exact hD.trans (Nat.mul_le_mul_left _ (by have := alphaTwo hnc; omega))
  have := card_union_le D Z
  have := List.toFinset_card_le p.support
  rw [mul_assoc]
  rw [mul_assoc] at hbound
  omega

private theorem alphaDelete (G : SimpleGraph V) (D : Finset V) :
    indepNum (deleteVerts G D) ≤ indepNum G := by
  obtain ⟨I,hi⟩ := exists_isNIndepSet_indepNum (G := deleteVerts G D)
  have h : IsIndepSet G (I.image Subtype.val) := by
    intro x hx y hy hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact hi.isIndepSet ha hb (fun e => hn (congrArg Subtype.val e))
  have h' := SimpleGraph.IsIndepSet.card_le_indepNum h
  rw [card_image_of_injective _ Subtype.val_injective,hi.card_eq] at h'
  exact h'

private theorem coveredLength {p : G.Walk u v} (h : ∀ x, x ∈ p.support) :
    Fintype.card V ≤ p.support.length := by
  rw [← card_univ]
  exact le_trans (card_le_card (t := p.support.toFinset) fun x _ => List.mem_toFinset.mpr (h x))
    (List.toFinset_card_le _)

private theorem innerComplete (hc : IsCompleteGraph G)
    (h₁ : 2 ≤ N₁.card) (h₂ : 2 ≤ N₂.card) :
    ∃ x ∈ N₁, ∃ y ∈ N₂, ∃ p : G.Walk x y, p.IsPath ∧
      Fintype.card V - p.support.length ≤ 12 * local_r n * indepNum G := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < N₁.card)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (N₂ \ {x}).card by
    have := le_card_sdiff ({x} : Finset V) N₂
    rw [card_singleton] at this; omega)
  have he : x ≠ y := fun e => (mem_sdiff.mp hy).2 (mem_singleton.mpr e.symm)
  obtain ⟨p,hp,hm⟩ := cliquePath hc he
  exact ⟨x,hx,y,(mem_sdiff.mp hy).1,p,hp,by have := coveredLength hm; omega⟩

private theorem longAlmost (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (2^160*(Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V)))
    (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ 3 ≤ p.support.length ∧
      Fintype.card V - p.support.length ≤ 12 * local_r (Fintype.card V) * indepNum G := by
  by_cases hc : IsCompleteGraph G
  · obtain ⟨p,hp,hm⟩ := cliquePath hc hne
    have := coveredLength hm
    exact ⟨p,hp,by omega,by omega⟩
  let D : Finset V := {u,v}
  let Q := deleteVerts G D
  let n := Fintype.card V
  have ht := theorem_1_3_floor hn le_rfl
  obtain ⟨hq,hN⟩ := endData hn le_rfl hg hc hne
  have h2 : 2 ≤ ⌊2^160 * (Lparam n : ℝ)*Aparam n-1⌋₊ := by
    have h := (localScale hn ht).2.2.1
    exact_mod_cast (show (2 : ℝ) ≤ (⌊2^160 * (Lparam n : ℝ)*Aparam n-1⌋₊ : ℝ) by
      unfold n; linarith)
  have H : ∃ x ∈ restrictTo D (openNbr G u), ∃ y ∈ restrictTo D (openNbr G v),
      ∃ p : Q.Walk x y, p.IsPath ∧ Fintype.card (Eligible D) - p.support.length ≤
        12 * local_r n * indepNum Q := by
    by_cases h : IsCompleteGraph Q
    · exact innerComplete h (h2.trans (hN u)) (h2.trans (hN v))
    · exact almostInner hn (Fintype.card_subtype_le _) ht hq h (hN u) (hN v)
  obtain ⟨x,hx,y,hy,p,hp,hb⟩ := H
  obtain ⟨z,hz,hl,_⟩ := extendEnds (by simp [D] : u ∈ D) (by simp [D] : v ∈ D) hne hx hy p hp
  have hcard : Fintype.card (Eligible D) = n - 2 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ D),Fintype.card_coe]
    simp [n,D,hne]
  have hα := hb.trans (Nat.mul_le_mul_left _ (alphaDelete G D))
  refine ⟨z,hz,by rw [hl,Walk.length_support]; omega,?_⟩
  rw [hcard] at hα
  rw [hl]
  exact (show n - (p.support.length + 2) ≤ n - 2 - p.support.length by omega).trans hα

/-- Theorem 1.3(1), a simple path with prescribed endpoints. -/
theorem theorem_1_3_almost_spanning (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (2^160*(Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V)))
    (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ Fintype.card V - p.support.length ≤
      12 * (256 * Lparam (Fintype.card V) + 2) * indepNum G := by
  obtain ⟨p,hp,_,h⟩ := longAlmost hn hg hne
  exact ⟨p,hp,h⟩

omit [Fintype V] [DecidableEq V] in
private theorem closeEdge {p : G.Walk u v} (hp : p.IsPath) (hl : 3 ≤ p.support.length)
    (ha : G.Adj v u) : (Walk.cons ha p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp,?_⟩
  cases p with
  | nil => simp at hl
  | @cons a w b h q =>
    have hu := (Walk.cons_isPath_iff _ _).mp hp
    rw [Walk.edges_cons,List.mem_cons]
    rintro he
    rcases he with he|he
    · rcases Sym2.eq_iff.mp he with h'|⟨e,_⟩
      · exact ha.ne h'.1
      subst w
      cases q with
      | nil => simp at hl
      | cons h r => exact ((Walk.cons_isPath_iff _ _).mp hu.1).2 r.end_mem_support
    · exact hu.2 (Walk.mem_support_of_mem_edges he (by simp))

/-- The cycle contains the prescribed edge. Count distinct support vertices
so the repeated initial vertex is counted only once. -/
theorem theorem_1_3_almost_spanning_cycle (hn : 3 ≤ Fintype.card V)
    (hg : IsTough G (2^160*(Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V)))
    (ha : G.Adj u v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ s(u,v) ∈ c.edges ∧ Fintype.card V - c.support.toFinset.card ≤
      12 * (256 * Lparam (Fintype.card V) + 2) * indepNum G := by
  obtain ⟨p,hp,hl,h⟩ := longAlmost hn hg ha.ne.symm
  refine ⟨.cons ha p,closeEdge hp hl ha,by simp,?_⟩
  rw [Walk.support_cons,List.toFinset_cons,insert_eq_of_mem
    (List.mem_toFinset.mpr p.end_mem_support),List.toFinset_card_of_nodup hp.support_nodup]
  exact h

end Almost

section Routing

variable {τ p z : ℝ} {D : Finset V}

private def Core (G : SimpleGraph V) (z : ℝ) (A : Finset V) :=
  IsTough (induceFinset G A) (2*z) ∧
  ∀ I, IsIndepSet G I → 2*z*I.card ≤ (Gamma G I ∩ A).card

private theorem coreSample (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^180 * (Lparam n : ℝ) * Aparam n ≤ τ) (hg : IsTough G τ)
    (hnc : ¬IsCompleteGraph G) (hd : (D.card : ℝ) ≤ τ/2)
    (hp : 1/128 ≤ p) (hp' : p ≤ 1)
    (hz : 2*z ≤ p^2*(τ/2)/1024) (hz' : 2*z ≤ p*τ/4) :
    (bernoulliSubsetDist (Eligible D) p (by linarith) hp').prob
      (fun ω => ¬ Core G z (liftSet (subsetOfBool ω))) ≤ 1/500 := by
  have ht' : 2^180 * (Lparam n : ℝ) ≤ τ := by
    have ha : (3 : ℝ) ≤ Aparam n := by exact_mod_cast Aparam_ge_three hn
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (Lparam n))]
  have hτ : 0 < τ := by
    have hl : (4 : ℝ) ≤ Lparam n := by exact_mod_cast Lparam_ge_four hn
    linarith
  have hp0 : 0 < p := by linarith
  have hq : IsTough (deleteVerts G D) (τ/2) :=
    (hg.of_deleteVerts _ (by linarith)).mono (by linarith)
  have h1 := lemma_4_1_thinning hn ((Fintype.card_subtype_le _).trans hV)
    (by linarith) hq hp0 hp' (by
      have h : (1/128 : ℝ)^2 ≤ p^2 := pow_le_pow_left₀ (by norm_num) hp _
      linarith [mul_le_mul_of_nonneg_right h hτ.le])
  have h2 := sampleExpand hn hV hg hnc hτ.le hd hp0 hp'
    (by linarith [mul_le_mul_of_nonneg_right hp hτ.le])
  refine le_trans (FinDist.prob_mono _ ?_) ((probAnd h1 h2).trans ?_)
  · rintro ω hb ⟨h,k⟩
    exact hb ⟨(liftTough _ h).mono hz,fun I hi =>
      (mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg _)).trans (k I hi)⟩
  · exact (add_le_add (smallPower hn).1 (smallPower hn).2).trans (by norm_num)

private theorem flipped (V : Type*) [Fintype V] [DecidableEq V] (E : (V → Bool) → Prop) :
    (bernoulliSubsetDist V (1/128) (by norm_num) (by norm_num)).prob
      (fun ω => E (fun x => !(ω x))) =
    (bernoulliSubsetDist V (127/128) (by norm_num) (by norm_num)).prob E := by
  apply iidLaw _ _ Bool.not
  intro b
  cases b <;> norm_num [FinDist.prob,FinDist.bernoulli]

private theorem avoidHeavy (X : Finset V) (hx : X.card ≤ 16*m) :
    (bernoulliSubsetDist (Eligible D) (1/128) (by norm_num) (by norm_num)).prob
      (fun ω => ¬ ((X ∩ liftSet (subsetOfBool ω)).card : ℝ) < 3*m/8) ≤
      exp (-((m : ℝ)/8)) := by
  let R := restrictTo D X
  have hr : (R.card : ℝ) ≤ 16*(m : ℝ) := by
    exact_mod_cast (card_le_card_of_injOn Subtype.val
      (s := R) (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn).trans hx
  have H := exp_tail_indep_upper
    (fun _ : Eligible D => FinDist.bernoulli (1/128) (by norm_num) (by norm_num))
    (fun v b => if v ∈ R ∧ b = true then 1 else 0)
    (by intros; split <;> simp) (coinMean R (by norm_num) (by norm_num)) (3*m/8)
  refine le_trans (FinDist.prob_mono _ ?_) (H.trans ?_)
  · intro ω hw
    rw [coinSum,interLift]
    exact le_of_not_gt hw
  · rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ln2_gt_two_thirds.le (Nat.cast_nonneg (α := ℝ) m)]

/-- A lower routing rate lets us count the sampled vertices of each
support union directly, even when supports have sixteen vertices. -/
private theorem splitForRoutes (hn : 3 ≤ n) (hV : Fintype.card V ≤ n)
    (ht : 2^180 * (Lparam n : ℝ) * Aparam n ≤ τ) (hg : IsTough G τ)
    (hnc : ¬IsCompleteGraph G) (hd : (D.card : ℝ) ≤ τ/2)
    (hm : 2^12*Lparam n ≤ m) (X : V → Finset V) (hx : ∀ x, (X x).card ≤ 16*m) :
    ∃ A B : Finset V, Core G (τ/2^26) A ∧ Core G (τ/2^13) B ∧
      Disjoint B (A ∪ D) ∧ Disjoint A D ∧ ∀ x, ((X x ∩ A).card : ℝ) < 3*m/8 := by
  have hτ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤ 2^180 * (Lparam n : ℝ)*Aparam n).trans ht
  have h1 := coreSample hn hV ht hg hnc hd (p := 1/128) le_rfl (by norm_num)
    (z := τ/2^26) (by norm_num; linarith) (by linarith)
  have h2 := coreSample hn hV ht hg hnc hd (p := 127/128) (by norm_num) (by norm_num)
    (z := τ/2^13) (by norm_num; linarith) (by linarith)
  rw [← flipped] at h2
  have h3 := probAllBound _ _ (fun x => avoidHeavy (D := D) (X x) (hx x))
  have h := probAnd h1 (probAnd h2 h3)
  have hh : (m : ℝ) ≥ 2^12*(Lparam n : ℝ) := by exact_mod_cast hm
  have hs := smallExp hn (a := (m : ℝ)/8) (by linarith)
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hV) (exp_pos (-((m : ℝ)/8))).le
  obtain ⟨ω,_,hw⟩ := FinDist.exists_of_prob_lt_one _ (h.trans_lt (by linarith only [he,hs]))
  obtain ⟨hA,hB,hx'⟩ := not_not.mp hw
  refine ⟨_,_,hA,hB,?_,?_,hx'⟩
  case refine_2 =>
    apply Finset.disjoint_left.mpr
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact x.property
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rcases mem_union.mp hy' with h|h
  · obtain ⟨z,hz,he⟩ := mem_image.mp h
    obtain rfl := Subtype.ext he
    simp [subsetOfBool] at hx hz
    rw [hz] at hx; contradiction
  · exact x.property h

private def totalSupport (s : ∀ w : V, Fin m → Switch G w) (w : V) :=
  univ.biUnion fun i => (s w i).support

private theorem fewLosses (s : ∀ w : V, Fin m → Switch G w)
    (hl : ∀ y, (univ.filter fun w => y ∈ totalSupport s w).card ≤ Λ*m)
    (hm : 0 < m) (D : Finset V) :
    (univ.filter fun w => m < 2*(totalSupport s w ∩ D).card).card ≤ 2*Λ*D.card := by
  let E := univ.filter fun w => m < 2*(totalSupport s w ∩ D).card
  have h := countLoads E D (fun w y => y ∈ totalSupport s w)
    (l := (m : ℝ)/2) (u := (Λ : ℝ)*m) (by
      intro x hx
      rw [div_le_iff₀ (by norm_num)]
      have hb := (mem_filter.mp hx).2
      have hc : (totalSupport s x ∩ D).card ≤ (D.filter fun y => y ∈ totalSupport s x).card :=
        card_le_card fun _ h => mem_filter.mpr ⟨(mem_inter.mp h).2,(mem_inter.mp h).1⟩
      norm_cast; omega) (by
      intro y _
      exact_mod_cast (card_le_card (filter_subset_filter _ (subset_univ E))).trans (hl y))
  have h' : (E.card : ℝ) ≤ 2*(Λ : ℝ)*D.card := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < m)
    linarith only [h]
  exact_mod_cast h'

private theorem leftoverLists (s : ∀ w : V, Fin m → Switch G w)
    (hs : ∀ w, (∀ i, (s w i).support.card ≤ b) ∧
      Pairwise fun i j => Disjoint (s w i).support (s w j).support)
    (hl : ∀ y, (univ.attach.filter fun x : (univ : Finset V) =>
      ∃ i, y ∈ (s x.val i).support).card ≤ Λ*m)
    (hm : 0 < m) (D A X : Finset V) (hX : X ⊆ A ∪ D)
    (ha : ∀ w, ((totalSupport s w ∩ A).card : ℝ) < 3*m/8) :
    ∃ E : Finset (Eligible X), E.card ≤ 2*Λ*D.card ∧
      Nonempty (LocalLists (deleteVerts G X) E b Λ m) := by
  let E := univ.filter fun w : Eligible X => m < 2*(totalSupport s w.val ∩ D).card
  have hload (y) : (univ.filter fun w => y ∈ totalSupport s w).card ≤ Λ*m := by
    refine le_trans (card_le_card_of_injOn (fun w => (⟨w,mem_univ _⟩ : (univ : Finset V))) ?_
      (fun _ _ _ _ he => congrArg Subtype.val he)) (hl y)
    intro w hw
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_attach ..,i,hi⟩
  refine ⟨E,le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      (fewLosses s hload hm D),transferLists (fun w _ => s w) (fun w _ => hs w) hl X E ?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x hx
    refine ⟨mem_univ _,?_⟩
    let w := x.val
    let R := totalSupport s w
    have hd : 2*(R ∩ D).card ≤ m := le_of_not_gt fun h =>
      hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have ha' : (R ∩ A).card*8 < 3*m := by
      exact_mod_cast (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp (ha w)
    have sub : R ∩ X ⊆ (R ∩ A) ∪ (R ∩ D) := by
      intro y hy
      obtain ⟨hy,h⟩ := mem_inter.mp hy
      exact mem_union.mpr ((mem_union.mp (hX h)).imp (fun k => mem_inter.mpr ⟨hy,k⟩)
        (fun k => mem_inter.mpr ⟨hy,k⟩))
    have hh := (lossBound _ (hs w).2 X).trans ((card_le_card sub).trans (card_union_le _ _))
    have he := card_filter_add_card_filter_not (s := univ)
      (fun i => Disjoint (s w i).support X)
    rw [card_univ,Fintype.card_fin] at he
    change (m+7)/8 ≤ (survives (s w) X).card
    unfold survives; omega

private theorem coreAfter (h : Core G z B) (hz : 0 ≤ z) (hd : Disjoint B D) :
    IsTough (deleteVerts G D) z ∧ ∀ x, 2*z ≤ (restrictTo D (openNbr G x)).card := by
  let U := univ \ D
  have sub : B ⊆ U := fun _ hx => mem_sdiff.mpr ⟨mem_univ _,Finset.disjoint_left.mp hd hx⟩
  let e : induceFinset G U ≃g deleteVerts G D :=
    { toFun := fun x => ⟨x,(mem_sdiff.mp x.property).2⟩
      invFun := fun x => ⟨x,mem_sdiff.mpr ⟨mem_univ _,x.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨transportTough e (lemma_4_1_stability hz h.1 h.2 sub),?_⟩
  intro x
  have hg := h.2 {x} (by
    intro a ha b hb hn
    exact (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim)
  rw [card_singleton,Nat.cast_one,mul_one] at hg
  refine hg.trans (Nat.cast_le.mpr (card_le_card_of_surjOn Subtype.val ?_))
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
  have h' : y ∈ openNbr G x := by simpa [Gamma,openNbr] using h₁
  exact ⟨⟨y,Finset.disjoint_left.mp hd h₂⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩

variable {k : ℕ}

/-- Stability allows the prescribed terminals to be included in the routing
graph before applying ordinary linkage. -/
private theorem routePairs {A : Finset V} (hz : 32*(k : ℝ) ≤ z) (hA : Core G z A) (U : Finset V)
    (hu : A ⊆ U) (s t : Fin k → V) (hs : Function.Injective s) (ht : Function.Injective t)
    (hd : ∀ i j, s i ≠ t j) (h₁ : ∀ i, s i ∈ U) (h₂ : ∀ i, t i ∈ U) :
    ∃ P : ∀ i, G.Walk (s i) (t i), (∀ i, (P i).IsPath) ∧
      (Pairwise fun i j => ∀ x ∈ (P i).support, x ∉ (P j).support) ∧
      ∀ i, ∀ x ∈ (P i).support, x ∈ U := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  let a : Fin k → U := fun i => ⟨s i,h₁ i⟩
  let b : Fin k → U := fun i => ⟨t i,h₂ i⟩
  have ha : Function.Injective a := fun _ _ e => hs (congrArg Subtype.val e)
  have hb : Function.Injective b := fun _ _ e => ht (congrArg Subtype.val e)
  have hab (i j) : a i ≠ b j := fun e => hd i j (congrArg Subtype.val e)
  have hL : IsKLinked (induceFinset G U) k := by
    by_cases hc : IsCompleteGraph (induceFinset G U)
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
    exact ordinary_linkage_of_tough (by omega) hc
      ((lemma_4_1_stability ((by positivity : (0 : ℝ) ≤ 32*k).trans hz)
        hA.1 hA.2 hu).mono hz)
  obtain ⟨Q,hq,hdq⟩ := hL.2 a b ha hb hab
  let g : induceFinset G U →g G := ⟨Subtype.val,fun h => h⟩
  refine ⟨fun i => (Q i).map g,fun i => (hq i).map (f := g) Subtype.val_injective,?_,?_⟩
  · intro i j hij x hx hy
    rw [Walk.support_map] at hx hy
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz',he⟩ := List.mem_map.mp hy
    obtain rfl := (show Function.Injective g from Subtype.val_injective) he
    exact hdq hij _ hy' hz'
  · intro i x hx
    rw [Walk.support_map] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.property

private theorem lastRoute (hn : 3 ≤ Fintype.card V)
    (ht : 2^180 * (Lparam (Fintype.card V) : ℝ) * Aparam (Fintype.card V) ≤ τ)
    (hk : (k : ℝ) ≤ τ/2^36) (hB : Core G (τ/2^13) B)
    (hb : 2 ≤ b) (hb' : b ≤ 16) (hl : b*Λ ≤ 256)
    (hm : 2^12 * Lparam (Fintype.card V) ≤ m)
    (s : ∀ w : V, Fin m → Switch G w)
    (hs : ∀ w, (∀ i, (s w i).support.card ≤ b) ∧
      Pairwise fun i j => Disjoint (s w i).support (s w j).support)
    (load : ∀ y, (univ.attach.filter fun x : (univ : Finset V) =>
      ∃ i, y ∈ (s x.val i).support).card ≤ Λ*m)
    (D A X : Finset V) (hD : D.card ≤ 2*k) (hX : X ⊆ A ∪ D)
    (ha : ∀ w, ((totalSupport s w ∩ A).card : ℝ) < 3*m/8)
    (hd : Disjoint B X) (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧
      ∀ w, w ∈ p.support ↔ w = u ∨ w = v ∨ w ∉ X := by
  have hτ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤
    2^180 * (Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V)).trans ht
  have hΛ : Λ ≤ 128 := by have := (Nat.mul_le_mul_right Λ hb).trans hl; omega
  obtain ⟨_,ht',hT,hbad⟩ := theorem_1_3_linkage_thresholds hn ht hk (by positivity)
    (Λ := Λ) (by exact_mod_cast hΛ)
  obtain ⟨E,hE,⟨L⟩⟩ := leftoverLists s hs load
    (by have := Lparam_ge_four hn; omega) D A X hX ha
  have he : 1024*E.card ≤ ⌊τ/2^14⌋₊ := by
    have h : E.card ≤ 4*Λ*k := hE.trans ((Nat.mul_le_mul_left _ hD).trans (by
      exact le_of_eq (by ring)))
    have h' : (E.card : ℝ) ≤ 4*(Λ : ℝ)*k := by exact_mod_cast h
    have hr : (1024 : ℝ)*E.card ≤ (⌊τ/2^14⌋₊ : ℝ) := by linarith only [h',hbad]
    exact_mod_cast hr
  obtain ⟨hg,hN⟩ := coreAfter hB (by positivity) hd
  have hn' (x) : ⌊τ/2^14⌋₊ ≤ (restrictTo X (openNbr G x)).card :=
    Nat.cast_le.mp (hT.trans ((by linarith : τ/2^13 ≤ 2*(τ/2^13)).trans (hN x)))
  obtain ⟨x,hx,y,hy,_,p,hp,hcov⟩ := spanningEnds hn (Fintype.card_subtype_le _)
    ht' (hg.mono hT) he (hn' u) (hn' v) hb hb' hl hm L
  obtain ⟨q,hq,_,hm'⟩ := extendEnds hu hv hne hx hy p hp
  refine ⟨q,hq,fun w => (hm' w).trans (or_congr Iff.rfl (or_congr Iff.rfl ?_))⟩
  constructor
  · rintro ⟨a,_,rfl⟩; exact a.property
  · intro hw; exact ⟨⟨w,hw⟩,hcov _,rfl⟩

omit [Fintype V] in
private theorem assemble {s t : Fin (k+1) → V}
    (P : ∀ i : Fin k, G.Walk (s i.succ) (t i.succ))
    (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun i j => ∀ x ∈ (P i).support, x ∉ (P j).support)
    (haway : ∀ i, ∀ x ∈ (P i).support, x ∉ ({s 0,t 0} : Finset V))
    (p : G.Walk (s 0) (t 0)) (hq : p.IsPath)
    (hm : ∀ w, w ∈ p.support ↔ w = s 0 ∨ w = t 0 ∨
      w ∉ ({s 0,t 0} : Finset V) ∪ univ.biUnion fun i => (P i).support.toFinset) :
    ∃ Q : ∀ i, G.Walk (s i) (t i), (∀ i, (Q i).IsPath) ∧
      (Pairwise fun i j => ∀ x ∈ (Q i).support, x ∉ (Q j).support) ∧
        ∀ x, ∃ i, x ∈ (Q i).support := by
  let Q : ∀ i, G.Walk (s i) (t i) := Fin.cons p P
  have dis (i) (x) (hx : x ∈ (P i).support) (hy : x ∈ p.support) : False := by
    rcases (hm x).mp hy with e|e|he
    · exact haway i x hx (mem_insert.mpr (.inl e))
    · exact haway i x hx (mem_insert_of_mem (mem_singleton.mpr e))
    · exact he (mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,List.mem_toFinset.mpr hx⟩))
  refine ⟨Q,?_,?_,?_⟩
  · intro i; cases i using Fin.cases
    · exact hq
    · exact hp _
  · intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (h rfl).elim
      | succ j => exact fun x hx hy => dis j x hy hx
    | succ i =>
      cases j using Fin.cases with
      | zero => exact dis i
      | succ j => exact hd (show i ≠ j from fun e => h (congrArg Fin.succ e))
  · intro x
    by_cases h : ∃ i, x ∈ (P i).support
    · obtain ⟨i,hi⟩ := h; exact ⟨i.succ,hi⟩
    · refine ⟨0,(hm x).mpr ?_⟩
      simp only [mem_union,mem_insert,mem_singleton,mem_biUnion,mem_univ,
        List.mem_toFinset,true_and]
      tauto

private theorem linkageSucc (hn : 3 ≤ Fintype.card V)
    (ht : 2^180*(Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V) ≤ τ)
    (hg : IsTough G τ) (hc : ¬IsCompleteGraph G)
    (lists : LocalSwitchListHyp G univ b Λ m)
    (hk : ((k+1 : ℕ) : ℝ) ≤ τ/2^36) : HasSpanningKLinkages G (k+1) := by
  have hτ : 0 ≤ τ := (by positivity : (0 : ℝ) ≤
    2^180 * (Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V)).trans ht
  have hcard : 2*(k+1) ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    have h : (2 : ℝ)*((k+1 : ℕ) : ℝ) ≤ Fintype.card V := by
      linarith [hg.card_ge hτ hc]
    exact_mod_cast h
  refine ⟨hcard,?_⟩
  intro s t hs ht' hst
  obtain ⟨hb,hb',hl,hm,L,hL,hload⟩ := lists
  let f := fun w => L w (mem_univ _)
  let D := univ.image s ∪ univ.image t
  have hD : D.card ≤ 2*(k+1) := by
    refine (card_union_le _ _).trans ?_
    rw [card_image_of_injective _ hs,card_image_of_injective _ ht',card_univ,Fintype.card_fin]
    omega
  have hd : (D.card : ℝ) ≤ τ/2 := by
    have h : (D.card : ℝ) ≤ 2*((k+1 : ℕ) : ℝ) := by exact_mod_cast hD
    linarith
  have size (w) : (totalSupport f w).card ≤ 16*m := by
    refine (card_biUnion_le_card_mul _ _ 16 (fun i _ =>
      ((hL w (mem_univ _)).1 i).trans hb')).trans ?_
    rw [card_univ,Fintype.card_fin,mul_comm]
  obtain ⟨A,B,hA,hB,hdis,hdA,hsmall⟩ := splitForRoutes hn le_rfl ht hg hc hd hm _ size
  let U := (A ∪ D) \ {s 0,t 0}
  have sa (i) : s i ∈ A ∪ D := mem_union_right _
    (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have ta (i) : t i ∈ A ∪ D := mem_union_right _
    (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  have ss (i : Fin k) : s i.succ ∈ U := mem_sdiff.mpr ⟨sa _,by simp [hs.eq_iff,hst]⟩
  have tt (i : Fin k) : t i.succ ∈ U :=
    mem_sdiff.mpr ⟨ta _,by simp [ht'.eq_iff,(hst 0 i.succ).symm]⟩
  have hz : 32*(k : ℝ) ≤ τ/2^26 := by push_cast at hk; linarith
  have sub : A ⊆ U := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_union_left _ hx,?_⟩
    have hx' := Finset.disjoint_left.mp hdA hx
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact hx' (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    · exact hx' (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  obtain ⟨P,hp,hpair,hU⟩ := routePairs hz hA U sub (fun i : Fin k => s i.succ)
    (fun i => t i.succ) (hs.comp (Fin.succ_injective k)) (ht'.comp (Fin.succ_injective k))
    (fun i j => hst _ _) ss tt
  let X := ({s 0,t 0} : Finset V) ∪ univ.biUnion fun i => (P i).support.toFinset
  have hX : X ⊆ A ∪ D := by
    refine union_subset (insert_subset (sa _) (singleton_subset_iff.mpr (ta _))) ?_
    exact biUnion_subset.mpr fun i _ x hx => (mem_sdiff.mp (hU i _ (List.mem_toFinset.mp hx))).1
  obtain ⟨p,hq,hm'⟩ := lastRoute hn ht hk hB hb hb' hl hm f
    (fun w => hL w (mem_univ _)) hload D A X hD hX hsmall (hdis.mono_right hX)
    (show s 0 ∈ X by simp [X]) (show t 0 ∈ X by simp [X]) (hst 0 0)
  exact assemble P hp hpair (fun i x hx => (mem_sdiff.mp (hU i x hx)).2) p hq hm'

/-- Theorem 1.3(2), spanning linkage. Ordinary linkage is used only
inside the routing part, leaving the complementary core intact. -/
theorem theorem_1_3_local_linkage (hn : 3 ≤ Fintype.card V)
    (ht : 2^180*(Lparam (Fintype.card V) : ℝ)*Aparam (Fintype.card V) ≤ τ)
    (hg : IsTough G τ) (hc : ¬IsCompleteGraph G)
    (lists : LocalSwitchListHyp G univ b Λ m)
    (hk : 1 ≤ k) (hk' : (k : ℝ) ≤ τ/2^36) : HasSpanningKLinkages G k := by
  cases k with
  | zero => omega
  | succ j => exact linkageSucc hn ht hg hc lists hk'

end Routing

end
end PolylogToughness

