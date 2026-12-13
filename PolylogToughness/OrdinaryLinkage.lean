module

public import PolylogToughness.Elementary

@[expose] public section

/-! # Ordinary linkage from linear toughness

We use the dense side argument of Thomas and Wollan. All the graphs in the
induction live on the same type. A side is described by its interior and a
boundary containing all its outside neighbours.

The induction parameter is the size of the interior. In a counterexample,
clique replacement excludes smaller linkable boundaries. Menger then
excludes every target, including a linkable boundary of equal size.
Contraction forces many common neighbours, and deletion bounds the
minimum degree in terms of the excess edge count. Together these give
a small, dense neighbourhood in which we construct a target.
-/

namespace PolylogToughness
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G H : SimpleGraph V}
  {U X D S A B : Finset V} {j : ℕ} {x y z : V}

private def Via (G : SimpleGraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ A

private theorem Via.left (h : Via G A x y) : x ∈ A :=
  h.choose_spec _ h.choose.start_mem_support

private theorem Via.right (h : Via G A x y) : y ∈ A :=
  h.choose_spec _ h.choose.end_mem_support

private theorem Via.refl (h : x ∈ A) : Via G A x x :=
  ⟨.nil, by simpa using h⟩

private theorem Via.edge (h : G.Adj x y) (hx : x ∈ A) (hy : y ∈ A) : Via G A x y :=
  ⟨.cons h .nil, by simp [hx,hy]⟩

private theorem Via.symm (h : Via G A x y) : Via G A y x :=
  ⟨h.choose.reverse, fun v hv => h.choose_spec v (by simpa using hv)⟩

private theorem Via.trans (h : Via G A x y) (g : Via G A y z) : Via G A x z :=
  ⟨h.choose.append g.choose, fun v hv =>
    ((Walk.mem_support_append_iff _ _).mp hv).elim (h.choose_spec v) (g.choose_spec v)⟩

private theorem Via.mono (h : Via G A x y) (hab : A ⊆ B) : Via G B x y :=
  ⟨h.choose, fun _ hv => hab (h.choose_spec _ hv)⟩

private theorem Via.lift (h : Via H A x y) (hab : A ⊆ B)
    (f : ∀ a ∈ A, ∀ b ∈ A, H.Adj a b → Via G B a b) : Via G B x y := by
  obtain ⟨p,hp⟩ := h
  induction p with
  | nil => exact .refl (hab (hp _ (by simp)))
  | cons e p ih =>
    have ht := fun v hv => hp v (List.mem_cons_of_mem _ hv)
    exact (f _ (hp _ (by simp)) _ (ht _ p.start_mem_support) e).trans (ih ht)

/-- Disjoint sets of available vertices for a family of walks. -/
private def Separate {I : Type} (W : I → Finset V) : Prop :=
  ∀ ⦃i l⦄, ∀ ⦃v⦄, v ∈ W i → v ∈ W l → i = l

variable [DecidableEq V]

/-- At most `j` demands, with endpoints in `X`. Each walk may use its own
endpoints and vertices of `U`. Passing to simple paths only shrinks supports. -/
private def Link (G : SimpleGraph V) (U X : Finset V) (j : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ j →
    ∀ s t : I → V, (∀ i, s i ∈ X) → (∀ i, t i ∈ X) →
    Separate (fun i => {s i, t i}) →
    ∃ W : I → Finset V, Separate W ∧
      ∀ i, W i ⊆ U ∪ {s i,t i} ∧ Via G (W i) (s i) (t i)

private theorem link_empty (G : SimpleGraph V) (U : Finset V) (j : ℕ) :
    Link G U ∅ j := by
  intro I _ _ s t hs _ _
  exact ⟨fun _ => ∅, by simp [Separate], fun i => (notMem_empty _ (hs i)).elim⟩

private theorem link_clique (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) :
    Link G U X j := by
  intro I _ _ s t hs ht hp
  refine ⟨_,hp,fun i => ⟨subset_union_right,?_⟩⟩
  by_cases he : s i = t i
  · rw [he]
    exact .refl (by simp)
  exact .edge (h _ (hs i) _ (ht i) he) (by simp) (by simp)

variable [Fintype V]

private theorem link_result (hc : 2 * j ≤ Nat.card V)
    (h : ∀ X : Finset V, X.card = 2 * j → Link G (univ \ X) X j) :
    IsKLinked G j := by
  refine ⟨hc,?_⟩
  intro s t hs ht hd
  let X := univ.image s ∪ univ.image t
  have hX : X.card = 2 * j := by
    have hd' : Disjoint (univ.image s) (univ.image t) := by
      simp only [Finset.disjoint_left,mem_image]
      rintro v ⟨i,_,rfl⟩ ⟨l,_,he⟩
      exact hd i l he.symm
    simp [X, card_union_of_disjoint hd',card_image_of_injective _ hs,
      card_image_of_injective _ ht,two_mul]
  have hp : Separate (fun i => {s i,t i}) := by
    intro i l v hi hl
    simp only [mem_insert,mem_singleton] at hi hl
    rcases hi with rfl | rfl <;> rcases hl with e | e
    · exact hs e
    · exact (hd _ _ e).elim
    · exact (hd _ _ e.symm).elim
    · exact ht e
  obtain ⟨W,hw,hv⟩ := h X hX (Fin j) (by simp) s t
    (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i))) hp
  choose p hm using fun i => (hv i).2
  exact ⟨fun i => (p i).toPath.val, fun i => (p i).toPath.property,
    fun i l hil v hi hl => hil (hw (hm i v ((p i).support_toPath_subset_support hi))
      (hm l v ((p l).support_toPath_subset_support hl)))⟩

/-- Single edges route every prescribed pairing in a complete graph. -/
theorem isKLinked_of_complete {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : ℕ} (h : IsCompleteGraph G) (hc : 2 * j ≤ Fintype.card V) :
    IsKLinked G j :=
  link_result (by rwa [Nat.card_eq_fintype_card]) fun _ _ =>
    link_clique fun a _ b _ => h a b

/-! ## Replacing a routable boundary by a clique -/

private def fill (G : SimpleGraph V) (D S : Finset V) : SimpleGraph V where
  Adj a b := a ∉ D ∧ b ∉ D ∧ a ≠ b ∧ (G.Adj a b ∨ (a ∈ S ∧ b ∈ S))
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.1.symm,
    h.2.2.2.imp Adj.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem first_port (h : Via (fill G D S) A x y) :
    Via G A x y ∨ ∃ a ∈ S, Via G A x a := by
  obtain ⟨p,hp⟩ := h
  induction p with
  | nil => exact .inl (.refl (hp _ (by simp)))
  | @cons a b c e p ih =>
    have ha := hp a (by simp)
    rcases e.2.2.2 with he | he
    · have hab : Via G A a b := .edge he ha (hp b (by simp))
      rcases ih (fun v hv => hp v (List.mem_cons_of_mem _ hv)) with h | ⟨d,hd,h⟩
      · exact .inl (hab.trans h)
      exact .inr ⟨d,hd,hab.trans h⟩
    exact .inr ⟨a,he.1,.refl ha⟩

omit [Fintype V] in
private theorem enlarge_family {I : Type} {W E : I → Finset V}
    (hw : Separate W) (he : Separate E)
    (hd : ∀ i l, Disjoint (W i) (E l)) :
    Separate (fun i => W i ∪ E i) := by
  intro i l v hi hl
  rcases mem_union.mp hi with a | a <;> rcases mem_union.mp hl with b | b
  · exact hw a b
  · exact (Finset.disjoint_left.mp (hd _ _) a b).elim
  · exact (Finset.disjoint_left.mp (hd _ _) b a).elim
  exact he a b

omit [Fintype V] in
private theorem undo_fill (hl : Link G D S j) (hd : Disjoint (A ∪ B) D)
    (h : Link (fill G D S) A B j) : Link G (A ∪ D) B j := by
  intro I _ hi s t hs ht hp
  obtain ⟨W,hw,hv⟩ := h I hi s t hs ht hp
  have hwd (i) : Disjoint (W i) D := by
    apply Disjoint.mono_left _ hd
    exact (hv i).1.trans (union_subset_union (by exact Subset.rfl)
      (by grind))
  let F := {i // ¬ Via G (W i) (s i) (t i)}
  have fs (i : F) := (first_port (hv i.val).2).resolve_left i.property
  have ft (i : F) := (first_port (hv i.val).2.symm).resolve_left
    (fun g => i.property g.symm)
  choose a ha pa using fs
  choose b hb pb using ft
  have hm (i : F) : ({a i,b i} : Finset V) ⊆ W i.val :=
    by have := (pa i).right; have := (pb i).right; grind
  obtain ⟨R,hr,hR⟩ := hl F ((Fintype.card_subtype_le _).trans hi) a b ha hb
    (fun i l _ h₁ h₂ => Subtype.ext (hw (hm i h₁) (hm l h₂)))
  let E (i : I) := if e : ¬ Via G (W i) (s i) (t i) then R ⟨i,e⟩ ∩ D else ∅
  have es (i) : E i ⊆ D := by unfold E; split <;> simp
  have se : Separate E := by
    intro i l v h₁ h₂
    unfold E at h₁ h₂
    split at h₁ <;> split at h₂ <;> simp only [notMem_empty,mem_inter] at h₁ h₂
    all_goals first | contradiction | exact congrArg Subtype.val (hr h₁.1 h₂.1)
  refine ⟨_,enlarge_family hw se (fun i l => (hwd i).mono_right (es l)),fun i => ⟨?_,?_⟩⟩
  · have hwi := (hv i).1
    have hei := es i
    grind
  · by_cases e : Via G (W i) (s i) (t i)
    · exact e.mono subset_union_left
    let u : F := ⟨i,e⟩
    have sub : R u ⊆ W i ∪ E i := by
      have h₁ := (hR u).1
      have h₂ : ({a u,b u} : Finset V) ⊆ W i := hm u
      rw [show E i = R u ∩ D by simp [E,e,u]]
      grind
    exact ((pa u).mono subset_union_left).trans
      (((hR u).2.mono sub).trans ((pb u).symm.mono subset_union_left))

/-! ## Counting both orientations of each incident edge -/

private def arcs (G : SimpleGraph V) (U : Finset V) : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ (p.1 ∈ U ∨ p.2 ∈ U)

private theorem arc {p : V × V} :
    p ∈ arcs G U ↔ G.Adj p.1 p.2 ∧ (p.1 ∈ U ∨ p.2 ∈ U) := by simp [arcs]

private def Dense (G : SimpleGraph V) (U : Finset V) (j : ℕ) : Prop :=
  64 * j * U.card < (arcs G U).card

private theorem Dense.pos (h : Dense G U j) : U.Nonempty := by
  by_contra! he
  simp [Dense,he,arcs] at h

private theorem arc_rows (G : SimpleGraph V) (U : Finset V) :
    (∑ v ∈ U, deg G v) ≤ (arcs G U).card ∧
    (∀ a ∉ U, ∀ b ∈ U, G.Adj a b → (∑ v ∈ U, deg G v) < (arcs G U).card) := by
  let R := U.biUnion fun a => (openNbr G a).image fun b => (a,b)
  have he : (∑ v ∈ U, deg G v) = R.card := by
    unfold R
    rw [card_biUnion]
    · exact sum_congr rfl fun i _ => (card_image_of_injective _
        (fun x y h => (Prod.mk.inj h).2)).symm
    intro a _ b _ hn
    simp only [Function.onFun,Finset.disjoint_left,mem_image]
    rintro v ⟨u,_,rfl⟩ ⟨w,_,h⟩
    exact hn (Prod.mk.inj h).1.symm
  have hs : R ⊆ arcs G U := by
    intro p hp
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
    exact arc.mpr ⟨(mem_filter.mp hb).2,.inl ha⟩
  rw [he]
  refine ⟨card_le_card hs,fun a ha b hb hab => card_lt_card ⟨hs,fun e => ?_⟩⟩
  have hm : (a,b) ∈ R := e (arc.mpr ⟨hab,.inr hb⟩)
  obtain ⟨c,hc,hm⟩ := mem_biUnion.mp hm
  obtain ⟨_,_,eq⟩ := mem_image.mp hm
  exact ha ((Prod.mk.inj eq).1 ▸ hc)

omit [DecidableEq V] in
private theorem rows_lower {n : ℕ} (h : ∀ v ∈ U, n ≤ deg G v) :
    n * U.card ≤ ∑ v ∈ U, deg G v := by
  simpa [mul_comm] using sum_le_sum (s := U) (f := fun _ => n) h

private theorem arc_compare (h : ∀ a ∈ U, ∀ b, G.Adj a b → H.Adj a b) :
    arcs G U ⊆ arcs H U := by
  intro p hp
  obtain ⟨he,hu⟩ := arc.mp hp
  exact arc.mpr ⟨hu.elim (fun a => h _ a _ he) (fun b => (h _ b _ he.symm).symm),hu⟩

private theorem dense_fill (h : Dense G U j) (hd : D ⊆ U) (hs : ¬ Dense G D j) :
    Dense (fill G D S) (U \ D) j := by
  have sub : arcs G U ⊆ arcs (fill G D S) (U \ D) ∪ arcs G D := by
    intro p hp
    obtain ⟨he,hu⟩ := arc.mp hp
    by_cases hm : p.1 ∈ D ∨ p.2 ∈ D
    · exact mem_union_right _ (arc.mpr ⟨he,hm⟩)
    push Not at hm
    exact mem_union_left _ (arc.mpr ⟨⟨hm.1,hm.2,he.ne,.inl he⟩,
      hu.imp (fun a => mem_sdiff.mpr ⟨a,hm.1⟩) (fun b => mem_sdiff.mpr ⟨b,hm.2⟩)⟩)
  have ha := (card_le_card sub).trans (card_union_le _ _)
  have hb := congrArg (64 * j * ·) (card_sdiff_add_card_eq_card hd)
  rw [mul_add] at hb
  unfold Dense at *
  omega

/-! ## Sides and eligibility -/

private structure Side (G : SimpleGraph V) (U X : Finset V) : Prop where
  dis : Disjoint U X
  nbr : ∀ a ∈ U, ∀ b, G.Adj a b → b ∈ U ∪ X

private structure Region (G : SimpleGraph V) (U X D S : Finset V) : Prop extends
    Side G D S where
  sub : D ⊆ U
  ports : S ⊆ U ∪ X

private structure Eligible (G : SimpleGraph V) (U X : Finset V) (j : ℕ) : Prop
    extends Side G U X where
  bound : X.card ≤ 2 * j
  dense : Dense G U j
  sparse : ∀ D S, Region G U X D S → S.card < X.card → ¬ Dense G D j

private def Smaller (V : Type*) [Fintype V] [DecidableEq V] (n j : ℕ) : Prop :=
  ∀ {H : SimpleGraph V} {D S : Finset V}, D.card < n → Eligible H D S j → Link H D S j

/-- Choose a dense subregion of minimum boundary size. This gives the
sparsity clause of eligibility, so the induction hypothesis applies. -/
private theorem dense_side (ih : Smaller V U.card j) (h : Region H A B D S)
    (hc : D.card < U.card) (hb : S.card ≤ 2 * j) (hd : Dense H D j) :
    ∃ E T, Region H A B E T ∧ E ⊆ D ∧ T.card ≤ S.card ∧ Dense H E j ∧ Link H E T j := by
  let P (p : Finset V × Finset V) := Region H A B p.1 p.2 ∧ p.1 ⊆ D ∧
    p.2.card ≤ S.card ∧ Dense H p.1 j
  obtain ⟨⟨E,T⟩,hm,hmin⟩ := exists_min_image (univ.filter P) (fun p => p.2.card)
    ⟨(D,S),mem_filter.mpr ⟨mem_univ _,h,Subset.rfl,le_rfl,hd⟩⟩
  obtain ⟨hr,he,ht,hd'⟩ : Region H A B E T ∧ E ⊆ D ∧ T.card ≤ S.card ∧ Dense H E j :=
    (mem_filter.mp hm).2
  refine ⟨E,T,hr,he,ht,hd',ih ((card_le_card he).trans_lt hc)
    ⟨hr.toSide,ht.trans hb,hd',?_⟩⟩
  intro F R hf hl hdense
  have hr' : Region H A B F R :=
    ⟨hf.toSide,hf.sub.trans hr.sub,hf.ports.trans (union_subset
      (hr.sub.trans subset_union_left) hr.ports)⟩
  exact hl.not_ge (hmin (F,R) (mem_filter.mpr
    ⟨mem_univ _,hr',hf.sub.trans he,hl.le.trans ht,hdense⟩))

private structure Blocked (G : SimpleGraph V) (U X : Finset V) (j : ℕ) : Prop
    extends Eligible G U X j where
  ih : Smaller V U.card j
  bad : ¬ Link G U X j

private theorem Blocked.violation (h : Blocked G U X j) (r : Region G U X D S)
    (hn : D.Nonempty) (hs : S.card < X.card) (hl : Link G D S j) :
    ∃ E T, Region (fill G D S) (U \ D) X E T ∧ T.card < X.card ∧
      Dense (fill G D S) E j ∧ Link (fill G D S) E T j := by
  have hc : (U \ D).card < U.card := by
    have := card_sdiff_add_card_eq_card r.sub
    have := card_pos.mpr hn
    omega
  have hd := dense_fill (S := S) h.dense r.sub (h.sparse _ _ r hs)
  have h₁ := Finset.disjoint_left.mp h.dis
  have h₂ := r.sub
  have side : Side (fill G D S) (U \ D) X := by
    refine ⟨h.dis.mono_left sdiff_subset,?_⟩
    intro a ha b e
    have hb : b ∈ U ∪ X := e.2.2.2.elim (h.nbr a (mem_sdiff.mp ha).1 b)
      (fun t => r.ports t.2)
    have := e.2.1
    grind
  by_cases he : Eligible (fill G D S) (U \ D) X j
  · have hh := h.ih hc he
    have df : Disjoint ((U \ D) ∪ X) D := by rw [Finset.disjoint_left]; grind
    have hg := undo_fill hl df hh
    rw [sdiff_union_of_subset r.sub] at hg
    exact (h.bad hg).elim
  have hv : ∃ E T, Region (fill G D S) (U \ D) X E T ∧ T.card < X.card ∧
      Dense (fill G D S) E j := by
    by_contra! e
    exact he ⟨side,h.bound,hd,e⟩
  obtain ⟨E,T,hr,ht,hE⟩ := hv
  obtain ⟨F,R,hf,_,hr',hf',hf''⟩ := dense_side h.ih hr
    ((card_le_card hr.sub).trans_lt hc) (ht.le.trans h.bound) hE
  exact ⟨F,R,hf,hr'.trans_lt ht,hf',hf''⟩

private theorem Blocked.extend (h : Blocked G U X j) (r : Region G U X D S)
    (hn : D.Nonempty) (hs : S.card < X.card) (hl : Link G D S j) :
    ∃ F T, Region G U X F T ∧ D.card < F.card ∧ T.card < X.card ∧ Link G F T j := by
  obtain ⟨E,T,he,ht,hd,hL⟩ := h.violation r hn hs hl
  have es := he.sub
  have ts := he.ports
  have ds := r.sub
  have xd := h.dis.symm.mono_right ds
  have et := Finset.disjoint_left.mp he.dis
  have td : Disjoint (E ∪ T) D := by
    rw [Finset.disjoint_left] at xd ⊢
    grind
  have tp : T ⊆ U ∪ X := ts.trans (union_subset_union sdiff_subset Subset.rfl)
  have en (a) (ha : a ∈ E) (b) (e : G.Adj a b) (hb : b ∉ D) : b ∈ E ∪ T :=
    he.nbr a ha b ⟨(mem_sdiff.mp (es ha)).2,hb,e.ne,.inl e⟩
  by_cases q : Disjoint E S
  · have er : Region G U X E T := by
      refine ⟨⟨he.dis,?_⟩,es.trans sdiff_subset,tp⟩
      intro a ha b e
      apply en a ha b e
      intro hb
      exact Finset.disjoint_left.mp q ha
        ((mem_union.mp (r.nbr _ hb _ e.symm)).resolve_left (mem_sdiff.mp (es ha)).2)
    have cmp : arcs (fill G D S) E ⊆ arcs G E :=
      arc_compare fun _ ha _ e => e.2.2.2.resolve_right
        (fun m => Finset.disjoint_left.mp q ha m.1)
    exact (h.sparse E T er ht (lt_of_lt_of_le hd (card_le_card cmp))).elim
  obtain ⟨a,ha,hsa⟩ := Finset.not_disjoint_iff.mp q
  have sb : S ⊆ E ∪ T := by
    intro b hb
    by_cases e : a = b
    · exact mem_union_left _ (e ▸ ha)
    exact he.nbr a ha b ⟨(mem_sdiff.mp (es ha)).2,
      Finset.disjoint_left.mp r.dis.symm hb,e,.inr ⟨hsa,hb⟩⟩
  refine ⟨E ∪ D,T,⟨⟨?_,?_⟩,union_subset (es.trans sdiff_subset) ds,tp⟩,?_,ht,
    undo_fill hl td hL⟩
  · exact disjoint_union_left.mpr ⟨he.dis,(td.mono_left subset_union_right).symm⟩
  · intro a ha b e
    rcases mem_union.mp ha with hu | hu
    · by_cases hb : b ∈ D
      · exact mem_union_left _ (mem_union_right _ hb)
      have := en _ hu _ e hb
      grind
    have := r.nbr _ hu _ e
    grind
  · exact card_lt_card ⟨subset_union_right,fun m => (mem_sdiff.mp (es ha)).2
      (m (mem_union_left _ ha))⟩

private theorem Blocked.no_small (h : Blocked G U X j) (r : Region G U X D S)
    (hn : D.Nonempty) (hs : S.card < X.card) (hl : Link G D S j) : False := by
  let P (F : Finset V) := F.Nonempty ∧
    ∃ T, Region G U X F T ∧ T.card < X.card ∧ Link G F T j
  obtain ⟨F,hf,hm⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨D,mem_filter.mpr ⟨mem_univ _,hn,S,r,hs,hl⟩⟩
  obtain ⟨hp,T,hr,ht,hL⟩ : P F := (mem_filter.mp hf).2
  obtain ⟨E,R,he,hc,hR,hE⟩ := h.extend hr hp ht hL
  exact hc.not_ge (hm E (mem_filter.mpr ⟨mem_univ _,card_pos.mp (by omega),R,he,hR,hE⟩))

/-! ## Transport to a target by vertex Menger -/

private def withinGraph (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj a b := a ∈ A ∧ b ∈ A ∧ G.Adj a b
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

/-- Vertices reachable from the target after deleting the separator. -/
private def basin (G : SimpleGraph V) (A B S : Finset V) : Finset V :=
  univ.filter fun a => ∃ b ∈ B, Via G (A \ S) b a

omit [Fintype V] in
private theorem Via.first (h : Via G A x y) (hy : y ∈ B) :
    ∃ b ∈ B, ∃ W ⊆ A, Via G W x b ∧ ∀ v ∈ W, v ≠ b → Via G (A \ B) x v := by
  obtain ⟨p,hp⟩ := h
  induction p with
  | nil =>
    exact ⟨_,hy,{_},singleton_subset_iff.mpr (hp _ (by simp)),
      .refl (mem_singleton_self _),fun _ hv hn => (hn (mem_singleton.mp hv)).elim⟩
  | @cons a c d e p ih =>
    have ha := hp a (by simp)
    by_cases hb : a ∈ B
    · exact ⟨a,hb,{a},singleton_subset_iff.mpr ha,.refl (by simp),
        fun _ hv hn => (hn (mem_singleton.mp hv)).elim⟩
    obtain ⟨b,hb',W,hw,hv,hr⟩ := ih hy (fun v h => hp v (List.mem_cons_of_mem _ h))
    refine ⟨b,hb',insert a W,insert_subset ha hw,
      (Via.edge e (mem_insert_self _ _) (mem_insert_of_mem hv.left)).trans
        (hv.mono (subset_insert _ _)),?_⟩
    intro v hm hn
    have ha' := mem_sdiff.mpr ⟨ha,hb⟩
    rcases mem_insert.mp hm with rfl | hm
    · exact .refl ha'
    have hc := hr v hm hn
    exact (Via.edge e ha' hc.left).trans hc

private theorem basin_side (h : Side G U X) (r : Region G U X D B)
    (ha : A = (U \ D) ∪ X) (hs : S ⊆ A)
    (cut : VertexSeparator (withinGraph G A) X B S) :
    Region G U X (basin G A B S ∪ D) S := by
  have du := r.sub
  have dx := Finset.disjoint_left.mp h.dis
  have ba := r.ports
  have db := Finset.disjoint_left.mp r.dis
  have ad : Disjoint A D := by rw [Finset.disjoint_left]; grind
  have bm (a) (e : a ∈ basin G A B S) : a ∈ A \ S ∧ a ∉ X := by
    obtain ⟨b,hb,hv⟩ := (mem_filter.mp e).2
    refine ⟨hv.right,fun hx => ?_⟩
    have hw : Via (withinGraph G A) (A \ S) a b :=
      hv.symm.lift Subset.rfl fun _ h₁ _ h₂ he =>
        .edge ⟨(mem_sdiff.mp h₁).1,(mem_sdiff.mp h₂).1,he⟩ h₁ h₂
    obtain ⟨p,hp⟩ := hw
    obtain ⟨v,hs',hv'⟩ := cut ⟨a,b,hx,hb,p.toPath.val,p.toPath.property⟩
    exact (mem_sdiff.mp (hp v (p.support_toPath_subset_support hv'))).2 hs'
  have eu : basin G A B S ∪ D ⊆ U := by grind
  refine ⟨⟨?_,?_⟩,eu,by grind⟩
  · rw [Finset.disjoint_left]
    grind
  intro a ha' b he
  by_cases hb : b ∈ D ∨ b ∈ S
  · grind
  have hm := h.nbr a (eu ha') b he
  have hbs : b ∈ A \ S := by grind
  apply mem_union_left
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases mem_union.mp ha' with hv | hv
  · obtain ⟨c,hc,hv⟩ := (mem_filter.mp hv).2
    exact ⟨c,hc,hv.trans (.edge he hv.right hbs)⟩
  exact ⟨b,(mem_union.mp (r.nbr a hv b he)).resolve_left (fun m => hb (.inl m)),
    .refl hbs⟩

private theorem packing_leg (p : ShorePath (withinGraph G A) X B)
    (hx : X ⊆ A) (cut : VertexSeparator (withinGraph G A) X B S) :
    ∃ a ∈ S, ∃ b ∈ B, ∃ W : Finset V, Via G W a b ∧
      W ⊆ A ∧ W ⊆ insert a (basin G A B S) ∧
      (∀ v ∈ W, v ∈ B → v = b) ∧ ∀ v ∈ W, v ∈ p.walk.support := by
  have hh : Via (withinGraph G A) (p.walk.support.toFinset ∩ A) p.start p.finish := by
    refine ⟨p.walk,fun v hv => mem_inter.mpr ⟨List.mem_toFinset.mpr hv,?_⟩⟩
    suffices ∀ {a b} (q : (withinGraph G A).Walk a b), a ∈ A → ∀ w ∈ q.support, w ∈ A from
      this p.walk (hx p.left) v hv
    intro a b q
    induction q with
    | nil => simp
    | cons e q ih =>
      intro ha w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ha
      exact ih e.2.1 w hw
  obtain ⟨b,hb,F,hf,⟨q,hq⟩,hf'⟩ := hh.first p.right
  obtain ⟨c,hc,hcq⟩ := cut ⟨_,b,p.left,hb,q.toPath.val,q.toPath.property⟩
  have hc' := q.support_toPath_subset_support hcq
  have via : Via G F b c := by
    apply Via.lift (G := G) (H := withinGraph G A) (A := F) _ Subset.rfl
      (fun _ h₁ _ h₂ e => .edge e.2.2 h₁ h₂)
    exact ⟨(q.dropUntil c hc').reverse,fun v hv =>
      hq v (q.support_dropUntil_subset_support hc' (by simpa using hv))⟩
  obtain ⟨a,ha,W,hw,hv,hv'⟩ := via.first hc
  have fa : F ⊆ A := hf.trans inter_subset_right
  refine ⟨a,ha,b,hb,W,hv.symm,hw.trans fa,?_,?_,fun v h =>
    List.mem_toFinset.mp (mem_inter.mp (hf (hw h))).1⟩
  · intro v h
    by_cases e : v = a
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,b,hb,
      (hv' v h e).mono (sdiff_subset_sdiff fa Subset.rfl)⟩)
  intro v h hB
  by_contra hn
  exact (mem_sdiff.mp (hf' v (hw h) hn).right).2 hB

/-- Every set of at most `k` arrivals in `B` can be linked inside `B ∪ D`. -/
private def Target (G : SimpleGraph V) (D B : Finset V) (k j : ℕ) : Prop :=
  ∀ T ⊆ B, T.card ≤ k → Link G ((B \ T) ∪ D) T j

omit [Fintype V] in
private theorem transport {k : ℕ} {a b : Fin k → V} {W : Fin k → Finset V}
    (h : Target G D B k j) (hc : S.card = k) (ha : ∀ i, a i ∈ S)
    (hb : ∀ i, b i ∈ B) (hw : Separate W) (hv : ∀ i, Via G (W i) (a i) (b i))
    (he : ∀ i, W i ⊆ insert (a i) U) (hd : ∀ i, Disjoint (W i) D)
    (hf : ∀ i, ∀ v ∈ W i, v ∈ B → v = b i) (hu : B ⊆ U ∪ S) :
    Link G (U ∪ D) S j := by
  have ai : Function.Injective a := by
    intro i l e
    exact hw (hv i).left (e.symm ▸ (hv l).left)
  have ae : univ.image a = S := eq_of_subset_of_card_le (by grind)
    (by simp [hc,card_image_of_injective _ ai])
  let T := univ.image b
  have ht : T ⊆ B := image_subset_iff.mpr fun i _ => hb i
  have tc : T.card ≤ k := card_image_le.trans (by simp)
  have bu : B \ T ⊆ U := by
    intro v hm
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
    exact (mem_union.mp (hu h₁)).resolve_right fun h₃ => by
      rw [← ae] at h₃
      obtain ⟨i,_,rfl⟩ := mem_image.mp h₃
      exact h₂ (mem_image.mpr ⟨i,mem_univ _,(hf i _ (hv i).left h₁).symm⟩)
  intro I _ hi s t ss st hp
  have ex (v) (e : v ∈ S) : ∃ i, a i = v := by simpa [← ae] using e
  choose f ef using fun i => ex _ (ss i)
  choose g eg using fun i => ex _ (st i)
  let L i := W (f i) ∪ W (g i)
  have sl : Separate L := by
    intro i l v h₁ h₂
    have aux (u w) (e : u = f i ∨ u = g i) (e' : w = f l ∨ w = g l)
        (hu' : v ∈ W u) (hw' : v ∈ W w) : i = l := by
      have eq := hw hu' hw'
      exact hp (v := a u) (by grind) (by grind)
    rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂ <;>
      exact aux _ _ (by simp) (by simp) h₁ h₂
  have fl (i) : ({b (f i),b (g i)} : Finset V) ⊆ L i := by
    have := (hv (f i)).right
    have := (hv (g i)).right
    unfold L
    grind
  obtain ⟨R,sr,hr⟩ := h T ht tc I hi (b ∘ f) (b ∘ g)
    (fun _ => mem_image_of_mem _ (mem_univ _)) (fun _ => mem_image_of_mem _ (mem_univ _))
    (fun i l _ e e' => sl (fl i e) (fl l e'))
  let E i := R i ∩ ((B \ T) ∪ D)
  have se : Separate E := fun _ _ _ e e' => sr (mem_inter.mp e).1 (mem_inter.mp e').1
  have sep (i l) : Disjoint (L i) (E l) := by
    have aux (u) : Disjoint (W u) (E l) := by
      refine Finset.disjoint_left.mpr fun v hm hen => ?_
      rcases mem_union.mp (mem_inter.mp hen).2 with hbt | hD
      · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hbt
        exact h₂ (mem_image.mpr ⟨u,mem_univ _,(hf u v hm h₁).symm⟩)
      exact Finset.disjoint_left.mp (hd u) hm hD
    exact disjoint_union_left.mpr ⟨aux _,aux _⟩
  refine ⟨_,enlarge_family sl se sep,fun i => ⟨?_,?_⟩⟩
  · have := he (f i)
    have := he (g i)
    unfold E L
    grind
  · have sub : R i ⊆ L i ∪ E i := by
      have h₁ := (hr i).1
      simp only [Function.comp_apply] at h₁
      have := fl i
      unfold E
      grind
    rw [← ef i,← eg i]
    exact ((hv (f i)).mono (subset_union_left.trans subset_union_left)).trans
      (((hr i).2.mono sub).trans
        ((hv (g i)).symm.mono (subset_union_right.trans subset_union_left)))

private theorem route_cut (h : Side G U X) (r : Region G U X D B)
    (ha : A = (U \ D) ∪ X) (cut : VertexSeparator (withinGraph G A) X B S)
    (pack : HasVertexPacking (withinGraph G A) X B S.card)
    (target : Target G D B X.card j) (hc : S.card ≤ X.card) :
    ∃ E, Region G U X E S ∧ B ⊆ E ∪ S ∧ Link G E S j := by
  obtain ⟨P,hP⟩ := pack
  have ax : X ⊆ A := by rw [ha]; exact subset_union_right
  choose a ha' b hb W hv hw he hf hp using fun i => packing_leg (P i) ax cut
  have sw : Separate W := by
    intro i l v hi hl
    by_contra hn
    exact hP hn _ (hp i v hi) (hp l v hl)
  have ai : Function.Injective a := fun i l e => sw (hv i).left (e.symm ▸ (hv l).left)
  have ae : univ.image a = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => ha' i) (by simp [card_image_of_injective _ ai])
  have sa : S ⊆ A := by
    rw [← ae]
    exact image_subset_iff.mpr fun i _ => hw i (hv i).left
  have rs := basin_side h r ha sa cut
  have ba : B ⊆ A := by
    have := r.ports
    have := Finset.disjoint_left.mp r.dis
    grind
  have bu : B ⊆ basin G A B S ∪ S := by
    intro v hm
    by_cases e : v ∈ S
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _,v,hm,.refl (mem_sdiff.mpr ⟨ba hm,e⟩)⟩)
  have ad : Disjoint A D := by
    have := Finset.disjoint_left.mp h.dis
    have := r.sub
    rw [Finset.disjoint_left]
    grind
  exact ⟨_,rs,by grind,transport (fun T ht hT => target T ht (hT.trans hc))
    rfl ha' hb sw hv he (fun i => ad.mono_left (hw i)) hf bu⟩

omit [Fintype V] in
private theorem Link.mono (h : Link G D B j) (hd : D ⊆ U) (hb : X ⊆ B) :
    Link G U X j := by
  intro I _ hi s t hs ht hp
  obtain ⟨W,hw,hv⟩ := h I hi s t (fun i => hb (hs i)) (fun i => hb (ht i)) hp
  exact ⟨W,hw,fun i => ⟨(hv i).1.trans (union_subset_union hd Subset.rfl),(hv i).2⟩⟩

private theorem Blocked.no_target (h : Blocked G U X j) (r : Region G U X D B)
    (hb : X.card ≤ B.card) (target : Target G D B X.card j) : False := by
  let A := (U \ D) ∪ X
  obtain ⟨n,⟨hp,_⟩,⟨⟨S,hs,hc⟩,_⟩⟩ := vertex_menger (withinGraph G A) X B
  have hx : VertexSeparator (withinGraph G A) X B X :=
    fun p => ⟨p.start,p.left,p.walk.start_mem_support⟩
  have le := hp.le_separator hx
  rcases le.eq_or_lt with e | e
  · rw [e] at hp
    obtain ⟨E,hr,_,hl⟩ := route_cut h.toSide r rfl hx hp target le_rfl
    exact h.bad (hl.mono hr.sub Subset.rfl)
  rw [← hc] at e hp
  obtain ⟨E,hr,hb',hl⟩ := route_cut h.toSide r rfl hs hp target e.le
  apply h.no_small hr _ e hl
  have := (card_le_card hb').trans (card_union_le _ _)
  exact card_pos.mp (by omega)

private theorem Blocked.no_dense (h : Blocked G U X j) (r : Region G U X D S)
    (hc : D.card < U.card) (hs : S.card ≤ X.card) (hd : Dense G D j) : False := by
  obtain ⟨E,T,hr,_,ht,he,hl⟩ := dense_side h.ih r hc (hs.trans h.bound) hd
  rcases (ht.trans hs).eq_or_lt with e | e
  · exact h.no_target hr e.ge fun _ sub _ => hl.mono subset_union_right sub
  exact h.no_small hr he.pos e hl

/-! ## Contraction away from the terminals

Identifying y with x leaves y isolated. Taking x = y implements deletion.
-/

private def shrink (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := a ≠ y ∧ b ≠ y ∧ a ≠ b ∧
    (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj a y))
  symm := by
    refine ⟨fun a b e => ⟨e.2.1,e.1,e.2.2.1.symm,?_⟩⟩
    rcases e.2.2.2 with g | ⟨h,g⟩ | ⟨h,g⟩
    · exact .inl g.symm
    · exact .inr (.inr ⟨h,g.symm⟩)
    exact .inr (.inl ⟨h,g.symm⟩)
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

omit [Fintype V] in
private theorem undo_shrink (e : x = y ∨ G.Adj x y) (hy : y ∉ A ∪ B)
    (h : Link (shrink G x y) A B j) : Link G (insert y A) B j := by
  intro I _ hi s t hs ht hp
  obtain ⟨W,hw,hv⟩ := h I hi s t hs ht hp
  let E i : Finset V := if x ∈ W i then {y} else ∅
  have he (i v) : v ∈ E i ↔ x ∈ W i ∧ v = y := by
    by_cases hm : x ∈ W i <;> simp [E,hm]
  have se : Separate E := fun i l v h₁ h₂ => hw ((he i v).mp h₁).1 ((he l v).mp h₂).1
  have dis (i l) : Disjoint (W i) (E l) := by
    have := (hv i).1
    rw [Finset.disjoint_left]
    grind
  refine ⟨_,enlarge_family hw se dis,fun i => ⟨?_,?_⟩⟩
  · have := (hv i).1
    grind
  apply (hv i).2.lift subset_union_left
  intro a ha b hb adj
  have ma : a ∈ W i ∪ E i := mem_union_left _ ha
  have mb : b ∈ W i ∪ E i := mem_union_left _ hb
  have path (hx : x ∈ W i) : Via G (W i ∪ E i) x y := by
    rcases e with eq | eq
    · rw [← eq]
      exact .refl (mem_union_left _ hx)
    exact .edge eq (mem_union_left _ hx) (mem_union_right _ ((he i y).mpr ⟨hx,rfl⟩))
  rcases adj.2.2.2 with g | ⟨rfl,g⟩ | ⟨rfl,g⟩
  · exact .edge g ma mb
  · exact (path ha).trans (.edge g (path ha).right mb)
  exact (Via.edge g ma (path hb).right).trans (path hb).symm

private theorem shrink_compare (hn : x ∉ D) :
    (arcs (shrink G x y) D).card ≤ (arcs G D).card := by
  let f (a : V) := if a = y then x else a
  apply card_le_card_of_surjOn (fun p => (f p.1,f p.2))
  rintro ⟨a,b⟩ hp
  obtain ⟨⟨ha,hb,_,he⟩,hd⟩ := arc.mp hp
  change a ≠ y at ha
  change b ≠ y at hb
  change a ∈ D ∨ b ∈ D at hd
  rcases he with h | ⟨ea,h⟩ | ⟨eb,h⟩
  · exact ⟨(a,b),arc.mpr ⟨h,hd⟩,by simp [f,ha,hb]⟩
  · change a = x at ea
    exact ⟨(y,b),arc.mpr ⟨h,.inr (hd.resolve_left (ea ▸ hn))⟩,by simp [f,hb,ea]⟩
  change b = x at eb
  exact ⟨(a,y),arc.mpr ⟨h,.inl (hd.resolve_right (eb ▸ hn))⟩,by simp [f,ha,eb]⟩

omit [Fintype V] in
private theorem shrink_side (h : Side G U X) (hx : x ∈ U) (hy : y ∈ U) :
    Side (shrink G x y) (U.erase y) X := by
  refine ⟨h.dis.mono_left (erase_subset _ _),?_⟩
  intro a ha b e
  have ne := e.2.1
  have hb : b ∈ U ∪ X := by
    rcases e.2.2.2 with g | ⟨_,g⟩ | ⟨rfl,_⟩
    · exact h.nbr _ (mem_erase.mp ha).2 _ g
    · exact h.nbr _ hy _ g
    exact mem_union_left _ hx
  grind

/-- A dense subregion in the contracted graph either contains the merged
vertex, so its linkage lifts, or gains at most one boundary vertex when
lifted. The latter case uses the exclusion of equal-order dense sides. -/
private theorem Blocked.shrink_sparse (h : Blocked G U X j)
    (hy : y ∈ U) (e : x = y ∨ G.Adj x y)
    (r : Region (shrink G x y) (U.erase y) X D S) (hs : S.card < X.card)
    (hd : Dense (shrink G x y) D j) : False := by
  have hc := card_erase_lt_of_mem hy
  obtain ⟨E,T,hr,_,ht,he,hl⟩ := dense_side h.ih r
    ((card_le_card r.sub).trans_lt hc) (hs.le.trans h.bound) hd
  have eu := hr.sub
  have tp := hr.ports
  have tu := tp.trans (union_subset_union (erase_subset _ _) (Subset.refl X))
  have ed := Finset.disjoint_left.mp hr.dis
  have yd := Finset.disjoint_left.mp h.dis hy
  have en (a) (ha : a ∈ E) (b) (hb : b ≠ y) (g : G.Adj a b) : b ∈ E ∪ T :=
    hr.nbr a ha b ⟨(mem_erase.mp (eu ha)).1,hb,g.ne,.inl g⟩
  by_cases hm : x ∈ E
  · have yt : y ∉ E ∪ T := by grind
    apply h.no_small (D := insert y E) (S := T) _ (insert_nonempty _ _)
      (ht.trans_lt hs) (undo_shrink e yt hl)
    refine ⟨⟨by rw [Finset.disjoint_left]; grind,?_⟩,by grind,tu⟩
    intro a ha b g
    by_cases hb : b = y ∨ b = x
    · grind
    rcases mem_insert.mp ha with rfl | ha
    · have m := hr.nbr _ hm b ⟨(mem_erase.mp (eu hm)).1,by grind,by grind,
        .inr (.inl ⟨rfl,g⟩)⟩
      grind
    have m := en _ ha _ (by grind) g
    grind
  have hE : Region G U X E (insert y T) := by
    refine ⟨⟨by rw [Finset.disjoint_left]; grind,?_⟩,eu.trans (erase_subset _ _),by grind⟩
    intro a ha b g
    by_cases hb : b = y
    · grind
    have := en a ha b hb g
    grind
  exact h.no_dense hE ((card_le_card eu).trans_lt hc)
    ((card_insert_le _ _).trans (by omega)) (lt_of_lt_of_le he (shrink_compare hm))

private theorem Blocked.shrink_bound (h : Blocked G U X j) (hx : x ∈ U) (hy : y ∈ U)
    (e : x = y ∨ G.Adj x y) :
    (arcs (shrink G x y) (U.erase y)).card ≤ 64 * j * (U.erase y).card := by
  by_contra! hd
  have hh := h.ih (card_erase_lt_of_mem hy) (H := shrink G x y) (S := X)
    ⟨shrink_side h.toSide hx hy,h.bound,hd,fun _ _ r hs => h.shrink_sparse hy e r hs⟩
  have hy' := Finset.disjoint_left.mp h.dis hy
  have hl := undo_shrink e (by simp [hy']) hh
  rw [insert_erase hy] at hl
  exact h.bad hl

private def spokes (x : V) (A : Finset V) :=
  (A.image (fun a => (x,a))) ∪ A.image (fun a => (a,x))

omit [Fintype V] in
private theorem spoke {p : V × V} :
    p ∈ spokes x A ↔ (p.1 = x ∧ p.2 ∈ A) ∨ (p.2 = x ∧ p.1 ∈ A) := by
  cases p
  simp [spokes,and_comm,eq_comm]

omit [Fintype V] in
private theorem spokes_card (ha : x ∉ A) : (spokes x A).card = 2 * A.card := by
  unfold spokes
  rw [card_union_of_disjoint,card_image_of_injective,card_image_of_injective,two_mul]
  · exact fun _ _ h => (Prod.mk.inj h).1
  · exact fun _ _ h => (Prod.mk.inj h).2
  simp only [Finset.disjoint_left,mem_image]
  rintro p ⟨a,hm,rfl⟩ ⟨b,_,e⟩
  exact ha ((Prod.mk.inj e).2.symm ▸ hm)

omit [DecidableEq V] in
private theorem nbr_mem : y ∈ openNbr G x ↔ G.Adj x y := by simp [openNbr]

private theorem arc_loss (G : SimpleGraph V) (U : Finset V) (x y : V) :
    (arcs G U).card ≤ (arcs (shrink G x y) (U.erase y)).card + 2 * deg G y := by
  have sub : arcs G U ⊆ arcs (shrink G x y) (U.erase y) ∪ spokes y (openNbr G y) := by
    intro p hp
    obtain ⟨e,m⟩ := arc.mp hp
    by_cases q : p.1 = y ∨ p.2 = y
    · apply mem_union_right
      rw [spoke,nbr_mem,nbr_mem]
      rcases q with rfl | rfl
      · exact .inl ⟨rfl,e⟩
      exact .inr ⟨rfl,e.symm⟩
    exact mem_union_left _ (arc.mpr ⟨⟨by grind,by grind,e.ne,.inl e⟩,by grind⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [spokes_card (by simp [openNbr])] at this
  exact this

private theorem contraction_loss (hx : x ∈ U) (e : G.Adj x y) :
    (arcs G U).card ≤ (arcs (shrink G x y) (U.erase y)).card +
      2 * ((openNbr G y ∩ openNbr G x).card + 1) := by
  let F := openNbr G y \ insert x (openNbr G x)
  let R := arcs G U \ spokes y (openNbr G y)
  have sr : R ⊆ arcs (shrink G x y) (U.erase y) := by
    intro p hp
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    obtain ⟨g,h⟩ := arc.mp hm
    rw [spoke,nbr_mem,nbr_mem] at hn
    have a : p.1 ≠ y := fun eq => hn (.inl ⟨eq,eq ▸ g⟩)
    have b : p.2 ≠ y := fun eq => hn (.inr ⟨eq,eq ▸ g.symm⟩)
    exact arc.mpr ⟨⟨a,b,g.ne,.inl g⟩,by grind⟩
  have sn (a) (ha : a ∈ F) : (shrink G x y).Adj x a ∧ ¬ G.Adj x a := by
    simp only [F,mem_sdiff,mem_insert,nbr_mem,not_or] at ha
    exact ⟨⟨e.ne,ha.1.ne.symm,Ne.symm ha.2.1,.inr (.inl ⟨rfl,ha.1⟩)⟩,ha.2.2⟩
  have hm := mem_erase.mpr ⟨e.ne,hx⟩
  have s : spokes x F ⊆ arcs (shrink G x y) (U.erase y) := by
    intro p hp
    rcases spoke.mp hp with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact arc.mpr ⟨(sn _ h).1,.inl hm⟩
    exact arc.mpr ⟨(sn _ h).1.symm,.inr hm⟩
  have dis : Disjoint R (spokes x F) := by
    refine Finset.disjoint_left.mpr fun p hp h => ?_
    have g := (arc.mp (mem_sdiff.mp hp).1).1
    rcases spoke.mp h with ⟨rfl,m⟩ | ⟨rfl,m⟩
    · exact (sn _ m).2 g
    exact (sn _ m).2 g.symm
  have hc := card_le_card (union_subset sr s)
  rw [card_union_of_disjoint dis,spokes_card (by simp [F])] at hc
  have h₁ : (arcs G U).card ≤ R.card + (spokes y (openNbr G y)).card :=
    card_le_card_sdiff_add_card
  rw [spokes_card (by simp [openNbr])] at h₁
  have h₂ : (openNbr G y).card ≤ F.card + ((openNbr G y ∩ openNbr G x).card + 1) := by
    have h₃ : openNbr G y ∩ insert x (openNbr G x) ⊆
        insert x (openNbr G y ∩ openNbr G x) := by grind
    have := (card_le_card h₃).trans (card_insert_le _ _)
    have h₄ := card_sdiff_add_card_inter (openNbr G y) (insert x (openNbr G x))
    unfold F
    omega
  omega

private theorem Blocked.common (h : Blocked G U X j) (hx : x ∈ U) (hy : y ∈ U)
    (e : G.Adj x y) : 32 * j ≤ (openNbr G y ∩ openNbr G x).card := by
  have h₁ := contraction_loss hx e
  have h₂ := h.shrink_bound hx hy (.inr e)
  have h₃ := congrArg (64 * j * ·) (card_erase_add_one hy)
  rw [mul_add,mul_one] at h₃
  have hd := h.dense
  unfold Dense at hd
  omega

private theorem Blocked.row (h : Blocked G U X j) (hy : y ∈ U) :
    (arcs G U).card + 64 * j ≤ 64 * j * U.card + 2 * deg G y := by
  have h₁ := arc_loss G U y y
  have h₂ := h.shrink_bound hy hy (.inl rfl)
  have h₃ := congrArg (64 * j * ·) (card_erase_add_one hy)
  rw [mul_add,mul_one] at h₃
  omega

private theorem Blocked.cross (h : Blocked G U X j) :
    (∑ v ∈ U, deg G v) < (arcs G U).card := by
  by_contra hn
  have hx : X ≠ ∅ := fun e => h.bad (e.symm ▸ link_empty G U j)
  apply h.sparse U ∅ _ (by simpa using card_pos.mpr (nonempty_iff_ne_empty.mpr hx)) h.dense
  refine ⟨⟨by simp,fun a ha b e => mem_union_left _ ?_⟩,Subset.rfl,empty_subset _⟩
  exact by_contra fun hb => hn ((arc_rows G U).2 b hb a ha e.symm)

/-- The excess over the density threshold bounds the cost of deleting
even a vertex of minimum degree. This also handles isolated vertices. -/
private theorem Blocked.small (h : Blocked G U X j) :
    ∃ x ∈ U, (openNbr G x ∩ U).card ≤ 64 * j := by
  by_contra! hn
  obtain ⟨v,hv,hm⟩ := exists_min_image U (deg G) h.dense.pos
  have h₁ := hn v hv
  have h₂ : 64 * j + 1 ≤ deg G v := h₁.trans_le (card_le_card inter_subset_left)
  have h₃ : 64 * j + 2 ≤ U.card := by
    have h₄ : openNbr G v ∩ U ⊆ U.erase v := by
      intro a ha
      obtain ⟨e,m⟩ := mem_inter.mp ha
      exact mem_erase.mpr ⟨(nbr_mem.mp e).ne.symm,m⟩
    have := card_le_card h₄
    have := card_erase_add_one hv
    omega
  have h₄ := (rows_lower hm).trans_lt h.cross
  have h₅ := h.row hv
  obtain ⟨c,he⟩ := Nat.exists_eq_add_of_le h₂
  rw [he] at h₄ h₅
  nlinarith [Nat.mul_le_mul_left c (show 2 ≤ U.card by omega)]

private theorem Blocked.local_graph (h : Blocked G U X j) :
    ∃ A ⊆ U, A.Nonempty ∧ A.card ≤ 64 * j ∧
      ∀ v ∈ A, 30 * j ≤ (openNbr G v ∩ A).card := by
  obtain ⟨x,hx,hs⟩ := h.small
  have cut (T : Finset V) (sub : T ⊆ openNbr G x) :
      T.card ≤ (T ∩ U).card + X.card := by
    have le : T ⊆ (T ∩ U) ∪ X := by
      intro b hb
      have := h.nbr x hx b (nbr_mem.mp (sub hb))
      grind
    exact (card_le_card le).trans (card_union_le _ _)
  refine ⟨_,inter_subset_right,?_,hs,?_⟩
  · have h₁ := h.row hx
    have h₂ : 64 * j * U.card < (arcs G U).card := h.dense
    have h₃ : deg G x ≤ (openNbr G x ∩ U).card + X.card := cut _ Subset.rfl
    have := h.bound
    exact card_pos.mp (by omega)
  intro v hv
  obtain ⟨e,hv⟩ := mem_inter.mp hv
  have h₁ := h.common hx hv (nbr_mem.mp e)
  have h₂ := cut (openNbr G v ∩ openNbr G x) inter_subset_right
  have := h.bound
  rw [inter_assoc] at h₂
  omega

/-! ## Short routes in a dense neighbourhood -/

private def Short (G : SimpleGraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ P ⊆ A, P.card ≤ 3 ∧ Via G (P ∪ {x,y}) x y

private def Routes (G : SimpleGraph V) (A : Finset V) (j : ℕ) : Prop :=
  ∀ F : Finset V, F.card ≤ 5 * j → ∀ x ∈ A, ∀ y ∈ A, Short G (A \ F) x y

omit [Fintype V] in
private theorem greedy (h : Routes G A j) (ht : S ⊆ A) (hs : S.card ≤ 2 * j) :
    Link G ((A \ S) ∪ ∅) S j := by
  intro I _ hi s t h₁ h₂ hp
  have aux (K : Finset I) : ∃ W : I → Finset V, Separate W ∧
      (∀ i, W i ⊆ A \ S ∧ (W i).card ≤ 3 ∧ (i ∉ K → W i = ∅)) ∧
      ∀ i ∈ K, Via G (W i ∪ {s i,t i}) (s i) (t i) := by
    induction K using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅,by simp [Separate],by simp,by simp⟩
    | insert a K ha ih =>
      obtain ⟨W,hw,hm,hv⟩ := ih
      let F := S ∪ univ.biUnion W
      have fc : F.card ≤ 5 * j := by
        have hc : (univ.biUnion W).card ≤ ∑ _i : I, 3 :=
          card_biUnion_le.trans (sum_le_sum fun i _ => (hm i).2.1)
        simp only [sum_const,card_univ,smul_eq_mul] at hc
        have := card_union_le S (univ.biUnion W)
        unfold F
        omega
      obtain ⟨P,ps,pc,pv⟩ := h F fc _ (ht (h₁ a)) _ (ht (h₂ a))
      have pd (i) : Disjoint P (W i) := by
        refine Finset.disjoint_left.mpr fun v hv e => (mem_sdiff.mp (ps hv)).2 ?_
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,e⟩)
      let R i := if i = a then P else ∅
      have sr : Separate R := by
        intro i l v e f
        unfold R at e f
        split at e <;> split at f <;> simp_all only [notMem_empty]
      refine ⟨_,enlarge_family sr hw (fun i l => by
        unfold R; split; exact pd l; simp),?_,?_⟩
      · intro i
        by_cases e : i = a
        · subst i
          have := (hm a).2.2 ha
          have sub := ps.trans (sdiff_subset_sdiff (Subset.refl A) (show S ⊆ F from subset_union_left))
          simp [R,this,sub,pc]
        simp only [R,if_neg e,empty_union]
        exact ⟨(hm i).1,(hm i).2.1,fun hn => (hm i).2.2 fun hi => hn (mem_insert_of_mem hi)⟩
      intro i he
      rcases mem_insert.mp he with rfl | hK
      · exact pv.mono (union_subset_union (by simp [R]) Subset.rfl)
      exact (hv i hK).mono (union_subset_union subset_union_right Subset.rfl)
  obtain ⟨W,hw,hm,hv⟩ := aux univ
  refine ⟨_,enlarge_family hw hp ?_,fun i =>
    ⟨union_subset_union ((hm i).1.trans subset_union_left) Subset.rfl,hv i (mem_univ _)⟩⟩
  intro i l
  have := (hm i).1
  rw [Finset.disjoint_left]
  grind

private def ball (G : SimpleGraph V) (A : Finset V) (x : V) :=
  (openNbr G x ∩ A).biUnion fun a => insert a (openNbr G a ∩ A)

private theorem ball_sub : ball G A x ⊆ A := by
  intro z hz
  obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
  rcases mem_insert.mp hz with rfl | hz
  · exact (mem_inter.mp ha).2
  exact (mem_inter.mp hz).2

private theorem ball_leg (ha : a ∈ openNbr G x ∩ A)
    (hz : z ∈ insert a (openNbr G a ∩ A))
    (hx : x ∈ B) (hm : a ∈ B) (hn : z ∈ B) : Via G B x z := by
  have p : Via G B x a := .edge (nbr_mem.mp (mem_inter.mp ha).1) hx hm
  rcases mem_insert.mp hz with rfl | hz
  · exact p
  exact p.trans (.edge (nbr_mem.mp (mem_inter.mp hz).1) hm hn)

private theorem balls_meet (h : ¬ Short G A x y) :
    Disjoint (ball G A x) (ball G A y) := by
  refine Finset.disjoint_left.mpr fun z hx hy => h ?_
  have za := ball_sub hx
  obtain ⟨a,ha,haz⟩ := mem_biUnion.mp hx
  obtain ⟨b,hb,hbz⟩ := mem_biUnion.mp hy
  refine ⟨{a,z,b},by grind,?_,(ball_leg ha haz (by simp) (by simp) (by simp)).trans
    (ball_leg hb hbz (by simp) (by simp) (by simp)).symm⟩
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) _)

omit [Fintype V] in
private theorem intersect_bound (ha : A ⊆ U) (hb : B ⊆ U) :
    A.card + B.card ≤ U.card + (A ∩ B).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset ha hb)) _

/-- Inside a ball of size at most `32 * j`, the neighbours of the centre
each have at least `25 * j` neighbours in the ball. Intersecting twice
gives more than `5 * j` common neighbours within the first layer. -/
private theorem small_ball (hj : 1 ≤ j) (hd : 25 * j ≤ (openNbr G x ∩ A).card)
    (hm : ∀ v ∈ A, 25 * j ≤ (openNbr G v ∩ A).card)
    (hc : (ball G A x).card ≤ 32 * j) : Routes G (openNbr G x ∩ A) j := by
  let N := openNbr G x ∩ A
  have nb : N ⊆ ball G A x := fun v hv => mem_biUnion.mpr ⟨v,hv,mem_insert_self _ _⟩
  have bound (v) (hv : v ∈ N) :
      25 * j + N.card ≤ 32 * j + (openNbr G v ∩ N).card := by
    have vb : openNbr G v ∩ A ⊆ ball G A x :=
      fun _ h => mem_biUnion.mpr ⟨v,hv,mem_insert_of_mem h⟩
    have h₁ := intersect_bound vb nb
    have he : (openNbr G v ∩ A) ∩ N = openNbr G v ∩ N := by
      unfold N
      ext
      simp only [mem_inter]
      tauto
    rw [he] at h₁
    have := hm _ (mem_inter.mp hv).2
    omega
  intro F hf a ha b hb
  have ca := bound a ha
  have cb := bound b hb
  have cc := intersect_bound (A := openNbr G a ∩ N) (B := openNbr G b ∩ N)
    (U := N) inter_subset_right inter_subset_right
  change 25 * j ≤ N.card at hd
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := F) (t := (openNbr G a ∩ N) ∩ (openNbr G b ∩ N)) (by omega)
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  exact ⟨{z},singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_inter.mp h₁).2,hn⟩),by simp,
    (Via.edge (nbr_mem.mp (mem_inter.mp h₁).1) (by simp) (by simp)).trans
      (.edge (nbr_mem.mp (mem_inter.mp h₂).1).symm (by simp) (by simp))⟩

private theorem find_target (hj : 1 ≤ j) (hn : A.Nonempty) (hc : A.card ≤ 64 * j)
    (hd : ∀ v ∈ A, 30 * j ≤ (openNbr G v ∩ A).card) :
    ∃ B ⊆ A, 2 * j ≤ B.card ∧ Routes G B j := by
  by_cases hr : Routes G A j
  · obtain ⟨a,ha⟩ := hn
    have := (hd a ha).trans (card_le_card inter_subset_right)
    exact ⟨A,Subset.rfl,by omega,hr⟩
  unfold Routes at hr
  push Not at hr
  obtain ⟨F,hf,x,hx,y,hy,hxy⟩ := hr
  let R := A \ F
  have low (v) (hv : v ∈ A) : 25 * j ≤ (openNbr G v ∩ R).card := by
    have sub : openNbr G v ∩ A ⊆ (openNbr G v ∩ R) ∪ F := by unfold R; grind
    have := (hd v hv).trans ((card_le_card sub).trans (card_union_le _ _))
    omega
  have le : (ball G R x ∪ ball G R y).card ≤ 64 * j :=
    (card_le_card ((union_subset ball_sub ball_sub).trans sdiff_subset)).trans hc
  rw [card_union_of_disjoint (balls_meet hxy)] at le
  change (ball G R x).card + (ball G R y).card ≤ 64 * j at le
  have ex : ∃ z ∈ A, (ball G R z).card ≤ 32 * j := by
    by_cases e : (ball G R x).card ≤ 32 * j
    · exact ⟨x,hx,e⟩
    exact ⟨y,hy,by omega⟩
  obtain ⟨z,hz,sz⟩ := ex
  exact ⟨openNbr G z ∩ R,inter_subset_right.trans sdiff_subset,(by have := low z hz; omega),
    small_ball hj (low z hz) (fun v hv => low v (mem_sdiff.mp hv).1) sz⟩

private theorem eligible_link (hj : 1 ≤ j) (h : Eligible G U X j) :
    Link G U X j := by
  generalize he : U.card = n
  induction n using Nat.strong_induction_on generalizing U X G with
  | h n ih =>
    by_contra hn
    have smaller : Smaller V U.card j :=
      fun {_ _ _} hc hd => ih _ (hc.trans_eq he) hd rfl
    have bad : Blocked G U X j := ⟨h,smaller,hn⟩
    obtain ⟨A,ha,hp,hc,hd⟩ := bad.local_graph
    obtain ⟨B,hb,hs,hr⟩ := find_target hj hp hc hd
    have r : Region G U X ∅ B :=
      ⟨⟨by simp,by simp⟩,empty_subset _,(hb.trans ha).trans subset_union_left⟩
    exact bad.no_target r (h.bound.trans hs) fun _ ht he' => greedy hr ht (he'.trans h.bound)

/-! ## Initial density and connectivity -/

omit [Fintype V] in
private theorem connected_side (h : Side G D S) (hc : (deleteVerts G S).Connected)
    (hd : D.Nonempty) : ∀ v ∉ S, v ∈ D := by
  have follow {a b : {v // v ∉ S}} (p : (deleteVerts G S).Walk a b)
      (ha : a.val ∈ D) : b.val ∈ D := by
    induction p with
    | nil => exact ha
    | @cons x y z e p ih =>
      exact ih ((mem_union.mp (h.nbr _ ha _ e)).resolve_right y.property)
  obtain ⟨a,ha⟩ := hd
  intro v hv
  obtain ⟨p⟩ := hc.preconnected ⟨a,Finset.disjoint_left.mp h.dis ha⟩ ⟨v,hv⟩
  exact follow p ha

private theorem initial (hj : 1 ≤ j) (hc : IsKConnected G (64 * j))
    (hd : ∀ v, 64 * j ≤ deg G v) (hx : X.card = 2 * j) :
    Eligible G (univ \ X) X j := by
  have hu : (univ \ X).Nonempty := by
    have hh := hc.1
    rw [Nat.card_eq_fintype_card] at hh
    rw [← card_pos,card_sdiff_of_subset (subset_univ X),card_univ]
    omega
  refine ⟨⟨Finset.disjoint_left.mpr fun _ hm => (mem_sdiff.mp hm).2,
    fun _ _ b _ => by rw [sdiff_union_of_subset (subset_univ X)]; exact mem_univ b⟩,hx.le,?_,?_⟩
  · refine (rows_lower (G := G) (U := univ \ X) (fun v _ => hd v)).trans_lt ?_
    by_contra hn
    have side : Side G (univ \ X) ∅ := by
      refine ⟨by simp,fun a ha b e => mem_union_left _ ?_⟩
      exact by_contra fun hb => hn ((arc_rows G (univ \ X)).2 b hb a ha e.symm)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < X.card by omega)
    exact (mem_sdiff.mp (connected_side side (hc.2 ∅ (by simp; omega)) hu v
      (notMem_empty _))).2 hv
  intro D S r hs he
  obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_card_lt_card hs
  have hm := connected_side r.toSide (hc.2 S (by omega)) he.pos v hn
  exact (mem_sdiff.mp (r.sub hm)).2 hv

/-- A noncomplete graph of toughness at least 32 times the number of
prescribed pairs has a linkage for every choice of those pairs. -/
theorem ordinary_linkage_of_tough {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : ℕ} (hj : 1 ≤ j) (hn : ¬ IsCompleteGraph G)
    (ht : IsTough G (32 * (j : ℝ))) : IsKLinked G j := by
  have hp : (0 : ℝ) ≤ 32 * (j : ℝ) := by positivity
  have he : 2 * (32 * (j : ℝ)) = ((64 * j : ℕ) : ℝ) := by push_cast; ring
  have hc := ht.kConnected_of_noncomplete hp hn
  rw [he,Nat.ceil_natCast] at hc
  have hd (v : V) : 64 * j ≤ deg G v := by
    have h := ht.min_degree_ge hp hn v
    rw [he] at h
    exact_mod_cast h
  exact link_result (by have := hc.1; omega) fun _ hx =>
    eligible_link hj (initial hj hc hd hx)

end
end PolylogToughness

