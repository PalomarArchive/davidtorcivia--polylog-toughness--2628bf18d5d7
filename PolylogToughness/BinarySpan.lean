module

public import PolylogToughness.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Binary Hamilton spans, core swaps and reflection linkages. -/

namespace PolylogToughness

open SimpleGraph SimpleGraph.Walk Finset

/-- A nonempty set forcing Hamilton-connectedness on every superset of order at least three. -/
def IsCore {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V) : Prop :=
  C.Nonempty ∧ ∀ U : Finset V, C ⊆ U → 3 ≤ U.card → IsHamiltonConnected (induceFinset G U)

noncomputable section

private abbrev F := ZMod 2
private abbrev E (V : Type*) := Sym2 V → ZMod 2
private abbrev Form (V : Type*) := Module.Dual (ZMod 2) (E V)

variable {V : Type*} {G : SimpleGraph V} {x y z w : V}

private def Ham (G : SimpleGraph V) (a : E V) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (∀ t, t ∈ c.support) ∧ a = walkEdgeVec c

/-- Span of differences of Hamilton cycle vectors. -/
def hamDiffSpan (G : SimpleGraph V) : Submodule (ZMod 2) (Sym2 V → ZMod 2) :=
  Submodule.span (ZMod 2) {d | ∃ a b, Ham G a ∧ Ham G b ∧ d = a - b}

variable [DecidableEq V]

private def edge (x y : V) : E V := Pi.single s(x, y) 1

private theorem edge_symm (x y : V) : edge x y = edge y x := by
  unfold edge
  rw [Sym2.eq_swap]

omit [DecidableEq V] in
private theorem vec_nil (x : V) : walkEdgeVec (nil : G.Walk x x) = 0 := by
  ext
  simp [walkEdgeVec]

private theorem vec_cons (h : G.Adj x y) (p : G.Walk y z) :
    walkEdgeVec (cons h p) = edge x y + walkEdgeVec p := by
  funext e
  simp [walkEdgeVec, List.count_cons, edge, Pi.single_apply, add_comm]
  split <;> grind

omit [DecidableEq V] in
private theorem vec_app (p : G.Walk x y) (q : G.Walk y z) :
    walkEdgeVec (p.append q) = walkEdgeVec p + walkEdgeVec q := by
  funext e
  simp [walkEdgeVec]

omit [DecidableEq V] in
private theorem vec_rev (p : G.Walk x y) : walkEdgeVec p.reverse = walkEdgeVec p := by
  funext e
  simp [walkEdgeVec]

variable [Fintype V]

private theorem edge_degree (h : x ≠ y) (v : V) :
    (∑ u, edge x y s(v, u)) = (if v = x then (1 : F) else 0) + if v = y then 1 else 0 := by
  by_cases hx : v = x
  · subst v
    simp [edge, Pi.single_apply, h]
  by_cases hy : v = y
  · subst v
    simp [edge, Pi.single_apply, hx]
  simp [edge, hx, hy]

private theorem vec_degree (p : G.Walk x y) (v : V) :
    (∑ u, walkEdgeVec p s(v, u)) =
    (if v = x then (1 : F) else 0) + if v = y then 1 else 0 := by
  induction p with
  | nil => simp [vec_nil, CharTwo.add_self_eq_zero]
  | cons h p ih =>
    simp only [vec_cons, Pi.add_apply, sum_add_distrib, edge_degree h.ne, ih]
    rw [add_assoc]
    congr 1
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private theorem vec_sum (p : G.Walk x y) : (∑ e, walkEdgeVec p e) = p.length := by
  induction p with
  | nil => simp [vec_nil]
  | cons h p ih =>
    simp [vec_cons, sum_add_distrib, ih, edge, Pi.single_apply, add_comm]

omit [DecidableEq V] [Fintype V] in
private theorem supported (p : G.Walk x y) (e : Sym2 V) (he : walkEdgeVec p e ≠ 0) :
    e ∈ G.edgeSet := by
  classical
  apply p.edges_subset_edgeSet
  by_contra hn
  apply he
  simp [walkEdgeVec, List.count_eq_zero_of_not_mem hn]

private theorem cycle_mem (p : G.Walk x x) : walkEdgeVec p ∈ ZSpace G := by
  refine ⟨supported p, fun v => ?_⟩
  · rw [vec_degree, CharTwo.add_self_eq_zero]

private theorem tail_card (p : G.Walk x x) (hd : p.support.tail.Nodup)
    (hm : ∀ t, t ∈ p.support.tail) : p.length = Fintype.card V := by
  have ht : p.support.tail.toFinset = univ :=
    eq_univ_of_forall fun t => List.mem_toFinset.mpr (hm t)
  simpa [List.toFinset_card_of_nodup hd, length_support] using congrArg Finset.card ht

private theorem ham_of_counts (hn : 3 ≤ Fintype.card V) (p : G.Walk x x)
    (hc : ∀ t, p.support.tail.count t = 1) : Ham G (walkEdgeVec p) := by
  have hd := List.nodup_iff_count_le_one.mpr (fun t => (hc t).le)
  have hm : ∀ t, t ∈ p.support.tail := fun t => List.count_pos_iff.mp (by rw [hc]; decide)
  have hl := tail_card p hd hm
  refine ⟨x, p, isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hl.symm ▸ hn⟩,
    fun t => List.mem_of_mem_tail (hm t), rfl⟩
  rw [isPath_def, support_tail_of_not_nil p (not_nil_iff_lt_length.mpr (by omega))]
  exact hd

private theorem ham_sum {a : E V} (ha : Ham G a) : (∑ e, a e) = (Fintype.card V : F) := by
  obtain ⟨v, p, hc, hm, rfl⟩ := ha
  rw [vec_sum, tail_card p hc.support_nodup]
  intro t
  have ht := hm t
  rw [← p.cons_tail_support, List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact end_mem_tail_support hc.not_nil
  · exact ht

private theorem ham_mem {a : E V} (ha : Ham G a) : a ∈ ZSpace G := by
  obtain ⟨v, p, _, _, rfl⟩ := ha
  exact cycle_mem p

private theorem diff_le (G : SimpleGraph V) : hamDiffSpan G ≤ Z0Space G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact ⟨(ZSpace G).sub_mem (ham_mem ha) (ham_mem hb),
    by simp only [Pi.sub_apply, sum_sub_distrib, ham_sum ha, ham_sum hb, sub_self]⟩

omit [DecidableEq V] in
private theorem diff_W (G : SimpleGraph V) : hamDiffSpan G ≤ WSpace G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, ha, hb, rfl⟩
  exact (WSpace G).sub_mem (Submodule.subset_span ha) (Submodule.subset_span hb)

private theorem even_span (h : Z0Space G ≤ WSpace G) (he : Even (Fintype.card V)) :
    WSpace G = Z0Space G := by
  refine le_antisymm (Submodule.span_le.mpr ?_) h
  intro a ha
  exact ⟨ham_mem (G := G) ha, (ham_sum (G := G) ha).trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp he))⟩

private theorem odd_span (h : Z0Space G ≤ WSpace G) {a : E V} (ha : Ham G a)
    (ho : Odd (Fintype.card V)) : WSpace G = ZSpace G := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hu => ham_mem (G := G) hu) ?_
  intro u hu
  have hs : (∑ e, a e) = 1 := by
    rw [ham_sum ha]
    obtain ⟨k, hk⟩ := ho
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add]
  let t := ∑ e, u e
  have hz : u - t • a ∈ Z0Space G :=
    ⟨(ZSpace G).sub_mem hu ((ZSpace G).smul_mem t (ham_mem ha)),
      by simp [sum_sub_distrib, ← mul_sum, hs, t]⟩
  simpa using (WSpace G).add_mem (h hz) ((WSpace G).smul_mem t (Submodule.subset_span ha))

/-! The cut and constant terms of a form are zero on the even cycle space. -/

private def model (b : V → F) (k : F) : Form V where
  toFun a := (∑ v, b v * ∑ u, a s(v, u)) + k * ∑ e, a e
  map_add' a d := by simp [sum_add_distrib, mul_add]; ring
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum, mul_add]
    rw [mul_left_comm k]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    ring

private theorem model_edge (b : V → F) (k : F) (h : x ≠ y) :
    model b k (edge x y) = b x + b y + k := by
  change (∑ v, b v * ∑ u, edge x y s(v, u)) + k * ∑ e, edge x y e = _
  simp only [edge_degree h, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
  simp [edge, Pi.single_apply]

private theorem model_eval {f : Form V} (b : V → F) (k : F)
    (hf : ∀ x y, G.Adj x y → f (edge x y) = b x + b y + k)
    {a : E V} (ha : a ∈ ZSpace G) : f a = k * ∑ e, a e := by
  have decomp : a = ∑ e, a e • (Pi.single e 1 : E V) := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  have eq : f a = model b k a := by
    conv_lhs => rw [decomp]
    conv_rhs => rw [decomp]
    rw [map_sum, map_sum]
    apply sum_congr rfl
    intro e _
    rw [map_smul, map_smul]
    by_cases h : a e = 0
    · simp [h]
    congr 1
    induction e using Sym2.inductionOn with
    | _ x y =>
      have had : G.Adj x y := ha.1 _ h
      exact (hf x y had).trans (model_edge b k had.ne).symm
  rw [eq]
  change (∑ v, b v * ∑ u, a s(v, u)) + k * ∑ e, a e = _
  simp [ha.2]

omit [DecidableEq V] [Fintype V] in
private theorem constant_ham {f : Form V} (hf : f ∈ (hamDiffSpan G).dualAnnihilator)
    {a d : E V} (ha : Ham G a) (hd : Ham G d) : f a = f d := by
  have h := (Submodule.mem_dualAnnihilator _).mp hf (a - d)
    (Submodule.subset_span ⟨a, d, ha, hd, rfl⟩)
  rwa [map_sub, sub_eq_zero] at h

/-! Paths are recorded with their internal vertex set. -/

private def Arc (G : SimpleGraph V) (x y : V) (S : Finset V) (a : E V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ (∀ t, t ∈ p.support ↔ t = x ∨ t = y ∨ t ∈ S) ∧
    walkEdgeVec p = a

variable {A B D R : Finset V} {a b d r : E V}

omit [Fintype V] [DecidableEq V] in
private theorem rev_arc (ha : Arc G x y A a) : Arc G y x A a := by
  obtain ⟨p, hp, hm, rfl⟩ := ha
  exact ⟨p.reverse, hp.reverse, fun t => by simp [hm, or_left_comm], vec_rev _⟩

omit [Fintype V] in
private theorem edge_arc (h : G.Adj x y) : Arc G x y ∅ (edge x y) := by
  refine ⟨cons h nil, ?_, ?_, ?_⟩
  · simp [isPath_def, h.ne]
  · simp
  · simp [vec_cons, vec_nil]

omit [Fintype V] in
private theorem path_count (p : G.Walk x y) (hp : p.IsPath) (t : V) :
    p.support.count t = if t ∈ p.support then 1 else 0 := by
  split
  next h =>
    exact le_antisymm (List.nodup_iff_count_le_one.mp hp.support_nodup t)
      (List.count_pos_iff.mpr h)
  next h => exact List.count_eq_zero_of_not_mem h

omit [Fintype V] in
private theorem arc_counts (ha : Arc G x y A a) (hxy : x ≠ y) (hx : x ∉ A) (hy : y ∉ A) :
    ∃ p : G.Walk x y, walkEdgeVec p = a ∧ ∀ t, p.support.tail.count t =
      (if t ∈ A then 1 else 0) + if t = y then 1 else 0 := by
  obtain ⟨p, hp, hm, rfl⟩ := ha
  refine ⟨p, rfl, fun t => ?_⟩
  have h := path_count p hp t
  simp only [hm] at h
  rw [← p.cons_tail_support, List.count_cons] at h
  simp only [beq_iff_eq] at h
  grind

omit [Fintype V] [DecidableEq V] in
private theorem induced_path (U : Finset V) (hu : IsHamiltonConnected (induceFinset G U))
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ t, t ∈ p.support ↔ t ∈ U := by
  obtain ⟨p, hp, hm⟩ := hu.2 ⟨x, hx⟩ ⟨y, hy⟩ (fun e => hxy (congrArg Subtype.val e))
  let e : induceFinset G U ↪g G := Embedding.induce (U : Set V)
  refine ⟨p.map e.toHom, hp.map e.injective, fun t => ?_⟩
  change t ∈ (p.map e.toHom).support ↔ _
  rw [Walk.support_map, List.mem_map]
  exact ⟨by rintro ⟨u, _, rfl⟩; exact u.property, fun ht => ⟨⟨t, ht⟩, hm _, rfl⟩⟩

private theorem core_arc (hc : IsCore G D) (hs : D ⊆ A) (hx : x ∉ A) (hy : y ∉ A)
    (hxy : x ≠ y) : ∃ a, Arc G x y A a := by
  let U := insert x (insert y A)
  have hU : 3 ≤ U.card := by
    have hp := card_pos.mpr (hc.1.mono hs)
    unfold U
    rw [card_insert_of_notMem (by simp [hx, hxy]), card_insert_of_notMem hy]
    omega
  obtain ⟨p, hp, hm⟩ := induced_path U (hc.2 U (by grind) hU)
    (show x ∈ U by simp [U]) (show y ∈ U by simp [U]) hxy
  exact ⟨_, p, hp, by simp [hm, U], rfl⟩

private theorem close_path (hn : 3 ≤ Fintype.card V) (h : G.Adj x y)
    (p : G.Walk y x) (hp : p.IsPath) (hm : ∀ t, t ∈ p.support) :
    Ham G (edge x y + walkEdgeVec p) := by
  rw [← vec_cons h]
  apply ham_of_counts hn
  intro t
  simpa [hm] using path_count p hp t

private theorem core_ham (hn : 3 ≤ Fintype.card V) (hc : IsCore G A) (h : G.Connected) :
    ∃ a, Ham G a := by
  have := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  obtain ⟨x, _⟩ := hc.1
  obtain ⟨y, hy⟩ := h.preconnected.exists_adj_of_nontrivial x
  obtain ⟨p, hp, hm⟩ := induced_path univ (hc.2 _ (subset_univ _) (by simpa using hn))
    (mem_univ y) (mem_univ x) hy.ne.symm
  exact ⟨_, close_path hn hy p hp (by simp [hm])⟩

private def hits (C : Fin 12 → Finset V) (T : Finset V) : Finset (Fin 12) :=
  univ.filter fun i => ¬ Disjoint (C i) T

variable {C : Fin 12 → Finset V}

omit [Fintype V] in
private theorem hits_union (C : Fin 12 → Finset V) (A B : Finset V) :
    hits C (A ∪ B) = hits C A ∪ hits C B := by
  ext
  simp [hits, disjoint_union_right]
  tauto

omit [Fintype V] in
private theorem hits_card (hd : Pairwise fun i j => Disjoint (C i) (C j)) (T : Finset V) :
    (hits C T).card ≤ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [hits]
  | @insert t T ht ih =>
    have hs : (hits C {t}).card ≤ 1 := by
      apply card_le_one.mpr
      simp only [hits, mem_filter, mem_univ, true_and, disjoint_singleton_right, not_not]
      exact fun i hi j hj => by_contra fun ne => disjoint_left.mp (hd ne) hi hj
    rw [card_insert_of_notMem ht, ← singleton_union, hits_union]
    have := card_union_le (hits C {t}) (hits C T)
    omega

omit [Fintype V] in
private theorem hits_core (hd : Pairwise fun i j => Disjoint (C i) (C j)) (i : Fin 12) :
    (hits C (C i)).card ≤ 1 := by
  apply card_le_one.mpr
  have aux : ∀ j ∈ hits C (C i), j = i :=
    fun j hj => by_contra fun ne => (mem_filter.mp hj).2 (hd ne)
  exact fun j hj k hk => (aux j hj).trans (aux k hk).symm

private def Free (x z y w : V) (A : Finset V) : Prop :=
  x ∉ A ∧ z ∉ A ∧ y ∉ A ∧ w ∉ A

private def Four (x z y w : V) : Prop :=
  x ≠ z ∧ x ≠ y ∧ x ≠ w ∧ z ≠ y ∧ z ≠ w ∧ y ≠ w

omit [Fintype V] in
private theorem fresh (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (x z y w : V) (hA : (hits C A).card ≤ 1) (hB : (hits C B).card ≤ 1)
    (hD : (hits C D).card ≤ 1) :
    ∃ i, Free x z y w (C i) ∧ Disjoint (C i) A ∧ Disjoint (C i) B ∧ Disjoint (C i) D := by
  let T : Finset V := {x, z, y, w}
  have ht : T.card ≤ 4 := by
    have h₁ := card_insert_le x {z, y, w}
    have h₂ := card_insert_le z {y, w}
    have h₃ := card_insert_le y {w}
    unfold T
    rw [card_singleton] at h₃
    omega
  have h : (hits C (T ∪ A ∪ B ∪ D)).card < (univ : Finset (Fin 12)).card := by
    simp only [hits_union, card_univ, Fintype.card_fin]
    have h₁ := card_union_le (hits C T) (hits C A)
    have h₂ := card_union_le (hits C T ∪ hits C A) (hits C B)
    have h₃ := card_union_le (hits C T ∪ hits C A ∪ hits C B) (hits C D)
    have := hits_card hd T
    omega
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [hits, mem_filter, mem_univ, true_and, not_not, disjoint_union_right] at hi
  exact ⟨i, by simpa [Free, T, and_assoc] using hi.1.1.1, hi.1.1.2, hi.1.2, hi.2⟩

private def rest (x z y w : V) (A B D : Finset V) : Finset V :=
  univ \ ({x, z, y, w} ∪ A ∪ B ∪ D)

/-- The four pieces of a swap visit each vertex exactly once after the starting point. -/
private theorem four_ham (hn : 3 ≤ Fintype.card V) (h4 : Four x z y w)
    (fa : Free x z y w A) (fb : Free x z y w B) (fd : Free x z y w D)
    (hab : Disjoint A B) (hda : Disjoint D A) (hdb : Disjoint D B)
    (ha : Arc G x y A a) (hr : Arc G y w (rest x z y w A B D) r)
    (hb : Arc G z w B b) (hd : Arc G x z D d) :
    Ham G (a + r + b + d) := by
  unfold Free at *
  unfold Four at h4
  obtain ⟨p, hp, cp⟩ := arc_counts ha h4.2.1 fa.1 fa.2.2.1
  obtain ⟨q, hq, cq⟩ := arc_counts hr h4.2.2.2.2.2 (by simp [rest]) (by simp [rest])
  obtain ⟨u, hu, cu⟩ := arc_counts (rev_arc hb) (Ne.symm h4.2.2.2.2.1) fb.2.2.2 fb.2.1
  obtain ⟨v, hv, cv⟩ := arc_counts (rev_arc hd) h4.1.symm fd.2.1 fd.1
  rw [← hp, ← hq, ← hu, ← hv, ← vec_app, ← vec_app, ← vec_app]
  apply ham_of_counts hn
  intro t
  have e₁ := (Finset.disjoint_left.mp hab) (a := t)
  have e₂ := (Finset.disjoint_left.mp hda) (a := t)
  have e₃ := (Finset.disjoint_left.mp hdb) (a := t)
  simp only [tail_support_append, List.count_append, cp, cq, cu, cv, rest,
    mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
  grind

variable {f : Form V}

/-- Use core i between x and z. Put core j and every remaining vertex
between y and w. These two paths cancel when the ends x and z are swapped. -/
private theorem core_swap (hn : 3 ≤ Fintype.card V) (hc : ∀ i, IsCore G (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hf : f ∈ (hamDiffSpan G).dualAnnihilator)
    (h4 : Four x z y w) (fa : Free x z y w A) (fb : Free x z y w B)
    (hab : Disjoint A B) (hA : (hits C A).card ≤ 1) (hB : (hits C B).card ≤ 1)
    {a' b' : E V} (ha : Arc G x y A a) (ha' : Arc G z y A a')
    (hb : Arc G x w B b) (hb' : Arc G z w B b') :
    f a + f a' = f b + f b' := by
  obtain ⟨i, fi, ia, ib, _⟩ := fresh hd x z y w hA hB hB
  obtain ⟨j, fj, ja, jb, ji⟩ := fresh hd x z y w hA hB (hits_core hd i)
  have hs : C j ⊆ rest x z y w A B (C i) := by
    simp only [Finset.disjoint_left] at ja jb ji
    unfold Free at fj
    intro t ht
    simp only [rest, mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
    grind
  obtain ⟨d, hdi⟩ := core_arc (hc i) (Subset.rfl) fi.1 fi.2.1 h4.1
  obtain ⟨r, hr⟩ := core_arc (hc j) hs (by simp [rest]) (by simp [rest]) h4.2.2.2.2.2
  have h₁ := four_ham hn h4 fa fb fi hab ia ib ha hr hb' hdi
  have he : rest x z y w A B (C i) = rest z x y w A B (C i) := by
    simp [rest, Finset.insert_comm]
  rw [he] at hr
  have h₂ := four_ham hn (show Four z x y w by unfold Four at *; grind)
    (by unfold Free at *; grind) (by unfold Free at *; grind) (by unfold Free at *; grind)
    hab ia ib ha' hr hb (rev_arc hdi)
  have h := constant_ham hf h₁ h₂
  simp only [map_add] at h
  grind

/-- A candidate for the difference at x and z. Empty interiors allow actual edges. -/
private def Delta (G : SimpleGraph V) (C : Fin 12 → Finset V) (f : Form V)
    (x z : V) (u : F) : Prop :=
  ∃ (y : V) (A : Finset V) (a b : E V), x ≠ y ∧ z ≠ y ∧
    Free x z y y A ∧ (hits C A).card ≤ 1 ∧ Arc G x y A a ∧ Arc G z y A b ∧ u = f a + f b

/-- Compare both candidates with the same auxiliary pair of paths.
Core i supplies their interiors and core k supplies the new endpoint w. -/
private theorem unique_delta (hn : 3 ≤ Fintype.card V) (hc : ∀ i, IsCore G (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hf : f ∈ (hamDiffSpan G).dualAnnihilator) (hxz : x ≠ z)
    {u v : F} (hu : Delta G C f x z u) (hv : Delta G C f x z v) : u = v := by
  obtain ⟨y, A, a, b, hxy, hzy, fa, hA, ha, hb, rfl⟩ := hu
  obtain ⟨t, B, d, r, hxt, hzt, fb, hB, hd', hr, rfl⟩ := hv
  obtain ⟨i, fi, ia, ib, _⟩ := fresh hd x z y t hA hB hB
  obtain ⟨k, fk, ka, kb, ki⟩ := fresh hd x z y t hA hB (hits_core hd i)
  obtain ⟨w, hw⟩ := (hc k).1
  have wa := Finset.disjoint_left.mp ka hw
  have wb := Finset.disjoint_left.mp kb hw
  have wi := Finset.disjoint_left.mp ki hw
  unfold Free at *
  have h₁ : Four x z y w := by unfold Four; grind
  have h₂ : Four x z t w := by unfold Four; grind
  obtain ⟨p, hp⟩ := core_arc (hc i) Subset.rfl fi.1 wi h₁.2.2.1
  obtain ⟨q, hq⟩ := core_arc (hc i) Subset.rfl fi.2.1 wi h₁.2.2.2.2.1
  exact (core_swap hn hc hd hf h₁ (by unfold Free; grind) (by unfold Free; grind)
    ia.symm hA (hits_core hd i) ha hb hp hq).trans
    (core_swap hn hc hd hf h₂ (by unfold Free; grind) (by unfold Free; grind)
      ib.symm hB (hits_core hd i) hd' hr hp hq).symm

private theorem common_arcs (hc : ∀ i, IsCore G (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (x z t : V) :
    ∃ (i : Fin 12) (y : V), Free x z t y (C i) ∧ x ≠ y ∧ z ≠ y ∧ t ≠ y ∧
      ∃ a b d, Arc G x y (C i) a ∧ Arc G z y (C i) b ∧ Arc G t y (C i) d := by
  have h := hits_core hd 0
  obtain ⟨i, fi, _⟩ := fresh hd x z t t h h h
  obtain ⟨k, fk, ki, _⟩ := fresh hd x z t t (hits_core hd i) h h
  obtain ⟨y, hy⟩ := (hc k).1
  have yi := Finset.disjoint_left.mp ki hy
  unfold Free at *
  have hxy : x ≠ y := by grind
  have hzy : z ≠ y := by grind
  have hty : t ≠ y := by grind
  obtain ⟨a, ha⟩ := core_arc (hc i) Subset.rfl fi.1 yi hxy
  obtain ⟨b, hb⟩ := core_arc (hc i) Subset.rfl fi.2.1 yi hzy
  obtain ⟨d, hd'⟩ := core_arc (hc i) Subset.rfl fi.2.2.1 yi hty
  exact ⟨i, y, by grind, hxy, hzy, hty, a, b, d, ha, hb, hd'⟩

/-- The common difference d satisfies the cocycle identity. Evaluate at
a fixed vertex o to obtain the potential b(x) = d(x,o). -/
private theorem potentials (hn : 3 ≤ Fintype.card V) (hc : ∀ i, IsCore G (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hf : f ∈ (hamDiffSpan G).dualAnnihilator) :
    ∃ b : V → F, ∀ x z y, G.Adj x y → G.Adj z y →
      f (edge x y) + f (edge z y) = b x + b z := by
  have ex (x z : V) : ∃ u, (x = z → u = 0) ∧ (x ≠ z → Delta G C f x z u) := by
    by_cases h : x = z
    · exact ⟨0, fun _ => rfl, fun ne => (ne h).elim⟩
    obtain ⟨i, y, fi, hx, hz, _, a, b, _, ha, hb, _⟩ := common_arcs hc hd x z z
    exact ⟨_, fun e => (h e).elim, fun _ =>
      ⟨y, C i, a, b, hx, hz, by unfold Free at *; grind, hits_core hd i, ha, hb, rfl⟩⟩
  choose d hd₀ hd₁ using ex
  have val {x z : V} {u : F} (h : Delta G C f x z u) (ne : x ≠ z) : d x z = u :=
    unique_delta hn hc hd hf ne (hd₁ x z ne) h
  have sym (x z : V) : d x z = d z x := by
    by_cases ne : x = z
    · rw [ne]
    obtain ⟨y, A, a, b, hx, hz, fa, ht, ha, hb, eq⟩ := hd₁ x z ne
    rw [eq, add_comm]
    exact (val ⟨y, A, b, a, hz, hx, by unfold Free at *; grind, ht, hb, ha, rfl⟩ (Ne.symm ne)).symm
  have cocycle (x z t : V) : d x z + d z t = d x t := by
    by_cases h : x = z
    · rw [h, hd₀ z z rfl, zero_add]
    by_cases h' : z = t
    · rw [h', hd₀ t t rfl, add_zero]
    by_cases h'' : x = t
    · rw [h'', hd₀ t t rfl, sym t z, CharTwo.add_self_eq_zero]
    obtain ⟨i, y, fi, hx, hz, ht, a, b, r, ha, hb, hr⟩ := common_arcs hc hd x z t
    have hi := hits_core hd i
    rw [val ⟨y, C i, a, b, hx, hz, by unfold Free at *; grind, hi, ha, hb, rfl⟩ h,
        val ⟨y, C i, b, r, hz, ht, by unfold Free at *; grind, hi, hb, hr, rfl⟩ h',
        val ⟨y, C i, a, r, hx, ht, by unfold Free at *; grind, hi, ha, hr, rfl⟩ h'']
    grind
  obtain ⟨o, _⟩ := (hc 0).1
  refine ⟨fun x => d x o, fun x z y hx hz => ?_⟩
  dsimp only
  rw [sym z o, cocycle]
  by_cases h : x = z
  · rw [h, hd₀ z z rfl, CharTwo.add_self_eq_zero]
  exact (val ⟨y, ∅, _, _, hx.ne, hz.ne, by simp [Free], by simp [hits],
    edge_arc hx, edge_arc hz, rfl⟩ h).symm

private theorem star_constant (h : G.Connected) (hn : 3 ≤ Fintype.card V)
    (b : V → F) (hb : ∀ x z y, G.Adj x y → G.Adj z y →
      f (edge x y) + f (edge z y) = b x + b z) :
    ∃ k, ∀ x y, G.Adj x y → f (edge x y) = b x + b y + k := by
  have := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  choose n hn' using h.preconnected.exists_adj_of_nontrivial
  let k := fun y => f (edge (n y) y) + b (n y) + b y
  have eq (x y : V) (ha : G.Adj x y) : f (edge x y) = b x + b y + k y := by
    have := hb x (n y) y ha (hn' y).symm
    unfold k
    grind
  have step (x y : V) (ha : G.Adj x y) : k x = k y := by
    have h₁ := eq x y ha
    have h₂ := eq y x ha.symm
    rw [edge_symm] at h₂
    grind
  have same (x y : V) (p : G.Walk x y) : k x = k y := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step _ _ h).trans ih
  obtain ⟨o⟩ := h.nonempty
  refine ⟨k o, fun x y ha => ?_⟩
  obtain ⟨p⟩ := h.preconnected y o
  rw [eq x y ha, same y o p]

section Twelve

variable (h : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hc : ∀ i, IsCore G (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j))

include h hn hc hd

/-- The annihilator comparison in Lemma 6.2. -/
theorem ham_diff_span_eq_Z0 : hamDiffSpan G = Z0Space G := by
  refine le_antisymm (diff_le G) (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp ?_)
  intro f hf
  obtain ⟨b, hb⟩ := potentials hn hc hd hf
  obtain ⟨k, hk⟩ := star_constant h hn b hb
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro a ha
  rw [model_eval b k hk ha.1, ha.2, mul_zero]

/-- At odd order, one Hamilton cycle supplies the missing parity. -/
theorem lemma_6_2_odd (ho : Odd (Fintype.card V)) : WSpace G = ZSpace G := by
  obtain ⟨a, ha⟩ := core_ham hn (hc 0) h
  exact odd_span ((ham_diff_span_eq_Z0 h hn hc hd).symm.le.trans (diff_W G)) ha ho

/-- At even order all Hamilton cycles have even weight. -/
theorem lemma_6_2_even (he : Even (Fintype.card V)) : WSpace G = Z0Space G :=
  even_span ((ham_diff_span_eq_Z0 h hn hc hd).symm.le.trans (diff_W G)) he

/-- Twelve disjoint cores give the exact binary Hamilton span in both parities. -/
theorem lemma_6_2_binary_span :
    hamDiffSpan G = Z0Space G ∧
    (Odd (Fintype.card V) → WSpace G = ZSpace G) ∧
    (Even (Fintype.card V) → WSpace G = Z0Space G) :=
  ⟨ham_diff_span_eq_Z0 h hn hc hd, lemma_6_2_odd h hn hc hd, lemma_6_2_even h hn hc hd⟩

end Twelve

/-! Reflection. The two sides of the cycle run from position 0 to position j.
At each interior level the two walks cross over using the same linkage path
in opposite directions. Thus they pick opposite alternating matchings. -/

section Reflection

variable {j : ℕ}

/-- In cyclic coordinates the exceptional pair is 0, j. All other pairs use negation. -/
private def reflected (j : ℕ) [NeZero (2 * j)] (i : Fin j) : ZMod (2 * j) :=
  if i.val = 0 then (j : ZMod (2 * j)) else -(i.val : ZMod (2 * j))

private theorem reflected_val [NeZero (2 * j)] (i : Fin j) :
    (reflected j i).val = if i.val = 0 then j else 2 * j - i.val := by
  unfold reflected
  split
  · exact ZMod.val_natCast_of_lt (by omega)
  next hi =>
    have hv : (i.val : ZMod (2 * j)).val = i.val := ZMod.val_natCast_of_lt (by omega)
    have : NeZero (i.val : ZMod (2 * j)) := ⟨fun he => hi (by rw [← hv, he, ZMod.val_zero])⟩
    rw [ZMod.val_neg_of_ne_zero, hv]

omit [Fintype V] in
private theorem vec_range (p : G.Walk x y) :
    walkEdgeVec p = ∑ i ∈ range p.length, edge (p.getVert i) (p.getVert (i + 1)) := by
  induction p with
  | nil => simp [vec_nil]
  | cons h p ih =>
    rw [vec_cons, length_cons, sum_range_succ']
    simp only [getVert_zero, getVert_cons_succ, ← ih]
    rw [add_comm]

private def railSum (L R : ℕ → V) (k : ℕ) : E V :=
  ∑ i ∈ range k, (edge (L i) (L (i + 1)) + edge (R i) (R (i + 1)))

omit [Fintype V] in
private theorem rail_vec (p : G.Walk x x) (hl : p.length = 2 * j) :
    walkEdgeVec p = railSum p.getVert (fun i => p.getVert (2 * j - i)) j := by
  let g := fun i => edge (p.getVert i) (p.getVert (i + 1))
  rw [vec_range, hl, two_mul, sum_range_add, railSum, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => g (j + i)) j]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold g
  rw [show j + (j - 1 - i) = 2 * j - (i + 1) by omega,
    show 2 * j - (i + 1) + 1 = 2 * j - i by omega, edge_symm, two_mul]

private def dest (L R : ℕ → V) (i : Fin j) : V :=
  if i.val = 0 then L j else R i.val

variable {L R : ℕ → V} (P : ∀ i : Fin j, G.Walk (L i.val) (dest L R i))

/-- At level k the walk has visited precisely the linkage paths numbered
1 through k. The starting vertex belongs to path 0 and is excluded from the count. -/
private def Stage {v : V} (k : ℕ) (p : G.Walk (L 0) v) : Prop :=
  ∀ (i : Fin j) (t : V), t ∈ (P i).support →
    p.support.tail.count t = if 0 < i.val ∧ i.val ≤ k then 1 else 0

omit [Fintype V] in
private theorem link_count (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun a b => ∀ t, t ∈ (P a).support → t ∉ (P b).support)
    (i m : Fin j) (t : V) (ht : t ∈ (P i).support) :
    (P m).support.count t = if i = m then 1 else 0 := by
  rw [path_count _ (hp m)]
  by_cases h : i = m
  · subst m; simp [ht]
  · simp [h, hd h t ht]

omit [Fintype V] in
private theorem advance (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun a b => ∀ t, t ∈ (P a).support → t ∉ (P b).support)
    {k : ℕ} (hk : k + 1 < j) {u v w : V} {p : G.Walk (L 0) u} (hs : Stage P k p)
    (h : G.Adj u v) (q : G.Walk v w) (hq : ∀ t, q.support.count t =
      (P ⟨k + 1, hk⟩).support.count t) : Stage P (k + 1) (p.append (cons h q)) := by
  intro i t ht
  rw [tail_support_append, List.count_append, hs i t ht, support_cons, List.tail_cons, hq,
    link_count P hp hd i _ t ht]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

omit [Fintype V] in
private theorem vec_cross {u v u' v' : V} (p : G.Walk x u) (q : G.Walk x v)
    (h : G.Adj u u') (h' : G.Adj v v') (a : G.Walk u' v') :
    walkEdgeVec (q.append (cons h' a.reverse)) + walkEdgeVec (p.append (cons h a)) =
      (walkEdgeVec p + walkEdgeVec q) + (edge u u' + edge v v') := by
  rw [vec_app, vec_app, vec_cons, vec_cons, vec_rev]
  funext e
  simp only [Pi.add_apply]
  grind

omit [Fintype V] in
private theorem cross_walks (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun a b => ∀ t, t ∈ (P a).support → t ∉ (P b).support)
    (h0 : L 0 = R 0) (hl : ∀ i < j, G.Adj (L i) (L (i + 1)))
    (hr : ∀ i < j, G.Adj (R i) (R (i + 1))) (k : ℕ) (hk : k < j) :
    ∃ (p : G.Walk (L 0) (L k)) (q : G.Walk (L 0) (R k)),
      Stage P k p ∧ Stage P k q ∧ walkEdgeVec p + walkEdgeVec q = railSum L R k := by
  induction k with
  | zero =>
    have init : ∀ v, L 0 = v → ∃ q : G.Walk (L 0) v, Stage P 0 q ∧ walkEdgeVec q = 0 := by
      rintro _ rfl
      exact ⟨nil, by intro i t _; simp; omega, vec_nil _⟩
    obtain ⟨p, hp', ep⟩ := init _ rfl
    obtain ⟨q, hq, eq⟩ := init _ h0
    exact ⟨p, q, hp', hq, by simp [ep, eq, railSum]⟩
  | succ k ih =>
    obtain ⟨p, q, sp, sq, he⟩ := ih (by omega)
    let i : Fin j := ⟨k + 1, hk⟩
    have link : ∃ a : G.Walk (L (k + 1)) (R (k + 1)), a.support = (P i).support := by
      have ht : dest L R i = R (k + 1) := by simp [dest, i]
      exact ⟨(P i).copy rfl ht, by rw [support_copy]⟩
    obtain ⟨a, ha⟩ := link
    have hk' : k < j := by omega
    refine ⟨_, _, advance P hp hd hk sq (hr k hk') a.reverse ?_,
      advance P hp hd hk sp (hl k hk') a ?_, ?_⟩
    · intro t; rw [support_reverse, List.count_reverse, ha]
    · intro t; rw [ha]
    · rw [vec_cross, he, railSum, railSum, sum_range_succ]

private theorem finish_walk (hn : 3 ≤ Fintype.card V) (hj : 0 < j)
    (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun a b => ∀ t, t ∈ (P a).support → t ∉ (P b).support)
    (hc : ∀ t, ∃ i, t ∈ (P i).support)
    {v : V} {p : G.Walk (L 0) v} (hs : Stage P (j - 1) p) (h : G.Adj v (L j))
    (a : G.Walk (L j) (L 0)) (ha : ∀ t, a.support.count t = (P ⟨0, hj⟩).support.count t) :
    Ham G (walkEdgeVec p + (edge v (L j) + walkEdgeVec a)) := by
  rw [← vec_cons h, ← vec_app]
  apply ham_of_counts hn
  intro t
  obtain ⟨i, ht⟩ := hc t
  rw [tail_support_append, List.count_append, hs i t ht, support_cons, List.tail_cons,
    ha, link_count P hp hd i _ t ht]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

private theorem reflected_hams (hn : 3 ≤ Fintype.card V) (hj : 0 < j)
    (hp : ∀ i, (P i).IsPath)
    (hd : Pairwise fun a b => ∀ t, t ∈ (P a).support → t ∉ (P b).support)
    (hc : ∀ t, ∃ i, t ∈ (P i).support)
    (h0 : L 0 = R 0) (he : R j = L j)
    (hl : ∀ i < j, G.Adj (L i) (L (i + 1))) (hr : ∀ i < j, G.Adj (R i) (R (i + 1))) :
    ∃ a b, Ham G a ∧ Ham G b ∧ railSum L R j = a + b := by
  have lt : j - 1 < j := by omega
  obtain ⟨p, q, sp, sq, eq⟩ := cross_walks P hp hd h0 hl hr (j - 1) lt
  have h₁ : G.Adj (L (j - 1)) (L j) := by simpa [Nat.sub_add_cancel hj] using hl _ lt
  have h₂ : G.Adj (R (j - 1)) (L j) := by simpa [Nat.sub_add_cancel hj, he] using hr _ lt
  let i : Fin j := ⟨0, hj⟩
  have last : ∃ a : G.Walk (L j) (L 0), ∀ t, a.support.count t = (P i).support.count t := by
    have ht : dest L R i = L j := by simp [dest, i]
    exact ⟨(P i).reverse.copy ht rfl,
      fun t => by rw [support_copy, support_reverse, List.count_reverse]⟩
  obtain ⟨a, ha⟩ := last
  refine ⟨_, _, finish_walk P hn hj hp hd hc sp h₁ a ha,
    finish_walk P hn hj hp hd hc sq h₂ a ha, ?_⟩
  have step : railSum L R j =
      railSum L R (j - 1) + (edge (L (j - 1)) (L j) + edge (R (j - 1)) (L j)) := by
    have aux := sum_range_succ (fun i => edge (L i) (L (i + 1)) + edge (R i) (R (i + 1))) (j - 1)
    simpa only [Nat.sub_add_cancel hj, he, railSum] using aux
  rw [step, ← eq]
  funext e
  simp only [Pi.add_apply]
  grind

/-- A spanning linkage across a reflected cycle produces the two Hamilton cycles. -/
theorem even_cycle_eq_symm_diff_of_spanning_linkage
    (hk : HasSpanningKLinkages G j) (hj : 2 ≤ j)
    (c : G.Walk x x) (hc : c.IsCycle) (hl : c.length = 2 * j) :
    ∃ (u v : V) (h₁ : G.Walk u u) (h₂ : G.Walk v v),
      h₁.IsCycle ∧ (∀ t, t ∈ h₁.support) ∧ h₂.IsCycle ∧ (∀ t, t ∈ h₂.support) ∧
      walkEdgeVec c = walkEdgeVec h₁ + walkEdgeVec h₂ := by
  have hn := hk.1
  rw [Nat.card_eq_fintype_card] at hn
  have : NeZero (2 * j) := ⟨by omega⟩
  let L := c.getVert
  let R := fun i => c.getVert (2 * j - i)
  have inj {i m : ℕ} (hi : i < 2 * j) (hm : m < 2 * j) (eq : L i = L m) : i = m :=
    hc.getVert_injOn' (show i ≤ c.length - 1 by omega) (show m ≤ c.length - 1 by omega) eq
  have de (i : Fin j) : dest L R i = L (reflected j i).val := by
    rw [reflected_val]
    unfold dest
    split <;> rfl
  have bound (i : Fin j) : j ≤ (reflected j i).val := by
    rw [reflected_val]
    split <;> omega
  have hs : Function.Injective (fun i : Fin j => L i.val) :=
    fun i m e => Fin.ext (inj (by omega) (by omega) e)
  have ht : Function.Injective (dest L R : Fin j → V) := by
    intro i m e
    rw [de, de] at e
    have h := inj (ZMod.val_lt _) (ZMod.val_lt _) e
    rw [reflected_val, reflected_val] at h
    apply Fin.ext
    split_ifs at h <;> omega
  have sep (i m : Fin j) : L i.val ≠ dest L R m := by
    rw [de]
    intro e
    have := inj (by omega) (ZMod.val_lt _) e
    have := bound m
    omega
  obtain ⟨P, hp, hd, hcov⟩ := hk.2 _ _ hs ht sep
  have h0 : L 0 = R 0 := by simp [L, R, ← hl]
  have he : R j = L j := by unfold R L; rw [show 2 * j - j = j by omega]
  have left (i : ℕ) (hi : i < j) : G.Adj (L i) (L (i + 1)) :=
    c.adj_getVert_succ (by omega)
  have right (i : ℕ) (hi : i < j) : G.Adj (R i) (R (i + 1)) := by
    have h := c.adj_getVert_succ (i := 2 * j - (i + 1)) (by omega)
    rw [show 2 * j - (i + 1) + 1 = 2 * j - i by omega] at h
    exact h.symm
  obtain ⟨a, b, ⟨u, p, cp, mp, rfl⟩, ⟨v, q, cq, mq, rfl⟩, eq⟩ :=
    reflected_hams P (by omega) (by omega) hp hd hcov h0 he left right
  exact ⟨u, v, p, q, cp, mp, cq, mq, (rail_vec c hl).trans eq⟩

end Reflection

/-! Complete graphs. We first route two arbitrary pairs, reserving all
nonterminals for the first path. -/

omit [Fintype V] in
private theorem complete_arc (h : IsCompleteGraph G) (hxy : x ≠ y)
    (hx : x ∉ A) (hy : y ∉ A) : ∃ a, Arc G x y A a := by
  induction A using Finset.induction_on generalizing x with
  | empty => exact ⟨_, edge_arc (h x y hxy)⟩
  | @insert z A hz ih =>
    simp only [mem_insert, not_or] at hx hy
    obtain ⟨_, p, hp, hm, _⟩ := ih (Ne.symm hy.1) hz hy.2
    refine ⟨_, cons (h x z hx.1) p, ?_, ?_, rfl⟩
    · rw [isPath_def, support_cons, List.nodup_cons]
      exact ⟨by simp [hm, hx.1, hxy, hx.2], hp.support_nodup⟩
    · intro t
      simp only [support_cons, List.mem_cons, hm, mem_insert]
      tauto

private theorem complete_ham (h : IsCompleteGraph G) (hn : 3 ≤ Fintype.card V) :
    ∃ a, Ham G a := by
  obtain ⟨x, _, y, _, hne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset V).card by rw [card_univ]; omega)
  obtain ⟨_, p, hp, hm, _⟩ := complete_arc h hne.symm
    (A := univ \ {x, y}) (by simp) (by simp)
  refine ⟨_, close_path hn (h x y hne) p hp ?_⟩
  intro t
  rw [hm]
  simp
  tauto

private theorem complete_two (h : IsCompleteGraph G) (hn : 4 ≤ Fintype.card V) :
    HasSpanningKLinkages G 2 := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; exact hn, ?_⟩
  intro s t hs ht hst
  let A := (univ : Finset V) \ {s 0, t 0, s 1, t 1}
  obtain ⟨_, p, hp, hm, _⟩ := complete_arc h (hst 0 0) (A := A) (by simp [A]) (by simp [A])
  let q (i : Fin 2) := (cons (h _ _ (hst i i)) nil : G.Walk (s i) (t i))
  let P : ∀ i : Fin 2, G.Walk (s i) (t i) := Fin.cases p (fun i => q i.succ)
  have e0 : P 0 = p := rfl
  have e1 : P 1 = q 1 := rfl
  have dis : ∀ v, v ∈ (P 0).support → v ∉ (P 1).support := by
    intro v
    have sn : s 0 ≠ s 1 := hs.ne (by decide)
    have tn : t 0 ≠ t 1 := ht.ne (by decide)
    have h₁ := hst 0 1
    have h₂ := hst 1 0
    rw [e0, e1, hm]
    simp only [q, support_cons, support_nil, List.mem_cons, A,
      mem_sdiff, mem_univ, mem_insert, mem_singleton]
    grind
  refine ⟨P, Fin.forall_fin_two.mpr ⟨hp, ?_⟩, ?_, ?_⟩
  · rw [e1]
    simp [q, isPath_def, hst]
  · unfold Pairwise
    simp only [Fin.forall_fin_two]
    exact ⟨⟨fun h => (h rfl).elim, fun _ => dis⟩,
      ⟨fun _ v hv hv' => dis v hv' hv, fun h => (h rfl).elim⟩⟩
  · intro v
    by_cases hv : v = s 1 ∨ v = t 1
    · exact ⟨1, by simpa [e1, q] using hv⟩
    refine ⟨0, ?_⟩
    rw [e0, hm]
    simp only [A, mem_sdiff, mem_univ, mem_insert, mem_singleton]
    tauto

private def quad (x y z w : V) : E V :=
  edge x y + (edge y z + (edge z w + edge w x))

private def squares (V : Type*) [DecidableEq V] : Submodule F (E V) :=
  Submodule.span F {a | ∃ x y z w : V, Four x y z w ∧ a = quad x y z w}

private theorem four_card (h : Four x y z w) : 4 ≤ Fintype.card V := by
  have := card_le_univ ({x, y, z, w} : Finset V)
  unfold Four at h
  rw [card_insert_of_notMem (by simp; grind), card_insert_of_notMem (by simp; grind),
    card_pair h.2.2.2.2.2] at this
  exact this

private theorem squares_diff (h : IsCompleteGraph G) : squares V ≤ hamDiffSpan G := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, z, w, h4, rfl⟩
  have hk := complete_two h (four_card h4)
  obtain ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ := h4
  let c : G.Walk x x := cons (h x y hxy) (cons (h y z hyz)
    (cons (h z w hzw) (cons (h w x hxw.symm) nil)))
  have hc : c.IsCycle := by
    rw [isCycle_iff_isPath_tail_and_le_length]
    simp [c, isPath_def, tail_cons, hyz, hyw, hzw, hxy.symm, hxz.symm, hxw.symm]
  obtain ⟨u, v, p, q, hp, mp, hq, mq, eq⟩ :=
    even_cycle_eq_symm_diff_of_spanning_linkage hk le_rfl c hc (by simp [c])
  refine Submodule.subset_span ⟨_, _, ⟨u, p, hp, mp, rfl⟩, ⟨v, q, hq, mq, rfl⟩, ?_⟩
  have add : walkEdgeVec p - walkEdgeVec q = walkEdgeVec p + walkEdgeVec q := by
    funext e
    exact CharTwo.sub_eq_add (walkEdgeVec p e) (walkEdgeVec q e)
  rw [add, ← eq]
  simp [c, vec_cons, vec_nil, quad]

/-! The fan with centre o generates the cycle space. A change of one
noncentral vertex adds a square, so all fan triangles agree modulo squares. -/

private def tri (o x y : V) : E V := edge o x + edge x y + edge o y

private def fan (o : V) : Submodule F (E V) :=
  Submodule.span F {a | ∃ x y, o ≠ x ∧ o ≠ y ∧ x ≠ y ∧ a = tri o x y}

private theorem fan_spans (G : SimpleGraph V) (o : V) : ZSpace G ≤ fan o := by
  apply Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp
  intro f hf
  let b : V → F := fun x => if o = x then 0 else f (edge o x)
  have eq (x y : V) (h : G.Adj x y) : f (edge x y) = b x + b y + 0 := by
    by_cases hx : o = x
    · subst x
      simp [b, h.ne]
    by_cases hy : o = y
    · subst y
      rw [edge_symm]
      simp [b, hx]
    have ht : tri o x y ∈ fan o := Submodule.subset_span ⟨x, y, hx, hy, h.ne, rfl⟩
    have hh := (Submodule.mem_dualAnnihilator _).mp hf _ ht
    simp only [tri, map_add] at hh
    simp only [b, if_neg hx, if_neg hy, add_zero]
    grind
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro a ha
  rw [model_eval b 0 eq ha, zero_mul]

private theorem tri_sum (o x y : V) : (∑ e, tri o x y e) = 1 := by
  simp [tri, sum_add_distrib, edge, Pi.single_apply, CharTwo.add_self_eq_zero]

omit [Fintype V] in
private theorem tri_swap (o x y : V) : tri o x y = tri o y x := by
  unfold tri
  rw [edge_symm x y]
  ac_rfl

variable {o u v : V}

omit [Fintype V] in
private theorem tri_change (hx : o ≠ x) (hy : o ≠ y) (hz : o ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) : tri o x y - tri o x z ∈ squares V := by
  by_cases h : y = z
  · rw [h, sub_self]; exact Submodule.zero_mem _
  refine Submodule.subset_span ⟨o, y, x, z, ⟨hy, hx, hz, hxy.symm, h, hxz⟩, ?_⟩
  unfold tri quad
  rw [edge_symm y x, edge_symm z o]
  funext e
  simp only [Pi.sub_apply, Pi.add_apply]
  grind

omit [Fintype V] in
private theorem tri_diff (hx : o ≠ x) (hy : o ≠ y) (hxy : x ≠ y)
    (hu : o ≠ u) (hv : o ≠ v) (huv : u ≠ v) : tri o x y - tri o u v ∈ squares V := by
  by_cases h : x = u
  · subst u; exact tri_change hx hy hv hxy huv
  have h₁ := tri_change hx hy hu hxy h
  have h₂ := tri_change hu hx hv (Ne.symm h) huv
  rw [tri_swap o u x] at h₂
  simpa using (squares V).add_mem h₁ h₂

private theorem even_fan (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) :
    Z0Space G ≤ squares V := by
  obtain ⟨o, _, u, _, hu⟩ := one_lt_card.mp
    (show 1 < (univ : Finset V).card by rw [card_univ]; omega)
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (show ({o, u} : Finset V).card < (univ : Finset V).card by rw [card_pair hu, card_univ]; omega)
  simp only [mem_insert, mem_singleton, not_or] at hv
  -- Subtract the fixed triangle once for each unit of edge parity.
  have all (a : E V) (ha : a ∈ fan o) :
      a - (∑ e, a e) • tri o u v ∈ squares V := by
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨x, y, hx, hy, hxy, rfl⟩ := h
      rw [tri_sum, one_smul]
      exact tri_diff hx hy hxy hu (Ne.symm hv.1) (Ne.symm hv.2)
    | zero => simp
    | add a b _ _ ia ib =>
      simp only [Pi.add_apply, sum_add_distrib, add_smul]
      rw [add_sub_add_comm]
      exact (squares V).add_mem ia ib
    | smul k a _ ia =>
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_smul, ← smul_sub]
      exact (squares V).smul_mem k ia
  intro a ha
  simpa [ha.2] using all a (fan_spans G o ha.1)

private theorem squares_eq (h : IsCompleteGraph G) (hn : 3 ≤ Fintype.card V) :
    squares V = Z0Space G :=
  le_antisymm ((squares_diff h).trans (diff_le G)) (even_fan hn G)

/-- At order three there are no quadrangles. -/
theorem complete_Z0Space_three (h : IsCompleteGraph G) (hn : Fintype.card V = 3) :
    Z0Space G = ⊥ := by
  rw [← squares_eq h hn.ge]
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, z, w, h4, _⟩
  have := four_card h4
  omega

private theorem complete_lower (h : IsCompleteGraph G) (hn : 3 ≤ Fintype.card V) :
    Z0Space G ≤ WSpace G := by
  by_cases he : Fintype.card V = 3
  · rw [complete_Z0Space_three h he]; exact bot_le
  rw [← squares_eq h hn]
  exact (squares_diff h).trans (diff_W G)

/-- Hamilton cycles span the entire binary cycle space of an odd complete graph. -/
theorem complete_WSpace_odd (h : IsCompleteGraph G) (hn : 3 ≤ Fintype.card V)
    (ho : Odd (Fintype.card V)) : WSpace G = ZSpace G := by
  obtain ⟨_, ha⟩ := complete_ham h hn
  exact odd_span (complete_lower h hn) ha ho

/-- Hamilton cycles span the even binary cycle space of an even complete graph. -/
theorem complete_WSpace_even (h : IsCompleteGraph G) (hn : 3 ≤ Fintype.card V)
    (he : Even (Fintype.card V)) : WSpace G = Z0Space G :=
  even_span (complete_lower h hn) he

end
end PolylogToughness

