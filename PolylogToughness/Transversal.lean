module

public import PolylogToughness.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! ## The binary transversal test (Section 2.2) -/

noncomputable section
namespace PolylogToughness

open Finset Module
local notation "𝔽" => ZMod 2

structure FinSimpComplex (α : Type*) [DecidableEq α] where
  faces : Finset (Finset α)
  mem_empty : ∅ ∈ faces
  down_closed : ∀ {σ τ}, σ ∈ faces → τ ⊆ σ → τ ∈ faces

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private abbrev C (α : Type*) := Finset α → 𝔽

/-- Degree is cardinality, so the empty face has degree zero. -/
def Chain (K : FinSimpComplex α) (k : ℕ) : Submodule 𝔽 (Finset α → 𝔽) where
  carrier := {z | ∀ s, z s ≠ 0 → s ∈ K.faces ∧ s.card = k}
  zero_mem' := fun _ h => (h rfl).elim
  add_mem' := by
    intro x y hx hy s h
    by_cases he : x s = 0
    · exact hy s (by simpa [he] using h)
    exact hx s he
  smul_mem' := by
    intro c x hx s h
    exact hx s (fun e => h (by simp [e]))

variable [Fintype α] [Fintype β]

/-- Sum over the one-vertex cofaces of each face. -/
def bdry : (Finset α → 𝔽) →ₗ[𝔽] (Finset α → 𝔽) where
  toFun z s := ∑ x : α, if x ∈ s then 0 else z (insert x s)
  map_add' z w := by
    ext s
    simp [← sum_add_distrib, ite_add_ite]
  map_smul' c z := by
    ext s
    simp [mul_sum, mul_ite]

private theorem db (z : C α) (s : Finset α) :
    bdry z s = ∑ x : α, if x ∈ s then 0 else z (insert x s) := rfl

private theorem twice {M : Type*} [AddCommGroup M] [Module 𝔽 M] (x : M) :
    x + x = 0 := by
  simpa [add_smul] using congrArg (fun c : 𝔽 => c • x) (CharTwo.add_self_eq_zero (1 : 𝔽))

private theorem cancel2 {M : Type*} [AddCommGroup M] [Module 𝔽 M] {x y : M} :
    x + y = 0 ↔ x = y := by
  rw [← twice y, add_left_inj]

private theorem double_sum {ι : Type*} {M : Type*} [AddCommGroup M] [Module 𝔽 M]
    (s : Finset ι) (f : ι → ι → M) (hs : ∀ x y, f x y = f y x) (hd : ∀ x, f x x = 0) :
    ∑ x ∈ s, ∑ y ∈ s, f x y = 0 := by
  rw [← sum_product']
  refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun p _ => cancel2.mpr (hs _ _)
  · rintro ⟨x,y⟩ _ hn h
    exact hn (by simpa [show y = x from congrArg Prod.fst h] using hd x)
  · intro p hp
    exact mem_product.mpr (mem_product.mp hp).symm

theorem bdry_bdry (z : Finset α → 𝔽) : bdry (bdry z) = 0 := by
  funext s
  simp only [db, Pi.zero_apply]
  refine Eq.trans ?_ (double_sum univ (fun x y => if x ∈ s then 0 else
    if y ∈ insert x s then 0 else z (insert y (insert x s)))
    (by
      intro x y
      by_cases h : x = y
      · subst x; rfl
      simp only [mem_insert, h, Ne.symm h, false_or, insert_comm y x]
      split_ifs <;> rfl) (by intro x; simp))
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ s <;> simp [h]

def HasHomConn (K : FinSimpComplex α) (a : ℕ) : Prop :=
  ∀ k < a, ∀ z ∈ Chain K k, bdry z = 0 → ∃ w ∈ Chain K (k + 1), bdry w = z

variable {K : FinSimpComplex α} {L : FinSimpComplex β} {k a b : ℕ}

omit [Fintype α] in
private theorem coeff {z : C α} (h : z ∈ Chain K k) {s} (hs : z s ≠ 0) :
    s ∈ K.faces ∧ s.card = k := h s hs

private theorem coface {z : C α} {s} (h : bdry z s ≠ 0) :
    ∃ x, x ∉ s ∧ z (insert x s) ≠ 0 := by
  by_contra! he
  exact h (sum_eq_zero fun x _ => by split <;> simp_all)

private theorem chainD {z : C α} (h : z ∈ Chain K k) :
    bdry z ∈ Chain K (k - 1) := by
  intro s hs
  obtain ⟨x,hx,hz⟩ := coface hs
  obtain ⟨hm,hc⟩ := coeff h hz
  rw [card_insert_of_notMem hx] at hc
  exact ⟨K.down_closed hm (subset_insert _ _), by omega⟩


theorem hasHomConn_of_cone (v : α) (hv : ∀ s ∈ K.faces, insert v s ∈ K.faces)
    (a : ℕ) : HasHomConn K a := by
  intro k _ z hz hd
  let w : C α := fun s => if v ∈ s then z (s.erase v) else 0
  refine ⟨w, ?_, ?_⟩
  · intro s hs
    by_cases h : v ∈ s
    · obtain ⟨hm,hc⟩ := coeff hz (s := s.erase v) (by simpa [w,h] using hs)
      rw [card_erase_of_mem h] at hc
      have := card_pos.mpr ⟨v,h⟩
      exact ⟨by simpa [insert_erase h] using hv _ hm, by omega⟩
    · exact (hs (by simp [w,h])).elim
  funext s
  rw [db]
  by_cases h : v ∈ s
  · have e := congrFun hd (s.erase v)
    rw [db, ← sum_erase_add _ _ (mem_univ v), if_neg (notMem_erase _ _),
      insert_erase h, Pi.zero_apply] at e
    rw [← sum_erase_add _ _ (mem_univ v), if_pos h, add_zero, ← cancel2.mp e]
    apply sum_congr rfl
    intro x hx
    have ne := (mem_erase.mp hx).1
    simp [w,h,erase_insert_of_ne ne,ne]
  · rw [sum_eq_single v]
    · simp [w,h]
    · intro x _ nx
      simp [w,h,Ne.symm nx]
    · simp

private def cut (t : Finset α) (z : C α) : C α :=
  fun s => if Disjoint s t then z (s ∪ t) else 0

private theorem cutD (t : Finset α) (z : C α) : bdry (cut t z) = cut t (bdry z) := by
  funext s
  rw [db]
  by_cases h : Disjoint s t
  · simp only [cut, h, if_true, db]
    apply sum_congr rfl
    intro x _
    simp only [disjoint_insert_left, h, and_true, mem_union, insert_union]
    split_ifs <;> simp_all
  · rw [cut, if_neg h]
    exact sum_eq_zero fun x _ => by simp [cut, disjoint_insert_left,h]

/-- Kill the coefficients containing a fixed face by filling its link. -/
private theorem repair {M : FinSimpComplex α} {t : Finset α} {z : C α}
    (hz : z ∈ Chain K k) (hd : ∀ s, t ⊆ s → bdry z s = 0)
    (link : ∀ s, s ∈ M.faces ↔ Disjoint s t ∧ s ∪ t ∈ K.faces)
    (hc : HasHomConn M a) (hk : k < a + t.card) :
    ∃ w ∈ Chain K (k+1), ∀ s, t ⊆ s → (z + bdry w) s = 0 := by
  by_cases lt : k < t.card
  · refine ⟨0, (Chain K _).zero_mem, fun s h => ?_⟩
    rw [map_zero, add_zero]
    by_contra he
    exact lt.not_ge ((coeff hz he).2 ▸ card_le_card h)
  have hcut : cut t z ∈ Chain M (k - t.card) := by
    intro s hs
    by_cases h : Disjoint s t
    · obtain ⟨hm,he⟩ := coeff hz (s := s ∪ t) (by simpa [cut,h] using hs)
      rw [card_union_of_disjoint h] at he
      exact ⟨(link s).mpr ⟨h,hm⟩, by omega⟩
    exact (hs (by simp [cut,h])).elim
  have hd' : bdry (cut t z) = 0 := by
    rw [cutD]
    funext s
    simp [cut, hd _ (subset_union_right (s₁ := s))]
  obtain ⟨u,hu,he⟩ := hc _ (by omega) _ hcut hd'
  let w : C α := fun s => if t ⊆ s then u (s \ t) else 0
  have hw : w ∈ Chain K (k+1) := by
    intro s hs
    by_cases h : t ⊆ s
    · obtain ⟨hm,hn⟩ := coeff hu (s := s \ t) (by simpa [w,h] using hs)
      rw [card_sdiff_of_subset h] at hn
      have := card_le_card h
      exact ⟨by simpa [sdiff_union_of_subset h] using ((link _).mp hm).2, by omega⟩
    exact (hs (by simp [w,h])).elim
  have hw' : cut t w = u := by
    funext s
    by_cases h : Disjoint s t
    · simp [cut,h,w,union_sdiff_cancel_right h]
    · rw [cut, if_neg h]
      exact (by_contra fun hu' => h ((link _).mp (coeff hu hu').1).1).symm
  refine ⟨w, hw, fun s h => cancel2.mpr ?_⟩
  have e := congrFun ((cutD t w).symm.trans ((congrArg bdry hw').trans he)) (s \ t)
  simpa [cut, sdiff_union_of_subset h, show Disjoint (s \ t) t from disjoint_left.mpr fun _ hs ht => (mem_sdiff.mp hs).2 ht] using e.symm


/-! ### Claim 1. Splitting the boundary maps and contracting the join -/

private theorem sectionD (K : FinSimpComplex α) (i : ℕ) :
    ∃ H : C α →ₗ[𝔽] C α, (∀ z, H z ∈ Chain K (i+1)) ∧
      ∀ w ∈ Chain K (i+1), bdry (H (bdry w)) = bdry w := by
  let P := Chain K (i+1)
  let d := bdry.comp P.subtype
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨f,hf⟩ := g.exists_extend
  refine ⟨P.subtype.comp f, fun z => (f z).property, ?_⟩
  intro w hw
  let x := d.rangeRestrict ⟨w,hw⟩
  have he : f (bdry w) = g x := LinearMap.congr_fun hf x
  change d (f (bdry w)) = _
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg x)

private def degreePart (α : Type*) (i : ℕ) : C α →ₗ[𝔽] C α where
  toFun z s := if s.card = i then z s else 0
  map_add' x y := by ext s; simp [ite_add_ite]
  map_smul' c x := by ext s; simp [mul_ite]

private theorem splitD (hc : HasHomConn K a) :
    ∃ H : C α →ₗ[𝔽] C α, (∀ i, ∀ z ∈ Chain K i, H z ∈ Chain K (i+1)) ∧
      ∀ i < a, ∀ z ∈ Chain K i, bdry z = 0 → bdry (H z) = z := by
  choose f hf he using sectionD K
  let H := ∑ j ∈ range a, (f j).comp (degreePart α j)
  have evalH (i) (z) (hz : z ∈ Chain K i) : H z = if i < a then f i z else 0 := by
    have hp (j : ℕ) : degreePart α j z = if j = i then z else 0 := by
      funext s
      change (if s.card = j then z s else 0) = _
      by_cases hs : z s = 0
      · split_ifs <;> simp [hs]
      rw [(coeff hz hs).2]
      simp only [eq_comm (a := i) (b := j)]
      split <;> rfl
    simp only [H, LinearMap.sum_apply, LinearMap.comp_apply, hp, apply_ite (⇑(f _)), map_zero,
      sum_ite_eq', mem_range]
  refine ⟨H, fun i z hz => ?_, fun i hi z hz hd => ?_⟩
  · rw [evalH i z hz]
    split
    · exact hf i z
    · exact (Chain _ _).zero_mem
  · rw [evalH i z hz, if_pos hi]
    obtain ⟨w,hw,rfl⟩ := hc i hi z hz hd
    exact he i w hw

private theorem contraction (hc : HasHomConn K a) :
    ∃ U : C α →ₗ[𝔽] C α, (∀ i, ∀ z ∈ Chain K i, U z ∈ Chain K (i+1)) ∧
      ∀ i < a, ∀ z ∈ Chain K i, bdry (U z) + U (bdry z) = z := by
  obtain ⟨H, hH, he⟩ := splitD hc
  have key (i) (z) (hz : z ∈ Chain K i) : H (bdry z) ∈ Chain K i := by
    cases i with
    | zero =>
      have e : bdry z = 0 := by
        funext s
        by_contra hn
        obtain ⟨x,hx,hs⟩ := coface (z := z) (s := s) hn
        simpa [card_insert_of_notMem hx] using (coeff hz hs).2
      rw [e,map_zero]
      exact (Chain _ _).zero_mem
    | succ i => exact hH i _ (chainD hz)
  let U := H.comp (LinearMap.id + H.comp bdry)
  refine ⟨U, fun i z hz => hH i _ ((Chain K i).add_mem hz (key i z hz)), ?_⟩
  intro i hi z hz
  have h : bdry (z + H (bdry z)) = 0 := by
    rw [map_add, he _ (by omega : i-1 < a) _ (chainD hz) (bdry_bdry z), twice]
  simp only [U, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    bdry_bdry, map_zero, add_zero]
  rw [he i hi _ ((Chain K i).add_mem hz (key i z hz)) h, add_assoc, twice, add_zero]

def FinSimpComplex.join (K : FinSimpComplex α) (L : FinSimpComplex β) :
    FinSimpComplex (α ⊕ β) where
  faces := univ.filter fun s => s.toLeft ∈ K.faces ∧ s.toRight ∈ L.faces
  mem_empty := by
    simp [show (∅ : Finset (α ⊕ β)).toLeft = ∅ by ext; simp,
      show (∅ : Finset (α ⊕ β)).toRight = ∅ by ext; simp, K.mem_empty, L.mem_empty]
  down_closed := by
    intro s t hs ht
    simp only [mem_filter,mem_univ,true_and] at *
    exact ⟨K.down_closed hs.1 (fun _ h => mem_toLeft.mpr (ht (mem_toLeft.mp h))),
      L.down_closed hs.2 (fun _ h => mem_toRight.mpr (ht (mem_toRight.mp h)))⟩


private def Grid (K : FinSimpComplex α) (L : FinSimpComplex β) (k : ℕ)
    (z : Finset α → C β) : Prop :=
  ∀ s t, z s t ≠ 0 → s ∈ K.faces ∧ t ∈ L.faces ∧ s.card + t.card = k

omit [Fintype α] [Fintype β] in
private theorem Grid.flip {z : Finset α → C β} (hz : Grid K L k z) :
    Grid L K k (fun t s => z s t) := by
  intro t s h
  obtain ⟨hs,ht,he⟩ := hz s t h
  exact ⟨ht,hs,(add_comm ..).trans he⟩

private theorem grid_chain {z : C (α ⊕ β)} :
    z ∈ Chain (K.join L) k ↔ Grid K L k (fun s t => z (s.disjSum t)) := by
  constructor
  · intro h s t hn
    simpa [FinSimpComplex.join, and_assoc] using coeff h (s := s.disjSum t) hn
  · intro h s hs
    have hh := h s.toLeft s.toRight (by simpa [toLeft_disjSum_toRight] using hs)
    simpa [FinSimpComplex.join, and_assoc, card_toLeft_add_card_toRight] using hh

omit [Fintype α] [Fintype β] in
private theorem Grid.row {z : Finset α → C β} (hz : Grid K L k z) (s : Finset α) :
    z s ∈ Chain L (k - s.card) := by
  intro t ht
  obtain ⟨_,h,e⟩ := hz s t ht
  exact ⟨h,by omega⟩

omit [Fintype α] [Fintype β] in
private theorem Grid.lift {z : Finset α → C β} (hz : Grid K L k z)
    {U : C β →ₗ[𝔽] C β} (hu : ∀ i, ∀ x ∈ Chain L i, U x ∈ Chain L (i+1)) :
    Grid K L (k+1) (fun s => U (z s)) := by
  intro s t ht
  have ne : z s ≠ 0 := by intro e; simp [e] at ht
  obtain ⟨r,hr⟩ := Function.ne_iff.mp ne
  obtain ⟨hs,_,e⟩ := hz s r hr
  obtain ⟨hm,hc⟩ := coeff (hu _ _ (hz.row s)) ht
  exact ⟨hs,hm,by omega⟩

private theorem joinD (z : C (α ⊕ β)) (s : Finset α) (t : Finset β) :
    bdry z (s.disjSum t) =
    bdry (fun u => z (u.disjSum t)) s + bdry (fun u => z (s.disjSum u)) t := by
  rw [db, Fintype.sum_sum_type, db, db]
  have e (x : α) : insert (Sum.inl x) (s.disjSum t) = (insert x s).disjSum t := by
    simp [eq_disjSum_iff, toLeft_insert_inl, toRight_insert_inl]
  have f (x : β) : insert (Sum.inr x) (s.disjSum t) = s.disjSum (insert x t) := by
    simp [eq_disjSum_iff, toLeft_insert_inr, toRight_insert_inr]
  simp [e,f]

omit [DecidableEq β] [Fintype β] in
private theorem cross (z : Finset α → C β) (U : C β →ₗ[𝔽] C β)
    (s : Finset α) (t : Finset β) :
    bdry (fun r => U (z r) t) s = U (fun u => bdry (fun r => z r u) s) t := by
  have h : (fun u => bdry (fun r => z r u) s) =
      ∑ x : α, if x ∈ s then (0 : C β) else z (insert x s) := by
    funext u
    simp [db, Finset.sum_apply,ite_apply]
  rw [h, map_sum, Finset.sum_apply, db]
  apply sum_congr rfl
  intro x _
  split <;> simp


private theorem cycle_grid {z : C (α ⊕ β)} (hd : bdry z = 0) (s : Finset α) (t : Finset β) :
    bdry (fun r => z (r.disjSum t)) s = bdry (fun r => z (s.disjSum r)) t := by
  apply cancel2.mp
  rw [← joinD,hd]; rfl

theorem hasHomConn_join (hK : HasHomConn K a) (hL : HasHomConn L b) :
    HasHomConn (K.join L) (a+b) := by
  obtain ⟨U,hu,eu⟩ := contraction hK
  obtain ⟨V,hv,ev⟩ := contraction hL
  intro k hk z hz hd
  let x (s : Finset α) (t : Finset β) := z (s.disjSum t)
  have hx : Grid K L k x := grid_chain.mp hz
  let w : C (α ⊕ β) := fun p => V (x p.toLeft) p.toRight
  have hw : w ∈ Chain (K.join L) (k+1) := by
    apply grid_chain.mpr
    simpa only [w,toLeft_disjSum,toRight_disjSum] using hx.lift hv
  let y := z + bdry w
  have hy : y ∈ Chain (K.join L) k := (Chain _ _).add_mem hz (chainD hw)
  have dy : bdry y = 0 := by simp [y,hd,bdry_bdry]
  have low (s : Finset α) (t : Finset β) (ht : t.card < b) : y (s.disjSum t) = 0 := by
    by_cases he : s.card + t.card = k
    · have e : (fun u => bdry (fun r => x r u) s) = bdry (x s) :=
        funext (cycle_grid hd s)
      change z _ + bdry w _ = _
      rw [joinD]
      simp only [w,toLeft_disjSum,toRight_disjSum]
      rw [cross x V, e, add_comm (V _ t), ← Pi.add_apply, ev _ (by omega) _ (hx.row s)]
      exact twice _
    by_contra hn
    exact he ((grid_chain.mp hy) s t hn).2.2
  let q (t : Finset β) (s : Finset α) := y (s.disjSum t)
  have hq : Grid L K k q := (grid_chain.mp hy).flip
  let u : C (α ⊕ β) := fun p => U (q p.toRight) p.toLeft
  have hu' : u ∈ Chain (K.join L) (k+1) := by
    apply grid_chain.mpr
    simpa only [u,toLeft_disjSum,toRight_disjSum] using (hq.lift hu).flip
  have du : bdry u = y := by
    funext p
    obtain ⟨s,t,rfl⟩ : ∃ s t, p = disjSum s t := ⟨_,_,toLeft_disjSum_toRight.symm⟩
    have e : (fun r => bdry (fun v => q v r) t) = bdry (q t) :=
      funext fun r => (cycle_grid dy r t).symm
    rw [joinD]
    simp only [u,toLeft_disjSum,toRight_disjSum]
    rw [cross q U, e, ← Pi.add_apply]
    change _ = q t s
    by_cases ht : t.card < b ∨ k < t.card
    · have ez : q t = 0 := by
        funext r
        rcases ht with h|h
        · exact low r t h
        by_contra hn
        have := (hq t r hn).2.2
        omega
      rw [ez,map_zero,map_zero,map_zero,add_zero]
    rw [eu _ (by omega) _ (hq.row t)]
  refine ⟨u + w, (Chain _ _).add_mem hu' hw, ?_⟩
  rw [map_add,du,show y = z + bdry w from rfl,add_assoc,twice,add_zero]


/-! ### Claim 2. Deleting an edge and removing its two closed neighborhoods -/

def indOn (J : SimpleGraph α) (A : Finset α) : FinSimpComplex α := by
  classical
  exact {
    faces := A.powerset.filter fun s => J.IsIndepSet (s : Set α)
    mem_empty := by simp [SimpleGraph.IsIndepSet]
    down_closed := by
      intro s t hs ht
      simp only [mem_filter,mem_powerset] at *
      exact ⟨ht.trans hs.1, hs.2.mono (coe_subset.mpr ht)⟩ }

def indepComplex (J : SimpleGraph α) := indOn J univ

omit [Fintype α] in
private theorem ind_mem {J : SimpleGraph α} {A s : Finset α} :
    s ∈ (indOn J A).faces ↔ s ⊆ A ∧ ∀ u ∈ s, ∀ v ∈ s, ¬ J.Adj u v := by
  classical
  simp only [indOn, mem_filter, mem_powerset]
  exact and_congr_right fun _ => ⟨fun h _ hu _ hv e => h hu hv e.ne e,
    fun h _ hu _ hv _ => h _ hu _ hv⟩

private def removePair (J : SimpleGraph α) (x y : α) : SimpleGraph α where
  Adj u v := J.Adj u v ∧ ¬(u = x ∧ v = y) ∧ ¬(u = y ∧ v = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun e => h.2.2 e.symm, fun e => h.2.1 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private def away (J : SimpleGraph α) (A : Finset α) (x y : α) : Finset α := by
  classical
  exact A.filter fun u => ¬J.Adj u x ∧ ¬J.Adj u y

omit [Fintype α] [DecidableEq α] in
private theorem away_mem {J : SimpleGraph α} {A : Finset α} {x y u : α} :
    u ∈ away J A x y ↔ u ∈ A ∧ ¬J.Adj u x ∧ ¬J.Adj u y := by
  classical
  exact mem_filter

omit [Fintype α] in
private theorem pair_link {J : SimpleGraph α} {A : Finset α} {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (e : J.Adj x y) (s : Finset α) :
    s ∈ (indOn (removePair J x y) (away J A x y)).faces ↔
    Disjoint s {x,y} ∧ s ∪ {x,y} ∈ (indOn (removePair J x y) A).faces := by
  rw [ind_mem, ind_mem, disjoint_left]
  constructor
  · rintro ⟨h,g⟩
    have f := fun u hu => away_mem.mp (h (show u ∈ s from hu))
    refine ⟨?_, union_subset (fun u hu => (f u hu).1) (by simp [insert_subset_iff,hx,hy]), ?_⟩
    · intro u hu ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact (f _ hu).2.2 e
      · exact (f _ hu).2.1 e.symm
    · intro u hu v hv hAdj
      simp only [mem_union,mem_insert,mem_singleton] at hu hv
      rcases hu with hu|rfl|rfl <;> rcases hv with hv|rfl|rfl
      · exact g _ hu _ hv hAdj
      · exact (f _ hu).2.1 hAdj.1
      · exact (f _ hu).2.2 hAdj.1
      · exact (f _ hv).2.1 hAdj.1.symm
      · exact hAdj.ne rfl
      · exact hAdj.2.1 ⟨rfl,rfl⟩
      · exact (f _ hv).2.2 hAdj.1.symm
      · exact hAdj.2.2 ⟨rfl,rfl⟩
      · exact hAdj.ne rfl
  · rintro ⟨hd,h,g⟩
    refine ⟨?_,fun u hu v hv => g u (mem_union_left _ hu) v (mem_union_left _ hv)⟩
    intro u hu
    have hn : u ≠ x ∧ u ≠ y := by simpa using hd hu
    have h' := g u (mem_union_left _ hu)
    exact away_mem.mpr ⟨h (mem_union_left _ hu),
      fun he => h' x (by simp) ⟨he,by simp [hn.1,hn.2]⟩,
      fun he => h' y (by simp) ⟨he,by simp [hn.1,hn.2]⟩⟩

private theorem ind_step {J : SimpleGraph α} {A : Finset α} {x y : α}
    (hx : x ∈ A) (hy : y ∈ A) (e : J.Adj x y)
    (h₁ : HasHomConn (indOn (removePair J x y) A) a)
    (h₂ : HasHomConn (indOn (removePair J x y) (away J A x y)) (a-1)) :
    HasHomConn (indOn J A) a := by
  intro k hk z hz hd
  have hz' : z ∈ Chain (indOn (removePair J x y) A) k := by
    intro s hs
    obtain ⟨hm,he⟩ := coeff hz hs
    obtain ⟨h,g⟩ := ind_mem.mp hm
    exact ⟨ind_mem.mpr ⟨h,fun u hu v hv h' => g u hu v hv h'.1⟩,he⟩
  obtain ⟨w,hw,dw⟩ := h₁ _ hk _ hz' hd
  have h (s : Finset α) (hs : {x,y} ⊆ s) : bdry w s = 0 := by
    rw [dw]
    by_contra hn
    exact (ind_mem.mp (coeff hz hn).1).2 x (hs (by simp)) y (hs (by simp)) e
  have ct : ({x,y} : Finset α).card = 2 := by simp [e.ne]
  obtain ⟨u,hu,he⟩ := repair hw h (pair_link hx hy e) h₂ (by omega)
  refine ⟨w + bdry u, ?_, by rw [map_add,bdry_bdry,add_zero,dw]⟩
  have h' := (Chain _ _).add_mem hw (chainD hu)
  intro s hs
  obtain ⟨hm,hc⟩ := coeff h' hs
  obtain ⟨ha,hg⟩ := ind_mem.mp hm
  have hn : ¬ {x,y} ⊆ s := fun hsub => hs (he s hsub)
  refine ⟨ind_mem.mpr ⟨ha,?_⟩,hc⟩
  intro r hr t ht adj
  apply hg r hr t ht
  exact ⟨adj,fun ⟨h₁,h₂⟩ => hn (by simp [insert_subset_iff,← h₁,← h₂,hr,ht]),
    fun ⟨h₁,h₂⟩ => hn (by simp [insert_subset_iff,← h₁,← h₂,hr,ht])⟩


private def arcs (J : SimpleGraph α) : Finset (α × α) := by
  classical
  exact univ.filter fun p => J.Adj p.1 p.2

private theorem ind_conn (J : SimpleGraph α) (A : Finset α)
    (h : ∀ D : Finset α, D ⊆ A → (∀ u ∈ A, ∃ v ∈ D, J.Adj u v) → 2*a ≤ D.card) :
    HasHomConn (indOn J A) a := by
  classical
  induction eqn : (arcs J).card using Nat.strong_induction_on generalizing J A a with
  | h n ih =>
    by_cases edge : ∃ x ∈ A, ∃ y ∈ A, J.Adj x y
    · obtain ⟨x,hx,y,hy,e⟩ := edge
      have lt : (arcs (removePair J x y)).card < n := by
        rw [← eqn]
        apply card_lt_card
        simp only [ssubset_def, subset_iff,arcs,mem_filter,mem_univ,true_and]
        exact ⟨fun _ h' => h'.1, fun hh => (hh (x := (x,y)) e).2.1 ⟨rfl,rfl⟩⟩
      apply ind_step hx hy e
      · refine ih _ lt _ _ ?_ rfl
        intro D hs hd
        apply h D hs
        intro u hu
        obtain ⟨v,hv,he⟩ := hd u hu
        exact ⟨v,hv,he.1⟩
      · refine ih _ lt _ _ ?_ rfl
        intro D hs hd
        have hsub : D ⊆ A := fun _ hu => (away_mem.mp (hs hu)).1
        have hle := h (insert x (insert y D)) (by simp [insert_subset_iff,hx,hy,hsub])
        have dom : ∀ u ∈ A, ∃ v ∈ insert x (insert y D), J.Adj u v := by
          intro u hu
          by_cases h₁ : J.Adj u x
          · exact ⟨x,by simp,h₁⟩
          by_cases h₂ : J.Adj u y
          · exact ⟨y,by simp,h₂⟩
          obtain ⟨v,hv,he⟩ := hd u (away_mem.mpr ⟨hu,h₁,h₂⟩)
          exact ⟨v,by simp [hv],he.1⟩
        have := hle dom
        have := card_insert_le x (insert y D)
        have := card_insert_le y D
        omega
    · push Not at edge
      rcases A.eq_empty_or_nonempty with he|⟨v,hv⟩
      · have := h ∅ (empty_subset _) (by simp [he])
        simp at this
        intro k hk
        omega
      apply hasHomConn_of_cone v
      intro s hs
      have sub := insert_subset hv (ind_mem.mp hs).1
      exact ind_mem.mpr ⟨sub,fun u hu v hv => edge u (sub hu) v (sub hv)⟩

theorem hasHomConn_indepComplex (J : SimpleGraph α)
    (h : ∀ D : Finset α, (∀ u, ∃ v ∈ D, J.Adj u v) → 2*a ≤ D.card) :
    HasHomConn (indepComplex J) a :=
  ind_conn J univ fun D _ hd => h D fun u => hd u (mem_univ _)


/-! ### Claim 3. Deletion and contraction of columns -/

section Columns
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] (f : α → W)

private def colSpan (A : Finset α) := Submodule.span 𝔽 (f '' (A : Set α))

omit [DecidableEq α] [Fintype α] in
private theorem independent_rank {A : Finset α} (h : LinearIndepOn 𝔽 f (A : Set α)) :
    finrank 𝔽 (colSpan f A) = A.card := by
  unfold colSpan
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card (b := fun x : A => f x) h).trans (Fintype.card_coe A)

/-- The columns in T have already been contracted. -/
def columns (A T : Finset α) (ht : LinearIndepOn 𝔽 f (T : Set α)) :
    FinSimpComplex α := by
  classical
  exact {
    faces := A.powerset.filter fun s => LinearIndepOn 𝔽 f (↑(s ∪ T) : Set α)
    mem_empty := by simp [ht]
    down_closed := by
      intro s t hs h
      simp only [mem_filter,mem_powerset] at *
      exact ⟨h.trans hs.1,hs.2.mono (coe_subset.mpr (union_subset_union h le_rfl))⟩ }

omit [Fintype α] in
private theorem col_mem {A T s : Finset α} {ht : LinearIndepOn 𝔽 f (T : Set α)} :
    s ∈ (columns f A T ht).faces ↔ s ⊆ A ∧ LinearIndepOn 𝔽 f (↑(s ∪ T) : Set α) := by
  classical
  simp [columns]

omit [Fintype α] in
private theorem col_link {A T : Finset α} {v : α} (hv : v ∈ A)
    {ht : LinearIndepOn 𝔽 f (T : Set α)}
    {ht' : LinearIndepOn 𝔽 f (↑(insert v T) : Set α)} (s : Finset α) :
    s ∈ (columns f (A.erase v) (insert v T) ht').faces ↔
      Disjoint s {v} ∧ s ∪ {v} ∈ (columns f A T ht).faces := by
  rw [col_mem, col_mem,subset_erase,disjoint_singleton_right, union_subset_iff,
    singleton_subset_iff, and_iff_left hv, union_assoc, singleton_union]
  tauto

private theorem col_step {A T : Finset α} {v : α} (hv : v ∈ A)
    {ht : LinearIndepOn 𝔽 f (T : Set α)}
    (del : HasHomConn (columns f (A.erase v) T ht) a)
    (lnk : ∀ ht', HasHomConn (columns f (A.erase v) (insert v T) ht') (a-1)) :
    HasHomConn (columns f A T ht) a := by
  intro k hk z hz hd
  obtain ⟨u,hu,he⟩ : ∃ u ∈ Chain (columns f A T ht) (k+1),
      ∀ s, ({v} : Finset α) ⊆ s → (z + bdry u) s = 0 := by
    by_cases hv' : LinearIndepOn 𝔽 f (↑(insert v T) : Set α)
    · exact repair hz (fun _ _ => by rw [hd]; rfl) (col_link f hv) (lnk hv') (by simp; omega)
    refine ⟨0,(Chain _ _).zero_mem, fun s hs => ?_⟩
    rw [map_zero,add_zero]
    by_contra hn
    apply hv'
    exact ((col_mem f).mp (coeff hz hn).1).2.mono (coe_subset.mpr
      (insert_subset (mem_union_left _ (singleton_subset_iff.mp hs)) subset_union_right))
  have h' := (Chain _ _).add_mem hz (chainD hu)
  have hz' : z + bdry u ∈ Chain (columns f (A.erase v) T ht) k := by
    intro s hs
    obtain ⟨hm,hc⟩ := coeff h' hs
    obtain ⟨ha,hi⟩ := (col_mem f).mp hm
    exact ⟨(col_mem f).mpr ⟨subset_erase.mpr ⟨ha,fun h => hs (he s (singleton_subset_iff.mpr h))⟩,
      hi⟩,hc⟩
  obtain ⟨w,hw,dw⟩ := del _ hk _ hz' (by rw [map_add,hd,bdry_bdry,add_zero])
  refine ⟨w + u,(Chain _ _).add_mem ?_ hu,by rw [map_add,dw,add_assoc,twice,add_zero]⟩
  intro s hs
  obtain ⟨hm,hc⟩ := coeff hw hs
  obtain ⟨ha,hi⟩ := (col_mem f).mp hm
  exact ⟨(col_mem f).mpr ⟨ha.trans (erase_subset _ _),hi⟩,hc⟩

private theorem col_conn (A T : Finset α) (ht : LinearIndepOn 𝔽 f (T : Set α))
    (hd : Disjoint A T) (hr : a + T.card ≤ finrank 𝔽 (colSpan f (A ∪ T))) :
    HasHomConn (columns f A T ht) a := by
  induction A using Finset.induction_on generalizing T a with
  | empty =>
    rw [empty_union,independent_rank f ht] at hr
    intro k hk
    omega
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union] at hr
    by_cases dep : f v ∈ colSpan f (A ∪ T)
    · have e : colSpan f (insert v (A ∪ T)) = colSpan f (A ∪ T) := by
        unfold colSpan
        rw [coe_insert, Set.image_insert_eq,Submodule.span_insert_eq_span dep]
      apply col_step f (mem_insert_self v A)
      · rw [erase_insert hv]
        exact ih T ht hd.2 (e ▸ hr)
      intro ht'
      rw [erase_insert hv]
      by_cases ha : a = 0
      · subst a; intro k hk; omega
      apply ih _ ht' (disjoint_insert_right.mpr ⟨hv,hd.2⟩)
      rw [union_insert,card_insert_of_notMem hd.1]
      omega
    apply hasHomConn_of_cone v
    intro s hs
    obtain ⟨h,hi⟩ := (col_mem f).mp hs
    apply (col_mem f).mpr
    refine ⟨insert_subset (by simp) h, ?_⟩
    by_cases he : v ∈ s
    · rwa [insert_eq_of_mem he]
    rw [insert_union,coe_insert]
    apply hi.insert
    exact fun hm => dep (Submodule.span_mono (Set.image_mono (coe_subset.mpr
      (union_subset_union ((subset_insert_iff_of_notMem he).mp h) le_rfl))) hm)

def matOn (A : Finset α) :=
  columns f A ∅ (by simp)

omit [Fintype α] in
private theorem mat_mem {A s : Finset α} :
    s ∈ (matOn f A).faces ↔ s ⊆ A ∧ LinearIndepOn 𝔽 f (s : Set α) := by
  simp [matOn,col_mem]

private theorem mat_conn (A : Finset α) :
    HasHomConn (matOn f A) (finrank 𝔽 (colSpan f A)) :=
  col_conn f A ∅ _ (by simp) (by rw [union_empty]; simp)

def linMatroidComplex := matOn f univ

theorem hasHomConn_linearMatroid {r : ℕ}
    (hr : r ≤ finrank 𝔽 (Submodule.span 𝔽 (Set.range f))) :
    HasHomConn (linMatroidComplex f) r := by
  refine col_conn f univ ∅ (by simp) (by simp) ?_
  rw [union_empty]
  unfold colSpan
  rw [coe_univ, Set.image_univ, card_empty, add_zero]
  exact hr

end Columns


/-! ### Filling the color simplex -/

omit [Fintype α] in
private theorem facet_cycle (X : Finset α) (f : Finset α → C β)
    (h : ∀ x ∈ X, bdry (f (X.erase x)) = ∑ y ∈ X.erase x, f ((X.erase x).erase y)) :
    bdry (∑ x ∈ X, f (X.erase x)) = 0 := by
  rw [map_sum]
  let g (x y : α) := if y = x then (0 : C β) else f ((X.erase x).erase y)
  refine Eq.trans ?_ (double_sum X g ?_ (by simp [g]))
  · apply sum_congr rfl
    intro x hx
    rw [h x hx, ← sum_erase_add X (g x) hx, show g x x = 0 by simp [g], add_zero]
    apply sum_congr rfl
    intro y hy
    exact (if_neg (mem_erase.mp hy).1).symm
  · intro x y
    by_cases he : x = y
    · rw [he]
    have e : (X.erase x).erase y = (X.erase y).erase x := by
      ext; simp [and_left_comm]
    simp [g,he,Ne.symm he,e]

omit [Fintype α] in
private theorem fillings (J : Finset α → FinSimpComplex β)
    (mono : ∀ X Y, X ⊆ Y → (J X).faces ⊆ (J Y).faces)
    (hc : ∀ X, HasHomConn (J X) X.card) (n : ℕ) :
    ∃ f : Finset α → C β, f ∅ ∅ = 1 ∧ ∀ X : Finset α, X.card ≤ n →
      f X ∈ Chain (J X) X.card ∧ bdry (f X) = ∑ x ∈ X, f (X.erase x) := by
  induction n with
  | zero =>
    let z : C β := fun s => if s = ∅ then 1 else 0
    refine ⟨fun _ => z, by simp [z], fun X hx => ?_⟩
    have he : X = ∅ := by simpa using hx
    subst X
    constructor
    · intro s hs
      have : s = ∅ := by simpa [z] using hs
      subst s
      exact ⟨(J ∅).mem_empty,rfl⟩
    · funext s
      simp [db,z]
  | succ n ih =>
    obtain ⟨f,hf,h⟩ := ih
    have step (X : Finset α) : ∃ w : C β, (X.card ≤ n → w = f X) ∧
        (X.card = n+1 → w ∈ Chain (J X) X.card ∧ bdry w = ∑ x ∈ X, f (X.erase x)) := by
      by_cases he : X.card = n+1
      · have eq (x) (hx : x ∈ X) : (X.erase x).card = n := by
          rw [card_erase_of_mem hx,he,Nat.add_sub_cancel]
        have hz : (∑ x ∈ X, f (X.erase x)) ∈ Chain (J X) n := by
          apply Submodule.sum_mem
          intro x hx s hs
          obtain ⟨hm,hh⟩ := coeff (h _ (eq x hx).le).1 hs
          exact ⟨mono _ _ (erase_subset _ _) hm, hh.trans (eq x hx)⟩
        have hd := facet_cycle X f fun x hx => (h _ (eq x hx).le).2
        obtain ⟨w,hw,dw⟩ := hc X n (by omega) _ hz hd
        exact ⟨w,fun hle => by omega, fun _ => ⟨he.symm ▸ hw,dw⟩⟩
      exact ⟨f X,fun _ => rfl, fun e => (he e).elim⟩
    choose g hg dg using step
    refine ⟨g,by rw [hg _ (by simp),hf],fun X hx => ?_⟩
    have e : (∑ x ∈ X, g (X.erase x)) = ∑ x ∈ X, f (X.erase x) :=
      sum_congr rfl fun x h' => hg _ (by have := card_erase_lt_of_mem h'; omega)
    rw [e]
    rcases Nat.eq_or_lt_of_le hx with he|he
    · exact dg X he
    rw [hg X (by omega)]
    exact h X (by omega)


/-- Coefficient extraction at a vertex, deleting that vertex. -/
private def vertexD (x : α) : C α →ₗ[𝔽] C α where
  toFun z s := if x ∈ s then 0 else z (insert x s)
  map_add' x y := by ext; simp [ite_add_ite]
  map_smul' c x := by ext; simp [mul_ite]

omit [Fintype α] in
private theorem vertex_comm (x y : α) (z : C α) :
    vertexD x (vertexD y z) = vertexD y (vertexD x z) := by
  funext s
  by_cases h : x = y
  · rw [h]
  simp only [vertexD, LinearMap.coe_mk, AddHom.coe_mk,mem_insert,h,Ne.symm h,
    false_or,insert_comm y x]
  split_ifs <;> rfl

private def colorD (x : α) : C (α ⊕ α) →ₗ[𝔽] C (α ⊕ α) :=
  vertexD (Sum.inl x) + vertexD (Sum.inr x)

omit [Fintype α] in
private theorem color_comm (x y : α) (z : C (α ⊕ α)) :
    colorD x (colorD y z) = colorD y (colorD x z) := by
  have e (v : α ⊕ α) : vertexD v (colorD y z) = colorD y (vertexD v z) := by
    simp only [colorD,LinearMap.add_apply,map_add,vertex_comm v]
  unfold colorD at e ⊢
  rw [LinearMap.add_apply,e,e,← map_add,← LinearMap.add_apply]

omit [Fintype α] in
private theorem color_sq (x : α) (z : C (α ⊕ α)) : colorD x (colorD x z) = 0 := by
  have e (v : α ⊕ α) : vertexD v (vertexD v z) = 0 := by
    ext; simp [vertexD]
  simp only [colorD,LinearMap.add_apply,map_add,e,zero_add,add_zero]
  exact cancel2.mpr (vertex_comm _ _ _)

private theorem color_sum (z : C (α ⊕ α)) : bdry z = ∑ x : α, colorD x z := by
  funext s
  rw [db,Fintype.sum_sum_type,Finset.sum_apply]
  simp [colorD,vertexD,sum_add_distrib]

private def covered (s : Finset (α ⊕ α)) := s.toLeft ∪ s.toRight

omit [Fintype α] in
private theorem color_support {z : C (α ⊕ α)} {s x} (hn : colorD x z s ≠ 0) :
    ∃ t, z t ≠ 0 ∧ covered t = insert x (covered s) := by
  by_cases h : vertexD (Sum.inl x) z s = 0
  · have h' : vertexD (Sum.inr x) z s ≠ 0 := by simpa [colorD,h] using hn
    refine ⟨insert (Sum.inr x) s, ?_, by simp [covered,toLeft_insert_inr,
      toRight_insert_inr,union_insert]⟩
    intro he
    simp [vertexD,he] at h'
  refine ⟨insert (Sum.inl x) s, ?_, by simp [covered,toLeft_insert_inl,
    toRight_insert_inl,insert_union]⟩
  intro he
  simp [vertexD,he] at h

/-- The projected coefficient at X. A repeated color cancels in characteristic two. -/
private theorem projected (f : Finset α → C (α ⊕ α)) (h₀ : f ∅ ∅ = 1)
    (supp : ∀ X s, f X s ≠ 0 → covered s ⊆ X)
    (df : ∀ X, bdry (f X) = ∑ x ∈ X, f (X.erase x)) (X : Finset α) :
    ∃ P : C (α ⊕ α) →ₗ[𝔽] 𝔽, P (f X) = 1 ∧
      (∀ z, P z ≠ 0 → ∃ s, z s ≠ 0 ∧ covered s = X) ∧
      ∀ x ∈ X, ∀ z, P (colorD x z) = 0 := by
  induction X using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.proj ∅, h₀,fun z h => ⟨∅,h,?_⟩,by simp⟩
    ext; simp [covered]
  | @insert x X hx ih =>
    obtain ⟨P,hP,hS,hD⟩ := ih
    refine ⟨P.comp (colorD x),?_,?_,?_⟩
    · have h₁ : P (bdry (f (insert x X))) = 1 := by
        rw [df,map_sum,sum_eq_single x,erase_insert hx,hP]
        · intro y hy hne
          by_contra hn
          obtain ⟨s,hs,he⟩ := hS _ hn
          have := supp _ _ hs
          rw [he] at this
          exact notMem_erase _ _ (this ((mem_insert.mp hy).resolve_left hne))
        · simp
      rw [color_sum,map_sum,sum_eq_single x] at h₁
      · exact h₁
      · intro y _ hne
        by_cases hy : y ∈ X
        · exact hD y hy _
        by_contra hn
        obtain ⟨s,hs,_⟩ := hS _ hn
        obtain ⟨t,ht,he⟩ := color_support hs
        have := supp _ _ ht
        rw [he] at this
        exact hy ((mem_insert.mp (this (mem_insert_self _ _))).resolve_left hne)
      · simp
    · intro z hz
      obtain ⟨s,hs,e⟩ := hS (colorD x z) hz
      obtain ⟨t,ht,he⟩ := color_support hs
      exact ⟨t,ht,by rw [he,e]⟩
    · intro y hy z
      rw [LinearMap.comp_apply]
      rcases mem_insert.mp hy with rfl|h
      · rw [color_sq,map_zero]
      rw [color_comm,hD y h]


section Selection
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

private theorem rainbow (G : SimpleGraph α) (f : α → W)
    (h : ∀ X D : Finset α, D ⊆ X → (∀ u ∈ X, ∃ v ∈ D, G.Adj u v) →
      2 * (X.card - finrank 𝔽 (colSpan f X)) ≤ D.card) :
    ∃ T : Finset α, LinearIndepOn 𝔽 f (T : Set α) ∧
      G.IsIndepSet (↑(univ \ T) : Set α) := by
  let J (X : Finset α) := (indOn G X).join (matOn f X)
  have face (X : Finset α) (s : Finset (α ⊕ α)) :
      s ∈ (J X).faces ↔ (s.toLeft ⊆ X ∧ G.IsIndepSet (s.toLeft : Set α)) ∧
        s.toRight ⊆ X ∧ LinearIndepOn 𝔽 f (s.toRight : Set α) := by
    classical
    simp only [J,FinSimpComplex.join,mem_filter,mem_univ,true_and,mat_mem,
      indOn,mem_powerset]
  have mono (X Y : Finset α) (hxy : X ⊆ Y) : (J X).faces ⊆ (J Y).faces := by
    intro s hs
    obtain ⟨⟨hl,hg⟩,hr,hi⟩ := (face _ _).mp hs
    exact (face _ _).mpr ⟨⟨hl.trans hxy,hg⟩,hr.trans hxy,hi⟩
  have hc (X : Finset α) : HasHomConn (J X) X.card := by
    intro k hk
    apply hasHomConn_join (ind_conn G X (h X)) (mat_conn f X) k
    omega
  obtain ⟨g,h₀,hg⟩ := fillings J mono hc (Fintype.card α)
  have hg' (X) := hg X (card_le_univ _)
  have hs (X s) (hn : g X s ≠ 0) : covered s ⊆ X := by
    obtain ⟨hl,hr⟩ := (face _ _).mp (coeff (hg' X).1 hn).1
    exact union_subset hl.1 hr.1
  obtain ⟨P,hp,hS,_⟩ := projected g h₀ hs (fun X => (hg' X).2) univ
  obtain ⟨s,hz,he⟩ := hS (g univ) (by rw [hp]; exact one_ne_zero)
  obtain ⟨hl,hr⟩ := (face _ _).mp (coeff (hg' univ).1 hz).1
  refine ⟨s.toRight,hr.2,hl.2.mono ?_⟩
  intro v hv
  obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
  rw [← he] at hv'
  exact (mem_union.mp hv').resolve_right hn

/-! The kernel matrix is represented without choosing coordinates on its row space.
Its column at e evaluates a dependency at e. -/

private def relations (f : α → W) := LinearMap.ker (Finsupp.linearCombination 𝔽 f)

private def relEquiv (f : α → W) :
    relations f ≃ₗ[𝔽] (Module.Basis.ofVectorSpaceIndex 𝔽 (relations f) →₀ 𝔽) :=
  (Module.Basis.ofVectorSpace 𝔽 (relations f)).repr

private def kernelCols (f : α → W) (e : α) :
    Dual 𝔽 (Module.Basis.ofVectorSpaceIndex 𝔽 (relations f) →₀ 𝔽) :=
  ((Finsupp.lapply e).comp (relations f).subtype).comp (relEquiv f).symm.toLinearMap

omit [DecidableEq α] [Fintype α] in
private theorem coann_mem {U : Type*} [AddCommGroup U] [Module 𝔽 U]
    (f : α → Dual 𝔽 U) (X : Finset α) (u : U) :
    u ∈ (colSpan f X).dualCoannihilator ↔ ∀ e ∈ X, f e u = 0 := by
  change u ∈ (↑(colSpan f X).dualCoannihilator : Set U) ↔ _
  simp [colSpan, Submodule.coe_dualCoannihilator_span]

omit [DecidableEq α] in
private theorem rank_null (f : α → W) (X : Finset α) :
    finrank 𝔽 (colSpan f X) +
    finrank 𝔽 (Finsupp.supported 𝔽 𝔽 (X : Set α) ⊓ relations f :
      Submodule 𝔽 (α →₀ 𝔽)) = X.card := by
  let S := Finsupp.supported 𝔽 𝔽 (X : Set α)
  let B := Finsupp.linearCombination 𝔽 f
  have hr := LinearMap.finrank_range_add_finrank_ker (K := 𝔽) (V := S) (V₂ := W) (B.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_eq,
    Submodule.range_subtype] at hr
  have he : finrank 𝔽 S = X.card := by
    rw [(Finsupp.supportedEquivFinsupp (M := 𝔽) (R := 𝔽) (X : Set α)).finrank_eq,
      (Finsupp.linearEquivFunOnFinite 𝔽 𝔽 _).finrank_eq, finrank_pi]
    exact Fintype.card_coe X
  unfold colSpan
  rw [Finsupp.span_image_eq_map_linearCombination]
  exact hr.trans he

private theorem kernel_rank (f : α → W) (X : Finset α) :
    finrank 𝔽 (colSpan (kernelCols f) X) + finrank 𝔽 (colSpan f univ) =
      X.card + finrank 𝔽 (colSpan f (univ \ X)) := by
  let S := Finsupp.supported 𝔽 𝔽 (↑(univ \ X) : Set α)
  let N := relations f
  let eB := relEquiv f
  have : Module.Finite 𝔽 (Module.Basis.ofVectorSpaceIndex 𝔽 (relations f) →₀ 𝔽) :=
    Module.Finite.equiv eB
  let U := (colSpan (kernelCols f) X).dualCoannihilator
  have e : U = (S.comap N.subtype).map eB.toLinearMap := by
    ext z
    rw [coann_mem, Submodule.mem_map]
    constructor
    · intro hz
      refine ⟨eB.symm z, ?_, eB.apply_symm_apply z⟩
      rw [Submodule.mem_comap, Finsupp.mem_supported']
      intro a ha
      have haX : a ∈ X := by
        by_contra h
        exact ha (mem_sdiff.mpr ⟨mem_univ a, h⟩)
      simpa [kernelCols, eB] using hz a haX
    · rintro ⟨w, hw, rfl⟩ a ha
      rw [Submodule.mem_comap, Finsupp.mem_supported'] at hw
      have hna : a ∉ (↑(univ \ X) : Set α) := by simp [ha]
      simpa [kernelCols, eB] using hw a hna
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (colSpan (kernelCols f) X)
  rw [← eB.finrank_eq] at h
  change finrank 𝔽 (colSpan (kernelCols f) X) + finrank 𝔽 U = finrank 𝔽 N at h
  rw [e, LinearEquiv.finrank_map_eq, ← Submodule.finrank_map_subtype_eq N (S.comap N.subtype),
    Submodule.map_comap_eq, Submodule.range_subtype, inf_comm] at h
  have h₁ := rank_null f univ
  rw [coe_univ,Finsupp.supported_univ,top_inf_eq,card_univ] at h₁
  have h₂ := rank_null f (univ \ X)
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at h₂
  have := card_le_univ X
  unfold S N at h
  omega

end Selection


/-! ### The binary incidence rank and the forest -/

variable {V E R : Type*}

/-- The underlying simple graph preserves reachability of the named multigraph. -/
def namedGraph (ends : E → V × V) (X : Finset E) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ X, ends e = (u,v)

/-- Component count on the full vertex type, including isolated vertices. -/
def c_M (ends : E → V × V) (X : Finset E) : ℕ := numComponents (namedGraph ends X)

/-- A loop gives the zero column. Parallel edges retain their separate indices. -/
def incidenceCol (ends : E → V × V) (e : E) : Dual 𝔽 (V → 𝔽) :=
  LinearMap.proj (R := 𝔽) (φ := fun _ : V => 𝔽) (ends e).1 - LinearMap.proj (R := 𝔽) (φ := fun _ : V => 𝔽) (ends e).2

private def pullComp (G : SimpleGraph V) :
    (G.ConnectedComponent → 𝔽) →ₗ[𝔽] (V → 𝔽) where
  toFun f v := f (G.connectedComponentMk v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pull_inj (G : SimpleGraph V) : Function.Injective (pullComp G) := by
  intro f g h
  funext c
  exact SimpleGraph.ConnectedComponent.ind (β := fun d => f d = g d) (fun v => congrFun h v) c

private theorem pull_range (ends : E → V × V) (X : Finset E) :
    (pullComp (namedGraph ends X)).range =
      (colSpan (incidenceCol ends) X).dualCoannihilator := by
  let G := namedGraph ends X
  ext f
  rw [coann_mem]
  simp only [incidenceCol,LinearMap.sub_apply,LinearMap.proj_apply,sub_eq_zero]
  constructor
  · rintro ⟨g,rfl⟩ e he
    change g (G.connectedComponentMk _) = g (G.connectedComponentMk _)
    by_cases h : (ends e).1 = (ends e).2
    · rw [h]
    have hadj : G.Adj (ends e).1 (ends e).2 :=
      (SimpleGraph.fromRel_adj ..).mpr ⟨h,Or.inl ⟨e,he,rfl⟩⟩
    exact congrArg g (SimpleGraph.ConnectedComponent.sound hadj.reachable)
  intro h
  have adj (u v) (ha : G.Adj u v) : f u = f v := by
    rcases ((SimpleGraph.fromRel_adj ..).mp ha).2 with ⟨e,he,eq⟩|⟨e,he,eq⟩
    · simpa [eq] using h e he
    · simpa [eq] using (h e he).symm
  have walk (u v) (p : G.Walk u v) : f u = f v := by
    induction p with
    | nil => rfl
    | cons ha _ ih => exact (adj _ _ ha).trans ih
  exact ⟨SimpleGraph.ConnectedComponent.lift (G := G) f (fun u v p _ => walk u v p),rfl⟩

variable [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem incidence_rank (ends : E → V × V) (X : Finset E) :
    finrank 𝔽 (Submodule.span 𝔽 (incidenceCol ends '' (X : Set E))) + c_M ends X =
      Fintype.card V := by
  classical
  let G := namedGraph ends X
  let _ := Fintype.ofFinite G.ConnectedComponent
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (colSpan (incidenceCol ends) X)
  rw [← pull_range, LinearMap.finrank_range_of_inj (pull_inj G),finrank_pi,finrank_pi] at h
  unfold c_M numComponents
  rw [Nat.card_eq_fintype_card]
  exact h

private theorem dual_count (ends : E → V × V) (X : Finset E) :
    finrank 𝔽 (colSpan (kernelCols (incidenceCol ends)) X) + c_M ends (univ \ X) =
      X.card + c_M ends univ := by
  have h := kernel_rank (incidenceCol ends) X
  unfold colSpan at h
  have := incidence_rank ends univ
  have := incidence_rank ends (univ \ X)
  unfold colSpan
  omega

omit [DecidableEq E] in
private theorem trim (ends : E → V × V) (A : Finset E) :
    ∃ F ⊆ A, F.card = Fintype.card V - c_M ends A ∧ c_M ends F = c_M ends A := by
  classical
  let f := incidenceCol ends
  obtain ⟨S,hs,_,hspan,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty 𝔽 f) (Set.empty_subset (A : Set E))
  have eq : colSpan f S.toFinset = colSpan f A := by
    unfold colSpan
    rw [Set.coe_toFinset]
    exact le_antisymm (Submodule.span_mono (Set.image_mono hs)) (Submodule.span_le.mpr hspan)
  have hr := independent_rank f (A := S.toFinset) (by rwa [Set.coe_toFinset])
  refine ⟨S.toFinset,Set.toFinset_subset.mpr hs,?_⟩
  have h₁ := incidence_rank ends S.toFinset
  have h₂ := incidence_rank ends A
  change finrank 𝔽 (colSpan f S.toFinset) + _ = _ at h₁
  change finrank 𝔽 (colSpan f A) + _ = _ at h₂
  rw [hr] at h₁
  rw [← eq,hr] at h₂
  omega


omit [DecidableEq E] in
/-- The cardinality certificate for a forest rules out every nonzero binary cycle,
including loops and cycles formed by two parallel edges. -/
theorem forest_linearIndependent (ends : E → V × V) (F : Finset E)
    (h : F.card = Fintype.card V - c_M ends F) :
    LinearIndepOn 𝔽 (incidenceCol ends) (F : Set E) := by
  have hn := rank_null (incidenceCol ends) F
  have hr := incidence_rank ends F
  unfold colSpan at hn
  have hz : finrank 𝔽 (Finsupp.supported 𝔽 𝔽 (F : Set E) ⊓ relations (incidenceCol ends) :
      Submodule 𝔽 (E →₀ 𝔽)) = 0 := by omega
  have hb := Submodule.finrank_eq_zero.mp hz
  rw [linearIndepOn_iff]
  intro l hl he
  exact (Submodule.mem_bot 𝔽).mp (hb ▸ (show l ∈ Finsupp.supported 𝔽 𝔽 (F : Set E) ⊓
    relations (incidenceCol ends) from ⟨hl,he⟩))

/-- Lemma 2.4(1). Domination is expressed on the original edge indices in X. -/
theorem lemma_2_4_conflict (ends : E → V × V) (G_conf : SimpleGraph E) (c₀ : ℕ)
    (h₀ : c₀ ≤ c_M ends univ)
    (h : ∀ X D₀ : Finset E, D₀ ⊆ X → (∀ x ∈ X, ∃ y ∈ D₀, G_conf.Adj x y) →
      2 * (c_M ends (univ \ X) - c₀) ≤ D₀.card) :
    ∃ F₀ : Finset E, F₀.card = Fintype.card V - c₀ ∧ c_M ends F₀ = c₀ ∧
      G_conf.IsIndepSet (F₀ : Set E) := by
  have eq : c_M ends univ = c₀ := by
    have := h ∅ ∅ (by simp) (by simp)
    rw [sdiff_empty,card_empty] at this
    omega
  obtain ⟨T,hi,hg⟩ := rainbow G_conf (kernelCols (incidenceCol ends)) (by
    intro X D hD hd
    have he := dual_count ends X
    have := h X D hD hd
    omega)
  have hr := dual_count ends T
  rw [independent_rank _ hi,eq] at hr
  obtain ⟨F,hF,hc,he⟩ := trim ends (univ \ T)
  exact ⟨F,by omega,by omega,hg.mono (coe_subset.mpr hF)⟩

private def overlap (claim : E → Finset R) : SimpleGraph E :=
  SimpleGraph.fromRel fun x y => ¬ Disjoint (claim x) (claim y)

omit [Fintype E] [DecidableEq E] in
private theorem overlap_iff {claim : E → Finset R} {x y : E} :
    (overlap claim).Adj x y ↔ x ≠ y ∧ ¬ Disjoint (claim x) (claim y) := by
  rw [overlap,SimpleGraph.fromRel_adj,disjoint_comm (a := claim y),or_self]

/-- Lemma 2.4(2). The resource union of a total dominating set is a hitting set. -/
theorem lemma_2_4_resources (ends : E → V × V) (claim : E → Finset R)
    (b c₀ : ℕ) (hb : 0 < b) (size : ∀ e, (claim e).card ≤ b)
    (h₀ : c₀ ≤ c_M ends univ)
    (h : ∀ (X : Finset E) (H : Finset R), (∀ e ∈ X, ¬ Disjoint (claim e) H) →
      2 * b * (c_M ends (univ \ X) - c₀) ≤ H.card) :
    ∃ F₀ : Finset E, F₀.card = Fintype.card V - c₀ ∧ c_M ends F₀ = c₀ ∧
      ∀ e₁ ∈ F₀, ∀ e₂ ∈ F₀, e₁ ≠ e₂ → Disjoint (claim e₁) (claim e₂) := by
  classical
  have dom (X D : Finset E) (_ : D ⊆ X)
      (hd : ∀ x ∈ X, ∃ y ∈ D, (overlap claim).Adj x y) :
      2 * (c_M ends (univ \ X) - c₀) ≤ D.card := by
    have hit (x) (hx : x ∈ X) : ¬ Disjoint (claim x) (D.biUnion claim) := by
      obtain ⟨y,hy,he⟩ := hd x hx
      exact fun h' => (overlap_iff.mp he).2 (h'.mono_right (subset_biUnion_of_mem claim hy))
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      b * (2 * _) = 2 * b * (c_M ends (univ \ X) - c₀) := by ring
      _ ≤ _ := h X _ hit
      _ ≤ ∑ y ∈ D, (claim y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ D, b := sum_le_sum fun y _ => size y
      _ = b * D.card := by simp [mul_comm]
  obtain ⟨F,hF,hc,hi⟩ := lemma_2_4_conflict ends (overlap claim) c₀ h₀ dom
  exact ⟨F,hF,hc,fun _ hx _ hy hne => by
    by_contra hn
    exact hi hx hy hne (overlap_iff.mpr ⟨hne,hn⟩)⟩


/-! ### One vertex pair per request -/

section Representatives
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def pairEnds (p : α → ι) (x : α) : (ι × Bool) × (ι × Bool) :=
  ((p x,false),(p x,true))

omit [Fintype ι] in
private theorem pair_ind (S : Finset ι) :
    LinearIndepOn 𝔽 (incidenceCol (pairEnds (id : ι → ι))) (S : Set ι) := by
  rw [linearIndepOn_iff_notMem_span]
  intro i _ hi
  let v : ι × Bool → 𝔽 := fun p => if p = (i,false) then 1 else 0
  let l := Dual.eval 𝔽 _ v
  have sub : colSpan (incidenceCol (pairEnds (id : ι → ι))) (S.erase i) ≤
      LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have ne := (mem_erase.mp hj).1
    simp [LinearMap.mem_ker,l,incidenceCol,pairEnds,v,ne]
  have he : (↑(S.erase i) : Set ι) = (S : Set ι) \ {i} := by ext; simp [and_comm]
  unfold colSpan at sub
  rw [he] at sub
  have h := sub hi
  simp [LinearMap.mem_ker,l,incidenceCol,pairEnds,v] at h

omit [DecidableEq α] [Fintype α] in
private theorem pair_count (p : α → ι) (F : Finset α) :
    c_M (pairEnds p) F = Fintype.card ι + (univ \ F.image p).card := by
  have h := incidence_rank (pairEnds p) F
  have he : Submodule.span 𝔽 (incidenceCol (pairEnds p) '' (F : Set α)) =
      colSpan (incidenceCol (pairEnds (id : ι → ι))) (F.image p) := by
    unfold colSpan
    rw [coe_image,Set.image_image]
    rfl
  rw [he,independent_rank _ (pair_ind _), Fintype.card_prod,Fintype.card_bool] at h
  have := card_sdiff_add_card_eq_card (subset_univ (F.image p))
  rw [card_univ] at this
  omega

/-- Each occurrence in a list is a distinct named edge. -/
abbrev RequestOption (opts : ι → Finset E) := Σ i, {e // e ∈ opts i}

variable (opts : ι → Finset E)

private def missingLists (X : Finset (RequestOption opts)) : Finset ι :=
  univ \ (univ \ X).image Sigma.fst

omit [Fintype E] in
private theorem missing_mem {X : Finset (RequestOption opts)} {i : ι}
    (hi : i ∈ missingLists opts X) (e : E) (he : e ∈ opts i) :
    (⟨i,⟨e,he⟩⟩ : RequestOption opts) ∈ X := by
  by_contra hn
  exact (mem_sdiff.mp hi).2 (mem_image.mpr
    ⟨⟨i,⟨e,he⟩⟩,mem_sdiff.mpr ⟨mem_univ _,hn⟩,rfl⟩)

omit [Fintype E] [DecidableEq E] in
private theorem extract_reps {F : Finset (RequestOption opts)}
    (hc : c_M (pairEnds Sigma.fst) F = Fintype.card ι) :
    ∃ f : ∀ i, {e // e ∈ opts i}, ∀ i, (⟨i,f i⟩ : RequestOption opts) ∈ F := by
  rw [pair_count] at hc
  have he : univ \ F.image Sigma.fst = ∅ := card_eq_zero.mp (by omega)
  have hall (i : ι) : ∃ e : {e // e ∈ opts i}, (⟨i,e⟩ : RequestOption opts) ∈ F := by
    have hi : i ∈ F.image Sigma.fst := by
      by_contra hn
      have hh := mem_sdiff.mpr ⟨mem_univ i,hn⟩
      rw [he] at hh
      exact notMem_empty _ hh
    obtain ⟨⟨j,e⟩,hm,hj⟩ := mem_image.mp hi
    change j = i at hj
    subst j
    exact ⟨e,hm⟩
  choose f hf using hall
  exact ⟨f,hf⟩


omit [Fintype E] in
/-- Conflict-free choices when conflicts can depend on the request as well as the option. -/
theorem lemma_2_4_representatives_indexed (G : SimpleGraph (RequestOption opts))
    (h : ∀ (I : Finset ι) (X D : Finset (RequestOption opts)),
      (∀ i ∈ I, ∀ e (he : e ∈ opts i), (⟨i,⟨e,he⟩⟩ : RequestOption opts) ∈ X) →
      D ⊆ X → (∀ x ∈ X, ∃ y ∈ D, G.Adj x y) → 2 * I.card ≤ D.card) :
    ∃ f : ∀ i, {e // e ∈ opts i},
      Pairwise (fun i j => ¬G.Adj ⟨i,f i⟩ ⟨j,f j⟩) := by
  let ends := pairEnds (Sigma.fst : RequestOption opts → ι)
  obtain ⟨F,_,hc,hi⟩ := lemma_2_4_conflict ends G (Fintype.card ι)
    (by rw [pair_count]; omega) (by
      intro X D hs hd
      rw [pair_count,Nat.add_sub_cancel_left]
      exact h (missingLists opts X) X D (fun _ hi => missing_mem opts hi) hs hd)
  obtain ⟨f,hf⟩ := extract_reps opts hc
  exact ⟨f, fun i j ne => hi (hf i) (hf j) (fun eq => ne (congrArg Sigma.fst eq))⟩

omit [Fintype E] in
/-- Every induced option set containing I whole lists requires at least 2|I|
vertices for total domination. -/
theorem lemma_2_4_representatives_conflict (G_conf : SimpleGraph E)
    (h : ∀ (I : Finset ι) (X D : Finset E), (∀ i ∈ I, opts i ⊆ X) →
      D ⊆ X → (∀ x ∈ X, ∃ y ∈ D, G_conf.Adj x y) → 2 * I.card ≤ D.card) :
    ∃ f : ι → E, (∀ i, f i ∈ opts i) ∧ Pairwise (fun i j => ¬G_conf.Adj (f i) (f j)) := by
  let p (x : RequestOption opts) := x.2.val
  obtain ⟨f,hf⟩ := lemma_2_4_representatives_indexed opts (G_conf.comap p) (by
    intro I X D hI hs hd
    refine le_trans (h I (X.image p) (D.image p) ?_ (image_subset_image hs) ?_) card_image_le
    · exact fun i hi e he => mem_image.mpr ⟨⟨i,⟨e,he⟩⟩,hI i hi e he,rfl⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,he⟩ := hd u hu
      exact ⟨p v,mem_image_of_mem p hv,he⟩)
  exact ⟨fun i => (f i).val,fun i => (f i).property,hf⟩

omit [Fintype E] in
/-- A hitting set exhausting I whole lists must cost at least 2b|I|. -/
theorem lemma_2_4_representatives (claim : E → Finset R) (b : ℕ) (hb : 0 < b)
    (size : ∀ i, ∀ e ∈ opts i, (claim e).card ≤ b)
    (h : ∀ (I : Finset ι) (H : Finset R),
      (∀ i ∈ I, ∀ e ∈ opts i, ¬Disjoint (claim e) H) → 2 * b * I.card ≤ H.card) :
    ∃ f : ι → E, (∀ i, f i ∈ opts i) ∧
      Pairwise (fun i j => Disjoint (claim (f i)) (claim (f j))) := by
  let ends := pairEnds (Sigma.fst : RequestOption opts → ι)
  obtain ⟨F,_,hc,hi⟩ := lemma_2_4_resources ends (fun x => claim x.2.val) b
    (Fintype.card ι) hb (fun x => size _ _ x.2.property) (by rw [pair_count]; omega) (by
      intro X H hit
      rw [pair_count,Nat.add_sub_cancel_left]
      exact h (missingLists opts X) H fun _ hI e he => hit _ (missing_mem opts hI e he))
  obtain ⟨f,hf⟩ := extract_reps opts hc
  exact ⟨fun i => (f i).val,fun i => (f i).property,
    fun i j ne => hi _ (hf i) _ (hf j) (fun eq => ne (congrArg Sigma.fst eq))⟩

end Representatives
end PolylogToughness

