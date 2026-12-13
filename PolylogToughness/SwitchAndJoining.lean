module

public import PolylogToughness.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Switch substitution, reflection, and trees

The substitution proof counts vertices across the indexed family. During
replacement a vertex can already occur on its new path while still present
on its old one. The equality of counts certifies simplicity at the end.

For reflection we read the cycle from the cut in both directions, with
`rail false i` representing vᵢ and `rail true i` representing v₋ᵢ. The same
traversal works for modular indices, local vertices and incidence resources.
-/

namespace PolylogToughness
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-- Either orientation occurs as one interval of the vertex sequence. -/
def ContainsSubpath (p : G.Walk u v) (q : NontrivialPath G) : Prop :=
  q.walk.support <:+: p.support ∨ q.walk.reverse.support <:+: p.support

private lemma keepInterval {l b r t : List V} (c : List V) (hb : b ≠ [])
    (hd : t.Disjoint b) (h : t <:+: l ++ b ++ r) : t <:+: l ++ c ++ r := by
  obtain ⟨d,e,he⟩ := h
  rw [List.append_assoc, List.append_assoc] at he
  rcases List.append_eq_append_iff.mp he with ⟨k,rfl,hk⟩ | ⟨k,rfl,hk⟩
  · rcases List.append_eq_append_iff.mp hk with ⟨j,rfl,_⟩ | ⟨j,rfl,hj⟩
    · exact ⟨d,j ++ c ++ r, by simp⟩
    cases j with
    | nil => exact ⟨d,c ++ r,by simp⟩
    | cons x j =>
      cases b with
      | nil => contradiction
      | cons y b =>
        have := (List.cons.inj hj).1
        subst y
        exact (hd (a := x) (by simp) (by simp)).elim
  · rcases List.append_eq_append_iff.mp hk with ⟨j,rfl,hj⟩ | ⟨j,rfl,hj⟩
    · exact ⟨l ++ c ++ j,e,by simp [hj]⟩
    cases j with
    | nil => exact ⟨l ++ c,e,by simp [hj]⟩
    | cons x j =>
      cases t with
      | nil => simp
      | cons y t =>
        have := (List.cons.inj hj).1
        subst y
        exact (hd (a := x) (by simp) (by simp)).elim

variable [DecidableEq V]

omit [DecidableEq V] in
private lemma vm {q : NontrivialPath G} {x : V} :
    x ∈ q.vertSet ↔ x ∈ q.walk.support := by simp [NontrivialPath.vertSet]

private lemma replaceWalk {a b : V} (p : G.Walk u v) (q r : G.Walk a b)
    (h : q.support <:+: p.support) :
    ∃ p' : G.Walk u v,
      (∀ x, p'.support.count x + q.support.count x =
        p.support.count x + r.support.count x) ∧
      ∀ t : List V, t.Disjoint q.support → t <:+: p.support → t <:+: p'.support := by
  obtain ⟨l,d,rfl⟩ := Walk.isSubwalk_iff_support_isInfix.mpr h
  refine ⟨(l.append r).append d, ?_, ?_⟩
  · intro x
    rw [Walk.support_append, Walk.support_append_eq_support_dropLast_append,
      Walk.support_append, Walk.support_append_eq_support_dropLast_append]
    simp only [List.count_append]
    omega
  · rw [Walk.support_append, Walk.support_append_eq_support_dropLast_append,
      Walk.support_append, Walk.support_append_eq_support_dropLast_append]
    exact fun _ => keepInterval _ q.support_ne_nil

private lemma replacePart (p : G.Walk u v) (q r : NontrivialPath G)
    (he : q.endPair = r.endPair) (h : ContainsSubpath p q) :
    ∃ p' : G.Walk u v,
      (∀ x, p'.support.count x + q.walk.support.count x =
        p.support.count x + r.walk.support.count x) ∧
      ∀ t, Disjoint (NontrivialPath.vertSet t) q.vertSet →
        ContainsSubpath p t → ContainsSubpath p' t := by
  have hr : ∃ z : G.Walk q.u q.v, ∀ x, z.support.count x = r.walk.support.count x := by
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨r.walk.copy h₁.symm h₂.symm, by simp⟩
    · exact ⟨r.walk.reverse.copy h₁.symm h₂.symm, by simp⟩
  obtain ⟨z,hz⟩ := hr
  have H : ∃ p' : G.Walk u v,
      (∀ x, p'.support.count x + q.walk.support.count x =
        p.support.count x + z.support.count x) ∧
      ∀ t : List V, t.Disjoint q.walk.support → t <:+: p.support → t <:+: p'.support := by
    rcases h with h | h
    · exact replaceWalk p _ z h
    · simpa using replaceWalk p q.walk.reverse z.reverse h
  obtain ⟨p',hc,hk⟩ := H
  refine ⟨p', fun x => by rw [hc, hz], fun t hd => Or.imp (hk _ ?_) (hk _ ?_)⟩
  · exact fun _ hx hy => disjoint_left.mp hd (vm.mpr hx) (vm.mpr hy)
  · intro x hx hy
    simp only [Walk.support_reverse,List.mem_reverse] at hx
    exact disjoint_left.mp hd (vm.mpr hx) (vm.mpr hy)

omit [DecidableEq V] in
private lemma partsDisj {S : Finset V} (P : PathPartition G S)
    {q r : NontrivialPath G} (hq : q ∈ P.paths) (hr : r ∈ P.paths) (hne : q ≠ r) :
    Disjoint q.vertSet r.vertSet := by
  have : Std.Symm (fun a b : NontrivialPath G => Disjoint a.vertSet b.vertSet) :=
    ⟨fun _ _ h => h.symm⟩
  exact P.pairwise_disjoint.forall hq hr hne

omit [DecidableEq V] in
private lemma partsInj {S : Finset V} (P : PathPartition G S)
    {q r : NontrivialPath G} (hq : q ∈ P.paths) (hr : r ∈ P.paths)
    (he : q.endPair = r.endPair) : q = r := by
  by_contra hn
  apply disjoint_left.mp (partsDisj P hq hr hn) (vm.mpr q.walk.start_mem_support)
  rw [vm]
  rcases Sym2.eq_iff.mp he with h | h
  · rw [h.1]; exact r.walk.start_mem_support
  · rw [h.1]; exact r.walk.end_mem_support

open scoped Classical in
private lemma partsCount {S : Finset V} (P : PathPartition G S) (x : V) :
    ∑ q ∈ P.paths.toFinset, q.walk.support.count x = if x ∈ S then 1 else 0 := by
  split
  next hx =>
    obtain ⟨q,hq,hxq⟩ := (P.cover x).mp hx
    rw [sum_eq_single_of_mem q (List.mem_toFinset.mpr hq)]
    · exact List.count_eq_one_of_mem q.isPath.support_nodup (vm.mp hxq)
    · intro r hr hn
      exact List.count_eq_zero_of_not_mem fun h =>
        disjoint_left.mp (partsDisj P (List.mem_toFinset.mp hr) hq hn) (vm.mpr h) hxq
  next hx =>
    exact sum_eq_zero fun q hq => List.count_eq_zero_of_not_mem fun h =>
      hx ((P.cover x).mpr ⟨q,List.mem_toFinset.mp hq,vm.mpr h⟩)

omit [DecidableEq V] in
private lemma memEnds {S : Finset V} {P : PathPartition G S} {e : Sym2 V} :
    e ∈ P.endPairs ↔ ∃ q ∈ P.paths, q.endPair = e := by
  classical
  simp [PathPartition.endPairs]

section Families
variable {I : Type*} [Fintype I] {a b : I → V}

/-- The indices specify ordered terminals, including possible singleton components. -/
def Covers (P : ∀ i, G.Walk (a i) (b i)) (S : Finset V) : Prop :=
  (∀ i, (P i).IsPath) ∧
  Pairwise (fun i j => ∀ x, x ∈ (P i).support → x ∉ (P j).support) ∧
  ∀ x, x ∈ S ↔ ∃ i, x ∈ (P i).support

private lemma counts {P : ∀ i, G.Walk (a i) (b i)} {S : Finset V} :
    Covers P S ↔ ∀ x, ∑ i, (P i).support.count x = if x ∈ S then 1 else 0 := by
  classical
  constructor
  · rintro ⟨hp,hd,hs⟩ x
    split
    next hx =>
      obtain ⟨i,hi⟩ := (hs x).mp hx
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · exact List.count_eq_one_of_mem (hp i).support_nodup hi
      · exact fun j _ hj => List.count_eq_zero_of_not_mem (hd hj.symm x hi)
    next hx =>
      exact sum_eq_zero fun i _ => List.count_eq_zero_of_not_mem fun h => hx ((hs x).mpr ⟨i,h⟩)
  intro h
  have bound (i : I) (x : V) := single_le_sum
    (f := fun j => (P j).support.count x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨fun i => (Walk.isPath_def _).mpr (List.nodup_iff_count_le_one.mpr fun x => ?_),
    fun i j hn x hi hj => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · apply (bound i x).trans
    rw [h]; split <;> decide
  · have H := sum_le_sum_of_subset (f := fun k => (P k).support.count x)
      (subset_univ ({i,j} : Finset I))
    rw [sum_pair hn, h] at H
    have := List.count_pos_iff.mpr hi
    have := List.count_pos_iff.mpr hj
    split at H <;> omega
  · by_contra! H
    have H' := h x
    rw [if_pos hx, sum_eq_zero fun i _ => List.count_eq_zero_of_not_mem (H i)] at H'
    contradiction
  · rintro ⟨i,hi⟩
    by_contra hn
    have H := bound i x
    rw [h, if_neg hn] at H
    exact (List.count_pos_iff.mpr hi).not_ge H

private lemma replaceSet (P : ∀ i, G.Walk (a i) (b i))
    (B : Finset (NontrivialPath G)) (f : NontrivialPath G → NontrivialPath G)
    (he : ∀ q ∈ B, q.endPair = (f q).endPair)
    (hd : ∀ q ∈ B, ∀ r ∈ B, q ≠ r → Disjoint q.vertSet r.vertSet)
    (hin : ∀ q ∈ B, ∃ i, ContainsSubpath (P i) q) :
    ∃ P' : ∀ i, G.Walk (a i) (b i),
      (∀ x, (∑ i, (P' i).support.count x) + (∑ q ∈ B, q.walk.support.count x) =
        (∑ i, (P i).support.count x) + ∑ q ∈ B, (f q).walk.support.count x) ∧
      ∀ i t, (∀ q ∈ B, Disjoint (NontrivialPath.vertSet t) q.vertSet) →
        ContainsSubpath (P i) t → ContainsSubpath (P' i) t := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨P, by simp, fun _ _ _ => id⟩
  | @insert q B hq ih =>
    obtain ⟨R,hR,hk⟩ := ih (fun r hr => he r (mem_insert_of_mem hr))
      (fun r hr t ht => hd r (mem_insert_of_mem hr) t (mem_insert_of_mem ht))
      (fun r hr => hin r (mem_insert_of_mem hr))
    obtain ⟨i,hi⟩ := hin q (mem_insert_self ..)
    obtain ⟨z,hz,ht⟩ := replacePart (R i) q (f q) (he q (mem_insert_self ..))
      (hk i q (fun r hr => hd q (mem_insert_self ..) r (mem_insert_of_mem hr)
        (fun e => hq (e ▸ hr))) hi)
    refine ⟨Function.update R i z, fun x => ?_, fun j t hdt hj => ?_⟩
    · rw [sum_insert hq, sum_insert hq]
      have h₁ := hR x
      rw [← add_sum_erase _ _ (mem_univ i)] at h₁
      rw [← add_sum_erase _ (fun k => (Function.update R i z k).support.count x) (mem_univ i),
        Function.update_self]
      have hh : (∑ k ∈ univ.erase i, (Function.update R i z k).support.count x) =
          ∑ k ∈ univ.erase i, (R k).support.count x := by
        exact sum_congr rfl fun k h => by rw [Function.update_of_ne (mem_erase.mp h).1]
      rw [hh]
      have := hz x
      omega
    · have H := hk j t (fun r hr => hdt r (mem_insert_of_mem hr)) hj
      by_cases e : j = i
      · subst j; rw [Function.update_self]; exact ht t (hdt q (mem_insert_self ..)) H
      · rw [Function.update_of_ne e]; exact H

/-- Definition 2.2. The result uses the same functions a and b, and an
unaffected interval stays on its original component. -/
theorem switch_substitute_one (P : ∀ i, G.Walk (a i) (b i)) {S : Finset V}
    (hp : Covers P S) (sw : Switch G w) (hw : w ∉ S) (_hs : sw.support ⊆ S)
    (hin : ∀ q ∈ sw.base.paths, ∃ i, ContainsSubpath (P i) q) :
    ∃ P' : ∀ i, G.Walk (a i) (b i), Covers P' (insert w S) ∧
      ∀ i t, Disjoint (NontrivialPath.vertSet t) sw.support →
        ContainsSubpath (P i) t → ContainsSubpath (P' i) t := by
  classical
  have aux (q : NontrivialPath G) : ∃ r : NontrivialPath G,
      q ∈ sw.base.paths → r ∈ sw.aug.paths ∧ q.endPair = r.endPair := by
    by_cases h : q ∈ sw.base.paths
    · have h' : q.endPair ∈ sw.base.endPairs :=
        memEnds.mpr ⟨q,h,rfl⟩
      rw [sw.same_ends] at h'
      obtain ⟨r,hr,e⟩ := memEnds.mp h'
      exact ⟨r,fun _ => ⟨hr,e.symm⟩⟩
    · exact ⟨q,fun h' => (h h').elim⟩
  choose f hf using aux
  obtain ⟨R,hR,hk⟩ := replaceSet P sw.base.paths.toFinset f
    (fun q h => (hf q (List.mem_toFinset.mp h)).2)
    (fun _ h _ h' => partsDisj sw.base (List.mem_toFinset.mp h) (List.mem_toFinset.mp h'))
    (fun q h => hin q (List.mem_toFinset.mp h))
  refine ⟨R,counts.mpr fun x => ?_, fun i t hd => hk i t fun q h =>
    hd.mono_right fun y hy => (sw.base.cover y).mpr ⟨q,List.mem_toFinset.mp h,hy⟩⟩
  have bij : (∑ q ∈ sw.base.paths.toFinset, (f q).walk.support.count x) =
      ∑ r ∈ sw.aug.paths.toFinset, r.walk.support.count x := by
    refine sum_bij (fun q _ => f q) (fun q h => List.mem_toFinset.mpr
      (hf q (List.mem_toFinset.mp h)).1) ?_ ?_ (fun _ _ => rfl)
    · intro q h r h' e
      simp only [List.mem_toFinset] at h h'
      exact partsInj sw.base h h' ((hf q h).2.trans
        ((congrArg NontrivialPath.endPair e).trans (hf r h').2.symm))
    · intro r hr
      have h' : r.endPair ∈ sw.aug.endPairs :=
        memEnds.mpr ⟨r,List.mem_toFinset.mp hr,rfl⟩
      rw [← sw.same_ends] at h'
      obtain ⟨q,hq,e⟩ := memEnds.mp h'
      exact ⟨q,List.mem_toFinset.mpr hq,partsInj sw.aug (hf q hq).1 (List.mem_toFinset.mp hr)
        ((hf q hq).2.symm.trans e)⟩
  have H := hR x
  rw [bij, partsCount, partsCount, counts.mp hp] at H
  by_cases e : x = w
  · subst x; simp [hw,sw.not_mem] at H ⊢; exact H
  · simp [e] at H ⊢; exact H
end Families

/-- Disjoint substitutions on one path, in any insertion order. -/
theorem switch_substitute_many (P : G.Walk u v) (hp : P.IsPath) (S W : Finset V)
    (hc : ∀ x, x ∈ S ↔ x ∈ P.support) (hd : Disjoint W S)
    (sw : ∀ x ∈ W, Switch G x)
    (hs : ∀ x hx, (sw x hx).support ⊆ S)
    (hdis : ∀ x hx y hy, x ≠ y → Disjoint (sw x hx).support (sw y hy).support)
    (hin : ∀ x hx, ∀ q ∈ (sw x hx).base.paths, ContainsSubpath P q) :
    ∃ R : G.Walk u v, R.IsPath ∧ ∀ x, x ∈ S ∪ W ↔ x ∈ R.support := by
  induction W using Finset.induction_on generalizing P S with
  | empty => exact ⟨P,hp,by simpa⟩
  | @insert x W hx ih =>
    have h := mem_insert_self x W
    have cp : Covers (a := fun _ : Unit => u) (b := fun _ => v) (fun _ => P) S :=
      ⟨fun _ => hp,fun _ _ h => (h (Subsingleton.elim ..)).elim,by simpa⟩
    obtain ⟨R,hr,hk⟩ := switch_substitute_one _ cp (sw x h)
      (disjoint_left.mp hd h) (hs x h) (fun q hq => ⟨(),hin x h q hq⟩)
    have hW : Disjoint W (insert x S) := by
      rw [disjoint_insert_right]
      exact ⟨hx,hd.mono_left (subset_insert ..)⟩
    obtain ⟨z,hz,hc'⟩ := ih (R ()) (hr.1 ()) (insert x S)
      (fun t => (hr.2.2 t).trans ⟨by rintro ⟨⟨⟩,h'⟩; exact h', fun ht => ⟨(),ht⟩⟩)
      hW (fun y hy => sw y (mem_insert_of_mem hy))
      (fun y _ => (hs y _).trans (subset_insert ..))
      (fun y _ z _ => hdis y _ z _) (by
        intro y hy q hq
        apply hk () q _ (hin y _ q hq)
        exact (hdis y (mem_insert_of_mem hy) x h (fun e => hx (e ▸ hy))).mono_left
          fun t ht => ((sw y _).base.cover t).mpr ⟨q,hq,ht⟩)
    exact ⟨z,hz,by simpa using hc'⟩

/-- A forest component may consist of a single vertex. -/
structure Segment (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish
  simple : walk.IsPath

def IsPathForest (F : Finset (Segment G)) (S : Finset V) (B : Finset (NontrivialPath G)) : Prop :=
  (∀ p ∈ F, ∀ q ∈ F, ∀ x, x ∈ p.walk.support → x ∈ q.walk.support → p = q) ∧
  (∀ x, x ∈ S ↔ ∃ p ∈ F, x ∈ p.walk.support) ∧
  (∀ r ∈ B, ∃ p ∈ F, ContainsSubpath p.walk r)

omit [DecidableEq V] in
private lemma flipContains {p : G.Walk u v} {r : NontrivialPath G}
    (h : ContainsSubpath p r) : ContainsSubpath p.reverse r := by
  rcases h with h | h
  · right; simpa using h.reverse
  · left; simpa using h.reverse

omit [DecidableEq V] in
private lemma orient (p : Segment G) (x : V) (hx : x = p.start ∨ x = p.finish) :
    ∃ y, ∃ z : G.Walk y x, z.IsPath ∧ (∀ t, t ∈ z.support ↔ t ∈ p.walk.support) ∧
      ∀ r, ContainsSubpath p.walk r → ContainsSubpath z r := by
  rcases hx with rfl | rfl
  · exact ⟨_,p.walk.reverse,p.simple.reverse,by simp,fun _ => flipContains⟩
  · exact ⟨_,p.walk,p.simple,by simp,fun _ => id⟩

omit [DecidableEq V] in
private lemma glue (p q : Segment G) (x y : V) (hx : x = p.start ∨ x = p.finish)
    (hy : y = q.start ∨ y = q.finish) (h : G.Adj x y)
    (hd : ∀ t ∈ p.walk.support, t ∉ q.walk.support) :
    ∃ z : Segment G, (∀ t, t ∈ z.walk.support ↔ t ∈ p.walk.support ∨ t ∈ q.walk.support) ∧
      ∀ r, ContainsSubpath p.walk r ∨ ContainsSubpath q.walk r → ContainsSubpath z.walk r := by
  obtain ⟨a,l,hl,ml,kl⟩ := orient p x hx
  obtain ⟨b,d,hr,mr,kr⟩ := orient q y hy
  let z := l.append (Walk.cons h d.reverse)
  have hz : z.support = l.support ++ d.reverse.support := by simp [z,Walk.support_append]
  have hz' : z.IsPath := by
    rw [Walk.isPath_def,hz,List.nodup_append]
    refine ⟨hl.support_nodup,hr.reverse.support_nodup,?_⟩
    rintro t ht _ ht' rfl
    exact hd t ((ml t).mp ht) ((mr t).mp (by simpa using ht'))
  refine ⟨⟨a,b,z,hz'⟩,?_,?_⟩
  · change ∀ t, t ∈ z.support ↔ _
    simp [hz,ml,mr]
  · intro r h'
    change ContainsSubpath z r
    unfold ContainsSubpath
    rw [hz]
    rcases h' with h' | h'
    · exact (kl r h').imp (·.trans List.infix_append_left) (·.trans List.infix_append_left)
    · exact (flipContains (kr r h')).imp (·.trans List.infix_append_right)
        (·.trans List.infix_append_right)

open scoped Classical in
private lemma addSegment {F : Finset (Segment G)} {S : Finset V} {B : Finset (NontrivialPath G)}
    (hf : IsPathForest F S B) (p : Segment G) (h : ∀ x ∈ p.walk.support, x ∉ S) :
    IsPathForest (insert p F) (S ∪ p.walk.support.toFinset) B := by
  have H (q) (hq : q ∈ F) (x) (hx : x ∈ p.walk.support) (hy : x ∈ q.walk.support) :=
    h x hx ((hf.2.1 x).mpr ⟨q,hq,hy⟩)
  refine ⟨?_,?_,?_⟩
  · simp only [mem_insert]
    rintro q (rfl | hq) r (rfl | hr) x hx hy
    · rfl
    · exact (H _ hr x hx hy).elim
    · exact (H _ hq x hy hx).elim
    · exact hf.1 _ hq _ hr x hx hy
  · simp [hf.2.1,or_comm]
  · intro r hr
    obtain ⟨q,hq,h'⟩ := hf.2.2 r hr
    exact ⟨q,mem_insert_of_mem hq,h'⟩

private lemma initialForest (S : Finset V) (B : Finset (NontrivialPath G))
    (hs : ∀ q ∈ B, q.vertSet ⊆ S)
    (hd : ∀ q ∈ B, ∀ r ∈ B, q ≠ r → Disjoint q.vertSet r.vertSet) :
    ∃ F, IsPathForest F S B := by
  classical
  induction B using Finset.induction_on generalizing S with
  | empty =>
    clear hs hd
    induction S using Finset.induction_on with
    | empty => exact ⟨∅,by simp [IsPathForest]⟩
    | @insert x S hx ih =>
      obtain ⟨F,hf⟩ := ih
      let p : Segment G := ⟨x,x,.nil,by simp⟩
      exact ⟨_,by simpa [p] using addSegment hf p (by simpa [p])⟩
  | @insert q B hq ih =>
    obtain ⟨F,hf⟩ := ih (S \ q.vertSet) (fun r hr x hx => mem_sdiff.mpr
      ⟨hs r (mem_insert_of_mem hr) hx,disjoint_left.mp
        (hd r (mem_insert_of_mem hr) q (mem_insert_self ..) (fun e => hq (e ▸ hr))) hx⟩)
      (fun r hr z hz => hd r (mem_insert_of_mem hr) z (mem_insert_of_mem hz))
    let p : Segment G := ⟨q.u,q.v,q.walk,q.isPath⟩
    have hh := addSegment hf p fun x hx h => (mem_sdiff.mp h).2 (vm.mpr hx)
    have eq : S \ q.vertSet ∪ p.walk.support.toFinset = S := by
      ext x
      simp only [mem_union,mem_sdiff,List.mem_toFinset,show p.walk = q.walk from rfl,← vm]
      have := @hs q (mem_insert_self ..) x
      tauto
    rw [eq] at hh
    refine ⟨_,hh.1,hh.2.1,fun r hr => ?_⟩
    rcases mem_insert.mp hr with rfl | hr
    · exact ⟨p,mem_insert_self ..,Or.inl ⟨[],[],by simp [p]⟩⟩
    · exact hh.2.2 r hr

/-- Minimizing the number of components rules out every edge between
ends of different components, for all choices of orientation. -/
theorem exists_min_path_forest_with_bases (S : Finset V) (B : Finset (NontrivialPath G))
    (hs : ∀ q ∈ B, q.vertSet ⊆ S)
    (hd : ∀ q ∈ B, ∀ r ∈ B, q ≠ r → Disjoint q.vertSet r.vertSet) :
    ∃ F, IsPathForest F S B ∧ (∀ F', IsPathForest F' S B → F.card ≤ F'.card) ∧
      ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x y, (x = p.start ∨ x = p.finish) →
        (y = q.start ∨ y = q.finish) → ¬G.Adj x y := by
  classical
  have ex : ∃ n, ∃ F, IsPathForest F S B ∧ F.card = n := by
    obtain ⟨F,h⟩ := initialForest S B hs hd
    exact ⟨_,F,h,rfl⟩
  obtain ⟨F,hF,eq⟩ := Nat.find_spec ex
  have hmin (F') (h : IsPathForest F' S B) : F.card ≤ F'.card :=
    eq ▸ Nat.find_min' ex ⟨F',h,rfl⟩
  refine ⟨F,hF,hmin,?_⟩
  intro p hp q hq hn x y hx hy h
  obtain ⟨z,hz,hk⟩ := glue p q x y hx hy h fun t ht ht' => hn (hF.1 p hp q hq t ht ht')
  let D := (F.erase p).erase q
  have md (r) : r ∈ D ↔ r ≠ q ∧ r ≠ p ∧ r ∈ F := by simp [D]
  have H (r) (hr : r ∈ D) (t) (ht : t ∈ z.walk.support) (hr' : t ∈ r.walk.support) : False := by
    obtain ⟨h₁,h₂,h₃⟩ := (md r).mp hr
    exact ((hz t).mp ht).elim (fun h' => h₂ (hF.1 r h₃ p hp t hr' h'))
      (fun h' => h₁ (hF.1 r h₃ q hq t hr' h'))
  have sub (r) (hr : r ∈ D) := ((md r).mp hr).2.2
  have liftP (r) (hr : r ∈ F) : ∃ d ∈ insert z D,
      (∀ t ∈ r.walk.support, t ∈ d.walk.support) ∧
      ∀ b, ContainsSubpath r.walk b → ContainsSubpath d.walk b := by
    by_cases e : r = p
    · subst r; exact ⟨z,mem_insert_self ..,fun t ht => (hz t).mpr (.inl ht),
        fun b hb => hk b (.inl hb)⟩
    by_cases e' : r = q
    · subst r; exact ⟨z,mem_insert_self ..,fun t ht => (hz t).mpr (.inr ht),
        fun b hb => hk b (.inr hb)⟩
    exact ⟨r,mem_insert_of_mem ((md r).mpr ⟨e',e,hr⟩),fun _ => id,fun _ => id⟩
  have h' : IsPathForest (insert z D) S B := by
    refine ⟨?_,fun t => (hF.2.1 t).trans ⟨?_,?_⟩,?_⟩
    · simp only [mem_insert]
      rintro r (rfl | hr) d (rfl | hd') t ht ht'
      · rfl
      · exact (H _ hd' t ht ht').elim
      · exact (H _ hr t ht' ht).elim
      · exact hF.1 _ (sub _ hr) _ (sub _ hd') t ht ht'
    · rintro ⟨r,hr,ht⟩
      obtain ⟨d,hd',hm,_⟩ := liftP r hr
      exact ⟨d,hd',hm t ht⟩
    · rintro ⟨r,hr,ht⟩
      rcases mem_insert.mp hr with rfl | hr
      · exact ((hz t).mp ht).elim (fun h' => ⟨p,hp,h'⟩) (fun h' => ⟨q,hq,h'⟩)
      · exact ⟨r,sub r hr,ht⟩
    · intro b hb
      obtain ⟨r,hr,ht⟩ := hF.2.2 b hb
      obtain ⟨d,hd',_,hm⟩ := liftP r hr
      exact ⟨d,hd',hm b ht⟩
  have H₁ := (hmin _ h').trans (card_insert_le ..)
  have H₂ : D.card < (F.erase p).card := card_erase_lt_of_mem (mem_erase.mpr ⟨hn.symm,hq⟩)
  have H₃ := card_erase_lt_of_mem hp
  omega

/-- Exact vertex set of a simple path, with the direction specified. -/
def Traces (G : SimpleGraph V) (u v : V) (S : Finset V) : Prop :=
  ∃ p : G.Walk u v, p.IsPath ∧ ∀ t, t ∈ p.support ↔ t ∈ S

omit [DecidableEq V] in
private lemma Traces.rev {S : Finset V} (h : Traces G u v S) : Traces G v u S := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p.reverse,hp.reverse,by simp [hs]⟩

private lemma Traces.join {S D : Finset V} (h : Traces G u v S) (k : Traces G v w D)
    (hd : ∀ t ∈ S, t ∈ D → t = v) : Traces G u w (S ∪ D) := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨q,hq,ht⟩ := k
  refine ⟨p.append q,?_,by simp [Walk.mem_support_append_iff,hs,ht]⟩
  rw [Walk.isPath_def, Walk.support_append,List.nodup_append]
  refine ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  rintro t ht' _ h' rfl
  have hh := hq.support_nodup
  rw [← q.cons_tail_support] at hh
  exact (List.nodup_cons.mp hh).1
    (hd t ((hs t).mp ht') ((ht t).mp (List.tail_subset _ h')) ▸ h')

private lemma traceEdge (h : G.Adj u v) : Traces G u v {u,v} :=
  ⟨h.toWalk,by simp [h.ne],by simp⟩

/-- Two arcs from the cut at zero to the antipode. Layer i is the whole
chord path including its terminals. The extreme layers are singletons. -/
structure ReflectionLayers (G : SimpleGraph V) (a : ℕ) where
  rail : Bool → ℕ → V
  layer : ℕ → Finset V
  zero : rail true 0 = rail false 0
  last : rail true a = rail false a
  firstLayer : layer 0 = {rail false 0}
  lastLayer : layer a = {rail false a}
  disj : ∀ i j, i < j → j ≤ a → Disjoint (layer i) (layer j)
  chord : ∀ i, 0 < i → i < a → rail false i ≠ rail true i ∧
    Traces G (rail false i) (rail true i) (layer i)

variable {a : ℕ}

omit [DecidableEq V] in
private lemma layerTrace (D : ReflectionLayers G a) (b : Bool) (i) (hi : i ≤ a) :
    Traces G (D.rail b i) (D.rail (!b) i) (D.layer i) := by
  by_cases e : i = 0
  · subst i
    have he (c : Bool) : D.rail c 0 = D.rail false 0 := by cases c <;> simp [D.zero]
    rw [he b,he (!b),D.firstLayer]
    exact ⟨.nil,by simp,by simp⟩
  by_cases e' : i = a
  · subst i
    have he (c : Bool) : D.rail c a = D.rail false a := by cases c <;> simp [D.last]
    rw [he b,he (!b),D.lastLayer]
    exact ⟨.nil,by simp,by simp⟩
  have h := (D.chord i (by omega) (by omega)).2
  cases b
  · exact h
  · exact h.rev

omit [DecidableEq V] in
private lemma onLayer (D : ReflectionLayers G a) (b : Bool) (i) (hi : i ≤ a) :
    D.rail b i ∈ D.layer i := by
  obtain ⟨p,_,h⟩ := layerTrace D b i hi
  exact (h _).mp p.start_mem_support

def ReflectionLayers.vertices (D : ReflectionLayers G a) : Finset V :=
  (range (a+1)).biUnion D.layer

private lemma layerMem (D : ReflectionLayers G a) (i) (hi : i ≤ a) :
    D.layer i ⊆ D.vertices :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),h⟩

omit [DecidableEq V] in
private lemma endsNe (D : ReflectionLayers G a) (ha : 1 ≤ a) :
    D.rail false 0 ≠ D.rail false a := by
  intro e
  exact disjoint_left.mp (D.disj 0 a ha le_rfl) (onLayer D false 0 (by omega))
    (e.symm ▸ onLayer D false a le_rfl)

/-- The two choices alternate between the two arcs. -/
def reflectionSide (e : Bool) (i : ℕ) : Bool := if i % 2 = 0 then e else !e

private lemma sideSucc (e : Bool) (i : ℕ) :
    reflectionSide e (i+1) = !reflectionSide e i := by
  unfold reflectionSide
  split_ifs <;> first | omega | simp

/-- Interiors of the links along the two arcs, including any subdivision
vertices. The link at (true,0) goes through the distinguished root. -/
structure ReflectionLinks (D : ReflectionLayers G a) where
  gap : Bool → ℕ → Finset V
  away : ∀ b i, i < a → Disjoint (gap b i) D.vertices
  separate : ∀ b c i j, i < j → j < a → Disjoint (gap b i) (gap c j)

/-- After k links, all layers up to k have been visited. The next link
enters layer k + 1 and its chord moves us to the opposite arc. -/
private lemma sweep (D : ReflectionLayers G a) (L : ReflectionLinks D) (e : Bool)
    (route : ∀ b i, i < a → b = reflectionSide e i → Traces G (D.rail b i) (D.rail b (i+1))
      (insert (D.rail b i) (insert (D.rail b (i+1)) (L.gap b i)))) :
    ∃ p : G.Walk (D.rail false 0) (D.rail false a), p.IsPath ∧
      ∀ t, t ∈ p.support ↔ t ∈ D.vertices ∨
        ∃ i < a, t ∈ L.gap (reflectionSide e i) i := by
  let F (k : ℕ) := (range (k+1)).biUnion D.layer ∪
    (range k).biUnion (fun i => L.gap (reflectionSide e i) i)
  have mf (k) (t : V) : t ∈ F k ↔ (∃ i ≤ k, t ∈ D.layer i) ∨
      ∃ i < k, t ∈ L.gap (reflectionSide e i) i := by simp [F]
  have go (k) (hk : k ≤ a) :
      Traces G (D.rail false 0) (D.rail (reflectionSide e k) k) (F k) := by
    induction k with
    | zero =>
      have h : D.rail (reflectionSide e 0) 0 = D.rail false 0 := by
        cases reflectionSide e 0 <;> simp [D.zero]
      rw [h]
      exact ⟨.nil,by simp,by simp [mf,D.firstLayer]⟩
    | succ k ih =>
      let b := reflectionSide e k
      have dis : Disjoint (F k) (D.layer (k+1)) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        rcases (mf k x).mp hx with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
        · exact disjoint_left.mp (D.disj i (k+1) (by omega) hk) h hy
        · exact disjoint_left.mp (L.away _ i (by omega)) h (layerMem D _ hk hy)
      have off : Disjoint (F k) (L.gap b k) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        rcases (mf k x).mp hx with ⟨i,hi,h⟩ | ⟨i,hi,h⟩
        · exact disjoint_left.mp (L.away b k hk) hy (layerMem D _ (by omega) h)
        · exact disjoint_left.mp (L.separate _ b i k hi hk) h hy
      have h := (ih (by omega)).join (route b k hk rfl) (by
        intro t ht ht'
        rcases mem_insert.mp ht' with rfl | ht'
        · rfl
        rcases mem_insert.mp ht' with rfl | ht'
        · exact (disjoint_left.mp dis ht (onLayer D b _ hk)).elim
        · exact (disjoint_left.mp off ht ht').elim)
      have h' := h.join (layerTrace D b _ hk) (by
        intro t ht ht'
        rcases mem_union.mp ht with h₁ | h₁
        · exact (disjoint_left.mp dis h₁ ht').elim
        rcases mem_insert.mp h₁ with rfl | h₁
        · exact (disjoint_left.mp (D.disj k _ (by omega) hk)
            (onLayer D b k (by omega)) ht').elim
        rcases mem_insert.mp h₁ with h₁ | h₁
        · exact h₁
        · exact (disjoint_left.mp (L.away b k hk) h₁ (layerMem D _ hk ht')).elim)
      rw [sideSucc]
      convert h' using 1
      ext x
      have h₁ : D.rail b k ∈ F k := (mf ..).mpr (.inl ⟨k,le_rfl,onLayer D b k (by omega)⟩)
      have h₂ := onLayer D b _ hk
      simp only [F,range_add_one,biUnion_insert,mem_union,mem_insert] at *
      grind
  have h := go a le_rfl
  have he : D.rail (reflectionSide e a) a = D.rail false a := by
    cases reflectionSide e a <;> simp [D.last]
  rw [he] at h
  simpa [Traces,F,ReflectionLayers.vertices] using h

def reflectionMatching (a : ℕ) (e : Bool) (j : ZMod (2*a)) :=
  if e then j - (-1)^j.val else j + (-1)^j.val

def reflectionGraph (a : ℕ) (e : Bool) : SimpleGraph (ZMod (2*a)) :=
  SimpleGraph.fromRel fun j k => k = reflectionMatching a e j ∨
    ∃ i : ℕ, 0 < i ∧ i < a ∧ j = i ∧ k = -j

private def rim (a : ℕ) (b : Bool) (i : ℕ) : ZMod (2*a) := if b then -↑i else ↑i

private lemma rimVal (ha : 1 ≤ a) (b : Bool) (i : ℕ) (hi : i ≤ a) :
    (rim a b i).val = if b && decide (i ≠ 0) then 2*a-i else i := by
  have : NeZero (2*a) := ⟨by omega⟩
  cases b
  · simpa [rim] using (ZMod.val_natCast_of_lt (n := 2*a) (a := i) (by omega))
  by_cases h : i = 0
  · simp [rim,h]
  have hv := ZMod.val_natCast_of_lt (n := 2*a) (a := i) (by omega)
  have : NeZero (i : ZMod (2*a)) := ⟨fun e => h (hv.symm.trans ((ZMod.val_eq_zero _).mpr e))⟩
  simp [rim,h,ZMod.val_neg_of_ne_zero,hv]

private lemma rimDiff (ha : 1 ≤ a) (b c : Bool) {i j : ℕ} (h : i < j) (hj : j ≤ a) :
    rim a b i ≠ rim a c j := by
  intro he
  have H := congrArg ZMod.val he
  rw [rimVal ha b i (by omega),rimVal ha c j hj] at H
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H
  split_ifs at H <;> omega

private lemma rimStep (ha : 1 ≤ a) (e b : Bool) (i) (hi : i < a)
    (h : b = reflectionSide e i) :
    (reflectionGraph a e).Adj (rim a b i) (rim a b (i+1)) := by
  refine (fromRel_adj ..).mpr ⟨rimDiff ha _ _ (by omega) hi,.inl (.inl ?_)⟩
  unfold reflectionMatching
  have H : (rim a b i).val % 2 = i % 2 := by
    rw [rimVal ha b i (by omega)]
    split <;> omega
  rw [neg_one_pow_eq_pow_mod_two,H]
  unfold reflectionSide at h
  rcases show i % 2 = 0 ∨ i % 2 = 1 by omega with h' | h' <;>
    cases e <;> simp [h'] at h <;> subst b <;> simp [h',rim] <;> ring

private def modularLayers (ha : 1 ≤ a) (e : Bool) : ReflectionLayers (reflectionGraph a e) a where
  rail := rim a
  layer i := {rim a false i, rim a true i}
  zero := by simp [rim]
  last := by
    have : NeZero (2*a) := ⟨by omega⟩
    apply ZMod.val_injective
    rw [rimVal ha _ _ le_rfl,rimVal ha _ _ le_rfl]
    split_ifs <;> omega
  firstLayer := by simp [rim]
  lastLayer := by
    have : NeZero (2*a) := ⟨by omega⟩
    have he : rim a true a = rim a false a := by
      apply ZMod.val_injective
      rw [rimVal ha _ _ le_rfl,rimVal ha _ _ le_rfl]
      split_ifs <;> omega
    rw [he]; simp
  disj := by
    intro i j hij hj
    simp only [Finset.disjoint_left,mem_insert,mem_singleton]
    rintro x (rfl | rfl) (h | h) <;> exact rimDiff ha _ _ hij hj h
  chord := by
    intro i hi hi'
    have hn : rim a false i ≠ rim a true i := by
      intro h
      have H := congrArg ZMod.val h
      rw [rimVal ha _ _ hi'.le,rimVal ha _ _ hi'.le] at H
      simp [hi.ne'] at H
      omega
    exact ⟨hn,traceEdge ((fromRel_adj ..).mpr ⟨hn,.inl (.inr ⟨i,hi,hi',rfl,rfl⟩)⟩)⟩

/-- Lemma 3.3(1). False selects the plus matching and true the minus
matching. At a = 1 both matchings give the same single edge. -/
theorem reflection_two_hamilton_paths (a : ℕ) (ha : 1 ≤ a) (e : Bool) :
    IsHamiltonPath (reflectionGraph a e) 0 (a : ZMod (2*a)) := by
  have : NeZero (2*a) := ⟨by omega⟩
  let D := modularLayers ha e
  let L : ReflectionLinks D := ⟨fun _ _ => ∅,by simp,by simp⟩
  obtain ⟨p,hp,hm⟩ := sweep D L e (fun b i hi h => traceEdge (rimStep ha e b i hi h))
  have hz : D.rail false 0 = 0 := by simp [D,modularLayers,rim]
  refine ⟨p.copy hz (show D.rail false a = (a : ZMod (2*a)) from rfl),
    (Walk.isPath_def _).mpr (by simpa using hp.support_nodup),fun x => ?_⟩
  rw [Walk.support_copy,hm]
  left
  have hx := x.val_lt
  by_cases h : x.val ≤ a
  · apply layerMem D _ h
    exact mem_insert.mpr (.inl (ZMod.natCast_zmod_val x).symm)
  have hi : 2*a-x.val ≤ a := by omega
  apply layerMem D _ hi
  have he : x = rim a true (2*a-x.val) := by
    apply ZMod.val_injective
    rw [rimVal ha _ _ hi]
    simp [show 2*a-x.val ≠ 0 by omega]
    omega
  exact mem_insert.mpr (.inr (mem_singleton.mpr he))

private def singlePart (p : G.Walk u v) (hn : u ≠ v) (hp : p.IsPath) :
    PathPartition G p.support.toFinset where
  paths := [⟨u,v,hn,p,hp⟩]
  pairwise_disjoint := by simp
  cover := by simp [vm]

private lemma switchFromParts {S T : Finset V} (P : PathPartition G S)
    (R : PathPartition G T) (hw : w ∉ S) (he : T = insert w S)
    (h : P.endPairs = R.endPairs) : ∃ sw : Switch G w, sw.support = S := by
  subst T
  exact ⟨⟨S,hw,P,R,h⟩,rfl⟩

private lemma traceSwitch {S : Finset V} (hn : u ≠ v) (hw : w ∉ S)
    (h : Traces G u v S) (k : Traces G u v (insert w S)) :
    ∃ sw : Switch G w, sw.support = S := by
  obtain ⟨p,hp,hm⟩ := h
  obtain ⟨q,hq,hq'⟩ := k
  have he : p.support.toFinset = S := by ext; simp [hm]
  rw [← he]
  exact switchFromParts (singlePart p hn hp) (singlePart q hn hq)
    (by simpa [hm]) (by ext; simp [hm,hq']) rfl

/-- The two arcs read the cyclic order in opposite directions from v₀.
Only the first link of the second arc passes through w. -/
theorem lemma_3_3_local_switch (ha : 1 ≤ a) (D : ReflectionLayers G a)
    (hw : w ∉ D.vertices) (h₀ : G.Adj (D.rail true 0) w) (h₁ : G.Adj w (D.rail true 1))
    (hedge : ∀ b i, i < a → (b = false ∨ i ≠ 0) → G.Adj (D.rail b i) (D.rail b (i+1))) :
    ∃ sw : Switch G w, sw.support = D.vertices := by
  let L : ReflectionLinks D := {
    gap := fun b i => if b = true ∧ i = 0 then {w} else ∅
    away := by intros; split <;> simp [hw]
    separate := by
      intro b c i j h _
      simp [show j ≠ 0 by omega] }
  have route (b i) (hi : i < a) :
      Traces G (D.rail b i) (D.rail b (i+1))
        (insert (D.rail b i) (insert (D.rail b (i+1)) (L.gap b i))) := by
    by_cases e : b = true ∧ i = 0
    · obtain ⟨rfl,rfl⟩ := e
      have hne : D.rail true 0 ≠ D.rail true 1 := by
        intro h
        exact disjoint_left.mp (D.disj 0 1 (by decide) ha) (onLayer D true 0 (by omega))
          (h.symm ▸ onLayer D true 1 ha)
      have h := (traceEdge h₀).join (traceEdge h₁) (by simp [hne])
      convert h using 1
      ext; simp [L]; tauto
    · simpa [L,e] using traceEdge (hedge b i hi (by cases b <;> simp_all))
  apply traceSwitch (endsNe D ha) hw
  · obtain ⟨p,hp,h⟩ := sweep D L false (fun b i hi _ => route b i hi)
    refine ⟨p,hp,fun x => (h x).trans ⟨?_,Or.inl⟩⟩
    rintro (hx | ⟨i,hi,hx⟩)
    · exact hx
    · by_cases h' : i = 0 <;> simp [L,h',reflectionSide] at hx
  · obtain ⟨p,hp,h⟩ := sweep D L true (fun b i hi _ => route b i hi)
    refine ⟨p,hp,fun x => (h x).trans ⟨?_,?_⟩⟩
    · rintro (hx | ⟨i,hi,hx⟩)
      · exact mem_insert_of_mem hx
      · by_cases h' : i = 0
        · simp [L,h',reflectionSide] at hx; simp [hx]
        · simp [L,h'] at hx
    · rw [mem_insert]
      rintro (rfl | hx)
      · exact Or.inr ⟨0,ha,by simp [L,reflectionSide]⟩
      · exact Or.inl hx

private lemma appendParts {S T : Finset V} (P : PathPartition G S)
    (R : PathPartition G T) (hd : Disjoint S T) :
    ∃ Z : PathPartition G (S ∪ T), Z.endPairs = P.endPairs ∪ R.endPairs := by
  have H : (P.paths ++ R.paths).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    List.pairwise_append.mpr ⟨P.pairwise_disjoint,R.pairwise_disjoint,fun p hp q hq =>
      hd.mono (fun x hx => (P.cover x).mpr ⟨p,hp,hx⟩) (fun x hx => (R.cover x).mpr ⟨q,hq,hx⟩)⟩
  have C (x : V) : x ∈ S ∪ T ↔ ∃ p ∈ P.paths ++ R.paths, x ∈ p.vertSet := by
    simp only [mem_union,P.cover,R.cover,List.mem_append]
    grind
  refine ⟨⟨_,H,C⟩,?_⟩
  ext e
  simp only [memEnds,mem_union,List.mem_append]
  grind

/-- All vertices that may have to be added to one of the two traversals. -/
structure PrivatePieces (G : SimpleGraph V) (O : Finset V) where
  sw : ∀ x ∈ O, Switch G x
  away : ∀ x hx, Disjoint (sw x hx).support O
  disj : ∀ x hx y hy, x ≠ y → Disjoint (sw x hx).support (sw y hy).support

def PrivatePieces.supports {O : Finset V} (D : PrivatePieces G O) : Finset V :=
  O.attach.biUnion fun x => (D.sw x x.property).support

private lemma padPart {O S : Finset V} (D : PrivatePieces G O) (P : PathPartition G S)
    (h : Disjoint S D.supports) (A : Finset V) (ha : A ⊆ O) :
    ∃ T, ∃ Q : PathPartition G T,
      (∀ t, t ∈ T ↔ t ∈ S ∨ t ∈ A ∨
        ∃ x, ∃ hx : x ∈ O, x ∈ A ∧ t ∈ (D.sw x hx).support) ∧
      (∀ e, e ∈ Q.endPairs ↔ e ∈ P.endPairs ∨
        ∃ x, ∃ hx : x ∈ O, x ∈ A ∧ e ∈ (D.sw x hx).base.endPairs) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S,P,by simp,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨T,Q,hT,hQ⟩ := ih ((subset_insert ..).trans ha)
    have xo := ha (mem_insert_self ..)
    let s := D.sw x xo
    have dis : Disjoint T s.support := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      rcases (hT t).mp ht with ht | ht | ⟨y,hy,hy',ht⟩
      · exact disjoint_left.mp h ht (mem_biUnion.mpr ⟨⟨x,xo⟩,mem_attach ..,ht'⟩)
      · exact disjoint_left.mp (D.away x xo) ht' (ha (mem_insert_of_mem ht))
      · exact disjoint_left.mp (D.disj y hy x xo (fun e => hx (e ▸ hy'))) ht ht'
    have aux : ∃ R, ∃ Z : PathPartition G R, R = insert x (T ∪ s.support) ∧
        Z.endPairs = Q.endPairs ∪ s.base.endPairs := by
      by_cases e : x ∈ T
      · obtain ⟨Z,hz⟩ := appendParts Q s.base dis
        exact ⟨_,Z,(insert_eq_of_mem (mem_union_left _ e)).symm,hz⟩
      · obtain ⟨Z,hz⟩ := appendParts Q s.aug (disjoint_insert_right.mpr ⟨e,dis⟩)
        exact ⟨_,Z,by simp,by rw [hz,s.same_ends]⟩
    obtain ⟨R,Z,hr,hz⟩ := aux
    refine ⟨R,Z,fun t => ?_,fun e => ?_⟩
    · rw [hr]
      simp only [mem_insert,mem_union,hT,s]
      grind
    · simp only [hz,mem_union,hQ,mem_insert,s]
      grind

private lemma memPriv {O : Finset V} (D : PrivatePieces G O) (t : V) :
    t ∈ D.supports ↔ ∃ x, ∃ hx : x ∈ O, t ∈ (D.sw x hx).support := by
  simp [PrivatePieces.supports]

private lemma equalize {O A : Finset V} (D : PrivatePieces G O)
    (p q : G.Walk u v) (hn : u ≠ v) (hp : p.IsPath) (hq : q.IsPath)
    (h₀ : ∀ t, t ∈ p.support ∨ t ∈ O ↔ t ∈ A)
    (h₁ : ∀ t, t ∈ q.support ∨ t ∈ O ↔ t ∈ insert w A)
    (hw : w ∉ A) (hd : Disjoint (insert w A) D.supports) :
    ∃ sw : Switch G w, sw.support = A ∪ D.supports := by
  have dp : Disjoint p.support.toFinset D.supports :=
    hd.mono_left fun t ht => mem_insert_of_mem ((h₀ t).mp (.inl (List.mem_toFinset.mp ht)))
  have dq : Disjoint q.support.toFinset D.supports :=
    hd.mono_left fun t ht => (h₁ t).mp (.inl (List.mem_toFinset.mp ht))
  obtain ⟨S,P,hS,hP⟩ := padPart D (singlePart p hn hp) dp O le_rfl
  obtain ⟨T,Q,hT,hQ⟩ := padPart D (singlePart q hn hq) dq O le_rfl
  have es : S = A ∪ D.supports := by
    ext t
    rw [hS,mem_union,← h₀,memPriv,List.mem_toFinset]
    grind
  have et : T = insert w S := by
    ext t
    rw [hT,es,← insert_union,mem_union,← h₁,memPriv,List.mem_toFinset]
    grind
  have he : P.endPairs = Q.endPairs := by ext t; rw [hP,hQ]; rfl
  rw [← es]
  exact switchFromParts P Q (by
    rw [es,mem_union]
    exact not_or.mpr ⟨hw,disjoint_left.mp hd (mem_insert_self ..)⟩) et he

omit [DecidableEq V] in
private lemma inside {P : Finset V} (hc : (induceFinset G P).Connected)
    (hu : u ∈ P) (hv : v ∈ P) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ t ∈ p.support, t ∈ P := by
  obtain ⟨p,hp⟩ := hc.exists_isPath ⟨u,hu⟩ ⟨v,hv⟩
  let f : induceFinset G P →g G := (Embedding.induce (P : Set V)).toHom
  refine ⟨p.map f,Walk.IsPath.map (f := f) Subtype.val_injective hp,?_⟩
  intro t ht
  change t ∈ (p.map f).support at ht
  rw [Walk.support_map] at ht
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
  exact z.property

/-- Lemma 5.1. Reserve the path inside the piece against the two edges via w. -/
theorem direct_piece_switch {O : Finset V} (D : PrivatePieces G O)
    (hc : (induceFinset G O).Connected) (hw : w ∉ O) (hd : w ∉ D.supports)
    (hu : u ∈ O) (hv : v ∈ O) (hn : u ≠ v) (h : G.Adj w u) (k : G.Adj w v) :
    ∃ sw : Switch G w, sw.support = O ∪ D.supports := by
  obtain ⟨p,hp,hs⟩ := inside hc hu hv
  refine equalize D p (Walk.cons h.symm k.toWalk) hn hp (by simp [hn,h.ne',k.ne])
    (fun t => or_iff_right_of_imp (hs t)) ?_ hw ?_
  · intro t; simp; grind
  · rw [disjoint_insert_left]
    refine ⟨hd,Finset.disjoint_left.mpr fun t ht ht' => ?_⟩
    obtain ⟨x,hx,h'⟩ := (memPriv D t).mp ht'
    exact disjoint_left.mp (D.away x hx) h' ht

section Incidence
variable {I : Type*} {H : SimpleGraph I}

/-- Singleton bags are primary roots. A piece bag is connected, and each
incidence edge supplies two adjacent physical vertices. -/
structure BagModel (H : SimpleGraph I) (G : SimpleGraph V) where
  bag : I → Finset V
  disj : ∀ i j, i ≠ j → Disjoint (bag i) (bag j)
  conn : ∀ i, (induceFinset G (bag i)).Connected
  edge : ∀ {i j}, H.Adj i j → ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y

omit [DecidableEq V] in
private lemma expand {i j : I} (B : BagModel H G) (p : H.Walk i j) (hp : p.IsPath)
    (hu : u ∈ B.bag i) (hv : v ∈ B.bag j) :
    ∃ q : G.Walk u v, q.IsPath ∧
      (∀ t ∈ q.support, ∃ k ∈ p.support, t ∈ B.bag k) ∧
      (∀ k ∈ p.support, ∃ t ∈ q.support, t ∈ B.bag k) := by
  induction p generalizing u with
  | nil =>
    obtain ⟨q,hq,h⟩ := inside (B.conn _) hu hv
    exact ⟨q,hq,fun t ht => ⟨_,by simp,h t ht⟩,by
      intro k hk; simp at hk; subst k; exact ⟨u,q.start_mem_support,hu⟩⟩
  | @cons i j k h p ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ := B.edge h
    obtain ⟨l,hl,ml⟩ := inside (B.conn i) hu hx
    obtain ⟨r,hr,mr,hit⟩ := ih hp.of_cons hy hv
    have he : (l.append (Walk.cons hxy r)).support = l.support ++ r.support := by
      simp [Walk.support_append]
    refine ⟨l.append (.cons hxy r),?_,?_,?_⟩
    · rw [Walk.isPath_def,he,List.nodup_append]
      refine ⟨hl.support_nodup,hr.support_nodup,?_⟩
      rintro t ht _ ht' rfl
      obtain ⟨d,hd,hm⟩ := mr t ht'
      have hn : i ∉ p.support := (List.nodup_cons.mp hp.support_nodup).1
      exact disjoint_left.mp (B.disj i d (fun e => hn (e ▸ hd))) (ml t ht) hm
    · rw [he]
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact ⟨i,by simp,ml t ht⟩
      obtain ⟨d,hd,hm⟩ := mr t ht
      exact ⟨d,by simp [hd],hm⟩
    · rw [he,Walk.support_cons]
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨u,List.mem_append_left _ l.start_mem_support,hu⟩
      obtain ⟨t,ht,hm⟩ := hit d hd
      exact ⟨t,List.mem_append_right _ ht,hm⟩

variable [DecidableEq I]

private lemma physicalSide (B : BagModel H G) (D : ReflectionLayers H a)
    (L : ReflectionLinks D) (ha : 1 ≤ a) (r : I) (O : Finset V)
    (h₀ : B.bag (D.rail false 0) = {u}) (h₁ : B.bag (D.rail false a) = {v})
    (hw : B.bag r = {w})
    (hc : ∀ i ∈ D.vertices, B.bag i ⊆ O ∨ ∃ x, B.bag i = {x})
    (hr : r ∈ L.gap true 0)
    (hg : ∀ b i, i < a → ∀ j ∈ L.gap b i, B.bag j ⊆ O ∨ (b = true ∧ i = 0 ∧ j = r))
    (route : ∀ b i, i < a → Traces H (D.rail b i) (D.rail b (i+1))
      (insert (D.rail b i) (insert (D.rail b (i+1)) (L.gap b i)))) (e : Bool) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ t, t ∈ p.support ∨ t ∈ O ↔
      t ∈ D.vertices.biUnion B.bag ∪ O ∨ (e = true ∧ t = w) := by
  obtain ⟨q,hq,mq⟩ := sweep D L e (fun b i hi _ => route b i hi)
  obtain ⟨p,hp,mp,hit⟩ := expand B q hq (show u ∈ _ by simp [h₀]) (show v ∈ _ by simp [h₁])
  refine ⟨p,hp,fun t => ⟨?_,?_⟩⟩
  · rintro (ht | ht)
    · obtain ⟨j,hj,h⟩ := mp t ht
      rcases (mq j).mp hj with h' | ⟨i,hi,h'⟩
      · exact .inl (mem_union_left _ (mem_biUnion.mpr ⟨j,h',h⟩))
      rcases hg _ i hi j h' with hs | ⟨he,rfl,rfl⟩
      · exact .inl (mem_union_right _ (hs h))
      · exact .inr ⟨by simpa [reflectionSide] using he,by simpa [hw] using h⟩
    · exact .inl (mem_union_right _ ht)
  · rintro (ht | ⟨rfl,rfl⟩)
    · rcases mem_union.mp ht with ht | ht
      · obtain ⟨j,hj,h⟩ := mem_biUnion.mp ht
        rcases hc j hj with hs | ⟨x,hx⟩
        · exact .inr (hs h)
        obtain ⟨z,hz,hm⟩ := hit j ((mq j).mpr (.inl hj))
        simp [hx] at h hm
        exact .inl (by rwa [h,← hm])
      · exact .inr ht
    · obtain ⟨z,hz,hm⟩ := hit r ((mq r).mpr (.inr ⟨0,ha,hr⟩))
      simp [hw] at hm
      exact .inl (hm ▸ hz)

/-- The layers live in the incidence graph. Each ordinary link is the
two-edge path through its piece, and the wrap is the four-edge path
through two pieces and r. More generally any such subdivision works.
O collects the vertices of the used pieces. -/
theorem lemma_3_3_incidence_switch (B : BagModel H G) (D : ReflectionLayers H a)
    (L : ReflectionLinks D) (ha : 1 ≤ a) (r : I) {O : Finset V} (P : PrivatePieces G O)
    (h₀ : B.bag (D.rail false 0) = {u}) (h₁ : B.bag (D.rail false a) = {v})
    (hw : B.bag r = {w}) (ho : w ∉ O)
    (hc : ∀ i ∈ D.vertices, B.bag i ⊆ O ∨ ∃ x, B.bag i = {x})
    (hr : r ∈ L.gap true 0)
    (hg : ∀ b i, i < a → ∀ j ∈ L.gap b i, B.bag j ⊆ O ∨ (b = true ∧ i = 0 ∧ j = r))
    (route : ∀ b i, i < a → Traces H (D.rail b i) (D.rail b (i+1))
      (insert (D.rail b i) (insert (D.rail b (i+1)) (L.gap b i))))
    (hd : Disjoint (insert w (D.vertices.biUnion B.bag ∪ O)) P.supports) :
    ∃ sw : Switch G w, sw.support = D.vertices.biUnion B.bag ∪ O ∪ P.supports := by
  have f := physicalSide B D L ha r O h₀ h₁ hw hc hr hg route
  obtain ⟨p,hp,h⟩ := f false
  obtain ⟨q,hq,k⟩ := f true
  have hn : u ≠ v := by
    have := B.disj _ _ (endsNe D ha)
    simpa [h₀,h₁] using this
  refine equalize P p q hn hp hq (by simpa using h) (by simpa [or_comm] using k) ?_ hd
  rw [mem_union]
  refine not_or.mpr ⟨?_,ho⟩
  intro h'
  obtain ⟨i,hi,hwi⟩ := mem_biUnion.mp h'
  have ne : r ≠ i := fun e => disjoint_left.mp (L.away true 0 ha) hr (e.symm ▸ hi)
  exact disjoint_left.mp (B.disj r i ne) (by simp [hw]) hwi

end Incidence

section Joining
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

private lemma cutMarks (R : RootPaths T o) (M : Finset W) (hM : 2 ≤ M.card) :
    ∃ x : W, ∃ A : Finset W, (∀ y, y ∈ A ↔ y ∈ M ∧ x ∈ (R.p y).support) ∧
      2 ≤ A.card ∧ A.card ≤ deg T x + 1 := by
  classical
  let F (x : W) := M.filter (fun y => x ∈ (R.p y).support)
  let U := univ.filter (fun x => 2 ≤ (F x).card)
  have ho : o ∈ U := by
    have : F o = M := filter_true_of_mem fun y _ => (R.p y).start_mem_support
    simp [U,this,hM]
  obtain ⟨x,hx,hm⟩ := exists_max_image U (fun x => (R.p x).length) ⟨o,ho⟩
  refine ⟨x,F x,fun _ => mem_filter,(mem_filter.mp hx).2,?_⟩
  let C := (openNbr T x).filter (fun z => (R.p x).length < (R.p z).length)
  have hc (z) (hz : z ∈ C) : (F z).card ≤ 1 := by
    by_contra! hn
    exact (mem_filter.mp hz).2.not_ge (hm z (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hs : F x ⊆ insert x (C.biUnion F) := by
    intro y hy
    by_cases he : y = x
    · simp [he]
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    obtain ⟨z,hz,hz',hy'⟩ := child R h (Ne.symm he)
    exact mem_insert_of_mem (mem_biUnion.mpr
      ⟨z,mem_filter.mpr ⟨by simp [openNbr,hz],hz'⟩,mem_filter.mpr ⟨hy,hy'⟩⟩)
  apply (card_le_card hs).trans
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact card_biUnion_le.trans ((sum_le_sum hc).trans (by
    simpa [deg] using card_le_card (show C ⊆ openNbr T x from filter_subset ..)))

private lemma packMarks (R : RootPaths T o) (Δ : ℕ) (hd : ∀ x, deg T x ≤ Δ) (M : Finset W) :
    ∃ L : List (NontrivialPath T),
      (L.Pairwise fun p q => Disjoint p.vertSet q.vertSet) ∧
      (∀ p ∈ L, p.u ∈ M ∧ p.v ∈ M ∧
        ∀ t ∈ p.walk.support, ∃ y ∈ M, t ∈ (R.p y).support) ∧
      M.card ≤ (Δ+1) * L.length + 1 := by
  classical
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    by_cases hM : 2 ≤ M.card
    case neg => exact ⟨[],by simp,by simp,by simp; omega⟩
    obtain ⟨x,A,hm,ha,hb⟩ := cutMarks R M hM
    obtain ⟨y,hy,z,hz,hn⟩ := one_lt_card.mp ha
    have hs : A ⊆ M := fun t ht => ((hm t).mp ht).1
    obtain ⟨L,hL,hp,hc⟩ := ih (M \ A) (sdiff_ssubset hs ⟨y,hy⟩)
    obtain ⟨l,ml⟩ := inBranch R ((hm y).mp hy).2
    obtain ⟨r,mr⟩ := inBranch R ((hm z).mp hz).2
    let d := l.reverse.append r
    let p : NontrivialPath T := ⟨y,z,hn,d.bypass,d.bypass_isPath⟩
    have H (t) (ht : t ∈ p.walk.support) :
        x ∈ (R.p t).support ∧ ∃ j ∈ M, t ∈ (R.p j).support := by
      have ht' := d.support_bypass_subset_support ht
      simp only [d,Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at ht'
      exact ht'.elim (fun h => ⟨(ml t h).1,y,hs hy,(ml t h).2⟩)
        (fun h => ⟨(mr t h).1,z,hs hz,(mr t h).2⟩)
    refine ⟨p :: L,List.pairwise_cons.mpr ⟨?_,hL⟩,?_,?_⟩
    · intro q hq
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      obtain ⟨j,hj,hj'⟩ := (hp q hq).2.2 t (vm.mp ht')
      exact (mem_sdiff.mp hj).2 ((hm j).mpr ⟨(mem_sdiff.mp hj).1,
        above R (H t (vm.mp ht)).1 hj'⟩)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hs hy,hs hz,fun t ht => (H t ht).2⟩
      obtain ⟨hu,hv,hq'⟩ := hp q hq
      refine ⟨sdiff_subset hu,sdiff_subset hv,fun t ht => ?_⟩
      obtain ⟨j,hj,hj'⟩ := hq' t ht
      exact ⟨j,sdiff_subset hj,hj'⟩
    · rw [List.length_cons,Nat.mul_succ]
      have := card_sdiff_add_card_eq_card hs
      have := hd x
      omega

/-- Lemma 5.2. The number of joins is the length of the returned list. -/
theorem lemma_5_2_tree_joining (T : SimpleGraph W) (hT : T.IsTree)
    (Δ : ℕ) (_hΔ : 2 ≤ Δ) (hd : ∀ x, deg T x ≤ Δ) (M : Finset W) (hm : 2 ≤ M.card) :
    ∃ L : List (NontrivialPath T), (L.Pairwise fun p q => Disjoint p.vertSet q.vertSet) ∧
      (∀ p ∈ L, p.u ∈ M ∧ p.v ∈ M) ∧ M.card ≤ 2 * (Δ+1) * L.length := by
  obtain ⟨o,_⟩ := card_pos.mp (show 0 < M.card by omega)
  let R : RootPaths T o := {
    p := fun x => (hT.existsUnique_path o x).choose
    simple := fun x => (hT.existsUnique_path o x).choose_spec.1
    unique := fun x => (hT.existsUnique_path o x).choose_spec.2 }
  obtain ⟨L,h,hp,hc⟩ := packMarks R Δ hd M
  refine ⟨L,h,fun p h' => ⟨(hp p h').1,(hp p h').2.1⟩,?_⟩
  rw [mul_assoc]
  omega
end Joining

section Compression
variable {W : Type*} {I J : Type*} {T : SimpleGraph I} {H : SimpleGraph J}

private lemma transportReach (f : I → J) (h : ∀ x y, T.Adj x y → H.Reachable (f x) (f y))
    {x y} (p : T.Walk x y) : H.Reachable (f x) (f y) := by
  induction p with
  | nil => exact .refl _
  | cons a _ ih => exact (h _ _ a).trans ih

private lemma avoidReach (f : I → J) (z : I)
    (h : ∀ x y, x ≠ z → y ≠ z → T.Adj x y → H.Adj (f x) (f y))
    {x y} (p : T.Walk x y) (hp : z ∉ p.support) : H.Reachable (f x) (f y) := by
  induction p with
  | nil => exact .refl _
  | @cons x y t a p ih =>
    simp only [Walk.support_cons,List.mem_cons,not_or] at hp
    exact (h x y (Ne.symm hp.1) (fun e => hp.2 (e ▸ p.start_mem_support)) a).reachable.trans
      (ih hp.2)

private lemma nbr [Fintype I] {x y : I} : y ∈ openNbr T x ↔ T.Adj x y := by
  simp [openNbr]

private lemma degMono [Fintype I] {S : SimpleGraph I} (hle : S ≤ T) (x : I) :
    deg S x ≤ deg T x := card_le_card fun _ h => nbr.mpr (hle (nbr.mp h))

private lemma extraDegree [Fintype I] [Fintype J] (g : J → I) (inj : Function.Injective g)
    (x y : I) (hd : ∀ t, deg T t ≤ 64)
    (hxy : x ≠ y → deg T x ≤ 2 ∧ deg T y ≤ 2)
    (h : ∀ t u, H.Adj t u → T.Adj (g t) (g u) ∨ (g t = x ∧ g u = y) ∨
      (g t = y ∧ g u = x)) (t : J) : deg H t ≤ 64 := by
  classical
  by_cases e : deg T (g t) ≤ 2
  · have H₁ : deg H t ≤ (insert x (insert y (openNbr T (g t)))).card := by
      apply card_le_card_of_injOn g _ inj.injOn
      intro u hu
      simp only [Finset.mem_coe,mem_insert,nbr]
      rcases h t u (nbr.mp hu) with a | a | a
      · exact .inr (.inr a)
      · exact .inr (.inl a.2)
      · exact .inl a.2
    have := H₁.trans (card_insert_le ..)
    have := card_insert_le y (openNbr T (g t))
    unfold deg at *
    omega
  apply le_trans _ (hd (g t))
  apply card_le_card_of_injOn g _ inj.injOn
  intro u hu
  have a := nbr.mp hu
  apply nbr.mpr
  have ne : g t ≠ g u := inj.ne a.ne
  rcases h t u a with b | ⟨b,c⟩ | ⟨b,c⟩
  · exact b
  · rw [b,c] at ne
    exact (e (by rw [b]; exact (hxy ne).1)).elim
  · rw [b,c] at ne
    exact (e (by rw [b]; exact (hxy ne.symm).2)).elim

variable {Q : SimpleGraph W} {U : Finset W}

private def Feasible (Q : SimpleGraph W) (U : Finset W) : Prop :=
  ∃ T : SimpleGraph U, T ≤ induceFinset Q U ∧ T.IsTree ∧ ∀ t, deg T t ≤ 64

/-- Send the deleted vertex to x. All its other neighbors can reach y
without it, so the extra edge xy suffices. Taking y = x handles leaves. -/
private lemma removeVertex [DecidableEq W] (T : SimpleGraph U) (hle : T ≤ induceFinset Q U)
    (hc : T.Connected) (hd : ∀ t, deg T t ≤ 64) (z x y : U) (hx : x ≠ z) (hy : y ≠ z)
    (hxy : x ≠ y → Q.Adj x y ∧ deg T x ≤ 2 ∧ deg T y ≤ 2)
    (hdel : ∀ t, T.Adj z t → t = x ∨ ∃ p : T.Walk t y, z ∉ p.support) :
    Feasible Q (U.erase z.val) := by
  classical
  let D := U.erase z.val
  let g : D → U := fun t => ⟨t.val,(mem_erase.mp t.property).2⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun t : U => t.val) e)
  have gz (t : D) : g t ≠ z := fun h => (mem_erase.mp t.property).1 (congrArg Subtype.val h)
  let x' : D := ⟨x.val,mem_erase.mpr ⟨fun e => hx (Subtype.ext e),x.property⟩⟩
  let f : U → D := fun t => if h : t = z then x' else
    ⟨t.val,mem_erase.mpr ⟨fun e => h (Subtype.ext e),t.property⟩⟩
  have gf (t : U) (ht : t ≠ z) : g (f t) = t := by simp [f,ht,g]
  have fg (t : D) : f (g t) = t := inj (gf _ (gz t))
  let K : SimpleGraph D := {
    Adj := fun t u => Q.Adj t.val u.val ∧
      (T.Adj (g t) (g u) ∨ (g t = x ∧ g u = y) ∨ (g t = y ∧ g u = x))
    symm := ⟨by
      rintro t u ⟨a,b⟩
      refine ⟨a.symm,?_⟩
      rcases b with b | b | b
      · exact .inl b.symm
      · exact .inr (.inr b.symm)
      · exact .inr (.inl b.symm)⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have keep (t u : U) (ht : t ≠ z) (hu : u ≠ z) (a : T.Adj t u) : K.Adj (f t) (f u) := by
    change Q.Adj (g (f t)).val (g (f u)).val ∧ _
    refine ⟨?_,.inl ?_⟩ <;> rw [gf t ht,gf u hu]
    · exact hle a
    · exact a
  have edge : K.Reachable (f x) (f y) := by
    by_cases e : x = y
    · rw [e]
    apply Adj.reachable
    refine ⟨?_,.inr (.inl ⟨gf x hx,gf y hy⟩)⟩
    change Q.Adj (g (f x)).val (g (f y)).val
    rw [gf x hx,gf y hy]
    exact (hxy e).1
  have through (t) (a : T.Adj z t) : K.Reachable (f z) (f t) := by
    have e : f z = f x := by simp [f,hx,x']
    rw [e]
    rcases hdel t a with rfl | ⟨p,hp⟩
    · exact .refl _
    · exact edge.trans (avoidReach f z keep p hp).symm
  have liftE (t u) (a : T.Adj t u) : K.Reachable (f t) (f u) := by
    by_cases et : t = z
    · subst t; exact through u a
    by_cases eu : u = z
    · subst u; exact (through t a.symm).symm
    exact (keep t u et eu a).reachable
  have conn : K.Connected := by
    have : Nonempty D := ⟨x'⟩
    refine ⟨fun t u => ?_⟩
    obtain ⟨p⟩ := hc.preconnected (g t) (g u)
    simpa only [fg] using transportReach f liftE p
  obtain ⟨S,hS,hs⟩ := conn.exists_isTree_le
  exact ⟨S,fun _ _ a => (hS a).1,hs,fun t => (degMono hS t).trans
    (extraDegree (H := K) g inj x y hd (fun h => (hxy h).2) (fun _ _ a => a.2) t)⟩

private lemma hasNbr {x y : I} (hc : T.Connected) (hne : x ≠ y) : ∃ z, T.Adj x z := by
  obtain ⟨p⟩ := hc.preconnected x y
  obtain ⟨z,hz,_⟩ := Walk.exists_eq_cons_of_ne hne p
  exact ⟨z,hz⟩

private lemma onlyTwo [Fintype I] {x z t d : I} (hx : T.Adj z x)
    (hd : T.Adj z d) (ht : T.Adj z t) (hne : x ≠ d) (h : deg T z ≤ 2) :
    t = x ∨ t = d := by
  classical
  by_contra! hn
  have hs : insert t ({x,d} : Finset I) ⊆ openNbr T z := by
    simp [insert_subset_iff,nbr,ht,hx,hd]
  have hh := (card_le_card hs).trans h
  rw [card_insert_of_notMem (by simp [hn.1,hn.2]),card_pair hne] at hh
  omega

private lemma shortcut [DecidableEq W] (T : SimpleGraph U) (hle : T ≤ induceFinset Q U)
    (hc : T.Connected) (hd : ∀ t, deg T t ≤ 64) (x y : U)
    (hx : deg T x ≤ 2) (hy : deg T y ≤ 2) (hxy : Q.Adj x.val y.val) (hn : ¬T.Adj x y)
    (hz : ∀ z, T.Adj x z → deg T z ≤ 2) :
    ∃ z : U, T.Adj x z ∧ Feasible Q (U.erase z.val) := by
  have ne : x ≠ y := fun h => hxy.ne (congrArg Subtype.val h)
  obtain ⟨p,hp⟩ := hc.exists_isPath x y
  obtain ⟨z,hxz,q,rfl⟩ := Walk.exists_eq_cons_of_ne ne p
  have nz : z ≠ y := fun e => hn (e ▸ hxz)
  obtain ⟨d,hzd,r,rfl⟩ := Walk.exists_eq_cons_of_ne nz q
  have H := hp.support_nodup
  simp only [Walk.support_cons,List.nodup_cons,List.mem_cons,not_or] at H
  have nxd : x ≠ d := fun e => H.1.2 (e.symm ▸ r.start_mem_support)
  refine ⟨z,hxz,removeVertex T hle hc hd z x y hxz.ne nz.symm
    (fun _ => ⟨hxy,hx,hy⟩) (fun t ht => ?_)⟩
  rcases onlyTwo hxz.symm hzd ht nxd (hz z hxz) with h | rfl
  · exact .inl h
  · exact .inr ⟨r,H.2.1⟩

private lemma degreeSum [Fintype I] (h : T.IsTree) :
    ∑ t, deg T t ≤ 2 * Fintype.card I := by
  classical
  have he (t : I) : deg T t = T.degree t := by
    rw [deg,← card_neighborFinset_eq_degree]
    congr 1
    ext; simp [nbr]
  simp only [he]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  have := h.card_edgeFinset
  omega

/-- Mark the required and branching vertices. All remaining degrees
are two, so the sum of marked degrees is at most twice the mark count. -/
private lemma fewBad [Fintype I] [DecidableEq I] (h : T.IsTree) (R : Finset I)
    (hpos : ∀ x, 1 ≤ deg T x) (hl : ∀ x, x ∉ R → 2 ≤ deg T x) :
    ∃ B : Finset I, B.card ≤ 6 * R.card ∧ ∀ x, x ∉ B →
      deg T x ≤ 2 ∧ ∀ z, T.Adj x z → z ∉ R ∧ deg T z ≤ 2 := by
  let M := univ.filter fun x => x ∈ R ∨ 3 ≤ deg T x
  have mm (x) : x ∈ M ↔ x ∈ R ∨ 3 ≤ deg T x := by simp [M]
  have sub : R ⊆ M := fun x hx => (mm x).mpr (.inl hx)
  have h₂ (x) (hx : x ∈ univ \ M) : deg T x = 2 := by
    have h' := not_or.mp (mt (mm x).mpr (mem_sdiff.mp hx).2)
    have := hl x h'.1
    omega
  have hi : (∑ x ∈ M, deg T x) ≤ 2 * M.card := by
    have H := (sum_sdiff (f := deg T) (subset_univ M)).le.trans (degreeSum h)
    rw [sum_const_nat h₂] at H
    have := card_sdiff_add_card_eq_card (subset_univ M)
    rw [card_univ] at this
    omega
  have hm : M.card ≤ 2 * R.card := by
    have hr : (∑ _x ∈ R, 1 : ℕ) ≤ ∑ x ∈ R, deg T x := sum_le_sum fun x _ => hpos x
    have hb : (∑ _x ∈ M \ R, 3 : ℕ) ≤ ∑ x ∈ M \ R, deg T x := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact ((mm x).mp hx).resolve_left hn
    have hs := (add_le_add hb hr).trans ((sum_sdiff sub).le.trans hi)
    simp only [sum_const,smul_eq_mul,mul_one] at hs
    have := card_sdiff_add_card_eq_card sub
    omega
  let B := M ∪ M.biUnion (openNbr T)
  refine ⟨B,?_,?_⟩
  · have hb : (M.biUnion (openNbr T)).card ≤ 2 * M.card := card_biUnion_le.trans hi
    apply (card_union_le ..).trans
    omega
  · intro x hx
    have hn := not_or.mp (mt mem_union.mpr hx)
    have h' := not_or.mp (mt (mm x).mpr hn.1)
    refine ⟨by omega,fun z hz => ?_⟩
    have hzm : z ∉ M := fun h => hn.2 (mem_biUnion.mpr ⟨z,h,nbr.mpr hz.symm⟩)
    have hd := not_or.mp (mt (mm z).mpr hzm)
    exact ⟨hd.1,by omega⟩

private lemma twoColors [Fintype W] [DecidableEq W] (T : SimpleGraph U) (h : T.IsTree)
    (S : Finset U) (hs : ∀ x ∈ S, ∀ y ∈ S, Q.Adj x.val y.val → T.Adj x y) :
    S.card ≤ 2 * indepNum Q := by
  obtain ⟨c⟩ := h.colorable_two
  have bound (A : Finset U) (sub : A ⊆ S) (same : ∀ x ∈ A, ∀ y ∈ A, c x = c y) :
      A.card ≤ indepNum Q := by
    have hi : SimpleGraph.IsIndepSet Q (↑(A.image Subtype.val) : Set W) := by
      intro x hx y hy _ hxy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact c.valid (hs u (sub hu) v (sub hv) hxy) (same u hu v hv)
    simpa [card_image_of_injective _ Subtype.val_injective] using hi.card_le_indepNum
  have b₀ := bound (S.filter fun x => c x = 0) (filter_subset ..) (fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have b₁ := bound (S.filter fun x => ¬c x = 0) (filter_subset ..) (by
    intro x hx y hy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    omega)
  have := card_filter_add_card_filter_not (s := S) (fun x => c x = 0)
  omega

private lemma minimalBound [Fintype W] [DecidableEq W] (T : SimpleGraph U)
    (hle : T ≤ induceFinset Q U) (hT : T.IsTree) (hd : ∀ t, deg T t ≤ 64)
    (R : Finset U) (hr : 1 ≤ R.card)
    (hmin : ∀ z : U, z ∉ R → ¬Feasible Q (U.erase z.val)) :
    U.card ≤ 6 * R.card + 2 * indepNum Q := by
  by_cases small : U.card ≤ 1
  · omega
  have existsNbr (x : U) : ∃ y, T.Adj x y := by
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (lt_of_not_ge small)
    by_cases e : x.val = u
    · exact hasNbr (y := ⟨v,hv⟩) hT.connected (fun h => ne (e.symm.trans (congrArg Subtype.val h)))
    · exact hasNbr (y := ⟨u,hu⟩) hT.connected (fun h => e (congrArg Subtype.val h))
  have pos (x) : 1 ≤ deg T x := by
    obtain ⟨y,hy⟩ := existsNbr x
    exact card_pos.mpr ⟨y,nbr.mpr hy⟩
  have leaf (z) (hz : z ∉ R) : 2 ≤ deg T z := by
    by_contra! he
    obtain ⟨x,hx⟩ := existsNbr z
    have h : (openNbr T z).card ≤ 1 := Nat.le_of_lt_succ he
    exact hmin z hz (removeVertex T hle hT.connected hd z x x hx.ne' hx.ne'
      (fun n => (n rfl).elim) (fun t ht => .inl
        (card_le_one.mp h t (nbr.mpr ht) x (nbr.mpr hx))))
  obtain ⟨B,hB,good⟩ := fewBad hT R pos leaf
  have hs : (univ \ B).card ≤ 2 * indepNum Q := by
    apply twoColors T hT
    intro x hx y hy hxy
    have X := good x (mem_sdiff.mp hx).2
    have Y := good y (mem_sdiff.mp hy).2
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := shortcut T hle hT.connected hd x y X.1 Y.1 hxy hn
      (fun z h => (X.2 z h).2)
    exact hmin z (X.2 z hz).1 hz'
  have := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,Fintype.card_coe] at this
  omega

/-- Lemma 7.2. The compressed tree can use any host edge between retained
vertices. Its two color classes away from the marks and their neighbors
are independent in the ambient graph. -/
theorem lemma_7_2_tree_compression [Fintype W] (Q : SimpleGraph W) (U : Finset W)
    (T₀ : SimpleGraph U) (hle : T₀ ≤ induceFinset Q U) (hT : T₀.IsTree)
    (hd : ∀ x, deg T₀ x ≤ 64) (R₀ : Finset U) (hr : 1 ≤ R₀.card) :
    ∃ U' ⊆ U, (∀ r ∈ R₀, r.val ∈ U') ∧
      (∃ T' : SimpleGraph U', T' ≤ induceFinset Q U' ∧ T'.IsTree ∧ ∀ x, deg T' x ≤ 64) ∧
      U'.card ≤ 6 * R₀.card + 2 * indepNum Q := by
  classical
  let A := U.powerset.filter fun S => (∀ r ∈ R₀, r.val ∈ S) ∧ Feasible Q S
  have hu : U ∈ A := mem_filter.mpr
    ⟨mem_powerset.mpr le_rfl,fun r _ => r.property,T₀,hle,hT,hd⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image A Finset.card ⟨U,hu⟩
  obtain ⟨hs,hR,hf⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs
  refine ⟨S,sub,hR,hf,?_⟩
  obtain ⟨T,ht,hc,hd'⟩ := hf
  let f : R₀ → S := fun r => ⟨r.val.val,hR r.val r.property⟩
  let R := univ.image f
  have eq : R.card = R₀.card := by
    have inj : Function.Injective f := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : S => x.val) h))
    rw [show R = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  rw [← eq]
  refine minimalBound T ht hc hd' R (by rwa [eq]) ?_
  intro z hz h
  apply (card_erase_lt_of_mem z.property).not_ge
  apply hmin
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans sub),?_,h⟩
  intro r hr'
  refine mem_erase.mpr ⟨fun e => hz ?_,hR r hr'⟩
  exact mem_image.mpr ⟨⟨r,hr'⟩,mem_univ _,Subtype.ext e⟩

end Compression
end PolylogToughness
