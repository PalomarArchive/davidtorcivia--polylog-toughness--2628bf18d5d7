module

public import PolylogToughness.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace PolylogToughness

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

/-! Matched paths and simultaneous trimming. -/

private structure Fork (G : SimpleGraph V) where
  u : V
  v : V
  a : G.Walk u v
  b : G.Walk u v
  pa : a.IsPath
  pb : b.IsPath
  first : a.snd ≠ b.snd
  last : a.penultimate ≠ b.penultimate

private lemma Fork.ne (f : Fork G) : f.u ≠ f.v := by
  rcases f with ⟨u,v,a,b,pa,pb,h,_⟩
  change u ≠ v
  rintro rfl
  rw [(Walk.isPath_iff_nil.mp pa).eq_nil, (Walk.isPath_iff_nil.mp pb).eq_nil] at h
  exact h rfl

-- A trimmed pair keeps a subset on each side and removes the same vertices.
private def Reduced {x y : V} (p r : G.Walk x y) (f : Fork G) : Prop :=
  f.a.support ⊆ p.support ∧ f.b.support ⊆ r.support ∧
  ∀ z, (z ∈ p.support ∧ z ∉ f.a.support) ↔ (z ∈ r.support ∧ z ∉ f.b.support)

private lemma stripFirst {x y : V} {p r : G.Walk x y} (hp : p.IsPath) (hr : r.IsPath)
    (hne : p ≠ r) (h : p.snd = r.snd)
    (ih : ∀ {s t} (a b : G.Walk s t), a.length < p.length → a.IsPath → b.IsPath →
      a ≠ b → ∃ f, Reduced a b f) : ∃ f, Reduced p r f := by
  cases p with
  | nil => exact (hne (Walk.isPath_iff_nil.mp hr).eq_nil.symm).elim
  | @cons x u y e p =>
    cases r with
    | nil => exact (hne (Walk.isPath_iff_nil.mp hp).eq_nil).elim
    | @cons _ v _ d r =>
      simp only [Walk.snd_cons] at h
      subst v
      obtain ⟨f,ha,hb,hc⟩ := ih p r (by simp) hp.of_cons hr.of_cons
        (fun he => hne (by rw [he]))
      refine ⟨f, fun _ h => List.mem_cons_of_mem _ (ha h), fun _ h => List.mem_cons_of_mem _ (hb h), fun z => ?_⟩
      simp only [Walk.support_cons, List.mem_cons]
      by_cases hz : z = x
      · subst z
        have h₁ := (Walk.cons_isPath_iff _ _ |>.mp hp).2
        have h₂ := (Walk.cons_isPath_iff _ _ |>.mp hr).2
        simp [show x ∉ f.a.support from fun h => h₁ (ha h),
          show x ∉ f.b.support from fun h => h₂ (hb h)]
      · simpa [hz] using hc z

private lemma trim {x y : V} (p r : G.Walk x y) (hp : p.IsPath) (hr : r.IsPath)
    (hne : p ≠ r) : ∃ f, Reduced p r f := by
  induction hn : p.length using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    have step : ∀ {s t} (a b : G.Walk s t), a.length < n → a.IsPath → b.IsPath →
        a ≠ b → ∃ f, Reduced a b f :=
      fun {s t} a b h ha hb hd => ih _ h a b ha hb hd rfl
    by_cases h : p.snd = r.snd
    · exact stripFirst hp hr hne h (by rw [hn]; exact step)
    by_cases k : p.penultimate = r.penultimate
    · obtain ⟨f, hf⟩ := stripFirst hp.reverse hr.reverse
        (fun e => hne (by simpa using congrArg Walk.reverse e))
        (by simpa [Walk.snd_reverse]) (by rw [Walk.length_reverse, hn]; exact step)
      simpa [Reduced, List.subset_def] using (show ∃ f, Reduced p.reverse r.reverse f from ⟨f,hf⟩)
    · exact ⟨⟨x,y,p,r,hp,hr,h,k⟩, fun _ h => h, fun _ h => h, by simp⟩

private lemma shared {S : Finset V} (P : PathPartition G S)
    {p r} (hp : p ∈ P.paths) (hr : r ∈ P.paths)
    {x} (ha : x ∈ p.walk.support) (hb : x ∈ r.walk.support) : p = r := by
  have h := P.pairwise_disjoint
  generalize P.paths = l at hp hr h
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    obtain ⟨hd, hl⟩ := List.pairwise_cons.mp h
    simp only [List.mem_cons] at hp hr
    rcases hp with rfl | hp <;> rcases hr with rfl | hr
    · rfl
    · exact (disjoint_left.mp (hd _ hr) (List.mem_toFinset.mpr ha)
        (by simpa [NontrivialPath.vertSet] using hb)).elim
    · exact (disjoint_left.mp (hd _ hp) (List.mem_toFinset.mpr hb)
        (by simpa [NontrivialPath.vertSet] using ha)).elim
    · exact ih hp hr hl

private def onPair {S : Finset V} (P : PathPartition G S) (e : Sym2 V) (x : V) :=
  ∃ p ∈ P.paths, p.endPair = e ∧ x ∈ p.walk.support

private lemma onPair_unique {S : Finset V} {P : PathPartition G S} {e d x}
    (he : onPair P e x) (hd : onPair P d x) : e = d := by
  obtain ⟨p,hp,rfl,h⟩ := he
  obtain ⟨r,hr,rfl,k⟩ := hd
  rw [shared P hp hr h k]

private lemma covered {S : Finset V} (P : PathPartition G S) (x : V) :
    x ∈ S ↔ ∃ e ∈ P.endPairs, onPair P e x := by
  rw [P.cover]
  simp only [NontrivialPath.vertSet, List.mem_toFinset]
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩), p,hp,rfl,h⟩
  · rintro ⟨_,_,p,hp,_,h⟩
    exact ⟨p,hp,h⟩

private lemma oriented {S : Finset V} (P : PathPartition G S) (x y : V)
    (he : s(x,y) ∈ P.endPairs) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z, z ∈ p.support ↔ onPair P s(x,y) z := by
  obtain ⟨p,hp,h⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have key : ∀ z, z ∈ p.walk.support ↔ onPair P s(x,y) z := by
    intro z
    refine ⟨fun hz => ⟨p,hp,h,hz⟩, ?_⟩
    rintro ⟨r,hr,hr',hz⟩
    have ht : p.u ∈ r.walk.support := by
      rcases Sym2.eq_iff.mp (show s(p.u,p.v) = s(r.u,r.v) from h.trans hr'.symm)
        with ht | ht
      · rw [ht.1]; exact r.walk.start_mem_support
      · rw [ht.1]; exact r.walk.end_mem_support
    rwa [shared P hp hr p.walk.start_mem_support ht]
  rcases Sym2.eq_iff.mp (show s(p.u,p.v) = s(x,y) from h) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,p.isPath,key⟩
  · exact ⟨_,p.isPath.reverse,by simpa using key⟩

private def Separate {ι : Type*} (A : ι → V → Prop) :=
  ∀ ⦃i j x⦄, A i x → A j x → i = j

private lemma residual {ι : Type*} {A B : ι → V → Prop} (hb : Separate B)
    (D : ι → Prop) (L R : Subtype D → V → Prop)
    (h : ∀ i, ∀ x, (A i.val x ∧ ¬ L i x) ↔ (B i.val x ∧ ¬ R i x))
    (he : ∀ i, ¬ D i → ∀ x, A i x ↔ B i x)
    (hr : ∀ i x, R i x → B i.val x)
    (x : V) (hx : ∃ i, B i x) (hy : ¬ ∃ i, L i x) :
    (∃ i, R i x) ↔ ¬ ∃ i, A i x := by
  constructor
  · rintro ⟨i,hi⟩ ⟨j,hj⟩
    by_cases hd : D j
    · let k : Subtype D := ⟨j,hd⟩
      have hk := (h k x).mp ⟨hj,fun t => hy ⟨k,t⟩⟩
      exact hk.2 ((Subtype.ext (hb (hr i x hi) hk.1) : i = k) ▸ hi)
    · exact hd (hb (hr i x hi) ((he j hd x).mp hj) ▸ i.property)
  · intro hna
    obtain ⟨j,hj⟩ := hx
    by_cases hd : D j
    · refine ⟨⟨j,hd⟩,by_contra fun t => hna ⟨j,((h ⟨j,hd⟩ x).mpr ⟨hj,t⟩).1⟩⟩
    · exact (hna ⟨j,(he j hd x).mpr hj⟩).elim

private lemma matched [DecidableEq V] {w : V} (sw : Switch G w) :
    ∃ (D : sw.base.endPairs → Prop) (f : Subtype D → Fork G),
      Separate (fun i x => x ∈ (f i).a.support) ∧
      Separate (fun i x => x ∈ (f i).b.support) ∧
      (∀ x, (∃ i, x ∈ (f i).a.support) → x ∈ sw.support) ∧
      ∀ x, (∃ i, x ∈ (f i).b.support) ↔ x = w ∨ ∃ i, x ∈ (f i).a.support := by
  let I := ↥sw.base.endPairs
  let A := fun i : I => onPair sw.base i
  let B := fun i : I => onPair sw.aug i
  have ha : Separate A := fun _ _ _ h k => Subtype.ext (onPair_unique h k)
  have hb : Separate B := fun _ _ _ h k => Subtype.ext (onPair_unique h k)
  have hA (x) : (∃ i, A i x) ↔ x ∈ sw.support := by
    rw [covered sw.base]; simp [A,I]
  have hB (x) : (∃ i, B i x) ↔ x ∈ insert w sw.support := by
    rw [covered sw.aug, ← sw.same_ends]; simp [B,I]
  have pairs (i : I) : ∃ (u v : V) (a b : G.Walk u v), a.IsPath ∧ b.IsPath ∧
      (∀ z, z ∈ a.support ↔ A i z) ∧ (∀ z, z ∈ b.support ↔ B i z) := by
    rcases i with ⟨⟨u,v⟩,hi⟩
    obtain ⟨a,h,k⟩ := oriented sw.base u v hi
    obtain ⟨b,l,m⟩ := oriented sw.aug u v (sw.same_ends ▸ hi)
    exact ⟨u,v,a,b,h,l,k,m⟩
  choose u v a b pa pb ka kb using pairs
  let D := fun i => a i ≠ b i
  have eqv (i) (hi : ¬D i) (x) : A i x ↔ B i x := by
    rw [← ka, ← kb, show a i = b i from not_not.mp hi]
  choose f hf using fun i : Subtype D => trim (a i) (b i) (pa i) (pb i) i.property
  let L := fun (i : Subtype D) x => x ∈ (f i).a.support
  let R := fun (i : Subtype D) x => x ∈ (f i).b.support
  have hl : ∀ i x, L i x → A i.val x := fun i x h => (ka _ _).mp ((hf i).1 h)
  have hr : ∀ i x, R i x → B i.val x := fun i x h => (kb _ _).mp ((hf i).2.1 h)
  have rem (i : Subtype D) (x) : (A i.val x ∧ ¬ L i x) ↔ (B i.val x ∧ ¬ R i x) := by
    rw [← ka, ← kb]; exact (hf i).2.2 x
  refine ⟨D, f, fun i j x h k => Subtype.ext (ha (hl i x h) (hl j x k)),
    fun i j x h k => Subtype.ext (hb (hr i x h) (hr j x k)), ?_, ?_⟩
  · rintro x ⟨i,h⟩
    exact (hA x).mp ⟨_,hl i x h⟩
  intro x
  change (∃ i, R i x) ↔ x = w ∨ ∃ i, L i x
  by_cases hx : ∃ i, L i x
  · obtain ⟨i,hi⟩ := hx
    refine iff_of_true ?_ (.inr ⟨i,hi⟩)
    by_contra hn
    have hax : ∃ j, A j x := ⟨_,hl i x hi⟩
    exact (residual ha D R L (fun j z => (rem j z).symm)
      (fun j hj z => (eqv j hj z).symm) hl x hax hn).mp ⟨i,hi⟩
      ((hB x).mpr (mem_insert_of_mem ((hA x).mp hax)))
  · rw [or_iff_left hx]
    constructor
    · rintro ⟨i,hi⟩
      have bx : ∃ j, B j x := ⟨_,hr i x hi⟩
      exact (mem_insert.mp ((hB x).mp bx)).resolve_right fun h =>
        (residual hb D L R rem eqv hr x bx hx).mp ⟨i,hi⟩ ((hA x).mpr h)
    · rintro rfl
      exact (residual hb D L R rem eqv hr x ((hB x).mpr (mem_insert_self ..)) hx).mpr
        (fun h => sw.not_mem ((hA _).mp h))

private lemma restrictFork (S : Finset V) (f : Fork G)
    (ha : ∀ x ∈ f.a.support, x ∈ S) (hb : ∀ x ∈ f.b.support, x ∈ S) :
    ∃ r : Fork (induceFinset G S), (∀ x, x ∈ r.a.support ↔ x.val ∈ f.a.support) ∧
      (∀ x, x ∈ r.b.support ↔ x.val ∈ f.b.support) := by
  let m := (Embedding.induce (G := G) (S : Set V)).toHom
  let a := f.a.induce (S : Set V) ha
  let b := f.b.induce (S : Set V) hb
  have ma : a.map m = f.a := Walk.map_induce ..
  have mb : b.map m = f.b := Walk.map_induce ..
  have inj : Function.Injective m := Subtype.val_injective
  have pa : a.IsPath := (Walk.isPath_map_iff_of_injective inj).mp (by rw [ma]; exact f.pa)
  have pb : b.IsPath := (Walk.isPath_map_iff_of_injective inj).mp (by rw [mb]; exact f.pb)
  have first : a.snd ≠ b.snd := by
    intro h
    apply f.first
    refine (congrArg Walk.snd ma).symm.trans (Eq.trans ?_ (congrArg Walk.snd mb))
    change (a.map m).getVert 1 = (b.map m).getVert 1
    rw [Walk.getVert_map, Walk.getVert_map]
    exact congrArg m h
  have last : a.penultimate ≠ b.penultimate := by
    intro h
    apply f.last
    refine (congrArg Walk.penultimate ma).symm.trans (Eq.trans ?_ (congrArg Walk.penultimate mb))
    change (a.map m).penultimate = (b.map m).penultimate
    rw [← Walk.snd_reverse, ← Walk.snd_reverse, Walk.reverse_map, Walk.reverse_map]
    change (a.reverse.map m).getVert 1 = (b.reverse.map m).getVert 1
    rw [Walk.getVert_map, Walk.getVert_map]
    rw [← Walk.snd_reverse, ← Walk.snd_reverse] at h
    exact congrArg m h
  refine ⟨⟨_,_,a,b,pa,pb,first,last⟩, ?_, ?_⟩
  · intro x
    change x ∈ (f.a.induce (S : Set V) ha).support ↔ _
    rw [Walk.support_induce, List.mem_attachWith]
  · intro x
    change x ∈ (f.b.induce (S : Set V) hb).support ↔ _
    rw [Walk.support_induce, List.mem_attachWith]

/-! Componentwise counting. -/

private lemma girth_mono {W : Type*} {H : SimpleGraph W} (hg : HasGirthAtLeast G q)
    (m : H →g G) (hi : Function.Injective m) : HasGirthAtLeast H q := by
  intro v c hc
  simpa using hg _ (c.map m) (hc.map hi)

section Count
variable [Fintype V]

private lemma nbr (H : SimpleGraph V) (x y : V) : y ∈ openNbr H x ↔ H.Adj x y := by
  simp [openNbr]

private lemma degree_eq (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    deg H x = H.degree x := by
  rw [← card_neighborFinset_eq_degree, deg]
  congr 1
  ext; simp [nbr]

private lemma edges_eq (H : SimpleGraph V) [Fintype H.edgeSet] :
    edgeCount H = H.edgeFinset.card := by
  rw [edgeCount, Nat.card_eq_fintype_card, edgeFinset_card]

private lemma handshake (H : SimpleGraph V) : ∑ x, deg H x = 2 * edgeCount H := by
  simp_rw [degree_eq]
  rw [sum_degrees_eq_twice_card_edges, edges_eq]

private lemma component_degree (c : G.ConnectedComponent) (x : c.supp) :
    deg (G.induce c.supp) x = deg G x.val := by
  rw [degree_eq, degree_eq]
  exact degree_induce_of_neighborSet_subset (fun _ h => c.mem_supp_of_adj_mem_supp x.property h)

private lemma comp_sum (H : SimpleGraph V) (f : V → ℕ) :
    ∑ c : H.ConnectedComponent, ∑ x : c.supp, f x.val = ∑ x, f x := by
  refine Eq.trans ?_ (sum_fiberwise univ H.connectedComponentMk f)
  refine sum_congr rfl fun c _ => ?_
  exact (sum_subtype _ (fun x => by simp [ConnectedComponent.mem_supp_iff]) f).symm

private lemma comp_card (H : SimpleGraph V) :
    ∑ c : H.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
  simpa using comp_sum H (fun _ => 1)

private lemma forest_size (hf : G.IsAcyclic) :
    edgeCount G + numComponents G = Fintype.card V := by
  have localCount (c : G.ConnectedComponent) :
      (∑ x : c.supp, deg G x.val) + 2 = 2 * Fintype.card c.supp := by
    have ht : (G.induce c.supp).IsTree :=
      ⟨c.maximal_connected_induce_supp.1, hf.induce _⟩
    simp_rw [← component_degree, handshake, edges_eq]
    have := ht.card_edgeFinset
    omega
  have h := sum_congr (s₁ := univ) rfl (fun c _ => localCount c)
  rw [sum_add_distrib, comp_sum, handshake, ← mul_sum, comp_card, sum_const,
    card_univ, smul_eq_mul] at h
  rw [numComponents, Nat.card_eq_fintype_card]
  omega

private lemma comp_le {F H : SimpleGraph V} (h : F ≤ H) (hr : F.Reachable = H.Reachable) :
    numComponents F ≤ numComponents H := by
  apply Nat.card_le_card_of_injective (ConnectedComponent.map (Hom.ofLE h))
  intro a b
  induction a using ConnectedComponent.ind with
  | _ x =>
    induction b using ConnectedComponent.ind with
    | _ y =>
      change H.connectedComponentMk x = H.connectedComponentMk y → _
      rw [ConnectedComponent.eq, ConnectedComponent.eq, hr]
      exact id

private lemma large [Nonempty V] (hg : HasGirthAtLeast G q) (hd : ∀ x, 2 ≤ deg G x) :
    q ≤ Fintype.card V := by
  by_cases h : G.IsAcyclic
  · have hsum := sum_le_sum (s := univ) (fun x _ => hd x)
    rw [sum_const, card_univ, smul_eq_mul, handshake] at hsum
    have hc : 0 < numComponents G := Nat.card_pos
    have := forest_size h
    omega
  · unfold IsAcyclic at h
    push Not at h
    obtain ⟨v,c,hc⟩ := h
    exact (hg v c hc).trans (by simpa using hc.support_nodup.length_le_card)

omit [Fintype V] in
private lemma girth_induce (hg : HasGirthAtLeast G q) (S : Set V) :
    HasGirthAtLeast (G.induce S) q :=
  girth_mono hg (Embedding.induce S).toHom Subtype.val_injective

private lemma components (hg : HasGirthAtLeast G q) (hd : ∀ x, 2 ≤ deg G x) :
    (∀ c : G.ConnectedComponent, q ≤ Nat.card c.supp) ∧
      q * numComponents G ≤ Fintype.card V := by
  have each (c : G.ConnectedComponent) : q ≤ Fintype.card c.supp := by
    have := c.nonempty_supp.to_subtype
    exact large (girth_induce hg _) (fun x => by rw [component_degree]; exact hd _)
  refine ⟨fun c => by rw [Nat.card_eq_fintype_card]; exact each c, ?_⟩
  have h := sum_le_sum (s := univ) (fun c _ => each c)
  rw [sum_const, card_univ, smul_eq_mul, mul_comm, comp_card] at h
  rwa [numComponents, Nat.card_eq_fintype_card]

private lemma active_size (hg : HasGirthAtLeast G q) (w : V) (hw : 0 < deg G w)
    (hd : ∀ x, 0 < deg G x → 2 ≤ deg G x) :
    q ≤ #{x | 0 < deg G x} := by
  let S := {x | 0 < deg G x}
  have : Nonempty S := ⟨⟨w,hw⟩⟩
  have h := large (girth_induce hg S) (by
    intro x
    have hs : G.neighborSet x.val ⊆ S := by
      intro y hy
      exact card_pos.mpr ⟨_, (nbr _ _ _).mpr (show G.Adj x.val y from hy).symm⟩
    rw [degree_eq, degree_induce_of_neighborSet_subset hs, ← degree_eq]
    exact hd _ x.property)
  simpa [S, Set.toFinset_card] using h

variable {ι : Type*} {u v : ι → V}

private noncomputable def layer (p : ∀ i, G.Walk (u i) (v i)) : SimpleGraph V :=
  ⨆ i, (p i).toSubgraph.spanningCoe

omit [Fintype V] in
private lemma layer_adj {p : ∀ i, G.Walk (u i) (v i)} {x y} :
    (layer p).Adj x y ↔ ∃ i, (p i).toSubgraph.Adj x y := by
  simp only [layer, iSup_adj, Subgraph.spanningCoe_adj]

omit [Fintype V] in
private lemma layer_le (p : ∀ i, G.Walk (u i) (v i)) : layer p ≤ G := by
  intro x y h
  obtain ⟨i,hi⟩ := layer_adj.mp h
  exact hi.adj_sub

omit [Fintype V] in
private lemma layer_local {p : ∀ i, G.Walk (u i) (v i)}
    (hs : Separate (fun i x => x ∈ (p i).support))
    {i x} (hx : x ∈ (p i).support) (y : V) :
    (layer p).Adj x y ↔ y ∈ (p i).toSubgraph.neighborSet x := by
  rw [layer_adj, Subgraph.mem_neighborSet]
  refine ⟨?_, fun h => ⟨i,h⟩⟩
  rintro ⟨j,h⟩
  rwa [hs hx ((p j).mem_verts_toSubgraph.mp h.fst_mem)]

private lemma layer_internal {p : ∀ i, G.Walk (u i) (v i)}
    (hp : ∀ i, (p i).IsPath) (hsep : Separate (fun i x => x ∈ (p i).support))
    {x : V} (i : ι) (hx : x ∈ (p i).support) (hu : x ≠ u i) (hv : x ≠ v i) :
    deg (layer p) x = 2 := by
  have he : openNbr (layer p) x = ((p i).toSubgraph.neighborSet x).toFinset := by
    ext y
    rw [nbr, Set.mem_toFinset, layer_local hsep hx]
  rw [deg, he, Set.toFinset_card, Set.fintypeCard_eq_ncard]
  obtain ⟨n,rfl,hn⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  apply (hp i).ncard_neighborSet_toSubgraph_internal_eq_two
  · rintro rfl; exact hu (Walk.getVert_zero _)
  · exact lt_of_le_of_ne hn (fun h => hv (by rw [h, Walk.getVert_length]))

private lemma diff_count (A B : SimpleGraph V) (x : V) :
    deg ((A \ B) ⊔ (B \ A)) x + deg A x + deg B x = 2 * deg (A ⊔ B) x := by
  have hu (C D : SimpleGraph V) :
      openNbr (C ⊔ D) x = openNbr C x ∪ openNbr D x := by ext; simp [nbr]
  have hd (C D : SimpleGraph V) :
      openNbr (C \ D) x = openNbr C x \ openNbr D x := by ext; simp [nbr]
  unfold deg
  rw [hu,hu,hd,hd,card_union_of_disjoint (by
    rw [Finset.disjoint_left]; simp only [mem_sdiff]; intro; tauto)]
  have h := card_union_add_card_inter (openNbr A x) (openNbr B x)
  have k := card_sdiff_add_card_inter (openNbr A x) (openNbr B x)
  have l := card_sdiff_add_card_inter (openNbr B x) (openNbr A x)
  rw [inter_comm] at l
  omega

private lemma diverge {A B : SimpleGraph V} {x a b : V}
    (ha : ∀ y, A.Adj x y ↔ y ∈ ({a} : Set V))
    (hb : ∀ y, B.Adj x y ↔ y ∈ ({b} : Set V)) (hne : a ≠ b) :
    2 ≤ deg ((A \ B) ⊔ (B \ A)) x := by
  apply one_lt_card.mpr
  refine ⟨a,?_,b,?_,hne⟩ <;> simp [nbr,ha,hb,hne,hne.symm]

private lemma mono_deg {A B : SimpleGraph V} (h : A ≤ B) (x : V) : deg A x ≤ deg B x :=
  card_le_card fun _ hy => (nbr _ _ _).mpr (h ((nbr _ _ _).mp hy))

private lemma endpoint_degree (f : ι → Fork G)
    (ha : Separate (fun i x => x ∈ (f i).a.support))
    (hb : Separate (fun i x => x ∈ (f i).b.support)) (x : V)
    (he : ∃ i, x = (f i).u ∨ x = (f i).v) :
    let A := layer fun i => (f i).a
    let B := layer fun i => (f i).b
    2 ≤ deg ((A \ B) ⊔ (B \ A)) x := by
  intro A B
  obtain ⟨i,rfl | rfl⟩ := he
  · exact diverge (fun y => (layer_local ha (f i).a.start_mem_support y).trans (by
      rw [(f i).pa.neighborSet_toSubgraph_startpoint (mt (f i).pa.nil_iff_eq.mp (f i).ne)]))
      (fun y => (layer_local hb (f i).b.start_mem_support y).trans (by
      rw [(f i).pb.neighborSet_toSubgraph_startpoint (mt (f i).pb.nil_iff_eq.mp (f i).ne)]))
      (f i).first
  · exact diverge (fun y => (layer_local ha (f i).a.end_mem_support y).trans (by
      rw [(f i).pa.neighborSet_toSubgraph_endpoint (mt (f i).pa.nil_iff_eq.mp (f i).ne)]))
      (fun y => (layer_local hb (f i).b.end_mem_support y).trans (by
      rw [(f i).pb.neighborSet_toSubgraph_endpoint (mt (f i).pb.nil_iff_eq.mp (f i).ne)]))
      (f i).last

private lemma vertex_counts (f : ι → Fork G)
    (ha : Separate (fun i x => x ∈ (f i).a.support))
    (hb : Separate (fun i x => x ∈ (f i).b.support)) (w : V)
    (ca : ∀ x, (∃ i, x ∈ (f i).a.support) ↔ x ≠ w)
    (cb : ∀ x, ∃ i, x ∈ (f i).b.support) (x : V) :
    let A := layer fun i => (f i).a
    let B := layer fun i => (f i).b
    let D := (A \ B) ⊔ (B \ A)
    2 ≤ deg (A ⊔ B) x ∧ (0 < deg D x → 2 ≤ deg D x) ∧
    (x = w → 0 < deg D x) ∧
    (0 < deg D x → x = w ∨ (∃ i, x = (f i).u ∨ x = (f i).v) ∨ 3 ≤ deg (A ⊔ B) x) := by
  intro A B D
  have hle : D ≤ A ⊔ B := sup_le (sdiff_le.trans le_sup_left) (sdiff_le.trans le_sup_right)
  by_cases he : ∃ i, x = (f i).u ∨ x = (f i).v
  · have hD : 2 ≤ deg D x := endpoint_degree f ha hb x he
    exact ⟨hD.trans (mono_deg hle x),fun _ => hD,fun _ => by omega,fun _ => .inr (.inl he)⟩
  obtain ⟨i,hi⟩ := cb x
  have hB : deg B x = 2 := layer_internal (fun i => (f i).pb) hb i hi
    (fun h => he ⟨i,.inl h⟩) (fun h => he ⟨i,.inr h⟩)
  have hu : 2 ≤ deg (A ⊔ B) x := hB ▸ mono_deg (show B ≤ A ⊔ B from le_sup_right) x
  have hd : deg D x + deg A x + deg B x = 2 * deg (A ⊔ B) x := diff_count A B x
  by_cases hw : x = w
  · have hA : deg A x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨j,hj⟩ := layer_adj.mp ((nbr _ _ _).mp hy)
      exact (ca x).mp ⟨j, (f j).a.mem_verts_toSubgraph.mp hj.fst_mem⟩ hw
    exact ⟨hu,by omega,by omega,fun _ => .inl hw⟩
  · obtain ⟨j,hj⟩ := (ca x).mpr hw
    have hA : deg A x = 2 := layer_internal (fun i => (f i).pa) ha j hj
      (fun h => he ⟨j,.inl h⟩) (fun h => he ⟨j,.inr h⟩)
    exact ⟨hu,by omega,fun h => (hw h).elim,fun _ => .inr (.inr (by omega))⟩

omit [Fintype V] in
private lemma edge_unique {p : ∀ i, G.Walk (u i) (v i)}
    (hs : Separate (fun i x => x ∈ (p i).support)) {i j : ι} {e : Sym2 V}
    (h : e ∈ (p i).edges) (k : e ∈ (p j).edges) : i = j := by
  obtain ⟨x,y⟩ := e
  exact hs ((p i).mem_verts_toSubgraph.mp (Walk.adj_toSubgraph_iff_mem_edges.mpr h).fst_mem)
    ((p j).mem_verts_toSubgraph.mp (Walk.adj_toSubgraph_iff_mem_edges.mpr k).fst_mem)

private lemma off_endpoints {x y z : V} {p : G.Walk x y} (hp : p.IsPath)
    (hx : z ≠ x) (hy : z ≠ y) :
    deg (layer (fun _ : Unit => p)) z = 0 ∨ deg (layer (fun _ : Unit => p)) z = 2 := by
  by_cases hz : z ∈ p.support
  · exact .inr (layer_internal (fun _ => hp) (fun _ _ _ _ _ => rfl) () hz hx hy)
  left
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨_,h⟩ := layer_adj.mp ((nbr _ _ _).mp ht)
  exact hz (p.mem_verts_toSubgraph.mp h.fst_mem)

-- The nonempty symmetric difference of a pair cannot lie in a forest.
private lemma missing (r : Fork G) {F : SimpleGraph V} (hf : F.IsAcyclic) :
    ∃ e, ((e ∈ r.a.edges ∧ e ∉ r.b.edges) ∨ (e ∈ r.b.edges ∧ e ∉ r.a.edges)) ∧
      e ∉ F.edgeSet := by
  let A := layer (fun _ : Unit => r.a)
  let B := layer (fun _ : Unit => r.b)
  let D := (A \ B) ⊔ (B \ A)
  have hend (x : V) (hx : x = r.u ∨ x = r.v) : 2 ≤ deg D x :=
    endpoint_degree (fun _ : Unit => r) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) x ⟨(),hx⟩
  have hd (x) (h : 0 < deg D x) : 2 ≤ deg D x := by
    by_cases hx : x = r.u ∨ x = r.v
    · exact hend _ hx
    have ha : deg A x = 0 ∨ deg A x = 2 := off_endpoints r.pa (not_or.mp hx).1 (not_or.mp hx).2
    have hb : deg B x = 0 ∨ deg B x = 2 := off_endpoints r.pb (not_or.mp hx).1 (not_or.mp hx).2
    have he : deg D x + deg A x + deg B x = 2 * deg (A ⊔ B) x := diff_count A B x
    omega
  by_contra! h
  have hsub : D ≤ F := by
    intro x y hxy
    apply h s(x,y)
    simpa only [D,A,B,sup_adj,sdiff_adj,layer_adj,Walk.adj_toSubgraph_iff_mem_edges,
      exists_const] using hxy
  have hg : HasGirthAtLeast D (Fintype.card V + 1) :=
    fun _ c hc => (hf.anti hsub c hc).elim
  have hsize := active_size hg r.u (by have := hend r.u (.inl rfl); omega) hd
  exact Nat.not_succ_le_self _ (hsize.trans (card_le_univ _))

variable [Fintype ι]

-- Tag each chosen edge by the side of its pair. Disjointness makes the tag
-- and edge together determine the pair, giving P ≤ 2(e - v + c).
private lemma pair_bound (f : ι → Fork G)
    (ha : Separate (fun i x => x ∈ (f i).a.support))
    (hb : Separate (fun i x => x ∈ (f i).b.support)) :
    let H := layer (fun i => (f i).a) ⊔ layer (fun i => (f i).b)
    Fintype.card ι + 2 * Fintype.card V ≤ 2 * (edgeCount H + numComponents H) := by
  intro H
  obtain ⟨F,hF,hf,hr⟩ := H.exists_isAcyclic_reachable_eq_le
  let T := H.edgeFinset \ F.edgeFinset
  have pick (i : ι) : ∃ t : T × Bool,
      (t.2 = true → t.1.val ∈ (f i).a.edges) ∧ (t.2 = false → t.1.val ∈ (f i).b.edges) := by
    obtain ⟨e,hd,k⟩ := missing (f i) hf
    have h := hd.imp And.left And.left
    have ht : e ∈ T := by
      refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr ?_,fun l => k (mem_edgeFinset.mp l)⟩
      obtain ⟨x,y⟩ := e
      apply (sup_adj ..).mpr
      exact h.imp (fun l => layer_adj.mpr ⟨i,Walk.adj_toSubgraph_iff_mem_edges.mpr l⟩)
        (fun l => layer_adj.mpr ⟨i,Walk.adj_toSubgraph_iff_mem_edges.mpr l⟩)
    rcases h with h | h
    · exact ⟨(⟨e,ht⟩,true),fun _ => h, by simp⟩
    · exact ⟨(⟨e,ht⟩,false),by simp,fun _ => h⟩
  choose t ht using pick
  have inj : Function.Injective t := by
    intro i j h
    have hi := ht i
    rw [h] at hi
    cases k : (t j).2 with
    | true => exact edge_unique ha (hi.1 k) ((ht j).1 k)
    | false => exact edge_unique hb (hi.2 k) ((ht j).2 k)
  have bound := Fintype.card_le_of_injective t inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at bound
  have hsub := edgeFinset_mono hF
  have hcard : T.card + edgeCount F = edgeCount H := by
    rw [edges_eq,edges_eq]; exact card_sdiff_add_card_eq_card hsub
  have := forest_size hf
  have := comp_le hF hr
  omega

private lemma branch_bound (H : SimpleGraph V) (hd : ∀ x, 2 ≤ deg H x) :
    #{x | 3 ≤ deg H x} + 2 * Fintype.card V ≤ 2 * edgeCount H := by
  have h := sum_le_sum (s := univ) (g := deg H)
    (f := fun x => (if 3 ≤ deg H x then 1 else 0) + 2)
    (fun x _ => by have := hd x; split <;> omega)
  rw [handshake, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm (Fintype.card V)] at h
  exact h

private lemma union_rank (hg : HasGirthAtLeast G q) (f : ι → Fork G)
    (ha : Separate (fun i x => x ∈ (f i).a.support))
    (hb : Separate (fun i x => x ∈ (f i).b.support)) (w : V)
    (ca : ∀ x, (∃ i, x ∈ (f i).a.support) ↔ x ≠ w)
    (cb : ∀ x, ∃ i, x ∈ (f i).b.support) :
    ∃ H ≤ G, (∀ x, 2 ≤ deg H x) ∧
      q + 6 * Fintype.card V ≤ 6 * (edgeCount H + numComponents H) + 1 := by
  let A := layer fun i => (f i).a
  let B := layer fun i => (f i).b
  let H := A ⊔ B
  let D := (A \ B) ⊔ (B \ A)
  have sub : H ≤ G := sup_le (layer_le _) (layer_le _)
  have ds : D ≤ H := sup_le (sdiff_le.trans le_sup_left) (sdiff_le.trans le_sup_right)
  have hd := vertex_counts f ha hb w ca cb
  have hmin : ∀ x, 2 ≤ deg H x := fun x => (hd x).1
  refine ⟨H,sub,hmin,?_⟩
  have hq := active_size (girth_mono hg (Hom.ofLE (ds.trans sub)) Function.injective_id)
    w ((hd w).2.2.1 rfl) (fun x => (hd x).2.1)
  let E := univ.image (fun i => (f i).u) ∪ univ.image (fun i => (f i).v)
  let U := univ.filter fun x => 3 ≤ deg H x
  have he : E.card ≤ Fintype.card ι + Fintype.card ι := by
    apply (card_union_le _ _).trans
    rw [← card_univ]
    exact add_le_add card_image_le card_image_le
  have hinc : (univ.filter fun x => 0 < deg D x) ⊆ insert w (E ∪ U) := by
    intro x hx
    rcases (hd x).2.2.2 (mem_filter.mp hx).2 with rfl | ⟨i,h | h⟩ | h
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨i,mem_univ _,h.symm⟩)))
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨i,mem_univ _,h.symm⟩)))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  -- The active vertices of the total difference contain a long cycle.
  -- Off the pair ends and w they contribute to the excess degree.
  have hcycle : q ≤ E.card + U.card + 1 :=
    hq.trans ((card_le_card hinc).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) 1)))
  have hp : Fintype.card ι + 2 * Fintype.card V ≤ 2 * (edgeCount H + numComponents H) :=
    pair_bound f ha hb
  have hu : U.card + 2 * Fintype.card V ≤ 2 * edgeCount H := branch_bound H hmin
  omega

/-- The trimmed simple union of a switch, with component and cycle rank bounds. -/
theorem trimmed_union_of_switch [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (_hq : 16 ≤ q) (hg : HasGirthAtLeast G q) (w : V) (sw : Switch G w) :
    ∃ S : Finset V, w ∈ S ∧ S ⊆ insert w sw.support ∧
      ∃ H : SimpleGraph ↥S, H ≤ induceFinset G S ∧ HasGirthAtLeast H q ∧
        (∀ x, 2 ≤ deg H x) ∧ (∀ c : H.ConnectedComponent, q ≤ Nat.card c.supp) ∧
        q * numComponents H ≤ S.card ∧
        ((q : ℝ) - 1) / 6 ≤ (edgeCount H : ℝ) - S.card + numComponents H := by
  obtain ⟨D,f,ha,hb,hs,hb'⟩ := matched sw
  let S := univ.filter fun x => ∃ i, x ∈ (f i).b.support
  have key (x : V) : x ∈ S ↔ x = w ∨ ∃ i, x ∈ (f i).a.support :=
    (mem_filter_univ _).trans (hb' x)
  have hw := (key w).mpr (.inl rfl)
  refine ⟨S,hw,fun x hx => mem_insert.mpr (((key x).mp hx).imp_right (hs x)), ?_⟩
  choose r ra rb using fun i => restrictFork S (f i)
    (fun x h => (key x).mpr (.inr ⟨i,h⟩))
    (fun x h => mem_filter.mpr ⟨mem_univ _,i,h⟩)
  have hgi : HasGirthAtLeast (induceFinset G S) q := girth_induce hg _
  have ca (x : ↥S) : (∃ i, x ∈ (r i).a.support) ↔ x ≠ ⟨w,hw⟩ := by
    simp_rw [ra]
    constructor
    · rintro h rfl
      exact sw.not_mem (hs _ h)
    · intro h
      exact ((key _).mp x.property).resolve_left (fun e => h (Subtype.ext e))
  have cb (x : ↥S) : ∃ i, x ∈ (r i).b.support := by
    simp_rw [rb]; exact (mem_filter.mp x.property).2
  obtain ⟨H,hle,hd,hr⟩ := union_rank hgi r
    (fun i j x h k => ha ((ra i x).mp h) ((ra j x).mp k))
    (fun i j x h k => hb ((rb i x).mp h) ((rb j x).mp k)) ⟨w,hw⟩ ca cb
  have hh := girth_mono hgi (Hom.ofLE hle) Function.injective_id
  obtain ⟨hc,hc'⟩ := components hh hd
  rw [Fintype.card_coe] at hr hc'
  refine ⟨H,hle,hh,hd,hc,hc',?_⟩
  have he : (q : ℝ) + 6 * S.card ≤ 6 * ((edgeCount H : ℝ) + numComponents H) + 1 := by
    exact_mod_cast hr
  linarith

end Count

/-! Jensen's inequalities for degrees and for a uniform choice among branches. -/

/-- Convexity needed when passing from the degree-biased law to the mean degree. -/
theorem convexOn_degree_log :
    ConvexOn ℝ (Set.Ici 2) (fun d : ℝ => d * Real.log (d - 1)) := by
  let f := fun d : ℝ => d * Real.log (d - 1)
  let g := fun d : ℝ => Real.log (d - 1) + d / (d - 1)
  have df (x : ℝ) (hx : 1 < x) : HasDerivAt f (g x) x := by
    have l : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const _
    simpa [f,g,div_eq_mul_inv] using (hasDerivAt_id' x).fun_mul
      (l.log (sub_ne_zero.mpr hx.ne'))
  have dg (x : ℝ) (hx : 1 < x) : HasDerivAt (deriv f) ((x - 2) / (x - 1)^2) x := by
    have l : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const _
    have h : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne'
    have k : HasDerivAt g ((x - 2) / (x - 1)^2) x := by
      have he : (x - 2) / (x - 1)^2 = 1 / (x - 1) + (1 * (x - 1) - x * 1) / (x - 1)^2 := by
        field_simp
        ring
      rw [he]
      exact (l.log h).add ((hasDerivAt_id' x).div l h)
    exact k.congr_of_eventuallyEq ((lt_mem_nhds hx).mono (fun y hy => (df y hy).deriv))
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
  · exact fun x hx => (df x (lt_of_lt_of_le (by norm_num) hx)).differentiableAt.differentiableWithinAt
  · exact fun x hx => (dg x (lt_of_lt_of_le (by norm_num) hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv f) x
    rw [(dg x (lt_of_lt_of_le (by norm_num) hx)).deriv]
    exact div_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)

-- Conditional entropies E i are bounded by the logs of the disjoint
-- branch sizes N i. Jensen adds the entropy of the branch choice.
private lemma uniform_log {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (E : α → ℝ) (N : α → ℕ) (hn : ∀ i ∈ s, 0 < N i)
    (he : ∀ i ∈ s, E i ≤ Real.log (N i)) :
    Real.log s.card + (∑ i ∈ s, E i) / s.card ≤ Real.log (∑ i ∈ s, N i : ℕ) := by
  have h : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have k : 0 < ∑ i ∈ s, (N i : ℝ) := sum_pos (fun i hi => by exact_mod_cast hn i hi) hs
  have j := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s)
    (w := fun _ => (s.card : ℝ)⁻¹) (p := fun i => (N i : ℝ))
    (fun _ _ => by positivity) (by simp [h.ne'])
    (fun i hi => show (0 : ℝ) < N i by exact_mod_cast hn i hi)
  simp only [smul_eq_mul, ← mul_sum] at j
  rw [inv_mul_eq_div, inv_mul_eq_div, Real.log_div k.ne' h.ne'] at j
  rw [Nat.cast_sum, add_comm, ← le_sub_iff_add_le]
  exact le_trans (div_le_div_of_nonneg_right (sum_le_sum he) h.le) j

/-! Short walks, their ordered endpoints and conditional Shannon entropy. -/

private lemma prepend {x y z : V} (hg : HasGirthAtLeast G q) (h : G.Adj x y)
    {p : G.Walk y z} (hp : p.IsPath) (hn : p.snd ≠ x) (hl : p.length + 1 < q) :
    (p.cons h).IsPath := by
  apply hp.cons
  intro hx
  have hc : ((p.takeUntil x hx).cons h).IsCycle := by
    apply (Walk.cons_isCycle_iff ..).mpr
    refine ⟨hp.takeUntil hx,fun he => hn ?_⟩
    apply hp.snd_of_toSubgraph_adj
    rw [Walk.adj_toSubgraph_iff_mem_edges, Sym2.eq_swap]
    exact p.edges_takeUntil_subset_edges hx he
  have hq := hg _ _ hc
  rw [Walk.length_cons] at hq
  have := p.length_takeUntil_le_length hx
  omega

section WalkEntropy
variable [Fintype V]

private noncomputable def choices (G : SimpleGraph V) (x y : V) :=
  (openNbr G y).erase x

private lemma choice_card {x y : V} (h : G.Adj x y) :
    (choices G x y).card = deg G y - 1 :=
  card_erase_of_mem ((nbr _ _ _).mpr h.symm)

private noncomputable def ends (G : SimpleGraph V) : ℕ → V → V → Finset V
  | 0, _, y => {y}
  | n+1, x, y => (choices G x y).biUnion (ends G n y)

-- Entropy of the remaining n steps conditional on the current dart (x,y).
private noncomputable def entropy (G : SimpleGraph V) : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | n+1, x, y => Real.log (choices G x y).card +
      (∑ z ∈ choices G x y, entropy G n y z) / (choices G x y).card

private lemma witness (hg : HasGirthAtLeast G q) (n : ℕ) (hl : n+1 < q)
    {x y z : V} (h : G.Adj x y) (hz : z ∈ ends G n x y) :
    ∃ p : G.Walk x z, p.IsPath ∧ p.length = n+1 ∧ p.snd = y := by
  induction n generalizing x y with
  | zero =>
    simp only [ends, mem_singleton] at hz
    subst z
    exact ⟨h.toWalk,Walk.IsPath.of_adj h,rfl,rfl⟩
  | succ n ih =>
    rw [ends] at hz
    obtain ⟨t,ht,htz⟩ := mem_biUnion.mp hz
    obtain ⟨hne,hy⟩ := mem_erase.mp ht
    obtain ⟨p,hp,hpl,hpt⟩ := ih (by omega) ((nbr _ _ _).mp hy) htz
    exact ⟨p.cons h,prepend hg h hp (hpt ▸ hne) (by omega),by simp [hpl],Walk.snd_cons ..⟩

private lemma unique_next (hg : HasGirthAtLeast G q) {n : ℕ} (hl : 2*(n+1) < q)
    {x y u z : V} (h : G.Adj x y) (k : G.Adj x u)
    (hy : z ∈ ends G n x y) (hu : z ∈ ends G n x u) : y = u := by
  obtain ⟨p,hp,lp,ep⟩ := witness hg n (by omega) h hy
  obtain ⟨r,hr,lr,er⟩ := witness hg n (by omega) k hu
  by_cases he : p = r
  · exact ep.symm.trans ((congrArg Walk.snd he).trans er)
  obtain ⟨v,_,_,c,hc,hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hr he
  have := hg v c hc
  omega

private lemma conditional_bound (hg : HasGirthAtLeast G q) (hd : ∀ x, 2 ≤ deg G x)
    (n : ℕ) (hl : 2*(n+1) < q) {x y : V} (h : G.Adj x y) :
    0 < (ends G n x y).card ∧ entropy G n x y ≤ Real.log (ends G n x y).card := by
  induction n generalizing x y with
  | zero => simp [ends, entropy]
  | succ n ih =>
    have hs : (choices G x y).Nonempty := by
      rw [← card_pos, choice_card h]; have := hd y; omega
    have step (u) (hu : u ∈ choices G x y) :=
      ih (by omega) ((nbr _ _ _).mp (mem_erase.mp hu).2)
    have dis : (↑(choices G x y) : Set V).PairwiseDisjoint (ends G n y) := by
      intro i hi j hj hij
      exact Finset.disjoint_left.mpr fun _ a b => hij (unique_next hg (by omega)
        ((nbr _ _ _).mp (mem_erase.mp hi).2) ((nbr _ _ _).mp (mem_erase.mp hj).2) a b)
    rw [ends, card_biUnion dis, entropy]
    exact ⟨sum_pos (fun u hu => (step u hu).1) hs,
      uniform_log _ hs _ _ (fun u hu => (step u hu).1) (fun u hu => (step u hu).2)⟩

private noncomputable def arcs (G : SimpleGraph V) : Finset (V × V) :=
  (univ ×ˢ univ).filter fun d => G.Adj d.1 d.2

private lemma arc_mem {d : V × V} : d ∈ arcs G ↔ G.Adj d.1 d.2 := by
  simp [arcs]

private lemma arc_card (G : SimpleGraph V) : (arcs G).card = 2 * edgeCount G := by
  rw [edges_eq, two_mul_card_edgeFinset]
  congr 1

private lemma sum_arcs (G : SimpleGraph V) (F : V → V → ℝ) :
    ∑ d ∈ arcs G, F d.1 d.2 = ∑ x, ∑ y ∈ openNbr G x, F x y := by
  simp only [arcs, sum_filter, sum_product, openNbr]

private lemma sum_arcs_rev (G : SimpleGraph V) (F : V → V → ℝ) :
    ∑ d ∈ arcs G, F d.1 d.2 = ∑ y, ∑ x ∈ openNbr G y, F x y := by
  rw [sum_arcs, show (∑ x, ∑ y ∈ openNbr G x, F x y) =
      ∑ x, ∑ y, if G.Adj x y then F x y else 0 from by simp [openNbr,sum_filter], sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [openNbr, sum_filter]
  exact sum_congr rfl fun x _ => by rw [adj_comm]

private lemma ordered_bound (hg : HasGirthAtLeast G q) (hd : ∀ x, 2 ≤ deg G x)
    (n : ℕ) (hl : 2*(n+1) < q) (hn : (arcs G).Nonempty) :
    Real.log (arcs G).card + (∑ d ∈ arcs G, entropy G n d.1 d.2) / (arcs G).card ≤
      2 * Real.log (Fintype.card V) := by
  let T := fun d : V × V => (ends G n d.1 d.2).image fun z => (d.1,z)
  have ht (d : V × V) : (T d).card = (ends G n d.1 d.2).card :=
    card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)
  have hdis : (↑(arcs G) : Set (V × V)).PairwiseDisjoint T := by
    rintro ⟨x,y⟩ h ⟨u,v⟩ k ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨b,hb,e⟩ := mem_image.mp hq
    change (u,b) = (x,a) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ne (Prod.ext rfl (unique_next hg hl (arc_mem.mp h) (arc_mem.mp k) ha hb))
  have hh (d) (h : d ∈ arcs G) := conditional_bound hg hd n hl (arc_mem.mp h)
  have hpos : 0 < ∑ d ∈ arcs G, (T d).card :=
    sum_pos (fun d h => by rw [ht]; exact (hh d h).1) hn
  have hu := uniform_log _ hn (fun d => entropy G n d.1 d.2) (fun d => (T d).card)
    (fun d h => by rw [ht]; exact (hh d h).1)
    (fun d h => by rw [ht]; exact (hh d h).2)
  have hcard : (∑ d ∈ arcs G, (T d).card) ≤ Fintype.card V ^ 2 := by
    rw [← card_biUnion hdis, pow_two, ← Fintype.card_prod]
    exact card_le_univ _
  apply hu.trans
  rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)

-- Each outgoing dart has exactly deg(y) - 1 possible predecessors, all with
-- the same transition weight. Test against an arbitrary function of a dart.
private lemma stationary (hd : ∀ x, 2 ≤ deg G x) (F : V → V → ℝ) :
    (∑ d ∈ arcs G, (∑ z ∈ choices G d.1 d.2, F d.2 z) / (choices G d.1 d.2).card) =
      ∑ d ∈ arcs G, F d.1 d.2 := by
  rw [sum_arcs_rev G (fun x y => (∑ z ∈ choices G x y, F y z) / (choices G x y).card),
    sum_arcs G F]
  refine sum_congr rfl fun y _ => ?_
  let S := ∑ z ∈ openNbr G y, F y z
  have h : (1 : ℝ) < deg G y := by exact_mod_cast (hd y : 1 < deg G y)
  have e (x) (hx : x ∈ openNbr G y) :
      (∑ z ∈ choices G x y, F y z) / (choices G x y).card =
      (S - F y x) * ((deg G y : ℝ) - 1)⁻¹ := by
    rw [choice_card ((nbr _ _ _).mp hx).symm, choices, sum_erase_eq_sub hx,
      Nat.cast_sub (by have := hd y; omega), Nat.cast_one, div_eq_mul_inv]
  rw [sum_congr rfl e, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  change ((deg G y : ℝ) * S - S) * _ = S
  rw [← sub_one_mul, mul_comm _ S, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h.ne'), mul_one]

private lemma entropy_sum (hd : ∀ x, 2 ≤ deg G x) (n : ℕ) :
    ∑ d ∈ arcs G, entropy G n d.1 d.2 =
      (n : ℝ) * ∑ y, (deg G y : ℝ) * Real.log (deg G y - 1 : ℝ) := by
  induction n with
  | zero => simp [entropy]
  | succ n ih =>
    simp only [entropy, sum_add_distrib, stationary hd (entropy G n), ih, Nat.cast_succ]
    have e : ∑ d ∈ arcs G, Real.log (choices G d.1 d.2).card =
        ∑ y, (deg G y : ℝ) * Real.log (deg G y - 1 : ℝ) := by
      rw [sum_arcs_rev G (fun x y => Real.log (choices G x y).card)]
      refine sum_congr rfl fun y _ => ?_
      calc
        _ = ∑ _x ∈ openNbr G y, Real.log (deg G y - 1 : ℝ) := by
          refine sum_congr rfl fun x hx => ?_
          rw [choice_card ((nbr _ _ _).mp hx).symm,
            Nat.cast_sub (by have := hd y; omega), Nat.cast_one]
        _ = _ := by rw [sum_const,nsmul_eq_mul,deg]
    rw [e]
    ring

private lemma degree_jensen (hd : ∀ x, 2 ≤ deg G x) (hv : 0 < (Fintype.card V : ℝ))
    (hm : 0 < (2 : ℝ) * edgeCount G) :
    Real.log (2 * (edgeCount G : ℝ) / Fintype.card V - 1) ≤
      (∑ y, (deg G y : ℝ) * Real.log (deg G y - 1 : ℝ)) / (2 * edgeCount G) := by
  have h := convexOn_degree_log.map_sum_le (t := univ)
    (w := fun _ => (Fintype.card V : ℝ)⁻¹) (p := fun x => (deg G x : ℝ))
    (fun _ _ => by positivity) (by simp [hv.ne'])
    (fun x _ => show (2 : ℝ) ≤ deg G x by exact_mod_cast hd x)
  have hs : ∑ x, (deg G x : ℝ) = 2 * (edgeCount G : ℝ) := by exact_mod_cast handshake G
  simp only [smul_eq_mul, ← mul_sum, hs] at h
  rw [inv_mul_eq_div, inv_mul_eq_div] at h
  rw [le_div_iff₀ hm, mul_comm]
  rw [div_mul_eq_mul_div] at h
  exact (div_le_div_iff_of_pos_right hv).mp h

/-- The entropy bound for a uniform initial dart and uniform forward choices. -/
theorem nb_walk_entropy_bound (H : SimpleGraph V) (q : ℕ) (hq : 16 ≤ q)
    (hg : HasGirthAtLeast H q) (hv : 2 ≤ Fintype.card V) (hd : ∀ x, 2 ≤ deg H x) :
    (((q - 1) / 2 - 1 : ℕ) : ℝ) * Real.log (2 * (edgeCount H : ℝ) / Fintype.card V - 1) ≤
      2 * Real.log (Fintype.card V) := by
  let n := (q - 1) / 2 - 1
  have h := sum_le_sum (s := univ) (fun x _ => hd x)
  rw [sum_const, card_univ, smul_eq_mul, handshake] at h
  have hm : 0 < 2 * edgeCount H := by omega
  have hv' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hm' : 0 < (2 : ℝ) * edgeCount H := by exact_mod_cast hm
  have hh := ordered_bound hg hd n (by unfold n; omega) (by rw [← card_pos,arc_card]; exact hm)
  rw [entropy_sum hd, arc_card, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] at hh
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ 2 * edgeCount H by exact_mod_cast hm)
  exact (mul_le_mul_of_nonneg_left (degree_jensen hd hv' hm') (Nat.cast_nonneg n)).trans
    ((le_add_of_nonneg_left hn).trans hh)

end WalkEntropy

/-! Explicit constants. -/

private lemma log_step {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have h : 0 < 1 + u := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos h)
  rw [le_sub_comm, ← one_div, div_le_iff₀ h]
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]

private lemma entropy_arithmetic {q v e c n : ℝ}
    (hq : 16 ≤ q) (hv : q ≤ v) (hc : q * c ≤ v) (hn : 0 ≤ n)
    (hr : (q - 1) / 6 ≤ e - v + c)
    (hh : n * Real.log (2 * e / v - 1) ≤ 2 * Real.log v) :
    min (q * (q - 1) / 12) (n * (q - 1) / (48 * Real.log q)) ≤ v := by
  have hq' : 0 < q := by linarith
  have hv' : 0 < v := by linarith
  have hlog := Real.log_pos (show 1 < q by linarith)
  by_cases h : (q - 1) / 12 ≤ c
  · exact min_le_of_left_le (by nlinarith [mul_le_mul_of_nonneg_left h hq'.le])
  by_cases hbig : q ^ 2 ≤ v
  · exact min_le_of_left_le (by nlinarith)
  apply min_le_of_right_le
  let u := (q - 1) / (6 * v)
  have h₀ : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have h₁ : u ≤ 1 := (div_le_iff₀ (by positivity : 0 < 6 * v)).mpr (by linarith)
  have h₂ : 1 + u ≤ 2 * e / v - 1 := by
    unfold u
    field_simp
    linarith
  have h₃ : 2 * Real.log v ≤ 4 * Real.log q := by
    have := Real.log_le_log hv' (le_of_not_ge hbig)
    rw [Real.log_pow] at this
    norm_num at this
    linarith
  have h₄ : n * (u / 2) ≤ 4 * Real.log q :=
    (mul_le_mul_of_nonneg_left ((log_step h₀ h₁).trans
      (Real.log_le_log (by linarith) h₂)) hn).trans (hh.trans h₃)
  unfold u at h₄
  field_simp at h₄ ⊢
  linarith

-- Retain the bound v ≥ q when subtracting the extra vertex w.
private lemma clean_arithmetic {q v n : ℝ} (hq : 16 ≤ q) (hv : q ≤ v) (hn : q ≤ 3 * n)
    (hm : min (q * (q - 1) / 12) (n * (q - 1) / (48 * Real.log q)) ≤ v) :
    q ^ 2 / (200 * Real.log q) ≤ v - 1 := by
  have hq' : 0 < q := by linarith
  have hl : 1 / 2 ≤ Real.log q :=
    (log_step (u := 1) (by norm_num) le_rfl).trans (Real.log_le_log (by norm_num) (by linarith))
  have hp : 0 < Real.log q := by linarith
  have hk : q ^ 2 / (200 * Real.log q) ≤
      9 / 10 * min (q * (q - 1) / 12) (n * (q - 1) / (48 * Real.log q)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    apply le_min
    · have h : 0 ≤ q * (q - 1) := mul_nonneg hq'.le (by linarith)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hl h]
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ q - 1 by linarith)]
  exact hk.trans (by linarith)

/-- The two alternatives of the cycle rank argument, and the uniform constant. -/
private lemma switch_bounds [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : ℕ)
    (hq : 16 ≤ q) (hg : HasGirthAtLeast G q) (w : V) (sw : Switch G w) :
    min ((q : ℝ) * (q - 1) / 12 - 1)
      ((((q - 1) / 2 - 1 : ℕ) : ℝ) * (q - 1) / (48 * Real.log q) - 1) ≤ sw.support.card ∧
    (q : ℝ) ^ 2 / (200 * Real.log q) ≤ sw.support.card := by
  obtain ⟨S,hw,hsub,H,_,hh,hd,_,hc,hr⟩ := trimmed_union_of_switch G q hq hg w sw
  have : Nonempty ↥S := ⟨⟨w,hw⟩⟩
  have hv := large hh hd
  have hb := nb_walk_entropy_bound H q hq hh (by omega) hd
  rw [Fintype.card_coe] at hv hb
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hv' : (q : ℝ) ≤ S.card := by exact_mod_cast hv
  have hm := entropy_arithmetic hq' hv' (by exact_mod_cast hc) (Nat.cast_nonneg _) hr hb
  have hs := card_le_card hsub
  rw [card_insert_of_notMem sw.not_mem] at hs
  have hs' : (S.card : ℝ) - 1 ≤ sw.support.card := by
    rw [sub_le_iff_le_add]; exact_mod_cast hs
  refine ⟨?_,(clean_arithmetic hq' hv' ?_ hm).trans hs'⟩
  · rw [min_sub_sub_right]
    linarith
  · exact_mod_cast (show q ≤ 3 * ((q-1)/2-1) by omega)

/-- Explicit two-case lower bound on the size of a switch support. -/
theorem lemma_8_1_girth_entropy_explicit [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q : ℕ) (hq : 16 ≤ q) (hg : HasGirthAtLeast G q) (w : V) (sw : Switch G w) :
    min ((q : ℝ) * (q - 1) / 12 - 1)
      ((((q - 1) / 2 - 1 : ℕ) : ℝ) * (q - 1) / (48 * Real.log q) - 1) ≤ sw.support.card :=
  (switch_bounds G q hq hg w sw).1

/-- Lemma 8.1. Every switch in a graph of girth at least q uses this many vertices. -/
theorem lemma_8_1_girth_entropy [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q : ℕ) (hq : 16 ≤ q) (hg : HasGirthAtLeast G q) (w : V) (sw : Switch G w) :
    (q : ℝ) ^ 2 / (200 * Real.log q) ≤ sw.support.card :=
  (switch_bounds G q hq hg w sw).2

end PolylogToughness

