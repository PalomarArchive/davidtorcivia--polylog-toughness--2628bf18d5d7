module

public import PolylogToughness.Elementary
public import PolylogToughness.Transversal
public import PolylogToughness.ExtractionAndRoutes
public import PolylogToughness.SwitchAndJoining
public import PolylogToughness.ParameterArith

@[expose] public section

/-!
# Reflection menus, deletion pricing and packing

Use `LocalRealization G` for vertex resources or `B.Realizes` for an incidence
model. The two menu constructors extend prices to the ambient resource type.
`lemma_3_4_menus` uses all available menus for the chosen predicate. Its load
certificate is the input to either physical packing corollary.
-/

namespace PolylogToughness
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
universe u v

variable {n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
  {Valid : V → Finset V → Prop} {w : V}

def charge (s : Finset V) (v : V) : ℝ := if v ∈ s then 1 else 0

/-- Marginal guarantees common to cycles and individual chord requests. -/
structure MenuBound (n : ℕ) (x : V → ℝ) : Prop where
  nn : ∀ v, 0 ≤ x v
  mass : ∑ v, x v ≤ Dparam n
  price : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → ∑ v, x v * y v ≤ Hparam n * PhiPrice n y

structure ChordLaw (n : ℕ) (V : Type u) [Fintype V] [DecidableEq V] where
  opt : Finset (Finset V)
  ν : FinDist opt
  small : ∀ o : opt, o.val.card ≤ Dparam n
  bound : MenuBound n (fun v => ν.expect fun o => charge o.val v)

def ChordLaw.μ (C : ChordLaw n V) (v : V) := C.ν.expect fun o => charge o.val v

/-- The predicate is evaluated on the exact union of charged resources. -/
structure MenuFrame (n : ℕ) (Valid : V → Finset V → Prop) (w : V) where
  skelRes : Finset V
  away : w ∉ skelRes
  small : skelRes.card ≤ Dparam n
  count : ℕ
  ltD : count < Dparam n
  ltn : count < n
  req : Fin count → ChordLaw n V
  realize : ∀ f : ∀ i, (req i).opt,
    (∀ i, Disjoint (f i).val (insert w skelRes)) →
    Pairwise (fun i j => Disjoint (f i).val (f j).val) →
    Valid w (skelRes ∪ univ.biUnion fun i => (f i).val)

/-- A skeleton label carries its own lists and route laws, even after mixing. -/
structure ResourceMenu (n : ℕ) (Valid : V → Finset V → Prop) (w : V) where
  Skel : Type u
  [finiteSkel : Fintype Skel]
  σ : FinDist Skel
  frame : Skel → MenuFrame n Valid w
  bound : MenuBound n (fun v => σ.expect fun s => charge (frame s).skelRes v)

attribute [instance] ResourceMenu.finiteSkel

def MenuFrame.b (F : MenuFrame n Valid w) (v : V) := ∑ i, (F.req i).μ v
def MenuFrame.cost (F : MenuFrame n Valid w) (v : V) := charge F.skelRes v + F.b v
def ResourceMenu.a (M : ResourceMenu n Valid w) (v : V) :=
  M.σ.expect fun s => charge (M.frame s).skelRes v
def ResourceMenu.q (M : ResourceMenu n Valid w) (v : V) :=
  M.σ.expect fun s => (M.frame s).cost v

/-- Every listed resource lies in the set, including on labels of weight zero. -/
def ResourceMenu.On (M : ResourceMenu n Valid w) (S : Finset V) : Prop :=
  ∀ s, (M.frame s).skelRes ⊆ S ∧ ∀ i, ∀ o : ((M.frame s).req i).opt, o.val ⊆ S

private lemma dp (n : ℕ) : (1 : ℝ) ≤ Dparam n := by
  have h : 0 < Dparam n := by unfold Dparam Lparam Aparam; positivity
  exact_mod_cast h
private lemma hp (n : ℕ) : (1 : ℝ) ≤ Hparam n := by
  have h : 0 < Hparam n := by unfold Hparam Aparam; positivity
  exact_mod_cast h
private lemma gp (n : ℕ) : (0 : ℝ) < gParam n := by
  unfold gParam Dparam Aparam Lparam
  positivity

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

omit [DecidableEq V] in
private lemma avg_bound (f : I → V → ℝ) (h : ∀ i, MenuBound n (f i)) :
    MenuBound n (fun v => p.expect fun i => f i v) where
  nn v := avg_nn p fun i => (h i).nn v
  mass := by rw [avg_sum p univ f]; exact avg_le p fun i => (h i).mass
  price y hy := by rw [avg_dot]; exact avg_le p fun i => (h i).price y hy

private def blend {J : I → Type*} [∀ i, Fintype (J i)] (q : ∀ i, FinDist (J i)) :
    FinDist (Sigma J) where
  w z := p.w z.1 * (q z.1).w z.2
  nonneg z := mul_nonneg (p.nonneg _) ((q _).nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ p.sum_one
    apply sum_congr rfl
    intro i _
    dsimp
    rw [← mul_sum, (q i).sum_one, mul_one]

private lemma blend_avg {J : I → Type*} [∀ i, Fintype (J i)] (q : ∀ i, FinDist (J i))
    (f : Sigma J → ℝ) :
    (blend p q).expect f = p.expect (fun i => (q i).expect fun j => f ⟨i,j⟩) := by
  simp only [FinDist.expect, blend, Fintype.sum_sigma, mul_sum, mul_assoc]

private lemma map_avg {J : Type*} [Fintype J] (g : I → J) (f : J → ℝ) :
    (p.map g).expect f = p.expect (fun i => f (g i)) := by
  unfold FinDist.expect FinDist.map
  dsimp
  simp_rw [sum_mul]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g)
    (fun _ _ => mem_univ _) (fun i => p.w i * f (g i))]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end Averages

namespace ResourceMenu
variable {I : Type u} [Fintype I] (p : FinDist I) (M : I → ResourceMenu n Valid w)

def mix : ResourceMenu n Valid w where
  Skel := Σ i, (M i).Skel
  σ := blend p fun i => (M i).σ
  frame z := (M z.1).frame z.2
  bound := by
    simp_rw [blend_avg]
    exact avg_bound p (fun i => (M i).a) fun i => (M i).bound

theorem mix_q (v : V) : (mix p M).q v = p.expect fun i => (M i).q v :=
  blend_avg p (fun i => (M i).σ) (fun z => ((M z.1).frame z.2).cost v)

theorem mix_on {S : Finset V} (h : ∀ i, (M i).On S) : (mix p M).On S :=
  fun s => h s.1 s.2
end ResourceMenu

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
    exact map_avg p Prod.fst (fun o => charge o.val v)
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

private lemma sum_cap {I : Type*} (s : Finset I) {f : I → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hs : (s.card : ℝ) ≤ b) (h : ∀ i ∈ s, f i ≤ a) :
    ∑ i ∈ s, f i ≤ b * a := by
  simpa using (sum_le_sum h).trans (by
    rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hs ha : (∑ _ ∈ s, a) ≤ b*a)

omit [DecidableEq V] in
private lemma price_est {x y : V → ℝ} (h : MenuBound n x) (hy : ∀ v, 0 ≤ y v)
    {t m : ℝ} (ht : MTopSum (gParam n) y ≤ t) (hm : ∑ v, y v ≤ m * (Dparam n : ℝ)^2) :
    ∑ v, x v * y v ≤ (Hparam n : ℝ) * (t + m) / gParam n := by
  have hg := gp n
  have hd : (0 : ℝ) < Dparam n := lt_of_lt_of_le zero_lt_one (dp n)
  refine (h.price y hy).trans ?_
  unfold PhiPrice
  calc
    _ ≤ (Hparam n : ℝ) * (t / gParam n +
        m * (Dparam n : ℝ)^2 / (gParam n * (Dparam n : ℝ)^2)) := by gcongr
    _ = _ := by field_simp

private lemma coord {x : V → ℝ} (h : MenuBound n x) (v : V) :
    x v ≤ 2 * (Hparam n : ℝ) / gParam n := by
  let y := charge ({v} : Finset V)
  have hy := ch_nn ({v} : Finset V)
  have he : ∑ u, y u = 1 := by simp [y,ch_mass]
  obtain ⟨T,_,ht⟩ := top_max y (gParam n)
  have hm : MTopSum (gParam n) y ≤ 1 :=
    ht.trans_le ((sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => hy i)).trans_eq he)
  have hh := price_est h hy hm (m := 1) (by change ∑ u, y u ≤ _; rw [he]; nlinarith [dp n])
  norm_num [charge,mul_comm] at hh ⊢; exact hh

private lemma b_nn (F : MenuFrame n Valid w) (v : V) : 0 ≤ F.b v :=
  sum_nonneg fun i _ => (F.req i).bound.nn v

private lemma cost_nn (F : MenuFrame n Valid w) (v : V) : 0 ≤ F.cost v :=
  add_nonneg (ch_nn _ _) (b_nn _ _)

private lemma q_nn (M : ResourceMenu n Valid w) (v : V) : 0 ≤ M.q v :=
  avg_nn M.σ fun _ => cost_nn _ _

private lemma b_mass (F : MenuFrame n Valid w) : ∑ v, F.b v ≤ (Dparam n : ℝ)^2 := by
  unfold MenuFrame.b
  rw [sum_comm,sq]
  exact sum_cap _ (by positivity) (by simp; exact F.ltD.le) fun i _ => (F.req i).bound.mass

private lemma cost_mass (F : MenuFrame n Valid w) :
    ∑ v, F.cost v ≤ 2 * (Dparam n : ℝ)^2 := by
  simp only [MenuFrame.cost,sum_add_distrib,ch_mass]
  have hs : (F.skelRes.card : ℝ) ≤ Dparam n := by exact_mod_cast F.small
  nlinarith [dp n,b_mass F]

private lemma q_mass (M : ResourceMenu n Valid w) :
    ∑ v, M.q v ≤ 2 * (Dparam n : ℝ)^2 := by
  unfold ResourceMenu.q
  rw [avg_sum M.σ univ (fun s => (M.frame s).cost)]
  exact avg_le M.σ fun _ => cost_mass _

private lemma b_max (F : MenuFrame n Valid w) (v : V) :
    F.b v ≤ 2 * (Dparam n : ℝ) * Hparam n / gParam n := by
  rw [show 2 * (Dparam n : ℝ) * Hparam n / gParam n =
    Dparam n * (2 * (Hparam n : ℝ) / gParam n) by ring]
  exact sum_cap _ (by positivity) (by simp; exact F.ltD.le)
    fun i _ => coord (F.req i).bound v

private lemma q_max (M : ResourceMenu n Valid w) (v : V) :
    M.q v ≤ 4 * (Dparam n : ℝ) * Hparam n / gParam n := by
  unfold ResourceMenu.q MenuFrame.cost
  rw [FinDist.expect_add]
  refine (add_le_add (coord M.bound v) (avg_le M.σ (fun s => b_max (M.frame s) v))).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (gp n).le
  nlinarith [mul_le_mul_of_nonneg_right (dp n) (Nat.cast_nonneg (α := ℝ) (Hparam n))]

def overlapRate (n : ℕ) := 8 * (Dparam n : ℝ) * (Hparam n : ℝ)^2 / gParam n

omit [DecidableEq V] in
private lemma dot_est {x y : V → ℝ} (h : MenuBound n x) (hy : ∀ v, 0 ≤ y v)
    (hm : ∑ v, y v ≤ 2 * (Dparam n : ℝ)^2)
    (hb : ∀ v, y v ≤ 4 * (Dparam n : ℝ) * Hparam n / gParam n) :
    ∑ v, x v * y v ≤ 6 * (Dparam n : ℝ) * (Hparam n : ℝ)^2 / gParam n := by
  obtain ⟨T,ht,he⟩ := top_max y (gParam n)
  have hg := gp n
  have hh : MTopSum (gParam n) y ≤ 4 * (Dparam n : ℝ) * Hparam n := by
    rw [he]
    exact (sum_cap _ (by positivity) (Nat.cast_le.mpr ht) (fun i _ => hb i)).trans_eq
      (mul_div_cancel₀ _ hg.ne')
  refine (price_est h hy hh hm).trans (div_le_div_of_nonneg_right ?_ hg.le)
  have hd : 1 ≤ (Dparam n : ℝ) * Hparam n := one_le_mul_of_one_le_of_one_le (dp n) (hp n)
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (Hparam n))]

private lemma small_coord (n : ℕ) :
    2 * (Hparam n : ℝ) / gParam n ≤ 4 * (Dparam n : ℝ) * Hparam n / gParam n ∧
    4 * (Dparam n : ℝ) * Hparam n / gParam n ≤ overlapRate n := by
  unfold overlapRate
  have hg := gp n
  have hd := dp n
  have hh := hp n
  constructor <;> apply div_le_div_of_nonneg_right _ hg.le
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (show (Hparam n : ℝ) ≤ (Hparam n : ℝ)^2 by
      nlinarith) (Nat.cast_nonneg (α := ℝ) (Dparam n))]

/-- A test may be taken from any graph on the same resources. -/
theorem lemma_3_3_overlap (hn : 3 ≤ n) (M : ResourceMenu n Valid w)
    (s : M.Skel) {x : V → ℝ} (h : MenuBound n x) :
    (∑ v, (M.frame s).b v ≤ 2 * (Dparam n : ℝ)^2) ∧
    (∑ v, M.q v ≤ 2 * (Dparam n : ℝ)^2) ∧
    (∀ v, (M.frame s).b v ≤ 4 * (Dparam n : ℝ) * Hparam n / gParam n) ∧
    (∀ v, M.q v ≤ 4 * (Dparam n : ℝ) * Hparam n / gParam n) ∧
    (∑ v, x v * M.q v ≤ overlapRate n) ∧
    (∑ v, x v * (M.frame s).cost v ≤ overlapRate n) ∧
    (∀ v, x v ≤ overlapRate n) ∧ overlapRate n ≤ etaParam n := by
  let F := M.frame s
  have mb : ∑ v, F.b v ≤ 2 * (Dparam n : ℝ)^2 := by nlinarith [b_mass F]
  have ub (v) : F.b v ≤ 4 * (Dparam n : ℝ) * Hparam n / gParam n := by
    refine (b_max F v).trans ?_
    gcongr; norm_num
  refine ⟨mb,q_mass M,ub,q_max M,?_,?_,fun v =>
    (coord h v).trans ((small_coord n).1.trans (small_coord n).2),overlap_le_eta hn⟩
  · refine (dot_est h (q_nn M) (q_mass M) (q_max M)).trans ?_
    unfold overlapRate; gcongr; norm_num
  · have hc : ∑ v, x v * charge F.skelRes v ≤
        Dparam n * (2 * (Hparam n : ℝ) / gParam n) := by
      simp_rw [mul_comm (x _),ch_dot]
      exact sum_cap _ (by positivity) (Nat.cast_le.mpr F.small) (fun v _ => coord h v)
    simp only [MenuFrame.cost,mul_add,sum_add_distrib]
    refine (add_le_add hc (dot_est h (b_nn F) mb ub)).trans ?_
    unfold overlapRate
    rw [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (gp n).le
    nlinarith [mul_le_mul_of_nonneg_left (show (Hparam n : ℝ) ≤ (Hparam n : ℝ)^2 by
      nlinarith [hp n]) (Nat.cast_nonneg (α := ℝ) (Dparam n))]


/-! ### Deletion and pricing -/

private lemma layer_step {I : Type*} [Fintype I] (f : I → ℝ) {a b : ℝ}
    (h : ∀ i, f i ≤ b ∨ f i = a) (hb : b < a) :
    ∑ i, f i = (∑ i, min (f i) b) + ((univ.filter fun i => b < f i).card : ℝ) * (a-b) := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases h i with hi|hi
  · simp [hi,not_lt.mpr hi]
  · simp [hi,hb,min_eq_right hb.le]

/-- Integrate the two counting functions by peeling off their largest common
price interval. Truncation removes its upper endpoint from the finite grid. -/
private lemma layers {I J : Type*} [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (tail : ∀ t : ℝ, 0 ≤ t → (univ.filter fun i => t < x i).card ≤
      17 * (univ.filter fun j => t < y j).card) :
    ∑ i, x i ≤ 17 * ∑ j, y j := by
  suffices aux : ∀ s : Finset ℝ, (∀ i, x i ∈ insert 0 s) → (∀ j, y j ∈ insert 0 s) →
      ∑ i, x i ≤ 17 * ∑ j, y j from
    aux (univ.image x ∪ univ.image y) (fun i => by simp) (fun j => by simp)
  intro s
  induction s using Finset.induction_on_max generalizing x y with
  | empty =>
    simp only [insert_empty_eq, mem_singleton]
    intro h k
    simp [h,k]
  | insert a s ha ih =>
    intro h k
    let b := (insert 0 s).max' (insert_nonempty _ _)
    have b0 : 0 ≤ b := le_max' _ _ (mem_insert_self _ _)
    have bm : b ∈ insert 0 s := max'_mem _ _
    have splitVal (t : ℝ) (ht : t ∈ insert 0 (insert a s)) : t ∈ insert 0 s ∨ t = a := by
      simp only [mem_insert] at *; tauto
    by_cases hab : a ≤ 0
    · have h0 (t : ℝ) (ht : t ∈ insert 0 (insert a s)) (ht0 : 0 ≤ t) : t ∈ insert 0 s := by
        rcases splitVal t ht with e|e
        · exact e
        · exact mem_insert.mpr (.inl (by linarith))
      exact ih x y hx hy tail (fun i => h0 _ (h i) (hx i)) (fun j => h0 _ (k j) (hy j))
    have hba : b < a := (mem_insert.mp bm).elim (fun e => by linarith) (ha b)
    have step (t : ℝ) (ht : t ∈ insert 0 (insert a s)) : t ≤ b ∨ t = a :=
      (splitVal t ht).imp_left fun e => le_max' _ _ e
    have small (t : ℝ) (ht : t ∈ insert 0 (insert a s)) : min t b ∈ insert 0 s := by
      rcases splitVal t ht with e|e
      · exact (min_choice t b).elim (fun h' => h'.symm ▸ e) (fun h' => h'.symm ▸ bm)
      · rwa [e,min_eq_right hba.le]
    have h' := ih (fun i => min (x i) b) (fun j => min (y j) b)
      (fun i => le_min (hx i) b0) (fun j => le_min (hy j) b0) (by
        intro t ht
        by_cases e : t < b
        · simpa [lt_min_iff,e] using tail t ht
        · simp [e]) (fun i => small _ (h i)) (fun j => small _ (k j))
    rw [layer_step x (fun i => step _ (h i)) hba,layer_step y (fun j => step _ (k j)) hba]
    have hh : ((univ.filter fun i => b < x i).card : ℝ) ≤
        17 * (univ.filter fun j => b < y j).card := by exact_mod_cast tail b b0
    linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hba.le)]

def MenuLoad (n : ℕ) (R : Finset V) (M : ∀ i : R, ResourceMenu n Valid i.val) :=
  ∀ v, ∑ i, (M i).q v ≤ 34 * (Dparam n : ℝ)^2

private def failed (H : Finset V → V → Prop) (S R Z : Finset V) :=
  (R \ Z).filter fun i => ¬ H (S \ Z) i

private def Stable (H : Finset V → V → Prop) (S R : Finset V) :=
  ∀ Z ⊆ S, (failed H S R Z).card ≤ 16 * Z.card

omit [Fintype V] in
private lemma prune (H : Finset V → V → Prop)
    (mono : ∀ {A B}, A ⊆ B → ∀ w, H A w → H B w)
    (S R : Finset V) (hR : R ⊆ S) :
    ∃ Z B : Finset V, Z ⊆ S ∧ B ⊆ R ∧ Disjoint Z B ∧ 16 * Z.card ≤ B.card ∧
      (∀ Y ⊆ B, Y.Nonempty → ∃ i ∈ Y, ¬ H (Y ∪ (S \ (Z ∪ B))) i) ∧
      Stable H (S \ (Z ∪ B)) (R \ (Z ∪ B)) := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    by_cases hs : Stable H S R
    · exact ⟨∅,∅,by simp,by simp,by simp,by simp,by simp,by simpa using hs⟩
    unfold Stable at hs
    push Not at hs
    obtain ⟨Z,hZ,hz⟩ := hs
    let B := failed H S R Z
    have hb (i) : i ∈ B ↔ (i ∈ R ∧ i ∉ Z) ∧ ¬ H (S \ Z) i := by simp [B,failed]
    have br : B ⊆ R := fun i hi => ((hb i).mp hi).1.1
    have bs := br.trans hR
    have sub := union_subset hZ bs
    have ne : B.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hz)
    obtain ⟨Z',B',hz',hb',hd,hc,he,hf⟩ :=
      ih _ (sdiff_ssubset sub (ne.mono subset_union_right)) (R \ (Z ∪ B))
        (sdiff_subset_sdiff hR Subset.rfl)
    have eq (A : Finset V) : A \ (Z ∪ Z' ∪ (B ∪ B')) = (A \ (Z ∪ B)) \ (Z' ∪ B') := by
      ext; simp only [mem_sdiff,mem_union]; tauto
    have dz : Disjoint B B' := Finset.disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp (hb' hi')).2 (mem_union_right _ hi)
    refine ⟨Z ∪ Z', B ∪ B', union_subset hZ (hz'.trans sdiff_subset),
      union_subset br (hb'.trans sdiff_subset),?_,?_,?_,by rw [eq,eq]; exact hf⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hj
      rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with k|k
      · exact ((hb i).mp k).1.2 h
      · exact (mem_sdiff.mp (hb' k)).2 (mem_union_left _ h)
      · exact (mem_sdiff.mp (hz' h)).2 (mem_union_right _ k)
      · exact Finset.disjoint_left.mp hd h k
    · rw [card_union_of_disjoint dz]
      change 16 * Z.card < B.card at hz
      have := card_union_le Z Z'
      omega
    · rw [eq]
      intro Y hY hn
      by_cases e : ∃ i ∈ Y, i ∈ B
      · obtain ⟨i,hi,hiB⟩ := e
        refine ⟨i,hi,fun h => ((hb i).mp hiB).2 (mono ?_ i h)⟩
        intro j hj
        rcases mem_union.mp hj with hj|hj
        · rcases mem_union.mp (hY hj) with k|k
          · exact mem_sdiff.mpr ⟨bs k,((hb j).mp k).1.2⟩
          · have t := mem_sdiff.mp (hb' k)
            exact mem_sdiff.mpr ⟨hR t.1,fun h => t.2 (mem_union_left _ h)⟩
        · have t := mem_sdiff.mp (mem_sdiff.mp hj).1
          exact mem_sdiff.mpr ⟨t.1,fun h => t.2 (mem_union_left _ h)⟩
      · exact he Y (fun i hi => (mem_union.mp (hY hi)).resolve_left
          (fun h => e ⟨i,hi,h⟩)) hn

private lemma on_zero (M : ResourceMenu n Valid w) {S : Finset V} (h : M.On S)
    {v : V} (hv : v ∉ S) : M.q v = 0 := by
  have h₀ (A : Finset V) (ha : A ⊆ S) : charge A v = 0 := if_neg (fun e => hv (ha e))
  have h₁ (s : M.Skel) : (M.frame s).cost v = 0 := by
    rw [MenuFrame.cost,h₀ _ (h s).1,zero_add]
    apply sum_eq_zero
    intro i _
    unfold ChordLaw.μ FinDist.expect
    exact sum_eq_zero fun o _ => by dsimp; rw [h₀ _ ((h s).2 i o),mul_zero]
  simp [ResourceMenu.q,h₁,FinDist.expect_const]


private lemma stable_price (H : Finset V → V → Prop) (S R : Finset V)
    (hs : Stable H S R) (y : V → ℝ) (hy : ∀ v, 0 ≤ y v)
    (x : R → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cheap : ∀ i : R, ∀ A ⊆ S, H A i → ∀ t : ℝ, 0 ≤ t → (∀ v ∈ A, y v ≤ t) →
      x i ≤ t) :
    ∑ i, x i ≤ 17 * ∑ v, y v := by
  apply layers x y hx hy
  intro t ht
  let Z := S.filter fun v => t < y v
  let E := univ.filter fun i : R => t < x i
  have sub : E.image Subtype.val ⊆ Z ∪ failed H S R Z := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    by_cases e : i.val ∈ Z
    · exact mem_union_left _ e
    refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨i.property,e⟩,fun h =>
      (not_le.mpr (mem_filter.mp hi).2) (cheap i _ sdiff_subset h t ht ?_)⟩)
    intro v hv
    exact le_of_not_gt fun h' => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h'⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Subtype.val_injective] at h
  have hz := hs Z (filter_subset _ _)
  have hs' : Z.card ≤ (univ.filter fun v => t < y v).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  change E.card ≤ _
  omega

private lemma load_mix (R S : Finset V) {I : R → Type u} [∀ i, Fintype (I i)]
    [∀ i, Nonempty (I i)] (M : ∀ i : R, I i → ResourceMenu n Valid i.val)
    (hM : ∀ i j, (M i j).On S)
    (h : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) → ∃ f : ∀ i, I i,
      ∑ i, ∑ v, (M i (f i)).q v * y v ≤ 34 * (Dparam n : ℝ)^2 * ∑ v, y v) :
    ∃ N : ∀ i : R, ResourceMenu n Valid i.val, (∀ i, (N i).On S) ∧ MenuLoad n R N := by
  obtain ⟨p,hp'⟩ := convex_price_capacity (fun (f : ∀ i, I i) v => ∑ i, (M i (f i)).q v)
    (fun _ => 34 * (Dparam n : ℝ)^2) (by
      intro y hy
      obtain ⟨f,hf⟩ := h y hy
      refine ⟨f,?_⟩
      simp only [sum_mul,← mul_sum]
      rw [sum_comm]
      exact hf)
  refine ⟨fun i => ResourceMenu.mix p (fun f => M i (f i)),
    fun i => ResourceMenu.mix_on _ _ (fun f => hM i (f i)),?_⟩
  intro v
  simp only [ResourceMenu.mix_q]
  rw [avg_sum p univ (fun f i => (M i (f i)).q v)]
  exact hp' v

private lemma price_stable (H : Finset V → V → Prop) (S R : Finset V)
    (hs : Stable H S R)
    (avail : ∀ A w, H A w → ∃ M : ResourceMenu n Valid w, M.On A) :
    ∃ N : ∀ i : R, ResourceMenu n Valid i.val, (∀ i, (N i).On S) ∧ MenuLoad n R N := by
  have all (i : R) : H S i := by
    by_contra h
    have hz := hs ∅ (empty_subset _)
    have hm : i.val ∈ failed H S R ∅ := by simp [failed,i.property,h]
    have := card_pos.mpr ⟨_,hm⟩
    rw [card_empty,mul_zero] at hz
    omega
  let I := fun i : R => {A : Finset V // A ⊆ S ∧ H A i}
  let inst (i : R) : Nonempty (I i) := ⟨⟨S,Subset.rfl,all i⟩⟩
  have ex (i : R) (j : I i) := avail _ _ j.property.2
  choose M hm using ex
  apply load_mix R S M (fun i j s =>
    ⟨(hm i j s).1.trans j.property.1,fun a o => ((hm i j s).2 a o).trans j.property.1⟩)
  intro y hy
  let d := 2 * (Dparam n : ℝ)^2
  have hd : 0 < d := by have := dp n; unfold d; positivity
  let c := fun i j => ∑ v, (M i j).q v * y v
  have ex' (i : R) := exists_min_image univ (c i) univ_nonempty
  choose f _ hf using ex'
  refine ⟨f,?_⟩
  have hh := stable_price H S R hs y hy (fun i => c i (f i) / d)
    (fun i => div_nonneg (sum_nonneg fun v _ => mul_nonneg (q_nn _ _) (hy v)) hd.le) (by
      intro i A ha h t ht hyt
      let j : I i := ⟨A,ha,h⟩
      rw [div_le_iff₀ hd,mul_comm]
      refine (hf i j (mem_univ _)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (q_mass (M i j)) ht)
      rw [sum_mul]
      apply sum_le_sum
      intro v _
      by_cases e : v ∈ A
      · exact mul_le_mul_of_nonneg_left (hyt v e) (q_nn _ _)
      · rw [on_zero _ (hm i j) e,zero_mul,zero_mul])
  simp only [div_eq_mul_inv, ← sum_mul] at hh
  rw [← div_eq_mul_inv,div_le_iff₀ hd] at hh
  exact hh.trans_eq (by unfold d; ring)

/-- The survivor sets are obtained by subtracting both disjoint deletion classes. -/
theorem lemma_3_4_delete_price (R : Finset V) (HasMenu : Finset V → V → Prop)
    (mono : ∀ {A B}, A ⊆ B → ∀ w, HasMenu A w → HasMenu B w)
    (avail : ∀ A w, HasMenu A w → ∃ M : ResourceMenu n Valid w, M.On A) :
    ∃ Z B : Finset V, B ⊆ R ∧ Disjoint Z B ∧ 16 * Z.card ≤ R.card ∧
      (∀ Y ⊆ B, Y.Nonempty → ∃ i ∈ Y, ¬ HasMenu (Y ∪ (univ \ (Z ∪ B))) i) ∧
      ∃ N : ∀ i : ↥(R \ (Z ∪ B)), ResourceMenu n Valid i.val,
        (∀ i, (N i).On (univ \ (Z ∪ B))) ∧ MenuLoad n (R \ (Z ∪ B)) N := by
  obtain ⟨Z,B,_,hb,hd,hc,he,hf⟩ := prune HasMenu mono univ R (subset_univ R)
  exact ⟨Z,B,hb,hd,hc.trans (card_le_card hb),he,price_stable _ _ _ hf avail⟩


/-- Availability for the full family of menus, with no graph-dependent assumptions. -/
def HasResourceMenu (n : ℕ) (Valid : V → Finset V → Prop) (S : Finset V) (w : V) :=
  ∃ M : ResourceMenu n Valid w, M.On S

/-- Specialization of deletion pricing for either physical realization predicate.
An induced menu on the indicated set immediately contradicts earliest failure. -/
theorem lemma_3_4_menus (n : ℕ) (Valid : V → Finset V → Prop) (R : Finset V) :
    ∃ Z B : Finset V, B ⊆ R ∧ Disjoint Z B ∧ 16 * Z.card ≤ R.card ∧
      (∀ Y ⊆ B, Y.Nonempty → ∃ i ∈ Y,
        ¬ HasResourceMenu n Valid (Y ∪ (univ \ (Z ∪ B))) i) ∧
      ∃ N : ∀ i : ↥(R \ (Z ∪ B)), ResourceMenu n Valid i.val,
        (∀ i, (N i).On (univ \ (Z ∪ B))) ∧ MenuLoad n (R \ (Z ∪ B)) N := by
  apply lemma_3_4_delete_price R (HasResourceMenu n Valid) _ (fun _ _ h => h)
  rintro A B h w ⟨M,hM⟩
  exact ⟨M,fun s => ⟨(hM s).1.trans h,fun i o => ((hM s).2 i o).trans h⟩⟩

/-! ### Menus on induced subgraphs, with prices on the ambient resources -/

section Geometry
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

def LocalRealization (G : SimpleGraph V) (w : V) (S : Finset V) :=
  ∃ sw : Switch G w, sw.support ⊆ S

omit [Fintype V] in
private lemma local_finish : Completes G T w 1 (LocalRealization G) := by
  intro a R D he _ S hw hD _
  have ha := R.pos
  obtain ⟨sw,hs⟩ := lemma_3_3_local_switch ha D (show w ∉ D.vertices from fun h => hw (hD h))
    (by rw [he]; simpa [RingData.rail,idx,R.root] using (R.adj 0 (by omega)).symm)
    (by
      rw [he]
      have h := R.adj (2*a) (by omega)
      have e := R.last
      rw [one_mul] at e
      rw [e] at h
      simpa [RingData.rail,idx] using h.symm)
    (by
      rw [he]
      intro b i hi h
      cases b
      · simpa [RingData.rail,idx] using R.adj (i+1) (by omega)
      · have h0 : i ≠ 0 := h.resolve_left (by decide)
        have e : 2*a+1-(i+1)+1 = 2*a+1-i := by omega
        have h' := (R.adj (2*a+1-(i+1)) (by omega)).symm
        rw [e] at h'
        simpa [RingData.rail,idx,h0] using h')
  exact ⟨sw,hs.le.trans hD⟩

theorem lemma_3_3_local_menu (hn : 3 ≤ n) (hl : IsLocal n (induceFinset G T))
    (hw : w ∈ T) : ∃ M : ResourceMenu n (LocalRealization G) w, M.On T := by
  refine ring_menu hn ⟨hl.1,hl.min_deg_gt_g.1⟩ ⟨w,hw⟩ (.inl rfl) local_finish ?_
  intro y hy
  obtain ⟨c,hc,⟨a,ha⟩,hs,ht⟩ := lemma_3_2_odd_cycle hn hl hy ⟨w,hw⟩
  have := hc.isCircuit.three_le_length
  refine ⟨c,a,hc,by omega,by omega,hs,?_⟩
  convert ht using 2
  ext; simp


/-- Physical vertices belonging to a single resource are kept together. -/
structure IncidenceModel {W : Type v} [DecidableEq W] (G : SimpleGraph V)
    (J : SimpleGraph W) where
  bags : BagModel G J
  primary : V → Bool
  opposite : ∀ i j, G.Adj i j → primary i ≠ primary j
  vertex : V → W
  single : ∀ i, primary i = true → bags.bag i = {vertex i}
  pieces : Finset W
  inside : ∀ i, primary i = false → bags.bag i ⊆ pieces
  outside : ∀ i, primary i = true → vertex i ∉ pieces
  switches : PrivatePieces J pieces
  free : Disjoint (univ.biUnion bags.bag) switches.supports

variable {W : Type v} [DecidableEq W] {J : SimpleGraph W}

namespace IncidenceModel
variable (B : IncidenceModel G J)
def block (i : V) := B.bags.bag i ∪
  (B.pieces.attach.filter fun x => x.val ∈ B.bags.bag i).biUnion
    fun x => (B.switches.sw x x.property).support

def Realizes (w : V) (S : Finset V) :=
  ∃ sw : Switch J (B.vertex w), sw.support ⊆ S.biUnion B.block

omit [DecidableEq V] in
private lemma member {i : V} {x : W} (h : x ∈ B.block i) :
    x ∈ B.bags.bag i ∨ ∃ y : B.pieces, y.val ∈ B.bags.bag i ∧
      x ∈ (B.switches.sw y y.property).support := by
  simpa [block] using h

omit [DecidableEq V] in
private lemma apart (i j : V) (hne : i ≠ j) : Disjoint (B.block i) (B.block j) := by
  have away (k : V) (y : B.pieces) :
      Disjoint (B.bags.bag k) (B.switches.sw y y.property).support :=
    B.free.mono (subset_biUnion_of_mem _ (mem_univ k))
      (subset_biUnion_of_mem (fun z : B.pieces => (B.switches.sw z z.property).support) (mem_attach _ y))
  apply Finset.disjoint_left.mpr
  intro x h k
  rcases B.member h with h|⟨y,hy,h⟩ <;> rcases B.member k with k|⟨z,hz,k⟩
  · exact Finset.disjoint_left.mp (B.bags.disj i j hne) h k
  · exact Finset.disjoint_left.mp (away i z) h k
  · exact Finset.disjoint_left.mp (away j y) k h
  · have ne : y.val ≠ z.val := fun e =>
      Finset.disjoint_left.mp (B.bags.disj i j hne) (e ▸ hy) hz
    exact Finset.disjoint_left.mp (B.switches.disj _ _ _ _ ne) h k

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
  let P := B.restricted S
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
end IncidenceModel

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
  apply B.expand hw D (links R D hv) ha (prim 0 (by omega)) (prim a le_rfl) _ _ hs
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

theorem lemma_3_3_incidence_menu (hn : 3 ≤ n) (B : IncidenceModel G J)
    (hg : IsUsableForIncidence n (induceFinset G T)) (hw : w ∈ T)
    (hp' : B.primary w = true) : ∃ M : ResourceMenu n B.Realizes w, M.On T := by
  have hb : IsBipartite (induceFinset G T) :=
    ⟨fun i => B.primary i,fun _ _ h => B.opposite _ _ h⟩
  refine ring_menu hn hg ⟨w,hw⟩ (.inr rfl) (incidence_finish B hp') ?_
  intro y hy
  obtain ⟨c,hc,he,hl,hs,ht⟩ := lemma_3_2_bipartite_cycle hn hb hg hy ⟨w,hw⟩
  have := (lemma_3_2_lengths hn).1
  have := Lparam_ge_four hn
  refine ⟨c,c.length / 4,hc,by omega,by omega,by omega,?_⟩
  convert ht using 2
  ext; simp

end Geometry


/-! ### The sampling test -/

variable {Ω : Type*} [Fintype Ω]

def PackingTail (n : ℕ) (μ : FinDist Ω) (P : Ω → Finset V) :=
  ∀ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) → ∀ t : ℝ, 0 ≤ t →
    μ.prob (fun ω => t ≤ ∑ v ∈ P ω, y v) ≤
      exp (rhoParam n * ∑ v, y v) * (2 : ℝ)^(-t/2)

private def dot (x y : V → ℝ) := ∑ v, x v * y v
private def δ := (2 : ℝ)^(-20 : ℤ)
private def τ := (2 : ℝ)^(-10 : ℤ)

omit [DecidableEq V] in
private lemma dot_nn {x y : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) :
    0 ≤ dot x y := sum_nonneg fun _ _ => mul_nonneg (hx _) (hy _)

private lemma eta_pos (n : ℕ) : 0 < etaParam n := by unfold etaParam Lparam; positivity

private lemma sum_over {I : Type*} (s : Finset I) (f : I → ℝ) (c : ℝ) :
    ∑ i ∈ s, f i / c = (∑ i ∈ s, f i) / c := by simp only [div_eq_mul_inv, sum_mul]

omit [DecidableEq V] in
private lemma small_sample (hn : 3 ≤ n) {μ : FinDist Ω} {P : Ω → Finset V}
    (h : PackingTail n μ P) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 2 * etaParam n)
    (hm : ∑ v, f v ≤ 35 * (Dparam n : ℝ)^3) :
    μ.prob (fun ω => δ < ∑ v ∈ P ω, f v) ≤ exp (-300 * Lparam n) := by
  let c := 2 * etaParam n
  have hc : 0 < c := mul_pos (by norm_num) (eta_pos n)
  have hd : 0 < δ := by unfold δ; positivity
  have hr : 0 ≤ rhoParam n := by unfold rhoParam; positivity
  refine le_trans (μ.prob_mono ?_) ((h (fun v => f v / c)
    (fun v => ⟨div_nonneg (hf v).1 hc.le,(div_le_one hc).mpr (hf v).2⟩)
    (δ/c) (by positivity)).trans ?_)
  · intro ω he
    rw [sum_over]
    exact div_le_div_of_nonneg_right he.le hc.le
  rw [sum_over,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_) (lemma_3_5_claim1_exp hn).le
  change _ ≤ _ / c
  have hh : (2:ℝ)^(-22:ℤ) ≤ Real.log 2 * δ / 2 := by
    unfold δ; norm_num; linarith [ln2_gt_two_thirds]
  have h₀ := mul_le_mul_of_nonneg_left hm hr
  field_simp
  linarith

private lemma prob_exists {I : Type*} [Fintype I] (p : FinDist Ω) (E : I → Ω → Prop) :
    p.prob (fun ω => ∃ i, E i ω) ≤ ∑ i, p.prob (E i) := by
  simpa using p.prob_biUnion_le univ E

private lemma prob_avg {I : Type*} [Fintype I] (p : FinDist Ω) (q : FinDist I)
    (E : I → Ω → Prop) :
    p.expect (fun ω => q.prob fun i => E i ω) = q.expect (fun i => p.prob (E i)) := by
  unfold FinDist.expect FinDist.prob
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by split <;> ring

private def flag (p : Prop) : ℝ := if p then 1 else 0

private lemma prob_flag (p : FinDist Ω) (E : Ω → Prop) :
    p.expect (fun ω => flag (E ω)) = p.prob E := by
  simp [FinDist.expect,flag,FinDist.prob,mul_ite]

private def GoodFrame (ok : (V → ℝ) → Prop) (F : MenuFrame n Valid w) :=
  ∀ i, ok (F.req i).μ

private def Clean (ok : (V → ℝ) → Prop) (M : ResourceMenu n Valid w) :=
  ok M.a ∧ M.σ.prob (fun s => ¬ GoodFrame ok (M.frame s)) ≤ 1/16

private lemma clean_prob (p : FinDist Ω) (ok : Ω → (V → ℝ) → Prop) {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ x, MenuBound n x → p.prob (fun ω => ¬ ok ω x) ≤ z)
    (M : ResourceMenu n Valid w) :
    p.prob (fun ω => ¬ Clean (ok ω) M) ≤ 16 * (n+1 : ℝ) * z := by
  let bad := fun s ω => ¬ GoodFrame (ok ω) (M.frame s)
  let W := fun ω => flag (¬ ok ω M.a) + M.σ.prob (fun s => bad s ω)
  have hs (s) : p.prob (bad s) ≤ n * z := by
    let E := fun i ω => ¬ ok ω ((M.frame s).req i).μ
    refine (p.prob_mono (E₂ := fun ω => ∃ i, E i ω) ?_).trans
      ((prob_exists p E).trans (sum_cap _ hz ?_ (fun i _ => h _ ((M.frame s).req i).bound)))
    · intro ω he; exact not_forall.mp he
    · simp; exact (M.frame s).ltn.le
  have hw : p.expect W ≤ z + n*z := by
    unfold W
    rw [FinDist.expect_add,prob_flag,prob_avg p M.σ bad]
    exact add_le_add (h M.a M.bound) (avg_le _ hs)
  have hw₀ (ω) : 0 ≤ W ω := add_nonneg (by unfold flag; split <;> norm_num) (M.σ.prob_nonneg _)
  refine (p.prob_mono ?_).trans ((p.markov hw₀ (show (0:ℝ)<1/16 by norm_num)).trans
    (by linarith))
  intro ω he
  unfold W flag
  split
  · linarith [M.σ.prob_nonneg (fun s => bad s ω)]
  · rename_i e
    exact le_of_not_ge (fun h' => he ⟨not_not.mp e,by simpa using h'⟩)

section Sampling
variable {R : Finset V} (M : ∀ i : R, ResourceMenu n Valid i.val)

omit [Fintype V] in
private lemma extend_sum (S : Finset V) (f : R → ℝ) :
    (∑ v ∈ S, if h : v ∈ R then f ⟨v,h⟩ else 0) =
      ∑ i : ↥(S ∩ R), f ⟨i.val,(mem_inter.mp i.property).2⟩ := by
  rw [← sum_subset (inter_subset_left (s₁ := S) (s₂ := R)) (by
    intro i hi he; exact dif_neg (fun h => he (mem_inter.mpr ⟨hi,h⟩)))]
  rw [sum_subtype (S ∩ R) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => dif_pos (mem_inter.mp i.property).2

private def weights (x : V → ℝ) (v : V) :=
  x v + if h : v ∈ R then dot x (M ⟨v,h⟩).q else 0

private def passes (P : Finset V) (x : V → ℝ) := ∑ v ∈ P, weights M x v ≤ δ

private lemma sample_bound (hn : 3 ≤ n) (hl : MenuLoad n R M) {x : V → ℝ} (h : MenuBound n x) :
    (∀ v, 0 ≤ weights M x v ∧ weights M x v ≤ 2 * etaParam n) ∧
    ∑ v, weights M x v ≤ 35 * (Dparam n : ℝ)^3 := by
  have ha (v) := (coord h v).trans ((small_coord n).1.trans
    ((small_coord n).2.trans (overlap_le_eta hn)))
  constructor
  · intro v
    unfold weights
    split
    · rename_i hv
      let N := M ⟨v,hv⟩
      have hb : dot x N.q ≤ etaParam n := by
        refine (dot_est h (q_nn N) (q_mass N) (q_max N)).trans
          (le_trans ?_ (overlap_le_eta hn))
        gcongr; norm_num
      exact ⟨add_nonneg (h.nn _) (dot_nn h.nn (q_nn _)),by
        change x v + dot x N.q ≤ _; linarith [ha v]⟩
    · exact ⟨by simpa using h.nn v,by linarith [ha v,eta_pos n]⟩
  · unfold weights
    rw [sum_add_distrib]
    have eq : (∑ v, if h : v ∈ R then dot x (M ⟨v,h⟩).q else 0) =
        ∑ i : R, dot x (M i).q := by
      rw [← sum_subset (subset_univ R) (by intro i _ he; exact dif_neg he)]
      rw [sum_subtype R (fun _ => Iff.rfl)]
      exact sum_congr rfl fun i _ => dif_pos i.property
    rw [eq]
    unfold dot
    rw [sum_comm]
    have hh : ∑ v, ∑ i, x v * (M i).q v ≤
        (Dparam n : ℝ) * (34 * (Dparam n : ℝ)^2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h.mass (by positivity))
      rw [sum_mul]
      exact sum_le_sum fun v _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hl v) (h.nn v)
    have hd : (Dparam n : ℝ) ≤ (Dparam n : ℝ)^3 := le_self_pow₀ (dp n) (by decide)
    linarith [h.mass]

private lemma sampling (hn : 3 ≤ n) (hnV : Fintype.card V ≤ n)
    (hl : MenuLoad n R M) {p : FinDist Ω} {P : Ω → Finset V} (h : PackingTail n p P) :
    p.prob (fun ω => ∃ i, ¬ Clean (passes M (P ω)) (M i)) ≤
      4 * n * exp (-100 * Lparam n) := by
  have hb (x) (hx : MenuBound n x) :
      p.prob (fun ω => ¬ passes M (P ω) x) ≤ exp (-300 * Lparam n) := by
    obtain ⟨a,b⟩ := sample_bound M hn hl hx
    simpa [passes,not_le] using small_sample hn h _ a b
  refine (prob_exists p (fun i ω => ¬ Clean (passes M (P ω)) (M i))).trans ?_
  refine (sum_cap _ (a := 16 * (n+1 : ℝ) * exp (-300 * Lparam n)) (b := n)
    (by positivity) (by simp; exact (card_le_univ R).trans hnV)
    (fun i _ => clean_prob p _ (by positivity) hb (M i))).trans ?_
  exact le_trans (by ring_nf; exact le_rfl) (lemma_3_5_claim1_union hn).le

end Sampling


/-! ### Finite sequential sampling and changing one turn -/

private def pureLaw (o : Ω) : FinDist Ω where
  w x := if x = o then 1 else 0
  nonneg _ := by split <;> norm_num
  sum_one := by simp

private lemma pure_avg (o : Ω) (f : Ω → ℝ) : (pureLaw o).expect f = f o := by
  simp [pureLaw,FinDist.expect,ite_mul]

section Sequence
variable {m : ℕ} {A : Fin m → Type u} [∀ i, Fintype (A i)]

private abbrev State (A : Fin m → Type u) := ∀ i, A i

private structure Kernel (A : Fin m → Type u) [∀ i, Fintype (A i)] where
  law : ∀ i, State A → FinDist (A i)
  past : ∀ i x y, (∀ j, j < i → x j = y j) → law i x = law i y

private def step (K : Kernel A) (i : Fin m) (f : State A → ℝ) (x : State A) :=
  (K.law i x).expect fun a => f (Function.update x i a)

private def Prefix (i : Fin m) (f : State A → ℝ) :=
  ∀ x y : State A, (∀ j, j ≤ i → x j = y j) → f x = f y

private def Follows (K : Kernel A) (p : FinDist (State A)) (s : Finset (Fin m)) :=
  ∀ i ∈ s, ∀ f, Prefix i f → p.expect f = p.expect (step K i f)

private lemma step_prefix (K : Kernel A) {i : Fin m} {f : State A → ℝ} (h : Prefix i f) :
    Prefix i (step K i f) := by
  intro x y e
  unfold step
  rw [K.past i x y (fun j hj => e j hj.le)]
  congr 1
  funext a
  apply h
  intro j hj
  by_cases ha : j = i
  · subst j; simp
  · simp [Function.update_of_ne ha,e j hj]

private lemma step_eq (K : Kernel A) {i j : Fin m} (h : i < j)
    {f : State A → ℝ} (hf : Prefix i f) : step K j f = f := by
  funext x
  have he (a : A j) : f (Function.update x j a) = f x :=
    hf _ _ fun k hk => Function.update_of_ne (hk.trans_lt h).ne _ _
  simp [step,he,FinDist.expect_const]

private def advance (p : FinDist (State A)) (K : Kernel A) (i : Fin m) :=
  (p.bind (K.law i)).map fun z => Function.update z.1 i z.2

private lemma advance_avg (p : FinDist (State A)) (K : Kernel A) (i : Fin m) (f) :
    (advance p K i).expect f = p.expect (step K i f) := by
  unfold advance
  rw [map_avg]
  simp only [FinDist.expect,FinDist.bind,step,Fintype.sum_prod_type,mul_sum,mul_assoc]

private lemma advance_follows {s : Finset (Fin m)} {p : FinDist (State A)} {K : Kernel A}
    (hp' : Follows K p s) (i : Fin m) (hi : ∀ j ∈ s, j < i) :
    Follows K (advance p K i) (insert i s) := by
  intro j hj f hf
  rw [advance_avg,advance_avg]
  rcases mem_insert.mp hj with rfl|hj
  · have eq (x : State A) (a : A j) : step K j f (Function.update x j a) = step K j f x := by
      unfold step
      rw [K.past j _ x (fun k hk => Function.update_of_ne hk.ne _ _)]
      simp
    have he : step K j (step K j f) = step K j f := by
      funext x
      change (K.law j x).expect (fun a => step K j f (Function.update x j a)) = _
      simp_rw [eq,FinDist.expect_const]
    exact congrArg p.expect he.symm
  · rw [step_eq K (hi j hj) hf,step_eq K (hi j hj) (step_prefix K hf)]
    exact hp' _ hj f hf

/-- Changing one kernel costs a density factor only on trajectories that use
its specified outcome. Before that turn the two laws coincide. -/
private def Compare (s : Finset (Fin m)) (p : Kernel A → FinDist (State A)) :=
  ∀ (K L : Kernel A) (k : Fin m) (a : A k) (c : ℝ), 0 ≤ c →
    (∀ i ∈ s, i ≠ k → K.law i = L.law i) →
    (∀ x, (K.law k x).w a ≤ c * (L.law k x).w a) →
    (k ∈ s → ∀ f : State A → ℝ, (∀ x, 0 ≤ f x) → (∀ x, x k ≠ a → f x = 0) →
      (p K).expect f ≤ c * (p L).expect f) ∧
    (k ∉ s → p K = p L)

private lemma advance_compare {s : Finset (Fin m)} {p : Kernel A → FinDist (State A)}
    (hp' : Compare s p) (i : Fin m) (hi : ∀ j ∈ s, j < i) :
    Compare (insert i s) (fun K => advance (p K) K i) := by
  intro K L k a c hc he hb
  have h := hp' K L k a c hc (fun j hj => he j (mem_insert_of_mem hj)) hb
  constructor
  · intro hk f hf hz
    rw [advance_avg,advance_avg]
    by_cases e : i = k
    · subst i
      rw [h.2 (fun h' => (hi k h').false),← FinDist.expect_const_mul]
      apply FinDist.expect_mono
      intro x
      have eq (J : Kernel A) : step J k f x =
          (J.law k x).w a * f (Function.update x k a) := by
        unfold step FinDist.expect
        rw [sum_eq_single a]
        · intro b _ hba
          dsimp
          rw [hz (Function.update x k b) (by simpa using hba),mul_zero]
        · simp
      rw [eq,eq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb x) (hf _)
    · have eq : step K i f = step L i f := by
        unfold step; rw [he i (mem_insert_self _ _) e]
      rw [eq]
      apply h.1 ((mem_insert.mp hk).resolve_left (Ne.symm e)) _
        (fun x => avg_nn _ fun _ => hf _)
      intro x hx
      have h₀ (b : A i) : f (Function.update x i b) = 0 :=
        hz _ (by rwa [Function.update_of_ne (Ne.symm e)])
      simp [h₀,FinDist.expect_const]
  · intro hk
    simp only [mem_insert,not_or] at hk
    dsimp only [advance]
    rw [h.2 hk.2,he i (mem_insert_self _ _) (Ne.symm hk.1)]

private lemma sequential (x₀ : State A) :
    ∃ p : Kernel A → FinDist (State A), (∀ K, Follows K (p K) univ) ∧ Compare univ p := by
  suffices aux : ∀ s, ∃ p : Kernel A → FinDist (State A),
      (∀ K, Follows K (p K) s) ∧ Compare s p from aux _
  intro s
  induction s using induction_on_max with
  | empty => exact ⟨fun _ => pureLaw x₀,by simp [Follows],by simp [Compare]⟩
  | insert i s hi ih =>
    obtain ⟨p,hp',hc⟩ := ih
    exact ⟨fun K => advance (p K) K i,fun K => advance_follows (hp' K) i hi,
      advance_compare hc i hi⟩

private lemma follows_pos {K : Kernel A} {p : FinDist (State A)} (h : Follows K p univ)
    {x : State A} (hx : 0 < p.w x) (i : Fin m) : 0 < (K.law i x).w (x i) := by
  by_contra! he
  let f := fun y : State A => flag ((K.law i y).w (y i) ≤ 0)
  have pref : Prefix i f := by
    intro y z e
    unfold f
    rw [K.past i y z (fun j hj => e j hj.le),e i le_rfl]
  have hz (y) : step K i f y = 0 := by
    apply sum_eq_zero
    intro a _
    have eq := K.past i (Function.update y i a) y (fun j hj => Function.update_of_ne hj.ne _ _)
    simp only [f,flag,eq,Function.update_self]
    split
    · rename_i ha
      rw [le_antisymm ha ((K.law i y).nonneg _),zero_mul]
    · ring
  have hh := h i (mem_univ _) f pref
  rw [funext hz,FinDist.expect_const] at hh
  have ha := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun y => p.w y * f y)
    (fun y _ => mul_nonneg (p.nonneg y) (by unfold f flag; split <;> norm_num))).mp hh x (mem_univ _)
  simp [f,flag,he,hx.ne'] at ha

private lemma follows_tail {K : Kernel A} {p : FinDist (State A)} (h : Follows K p univ)
    (X : ∀ i, A i → ℝ) (b : Fin m → ℝ)
    (hx : ∀ i a, X i a ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, 0 ≤ b i)
    (hm : ∀ i x, (K.law i x).expect (X i) ≤ b i) (t : ℝ) :
    p.prob (fun x => t ≤ ∑ i, X i (x i)) ≤ exp (∑ i, b i) * (2:ℝ)^(-t) := by
  apply exp_tail_martingale p (fun i x => X i (x i)) b (fun i _ => hx i _) hb rfl _ t
  intro i x₀
  let E := fun x : State A => ∀ j, j < i → X j (x j) = X j (x₀ j)
  let f := fun x : State A => if E x then X i (x i) else 0
  have same (x y : State A) (e : ∀ j, j < i → x j = y j) : E x = E y := by
    unfold E; congr! 3 with j hj
    rw [e j hj]
  have pref : Prefix i f := by
    intro x y e
    unfold f
    simp only [same x y (fun j hj => e j hj.le),e i le_rfl]
  change (∑ x ∈ univ.filter E, p.w x * X i (x i)) ≤ b i * ∑ x ∈ univ.filter E, p.w x
  have lhs : (∑ x ∈ univ.filter E, p.w x * X i (x i)) = p.expect f := by
    simp [FinDist.expect,f,sum_filter,mul_ite]
  rw [lhs,h i (mem_univ _) f pref,mul_sum,sum_filter]
  apply sum_le_sum
  intro x _
  have eq (a : A i) : f (Function.update x i a) = if E x then X i a else 0 := by
    simp only [f,same _ x (fun j hj => Function.update_of_ne hj.ne a x),Function.update_self]
  unfold step
  simp_rw [eq]
  by_cases e : E x
  · simp only [if_pos e]
    rw [if_pos (show ∀ j, j < i → X j (x j) = X j (x₀ j) from e),mul_comm (b i)]
    exact mul_le_mul_of_nonneg_left (hm i x) (p.nonneg x)
  · rw [if_neg (show ¬ ∀ j, j < i → X j (x j) = X j (x₀ j) from e)]
    simp [e,FinDist.expect_const]

end Sequence


private def draw (p : FinDist Ω) (E : Ω → Prop) : FinDist (Option Ω) := by
  by_cases h : 1/2 ≤ p.prob E
  · have he : 0 < p.prob E := by linarith
    refine ⟨fun o => o.elim 0 (fun a => if E a then p.w a / p.prob E else 0),?_,?_⟩
    · rintro (_|a)
      · exact le_rfl
      · simp only [Option.elim_some]; split
        · exact div_nonneg (p.nonneg _) he.le
        · exact le_rfl
    · rw [Fintype.sum_option]
      simp only [Option.elim_none,Option.elim_some,zero_add]
      have eq (a) : (if E a then p.w a / p.prob E else 0) =
          (if E a then p.w a else 0) / p.prob E := by split <;> simp
      simp_rw [eq,sum_over]
      exact div_self he.ne'
  · exact pureLaw none

private lemma draw_le (p : FinDist Ω) (E : Ω → Prop) (s : Ω) :
    (draw p E).w (some s) ≤ 2 * p.w s := by
  unfold draw
  split
  · rename_i h
    simp only [Option.elim_some]
    split
    · rw [div_le_iff₀ (by linarith : 0 < p.prob E)]
      nlinarith [p.nonneg s]
    · linarith [p.nonneg s]
  · simp [pureLaw,p.nonneg]

private lemma draw_some (p : FinDist Ω) (E : Ω → Prop) {s : Ω}
    (h : 0 < (draw p E).w (some s)) : E s := by
  unfold draw at h
  split at h
  · by_contra he; simp [he] at h
  · simp [pureLaw] at h

private lemma draw_none (p : FinDist Ω) (E : Ω → Prop)
    (h : 0 < (draw p E).w none) : p.prob E < 1/2 := by
  unfold draw at h
  split at h
  · simp at h
  · exact lt_of_not_ge (by assumption)

private lemma draw_avg (p : FinDist Ω) (E : Ω → Prop) (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (draw p E).expect (fun o => o.elim 0 f) ≤ 2 * p.expect f := by
  unfold FinDist.expect
  rw [Fintype.sum_option,mul_sum]
  simp only [Option.elim_none,Option.elim_some,mul_zero,zero_add]
  exact sum_le_sum fun i _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (draw_le p E i) (hf i)

private lemma overlap_cost (hn : 3 ≤ n) (M : ResourceMenu n Valid w) (s : M.Skel)
    {x : V → ℝ} (h : MenuBound n x) : dot x (M.frame s).cost ≤ etaParam n :=
  (lemma_3_3_overlap hn M s h).2.2.2.2.2.1.trans (overlap_le_eta hn)

private lemma cost_avg (M : ResourceMenu n Valid w) (x : V → ℝ) :
    M.σ.expect (fun s => dot x (M.frame s).cost) = dot x M.q := by
  unfold dot ResourceMenu.q
  simp_rw [mul_comm (x _)]
  exact (avg_dot M.σ (fun s => (M.frame s).cost) x).symm

section Skeletons

variable {m : ℕ} {r : Fin m → V} (M : ∀ i, ResourceMenu n Valid (r i))
  (P : Finset V) (ok : (V → ℝ) → Prop)

private abbrev Picks (i : Fin m) := Option (M i).Skel

private def eligible (i : Fin m) (z : State (Picks M)) (s : (M i).Skel) :=
  GoodFrame ok ((M i).frame s) ∧ Disjoint ((M i).frame s).skelRes P ∧
    ∀ j, j < i → ∃ t, z j = some t ∧
      Disjoint ((M i).frame s).skelRes ((M j).frame t).skelRes

private def normalRun : Kernel (Picks M) where
  law i z := draw (M i).σ (eligible M P ok i z)
  past := by
    intro i x y e
    congr 1
    funext s
    unfold eligible
    have eq : (∀ j, j < i → ∃ t, x j = some t ∧
        Disjoint ((M i).frame s).skelRes ((M j).frame t).skelRes) ↔
        ∀ j, j < i → ∃ t, y j = some t ∧
        Disjoint ((M i).frame s).skelRes ((M j).frame t).skelRes := by
      exact forall_congr' fun j => imp_congr_right fun hj => by rw [e j hj]
    rw [eq]

private def forceAt (K : Kernel (Picks M)) (k : Fin m) (s : (M k).Skel) : Kernel (Picks M) where
  law := Function.update K.law k (fun z =>
    if 0 < (K.law k z).w (some s) then pureLaw (some s) else pureLaw none)
  past := by
    intro i x y e
    by_cases h : i = k
    · subst i
      simp only [Function.update_self,K.past k x y e]
    · rw [Function.update_of_ne h,K.past i x y e]

private def inc (x : V → ℝ) (i : Fin m) (o : Picks M i) :=
  o.elim 0 (fun s => dot x ((M i).frame s).cost)

private def GoodDraw (z : State (Picks M)) (x : V → ℝ) :=
  ∑ i, inc M x i (z i) ≤ τ

private def budget (M : ∀ i, ResourceMenu n Valid (r i)) (P : Finset V) (ok : (V → ℝ) → Prop) :=
  ∀ x, MenuBound n x → ok x → (∑ v ∈ P, x v) + (∑ j, dot x (M j).q) ≤ δ

private lemma inc_bounds (hn : 3 ≤ n) {x : V → ℝ} (h : MenuBound n x)
    (i : Fin m) (o : Picks M i) : 0 ≤ inc M x i o ∧ inc M x i o ≤ etaParam n := by
  cases o with
  | none => exact ⟨le_rfl,(eta_pos n).le⟩
  | some s => exact ⟨dot_nn h.nn (cost_nn _),overlap_cost hn _ _ h⟩

/-- Mask the forced turn in the martingale and charge its worst possible
increment in the threshold. For the ordinary run the mask is empty. -/
private lemma run_mgf (hn : 3 ≤ n) (hb : budget M P ok) {x : V → ℝ} (h : MenuBound n x)
    (ho : ok x) (K : Kernel (Picks M)) (p : FinDist (State (Picks M))) (hp' : Follows K p univ)
    (E : Finset (Fin m)) (he : ∀ i ∉ E, K.law i = (normalRun M P ok).law i) :
    p.prob (fun z => ¬ GoodDraw M z x) ≤
      exp (((2:ℝ)^(-19:ℤ) - τ * log 2) / etaParam n) * (2:ℝ)^(E.card) := by
  let c := etaParam n
  have hc : 0 < c := eta_pos n
  let X := fun i (o : Picks M i) => if i ∈ E then (0:ℝ) else inc M x i o / c
  let b := fun i => 2 * dot x (M i).q / c
  have bn (i) : 0 ≤ b i := div_nonneg (mul_nonneg (by norm_num) (dot_nn h.nn (q_nn _))) hc.le
  have bx (i o) : X i o ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := inc_bounds M hn h i o
    unfold X; split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨div_nonneg h₁ hc.le,(div_le_one hc).mpr h₂⟩
  have mean (i z) : (K.law i z).expect (X i) ≤ b i := by
    by_cases e : i ∈ E
    · simpa [X,e,FinDist.expect_const] using bn i
    rw [he i e]
    have hh := draw_avg (M i).σ (eligible M P ok i z)
      (fun s => dot x ((M i).frame s).cost) (fun s => dot_nn h.nn (cost_nn _))
    rw [cost_avg] at hh
    change (draw (M i).σ _).expect _ ≤ _
    unfold FinDist.expect X b
    simp only [if_neg e,← mul_div_assoc,sum_over]
    exact div_le_div_of_nonneg_right hh hc.le
  refine (p.prob_mono ?_).trans ((follows_tail hp' X b bx bn mean (τ/c - E.card)).trans ?_)
  · intro z hz
    have hh (i) : inc M x i (z i) / c ≤ X i (z i) + charge E i := by
      by_cases e : i ∈ E
      · simpa [X,charge,e] using (div_le_one hc).mpr (inc_bounds M hn h i (z i)).2
      · simp [X,charge,e]
    have h' := sum_le_sum (s := univ) (fun i _ => hh i)
    rw [sum_over,sum_add_distrib,ch_mass] at h'
    exact sub_le_iff_le_add.mpr ((div_le_div_of_nonneg_right (lt_of_not_ge hz).le hc.le).trans h')
  · have bs : ∑ i, b i ≤ (2:ℝ)^(-19:ℤ) / c := by
      unfold b
      rw [sum_over,← mul_sum]
      apply div_le_div_of_nonneg_right _ hc.le
      have ht := hb x h ho
      have hs : 0 ≤ ∑ v ∈ P, x v := sum_nonneg fun v _ => h.nn _
      unfold δ at ht; norm_num at ht ⊢; linarith
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_add]
    have eq : (2:ℝ)^E.card = exp (log 2 * E.card) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    rw [eq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ ≤ _ / c + _
    exact (add_le_add_left bs _).trans_eq (by ring)


private def spoil (i : Fin m) (s : (M i).Skel) (z : State (Picks M)) :=
  z i = some s ∧ GoodFrame ok ((M i).frame s) ∧
    ∃ j, ¬ GoodDraw M z (((M i).frame s).req j).μ

private lemma forced_bound (hn : 3 ≤ n) (hb : budget M P ok)
    (p : Kernel (Picks M) → FinDist (State (Picks M))) (hp' : ∀ K, Follows K (p K) univ)
    (hc : Compare univ p) (i : Fin m) (s : (M i).Skel) :
    (p (normalRun M P ok)).prob (spoil M ok i s) ≤
      2 * (M i).σ.w s * (n * exp (-200 * Lparam n)) := by
  let K := normalRun M P ok
  let L := forceAt M K i s
  have diff (j) (hj : j ≠ i) : K.law j = L.law j := by
    simp [L,forceAt,Function.update_of_ne hj]
  have wt (z) : (K.law i z).w (some s) ≤ 2 * (M i).σ.w s * (L.law i z).w (some s) := by
    have he : L.law i z = if 0 < (K.law i z).w (some s) then pureLaw (some s) else pureLaw none :=
      by simp only [L,forceAt,Function.update_self]
    rw [he]
    split
    · simp only [pureLaw,if_true,mul_one]
      exact draw_le (M i).σ (eligible M P ok i z) s
    · exact le_trans (le_of_not_gt (by assumption))
        (mul_nonneg (mul_nonneg (by norm_num) ((M i).σ.nonneg _)) (FinDist.nonneg _ _))
  have nn := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ((M i).σ.nonneg s)
  have cmp := (hc K L i (some s) _ nn (fun j _ => diff j) wt).1 (mem_univ _)
    (fun z => flag (spoil M ok i s z)) (by intro z; unfold flag; split <;> norm_num)
    (fun z h => if_neg (fun e => h e.1))
  rw [prob_flag,prob_flag] at cmp
  refine cmp.trans (mul_le_mul_of_nonneg_left ?_ nn)
  let F := (M i).frame s
  let E := fun j z => ok (F.req j).μ ∧ ¬ GoodDraw M z (F.req j).μ
  refine ((p L).prob_mono (E₂ := fun z => ∃ j, E j z) ?_).trans ((prob_exists _ E).trans ?_)
  · rintro z ⟨_,ho,j,hj⟩
    exact ⟨j,ho j,hj⟩
  apply sum_cap _ (by positivity) (by simp; exact F.ltn.le)
  intro j _
  by_cases he : ok (F.req j).μ
  · have hh := run_mgf M P ok hn hb (x := (F.req j).μ) (F.req j).bound he L (p L)
      (hp' L) {i} (fun k hk => (diff k (by simpa using hk)).symm)
    refine ((p L).prob_mono (fun z h => h.2)).trans (hh.trans ?_)
    rw [card_singleton,pow_one,mul_comm]
    exact (lemma_3_5_claim2_exp2 hn).le
  · simp [E,he,FinDist.prob,(exp_pos _).le]

private lemma run_success (hn : 3 ≤ n) (hm : m ≤ n) (hb : budget M P ok)
    (clean : ∀ i, Clean ok (M i)) :
    ∃ z : State (Picks M), (∀ i, 0 < ((normalRun M P ok).law i z).w (z i)) ∧
      (∀ i, GoodDraw M z (M i).a) ∧ ∀ i s, ¬ spoil M ok i s z := by
  obtain ⟨p,hp',hc⟩ := sequential (A := Picks M) (fun _ => none)
  let K := normalRun M P ok
  let A := fun i z => ¬ GoodDraw M z (M i).a
  let B := fun i z => ∃ s, spoil M ok i s z
  have sm : ((univ : Finset (Fin m)).card : ℝ) ≤ n := by simpa
  have ha : (p K).prob (fun z => ∃ i, A i z) ≤ n * exp (-300 * Lparam n) := by
    refine (prob_exists _ A).trans (sum_cap _ (by positivity) sm ?_)
    intro i _
    have hh := run_mgf M P ok hn hb (x := (M i).a) (M i).bound (clean i).1 K (p K)
      (hp' K) ∅ (fun _ _ => rfl)
    rw [card_empty,pow_zero,mul_one] at hh
    exact hh.trans (lemma_3_5_claim2_exp1 hn).le
  have hb' : (p K).prob (fun z => ∃ i, B i z) ≤
      n * (2 * (n * exp (-200 * Lparam n))) := by
    refine (prob_exists _ B).trans (sum_cap _ (by positivity) sm ?_)
    intro i _
    refine (prob_exists _ (spoil M ok i)).trans
      ((sum_le_sum (fun s _ => forced_bound M P ok hn hb p hp' hc i s)).trans ?_)
    rw [← sum_mul,← mul_sum,(M i).σ.sum_one,mul_one]
  have h := ((p K).prob_union_le (fun z => ∃ i, A i z) (fun z => ∃ i, B i z)).trans
    (add_le_add ha hb')
  obtain ⟨z,hz,he⟩ := (p K).exists_of_prob_lt_one (h.trans_lt (by
    linarith only [lemma_3_5_claim2_total hn]))
  exact ⟨z,follows_pos (hp' K) hz,fun i => by_contra fun hi => he (.inl ⟨i,hi⟩),
    fun i s hs => he (.inr ⟨i,s,hs⟩)⟩

end Skeletons

omit [Fintype V] in
private lemma hit_bound (p : FinDist Ω) (A : Ω → Finset V) (S : Finset V) :
    p.prob (fun i => ¬ Disjoint (A i) S) ≤ ∑ v ∈ S, p.expect (fun i => charge (A i) v) := by
  rw [avg_sum p S (fun i => charge (A i)),← prob_flag]
  apply p.expect_mono
  intro i
  unfold flag
  split
  · rename_i h
    obtain ⟨v,hv,hs⟩ := not_disjoint_iff.mp h
    exact (show (1:ℝ) = charge (A i) v by simp [charge,hv]).trans_le
      (single_le_sum (f := charge (A i)) (fun _ _ => ch_nn _ _) hs)
  · exact sum_nonneg fun _ _ => ch_nn _ _

omit [Fintype V] in
private lemma union_mass {I : Type*} [Fintype I] (P : Finset V) (S : I → Finset V)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    ∑ v ∈ P ∪ univ.biUnion S, x v ≤ (∑ v ∈ P, x v) + ∑ i, ∑ v ∈ S i, x v := by
  have hu (A B : Finset V) : ∑ v ∈ A ∪ B, x v ≤ (∑ v ∈ A, x v) + ∑ v ∈ B, x v :=
    (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) (fun v _ => hx v))).trans_eq sum_union_inter
  refine (hu _ _).trans (add_le_add_right ?_ _)
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (hu _ _).trans (add_le_add_right ih _)

section Selection
variable {m : ℕ} {r : Fin m → V} (M : ∀ i, ResourceMenu n Valid (r i))
  (P : Finset V) (ok : (V → ℝ) → Prop)

private def chosen (z : State (Picks M)) (i : Fin m) : Finset V :=
  (z i).elim ∅ fun s => ((M i).frame s).skelRes

private lemma union_test (hb : budget M P ok) {x : V → ℝ} (h : MenuBound n x)
    (ho : ok x) {z : State (Picks M)} (hg : GoodDraw M z x) :
    ∑ v ∈ P ∪ univ.biUnion (chosen M z), x v ≤ δ + τ := by
  have h₁ := (le_add_of_nonneg_right (sum_nonneg (s := univ)
    (fun i _ => dot_nn h.nn (q_nn (M i))))).trans (hb x h ho)
  refine (union_mass _ _ h.nn).trans (add_le_add h₁ (le_trans ?_ hg))
  apply sum_le_sum
  intro i _
  unfold chosen inc
  cases z i with
  | none => simp
  | some s =>
    simp only [Option.elim_some,dot,MenuFrame.cost,mul_add,sum_add_distrib]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun v _ => mul_nonneg (h.nn v) (b_nn _ _))
    simp_rw [mul_comm (x _),ch_dot]
    exact le_rfl

private lemma no_stop (hb : budget M P ok) (clean : ∀ i, Clean ok (M i))
    {z : State (Picks M)} (hz : ∀ i, 0 < ((normalRun M P ok).law i z).w (z i))
    (hg : ∀ i, GoodDraw M z (M i).a) (i : Fin m) : ∃ s, z i = some s := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hh := hz i
    cases e : z i with
    | some s => exact ⟨s,rfl⟩
    | none =>
      rw [e] at hh
      have hm := draw_none (M i).σ (eligible M P ok i z) hh
      let S := P ∪ univ.biUnion (chosen M z)
      let bad := fun s => ¬ GoodFrame ok ((M i).frame s)
      let hit := fun s => ¬ Disjoint ((M i).frame s).skelRes S
      have hh' : (M i).σ.prob hit ≤ δ + τ :=
        (hit_bound _ (fun s => ((M i).frame s).skelRes) S).trans
          (union_test M P ok hb (M i).bound (clean i).1 (hg i))
      have hsub (s) (he : ¬ eligible M P ok i z s) : bad s ∨ hit s := by
        by_contra! h'
        have ha : Disjoint ((M i).frame s).skelRes S := not_not.mp h'.2
        refine he ⟨not_not.mp h'.1,ha.mono_right subset_union_left,?_⟩
        intro j hj
        obtain ⟨t,ht⟩ := ih j hj
        refine ⟨t,ht,ha.mono_right (Subset.trans ?_ subset_union_right)⟩
        have hs := subset_biUnion_of_mem (chosen M z) (mem_univ j)
        simpa only [chosen,ht,Option.elim_some] using hs
      have hg' := ((M i).σ.prob_mono hsub).trans
        (((M i).σ.prob_union_le bad hit).trans (add_le_add (clean i).2 hh'))
      rw [FinDist.prob_compl] at hg'
      have ht : 1/16 + δ + τ < 1/2 := lemma_3_5_mass.1
      linarith


private lemma select_skeletons (hn : 3 ≤ n) (hm : m ≤ n) (hb : budget M P ok)
    (clean : ∀ i, Clean ok (M i)) :
    ∃ s : ∀ i, (M i).Skel,
      (∀ i, Disjoint ((M i).frame (s i)).skelRes P) ∧
      Pairwise (fun i j => Disjoint ((M i).frame (s i)).skelRes ((M j).frame (s j)).skelRes) ∧
      ∀ i j, let x := (((M i).frame (s i)).req j).μ
             (∑ v ∈ P ∪ univ.biUnion (fun k => ((M k).frame (s k)).skelRes), x v) ≤ δ + τ ∧
             ∑ k, dot x ((M k).frame (s k)).b ≤ τ := by
  obtain ⟨z,hz,hg,hs⟩ := run_success M P ok hn hm hb clean
  choose s he using no_stop M P ok hb clean hz hg
  have el (i) : eligible M P ok i z (s i) := by
    have h := hz i
    rw [he] at h
    exact draw_some _ _ h
  have sep (i j) (h : i < j) :
      Disjoint ((M j).frame (s j)).skelRes ((M i).frame (s i)).skelRes := by
    obtain ⟨t,ht,hd⟩ := (el j).2.2 i h
    rw [he] at ht
    rwa [Option.some.inj ht]
  refine ⟨s,fun i => (el i).2.1,fun {i j} h => (lt_or_gt_of_ne h).elim
    (fun a => (sep i j a).symm) (sep j i),?_⟩
  intro i j
  let C := ((M i).frame (s i)).req j
  have hd : GoodDraw M z C.μ := by
    by_contra bad
    exact hs i (s i) ⟨he i,(el i).1,j,bad⟩
  constructor
  · have eq : chosen M z = fun k => ((M k).frame (s k)).skelRes := by
      funext k; simp [chosen,he]
    simpa only [eq] using
      union_test M P ok hb (x := C.μ) C.bound ((el i).1 j) hd
  · refine le_trans ?_ hd
    refine sum_le_sum fun k _ => ?_
    rw [he]
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (ch_nn _ _)) (C.bound.nn v)

end Selection

/-! ### Selecting the chord representatives -/

section Chords
variable {I : Type*} [Fintype I] (C : I → ChordLaw n V) (S : Finset V)

/-- Sum of the original expected intersection sizes with a fixed option. -/
private def pressure (U : Finset V) := ∑ j, ∑ v ∈ U, (C j).μ v

private lemma pressure_avg (i : I) :
    (C i).ν.expect (fun o => pressure C o.val) = ∑ j, dot (C i).μ (C j).μ := by
  unfold pressure
  rw [← avg_sum (C i).ν univ (fun o j => ∑ v ∈ o.val, (C j).μ v)]
  apply sum_congr rfl
  intro j _
  unfold dot ChordLaw.μ
  rw [avg_dot (C i).ν (fun o => charge o.val)]
  simp_rw [ch_dot]

private def conflict (I : Type*) (V : Type*) [DecidableEq V] : SimpleGraph (I × Finset V) where
  Adj x y := x.1 ≠ y.1 ∧ ¬ Disjoint x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2 e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma condition_half (p : FinDist Ω) (E : Ω → Prop)
    (h : p.prob (fun o => ¬ E o) ≤ δ + τ) :
    ∃ q : FinDist Ω, q.prob (fun o => ¬ E o) = 0 ∧
      ∀ f : Ω → ℝ, (∀ o, 0 ≤ f o) → q.expect f ≤ 2 * p.expect f := by
  rw [FinDist.prob_compl] at h
  have he : 1/2 ≤ p.prob E := by
    have ht : 1/2 < 1 - δ - τ := lemma_3_5_mass.2.1
    linarith
  have hp' : 0 < p.prob E := by linarith
  let q : FinDist Ω := {
    w := fun o => (if E o then p.w o else 0) / p.prob E
    nonneg := fun o => div_nonneg (by split; exact p.nonneg _; exact le_rfl) hp'.le
    sum_one := by rw [sum_over]; exact div_self hp'.ne' }
  refine ⟨q,?_,?_⟩
  · apply sum_eq_zero
    intro o _
    by_cases e : E o <;> simp [q,e]
  · intro f hf
    unfold FinDist.expect
    rw [mul_sum]
    apply sum_le_sum
    intro o _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hf o)
    dsimp only [q]
    split
    · rw [div_le_iff₀ hp']; nlinarith [p.nonneg o]
    · simp [p.nonneg]

private def collisions (p : ∀ i, FinDist (C i).opt) (y : I × Finset V) :=
  ∑ i, (p i).prob (fun o => (conflict I V).Adj (i,o.val) y)

private def retained (p : ∀ i, FinDist (C i).opt) (i : I) (o : (C i).opt) :=
  Disjoint o.val S ∧ collisions C p (i,o.val) ≤ 1/4

private lemma retained_mass (p : ∀ i, FinDist (C i).opt)
    (off : ∀ i, (p i).prob (fun o => ¬ Disjoint o.val S) = 0)
    (dom : ∀ i f, (∀ o, 0 ≤ f o) → (p i).expect f ≤ 2 * (C i).ν.expect f)
    (i : I) (hp' : ∑ j, dot (C i).μ (C j).μ ≤ τ) :
    1/2 ≤ (p i).prob (retained C S p i) := by
  have nn (o : (C i).opt) : 0 ≤ collisions C p (i,o.val) :=
    sum_nonneg fun j _ => (p j).prob_nonneg _
  have le (o : (C i).opt) : collisions C p (i,o.val) ≤ 2 * pressure C o.val := by
    unfold pressure
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    refine ((p j).prob_mono (fun a h => h.2)).trans
      ((hit_bound (p j) (fun a => a.val) o.val).trans ?_)
    rw [mul_sum]
    exact sum_le_sum fun v _ => dom j _ (fun a => ch_nn _ _)
  have he := (p i).expect_mono le
  rw [FinDist.expect_const_mul] at he
  have h₀ := dom i (fun o => pressure C o.val)
    (fun o => sum_nonneg fun j _ => sum_nonneg fun v _ => (C j).bound.nn v)
  rw [pressure_avg] at h₀
  have hm := (p i).markov nn (show (0:ℝ)<1/4 by norm_num)
  have hu := (p i).prob_union_le (fun o => ¬ Disjoint o.val S)
    (fun o => 1/4 ≤ collisions C p (i,o.val))
  have hh : (p i).prob (fun o => ¬ retained C S p i o) ≤ _ :=
    le_trans ((p i).prob_mono (fun o ho => or_iff_not_imp_left.mpr
      fun h₁ => le_of_not_ge fun h₂ => ho ⟨not_not.mp h₁,h₂⟩)) hu
  rw [FinDist.prob_compl,off] at hh
  have hg : 16 * τ < 1/8 := lemma_3_5_mass.2.2
  linarith

private def options [DecidableEq I] (p : ∀ i, FinDist (C i).opt) (i : I) :
    Finset (I × Finset V) :=
  (univ.filter (retained C S p i)).image fun o => (i,o.val)

private lemma chord_select [DecidableEq I]
    (hs : ∀ i, ∑ v ∈ S, (C i).μ v ≤ δ + τ) (hp' : ∀ i, ∑ j, dot (C i).μ (C j).μ ≤ τ) :
    ∃ f : ∀ i, (C i).opt, (∀ i, Disjoint (f i).val S) ∧
      Pairwise (fun i j => Disjoint (f i).val (f j).val) := by
  choose p off hdom using fun i => condition_half (C i).ν (fun o => Disjoint o.val S)
    ((hit_bound (C i).ν (fun o => o.val) S).trans (hs i))
  let J := conflict I V
  let opts := options C S p
  -- Restrict the conflict graph to retained options, including in dominating sets.
  let K : SimpleGraph (I × Finset V) := {
    Adj := fun x y => J.Adj x y ∧ x ∈ opts x.1 ∧ y ∈ opts y.1
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have cap (y : I × Finset V) :
      ∑ i, (p i).prob (fun o => K.Adj (i,o.val) y) ≤ 1/4 := by
    by_cases e : y ∈ opts y.1
    · have h : collisions C p y ≤ 1/4 := by
        obtain ⟨o,ho,he⟩ := mem_image.mp e
        exact he ▸ (mem_filter.mp ho).2.2
      refine le_trans (sum_le_sum ?_) h
      intro i _
      exact (p i).prob_mono (fun o h => h.1)
    · have hz (i : I) (o : (C i).opt) : ¬ K.Adj (i,o.val) y := fun h => e h.2.2
      simp [FinDist.prob,hz]
  have dom (A : Finset I) (X D : Finset (I × Finset V)) (ha : ∀ i ∈ A, opts i ⊆ X)
      (_ : D ⊆ X) (hd : ∀ x ∈ X, ∃ y ∈ D, K.Adj x y) : 2 * A.card ≤ D.card := by
    let f := fun i y => (p i).prob (fun o => K.Adj (i,o.val) y)
    have hl (i) (hi : i ∈ A) : 1/2 ≤ ∑ y ∈ D, f i y := by
      refine (retained_mass C S p off hdom i (hp' i)).trans ?_
      refine le_trans ((p i).prob_mono ?_) ((p i).prob_biUnion_le D
        (fun y o => K.Adj (i,o.val) y))
      intro o ho
      exact hd _ (ha i hi (mem_image.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,ho⟩,rfl⟩))
    have hu (y) : ∑ i ∈ A, f i y ≤ 1/4 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun i _ _ => (p i).prob_nonneg _)).trans (cap y)
    have hh := sum_le_sum hl
    rw [sum_comm (s := A) (t := D)] at hh
    have h := hh.trans (sum_le_sum (s := D) fun y _ => hu y)
    simp only [sum_const,nsmul_eq_mul] at h
    have hr : 2 * (A.card : ℝ) ≤ D.card := by linarith
    exact_mod_cast hr
  obtain ⟨g,hg,hd⟩ := lemma_2_4_representatives_conflict opts K dom
  choose f hf he using fun i => mem_image.mp (hg i)
  refine ⟨f,fun i => (mem_filter.mp (hf i)).2.1,?_⟩
  intro i j hij
  by_contra h
  apply hd hij
  rw [← he,← he]
  have mem (k) : (k,(f k).val) ∈ opts k := by rw [he]; exact hg k
  exact ⟨⟨hij,h⟩,mem i,mem j⟩
end Chords


/-! ### Assembly and physical switch corollaries -/

/-- A resource support for each requested root, with disjoint supports inside the
available set. The validity predicate carries the physical realization. -/
def ExistsDisjointRealizations (Valid : V → Finset V → Prop) (R S : Finset V) :=
  ∃ U : R → Finset V, (∀ i, Valid i.val (U i)) ∧ (∀ i, U i ⊆ S) ∧
    Pairwise (fun i j => Disjoint (U i) (U j))

private lemma complete_frames {m : ℕ} {r : Fin m → V}
    (F : ∀ i, MenuFrame n Valid (r i)) (P : Finset V) (hr : ∀ i, r i ∈ P)
    (hs : ∀ i, Disjoint (F i).skelRes P)
    (hd : Pairwise (fun i j => Disjoint (F i).skelRes (F j).skelRes))
    (ht : ∀ i j, let x := ((F i).req j).μ
                 (∑ v ∈ P ∪ univ.biUnion (fun k => (F k).skelRes), x v) ≤ δ + τ ∧
                 ∑ k, dot x (F k).b ≤ τ) :
    ∃ U : Fin m → Finset V, (∀ i, Valid (r i) (U i)) ∧ (∀ i, U i ⊆ univ \ P) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  let I := Σ i, Fin (F i).count
  let C := fun a : I => (F a.1).req a.2
  let S := P ∪ univ.biUnion (fun k => (F k).skelRes)
  have hc (a : I) : ∑ j, dot (C a).μ (C j).μ ≤ τ := by
    rw [Fintype.sum_sigma]
    refine le_trans (sum_le_sum ?_) (ht a.1 a.2).2
    intro i _
    unfold dot MenuFrame.b
    rw [sum_comm]
    simp only [C,mul_sum]
    exact le_rfl
  obtain ⟨f,hf,hg⟩ := chord_select C S (fun a => (ht a.1 a.2).1) hc
  let A := fun i => univ.biUnion fun j => (f ⟨i,j⟩).val
  have sub (i) : (F i).skelRes ⊆ S :=
    (subset_biUnion_of_mem (fun k => (F k).skelRes) (mem_univ i)).trans subset_union_right
  have off (i) : Disjoint (A i) S :=
    (disjoint_biUnion_left _ _ _).mpr fun j _ => hf ⟨i,j⟩
  refine ⟨fun i => (F i).skelRes ∪ A i,?_,?_,?_⟩
  · intro i
    exact (F i).realize (fun j => f ⟨i,j⟩)
      (fun j => (hf _).mono_right (insert_subset (mem_union_left _ (hr i)) (sub i)))
      (fun {j k} hjk => hg (show (⟨i,j⟩ : I) ≠ ⟨i,k⟩ by simpa))
  · intro i
    exact subset_sdiff.mpr ⟨subset_univ _,disjoint_union_left.mpr
      ⟨hs i,(off i).mono_right subset_union_left⟩⟩
  · intro i j hij
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd hij,
      (off j).symm.mono_left (sub i)⟩,disjoint_union_right.mpr
      ⟨(off i).mono_right (sub j),?_⟩⟩
    exact (disjoint_biUnion_left _ _ _).mpr fun k _ =>
      (disjoint_biUnion_right _ _ _).mpr fun l _ =>
        hg (show (⟨i,k⟩ : I) ≠ ⟨j,l⟩ from fun e => hij (congrArg Sigma.fst e))

private lemma pack_clean (hn : 3 ≤ n) (hnV : Fintype.card V ≤ n)
    {R : Finset V} (M : ∀ i : R, ResourceMenu n Valid i.val)
    (P : Finset V) (clean : ∀ i, Clean (passes M P) (M i)) :
    ExistsDisjointRealizations Valid (P ∩ R) (univ \ P) := by
  let m := Fintype.card ↥(P ∩ R)
  let e : Fin m ≃ ↥(P ∩ R) := (Fintype.equivFin _).symm
  let g := fun i : ↥(P ∩ R) => (⟨i.val,(mem_inter.mp i.property).2⟩ : R)
  let r := fun i => (e i).val
  let N : ∀ i, ResourceMenu n Valid (r i) := fun i => M (g (e i))
  have hm : m ≤ n := by simpa [m] using (card_le_univ (P ∩ R)).trans hnV
  have hb : budget N P (passes M P) := by
    intro x _ hx
    unfold passes weights at hx
    rw [sum_add_distrib,extend_sum P (fun i => dot x (M i).q)] at hx
    rw [e.sum_comp (fun i => dot x (M (g i)).q)]
    exact hx
  obtain ⟨s,hs,hd,ht⟩ := select_skeletons N P _ hn hm hb (fun i => clean (g (e i)))
  obtain ⟨U,hu,ha,hp'⟩ := complete_frames (fun i => (N i).frame (s i)) P
    (fun i => (mem_inter.mp (e i).property).1) hs hd ht
  refine ⟨fun i => U (e.symm i),?_,fun i => ha _,fun {_ _} h => hp' (e.symm.injective.ne h)⟩
  intro i
  simpa [r] using hu (e.symm i)

/-- Lemma 3.5. The sampled set may contain resources outside the set of menu roots. -/
theorem lemma_3_5_packing (hn : 3 ≤ n) (hnV : Fintype.card V ≤ n)
    {R : Finset V} (M : ∀ i : R, ResourceMenu n Valid i.val)
    (hl : MenuLoad n R M) (μ : FinDist Ω) (P : Ω → Finset V) (h : PackingTail n μ P) :
    μ.prob (fun ω => ¬ ExistsDisjointRealizations Valid (P ω ∩ R) (univ \ P ω)) ≤
      4 * n * exp (-100 * Lparam n) := by
  refine (μ.prob_mono ?_).trans (sampling M hn hnV hl h)
  intro ω he
  exact not_forall.mp (fun h' => he (pack_clean hn hnV M _ h'))

def PackedSwitches {W : Type v} [DecidableEq W] (G : SimpleGraph W)
    (R : Finset V) (root : V → W) (forbidden : Finset W) :=
  ∃ sw : ∀ i : R, Switch G (root i.val), (∀ i, Disjoint (sw i).support forbidden) ∧
    Pairwise (fun i j => Disjoint (sw i).support (sw j).support)

theorem lemma_3_5_local_packing (hn : 3 ≤ n) (hnV : Fintype.card V ≤ n)
    {G : SimpleGraph V} {R : Finset V}
    (M : ∀ i : R, ResourceMenu n (LocalRealization G) i.val)
    (hl : MenuLoad n R M) (μ : FinDist Ω) (P : Ω → Finset V) (h : PackingTail n μ P) :
    μ.prob (fun ω => ¬ PackedSwitches G (P ω ∩ R) id (P ω)) ≤
      4 * n * exp (-100 * Lparam n) := by
  refine (μ.prob_mono ?_).trans (lemma_3_5_packing hn hnV M hl μ P h)
  rintro ω fail ⟨U,hu,ha,hd⟩
  unfold LocalRealization at hu
  choose sw hs using hu
  exact fail ⟨sw,fun i => (subset_sdiff.mp (ha i)).2.mono_left (hs i),
    fun {i j} e => (hd e).mono (hs i) (hs j)⟩

omit [DecidableEq V] in
private lemma block_disjoint {W : Type v} [DecidableEq W] {G : SimpleGraph V} {J : SimpleGraph W}
    (B : IncidenceModel G J) {A C : Finset V} (h : Disjoint A C) :
    Disjoint (A.biUnion B.block) (C.biUnion B.block) :=
  (disjoint_biUnion_left _ _ _).mpr fun i hi =>
    (disjoint_biUnion_right _ _ _).mpr fun j hj =>
      B.apart i j (fun e => Finset.disjoint_left.mp h (e ▸ hi) hj)

/-- The entire physical block of each sampled resource is avoided. -/
theorem lemma_3_5_incidence_packing {W : Type v} [DecidableEq W]
    (hn : 3 ≤ n) (hnV : Fintype.card V ≤ n)
    {G : SimpleGraph V} {J : SimpleGraph W} (B : IncidenceModel G J) {R : Finset V}
    (M : ∀ i : R, ResourceMenu n B.Realizes i.val)
    (hl : MenuLoad n R M) (μ : FinDist Ω) (P : Ω → Finset V) (h : PackingTail n μ P) :
    μ.prob (fun ω => ¬ PackedSwitches J (P ω ∩ R) B.vertex ((P ω).biUnion B.block)) ≤
      4 * n * exp (-100 * Lparam n) := by
  refine (μ.prob_mono ?_).trans (lemma_3_5_packing hn hnV M hl μ P h)
  rintro ω fail ⟨U,hu,ha,hd⟩
  unfold IncidenceModel.Realizes at hu
  choose sw hs using hu
  exact fail ⟨sw,fun i => (block_disjoint B (subset_sdiff.mp (ha i)).2).mono_left (hs i),
    fun {i j} e => (block_disjoint B (hd e)).mono (hs i) (hs j)⟩

end
end PolylogToughness

