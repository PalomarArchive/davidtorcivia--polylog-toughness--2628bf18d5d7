module

public import Mathlib.Combinatorics.Pigeonhole
public import PolylogToughness.Elementary
public import PolylogToughness.GirthEntropy
public import PolylogToughness.ParameterArith

@[expose] public section

/-! # Colored block rings and layer counting

The ring data give the interface matchings and an internal walk-distance condition.
Layer counting uses only the coloring, the interfaces, and the switch lower bound.
The construction below proves these hypotheses simultaneously.
-/

namespace PolylogToughness
open SimpleGraph Finset Real Filter
open scoped Classical
noncomputable section

def ringGirth (N : ℕ) := ⌊log N / (2000 * log (log N))⌋₊

abbrev RingVertex (N : ℕ) := Fin N × Fin N
abbrev RingPort (a : ℕ) := Bool × Fin (8 * a)

/-- The first coordinate identifies the block. The two sides of a matching use
colors 0 and 1, corresponding to classes 1 and 2 in the paper. -/
structure BlockRing {N : ℕ} (G : SimpleGraph (RingVertex N)) (a q : ℕ) where
  block : SimpleGraph (Fin N)
  color : Fin N → Fin (64 * a)
  proper : ∀ u v, block.Adj u v → color u ≠ color v
  port : RingPort a ↪ Fin N
  side : ∀ t, (color (port t)).val = if t.1 then 1 else 0
  spaced : ∀ i j, i ≠ j → ∀ p : block.Walk (port i) (port j), q ≤ p.length
  next : Equiv.Perm (Fin N)
  step : ∀ i, (next i).val = if i.val + 1 < N then i.val + 1 else 0
  edges : ∀ x y, G.Adj x y ↔
    (x.1 = y.1 ∧ block.Adj x.2 y.2) ∨
    (next x.1 = y.1 ∧ ∃ t, x.2 = port (true,t) ∧ y.2 = port (false,t)) ∨
    (next y.1 = x.1 ∧ ∃ t, y.2 = port (true,t) ∧ x.2 = port (false,t))

def RingSwitchBound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ w, ∀ sw : Switch G w, (q : ℝ) * (q - 1) / 18 - 1 ≤ (sw.support.card : ℝ)

def PrivateSwitches {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∃ sw : ∀ w : ↥U, Switch G w.val,
    (∀ w, Disjoint (sw w).support U) ∧ Pairwise (fun i j => Disjoint (sw i).support (sw j).support)

def ConnectedDominating {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (induceFinset G S).Connected ∧ ∀ v, v ∈ S ∨ ∃ w ∈ S, G.Adj v w

/-- Equality of the single-layer law with the image of independent Bernoulli coins. -/
def BernoulliMarginal {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]
    (μ : FinDist Ω) (R : Ω → Finset V) (p : ℝ) : Prop :=
  ∃ (hp : 0 < p) (h : p ≤ 1 / 2), ∀ E : Finset V → Prop,
    μ.prob (fun ω => E (R ω)) =
      (FinDist.pi (fun _ : V => FinDist.bernoulli p hp.le (by linarith))).prob
        (fun b => E (univ.filter fun v => b v = true))

variable {N a q r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma volume {G : SimpleGraph V} {U : Finset V} (hq : 16 ≤ q)
    (h : RingSwitchBound G q) (hs : PrivateSwitches G U) :
    (U.card : ℝ) * (q : ℝ)^2 ≤ 36 * Fintype.card V := by
  obtain ⟨sw,_,hd⟩ := hs
  have hc := card_le_univ (univ.biUnion fun i => (sw i).support)
  rw [card_biUnion (fun i _ j _ hij => hd hij)] at hc
  have hb : (q : ℝ)^2 ≤ 36 * ((q : ℝ) * (q - 1) / 18 - 1) := by
    have : (16 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  have H := sum_le_sum (s := univ) (fun i _ =>
    hb.trans (mul_le_mul_of_nonneg_left (h _ (sw i)) (by norm_num)))
  rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_sum] at H
  exact H.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))

omit [Fintype V] in
private lemma union_sum (R : Fin r → Finset V) (h : Pairwise fun i j => Disjoint (R i) (R j)) :
    ∑ i, ((R i).card : ℝ) = ((univ.biUnion R).card : ℝ) := by
  rw [card_biUnion (fun i _ j _ hij => h hij), Nat.cast_sum]

omit [Fintype V] [DecidableEq V] in
private lemma color_count {G : SimpleGraph V} {k : ℕ} (hc : IsColorable G k)
    (A : Finset V) {b d : ℝ}
    (he : ∀ I ⊆ A, IsIndepSet G I → b * I.card ≤ d) : b * A.card ≤ k * d := by
  obtain ⟨f,hf⟩ := hc
  have key (i : Fin k) : b * (A.filter fun v => f v = i).card ≤ d := by
    apply he _ (filter_subset _ _)
    intro x hx y hy _
    exact fun h => hf x y h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have h := sum_le_sum (s := univ) (fun i _ => key i)
  rw [← mul_sum, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise
    (show Set.MapsTo f ↑A ↑(univ : Finset (Fin k)) from fun _ _ => mem_univ _),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

private lemma scale :
    ∀ᶠ N : ℕ in atTop, 65536 ≤ N ∧ 1 ≤ log N ∧ 16 ≤ ringGirth N ∧
      0 < log (exp 1 * log ((N : ℝ)^2)) ∧
      log ((N : ℝ)^2) ≤ 8000 * ringGirth N * log (exp 1 * log ((N : ℝ)^2)) := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 65536, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/40000 by norm_num))]
    with n hn hx h
  have hy := log_pos (show 1 < log n by linarith)
  simp only [id, Real.norm_eq_abs, abs_of_pos hy, abs_of_pos (show 0 < log n by linarith)] at h
  have hq : 16 ≤ ringGirth n := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by
    norm_num; linarith))
  have hq' : (16 : ℝ) ≤ ringGirth n := by exact_mod_cast hq
  have hf := (div_lt_iff₀ (by positivity : 0 < 2000 * log (log n))).mp
    (show log n / (2000 * log (log n)) < ringGirth n + (1:ℝ) from Nat.lt_floor_add_one _)
  have hl : log (log n) ≤ log (exp 1 * log ((n : ℝ)^2)) := by
    apply log_le_log (by linarith)
    rw [log_pow]
    norm_num
    nlinarith [one_add_le_exp 1]
  refine ⟨hn, by linarith, hq, hy.trans_le hl, ?_⟩
  rw [log_pow] at hl ⊢
  norm_num at hl ⊢
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (ringGirth n : ℝ) by positivity)]

/-- Counting private supports and summing the expansion inequalities over color classes. -/
theorem lemma_8_3_correlated (c β : ℝ) (hc : 0 < c) (hb : 0 < β) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ log N ^ 10 →
    ∀ G : SimpleGraph (RingVertex N), IsColorable G (64*a) → RingSwitchBound G (ringGirth N) →
    ∀ r : ℕ, c * log ((N : ℝ)^2) ≤ r → ∀ R : Fin r → Finset (RingVertex N),
    Pairwise (fun i j => Disjoint (R i) (R j)) →
    let U := univ.biUnion R
    PrivateSwitches G U → ∀ T : Finset (RingVertex N), T.card ≤ 2 →
    (∀ I ⊆ (U ∪ T)ᶜ, IsIndepSet G I → ∀ i, β * I.card ≤ ((Gamma G I ∩ R i).card : ℝ)) →
    c₁ * log ((N : ℝ)^2)^3 / log (exp 1 * log ((N : ℝ)^2))^2 ≤ a := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp scale
  refine ⟨c*β/(128*36*8000^2), by positivity, n, ?_⟩
  intro N hN a ha _ G hG hs r hr R hd U hw T hT he
  obtain ⟨h0,hx,hq,hl,hL⟩ := hn N hN
  have hv := volume hq hs hw
  simp only [RingVertex, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hv
  have hA : (N : ℝ)^2 ≤ 2 * ((U ∪ T)ᶜ.card : ℝ) := by
    have H := card_add_card_compl (U ∪ T)
    simp only [RingVertex, Fintype.card_prod, Fintype.card_fin] at H
    have h1 : (U.card : ℝ) + 2 + (U ∪ T)ᶜ.card ≥ (N : ℝ)*N := by
      exact_mod_cast (show U.card + 2 + (U ∪ T)ᶜ.card ≥ N*N by
        have := card_union_le U T; omega)
    have h2 : (16 : ℝ) ≤ ringGirth N := by exact_mod_cast hq
    have h3 : (65536 : ℝ) ≤ N := by exact_mod_cast h0
    nlinarith [mul_le_mul_of_nonneg_left (show (256:ℝ) ≤ (ringGirth N : ℝ)^2 by
      nlinarith) (Nat.cast_nonneg (α := ℝ) U.card)]
  have H : (r : ℝ) * β * (U ∪ T)ᶜ.card ≤ (64*a : ℕ) * (U.card : ℝ) := by
    apply color_count hG
    intro I hI hi
    have h := sum_le_sum (s := univ) fun i _ => (he I hI hi i).trans
      (Nat.cast_le.mpr (card_le_card Finset.inter_subset_right))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, union_sum R hd] at h
    rw [mul_assoc]
    exact h
  push_cast at H
  have hℓ : 0 < log ((N : ℝ)^2) := by rw [log_pow]; norm_num; linarith
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (N : ℝ)^2 by positivity)
  calc
    _ = c * log ((N : ℝ)^2) * β * (N : ℝ)^2 * log ((N : ℝ)^2)^2 / (128*36*8000^2) := by ring
    _ ≤ r * β * (2 * ((U ∪ T)ᶜ.card : ℝ)) *
        (8000 * ringGirth N * log (exp 1 * log ((N : ℝ)^2)))^2 / (128*36*8000^2) := by gcongr
    _ = (r * β * ((U ∪ T)ᶜ.card : ℝ)) * (ringGirth N : ℝ)^2 *
        log (exp 1 * log ((N : ℝ)^2))^2 / (64*36) := by ring
    _ ≤ (64 * a * (U.card : ℝ)) * (ringGirth N : ℝ)^2 *
        log (exp 1 * log ((N : ℝ)^2))^2 / (64*36) := by gcongr
    _ = a * ((U.card : ℝ) * (ringGirth N : ℝ)^2) * log (exp 1 * log ((N : ℝ)^2))^2 / 36 := by ring
    _ ≤ a * (36 * (N : ℝ) * N) * log (exp 1 * log ((N : ℝ)^2))^2 / 36 := by
      rw [mul_assoc 36]; gcongr
    _ = _ := by ring

section Coins
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
private theorem independent_blocks (ν : ∀ i, FinDist (α i)) (A : Finset ι)
    (E F : (∀ a, α a) → Prop) (he : EventDepends A E) (hf : EventDepends Aᶜ F) :
    (FinDist.pi ν).prob (fun ω => E ω ∧ F ω) =
      (FinDist.pi ν).prob E * (FinDist.pi ν).prob F := by
  let μ := FinDist.pi ν
  let mix (x y : ∀ i, α i) := fun i => if i ∈ A then x i else y i
  let f (p : (∀ i, α i) × (∀ i, α i)) := (mix p.1 p.2, mix p.2 p.1)
  have hinv : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ A <;> simp [f, mix, hi]
  let e := hinv.toPerm
  have hw (x y : ∀ i, α i) : μ.w x * μ.w y = μ.w (mix x y) * μ.w (mix y x) := by
    simp only [μ, FinDist.pi, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ A <;> simp [mix, hi, mul_comm]
  let Z (P : (∀ i, α i) → Prop) (x : ∀ i, α i) := if P x then μ.w x else 0
  calc
    _ = ∑ p : (∀ i, α i) × (∀ i, α i), Z (fun x => E x ∧ F x) p.1 * μ.w p.2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, μ.sum_one, mul_one]
      rfl
    _ = ∑ p : (∀ i, α i) × (∀ i, α i), Z E p.1 * Z F p.2 := by
      apply Fintype.sum_equiv e
      rintro ⟨x,y⟩
      change Z (fun a => E a ∧ F a) x * μ.w y = Z E (mix x y) * Z F (mix y x)
      have h₁ := he (mix x y) x (fun i hi => by simp [mix, hi])
      have h₂ := hf (mix y x) x (fun i hi => by simp [mix, mem_compl.mp hi])
      by_cases hx : E x <;> by_cases hy : F x <;> simp [Z, h₁, h₂, hx, hy, hw x y]
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, ← sum_mul]; rfl

private lemma all_prob {J : Type*} (ν : ∀ i, FinDist (α i)) (D : J → Finset ι)
    (E : J → (∀ i, α i) → Prop) (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (he : ∀ i, EventDepends (D i) (E i)) (s : Finset J) :
    (FinDist.pi ν).prob (fun ω => ∀ j ∈ s, E j ω) = ∏ j ∈ s, (FinDist.pi ν).prob (E j) := by
  induction s using Finset.induction_on with
  | empty => simp [FinDist.prob, (FinDist.pi ν).sum_one]
  | @insert i s hi ih =>
    simp only [forall_mem_insert, prod_insert hi, ← ih]
    apply independent_blocks ν _ _ _ (he i)
    intro x y h
    exact forall_congr' fun j => forall_congr' fun hj => he j x y fun k hk =>
      h k (mem_compl.mpr fun hi' => disjoint_left.mp (hd (show i ≠ j by grind)) hi' hk)

private abbrev coins (V : Type*) [Fintype V] [DecidableEq V] {p : ℝ}
    (h : 0 ≤ p) (h' : p ≤ 1) := FinDist.pi (fun _ : V => FinDist.bernoulli p h h')

private lemma one_prob {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (v : V) :
    (coins V h h').prob (fun b => b v = true) = p := by
  let f (i : V) (b : Bool) := if i = v ∧ b = false then 0 else (FinDist.bernoulli p h h').w b
  calc
    _ = ∑ b : V → Bool, ∏ i, f i (b i) := by
      apply sum_congr rfl
      intro b _
      by_cases e : b v = true
      · rw [if_pos e]
        apply prod_congr rfl
        intro i _
        by_cases hi : i = v <;> simp [f, hi, e]
      · rw [if_neg e]
        exact (prod_eq_zero (mem_univ v) (by simp [f, e])).symm
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum _).symm
    _ = p := by
      rw [prod_eq_single v]
      · simp [f, FinDist.bernoulli]
      · intro i _ hi; simp [f, hi, FinDist.bernoulli]
      · simp

private lemma pairs_prob {J : Type*} [Fintype J] {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1)
    (f : J → Bool → V) (hi : ∀ i b j c, f i b = f j c → i = j ∧ b = c) :
    (coins V h h').prob (fun ω => ∀ i, ¬ (ω (f i false) = true ∧ ω (f i true) = true)) =
      (1 - p^2)^Fintype.card J := by
  let D (i : J) : Finset V := {f i false, f i true}
  let E (i : J) (ω : V → Bool) := ¬ (ω (f i false) = true ∧ ω (f i true) = true)
  have hd : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    simp only [D, mem_insert, mem_singleton]
    rintro _ (rfl|rfl) (e|e) <;> exact hij (hi _ _ _ _ e).1
  have he (i : J) : EventDepends (D i) (E i) := by
    intro x y e
    simp only [E, e _ (show f i false ∈ D i by simp [D]), e _ (show f i true ∈ D i by simp [D])]
  have hp (i : J) : (coins V h h').prob (E i) = 1 - p^2 := by
    unfold E
    rw [FinDist.prob_compl, independent_blocks (fun _ : V => FinDist.bernoulli p h h') {f i false}
      (fun ω => ω (f i false) = true) (fun ω => ω (f i true) = true),
      one_prob, one_prob, sq]
    · intro x y e; dsimp only; rw [e _ (mem_singleton_self _)]
    · intro x y e
      dsimp only
      rw [e (f i true) (mem_compl.mpr fun hm => Bool.noConfusion (hi _ _ _ _ (mem_singleton.mp hm)).2)]
  have H := all_prob (fun _ : V => FinDist.bernoulli p h h') D E hd he univ
  simp only [mem_univ, forall_const, hp, prod_const, card_univ] at H
  exact H

end Coins

omit [Fintype V] [DecidableEq V] in
private lemma propagate {G : SimpleGraph V} {x y : V} (hr : G.Reachable x y)
    (P : V → Prop) (h : ∀ x y, G.Adj x y → P x → P y) (hx : P x) : P y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hx
  | cons e _ ih => exact ih (h _ _ e hx)

namespace BlockRing
variable {G : SimpleGraph (RingVertex N)} (B : BlockRing G a q)

def first (j : Fin (N/3)) : Fin N := ⟨3*j.val, by omega⟩
def middle (j : Fin (N/3)) : Fin N := ⟨3*j.val+1, by omega⟩
def last (j : Fin (N/3)) : Fin N := ⟨3*j.val+2, by omega⟩

def endpoint (j : Fin (N/3)) (t : RingPort a) (b : Bool) : RingVertex N :=
  if b then (if t.1 then last j else first j, B.port (!t.1,t.2))
  else (middle j, B.port t)

theorem endpoint_injective (i j : Fin (N/3)) (t u : RingPort a) (b c : Bool)
    (e : B.endpoint i t b = B.endpoint j u c) : i = j ∧ t = u ∧ b = c := by
  rcases t with ⟨s,t⟩
  rcases u with ⟨d,u⟩
  cases b <;> cases c <;> cases s <;> cases d <;>
    simp [endpoint, first, middle, last, Fin.ext_iff] at e ⊢ <;> omega

private lemma crossing (j : Fin (N/3)) (S : Finset (RingVertex N))
    (h : (induceFinset G S).Connected) (x y : ↥S) (hx : x.val.1 = middle j)
    (hy : y.val.1 ≠ middle j) :
    ∃ t, B.endpoint j t false ∈ S ∧ B.endpoint j t true ∈ S := by
  have h1 : B.next (first j) = middle j := by
    apply Fin.ext; rw [B.step, if_pos (by unfold first; simp; omega)]; rfl
  have h2 : B.next (middle j) = last j := by
    apply Fin.ext; rw [B.step, if_pos (by unfold middle; simp; omega)]; rfl
  by_contra! hn
  apply hy
  refine propagate (h x y) (fun z => z.val.1 = middle j) ?_ hx
  intro z w had hz
  rcases (B.edges z.val w.val).mp had with e|⟨e,t,ez,ew⟩|⟨e,t,ew,ez⟩
  · exact e.1.symm.trans hz
  · have hw := e.symm.trans ((congrArg B.next hz).trans h2)
    exact (hn (true,t) (by simp [endpoint, ← hz, ← ez])
      (by simp [endpoint, ← hw, ← ew])).elim
  · have hw := B.next.injective (e.trans (hz.trans h1.symm))
    exact (hn (false,t) (by simp [endpoint, ← hz, ← ez])
      (by simp [endpoint, ← hw, ← ew])).elim

theorem hits_interface (hN : 16*a < N) (j : Fin (N/3)) (S : Finset (RingVertex N))
    (h : ConnectedDominating G S) :
    ∃ t, B.endpoint j t false ∈ S ∧ B.endpoint j t true ∈ S := by
  have hc : (univ.image B.port).card < (univ : Finset (Fin N)).card := by
    rw [card_image_of_injective _ B.port.injective]
    simp [RingPort]; omega
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card hc
  have hit (i : Fin N) : ∃ x : ↥S, x.val.1 = i := by
    rcases h.2 (i,v) with hm | ⟨w,hw,he⟩
    · exact ⟨⟨_,hm⟩,rfl⟩
    rcases (B.edges _ _).mp he with h'|⟨_,t,e,_⟩|⟨_,t,_,e⟩
    · exact ⟨⟨_,hw⟩,h'.1.symm⟩
    all_goals exact (hv (mem_image.mpr ⟨_,mem_univ _,e.symm⟩)).elim
  obtain ⟨x,hx⟩ := hit (middle j)
  obtain ⟨y,hy⟩ := hit (first j)
  exact B.crossing j S h.1 x y hx (by rw [hy]; simp [first,middle])

def interior (j : Fin (N/3)) : Finset (RingVertex N) :=
  (univ.image B.port)ᶜ.image (Prod.mk (middle j))

private lemma interior_card (j : Fin (N/3)) : (B.interior j).card = N-16*a := by
  unfold interior
  rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),card_compl,
    card_image_of_injective _ B.port.injective]
  simp [RingPort]; omega

def severed (j : Fin (N/3)) (b : RingVertex N → Bool) :=
  (∀ t, ¬ (b (B.endpoint j t false) = true ∧ b (B.endpoint j t true) = true)) ∧
    ¬ ∀ x ∈ B.interior j, ¬ b x = true

/-- A triple loses both interfaces while retaining an interior vertex of the middle block. -/
theorem severed_prob (j : Fin (N/3)) {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    (coins (RingVertex N) h h').prob (B.severed j) =
      (1-p^2)^(16*a) * (1-(1-p)^(N-16*a)) := by
  let ν := fun _ : RingVertex N => FinDist.bernoulli p h h'
  let μ := FinDist.pi ν
  let E (b : RingVertex N → Bool) :=
    ∀ t, ¬ (b (B.endpoint j t false) = true ∧ b (B.endpoint j t true) = true)
  let F (b : RingVertex N → Bool) := ¬ ∀ x ∈ B.interior j, ¬ b x = true
  have he : EventDepends (B.interior j)ᶜ E := by
    intro x y e
    have H (t b) : B.endpoint j t b ∉ B.interior j := by
      rintro hm
      obtain ⟨v,hv,eq⟩ := mem_image.mp hm
      have h2 := congrArg Prod.snd eq
      apply mem_compl.mp hv
      cases b <;> simp only [endpoint,Bool.false_eq_true,↓reduceIte] at h2 <;>
        exact mem_image.mpr ⟨_,mem_univ _,h2.symm⟩
    have eq (t b) := e _ (mem_compl.mpr (H t b))
    simp only [E,eq]
  have hf : EventDepends (B.interior j)ᶜᶜ F := by
    rw [compl_compl]
    intro x y e
    exact not_congr (forall_congr' fun z => forall_congr' fun hz => by rw [e z hz])
  change μ.prob (fun b => E b ∧ F b) = _
  rw [independent_blocks ν _ _ _ he hf]
  have hE : μ.prob E = (1-p^2)^(16*a) := by
    have H := pairs_prob h h' (B.endpoint j) (fun _ _ _ _ e =>
      (B.endpoint_injective _ _ _ _ _ _ e).2)
    rw [show Fintype.card (RingPort a) = 16*a by simp [RingPort]; omega] at H
    exact H
  have hF : μ.prob F = 1-(1-p)^(N-16*a) := by
    unfold F
    rw [FinDist.prob_compl]
    have H := all_prob ν (fun v => {v}) (fun v b => ¬ b v = true)
      (by intro i k hne; simp [hne])
      (by intro i x y e; dsimp; rw [e _ (mem_singleton_self _)]) (B.interior j)
    have hh (v) : μ.prob (fun b => ¬ b v = true) = 1-p := by
      rw [FinDist.prob_compl]; exact congrArg (fun r => 1-r) (one_prob h h' v)
    simp only [show FinDist.pi ν = μ from rfl,hh,prod_const,B.interior_card] at H
    exact congrArg (fun r => 1-r) H
  rw [hE,hF]

def triple (j : Fin (N/3)) : Finset (RingVertex N) :=
  univ.filter fun v => 3*j.val ≤ v.1.val ∧ v.1.val < 3*j.val+3

private lemma severed_local (j : Fin (N/3)) :
    EventDepends (triple j) (fun b => ¬B.severed j b) := by
  intro x y e
  have hf (t b) := e (B.endpoint j t b) (by
    unfold triple endpoint
    split_ifs <;> simp [middle,first,last])
  have hi : (∀ v ∈ B.interior j, ¬x v = true) ↔ (∀ v ∈ B.interior j, ¬y v = true) := by
    refine forall_congr' fun v => forall_congr' fun hv => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    rw [e _ (by simp [triple,middle])]
  simp only [severed,hf,hi]

theorem none_severed (J : Finset (Fin (N/3))) {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    (coins (RingVertex N) h h').prob (fun b => ∀ j ∈ J, ¬B.severed j b) =
      (1-(1-p^2)^(16*a) * (1-(1-p)^(N-16*a)))^J.card := by
  have hd : Pairwise fun i j : Fin (N/3) => Disjoint (triple i) (triple j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    simp [triple] at hv hv'
    omega
  rw [all_prob _ triple (fun j b => ¬ B.severed j b) hd B.severed_local]
  simp only [FinDist.prob_compl,B.severed_prob,prod_const]

theorem two_severed {b : RingVertex N → Bool} {i j : Fin (N/3)}
    (hi : B.severed i b) (hj : B.severed j b) (hne : i ≠ j) :
    ¬ (induceFinset G (univ.filter fun v => b v = true)).Connected := by
  intro h
  let S := univ.filter fun v => b v = true
  have hit (k) (hk : B.severed k b) : ∃ x : ↥S, x.val.1 = middle k := by
    have H := hk.2
    push Not at H
    obtain ⟨x,hx,hb⟩ := H
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact ⟨⟨_,mem_filter.mpr ⟨mem_univ _,hb⟩⟩,rfl⟩
  obtain ⟨x,hx⟩ := hit i hi
  obtain ⟨y,hy⟩ := hit j hj
  obtain ⟨t,hu,hv⟩ := B.crossing i S h x y hx (by rw [hy]; simp [middle,Fin.ext_iff]; omega)
  exact hi.1 t ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

end BlockRing

private lemma triple_numeric (hN : 65536 ≤ N) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (hn : 64 * a * p^2 ≤ log N) (hnp : 1/2 ≤ N*p) (ha : 32*a < N)
    {m : ℕ} (hm0 : N/8 ≤ m) :
    (1-(1-p^2)^(16*a) * (1-(1-p)^(N-16*a)))^m < 1/4 := by
  have H : (65536 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have h1 : 1/2 ≤ 1 - p^2 := by nlinarith
  have h2 : 0 < 1 - p^2 := by linarith
  have hl : -2*p^2 ≤ log (1-p^2) := by
    have h3 := log_le_sub_one_of_pos (inv_pos.mpr h2)
    rw [log_inv] at h3
    have h4 : (1-p^2)⁻¹ ≤ 1 + 2*p^2 := by
      rw [inv_le_iff_one_le_mul₀ h2]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg p)]
    linarith
  let z := (1-p^2)^(16*a)
  have hz : exp (-(log N / 2)) ≤ z := by
    rw [← log_le_log_iff (exp_pos _) (by unfold z; positivity), log_exp]
    unfold z
    rw [log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) a)]
  have hm : 20 * exp (log N / 2) ≤ (m : ℝ) := by
    have e : exp (log N / 2)^2 = N := by
      rw [sq, ← exp_add, add_halves, exp_log hn']
    have d : (N : ℝ) ≤ 8 * m + 7 := by exact_mod_cast (show N ≤ 8*m+7 by omega)
    nlinarith [sq_nonneg (exp (log N / 2) - 160)]
  rw [exp_neg] at hz
  have hm' : 20 ≤ (m:ℝ)*z := by
    exact (le_div_iff₀ (exp_pos _)).mpr hm |>.trans (by rw [div_eq_mul_inv]; gcongr)
  let y := 1-(1-p)^(N-16*a)
  have hy : 1/5 ≤ y := by
    have hw : (N:ℝ) ≤ 2*((N-16*a : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 2*(N-16*a) by omega)
    have h3 : (1-p)^(N-16*a) ≤ 4/5 := by
      calc
        _ ≤ exp (-p)^(N-16*a) := pow_le_pow_left₀ (by linarith)
          (by linarith [one_add_le_exp (-p)]) _
        _ ≤ exp (-(1/4)) := by rw [← exp_nat_mul,exp_le_exp]; nlinarith
        _ ≤ _ := by
          rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
          linarith [one_add_le_exp (1/4)]
    unfold y; linarith
  have hy' : y ≤ 1 := sub_le_self _ (pow_nonneg (by linarith) _)
  have hz' : z ≤ 1 := pow_le_one₀ h2.le (by nlinarith)
  have hz0 : 0 ≤ z := (inv_pos.mpr (exp_pos _)).le.trans hz
  have hh : 4 ≤ (m:ℝ)*z*y := by nlinarith
  change (1-z*y)^m < _
  calc
    _ ≤ exp (-(z*y))^m := pow_le_pow_left₀ (by nlinarith)
      (by linarith [one_add_le_exp (-(z*y))]) _
    _ ≤ exp (-4) := by rw [← exp_nat_mul,exp_le_exp]; linarith
    _ < _ := by
      rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
      linarith [one_add_le_exp 4]

variable {Ω : Type*} [Fintype Ω]

private lemma rate {G : SimpleGraph (RingVertex N)} (B : BlockRing G a q)
    (hN : 65536 ≤ N) (ha : 32*a < N) {μ : FinDist Ω} {R : Ω → Finset (RingVertex N)}
    {p : ℝ} (hm : BernoulliMarginal μ R p)
    (hc : 1/2 ≤ μ.prob (fun ω => ConnectedDominating G (R ω))) :
    log N < 64 * a * p^2 := by
  obtain ⟨hp,hp',he⟩ := hm
  have ho : p ≤ 1 := by linarith
  let ν := coins (RingVertex N) hp.le ho
  rw [he (ConnectedDominating G)] at hc
  have hnp : 1/2 ≤ N*p := by
    let i : Fin (N/3) := ⟨0,by omega⟩
    let F (v : Fin N) (b : RingVertex N → Bool) := b (BlockRing.middle i,v) = true
    have H := ν.prob_biUnion_le univ F
    have H' (v) : ν.prob (F v) = p := one_prob hp.le ho _
    simp only [H',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    refine hc.trans ((ν.prob_mono ?_).trans H)
    intro b hb
    obtain ⟨t,ht,_⟩ := B.hits_interface (by omega) i _ hb
    exact ⟨_,mem_univ _,(mem_filter.mp ht).2⟩
  by_contra! hn
  obtain ⟨J,_,hj⟩ := exists_subset_card_eq
    (show N/8 ≤ (univ : Finset (Fin (N/3))).card by simp; omega)
  let F (s : Finset (Fin (N/3))) (b : RingVertex N → Bool) := ∀ i ∈ s, ¬B.severed i b
  have hf (s) (hs : N/8 ≤ s.card) : ν.prob (F s) < 1/4 :=
    (B.none_severed s hp.le ho).trans_lt (triple_numeric hN hp hp' hn hnp ha hs)
  have hlt := (ν.prob_union_le (F J) (F Jᶜ)).trans_lt
    (add_lt_add (hf J hj.ge) (hf Jᶜ (by rw [card_compl,Fintype.card_fin];omega)))
  apply (show (1:ℝ)/4+1/4 ≤ 1/2 by norm_num).not_gt
  refine lt_of_le_of_lt (hc.trans (ν.prob_mono ?_)) hlt
  intro b hb
  by_contra h
  unfold F at h
  push Not at h
  obtain ⟨⟨i,hi,hi'⟩,j,hj,hj'⟩ := h
  exact B.two_severed hi' hj' (by rintro rfl; exact mem_compl.mp hj hi) hb.1

/-- In particular this applies to the layer attaining the minimum rate. -/
theorem BlockRing.rate_lower {G : SimpleGraph (RingVertex N)} (B : BlockRing G a q)
    (hN : 65536 ≤ N) (ha : 32*a < N) (ha' : 1 ≤ a)
    {μ : FinDist Ω} {R : Ω → Finset (RingVertex N)} {p : ℝ}
    (hm : BernoulliMarginal μ R p)
    (hc : 1/2 ≤ μ.prob (fun ω => ConnectedDominating G (R ω))) :
    Real.sqrt (log N / (64*a)) < p := by
  have h := rate B hN ha hm hc
  obtain ⟨hp,_⟩ := hm
  rw [Real.sqrt_lt' hp,div_lt_iff₀ (by positivity)]
  linarith

private lemma polylog_small (k : ℕ) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * log N ^ k ≤ N := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).eventually_le_const
      (show (0:ℝ) < 1/C by positivity)] with n hn h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change log n ^ k * exp (-log n) ≤ _ at h
  rw [exp_neg, exp_log hn', ← div_eq_mul_inv, div_le_div_iff₀ hn' hc] at h
  linarith

private lemma min_rate {μ : FinDist Ω} {p : Fin r → ℝ} {R : Fin r → Ω → Finset V}
    (hd : ∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω))
    (hm : ∀ i, BernoulliMarginal μ (R i) (p i)) (v : V)
    (j : Fin r) (hj : ∀ i, p j ≤ p i) : (r : ℝ)*p j ≤ 1 := by
  have h (i) : μ.prob (fun ω => v ∈ R i ω) = p i := by
    obtain ⟨hp,ho,he⟩ := hm i
    rw [he (fun s => v ∈ s)]
    simp only [mem_filter, mem_univ, true_and]
    exact one_prob _ _ _
  have h' := sum_le_sum (s := univ) fun i _ => (hj i).trans_eq (h i).symm
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  refine h'.trans ?_
  unfold FinDist.prob
  rw [sum_comm, ← μ.sum_one]
  apply sum_le_sum
  intro ω _
  by_cases hv : ∃ i, v ∈ R i ω
  · obtain ⟨i,hi⟩ := hv
    rw [sum_eq_single i, if_pos hi]
    · intro k _ hki
      exact if_neg (fun e => Finset.disjoint_left.mp (hd ω hki) e hi)
    · simp
  · push Not at hv
    simp [hv, μ.nonneg]

private lemma half_tail {μ : FinDist Ω} {R : Ω → Finset V} {p : ℝ}
    (hm : BernoulliMarginal μ R p) :
    μ.prob (fun ω => ((R ω).card : ℝ) ≤ Fintype.card V * p / 2) ≤
      exp (-(Fintype.card V * p) / 8) := by
  obtain ⟨hp,ho,he⟩ := hm
  rw [he (fun s => (s.card : ℝ) ≤ Fintype.card V * p / 2)]
  have H := exp_tail_indep_lower (fun _ : V => FinDist.bernoulli p hp.le (by linarith))
    (fun _ b => if b = true then 1 else 0) (by intros; split <;> simp)
    (μ := Fintype.card V * p) (by simp [FinDist.expect, FinDist.bernoulli])
  simpa only [sum_boole] using H.1.trans H.2

private lemma large_layers {μ : FinDist Ω} {p : Fin r → ℝ} {R : Fin r → Ω → Finset V}
    (hd : ∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω))
    (hm : ∀ i, BernoulliMarginal μ (R i) (p i)) (hr : r ≤ Fintype.card V)
    (hs : (Fintype.card V : ℝ) * exp (-(Fintype.card V * p j) / 8) < 1/2)
    (hj : ∀ i, p j ≤ p i)
    {E : Ω → Prop} (he : 1/2 ≤ μ.prob E) :
    ∃ ω, E ω ∧ r * (Fintype.card V : ℝ) * p j / 2 ≤
      ((univ.biUnion fun i => R i ω).card : ℝ) := by
  let F (i : Fin r) (ω : Ω) := ((R i ω).card : ℝ) ≤ Fintype.card V * p i / 2
  have hb : μ.prob (fun ω => ∃ i ∈ univ, F i ω) < 1/2 := by
    refine lt_of_le_of_lt ((μ.prob_biUnion_le _ F).trans (sum_le_sum (fun i _ =>
      (half_tail (hm i)).trans (exp_le_exp.mpr (show -(Fintype.card V * p i)/8 ≤
        -(Fintype.card V * p j)/8 by gcongr; exact hj i))))) ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact lt_of_le_of_lt (by gcongr) hs
  by_contra! hn
  apply hb.not_ge
  refine he.trans (μ.prob_mono ?_)
  intro ω hw
  by_contra! h
  apply (hn ω hw).not_ge
  rw [← union_sum _ (hd ω)]
  have hh := sum_le_sum (s := univ) fun i hi => (show (Fintype.card V : ℝ)*p j/2 ≤
    Fintype.card V*p i/2 by gcongr; exact hj i).trans (le_of_not_ge (h i hi))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  linarith

private lemma tail_small (hN : 65536 ≤ N) (hx : 1 ≤ log N) (hn : 32*log N ≤ N)
    (ha : 64 * (a : ℝ) ≤ N) {p : ℝ} (hp : 0 < p) (hr : log N < 64 * a * p^2) :
    (N : ℝ)^2 * exp (-((N : ℝ)^2 * p) / 8) < 1/2 := by
  have H : (65536 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  have h1 : 1 ≤ (N : ℝ)*p := by
    by_contra! h
    have h' : 1 < (N : ℝ)*p^2 := hx.trans_lt (hr.trans_le (by gcongr))
    nlinarith [show p < 1 by nlinarith, mul_lt_mul_of_pos_right h hp]
  calc
    _ ≤ (N : ℝ)^2 * exp (-(4*log N)) := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left h1 hnp.le]
    _ = (N : ℝ)^2 * ((N : ℝ)^4)⁻¹ := by
      rw [exp_neg, show 4*log N = log ((N : ℝ)^4) by rw [log_pow]; norm_num, exp_log (by positivity)]
    _ < _ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      nlinarith [show (2 : ℝ) < (N : ℝ)^2 by nlinarith]

private lemma layer_count {G : SimpleGraph V} {R : Fin r → Finset V}
    (hd : Pairwise fun i j => Disjoint (R i) (R j))
    (h : ∀ i, ConnectedDominating G (R i)) : r ≤ Fintype.card V := by
  have H := card_le_univ (univ.biUnion R)
  rw [card_biUnion (fun i _ j _ hij => hd hij)] at H
  have h' := sum_le_sum (s := univ) fun i _ =>
    (show 1 ≤ (R i).card from card_pos.mpr (by
      obtain ⟨v⟩ := (h i).1.nonempty; exact ⟨_,v.property⟩))
  simpa using h'.trans H

private lemma combine_rate {c p d : ℝ} (hc : 0 < c) (hx : 1 ≤ log N)
    (hp : 0 < p) (hr : c * log ((N : ℝ)^2) ≤ r) (hd : 0 < d)
    (h : log N < 64 * a * p^2) (hb : r * p * d ≤ 1) :
    c^2 * log ((N : ℝ)^2)^3 * d^2 ≤ 128 * a := by
  have hl : log ((N : ℝ)^2) = 2 * log N := by rw [log_pow]; norm_num
  have hl' : 0 < log ((N : ℝ)^2) := by linarith
  calc
    _ = log ((N : ℝ)^2) * (c * log ((N : ℝ)^2))^2 * d^2 := by ring
    _ ≤ (128 * a * p^2) * (r : ℝ)^2 * d^2 := by gcongr; linarith
    _ = 128 * a * (r*p*d)^2 := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hb)

theorem lemma_8_3_marginal_indep_no_switch (c : ℝ) (hc : 0 < c) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ log N ^ 10 →
    ∀ G : SimpleGraph (RingVertex N), BlockRing G a (ringGirth N) →
    ∀ r : ℕ, c * log ((N : ℝ)^2) ≤ r → ∀ {Ω : Type*} [Fintype Ω]
      (μ : FinDist Ω) (p : Fin r → ℝ)
      (R : Fin r → Ω → Finset (RingVertex N)),
    (∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω)) →
    (∀ i, BernoulliMarginal μ (R i) (p i)) →
    1/2 ≤ μ.prob (fun ω => ∀ i, ConnectedDominating G (R i ω)) →
    c₂ * log ((N : ℝ)^2)^3 ≤ a := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (scale.and (polylog_small 10 64 (by norm_num)))
  refine ⟨c^2/128, by positivity, n, ?_⟩
  intro N hN a ha ha' G B r hr Ω inst μ p R hd hm he
  obtain ⟨⟨h0,hx,_⟩,hs⟩ := hn N hN
  have hn' : 32*a < N := by
    exact_mod_cast (show 32*(a:ℝ) < N by linarith [show (1:ℝ) ≤ a by exact_mod_cast ha])
  have hl : 0 < log ((N : ℝ)^2) := by rw [log_pow]; norm_num; linarith
  have hr' : 0 < r := by exact_mod_cast (mul_pos hc hl).trans_le hr
  obtain ⟨j,_,hj⟩ := exists_min_image univ p ⟨⟨0,hr'⟩,mem_univ _⟩
  have hp := min_rate hd hm (⟨0,by omega⟩,⟨0,by omega⟩) j (fun i => hj i (mem_univ _))
  have ha'' := rate B h0 hn' (hm j) (he.trans (μ.prob_mono fun ω h => h j))
  obtain ⟨hj',_⟩ := hm j
  have H := combine_rate hc hx hj' hr (by norm_num : (0:ℝ) < 1) ha'' (by simpa)
  linarith

private lemma switch_rate {G : SimpleGraph (RingVertex N)} {R : Fin r → Ω → Finset (RingVertex N)}
    {μ : FinDist Ω} {p : Fin r → ℝ} (hq : 16 ≤ q) (hs : RingSwitchBound G q)
    (hd : ∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω))
    (hm : ∀ i, BernoulliMarginal μ (R i) (p i)) (j : Fin r) (hj : ∀ i, p j ≤ p i)
    (hN : 65536 ≤ N)
    (ht : (N : ℝ)^2 * exp (-((N : ℝ)^2 * p j) / 8) < 1/2)
    (he : 1/2 ≤ μ.prob (fun ω => (∀ i, ConnectedDominating G (R i ω)) ∧
      PrivateSwitches G (univ.biUnion fun i => R i ω))) :
    r * p j * ((q : ℝ)^2/72) ≤ 1 := by
  obtain ⟨w,_,hw⟩ := μ.exists_of_prob_pos ((by norm_num : (0 : ℝ) < 1/2).trans_le he)
  have hr := layer_count (hd w) hw.1
  have eq : (Fintype.card (RingVertex N) : ℝ) = (N : ℝ)^2 := by simp [RingVertex, sq]
  obtain ⟨ω,hω,hl⟩ := large_layers hd hm hr (by rw [eq]; exact ht) hj he
  have hv := volume hq hs hω.2
  rw [eq] at hl hv
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (N : ℝ)^2 by positivity)
  linarith only [hv, mul_le_mul_of_nonneg_right hl (sq_nonneg (q : ℝ))]

theorem lemma_8_3_marginal_indep_switch (c : ℝ) (hc : 0 < c) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ log N ^ 10 →
    ∀ G : SimpleGraph (RingVertex N), BlockRing G a (ringGirth N) → RingSwitchBound G (ringGirth N) →
    ∀ r : ℕ, c * log ((N : ℝ)^2) ≤ r → ∀ {Ω : Type*} [Fintype Ω]
      (μ : FinDist Ω) (p : Fin r → ℝ)
      (R : Fin r → Ω → Finset (RingVertex N)),
    (∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω)) →
    (∀ i, BernoulliMarginal μ (R i) (p i)) →
    1/2 ≤ μ.prob (fun ω => (∀ i, ConnectedDominating G (R i ω)) ∧
      PrivateSwitches G (univ.biUnion fun i => R i ω)) →
    c₃ * log ((N : ℝ)^2)^7 / log (exp 1 * log ((N : ℝ)^2))^4 ≤ a := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (scale.and ((polylog_small 10 64 (by norm_num)).and
    (polylog_small 1 32 (by norm_num))))
  refine ⟨c^2/(128*72^2*8000^4), by positivity, n, ?_⟩
  intro N hN a ha ha' G B hs r hr Ω inst μ p R hd hm he
  obtain ⟨⟨h0,hx,hq,hl,hL⟩,h1,h2⟩ := hn N hN
  have hn' : 32*a < N := by
    exact_mod_cast (show 32*(a:ℝ) < N by linarith [show (1:ℝ) ≤ a by exact_mod_cast ha])
  have hℓ : 0 < log ((N : ℝ)^2) := by rw [log_pow]; norm_num; linarith
  have hr' : 0 < r := by exact_mod_cast (mul_pos hc hℓ).trans_le hr
  obtain ⟨j,_,hj⟩ := exists_min_image univ p ⟨⟨0,hr'⟩,mem_univ _⟩
  have ha'' := rate B h0 hn' (hm j) (he.trans (μ.prob_mono fun ω h => h.1 j))
  obtain ⟨hj',_⟩ := hm j
  have ht := tail_small h0 hx (by simpa using h2) (by linarith : 64 * (a : ℝ) ≤ N) hj' ha''
  have hp := switch_rate hq hs hd hm j (fun i => hj i (mem_univ _)) h0 ht he
  have hqp : 0 < ringGirth N := by omega
  have H := combine_rate hc hx hj' hr (by positivity) ha'' hp
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = c^2 * log ((N : ℝ)^2)^3 * log ((N : ℝ)^2)^4 / (128*72^2*8000^4) := by ring
    _ ≤ c^2 * log ((N : ℝ)^2)^3 *
        (8000 * ringGirth N * log (exp 1 * log ((N : ℝ)^2)))^4 / (128*72^2*8000^4) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right H (show 0 ≤ log (exp 1 * log ((N : ℝ)^2))^4 by positivity)]

/-- Both marginal estimates with a common threshold, uniform in the finite sample space. -/
theorem lemma_8_3_marginal_indep (c : ℝ) (hc : 0 < c) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ a : ℕ,
    1 ≤ a → (a : ℝ) ≤ log N ^ 10 →
    ∀ G : SimpleGraph (RingVertex N), BlockRing G a (ringGirth N) → RingSwitchBound G (ringGirth N) →
    ∀ r : ℕ, c * log ((N : ℝ)^2) ≤ r → ∀ {Ω : Type*} [Fintype Ω]
      (μ : FinDist Ω) (p : Fin r → ℝ) (R : Fin r → Ω → Finset (RingVertex N)),
    (∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω)) →
    (∀ i, BernoulliMarginal μ (R i) (p i)) →
    (1/2 ≤ μ.prob (fun ω => ∀ i, ConnectedDominating G (R i ω)) →
      c₂ * log ((N : ℝ)^2)^3 ≤ a) ∧
    (1/2 ≤ μ.prob (fun ω => (∀ i, ConnectedDominating G (R i ω)) ∧
      PrivateSwitches G (univ.biUnion fun i => R i ω)) →
      c₃ * log ((N : ℝ)^2)^7 / log (exp 1 * log ((N : ℝ)^2))^4 ≤ a) := by
  obtain ⟨c₂,h₂,n₂,H₂⟩ := lemma_8_3_marginal_indep_no_switch c hc
  obtain ⟨c₃,h₃,n₃,H₃⟩ := lemma_8_3_marginal_indep_switch c hc
  refine ⟨c₂,c₃,h₂,h₃,max n₂ n₃,?_⟩
  intro N hn a ha ha' G B hs r hr Ω inst μ p R hd hm
  exact ⟨H₂ N (max_le_iff.mp hn).1 a ha ha' G B r hr μ p R hd hm,
    H₃ N (max_le_iff.mp hn).2 a ha ha' G B hs r hr μ p R hd hm⟩

namespace BlockRing
variable {G : SimpleGraph (RingVertex N)} (B : BlockRing G a q)

def slice (S : Finset (RingVertex N)) (i : Fin N) := univ.filter fun v => (i,v) ∈ S

@[simp] theorem mem_slice {S : Finset (RingVertex N)} {i v} :
    v ∈ slice S i ↔ (i,v) ∈ S := by simp [slice]

theorem sum_slice (S : Finset (RingVertex N)) (f : RingVertex N → ℕ) :
    (∑ i, ∑ v ∈ slice S i, f (i,v)) = ∑ x ∈ S, f x := by
  simp only [slice, sum_filter]
  rw [← Fintype.sum_prod_type' (fun i v => if (i,v) ∈ S then f (i,v) else 0)]
  simp

theorem card_slice_sum (S : Finset (RingVertex N)) :
    ∑ i, (slice S i).card = S.card := by simpa using sum_slice S (fun _ => 1)

def IsPort (u : Fin N) := ∃ t, B.port t = u

private lemma outside {x y : RingVertex N} (h : G.Adj x y)
    (he : ¬ (x.1 = y.1 ∧ B.block.Adj x.2 y.2)) :
    ∃ t : RingPort a, x.2 = B.port t ∧
      y = (if t.1 then B.next x.1 else B.next.symm x.1, B.port (!t.1,t.2)) := by
  rcases ((B.edges x y).mp h).resolve_left he with ⟨e,t,hx,hy⟩|⟨e,t,hy,hx⟩
  · exact ⟨(true,t),hx,Prod.ext e.symm hy⟩
  · exact ⟨(false,t),hx,Prod.ext (B.next.eq_symm_apply.mpr e) hy⟩

private lemma local_degree (S : Finset (RingVertex N)) (i u : Fin N) :
    (S.filter (G.Adj (i,u))).card ≤
      ((slice S i).filter (B.block.Adj u)).card + if B.IsPort u then 1 else 0 := by
  let A := ((slice S i).filter (B.block.Adj u)).image (Prod.mk i)
  let D := (S.filter (G.Adj (i,u))) \ A
  have hh {y} (hy : y ∈ D) := B.outside (mem_filter.mp (mem_sdiff.mp hy).1).2 (by
    rintro ⟨e,h⟩
    apply (mem_sdiff.mp hy).2
    change i = y.1 at e
    exact mem_image.mpr ⟨y.2,mem_filter.mpr ⟨mem_slice.mpr (by
      rw [e]; exact (mem_filter.mp (mem_sdiff.mp hy).1).1),h⟩,Prod.ext e rfl⟩)
  have hD : D.card ≤ if B.IsPort u then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨t,ht,rfl⟩ := hh hx
      obtain ⟨s,hs,rfl⟩ := hh hy
      rw [B.port.injective (ht.symm.trans hs)]
    · rename_i h
      rw [nonpos_iff_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨t,ht,_⟩ := hh hy
      exact h ⟨t,ht.symm⟩
  have hA : A.card ≤ ((slice S i).filter (B.block.Adj u)).card := card_image_le
  have := card_le_card_sdiff_add_card (s := S.filter (G.Adj (i,u))) (t := A)
  unfold D at hD
  omega

def Dense (G : SimpleGraph (RingVertex N)) (S : Finset (RingVertex N)) :=
  ∀ x ∈ S, 2 ≤ (S.filter (G.Adj x)).card

private lemma prepend {W : Type*} {G : SimpleGraph W} {x y z : W} (hg : HasGirthAtLeast G q) (h : G.Adj x y)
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

private lemma grow {S : Finset (RingVertex N)} (hd : Dense G S) (hg : HasGirthAtLeast B.block q)
    {i u} (hu : u ∈ slice S i)
    (h : ∀ v ∈ slice S i, B.IsPort v → ∀ p : B.block.Walk v u, p.length < q → v = u)
    (k : ℕ) (hk : k < q) :
    ∃ v, ∃ p : B.block.Walk v u, p.IsPath ∧ p.length = k ∧
      ∀ w ∈ p.support, w ∈ slice S i := by
  induction k with
  | zero => exact ⟨u,.nil,.nil,rfl,by simpa using hu⟩
  | succ k ih =>
    obtain ⟨v,p,hp,hl,hs⟩ := ih (by omega)
    have hv := hs v p.start_mem_support
    have H := (hd _ (mem_slice.mp hv)).trans (B.local_degree S i v)
    have hn : ∃ w ∈ (slice S i).filter (B.block.Adj v), w ≠ p.snd := by
      by_cases e : B.IsPort v
      · rw [if_pos e] at H
        have hnil := hp.nil_iff_eq.mpr (h v hv e p (by omega))
        obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((slice S i).filter (B.block.Adj v)).card by omega)
        refine ⟨w,hw,?_⟩
        have he := (mem_filter.mp hw).2.ne'
        cases p with
        | nil => exact he
        | cons => simp at hnil
      · rw [if_neg e] at H
        exact exists_mem_ne (by omega) _
    obtain ⟨w,hw,he⟩ := hn
    obtain ⟨hw,had⟩ := mem_filter.mp hw
    refine ⟨w,p.cons had.symm,prepend hg had.symm hp he.symm (by omega),by simp [hl],?_⟩
    simpa only [Walk.support_cons, List.forall_mem_cons] using And.intro hw hs

private lemma spaced_from (u : Fin N) (hu : B.IsPort u) (v : Fin N) (hv : B.IsPort v)
    (p : B.block.Walk v u) (hp : p.length < q) : v = u := by
  obtain ⟨t,rfl⟩ := hu
  obtain ⟨s,rfl⟩ := hv
  by_contra hn
  exact hp.not_ge (B.spaced s t (fun e => hn (congrArg B.port e)) p)

private lemma big_slice {S : Finset (RingVertex N)} (hd : Dense G S) (hg : HasGirthAtLeast B.block q)
    (hq : 1 ≤ q) {i} (hi : (slice S i).Nonempty) : q ≤ (slice S i).card := by
  obtain ⟨u,hu,h⟩ : ∃ u ∈ slice S i, ∀ v ∈ slice S i, B.IsPort v →
      ∀ p : B.block.Walk v u, p.length < q → v = u := by
    by_cases H : ∃ v ∈ slice S i, B.IsPort v
    · obtain ⟨u,hu,he⟩ := H
      exact ⟨u,hu,fun v _ => B.spaced_from u he v⟩
    · obtain ⟨u,hu⟩ := hi
      exact ⟨u,hu,fun v hv he => (H ⟨v,hv,he⟩).elim⟩
  obtain ⟨v,p,hp,hl,hs⟩ := B.grow hd hg hu h (q-1) (by omega)
  have H := card_le_card (show p.support.toFinset ⊆ slice S i from fun x hx =>
    hs x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hl] at H
  omega

theorem girth (hg : HasGirthAtLeast B.block q) (hq : 1 ≤ q) : HasGirthAtLeast G q := by
  intro x p hp
  let S := p.support.toFinset
  have hd : Dense G S := by
    intro y hy
    have H := hp.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hy)
    rw [← Set.fintypeCard_eq_ncard, ← Set.toFinset_card] at H
    rw [← H]
    apply card_le_card
    intro z hz
    have he := (Subgraph.mem_neighborSet ..).mp (Set.mem_toFinset.mp hz)
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.mem_verts_toSubgraph.mp he.snd_mem),he.adj_sub⟩
  have h : (slice S x.1).Nonempty :=
    ⟨x.2,mem_slice.mpr (List.mem_toFinset.mpr p.start_mem_support)⟩
  have H := (B.big_slice hd hg hq h).trans (single_le_sum (f := fun i => (slice S i).card)
    (fun _ _ => Nat.zero_le _) (mem_univ x.1))
  rw [card_slice_sum] at H
  have hs : S ⊆ p.support.tail.toFinset := by
    intro y hy
    cases p with
    | nil => exact (hp.not_nil .nil).elim
    | cons e w =>
      simp only [S,Walk.support_cons,List.mem_toFinset,List.mem_cons] at hy
      rcases hy with rfl|hy
      · exact List.mem_toFinset.mpr w.end_mem_support
      · exact List.mem_toFinset.mpr hy
  exact H.trans ((card_le_card hs).trans ((List.toFinset_card_le _).trans (by simp)))

/-- Paths grown inside one block from its ports have disjoint vertex sets. -/
private lemma ports_bound {S : Finset (RingVertex N)} (hd : Dense G S)
    (hg : HasGirthAtLeast B.block q) (hq : 1 ≤ q) (i : Fin N) :
    q * ((slice S i).filter B.IsPort).card ≤ 2 * (slice S i).card := by
  let P := (slice S i).filter B.IsPort
  let k := (q-1)/2
  choose v p hp hl hs using fun u : ↥P => B.grow hd hg (mem_filter.mp u.property).1
    (fun w _ => B.spaced_from _ (mem_filter.mp u.property).2 w) k (by unfold k; omega)
  let A (u : ↥P) := (p u).support.toFinset
  have hA : Pairwise fun u w => Disjoint (A u) (A w) := by
    intro u w hne
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hu := List.mem_toFinset.mp hy
    have hw := List.mem_toFinset.mp hz
    let l := (p u).reverse.takeUntil y (by simpa using hu)
    let m := (p w).reverse.takeUntil y (by simpa using hw)
    have h1 : l.length ≤ k := (Walk.length_takeUntil_le_length _ _).trans (by simp [hl])
    have h2 : m.length ≤ k := (Walk.length_takeUntil_le_length _ _).trans (by simp [hl])
    apply hne
    apply Subtype.ext
    exact B.spaced_from _ (mem_filter.mp w.property).2 _ (mem_filter.mp u.property).2
      (l.append m.reverse) (by rw [Walk.length_append, Walk.length_reverse]; unfold k at *; omega)
  have hh := card_le_card (show univ.biUnion A ⊆ slice S i by
    intro y hy
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hy
    exact hs u _ (List.mem_toFinset.mp hu))
  rw [card_biUnion (fun u _ w _ h => hA h)] at hh
  have hf (u) : (A u).card = k+1 := by
    rw [show A u = _ from rfl, List.toFinset_card_of_nodup (hp u).support_nodup,
      Walk.length_support,hl]
  simp only [hf,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at hh
  change q * P.card ≤ _
  nlinarith [Nat.mul_le_mul_left P.card (show q ≤ 2 * (k+1) by unfold k; omega)]

omit [DecidableEq V] in
private lemma nbr (H : SimpleGraph V) (x y : V) : y ∈ openNbr H x ↔ H.Adj x y := by
  simp [openNbr]

omit [DecidableEq V] in
private lemma degree_eq (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    deg H x = H.degree x := by
  rw [← card_neighborFinset_eq_degree, deg]
  congr 1
  ext; simp [nbr]

omit [DecidableEq V] in
private lemma edges_eq (H : SimpleGraph V) [Fintype H.edgeSet] :
    edgeCount H = H.edgeFinset.card := by
  rw [edgeCount, Nat.card_eq_fintype_card, edgeFinset_card]

omit [DecidableEq V] in
private lemma handshake (H : SimpleGraph V) : ∑ x, deg H x = 2 * edgeCount H := by
  simp_rw [degree_eq]
  rw [sum_degrees_eq_twice_card_edges, edges_eq]

/-- Sum of internal degrees. The factor of two accounts for both orientations.
The random construction uses the stronger excess bound with denominator `2*q`. -/
def Sparse (F : SimpleGraph (Fin N)) (q : ℕ) :=
  ∀ A : Finset (Fin N), (A.card : ℝ) ≤ log N ^ 2 →
  q * (∑ u ∈ A, (A.filter (F.Adj u)).card) ≤ (2*q+1) * A.card

private lemma induced_count {S : Finset (RingVertex N)} {H : SimpleGraph ↥S}
    (h : H ≤ induceFinset G S) (x : ↥S) :
    deg H x ≤ (S.filter (G.Adj x.val)).card := by
  rw [deg]
  apply card_le_card_of_injOn Subtype.val
  · intro y hy
    exact mem_filter.mpr ⟨y.property,h ((nbr _ _ _).mp hy)⟩
  · exact Subtype.val_injective.injOn

private lemma sparse_union (hg : HasGirthAtLeast B.block q) (hq : 1 ≤ q)
    (hs : Sparse B.block q) {S : Finset (RingVertex N)}
    (hS : (S.card : ℝ) ≤ log N ^ 2) (H : SimpleGraph ↥S)
    (h : H ≤ induceFinset G S) (hd : ∀ x, 2 ≤ deg H x) :
    q * edgeCount H ≤ (q+2) * S.card := by
  let f (x : RingVertex N) := (S.filter (G.Adj x)).card
  have hD : Dense G S := fun x hx => (hd ⟨x,hx⟩).trans (induced_count h _)
  have hi (i : Fin N) : q * (∑ u ∈ slice S i, f (i,u)) ≤ 2 * (q+2) * (slice S i).card := by
    have h1 := sum_le_sum (s := slice S i) fun u _ => B.local_degree S i u
    rw [sum_add_distrib, ← card_filter] at h1
    have h2 := B.ports_bound hD hg hq i
    have h3 := hs (slice S i) (le_trans (Nat.cast_le.mpr (by
      rw [← card_slice_sum S]; exact single_le_sum (f := fun j => (slice S j).card) (fun _ _ => Nat.zero_le _) (mem_univ i))) hS)
    unfold f
    linarith only [Nat.mul_le_mul_left q h1,h2,h3,Nat.zero_le (slice S i).card]
  have hc := sum_le_sum (s := univ) fun i _ => hi i
  rw [← mul_sum, ← mul_sum, sum_slice, card_slice_sum, sum_subtype S (fun x => Iff.rfl)] at hc
  have hh : 2 * edgeCount H ≤ ∑ x : ↥S, f x := by
    rw [← handshake]
    exact sum_le_sum fun x _ => induced_count h x
  linarith only [hc,Nat.mul_le_mul_left q hh]

theorem switch_bound (hg : HasGirthAtLeast B.block q) (hq : 16 ≤ q)
    (hl : (q : ℝ) ≤ log N) (hs : Sparse B.block q) : RingSwitchBound G q := by
  intro w sw
  obtain ⟨S,_,hS,H,h,_,hd,_,hc,hr⟩ := trimmed_union_of_switch G q hq
    (B.girth hg (by omega)) w sw
  have hsw : (S.card : ℝ) ≤ sw.support.card + (1 : ℝ) := by
    exact_mod_cast (card_le_card hS).trans (card_insert_le _ _)
  by_cases hsize : (S.card : ℝ) ≤ log N ^ 2
  · have he := B.sparse_union hg (by omega) hs hsize H h hd
    have he' : (q : ℝ)*edgeCount H ≤ (q+2)*S.card := by exact_mod_cast he
    have hc' : (q : ℝ)*numComponents H ≤ S.card := by exact_mod_cast hc
    linarith only [hsw,he',hc',mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) q)]
  · nlinarith [Nat.cast_nonneg (α := ℝ) q]

include B in
theorem colorable : IsColorable G (64*a) := by
  refine ⟨fun x => B.color x.2, ?_⟩
  intro x y h
  rcases (B.edges x y).mp h with e|⟨_,t,hx,hy⟩|⟨_,t,hy,hx⟩
  · exact B.proper _ _ e.2
  all_goals
    dsimp only
    rw [hx,hy]
    intro he
    have := congrArg Fin.val he
    simp [B.side] at this

private def labels (G : SimpleGraph (RingVertex N)) (S : Finset (RingVertex N)) (i : Fin N) :
    Finset (deleteVerts G S).ConnectedComponent :=
  univ.filter fun c => ∃ x : {v // v ∉ S}, x.val.1 = i ∧
    (deleteVerts G S).connectedComponentMk x = c

private lemma label_mem (S : Finset (RingVertex N)) (x : {v // v ∉ S}) :
    (deleteVerts G S).connectedComponentMk x ∈ labels G S x.val.1 :=
  mem_filter.mpr ⟨mem_univ _,x,rfl,rfl⟩

private lemma label_count (S : Finset (RingVertex N)) (i : Fin N) :
    (labels G S i).card ≤ numComponents (deleteVerts B.block (slice S i)) := by
  let F := deleteVerts B.block (slice S i)
  let f : F →g deleteVerts G S :=
    ⟨fun u => ⟨(i,u.val),fun h => u.property (mem_slice.mpr h)⟩,
      fun {u v} h => (B.edges _ _).mpr (.inl ⟨rfl,h⟩)⟩
  rw [numComponents, Nat.card_eq_fintype_card, ← card_univ]
  apply card_le_card_of_surjOn (ConnectedComponent.map f)
  intro c hc
  obtain ⟨⟨⟨j,v⟩,hv⟩,e,rfl⟩ := (mem_filter.mp hc).2
  change j = i at e
  subst j
  exact ⟨F.connectedComponentMk ⟨v,fun h => hv (mem_slice.mp h)⟩,mem_univ _,rfl⟩

private lemma label_charge (ht : IsTough B.block (8*a)) (S : Finset (RingVertex N)) (i : Fin N) :
    (labels G S i).card ≤ 1 ∨ 8*a*(labels G S i).card ≤ (slice S i).card := by
  have h := B.label_count S i
  by_cases he : (labels G S i).card ≤ 1
  · exact .inl he
  right
  exact (Nat.mul_le_mul_left _ h).trans (by exact_mod_cast ht (slice S i) (by omega))

private lemma live_link (S : Finset (RingVertex N)) (i : Fin N)
    (hi : (slice S i).card < 4*a) (hj : (slice S (B.next i)).card < 4*a) :
    ∃ c, c ∈ labels G S i ∧ c ∈ labels G S (B.next i) := by
  let A := univ.filter fun t => B.port (true,t) ∈ slice S i
  let D := univ.filter fun t => B.port (false,t) ∈ slice S (B.next i)
  have hA : A.card ≤ (slice S i).card := card_le_card_of_injOn
    (fun t => B.port (true,t)) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ e => (Prod.mk.inj (B.port.injective e)).2)
  have hD : D.card ≤ (slice S (B.next i)).card := card_le_card_of_injOn
    (fun t => B.port (false,t)) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ e => (Prod.mk.inj (B.port.injective e)).2)
  have h : (A ∪ D).card < (univ : Finset (Fin (8*a))).card := by
    rw [card_univ,Fintype.card_fin]; have := card_union_le A D; omega
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card h
  simp [A,D] at ht
  let x : {v // v ∉ S} := ⟨(i,B.port (true,t)),ht.1⟩
  let y : {v // v ∉ S} := ⟨(B.next i,B.port (false,t)),ht.2⟩
  have he : (deleteVerts G S).Adj x y := (B.edges _ _).mpr (.inr (.inl ⟨rfl,t,rfl,rfl⟩))
  exact ⟨_,label_mem S x, (ConnectedComponent.sound he.reachable).symm ▸ label_mem S y⟩

private lemma cover_labels (ht : IsTough B.block (8*a)) (S : Finset (RingVertex N))
    (D : Finset (Fin N)) (hd : ∀ i, i ∈ D ↔ 4*a ≤ (slice S i).card) (hn : 0 < N) :
    numComponents (deleteVerts G S) ≤ (∑ i ∈ D, (labels G S i).card) + D.card + 1 := by
  obtain _ | n := N
  · omega
  let N := n+1
  let z : Fin N := ⟨0,hn⟩
  let A := (insert z (D.image B.next)) \ D
  have good (i) (hi : i ∉ D) : (labels G S i).card ≤ 1 := by
    have h := mt (hd i).mpr hi
    rcases B.label_charge ht S i with h'|h'
    · exact h'
    · by_contra! e
      have := Nat.mul_le_mul_left (8*a) e
      omega
  have sub (i : Fin N) : labels G S i ⊆ (D.biUnion (labels G S)) ∪ A.biUnion (labels G S) := by
    induction i using Fin.induction with
    | zero =>
      intro x hx
      by_cases he : z ∈ D
      · exact mem_union_left _ (mem_biUnion.mpr ⟨z,he,hx⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨mem_insert_self ..,he⟩,hx⟩)
    | succ i ih =>
      intro x hx
      have e : B.next i.castSucc = i.succ := by
        apply Fin.ext; rw [B.step,if_pos (by simp)]; rfl
      by_cases hj : i.succ ∈ D
      · exact mem_union_left _ (mem_biUnion.mpr ⟨_,hj,hx⟩)
      by_cases hi : i.castSucc ∈ D
      · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr
          ⟨mem_insert_of_mem (mem_image.mpr ⟨_,hi,e⟩),hj⟩,hx⟩)
      obtain ⟨c,hc,hc'⟩ := B.live_link S i.castSucc (lt_of_not_ge (mt (hd _).mpr hi))
        (by rw [e]; exact lt_of_not_ge (mt (hd _).mpr hj))
      rw [e] at hc'
      exact card_le_one.mp (good _ hj) _ hc' _ hx ▸ ih hc
  have H : (univ : Finset (deleteVerts G S).ConnectedComponent) ⊆
      (D.biUnion (labels G S)) ∪ A.biUnion (labels G S) := by
    intro c _
    induction c using ConnectedComponent.ind with
    | _ v => exact sub _ (label_mem S v)
  have hA : A.card ≤ D.card + 1 := (card_le_card sdiff_subset).trans
    ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))
  have hc := sum_le_sum (s := A) fun i hi => good i (mem_sdiff.mp hi).2
  simp only [sum_const,smul_eq_mul,mul_one] at hc
  rw [numComponents,Nat.card_eq_fintype_card,← card_univ,add_assoc]
  exact (card_le_card H).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le (card_biUnion_le.trans (hc.trans hA))))

theorem tough (ht : IsTough B.block (8*a)) (hn : 0 < N) : IsTough G a := by
  intro S hc
  let D := univ.filter fun i => 4*a ≤ (slice S i).card
  have hd (i) : i ∈ D ↔ 4*a ≤ (slice S i).card := mem_filter_univ _
  have H := B.cover_labels ht S D hd hn
  have hb : 1 ≤ D.card := card_pos.mpr (by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at H
    simp at H; omega)
  have h1 : ∑ i ∈ D, (slice S i).card ≤ S.card := by
    exact (sum_le_sum_of_subset (subset_univ D)).trans_eq (card_slice_sum S)
  have h2 := (sum_le_sum (s := D) (fun i hi => (hd i).mp hi)).trans h1
  rw [sum_const, smul_eq_mul] at h2
  have h3 := sum_le_sum (s := D) (fun i _ =>
    (show 4*a*(labels G S i).card ≤ 4*a + (slice S i).card by
      rcases B.label_charge ht S i with he|he
      · nlinarith
      · nlinarith))
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at h3
  exact_mod_cast (show a * numComponents (deleteVerts G S) ≤ S.card by
    linarith only [h1,h2,h3,Nat.mul_le_mul_left (4*a) H,Nat.mul_le_mul_left (4*a) hb])

include B in
theorem port_cut (hn : 2 ≤ N) (ha : 16*a < N) :
    ∃ S : Finset (RingVertex N), 2 ≤ numComponents (deleteVerts G S) ∧
      (S.card : ℝ) ≤ 8 * a * (numComponents (deleteVerts G S) : ℝ) := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let P := univ.image B.port
  have hc : P.card = 16*a := by
    unfold P
    rw [card_image_of_injective _ B.port.injective]
    simp [RingPort]; omega
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
    (show P.card < (univ : Finset (Fin N)).card by simpa [hc])
  let S := P.image (Prod.mk i)
  let x : {v // v ∉ S} := ⟨(i,u),by simp [S,hu]⟩
  let y : {v // v ∉ S} := ⟨(j,u),by simp [S,hu]⟩
  have h : ¬ (deleteVerts G S).Reachable x y := by
    intro e
    have hh : y.val.1 = i := by
      refine propagate e (fun z => z.val.1 = i) ?_ rfl
      intro z w hw hz
      by_cases he : z.val.1 = w.val.1 ∧ B.block.Adj z.val.2 w.val.2
      · exact he.1.symm.trans hz
      obtain ⟨t,ht,_⟩ := B.outside hw he
      exact (z.property (mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_univ _,ht.symm⟩,
        Prod.ext hz.symm rfl⟩)).elim
    exact absurd (congrArg Fin.val hh) (by decide : (1:ℕ) ≠ 0)
  have H : 2 ≤ numComponents (deleteVerts G S) := by
    rw [numComponents,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨_,_,fun e => h (ConnectedComponent.exact e)⟩
  refine ⟨S,H,?_⟩
  have hS : S.card ≤ 16*a := card_image_le.trans_eq hc
  exact_mod_cast (hS.trans (by nlinarith : 16*a ≤ 8*a*numComponents (deleteVerts G S)))

end BlockRing

namespace RingConstruction

private def Loss (G H : SimpleGraph (Fin N)) :=
  ∀ x y z, G.Adj x y → ¬ H.Adj x y → G.Adj x z → ¬ H.Adj x z → y = z

private def Local (G : SimpleGraph (Fin N)) (q : ℕ) :=
  ∀ A : Finset (Fin N), A.card ≤ 2*q →
    ∑ u ∈ A, (A.filter (G.Adj u)).card ≤ 2*A.card

private structure ShortCycle (G : SimpleGraph (Fin N)) (q : ℕ) where
  start : Fin N
  walk : G.Walk start start
  cycle : walk.IsCycle
  short : walk.length < q

namespace ShortCycle
variable {G : SimpleGraph (Fin N)}

private def verts (C : ShortCycle G q) := C.walk.support.toFinset

private lemma size (C : ShortCycle G q) : C.verts.card < q := by
  let S := C.verts
  have hp := C.cycle
  have hs : S ⊆ C.walk.support.tail.toFinset := by
    intro y hy
    unfold S verts at hy
    generalize C.walk = p at hy hp ⊢
    cases p with
    | nil => exact (hp.not_nil .nil).elim
    | cons e w =>
      simp only [Walk.support_cons,List.mem_toFinset,List.mem_cons] at hy
      rcases hy with rfl|hy
      · exact List.mem_toFinset.mpr w.end_mem_support
      · exact List.mem_toFinset.mpr hy
  exact lt_of_le_of_lt ((card_le_card hs).trans ((List.toFinset_card_le _).trans
    (show C.walk.support.tail.length ≤ C.walk.length by simp))) C.short

private lemma pair (C : ShortCycle G q) {x} (hx : x ∈ C.verts)
    {A} (h : C.verts ⊆ A) :
    ((C.walk.toSubgraph.neighborSet x).toFinset.card = 2) ∧
    (C.walk.toSubgraph.neighborSet x).toFinset ⊆ A.filter (G.Adj x) := by
  constructor
  · rw [Set.toFinset_card,Set.fintypeCard_eq_ncard]
    exact C.cycle.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp hx)
  intro z hz
  have he := (Subgraph.mem_neighborSet ..).mp (Set.mem_toFinset.mp hz)
  exact mem_filter.mpr ⟨h (List.mem_toFinset.mpr
    (C.walk.mem_verts_toSubgraph.mp he.snd_mem)),he.adj_sub⟩

private lemma same_edges (hg : Local G q) (C D : ShortCycle G q)
    {x} (hx : x ∈ C.verts) (hy : x ∈ D.verts) :
    C.walk.edges.toFinset ⊆ D.walk.edges.toFinset := by
  let A := C.verts ∪ D.verts
  have hA : A.card ≤ 2*q := (card_union_le _ _).trans (by have := C.size; have := D.size; omega)
  have hd (v) (hv : v ∈ A) : 2 ≤ (A.filter (G.Adj v)).card := by
    rcases mem_union.mp hv with h|h
    · obtain ⟨he,hs⟩ := C.pair h (show C.verts ⊆ A from subset_union_left)
      exact he.ge.trans (card_le_card hs)
    · obtain ⟨he,hs⟩ := D.pair h (show D.verts ⊆ A from subset_union_right)
      exact he.ge.trans (card_le_card hs)
  have he (v) (hv : v ∈ A) : (A.filter (G.Adj v)).card ≤ 2 := by
    by_contra! h
    have hh := sum_lt_sum hd ⟨v,hv,h⟩
    rw [sum_const,smul_eq_mul] at hh
    have := hg A hA
    omega
  have step (v w) (e : C.walk.toSubgraph.Adj v w) (hv : v ∈ D.verts) :
      D.walk.toSubgraph.Adj v w := by
    obtain ⟨h1,h2⟩ := D.pair hv (show D.verts ⊆ A from subset_union_right)
    have eq := eq_of_subset_of_card_le h2 ((he v (mem_union_right _ hv)).trans_eq h1.symm)
    apply (Subgraph.mem_neighborSet ..).mp
    apply Set.mem_toFinset.mp
    rw [eq]
    exact mem_filter.mpr ⟨mem_union_left _ (List.mem_toFinset.mpr
      (C.walk.mem_verts_toSubgraph.mp e.snd_mem)),e.adj_sub⟩
  have hs (v) (hv : v ∈ C.walk.toSubgraph.verts) : v ∈ D.verts := by
    let z : C.walk.toSubgraph.verts :=
      ⟨x,C.walk.mem_verts_toSubgraph.mpr (List.mem_toFinset.mp hx)⟩
    refine propagate (C.walk.toSubgraph_connected.coe z ⟨v,hv⟩)
      (fun t => t.val ∈ D.verts) ?_ hy
    exact fun _ _ e h => List.mem_toFinset.mpr (D.walk.mem_verts_toSubgraph.mp (step _ _ e h).snd_mem)
  intro e
  induction e using Sym2.inductionOn with
  | _ v w =>
    intro h
    have had := Walk.adj_toSubgraph_iff_mem_edges.mpr (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr (Walk.adj_toSubgraph_iff_mem_edges.mp
      (step v w had (hs v had.fst_mem)))

private lemma edges_nonempty (C : ShortCycle G q) : C.walk.edges.toFinset.Nonempty := by
  have h := C.cycle.not_nil
  generalize C.walk = p at h ⊢
  cases p with
  | nil => exact (h .nil).elim
  | cons e w => exact ⟨_,List.mem_toFinset.mpr (by rw [Walk.edges_cons]; exact List.mem_cons_self)⟩

private def pick (C : ShortCycle G q) := Classical.choose C.edges_nonempty
private lemma picked (C : ShortCycle G q) : C.pick ∈ C.walk.edges.toFinset :=
  Classical.choose_spec C.edges_nonempty

private lemma pick_eq (hg : Local G q) (C D : ShortCycle G q) {x}
    (hx : x ∈ C.verts) (hy : x ∈ D.verts) : C.pick = D.pick := by
  have he := Subset.antisymm (C.same_edges hg D hx hy) (D.same_edges hg C hy hx)
  unfold pick
  generalize_proofs h₁ h₂
  revert h₁ h₂
  rw [he]
  intros
  rfl

end ShortCycle

/-- Short cycles that meet have the same edge set. Choosing from that set makes
the deletion independent of the start vertex and orientation of the walk. -/
private lemma trim_edges {G : SimpleGraph (Fin N)} (hg : Local G q) :
    ∃ H ≤ G, HasGirthAtLeast H q ∧ Loss G H := by
  let M := Set.range (ShortCycle.pick (G := G) (q := q))
  let H := G.deleteEdges M
  have hle : H ≤ G := deleteEdges_le _
  refine ⟨H,hle,?_,?_⟩
  · intro x p hp
    by_contra! hl
    let C : ShortCycle G q := ⟨x,p.mapLe hle,hp.mapLe hle,by simpa [Walk.length_mapLe]⟩
    have he : C.pick ∈ (p.mapLe hle).edges := List.mem_toFinset.mp C.picked
    rw [Walk.edges_mapLe_eq_edges] at he
    have hm := p.edges_subset_edgeSet he
    rw [show H = G.deleteEdges M from rfl,edgeSet_deleteEdges] at hm
    exact hm.2 ⟨C,rfl⟩
  · intro x y z hy hy' hz hz'
    have mem (v) (h : G.Adj x v) (h' : ¬ H.Adj x v) : s(x,v) ∈ M := by
      by_contra hn
      exact h' (deleteEdges_adj.mpr ⟨h,hn⟩)
    obtain ⟨C,hC⟩ := mem y hy hy'
    obtain ⟨D,hD⟩ := mem z hz hz'
    have hx (A : ShortCycle G q) {v} (e : A.pick = s(x,v)) : x ∈ A.verts :=
      List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges
        (List.mem_toFinset.mp A.picked) (by rw [e]; simp))
    have e := hC.symm.trans ((C.pick_eq hg D (hx C hC) (hx D hD)).trans hD)
    simp only [Sym2.eq_iff] at e
    grind

variable {k u m L : ℕ} {G : SimpleGraph (Fin N)}

private def Balanced (f : Fin N → Fin k) :=
  ∀ i, N/k ≤ (univ.filter fun v => f v = i).card ∧
    (univ.filter fun v => f v = i).card ≤ N/k + 1

private def Mixed (G : SimpleGraph (Fin N)) (f : Fin N → Fin k) (u : ℕ) :=
  ∀ A D : Finset (Fin N), u ≤ A.card → u ≤ D.card →
    (∀ x ∈ A, ∀ y ∈ D, f x ≠ f y) → ∃ x ∈ A, ∃ y ∈ D, G.Adj x y

private def Expands (G : SimpleGraph (Fin N)) (m d : ℕ) :=
  ∀ A : Finset (Fin N), A.card ≤ m → d * A.card ≤ (extNeighbors G A).card

private def Separates (G : SimpleGraph (Fin N)) (m L : ℕ) :=
  ∀ A D : Finset (Fin N), m ≤ A.card → (∀ x ∈ A, ∀ y ∈ D, ¬ G.Adj x y) → D.card ≤ L

private lemma separation {f : Fin N → Fin k} (hk : 0 < k) (hb : Balanced f) (hm : Mixed G f u) :
    Separates G (k*u) (N/k+1+u) := by
  intro A D ha h
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (s := A) (t := univ) (fun _ _ => mem_univ _) ⟨⟨0,hk⟩,mem_univ _⟩
    (by simpa using ha : univ.card * u ≤ A.card)
  have he : (D.filter fun v => ¬ f v = i).card < u := by
    by_contra! hn
    obtain ⟨x,hx,y,hy,had⟩ := hm _ _ hi hn (fun _ hx _ hy e =>
      (mem_filter.mp hy).2 (e.symm.trans (mem_filter.mp hx).2))
    exact h _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 had
  have hh := (card_le_card (filter_subset_filter (fun v => f v = i) (subset_univ D))).trans (hb i).2
  have := card_filter_add_card_filter_not (s := D) (fun v => f v = i)
  omega

/-- A minimal union of components containing at least m survivors must be a
single component. Its complement among the survivors has fewer than m vertices. -/
private lemma giant {X : Finset (Fin N)} {C : Type} [Fintype C] (f : Fin N → C)
    (hf : ∀ x ∉ X, ∀ y ∉ X, G.Adj x y → f x = f y)
    (hs : Separates G m L) (hm : 0 < m) (hn : 2*m + 2*L + X.card < N) :
    ∃ c, (Xᶜ.filter fun y => f y ≠ c).card < m := by
  let A (D : Finset C) := Xᶜ.filter fun y => f y ∈ D
  have hX : Xᶜ.card = N-X.card := by rw [card_compl,Fintype.card_fin]
  have cut (D : Finset C) (hd : m ≤ (A D).card) : (A Dᶜ).card ≤ L := by
    apply hs _ _ hd
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_compl.mp hy' (hf _ (mem_compl.mp hx) _ (mem_compl.mp hy) he ▸ hx')
  have hne : (univ.filter fun D : Finset C => m ≤ (A D).card).Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,by simp [A]; omega⟩⟩
  obtain ⟨D,hd,hmin⟩ := exists_minimal hne
  have h := (mem_filter.mp hd).2
  have hbig : 2*m < (A D).card := by
    have hh : (A D).card + (A Dᶜ).card = Xᶜ.card := by
      simpa [A] using card_filter_add_card_filter_not (s := Xᶜ) (fun y => f y ∈ D)
    have := cut D h
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (hm.trans_le h)
  let c := f y
  have hc : c ∈ D := (mem_filter.mp hy).2
  have he : (A (D.erase c)).card < m := by
    by_contra! h'
    exact notMem_erase c D (hmin (mem_filter.mpr ⟨mem_univ _,h'⟩) (erase_subset ..) hc)
  have h1 : m ≤ (A {c}).card := by
    have hsub : A D ⊆ A {c} ∪ A (D.erase c) := by
      intro z hz
      simp [A] at hz ⊢
      by_cases e : f z = c <;> simp [e,hz.1,hz.2]
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  refine ⟨c,?_⟩
  by_contra! h'
  have h2 := cut {c} h1
  have h3 := cut {c}ᶜ (by simpa [A] using h')
  rw [compl_compl] at h3
  have h4 : (A {c}).card + (A {c}ᶜ).card = Xᶜ.card := by
    simpa [A] using card_filter_add_card_filter_not (s := Xᶜ) (fun y => f y = c)
  -- The two sides are both bounded by L.
  omega

private lemma tough_block (hs : Separates G m L) (hm : 0 < m)
    (hL : 32*a*L ≤ N) (hm' : 32*a*m ≤ N) (ha : 1 ≤ a)
    {d : ℕ} (hd : 16*a ≤ d) (he : Expands G m d) : IsTough G (8*a) := by
  intro X hc
  let F := deleteVerts G X
  rw [numComponents,Nat.card_eq_fintype_card] at hc ⊢
  have hsur : Function.Surjective F.connectedComponentMk := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ v => exact ⟨v,rfl⟩
  choose g hg using hsur
  let C := F.ConnectedComponent
  let v (c : C) := (g c).val
  have hv (c : C) : v c ∉ X := (g c).property
  have hne : Nonempty C := Fintype.card_pos_iff.mp (by change 2 ≤ Fintype.card C at hc; omega)
  let f (y : Fin N) := if h : y ∉ X then F.connectedComponentMk ⟨y,h⟩ else Classical.choice hne
  have hf (x) (hx : x ∉ X) (y) (hy : y ∉ X) (e : G.Adj x y) : f x = f y := by
    simp only [f,dif_pos hx,dif_pos hy]
    exact ConnectedComponent.sound (show F.Adj ⟨x,hx⟩ ⟨y,hy⟩ from e).reachable
  have hfv (c) : f (v c) = c := by rw [show f (v c) = _ from dif_pos (hv c)]; exact hg c
  have hi : Function.Injective v := Function.LeftInverse.injective hfv
  suffices 8*a*Fintype.card C ≤ X.card by exact_mod_cast this
  change 2 ≤ Fintype.card C at hc
  by_cases h : N ≤ 4*X.card
  · let A := univ.image v
    have hA : A.card = Fintype.card C := by rw [card_image_of_injective _ hi,card_univ]
    by_cases h' : m ≤ A.card
    · have hh : A.card ≤ L := by
        apply hs A A h'
        intro x hx y hy e
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        obtain ⟨j,_,rfl⟩ := mem_image.mp hy
        have := hf _ (hv i) _ (hv j) e
        rw [hfv,hfv] at this
        exact e.ne (congrArg v this)
      nlinarith [Nat.mul_le_mul_left (32*a) hh]
    · nlinarith [Nat.mul_le_mul_left (32*a) (le_of_not_ge h')]
  obtain ⟨c,hc'⟩ := giant f hf hs hm (by
    have : 32*m ≤ N := by nlinarith
    have : 32*L ≤ N := by nlinarith
    omega)
  let A := Xᶜ.filter fun y => f y ≠ c
  have hb : (univ.erase c).card ≤ A.card := card_le_card_of_injOn v (by
    intro z hz
    exact mem_filter.mpr ⟨mem_compl.mpr (hv z),by rw [hfv]; exact (mem_erase.mp hz).1⟩) hi.injOn
  rw [card_erase_of_mem (mem_univ _),card_univ] at hb
  change Fintype.card C - 1 ≤ A.card at hb
  have hsub : extNeighbors G A ⊆ X := by
    intro y hy
    simp only [extNeighbors,mem_filter,mem_univ,true_and] at hy
    obtain ⟨hy,x,hx,e⟩ := hy
    by_contra h'
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact hy (mem_filter.mpr ⟨mem_compl.mpr h',by rwa [← hf x (mem_compl.mp hx) y h' e]⟩)
  have hfinal := (he A hc'.le).trans (card_le_card hsub)
  nlinarith [Nat.mul_le_mul_left (8*a) (show Fintype.card C ≤ 2*A.card by omega)]

private lemma balanced (N k : ℕ) (hk : 0 < k) : ∃ f : Fin N → Fin k, Balanced f := by
  let f (v : Fin N) : Fin k := ⟨v.val%k,Nat.mod_lt _ hk⟩
  refine ⟨f,?_⟩
  intro i
  constructor
  · rw [← card_range (N/k)]
    have hv (j : ℕ) (hj : j < N/k) : j*k+i.val < N := by
      have := Nat.mul_le_mul_right k (show j+1 ≤ N/k by omega)
      rw [Nat.succ_mul] at this
      have := Nat.div_mul_le_self N k
      omega
    let g (j : Fin (N/k)) : Fin N := ⟨j.val*k+i.val,hv _ j.isLt⟩
    rw [card_range,← Fintype.card_fin (N/k),← card_univ]
    apply card_le_card_of_injOn g
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _,Fin.ext (by simp [f,g,Nat.mod_eq_of_lt i.isLt])⟩
    · intro j _ l _ e
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel (congrArg Fin.val e)))
  · rw [← card_range (N/k+1)]
    apply card_le_card_of_injOn (fun v : Fin N => v.val/k)
    · intro v _; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le))
    · intro x hx y hy e
      have he : x.val%k = y.val%k := congrArg Fin.val
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      apply Fin.ext
      dsimp only at e
      exact (Nat.mod_add_div _ _).symm.trans (by rw [he,e,Nat.mod_add_div])

private def ball (G : SimpleGraph (Fin N)) (q : ℕ) (x : Fin N) :=
  univ.filter fun y => ∃ p : G.Walk x y, p.length ≤ q

private lemma ball_bound {d : ℕ} (hd : ∀ v, deg G v ≤ d) (x : Fin N) (q : ℕ) :
    (ball G q x).card ≤ (d+1)^q := by
  induction q generalizing x with
  | zero =>
    rw [pow_zero]
    refine le_trans (card_le_card (t := {x}) ?_) (card_singleton x).le
    intro y hy
    obtain ⟨p,h⟩ := (mem_filter.mp hy).2
    cases p with
    | nil => exact mem_singleton_self _
    | cons => rw [Walk.length_cons] at h; omega
  | succ q ih =>
    have h : ball G (q+1) x ⊆ (insert x (openNbr G x)).biUnion (ball G q) := by
      intro y hy
      obtain ⟨p,h⟩ := (mem_filter.mp hy).2
      cases p with
      | nil => exact mem_biUnion.mpr ⟨x,mem_insert_self ..,mem_filter.mpr
          ⟨mem_univ _,.nil,Nat.zero_le _⟩⟩
      | cons e p => exact mem_biUnion.mpr ⟨_,mem_insert_of_mem
          (mem_filter.mpr ⟨mem_univ _,e⟩),mem_filter.mpr ⟨mem_univ _,p,by simpa using h⟩⟩
    refine (card_le_card h).trans (card_biUnion_le.trans
      ((sum_le_sum fun i _ => ih i).trans ?_))
    rw [sum_const, smul_eq_mul,pow_succ']
    exact Nat.mul_le_mul_right _ ((card_insert_le ..).trans (Nat.add_le_add_right (hd x) _))

private lemma ports {d : ℕ} {f : Fin N → Fin (64*a)} (ha : 1 ≤ a)
    (hb : Balanced f) (hd : ∀ v, deg G v ≤ d) (h : 16*a*(d+1)^q < N/(64*a)) :
    ∃ p : RingPort a ↪ Fin N, (∀ t, (f (p t)).val = if t.1 then 1 else 0) ∧
      ∀ i j, i ≠ j → ∀ w : G.Walk (p i) (p j), q ≤ w.length := by
  let c (i : RingPort a) : Fin (64*a) := ⟨if i.1 then 1 else 0, by split <;> omega⟩
  have H (S : Finset (RingPort a)) : ∃ p : RingPort a → Fin N,
      (∀ i ∈ S, f (p i) = c i) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → p j ∉ ball G q (p i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at h⟩,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨p,hp,hs⟩ := ih
      let D := S.biUnion fun j => ball G q (p j)
      have hh : D.card < (univ.filter fun v => f v = c i).card := by
        refine lt_of_le_of_lt (card_biUnion_le.trans ((sum_le_sum fun j _ =>
          ball_bound hd (p j) q).trans ?_)) (h.trans_le (hb _).1)
        rw [sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        have := card_le_univ S
        simp [RingPort] at this; omega
      obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_card_lt_card hh
      have h1 (j) (hj : j ∈ S) : v ∉ ball G q (p j) := fun e => hn (mem_biUnion.mpr ⟨j,hj,e⟩)
      have h2 (j) (hj : j ∈ S) : p j ∉ ball G q v := by
        intro e
        obtain ⟨w,hw⟩ := (mem_filter.mp e).2
        exact h1 j hj (mem_filter.mpr ⟨mem_univ _,w.reverse,by simpa⟩)
      refine ⟨Function.update p i v,?_,?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j; rw [Function.update_self]; exact (mem_filter.mp hv).2
        rw [Function.update_of_ne e]
        exact hp j ((mem_insert.mp hj).resolve_left e)
      intro j hj l hl e
      by_cases ej : j = i <;> by_cases el : l = i
      · exact (e (ej.trans el.symm)).elim
      · subst j; rw [Function.update_self,Function.update_of_ne el]
        exact h2 l ((mem_insert.mp hl).resolve_left el)
      · subst l; rw [Function.update_self,Function.update_of_ne ej]
        exact h1 j ((mem_insert.mp hj).resolve_left ej)
      · rw [Function.update_of_ne ej,Function.update_of_ne el]
        exact hs j ((mem_insert.mp hj).resolve_left ej) l ((mem_insert.mp hl).resolve_left el) e
  obtain ⟨p,hp,hs⟩ := H univ
  simp only [mem_univ,forall_const] at hp hs
  have hi : Function.Injective p := by
    intro i j e
    by_contra he
    apply hs i j he
    rw [e]
    exact mem_filter.mpr ⟨mem_univ _,.nil,Nat.zero_le _⟩
  exact ⟨⟨p,hi⟩,fun t => congrArg Fin.val (hp t),fun i j he w =>
    le_of_not_gt fun h' => hs i j he (mem_filter.mpr ⟨mem_univ _,w,h'.le⟩)⟩

private lemma assemble {d : ℕ} {f : Fin N → Fin (64*a)} (ha : 1 ≤ a) (hn : 2 ≤ N)
    (hb : Balanced f) (hd : ∀ v, deg G v ≤ d) (h : 16*a*(d+1)^q < N/(64*a))
    (hp : ∀ x y, G.Adj x y → f x ≠ f y) :
    ∃ H : SimpleGraph (RingVertex N), ∃ B : BlockRing H a q, B.block = G := by
  obtain ⟨p,hp',hs⟩ := ports ha hb hd h
  obtain _ | n := N
  · omega
  let F := Equiv.addRight (1 : Fin (n+1))
  have hf (i) : (F i).val = if i.val+1 < n+1 then i.val+1 else 0 := by
    change (i+1).val = _
    rw [Fin.val_add_one]
    have : (Fin.last n).val = n := rfl
    split <;> split <;> omega
  let R (x y : RingVertex (n+1)) := F x.1 = y.1 ∧ ∃ t, x.2 = p (true,t) ∧ y.2 = p (false,t)
  have hr (x) : ¬ R x x := by
    rintro ⟨_,t,e,e'⟩
    have := p.injective (e.symm.trans e')
    simp at this
  let H : SimpleGraph (RingVertex (n+1)) :=
    ⟨fun x y => (x.1 = y.1 ∧ G.Adj x.2 y.2) ∨ R x y ∨ R y x,
      ⟨by
        rintro x y (h|h|h)
        exacts [.inl ⟨h.1.symm,h.2.symm⟩,.inr (.inr h),.inr (.inl h)]⟩,
      ⟨by intro x; simp [hr]⟩⟩
  exact ⟨H,⟨G,f,hp,p,hp',hs,F,hf,fun _ _ => Iff.rfl⟩,rfl⟩

-- Coins are indexed by unordered pairs. The graph ignores same-color pairs.
private abbrev Trial (N : ℕ) := Sym2 (Fin N)
private abbrev Sample (N : ℕ) := Trial N → Bool

private def randomGraph (f : Fin N → Fin k) (b : Sample N) : SimpleGraph (Fin N) :=
  ⟨fun x y => f x ≠ f y ∧ b s(x,y) = true,
    ⟨fun _ _ h => ⟨Ne.symm h.1,by rw [Sym2.eq_swap]; exact h.2⟩⟩,⟨fun _ h => h.1 rfl⟩⟩

private def count (A : Finset (Trial N)) (b : Sample N) := (A.filter fun e => b e = true).card

private def potential (f : Fin N → Fin k) (A D : Finset (Fin N)) :=
  ((A ×ˢ D).filter fun e => f e.1 ≠ f e.2)

private def tests (f : Fin N → Fin k) (A D : Finset (Fin N)) :=
  (potential f A D).image fun e => s(e.1,e.2)

private lemma test_size (f : Fin N → Fin k) {A D : Finset (Fin N)} (h : Disjoint A D) :
    (tests f A D).card = ∑ x ∈ A, (D.filter fun y => f x ≠ f y).card := by
  unfold tests
  rw [card_image_of_injOn]
  · simp only [potential,card_filter,sum_product]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    rcases Sym2.eq_iff.mp he with he|he
    · exact Prod.ext he.1 he.2
    · exact (Finset.disjoint_left.mp h (mem_product.mp (mem_filter.mp hx).1).1
        (by rw [show x = v from he.1]; exact (mem_product.mp (mem_filter.mp hu).1).2 : x ∈ D)).elim

private lemma few_tests {A D : Finset (Fin N)} {f : Fin N → Fin k} {b : Sample N}
    (hl : Loss (randomGraph f b) G) (h : ∀ x ∈ A, ∀ y ∈ D, ¬G.Adj x y) :
    count (tests f A D) b ≤ A.card := by
  let P := (potential f A D).filter fun e => b s(e.1,e.2) = true
  have hs : ((tests f A D).filter fun e => b e = true) ⊆ P.image fun e => s(e.1,e.2) := by
    intro e he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hb⟩,rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans (card_le_card_of_injOn Prod.fst ?_ ?_))
  · intro e he; exact (mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1).1
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    change x = u at he
    subst u
    simp only [P,potential,Finset.mem_coe,mem_filter,mem_product] at hx hu
    exact Prod.ext rfl (hl x y v ⟨hx.1.2,hx.2⟩ (h _ hx.1.1.1 _ hx.1.1.2)
      ⟨hu.1.2,hu.2⟩ (h _ hu.1.1.1 _ hu.1.1.2))

private lemma internal_count {f : Fin N → Fin k} {b : Sample N}
    (h : G ≤ randomGraph f b) (A : Finset (Fin N)) :
    ∑ x ∈ A, (A.filter (G.Adj x)).card ≤ 2 * count A.sym2 b := by
  let P := (A ×ˢ A).filter fun e => G.Adj e.1 e.2
  have he : P.card = ∑ x ∈ A, (A.filter (G.Adj x)).card := by
    simp only [P,card_filter,sum_product]
  rw [← he]
  let T := A.sym2.filter fun e => b e = true
  have ht : 2 * count A.sym2 b = ((univ : Finset Bool) ×ˢ T).card := by
    rw [card_product,card_univ,Fintype.card_bool]; rfl
  rw [ht]
  apply card_le_card_of_injOn (fun e => (decide (e.1 < e.2),s(e.1,e.2)))
  · rintro ⟨x,y⟩ hx
    obtain ⟨hs,e⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_product.mp hs
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨by simpa using And.intro hx hy,(h e).2⟩⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    simp only [Prod.mk.injEq,Sym2.eq_iff,decide_eq_decide] at e ⊢
    omega

private lemma delta_count (f : Fin N → Fin k) (b : Sample N) (v : Fin N) :
    deg (randomGraph f b) v ≤ count (univ.image fun y => s(v,y)) b := by
  unfold deg count
  apply card_le_card_of_injOn (fun y => s(v,y))
  · intro y hy
    have e : (randomGraph f b).Adj v y := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_image.mpr ⟨y,mem_univ _,rfl⟩,e.2⟩
  · intro x _ y _ e; simp only [Sym2.eq_iff] at e; grind

private lemma dest_bound {f : Fin N → Fin k} (hb : Balanced f) (A Y : Finset (Fin N))
    (h : 2 * (A.card + Y.card + (N/k+1)) ≤ N) :
    A.card * N ≤ 2 * (tests f A (A ∪ Y)ᶜ).card := by
  rw [test_size _ (by simp [Finset.disjoint_left]; grind),Finset.mul_sum]
  have hh (x : Fin N) : N ≤ 2 * ((A ∪ Y)ᶜ.filter fun y => f x ≠ f y).card := by
    have h1 := card_union_le A Y
    have h2 := card_add_card_compl (A ∪ Y)
    rw [Fintype.card_fin] at h2
    have h3 := (card_le_card (filter_subset_filter (fun y => f y = f x)
      (subset_univ (A ∪ Y)ᶜ))).trans (hb _).2
    have h4 := card_filter_add_card_filter_not (s := (A ∪ Y)ᶜ) (fun y => f y = f x)
    simp only [ne_eq, eq_comm (a := f x)]
    omega
  simpa using sum_le_sum (s := A) fun x _ => hh x

private lemma mix_size {f : Fin N → Fin k} {A D : Finset (Fin N)}
    (h : ∀ x ∈ A, ∀ y ∈ D, f x ≠ f y) :
    (tests f A D).card = A.card * D.card := by
  rw [test_size _ (Finset.disjoint_left.mpr fun x hx hy => h _ hx _ hy rfl)]
  simpa using sum_congr (s₁ := A) rfl (fun x hx => congrArg Finset.card
    (filter_true_of_mem (s := D) (p := fun y => f x ≠ f y) (h x hx)))

private lemma union_bound {J : Type*} (μ : FinDist Ω) (T : Finset J) (E : J → Ω → Prop)
    {z : ℝ} (h : ∀ i ∈ T, μ.prob (E i) ≤ z) :
    μ.prob (fun b => ∃ i ∈ T, E i b) ≤ T.card * z := by
  refine (μ.prob_biUnion_le T E).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]

variable {p : ℝ}

private lemma count_eq (A : Finset (Trial N)) (b : Sample N) :
    (∑ e, if e ∈ A ∧ b e = true then (1 : ℝ) else 0) = count A b := by
  rw [sum_boole]
  unfold count
  congr 2
  ext; simp

private lemma count_low (hp : 0 ≤ p) (ho : p ≤ 1) (A : Finset (Trial N)) (z : ℝ)
    (h : 2*z ≤ A.card*p) :
    (coins _ hp ho).prob (fun b => (count A b : ℝ) ≤ z) ≤ exp (-(A.card*p)/8) := by
  have H := exp_tail_indep_lower (fun _ : Trial N => FinDist.bernoulli p hp ho)
    (fun e b => if e ∈ A ∧ b = true then 1 else 0) (by intros; split <;> simp)
    (μ := A.card*p) (by simp [FinDist.expect, FinDist.bernoulli])
  refine le_trans ((coins _ hp ho).prob_mono ?_) (H.1.trans H.2)
  intro b hb
  rw [count_eq]
  exact le_trans hb (by linarith)

private lemma count_high (hp : 0 ≤ p) (ho : p ≤ 1) (A : Finset (Trial N)) (z : ℝ)
    (h : A.card*p ≤ z) :
    (coins _ hp ho).prob (fun b => 2*z ≤ (count A b : ℝ)) ≤ exp (-z/3) := by
  have H := exp_tail_indep_upper (fun _ : Trial N => FinDist.bernoulli p hp ho)
    (fun e b => if e ∈ A ∧ b = true then 1 else 0) (by intros; split <;> simp)
    (μ := A.card*p) (by simp [FinDist.expect, FinDist.bernoulli]) (2*z)
  simp_rw [count_eq] at H
  refine H.trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right two_thirds_lt_log_two.le
    (show 0 ≤ z from le_trans (by positivity) h)]

private lemma count_many (hp : 0 ≤ p) (ho : p ≤ 1) (A : Finset (Trial N)) (v : ℕ) :
    (coins _ hp ho).prob (fun b => v ≤ count A b) ≤ (A.card*p)^v := by
  let E (D : Finset (Trial N)) (b : Sample N) := ∀ e ∈ D, b e = true
  have he (D) (hd : D ∈ A.powersetCard v) : (coins _ hp ho).prob (E D) ≤ p^v := by
    have H := all_prob (fun _ : Trial N => FinDist.bernoulli p hp ho)
      (fun e => {e}) (fun e b => b e = true) (by intro i j h; simp [h])
      (by intro i x y e; dsimp; rw [e _ (mem_singleton_self _)]) D
    rw [show E D = _ from rfl,H]
    simp only [one_prob,prod_const,(mem_powersetCard.mp hd).2,le_refl]
  refine le_trans ((coins _ hp ho).prob_mono ?_) ((union_bound _ _ E he).trans ?_)
  · intro b hb
    obtain ⟨D,hD,he'⟩ := exists_subset_card_eq hb
    exact ⟨D,mem_powersetCard.mpr ⟨hD.trans (filter_subset _ _),he'⟩,fun _ h => (mem_filter.mp (hD h)).2⟩
  · rw [card_powersetCard,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)

-- The ceiling of v/(2q) handles both intersecting cycles and small-set sparsity.
private def extra (q v : ℕ) := (v-1)/(2*q)+1

private def Thin (q : ℕ) (b : Sample N) :=
  ∀ A : Finset (Fin N), 1 ≤ A.card → (A.card : ℝ) ≤ log N ^ 2 →
    count A.sym2 b < A.card + extra q A.card

private lemma small_subsets {f : Fin N → Fin k} {b : Sample N} (hq : 1 ≤ q)
    (hq' : 2*(q:ℝ) ≤ log N ^ 2) (hb : Thin q b) (h : G ≤ randomGraph f b) :
    Local G q ∧ BlockRing.Sparse G q := by
  constructor
  · intro A ha
    by_cases h0 : A.card = 0
    · simp [card_eq_zero.mp h0]
    have he := hb A (by omega) (le_trans (by exact_mod_cast ha) hq')
    rw [extra,Nat.div_eq_of_lt (by omega : A.card-1 < 2*q)] at he
    have := internal_count h A
    omega
  · intro A ha
    by_cases h0 : A.card = 0
    · simp [card_eq_zero.mp h0]
    have he := hb A (by omega) ha
    unfold extra at he
    have h1 := Nat.div_mul_le_self (A.card-1) (2*q)
    have h2 := Nat.mul_le_mul_left q (internal_count h A)
    have h3 := Nat.mul_le_mul_left (2*q) (show count A.sym2 b ≤
      A.card + (A.card-1)/(2*q) by omega)
    linarith [Nat.sub_le A.card 1]

private lemma many_est {v l : ℕ} {x : ℝ} (hx : 10 ≤ x) (hn : exp x = N)
    (hp : p = x^80/N) (hq : 2000*q*log x ≤ x) (hq0 : 1 ≤ q) (hl : 1 ≤ l)
    (hv : v ≤ 2*q*l) (hs : (v : ℝ) ≤ x^2) :
    (N : ℝ)^v * (((v+1).choose 2 : ℕ) * p)^(v+l) ≤ exp (-x/2) := by
  have h0 : 0 < x := by linarith
  have hN : (0 : ℝ) < N := hn ▸ exp_pos _
  have h1 : (((v+1).choose 2 : ℕ) : ℝ) ≤ x^5 := by
    have H : (v+1).choose 2 ≤ (v+1)*v := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]; exact Nat.div_le_self ..
    refine le_trans (Nat.cast_le.mpr H) ?_
    push_cast
    calc
      _ ≤ (x^2+1) * x^2 := by gcongr
      _ ≤ x^5 := by nlinarith [mul_le_mul_of_nonneg_right (show x^2+1 ≤ x^3 by nlinarith) (sq_nonneg x)]
  have h2 : (((v+1).choose 2 : ℕ) * p : ℝ) ≤ exp (85 * log x - x) := by
    rw [hp,exp_sub,hn, show 85*log x = log (x^85) by rw [log_pow];norm_num,exp_log (by positivity)]
    rw [← mul_div_assoc,show x^85 = x^5*x^80 by ring]
    gcongr
  have h3 : (v : ℝ) ≤ 2*q*l := by exact_mod_cast hv
  have h4 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlog : 0 ≤ log x := log_nonneg (by linarith)
  have h5 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hlx : 85 * log x ≤ x/4 := by nlinarith
  have h6 : 85 * (v : ℝ) * log x ≤ x*l/4 := by
    linarith only [mul_le_mul_of_nonneg_right h3 hlog,
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) l),
      show 0 ≤ (q:ℝ)*log x*l by positivity]
  have hp0 : 0 ≤ p := hp.symm ▸ (by positivity : 0 ≤ x^80/N)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 (v+l))
    (show 0 ≤ (N : ℝ)^v by positivity)).trans ?_
  rw [← hn,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_add]
  linarith only [h6,mul_le_mul_of_nonneg_right hlx (Nat.cast_nonneg (α := ℝ) l),
    mul_le_mul_of_nonneg_left h4 h0.le]

private lemma thin_prob (hp : 0 ≤ p) (ho : p ≤ 1) (he : p = log N ^ 80/N)
    (hx : 10 ≤ log N) (hn : 0 < (N : ℝ)) (hq : 1 ≤ q) (hq' : 2000*q*log (log N) ≤ log N) :
    (coins (Trial N) hp ho).prob (fun b => ¬Thin q b) ≤ 1/8 := by
  let x := log N
  let μ := coins (Trial N) hp ho
  let E (v : ℕ) (A : Finset (Fin N)) (b : Sample N) :=
    v + extra q v ≤ count A.sym2 b
  let F (v : ℕ) (b : Sample N) := ∃ A ∈ powersetCard v univ, E v A b
  let T := Icc 1 ⌊x^2⌋₊
  have h (v) (hv : v ∈ T) : μ.prob (F v) ≤ exp (-x/2) := by
    obtain ⟨hv,hv'⟩ := mem_Icc.mp hv
    have hz : v ≤ 2*q*extra q v := by
      have := Nat.mod_add_div (v-1) (2*q)
      have := Nat.mod_lt (v-1) (by omega : 0 < 2*q)
      unfold extra; rw [Nat.mul_add,Nat.mul_one]; omega
    have h1 := many_est hx (exp_log hn) he hq' hq (Nat.le_add_left 1 ((v-1)/(2*q)) : 1 ≤ extra q v)
      hz ((Nat.le_floor_iff (by positivity)).mp hv')
    refine le_trans (union_bound μ (powersetCard v univ) (E v)
      (z := (((v+1).choose 2 : ℕ) * p : ℝ)^(v+extra q v)) ?_) (le_trans ?_ h1)
    · intro A ha
      have H := count_many hp ho A.sym2 (v+extra q v)
      rw [card_sym2,(mem_powersetCard.mp ha).2] at H
      exact H
    · rw [card_powersetCard,card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (by positivity)
  refine le_trans (μ.prob_mono ?_) ((union_bound μ T F h).trans ?_)
  · intro b hb
    unfold Thin at hb
    push Not at hb
    obtain ⟨A,ha,hb,hc⟩ := hb
    exact ⟨_,mem_Icc.mpr ⟨ha,Nat.le_floor hb⟩,A,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hc⟩
  · have ht : (T.card : ℝ) ≤ x^2 := by
      simp only [T,Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le (sq_nonneg _)
    have hy : 10 ≤ x := hx
    have hl : 2000*log x ≤ x := by
      have h0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      change 2000*q*log x ≤ x at hq'
      nlinarith [log_nonneg (show 1 ≤ x by linarith)]
    calc
      _ ≤ x^2*exp (-x/2) := by gcongr
      _ = exp (2*log x + -x/2) := by
        rw [exp_add,show 2*log x = log (x^2) by rw [log_pow];norm_num,exp_log (by positivity)]
      _ ≤ exp (-3) := exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
        have he' : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
        rw [he']
        have : (2:ℝ)^3 ≤ exp 1 ^ 3 := by gcongr; linarith [one_add_le_exp 1]
        linarith

private lemma tiny (h : 10 ≤ log N) (hn : 0 < (N : ℝ)) :
    (N : ℝ) * exp (-2*log N) ≤ 1/8 := by
  have he : 8 ≤ (N : ℝ) := by linarith [log_le_sub_one_of_pos hn]
  conv_lhs => lhs; rw [← exp_log hn]
  rw [← exp_add, show log N + -2*log N = -log N by ring,exp_neg,exp_log hn,one_div]
  exact one_div_le_one_div_of_le (by norm_num) he |> fun H => by simpa only [one_div] using H

private def Over (f : Fin N → Fin k) (b : Sample N) :=
  ∃ v ∈ (univ : Finset (Fin N)), 2*log N^80 ≤ (deg (randomGraph f b) v : ℝ)

private lemma over_prob (f : Fin N → Fin k) (hp : 0 ≤ p) (ho : p ≤ 1)
    (hn : 0 < (N : ℝ)) (hx : 10 ≤ log N) (he : N*p = log N^80)
    (hd : 6*log N ≤ log N^80) : (coins _ hp ho).prob (Over f) ≤ 1/8 := by
  let μ := coins (Trial N) hp ho
  refine le_trans (union_bound μ univ
    (fun v b => 2*log N^80 ≤ (deg (randomGraph f b) v : ℝ)) (z := exp (-2*log N)) ?_)
    (by rw [card_univ,Fintype.card_fin]; exact tiny hx hn)
  intro v _
  let A := univ.image fun y => s(v,y)
  have hA : (A.card : ℝ)*p ≤ log N^80 := by
    rw [← he]; gcongr
    exact card_image_le.trans (by simp)
  refine (μ.prob_mono ?_).trans ((count_high hp ho A _ hA).trans (exp_le_exp.mpr (by linarith)))
  exact fun b h => h.trans (Nat.cast_le.mpr (delta_count f b v))

private def Unmixed (f : Fin N → Fin k) (u : ℕ) (b : Sample N) :=
  ∃ P ∈ (univ : Finset (Finset (Fin N) × Finset (Fin N))),
    u ≤ P.1.card ∧ u ≤ P.2.card ∧ (∀ x ∈ P.1, ∀ y ∈ P.2, f x ≠ f y) ∧
      count (tests f P.1 P.2) b ≤ N

private lemma mix_prob (f : Fin N → Fin k) (hp : 0 ≤ p) (ho : p ≤ 1)
    (hn : 10 ≤ (N : ℝ)) (hu : 32*N ≤ (u : ℝ)*u*p) :
    (coins _ hp ho).prob (Unmixed f u) ≤ 1/8 := by
  let μ := coins (Trial N) hp ho
  unfold Unmixed
  refine (union_bound μ _ _ (z := exp (-4*N)) ?_).trans ?_
  · rintro ⟨A,D⟩ _
    by_cases h : u ≤ A.card ∧ u ≤ D.card ∧ (∀ x ∈ A, ∀ y ∈ D, f x ≠ f y)
    · have hh : 32*N ≤ ((tests f A D).card : ℝ)*p := by
        rw [mix_size h.2.2,Nat.cast_mul]; exact hu.trans (by gcongr <;> tauto)
      refine (μ.prob_mono ?_).trans ((count_low hp ho (tests f A D) N (by linarith)).trans
        (exp_le_exp.mpr (by linarith)))
      exact fun b hb => Nat.cast_le.mpr hb.2.2.2
    · simp only [FinDist.prob]
      rw [sum_eq_zero]
      · exact (exp_pos _).le
      · intro b _; exact if_neg (fun hb => h ⟨hb.1,hb.2.1,hb.2.2.1⟩)
  · rw [card_univ,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin]
    push_cast
    have h : (2:ℝ)^N ≤ exp N := by
      simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith [one_add_le_exp 1] : (2:ℝ) ≤ exp 1) N |>.trans_eq (exp_nat_mul 1 N).symm
    calc
      _ ≤ exp N * exp N * exp (-4*N) := by gcongr
      _ ≤ _ := by
        rw [← exp_add,← exp_add,show (N:ℝ)+N+ -4*N = -(2*N) by ring,
          exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
        linarith [one_add_le_exp (2*N)]

private def Fail (f : Fin N → Fin k) (m d : ℕ) (b : Sample N) :=
  ∃ j ∈ Icc 1 m, ∃ P ∈ (powersetCard j univ ×ˢ powersetCard (d*j) univ),
    count (tests f P.1 (P.1 ∪ P.2)ᶜ) b ≤ j

private lemma fail_one {d j : ℕ} {f : Fin N → Fin k} (hb : Balanced f)
    (hp : 0 ≤ p) (ho : p ≤ 1) (he : N*p = log N^80) (hd : 4 ≤ log N^80)
    (hj : 2*(j+d*j+(N/k+1)) ≤ N) :
    (coins _ hp ho).prob (fun b => ∃ P ∈ (powersetCard j univ ×ˢ powersetCard (d*j) univ),
      count (tests f P.1 (P.1 ∪ P.2)ᶜ) b ≤ j) ≤
      (N:ℝ)^j * N^(d*j) * exp (-(j*log N^80)/16) := by
  refine (union_bound _ _ _ (z := exp (-(j*log N^80)/16)) ?_).trans ?_
  · rintro ⟨A,Y⟩ h
    obtain ⟨hA,hY⟩ := mem_product.mp h
    have ha : A.card = j := (mem_powersetCard.mp hA).2
    have hy : Y.card = d*j := (mem_powersetCard.mp hY).2
    let T := tests f A (A ∪ Y)ᶜ
    have hh : (j:ℝ)*N ≤ 2*T.card := by
      exact_mod_cast (show j*N ≤ 2*T.card by rw [← ha]; exact dest_bound hb A Y (by rwa [ha,hy]))
    have hh' : (j:ℝ)*log N^80 ≤ 2*(T.card*p) := by
      rw [← he]; linarith only [mul_le_mul_of_nonneg_right hh hp]
    refine ((coins _ hp ho).prob_mono ?_).trans ((count_low hp ho T j (by nlinarith)).trans
      (exp_le_exp.mpr (by linarith)))
    exact fun b h => Nat.cast_le.mpr h
  · simp only [card_product,card_powersetCard,card_univ,Fintype.card_fin,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact_mod_cast Nat.mul_le_mul (Nat.choose_le_pow N j) (Nat.choose_le_pow N (d*j))

private lemma fail_prob {d : ℕ} {f : Fin N → Fin k} (hb : Balanced f)
    (hp : 0 ≤ p) (ho : p ≤ 1) (he : N*p = log N^80)
    (hn : 0 < (N : ℝ)) (hx : 10 ≤ log N) (hd : 16*(d+3:ℝ)*log N ≤ log N^80)
    (hm : 2*(m+d*m+(N/k+1)) ≤ N) : (coins _ hp ho).prob (Fail f m d) ≤ 1/8 := by
  unfold Fail
  refine (union_bound _ _ _ (z := exp (-2*log N)) ?_).trans ?_
  · intro j hj
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    refine (fail_one hb hp ho he (by nlinarith) (j := j) (d := d)
      (by nlinarith [Nat.mul_le_mul_left d hj'])).trans ?_
    rw [← exp_log hn] at hd ⊢
    simp only [log_exp] at hd ⊢
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp,Nat.cast_mul]
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right hjr (show 0 ≤ log N by linarith)]
  · rw [Nat.card_Icc,Nat.add_sub_cancel]
    have hmk : m ≤ N := by have := Nat.zero_le (N/k); omega
    exact le_trans (by gcongr) (tiny hx hn)

private lemma expansion {d : ℕ} {f : Fin N → Fin k} {b : Sample N}
    (hl : Loss (randomGraph f b) G) (hf : ¬ Fail f m d b) (hd : d*m ≤ N) :
    Expands G m d := by
  intro A hA
  by_contra! he
  have hj : 1 ≤ A.card := Nat.pos_of_ne_zero (by intro e; simp [e] at he)
  obtain ⟨Y,hy,hy'⟩ := exists_superset_card_eq he.le
    (by rw [Fintype.card_fin]; exact (Nat.mul_le_mul_left d hA).trans hd)
  apply hf
  refine ⟨A.card,mem_Icc.mpr ⟨hj,hA⟩,(A,Y),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_powersetCard.mpr ⟨subset_univ _,hy'⟩⟩,
    few_tests hl ?_⟩
  intro x hx y hy' h
  have e := not_or.mp (mt mem_union.mpr (mem_compl.mp hy'))
  apply e.2
  apply hy
  simp only [extNeighbors,mem_filter,mem_univ,true_and]
  exact ⟨e.1,x,hx,h⟩

private lemma mixing {f : Fin N → Fin k} {b : Sample N}
    (hl : Loss (randomGraph f b) G) (hf : ¬ Unmixed f u b) : Mixed G f u := by
  intro A D ha hd h
  by_contra! he
  exact hf ⟨(A,D),mem_univ _,ha,hd,h,(few_tests hl he).trans
    ((card_le_univ _).trans_eq (Fintype.card_fin N))⟩

private def threshold (N : ℕ) := ⌊(N : ℝ)/log N^30⌋₊
private def expansionRate (N : ℕ) := ⌈4*log N^12⌉₊
private def degreeCap (N : ℕ) := ⌊2*log N^80⌋₊

private structure Setup (N a : ℕ) : Prop where
  large : 65536 ≤ N
  size : 16*a < N
  x : 10 ≤ log N
  q : 16 ≤ ringGirth N
  qle : (ringGirth N : ℝ) ≤ log N
  qlog : 2000*ringGirth N*log (log N) ≤ log N
  prob : log N^80 ≤ N
  mean : 32*N ≤ (threshold N : ℝ)*threshold N*(log N^80/N)
  expRate : 16*((expansionRate N : ℝ)+3)*log N ≤ log N^80
  expLarge : 16*a ≤ expansionRate N
  destinations : 2*(64*a*threshold N + expansionRate N*(64*a*threshold N) +
    (N/(64*a)+1)) ≤ N
  positive : 0 < threshold N
  cap : 32*a*(N/(64*a)+1+threshold N) ≤ N
  small : 32*a*(64*a*threshold N) ≤ N
  room : 16*a*(degreeCap N+1)^ringGirth N < N/(64*a)

private lemma sample {f : Fin N → Fin (64*a)} (hb : Balanced f) (s : Setup N a) :
    ∃ b : Sample N, ¬Over f b ∧ Thin (ringGirth N) b ∧ ¬Unmixed f (threshold N) b ∧
      ¬Fail f (64*a*threshold N) (expansionRate N) b := by
  let p := log N^80 / N
  have hn : (10 : ℝ) ≤ N := by exact_mod_cast (show 10 ≤ N by have := s.large; omega)
  have hn' : (0 : ℝ) < N := by linarith
  have hp : 0 ≤ p := by unfold p; positivity
  have ho : p ≤ 1 := (div_le_one hn').mpr s.prob
  have he : (N:ℝ)*p = log N^80 := mul_div_cancel₀ _ hn'.ne'
  let μ := coins (Trial N) hp ho
  have h1 := over_prob f hp ho hn' s.x he (by
    have hx := s.x; nlinarith [s.expRate, Nat.cast_nonneg (α := ℝ) (expansionRate N)])
  have h2 := thin_prob hp ho rfl s.x hn' (by have := s.q; omega : 1 ≤ ringGirth N) s.qlog
  have h3 := mix_prob f hp ho hn s.mean
  have h4 := fail_prob hb hp ho he hn' s.x s.expRate s.destinations
  have H := (μ.prob_union_le _ _).trans (add_le_add
    ((μ.prob_union_le _ _).trans (add_le_add h1 h2))
    ((μ.prob_union_le _ _).trans (add_le_add h3 h4)))
  obtain ⟨b,_,h⟩ := μ.exists_of_prob_lt_one (H.trans_lt (by norm_num))
  push Not at h
  exact ⟨b,h.1.1,h.1.2,h.2⟩

private lemma core (ha : 1 ≤ a) (s : Setup N a) :
    ∃ G : SimpleGraph (Fin N), ∃ f : Fin N → Fin (64*a),
      Balanced f ∧ (∀ x y, G.Adj x y → f x ≠ f y) ∧ (∀ v, deg G v ≤ degreeCap N) ∧
      HasGirthAtLeast G (ringGirth N) ∧ BlockRing.Sparse G (ringGirth N) ∧
      Expands G (64*a*threshold N) (expansionRate N) ∧ Mixed G f (threshold N) ∧
      IsTough G (8*a) := by
  have hk : 0 < 64*a := by omega
  obtain ⟨f,hb⟩ := balanced N (64*a) hk
  obtain ⟨b,h1,h2,h3,h4⟩ := sample hb s
  have hq : 1 ≤ ringGirth N := by have := s.q; omega
  have hq' : 2*(ringGirth N : ℝ) ≤ log N ^ 2 := by nlinarith [s.x,s.qle]
  obtain ⟨G,hle,hg,hl⟩ := trim_edges (small_subsets hq hq' h2
    (le_refl (randomGraph f b))).1
  have hs := (small_subsets hq hq' h2 hle).2
  have hm := mixing hl h3
  have he := expansion hl h4 (by have := s.destinations; have := Nat.zero_le (N/(64*a)); omega)
  have ht := tough_block (separation hk hb hm) (Nat.mul_pos hk s.positive)
    s.cap s.small ha s.expLarge he
  have hd (v) : deg G v ≤ degreeCap N := by
    apply Nat.le_floor
    have h : deg G v ≤ deg (randomGraph f b) v := by
      apply card_le_card
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,hle (mem_filter.mp hu).2⟩
    exact (Nat.cast_le.mpr h).trans (le_of_not_ge fun e => h1 ⟨v,mem_univ _,e⟩)
  exact ⟨G,f,hb,fun _ _ h => (hle h).1,hd,hg,hs,he,hm,ht⟩

private lemma block (ha : 1 ≤ a) (s : Setup N a) :
    ∃ H : SimpleGraph (RingVertex N), ∃ B : BlockRing H a (ringGirth N),
      HasGirthAtLeast B.block (ringGirth N) ∧ BlockRing.Sparse B.block (ringGirth N) ∧
      IsTough B.block (8*a) := by
  obtain ⟨G,f,hb,hf,hd,hg,hs,_,_,ht⟩ := core ha s
  obtain ⟨H,B,e⟩ := assemble ha (by have := s.large; omega) hb hd s.room hf
  exact ⟨H,B,by rw [e]; exact hg,by rw [e]; exact hs,by rw [e]; exact ht⟩

private lemma gap {x : ℝ} (hx : 1000000 ≤ x) {i j : ℕ} (h : i < j) :
    1000000 * x^i ≤ x^j := by
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ x^i)).trans
    ((pow_succ' x i).symm.le.trans (pow_le_pow_right₀ (by linarith : 1 ≤ x) h))

private lemma room_bound {x : ℝ} (hx : 1000000 ≤ x) (hn : exp x = N)
    (ha : (a : ℝ) ≤ x^10) (ha' : 1 ≤ a) (hq : 2000*q*log x ≤ x) (hq' : 16 ≤ q)
    {D : ℕ} (hd : (D : ℝ) ≤ 2*x^80) :
    16*a*(D+1)^q < N/(64*a) := by
  have h0 : 1 ≤ x := by linarith
  have hq0 : (16 : ℝ) ≤ q := by exact_mod_cast hq'
  have hl := log_nonneg h0
  have h1 : ((D:ℝ)+1)^q ≤ exp (x/2) := by
    have h : (D:ℝ)+1 ≤ x^81 := by
      linarith [gap hx (by decide : 80 < 81),one_le_pow₀ (n := 80) h0]
    apply (pow_le_pow_left₀ (by positivity) h q).trans
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_pow,log_pow,log_exp]
    push_cast
    nlinarith
  have h2 : 2048*x^20 < exp (x/2) := by
    apply lt_of_le_of_lt (b := x^21)
    · linarith [gap hx (by decide : 20 < 21), show 0 ≤ x^20 by positivity]
    rw [← log_lt_log_iff (by positivity) (exp_pos _), log_pow,log_exp]
    push_cast
    nlinarith
  have h3 : (16*(a:ℝ)*((D:ℝ)+1)^q + 1) * (64*a) ≤ N := by
    rw [← hn, ← add_halves x,exp_add]
    have h4 : 1 ≤ exp (x/2) := one_le_exp_iff.mpr (by linarith)
    have h5 : 1 ≤ x^10 := one_le_pow₀ h0
    have h6 : (a:ℝ)^2 ≤ x^20 := by rw [show x^20 = (x^10)^2 by ring]; gcongr
    have h7 := mul_le_mul h6 h1 (by positivity) (by positivity)
    have h8 : (a:ℝ) ≤ x^20 * exp (x/2) :=
      ha.trans ((pow_le_pow_right₀ h0 (by decide : 10 ≤ 20)).trans
        (le_mul_of_one_le_right (by positivity) h4))
    linarith only [h7,h8,mul_le_mul_of_nonneg_right h2.le (exp_pos (x/2)).le,
      show 0 ≤ x^20 * exp (x/2) by positivity]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 64*a)).mpr (by exact_mod_cast h3)

private lemma threshold_bounds {x : ℝ} (hx : 1000000 ≤ x) (hn : x^100 ≤ N)
    (hu : u = ⌊(N : ℝ)/x^30⌋₊) :
    0 < u ∧ u*x^30 ≤ (N:ℝ) ∧ 32*N ≤ (u : ℝ)*u*(x^80/N) := by
  have h0 : 1 ≤ x := by linarith
  have h1 : 2*x^30 ≤ (N:ℝ) := by
    linarith [gap hx (by decide : 30 < 100), one_le_pow₀ (n := 30) h0]
  have hp : (0:ℝ) < N := by linarith [one_le_pow₀ (n := 30) h0]
  have h2 : (u : ℝ)*x^30 ≤ N := by
    rw [hu]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h3 : (N:ℝ) ≤ 2*(u : ℝ)*x^30 := by
    have H : (N:ℝ)/x^30 < u+ (1:ℝ) := hu.symm ▸ Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ (by positivity)).mp H,h1]
  have hu' : 0 < u := Nat.pos_of_ne_zero (by
    intro e
    rw [e,Nat.cast_zero, mul_zero,zero_mul] at h3
    linarith)
  refine ⟨hu',h2,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ hp]
  calc
    _ = 32*(N:ℝ)^2 := by ring
    _ ≤ 32*(2*(u:ℝ)*x^30)^2 := by gcongr
    _ = (u:ℝ)*u*(128*x^60) := by ring
    _ ≤ _ := by
      gcongr
      linarith [gap hx (by decide : 60 < 80),show 0 ≤ x^60 by positivity]

private lemma capacity {x : ℝ} (hx : 1000000 ≤ x) (hn : x^100 ≤ N)
    (ha : (a:ℝ) ≤ x^10) (ha' : 1 ≤ a) (hu : (u:ℝ)*x^30 ≤ N)
    {d : ℕ} (hd : (d:ℝ) ≤ 5*x^12) :
    16*a < N ∧ 32*a*(N/(64*a)+1+u) ≤ N ∧ 32*a*(64*a*u) ≤ N ∧
    2*(64*a*u + d*(64*a*u) + (N/(64*a)+1)) ≤ N := by
  have h0 : 1 ≤ x := by linarith
  have h1 : 1000*(a:ℝ) + 1000 ≤ N := by
    linarith [gap hx (by decide : 10 < 100), one_le_pow₀ (n := 10) h0]
  have h2 : 1000*(a:ℝ)*u ≤ N := by
    rw [mul_right_comm]
    apply le_trans _ hu
    rw [mul_comm (u:ℝ),mul_right_comm]
    have h : 1000*(a:ℝ) ≤ x^30 := by
      linarith [gap hx (by decide : 10 < 30),one_le_pow₀ (n := 10) h0]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) u)]
  have h3 : 32*(a:ℝ)*(64*a*u) ≤ N := by
    have h : 2048*(a:ℝ)^2 ≤ x^30 := by
      have h' : (a:ℝ)^2 ≤ x^20 := by rw [show x^20 = (x^10)^2 by ring]; gcongr
      linarith [gap hx (by decide : 20 < 30), sq_nonneg (a:ℝ)]
    linarith only [hu,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) u)]
  have h4 : 16*(d:ℝ)*(64*a*u) ≤ N := by
    have h : 1024*(d:ℝ)*a ≤ x^30 := by
      have h' := mul_le_mul hd ha (Nat.cast_nonneg (α := ℝ) a) (by positivity)
      linarith [gap hx (by decide : 22 < 30), show 0 ≤ x^22 by positivity]
    linarith only [hu,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) u)]
  have h1' : 1000*a + 1000 ≤ N := by exact_mod_cast h1
  have h2' : 1000*a*u ≤ N := by exact_mod_cast h2
  have h4' : 16*d*(64*a*u) ≤ N := by exact_mod_cast h4
  have h5 := Nat.div_mul_le_self N (64*a)
  have h6 : 64*(N/(64*a)) ≤ N := by nlinarith [Nat.zero_le (N/(64*a))]
  exact ⟨by omega,by nlinarith,by exact_mod_cast h3,by nlinarith⟩

private lemma setup_eventually :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ log N ^ 10 → Setup N a := by
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [scale,polylog_small 100 1 (by norm_num),
    ht.eventually (eventually_ge_atTop 1000000)] with N hs hn hx
  intro a ha' ha
  rw [one_mul] at hn
  obtain ⟨hN,_,hq,_⟩ := hs
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h0 : 1 ≤ log N := by linarith
  have hl : 1 ≤ log (log N) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_three]
  have hq' : 2000*ringGirth N*log (log N) ≤ log N := by
    have h := (le_div_iff₀ (by positivity : 0 < 2000*log (log N))).mp
      (show (ringGirth N : ℝ) ≤ log N / (2000*log (log N)) from Nat.floor_le (by positivity))
    linarith
  have hqle : (ringGirth N : ℝ) ≤ log N := by nlinarith
  obtain ⟨hu,hu',hm⟩ := threshold_bounds hx hn (u := threshold N) rfl
  have hd : (expansionRate N : ℝ) ≤ 5 * log N^12 := by
    unfold expansionRate
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*log N^12),one_le_pow₀ (n := 12) h0]
  have hd' : 16*a ≤ expansionRate N := by
    have H : 4*log N^12 ≤ (expansionRate N : ℝ) := Nat.le_ceil _
    exact_mod_cast (show 16*(a:ℝ) ≤ expansionRate N by
      linarith [gap hx (by decide : 10 < 12),Nat.cast_nonneg (α := ℝ) a])
  have hrate : 16*((expansionRate N : ℝ)+3)*log N ≤ log N^80 := by
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ log N by linarith),
      gap hx (by decide : 13 < 80),pow_le_pow_right₀ h0 (by decide : 1 ≤ 13),
      one_le_pow₀ (n := 13) h0]
  obtain ⟨h1,h2,h3,h4⟩ := capacity hx hn ha ha' hu' hd
  exact ⟨hN,h1,by linarith,hq,hqle,hq',(pow_le_pow_right₀ h0 (by decide : 80 ≤ 100)).trans hn,
    hm,hrate,hd',h4,hu,h2,h3,room_bound hx (exp_log hp) ha ha' hq' hq
      (Nat.floor_le (by positivity))⟩

private lemma strict_edges (hs : BlockRing.Sparse G q) (hq : 0 < q)
    (A : Finset (Fin N)) (ha : 1 ≤ A.card) (ha' : (A.card : ℝ) ≤ log N ^ 2) :
    (edgeCount (induceFinset G A) : ℝ) < A.card + (A.card : ℝ) / q := by
  have h1 : 2*edgeCount (induceFinset G A) ≤ ∑ u ∈ A, (A.filter (G.Adj u)).card := by
    rw [← BlockRing.handshake, sum_subtype A (fun _ => Iff.rfl)]
    apply sum_le_sum
    intro x _
    apply card_le_card_of_injOn Subtype.val
    · intro y hy
      exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
    · exact Subtype.val_injective.injOn
  have h2 : q*edgeCount (induceFinset G A) < q*A.card + A.card := by
    linarith only [ha,(Nat.mul_le_mul_left q h1).trans (hs A ha')]
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
  linarith only [show (q:ℝ)*edgeCount (induceFinset G A) < q*(A.card:ℝ)+A.card by exact_mod_cast h2]

end RingConstruction

/-- Claim 1 of Lemma 8.2. The two large sets may use any disjoint sets of colors. -/
theorem lemma_8_2_claim1 :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ log N ^ 10 →
      let q := ringGirth N
      let u := ⌊(N : ℝ)/log N^30⌋₊
      ∃ G : SimpleGraph (Fin N), ∃ f : Fin N → Fin (64*a),
        (∀ i, N/(64*a) ≤ (univ.filter fun v => f v = i).card ∧
          (univ.filter fun v => f v = i).card ≤ N/(64*a)+1) ∧
        (∀ x y, G.Adj x y → f x ≠ f y) ∧ (∀ v, (deg G v : ℝ) ≤ 2*log N^80) ∧
        HasGirthAtLeast G q ∧
        (∀ A : Finset (Fin N), 1 ≤ A.card → (A.card : ℝ) ≤ log N ^ 2 →
          (edgeCount (induceFinset G A) : ℝ) < A.card + (A.card : ℝ)/q) ∧
        (∀ A : Finset (Fin N), A.card ≤ 64*a*u →
          4*log N^12 * A.card ≤ ((extNeighbors G A).card : ℝ)) ∧
        (∀ A D : Finset (Fin N), u ≤ A.card → u ≤ D.card →
          (∀ x ∈ A, ∀ y ∈ D, f x ≠ f y) → ∃ x ∈ A, ∃ y ∈ D, G.Adj x y) ∧
        IsTough G (8*a) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp RingConstruction.setup_eventually
  refine ⟨n,?_⟩
  intro N hN a ha ha'
  have s := hn N hN a ha ha'
  obtain ⟨G,f,hb,hf,hd,hg,hs,he,hm,ht⟩ := RingConstruction.core ha s
  refine ⟨G,f,hb,hf,?_,hg,RingConstruction.strict_edges hs (by have := s.q; omega),?_,hm,ht⟩
  · intro v
    exact (Nat.cast_le.mpr (hd v)).trans (Nat.floor_le (by positivity))
  · intro A hA
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil (4*log N^12))
      (Nat.cast_nonneg (α := ℝ) A.card)).trans (by exact_mod_cast he A hA)

/-- The colored block-ring family, including a cut and a bound on every switch. -/
theorem lemma_8_2_block_ring :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ log N ^ 10 →
      let q := ⌊log N / (2000 * log (log N))⌋₊
      ∃ G : SimpleGraph (Fin N × Fin N),
        IsColorable G (64*a) ∧ HasGirthAtLeast G q ∧ IsTough G a ∧
        ¬ IsTough G (8*a+1) ∧
        (∃ S : Finset (Fin N × Fin N), 2 ≤ numComponents (deleteVerts G S) ∧
          (S.card : ℝ) ≤ 8 * a * (numComponents (deleteVerts G S) : ℝ)) ∧
        (∃ B : BlockRing G a q, HasGirthAtLeast B.block q ∧
          BlockRing.Sparse B.block q ∧ IsTough B.block (8*a)) ∧
        RingSwitchBound G q := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp RingConstruction.setup_eventually
  refine ⟨n,?_⟩
  intro N hN a ha ha'
  have s := hn N hN a ha ha'
  obtain ⟨G,B,hg,hs,ht⟩ := RingConstruction.block ha s
  have h0 := s.large
  have hcut := B.port_cut (by omega) s.size
  refine ⟨G,B.colorable,B.girth hg (by have := s.q; omega),B.tough ht (by omega),
    ?_,hcut,⟨B,hg,hs,ht⟩,B.switch_bound hg s.q s.qle hs⟩
  intro h
  obtain ⟨S,hc,he⟩ := hcut
  have hc' : (2 : ℝ) ≤ numComponents (deleteVerts G S) := by exact_mod_cast hc
  linarith [h S hc]

end
end PolylogToughness
