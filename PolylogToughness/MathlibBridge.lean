module

public import PolylogToughness.MainTheorem
public import PolylogToughness.LocalTheorems

@[expose] public section

/-!
# Mathlib Bridge and Non-Vacuity Witnesses

This module connects the main theorems of `PolylogToughness` directly to Mathlib's own
Hamiltonicity predicates (`SimpleGraph.Walk.IsHamiltonian` and `SimpleGraph.IsHamiltonian`),
and exhibits explicit noncomplete graphs (`K_n` minus a single edge) satisfying the toughness
hypotheses of Theorem 1.1 and Theorem 1.3(1).
-/

namespace PolylogToughness

open SimpleGraph Finset

section MathlibBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- `IsHamiltonPath G u v` is equivalent to the existence of a Mathlib Hamiltonian walk
`p : G.Walk u v` (`p.IsHamiltonian`). -/
theorem isHamiltonPath_iff_mathlib (G : SimpleGraph V) (u v : V) :
    IsHamiltonPath G u v ↔ ∃ p : G.Walk u v, p.IsHamiltonian := by
  constructor
  · rintro ⟨p, hp, hmem⟩
    exact ⟨p, hp.isHamiltonian_of_mem hmem⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.isPath, fun x => hp.mem_support x⟩

/-- `IsHamiltonianCycle G` implies Mathlib's `G.IsHamiltonian`. -/
theorem isHamiltonianCycle_to_mathlib (G : SimpleGraph V) (h : IsHamiltonianCycle G) :
    G.IsHamiltonian := by
  intro _
  obtain ⟨_, v, c, hc, hmem⟩ := h
  refine ⟨v, c, ⟨hc, ?_⟩⟩
  refine hc.isPath_tail.isHamiltonian_of_mem fun x => ?_
  have hx := hmem x
  have hcons := SimpleGraph.Walk.cons_support_tail hc.not_nil
  rw [← hcons, List.mem_cons] at hx
  rcases hx with rfl | htail
  · exact SimpleGraph.Walk.end_mem_support c.tail
  · exact htail

/-- `IsHamiltonianCycle G` is equivalent to `3 ≤ Fintype.card V ∧ G.IsHamiltonian`. -/
theorem isHamiltonianCycle_iff_mathlib (G : SimpleGraph V) :
    IsHamiltonianCycle G ↔ 3 ≤ Fintype.card V ∧ G.IsHamiltonian := by
  constructor
  · intro h
    refine ⟨by simpa [Nat.card_eq_fintype_card] using h.1, isHamiltonianCycle_to_mathlib G h⟩
  · rintro ⟨h3, hham⟩
    obtain ⟨v, c, hc⟩ := hham (by omega)
    exact ⟨by simpa [Nat.card_eq_fintype_card] using h3, v, c, hc.isCycle,
      fun x => hc.mem_support x⟩

/-- Theorem 1.1 restated directly in terms of Mathlib's `SimpleGraph.Walk.IsHamiltonian`:
every distinct pair `u ≠ v` is joined by a Mathlib Hamiltonian path. -/
theorem theorem_1_1_mathlib_hamiltonian_path
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40))
    (u v : V) (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsHamiltonian :=
  (isHamiltonPath_iff_mathlib G u v).mp ((theorem_1_1 G hn ht).2 u v hne)

/-- Theorem 1.1 restated directly in terms of Mathlib's `SimpleGraph.IsHamiltonian`. -/
theorem theorem_1_1_mathlib_hamiltonian
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G ((Tparam (Fintype.card V) : ℝ) / 2 ^ 40)) :
    G.IsHamiltonian :=
  isHamiltonianCycle_to_mathlib G (theorem_1_1_hamiltonian G hn ht)

/-- Single-threshold version of Theorem 1.1 in terms of Mathlib's `Walk.IsHamiltonian`. -/
theorem theorem_1_1_at_T_mathlib_hamiltonian_path
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G (Tparam (Fintype.card V) : ℝ))
    (u v : V) (hne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsHamiltonian :=
  (isHamiltonPath_iff_mathlib G u v).mp ((theorem_1_1_at_T G hn ht).2 u v hne)

/-- Single-threshold version of Theorem 1.1 in terms of Mathlib's `SimpleGraph.IsHamiltonian`. -/
theorem theorem_1_1_at_T_mathlib_hamiltonian
    (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (ht : IsTough G (Tparam (Fintype.card V) : ℝ)) :
    G.IsHamiltonian :=
  isHamiltonianCycle_to_mathlib G (theorem_1_1_hamiltonian_at_T G hn ht)

end MathlibBridge

section NonVacuity

/-- The complete graph on `Fin n` minus the single edge between vertices `0` and `1`. -/
def completeMinusEdge (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

theorem completeMinusEdge_not_complete (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsCompleteGraph (completeMinusEdge n) := by
  intro hcomp
  let u0 : Fin n := ⟨0, by omega⟩
  let u1 : Fin n := ⟨1, by omega⟩
  have hne : u0 ≠ u1 := by intro h; simp [u0, u1] at h
  exact (hcomp u0 u1 hne).2 (Or.inl ⟨rfl, rfl⟩)

/-- Every `K_n - e` (`n ≥ 3`) is `((n - 2) / 2)`-tough. -/
theorem completeMinusEdge_isTough (n : ℕ) (hn : 3 ≤ n) :
    IsTough (completeMinusEdge n) (((n : ℝ) - 2) / 2) := by
  intro S hcomp
  have hall : ∀ w : Fin n, 2 ≤ w.val → w ∈ S := by
    intro w hw
    by_contra hwS
    let w' : {v : Fin n // v ∉ S} := ⟨w, hwS⟩
    have hconn : (deleteVerts (completeMinusEdge n) S).Connected :=
      { preconnected := fun a b => by
          have hreach : ∀ x : {v : Fin n // v ∉ S},
              (deleteVerts (completeMinusEdge n) S).Reachable x w' := by
            intro x
            by_cases hxw : x = w'
            · subst hxw; exact SimpleGraph.Reachable.refl _
            · apply SimpleGraph.Adj.reachable
              refine ⟨fun h => hxw (Subtype.ext h), ?_⟩
              rintro (⟨_, h1⟩ | ⟨_, h0⟩)
              · change w.val = 1 at h1; omega
              · change w.val = 0 at h0; omega
          exact (hreach a).trans (hreach b).symm
        nonempty := ⟨w'⟩ }
    have hsub : Subsingleton (deleteVerts (completeMinusEdge n) S).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      obtain ⟨a, rfl⟩ := c₁.exists_rep
      obtain ⟨b, rfl⟩ := c₂.exists_rep
      exact SimpleGraph.ConnectedComponent.sound (hconn a b)
    have hne : Nonempty (deleteVerts (completeMinusEdge n) S).ConnectedComponent :=
      ⟨(deleteVerts (completeMinusEdge n) S).connectedComponentMk w'⟩
    have hcard1 : numComponents (deleteVerts (completeMinusEdge n) S) = 1 := by
      unfold numComponents
      exact @Nat.card_unique _ hne hsub
    omega
  let pair01 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hsub : pair01ᶜ ⊆ S := by
    intro w hw
    have hnot : w ∉ pair01 := Finset.mem_compl.mp hw
    have hw2 : 2 ≤ w.val := by
      simp only [pair01, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hnot
      omega
    exact hall w hw2
  have hpair_card : pair01.card = 2 := by
    rw [Finset.card_pair]
    intro h; simp [Fin.ext_iff] at h
  have hScard : n - 2 ≤ S.card := by
    calc n - 2 = Fintype.card (Fin n) - pair01.card := by rw [Fintype.card_fin, hpair_card]
      _ = pair01ᶜ.card := (Finset.card_compl pair01).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hrem_card : Fintype.card {v : Fin n // v ∉ S} ≤ 2 := by
    have h1 := Fintype.card_subtype_compl (fun v : Fin n => v ∈ S)
    have h2 : Fintype.card {v : Fin n // v ∈ S} = S.card := Fintype.card_coe S
    rw [Fintype.card_fin, h2] at h1
    omega
  have hc_le : numComponents (deleteVerts (completeMinusEdge n) S) ≤ 2 := by
    unfold numComponents
    calc Nat.card (deleteVerts (completeMinusEdge n) S).ConnectedComponent
        ≤ Nat.card {v : Fin n // v ∉ S} :=
          Nat.card_le_card_of_surjective
            (deleteVerts (completeMinusEdge n) S).connectedComponentMk
            (fun c => c.exists_rep)
      _ = Fintype.card {v : Fin n // v ∉ S} := Nat.card_eq_fintype_card
      _ ≤ 2 := hrem_card
  have hc_eq : numComponents (deleteVerts (completeMinusEdge n) S) = 2 := by omega
  rw [hc_eq]
  have hScast : (n : ℝ) - 2 ≤ (S.card : ℝ) := by
    have h1 : ((n - 2 : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hScard
    rw [Nat.cast_sub (by omega : 2 ≤ n)] at h1
    simpa using h1
  linarith

private lemma three_le_two_pow (k : ℕ) (hk : 2 ≤ k) : 3 ≤ 2 ^ k := by
  calc 3 ≤ 2 ^ 2 := by omega
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk

private lemma pow_two_ge_linear_shift (j : ℕ) (hj : 11 ≤ j) :
    1024 * (j - 10) ≤ 2 ^ (j - 1) := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 10
    · subst hm; norm_num
    · have hm11 : 11 ≤ m := by omega
      have hstep := ih hm11
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [show m + 1 - 1 = m by omega, hpow]
      omega

private lemma clog_linear_bound (m : ℕ) :
    (1 + Nat.clog 2 m : ℝ) ≤ 11 + (m : ℝ) / 1024 := by
  by_cases h : Nat.clog 2 m ≤ 10
  · have h' : (1 + Nat.clog 2 m : ℝ) ≤ 11 := by
      exact_mod_cast (show 1 + Nat.clog 2 m ≤ 11 by omega)
    have hm0 : (0 : ℝ) ≤ (m : ℝ) / 1024 := by positivity
    linarith
  · have hc11 : 11 ≤ Nat.clog 2 m := by omega
    have hpow_lt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega)
    have hlin := pow_two_ge_linear_shift (Nat.clog 2 m) hc11
    have hnat : 1024 * (Nat.clog 2 m - 10) ≤ m := by omega
    have hcast : (1024 : ℝ) * ((Nat.clog 2 m : ℝ) - 10) ≤ (m : ℝ) := by
      have h1 : ((1024 * (Nat.clog 2 m - 10) : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnat
      push_cast [Nat.cast_sub (by omega : 10 ≤ Nat.clog 2 m)] at h1
      linarith
    linarith

private lemma poly_growth_step (k : ℕ) (hk : 570 ≤ k) :
    ((k + 3 : ℝ) ^ 6 * (11 + (k + 3 : ℝ) / 1024) ^ 8) ≤
      2 * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8) := by
  have hk2 : (572 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (show 572 ≤ k + 2 by omega)
  have h1 : (k + 3 : ℝ) ≤ (101 / 100 : ℝ) * (k + 2 : ℝ) := by linarith
  have h2 : 11 + (k + 3 : ℝ) / 1024 ≤ (101 / 100 : ℝ) * (11 + (k + 2 : ℝ) / 1024) := by linarith
  have hp1 : (k + 3 : ℝ) ^ 6 ≤ ((101 / 100 : ℝ) * (k + 2 : ℝ)) ^ 6 :=
    pow_le_pow_left₀ (by positivity) h1 6
  have hp2 : (11 + (k + 3 : ℝ) / 1024) ^ 8 ≤
      ((101 / 100 : ℝ) * (11 + (k + 2 : ℝ) / 1024)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) h2 8
  calc
    (k + 3 : ℝ) ^ 6 * (11 + (k + 3 : ℝ) / 1024) ^ 8
        ≤ ((101 / 100 : ℝ) * (k + 2 : ℝ)) ^ 6 *
            ((101 / 100 : ℝ) * (11 + (k + 2 : ℝ) / 1024)) ^ 8 :=
          mul_le_mul hp1 hp2 (by positivity) (by positivity)
    _ = (101 / 100 : ℝ) ^ 14 * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8) := by ring
    _ ≤ 2 * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8) := by
          gcongr
          norm_num

private lemma step_double_plus_two {a b r : ℝ} (h1 : a ≤ 2 * b) (h2 : b + 2 ≤ r) :
    a + 2 ≤ 2 * r := by linarith

private lemma eight_mul_ge_add_two {x : ℝ} (hx : 2 ≤ x) : x + 2 ≤ 8 * x := by linarith

private lemma one_twenty_eight_mul_ge_add_two {x : ℝ} (hx : 2 ≤ x) : x + 2 ≤ 128 * x := by linarith

private lemma Tparam_div_bound (k : ℕ) (hk : 570 ≤ k) :
    (2 : ℝ) ^ 481 * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8) + 2 ≤ (2 : ℝ) ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 569
    · subst hm
      have hcast : ((569 + 1 : ℕ) : ℝ) + 2 = (572 : ℝ) := by norm_num
      rw [show 569 + 1 - 1 = 569 by rfl, hcast]
      have hbase : (572 : ℝ) ^ 6 * (11 + (572 : ℝ) / 1024) ^ 8 ≤ (2 : ℝ) ^ 85 := by norm_num
      have h1 : (2 : ℝ) ^ 569 = 8 * (2 : ℝ) ^ 566 := by
        rw [show (569 : ℕ) = 3 + 566 by rfl, pow_add]; norm_num
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 566 := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ 566 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ 481 * ((572 : ℝ) ^ 6 * (11 + (572 : ℝ) / 1024) ^ 8) + 2
          ≤ (2 : ℝ) ^ 481 * (2 : ℝ) ^ 85 + 2 := by gcongr
        _ = (2 : ℝ) ^ 566 + 2 := by rw [← pow_add]
        _ ≤ 8 * (2 : ℝ) ^ 566 := eight_mul_ge_add_two h2
        _ = (2 : ℝ) ^ 569 := h1.symm
    · have hm570 : 570 ≤ m := by omega
      have hprev := ih hm570
      have hgrow := poly_growth_step m hm570
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      rw [show m + 1 - 1 = m by omega, hcast, hpow]
      have hmul : (2 : ℝ) ^ 481 * ((m + 3 : ℝ) ^ 6 * (11 + (m + 3 : ℝ) / 1024) ^ 8) ≤
          2 * ((2 : ℝ) ^ 481 * ((m + 2 : ℝ) ^ 6 * (11 + (m + 2 : ℝ) / 1024) ^ 8)) := by
        calc (2 : ℝ) ^ 481 * ((m + 3 : ℝ) ^ 6 * (11 + (m + 3 : ℝ) / 1024) ^ 8)
            ≤ (2 : ℝ) ^ 481 * (2 * ((m + 2 : ℝ) ^ 6 * (11 + (m + 2 : ℝ) / 1024) ^ 8)) := by gcongr
          _ = 2 * ((2 : ℝ) ^ 481 * ((m + 2 : ℝ) ^ 6 * (11 + (m + 2 : ℝ) / 1024) ^ 8)) :=
              mul_left_comm _ _ _
      exact step_double_plus_two hmul hprev

private lemma Tparam_full_bound (k : ℕ) (hk : 615 ≤ k) :
    (2 : ℝ) ^ 521 * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8) + 2 ≤ (2 : ℝ) ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 614
    · subst hm
      have hcast : ((614 + 1 : ℕ) : ℝ) + 2 = (617 : ℝ) := by norm_num
      rw [show 614 + 1 - 1 = 614 by rfl, hcast]
      have hbase : (617 : ℝ) ^ 6 * (11 + (617 : ℝ) / 1024) ^ 8 ≤ (2 : ℝ) ^ 86 := by norm_num
      have h1 : (2 : ℝ) ^ 614 = 128 * (2 : ℝ) ^ 607 := by
        rw [show (614 : ℕ) = 7 + 607 by rfl, pow_add]; norm_num
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 607 := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ 607 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ 521 * ((617 : ℝ) ^ 6 * (11 + (617 : ℝ) / 1024) ^ 8) + 2
          ≤ (2 : ℝ) ^ 521 * (2 : ℝ) ^ 86 + 2 := by gcongr
        _ = (2 : ℝ) ^ 607 + 2 := by rw [← pow_add]
        _ ≤ 128 * (2 : ℝ) ^ 607 := one_twenty_eight_mul_ge_add_two h2
        _ = (2 : ℝ) ^ 614 := h1.symm
    · have hm615 : 615 ≤ m := by omega
      have hprev := ih hm615
      have hgrow := poly_growth_step m (by omega)
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      rw [show m + 1 - 1 = m by omega, hcast, hpow]
      have hmul : (2 : ℝ) ^ 521 * ((m + 3 : ℝ) ^ 6 * (11 + (m + 3 : ℝ) / 1024) ^ 8) ≤
          2 * ((2 : ℝ) ^ 521 * ((m + 2 : ℝ) ^ 6 * (11 + (m + 2 : ℝ) / 1024) ^ 8)) := by
        calc (2 : ℝ) ^ 521 * ((m + 3 : ℝ) ^ 6 * (11 + (m + 3 : ℝ) / 1024) ^ 8)
            ≤ (2 : ℝ) ^ 521 * (2 * ((m + 2 : ℝ) ^ 6 * (11 + (m + 2 : ℝ) / 1024) ^ 8)) := by gcongr
          _ = 2 * ((2 : ℝ) ^ 521 * ((m + 2 : ℝ) ^ 6 * (11 + (m + 2 : ℝ) / 1024) ^ 8)) :=
              mul_left_comm _ _ _
      exact step_double_plus_two hmul hprev

private lemma local_thresh_bound (k : ℕ) (hk : 180 ≤ k) :
    (2 : ℝ) ^ 161 * ((k + 2 : ℝ) * (11 + (k + 2 : ℝ) / 1024)) + 2 ≤ (2 : ℝ) ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 179
    · subst hm
      have hcast : ((179 + 1 : ℕ) : ℝ) + 2 = (182 : ℝ) := by norm_num
      rw [show 179 + 1 - 1 = 179 by rfl, hcast]
      have hbase : (182 : ℝ) * (11 + (182 : ℝ) / 1024) ≤ (2 : ℝ) ^ 12 := by norm_num
      have h1 : (2 : ℝ) ^ 179 = 64 * (2 : ℝ) ^ 173 := by
        rw [show (179 : ℕ) = 6 + 173 by rfl, pow_add]; norm_num
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ 173 := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ 173 := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ 161 * ((182 : ℝ) * (11 + (182 : ℝ) / 1024)) + 2
          ≤ (2 : ℝ) ^ 161 * (2 : ℝ) ^ 12 + 2 := by gcongr
        _ = (2 : ℝ) ^ 173 + 2 := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ 179 := by
            rw [h1]
            set B : ℝ := (2 : ℝ) ^ 173
            linarith
    · have hm180 : 180 ≤ m := by omega
      have hprev := ih hm180
      have hm2 : (182 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (show 182 ≤ m + 2 by omega)
      have hgrow : (m + 3 : ℝ) * (11 + (m + 3 : ℝ) / 1024) ≤
          2 * ((m + 2 : ℝ) * (11 + (m + 2 : ℝ) / 1024)) := by
        have h1 : (m + 3 : ℝ) ≤ (101 / 100 : ℝ) * (m + 2 : ℝ) := by linarith
        have h2 : 11 + (m + 3 : ℝ) / 1024 ≤ (101 / 100 : ℝ) * (11 + (m + 2 : ℝ) / 1024) := by
          linarith
        calc (m + 3 : ℝ) * (11 + (m + 3 : ℝ) / 1024)
            ≤ ((101 / 100 : ℝ) * (m + 2 : ℝ)) *
                ((101 / 100 : ℝ) * (11 + (m + 2 : ℝ) / 1024)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (101 / 100 : ℝ) ^ 2 * ((m + 2 : ℝ) * (11 + (m + 2 : ℝ) / 1024)) := by ring
          _ ≤ 2 * ((m + 2 : ℝ) * (11 + (m + 2 : ℝ) / 1024)) := by
              gcongr; norm_num
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hcast : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      rw [show m + 1 - 1 = m by omega, hcast, hpow]
      set C : ℝ := (2 : ℝ) ^ 161
      have hCpos : 0 ≤ C := by positivity
      have hmul : C * ((m + 3 : ℝ) * (11 + (m + 3 : ℝ) / 1024)) ≤
          2 * (C * ((m + 2 : ℝ) * (11 + (m + 2 : ℝ) / 1024))) := by
        calc C * ((m + 3 : ℝ) * (11 + (m + 3 : ℝ) / 1024))
            ≤ C * (2 * ((m + 2 : ℝ) * (11 + (m + 2 : ℝ) / 1024))) := by gcongr
          _ = 2 * (C * ((m + 2 : ℝ) * (11 + (m + 2 : ℝ) / 1024))) := by ring
      linarith

private lemma le_clog_of_two_pow_le {m n : ℕ} (h : 2 ^ m ≤ n) : m ≤ Nat.clog 2 n :=
  calc m = Nat.clog 2 (2 ^ m) := (Nat.clog_pow 2 m Nat.one_lt_two).symm
    _ ≤ Nat.clog 2 n := Nat.clog_mono_right 2 h

private lemma half_sub_two_ge {a b c d : ℝ} (h1 : a ≤ b) (h2 : 2 * b + 2 ≤ c) (h3 : c ≤ d) :
    a ≤ (d - 2) / 2 := by
  linarith

private lemma mul_div_cancel_mid {a b c d : ℝ} (hb : b ≠ 0) :
    a * b * c * d / b = a * (c * d) := by
  field_simp

/-- Non-vacuity of Theorem 1.1: for every `n ≥ 2^570`, `K_n - e` is a noncomplete `n`-vertex
graph satisfying `IsTough G (Tparam n / 2^40)`. -/
theorem nonvacuous_theorem_1_1 (n : ℕ) (hn : 2 ^ 570 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ¬ IsCompleteGraph G ∧ 3 ≤ Fintype.card (Fin n) ∧
      IsTough G ((Tparam (Fintype.card (Fin n)) : ℝ) / 2 ^ 40) := by
  have hn3 : 3 ≤ n := le_trans (three_le_two_pow 570 (by decide)) hn
  refine ⟨completeMinusEdge n, completeMinusEdge_not_complete n (le_trans (by decide) hn3),
    by simpa using hn3, ?_⟩
  apply IsTough.mono _ (completeMinusEdge_isTough n hn3)
  simp only [Fintype.card_fin]
  set k := Nat.clog 2 n
  have hk : 570 ≤ k := le_clog_of_two_pow_le hn
  have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (n : ℝ) := by
    have hlt : 2 ^ (k - 1) < n :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
        (Nat.sub_lt (lt_of_lt_of_le (by decide) hk) Nat.one_pos)
    exact_mod_cast hlt.le
  have hL : (Lparam n : ℝ) = (k + 2 : ℝ) := by
    unfold Lparam; push_cast; ring
  have hA : (Aparam n : ℝ) ≤ 11 + (k + 2 : ℝ) / 1024 := by
    unfold Aparam
    have h1 := clog_linear_bound (Lparam n)
    rw [hL] at h1
    simpa [Nat.cast_add] using h1
  have hT : (Tparam n : ℝ) / 2 ^ 40 =
      (2 : ℝ) ^ 480 * ((Lparam n : ℝ) ^ 6 * (Aparam n : ℝ) ^ 8) := by
    rw [Tparam_eq]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hsplit : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 480 * (2 : ℝ) ^ 40 := by rw [← pow_add]
    rw [hsplit]
    exact mul_div_cancel_mid (by positivity)
  rw [hT, hL]
  have hApow : (Aparam n : ℝ) ^ 8 ≤ (11 + (k + 2 : ℝ) / 1024) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hA 8
  have hbd := Tparam_div_bound k hk
  have hpow2 : (2 : ℝ) ^ 481 = 2 * (2 : ℝ) ^ 480 := by rw [pow_succ']
  rw [hpow2] at hbd
  set C : ℝ := (2 : ℝ) ^ 480
  have hCpos : 0 ≤ C := by positivity
  have hmain : C * ((k + 2 : ℝ) ^ 6 * (Aparam n : ℝ) ^ 8) ≤
      C * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8) := by gcongr
  set X : ℝ := C * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8)
  have hbd' : 2 * X + 2 ≤ (2 : ℝ) ^ (k - 1) := by
    rwa [mul_assoc 2 C] at hbd
  exact half_sub_two_ge hmain hbd' hpow_le

/-- Non-vacuity of Theorem 1.1 / 1.2 at the single threshold `Tparam n`: for every `n ≥ 2^615`,
`K_n - e` is a noncomplete `n`-vertex graph satisfying `IsTough G (Tparam n)`. -/
theorem nonvacuous_theorem_1_1_at_T (n : ℕ) (hn : 2 ^ 615 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ¬ IsCompleteGraph G ∧ 3 ≤ Fintype.card (Fin n) ∧
      IsTough G (Tparam (Fintype.card (Fin n)) : ℝ) := by
  have hn3 : 3 ≤ n := le_trans (three_le_two_pow 615 (by decide)) hn
  refine ⟨completeMinusEdge n, completeMinusEdge_not_complete n (le_trans (by decide) hn3),
    by simpa using hn3, ?_⟩
  apply IsTough.mono _ (completeMinusEdge_isTough n hn3)
  simp only [Fintype.card_fin]
  set k := Nat.clog 2 n
  have hk : 615 ≤ k := le_clog_of_two_pow_le hn
  have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (n : ℝ) := by
    have hlt : 2 ^ (k - 1) < n :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
        (Nat.sub_lt (lt_of_lt_of_le (by decide) hk) Nat.one_pos)
    exact_mod_cast hlt.le
  have hL : (Lparam n : ℝ) = (k + 2 : ℝ) := by
    unfold Lparam; push_cast; ring
  have hA : (Aparam n : ℝ) ≤ 11 + (k + 2 : ℝ) / 1024 := by
    unfold Aparam
    have h1 := clog_linear_bound (Lparam n)
    rw [hL] at h1
    simpa [Nat.cast_add] using h1
  have hT : (Tparam n : ℝ) =
      (2 : ℝ) ^ 520 * ((Lparam n : ℝ) ^ 6 * (Aparam n : ℝ) ^ 8) := by
    rw [Tparam_eq]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [mul_assoc]
  rw [hT, hL]
  have hApow : (Aparam n : ℝ) ^ 8 ≤ (11 + (k + 2 : ℝ) / 1024) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hA 8
  have hbd := Tparam_full_bound k hk
  have hpow2 : (2 : ℝ) ^ 521 = 2 * (2 : ℝ) ^ 520 := by rw [pow_succ']
  rw [hpow2] at hbd
  set C : ℝ := (2 : ℝ) ^ 520
  have hCpos : 0 ≤ C := by positivity
  have hmain : C * ((k + 2 : ℝ) ^ 6 * (Aparam n : ℝ) ^ 8) ≤
      C * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8) := by gcongr
  set X : ℝ := C * ((k + 2 : ℝ) ^ 6 * (11 + (k + 2 : ℝ) / 1024) ^ 8)
  have hbd' : 2 * X + 2 ≤ (2 : ℝ) ^ (k - 1) := by
    rwa [mul_assoc 2 C] at hbd
  exact half_sub_two_ge hmain hbd' hpow_le

/-- Non-vacuity of Theorem 1.3(1): for every `n ≥ 2^180`, `K_n - e` is a noncomplete `n`-vertex
graph satisfying `IsTough G (2^160 * L(n) * A(n))`. -/
theorem nonvacuous_theorem_1_3 (n : ℕ) (hn : 2 ^ 180 ≤ n) :
    ∃ G : SimpleGraph (Fin n), ¬ IsCompleteGraph G ∧ 3 ≤ Fintype.card (Fin n) ∧
      IsTough G (2 ^ 160 * (Lparam (Fintype.card (Fin n)) : ℝ) *
        (Aparam (Fintype.card (Fin n)) : ℝ)) := by
  have hn3 : 3 ≤ n := le_trans (three_le_two_pow 180 (by decide)) hn
  refine ⟨completeMinusEdge n, completeMinusEdge_not_complete n (le_trans (by decide) hn3),
    by simpa using hn3, ?_⟩
  apply IsTough.mono _ (completeMinusEdge_isTough n hn3)
  simp only [Fintype.card_fin]
  set k := Nat.clog 2 n
  have hk : 180 ≤ k := le_clog_of_two_pow_le hn
  have hpow_le : (2 : ℝ) ^ (k - 1) ≤ (n : ℝ) := by
    have hlt : 2 ^ (k - 1) < n :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp
        (Nat.sub_lt (lt_of_lt_of_le (by decide) hk) Nat.one_pos)
    exact_mod_cast hlt.le
  have hL : (Lparam n : ℝ) = (k + 2 : ℝ) := by
    unfold Lparam; push_cast; ring
  have hA : (Aparam n : ℝ) ≤ 11 + (k + 2 : ℝ) / 1024 := by
    unfold Aparam
    have h1 := clog_linear_bound (Lparam n)
    rw [hL] at h1
    simpa [Nat.cast_add] using h1
  have hT : 2 ^ 160 * (Lparam n : ℝ) * (Aparam n : ℝ) =
      (2 : ℝ) ^ 160 * ((Lparam n : ℝ) * (Aparam n : ℝ)) := by ring
  rw [hT, hL]
  have hbd := local_thresh_bound k hk
  have hpow2 : (2 : ℝ) ^ 161 = 2 * (2 : ℝ) ^ 160 := by rw [pow_succ']
  rw [hpow2] at hbd
  set C : ℝ := (2 : ℝ) ^ 160
  have hCpos : 0 ≤ C := by positivity
  have hmain : C * ((k + 2 : ℝ) * (Aparam n : ℝ)) ≤
      C * ((k + 2 : ℝ) * (11 + (k + 2 : ℝ) / 1024)) := by gcongr
  set X : ℝ := C * ((k + 2 : ℝ) * (11 + (k + 2 : ℝ) / 1024))
  have hbd' : 2 * X + 2 ≤ (2 : ℝ) ^ (k - 1) := by
    have heq : 2 * C * ((k + 2 : ℝ) * (11 + (k + 2 : ℝ) / 1024)) = 2 * X := by
      dsimp [X]; ring
    linarith
  linarith

end NonVacuity

end PolylogToughness
