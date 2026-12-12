module

public import PolylogToughness.BlockRing
public import PolylogToughness.MainTheorem

@[expose] public section

namespace PolylogToughness
open SimpleGraph Finset Real Filter Fresh
open scoped Classical
noncomputable section

/-- Theorem 1.4(1), with the explicit support constant. -/
theorem theorem_1_4_part1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (q : ℕ) (hq : 16 ≤ q) (hg : HasGirthAtLeast G q) (w : V) (sw : Switch G w) :
    (q : ℝ) ^ 2 / (200 * log q) ≤ (sw.support.card : ℝ) :=
  lemma_8_1_girth_entropy G q hq hg w sw

private lemma girth_scale :
    ∀ᶠ N : ℕ in atTop,
      let ℓ := log ((N : ℝ) ^ 2)
      let lam := log (exp 1 * ℓ)
      16 ≤ ringGirth N ∧ ℓ / (8000 * lam) ≤ ringGirth N ∧
        (ringGirth N : ℝ) ≤ ℓ / (2000 * lam) := by
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop 1),
    ht.eventually (isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 40000 by norm_num))]
    with N hy hx h
  change 2 ≤ log (log N) at hy
  have hx' : 0 < log N := by linarith
  have hy' : 0 < log (log N) := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hy', abs_of_pos hx'] at h
  have hq : 16 ≤ ringGirth N :=
    Nat.le_floor ((le_div_iff₀ (by positivity : 0 < 2000 * log (log N))).mpr (by
      norm_num; linarith))
  have hq' : (16 : ℝ) ≤ ringGirth N := by exact_mod_cast hq
  have hlow := (div_lt_iff₀ (by positivity : 0 < 2000 * log (log N))).mp
    (show log N / (2000 * log (log N)) < ringGirth N + (1 : ℝ) from Nat.lt_floor_add_one _)
  have hupp := (le_div_iff₀ (by positivity : 0 < 2000 * log (log N))).mp
    (show (ringGirth N : ℝ) ≤ log N / (2000 * log (log N)) from Nat.floor_le (by positivity))
  have he : log (exp 1 * log ((N : ℝ)^2)) = 1 + log 2 + log (log N) := by
    rw [log_pow, Nat.cast_ofNat, log_mul (by positivity) (by positivity), log_exp,
      log_mul (by norm_num) hx'.ne', add_assoc]
  have hlam : log (log N) ≤ log (exp 1 * log ((N : ℝ)^2)) := by
    rw [he]; linarith [log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hlam' : log (exp 1 * log ((N : ℝ)^2)) ≤ 2 * log (log N) := by
    rw [he]; linarith [log_two_lt_d9]
  have hp := hy'.trans_le hlam
  have h0 := Nat.cast_nonneg (α := ℝ) (ringGirth N)
  refine ⟨hq, (div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · rw [log_pow, Nat.cast_ofNat] at hlam ⊢
    linarith only [hlow, mul_le_mul_of_nonneg_left hlam h0, mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ ringGirth N by linarith) hy'.le]
  · rw [log_pow, Nat.cast_ofNat] at hlam' ⊢
    linarith only [hupp, mul_le_mul_of_nonneg_left hlam' h0]

private lemma tough_upper {V : Type*} {G : SimpleGraph V} {a : ℕ}
    (cut : ∃ S : Finset V, 2 ≤ numComponents (deleteVerts G S) ∧
      (S.card : ℝ) ≤ 8 * a * (numComponents (deleteVerts G S) : ℝ)) :
    ∀ t : ℝ, IsTough G t → t ≤ 8 * a := by
  obtain ⟨S, hc, hs⟩ := cut
  intro t ht
  exact le_of_mul_le_mul_right ((ht S hc).trans hs) (by exact_mod_cast (by omega :
    0 < numComponents (deleteVerts G S)))

/-- Theorem 1.4(2). The same ring witnesses all three bounds. A success
probability of one half suffices in each probabilistic implication. -/
theorem theorem_1_4_part2 (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ log N ^ 10 →
      let ℓ := log ((N : ℝ)^2)
      let lam := log (exp 1 * ℓ)
      let q := ringGirth N
      16 ≤ q ∧ ℓ / (8000 * lam) ≤ q ∧ (q : ℝ) ≤ ℓ / (2000 * lam) ∧
      ∃ G : SimpleGraph (RingVertex N), Fintype.card (RingVertex N) = N^2 ∧
        Nonempty (BlockRing G a q) ∧ IsColorable G (64*a) ∧ HasGirthAtLeast G q ∧
        IsTough G a ∧ (∀ t : ℝ, IsTough G t → t ≤ 8*a) ∧ RingSwitchBound G q ∧
        ∀ r : ℕ, c * ℓ ≤ r →
          (∀ R : Fin r → Finset (RingVertex N),
            Pairwise (fun i j => Disjoint (R i) (R j)) →
            let U := univ.biUnion R
            PrivateSwitches G U →
            (∀ I ⊆ Uᶜ, IsIndepSet G I → ∀ i, β * I.card ≤ ((Gamma G I ∩ R i).card : ℝ)) →
            c₁ * ℓ^3 / lam^2 ≤ a) ∧
          (∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (p : Fin r → ℝ)
              (R : Fin r → Ω → Finset (RingVertex N)),
            (∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω)) →
            (∀ i, BernoulliMarginal μ (R i) (p i)) →
            (1/2 ≤ μ.prob (fun ω => ∀ i, ConnectedDominating G (R i ω)) →
              c₂ * ℓ^3 ≤ a) ∧
            (1/2 ≤ μ.prob (fun ω => (∀ i, ConnectedDominating G (R i ω)) ∧
              PrivateSwitches G (univ.biUnion fun i => R i ω)) →
              c₃ * ℓ^7 / lam^4 ≤ a)) := by
  obtain ⟨n₀, H₀⟩ := lemma_8_2_block_ring
  obtain ⟨c₁, h₁, n₁, H₁⟩ := lemma_8_3_correlated c β hc hβ
  obtain ⟨c₂, h₂, n₂, H₂⟩ := lemma_8_3_marginal_indep_no_switch c hc
  obtain ⟨c₃, h₃, n₃, H₃⟩ := lemma_8_3_marginal_indep_switch c hc
  obtain ⟨n₄, H₄⟩ := eventually_atTop.mp girth_scale
  refine ⟨c₁, c₂, c₃, h₁, h₂, h₃, max (max n₀ n₁) (max n₂ (max n₃ n₄)), ?_⟩
  intro N hN a ha ha' ℓ lam q
  obtain ⟨hq, hl, hu⟩ := H₄ N (by omega)
  obtain ⟨G, hcol, hg, ht, _, cut, ⟨B, _⟩, hs⟩ := H₀ N (by omega) a ha ha'
  refine ⟨hq, hl, hu, G, by simp [RingVertex, sq], ⟨B⟩, hcol, hg, ht, tough_upper cut, hs, ?_⟩
  intro r hr
  constructor
  · intro R hd U hw he
    apply H₁ N (by omega) a ha ha' G hcol hs r hr R hd hw ∅ (by simp)
    simpa only [union_empty] using he
  · intro Ω inst μ p R hd hm
    exact ⟨H₂ N (by omega) a ha ha' G B r hr μ p R hd hm,
      H₃ N (by omega) a ha ha' G B hs r hr μ p R hd hm⟩

section Transport
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

omit [DecidableEq V] in
private lemma image_disjoint {f : V → W} (hf : Function.Injective f)
    {S T : Finset V} (h : Disjoint S T) : Disjoint (S.image f) (T.image f) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
  obtain ⟨t, ht, he⟩ := mem_image.mp hy
  exact Finset.disjoint_left.mp h hs (hf he ▸ ht)

omit [DecidableEq V] in
/-- Mapping both path partitions must preserve the pairing of their endpoints. -/
private lemma partition_image (f : G →g H) (hf : Function.Injective f)
    {S : Finset V} (P : PathPartition G S) :
    ∃ Q : PathPartition H (S.image f), Q.endPairs = P.endPairs.image (Sym2.map f) := by
  let lift (p : NontrivialPath G) : NontrivialPath H :=
    ⟨f p.u, f p.v, hf.ne p.ne, p.walk.map f, p.isPath.map hf⟩
  have verts (p : NontrivialPath G) : (lift p).vertSet = p.vertSet.image f := by
    ext x
    simp [NontrivialPath.vertSet, lift, Walk.support_map]
  have hd : (P.paths.map lift).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    apply P.pairwise_disjoint.map
    intro p q h
    rw [verts, verts]
    exact image_disjoint hf h
  have cover (x : W) : x ∈ S.image f ↔ ∃ p ∈ P.paths.map lift, x ∈ p.vertSet := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨p, hp, hpy⟩ := (P.cover y).mp hy
      exact ⟨lift p, List.mem_map_of_mem hp, by rw [verts]; exact mem_image_of_mem f hpy⟩
    · rintro ⟨p, hp, hx⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [verts] at hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem f ((P.cover y).mpr ⟨q, hq, hy⟩)
  refine ⟨⟨P.paths.map lift, hd, cover⟩, ?_⟩
  ext e
  simp only [PathPartition.endPairs, List.map_map, List.mem_toFinset, List.mem_map,
    Function.comp_apply, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.endPair, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

private lemma switch_image (f : G →g H) (hf : Function.Injective f)
    {x : V} (s : Switch G x) :
    ∃ t : Switch H (f x), t.support = s.support.image f := by
  obtain ⟨P, hp⟩ := partition_image f hf s.base
  have ha := partition_image f hf s.aug
  rw [image_insert] at ha
  obtain ⟨Q, hq⟩ := ha
  refine ⟨⟨_, ?_, P, Q, hp.trans (by rw [s.same_ends, hq])⟩, rfl⟩
  intro h
  obtain ⟨y, hy, he⟩ := mem_image.mp h
  exact s.not_mem (hf he ▸ hy)

private lemma private_image (f : G →g H) (hf : Function.Injective f)
    {A : Finset V} (h : PrivateSwitches G A) : PrivateSwitches H (A.image f) := by
  obtain ⟨s, hs, hd⟩ := h
  have pre (x : ↥(A.image f)) : ∃ i : ↥A, f i.val = x.val := by
    obtain ⟨y, hy, he⟩ := mem_image.mp x.property
    exact ⟨⟨y, hy⟩, he⟩
  choose i hi using pre
  have lift (x : ↥(A.image f)) :
      ∃ t : Switch H x.val, t.support = (s (i x)).support.image f := by
    have h := switch_image f hf (s (i x))
    rw [hi] at h
    exact h
  choose t ht using lift
  refine ⟨t, fun x => ?_, fun x y hxy => ?_⟩
  · rw [ht]
    exact image_disjoint hf (hs _)
  · dsimp only
    rw [ht, ht]
    apply image_disjoint hf
    apply hd
    intro he
    exact hxy (Subtype.ext (by rw [← hi x, ← hi y, he]))

end Transport

section Layers
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V} {n : ℕ}

/-- The two deleted endpoints contribute at most one vertex to an independent
set. If nothing survives deletion, use the corresponding endpoint pool. -/
private lemma restore_expansion (huv : G.Adj u v) (A : Finset (Rest u v))
    (he : ∀ J, IsIndepSet (deleteVerts G {u,v}) J →
      2 * J.card ≤ (Gamma (deleteVerts G {u,v}) J ∩ A).card)
    (hend : ∀ x ∈ ({u,v} : Finset V), (ends G u v x ∩ A).Nonempty) :
    ∀ I, IsIndepSet G I → I.card ≤ (Gamma G I ∩ A.image Subtype.val).card := by
  intro I hi
  let J : Finset (Rest u v) := I.subtype (fun x => x ∉ ({u,v} : Finset V))
  have hj : IsIndepSet (deleteVerts G {u,v}) J := by
    intro x hx y hy hxy
    exact hi (mem_subtype.mp hx) (mem_subtype.mp hy) (fun h => hxy (Subtype.ext h))
  have hsize : J.card + (I ∩ {u,v}).card = I.card := by
    have h : J.card = (I \ {u,v}).card := by
      unfold J
      rw [card_subtype]
      congr 1
      ext x
      simp
    rw [h, card_sdiff_add_card_inter]
  have hone : (I ∩ {u,v}).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxi, hx'⟩ := mem_inter.mp hx
    obtain ⟨hyi, hy'⟩ := mem_inter.mp hy
    simp only [mem_insert, mem_singleton] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · exact (hi hxi hyi huv.ne huv).elim
    · exact (hi hyi hxi huv.ne huv).elim
    · rfl
  by_cases h : 0 < J.card
  · have hle : I.card ≤ 2 * J.card := by omega
    refine (hle.trans (he J hj)).trans (card_le_card_of_injOn Subtype.val ?_
      Subtype.val_injective.injOn)
    intro y hy
    obtain ⟨hy, ha⟩ := mem_inter.mp hy
    obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, x.val, mem_subtype.mp hx, hxy⟩,
      mem_image_of_mem _ ha⟩
  · by_cases hI : I.card = 0
    · omega
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (I ∩ {u,v}).card by omega)
    obtain ⟨hi', hx'⟩ := mem_inter.mp hx
    obtain ⟨y, hy⟩ := hend x hx'
    obtain ⟨hy, ha⟩ := mem_inter.mp hy
    have hp : 0 < (Gamma G I ∩ A.image Subtype.val).card :=
      card_pos.mpr ⟨y.val, mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, x, hi', (mem_filter.mp hy).2⟩, mem_image_of_mem _ ha⟩⟩
    omega

private lemma connected_layer {A : Finset (Rest u v)}
    (ht : PhysicalTree2048 (deleteVerts G {u,v}) A)
    (he : ∀ I, IsIndepSet G I → I.card ≤ (Gamma G I ∩ A.image Subtype.val).card) :
    ConnectedDominating G (A.image Subtype.val) := by
  obtain ⟨_, T, hT, htree, _⟩ := ht
  constructor
  · let f : induceFinset (deleteVerts G {u,v}) A →g induceFinset G (A.image Subtype.val) :=
      ⟨fun x => ⟨x.val.val, mem_image_of_mem _ x.property⟩, fun {_ _} h => h⟩
    apply Connected.map f _ (htree.connected.mono hT)
    intro y
    obtain ⟨x, hx, heq⟩ := mem_image.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
  · intro x
    right
    have hx : IsIndepSet G {x} := by
      intro y hy z hz hne
      exact (hne ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim
    obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by simp) (he {x} hx))
    obtain ⟨hy, ha⟩ := mem_inter.mp hy
    obtain ⟨z, hz, hzy⟩ := (mem_filter.mp hy).2
    exact ⟨y, ha, mem_singleton.mp hz ▸ hzy⟩

private lemma successful_layer (hn : 3 ≤ n) (huv : G.Adj u v)
    {w : Outcome n (Rest u v)}
    (hw : Successful (deleteVerts G {u,v}) (ends G u v u) (ends G u v v) w)
    (i : Fin (fresh_R n)) :
    let A := tree (deleteVerts G {u,v}) (ends G u v u) (ends G u v v) w i
    PhysicalTree2048 (deleteVerts G {u,v}) A ∧ ConnectedDominating G (A.image Subtype.val) ∧
    ∀ I, IsIndepSet G I → I.card ≤ (Gamma G I ∩ A.image Subtype.val).card := by
  intro A
  obtain ⟨ht, hS, he, hu, hv⟩ := hw.2.2 i
  have hp : 2 ≤ fresh_p n * fresh_t n / 2 := by
    have hl : (4 : ℝ) ≤ Lparam n := by exact_mod_cast Lparam_ge_four hn
    linarith [fresh_pt_ge hn]
  have h : ∀ I, IsIndepSet G I → I.card ≤ (Gamma G I ∩ A.image Subtype.val).card := by
    apply restore_expansion huv
    · intro J hj
      have hle := (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg J.card)).trans (he J hj).1
      apply le_trans _ (card_le_card (inter_subset_inter (Subset.refl _) hS))
      exact_mod_cast hle
    · intro x hx
      have hx' : fresh_p n * fresh_t n / 2 ≤ ((ends G u v x ∩ pool w.1 i true).card : ℝ) := by
        rcases mem_insert.mp hx with rfl | hx
        · exact hu
        · rw [mem_singleton.mp hx]
          exact hv
      have hpos : 0 < (ends G u v x ∩ pool w.1 i true).card := by
        exact_mod_cast (show (0 : ℝ) < (ends G u v x ∩ pool w.1 i true).card by linarith)
      exact (card_pos.mp hpos).mono (inter_subset_inter (Subset.refl _) hS)
  exact ⟨ht, connected_layer ht h, h⟩

/-- Index the unrevealed rounds in order, starting at zero-based index L. -/
private lemma prepared_layers (hn : 3 ≤ n) (huv : G.Adj u v)
    (hp : Prepared n (deleteVerts G {u,v}) (ends G u v u) (ends G u v v)) :
    ∃ T : Fin (fresh_R n - Lparam n) → Finset (Rest u v),
      let R := fun i => (T i).image Subtype.val
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      Pairwise (fun i j => Disjoint (R i) (R j)) ∧
      PrivateSwitches G (univ.biUnion R) ∧
      ∀ i, PhysicalTree2048 (deleteVerts G {u,v}) (T i) ∧ ConnectedDominating G (R i) ∧
        ∀ I, IsIndepSet G I → I.card ≤ (Gamma G I ∩ R i).card := by
  obtain ⟨w, hw, _, hpack⟩ := hp
  let f (k : Fin (fresh_R n - Lparam n)) : Fin (fresh_R n) :=
    ⟨Lparam n + k.val, by omega⟩
  have hf : Function.Injective f :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  let Q := deleteVerts G {u,v}
  let U := ends G u v u
  let W := ends G u v v
  let T := fun k => tree Q U W w (f k)
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) :=
    fun _ _ hij => hw.2.1 (hf.ne hij)
  refine ⟨T, hd, fun _ _ hij => image_disjoint Subtype.val_injective (hd hij), ?_,
    fun i => successful_layer hn huv hw (f i)⟩
  have heq : univ.biUnion T = tail Q U W (Lparam n) w := by
    have hi : univ.image f = univ.filter (fun i : Fin (fresh_R n) => Lparam n ≤ i.val) := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        exact Nat.le_add_right _ _
      · intro h
        exact ⟨⟨i.val - Lparam n, by omega⟩, Fin.ext (Nat.add_sub_of_le h)⟩
    rw [tail, ← hi, image_biUnion]
  rw [← biUnion_image, heq]
  let incl : Q →g G := ⟨Subtype.val, fun {_ _} h => h⟩
  exact private_image incl Subtype.val_injective hpack

end Layers

/-- A complete remainder would need a different color for every retained
vertex, but even four times the number of ports is too small. -/
private lemma ring_remainder {N a q : ℕ} {G : SimpleGraph (RingVertex N)}
    (B : BlockRing G a q) (hN : 6 ≤ N) {u v : RingVertex N} (hne : u ≠ v) :
    ¬ IsCompleteGraph (deleteVerts G {u,v}) := by
  intro h
  obtain ⟨color, proper⟩ := B.colorable
  have hinj : Function.Injective (fun x : Rest u v => color x.val) := by
    intro x y he
    by_contra hxy
    exact proper _ _ (h x y hxy) he
  have hcard := Fintype.card_le_of_injective _ hinj
  have hrest : Fintype.card (Rest u v) = N^2 - 2 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ ({u,v} : Finset (RingVertex N))),
      Fintype.card_coe, card_pair hne]
    simp [RingVertex, sq]
  rw [hrest, Fintype.card_fin] at hcard
  have hb := Fintype.card_le_of_injective B.port B.port.injective
  simp only [RingPort, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hb
  have hs : 6 * N ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hN
  omega

private lemma ring_prepared {N a q : ℕ} {G : SimpleGraph (RingVertex N)}
    (B : BlockRing G a q) (hN : 6 ≤ N) (ht : IsTough G (Tparam (N^2)))
    (hu : ∀ t : ℝ, IsTough G t → t ≤ 8*a) {u v : RingVertex N} (huv : G.Adj u v) :
    Prepared (N^2) (deleteVerts G {u,v}) (ends G u v u) (ends G u v v) := by
  have hc : Fintype.card (RingVertex N) = N^2 := by simp [RingVertex, sq]
  have hn : 3 ≤ Fintype.card (RingVertex N) := by
    rw [hc]
    exact le_trans (by omega : 3 ≤ N) (Nat.le_self_pow (by decide) N)
  have hnc : ¬ IsCompleteGraph G := by
    intro h
    linarith [hu (8 * a + 1) (IsTough.of_complete h)]
  rw [← hc] at ht ⊢
  obtain ⟨w, _, hw⟩ := lemma_5_1_prepare G hn hnc
    (IsTough.mono (div_le_self (Nat.cast_nonneg _) (by norm_num)) ht)
    u v huv.ne (ring_remainder B hN huv.ne)
  exact ⟨w, hw⟩

/-- At the main threshold, deleting the endpoints of any edge leaves room
for the physical trees. On the same ring, disjoint Bernoulli layers with
at least log n rounds have joint success probability below one half. -/
theorem theorem_1_4_separation_realization :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let n := N^2
      let a := Tparam n
      let r := fresh_R n - Lparam n
      let ℓ := log (n : ℝ)
      let lam := log (exp 1 * ℓ)
      1 ≤ a ∧ (a : ℝ) ≤ log N ^ 10 ∧ (a : ℝ) < c₃ * ℓ^7 / lam^4 ∧
      ℓ ≤ r ∧ (r : ℝ) ≤ 81920 * ℓ ∧
      ∃ G : SimpleGraph (RingVertex N), Fintype.card (RingVertex N) = n ∧
        Nonempty (BlockRing G a (ringGirth N)) ∧ IsColorable G (64*a) ∧
        HasGirthAtLeast G (ringGirth N) ∧ RingSwitchBound G (ringGirth N) ∧
        IsTough G a ∧ (∀ t : ℝ, IsTough G t → t ≤ 8*a) ∧
        (∃ u v, G.Adj u v) ∧
        (∀ u v, G.Adj u v →
          ∃ T : Fin r → Finset (Rest u v),
            let R := fun i => (T i).image Subtype.val
            Pairwise (fun i j => Disjoint (T i) (T j)) ∧
            Pairwise (fun i j => Disjoint (R i) (R j)) ∧
            PrivateSwitches G (univ.biUnion R) ∧
            ∀ i, PhysicalTree2048 (deleteVerts G {u,v}) (T i) ∧
              ConnectedDominating G (R i) ∧
              ∀ I, IsIndepSet G I → I.card ≤ (Gamma G I ∩ R i).card) ∧
        (∀ m : ℕ, ℓ ≤ m → ∀ {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (p : Fin m → ℝ)
            (R : Fin m → Ω → Finset (RingVertex N)),
          (∀ ω, Pairwise fun i j => Disjoint (R i ω) (R j ω)) →
          (∀ i, BernoulliMarginal μ (R i) (p i)) →
          μ.prob (fun ω => (∀ i, ConnectedDominating G (R i ω)) ∧
            PrivateSwitches G (univ.biUnion fun i => R i ω)) < 1/2) := by
  obtain ⟨_, _, c₃, _, _, h₃, n₀, H⟩ := theorem_1_4_part2 1 1 one_pos one_pos
  obtain ⟨n₁, H₁⟩ := theorem_1_4_log_ten
  obtain ⟨n₂, H₂⟩ := theorem_1_4_separation (c₃ / 2) (by positivity)
  refine ⟨c₃, h₃, max (max n₀ n₁) (max n₂ 6), ?_⟩
  intro N hN n a r ℓ lam
  have h6 : 6 ≤ N := by omega
  have hn : 3 ≤ n := le_trans (by omega : 3 ≤ N) (Nat.le_self_pow (by decide) N)
  have ha : 1 ≤ a := by
    change 0 < Tparam n
    rw [Tparam_eq]
    have := Lparam_ge_four hn
    have := Aparam_ge_three hn
    positivity
  have hu := H₁ N (by omega)
  have hlog : ℓ = log ((N : ℝ)^2) := by simp only [ℓ, n, Nat.cast_pow]
  have hgap : (a : ℝ) < c₃ * ℓ^7 / lam^4 := by
    have hh : (a : ℝ) ≤ c₃ / 2 * ℓ^7 / lam^4 := by
      unfold lam
      rw [hlog]
      exact H₂ N (by omega)
    have hpos : (1 : ℝ) ≤ a := by exact_mod_cast ha
    rw [div_mul_eq_mul_div, div_right_comm] at hh
    linarith only [hh, hpos]
  have hr : ℓ ≤ r := (log_le_Lparam hn).trans (by
    exact_mod_cast (show Lparam n ≤ r by have := theorem_1_1_rounds hn; unfold r; omega))
  have hr' : (r : ℝ) ≤ 81920 * ℓ := by
    have hle : (r : ℝ) ≤ 2^14 * (Lparam n : ℝ) := by
      exact_mod_cast (Nat.sub_le (fresh_R n) (Lparam n))
    unfold ℓ
    linarith only [hle, Lparam_log_upper hn]
  obtain ⟨_, _, _, G, hcard, ⟨B⟩, hcol, hg, ht, ht', hs, hb⟩ :=
    H N (by omega) a ha hu
  refine ⟨ha, hu, hgap, hr, hr', G, hcard, ⟨B⟩, hcol, hg, hs, ht, ht', ?_, ?_, ?_⟩
  · let i : Fin N := ⟨0, by omega⟩
    let t : Fin (8*a) := ⟨0, by omega⟩
    exact ⟨(i, B.port (true,t)), (B.next i, B.port (false,t)),
      (B.edges _ _).mpr (.inr (.inl ⟨rfl, t, rfl, rfl⟩))⟩
  · intro u v huv
    exact prepared_layers hn huv (ring_prepared B h6 ht ht' huv)
  · intro m hm Ω inst μ p R hd hmar
    have hm' : 1 * log ((N : ℝ)^2) ≤ m := by rw [one_mul, ← hlog]; exact hm
    apply lt_of_not_ge
    intro hprob
    have hbound := ((hb m hm').2 μ p R hd hmar).2 hprob
    unfold lam at hgap
    rw [hlog] at hgap
    exact hgap.not_ge hbound

/-- Aliases matching Theorem 8.1 numbering in the manuscript. -/
alias theorem_8_1_part1 := theorem_1_4_part1
alias theorem_8_1_part2 := theorem_1_4_part2
alias theorem_8_1_separation_realization := theorem_1_4_separation_realization

end
end PolylogToughness
