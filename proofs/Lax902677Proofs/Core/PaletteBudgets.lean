import Lax902677Proofs.Core.PaletteScales

/-! ## Flat Counts -/

section

/-! The active quota and preliminary labelling bounds for the compact flat-quota case. -/

namespace Lax902677Proofs.Compact

open Finset SortedQuotas ActiveMass

set_option maxRecDepth 8192

variable {n : ℕ}

noncomputable def paletteActive (G : SimpleGraph (Fin n)) (w : ℝ) : Finset ℕ :=
  (range n).filter (fun i => w ^ 64 ≤ (raw G i : ℝ))

theorem prefix_paletteActive (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves G).card : ℝ) ≤ n / w ^ 100)
    {j : ℕ} (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * raw G j) :
    j + 1 ≤ (nonleaves G).card ∧ range (j + 1) ⊆ paletteActive G w := by
  classical
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPos : 0 < raw G j := by
    by_contra! h
    have h0 : raw G j = 0 := Nat.le_zero.mp h
    simp only [h0, Nat.cast_zero, mul_zero] at hFlat
    exact (not_le_of_gt (div_pos hN hwPos)) hFlat
  have hj : j < n := by
    by_contra! h
    exact (Nat.ne_of_gt hPos) (raw_eq_zero G h)
  have hPrefix : range (j + 1) ⊆ positiveRanks G := by
    intro i hi
    have hLe : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (hLe.trans_lt hj), hPos.trans_le (raw_antitone G hLe)⟩
  have hP : j + 1 ≤ (nonleaves G).card := by
    rw [← card_range (j + 1)]
    exact (card_le_card hPrefix).trans (card_positiveRanks_le G hG hn)
  refine ⟨hP, ?_⟩
  have hP' : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 100 :=
    (by exact_mod_cast hP : ((j + 1 : ℕ) : ℝ) ≤ (nonleaves G).card).trans hSparse
  have hActive : w ^ 64 ≤ (raw G j : ℝ) := by
    by_contra! hSmall
    have hPow : (w ^ 64) * w ≤ w ^ 100 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hw (show 65 ≤ 100 by decide)
    have hLt : ((j + 1 : ℕ) : ℝ) * ((raw G j : ℝ) * w) < ((j + 1 : ℕ) : ℝ) * w ^ 100 :=
      mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_right hSmall hwPos).trans_le hPow) (by positivity)
    have h₁ := (div_le_iff₀ hwPos).mp hFlat
    have h₂ := (le_div_iff₀ (pow_pos hwPos 100)).mp hP'
    rw [mul_assoc] at h₁
    exact (not_lt_of_ge h₁) (hLt.trans_le h₂)
  intro i hi
  have hLe : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  refine mem_filter.mpr ⟨mem_range.mpr (hLe.trans_lt hj), hActive.trans ?_⟩
  exact_mod_cast raw_antitone G hLe

/-- Only the nonleaves and leaves below the activation threshold are labelled before reserving trades. -/
theorem palette_prelabel_count_le (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves G).card : ℝ) ≤ n / w ^ 100) :
    (n : ℝ) - ∑ i ∈ paletteActive G w, (raw G i : ℝ) ≤ 2 * n / w ^ 36 := by
  classical
  let inactive := ((range n).filter (fun i => (raw G i : ℝ) < w ^ 64)).filter (fun i => 0 < raw G i)
  have hSmall : ∑ i ∈ inactive, (raw G i : ℝ) ≤ ((nonleaves G).card : ℝ) * w ^ 64 := by
    have hSub : inactive ⊆ positiveRanks G := fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
    calc
      _ ≤ ∑ _i ∈ inactive, w ^ 64 := sum_le_sum (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2.le)
      _ = (inactive.card : ℝ) * w ^ 64 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_card hSub).trans (card_positiveRanks_le G hG hn)) (by positivity)
  have hTotal : (∑ i ∈ range n, (raw G i : ℝ)) + (nonleaves G).card = n := by
    exact_mod_cast raw_sum_add_nonleaves G
  have hPartition := sum_filter_add_sum_filter_not (range n) (fun i => w ^ 64 ≤ (raw G i : ℝ))
    (fun i => (raw G i : ℝ))
  have hDropZeros : ∑ i ∈ inactive, (raw G i : ℝ) =
      ∑ i ∈ (range n).filter (fun i => ¬ w ^ 64 ≤ (raw G i : ℝ)), (raw G i : ℝ) := by
    unfold inactive
    rw [sum_filter]
    simp only [not_le]
    apply sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · simp [Nat.le_zero.mp (le_of_not_gt h)]
  change (∑ i ∈ paletteActive G w, (raw G i : ℝ)) +
      (∑ i ∈ (range n).filter (fun i => ¬ w ^ 64 ≤ (raw G i : ℝ)), (raw G i : ℝ)) = _ at hPartition
  rw [← hDropZeros] at hPartition
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have hPower : 1 ≤ w ^ 64 := one_le_pow₀ hw
  have hBound : ((nonleaves G).card : ℝ) * w ^ 64 ≤ n / w ^ 36 := by
    apply (le_div_iff₀ (pow_pos hwPos 36)).mpr
    rw [mul_assoc, ← pow_add]
    exact (le_div_iff₀ (pow_pos hwPos 100)).mp hSparse
  have hAlone : ((nonleaves G).card : ℝ) ≤ n / w ^ 36 := by
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hPower).trans hBound
  rw [show (2 * n : ℝ) / w ^ 36 = n / w ^ 36 + n / w ^ 36 by rw [← add_div]; ring]
  linarith [hPartition, hTotal, hBound, hSmall, hAlone]

end Lax902677Proofs.Compact

end

/-! ## Palette Active Leaves -/

section

/-! The active quotas correspond exactly to physical pending leaves. -/

namespace Lax902677Proofs.Compact

open Finset ActiveMass SortedQuotas

set_option maxRecDepth 8192

variable {n : ℕ}

noncomputable def paletteParents (T : SimpleGraph (Fin n)) (w : ℝ) : Finset (Fin n) :=
  univ.filter (fun v => w ^ 64 ≤ (leafNeighbourCount T v : ℝ))

noncomputable def palettePending (T : SimpleGraph (Fin n)) (w : ℝ) : Finset (Fin n) :=
  (paletteParents T w).biUnion (leafSet T)

theorem palettePending_card (T : SimpleGraph (Fin n)) (w : ℝ) :
    (palettePending T w).card = ∑ i ∈ paletteActive T w, raw T i := by
  classical
  have hDisjoint : ((paletteParents T w : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (leafSet T) := by
    intro p _ q _ hpq
    apply disjoint_left.mpr
    intro v hp hq
    exact hpq (((mem_leafSet T).mp hp).2 q ((mem_leafSet T).mp hq).1).symm
  rw [palettePending, card_biUnion hDisjoint]
  simp only [card_leafSet, paletteParents, paletteActive, sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_bijective (orderedVertex T) (orderedVertex_bijective T) _ _
    (fun i => by simp only [raw_eq_vertex])).symm

theorem paletteParents_subset_nonleaves (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) : paletteParents T w ⊆ nonleaves T := by
  intro v hv
  have hLarge := (mem_filter.mp hv).2
  have hPos : 0 < (leafNeighbourCount T v : ℝ) := (pow_pos hw 64).trans_le hLarge
  have hnPos : 0 < leafNeighbourCount T v := by exact_mod_cast hPos
  have hOld : v ∈ parents T := mem_filter.mpr ⟨mem_univ _, hnPos⟩
  exact parents_subset_nonleaves T hT hn hOld

theorem exists_palette_pending_parent (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    ∃ (parent : palettePending T w → paletteParents T w),
      (∀ v, IsLeafAt T v.val (parent v).val) ∧
      (∀ v, (parent v).val ∈ nonleaves T) ∧
      ∀ p, Nat.card {v // parent v = p} = leafNeighbourCount T p.val := by
  classical
  have hEach (v : palettePending T w) : ∃ p : paletteParents T w, IsLeafAt T v.val p.val := by
    obtain ⟨p, hp, hv⟩ := mem_biUnion.mp v.property
    exact ⟨⟨p, hp⟩, (mem_leafSet T).mp hv⟩
  choose parent hLeaf using hEach
  refine ⟨parent, hLeaf, fun v => paletteParents_subset_nonleaves T hT hn hw (parent v).property, fun p => ?_⟩
  let forward (v : {v // parent v = p}) : leafSet T p.val := by
    refine ⟨v.val.val, (mem_leafSet T).mpr ?_⟩
    have he := hLeaf v.val
    rw [v.property] at he
    exact he
  let backward (v : leafSet T p.val) : {v // parent v = p} := by
    let l : palettePending T w := ⟨v.val, mem_biUnion.mpr ⟨p.val, p.property, v.property⟩⟩
    exact ⟨l, Subtype.ext (((mem_leafSet T).mp v.property).2 (parent l).val (hLeaf l).1)⟩
  let e : {v // parent v = p} ≃ leafSet T p.val := ⟨forward, backward, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_leafSet]

theorem palettePrelabelSites_card_le (T : SimpleGraph (Fin n)) (hT : T.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100) :
    (((univ \ palettePending T w).card : ℕ) : ℝ) ≤ 2 * n / w ^ 36 := by
  have hP : (palettePending T w).card ≤ n := by
    simpa using card_le_univ (palettePending T w)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, Nat.cast_sub hP, palettePending_card, Nat.cast_sum]
  exact palette_prelabel_count_le T hT hn hw hSparse

end Lax902677Proofs.Compact

end

/-! ## Palette Budgets -/

section

/-! Accounting for the quota and reserve budgets of the palette. -/

namespace Lax902677Proofs.Compact

open Finset

set_option maxRecDepth 8192

theorem exists_cyclic_group_assignment {V : Type*} [Fintype V] {M : ℕ} (hM : 0 < M) :
    ∃ group : V → Fin M, ∀ i, Nat.card {v // group v = i} ≤ Fintype.card V / M + 1 := by
  classical
  let idx := Fintype.equivFin V
  let group (v : V) : Fin M := ⟨(idx v).val % M, Nat.mod_lt _ hM⟩
  refine ⟨group, ?_⟩
  intro i
  let code (v : {v // group v = i}) : Fin (Fintype.card V / M + 1) :=
    ⟨(idx v.val).val / M, Nat.lt_succ_of_le (Nat.div_le_div_right (idx v.val).isLt.le)⟩
  have hInjective : Function.Injective code := by
    intro x y he
    have hQ : (idx x.val).val / M = (idx y.val).val / M := congrArg Fin.val he
    have hR : (idx x.val).val % M = (idx y.val).val % M :=
      congrArg Fin.val (x.property.trans y.property.symm)
    apply Subtype.ext
    apply idx.injective
    apply Fin.ext
    calc
      _ = (idx x.val).val % M + M * ((idx x.val).val / M) := (Nat.mod_add_div _ _).symm
      _ = (idx y.val).val % M + M * ((idx y.val).val / M) := by rw [hR, hQ]
      _ = _ := Nat.mod_add_div _ _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (Fintype.card V / M + 1)]
  exact Fintype.card_le_of_injective code hInjective

theorem path_type_quota_lower {N p types q w : ℝ} (hw : 0 < w) (hTypes : 0 < types)
    (hSize : p ≤ 16 * types) (hQuota : N / w ≤ p * q) (hq : 0 ≤ q) :
    N * (1 / types) / (16 * w) ≤ q := by
  apply (div_le_iff₀ (by positivity : 0 < 16 * w)).mpr
  rw [mul_one_div]
  apply (div_le_iff₀ hTypes).mpr
  have hLow := (div_le_iff₀ hw).mp hQuota
  have hHigh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSize hq) hw.le
  linarith only [hLow, hHigh]

theorem total_reserved_discrepancies_le {I : Type*} [Fintype I] (q : I → ℕ) {n w : ℝ}
    (hw : 0 < w) (hQuota : ∑ i, (q i : ℝ) ≤ n) :
    (∑ i, (⌊(q i : ℝ) / w ^ 24⌋₊ : ℝ)) ≤ n / w ^ 24 := by
  calc
    _ ≤ ∑ i, (q i : ℝ) / w ^ 24 := sum_le_sum fun i _ => Nat.floor_le (by positivity)
    _ = (∑ i, (q i : ℝ)) / w ^ 24 := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right hQuota (by positivity)

theorem palette_total_deleted_le {N w b t : ℝ} (hw : 3 ≤ w) (hN : 0 ≤ N)
    (hb : b ≤ 2 * N / w ^ 36) (ht : t ≤ N / w ^ 21) : b + t ≤ N / w ^ 20 := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hDiv₁ : N / w ^ 36 ≤ N / w ^ 21 := div_le_div_of_nonneg_left hN
    (pow_pos hwPos 21) (pow_le_pow_right₀ hwOne (by decide : 21 ≤ 36))
  have hDiv₂ : 3 * (N / w ^ 21) ≤ N / w ^ 20 := by
    have hStep := mul_le_mul_of_nonneg_right hw (show 0 ≤ N / w ^ 21 by positivity)
    apply hStep.trans_eq
    rw [show w ^ 21 = w * w ^ 20 from pow_succ' w 20, ← div_div]
    field_simp [hwPos.ne']
  rw [mul_div_assoc] at hb
  linarith

/-- Every candidate type weight in the allowed box retains the initial reserve. -/
theorem palette_type_box_above_reserve {w n q t μ β : ℝ} (hw : 64 ≤ w) (hn : 0 < n) (hμ : 0 ≤ μ)
    (hq : n * μ / (16 * w) ≤ q) (ht : t ≤ q / w ^ 21)
    (hBox : |β - (q - t) / n| ≤ μ / w ^ 2) : μ / (32 * w) ≤ β := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hqPos : 0 ≤ q := (by positivity : 0 ≤ n * μ / (16 * w)).trans hq
  have hPow : (4 : ℝ) ≤ w ^ 21 := calc
    _ ≤ w := by linarith
    _ = w ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hwOne (show 1 ≤ 21 by decide)
  have ht₄ : t ≤ q / 4 := ht.trans (div_le_div_of_nonneg_left hqPos (by norm_num) hPow)
  have hLower : 3 * μ / (64 * w) ≤ (q - t) / n := by
    apply (le_div_iff₀ hn).mpr
    calc
      _ = 3 / 4 * (n * μ / (16 * w)) := by field_simp [hwPos.ne']; ring
      _ ≤ 3 / 4 * q := mul_le_mul_of_nonneg_left hq (by norm_num)
      _ ≤ _ := by linarith
  have hSmall : μ / w ^ 2 ≤ μ / (64 * w) := by
    apply div_le_div_of_nonneg_left hμ (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hw hwPos.le
  have hβ := (abs_le.mp hBox).1
  calc
    _ = 3 * μ / (64 * w) - μ / (64 * w) := by field_simp [hwPos.ne']; ring
    _ ≤ (q - t) / n - μ / w ^ 2 := sub_le_sub hLower hSmall
    _ ≤ β := by linarith

theorem palette_batch_size_budget {n b : ℕ} {w : ℝ} (hn : 4160 ≤ n) (hw : 2 ≤ w)
    (hb : (b : ℝ) ≤ 2 * n / w ^ 36) : 2 * ((4 + 32) * b + 16 + 32 ^ 2) ≤ n := by
  have hwPos : 0 < w := by linarith
  have hwBound : (288 : ℝ) ≤ w ^ 36 := calc
    _ ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
    _ ≤ w ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) hw _
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ w) (by decide : 9 ≤ 36)
  have hb' : (b : ℝ) ≤ (n : ℝ) / 144 := hb.trans (by
    calc
      _ ≤ (2 * n : ℝ) / 288 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hwBound
      _ = _ := by ring)
  have hN : (4160 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 2 * ((4 + 32 : ℝ) * b + 16 + 32 ^ 2) ≤ n := by linarith
  exact_mod_cast h

theorem palette_catalogue_within_quota {w N q H μ cost t : ℝ} (hw : 2 ≤ w)
    (hμ : 0 ≤ μ) (hH₀ : 0 ≤ H) (hH : H ≤ N / w ^ 24)
    (hQuota : N * μ / (16 * w) ≤ q) (hActive : w ^ 64 ≤ q)
    (hCost₀ : 0 ≤ cost) (hCost : cost ≤ w ^ 2 / 64)
    (hLoad : t ≤ 2 * (q / w ^ 24) + cost * (H * μ + 1)) :
    t ≤ q / w ^ 21 := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hq : 0 ≤ q := (pow_nonneg hwPos.le _).trans hActive
  have hμH : H * μ ≤ 16 * q / w ^ 23 := by
    calc
      _ ≤ (N / w ^ 24) * μ := mul_le_mul_of_nonneg_right hH hμ
      _ = 16 * (N * μ / (16 * w)) / w ^ 23 := by
        rw [show w ^ 24 = w * w ^ 23 from pow_succ' w 23]
        field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQuota (by norm_num)) (by positivity)
  have hFirst : 2 * (q / w ^ 24) ≤ (q / w ^ 21) / 4 := by
    have h8 : (8 : ℝ) ≤ w ^ 3 :=
      (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hw 3)
    rw [show w ^ 24 = w ^ 21 * w ^ 3 from pow_add w 21 3, ← div_div]
    have h := div_le_div_of_nonneg_left (show 0 ≤ q / w ^ 21 by positivity) (by norm_num : (0 : ℝ) < 8) h8
    linarith
  have hUnit : w ^ 2 / 64 ≤ (q / w ^ 21) / 4 := by
    have hPow := (pow_le_pow_right₀ hwOne (by decide : 23 ≤ 64)).trans hActive
    have hScale : w ^ 2 ≤ q / w ^ 21 := by
      apply (le_div_iff₀ (pow_pos hwPos _)).mpr
      simpa only [← pow_add] using hPow
    linarith
  have hWork : (w ^ 2 / 64) * (16 * q / w ^ 23) = (q / w ^ 21) / 4 := by
    rw [show w ^ 23 = w ^ 21 * w ^ 2 from pow_add w 21 2]
    field_simp <;> ring
  calc
    _ ≤ 2 * (q / w ^ 24) + cost * (H * μ + 1) := hLoad
    _ ≤ 2 * (q / w ^ 24) + (w ^ 2 / 64) * (16 * q / w ^ 23 + 1) := by
      exact add_le_add le_rfl (mul_le_mul hCost (add_le_add hμH le_rfl) (by positivity) (by positivity))
    _ = 2 * (q / w ^ 24) + ((q / w ^ 21) / 4 + w ^ 2 / 64) := by
      rw [mul_add, hWork, mul_one]
    _ ≤ _ := by linarith [div_nonneg hq (pow_nonneg hwPos.le 21)]

end Lax902677Proofs.Compact

end
