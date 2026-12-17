import Lax902677Proofs.Core.BalancedWeights
import Lax902677Proofs.Core.PaletteBudgets
import Lax902677Proofs.Core.PaletteScales
import Lax902677Proofs.Core.PathEnergy

/-! ## Palette Scale Arithmetic -/

section

/-! Numerical margins for the compact palette's tapered transfers and corrections. -/

namespace Lax902677Proofs.Compact

set_option maxRecDepth 8192

theorem palette_taper_bound {w n m R : ℝ} (hw : 1 ≤ w) (hn : 0 < n) (hm : 0 ≤ m)
    (hSparse : m ≤ n / w ^ 20) (_hR₀ : 0 ≤ R) (hR₁ : R ≤ w ^ 5 + 1) :
    (2 * R + 1) * (3 * m + 2 * m * w ^ 2) / n ≤ 25 / w ^ 13 := by
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have hw₂ : 1 ≤ w ^ 2 := one_le_pow₀ hw
  have hw₅ : 1 ≤ w ^ 5 := one_le_pow₀ hw
  have hPart₁ : 2 * R + 1 ≤ 5 * w ^ 5 := by linarith
  have hPart₂ : 3 * m + 2 * m * w ^ 2 ≤ 5 * m * w ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hw₂ hm]
  have hProd : (2 * R + 1) * (3 * m + 2 * m * w ^ 2) ≤ (5 * w ^ 5) * (5 * m * w ^ 2) := by
    exact mul_le_mul hPart₁ hPart₂ (by positivity) (by positivity)
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ _ := hProd
    _ = 25 * w ^ 7 * m := by ring
    _ ≤ 25 * w ^ 7 * (n / w ^ 20) := mul_le_mul_of_nonneg_left hSparse (by positivity)
    _ = (25 / w ^ 13) * n := by
      rw [show w ^ 20 = w ^ 7 * w ^ 13 from pow_add w 7 13]
      field_simp [hwPos.ne']

theorem palette_taper_reserve {w mass : ℝ} (hw : 64 ≤ w) (hMass : mass ≤ 1 - 1 / (32 * w)) :
    1 / (40 * w) ≤ 1 - (1 + (50 / w ^ 13)) * mass := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hPow : 8000 ≤ w ^ 12 := calc
    _ ≤ (64 : ℝ) ^ (3 : ℕ) := by norm_num
    _ ≤ w ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hw _
    _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 3 ≤ 12)
  have hEta : 50 / w ^ 13 ≤ 1 / (160 * w) := by
    apply (div_le_div_iff₀ (pow_pos hwPos 13) (by positivity : 0 < 160 * w)).mpr
    rw [one_mul, show w ^ 13 = w ^ 12 * w from pow_succ w 12]
    have h := mul_le_mul_of_nonneg_right hPow hwPos.le
    linarith
  have hMass₁ : mass ≤ 1 := hMass.trans (sub_le_self _ (by positivity))
  have hUpper := mul_le_mul_of_nonneg_left hMass₁ (show 0 ≤ 50 / w ^ 13 by positivity)
  calc
    _ = 1 / (32 * w) - 1 / (160 * w) := by field_simp [hwPos.ne']; ring
    _ ≤ _ := by linarith

theorem palette_correction_scales {w n m R : ℝ} (hw : 64 ≤ w) (hn : 0 < n) (hm : 0 ≤ m)
    (hSparse : m ≤ n / w ^ 20) (hR : w ^ 5 ≤ R) :
    let err := m / (n - 2 * m)
    let J := 2 / R
    0 < n - 2 * m ∧ (J * w ^ 2 < 1) ∧
    (1 / (64 * w) + (err + J) * w ^ 2 ≤ 1 / (40 * w)) ∧
    ((m / n) * w ^ 2 + (err + J) * w ^ 2 ≤ 1 / w ^ 2) := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hRpos : 0 < R := (pow_pos hwPos 5).trans_le hR
  have hPowFour : (4 : ℝ) ≤ w ^ 20 := calc
    _ ≤ w := by linarith
    _ = w ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 1 ≤ 20)
  have hMfour : m ≤ n / 4 := hSparse.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hPowFour)
  have hDpos : 0 < n - 2 * m := by linarith
  have hRatio : m / n ≤ 1 / w ^ 20 := by
    apply (div_le_iff₀ hn).mpr
    exact hSparse.trans_eq (by ring)
  have hErr : m / (n - 2 * m) ≤ 1 / w ^ 5 := by
    calc
      _ ≤ m / (n / 2) := div_le_div_of_nonneg_left hm (by positivity) (by linarith)
      _ = 2 * (m / n) := by ring
      _ ≤ 2 * (1 / w ^ 20) := mul_le_mul_of_nonneg_left hRatio (by norm_num)
      _ ≤ _ := by
        have h₁ : (2 : ℝ) ≤ w ^ 15 := calc
          _ ≤ w := by linarith
          _ = w ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 1 ≤ 15)
        rw [mul_one_div]
        apply (div_le_div_iff₀ (pow_pos hwPos 20) (pow_pos hwPos 5)).mpr
        rw [one_mul, show w ^ 20 = w ^ 15 * w ^ 5 from pow_add w 15 5]
        exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hJ : 2 / R ≤ 2 / w ^ 5 := div_le_div_of_nonneg_left (by norm_num) (pow_pos hwPos 5) hR
  have hTogether : (m / (n - 2 * m) + 2 / R) * w ^ 2 ≤ 3 / w ^ 3 := by
    calc
      _ ≤ (1 / w ^ 5 + 2 / w ^ 5) * w ^ 2 := mul_le_mul_of_nonneg_right (add_le_add hErr hJ) (by positivity)
      _ = _ := by
        rw [← add_div, show w ^ 5 = w ^ 3 * w ^ 2 from pow_add w 3 2]
        field_simp [hwPos.ne']
        norm_num
  have hWcube : (3 : ℝ) ≤ w ^ 3 := calc
    _ ≤ w := by linarith
    _ = w ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 1 ≤ 3)
  have hSmall : 3 / w ^ 3 ≤ 3 / (320 * w) := by
    have hWsq : (320 : ℝ) ≤ w ^ 2 :=
      (by norm_num : (320 : ℝ) ≤ 64 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hw _)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [show w ^ 3 = w ^ 2 * w from pow_succ w 2]
    exact mul_le_mul_of_nonneg_right hWsq hwPos.le
  dsimp only
  refine ⟨hDpos, ?_, ?_, ?_⟩
  · calc
      _ ≤ (2 / w ^ 5) * w ^ 2 := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = 2 / w ^ 3 := by rw [show w ^ 5 = w ^ 3 * w ^ 2 from pow_add w 3 2]; field_simp [hwPos.ne']
      _ < 1 := (div_lt_one (pow_pos hwPos 3)).mpr (by linarith)
  · have h := hTogether.trans hSmall
    calc
      _ ≤ 1 / (64 * w) + 3 / (320 * w) := add_le_add le_rfl h
      _ = _ := by field_simp [hwPos.ne']; ring
  · have hMpow : m / n * w ^ 2 ≤ 1 / w ^ 3 := by
      calc
        _ ≤ (1 / w ^ 20) * w ^ 2 := mul_le_mul_of_nonneg_right hRatio (by positivity)
        _ = 1 / w ^ 18 := by rw [show w ^ 20 = w ^ 18 * w ^ 2 from pow_add w 18 2]; field_simp [hwPos.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (pow_pos hwPos 3)
          (pow_le_pow_right₀ hwOne (by decide : 3 ≤ 18))
    calc
      _ ≤ 1 / w ^ 3 + 3 / w ^ 3 := add_le_add hMpow hTogether
      _ = 4 / w ^ 3 := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (pow_pos hwPos 3) (pow_pos hwPos 2)).mpr
        rw [one_mul, show w ^ 3 = w * w ^ 2 from pow_succ' w 2]
        exact mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ w) (by positivity)

theorem palette_trade_translation_budget {w n m r s C : ℝ} (hw : 1 ≤ w)
    (hn : 0 ≤ n) (hm : 0 ≤ m) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hR : r ≤ 2 * w) (hShape : s ≤ C * r) (hDelete : m ≤ n / w ^ 20) (hLarge : 8 * C ≤ w) :
    4 * s * m ≤ n := by
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hFactor : 8 * C ≤ w ^ 19 :=
    hLarge.trans ((pow_one w).symm.le.trans (pow_le_pow_right₀ hw (by decide : 1 ≤ 19)))
  calc
    _ ≤ (4 * s) * (n / w ^ 20) :=
      mul_le_mul_of_nonneg_left hDelete (by positivity)
    _ ≤ (8 * C * w) * (n / w ^ 20) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := hShape.trans (mul_le_mul_of_nonneg_left hR hC)
      linarith
    _ = (8 * C / w ^ 19) * n := by
      rw [show w ^ 20 = w ^ 19 * w by rw [show 20 = 19 + 1 by decide, pow_add, pow_one]]
      field_simp [hw₀.ne'] <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hw₀ _)).mpr hFactor) hn).trans_eq (one_mul _)

end Lax902677Proofs.Compact

end

/-! ## Initial Margins -/

section

/-! Row and column errors before the palette's weight transfers. -/

namespace Lax902677Proofs.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I]

theorem live_normalization_bounds (rows columns : Finset G) (a : G) {m : ℕ}
    (hm : 2 * m < Fintype.card G) (hRows : rows.card + m = Fintype.card G)
    (hCols : columns.card + m = Fintype.card G) :
    0 < (liveShiftRows rows columns a).card ∧
      1 ≤ (rows.card : ℝ) / (liveShiftRows rows columns a).card ∧
      (rows.card : ℝ) / (liveShiftRows rows columns a).card ≤
        1 + m / ((Fintype.card G : ℝ) - 2 * m) := by
  let L := (liveShiftRows rows columns a).card
  obtain ⟨hLower, hUpper⟩ := liveShiftRows_bounds rows columns a
  have hPositive : 0 < L := by dsimp [L]; omega
  have hDen : 0 < (Fintype.card G : ℝ) - 2 * m := by
    have h : 2 * (m : ℝ) < Fintype.card G := by exact_mod_cast hm
    linarith
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr hPositive
  have hLe : (L : ℝ) ≤ rows.card := by exact_mod_cast hUpper
  have hLeast : (Fintype.card G : ℝ) - 2 * m ≤ L := by
    have : Fintype.card G ≤ L + 2 * m := by dsimp [L]; omega
    have : (Fintype.card G : ℝ) ≤ (L : ℝ) + 2 * m := by exact_mod_cast this
    linarith
  have hDeficit : (rows.card : ℝ) - L ≤ m := by
    have : rows.card ≤ L + m := by dsimp [L]; omega
    have : (rows.card : ℝ) ≤ (L : ℝ) + m := by exact_mod_cast this
    linarith
  refine ⟨hPositive, (one_le_div hL).mpr hLe, ?_⟩
  change (rows.card : ℝ) / L ≤ _
  rw [← sub_le_iff_le_add', div_sub_one hL.ne']
  exact (div_le_div_of_nonneg_right hDeficit hL.le).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hDen hLeast)

private theorem initialLive_margin_error (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1) (site : I → G)
    {err : ℝ} (hErr : 0 ≤ err)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err) :
    |(∑ i, initialLiveWeights rows columns shift μ i (site i)) - 1| ≤
      (∑ i, if site i ∈ liveShiftRows rows columns (shift i) then 0 else μ i) + err := by
  classical
  let hit (i : I) := site i ∈ liveShiftRows rows columns (shift i)
  let excess (i : I) := if hit i then initialLiveWeights rows columns shift μ i (site i) - μ i else 0
  let lost (i : I) := if hit i then 0 else μ i
  have hEq (i : I) : initialLiveWeights rows columns shift μ i (site i) - μ i = excess i - lost i := by
    by_cases hi : hit i
    · simp only [excess, lost, hi, ite_true, sub_zero]
    · have hNot : site i ∉ liveShiftRows rows columns (shift i) := hi
      simp only [excess, lost, hi, ite_false, zero_sub, initialLiveWeights, if_neg hNot]
  have hExcess (i : I) : 0 ≤ excess i ∧ excess i ≤ err * μ i := by
    by_cases hi : hit i
    · have hLow := initialLiveWeights_entry_ge rows columns shift μ i (site i) hi (hμ i)
      have hBig := mul_le_mul_of_nonneg_right (hRatio i) (hμ i)
      have hVal : initialLiveWeights rows columns shift μ i (site i) =
          ((rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card) * μ i := by
        rw [initialLiveWeights, if_pos hi]
      simp only [excess, hi, ite_true]
      exact ⟨by linarith, by nlinarith [hVal]⟩
    · simp only [excess, hi, ite_false, le_refl, true_and]
      exact mul_nonneg hErr (hμ i)
  have hSum : ∑ i, excess i ≤ err := by
    have h := sum_le_sum (fun i (_ : i ∈ univ) => (hExcess i).2)
    rwa [← mul_sum, hTotal, mul_one] at h
  have hNonneg : 0 ≤ ∑ i, excess i := sum_nonneg (fun i _ => (hExcess i).1)
  have hLost : 0 ≤ ∑ i, lost i := by
    apply sum_nonneg
    intro i _
    dsimp [lost]
    split_ifs
    · exact le_rfl
    · exact hμ i
  rw [← hTotal, ← sum_sub_distrib]
  simp_rw [hEq]
  rw [sum_sub_distrib]
  change |(∑ i, excess i) - ∑ i, lost i| ≤ (∑ i, lost i) + err
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The normalization of the live entries adds at most `err` to the bare deletion errors. -/
theorem initialLive_margin_bounds (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1) {err : ℝ} (hErr : 0 ≤ err)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err) :
    (∀ x ∈ rows, |rowMargin (initialLiveWeights rows columns shift μ) x - 1| ≤
      (∑ i, if x + shift i ∈ columns then 0 else μ i) + err) ∧
    ∀ y ∈ columns, |columnMargin shift (initialLiveWeights rows columns shift μ) y - 1| ≤
      (∑ i, if y - shift i ∈ rows then 0 else μ i) + err := by
  constructor
  · intro x hx
    simpa only [rowMargin, mem_liveShiftRows, hx, true_and] using
      initialLive_margin_error rows columns shift μ hμ hTotal (fun _ => x) hErr hRatio
  · intro y hy
    simpa only [columnMargin, mem_liveShiftRows, sub_add_cancel, hy, and_true] using
      initialLive_margin_error rows columns shift μ hμ hTotal (fun i => y - shift i) hErr hRatio

end Lax902677Proofs.Compact

end

/-! ## Palette Transfer -/

section

/-! The tapered redistribution of exact candidate type masses on the live sites. -/

namespace Lax902677Proofs.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I]

noncomputable def paletteTransfer (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) : I → G → ℝ :=
  transferredWeights (initialLiveWeights rows columns shift μ) μ (fun i => β i - τ * μ i) move

omit [Fintype G] in
theorem paletteTransfer_row (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) (x : G) :
    rowMargin (paletteTransfer rows columns shift μ move τ β) x =
      rowMargin (initialLiveWeights rows columns shift μ) x :=
  transferred_row_sum _ _ _ _ x

theorem paletteTransfer_type (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) (hμ : ∑ i, μ i = 1)
    (hTotal : ∑ i, β i = (rows.card : ℝ) / Fintype.card G)
    (hMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (hLive : ∀ i, 0 < (liveShiftRows rows columns (shift i)).card) (i : I) :
    ∑ x, paletteTransfer rows columns shift μ move τ β i x = (Fintype.card G : ℝ) * β i := by
  let s (i : I) := β i - τ * μ i
  have hs : ∑ i, s i = (rows.card : ℝ) / Fintype.card G - τ := by
    simp only [s, sum_sub_distrib, ← mul_sum, hμ, hTotal, mul_one]
  change ∑ x, transferredWeights (initialLiveWeights rows columns shift μ) μ s move i x = _
  exact transferred_type_exact _ μ s β move hMean
    (fun j => initialLiveWeights_type_sum rows columns shift μ j (hLive j)) hμ hs
    (fun j => by dsimp [s]; ring) i

omit [Fintype G] in
theorem paletteTransfer_zero (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ)
    (hMove : ∀ i j x, x ∉ liveShiftRows rows columns (shift i) ∩ liveShiftRows rows columns (shift j) →
      move i j x = 0) (i : I) (x : G) (hx : x ∉ liveShiftRows rows columns (shift i)) :
    paletteTransfer rows columns shift μ move τ β i x = 0 := by
  apply transferred_zero
  · simp [initialLiveWeights, hx]
  · intro j
    exact ⟨hMove i j x (fun h => hx (mem_inter.mp h).1),
      hMove j i x (fun h => hx (mem_inter.mp h).2)⟩

omit [Fintype G] in
theorem paletteTransfer_column_lipschitz (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β γ : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i)
    (hμ : ∑ i, μ i = 1) {J : ℝ} (y : G)
    (hMove : ∀ i j, |move i j (y - shift j) - move i j (y - shift i)| ≤ J) :
    |columnMargin shift (paletteTransfer rows columns shift μ move τ β) y -
      columnMargin shift (paletteTransfer rows columns shift μ move τ γ) y| ≤
        J * ∑ i, |β i - γ i| := by
  have hsub (i : I) : (β i - τ * μ i) - (γ i - τ * μ i) = β i - γ i := by ring
  simpa only [paletteTransfer, columnMargin, hsub] using
    transferred_column_lipschitz (initialLiveWeights rows columns shift μ) μ
      (fun i => β i - τ * μ i) (fun i => γ i - τ * μ i) move shift y hμ₀ hμ hMove

theorem paletteTransfer_column_error (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i)
    (hμ : ∑ i, μ i = 1) {J err : ℝ} (hJ : 0 ≤ J) (y : G) (hy : y ∈ columns)
    (hMove : ∀ i j, |move i j (y - shift j) - move i j (y - shift i)| ≤ J)
    (hTransferMass : (∑ i, |β i - τ * μ i|) ≤ 1)
    (hErr : 0 ≤ err)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err) :
    |columnMargin shift (paletteTransfer rows columns shift μ move τ β) y - 1| ≤
      (∑ i, if y - shift i ∈ rows then 0 else μ i) + (err + J) := by
  let before := columnMargin shift (initialLiveWeights rows columns shift μ) y
  let after := columnMargin shift (paletteTransfer rows columns shift μ move τ β) y
  have hStart := (initialLive_margin_bounds rows columns shift μ hμ₀ hμ hErr hRatio).2 y hy
  change |before - 1| ≤ _ at hStart
  have hChange : |after - before| ≤ J := by
    calc
      _ ≤ J * ∑ i, |β i - τ * μ i| :=
        transferred_column_bound (initialLiveWeights rows columns shift μ) μ
          (fun i => β i - τ * μ i) move shift y hμ₀ hμ hMove
      _ ≤ _ := (mul_le_mul_of_nonneg_left hTransferMass hJ).trans_eq (mul_one J)
  change |after - 1| ≤ _
  calc
    _ = |(after - before) + (before - 1)| := congrArg abs (by ring)
    _ ≤ |after - before| + |before - 1| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem paletteTransfer_reserve (rows columns : Finset G) (shift : I → G) (μ : I → ℝ)
    (move : I → I → G → ℝ) (τ : ℝ) (β : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hSlack : ∀ j, τ * μ j ≤ β j) {L η α : ℝ} (hL : 0 ≤ L)
    (hMass : 1 / 2 ≤ ∑ j, (β j - τ * μ j)) (hMargin : α ≤ 1 - (1 + η) * ∑ j, (β j - τ * μ j))
    (i : I) (x : G) (hx : x ∈ liveShiftRows rows columns (shift i))
    (hGain : ∀ j, 0 ≤ move j i x)
    (hCap : ∀ j, μ i * move i j x ≤ μ i * (1 + η) - 2 * L) :
    α * μ i + L ≤ paletteTransfer rows columns shift μ move τ β i x :=
  transferred_entry_lower _ μ _ move i x hL hμ
    (fun j => sub_nonneg.mpr (hSlack j)) hMass hMargin
    (initialLiveWeights_entry_ge rows columns shift μ i x hx (hμ i)) hGain hCap

end Lax902677Proofs.Compact

end

/-! ## Palette Balance -/

section

/-! Exact doubly stochastic type weights from the live palette's path and transfer bounds. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype I] [DecidableEq I] [Fintype V]
variable {shift : I → G} {row col : V → G}
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.exists_palette_balanced_weights (P : MarginPathFamily shift row col Sample)
    (rows columns : Finset G) (hRows : rows = univ.image row) (hCols : columns = univ.image col)
    (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge rows columns e)
    (μ θ ε : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) (hε : ∀ i, 0 ≤ ε i)
    (move : I → I → G → ℝ) (τ η α J H err : ℝ)
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hErr : 0 ≤ err) (hContract : J * H < 1)
    (hTheta : ∑ i, θ i = (Fintype.card V : ℝ) / Fintype.card G)
    (hSlack : ∀ i, τ * μ i + ε i ≤ θ i)
    (hMassLow : 1 / 2 ≤ (Fintype.card V : ℝ) / Fintype.card G - τ)
    (hMassHigh : (Fintype.card V : ℝ) / Fintype.card G - τ ≤ 1)
    (hMargin : α + (err + J) * H ≤ 1 - (1 + η) * ((Fintype.card V : ℝ) / Fintype.card G - τ))
    (hLive : ∀ i, 0 < (liveShiftRows rows columns (shift i)).card)
    (hRatio : ∀ i, (rows.card : ℝ) / (liveShiftRows rows columns (shift i)).card ≤ 1 + err)
    (hMoveMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (hMoveNonneg : ∀ i j x, 0 ≤ move i j x)
    (hMoveZero : ∀ i j x, x ∉ liveShiftRows rows columns (shift i) ∩ liveShiftRows rows columns (shift j) →
      move i j x = 0)
    (hMoveDiff : ∀ i j y, |move i j (y - shift j) - move i j (y - shift i)| ≤ J)
    (hUnit : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) + ∑ c : V, P.meanLoad (.inr c) i x ≤ H * μ i) :
    let u (r : V) := ∑ i, if row r + shift i ∈ columns then 0 else μ i
    let v (c : V) := ∑ i, if col c - shift i ∈ rows then 0 else μ i
    (∀ i j x, x ∈ liveShiftRows rows columns (shift i) →
      μ i * move i j x ≤ μ i * (1 + η) - 2 * P.weightedLoad u v i x) →
    (∀ i, (∑ x, P.weightedLoad u v i x) + (Fintype.card G : ℝ) * ((err + J) * H) * μ i ≤
      (Fintype.card G : ℝ) * ε i) →
    ∃ W : I → G → ℝ,
      (∀ r, rowMargin W (row r) = 1) ∧ (∀ c, columnMargin shift W (col c) = 1) ∧
      (∀ i, ∑ x, W i x = (Fintype.card G : ℝ) * θ i) ∧
      (∀ i x, x ∉ liveShiftRows rows columns (shift i) → W i x = 0) ∧
      (∀ i x, x ∈ liveShiftRows rows columns (shift i) → α * μ i ≤ W i x) := by
  classical
  let u (r : V) := ∑ i, if row r + shift i ∈ columns then 0 else μ i
  let v (c : V) := ∑ i, if col c - shift i ∈ rows then 0 else μ i
  dsimp only
  intro hCap hTypeBudget
  let base := paletteTransfer rows columns shift μ move τ
  let N : ℝ := Fintype.card V
  let n : ℝ := Fintype.card G
  have hSize : (rows.card : ℝ) = N := by rw [hRows, card_image_of_injective _ hRow, card_univ]
  have hRowSite (r : V) : row r ∈ rows := hRows.symm ▸ mem_image_of_mem row (mem_univ r)
  have hColSite (c : V) : col c ∈ columns := hCols.symm ▸ mem_image_of_mem col (mem_univ c)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hβSlack (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (i : I) : τ * μ i ≤ β i := by
    have he := (abs_le.mp (show |β i - θ i| ≤ ε i from h.2 i)).1
    linarith [hSlack i]
  have hβMass (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) :
      ∑ i, (β i - τ * μ i) = N / n - τ := by
    have he : (∑ i, β i) = N / n := h.1.trans hTheta
    simp only [sum_sub_distrib, ← mul_sum, hμ, mul_one, he]
  have hWeights (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (i : I) :
      ∑ x, base (fun j => β j) i x = n * β i := by
    have hTotal : (∑ j, β j) = (rows.card : ℝ) / Fintype.card G := by
      rw [h.1, hTheta, hSize]
    exact paletteTransfer_type rows columns shift μ move τ (fun j => β j) hμ hTotal hMoveMean hLive i
  have hZero (β : I → ℝ) (i : I) (x : G) (hx : x ∉ liveShiftRows rows columns (shift i)) :
      base β i x = 0 := paletteTransfer_zero rows columns shift μ move τ β hMoveZero i x hx
  have hSumRow (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) :
      ∑ r : V, rowMargin (base (fun j => β j)) (row r) = N := by
    unfold rowMargin
    rw [sum_comm]
    have hOne (i : I) : (∑ r : V, base (fun j => β j) i (row r)) = n * β i := by
      rw [← sum_supported_rows row hRow]
      · exact hWeights β h i
      · intro x hx
        exact hZero _ i x (by simp [hRows, hx])
    simp only [hOne, ← mul_sum]
    have he : (∑ i, β i) = N / n := h.1.trans hTheta
    rw [he, mul_comm, div_mul_cancel₀ _ hn.ne']
  have hSumColumn (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) :
      ∑ c : V, columnMargin shift (base (fun j => β j)) (col c) = N := by
    unfold columnMargin
    rw [sum_comm]
    have hOne (i : I) : (∑ c : V, base (fun j => β j) i (col c - shift i)) = n * β i := by
      have hInj : Function.Injective (fun c => col c - shift i) := by
        intro c d he
        exact hCol (by simpa only [sub_add_cancel] using congrArg (fun y => y + shift i) he)
      rw [← sum_supported_rows (fun c => col c - shift i) hInj]
      · exact hWeights β h i
      · intro x hx
        apply hZero _ i x
        intro hCell
        have hcSite : x + shift i ∈ univ.image col := hCols ▸ (mem_liveShiftRows.mp hCell).2
        obtain ⟨c, _, hc⟩ := mem_image.mp hcSite
        exact hx (mem_image.mpr ⟨c, mem_univ c, by rw [hc, add_sub_cancel_right]⟩)
    simp only [hOne, ← mul_sum]
    have he : (∑ i, β i) = N / n := h.1.trans hTheta
    rw [he, mul_comm, div_mul_cancel₀ _ hn.ne']
  have hRowErr (β : I → ℝ) (r : V) : |rowMargin (base β) (row r) - 1| ≤ u r + (err + J) := by
    rw [show rowMargin (base β) (row r) = rowMargin (initialLiveWeights rows columns shift μ) (row r) from
      paletteTransfer_row rows columns shift μ move τ β _]
    exact ((initialLive_margin_bounds rows columns shift μ hμ₀ hμ hErr hRatio).1 _ (hRowSite r)).trans
      (by dsimp [u]; linarith)
  have hColErr (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (c : V) :
      |columnMargin shift (base (fun i => β i)) (col c) - 1| ≤ v c + (err + J) := by
    apply paletteTransfer_column_error rows columns shift μ move τ _ hμ₀ hμ hJ _ (hColSite c)
      (fun i j => hMoveDiff i j (col c)) _ hErr hRatio
    have hAbs (i : I) : |β i - τ * μ i| = β i - τ * μ i := abs_of_nonneg (sub_nonneg.mpr (hβSlack β h i))
    simp only [hAbs, hβMass β h]
    exact hMassHigh
  have hOff (β : I → ℝ) (i : I) (x : G) (hx : x ∉ liveShiftRows rows columns (shift i)) :
      P.balancedWeights (base β) i x = 0 :=
    P.balancedWeights_off_live (base β) rows columns hPath (hZero β) hx
  have hTypeError (β : PiLp 1 (fun _ : I => ℝ)) (h : β ∈ typeBox θ ε) (i : I) :
      (∑ x, |P.correction (fun r => rowMargin (base (fun j => β j)) (row r) - 1)
        (fun c => columnMargin shift (base (fun j => β j)) (col c) - 1) i x|) ≤ n * ε i :=
    (P.sum_abs_correction_le_weightedLoad _ _ u v (add_nonneg hErr hJ) H μ i
      (hRowErr (fun j => β j)) (hColErr β h) (hUnit i)).trans (hTypeBudget i)
  let K : NNReal := ⟨J * H, mul_nonneg hJ hH⟩
  have hK : K < 1 := hContract
  obtain ⟨β, hβ, hExact⟩ := P.exists_balanced_exact_types base θ ε μ hε hJ hK (by rfl) hμ hTheta hRow hUnit
    hWeights hSumRow
    (fun β _ i x hx => hOff (fun j => β j) i x (by simp [hRows, hx])) hTypeError
    (fun β _ γ _ r => (paletteTransfer_row rows columns shift μ move τ (fun j => β j) (row r)).trans
      (paletteTransfer_row rows columns shift μ move τ (fun j => γ j) (row r)).symm)
    (fun β _ γ _ c => paletteTransfer_column_lipschitz rows columns shift μ move τ (fun j => β j)
      (fun j => γ j) hμ₀ hμ (col c) (fun i j => hMoveDiff i j (col c)))
  let W := P.balancedWeights (base (fun j => β j))
  refine ⟨W, P.balancedWeights_row _ hRow (hSumRow β hβ),
    P.balancedWeights_column _ hCol (hSumColumn β hβ), ?_, hOff _, ?_⟩
  · intro i
    have hm := hExact i
    change (∑ x, W i x) / n = θ i at hm
    rw [div_eq_iff hn.ne'] at hm
    simpa only [mul_comm] using hm
  · intro i x hx
    have hLoad₀ : 0 ≤ P.weightedLoad u v i x := by
      have hNorm (z : Sum V V) : 0 ≤ P.meanLoad z i x :=
        (abs_nonneg _).trans (P.abs_meanContribution_le z i x)
      have hu (r : V) : 0 ≤ u r := by
        apply sum_nonneg
        intro j _
        split_ifs
        · exact le_rfl
        · exact hμ₀ j
      have hv (c : V) : 0 ≤ v c := by
        apply sum_nonneg
        intro j _
        split_ifs
        · exact le_rfl
        · exact hμ₀ j
      unfold MarginPathFamily.weightedLoad
      exact add_nonneg (sum_nonneg fun r _ => mul_nonneg (hu r) (hNorm (.inl r)))
        (sum_nonneg fun c _ => mul_nonneg (hv c) (hNorm (.inr c)))
    have hBefore : (α + (err + J) * H) * μ i + P.weightedLoad u v i x ≤ base (fun j => β j) i x :=
      paletteTransfer_reserve rows columns shift μ move τ (fun j => β j) hμ₀ (hβSlack β hβ) hLoad₀
        (by rw [hβMass β hβ]; exact hMassLow) (by rw [hβMass β hβ]; exact hMargin)
        i x hx (fun j => hMoveNonneg j i x) (fun j => hCap i j x hx)
    have hCorrect := P.correction_le_weightedLoad _ _ u v (add_nonneg hErr hJ) H μ i x
      (hRowErr (fun j => β j)) (hColErr β hβ) (hUnit i x)
    have hCorrectLow := (abs_le.mp hCorrect).1
    change α * μ i ≤ base (fun j => β j) i x + P.correction _ _ i x
    nlinarith only [hBefore, hCorrectLow]

end Lax902677Proofs.Compact

end

/-! ## Palette Weights From Paths -/

section

/-! Instantiate the tapering, weight transfers, and correction at the palette scales. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype I] [DecidableEq I] [Fintype V]
variable {shift : I → G} {row col : V → G}
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.exists_compact_weights_of_path_bounds (P : MarginPathFamily shift row col Sample)
    (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge (univ.image row) (univ.image col) e)
    (μ : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    {w : ℝ} (hw : 64 ≤ w) {m : ℕ} (hSize : Fintype.card V + m = Fintype.card G)
    (hSparse : (m : ℝ) ≤ (Fintype.card G : ℝ) / w ^ 20)
    (q t : I → ℕ) (hSlots : ∑ i, q i = (∑ i, t i) + Fintype.card V)
    (hQuota : ∀ i, (Fintype.card G : ℝ) * μ i / (16 * w) ≤ q i)
    (hTrade : ∀ i, (t i : ℝ) ≤ (q i : ℝ) / w ^ 21)
    (hUnit : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) + ∑ c : V, P.meanLoad (.inr c) i x ≤ w ^ 2 * μ i) :
    let rows := univ.image row
    let columns := univ.image col
    let u (r : V) := ∑ i, if row r + shift i ∈ columns then 0 else μ i
    let v (c : V) := ∑ i, if col c - shift i ∈ rows then 0 else μ i
    (∀ i x, P.weightedLoad u v i x ≤ μ i / 4) →
    (∀ i, ∑ x, P.weightedLoad u v i x ≤ m * w ^ 2 * μ i) →
    ∃ W : I → G → ℝ,
      (∀ r, rowMargin W (row r) = 1) ∧ (∀ c, columnMargin shift W (col c) = 1) ∧
      (∀ i, ∑ x, W i x = (q i : ℝ) - t i) ∧
      (∀ i x, x ∉ liveShiftRows rows columns (shift i) → W i x = 0) ∧
      (∀ i x, x ∈ liveShiftRows rows columns (shift i) → μ i / (64 * w) ≤ W i x) := by
  classical
  intro rows columns u v hCap hTypeLoad
  let N : ℝ := Fintype.card V
  let n : ℝ := Fintype.card G
  let R : ℕ := ⌈w ^ 5⌉₊
  let H := w ^ 2
  let τ := 1 / (32 * w)
  let θ (i : I) := ((q i : ℝ) - t i) / n
  let ε (i : I) := μ i / w ^ 2
  let load := P.weightedLoad u v
  let move := liveMove rows columns shift μ load R
  let η := 25 / w ^ 13
  let α := 1 / (64 * w)
  let J := 2 / (R : ℝ)
  let err := m / (n - 2 * m)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hw₀ : 0 < w := by linarith
  have hw₁ : 1 ≤ w := by linarith
  have hR₁ : w ^ 5 ≤ (R : ℝ) := Nat.le_ceil _
  have hR₂ : (R : ℝ) ≤ w ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ w ^ 5)).le
  have hR : 0 < R := Nat.cast_pos.mp ((pow_pos hw₀ 5).trans_le hR₁)
  have hEta : 0 ≤ η := by dsimp [η]; positivity
  have hEtaHalf : η ≤ 1 / 2 := by
    apply (div_le_iff₀ (pow_pos hw₀ 13)).mpr
    have h := pow_le_pow_right₀ hw₁ (show 1 ≤ 13 by decide)
    rw [pow_one] at h
    linarith
  have hN : N + (m : ℝ) = n := by
    dsimp only [N, n]
    exact_mod_cast hSize
  have hRows : rows.card + m = Fintype.card G := by
    rw [show rows = univ.image row from rfl, card_image_of_injective _ hRow, card_univ, hSize]
  have hCols : columns.card + m = Fintype.card G := by
    rw [show columns = univ.image col from rfl, card_image_of_injective _ hCol, card_univ, hSize]
  obtain ⟨hDen, hContract, hReserve, hBudget⟩ := palette_correction_scales hw hn (Nat.cast_nonneg m) hSparse hR₁
  have hErr : 0 ≤ err := div_nonneg (Nat.cast_nonneg _) hDen.le
  have hSmaller : 2 * m < Fintype.card G := by
    have he : 2 * (m : ℝ) < (Fintype.card G : ℝ) := by
      dsimp only [n] at hDen
      linarith
    exact_mod_cast he
  have hNorm (i : I) := live_normalization_bounds rows columns (shift i) hSmaller hRows hCols
  have hNratio : N / n ≤ 1 := (div_le_one hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hNlow : 3 / 4 ≤ N / n := by
    have hwPow : (4 : ℝ) ≤ w ^ 20 := by
      have h := pow_le_pow_right₀ hw₁ (show 1 ≤ 20 by decide)
      rw [pow_one] at h
      linarith
    have hm : (m : ℝ) ≤ n / 4 := hSparse.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hwPow)
    exact (le_div_iff₀ hn).mpr (by linarith)
  have hTau : 0 ≤ τ := by dsimp [τ]; positivity
  have hTauQuarter : τ ≤ 1 / 4 := by
    apply (div_le_iff₀ (show 0 < 32 * w by positivity)).mpr
    linarith
  have hLoad₀ (i : I) (x : G) : 0 ≤ load i x := by
    have hMean (z : Sum V V) : 0 ≤ P.meanLoad z i x :=
      (abs_nonneg _).trans (P.abs_meanContribution_le z i x)
    have hu (r : V) : 0 ≤ u r := sum_nonneg (fun j _ => by split_ifs <;> first | rfl | exact hμ₀ j)
    have hv (c : V) : 0 ≤ v c := sum_nonneg (fun j _ => by split_ifs <;> first | rfl | exact hμ₀ j)
    exact add_nonneg (sum_nonneg fun x _ => mul_nonneg (hu x) (hMean (.inl x)))
      (sum_nonneg fun x _ => mul_nonneg (hv x) (hMean (.inr x)))
  have hMove (i j : I) (x : G) := liveMove_spec rows columns shift μ load hR hEta hEtaHalf i j x
    (hμ₀ i) (hLoad₀ i) (hCap i)
    ((liveMove_taper_mean_le rows columns shift μ load hR (show 0 ≤ H by positivity) hμ₀ hLoad₀ hCap
      hTypeLoad (by omega) (by omega) i j).trans (palette_taper_bound hw₁ hn (Nat.cast_nonneg m) hSparse
      (Nat.cast_nonneg R) hR₂))
  have hTheta : ∑ i, θ i = N / n := by
    have h : (∑ i, (q i : ℝ)) = (∑ i, (t i : ℝ)) + N := by
      dsimp only [N]
      exact_mod_cast hSlots
    simp only [θ, ← sum_div, sum_sub_distrib, h, add_sub_cancel_left]
  have hSlack (i : I) : τ * μ i + ε i ≤ θ i := by
    have hBox := palette_type_box_above_reserve hw hn (hμ₀ i) (hQuota i) (hTrade i)
      (β := θ i - ε i) (by
        have he : 0 ≤ ε i := div_nonneg (hμ₀ i) (by positivity)
        rw [show θ i - ε i - ((q i : ℝ) - t i) / n = -ε i by dsimp [θ]; ring, abs_neg, abs_of_nonneg he])
    have hτ (i : I) : τ * μ i = μ i / (32 * w) := by dsimp only [τ]; rw [mul_comm, mul_one_div]
    rw [hτ]
    linarith
  have hRemaining : 1 / (40 * w) ≤ 1 - (1 + 2 * η) * (N / n - τ) := by
    have h := palette_taper_reserve hw (show N / n - τ ≤ 1 - 1 / (32 * w) from sub_le_sub_right hNratio _)
    have he : 2 * η = 50 / w ^ 13 := by dsimp only [η]; ring
    rw [he]
    exact h
  have hLoadBudget (i : I) : (∑ x, load i x) + n * ((err + J) * H) * μ i ≤ n * ε i := by
    refine (add_le_add (hTypeLoad i) le_rfl).trans ?_
    have h := mul_le_mul_of_nonneg_right hBudget (mul_nonneg hn.le (hμ₀ i))
    convert h using 1 <;> dsimp only [ε, H, err, J] <;> field_simp [hn.ne', hw₀.ne']
  obtain ⟨W, hRW, hCW, hTW, hOff, hOn⟩ := P.exists_palette_balanced_weights rows columns rfl rfl hRow hCol
    hPath μ θ ε hμ₀ hμ (fun i => div_nonneg (hμ₀ i) (by positivity)) move τ (2 * η) α J H err
    (by positivity) (by positivity) hErr hContract hTheta hSlack (by linarith) (by linarith)
    (hReserve.trans hRemaining) (fun i => (hNorm i).1) (fun i => (hNorm i).2.2)
    (fun i j => (hMove i j 0).1) (fun i j x => (hMove i j x).2.1)
    (fun i j x => (hMove i j x).2.2.1) (fun i j y => by
      have he : y - shift j = (y - shift i) + (shift i - shift j) := by abel
      rw [he]
      exact (hMove i j (y - shift i)).2.2.2.2)
    hUnit (fun i j x => (hMove i j x).2.2.2.1) hLoadBudget
  refine ⟨W, hRW, hCW, fun i => ?_, hOff, fun i x hx => ?_⟩
  · rw [hTW i]
    change n * (((q i : ℝ) - t i) / n) = _
    field_simp [hn.ne']
  · simpa only [α, div_eq_mul_inv, one_mul, mul_comm] using hOn i x hx

end Lax902677Proofs.Compact

end
