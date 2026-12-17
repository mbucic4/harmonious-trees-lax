import Lax902677Proofs.Core.BalancedWeights
import Lax902677Proofs.Core.PaletteColourBalance
import Lax902677Proofs.Core.PaletteFinish
import Lax902677Proofs.Core.PaletteMatchAssembly
import Lax902677Proofs.Core.PathEnergy
import Lax902677Proofs.DigitTrades
import Lax902677Proofs.Discrepancy

/-! ## Spectral Energy -/

section

/-! Converting the path energy comparison into the spectral input for rounding. -/

namespace Lax902677Proofs.Compact

open Finset Discrepancy
open scoped BigOperators

variable {V : Type*} [Fintype V]

theorem centered_pair_energy (f : V → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, ∑ y, (f x - f y) ^ 2) = 2 * (Fintype.card V : ℝ) * ∑ x, (f x) ^ 2 := by
  calc
    _ = ∑ x, ∑ y, (f x ^ 2 + f y ^ 2 - 2 * f x * f y) := by
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hf, mul_zero,
        sub_zero, sum_const, card_univ, nsmul_eq_mul]
      ring

def matrixEnergy (X : Matrix V V ℝ) (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, X x y * (f x - g y) ^ 2

theorem stochastic_energy (X : Matrix V V ℝ) (hX : DoublyStochastic X) (f g : V → ℝ) :
    matrixEnergy X f g = (∑ x, f x ^ 2) + (∑ y, g y ^ 2) -
      2 * (∑ x, f x * ∑ y, X x y * g y) := by
  have hRow (x : V) : (∑ y, X x y * f x ^ 2) = f x ^ 2 := by
    rw [← sum_mul, hX.rows, one_mul]
  have hCol : (∑ x, ∑ y, X x y * g y ^ 2) = ∑ y, g y ^ 2 := by
    rw [sum_comm]
    simp only [← sum_mul, hX.columns, one_mul]
  have hMix (x : V) : (∑ y, X x y * (2 * f x * g y)) = 2 * (f x * ∑ y, X x y * g y) := by
    simp only [mul_sum]
    exact sum_congr rfl (fun y _ => by ring)
  unfold matrixEnergy
  calc
    _ = ∑ x, ∑ y, (X x y * f x ^ 2 + X x y * g y ^ 2 - X x y * (2 * f x * g y)) := by
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by ring))
    _ = _ := by simp only [sum_sub_distrib, sum_add_distrib, hRow, hCol, hMix, ← mul_sum]

private theorem normalized_unit (w : EuclideanSpace ℝ V) (hw : 0 < ‖w‖) :
    ∑ i, (w i / ‖w‖) ^ 2 = 1 := by
  simp only [div_pow, ← sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero _ hw.ne')]

/-- The energy comparison for unit vectors gives the mean-zero norm bound
used by the verified quantitative rounding theorem. -/
theorem mean_zero_norm_of_path_energy [DecidableEq V] (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    {D : ℝ} (hD : 1 ≤ D)
    (hEnergy : ∀ f g : V → ℝ, (∑ x, f x) = 0 → (∑ x, f x ^ 2) = 1 → (∑ y, g y ^ 2) = 1 →
      2 ≤ D * matrixEnergy X f g)
    (v : EuclideanSpace ℝ V) (hv : ∑ i, v i = 0) :
    ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X v‖ ≤ (1 - 1 / D) * ‖v‖ := by
  let M := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X
  let u := M v
  change ‖u‖ ≤ (1 - 1 / D) * ‖v‖
  have hDpos : 0 < D := by linarith
  have hNonneg : 0 ≤ 1 - 1 / D := sub_nonneg.mpr ((div_le_one hDpos).mpr hD)
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    exact mul_nonneg hNonneg (norm_nonneg _)
  have hUpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
  have hVpos : 0 < ‖v‖ := by
    by_contra hn
    have hz : v = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hn) (norm_nonneg _))
    exact hu (by simp [u, hz])
  have hAction (i : V) : u i = ∑ j, X i j * v j := rfl
  have hMean : ∑ i, u i = 0 := by
    simp only [hAction]
    rw [sum_comm]
    simp only [← sum_mul, hX.columns, one_mul, hv]
  let f (i : V) := u i / ‖u‖
  let g (i : V) := v i / ‖v‖
  have hf : ∑ i, f i = 0 := by simp only [f, ← sum_div, hMean, zero_div]
  have hDot (i : V) : (∑ j, X i j * g j) = u i / ‖v‖ := by
    simp only [g, ← mul_div_assoc, ← sum_div, hAction]
  have hCross : ∑ i, f i * (∑ j, X i j * g j) = ‖u‖ / ‖v‖ := by
    simp only [hDot, f, div_mul_div_comm, ← pow_two, ← sum_div, ← EuclideanSpace.real_norm_sq_eq]
    field_simp
  have hMain := hEnergy f g hf (normalized_unit u hUpos) (normalized_unit v hVpos)
  rw [stochastic_energy X hX f g, normalized_unit u hUpos, normalized_unit v hVpos, hCross] at hMain
  have hLeak : 2 / D ≤ 2 - 2 * (‖u‖ / ‖v‖) := by
    apply (div_le_iff₀ hDpos).mpr
    linarith [hMain]
  rw [show (2 : ℝ) / D = 2 * (1 / D) by ring] at hLeak
  exact (div_le_iff₀ hVpos).mp (by linarith [hLeak])

end Lax902677Proofs.Compact

end

/-! ## Typed Matrix -/

section

/-! Matrices on live rows and columns from the exact type weights. -/

namespace Lax902677Proofs.Compact

open Finset Discrepancy

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [Fintype V]

noncomputable def typedMatrix (shift : I → G) (row col : V → G)
    (weight : I → G → ℝ) : Matrix V V ℝ :=
  fun x y => ∑ i, if row x + shift i = col y then weight i (row x) else 0

variable {shift : I → G} {row col : V → G} {weight : I → G → ℝ}

omit [Fintype G] [Fintype V] in
theorem typedMatrix_apply_of_type (hShift : Function.Injective shift) {x y : V} {i : I}
    (hType : row x + shift i = col y) : typedMatrix shift row col weight x y = weight i (row x) := by
  classical
  unfold typedMatrix
  rw [sum_eq_single i]
  · rw [if_pos hType]
  · intro j _ hj
    apply if_neg
    intro h
    exact hj (hShift (add_left_cancel (h.trans hType.symm)))
  · simp

omit [AddCommGroup G] [Fintype G] in
private theorem sum_eq_value_at_site (label : V → G) (hLabel : Function.Injective label)
    (site : G) (v : V) (hv : label v = site) (f : V → ℝ) :
    (∑ u : V, if label u = site then f u else 0) = f v := by
  classical
  have hEq (u : V) : label u = site ↔ u = v := by rw [← hv, hLabel.eq_iff]
  simp [hEq]

private theorem typedMatrix_row_sum_mul (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (x : V) (f : G → ℝ) :
    (∑ y, typedMatrix shift row col weight x y * f (col y)) =
      ∑ i, weight i (row x) * f (row x + shift i) := by
  classical
  simp only [typedMatrix, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : ∃ y, col y = row x + shift i
  · obtain ⟨y, hy⟩ := h
    simp_rw [eq_comm (a := row x + shift i)]
    rw [sum_eq_value_at_site col hCol (row x + shift i) y hy, hy]
  · have hZero : weight i (row x) = 0 := hSupport i _ (by simp [h])
    have hNe (y : V) : row x + shift i ≠ col y := fun hy => h ⟨y, hy.symm⟩
    simp [hZero, hNe]

/-- Unit margins on the live sites give a doubly stochastic matrix of the same dimension. -/
theorem typedMatrix_doublyStochastic (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (hNonneg : ∀ i x, 0 ≤ weight i x)
    (hRows : ∀ x, rowMargin weight (row x) = 1)
    (hColumns : ∀ y, columnMargin shift weight (col y) = 1) :
    DoublyStochastic (typedMatrix shift row col weight) := by
  classical
  constructor
  · intro x y
    apply sum_nonneg
    intro i _
    split_ifs
    · exact hNonneg i _
    · exact le_rfl
  · intro x
    have hm : (∑ y, typedMatrix shift row col weight x y) = rowMargin weight (row x) := by
      simpa only [mul_one, rowMargin] using typedMatrix_row_sum_mul hCol hSupport x (fun _ => 1)
    exact hm.trans (hRows x)
  · intro y
    rw [← hColumns y]
    simp only [typedMatrix, columnMargin]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp_rw [eq_sub_iff_add_eq.symm]
    by_cases h : ∃ x, row x = col y - shift i
    · obtain ⟨x, hx⟩ := h
      rw [sum_eq_value_at_site row hRow (col y - shift i) x hx, hx]
    · have hZero : weight i (col y - shift i) = 0 := hSupport i _ (by simp [h])
      have hNe (x : V) : row x ≠ col y - shift i := fun hx => h ⟨x, hx⟩
      simp [hZero, hNe]

variable [Nonempty I]

noncomputable def typedMatrixClass (shift : I → G) (row col : V → G) (x y : V) : I :=
  Function.invFun shift (col y - row x)

omit [Fintype G] [DecidableEq G] [Fintype I] [Fintype V] in
theorem typedMatrixClass_eq (hShift : Function.Injective shift) {x y : V} {i : I}
    (hType : row x + shift i = col y) : typedMatrixClass shift row col x y = i := by
  unfold typedMatrixClass
  rw [← hType, add_sub_cancel_left]
  exact Function.leftInverse_invFun hShift i

omit [Fintype G] [Fintype V] in
/-- The class of any edge with positive weight is its actual shift. -/
theorem typedMatrixClass_spec (hShift : Function.Injective shift) {x y : V}
    (hPos : 0 < typedMatrix shift row col weight x y) :
    row x + shift (typedMatrixClass shift row col x y) = col y := by
  classical
  by_cases h : ∃ i, row x + shift i = col y
  · obtain ⟨i, hi⟩ := h
    rwa [typedMatrixClass_eq hShift hi]
  · have hNe (i : I) : row x + shift i ≠ col y := fun hi => h ⟨i, hi⟩
    simp [typedMatrix, hNe] at hPos

/-- Classification by shifts preserves each exact target mass. -/
theorem typedMatrix_classMass (hShift : Function.Injective shift) (hRow : Function.Injective row)
    (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (i : I) : classMass (typedMatrix shift row col weight) (typedMatrixClass shift row col) i =
      ∑ x, weight i x := by
  classical
  unfold classMass
  have hCell (x y : V) :
      (if typedMatrixClass shift row col x y = i then typedMatrix shift row col weight x y else 0) =
        (if row x + shift i = col y then weight i (row x) else 0) := by
    by_cases h : ∃ j, row x + shift j = col y
    · obtain ⟨j, hj⟩ := h
      rw [typedMatrixClass_eq hShift hj, typedMatrix_apply_of_type hShift hj]
      have hEq : row x + shift i = col y ↔ j = i := by
        rw [← hj, add_right_inj, hShift.eq_iff, eq_comm]
      by_cases hji : j = i <;> simp [hEq, hji]
    · have hNe (j : I) : row x + shift j ≠ col y := fun hj => h ⟨j, hj⟩
      simp [typedMatrix, hNe]
  simp_rw [hCell]
  rw [sum_supported_rows row hRow (weight i) (fun x hx => hSupport i x (by simp [hx]))]
  apply sum_congr rfl
  intro x _
  by_cases h : ∃ y, col y = row x + shift i
  · obtain ⟨y, hy⟩ := h
    simp_rw [eq_comm (a := row x + shift i)]
    exact sum_eq_value_at_site col hCol (row x + shift i) y hy (fun _ => weight i (row x))
  · have hZero : weight i (row x) = 0 := hSupport i _ (by simp [h])
    have hNe (y : V) : row x + shift i ≠ col y := fun hy => h ⟨y, hy.symm⟩
    simp [hNe, hZero]

omit [Nonempty I] in
theorem typedMatrix_energy (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (value : Sum G G → ℝ) :
    matrixEnergy (typedMatrix shift row col weight)
      (fun x => value (.inl (row x))) (fun y => value (.inr (col y))) =
      ∑ i, ∑ x, weight i x * cellEnergy shift value i x := by
  unfold matrixEnergy
  calc
    _ = ∑ x : V, ∑ i, weight i (row x) * cellEnergy shift value i (row x) := by
      exact sum_congr rfl (fun x _ => typedMatrix_row_sum_mul hCol hSupport x
        (fun y => (value (.inl (row x)) - value (.inr y)) ^ 2))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact (sum_supported_rows row hRow (fun x => weight i x * cellEnergy shift value i x)
        (fun x hx => by rw [hSupport i x (by simp [hx]), zero_mul])).symm

variable [DecidableEq I] [DecidableEq V]
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

/-- The exact weights and the congestion bound suffice to round to an actual live matching. -/
theorem MarginPathFamily.round_typed_weights (P : MarginPathFamily shift row col Sample)
    (hShift : Function.Injective shift) (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (hNonneg : ∀ i x, 0 ≤ weight i x)
    (hRows : ∀ x, rowMargin weight (row x) = 1)
    (hColumns : ∀ y, columnMargin shift weight (col y) = 1)
    (target : I → ℝ) (hTarget : ∀ i, ∑ x, weight i x = target i)
    (hN : 2 ≤ Fintype.card V) {L : ℕ} {K : ℝ} (hGap : 1 ≤ (L : ℝ) * K)
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hLoad : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) ≤ K * weight i x)
    (hUniform : ∀ x, P.rowMass x = (∑ s : V, if row s = x then 1 else 0) / (Fintype.card V : ℝ)) :
    ∃ (M : Equiv.Perm V) (type : V → I), (∀ x, row x + shift (type x) = col (M x)) ∧
      ∀ i, |classCount (fun x _ => type x) (Equiv.refl V) i - target i| ≤
        scale (roundingLength (Fintype.card V) (1 / ((L : ℝ) * K))) (target i) *
          Real.log (8 * (Fintype.card I : ℝ)) := by
  classical
  have hNCast : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let X := typedMatrix shift row col weight
  have hX : DoublyStochastic X := typedMatrix_doublyStochastic hRow hCol hSupport hNonneg hRows hColumns
  have hEnergy (f g : V → ℝ) (hf : ∑ x, f x = 0) (hfUnit : ∑ x, f x ^ 2 = 1)
      (_ : ∑ x, g x ^ 2 = 1) : 2 ≤ ((L : ℝ) * K) * matrixEnergy X f g := by
    let value := Sum.elim (f ∘ Function.invFun row) (g ∘ Function.invFun col)
    have hR (x : V) : value (.inl (row x)) = f x := by
      change f (Function.invFun row (row x)) = f x
      rw [Function.leftInverse_invFun hRow x]
    have hC (x : V) : value (.inr (col x)) = g x := by
      change g (Function.invFun col (col x)) = g x
      rw [Function.leftInverse_invFun hCol x]
    have hCells := typedMatrix_energy hRow hCol hSupport value
    simp only [hR, hC] at hCells
    change matrixEnergy X f g = _ at hCells
    have hBound := P.row_pair_energy_bound_of_capacity value (fun i x => K * weight i x)
      hLength hLoad hUniform
    simp only [hR, ← sum_div, centered_pair_energy f hf, hfUnit, mul_one,
      mul_assoc K, ← mul_sum, ← hCells] at hBound
    have hEq : 2 * (Fintype.card V : ℝ) / (Fintype.card V : ℝ) = 2 := by
      field_simp
    rw [hEq, ← mul_assoc] at hBound
    exact hBound
  have hPos : 0 < (L : ℝ) * K := by linarith
  obtain ⟨M, hM, hBound⟩ := quantitative_rounding_of_mean_zero X hX
    (typedMatrixClass shift row col) hN (one_div_pos.mpr hPos) ((div_le_one hPos).mpr hGap)
    (mean_zero_norm_of_path_energy X hX hGap hEnergy)
  refine ⟨M, fun x => typedMatrixClass shift row col x (M x),
    fun x => typedMatrixClass_spec hShift (hM x), ?_⟩
  intro i
  have hMass : classMass X (typedMatrixClass shift row col) i = target i :=
    (typedMatrix_classMass hShift hRow hCol hSupport i).trans (hTarget i)
  rw [← hMass]
  exact hBound i

end Lax902677Proofs.Compact

end

/-! ## Palette Rounding -/

section

/-! At the compact palette scales, the checked rounding bound fits the reserved discrepancies. -/

namespace Lax902677Proofs.Compact

set_option maxRecDepth 8192

theorem palette_rounding_length_le {N : ℕ} {w gap : ℝ} (hN : 1 ≤ N)
    (hw : 16 ≤ w) (hGap : (w ^ 6)⁻¹ ≤ gap) (hLog : Real.log N ≤ w) :
    (Discrepancy.roundingLength N gap : ℝ) ≤ w ^ 8 := by
  have hwPos : 0 < w := by linarith
  have hGapPos : 0 < gap := (inv_pos.mpr (pow_pos hwPos 6)).trans_le hGap
  have hInv : gap⁻¹ ≤ w ^ 6 := by
    calc
      _ ≤ ((w ^ 6)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (pow_pos hwPos 6)) hGap
      _ = _ := inv_inv _
  have hLogNonneg : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hRaw : 10 * gap⁻¹ * Real.log N ≤ 10 * w ^ 7 := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hInv (by norm_num)) hLog hLogNonneg (by positivity)
  have hCeil := Nat.ceil_lt_add_one (a := 10 * gap⁻¹ * Real.log N) (by positivity)
  have hPower : 1 ≤ w ^ 7 := one_le_pow₀ (by linarith)
  have hLarge : 12 * w ^ 7 ≤ w ^ 8 := by
    rw [show w ^ 8 = w * w ^ 7 from pow_succ' w 7]
    exact mul_le_mul_of_nonneg_right (by linarith : (12 : ℝ) ≤ w) (pow_nonneg hwPos.le 7)
  unfold Discrepancy.roundingLength
  push_cast
  linarith

theorem palette_rounding_error_le {w pathLength mass quota logFactor : ℝ}
    (hw : 6 ≤ w) (hLength : pathLength ≤ w ^ 8)
    (hMassNonneg : 0 ≤ mass) (hMass : mass ≤ quota) (hQuota : w ^ 64 ≤ quota)
    (hLogNonneg : 0 ≤ logFactor) (hLog : logFactor ≤ w) :
    Discrepancy.scale pathLength mass * logFactor ≤ (⌊quota / w ^ 24⌋₊ : ℝ) := by
  have hwPos : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hQuotaNonneg : 0 ≤ quota := (pow_nonneg hwPos.le _).trans hQuota
  have hPath : pathLength ≤ quota / w ^ 28 := by
    apply (le_div_iff₀ (pow_pos hwPos 28)).mpr
    calc
      _ ≤ w ^ 8 * w ^ 28 := mul_le_mul_of_nonneg_right hLength (by positivity)
      _ = w ^ 36 := (pow_add w 8 28).symm
      _ ≤ _ := (pow_le_pow_right₀ hwOne (by decide : 36 ≤ 64)).trans hQuota
  have hSqrt : Real.sqrt (pathLength * mass) ≤ quota / w ^ 28 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow, ← pow_mul]
    apply (le_div_iff₀ (pow_pos hwPos 56)).mpr
    calc
      _ ≤ (w ^ 8 * quota) * w ^ 56 := mul_le_mul_of_nonneg_right
        (mul_le_mul hLength hMass hMassNonneg (by positivity)) (by positivity)
      _ = quota * w ^ 64 := by rw [show (64 : ℕ) = 8 + 56 by decide, pow_add]; ring
      _ ≤ quota ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hQuota hQuotaNonneg
  have hTriple : 128 ≤ w ^ 3 := by
    exact (by norm_num : (128 : ℝ) ≤ 6 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hw 3)
  have hMargin : 64 * (quota / w ^ 28 + quota / w ^ 28) * w / 2 ≤ (quota / w ^ 24) / 2 := by
    have hScale : 128 * w ≤ w ^ 4 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hTriple hwPos.le
    apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
    simp only [div_mul_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)]
    apply (le_div_iff₀ (pow_pos hwPos 24)).mpr
    calc
      _ = (quota / w ^ 28) * ((128 * w) * w ^ 24) := by ring
      _ ≤ (quota / w ^ 28) * (w ^ 4 * w ^ 24) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hScale (by positivity)) (by positivity)
      _ = quota := by rw [← pow_add]; exact div_mul_cancel₀ _ (pow_ne_zero 28 hwPos.ne')
  have hScaleLE : Discrepancy.scale pathLength mass * logFactor ≤ (quota / w ^ 24) / 2 := by
    unfold Discrepancy.scale
    calc
      _ ≤ (32 * (quota / w ^ 28 + quota / w ^ 28)) * w := by
        apply mul_le_mul _ hLog hLogNonneg (by positivity)
        exact mul_le_mul_of_nonneg_left (add_le_add hSqrt hPath) (by norm_num)
      _ = 64 * (quota / w ^ 28 + quota / w ^ 28) * w / 2 := by ring
      _ ≤ _ := hMargin
  have hQtwo : 2 ≤ quota / w ^ 24 := by
    apply (le_div_iff₀ (pow_pos hwPos 24)).mpr
    calc
      _ ≤ w * w ^ 24 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = w ^ 25 := (pow_succ' w 24).symm
      _ ≤ _ := (pow_le_pow_right₀ hwOne (by decide : 25 ≤ 64)).trans hQuota
  have hFloor := Nat.lt_floor_add_one (quota / w ^ 24)
  exact hScaleLE.trans (by linarith)

end Lax902677Proofs.Compact

end

/-! ## Palette Rounded Matching -/

section

/-! Rounding the compact palette's weighted live matching within the reserve budget. -/

namespace Lax902677Proofs.Compact

open Finset

set_option maxRecDepth 8192

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V]
variable {shift : I → G} {row col : V → G}
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.round_compact_palette (P : MarginPathFamily shift row col Sample)
    (hShift : Function.Injective shift) (hRow : Function.Injective row) (hCol : Function.Injective col)
    (W : I → G → ℝ) (μ : I → ℝ) (q t : I → ℕ) (hμ : ∀ i, 0 ≤ μ i)
    (hRows : ∀ x, rowMargin W (row x) = 1) (hCols : ∀ y, columnMargin shift W (col y) = 1)
    (hType : ∀ i, ∑ x, W i x = (q i : ℝ) - t i) (ht : ∀ i, t i ≤ q i)
    (hN : 2 ≤ Fintype.card V) {w : ℝ} (hw : 64 ≤ w) (hQ : ∀ i, w ^ 64 ≤ (q i : ℝ))
    (hLogN : Real.log (Fintype.card V) ≤ w) (hLogI : Real.log (8 * (Fintype.card I : ℝ)) ≤ w)
    {L : ℕ} (hLpos : 1 ≤ L) (hL : (L : ℝ) ≤ w ^ 2)
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hUniform : ∀ x, P.rowMass x = (∑ s : V, if row s = x then 1 else 0) / (Fintype.card V : ℝ))
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge (univ.image row) (univ.image col) e)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → W i x = 0)
    (hReserve : ∀ i x, x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i) → μ i / (64 * w) ≤ W i x)
    (hLoad : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) ≤ w ^ 2 * μ i) :
    ∃ (M : Equiv.Perm V) (type : V → I), (∀ x, row x + shift (type x) = col (M x)) ∧
      ∀ i, |Discrepancy.classCount (fun x _ => type x) (Equiv.refl V) i - ((q i : ℝ) - t i)| ≤
        (⌊(q i : ℝ) / w ^ 24⌋₊ : ℝ) := by
  classical
  let K := 64 * w ^ 3
  have hwPos : 0 < w := by linarith
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hD : 1 ≤ (L : ℝ) * K := by
    have hK : 1 ≤ K := by
      have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ (show 1 ≤ w by linarith)
      dsimp [K]
      linarith
    exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul (by exact_mod_cast hLpos) hK zero_le_one (Nat.cast_nonneg L))
  have hNonneg (i : I) (x : G) : 0 ≤ W i x := by
    by_cases hx : x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i)
    · exact (div_nonneg (hμ i) (by positivity)).trans (hReserve i x hx)
    · rw [hSupport i x hx]
  have hCap (i : I) (x : G) : (∑ r : V, P.meanLoad (.inl r) i x) ≤ K * W i x := by
    by_cases hx : x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i)
    · have hμW := (div_le_iff₀ (show 0 < 64 * w by positivity)).mp (hReserve i x hx)
      refine (hLoad i x).trans ((mul_le_mul_of_nonneg_left hμW (by positivity : 0 ≤ w ^ 2)).trans_eq ?_)
      dsimp [K]
      ring
    · simp only [P.meanLoad_zero_off_live _ _ hPath _ hx, sum_const_zero, hSupport i x hx, mul_zero, le_refl]
  obtain ⟨M, type, hValid, hCounts⟩ := P.round_typed_weights hShift hRow hCol hSupport hNonneg hRows hCols
    (fun i => (q i : ℝ) - t i) hType hN hD hLength hCap hUniform
  refine ⟨M, type, hValid, ?_⟩
  have hUpper : (L : ℝ) * K ≤ w ^ 6 := by
    calc
      _ ≤ w ^ 2 * K := mul_le_mul_of_nonneg_right hL hKpos.le
      _ = 64 * w ^ 5 := by dsimp [K]; ring
      _ ≤ _ := by rw [show w ^ 6 = w * w ^ 5 from pow_succ' w 5]; gcongr
  have hDpos : 0 < (L : ℝ) * K := zero_lt_one.trans_le hD
  have hGap : (w ^ 6)⁻¹ ≤ 1 / ((L : ℝ) * K) := by
    simpa only [one_div] using inv_anti₀ hDpos hUpper
  have hR := palette_rounding_length_le (by omega : 1 ≤ Fintype.card V) (by linarith : 16 ≤ w) hGap hLogN
  have hLog : 0 ≤ Real.log (8 * (Fintype.card I : ℝ)) := by
    apply Real.log_nonneg
    have hTypes : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
    linarith
  intro i
  have hMass : 0 ≤ (q i : ℝ) - t i := sub_nonneg.mpr (by exact_mod_cast ht i)
  have hMassUpper : (q i : ℝ) - t i ≤ q i := sub_le_self _ (Nat.cast_nonneg _)
  exact (hCounts i).trans (palette_rounding_error_le (by linarith : 6 ≤ w) hR hMass hMassUpper (hQ i) hLog hLogI)

end Lax902677Proofs.Compact

end

/-! ## Palette Complete Matching -/

section

/-! Attach the actual leaves after applying the reserved switches to a rounded matching. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem rainbow_of_rounded_palette_inventory (T : SimpleGraph V) [DecidableRel T.Adj]
    (hCard : Fintype.card V = n) (sites : Finset V) (label : V → ZMod n)
    (hRainbow : RainbowOn T sites label) (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (shift : I → ZMod n) (type : {v : V // v ∉ sites} → I) (hType : ∀ v, label (parent v).val = shift (type v))
    (base : List (PaletteEntry I (ZMod n))) (catalogue : List J) (cycle : J → List (Edge I (ZMod n))) (D : I → ℕ)
    (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j) ∧ ∀ e ∈ cycle j, e.valid shift)
    (hBase : ∀ p ∈ base, p.row + shift p.type = p.colour) :
    let initial := paletteSwitch base catalogue cycle (fun _ => false)
    let rows := univ \ sites.image label
    let columns := univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label
    (initial.map PaletteEntry.row).Nodup → (initial.map PaletteEntry.colour).Nodup →
    (initial.map PaletteEntry.row).toFinset = rows → (initial.map PaletteEntry.colour).toFinset = columns →
    (∀ i, |(Nat.card {v // type v = i} : ℤ) - entryCount initial i| ≤ (D i : ℤ)) →
    (∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, d i • shift i) = 0 → (∀ i, |d i| ≤ (D i : ℤ)) →
      ∃ select : J → Bool, ∀ i, d i = (catalogue.map fun j => if select j then
        (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
        else 0).sum) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro initial rows columns hRows hCols hRowSites hColSites hError hLibrary
  let pending : Set V := (sites : Set V)ᶜ
  have hp : (pendingᶜ : Set V) = (sites : Set V) := by simp [pending]
  have hMem (x : V) : x ∈ (pendingᶜ : Set V) ↔ x ∈ sites := by
    change x ∈ pendingᶜ ↔ x ∈ (sites : Set V)
    rw [hp]
  let old (v : (pendingᶜ : Set V)) := label v.val
  let parent' (v : pending) : (pendingᶜ : Set V) := ⟨(parent v).val, by rw [hp]; exact (parent v).property⟩
  have hOld : Function.Injective old ∧ HasDistinctEdgeSums (T.induce pendingᶜ) old := by
    have h := hRainbow.induced
    unfold old
    rw [hp]
    exact h
  have hValid := paletteSwitch_valid shift base catalogue cycle (fun _ => false) hBase (fun j hj => (hCycle j hj).2)
  have hSize : initial.length = Fintype.card pending := by
    have hList : ((initial.map PaletteEntry.row).toFinset).card = initial.length := by
      rw [List.toFinset_card_of_nodup hRows, List.length_map]
    have hRowCard : rows.card = n - sites.card := by
      change (univ \ sites.image label).card = _
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_image_of_injOn hRainbow.1]
    have hPendingCard : Fintype.card pending = n - sites.card := by
      let e : pending ≃ ↥((univ : Finset V) \ sites) :=
        Equiv.subtypeEquivRight (fun x => by simp [pending])
      rw [Fintype.card_congr e, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, hCard]
    rw [← hList, hRowSites, hRowCard, hPendingCard]
  have hBalance : (initial.map PaletteEntry.colour).sum - (initial.map PaletteEntry.row).sum =
      ∑ i, Nat.card {v // type v = i} • shift i := by
    have hSum (l : List (ZMod n)) (h : l.Nodup) : (∑ x ∈ l.toFinset, x) = l.sum := by
      simpa only [List.map_id, id_eq] using List.sum_toFinset (id : ZMod n → ZMod n) h
    rw [← hSum _ hCols, ← hSum _ hRows, hRowSites, hColSites]
    exact palette_unused_balance_by_type T sites label hRainbow parent hLeaf shift type (fun v => (hType v).symm) hAvoid
  obtain ⟨hCount, hDisplacement, hSmall⟩ :=
    rounded_palette_discrepancy (V := pending) type shift initial D hValid hSize hBalance hError
  have hUnused (x : ZMod n) : x ∈ initial.map PaletteEntry.row ↔ x ∉ Set.range old := by
    rw [← List.mem_toFinset, hRowSites]
    change x ∈ univ \ sites.image label ↔ _
    simp only [mem_sdiff, mem_univ, true_and, mem_image, Set.mem_range]
    apply not_congr
    constructor
    · rintro ⟨v, hv, he⟩
      exact ⟨⟨v, by rw [hp]; exact hv⟩, he⟩
    · rintro ⟨v, he⟩
      exact ⟨v.val, (hMem v.val).mp v.property, he⟩
  have hFresh (y : ZMod n) (hy : y ∈ initial.map PaletteEntry.colour)
      (e : (T.induce pendingᶜ).edgeSet) : y ≠ edgeSum old e.val := by
    have hy' := List.mem_toFinset.mpr hy
    rw [hColSites] at hy'
    have hBlocked : y ∉ batchOldColours T sites label := (mem_sdiff.mp hy').2
    intro he
    apply hBlocked
    rw [he]
    have hUsed (edge : Sym2 (pendingᶜ : Set V)) (hab : edge ∈ (T.induce pendingᶜ).edgeSet) :
        edgeSum old edge ∈ batchOldColours T sites label := by
      induction edge using Sym2.inductionOn with
      | _ a b =>
        have ha := (hMem a.val).mp a.property
        have hb := (hMem b.val).mp b.property
        exact mem_image.mpr ⟨(a.val, b.val), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    exact hUsed e.val e.property
  obtain ⟨f, h⟩ := rainbow_of_switchable_palette pending parent' hLeaf old hOld.1 hOld.2 shift type hType
    base catalogue cycle D hCycle hBase hRows hCols hUnused hFresh hCount hDisplacement hSmall hLibrary
  exact ⟨f, h.1⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Delta -/

section

/-! The rounded type discrepancy is a bounded vector in the trade lattice. -/

namespace Lax902677Proofs.Compact

open Finset DigitTrades Discrepancy

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq I]

private theorem sum_matching_type_cards (type : U → I) :
    (∑ i, Nat.card {x // type x = i}) = Fintype.card U := by
  classical
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv type)

omit [Fintype I] in
theorem classCount_eq_type_card (type : U → I) (i : I) :
    classCount (fun x _ => type x) (Equiv.refl U) i = (Nat.card {x // type x = i} : ℝ) := by
  classical
  let S := (univ : Finset U).filter (fun x => type x = i)
  let e : S ≃ {x // type x = i} := Equiv.subtypeEquivRight (fun _ => by simp [S])
  have hCard : S.card = Nat.card {x // type x = i} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  unfold classCount
  change ((@Finset.filter U _ (fun x => Classical.propDecidable (type x = i)) univ).card : ℝ) = _
  have hS : (@Finset.filter U _ (fun x => Classical.propDecidable (type x = i)) univ) = S := by
    ext x
    simp [S]
  rw [hS, hCard]

/-- The live matching has the same total displacement as the live row and
column inventories. The difference from the desired counts belongs to `Λ`. -/
theorem palette_rounding_delta {n : ℕ} [NeZero n] (shift : I → ZMod n)
    (row colour : U → ZMod n) (type : U → I) (q t D : I → ℕ)
    (hValid : ∀ x, row x + shift (type x) = colour x)
    (hTotal : (∑ i, q i) = (∑ i, t i) + Fintype.card U)
    (hBalance : (∑ x, colour x) - ∑ x, row x = ∑ i, ((q i : ℤ) - (t i : ℤ) : ℤ) • shift i)
    (hError : ∀ i, |classCount (fun x _ => type x) (Equiv.refl U) i - ((q i : ℝ) - t i)| ≤ (D i : ℝ)) :
    let delta (i : I) : ℤ := (q i : ℤ) - t i - Nat.card {x // type x = i}
    total delta = 0 ∧ displacement shift delta = 0 ∧ ∀ i, |delta i| ≤ (D i : ℤ) := by
  classical
  let delta (i : I) : ℤ := (q i : ℤ) - t i - Nat.card {x // type x = i}
  have hCount : (∑ i, (Nat.card {x // type x = i} : ℤ)) = (Fintype.card U : ℤ) := by
    exact_mod_cast sum_matching_type_cards type
  have hTotalZ : (∑ i, (q i : ℤ)) = (∑ i, (t i : ℤ)) + Fintype.card U := by exact_mod_cast hTotal
  refine ⟨?_, ?_, ?_⟩
  · simp only [total, sum_sub_distrib, hCount, hTotalZ]
    ring
  · have hFlow := typed_matching_displacement shift row colour type hValid
    rw [hBalance] at hFlow
    simp only [nsmul_eq_mul, ← Int.cast_smul_eq_zsmul (ZMod n), smul_eq_mul] at hFlow
    simp only [displacement, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
    rw [hFlow]
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib, sub_self]
  · intro i
    have hi := hError i
    rw [classCount_eq_type_card] at hi
    change |(q i : ℤ) - t i - Nat.card {x // type x = i}| ≤ _
    exact_mod_cast (show |((q i : ℝ) - t i) - Nat.card {x // type x = i}| ≤ (D i : ℝ) from
      by simpa only [abs_sub_comm] using hi)

end Lax902677Proofs.Compact

end

/-! ## Palette Round And Switch -/

section

/-! Round the live matrix, switch its discrepancy, and label the physical leaves. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades

variable {V U I J : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Fintype I] [DecidableEq I] [Nonempty I] {n : ℕ} [NeZero n]
variable {shift : I → ZMod n} {row col : U → ZMod n}
variable {Sample : Sum U U → Type*} [∀ z, Fintype (Sample z)]

theorem MarginPathFamily.rainbow_of_rounded_and_reserved (P : MarginPathFamily shift row col Sample)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hCard : Fintype.card V = n)
    (sites : Finset V) (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (leafType : {v : V // v ∉ sites} → I) (hLeafType : ∀ v, label (parent v).val = shift (leafType v))
    (hShift : Function.Injective shift) (hRow : Function.Injective row) (hCol : Function.Injective col)
    (catalogue : List J) (cycle : J → List (Edge I (ZMod n)))
    (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j) ∧ ∀ e ∈ cycle j, e.valid shift)
    (W : I → ZMod n → ℝ) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hRows : ∀ x, rowMargin W (row x) = 1) (hCols : ∀ y, columnMargin shift W (col y) = 1)
    (hN : 2 ≤ Fintype.card U) {w : ℝ} (hw : 64 ≤ w)
    (hLogN : Real.log (Fintype.card U) ≤ w) (hLogI : Real.log (8 * (Fintype.card I : ℝ)) ≤ w)
    {L : ℕ} (hLpos : 1 ≤ L) (hL : (L : ℝ) ≤ w ^ 2)
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hUniform : ∀ x, P.rowMass x = (∑ s : U, if row s = x then 1 else 0) / (Fintype.card U : ℝ))
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge (univ.image row) (univ.image col) e)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → W i x = 0)
    (hReserve : ∀ i x, x ∈ liveShiftRows (univ.image row) (univ.image col) (shift i) → μ i / (64 * w) ≤ W i x)
    (hLoad : ∀ i x, (∑ r : U, P.meanLoad (.inl r) i x) ≤ w ^ 2 * μ i) :
    let reserve := paletteSwitch [] catalogue cycle (fun _ => false)
    let q (i : I) := Nat.card {v // leafType v = i}
    let t (i : I) := entryCount reserve i
    let D (i : I) := ⌊(q i : ℝ) / w ^ 24⌋₊
    let resRows := (reserve.map PaletteEntry.row).toFinset
    let resCols := (reserve.map PaletteEntry.colour).toFinset
    (∀ i, w ^ 64 ≤ (q i : ℝ)) → (∀ i, t i ≤ q i) →
    (∀ i, ∑ x, W i x = (q i : ℝ) - t i) →
    (reserve.map PaletteEntry.row).Nodup → (reserve.map PaletteEntry.colour).Nodup →
    Disjoint (univ.image row) resRows → Disjoint (univ.image col) resCols →
    univ.image row ∪ resRows = univ \ sites.image label →
    univ.image col ∪ resCols = univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label →
    (∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, d i • shift i) = 0 → (∀ i, |d i| ≤ (D i : ℤ)) →
      ∃ select : J → Bool, ∀ i, d i = (catalogue.map fun j => if select j then
        (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
        else 0).sum) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro reserve q t D resRows resCols hQ ht hType hResRows hResCols hDisjRows hDisjCols hAllRows hAllCols hLibrary
  obtain ⟨M, matched, hMatch, hError⟩ := P.round_compact_palette hShift hRow hCol W μ q t hμ hRows hCols
    hType ht hN hw hQ hLogN hLogI hLpos hL hLength hUniform hPath hSupport hReserve hLoad
  obtain ⟨base, _, hBaseRows, hBaseCols, hRowSites, hColSites, hCount, hBase⟩ :=
    exists_palette_matching_entries shift row (col ∘ M) matched hRow (hCol.comp M.injective) hMatch
  have hr : (base.map PaletteEntry.row).toFinset = univ.image row := by
    ext x
    simp only [List.mem_toFinset, hRowSites, mem_image_univ_iff_mem_range]
  have hc : (base.map PaletteEntry.colour).toFinset = univ.image col := by
    ext x
    simp only [List.mem_toFinset, hColSites, mem_image_univ_iff_mem_range, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ]
  have hInitial : paletteSwitch base catalogue cycle (fun _ => false) = base ++ reserve := rfl
  apply rainbow_of_rounded_palette_inventory T hCard sites label hRainbow hAvoid parent hLeaf shift leafType hLeafType
    base catalogue cycle D hCycle hBase
  · rw [hInitial, List.map_append]
    exact List.nodup_append'.mpr ⟨hBaseRows, hResRows, List.disjoint_toFinset_iff_disjoint.mp (hr.symm ▸ hDisjRows)⟩
  · rw [hInitial, List.map_append]
    exact List.nodup_append'.mpr ⟨hBaseCols, hResCols, List.disjoint_toFinset_iff_disjoint.mp (hc.symm ▸ hDisjCols)⟩
  · rw [hInitial, List.map_append, List.toFinset_append, hr]
    exact hAllRows
  · rw [hInitial, List.map_append, List.toFinset_append, hc]
    exact hAllCols
  · intro i
    have h := hError i
    rw [classCount_eq_type_card, ← hCount i] at h
    have he : |((entryCount base i : ℝ) - ((q i : ℝ) - t i))| =
        |(q i : ℝ) - (entryCount base i + entryCount reserve i : ℝ)| := by
      rw [show (entryCount base i : ℝ) - ((q i : ℝ) - t i) =
        -((q i : ℝ) - (entryCount base i + entryCount reserve i : ℝ)) from by dsimp only [t]; ring, abs_neg]
    rw [he] at h
    have hInt : |(q i : ℤ) - (entryCount base i + entryCount reserve i : ℤ)| ≤ (D i : ℤ) := by exact_mod_cast h
    simpa only [hInitial, entryCount, List.map_append, List.count_append, Int.natCast_add, q] using hInt
  · exact hLibrary

end Lax902677Proofs.Compact

end
