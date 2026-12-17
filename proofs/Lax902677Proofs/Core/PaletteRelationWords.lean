import Lax902677Proofs.Core.ExactRelationTable
import Lax902677Proofs.Core.PaletteTradeLoad
import Lax902677Proofs.DistributedTrades
import Mathlib.Data.Nat.Log

/-! ## Radix Relations -/

section

/-! Local radix relations for the palette trade reserve. -/

namespace Lax902677Proofs.Compact

open Finset DigitTrades DistributedTrades CubeTransfers

variable {V : Type*} [Fintype V] [DecidableEq V] {n base D : ℕ} [NeZero n]

private theorem abs_int_digit_le (hBase : 0 < base) (x j : ℕ) :
    |(digit base x j : ℤ)| ≤ (base : ℤ) - 1 := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have hLt : digit base x j < base := Nat.mod_lt _ hBase
  omega

def radixResidual (base : ℕ) (a : V → ZMod n) (selected modulus : V → ℤ)
    (carry : ℕ → V → ℤ) (j : ℕ) (x : V) : ℤ :=
  -(selected x * (digit base (a x).val j : ℤ)) + modulus x * (digit base n j : ℤ) +
    base * carry (j + 1) x - carry j x

/-- A zero cyclic displacement can be made formally zero across the digits,
with bounded carries and at most one modulus relation at each site. -/
theorem radix_relation_residuals (hBase : 2 ≤ base) (hD : n < base ^ D)
    (a : V → ZMod n) (selected : V → ℤ) (hSelected : ∀ x, |selected x| ≤ 1)
    (hZero : ∑ x, (selected x : ZMod n) * a x = 0) :
    ∃ (modulus : V → ℤ) (carry : ℕ → V → ℤ),
      (∀ x, |modulus x| ≤ 1) ∧ (∀ j x, |carry j x| ≤ 2) ∧
      (∀ x, carry 0 x = 0 ∧ carry D x = 0) ∧
      ∀ j < D, (∀ x, |radixResidual base a selected modulus carry j x| ≤ 4 * (base : ℤ)) ∧
        (∑ x, radixResidual base a selected modulus carry j x) = 0 := by
  classical
  let H : ℤ := Fintype.card V
  let total : ℤ := ∑ x, selected x * ((a x).val : ℤ)
  have hTotal : (total : ZMod n) = 0 := by
    simpa only [total, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hZero
  obtain ⟨u, hU⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd total n).mp hTotal
  have hMu : |u| ≤ H := by
    have hAbs : |total| ≤ H * n := calc
      _ ≤ ∑ x, |selected x * ((a x).val : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : V, (n : ℤ) := by
        apply sum_le_sum
        intro x _
        have hVal : ((a x).val : ℤ) ≤ n := by exact_mod_cast (a x).val_lt.le
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        simpa only [one_mul] using mul_le_mul (hSelected x) hVal (Int.natCast_nonneg _) (by norm_num)
      _ = _ := by simp [H]
    rw [hU, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at hAbs
    exact le_of_mul_le_mul_left (by simpa only [mul_comm] using hAbs)
      (by exact_mod_cast NeZero.pos n : (0 : ℤ) < n)
  let W (j : ℕ) := (∑ x, selected x * (digit base (a x).val j : ℤ)) - u * (digit base n j : ℤ)
  have hBasePos : 0 < base := by omega
  have hBaseInt : (2 : ℤ) ≤ base := by exact_mod_cast hBase
  have hDigit {m : ℤ} (hm : |m| ≤ 1) (x j : ℕ) :
      |m * (digit base x j : ℤ)| ≤ (base : ℤ) - 1 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hm (abs_int_digit_le hBasePos x j) (abs_nonneg _) (by norm_num)
  have hW (j : ℕ) : |W j| ≤ (2 * H) * ((base : ℤ) - 1) := by
    have hA : |∑ x, selected x * (digit base (a x).val j : ℤ)| ≤ H * ((base : ℤ) - 1) := by
      calc
        _ ≤ ∑ x, |selected x * (digit base (a x).val j : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : V, ((base : ℤ) - 1) := sum_le_sum (fun x _ => hDigit (hSelected x) (a x).val j)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hU' : |u * (digit base n j : ℤ)| ≤ H * ((base : ℤ) - 1) := by
      rw [abs_mul]
      exact mul_le_mul hMu (abs_int_digit_le hBasePos n j) (abs_nonneg _) (by positivity : 0 ≤ H)
    dsimp only [W]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hWZero : (∑ j ∈ range D, W j * (base : ℤ) ^ j) = 0 := by
    simp only [W, sub_mul, sum_sub_distrib, sum_mul, mul_assoc, ← mul_sum]
    rw [digitSum hD, sum_comm]
    have hReorder (x : V) : selected x * (∑ j ∈ range D,
        (digit base (a x).val j : ℤ) * (base : ℤ) ^ j) = selected x * ((a x).val : ℤ) := by
      rw [digitSum ((a x).val_lt.trans hD)]
    simp_rw [← mul_sum, hReorder]
    change total - u * n = 0
    rw [hU]
    ring
  obtain ⟨T, hT₀, hTD, hStep, hT⟩ := boundedSignedCarry hBaseInt D
    (H := 2 * H) (by positivity) W (fun j _ => hW j) hWZero
  obtain ⟨modulus, hMod, hModSum⟩ := signed_bounded_sum_exists (univ : Finset V)
    (A := 1) (target := u) (by norm_num) (by simpa [H] using hMu)
  have hDistrib (j : ℕ) (hj : j ≤ D) := signed_bounded_sum_exists (univ : Finset V)
    (A := 2) (target := T j) (by norm_num) (by simpa [H, mul_comm] using hT j hj)
  choose allCarries hBound hSum using hDistrib
  let carry (j : ℕ) : V → ℤ := if h : 0 < j ∧ j < D then allCarries j (by omega) else 0
  have hCarrySum (j : ℕ) (hj : j ≤ D) : (∑ x, carry j x) = T j := by
    by_cases h : 0 < j ∧ j < D
    · simpa only [carry, dif_pos h] using hSum j hj
    · have hEnd : j = 0 ∨ j = D := by omega
      rcases hEnd with rfl | rfl
      · simp [carry, hT₀]
      · simp [carry, hTD]
  have hCarry (j : ℕ) (x : V) : |carry j x| ≤ 2 := by
    by_cases h : 0 < j ∧ j < D
    · simpa only [carry, dif_pos h] using hBound j (by omega) x (mem_univ x)
    · simp [carry, h]
  refine ⟨modulus, carry, fun x => hMod x (mem_univ _), hCarry, fun x => by simp [carry], ?_⟩
  intro j hj
  constructor
  · intro x
    have hA := abs_le.mp (hDigit (hSelected x) (a x).val j)
    have hB := abs_le.mp (hDigit (hMod x (mem_univ x)) n j)
    have hC := abs_le.mp (hCarry (j + 1) x)
    have hD' := abs_le.mp (hCarry j x)
    apply abs_le.mpr
    unfold radixResidual
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hC.1 (show 0 ≤ (base : ℤ) by positivity)],
      by nlinarith [mul_le_mul_of_nonneg_left hC.2 (show 0 ≤ (base : ℤ) by positivity)]⟩
  · simp only [radixResidual, sum_sub_distrib, sum_add_distrib, sum_neg_distrib,
      ← sum_mul, ← mul_sum, hModSum, hCarrySum j hj.le, hCarrySum (j + 1) hj]
    have hEq := hStep j hj
    dsimp only [W] at hEq
    linarith

def radixRelationSum (base D : ℕ) (a : V → ZMod n) (selected modulus : V → ℤ)
    (carry digits : ℕ → V → ℤ) (input coord : V → ℤ) (x : V) : ℤ :=
  selected x * (input x - (∑ j ∈ range D, (digit base (a x).val j : ℤ) * digits j x) - coord x) +
  modulus x * (∑ j ∈ range D, (digit base n j : ℤ) * digits j x) +
  ∑ j ∈ range D, carry (j + 1) x * ((base : ℤ) * digits j x - digits (j + 1) x)

omit [Fintype V] [DecidableEq V] [NeZero n] in
private theorem radixRelationSum_expand (a : V → ZMod n) (selected modulus : V → ℤ)
    (carry digits : ℕ → V → ℤ) (input coord : V → ℤ) (x : V)
    (h₀ : carry 0 x = 0) (hD : carry D x = 0) :
    radixRelationSum base D a selected modulus carry digits input coord x =
      selected x * input x + -(selected x) * coord x +
        ∑ j ∈ range D, radixResidual base a selected modulus carry j x * digits j x := by
  have hCarry := carryWeight (base : ℤ) D (fun j => carry j x) (fun j => digits j x)
  simp only [h₀, hD, zero_mul, add_zero, sub_zero] at hCarry
  unfold radixRelationSum
  rw [← hCarry]
  simp only [radixResidual, sub_mul, add_mul, neg_mul, sum_sub_distrib, sum_add_distrib,
    sum_neg_distrib, mul_assoc, ← mul_sum]
  ring

/-- Bounded choices of local relations and cube exchanges make every selected
input's original coefficient survive, with all auxiliary coefficients cancelling. -/
theorem palette_radix_relation_selection {dim : ℕ} (hBase : 2 ≤ base) (hD : n < base ^ D)
    (a : Cube dim → ZMod n) (selected : Cube dim → ℤ) (hSelected : ∀ x, |selected x| ≤ 1)
    (hCyclic : ∑ x, (selected x : ZMod n) * a x = 0) (hCount : ∑ x, selected x = 0) :
    ∃ (modulus : Cube dim → ℤ) (carry : ℕ → Cube dim → ℤ)
      (digitEx : ℕ → Cube dim → Cube dim → ℤ) (coordEx : Cube dim → Cube dim → ℤ),
      (∀ x, |modulus x| ≤ 1) ∧ (∀ j x, |carry j x| ≤ 2) ∧ (∀ x, carry D x = 0) ∧
      (∀ j < D, ExchangeBounds (4 * (base : ℤ)) (digitEx j)) ∧ ExchangeBounds 1 coordEx ∧
      ∀ (input coord : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ),
        (∑ x, radixRelationSum base D a selected modulus carry digits input coord x) =
          (∑ x, selected x * input x) +
            (∑ x, ∑ y, coordEx x y * (coord x - coord y)) +
            ∑ j ∈ range D, ∑ x, ∑ y, digitEx j x y * (digits j x - digits j y) := by
  classical
  obtain ⟨modulus, carry, hMod, hCarry, hEnd, hResidual⟩ :=
    radix_relation_residuals hBase hD a selected hSelected hCyclic
  obtain ⟨coordEx, hCoordCap, hCoordEdge, hCoordDir, hCoord⟩ := cube_exchange dim
    (fun x => -selected x) (A := 1) (by decide) (fun x => by simpa only [abs_neg] using hSelected x)
    (by simp [hCount])
  have hDig (j : ℕ) (hj : j < D) := cube_exchange dim (radixResidual base a selected modulus carry j)
    (A := 4 * (base : ℤ)) (by positivity) (hResidual j hj).1 (hResidual j hj).2
  choose ex hCap hEdge hDir hApply using hDig
  let digitEx (j : ℕ) := if hj : j < D then ex j hj else fun _ _ => 0
  refine ⟨modulus, carry, digitEx, coordEx, hMod, hCarry, fun x => (hEnd x).2, ?_,
    ⟨hCoordCap, hCoordEdge, hCoordDir⟩, ?_⟩
  · intro j hj
    simpa only [ExchangeBounds, digitEx, dif_pos hj] using
      And.intro (hCap j hj) (And.intro (hEdge j hj) (hDir j hj))
  · intro input coord digits
    have hExpand (x : Cube dim) :=
      radixRelationSum_expand (base := base) a selected modulus carry digits input coord x (hEnd x).1 (hEnd x).2
    have hDigitSum : (∑ x, ∑ j ∈ range D, radixResidual base a selected modulus carry j x * digits j x) =
        ∑ j ∈ range D, ∑ x, ∑ y, digitEx j x y * (digits j x - digits j y) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      simpa only [digitEx, dif_pos hj'] using (hApply j hj' (digits j)).symm
    simp_rw [hExpand, sum_add_distrib]
    rw [hCoord, hDigitSum]

end Lax902677Proofs.Compact

end

/-! ## Palette Relation Table -/

section

/-! A finite, signed catalogue contains every admissible flat-quota correction. -/

namespace Lax902677Proofs.Compact

open Finset CubeTransfers DigitTrades DistributedTrades CompactDense

variable {dim D n r : ℕ} [NeZero n]

abbrev PaletteRelationRow (dim D : ℕ) := ExactRelationRow dim D Unit

def paletteRelationCapacity (r : ℕ) (active : Cube dim → Bool) : PaletteRelationRow dim D → ℕ
  | .inl x => if active x then 1 else 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (j, _))) => if j.val + 1 < D then 2 else 0
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 4 * r

def paletteRelationValue (r : ℕ) (a : Cube dim → ZMod n) (input coord : Cube dim → ℤ)
    (digits : ℕ → Cube dim → ℤ) : PaletteRelationRow dim D → ℤ
  | .inl x => input x - (∑ j : Fin D, (digit r (a x).val j.val : ℤ) * digits j x) - coord x
  | .inr (.inl x) => ∑ j : Fin D, (digit r n j.val : ℤ) * digits j x
  | .inr (.inr (.inl (j, x))) => (r : ℤ) * digits j x - digits (j.val + 1) x
  | .inr (.inr (.inr (.inl (_, e)))) => coord e.val.2 - coord e.val.1
  | .inr (.inr (.inr (.inr (j, e)))) => digits j e.val.2 - digits j e.val.1

theorem palette_relation_table_for_selection (hr : 2 ≤ r) (hBase : n < r ^ D)
    (active : Cube dim → Bool) (a : Cube dim → ZMod n) (selected : Cube dim → ℤ)
    (hSelected : ∀ x, |selected x| ≤ 1) (hActive : ∀ x, active x = false → selected x = 0)
    (hCyclic : (∑ x, (selected x : ZMod n) * a x) = 0) (hTotal : (∑ x, selected x) = 0) :
    ∃ chosen : Finset (Σ row : PaletteRelationRow dim D, Fin (paletteRelationCapacity r active row) × Bool),
      ∀ (input coord : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ),
        (∑ tok ∈ chosen, signedValue tok.2.2 (paletteRelationValue r a input coord digits tok.1)) =
          ∑ x, selected x * input x := by
  classical
  obtain ⟨modulus, carry, digitEx, coordEx, hM, hC, hEnd, hDigit, hCoord, hFormal⟩ :=
    palette_radix_relation_selection hr hBase a selected hSelected hCyclic hTotal
  let c := exactRowCoefficient (K := Unit) (b := D) selected modulus carry digitEx (fun _ => coordEx)
  have hAbsolute (row : PaletteRelationRow dim D) : |c row| ≤ (paletteRelationCapacity r active row : ℤ) := by
    rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
    · cases he : active x
      · simp [c, exactRowCoefficient, paletteRelationCapacity, he, hActive x he]
      · simpa only [c, exactRowCoefficient, paletteRelationCapacity, he, ite_true, Nat.cast_one] using hSelected x
    · exact hM x
    · by_cases hj : j.val + 1 < D
      · simpa only [c, exactRowCoefficient, paletteRelationCapacity, if_pos hj, Nat.cast_ofNat] using hC (j.val + 1) x
      · have hLast : j.val + 1 = D := by have := j.isLt; omega
        simp [c, exactRowCoefficient, paletteRelationCapacity, hLast, hEnd]
    · have h := hCoord.1 e.val.1 e.val.2
      simpa only [c, exactRowCoefficient, paletteRelationCapacity, abs_of_nonneg h.1, Nat.cast_one] using h.2
    · have h := (hDigit j j.isLt).1 e.val.1 e.val.2
      simpa only [c, exactRowCoefficient, paletteRelationCapacity, abs_of_nonneg h.1,
        Nat.cast_mul, Nat.cast_ofNat] using h.2
  obtain ⟨chosen, _, _, hEval⟩ := bounded_coefficients_have_signed_sublist (paletteRelationCapacity r active) c
    (fun row => by exact_mod_cast (show ((c row).natAbs : ℤ) ≤ paletteRelationCapacity r active row by
      simpa using hAbsolute row))
  refine ⟨chosen, fun input coord digits => ?_⟩
  rw [hEval]
  have hC₀ := hCoord.2.1
  have hD₀ (j : Fin D) := (hDigit j j.isLt).2.1
  have hLocal :
      (∑ x, radixRelationSum r D a selected modulus carry digits input coord x) =
        (∑ x, selected x * (input x -
          (∑ j : Fin D, (digit r (a x).val j.val : ℤ) * digits j x) - coord x)) +
        (∑ x, modulus x * (∑ j : Fin D, (digit r n j.val : ℤ) * digits j x)) +
        ∑ j : Fin D, ∑ x, carry (j.val + 1) x * ((r : ℤ) * digits j x - digits (j.val + 1) x) := by
    simp only [radixRelationSum, sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
    rw [sum_comm (s := (univ : Finset (Cube dim))) (t := (univ : Finset (Fin D)))]
  have h := hFormal input coord digits
  rw [hLocal, ← Fin.sum_univ_eq_sum_range] at h
  simp only [PaletteRelationRow, ExactRelationRow, Fintype.sum_sum_type, Fintype.sum_prod_type, c,
    exactRowCoefficient, paletteRelationValue, Fintype.sum_unique]
  simp_rw [sum_cubeEdge_reverse _ _ hC₀, sum_cubeEdge_reverse _ _ (hD₀ _), sum_neg_distrib]
  linarith

theorem palette_relation_table_for_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (hr : 2 ≤ r) (hBase : n < r ^ D) (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I)
    (d : I → ℤ) (hTotal : ∑ i, d i = 0) (hCyclic : ∑ i, (d i : ZMod n) * shift i = 0)
    (hCapacity : ∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ)) :
    let active (x : Cube dim) := (mark x).isSome
    let inputType (x : Cube dim) := (mark x).getD fallback
    ∃ chosen : Finset (Σ row : PaletteRelationRow dim D, Fin (paletteRelationCapacity r active row) × Bool),
      ∀ (f : I → ℤ) (coord : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ),
        (∑ tok ∈ chosen, signedValue tok.2.2
          (paletteRelationValue r (shift ∘ inputType) (f ∘ inputType) coord digits tok.1)) = ∑ i, d i * f i := by
  classical
  intro active inputType
  obtain ⟨selected, hSelected, hNone, hCount⟩ := marked_coefficients mark d hCapacity
  have hFibre (f : I → ℤ) : ∑ x, selected x * f (inputType x) = ∑ i, d i * f i := by
    calc
      _ = ∑ x, ∑ i, (if mark x = some i then selected x else 0) * f i := by
        apply sum_congr rfl
        intro x _
        cases hx : mark x with
        | none => simp [hNone x hx]
        | some i => simp [inputType, hx, ite_mul]
      _ = ∑ i, ∑ x, (if mark x = some i then selected x else 0) * f i := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [← sum_mul, ← sum_filter, hCount i]
  have hActive (x : Cube dim) (hx : active x = false) : selected x = 0 := by
    apply hNone x
    cases he : mark x <;> simp_all [active]
  have hSum : ∑ x, selected x = 0 := by simpa only [mul_one, hTotal] using hFibre (fun _ => 1)
  have hDisp : ∑ x, (selected x : ZMod n) * (shift ∘ inputType) x = 0 := by
    have he := congrArg (fun z : ℤ => (z : ZMod n)) (hFibre (fun i => ((shift i).val : ℤ)))
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Function.comp_apply, hCyclic] using he
  obtain ⟨chosen, hChosen⟩ := palette_relation_table_for_selection hr hBase active (shift ∘ inputType)
    selected hSelected hActive hDisp hSum
  exact ⟨chosen, fun f coord digits => (hChosen (f ∘ inputType) coord digits).trans (hFibre f)⟩

theorem exists_palette_marking {I : Type*} [Fintype I] [DecidableEq I] (demand : I → ℕ)
    (hDemand : 0 < ∑ i, demand i) :
    ∃ mark : Cube (Nat.log 2 (∑ i, demand i) + 1) → Option I,
      Fintype.card (Cube (Nat.log 2 (∑ i, demand i) + 1)) ≤ 2 * ∑ i, demand i ∧
      ∀ i, (univ.filter fun x => mark x = some i).card = demand i := by
  let H := ∑ i, demand i
  have hLower : H ≤ Fintype.card (Cube (Nat.log 2 H + 1)) := by
    rw [ReserveMarking.card_cube]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
  obtain ⟨mark, hCard⟩ := ReserveMarking.exists_marks demand hLower
  refine ⟨mark, ?_, hCard⟩
  change Fintype.card (Cube (Nat.log 2 H + 1)) ≤ 2 * H
  rw [ReserveMarking.card_cube, pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hDemand))

end Lax902677Proofs.Compact

end

/-! ## Palette Trade Changes -/

section

/-! Type-count changes of the local words used in the radix relation catalogue. -/

namespace Lax902677Proofs.Compact

open Finset TradeWalk

variable {G I : Type*} [AddCommGroup G] [DecidableEq I]

def typeUnit (i k : I) : ℤ := if i = k then 1 else 0

theorem wordChange_cons (p : I × I) (word : List (I × I)) (i : I) :
    TradeWalk.change (p :: word) i = typeUnit p.1 i - typeUnit p.2 i + TradeWalk.change word i := by
  have he := wordChange_append [p] word i
  rw [List.singleton_append] at he
  rw [he]
  simp only [TradeWalk.change, List.map_cons, List.map_nil, List.count_cons, List.count_nil, zero_add,
    beq_iff_eq, typeUnit]
  by_cases h₁ : p.1 = i <;> by_cases h₂ : p.2 = i <;> simp [h₁, h₂]

variable {n : ℕ} [NeZero n]

def paletteDigitChange (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (j : Fin D) (i : I) : ℤ :=
  TradeWalk.change (group j).word i

omit [NeZero n] in
theorem residueTradeWord_change (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (x : ZMod n) (i : I) :
    TradeWalk.change (residueTradeWord shift r D group x) i =
      ∑ j : Fin D, (DigitTrades.digit r x.val j.val : ℤ) * paletteDigitChange shift group j i :=
  batchedDigitWord_change shift 1 r D x.val group i

def paletteCoordinateChange (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (representative i : I) : ℤ :=
  typeUnit representative i - TradeWalk.change (residueTradeWord shift r D group (shift representative)) i

omit [NeZero n] in
theorem paletteUnitTrade_change (shift : I → ZMod n) {r D : ℕ}
    (left right : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (a b i : I) :
    TradeWalk.change (paletteUnitTrade shift r D left right a b) i =
      paletteCoordinateChange shift left a i - paletteCoordinateChange shift right b i := by
  simp only [paletteUnitTrade, wordChange_cons, wordChange_append, wordChange_negate, paletteCoordinateChange]
  ring

theorem paletteInputTrade_change (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (input representative i : I) :
    TradeWalk.change (paletteUnitTrade shift r D group group input representative) i =
      typeUnit input i -
        (∑ j : Fin D, (DigitTrades.digit r (shift input).val j.val : ℤ) * paletteDigitChange shift group j i) -
      paletteCoordinateChange shift group representative i := by
  rw [paletteUnitTrade_change, paletteCoordinateChange, residueTradeWord_change]

omit [NeZero n] in
theorem paletteCarryTrade_change (shift : I → ZMod n) {r D : ℕ}
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (j : Fin D) (hj : j.val + 1 < D)
    (i : I) :
    TradeWalk.change ((group j).batchedWord r ++ negateWord (group ⟨j.val + 1, hj⟩).word) i =
      (r : ℤ) * paletteDigitChange shift group j i - paletteDigitChange shift group ⟨j.val + 1, hj⟩ i := by
  simp only [wordChange_append, DigitPathGroup.change_batchedWord, wordChange_negate,
    sub_eq_add_neg, paletteDigitChange]

theorem paletteDigitExchange_change {shift : I → G} {d : G} (left right : DigitPathGroup shift d) (i : I) :
    TradeWalk.change (left.word ++ negateWord right.word) i =
      TradeWalk.change left.word i - TradeWalk.change right.word i := by
  rw [wordChange_append, wordChange_negate, sub_eq_add_neg]

end Lax902677Proofs.Compact

end

/-! ## Palette Relation Words -/

section

/-! Realise the catalogue rows by closed words in the available shifts. -/

namespace Lax902677Proofs.Compact

open Finset CubeTransfers DigitTrades TradeWalk CompactDense

variable {I : Type*} {n r D dim : ℕ} [NeZero n] [DecidableEq I]

def paletteRelationWord (shift : I → ZMod n)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) :
    PaletteRelationRow dim D → List (I × I)
  | .inl x => paletteUnitTrade shift r D (group x) (group x) (input x) (representative x)
  | .inr (.inl x) => batchedDigitWord shift 1 r D n (group x)
  | .inr (.inr (.inl (j, x))) =>
      if hj : j.val + 1 < D then
        (group x j).batchedWord r ++ negateWord (group x ⟨j.val + 1, hj⟩).word
      else []
  | .inr (.inr (.inr (.inl (_, e)))) =>
      paletteUnitTrade shift r D (group e.val.2) (group e.val.1) (representative e.val.2) (representative e.val.1)
  | .inr (.inr (.inr (.inr (j, e)))) =>
      (group e.val.2 j).word ++ negateWord (group e.val.1 j).word

theorem paletteRelationWord_closed (shift : I → ZMod n) (hBase : n < r ^ D)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) :
    shiftSum shift (paletteRelationWord shift input representative group row) = 0 := by
  rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
  · exact paletteUnitTrade_closed shift hBase.le _ _ _ _
  · exact paletteModulusTrade_closed shift hBase _
  · by_cases h : j.val + 1 < D
    · simpa only [paletteRelationWord, dif_pos h] using paletteCarryTrade_closed shift (group x) j h
    · simp [paletteRelationWord, h, shiftSum]
  · exact paletteUnitTrade_closed shift hBase.le _ _ _ _
  · exact paletteDigitExchange_closed shift _ _

theorem paletteRelationWord_change (shift : I → ZMod n)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (active : Cube dim → Bool) (row : PaletteRelationRow dim D) (hRow : 0 < paletteRelationCapacity r active row)
    (i : I) :
    let coords x := paletteCoordinateChange shift (group x) (representative x) i
    let digits (j : ℕ) x := if h : j < D then paletteDigitChange shift (group x) ⟨j, h⟩ i else 0
    TradeWalk.change (paletteRelationWord shift input representative group row) i =
      paletteRelationValue r (shift ∘ input) (fun x => typeUnit (input x) i) coords digits row := by
  intro coords digits
  rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
  · simpa only [paletteRelationWord, paletteRelationValue, Function.comp_apply, digits, coords, dif_pos,
      Fin.isLt, Fin.eta] using paletteInputTrade_change shift (group x) (input x) (representative x) i
  · simpa only [paletteRelationWord, paletteRelationValue, digits, dif_pos, Fin.isLt, Fin.eta,
      paletteDigitChange] using batchedDigitWord_change shift 1 r D n (group x) i
  · have h : j.val + 1 < D := by
      by_contra hn
      simp [paletteRelationCapacity, hn] at hRow
    simpa only [paletteRelationWord, paletteRelationValue, dif_pos h, digits, dif_pos j.isLt,
      Fin.eta] using paletteCarryTrade_change shift (group x) j h i
  · exact paletteUnitTrade_change shift _ _ _ _ i
  · simpa only [paletteRelationWord, paletteRelationValue, digits, dif_pos j.isLt, Fin.eta,
      paletteDigitChange] using paletteDigitExchange_change (group e.val.2 j) (group e.val.1 j) i

def signedPaletteRelationWord (shift : I → ZMod n) (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) (sign : Bool) : List (I × I) :=
  if sign then paletteRelationWord shift input representative group row
  else negateWord (paletteRelationWord shift input representative group row)

theorem signedPaletteRelationWord_closed (shift : I → ZMod n) (hBase : n < r ^ D)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) (sign : Bool) :
    shiftSum shift (signedPaletteRelationWord shift input representative group row sign) = 0 := by
  cases sign <;> simp [signedPaletteRelationWord, shiftSum_negateWord, paletteRelationWord_closed shift hBase]

theorem paletteRelationWord_length_le (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : Cube dim → ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) :
    (paletteRelationWord shift input representative group row).length ≤ (4 * D + 6) * r := by
  have hUnit (left right : Cube dim) (a b : I) :
      (paletteUnitTrade shift r D (group left) (group right) a b).length ≤ (4 * D + 6) * r := by
    have h₁ := batchedDigitWord_length_le shift 1 hr (shift a).val (group left)
    have h₂ := batchedDigitWord_length_le shift 1 hr (shift b).val (group right)
    simp only [paletteUnitTrade, List.length_cons, List.length_append, negateWord, List.length_map, residueTradeWord]
    rw [Nat.add_mul]
    have hR : 1 ≤ 6 * r := by omega
    nlinarith
  rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
  · exact hUnit x x _ _
  · have h := batchedDigitWord_length_le shift 1 hr n (group x)
    change (batchedDigitWord shift 1 r D n (group x)).length ≤ _
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  · by_cases hj : j.val + 1 < D
    · simp only [paletteRelationWord, dif_pos hj, List.length_append, DigitPathGroup.length_batchedWord,
        negateWord, List.length_map, DigitPathGroup.word, List.length_cons, List.length_nil]
      rw [Nat.add_mul]
      omega
    · simp [paletteRelationWord, hj]
  · exact hUnit e.val.2 e.val.1 _ _
  · simp only [paletteRelationWord, List.length_append, negateWord, List.length_map, DigitPathGroup.word,
      List.length_cons, List.length_nil]
    rw [Nat.add_mul]
    omega

theorem signedPaletteRelationWord_length_le (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : Cube dim → ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (row : PaletteRelationRow dim D) (sign : Bool) :
    (signedPaletteRelationWord shift input representative group row sign).length ≤ (4 * D + 6) * r := by
  cases sign <;>
    simpa [signedPaletteRelationWord, negateWord] using
      paletteRelationWord_length_le shift hr input representative group row

abbrev PaletteTradeToken (r D : ℕ) {dim : ℕ} (mark : Cube dim → Option I) :=
  Σ row : PaletteRelationRow dim D, Fin (paletteRelationCapacity r (fun x => (mark x).isSome) row) × Bool

def paletteTokenWord (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I)
    (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (tok : PaletteTradeToken r D mark) : List (I × I) :=
  signedPaletteRelationWord shift (fun x => (mark x).getD fallback) representative group tok.1 tok.2.2

theorem paletteTokenWord_closed (shift : I → ZMod n) (hBase : n < r ^ D) (mark : Cube dim → Option I)
    (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (tok : PaletteTradeToken r D mark) :
    shiftSum shift (paletteTokenWord shift mark fallback representative group tok) = 0 :=
  signedPaletteRelationWord_closed shift hBase _ representative group tok.1 tok.2.2

theorem exists_palette_token_selection [Fintype I] (hr : 2 ≤ r) (hBase : n < r ^ D)
    (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (d : I → ℤ) (hTotal : ∑ i, d i = 0) (hCyclic : ∑ i, (d i : ZMod n) * shift i = 0)
    (hCapacity : ∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ)) :
    ∃ chosen : Finset (PaletteTradeToken r D mark),
      ∀ i, (∑ tok ∈ chosen, TradeWalk.change (paletteTokenWord shift mark fallback representative group tok) i) =
        d i := by
  classical
  obtain ⟨chosen, hChosen⟩ := palette_relation_table_for_discrepancy hr hBase shift mark fallback d hTotal hCyclic hCapacity
  refine ⟨chosen, fun i => ?_⟩
  let inputType (x : Cube dim) := (mark x).getD fallback
  let coords x := paletteCoordinateChange shift (group x) (representative x) i
  let digits (j : ℕ) x := if h : j < D then paletteDigitChange shift (group x) ⟨j, h⟩ i else 0
  have hWord (tok : PaletteTradeToken r D mark) :
      TradeWalk.change (paletteTokenWord shift mark fallback representative group tok) i =
        signedValue tok.2.2 (paletteRelationValue r (shift ∘ inputType)
          ((typeUnit · i) ∘ inputType) coords digits tok.1) := by
    have hCap : 0 < paletteRelationCapacity r (fun x => (mark x).isSome) tok.1 :=
      (Nat.zero_le _).trans_lt tok.2.1.isLt
    have h := paletteRelationWord_change shift inputType representative group _ tok.1 hCap i
    change TradeWalk.change (paletteRelationWord shift inputType representative group tok.1) i =
      paletteRelationValue r (shift ∘ inputType) ((typeUnit · i) ∘ inputType) coords digits tok.1 at h
    cases ht : tok.2.2 <;> simp [paletteTokenWord, signedPaletteRelationWord, signedValue, ht,
      wordChange_negate, h, inputType]
  simp_rw [hWord]
  rw [hChosen (typeUnit · i) coords digits]
  simp only [typeUnit, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

end Lax902677Proofs.Compact

end
