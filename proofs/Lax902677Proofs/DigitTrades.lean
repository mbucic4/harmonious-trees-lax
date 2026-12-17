import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Lax902677Proofs.DigitTrades

/-- The `j`th ordinary digit, counting from the units digit. -/
def digit (r x j : ℕ) : ℕ := x / r ^ j % r

private theorem digitSumWithQuotient (r x b : ℕ) :
    (∑ j ∈ range b, (digit r x j : ℤ) * (r : ℤ) ^ j) +
      (r : ℤ) ^ b * (x / r ^ b : ℕ) = (x : ℤ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hNat : digit r x b + r * (x / r ^ (b + 1)) = x / r ^ b := by
      rw [digit, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
    have hInt : (digit r x b : ℤ) + (r : ℤ) * (x / r ^ (b + 1) : ℕ) =
        (x / r ^ b : ℕ) := by exact_mod_cast hNat
    rw [sum_range_succ]
    calc
      _ = (∑ j ∈ range b, (digit r x j : ℤ) * (r : ℤ) ^ j) +
          (r : ℤ) ^ b * ((digit r x b : ℤ) + (r : ℤ) * (x / r ^ (b + 1) : ℕ)) := by
        rw [pow_succ (r : ℤ) b]
        ring
      _ = (x : ℤ) := by rw [hInt]; exact ih

theorem digitSum {r x b : ℕ} (hx : x < r ^ b) :
    (∑ j ∈ range b, (digit r x j : ℤ) * (r : ℤ) ^ j) = (x : ℤ) := by
  simpa [Nat.div_eq_of_lt hx] using digitSumWithQuotient r x b

/-- A zero signed digit sum has bounded carries starting and ending at zero.
The carry at index `j + 1` is the outgoing carry of digit `j`. -/
theorem boundedSignedCarry {r : ℤ} (hr : 2 ≤ r) (b : ℕ) {H : ℤ} (hH : 0 ≤ H)
    (z : ℕ → ℤ) (hz : ∀ j < b, |z j| ≤ H * (r - 1))
    (hzero : ∑ j ∈ range b, z j * r ^ j = 0) :
    ∃ t : ℕ → ℤ, t 0 = 0 ∧ t b = 0 ∧
      (∀ j < b, z j = r * t (j + 1) - t j) ∧ (∀ j ≤ b, |t j| ≤ H) := by
  let partialSum (j : ℕ) := ∑ i ∈ range j, z i * r ^ i
  let t (j : ℕ) := partialSum j / r ^ j
  have hrPos : 0 < r := by omega
  have hpartialSumZero : partialSum b = 0 := hzero
  have hpartialSumDvd (j : ℕ) (hj : j ≤ b) : r ^ j ∣ partialSum j := by
    have hsum := sum_range_add (fun i => z i * r ^ i) j (b - j)
    rw [Nat.add_sub_of_le hj, hzero] at hsum
    have htail : (∑ i ∈ range (b - j), z (j + i) * r ^ (j + i)) =
        r ^ j * (∑ i ∈ range (b - j), z (j + i) * r ^ i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add]
      ring
    rw [htail] at hsum
    refine ⟨-(∑ i ∈ range (b - j), z (j + i) * r ^ i), ?_⟩
    change (∑ i ∈ range j, z i * r ^ i) = _
    rw [mul_neg]
    linarith only [hsum]
  have hmul (j : ℕ) (hj : j ≤ b) : r ^ j * t j = partialSum j :=
    Int.mul_ediv_cancel' (hpartialSumDvd j hj)
  have hstep (j : ℕ) (hj : j < b) : z j = r * t (j + 1) - t j := by
    have hp : partialSum (j + 1) = partialSum j + z j * r ^ j := sum_range_succ _ _
    rw [← hmul (j + 1) hj, ← hmul j (Nat.le_of_lt hj), pow_succ] at hp
    apply mul_left_cancel₀ (pow_ne_zero j (ne_of_gt hrPos))
    calc
      r ^ j * z j = (r ^ j * t j + z j * r ^ j) - r ^ j * t j := by ring
      _ = (r ^ j * r) * t (j + 1) - r ^ j * t j := by rw [hp]
      _ = r ^ j * (r * t (j + 1) - t j) := by ring
  have htZero : t 0 = 0 := by simp [t, partialSum]
  refine ⟨t, htZero, by simp [t, hpartialSumZero], hstep, ?_⟩
  intro j
  induction j with
  | zero => simp [htZero, hH]
  | succ j ih =>
    intro hj
    have hzj := hz j hj
    have htj := ih (Nat.le_of_lt hj)
    have hrt : r * t (j + 1) = z j + t j := by linarith only [hstep j hj]
    have habs : r * |t (j + 1)| ≤ r * H := calc
      r * |t (j + 1)| = |r * t (j + 1)| := by rw [abs_mul, abs_of_pos hrPos]
      _ = |z j + t j| := by rw [hrt]
      _ ≤ |z j| + |t j| := abs_add_le _ _
      _ ≤ r * H := by linarith only [hzj, htj]
    exact le_of_mul_le_mul_left habs hrPos

theorem carryWeight (r : ℤ) (b : ℕ) (t w : ℕ → ℤ) :
    (∑ j ∈ range b, (r * t (j + 1) - t j) * w j) =
      (∑ j ∈ range b, t (j + 1) * (r * w j - w (j + 1))) +
        t b * w b - t 0 * w 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [sum_range_succ]
    rw [ih]
    ring

section Coordinates

variable {ι : Type*} [Fintype ι]

def total (d : ι → ℤ) : ℤ := ∑ i, d i

def displacement {n : ℕ} (a : ι → ZMod n) (d : ι → ℤ) : ZMod n :=
  ∑ i, (d i : ZMod n) * a i

def unitVector [DecidableEq ι] (i k : ι) : ℤ := if i = k then 1 else 0

def digitRelation [DecidableEq ι] (r b : ℕ) (ξ : ι → ℕ) (P : ι → ℤ)
    (B : ℕ → ι → ℤ) (i k : ι) : ℤ :=
  unitVector i k - P k - ∑ j ∈ range b, (digit r (ξ i) j : ℤ) * B j k

def modulusRelation (r b n : ℕ) (B : ℕ → ι → ℤ) (k : ι) : ℤ :=
  ∑ j ∈ range b, (digit r n j : ℤ) * B j k

def carryRelation (r : ℕ) (B : ℕ → ι → ℤ) (j : ℕ) (k : ι) : ℤ :=
  (r : ℤ) * B j k - B (j + 1) k

private theorem sumResidual (d : ι → ℤ) (u : ι → ℕ → ℤ) (η : ℤ) (v w : ℕ → ℤ)
    (b : ℕ) :
    (∑ j ∈ range b, ((∑ i, d i * u i j) - η * v j) * w j) =
      (∑ i, d i * (∑ j ∈ range b, u i j * w j)) -
        η * (∑ j ∈ range b, v j * w j) := by
  simp only [sub_mul, sum_sub_distrib, sum_mul, mul_sum]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · apply sum_congr rfl
    intro j _
    ring

/-- The bounded integer coefficients in the manuscript's digit decomposition.
Representatives enter only through the displayed relations. -/
theorem digitRelationsDecomposeWithCarry [DecidableEq ι] {n r b : ℕ} [NeZero n]
    (hr : 2 ≤ r) (hb : n < r ^ b) (a : ι → ZMod n) (i₀ : ι)
    (P : ι → ℤ) (B : ℕ → ι → ℤ) (d : ι → ℤ) (hs : total d = 0)
    (hc : displacement a d = 0) :
    let ξ : ι → ℕ := fun i => (a i - a i₀).val
    let H : ℤ := ∑ i, |d i|
    ∃ (η : ℤ) (T : ℕ → ℤ), |η| ≤ H ∧ T 0 = 0 ∧ T b = 0 ∧
      (∀ j ≤ b, |T j| ≤ 2 * H) ∧
      (∀ j < b, (∑ i, d i * (digit r (ξ i) j : ℤ)) - η * (digit r n j : ℤ) =
        (r : ℤ) * T (j + 1) - T j) ∧
      ∀ k, d k =
        (∑ i, d i * digitRelation r b ξ P B i k) + η * modulusRelation r b n B k +
          ∑ j ∈ range (b - 1), T (j + 1) * carryRelation r B j k := by
  dsimp only
  let ξ (i : ι) := (a i - a i₀).val
  let H : ℤ := ∑ i, |d i|
  let A : ℤ := ∑ i, d i * (ξ i : ℤ)
  have hn : 0 < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hrInt : 2 ≤ (r : ℤ) := by exact_mod_cast hr
  have hξ (i : ι) : ξ i < n := ZMod.val_lt _
  have hH : 0 ≤ H := sum_nonneg (fun i _ => abs_nonneg (d i))
  have hAcast : (A : ZMod n) = 0 := by
    simp only [A, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ξ, ZMod.natCast_zmod_val,
      mul_sub, sum_sub_distrib, ← sum_mul]
    rw [← Int.cast_sum, show (∑ i, d i) = 0 from hs, Int.cast_zero, zero_mul, sub_zero]
    exact hc
  obtain ⟨η, hA⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A n).1 hAcast
  have hη : |η| ≤ H := by
    apply le_of_mul_le_mul_left _ hn
    calc
      (n : ℤ) * |η| = |A| := by rw [hA, abs_mul, abs_of_pos hn]
      _ ≤ ∑ i, |d i * (ξ i : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |d i| * (n : ℤ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hξ i).le) (abs_nonneg _)
      _ = (n : ℤ) * H := by
        rw [← sum_mul]
        exact mul_comm _ _
  let u (i : ι) (j : ℕ) : ℤ := digit r (ξ i) j
  let v (j : ℕ) : ℤ := digit r n j
  let z (j : ℕ) : ℤ := (∑ i, d i * u i j) - η * v j
  have hDigit (x j : ℕ) : |(digit r x j : ℤ)| ≤ (r : ℤ) - 1 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have hlt : digit r x j < r := Nat.mod_lt _ (by omega)
    exact (Int.le_sub_one_iff).2 (by exact_mod_cast hlt)
  have hz (j : ℕ) : |z j| ≤ (2 * H) * ((r : ℤ) - 1) := calc
    |z j| ≤ |∑ i, d i * u i j| + |η * v j| := abs_sub _ _
    _ ≤ H * ((r : ℤ) - 1) + H * ((r : ℤ) - 1) := by
      apply add_le_add
      · calc
          _ ≤ ∑ i, |d i * u i j| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |d i| * ((r : ℤ) - 1) := by
            apply sum_le_sum
            intro i _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hDigit (ξ i) j) (abs_nonneg _)
          _ = _ := (sum_mul ..).symm
      · rw [abs_mul]
        exact mul_le_mul hη (hDigit n j) (abs_nonneg _) (by omega)
    _ = _ := by ring
  have hzZero : ∑ j ∈ range b, z j * (r : ℤ) ^ j = 0 := by
    rw [sumResidual d u η v (fun j => (r : ℤ) ^ j) b]
    have hDigits (i : ι) : (∑ j ∈ range b, u i j * (r : ℤ) ^ j) = (ξ i : ℤ) :=
      digitSum ((hξ i).trans hb)
    simp only [hDigits, show (∑ j ∈ range b, v j * (r : ℤ) ^ j) = (n : ℤ) from digitSum hb]
    change A - η * (n : ℤ) = 0
    rw [hA]
    ring
  obtain ⟨T, hT0, hTb, hTstep, hTbound⟩ :=
    boundedSignedCarry hrInt b (show 0 ≤ 2 * H by positivity) z (fun j _ => hz j) hzZero
  have hbPos : 0 < b := by
    by_contra! h
    have hbZero : b = 0 := by omega
    simp [hbZero] at hb
    omega
  refine ⟨η, T, hη, hT0, hTb, hTbound, hTstep, ?_⟩
  intro k
  have hCarries : (∑ j ∈ range b, z j * B j k) =
      ∑ j ∈ range (b - 1), T (j + 1) * carryRelation r B j k := by
    calc
      _ = ∑ j ∈ range b, ((r : ℤ) * T (j + 1) - T j) * B j k := by
        apply sum_congr rfl
        intro j hj
        rw [hTstep j (mem_range.1 hj)]
      _ = ∑ j ∈ range b, T (j + 1) * carryRelation r B j k := by
        simpa only [carryRelation, hT0, hTb, zero_mul, add_zero, sub_zero] using
          carryWeight (r : ℤ) b T (fun j => B j k)
      _ = _ := by
        have hbPred : b - 1 + 1 = b := by omega
        conv_lhs => rw [← hbPred, sum_range_succ, hbPred, hTb, zero_mul, add_zero]
  have hRepresentation :
      (∑ i, d i * digitRelation r b ξ P B i k) + η * modulusRelation r b n B k =
        d k - ∑ j ∈ range b, z j * B j k := by
    rw [sumResidual d u η v (fun j => B j k) b]
    have hunit : (∑ i, d i * unitVector i k) = d k := by
      simp [unitVector, mul_ite]
    simp only [digitRelation, modulusRelation, u, v, mul_sub, sum_sub_distrib, ← sum_mul,
      show (∑ i, d i) = 0 from hs, zero_mul, sub_zero, hunit]
    ring
  change d k = (∑ i, d i * digitRelation r b ξ P B i k) +
    η * modulusRelation r b n B k +
      ∑ j ∈ range (b - 1), T (j + 1) * carryRelation r B j k
  rw [hRepresentation, ← hCarries]
  ring

/-- The digit relations generate every balanced displacement with the stated
bounded integer coefficients. -/
theorem digitRelationsDecompose [DecidableEq ι] {n r b : ℕ} [NeZero n]
    (hr : 2 ≤ r) (hb : n < r ^ b) (a : ι → ZMod n) (i₀ : ι)
    (P : ι → ℤ) (B : ℕ → ι → ℤ) (d : ι → ℤ) (hs : total d = 0)
    (hc : displacement a d = 0) :
    let ξ : ι → ℕ := fun i => (a i - a i₀).val
    let H : ℤ := ∑ i, |d i|
    ∃ (η : ℤ) (t : ℕ → ℤ), |η| ≤ H ∧ (∀ j < b - 1, |t j| ≤ 2 * H) ∧
      ∀ k, d k =
        (∑ i, d i * digitRelation r b ξ P B i k) + η * modulusRelation r b n B k +
          ∑ j ∈ range (b - 1), t j * carryRelation r B j k := by
  obtain ⟨η, T, hη, _, _, hBound, _, hRep⟩ :=
    digitRelationsDecomposeWithCarry hr hb a i₀ P B d hs hc
  exact ⟨η, (fun j => T (j + 1)), hη, (fun j hj => hBound _ (by omega)), hRep⟩

private def evaluate {R : Type*} [CommRing R] (a : ι → R) (d : ι → ℤ) : R :=
  ∑ i, (d i : R) * a i

private theorem evaluateSub {R : Type*} [CommRing R] (a : ι → R) (d e : ι → ℤ) :
    evaluate a (fun i => d i - e i) = evaluate a d - evaluate a e := by
  simp only [evaluate, Int.cast_sub, sub_mul, sum_sub_distrib]

private theorem evaluateScale {R : Type*} [CommRing R] (a : ι → R) (m : ℤ) (d : ι → ℤ) :
    evaluate a (fun i => m * d i) = (m : R) * evaluate a d := by
  simp only [evaluate, Int.cast_mul, mul_sum, mul_assoc]

private theorem evaluateUnit {R : Type*} [CommRing R] [DecidableEq ι] (a : ι → R) (i : ι) :
    evaluate a (unitVector i) = a i := by
  classical
  simp [evaluate, unitVector, apply_ite (Int.cast : ℤ → R), ite_mul]

private theorem evaluateDigits {R : Type*} [CommRing R] (a : ι → R)
    (r b x : ℕ) (B : ℕ → ι → ℤ) (w : ℕ → R) (hw : ∀ j < b, evaluate a (B j) = w j) :
    evaluate a (fun k => ∑ j ∈ range b, (digit r x j : ℤ) * B j k) =
      ∑ j ∈ range b, (digit r x j : R) * w j := by
  unfold evaluate
  simp only [Int.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  change evaluate a (fun k => (digit r x j : ℤ) * B j k) = _
  rw [evaluateScale, hw j (mem_range.1 hj), Int.cast_natCast]

private theorem evaluateOne (d : ι → ℤ) :
    evaluate (fun _ => (1 : ℤ)) d = total d := by simp [evaluate, total]

private theorem castDigitSum {R : Type*} [CommRing R] {r x b : ℕ} (hx : x < r ^ b) :
    (∑ j ∈ range b, (digit r x j : R) * (r : R) ^ j) = (x : R) := by
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow] using
    congrArg (fun m : ℤ => (m : R)) (digitSum hx)

/-- With the prescribed representative totals and displacements, all three
families of digit relations belong to the joint kernel. -/
theorem digitRelationsInKernel [DecidableEq ι] {n r b : ℕ} [NeZero n]
    (hb : n < r ^ b) (a : ι → ZMod n) (i₀ : ι)
    (P : ι → ℤ) (B : ℕ → ι → ℤ)
    (hP₁ : total P = 1) (hP₂ : displacement a P = a i₀)
    (hB₁ : ∀ j < b, total (B j) = 0) (hB₂ : ∀ j < b, displacement a (B j) = (r : ZMod n) ^ j) :
    let ξ : ι → ℕ := fun i => (a i - a i₀).val
    (∀ i, total (digitRelation r b ξ P B i) = 0 ∧
      displacement a (digitRelation r b ξ P B i) = 0) ∧
    (total (modulusRelation r b n B) = 0 ∧ displacement a (modulusRelation r b n B) = 0) ∧
    (∀ j < b - 1, total (carryRelation r B j) = 0 ∧ displacement a (carryRelation r B j) = 0) := by
  dsimp only
  let ξ (i : ι) := (a i - a i₀).val
  let ones : ι → ℤ := fun _ => 1
  have hOnes (x : ℕ) : evaluate ones (fun k => ∑ j ∈ range b, (digit r x j : ℤ) * B j k) = 0 := by
    rw [evaluateDigits ones r b x B (fun _ => (0 : ℤ)) (fun j hj => (evaluateOne _).trans (hB₁ j hj))]
    simp
  have hResidues (x : ℕ) (hx : x < r ^ b) :
      evaluate a (fun k => ∑ j ∈ range b, (digit r x j : ℤ) * B j k) = (x : ZMod n) := by
    rw [evaluateDigits a r b x B (fun j => (r : ZMod n) ^ j) hB₂]
    exact castDigitSum hx
  have hOneP : evaluate ones P = 1 := (evaluateOne P).trans hP₁
  have hEvalP : evaluate a P = a i₀ := hP₂
  have hEvalB (j : ℕ) (hj : j < b) : evaluate a (B j) = (r : ZMod n) ^ j := hB₂ j hj
  refine ⟨?_, ?_, ?_⟩
  · intro i
    constructor
    · rw [← evaluateOne]
      change evaluate ones (fun k =>
        unitVector i k - P k - ∑ j ∈ range b, (digit r (ξ i) j : ℤ) * B j k) = 0
      rw [evaluateSub, evaluateSub, evaluateUnit, hOneP, hOnes]
      simp [ones]
    · change evaluate a (fun k =>
        unitVector i k - P k - ∑ j ∈ range b, (digit r (ξ i) j : ℤ) * B j k) = 0
      have hξ : ξ i < r ^ b := (ZMod.val_lt (a i - a i₀)).trans hb
      rw [evaluateSub, evaluateSub, evaluateUnit, hEvalP, hResidues (ξ i) hξ]
      simp [ξ]
  · constructor
    · exact (evaluateOne _).symm.trans (hOnes n)
    · exact (hResidues n hb).trans (ZMod.natCast_self n)
  · intro j hj
    have hj₀ : j < b := by omega
    have hj₁ : j + 1 < b := by omega
    constructor
    · rw [← evaluateOne]
      change evaluate ones (fun k => (r : ℤ) * B j k - B (j + 1) k) = 0
      rw [evaluateSub, evaluateScale, evaluateOne, evaluateOne, hB₁ j hj₀, hB₁ (j + 1) hj₁]
      simp
    · change evaluate a (fun k => (r : ℤ) * B j k - B (j + 1) k) = 0
      rw [evaluateSub, evaluateScale, Int.cast_natCast, hEvalB j hj₀,
        hEvalB (j + 1) hj₁, pow_succ, mul_comm (r : ZMod n), sub_self]

end Coordinates

end Lax902677Proofs.DigitTrades
