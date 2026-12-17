import Lax902677Proofs.Core.CyclicFibres
import Lax902677Proofs.Core.ExactWeightGeometry
import Lax902677Proofs.HallPaigeGreedy
import Lax902677Proofs.WeightedGreedyIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! ## Exact Contraction -/

section

/-! The appendix's simultaneous correction of all zero-sum edge weights. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open HallPaige CyclicConvolution WeightedGreedy

variable {n : ℕ} [NeZero n]

noncomputable section

def partErrorEnergy (A : CyclicParts n) (u : Fin 3 → ZMod n → ℝ) (i : Fin 3) : ℝ :=
  ∑ x ∈ A i, (u i x)^2

def adjustmentEnergy (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) : ℝ :=
  ∑ i, partErrorEnergy A (exactError A w d) i

private theorem exactError_off_part (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) {i : Fin 3} {x : ZMod n}
    (hx : x ∉ A i) : exactError A w d i x = 0 := by simp [exactError, hx]

private theorem sum_error_all (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) (j : Fin 3) :
    (∑ y, exactError A w d j y) = ∑ y ∈ A j, exactError A w d j y :=
  (sum_subset (subset_univ _) (fun _ _ hy => exactError_off_part A w d hy)).symm

theorem centered_neighbour_term (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) (j k : Fin 3) (x : ZMod n) :
    let d := targetDegree n s
    centeredConvolution (exactError A w d j) (indicator (A k)) (-x) =
      (∑ y ∈ A j, if -x-y ∈ A k then exactError A w d j y else 0) - d*exactMean A w s d := by
  let d := targetDegree n s
  let u := exactError A w d
  have hTerms : convolution (u j) (indicator (A k)) (-x) =
      ∑ y ∈ A j, if -x-y ∈ A k then u j y else 0 := by
    unfold convolution
    refine (sum_subset (subset_univ (A j)) (fun y _ hy => ?_)).symm.trans ?_
    · rw [show u j y = 0 from exactError_off_part A w d hy, zero_mul]
    · exact sum_congr rfl (fun y _ => by unfold indicator; split_ifs <;> simp)
  change centeredConvolution (u j) (indicator (A k)) (-x) = _
  rw [centeredConvolution, hTerms, sum_indicator, hCard]
  have hMean : ∑ y, u j y = (s : ℝ)*exactMean A w s d :=
    (sum_error_all A w d j).trans (exactError_part_total A w hs hCard d j)
  rw [hMean]
  change _ = (∑ y ∈ A j, if -x-y ∈ A k then u j y else 0) - d*exactMean A w s d
  unfold d targetDegree
  ring

/-- In each other part the degree update uses a centred convolution. -/
theorem exactError_decrease (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ZMod n} (hx : x ∈ A i) :
    let d := targetDegree n s
    let u := exactError A w d
    let m := exactMean A w s d
    exactError A (decreaseWeights A w s d) d i x =
      (1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m) -
      (centeredConvolution (u j) (indicator (A k)) (-x) + centeredConvolution (u k) (indicator (A j)) (-x))/d := by
  let d := targetDegree n s
  let u := exactError A w d
  let m := exactMean A w s d
  let Nj := ∑ y ∈ A j, if -x-y ∈ A k then u j y else 0
  let Nk := ∑ y ∈ A k, if -x-y ∈ A j then u k y else 0
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < d := by dsimp [d,targetDegree]; positivity
  have hJ : centeredConvolution (u j) (indicator (A k)) (-x) = Nj - d*m :=
    centered_neighbour_term A w hs hCard j k x
  have hK : centeredConvolution (u k) (indicator (A j)) (-x) = Nk - d*m :=
    centered_neighbour_term A w hs hCard k j x
  change exactError A (decreaseWeights A w s d) d i x = _
  rw [exactError, if_pos hx, exactWeightedDegree_decrease A w s d hij hik hjk hx, hJ, hK]
  change exactWeightedDegree A w i x - ((zeroSumDegree A i x : ℝ)*(u i x-2*m)+Nj+Nk)/d-d =
    (1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m) - ((Nj-d*m)+(Nk-d*m))/d
  have hU : exactWeightedDegree A w i x - d = u i x := by simp [u, exactError,hx]
  rw [sub_right_comm (exactWeightedDegree A w i x), hU]
  field_simp [hd.ne']; ring

private theorem reflected_energy (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) (d : ℝ) (i : Fin 3) :
    (∑ x ∈ A i, (exactError A w d i x - 2*exactMean A w s d)^2) =
      partErrorEnergy A (exactError A w d) i := by
  let u := exactError A w d
  let m := exactMean A w s d
  have hPt (x : ZMod n) : (u i x-2*m)^2 = (u i x)^2 - (4*m)*u i x + 4*m^2 := by ring
  change (∑ x ∈ A i, (u i x - 2*m)^2) = _
  simp_rw [hPt, sum_add_distrib, sum_sub_distrib]
  rw [← mul_sum, exactError_part_total A w hs hCard, sum_const,nsmul_eq_mul,hCard]
  unfold partErrorEnergy
  ring

private theorem neighbour_energy_le (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) (i j k : Fin 3)
    {B : ℝ} (hFour : ∀ a ≠ 0, ‖𝓕 (fun x => (indicator (A k) x : ℂ)) a‖ ≤ B) :
    (∑ x ∈ A i, (centeredConvolution (exactError A w d j) (indicator (A k)) (-x))^2) ≤
      B^2*partErrorEnergy A (exactError A w d) j := by
  let f := centeredConvolution (exactError A w d j) (indicator (A k))
  calc
    _ ≤ ∑ x, (f (-x))^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ x, (f x)^2 := Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun _ => rfl)
    _ ≤ _ := by
      unfold partErrorEnergy
      have h := centered_convolution_energy_real (exactError A w d j) (indicator (A k)) hFour
      rw [← sum_subset (subset_univ (A j)) (f := fun x => (exactError A w d j x)^2)
        (fun x _ hx => by rw [exactError_off_part A w d hx]; norm_num)] at h
      exact h

private theorem scale_part_energy (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {B : ℝ}
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let d := targetDegree n s
    let u := exactError A w d
    partErrorEnergy A (exactError A (decreaseWeights A w s d) d) i ≤
      3*(B/d)^2*(partErrorEnergy A u i + partErrorEnergy A u j + partErrorEnergy A u k) := by
  let d := targetDegree n s
  let u := exactError A w d
  let m := exactMean A w s d
  let J (x : ZMod n) := centeredConvolution (u j) (indicator (A k)) (-x)
  let K (x : ZMod n) := centeredConvolution (u k) (indicator (A j)) (-x)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < d := by dsimp [d,targetDegree]; positivity
  let factor := (B/d)^2
  have hCoeff (x : ZMod n) (hx : x ∈ A i) : (1-(zeroSumDegree A i x : ℝ)/d)^2 ≤ factor := by
    have hRep : 1-(zeroSumDegree A i x : ℝ)/d = -(zeroSumDegree A i x-d)/d := by field_simp; ring
    rw [hRep]
    have hAbs : |-(zeroSumDegree A i x-d)/d| ≤ B/d := by
      rw [abs_div, abs_neg, abs_of_pos hd]
      exact div_le_div_of_nonneg_right (hDegree i x hx) hd.le
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hPt (x : ZMod n) (hx : x ∈ A i) : (exactError A (decreaseWeights A w s d) d i x)^2 ≤
      3*(factor*(u i x-2*m)^2 + (J x)^2/(d^2) + (K x)^2/(d^2)) := by
    rw [exactError_decrease A w hs hCard hij hik hjk hx]
    change ((1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m)-(J x+K x)/d)^2 ≤ _
    let a := (1-(zeroSumDegree A i x : ℝ)/d)*(u i x-2*m)
    let b := J x/d
    let c := K x/d
    rw [show (J x+K x)/d = b+c from add_div _ _ _]
    have hMain : (a-(b+c))^2 ≤ 3*(a^2+b^2+c^2) := by
      nlinarith [sq_nonneg (a+b), sq_nonneg (a+c), sq_nonneg (b-c)]
    refine hMain.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [show a^2 = (1-(zeroSumDegree A i x : ℝ)/d)^2*(u i x-2*m)^2 from mul_pow _ _ _,
      show b^2 = (J x)^2/(d^2) from div_pow _ _ _, show c^2 = (K x)^2/(d^2) from div_pow _ _ _]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hCoeff x hx) (sq_nonneg _)) le_rfl) le_rfl
  have hJ : (∑ x ∈ A i, (J x)^2/(d^2)) ≤ factor*partErrorEnergy A u j := by
    rw [← sum_div, show factor*partErrorEnergy A u j = (B^2*partErrorEnergy A u j)/(d^2) by
      dsimp only [factor]; rw [div_pow]; ring]
    exact div_le_div_of_nonneg_right (neighbour_energy_le A w d i j k (hFour k)) (sq_nonneg _)
  have hK : (∑ x ∈ A i, (K x)^2/(d^2)) ≤ factor*partErrorEnergy A u k := by
    rw [← sum_div, show factor*partErrorEnergy A u k = (B^2*partErrorEnergy A u k)/(d^2) by
      dsimp only [factor]; rw [div_pow]; ring]
    exact div_le_div_of_nonneg_right (neighbour_energy_le A w d i k j (hFour j)) (sq_nonneg _)
  change partErrorEnergy A (exactError A (decreaseWeights A w s d) d) i ≤ _
  calc
    _ ≤ ∑ x ∈ A i, 3*(factor*(u i x-2*m)^2 + (J x)^2/(d^2) + (K x)^2/(d^2)) := sum_le_sum hPt
    _ = 3*(factor * (∑ x ∈ A i, (u i x-2*m)^2) + (∑ x ∈ A i, (J x)^2/(d^2)) +
      ∑ x ∈ A i, (K x)^2/(d^2)) := by rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum]
    _ ≤ 3*(factor*partErrorEnergy A u i + factor*partErrorEnergy A u j + factor*partErrorEnergy A u k) := by
      rw [reflected_energy A w hs hCard d i]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hJ) hK) (by norm_num)
    _ = _ := by dsimp only [factor]; ring

/-- A simultaneous update contracts the squared weighted degree error by at
most `9*(B/d)^2` when the degree and Fourier errors are bounded by `B`. -/
theorem adjustmentEnergy_decrease (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {B : ℝ}
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B) :
    let d := targetDegree n s
    adjustmentEnergy A (decreaseWeights A w s d) d ≤ (9*(B/d)^2)*adjustmentEnergy A w d := by
  let d := targetDegree n s
  let u := exactError A w d
  let factor := (B/d)^2
  have part (i : Fin 3) : partErrorEnergy A (exactError A (decreaseWeights A w s d) d) i ≤
      3*factor*adjustmentEnergy A w d := by
    have hP := scale_part_energy A w hs hCard hDegree hFour (i := i) (j := i+1) (k := i+2)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    have hSum : partErrorEnergy A u i + partErrorEnergy A u (i+1) + partErrorEnergy A u (i+2) =
        adjustmentEnergy A w d := by
      unfold adjustmentEnergy
      rw [Fin.sum_univ_three]
      fin_cases i
      · rfl
      · change partErrorEnergy A u 1 + partErrorEnergy A u 2 + partErrorEnergy A u 0 =
          partErrorEnergy A u 0 + partErrorEnergy A u 1 + partErrorEnergy A u 2
        ring
      · change partErrorEnergy A u 2 + partErrorEnergy A u 0 + partErrorEnergy A u 1 =
          partErrorEnergy A u 0 + partErrorEnergy A u 1 + partErrorEnergy A u 2
        ring
    exact hP.trans_eq (congrArg (fun z => 3*factor*z) hSum)
  change adjustmentEnergy A (decreaseWeights A w s d) d ≤ _
  unfold adjustmentEnergy at ⊢
  calc
    _ ≤ ∑ _i : Fin 3, (3*factor*adjustmentEnergy A w d) := sum_le_sum (fun i _ => part i)
    _ = _ := by simp [Fin.sum_univ_three, adjustmentEnergy, factor]; ring

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Weight Stability -/

section

/-! Pointwise control of the simultaneous weight adjustments in the compact appendix. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open HallPaige WeightedGreedy

variable {n : ℕ} [NeZero n]

noncomputable section

theorem exactMean_abs_le (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) (d U : ℝ)
    (hU : ∀ i x, x ∈ A i → |exactError A w d i x| ≤ U) : |exactMean A w s d| ≤ U := by
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ hsR
  rw [← abs_of_pos hsR, ← abs_mul, ← exactError_part_total A w hs hCard d 0]
  calc
    _ ≤ ∑ x ∈ A 0, |exactError A w d 0 x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ A 0, U := sum_le_sum (hU 0)
    _ = _ := by rw [sum_const, nsmul_eq_mul, hCard, abs_of_pos hsR]

theorem decreaseWeights_abs_change (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {d : ℝ} (hd : 0 < d) {U : ℝ}
    (hU : ∀ i x, x ∈ A i → |exactError A w d i x| ≤ U)
    {e : CyclicEdge n} (he : e ∈ zeroSumEdges A) : |decreaseWeights A w s d e - w e| ≤ 5*U/d := by
  have hMean := exactMean_abs_le A w hs hCard d U hU
  have hSum : |∑ i, exactError A w d i (e i)| ≤ 3*U := by
    calc
      _ ≤ ∑ i, |exactError A w d i (e i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, U := sum_le_sum (fun i _ => hU i _ ((mem_filter.1 he).2.2 i))
      _ = _ := by simp
  unfold decreaseWeights
  rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ |∑ i, exactError A w d i (e i)| + |2*exactMean A w s d| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (∑ i, exactError A w d i (e i)) (-(2*exactMean A w s d))
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]; linarith

theorem exactError_decrease_abs (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {d : ℝ} (hd : 0 < d) {U : ℝ} (hU0 : 0 ≤ U)
    (hDegree : ∀ i x, x ∈ A i → (zeroSumDegree A i x : ℝ) ≤ 2*d)
    (hU : ∀ i x, x ∈ A i → |exactError A w d i x| ≤ U)
    (i : Fin 3) (x : ZMod n) (hx : x ∈ A i) :
    |exactError A (decreaseWeights A w s d) d i x| ≤ 11*U := by
  let E := (zeroSumEdges A).filter (fun e => e i = x)
  have hDiff : exactError A (decreaseWeights A w s d) d i x - exactError A w d i x =
      ∑ e ∈ E, (decreaseWeights A w s d e - w e) := by
    simp only [exactError, hx, ite_true, sub_sub_sub_cancel_right, exactWeightedDegree, sum_sub_distrib, E]
  have hAbs : |∑ e ∈ E, (decreaseWeights A w s d e - w e)| ≤ 10*U := by
    calc
      _ ≤ ∑ e ∈ E, |decreaseWeights A w s d e - w e| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ E, 5*U/d := sum_le_sum (fun _ he =>
        decreaseWeights_abs_change A w hs hCard hd hU (mem_filter.1 he).1)
      _ = (E.card : ℝ)*(5*U/d) := by simp
      _ ≤ (2*d)*(5*U/d) := mul_le_mul_of_nonneg_right (hDegree i x hx) (by positivity)
      _ = _ := by field_simp [hd.ne']; ring
  calc
    _ = |(∑ e ∈ E, (decreaseWeights A w s d e - w e)) + exactError A w d i x| := by rw [← hDiff, sub_add_cancel]
    _ ≤ |∑ e ∈ E, (decreaseWeights A w s d e - w e)| + |exactError A w d i x| := abs_add_le _ _
    _ ≤ _ := by linarith [hU i x hx]

def adjustWeights (A : CyclicParts n) (s : ℕ) (d : ℝ) : ℕ → CyclicEdge n → ℝ
  | 0 => fun _ => 1
  | k+1 => decreaseWeights A (adjustWeights A s d k) s d

theorem adjustWeights_stability (A : CyclicParts n) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hBd : B ≤ d)
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-d| ≤ B) (k : ℕ) :
    (∀ i x, x ∈ A i → |exactError A (adjustWeights A s d k) d i x| ≤ 11^k*B) ∧
    (∀ e ∈ zeroSumEdges A, |adjustWeights A s d k e - 1| ≤ 11^k*B/d) := by
  have hDegreeUpper (i : Fin 3) (x : ZMod n) (hx : x ∈ A i) : (zeroSumDegree A i x : ℝ) ≤ 2*d := by
    have h := (le_abs_self _).trans (hDegree i x hx)
    linarith
  induction k with
  | zero =>
    refine ⟨fun i x hx => ?_, fun e he => ?_⟩
    · simpa only [adjustWeights, pow_zero, one_mul, exactError, if_pos hx, exactWeightedDegree_const_one] using hDegree i x hx
    · simp only [adjustWeights, sub_self, abs_zero]
      positivity
  | succ k ih =>
    let w := adjustWeights A s d k
    let U := (11 : ℝ)^k*B
    have hU : 0 ≤ U := by dsimp [U]; positivity
    refine ⟨fun i x hx => ?_, fun e he => ?_⟩
    · have h := exactError_decrease_abs A w hs hCard hd hU hDegreeUpper ih.1 i x hx
      simpa only [adjustWeights, pow_succ, U, w, mul_assoc, mul_left_comm] using h
    · have hStep := decreaseWeights_abs_change A w hs hCard hd ih.1 he
      have hOld := ih.2 e he
      change |decreaseWeights A w s d e - 1| ≤ _
      rw [show decreaseWeights A w s d e - 1 = (decreaseWeights A w s d e - w e) + (w e - 1) by ring]
      refine (abs_add_le _ _).trans ((add_le_add hStep hOld).trans ?_)
      rw [pow_succ]
      change 5*U/d + U/d ≤ ((11 : ℝ)^k*11*B)/d
      have hUdiv : 0 ≤ U/d := by positivity
      have hEq : ((11 : ℝ)^k*11*B)/d = 11*(U/d) := by dsimp [U]; ring
      rw [hEq, mul_div_assoc]
      linarith

theorem adjustWeights_energy (A : CyclicParts n) {s : ℕ} (hs : 0 < s) (hCard : ∀ i, (A i).card = s)
    {B : ℝ} (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B) (k : ℕ) :
    let d := targetDegree n s
    adjustmentEnergy A (adjustWeights A s d k) d ≤ (9*(B/d)^2)^k*(3*(s : ℝ)*B^2) := by
  let d := targetDegree n s
  let q := 9*(B/d)^2
  change adjustmentEnergy A (adjustWeights A s d k) d ≤ q^k*(3*(s : ℝ)*B^2)
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, adjustWeights, adjustmentEnergy, partErrorEnergy]
    calc
      _ ≤ ∑ i : Fin 3, ∑ _x ∈ A i, B^2 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro x hx
        rw [exactError, if_pos hx, exactWeightedDegree_const_one]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hDegree i x hx) 2
      _ = _ := by simp [hCard]; ring
  | succ k ih =>
    rw [adjustWeights]
    have hStep := adjustmentEnergy_decrease A (adjustWeights A s d k) hs hCard hDegree hFour
    exact hStep.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by rw [pow_succ]; ring))

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Approximate -/

section

/-! A near-perfect zero-sum matching after the appendix's weight adjustment. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open HallPaige WeightedGreedy

variable {n : ℕ} [NeZero n]

noncomputable section

def cyclicWeightedState (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) : State (ZMod n) where
  parts := A
  weight e := if e ∈ zeroSumEdges A then w e else 0
  weight_nonneg e := by
    split_ifs with he
    · exact hNonnegative e he
    · exact le_rfl
  support e he := by
    split_ifs at he with h
    · exact (mem_filter.1 h).2.2
    · exact (lt_irrefl 0 he).elim

private theorem cyclicWeightedState_sum (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (P : CyclicEdge n → Prop) [DecidablePred P] :
    (∑ e, if P e then (cyclicWeightedState A w hNonnegative).weight e else 0) =
      ∑ e ∈ (zeroSumEdges A).filter P, w e := by
  let Z := zeroSumEdges A
  have hZ : (univ : Finset (CyclicEdge n)).filter (· ∈ Z) = Z := by ext; simp
  rw [sum_filter]
  change _ = ∑ e ∈ Z, if P e then w e else 0
  rw [← hZ, sum_filter]
  apply sum_congr rfl
  intro e _
  change (if P e then (if e ∈ Z then w e else 0) else 0) = _
  by_cases he : e ∈ Z <;> by_cases hp : P e <;> simp [he,hp]

theorem cyclicWeightedState_degree (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (i : Fin 3) (x : ZMod n) :
    (cyclicWeightedState A w hNonnegative).degree (i,x) = exactWeightedDegree A w i x :=
  cyclicWeightedState_sum A w hNonnegative _

theorem cyclicWeightedState_error (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (d : ℝ) :
    (cyclicWeightedState A w hNonnegative).error d = adjustmentEnergy A w d := by
  unfold State.error State.vertices adjustmentEnergy partErrorEnergy
  rw [sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have hF : (univ : Finset (ZMod n)).filter (fun x => x ∈ (cyclicWeightedState A w hNonnegative).parts i) = A i := by
    ext x
    change x ∈ (univ : Finset (ZMod n)).filter (fun x => x ∈ A i) ↔ x ∈ A i
    simp only [mem_filter, mem_univ, true_and]
  rw [hF]
  exact sum_congr rfl (fun x hx => by rw [cyclicWeightedState_degree, exactError, if_pos hx])

theorem cyclicWeightedState_codegree_le_two (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (hUpper : ∀ e ∈ zeroSumEdges A, w e ≤ 2)
    (x y : Vertex (ZMod n)) (hxy : x.1 ≠ y.1) : (cyclicWeightedState A w hNonnegative).codegree x y ≤ 2 := by
  let P (e : CyclicEdge n) := e x.1 = x.2 ∧ e y.1 = y.2
  let E := (zeroSumEdges A).filter P
  have hCard : E.card ≤ 1 := by
    apply card_le_one.2
    intro e he f hf
    obtain ⟨heEdge,he₁,he₂⟩ := mem_filter.1 he
    obtain ⟨hfEdge,hf₁,hf₂⟩ := mem_filter.1 hf
    exact zeroSum_linear (mem_filter.1 heEdge).2.1 (mem_filter.1 hfEdge).2.1 hxy
      (he₁.trans hf₁.symm) (he₂.trans hf₂.symm)
  change (∑ e, if P e then (cyclicWeightedState A w hNonnegative).weight e else 0) ≤ 2
  rw [cyclicWeightedState_sum A w hNonnegative P]
  calc
    _ ≤ ∑ _e ∈ E, (2 : ℝ) := sum_le_sum (fun _ he => hUpper _ (mem_filter.1 he).1)
    _ = (E.card : ℝ)*2 := by simp
    _ ≤ _ := by norm_cast; omega

theorem adjusted_near_perfect_matching (A : CyclicParts n) {s cutoff : ℕ}
    (hCut : 0 < cutoff) (hCS : cutoff ≤ s) (hCard : ∀ i, (A i).card = s) {B : ℝ}
    (hB : 0 ≤ B) (hBd : B ≤ targetDegree n s)
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B)
    (rounds : ℕ) (hSmall : (11 : ℝ)^rounds*B/targetDegree n s ≤ 1/2)
    (hEnergy : (9*(B/targetDegree n s)^2)^rounds*(3*(s : ℝ)*B^2) ≤ 1)
    (hCutoff : ((s : ℝ)/(cutoff : ℝ))^13*(1/((s : ℝ)*(targetDegree n s)^2)+200/targetDegree n s) ≤ 1/2) :
    ∃ M : Finset (CyclicEdge n), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
      ∀ i, (A i \ covered M i).card = cutoff := by
  let d := targetDegree n s
  let w := adjustWeights A s d rounds
  have hs : 0 < s := hCut.trans_le hCS
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < d := by dsimp [d,targetDegree]; positivity
  have hSN : s ≤ n := by
    have h := card_le_card (subset_univ (A 0))
    rw [hCard, card_univ, ZMod.card] at h
    exact h
  have hNear (e : CyclicEdge n) (he : e ∈ zeroSumEdges A) : |w e - 1| ≤ 1/2 :=
    ((adjustWeights_stability A hs hCard hd hB hBd hDegree rounds).2 e he).trans hSmall
  have hLower : ∀ e ∈ zeroSumEdges A, 0 ≤ w e := fun e he => by linarith [(abs_le.1 (hNear e he)).1]
  have hUpper : ∀ e ∈ zeroSumEdges A, w e ≤ 2 := fun e he => by linarith [(abs_le.1 (hNear e he)).2]
  let S := cyclicWeightedState A w hLower
  have hS : S.error d ≤ 1 := by
    rw [cyclicWeightedState_error]
    exact (adjustWeights_energy A hs hCard hDegree hFour rounds).trans hEnergy
  have hInit : ((s : ℝ)/(cutoff : ℝ))^13*(S.error d/((s : ℝ)*d^2)+100*2/d) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hS (by positivity)) le_rfl)
      (by positivity)).trans (by simpa only [show (100 : ℝ)*2 = 200 by norm_num] using hCutoff)
  obtain ⟨M, hM, hCM⟩ := S.greedy_to_cutoff_normalized hCut hCS hSN hCard (by norm_num : (1 : ℝ) ≤ 2)
    (cyclicWeightedState_codegree_le_two A w hLower hUpper) hInit
  have hEdge (e : CyclicEdge n) (he : e ∈ M) : e ∈ zeroSumEdges A := by
    have h := hM.positive e he
    change 0 < (if e ∈ zeroSumEdges A then w e else 0) at h
    split_ifs at h with hZ
    · exact hZ
    · exact (lt_irrefl 0 h).elim
  have hMatch : Matching M := ⟨fun e he => (mem_filter.1 (hEdge e he)).2.1, hM.distinct⟩
  have hSubset (i : Fin 3) : covered M i ⊆ A i := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 (hEdge e he)).2.2 i
  refine ⟨M, hMatch, hSubset, fun i => ?_⟩
  have hcard := card_sdiff_add_card_eq_card (hSubset i)
  rw [hMatch.card_covered i, hCard i, hCM] at hcard
  omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Scales -/

section

/-! The literal `n^0.99` greedy cutoff in the compact appendix. -/

open Filter Finset
open scoped Topology BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open HallPaige WeightedGreedy

noncomputable section

def denseExactApproxCutoff (n : ℕ) : ℕ := ⌊(n : ℝ)^(99/100 : ℝ)⌋₊

private theorem eventually_decay_le (C : ℝ) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, C*N^(-p) ≤ ε := by
  have h : Tendsto (fun N : ℝ => C*N^(-p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul C
  exact (h.eventually (gt_mem_nhds hε)).mono (fun _ hN => hN.le)

private theorem scaled_square {N : ℝ} (hN : 0 ≤ N) (a k : ℝ) :
    (k*N^a)^2 = k^2*N^(2*a) := by
  rw [mul_pow, ← Real.rpow_natCast (N^a) (2 : ℕ), ← Real.rpow_mul hN]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 1100000 in
theorem eventually_exact_approx_scales {b C : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∃ rounds : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (n : ℝ)^(1-b)/2 ≤ s → s ≤ n →
      let B := C*(n : ℝ)^(1-25*b)
      let d := targetDegree n s
      let cut := denseExactApproxCutoff n
      0 < cut ∧ cut ≤ s ∧ B ≤ d ∧ (11 : ℝ)^rounds*B/d ≤ 1/2 ∧
      (9*(B/d)^2)^rounds*(3*(s : ℝ)*B^2) ≤ 1 ∧
      ((s : ℝ)/(cut : ℝ))^13*(1/((s : ℝ)*d^2)+200/d) ≤ 1/2 := by
  obtain ⟨rounds, hRounds⟩ := exists_nat_gt (3/(46*b))
  have hpEnergy : 0 < 46*b*(rounds : ℝ)-3 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 46*b)).1 hRounds
    linarith
  have hGap : 0 < 1/100-b := by linarith
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hGapPow : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ)^(1/100-b) :=
    ((tendsto_rpow_atTop hGap).comp hN).eventually (eventually_ge_atTop 2)
  have hCutPow : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ)^(99/100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (99/100 : ℝ))).comp hN).eventually (eventually_ge_atTop 4)
  refine ⟨rounds, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGapPow, hCutPow,
      hN.eventually (eventually_decay_le ((11 : ℝ)^rounds*(4*C)) (show 0 < 23*b by positivity) (by norm_num : (0 : ℝ) < 1/2)),
      hN.eventually (eventually_decay_le ((144*C^2)^rounds*(3*C^2)) hpEnergy (by norm_num : (0 : ℝ) < 1)),
      hN.eventually (eventually_decay_le ((2 : ℝ)^13*804) (by norm_num : 0 < (86/100 : ℝ)) (by norm_num : (0 : ℝ) < 1/2))]
    with n hn hGapLarge hCutLarge hDecaySmall hDecayEnergy hDecayGreedy s hs hSN
  let N : ℝ := n
  let S : ℝ := s
  let B := C*N^(1-25*b)
  let d := targetDegree n s
  let T := denseExactApproxCutoff n
  have hnOne : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hnPos : 0 < N := by linarith
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hDpos : 0 < d := by dsimp only [d,targetDegree]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hD : N^(1-2*b)/4 ≤ d := by
    calc
      _ = (N^(1-b)/2)^2/N := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnPos.le]
        rw [show (1-b)*(2 : ℕ) = (1-2*b)+1 by push_cast; ring, Real.rpow_add hnPos, Real.rpow_one]
        field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) hnPos.le
  have hCutLow : N^(99/100 : ℝ)/2 ≤ (T : ℝ) := by
    have h := Nat.lt_floor_add_one (N^(99/100 : ℝ))
    change N^(99/100 : ℝ) < (T : ℝ)+1 at h
    linarith
  have hTpos : 0 < (T : ℝ) := by linarith
  have hTle : T ≤ s := by
    have hPow : N^(99/100 : ℝ) ≤ N^(1-b)/2 := by
      have hh := mul_le_mul_of_nonneg_left hGapLarge (show 0 ≤ N^(99/100 : ℝ) by positivity)
      change N^(99/100 : ℝ)*2 ≤ N^(99/100 : ℝ)*N^(1/100-b) at hh
      rw [← Real.rpow_add hnPos, show (99/100 : ℝ)+(1/100-b) = 1-b by ring] at hh
      linarith
    have h := (Nat.floor_le (show 0 ≤ N^(99/100 : ℝ) by positivity)).trans (hPow.trans hs)
    exact_mod_cast h
  have hdLarge : N^(99/100 : ℝ)/4 ≤ d := by
    have h := Real.rpow_le_rpow_of_exponent_le hnOne (show (99/100 : ℝ) ≤ 1-2*b by linarith)
    exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)).trans hD
  have hdOne : 1 ≤ d := by linarith
  have hRatio : B/d ≤ 4*C*N^(-23*b) := by
    apply (div_le_iff₀ hDpos).2
    have hEq : (4*C*N^(-23*b))*(N^(1-2*b)/4) = B := by
      calc
        _ = C*(N^(-23*b)*N^(1-2*b)) := by ring
        _ = _ := by rw [← Real.rpow_add hnPos]; congr 2; ring
    exact hEq.symm.trans_le (mul_le_mul_of_nonneg_left hD (by positivity))
  have hSmall : (11 : ℝ)^rounds*B/d ≤ 1/2 := by
    rw [mul_div_assoc]
    have hh := mul_le_mul_of_nonneg_left hRatio (show 0 ≤ (11 : ℝ)^rounds by positivity)
    have hRhs : (11 : ℝ)^rounds * (4*C*N^(-23*b)) =
        (11 : ℝ)^rounds * (4*C) * N^(-(23*b)) := by
      rw [← mul_assoc, neg_mul]
    exact (hh.trans_eq hRhs).trans hDecaySmall
  have hBd : B ≤ d := (div_le_one hDpos).1 <| by
    have hPow : 1 ≤ (11 : ℝ)^rounds := one_le_pow₀ (by norm_num)
    have hh := mul_le_mul_of_nonneg_right hPow (div_nonneg hB0 hDpos.le)
    rw [one_mul, ← mul_div_assoc] at hh
    linarith
  have hContract : (9*(B/d)^2)^rounds ≤ (144*C^2)^rounds*N^(-46*b*(rounds : ℝ)) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 9*(B/d)^2 by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio 2) (show (0 : ℝ) ≤ 9 by norm_num)) rounds
    refine hh.trans_eq ?_
    have hPow : (N^(2*(-23*b)))^rounds = N^(-46*b*(rounds : ℝ)) := by
      rw [← Real.rpow_natCast (N^(2*(-23*b))) rounds, ← Real.rpow_mul hnPos.le]
      congr 1
      ring
    rw [scaled_square hnPos.le, ← mul_assoc, mul_pow, hPow]
    have hFactor : 9*(4*C)^2 = 144*C^2 := by ring
    rw [hFactor]
  have hBUpper : B ≤ C*N := by
    simpa only [B, Real.rpow_one] using
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hnOne (by linarith : 1-25*b ≤ 1)) hC
  have hEnergyBound : (9*(B/d)^2)^rounds*(3*S*B^2) ≤ 1 := by
    have hInit : 3*S*B^2 ≤ 3*N*(C*N)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp only [S,N]; exact_mod_cast hSN) (by norm_num))
        (pow_le_pow_left₀ hB0 hBUpper 2) (sq_nonneg _) (by positivity)
    calc
      _ ≤ ((144*C^2)^rounds*N^(-46*b*(rounds : ℝ)))*(3*N*(C*N)^2) :=
        mul_le_mul hContract hInit (by positivity) (by positivity)
      _ = (144*C^2)^rounds*(3*C^2)*(N^(-46*b*(rounds : ℝ))*N^(3:ℝ)) := by
        rw [show (3*N*(C*N)^2) = (3*C^2)*N^(3 : ℕ) by ring,
          ← Real.rpow_natCast N (3 : ℕ)]
        norm_num <;> ring
      _ = (144*C^2)^rounds*(3*C^2)*N^(-(46*b*(rounds : ℝ)-3)) := by
        rw [← Real.rpow_add hnPos]
        congr 2
        ring
      _ ≤ _ := hDecayEnergy
  have hGranularity : S/(T : ℝ) ≤ 2*N^(1/100 : ℝ) := by
    apply (div_le_iff₀ hTpos).2
    have h0 : S ≤ N := by dsimp only [S,N]; exact_mod_cast hSN
    have hFactor : 2*N^(1/100 : ℝ)*(N^(99/100 : ℝ)/2) = N := by
      calc
        _ = N^(1/100 : ℝ)*N^(99/100 : ℝ) := by ring
        _ = _ := by rw [← Real.rpow_add hnPos, show ((1/100 : ℝ)+(99/100 : ℝ)) = 1 by norm_num, Real.rpow_one]
    exact (h0.trans_eq hFactor.symm).trans (mul_le_mul_of_nonneg_left hCutLow (by positivity))
  have hSOne : 1 ≤ S := by
    have ht : 1 ≤ T := by exact_mod_cast hTpos
    dsimp only [S]
    exact_mod_cast ht.trans hTle
  have hSmallTerms : 1/(S*d^2)+200/d ≤ 804*N^(-(99/100 : ℝ)) := by
    have hh : d ≤ S*d^2 := by
      calc
        d ≤ d*d := by nth_rw 1 [← one_mul d]; exact mul_le_mul_of_nonneg_right hdOne hDpos.le
        _ ≤ S*d^2 := by rw [← pow_two]; nth_rw 1 [← one_mul (d^2)]; exact mul_le_mul_of_nonneg_right hSOne (sq_nonneg _)
    calc
      _ ≤ 1/d+200/d := add_le_add
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hDpos hh) le_rfl
      _ = 201/d := by ring
      _ ≤ 201/(N^(99/100 : ℝ)/4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hdLarge
      _ = 804/N^(99/100 : ℝ) := by ring
      _ = 804*N^(-(99/100 : ℝ)) := by rw [Real.rpow_neg hnPos.le, div_eq_mul_inv]
  have hEnd : (S/(T : ℝ))^13*(1/(S*d^2)+200/d) ≤ 1/2 := by
    calc
      _ ≤ (2*N^(1/100 : ℝ))^13*(804*N^(-(99/100 : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hGranularity 13) hSmallTerms (by positivity) (by positivity)
      _ = (2 : ℝ)^13*804*(N^(13/100 : ℝ)*N^(-(99/100 : ℝ))) := by
        have hPow : (N^(1/100 : ℝ))^13 = N^(13/100 : ℝ) := by
          rw [← Real.rpow_natCast (N^(1/100 : ℝ)) (13 : ℕ), ← Real.rpow_mul hnPos.le]
          norm_num
        rw [mul_pow, hPow]
        ring
      _ = (2 : ℝ)^13*804*N^(-(86/100 : ℝ)) := by
        rw [← Real.rpow_add hnPos]
        norm_num
      _ ≤ _ := hDecayGreedy
  exact ⟨show 0 < T from by exact_mod_cast hTpos, hTle, hBd, hSmall, hEnergyBound, hEnd⟩

/-- Matching after arbitrary changes, given the appendix's two deterministic
degree and Fourier bounds on the changed instance. -/
theorem eventually_exact_approx {b C : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A : CyclicParts n) {s : ℕ},
      (∀ i, (A i).card = s) → (n : ℝ)^(1-b)/2 ≤ s →
      (∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ C*(n : ℝ)^(1-25*b)) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ C*(n : ℝ)^(1-25*b)) →
      ∃ M : Finset (CyclicEdge n), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
        ∀ i, (A i \ covered M i).card = denseExactApproxCutoff n := by
  obtain ⟨rounds,hScale⟩ := eventually_exact_approx_scales hb hbMax hC
  filter_upwards [hScale] with n hScale
  intro hn A s hCard hs hDeg hFour
  have hSN : s ≤ n := by
    have h := card_le_card (subset_univ (A 0))
    rw [hCard, card_univ, ZMod.card] at h
    exact h
  obtain ⟨hCut,hCS,hBd,hSmall,hEnergy,hCutoff⟩ := hScale s hs hSN
  exact adjusted_near_perfect_matching A hCut hCS hCard (by positivity) hBd hDeg hFour rounds hSmall hEnergy hCutoff

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Reserve -/

section

/-! Cover the greedy remainder with pairs from the separate reserve. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {n : ℕ} [NeZero n]

noncomputable section

def pairsFor (R : CyclicParts n) (j k : Fin 3) (a : ZMod n) : Finset (ZMod n) :=
  (R j).filter (fun y => -a-y ∈ R k)

theorem fan_of_reserve_pairs (R : CyclicParts n) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : ZMod n) :
    ∃ C : Finset (CyclicEdge n), CompletionFan C R i a ∧ C.card = (pairsFor R j k a).card := by
  let A : CyclicParts n := fun l => if l = i then {a} else R l
  let C := (zeroSumEdges A).filter (fun e => e i = a)
  have ha : a ∈ A i := by simp [A]
  have hCard := sum_exact_neighbours A hij hik hjk ha (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, ← sum_filter] at hCard
  have hA (l : Fin 3) (hl : l ≠ i) : A l = R l := if_neg hl
  rw [hA j hij.symm, hA k hik.symm] at hCard
  have hCast : (C.card : ℝ) = ((pairsFor R j k a).card : ℝ) := by
    change (((zeroSumEdges A).filter (fun e => e i = a)).card : ℝ) =
      ((R j).filter (fun y => -a-y ∈ R k)).card
    simpa only [sum_const, nsmul_eq_mul, mul_one] using hCard
  refine ⟨C, ⟨?_, ?_⟩, by exact_mod_cast hCast⟩
  · intro e he
    obtain ⟨hZ, hi⟩ := mem_filter.1 he
    obtain ⟨hSum,hPart⟩ := (mem_filter.1 hZ).2
    exact ⟨hi, hSum, fun l hl => hA l hl ▸ hPart l⟩
  · intro l hl e he f hf hEq
    obtain ⟨heZ, heI⟩ := mem_filter.1 he
    obtain ⟨hfZ, hfI⟩ := mem_filter.1 hf
    exact zeroSum_linear (mem_filter.1 heZ).2.1 (mem_filter.1 hfZ).2.1 hl.symm (heI.trans hfI.symm) hEq

/-- The reserve column of the compact appendix may be any collection of fans
centred at the finitely many vertices left by the preliminary matching. -/
theorem finish_with_pair_reserve {A Abs R : CyclicParts n} {M : Finset (CyclicEdge n)} {L : ℕ}
    (hA : BalancedZero A) (hAbsSub : ∀ i, Abs i ⊆ A i)
    (hRSub : ∀ i, R i ⊆ A i \ Abs i)
    (hAbsorbs : ∀ S : CyclicParts n, BalancedZero S → (∀ i, S i ⊆ R i) →
      PerfectZeroSumMatching (fun i => Abs i ∪ S i))
    (hM : Matching M) (hMSub : ∀ i, covered M i ⊆ (A i \ Abs i) \ R i)
    (hMissed : ∀ i, (((A i \ Abs i) \ R i) \ covered M i).card ≤ L)
    (hFans : ∀ i a, a ∈ (A i \ Abs i) \ R i → ∃ C : Finset (CyclicEdge n),
      CompletionFan C R i a ∧ 6*L < C.card) : PerfectZeroSumMatching A := by
  classical
  let B : CyclicParts n := fun i => (A i \ Abs i) \ covered M i
  let T := taggedVertices (fun i => B i \ R i)
  have hAbs : BalancedZero Abs := by
    have h : PerfectZeroSumMatching Abs := by
      simpa using hAbsorbs (fun _ => ∅) ⟨fun _ => rfl, by simp⟩ (fun _ => empty_subset _)
    obtain ⟨M',hM',rfl⟩ := exists_matching_of_perfect h
    exact hM'.balanced
  have hMSub' (i) : covered M i ⊆ A i \ Abs i := (hMSub i).trans sdiff_subset
  have hB := balanced_difference (balanced_difference hA hAbs hAbsSub) hM.balanced hMSub'
  have hRB (i) : R i ⊆ B i := by
    intro x hx
    exact mem_sdiff.2 ⟨hRSub i hx, fun hm => (mem_sdiff.1 (hMSub i hm)).2 hx⟩
  have hSets (i) : B i \ R i = ((A i \ Abs i) \ R i) \ covered M i := by
    ext x
    simp only [B, mem_sdiff]
    tauto
  have hT : T.card ≤ 3*L := by
    rw [card_taggedVertices,tripleSize]
    have h := sum_le_sum (fun i (_ : i ∈ univ) => show (B i \ R i).card ≤ L by rw [hSets i]; exact hMissed i)
    simpa using h
  have hTargets (v : Fin 3 × ZMod n) (hv : v ∈ T) : v.2 ∈ B v.1 :=
    (mem_sdiff.1 ((mem_taggedVertices _ _ _).1 hv)).1
  have hFanB (v : Fin 3 × ZMod n) (hv : v ∈ T) :
      ∃ C : Finset (CyclicEdge n), CompletionFan C B v.1 v.2 ∧ 2*T.card < C.card := by
    have hv' := (mem_taggedVertices _ _ _).1 hv
    rw [hSets v.1] at hv'
    obtain ⟨C,hFan,hSize⟩ := hFans v.1 v.2 (mem_sdiff.1 hv').1
    refine ⟨C, ⟨?_, hFan.2⟩, by omega⟩
    intro e he
    obtain ⟨hAt,hZero,hOther⟩ := hFan.1 e he
    exact ⟨hAt,hZero,fun l hl => hRB l (hOther l hl)⟩
  obtain ⟨N,hN,hNSub,hNCover,_⟩ := cover_finset B T hTargets hFanB
  let S : CyclicParts n := fun i => B i \ covered N i
  have hSB : BalancedZero S := balanced_difference hB hN.balanced hNSub
  have hSR (i) : S i ⊆ R i := by
    intro x hx
    by_contra hxR
    have hTarget : (i,x) ∈ T := (mem_taggedVertices _ _ _).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1,hxR⟩)
    exact (mem_sdiff.1 hx).2 (hNCover (i,x) hTarget)
  have hAbsS := hAbsorbs S hSB hSR
  have hDisj₁ (i : Fin 3) : Disjoint (covered N i) (Abs i ∪ S i) := by
    apply Finset.disjoint_left.2
    intro x hx hx'
    rcases mem_union.1 hx' with hx' | hx'
    · exact (mem_sdiff.1 (mem_sdiff.1 (hNSub i hx)).1).2 hx'
    · exact (mem_sdiff.1 hx').2 hx
  have hDisj₂ (i : Fin 3) : Disjoint (covered M i) (covered N i ∪ (Abs i ∪ S i)) := by
    apply Finset.disjoint_left.2
    intro x hx hx'
    rcases mem_union.1 hx' with hx' | hx'
    · exact (mem_sdiff.1 (hNSub i hx')).2 hx
    · rcases mem_union.1 hx' with hx' | hx'
      · exact (mem_sdiff.1 (hMSub' i hx)).2 hx'
      · exact (mem_sdiff.1 (mem_sdiff.1 hx').1).2 hx
  have hFinish := perfect_union hM.perfect_covered (perfect_union hN.perfect_covered hAbsS hDisj₁) hDisj₂
  have hSet : (fun i => covered M i ∪ (covered N i ∪ (Abs i ∪ S i))) = A := by
    funext i
    ext x
    simp only [mem_union, S, B, mem_sdiff]
    constructor
    · rintro (h | h | h | h)
      · exact (mem_sdiff.1 (hMSub' i h)).1
      · exact (mem_sdiff.1 (mem_sdiff.1 (hNSub i h)).1).1
      · exact hAbsSub i h
      · exact h.1.1.1
    · intro hx
      by_cases h1 : x ∈ covered M i
      · exact Or.inl h1
      by_cases h2 : x ∈ covered N i
      · exact Or.inr (Or.inl h2)
      by_cases h3 : x ∈ Abs i
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨hx,h3⟩,h1⟩,h2⟩))
  rwa [hSet] at hFinish

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Finish -/

section

/-! Combine the degree adjustment, pair reserve and universal absorber. -/

open Filter Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

/-- The deterministic end of the compact exact matching proof. The hypotheses
describe the absorber and pair reserve that have already been set aside. -/
theorem eventually_exact_from_reserve {b C : ℝ}
    (hb : 0 < b) (hbMax : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A Abs R : CyclicParts n) (h : ℕ),
      let B : CyclicParts n := fun i => (A i \ Abs i) \ R i
      BalancedZero A → (0 : ZMod n) ∉ A 0 → (0 : ZMod n) ∉ A 1 →
      (∀ i, Abs i ⊆ A i) → (∀ i, R i ⊆ A i \ Abs i) → (∀ i, (R i).card = h) →
      (∀ S : CyclicParts n, BalancedZero S → (∀ i, S i ⊆ R i) →
        PerfectZeroSumMatching (fun i => Abs i ∪ S i)) →
      (n : ℝ)^(1-b)/2 ≤ (B 0).card →
      (∀ i x, x ∈ B i → |(zeroSumDegree B i x : ℝ)-targetDegree n (B 0).card| ≤
        C*(n : ℝ)^(1-25*b)) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (B i) x : ℂ)) a‖ ≤ C*(n : ℝ)^(1-25*b)) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) → 6*denseExactApproxCutoff n < (pairsFor R j k a).card) →
      PerfectZeroSumMatching A := by
  filter_upwards [eventually_exact_approx hb hbMax hC] with n hApprox
  intro hn A Abs R h B hA hZeroA hZeroB hAbsSub hRSub hRCard hAbsorbs hB hDegree hFourier hPairs
  have hAbsPerfect : PerfectZeroSumMatching Abs := by
    simpa using hAbsorbs (fun _ => ∅) ⟨fun _ => rfl, by simp⟩ (fun _ => empty_subset _)
  have hAbsBalanced : BalancedZero Abs := by
    obtain ⟨M, hM, rfl⟩ := exists_matching_of_perfect hAbsPerfect
    exact hM.balanced
  have hRemaining : BalancedZero (fun i => A i \ Abs i) := balanced_difference hA hAbsBalanced hAbsSub
  have hCard (i : Fin 3) : (B i).card = (B 0).card := by
    change ((A i \ Abs i) \ R i).card = ((A 0 \ Abs 0) \ R 0).card
    rw [card_sdiff_of_subset (hRSub i), card_sdiff_of_subset (hRSub 0),
      hRCard i, hRCard 0, hRemaining.1 i]
  obtain ⟨M,hM,hMSub,hMissed⟩ := hApprox B hCard hB hDegree hFourier
  apply finish_with_pair_reserve hA hAbsSub hRSub hAbsorbs hM hMSub
    (fun i => (hMissed i).le)
  intro i x hx
  have hxA : x ∈ A i := sdiff_subset (sdiff_subset hx)
  have hx0 : x ≠ 0 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl (fun he => hZeroA (he ▸ hxA))
    · exact Or.inl (fun he => hZeroB (he ▸ hxA))
    · exact Or.inr rfl
  let j := i + 1
  let k := i + 2
  have hij : i ≠ j := by fin_cases i <;> decide
  have hik : i ≠ k := by fin_cases i <;> decide
  have hjk : j ≠ k := by fin_cases i <;> decide
  obtain ⟨F,hFan,hSize⟩ := fan_of_reserve_pairs R hij hik hjk x
  exact ⟨F,hFan,by rw [hSize]; exact hPairs i j k hij hik hjk x hx0⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Perturbation -/

section

/-! Stability of the statistics used by the compact exact matching argument. -/

open Finset
open scoped BigOperators symmDiff ZMod

namespace Lax902677Proofs.CompactDense

open HallPaige WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

theorem abs_card_sub_le_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    |(s.card : ℝ)-t.card| ≤ (s ∆ t).card := by
  have hS : ((s \ t).card : ℝ) + (s ∩ t).card = s.card := by
    exact_mod_cast card_sdiff_add_card_inter s t
  have hT : ((t \ s).card : ℝ) + (s ∩ t).card = t.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter t s
  have h₁ : ((s \ t).card : ℝ) ≤ (s ∆ t).card := by
    exact_mod_cast card_le_card (symmDiff_subset_sdiff (s := s) (t := t))
  have h₂ : ((t \ s).card : ℝ) ≤ (s ∆ t).card := by
    exact_mod_cast card_le_card (symmDiff_subset_sdiff' (s := s) (t := t))
  have hn₁ : 0 ≤ ((s \ t).card : ℝ) := by positivity
  have hn₂ : 0 ≤ ((t \ s).card : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pairsFor_symmDiff_le (A R : CyclicParts n) (j k : Fin 3) (a : ZMod n) :
    (pairsFor A j k a ∆ pairsFor R j k a).card ≤ (A j ∆ R j).card + (A k ∆ R k).card := by
  let changed := (univ : Finset (ZMod n)).filter (fun x => -a-x ∈ A k ∆ R k)
  have hChanged : changed.card ≤ (A k ∆ R k).card := by
    simpa [changed, sub_eq_add_neg, add_comm] using
      int_affine_preimage_card_le (show (-1 : ℤ) ≠ 0 by decide) (-a) (A k ∆ R k)
  have hSub : pairsFor A j k a ∆ pairsFor R j k a ⊆ (A j ∆ R j) ∪ changed := by
    intro x
    simp only [pairsFor, changed, mem_union, mem_filter, mem_univ, true_and, mem_symmDiff]
    tauto
  exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hChanged _))

theorem pairsFor_card_change (A R : CyclicParts n) (j k : Fin 3) (a : ZMod n) :
    |((pairsFor A j k a).card : ℝ)-(pairsFor R j k a).card| ≤ (A j ∆ R j).card + (A k ∆ R k).card := by
  apply (abs_card_sub_le_symmDiff _ _).trans
  exact_mod_cast pairsFor_symmDiff_le A R j k a

theorem zeroSumDegree_eq_pairsFor_card (A : CyclicParts n) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a : ZMod n} (ha : a ∈ A i) :
    zeroSumDegree A i a = (pairsFor A j k a).card := by
  have h := sum_exact_neighbours A hij hik hjk ha (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, ← sum_filter] at h
  exact_mod_cast h

theorem dft_indicator_change (A R : Finset (ZMod n)) (k : ZMod n) :
    ‖𝓕 (fun x => (indicator A x : ℂ)) k - 𝓕 (fun x => (indicator R x : ℂ)) k‖ ≤ (A ∆ R).card := by
  classical
  let f (x : ZMod n) := (indicator A x : ℂ)
  let g (x : ZMod n) := (indicator R x : ℂ)
  change ‖𝓕 f k - 𝓕 g k‖ ≤ _
  rw [← Pi.sub_apply, ← map_sub, ZMod.dft_apply]
  apply (norm_sum_le _ _).trans_eq
  simp only [smul_eq_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, Pi.sub_apply]
  rw [show ((A ∆ R).card : ℝ) = ∑ x : ZMod n, indicator (A ∆ R) x by
    exact (sum_indicator (A ∆ R)).symm]
  apply sum_congr rfl
  intro x _
  by_cases hA : x ∈ A <;> by_cases hR : x ∈ R <;> simp [f,g,indicator,mem_symmDiff,hA,hR]

/-- Perturbing the random parts changes all relevant degrees and Fourier coefficients
by the number of altered vertices, up to the factor accounting for the target degree. -/
theorem exact_statistics_after_change (A R : CyclicParts n) {s m : ℕ} {u v : ℝ}
    (hs : s ≤ n) (hm : m ≤ n) (hCard : ∀ i, (A i).card = s)
    (hChange : ∀ i, ((A i ∆ R i).card : ℝ) ≤ v)
    (hRawCard : ∀ i, |((R i).card : ℝ)-m| ≤ u)
    (hRawPairs : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
      (a ≠ 0 ∨ i = 2) → |((pairsFor R j k a).card : ℝ)-targetDegree n m| ≤ u)
    (hRawFourier : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (R i) x : ℂ)) a‖ ≤ u)
    (hZeroA : (0 : ZMod n) ∉ A 0) (hZeroB : (0 : ZMod n) ∉ A 1) :
    (∀ i a, a ∈ A i → |(zeroSumDegree A i a : ℝ)-targetDegree n s| ≤ 3*u+4*v) ∧
    (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ u+v) := by
  have hSize : |(s : ℝ)-m| ≤ u+v := by
    rw [← hCard 0]
    calc
      _ = |((A 0).card : ℝ)-(R 0).card + ((R 0).card-m)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans
        (add_le_add ((abs_card_sub_le_symmDiff (A 0) (R 0)).trans (hChange 0)) (hRawCard 0) |>.trans_eq (add_comm _ _))
  have hExpected : |targetDegree n s-targetDegree n m| ≤ 2*(u+v) := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
    have hScale : ((s : ℝ)+m)/n ≤ 2 := by
      rw [div_le_iff₀ hn]
      have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
      linarith
    have hEq : targetDegree n s-targetDegree n m = ((s : ℝ)-m)*(((s : ℝ)+m)/n) := by
      unfold targetDegree
      ring
    have hScale0 : 0 ≤ ((s : ℝ)+m)/n := by positivity
    rw [hEq, abs_mul, abs_of_nonneg hScale0, mul_comm 2]
    exact mul_le_mul hSize hScale hScale0 (le_trans (abs_nonneg _) hSize)
  constructor
  · intro i a ha
    have hAllowed : a ≠ 0 ∨ i = 2 := by
      fin_cases i
      · exact Or.inl (fun he => hZeroA (he ▸ ha))
      · exact Or.inl (fun he => hZeroB (he ▸ ha))
      · exact Or.inr rfl
    let j := i+1
    let k := i+2
    have hij : i ≠ j := by fin_cases i <;> decide
    have hik : i ≠ k := by fin_cases i <;> decide
    have hjk : j ≠ k := by fin_cases i <;> decide
    rw [zeroSumDegree_eq_pairsFor_card A hij hik hjk ha]
    have hPerturbed := (pairsFor_card_change A R j k a).trans (add_le_add (hChange j) (hChange k))
    have hInitial := hRawPairs i j k hij hik hjk a hAllowed
    calc
      _ = |((pairsFor A j k a).card : ℝ)-(pairsFor R j k a).card +
          ((pairsFor R j k a).card-targetDegree n m) + (targetDegree n m-targetDegree n s)| := by congr 1; ring
      _ ≤ (v+v)+u+2*(u+v) := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hPerturbed hInitial)) (by rw [abs_sub_comm]; exact hExpected))
      _ = _ := by ring
  · intro i a ha
    calc
      _ = ‖(𝓕 (fun x => (indicator (A i) x : ℂ)) a - 𝓕 (fun x => (indicator (R i) x : ℂ)) a) +
        𝓕 (fun x => (indicator (R i) x : ℂ)) a‖ := by simp
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((dft_indicator_change (A i) (R i) a).trans (hChange i)) (hRawFourier i a ha))
        |>.trans_eq (add_comm _ _)

end

end Lax902677Proofs.CompactDense

end
