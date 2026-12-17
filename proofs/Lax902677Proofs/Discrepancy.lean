import Lax902677Proofs.TradePlacement
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Lax902677Proofs.Discrepancy

noncomputable section

/-- The second-order potential bound used to compare two matchings. -/
theorem cosh_step_le (u v : ℝ) (hv : |v| ≤ 1) :
    Real.cosh (u + v) ≤ Real.cosh u + v * Real.sinh u + v ^ 2 * Real.cosh u := by
  have hp := (le_abs_self (Real.exp v - 1 - v)).trans
    (Real.abs_exp_sub_one_sub_id_le hv)
  have hm := (le_abs_self (Real.exp (-v) - 1 - (-v))).trans
    (Real.abs_exp_sub_one_sub_id_le (by simpa only [abs_neg] using hv))
  have h₁ := mul_le_mul_of_nonneg_left hp (Real.exp_pos u).le
  have h₂ := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-u)).le
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.exp_add, neg_add, Real.exp_add]
  nlinarith only [h₁, h₂]

def scale (L m : ℝ) : ℝ := 32 * (Real.sqrt (L * m) + L)

def param (L m : ℝ) : ℝ := (scale L m)⁻¹

theorem scale_pos {L m : ℝ} (hL : 0 < L) : 0 < scale L m := by
  unfold scale
  have := Real.sqrt_nonneg (L * m)
  linarith

theorem param_nonnegative {L m : ℝ} (hL : 0 < L) : 0 ≤ param L m :=
  inv_nonneg.2 (scale_pos hL).le

theorem length_mul_param_le {L m : ℝ} (hL : 0 < L) :
    L * param L m ≤ 1 / 32 := by
  rw [param, ← div_eq_mul_inv, div_le_iff₀ (scale_pos hL)]
  unfold scale
  linarith only [Real.sqrt_nonneg (L * m)]

theorem mass_mul_param_sq_le {L m : ℝ} (hL : 0 < L) (hm : 0 ≤ m) :
    L * m * (param L m) ^ 2 ≤ 1 / 1024 := by
  rw [param, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (scale_pos hL) 2), scale]
  have hs := Real.sq_sqrt (mul_nonneg hL.le hm)
  have hCross := mul_nonneg (Real.sqrt_nonneg (L * m)) hL.le
  nlinarith only [hs, hCross, sq_nonneg L]

theorem param_le_one {L m : ℝ} (hL : 1 ≤ L) : param L m ≤ 1 := by
  have hp := param_nonnegative (m := m) (show 0 < L by linarith)
  have hLen := length_mul_param_le (m := m) (show 0 < L by linarith)
  have h := mul_le_mul_of_nonneg_right hL hp
  linarith only [hLen, h]

variable {ι V : Type*} [Fintype ι] [Fintype V]

/-- A sum of `cosh` penalties with the manuscript's class-dependent scales. -/
def potential (L : ℝ) (mass count : ι → ℝ) : ℝ :=
  ∑ i, Real.cosh (param L (mass i) * (count i - mass i))

/-- Comparison with a feasible new matching yields the cycle inequality. -/
theorem cycle_inequality (L : ℝ) (hL : 0 < L) (mass count inserted removed : ι → ℝ)
    (hOptimal : potential L mass count ≤ potential L mass (fun i => count i + inserted i - removed i))
    (hLen : ∀ i, |inserted i - removed i| ≤ L)
    (hSquare : ∀ i, (inserted i - removed i) ^ 2 ≤ L * (inserted i + removed i)) :
    0 ≤ ∑ i, (param L (mass i) * Real.sinh (param L (mass i) * (count i - mass i)) *
        (inserted i - removed i) +
      L * (param L (mass i)) ^ 2 * Real.cosh (param L (mass i) * (count i - mass i)) *
        (inserted i + removed i)) := by
  unfold potential at hOptimal
  have hBounds (i : ι) : Real.cosh (param L (mass i) * (count i + inserted i - removed i - mass i)) ≤
      Real.cosh (param L (mass i) * (count i - mass i)) +
        (param L (mass i) * Real.sinh (param L (mass i) * (count i - mass i)) *
          (inserted i - removed i) +
        L * (param L (mass i)) ^ 2 * Real.cosh (param L (mass i) * (count i - mass i)) *
          (inserted i + removed i)) := by
    let weight := param L (mass i)
    let u := weight * (count i - mass i)
    let v := weight * (inserted i - removed i)
    have hweight : 0 ≤ weight := param_nonnegative hL
    have hv : |v| ≤ 1 := by
      simp only [v, abs_mul, abs_of_nonneg hweight]
      calc
        _ ≤ weight * L := mul_le_mul_of_nonneg_left (hLen i) hweight
        _ ≤ 1 := by linarith only [length_mul_param_le (m := mass i) hL]
    have hArg : weight * (count i + inserted i - removed i - mass i) = u + v := by
      dsimp [u, v]
      ring
    have hRemainder := mul_le_mul_of_nonneg_right (hSquare i)
      (mul_nonneg (sq_nonneg weight) (Real.cosh_pos u).le)
    change Real.cosh (weight * (count i + inserted i - removed i - mass i)) ≤
      Real.cosh u + (weight * Real.sinh u * (inserted i - removed i) +
        L * weight ^ 2 * Real.cosh u * (inserted i + removed i))
    rw [hArg]
    have hCosh := cosh_step_le u v hv
    dsimp only [v] at hCosh
    nlinarith only [hCosh, hRemainder]
  have hSum := sum_le_sum (s := univ) (fun i _ => hBounds i)
  rw [sum_add_distrib] at hSum
  linarith only [hOptimal, hSum]

private theorem sinh_nonnegative {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Real.sinh z := by
  rw [Real.sinh_eq]
  have h := Real.exp_le_exp.2 (show -z ≤ z by linarith)
  linarith

private theorem sinh_large {z : ℝ} (hz : 1 ≤ z) :
    (3 / 4 : ℝ) * Real.cosh z ≤ Real.sinh z := by
  have hE : (8 / 3 : ℝ) < Real.exp z := (by linarith only [Real.exp_one_gt_d9] :
    (8 / 3 : ℝ) < Real.exp 1).trans_le (Real.exp_le_exp.2 hz)
  have hsq : 7 ≤ (Real.exp z) ^ 2 := by nlinarith only [hE]
  have hinv : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h7 : 7 * Real.exp (-z) ≤ Real.exp z := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos z)
    nlinarith only [hinv, hsq]
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith only [h7]

private theorem cosh_small {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1) : Real.cosh z ≤ 2 := by
  have h₁ := (Real.exp_le_exp.2 h).trans Real.exp_one_lt_three.le
  have h₂ := Real.exp_le_one_iff.2 (neg_nonpos.2 hz)
  rw [Real.cosh_eq]
  linarith only [h₁, h₂]

def energy (η z : ℝ) : ℝ :=
  -z * Real.sinh z + (z / 16 + 1 / 256 + η) * Real.cosh z

private theorem energy_large {η z : ℝ} (hη : η ≤ 1 / 128) (hz : 1 ≤ z) :
    energy η z ≤ -(Real.cosh z) / 2 := by
  have hzpos : 0 ≤ z := by linarith
  have hs := mul_le_mul_of_nonneg_left (sinh_large hz) hzpos
  have hc := mul_le_mul_of_nonneg_right
    (show -(3 / 4 : ℝ) * z + (z / 16 + 1 / 256 + η) ≤ -1 / 2 by linarith)
    (Real.cosh_pos z).le
  unfold energy
  nlinarith only [hs, hc]

private theorem energy_small {η z : ℝ} (hη : η ≤ 1 / 128)
    (hz : 0 ≤ z) (hzOne : z ≤ 1) : energy η z ≤ 2 := by
  have hs := mul_nonneg hz (sinh_nonnegative hz)
  have hc := mul_le_mul_of_nonneg_right
    (show z / 16 + 1 / 256 + η ≤ 1 by linarith)
    (Real.cosh_pos z).le
  unfold energy
  nlinarith only [hs, hc, cosh_small hz hzOne]

/-- The final analytic implication of the averaged cycle comparison. -/
theorem energy_implies_log_bound {η : ℝ} (hη : η ≤ 1 / 128) (z : ι → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hEnergy : 0 ≤ ∑ i, energy η (z i)) (i : ι) :
    z i ≤ Real.log (8 * (Fintype.card ι : ℝ)) := by
  classical
  let : Nonempty ι := ⟨i⟩
  have hk : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hTerm (j : ι) : energy η (z j) ≤ 2 := by
    by_cases hj : 1 ≤ z j
    · exact (energy_large hη hj).trans (by linarith only [(Real.cosh_pos (z j)).le])
    · exact energy_small hη (hz j) (not_le.1 hj).le
  have hCosh : Real.cosh (z i) ≤ 4 * (Fintype.card ι : ℝ) := by
    by_cases hi : 1 ≤ z i
    · have hErase : (∑ j ∈ univ.erase i, energy η (z j)) ≤ 2 * (Fintype.card ι : ℝ) := calc
        _ ≤ ∑ _j ∈ univ.erase i, (2 : ℝ) := sum_le_sum (fun j _ => hTerm j)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast (show (univ.erase i).card ≤ Fintype.card ι from
              (card_le_card (erase_subset i univ)).trans (le_of_eq card_univ))) (by norm_num)
      have hParts : (∑ j ∈ univ.erase i, energy η (z j)) + energy η (z i) =
          ∑ j, energy η (z j) := sum_erase_add _ _ (mem_univ i)
      linarith only [hErase, hParts, hEnergy, energy_large hη hi]
    · exact (cosh_small (hz i) (not_le.1 hi).le).trans (by linarith)
  apply (Real.le_log_iff_exp_le (by positivity)).2
  rw [Real.cosh_eq] at hCosh
  linarith only [hCosh, (Real.exp_pos (-z i)).le]

structure DoublyStochastic (X : V → V → ℝ) : Prop where
  nonnegative : ∀ x y, 0 ≤ X x y
  rows : ∀ x, (∑ y, X x y) = 1
  columns : ∀ y, (∑ x, X x y) = 1

def Supported (X : V → V → ℝ) (M : Equiv.Perm V) : Prop := ∀ x, 0 < X x (M x)

theorem exists_support_matching (X : V → V → ℝ) (hX : DoublyStochastic X) :
    ∃ M : Equiv.Perm V, Supported X M := by
  classical
  have hHall (S : Finset V) : S.card ≤ (univ.filter (fun y => ∃ x ∈ S, 0 < X x y)).card := by
    let T : Finset V := univ.filter (fun y => ∃ x ∈ S, 0 < X x y)
    have hRow (x : V) (hx : x ∈ S) : (∑ y ∈ T, X x y) = 1 := by
      rw [← hX.rows x]
      apply sum_subset (subset_univ T)
      intro y _ hy
      exact le_antisymm (not_lt.1 fun h => hy (mem_filter.2 ⟨mem_univ _, x, hx, h⟩))
        (hX.nonnegative x y)
    have hCol (y : V) : (∑ x ∈ S, X x y) ≤ 1 := by
      rw [← hX.columns y]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hX.nonnegative x y)
    have hReal : (S.card : ℝ) ≤ (T.card : ℝ) := calc
      _ = ∑ _x ∈ S, (1 : ℝ) := by simp
      _ = ∑ x ∈ S, ∑ y ∈ T, X x y := sum_congr rfl (fun x hx => (hRow x hx).symm)
      _ = ∑ y ∈ T, ∑ x ∈ S, X x y := sum_comm
      _ ≤ ∑ _y ∈ T, (1 : ℝ) := sum_le_sum (fun y _ => hCol y)
      _ = _ := by simp
    exact_mod_cast hReal
  obtain ⟨M, hInj, hSupport⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective (fun x y => 0 < X x y)).1 hHall
  exact ⟨Equiv.ofBijective M hInj.bijective_of_finite, hSupport⟩

def classMass (X : V → V → ℝ) (cls : V → V → ι) (i : ι) : ℝ := by
  classical
  exact ∑ x, ∑ y, if cls x y = i then X x y else 0

def classCount (cls : V → V → ι) (M : Equiv.Perm V) (i : ι) : ℝ := by
  classical
  exact ((univ.filter fun x => cls x (M x) = i).card : ℝ)

omit [Fintype ι] in
theorem classMass_bounds (X : V → V → ℝ) (hX : DoublyStochastic X)
    (cls : V → V → ι) (i : ι) : 0 ≤ classMass X cls i ∧ classMass X cls i ≤ Fintype.card V := by
  classical
  unfold classMass
  constructor
  · exact sum_nonneg (fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [hX.nonnegative x y])
  · calc
      _ ≤ ∑ x, ∑ y, X x y := by
        apply sum_le_sum (fun x _ => sum_le_sum fun y _ => ?_)
        split_ifs <;> simp [hX.nonnegative x y]
      _ = _ := by simp [hX.rows]

omit [Fintype ι] in
theorem classCount_bounds (cls : V → V → ι) (M : Equiv.Perm V) (i : ι) :
    0 ≤ classCount cls M i ∧ classCount cls M i ≤ Fintype.card V := by
  classical
  unfold classCount
  constructor
  · positivity
  · exact_mod_cast (card_le_card (filter_subset (fun x => cls x (M x) = i) univ)).trans_eq card_univ

/-- Hall supplies a support matching, so a minimum of the finite potential exists. -/
theorem exists_potential_minimizer (X : V → V → ℝ) (hX : DoublyStochastic X)
    (cls : V → V → ι) (L : ℝ) :
    ∃ M : Equiv.Perm V, Supported X M ∧
      ∀ M' : Equiv.Perm V, Supported X M' →
        potential L (classMass X cls) (classCount cls M) ≤
          potential L (classMass X cls) (classCount cls M') := by
  classical
  let good : Finset (Equiv.Perm V) := univ.filter (Supported X)
  have hGood : good.Nonempty := by
    obtain ⟨M, hM⟩ := exists_support_matching X hX
    exact ⟨M, mem_filter.2 ⟨mem_univ _, hM⟩⟩
  obtain ⟨M, hM, hMin⟩ :=
    Finset.exists_min_image good (fun M => potential L (classMass X cls) (classCount cls M)) hGood
  exact ⟨M, (mem_filter.1 hM).2, fun M' hM' => hMin M' (mem_filter.2 ⟨mem_univ _, hM'⟩)⟩

private theorem abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  have h := (Real.sinh_lt_cosh (x := -x)).le
  rw [Real.sinh_neg, Real.cosh_neg] at h
  exact abs_le.2 ⟨neg_le.mp h, (Real.sinh_lt_cosh (x := x)).le⟩

/-- Once the averaged insertion and removal counts satisfy the displayed
relative errors, the discrepancy has the manuscript's explicit bound. -/
theorem discrepancy_of_averaged_comparison
    (L ε η : ℝ) (hL : 1 ≤ L) (hε : ε ≤ 1) (hη : η ≤ 1 / 128)
    (mass count inserted removed : ι → ℝ)
    (hm : ∀ i, 0 ≤ mass i) (hk : ∀ i, 0 ≤ count i)
    (hp : ∀ i, |inserted i - mass i| ≤ ε * mass i)
    (hr : ∀ i, |removed i - count i| ≤ ε * count i)
    (hError : ∀ i, ε * (mass i + count i) ≤ η)
    (hAverage : 0 ≤ ∑ i,
      (param L (mass i) * Real.sinh (param L (mass i) * (count i - mass i)) *
          (inserted i - removed i) +
        L * (param L (mass i)) ^ 2 * Real.cosh (param L (mass i) * (count i - mass i)) *
          (inserted i + removed i))) :
    ∀ i, |count i - mass i| ≤ scale L (mass i) * Real.log (8 * (Fintype.card ι : ℝ)) := by
  have hLpos : 0 < L := by linarith
  let z (i : ι) : ℝ := param L (mass i) * |count i - mass i|
  have hz (i : ι) : 0 ≤ z i := mul_nonneg (param_nonnegative hLpos) (abs_nonneg _)
  have hPoint (i : ι) :
      param L (mass i) * Real.sinh (param L (mass i) * (count i - mass i)) *
          (inserted i - removed i) +
        L * (param L (mass i)) ^ 2 * Real.cosh (param L (mass i) * (count i - mass i)) *
          (inserted i + removed i) ≤ energy η (z i) := by
    let w := param L (mass i)
    let d := count i - mass i
    let x := w * d
    let delta := inserted i - mass i - (removed i - count i)
    let linear := w * Real.sinh x
    have hw : 0 ≤ w := param_nonnegative hLpos
    have hAbs : |x| = z i := by simp only [x, z, d, w, abs_mul, abs_of_nonneg hw]
    have hCosh : Real.cosh x = Real.cosh (z i) := by rw [← hAbs, Real.cosh_abs]
    have hLinear : |linear| ≤ Real.cosh (z i) := calc
      _ = w * |Real.sinh x| := by dsimp only [linear]; rw [abs_mul, abs_of_nonneg hw]
      _ ≤ w * Real.cosh x := mul_le_mul_of_nonneg_left (abs_sinh_le_cosh x) hw
      _ ≤ _ := by
        rw [← hCosh]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (param_le_one (m := mass i) hL) (Real.cosh_pos x).le
    have hDelta : |delta| ≤ ε * (mass i + count i) := calc
      _ ≤ |inserted i - mass i| + |removed i - count i| := abs_sub _ _
      _ ≤ ε * mass i + ε * count i := add_le_add (hp i) (hr i)
      _ = _ := by ring
    have hErrorTerm : linear * delta ≤ η * Real.cosh (z i) := calc
      _ ≤ |linear * delta| := le_abs_self _
      _ = |linear| * |delta| := abs_mul _ _
      _ ≤ Real.cosh (z i) * (ε * (mass i + count i)) :=
        mul_le_mul hLinear hDelta (abs_nonneg _) (Real.cosh_pos _).le
      _ ≤ Real.cosh (z i) * η := mul_le_mul_of_nonneg_left (hError i) (Real.cosh_pos _).le
      _ = _ := mul_comm _ _
    have hMain : linear * (mass i - count i) = -z i * Real.sinh (z i) := by
      change w * Real.sinh (w * (count i - mass i)) * (mass i - count i) =
        -(w * |count i - mass i|) * Real.sinh (w * |count i - mass i|)
      rcases le_or_gt 0 (count i - mass i) with h | h
      · rw [abs_of_nonneg h]
        ring
      · rw [abs_of_neg h, mul_neg, Real.sinh_neg]
        ring
    have hLinearTotal : linear * (inserted i - removed i) ≤
        -z i * Real.sinh (z i) + η * Real.cosh (z i) := calc
      _ = linear * (mass i - count i) + linear * delta := by dsimp [delta]; ring
      _ ≤ _ := by rw [hMain]; exact add_le_add le_rfl hErrorTerm
    have hInserted := (le_abs_self (inserted i - mass i)).trans (hp i)
    have hRemoved := (le_abs_self (removed i - count i)).trans (hr i)
    have hSum : inserted i + removed i ≤ 2 * (2 * mass i + |d|) := calc
      _ ≤ (1 + ε) * (mass i + count i) := by linarith only [hInserted, hRemoved]
      _ ≤ 2 * (mass i + count i) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (hm i) (hk i))
      _ ≤ _ := by have he := le_abs_self (count i - mass i); dsimp [d]; linarith only [he]
    have hCoef : 4 * (L * mass i * w ^ 2) + 2 * (L * w) * z i ≤
        1 / 256 + z i / 16 := by
      have h₁ := mass_mul_param_sq_le hLpos (hm i)
      have h₂ := mul_le_mul_of_nonneg_right
        (length_mul_param_le (m := mass i) hLpos) (hz i)
      dsimp only [w]
      linarith only [h₁, h₂]
    have hQuad : L * w ^ 2 * Real.cosh x * (inserted i + removed i) ≤
        (1 / 256 + z i / 16) * Real.cosh (z i) := calc
      _ ≤ L * w ^ 2 * Real.cosh x * (2 * (2 * mass i + |d|)) :=
        mul_le_mul_of_nonneg_left hSum
          (mul_nonneg (mul_nonneg hLpos.le (sq_nonneg w)) (Real.cosh_pos _).le)
      _ = (4 * (L * mass i * w ^ 2) + 2 * (L * w) * z i) * Real.cosh (z i) := by
        rw [hCosh]
        change _ = (4 * (L * mass i * w ^ 2) + 2 * (L * w) * (w * |d|)) * _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoef (Real.cosh_pos _).le
    change linear * (inserted i - removed i) + L * w ^ 2 * Real.cosh x *
      (inserted i + removed i) ≤ energy η (z i)
    unfold energy
    nlinarith only [hLinearTotal, hQuad]
  have hEnergy := hAverage.trans (sum_le_sum (s := univ) (fun i _ => hPoint i))
  intro i
  have hZ := energy_implies_log_bound hη z hz hEnergy i
  have hUnscale : scale L (mass i) * z i = |count i - mass i| := by
    simp [z, param, (scale_pos (m := mass i) hLpos).ne']
  rw [← hUnscale]
  exact mul_le_mul_of_nonneg_left hZ (scale_pos hLpos).le

theorem matching_discrepancy_of_walk_averages (X : V → V → ℝ) (hX : DoublyStochastic X)
    (cls : V → V → ι) (M : Equiv.Perm V) (L : ℝ) (hL : 1 ≤ L)
    (hN : 2 ≤ Fintype.card V) (inserted removed : ι → ℝ) :
    let N : ℝ := Fintype.card V
    let ε := 1 / N ^ 9
    let m := classMass X cls
    let k := classCount cls M
    (∀ i, |inserted i - m i| ≤ ε * m i) →
    (∀ i, |removed i - k i| ≤ ε * k i) →
    (0 ≤ ∑ i,
      (param L (m i) * Real.sinh (param L (m i) * (k i - m i)) * (inserted i - removed i) +
        L * (param L (m i)) ^ 2 * Real.cosh (param L (m i) * (k i - m i)) *
          (inserted i + removed i))) →
    ∀ i, |k i - m i| ≤ scale L (m i) * Real.log (8 * (Fintype.card ι : ℝ)) := by
  dsimp only
  intro hp hr hAverage
  let N : ℝ := Fintype.card V
  have hN' : 2 ≤ N := by
    change (2 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hN
  have hNpos : 0 < N := by linarith
  have hε : 1 / N ^ 9 ≤ 1 := by
    rw [div_le_one (pow_pos hNpos _)]
    exact one_le_pow₀ (by linarith)
  have hη : 2 / N ^ 8 ≤ 1 / 128 := by
    apply (div_le_iff₀ (pow_pos hNpos _)).2
    have hp : (2 : ℝ) ^ 8 ≤ N ^ 8 := pow_le_pow_left₀ (by norm_num) hN' _
    norm_num at hp
    linarith
  have hError (i : ι) : (1 / N ^ 9) * (classMass X cls i + classCount cls M i) ≤ 2 / N ^ 8 := calc
    _ ≤ (1 / N ^ 9) * (2 * N) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hm := (classMass_bounds X hX cls i).2
      have hk := (classCount_bounds cls M i).2
      change _ ≤ N at hm hk
      linarith
    _ = _ := by
      rw [pow_succ N 8]
      field_simp [hNpos.ne']
  exact discrepancy_of_averaged_comparison L (1 / N ^ 9) (2 / N ^ 8) hL hε hη
    (classMass X cls) (classCount cls M) inserted removed
    (fun i => (classMass_bounds X hX cls i).1) (fun i => (classCount_bounds cls M i).1)
    hp hr hError hAverage

private theorem relative_weighted_sum {C : Type*} [Fintype C] (w factor : C → ℝ) (ε : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, |factor x - 1| ≤ ε) :
    |(∑ x, w x * factor x) - ∑ x, w x| ≤ ε * (∑ x, w x) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ x, |w x * factor x - w x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ε * w x := by
      apply sum_le_sum
      intro x _
      rw [show w x * factor x - w x = (factor x - 1) * w x by ring,
        abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_right (hf x) (hw x)
    _ = _ := by rw [mul_sum]

/-- The normalized arc-traversal masses, with the factor supplied by the
return-walk count. The columns have first been permuted by the matching. -/
def walkInsert (X : V → V → ℝ) (cls : V → V → ι) (M : Equiv.Perm V)
    (factor : V → V → ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ e : V × V, (if cls e.1 (M e.2) = i then X e.1 (M e.2) else 0) * factor e.1 e.2

/-- The normalized departure masses at matched vertices. -/
def walkRemove (cls : V → V → ι) (M : Equiv.Perm V) (factor : V → ℝ) (i : ι) : ℝ := by
  classical
  exact ∑ x, (if cls x (M x) = i then (1 : ℝ) else 0) * factor x

omit [Fintype ι] in
theorem walkInsert_relative_error (X : V → V → ℝ) (hX : DoublyStochastic X)
    (cls : V → V → ι) (M : Equiv.Perm V) (factor : V → V → ℝ) (ε : ℝ)
    (hf : ∀ x y, |factor x y - 1| ≤ ε) (i : ι) :
    |walkInsert X cls M factor i - classMass X cls i| ≤ ε * classMass X cls i := by
  classical
  let w (e : V × V) := if cls e.1 (M e.2) = i then X e.1 (M e.2) else 0
  have hw (e : V × V) : 0 ≤ w e := by
    dsimp only [w]
    split_ifs <;> simp [hX.nonnegative]
  have hMass : (∑ e, w e) = classMass X cls i := by
    rw [Fintype.sum_prod_type, classMass]
    apply sum_congr rfl
    intro x _
    exact Fintype.sum_bijective M M.bijective _ _ (fun _ => rfl)
  change |(∑ e : V × V, w e * factor e.1 e.2) - classMass X cls i| ≤ ε * classMass X cls i
  simpa only [hMass] using relative_weighted_sum w (fun e => factor e.1 e.2) ε hw (fun e => hf e.1 e.2)

omit [Fintype ι] in
theorem walkRemove_relative_error (cls : V → V → ι) (M : Equiv.Perm V)
    (factor : V → ℝ) (ε : ℝ) (hf : ∀ x, |factor x - 1| ≤ ε) (i : ι) :
    |walkRemove cls M factor i - classCount cls M i| ≤ ε * classCount cls M i := by
  classical
  let w (x : V) : ℝ := if cls x (M x) = i then 1 else 0
  have hw (x : V) : 0 ≤ w x := by dsimp only [w]; split_ifs <;> norm_num
  have hCount : (∑ x, w x) = classCount cls M i := by
    simp only [w, classCount, ← sum_filter]
    simp
  change |(∑ x, w x * factor x) - classCount cls M i| ≤ ε * classCount cls M i
  simpa only [hCount] using relative_weighted_sum w factor ε hw hf

/-- Sum the cycle inequalities with nonnegative weights. This uses the same
linear and quadratic coefficients for every walk. -/
theorem average_comparisons {W : Type*} [Fintype W] (w : W → ℝ)
    (a b : ι → ℝ) (inserted removed : W → ι → ℝ)
    (hw : ∀ t, 0 ≤ w t)
    (h : ∀ t, 0 ≤ ∑ i, (a i * (inserted t i - removed t i) +
      b i * (inserted t i + removed t i))) :
    let p (i : ι) := ∑ t, w t * inserted t i
    let r (i : ι) := ∑ t, w t * removed t i
    0 ≤ ∑ i, (a i * (p i - r i) + b i * (p i + r i)) := by
  dsimp only
  have hSum : 0 ≤ ∑ t, w t * ∑ i, (a i * (inserted t i - removed t i) +
      b i * (inserted t i + removed t i)) :=
    sum_nonneg (fun t _ => mul_nonneg (hw t) (h t))
  refine hSum.trans_eq ?_
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hTerm (t : W) :
      w t * (a i * (inserted t i - removed t i) + b i * (inserted t i + removed t i)) =
        (a i * (w t * inserted t i) - a i * (w t * removed t i)) +
          (b i * (w t * inserted t i) + b i * (w t * removed t i)) := by ring
  simp_rw [hTerm]
  simp only [sum_add_distrib, sum_sub_distrib, mul_sub, mul_add, mul_sum]

section CircularWalks

variable {T W : Type*} [Fintype T] [AddCommGroup T]

/-- The product of the matrix entries of the arcs of a rooted circular walk. -/
def circularWeight (step : T) (A : W → W → ℝ) (walk : T → W) : ℝ :=
  ∏ j, A (walk j) (walk (j + step))

private def rotateWalk (j : T) : Equiv.Perm (T → W) where
  toFun walk i := walk (i + j)
  invFun walk i := walk (i - j)
  left_inv walk := by funext i; simp
  right_inv walk := by funext i; simp

private theorem circularWeight_rotate (step j : T) (A : W → W → ℝ) (walk : T → W) :
    circularWeight step A (rotateWalk j walk) = circularWeight step A walk := by
  unfold circularWeight
  exact Fintype.prod_bijective (fun i => i + j) (Equiv.addRight j).bijective _ _ (fun i => by
    change A (walk (i + j)) (walk (i + step + j)) =
      A (walk (i + j)) (walk (i + j + step))
    rw [add_right_comm i step j])

variable [Fintype W] [DecidableEq T]

/-- Circular rotation makes each location contribute the same weighted arc score.
For a walk of length L, the sum across all its arcs is L times the mass scored
at the initial arc. -/
theorem circular_walk_averaging (step : T) (A f : W → W → ℝ) :
    (∑ walk : T → W, circularWeight step A walk * (∑ i, f (walk i) (walk (i + step)))) =
      (Fintype.card T : ℝ) * (∑ walk : T → W, circularWeight step A walk * f (walk 0) (walk step)) := by
  classical
  have hPhase (i : T) :
      (∑ walk : T → W, circularWeight step A walk * f (walk i) (walk (i + step))) =
        ∑ walk : T → W, circularWeight step A walk * f (walk 0) (walk step) := by
    apply Fintype.sum_bijective (rotateWalk i) (rotateWalk i).bijective
    intro walk
    rw [circularWeight_rotate]
    change _ = circularWeight step A walk * f (walk (0 + i)) (walk (step + i))
    rw [zero_add, add_comm step i]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _i : T, ∑ walk : T → W, circularWeight step A walk * f (walk 0) (walk step) :=
      sum_congr rfl (fun i _ => hPhase i)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, mul_sum]

end CircularWalks

theorem zmod_walk_averaging {W : Type*} [Fintype W] (L : ℕ) [NeZero L] (A f : W → W → ℝ) :
    (∑ walk : ZMod L → W, circularWeight (1 : ZMod L) A walk * (∑ i, f (walk i) (walk (i + 1)))) =
      (L : ℝ) * (∑ walk : ZMod L → W, circularWeight (1 : ZMod L) A walk * f (walk 0) (walk 1)) := by
  simpa only [ZMod.card] using circular_walk_averaging (1 : ZMod L) A f

def restrictedCount (cls : V → V → ι) (M : Equiv.Perm V) (S : Finset V) (i : ι) : ℝ := by
  classical
  exact ((S.filter fun x => cls x (M x) = i).card : ℝ)

omit [Fintype ι] [Fintype V] in
private theorem restrictedCount_bounds (cls : V → V → ι) (M : Equiv.Perm V)
    (S : Finset V) (i : ι) : 0 ≤ restrictedCount cls M S i ∧ restrictedCount cls M S i ≤ S.card := by
  classical
  unfold restrictedCount
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast card_le_card (filter_subset _ _)⟩

omit [Fintype ι] in
private theorem classCount_change (cls : V → V → ι) (M M' : Equiv.Perm V) (S : Finset V)
    (hSame : ∀ x ∉ S, M' x = M x) (i : ι) :
    classCount cls M' i = classCount cls M i +
      restrictedCount cls M' S i - restrictedCount cls M S i := by
  classical
  let flag (E : Equiv.Perm V) (x : V) : ℝ := if cls x (E x) = i then 1 else 0
  have hFlag (E : Equiv.Perm V) (A : Finset V) :
      (∑ x ∈ A, flag E x) = restrictedCount cls E A i := by
    simp only [flag, restrictedCount, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hTotal (E : Equiv.Perm V) : classCount cls E i =
      (∑ x ∈ univ \ S, flag E x) + ∑ x ∈ S, flag E x := by
    change restrictedCount cls E univ i = _
    rw [← hFlag, sum_sdiff (subset_univ S)]
  have hOutside : (∑ x ∈ univ \ S, flag M' x) = ∑ x ∈ univ \ S, flag M x := by
    apply sum_congr rfl
    intro x hx
    simp only [flag, hSame x (mem_sdiff.1 hx).2]
  rw [hTotal M, hTotal M', hOutside]
  simp only [hFlag]
  ring

/-- A support-preserving switch on at most L rows satisfies the cycle comparison. -/
theorem short_switch_comparison (X : V → V → ℝ) (cls : V → V → ι) (M M' : Equiv.Perm V)
    (L : ℝ) (hL : 0 < L) (S : Finset V) (hS : (S.card : ℝ) ≤ L)
    (hSame : ∀ x ∉ S, M' x = M x) (hSupport : Supported X M')
    (hMin : ∀ E : Equiv.Perm V, Supported X E →
      potential L (classMass X cls) (classCount cls M) ≤ potential L (classMass X cls) (classCount cls E)) :
    let m := classMass X cls
    let k := classCount cls M
    let p := restrictedCount cls M' S
    let r := restrictedCount cls M S
    0 ≤ ∑ i, (param L (m i) * Real.sinh (param L (m i) * (k i - m i)) * (p i - r i) +
      L * (param L (m i)) ^ 2 * Real.cosh (param L (m i) * (k i - m i)) * (p i + r i)) := by
  dsimp only
  let p := restrictedCount cls M' S
  let r := restrictedCount cls M S
  have hCount : classCount cls M' = fun i => classCount cls M i + p i - r i :=
    funext (classCount_change cls M M' S hSame)
  have hOptimal := hMin M' hSupport
  rw [hCount] at hOptimal
  have hLength (i : ι) : |p i - r i| ≤ L := by
    have ⟨hp₀, hp⟩ := restrictedCount_bounds cls M' S i
    have ⟨hr₀, hr⟩ := restrictedCount_bounds cls M S i
    exact abs_le.2 ⟨by linarith only [hp₀, hr, hS], by linarith only [hr₀, hp, hS]⟩
  have hSquare (i : ι) : (p i - r i) ^ 2 ≤ L * (p i + r i) := by
    have hp := (restrictedCount_bounds cls M' S i).1
    have hr := (restrictedCount_bounds cls M S i).1
    have hAbs : |p i - r i| ≤ p i + r i := by
      have h := abs_sub (p i) (r i)
      rwa [abs_of_nonneg hp, abs_of_nonneg hr] at h
    calc
      _ = |p i - r i| * |p i - r i| := by rw [← sq_abs, pow_two]
      _ ≤ L * (p i + r i) := mul_le_mul (hLength i) hAbs (abs_nonneg _) hL.le
  exact cycle_inequality L hL (classMass X cls) (classCount cls M) p r hOptimal hLength hSquare

section PathWeights

/-- An edge product from fixed endpoints with k interior vertices. -/
def pathWeight (A : Matrix V V ℝ) : (k : ℕ) → V → (Fin k → V) → V → ℝ
  | 0, x, _, y => A x y
  | k + 1, x, rest, y => A x (rest 0) * pathWeight A k (rest 0) (Fin.tail rest) y

variable [DecidableEq V]

theorem pathWeight_sum (A : Matrix V V ℝ) (k : ℕ) (x y : V) :
    (∑ rest : Fin k → V, pathWeight A k x rest y) = (A ^ (k + 1)) x y := by
  induction k generalizing x with
  | zero => simp [pathWeight]
  | succ k ih =>
    have hReindex : (∑ rest : Fin (k + 1) → V, pathWeight A (k + 1) x rest y) =
        ∑ p : V × (Fin k → V), A x p.1 * pathWeight A k p.1 p.2 y := by
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => V)).symm
      intro rest
      rfl
    rw [hReindex, Fintype.sum_prod_type]
    simp only [← mul_sum, ih]
    rw [pow_succ' A (k + 1), Matrix.mul_apply]

/-- Fixing the initial arc x→y leaves a return path from y to x.
This gives its weighted mass in terms of a matrix power. -/
theorem arc_return_weight (A : Matrix V V ℝ) (k : ℕ) (x y : V) :
    (∑ rest : Fin k → V, A x y * pathWeight A k y rest x) =
      A x y * (A ^ (k + 1)) y x := by
  rw [← mul_sum, pathWeight_sum]

end PathWeights

section IndexedWalks

private theorem finNext_castSucc {k : ℕ} (i : Fin (k + 1)) :
    i.castSucc + 1 = i.succ := by
  apply Fin.ext
  exact Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)

omit [Fintype V] in
private theorem pathWeight_linear_product (A : Matrix V V ℝ) (k : ℕ)
    (walk : Fin (k + 2) → V) :
    pathWeight A k (walk 0) (fun i : Fin k => walk i.succ.castSucc) (walk (Fin.last (k + 1))) =
      ∏ i : Fin (k + 1), A (walk i.castSucc) (walk i.succ) := by
  induction k with
  | zero => simp [pathWeight, Fin.last]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    exact congrArg (fun weight => A (walk 0) (walk 1) * weight) (ih (Fin.tail walk))

omit [Fintype V] in
private theorem circularWeight_cons_cons (A : Matrix V V ℝ) (k : ℕ)
    (a b : V) (rest : Fin k → V) :
    circularWeight (1 : Fin (k + 2)) A (Fin.cons a (Fin.cons b rest)) =
      A a b * pathWeight A k b rest a := by
  let tail : Fin (k + 1) → V := Fin.cons b rest
  let walk : Fin (k + 2) → V := Fin.cons a tail
  let back : Fin (k + 2) → V := Fin.snoc tail a
  have hBack (i : Fin (k + 2)) : back i = walk (i + 1) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [walk, back]
    · rw [finNext_castSucc]
      simp [walk, back]
  have hZero : back 0 = b := by
    change back ((0 : Fin (k + 1)).castSucc) = b
    simp [back, tail]
  have hInterior : (fun i : Fin k => back i.succ.castSucc) = rest := by
    funext i
    simp only [back, Fin.snoc_castSucc, tail, Fin.cons_succ]
  have hEnd : back (Fin.last (k + 1)) = a := by simp [back]
  have hPath : pathWeight A k b rest a = ∏ j : Fin (k + 1), A (back j.castSucc) (back j.succ) := by
    simpa only [hZero, hInterior, hEnd] using pathWeight_linear_product A k back
  change (∏ i : Fin (k + 2), A (walk i) (walk (i + 1))) = _
  rw [Fin.prod_univ_succ, hPath]
  change A a b * (∏ j : Fin (k + 1), A (walk j.succ) (walk (j.succ + 1))) = _
  congr 1
  apply prod_congr rfl
  intro j _
  rw [hBack, hBack, finNext_castSucc]

private theorem sum_on_cons {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) :
    (∑ walk, f walk) = ∑ x : V, ∑ rest : Fin k → V, f (Fin.cons x rest) := by
  calc
    _ = ∑ p : V × (Fin k → V), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => V))
        (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

variable [DecidableEq V]

/-- The first arc of an indexed circular walk has the claimed matrix-power marginal. -/
theorem circular_initial_arc_weight_sum (A : Matrix V V ℝ) (f : V → V → ℝ) (k : ℕ) :
    (∑ walk : Fin (k + 2) → V, circularWeight (1 : Fin (k + 2)) A walk * f (walk 0) (walk 1)) =
      ∑ x, ∑ y, A x y * (A ^ (k + 1)) y x * f x y := by
  rw [sum_on_cons]
  apply sum_congr rfl
  intro x _
  rw [sum_on_cons]
  apply sum_congr rfl
  intro y _
  simp only [circularWeight_cons_cons, Fin.cons_zero]
  change (∑ rest : Fin k → V, A x y * pathWeight A k y rest x * f x y) = _
  rw [← sum_mul, ← mul_sum, pathWeight_sum]

end IndexedWalks

/-- The length chosen in the manuscript makes the geometric error at most N⁻¹⁰. -/
theorem spectral_decay_numeric {N g : ℝ} (hN : 0 < N) (hg : 0 < g) (hg₁ : g ≤ 1)
    (t : ℕ) (ht : 10 * g⁻¹ * Real.log N ≤ (t : ℝ)) :
    (1 - g) ^ t ≤ 1 / N ^ 10 := by
  calc
    _ ≤ (Real.exp (-g)) ^ t :=
      pow_le_pow_left₀ (sub_nonneg.2 hg₁) (Real.one_sub_le_exp_neg g) t
    _ = Real.exp (-(g * (t : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ Real.exp (-(10 * Real.log N)) := by
      apply Real.exp_le_exp.2
      have hMul := mul_le_mul_of_nonneg_left ht hg.le
      have hCancel : g * (10 * g⁻¹ * Real.log N) = 10 * Real.log N := by
        field_simp [hg.ne']
      rw [hCancel] at hMul
      linarith only [hMul]
    _ = _ := by
      rw [Real.exp_neg, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hN, one_div]

/-- Rescaling the entrywise spectral error gives the relative moment error. -/
theorem scaled_mixing_error {N x : ℝ} (hN : 0 < N)
    (h : |x - 1 / N| ≤ 1 / N ^ 10) :
    |N * x - 1| ≤ 1 / N ^ 9 := by
  have hNorm : N * |x - 1 / N| ≤ N * (1 / N ^ 10) :=
    mul_le_mul_of_nonneg_left h hN.le
  have hLeft : N * (x - 1 / N) = N * x - 1 := by field_simp [hN.ne']
  have hRight : N * (1 / N ^ 10) = 1 / N ^ 9 := by
    rw [pow_succ N 9]
    field_simp [hN.ne']
  calc
    _ = |N * (x - 1 / N)| := by rw [hLeft]
    _ = N * |x - 1 / N| := by rw [abs_mul, abs_of_pos hN]
    _ ≤ N * (1 / N ^ 10) := hNorm
    _ = _ := hRight

section ClosedWalks

open Lax902677Proofs.WalkCycles

private theorem cycle_length_le_flatten {E : Type*} {cycle : List E} {family : List (List E)}
    (hc : cycle ∈ family) : cycle.length ≤ family.flatten.length := by
  induction family with
  | nil => cases hc
  | cons front rest ih =>
    rw [List.flatten_cons, List.length_append]
    rcases List.mem_cons.1 hc with rfl | hTail
    · omega
    · have h := ih hTail
      omega

private theorem sum_map_flatten {E : Type*} (score : E → ℝ) (family : List (List E)) :
    (family.flatten.map score).sum = (family.map (fun l => (l.map score).sum)).sum := by
  induction family with
  | nil => rfl
  | cons front rest => simp [Function.comp_def]

/-- A comparison that holds on every short simple cycle holds on short
closed walks too, with the same score assigned to each edge occurrence. -/
theorem closed_walk_comparison {E W : Type*} (source target : E → W) (score : E → ℝ)
    (L : ℕ) (walk : List E) (start : W) (hLength : walk.length ≤ L)
    (hWalk : Traces source target walk start start)
    (hCycle : ∀ cycle : List E, cycle.length ≤ L → cycle ≠ [] → (cycle.map source).Nodup →
      (∃ root, Traces source target cycle root root) →
      (∀ e ∈ cycle, e ∈ walk) → 0 ≤ (cycle.map score).sum) :
    0 ≤ (walk.map score).sum := by
  obtain ⟨family, hPerm, hFamily⟩ := decomposeClosedWalk source target walk start hWalk
  have hScores (cycle : List E) (hc : cycle ∈ family) : 0 ≤ (cycle.map score).sum := by
    obtain ⟨hNonempty, hNodup, hClosed⟩ := hFamily cycle hc
    have hLen : cycle.length ≤ L := (cycle_length_le_flatten hc).trans (hPerm.length_eq ▸ hLength)
    exact hCycle cycle hLen hNonempty hNodup hClosed
      (fun e he => hPerm.mem_iff.1 (List.mem_flatten.2 ⟨cycle, hc, he⟩))
  rw [← (hPerm.map score).sum_eq, sum_map_flatten]
  apply List.sum_nonneg
  intro x hx
  obtain ⟨cycle, hc, rfl⟩ := List.mem_map.1 hx
  exact hScores cycle hc

end ClosedWalks

section CycleSwitches

open Lax902677Proofs.WalkCycles
variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem trace_edges_endpoints {walk : List (V × V)} {x y : V}
    (h : Traces Prod.fst Prod.snd walk x y) :
    walk.map Prod.fst ++ [y] = x :: walk.map Prod.snd := by
  induction walk generalizing x with
  | nil =>
    change x = y at h
    simp [h]
  | cons e rest ih =>
    change x = e.1 ∧ Traces Prod.fst Prod.snd rest e.2 y at h
    simp only [List.map_cons, List.cons_append, h.1]
    rw [ih h.2]

omit [Fintype V] [DecidableEq V] in
private theorem trace_closed_edges_rotate {walk : List (V × V)} {x : V}
    (h : Traces Prod.fst Prod.snd walk x x) :
    (walk.map Prod.fst).rotate 1 = walk.map Prod.snd := by
  cases walk with
  | nil => simp
  | cons e rest =>
    have hStart : x = e.1 := h.1
    have hSeq := trace_edges_endpoints h
    rw [hStart] at hSeq
    simp only [List.map_cons, List.cons_append, List.cons.injEq, true_and] at hSeq
    simpa only [List.map_cons, List.rotate_cons_succ, List.rotate_zero] using hSeq

omit [Fintype V] in
private theorem formPerm_closed_edge {walk : List (V × V)} {x : V}
    (hTrace : Traces Prod.fst Prod.snd walk x x) (hNodup : (walk.map Prod.fst).Nodup)
    {e : V × V} (he : e ∈ walk) :
    (walk.map Prod.fst).formPerm e.1 = e.2 := by
  obtain ⟨i, hi, hAt⟩ := List.getElem_of_mem he
  let rows := walk.map Prod.fst
  let cols := walk.map Prod.snd
  have hRow : i < rows.length := by simpa [rows] using hi
  have hCol : i < cols.length := by simpa [cols] using hi
  have hRot : rows.rotate 1 = cols := trace_closed_edges_rotate hTrace
  have hRotIndex : i < (rows.rotate 1).length := by simpa using hRow
  have hFirst : rows[i] = e.1 := by simp [rows, hAt]
  have hSecond : cols[i] = e.2 := by simp [cols, hAt]
  change rows.formPerm e.1 = e.2
  rw [← hFirst, ← hSecond, List.formPerm_apply_getElem rows hNodup i hRow]
  have hAt : (rows.rotate 1)[i] = cols[i] := by simp only [hRot]
  exact (List.getElem_rotate rows 1 i hRotIndex).symm.trans hAt

def switchCycle (M : Equiv.Perm V) (cycle : List (V × V)) : Equiv.Perm V :=
  ((cycle.map Prod.fst).formPerm).trans M

omit [Fintype V] in
theorem switchCycle_outside (M : Equiv.Perm V) (cycle : List (V × V)) (x : V)
    (h : x ∉ (cycle.map Prod.fst).toFinset) : switchCycle M cycle x = M x := by
  change M ((cycle.map Prod.fst).formPerm x) = M x
  rw [List.formPerm_apply_of_notMem (fun hx => h (List.mem_toFinset.2 hx))]

omit [Fintype V] in
theorem switchCycle_on_arc (M : Equiv.Perm V) {cycle : List (V × V)} {start : V}
    (hClosed : Traces Prod.fst Prod.snd cycle start start) (hNodup : (cycle.map Prod.fst).Nodup)
    {e : V × V} (he : e ∈ cycle) : switchCycle M cycle e.1 = M e.2 :=
  congrArg M (formPerm_closed_edge hClosed hNodup he)

omit [Fintype V] in
theorem switchCycle_supported (X : V → V → ℝ) (M : Equiv.Perm V) (hM : Supported X M)
    {cycle : List (V × V)} {start : V}
    (hClosed : Traces Prod.fst Prod.snd cycle start start) (hNodup : (cycle.map Prod.fst).Nodup)
    (hArcs : ∀ e ∈ cycle, 0 < X e.1 (M e.2)) :
    Supported X (switchCycle M cycle) := by
  intro x
  by_cases hx : x ∈ (cycle.map Prod.fst).toFinset
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    rw [switchCycle_on_arc M hClosed hNodup he]
    exact hArcs e he
  · rw [switchCycle_outside M cycle x hx]
    exact hM x

def classFlag (j i : ι) : ℝ := by
  classical
  exact if j = i then 1 else 0

def arcComparison (X : V → V → ℝ) (cls : V → V → ι) (M : Equiv.Perm V)
    (L : ℝ) (e : V × V) : ℝ :=
  ∑ i,
    let m := classMass X cls i
    let weight := param L m
    let x := weight * (classCount cls M i - m)
    let p := classFlag (cls e.1 (M e.2)) i
    let r := classFlag (cls e.1 (M e.1)) i
    weight * Real.sinh x * (p - r) + L * weight ^ 2 * Real.cosh x * (p + r)

omit [Fintype ι] [Fintype V] in
private theorem count_switch_rows (cls : V → V → ι) (E : Equiv.Perm V)
    {cycle : List (V × V)} (hNodup : (cycle.map Prod.fst).Nodup) (i : ι) :
    restrictedCount cls E (cycle.map Prod.fst).toFinset i =
      ∑ e ∈ cycle.toFinset, classFlag (cls e.1 (E e.1)) i := by
  classical
  have hImage : (cycle.map Prod.fst).toFinset = cycle.toFinset.image Prod.fst := by
    ext; simp
  have hInj := List.inj_on_of_nodup_map hNodup
  have hSum : restrictedCount cls E (cycle.map Prod.fst).toFinset i =
      ∑ x ∈ (cycle.map Prod.fst).toFinset, classFlag (cls x (E x)) i := by
    simp only [restrictedCount, classFlag, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hSum, hImage, sum_image]
  exact fun _ he _ he' hh => hInj (List.mem_toFinset.1 he) (List.mem_toFinset.1 he') hh

theorem simple_cycle_comparison (X : V → V → ℝ) (cls : V → V → ι) (M : Equiv.Perm V)
    (hM : Supported X M) (L : ℝ) (hL : 0 < L)
    (hMin : ∀ E : Equiv.Perm V, Supported X E →
      potential L (classMass X cls) (classCount cls M) ≤ potential L (classMass X cls) (classCount cls E))
    (cycle : List (V × V)) (start : V) (hClosed : Traces Prod.fst Prod.snd cycle start start)
    (hNodup : (cycle.map Prod.fst).Nodup) (hLen : (cycle.length : ℝ) ≤ L)
    (hArcs : ∀ e ∈ cycle, 0 < X e.1 (M e.2)) :
    0 ≤ (cycle.map (arcComparison X cls M L)).sum := by
  classical
  let E := switchCycle M cycle
  let S := (cycle.map Prod.fst).toFinset
  have hS : (S.card : ℝ) ≤ L := by
    rw [show S.card = cycle.length by simp [S, List.toFinset_card_of_nodup hNodup]]
    exact hLen
  have hLocal := short_switch_comparison X cls M E L hL S hS
    (fun x hx => switchCycle_outside M cycle x hx)
    (switchCycle_supported X M hM hClosed hNodup hArcs) hMin
  have hInsert (i : ι) : (∑ e ∈ cycle.toFinset, classFlag (cls e.1 (M e.2)) i) =
      restrictedCount cls E S i := by
    rw [count_switch_rows cls E hNodup]
    apply sum_congr rfl
    intro e he
    change _ = classFlag (cls e.1 (switchCycle M cycle e.1)) i
    rw [switchCycle_on_arc M hClosed hNodup (List.mem_toFinset.1 he)]
  have hRemove (i : ι) : (∑ e ∈ cycle.toFinset, classFlag (cls e.1 (M e.1)) i) =
      restrictedCount cls M S i := (count_switch_rows cls M hNodup i).symm
  rw [← List.sum_toFinset _ (List.Nodup.of_map Prod.fst hNodup)]
  unfold arcComparison
  rw [sum_comm]
  simpa only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← mul_sum, hInsert, hRemove] using hLocal

end CycleSwitches

section IndexedComparison

open Lax902677Proofs.WalkCycles

omit [Fintype V] in
private theorem linear_indexed_trace (k : ℕ) (walk : Fin (k + 1) → V) :
    Traces Prod.fst Prod.snd (List.ofFn (fun i : Fin k => (walk i.castSucc, walk i.succ)))
      (walk 0) (walk (Fin.last k)) := by
  induction k with
  | zero => simp [Traces, Fin.last]
  | succ k ih =>
    rw [List.ofFn_succ]
    exact ⟨rfl, ih (Fin.tail walk)⟩

omit [Fintype V] in
private theorem circular_indexed_trace (k : ℕ) (walk : Fin (k + 2) → V) :
    Traces Prod.fst Prod.snd (List.ofFn (fun i : Fin (k + 2) => (walk i, walk (i + 1))))
      (walk 0) (walk 0) := by
  let extended : Fin (k + 3) → V := Fin.snoc walk (walk 0)
  have hArcs (i : Fin (k + 2)) :
      (extended i.castSucc, extended i.succ) = (walk i, walk (i + 1)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [extended]
    · rw [finNext_castSucc]
      simp only [extended, Fin.snoc_castSucc, Fin.succ_castSucc]
  have hTrace := linear_indexed_trace (k + 2) extended
  have hZero : extended 0 = walk 0 := by
    change extended ((0 : Fin (k + 2)).castSucc) = walk 0
    simp [extended]
  have hEnd : extended (Fin.last (k + 2)) = walk 0 := by simp [extended]
  simpa only [hArcs, hZero, hEnd] using hTrace

variable [DecidableEq V]

set_option maxHeartbeats 800000 in
/-- Apply the actual cycle switches to the directed arcs in each rooted
closed walk. Walks containing a zero-mass arc contribute zero. -/
theorem weighted_walk_comparisons (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    (cls : V → V → ι) (M : Equiv.Perm V) (hM : Supported X M) (k : ℕ)
    (hMin : ∀ E : Equiv.Perm V, Supported X E →
      potential (k + 2 : ℕ) (classMass X cls) (classCount cls M) ≤
        potential (k + 2 : ℕ) (classMass X cls) (classCount cls E)) :
    let A : Matrix V V ℝ := fun x y => X x (M y)
    let score := arcComparison X cls M (k + 2 : ℕ)
    0 ≤ ∑ walk : Fin (k + 2) → V,
      circularWeight (1 : Fin (k + 2)) A walk * (∑ i, score (walk i, walk (i + 1))) := by
  dsimp only
  apply sum_nonneg
  intro walk _
  let A : Matrix V V ℝ := fun x y => X x (M y)
  let weight := circularWeight (1 : Fin (k + 2)) A walk
  have hWeight : 0 ≤ weight := prod_nonneg (fun _ _ => hX.nonnegative _ _)
  by_cases hZero : weight = 0
  · change 0 ≤ weight * _
    rw [hZero, zero_mul]
  apply mul_nonneg hWeight
  let edges := List.ofFn (fun i : Fin (k + 2) => (walk i, walk (i + 1)))
  let score := arcComparison X cls M (k + 2 : ℕ)
  have hTrace : Traces Prod.fst Prod.snd edges (walk 0) (walk 0) := circular_indexed_trace k walk
  have hLength : edges.length ≤ k + 2 := by simp [edges]
  have hEdge (e : V × V) (he : e ∈ edges) : 0 < X e.1 (M e.2) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
    apply lt_of_le_of_ne (hX.nonnegative _ _)
    intro hA
    exact hZero (Finset.prod_eq_zero (mem_univ i) hA.symm)
  have hCompare := closed_walk_comparison Prod.fst Prod.snd score (k + 2) edges (walk 0) hLength hTrace
    (fun cycle hLen _ hUnique ⟨start, hClosed⟩ hSub =>
      simple_cycle_comparison X cls M hM _ (by positivity) hMin cycle start hClosed hUnique
        (by exact_mod_cast hLen) (fun e he => hEdge e (hSub e he)))
  simpa only [edges, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using hCompare

end IndexedComparison

private theorem sum_weighted_arc_comparison (X : Matrix V V ℝ) (cls : V → V → ι)
    (M : Equiv.Perm V) (L : ℝ) (w : V × V → ℝ) :
    let m := classMass X cls
    let k := classCount cls M
    let P (i : ι) := ∑ e, w e * classFlag (cls e.1 (M e.2)) i
    let R (i : ι) := ∑ e, w e * classFlag (cls e.1 (M e.1)) i
    (∑ e, w e * arcComparison X cls M L e) =
      ∑ i, (param L (m i) * Real.sinh (param L (m i) * (k i - m i)) * (P i - R i) +
        L * (param L (m i)) ^ 2 * Real.cosh (param L (m i) * (k i - m i)) * (P i + R i)) := by
  dsimp only
  unfold arcComparison
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let d := param L (classMass X cls i) * (classCount cls M i - classMass X cls i)
  let a := param L (classMass X cls i) * Real.sinh d
  let b := L * (param L (classMass X cls i)) ^ 2 * Real.cosh d
  let p (e : V × V) := classFlag (cls e.1 (M e.2)) i
  let r (e : V × V) := classFlag (cls e.1 (M e.1)) i
  change (∑ e, w e * (a * (p e - r e) + b * (p e + r e))) = _
  have hTerm (e : V × V) :
      w e * (a * (p e - r e) + b * (p e + r e)) =
        (a * (w e * p e) - a * (w e * r e)) +
          (b * (w e * p e) + b * (w e * r e)) := by ring
  simp_rw [hTerm]
  simp only [sum_add_distrib, sum_sub_distrib, mul_sub, mul_add, mul_sum]
  simp only [d, a, b, p, r, mul_sub]

set_option maxHeartbeats 1200000 in
/-- The actual weighted walk comparison. Rotation and the return-path
identity compute its insertion and removal terms using matrix powers. -/
theorem matrix_averaged_comparison [DecidableEq V]
    (X : Matrix V V ℝ) (hX : DoublyStochastic X) (cls : V → V → ι) (M : Equiv.Perm V)
    (hM : Supported X M) (n : ℕ)
    (hMin : ∀ E : Equiv.Perm V, Supported X E →
      potential (n + 2 : ℕ) (classMass X cls) (classCount cls M) ≤
        potential (n + 2 : ℕ) (classMass X cls) (classCount cls E)) :
    let N : ℝ := Fintype.card V
    let A : Matrix V V ℝ := fun x y => X x (M y)
    let p := walkInsert X cls M (fun x y => N * (A ^ (n + 1)) y x)
    let r := walkRemove cls M (fun x => N * (A ^ (n + 2)) x x)
    let m := classMass X cls
    let k := classCount cls M
    0 ≤ ∑ i, (param (n + 2 : ℕ) (m i) * Real.sinh (param (n + 2 : ℕ) (m i) * (k i - m i)) *
        (p i - r i) + (n + 2 : ℕ) * (param (n + 2 : ℕ) (m i)) ^ 2 *
          Real.cosh (param (n + 2 : ℕ) (m i) * (k i - m i)) * (p i + r i)) := by
  classical
  dsimp only
  let N : ℝ := Fintype.card V
  let A : Matrix V V ℝ := fun x y => X x (M y)
  let score := arcComparison X cls M (n + 2 : ℕ)
  let w (e : V × V) := A e.1 e.2 * (N * (A ^ (n + 1)) e.2 e.1)
  have hWeighted := weighted_walk_comparisons X hX cls M hM n hMin
  change 0 ≤ ∑ walk : Fin (n + 2) → V, circularWeight (1 : Fin (n + 2)) A walk *
    (∑ i, score (walk i, walk (i + 1))) at hWeighted
  let f : V → V → ℝ := fun x y => score (x, y)
  have hRotation := circular_walk_averaging (1 : Fin (n + 2)) (fun x y => A x y) f
  have hMarginal := circular_initial_arc_weight_sum A f n
  have hCard : (Fintype.card (Fin (n + 2)) : ℝ) = ↑(n + 2) := by rw [Fintype.card_fin]
  have hTotal : 0 ≤ (↑(n + 2) : ℝ) * (∑ x, ∑ y, A x y * (A ^ (n + 1)) y x * f x y) :=
    hWeighted.trans_eq (hRotation.trans (congrArg₂ (· * ·) hCard hMarginal))
  have hSum : 0 ≤ ∑ x, ∑ y, A x y * (A ^ (n + 1)) y x * score (x, y) :=
    (mul_nonneg_iff_of_pos_left (show 0 < (↑(n + 2) : ℝ) by exact_mod_cast (show 0 < n + 2 by omega))).1 hTotal
  have hScaled : 0 ≤ ∑ e, w e * score e := by
    rw [Fintype.sum_prod_type]
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hFactor : (∑ x, ∑ y, w (x, y) * score (x, y)) =
        N * ∑ x, ∑ y, A x y * (A ^ (n + 1)) y x * score (x, y) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      dsimp only [w]
      ring
    rw [hFactor]
    exact mul_nonneg hN hSum
  rw [show (∑ e, w e * score e) = _ from
    sum_weighted_arc_comparison X cls M (n + 2 : ℕ) w] at hScaled
  have hInsert (i : ι) : (∑ e, w e * classFlag (cls e.1 (M e.2)) i) =
      walkInsert X cls M (fun x y => N * (A ^ (n + 1)) y x) i := by
    unfold walkInsert
    apply sum_congr rfl
    intro e _
    by_cases he : cls e.1 (M e.2) = i <;> simp [classFlag, he, w, A]
  have hRemove (i : ι) : (∑ e, w e * classFlag (cls e.1 (M e.1)) i) =
      walkRemove cls M (fun x => N * (A ^ (n + 2)) x x) i := by
    rw [Fintype.sum_prod_type, walkRemove]
    apply sum_congr rfl
    intro x _
    change (∑ y, A x y * (N * (A ^ (n + 1)) y x) * classFlag (cls x (M x)) i) =
      classFlag (cls x (M x)) i * (N * (A ^ (n + 2)) x x)
    rw [pow_succ' A (n + 1), Matrix.mul_apply]
    simp only [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  simpa only [hInsert, hRemove] using hScaled

/-- The explicit discrepancy bound from the entrywise power bounds and
the weighted walk comparison for the chosen support matching. -/
theorem matching_discrepancy_of_matrix_walks [DecidableEq V]
    (X : V → V → ℝ) (hX : DoublyStochastic X) (cls : V → V → ι) (M : Equiv.Perm V)
    (L : ℕ) (hL : 1 ≤ L) (hN : 2 ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    let A : Matrix V V ℝ := fun x y => X x (M y)
    let p := walkInsert X cls M (fun x y => N * (A ^ (L - 1)) y x)
    let r := walkRemove cls M (fun x => N * (A ^ L) x x)
    let m := classMass X cls
    let k := classCount cls M
    (∀ x y, |(A ^ (L - 1)) y x - 1 / N| ≤ 1 / N ^ 10) →
    (∀ x, |(A ^ L) x x - 1 / N| ≤ 1 / N ^ 10) →
    (0 ≤ ∑ i, (param L (m i) * Real.sinh (param L (m i) * (k i - m i)) * (p i - r i) +
      L * (param L (m i)) ^ 2 * Real.cosh (param L (m i) * (k i - m i)) * (p i + r i))) →
    ∀ i, |k i - m i| ≤ scale L (m i) * Real.log (8 * (Fintype.card ι : ℝ)) := by
  dsimp only
  intro hP hR hAverage
  let N : ℝ := Fintype.card V
  let A : Matrix V V ℝ := fun x y => X x (M y)
  have hNpos : 0 < N := Nat.cast_pos.2 (by omega)
  have hPF (x y : V) : |N * (A ^ (L - 1)) y x - 1| ≤ 1 / N ^ 9 :=
    scaled_mixing_error hNpos (hP x y)
  have hRF (x : V) : |N * (A ^ L) x x - 1| ≤ 1 / N ^ 9 :=
    scaled_mixing_error hNpos (hR x)
  exact matching_discrepancy_of_walk_averages X hX cls M (L : ℝ) (by exact_mod_cast hL) hN
    (walkInsert X cls M (fun x y => N * (A ^ (L - 1)) y x))
    (walkRemove cls M (fun x => N * (A ^ L) x x))
    (walkInsert_relative_error X hX cls M _ _ hPF) (walkRemove_relative_error cls M _ _ hRF)
    hAverage

section SpectralMixing

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 800000

variable [DecidableEq V]

def averageMatrix : Matrix V V ℝ := fun _ _ => 1 / (Fintype.card V : ℝ)

/-- The centered operator norm is the norm on the complement of the constant
direction, expressed as a supremum bound over all vectors with zero sum. -/
theorem centered_norm_le_iff (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    (hN : 0 < Fintype.card V) {c : ℝ} (hc : 0 ≤ c) :
    ‖X - averageMatrix‖ ≤ c ↔
      ∀ v : EuclideanSpace ℝ V, (∑ i, v i) = 0 →
        ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X v‖ ≤ c * ‖v‖ := by
  let N : ℝ := Fintype.card V
  let J : Matrix V V ℝ := averageMatrix
  let T := Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ)
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  have hAverage (v : EuclideanSpace ℝ V) :
      T J v = WithLp.toLp 2 (fun _ => (1 / N) * ∑ i, v i) := by
    apply WithLp.ofLp_injective
    funext i
    change (WithLp.ofLp (T J v)) i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    change (∑ j, (1 / N) * v j) = (1 / N) * ∑ j, v j
    exact (mul_sum _ _ _).symm
  have hConstant (μ : ℝ) :
      T X (WithLp.toLp 2 (fun _ => μ)) = WithLp.toLp 2 (fun _ => μ) := by
    apply WithLp.ofLp_injective
    funext i
    change (WithLp.ofLp (T X (WithLp.toLp 2 (fun _ => μ)))) i = _
    rw [Matrix.ofLp_toEuclideanCLM]
    change (∑ j, X i j * μ) = μ
    rw [← sum_mul, hX.rows, one_mul]
  change ‖X - J‖ ≤ c ↔ ∀ v : EuclideanSpace ℝ V, (∑ i, v i) = 0 → ‖T X v‖ ≤ c * ‖v‖
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  change ‖T (X - J)‖ ≤ c ↔ ∀ v : EuclideanSpace ℝ V, (∑ i, v i) = 0 → ‖T X v‖ ≤ c * ‖v‖
  constructor
  · intro h v hv
    have hJ : T J v = 0 := by
      rw [hAverage, hv, mul_zero]
      rfl
    have hEquality : T (X - J) v = T X v := by
      rw [map_sub, sub_apply, hJ, sub_zero]
    rw [← hEquality]
    exact ((T (X - J)).le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hc (fun v => ?_)
    let μ := (1 / N) * ∑ i, v i
    let u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ => μ)
    let w := v - u
    have hw : (∑ i, w i) = 0 := by
      change (∑ i, (v i - μ)) = 0
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      change (∑ i, v i) - N * ((1 / N) * ∑ i, v i) = 0
      field_simp [hNpos.ne']
      ring
    have hOrth : inner ℝ w u = 0 := by
      change (∑ i, μ * w i) = 0
      rw [← mul_sum, hw, mul_zero]
    have hSum : w + u = v := sub_add_cancel _ _
    have hNormSq := norm_add_sq_eq_norm_sq_add_norm_sq_real hOrth
    rw [hSum] at hNormSq
    have hNorm : ‖w‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
    have hEquality : T (X - J) v = T X w := by
      rw [map_sub, sub_apply, hAverage]
      change T X v - u = T X (v - u)
      rw [map_sub, hConstant]
    rw [hEquality]
    exact (h w hw).trans (mul_le_mul_of_nonneg_left hNorm hc)

def columnRelabel (X : Matrix V V ℝ) (M : Equiv.Perm V) : Matrix V V ℝ :=
  X.submatrix id M

theorem columnRelabel_norm (X : Matrix V V ℝ) (M : Equiv.Perm V) :
    ‖columnRelabel X M‖ = ‖X‖ := by
  have hle (B : Matrix V V ℝ) (P : Equiv.Perm V) : ‖columnRelabel B P‖ ≤ ‖B‖ := by
    have he : columnRelabel B P = B * (Equiv.Perm.permMatrix ℝ (P⁻¹)) :=
      (PEquiv.mul_toMatrix_toPEquiv B P.symm).symm
    rw [he]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Matrix.permMatrix_l2_opNorm_le (P⁻¹)) (norm_nonneg B))
  apply le_antisymm (hle X M)
  have hInv : columnRelabel (columnRelabel X M) M.symm = X := by
    ext x y
    simp [columnRelabel]
  simpa only [hInv] using hle (columnRelabel X M) M.symm

omit [DecidableEq V] in
theorem columnRelabel_stochastic (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    (M : Equiv.Perm V) : DoublyStochastic (columnRelabel X M) := by
  refine ⟨fun x y => hX.nonnegative x (M y), ?_, fun y => hX.columns (M y)⟩
  intro x
  change (∑ y, X x (M y)) = 1
  exact (Fintype.sum_bijective M M.bijective _ _ (fun _ => rfl)).trans (hX.rows x)

theorem centered_columnRelabel_norm (X : Matrix V V ℝ) (M : Equiv.Perm V) :
    ‖columnRelabel X M - averageMatrix‖ = ‖X - averageMatrix‖ := by
  have h : columnRelabel X M - averageMatrix = columnRelabel (X - averageMatrix) M := rfl
  rw [h, columnRelabel_norm]

private theorem centered_pow (A J : Matrix V V ℝ) (hAJ : A * J = J) (hJA : J * A = J)
    (hJJ : J * J = J) (t : ℕ) (ht : 0 < t) : (A - J) ^ t = A ^ t - J := by
  have hPowJ (s : ℕ) : A ^ s * J = J := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ, mul_assoc, hAJ, ih]
  induction t with
  | zero => omega
  | succ s ih =>
    by_cases hs : s = 0
    · subst s
      simp
    · rw [pow_succ, ih (Nat.pos_of_ne_zero hs), sub_mul, mul_sub, mul_sub, hPowJ, hJA, hJJ, ← pow_succ]
      abel

private theorem entry_abs_le_l2 (A : Matrix V V ℝ) (x y : V) : |A x y| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single y 1)
  have he : ‖e‖ = 1 := by simp [e]
  have hVec := A.l2_opNorm_mulVec e
  have hEntry := PiLp.norm_apply_le ((EuclideanSpace.equiv V ℝ).symm (A.mulVec e.ofLp)) x
  have hCoord : ((EuclideanSpace.equiv V ℝ).symm (A.mulVec e.ofLp)) x = A x y := by
    change (A.mulVec (Pi.single y 1)) x = A x y
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hCoord, Real.norm_eq_abs] at hEntry
  exact hEntry.trans (by simpa only [he, mul_one] using hVec)

/-- The centered operator premise bounds every entry of a long matrix power.
The constant direction is removed by the uniform projection. -/
theorem stochastic_mixing_entrywise (A : Matrix V V ℝ) (hA : DoublyStochastic A)
    (hN : 0 < Fintype.card V) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hGap : ‖A - averageMatrix‖ ≤ 1 - g) {t : ℕ} (ht : 0 < t)
    (hLong : 10 * g⁻¹ * Real.log (Fintype.card V : ℝ) ≤ (t : ℝ)) (x y : V) :
    |(A ^ t) x y - 1 / (Fintype.card V : ℝ)| ≤ 1 / (Fintype.card V : ℝ) ^ 10 := by
  let N : ℝ := Fintype.card V
  let J : Matrix V V ℝ := averageMatrix
  have hNpos : 0 < N := Nat.cast_pos.2 hN
  have hAJ : A * J = J := by
    ext i j
    change (∑ k, A i k * (1 / N)) = 1 / N
    rw [← sum_mul, hA.rows, one_mul]
  have hJA : J * A = J := by
    ext i j
    change (∑ k, (1 / N) * A k j) = 1 / N
    rw [← mul_sum, hA.columns, mul_one]
  have hJJ : J * J = J := by
    ext i j
    change (∑ _k : V, (1 / N) * (1 / N)) = 1 / N
    rw [sum_const, nsmul_eq_mul]
    change N * ((1 / N) * (1 / N)) = 1 / N
    field_simp [hNpos.ne']
  have hNorm : ‖(A - J) ^ t‖ ≤ (1 - g) ^ t :=
    (norm_pow_le' (A - J) ht).trans (pow_le_pow_left₀ (norm_nonneg _) hGap t)
  have hEntry := (entry_abs_le_l2 ((A - J) ^ t) x y).trans hNorm
  rw [centered_pow A J hAJ hJA hJJ t ht] at hEntry
  exact hEntry.trans (spectral_decay_numeric hNpos hg hg₁ t hLong)

theorem column_mixing_of_centered_gap (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    (M : Equiv.Perm V) (hN : 0 < Fintype.card V) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hGap : ‖X - averageMatrix‖ ≤ 1 - g) {t : ℕ} (ht : 0 < t)
    (hLong : 10 * g⁻¹ * Real.log (Fintype.card V : ℝ) ≤ (t : ℝ)) (x y : V) :
    |(columnRelabel X M ^ t) x y - 1 / (Fintype.card V : ℝ)| ≤ 1 / (Fintype.card V : ℝ) ^ 10 :=
  stochastic_mixing_entrywise (columnRelabel X M) (columnRelabel_stochastic X hX M)
    hN hg hg₁ (by rwa [centered_columnRelabel_norm]) ht hLong x y

set_option maxHeartbeats 1800000 in
/-- Quantitative matching discrepancy with the centered Euclidean operator
norm formulation of the spectral gap. -/
theorem exists_matching_discrepancy_of_centered_gap
    (X : Matrix V V ℝ) (hX : DoublyStochastic X) (cls : V → V → ι)
    (hN : 2 ≤ Fintype.card V) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hGap : ‖X - averageMatrix‖ ≤ 1 - g) (L : ℕ) (hL : 2 ≤ L)
    (hLong : 10 * g⁻¹ * Real.log (Fintype.card V : ℝ) ≤ (↑(L - 1) : ℝ)) :
    ∃ M : Equiv.Perm V, Supported X M ∧
      ∀ i, |classCount cls M i - classMass X cls i| ≤
        scale L (classMass X cls i) * Real.log (8 * (Fintype.card ι : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, L = n + 2 := ⟨L - 2, by omega⟩
  obtain ⟨M, hM, hMin⟩ := exists_potential_minimizer X hX cls (n + 2 : ℕ)
  refine ⟨M, hM, ?_⟩
  have hP : n + 2 - 1 = n + 1 := by omega
  have hNpos : 0 < Fintype.card V := by omega
  have hMixP := column_mixing_of_centered_gap X hX M hNpos hg hg₁ hGap
    (t := n + 2 - 1) (by omega) hLong
  have hLongR : 10 * g⁻¹ * Real.log (Fintype.card V : ℝ) ≤ (↑(n + 2) : ℝ) :=
    hLong.trans (by exact_mod_cast Nat.sub_le (n + 2) 1)
  have hMixR := column_mixing_of_centered_gap X hX M hNpos hg hg₁ hGap
    (t := n + 2) (by omega) hLongR
  have hAverage := matrix_averaged_comparison X hX cls M hM n hMin
  exact matching_discrepancy_of_matrix_walks X hX cls M (n + 2) (by omega) hN
    (fun x y => hMixP y x) (fun x => hMixR x x) (by simpa only [hP] using hAverage)

def roundingLength (N : ℕ) (g : ℝ) : ℕ :=
  1 + ⌈10 * g⁻¹ * Real.log N⌉₊

/-- The manuscript's rounding length and exact discrepancy constant in the
centered Euclidean-operator-norm formulation. -/
theorem quantitative_rounding (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    (cls : V → V → ι) (hN : 2 ≤ Fintype.card V) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hGap : ‖X - averageMatrix‖ ≤ 1 - g) :
    ∃ M : Equiv.Perm V, Supported X M ∧
      ∀ i, |classCount cls M i - classMass X cls i| ≤
        scale (roundingLength (Fintype.card V) g) (classMass X cls i) *
          Real.log (8 * (Fintype.card ι : ℝ)) := by
  let x := 10 * g⁻¹ * Real.log (Fintype.card V : ℝ)
  have hNreal : (1 : ℝ) < Fintype.card V := by exact_mod_cast (show 1 < Fintype.card V by omega)
  have hx : 0 < x := mul_pos (mul_pos (by norm_num) (inv_pos.2 hg)) (Real.log_pos hNreal)
  apply exists_matching_discrepancy_of_centered_gap X hX cls hN hg hg₁ hGap
  · change 2 ≤ 1 + ⌈x⌉₊
    have hceil : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx
    omega
  · change x ≤ (↑(1 + ⌈x⌉₊ - 1) : ℝ)
    simpa only [Nat.add_sub_cancel_left] using Nat.le_ceil x

/-- Quantitative rounding under the variational spectral-gap hypothesis on
the orthogonal complement of the constant vector. -/
theorem quantitative_rounding_of_mean_zero (X : Matrix V V ℝ) (hX : DoublyStochastic X)
    (cls : V → V → ι) (hN : 2 ≤ Fintype.card V) {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (hGap : ∀ v : EuclideanSpace ℝ V, (∑ i, v i) = 0 →
      ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) X v‖ ≤ (1 - g) * ‖v‖) :
    ∃ M : Equiv.Perm V, Supported X M ∧
      ∀ i, |classCount cls M i - classMass X cls i| ≤
        scale (roundingLength (Fintype.card V) g) (classMass X cls i) *
          Real.log (8 * (Fintype.card ι : ℝ)) :=
  quantitative_rounding X hX cls hN hg hg₁
    ((centered_norm_le_iff X hX (by omega) (sub_nonneg.2 hg₁)).2 hGap)

end SpectralMixing

end

end Lax902677Proofs.Discrepancy
