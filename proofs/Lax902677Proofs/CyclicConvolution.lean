import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! Parseval and a centred convolution estimate for the compact dense matching proof. -/

open Finset
open scoped BigOperators ComplexConjugate ZMod

namespace Lax902677Proofs.CyclicConvolution

variable {n : ℕ} [NeZero n]

noncomputable section

private theorem conj_character (a : ZMod n) : conj (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← ZMod.stdAddChar_apply]

private theorem character_sum (t : ZMod n) : (∑ i : ZMod n, ZMod.stdAddChar (t*i)) =
    if t = 0 then (n : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

theorem dft_inner (f g : ZMod n → ℂ) :
    (∑ k, conj (𝓕 f k) * 𝓕 g k) = (n : ℂ) * ∑ x, conj (f x) * g x := by
  have hConj (k : ZMod n) : conj (𝓕 f k) = ∑ x, ZMod.stdAddChar (x*k) * conj (f x) := by
    rw [ZMod.dft_apply, map_sum]
    simp only [smul_eq_mul, map_mul, conj_character, neg_neg]
  have hInv (x : ZMod n) : (∑ k, ZMod.stdAddChar (x*k) * 𝓕 g k) = (n : ℂ) * g x := by
    have h := congrFun (ZMod.dft_dft g) (-x)
    rw [ZMod.dft_apply] at h
    simpa only [mul_neg, neg_neg, smul_eq_mul, mul_comm x] using h
  simp_rw [hConj, sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = conj (f x) * ∑ k, ZMod.stdAddChar (x*k) * 𝓕 g k := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [hInv]; ring

theorem parseval (f : ZMod n → ℂ) :
    (∑ k, ‖𝓕 f k‖^2) = (n : ℝ) * ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  exact dft_inner f f

def convolution {K : Type*} [Semiring K] (f g : ZMod n → K) (z : ZMod n) : K :=
  ∑ x, f x * g (z-x)

theorem dft_convolution (f g : ZMod n → ℂ) (k : ZMod n) :
    𝓕 (convolution f g) k = 𝓕 f k * 𝓕 g k := by
  rw [ZMod.dft_apply (convolution f g), ZMod.dft_apply f, ZMod.dft_apply g]
  simp only [smul_eq_mul]
  rw [sum_mul]
  simp_rw [convolution, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply Fintype.sum_equiv (Equiv.subRight x)
  intro z
  change ZMod.stdAddChar (-(z*k)) * (f x * g (z-x)) =
    (ZMod.stdAddChar (-(x*k)) * f x) * (ZMod.stdAddChar (-((z-x)*k)) * g (z-x))
  rw [show -(z*k) = -(x*k) + -((z-x)*k) by ring, AddChar.map_add_eq_mul]
  ring

theorem dft_constant (c : ℂ) (k : ZMod n) :
    𝓕 (fun _ : ZMod n => c) k = if k = 0 then (n : ℂ)*c else 0 := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, ← sum_mul]
  have h : (∑ x : ZMod n, ZMod.stdAddChar (-(x*k))) = if k = 0 then (n : ℂ) else 0 := by
    calc
      _ = ∑ x : ZMod n, ZMod.stdAddChar ((-k)*x) := by
        apply sum_congr rfl
        intro x _
        congr 1
        ring
      _ = if -k = 0 then (n : ℂ) else 0 := character_sum (-k)
      _ = _ := by simp only [neg_eq_zero]
  rw [h]
  split_ifs <;> ring

def centeredConvolution {K : Type*} [Field K] (f g : ZMod n → K) : ZMod n → K :=
  fun z => convolution f g z - ((∑ x, f x)*(∑ y, g y))/(n : K)

theorem dft_centeredConvolution (f g : ZMod n → ℂ) (k : ZMod n) :
    𝓕 (centeredConvolution f g) k = if k = 0 then 0 else 𝓕 f k * 𝓕 g k := by
  let c : ℂ := ((∑ x : ZMod n, f x)*(∑ y : ZMod n, g y))/(n : ℂ)
  let h : ZMod n → ℂ := fun _ => c
  have heq : centeredConvolution f g = convolution f g - h := rfl
  have hDFT : 𝓕 h k = if k = 0 then (n : ℂ)*c else 0 := dft_constant c k
  rw [heq, map_sub, Pi.sub_apply, dft_convolution, hDFT]
  split_ifs with h
  · subst k
    rw [ZMod.dft_apply_zero, ZMod.dft_apply_zero]
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    dsimp only [c]
    field_simp
    simp
  · simp

/-- The centred convolution operator has squared norm at most the maximum
nontrivial Fourier multiplier squared. -/
theorem centered_convolution_energy (f g : ZMod n → ℂ) {B : ℝ}
    (hFourier : ∀ k ≠ 0, ‖𝓕 g k‖ ≤ B) :
    (∑ x, ‖centeredConvolution f g x‖^2) ≤ B^2 * ∑ x, ‖f x‖^2 := by
  have hFour : (∑ k, ‖𝓕 (centeredConvolution f g) k‖^2) ≤ B^2 * ∑ k, ‖𝓕 f k‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [dft_centeredConvolution]
    by_cases hk : k = 0
    · simp [hk]; positivity
    · rw [if_neg hk, norm_mul, mul_pow, mul_comm (B^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFourier k hk) 2) (sq_nonneg _)
  rw [parseval, parseval] at hFour
  rw [mul_left_comm] at hFour
  exact le_of_mul_le_mul_left hFour (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

theorem centered_convolution_energy_real (f g : ZMod n → ℝ) {B : ℝ}
    (hFourier : ∀ k ≠ 0, ‖𝓕 (fun z => (g z : ℂ)) k‖ ≤ B) :
    (∑ x, (centeredConvolution f g x)^2) ≤ B^2 * ∑ x, (f x)^2 := by
  have h := centered_convolution_energy (fun z => (f z : ℂ)) (fun z => (g z : ℂ)) hFourier
  have hCenter (x : ZMod n) : centeredConvolution (fun z => (f z : ℂ)) (fun z => (g z : ℂ)) x =
      Complex.ofReal (centeredConvolution (K := ℝ) f g x) := by
    simp [centeredConvolution, convolution, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div]
  simp only [hCenter, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

end

end Lax902677Proofs.CyclicConvolution
