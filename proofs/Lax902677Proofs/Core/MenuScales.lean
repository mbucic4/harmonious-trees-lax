import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The signed-menu catalogue has enough successes uniformly at the dense scales. -/

open Filter
open scoped Topology

namespace Lax902677Proofs.CompactDense

noncomputable section

theorem eventually_polynomial_exp_small (q : ℕ) {α c ε : ℝ} (hα : 0 < α)
    (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^q*Real.exp (-c*(n : ℝ)^α) < ε := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hPow := (tendsto_rpow_atTop hα).comp hN
  have hTail := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((q : ℝ)/α) c hc).comp hPow
  filter_upwards [hTail.eventually (gt_mem_nhds hε)] with n hn
  change ((n : ℝ)^α)^((q : ℝ)/α)*Real.exp (-c*(n : ℝ)^α) < ε at hn
  rw [← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)),
    show α*((q : ℝ)/α)=(q : ℝ) by field_simp,Real.rpow_natCast] at hn
  exact hn

theorem dense_menu_mass_bound {b a p N : ℝ} (hN : 0 < N) (ha : 0 ≤ a)
    (hp : N^(-b)/2 ≤ p) : (a/1024)*N^(-10*b) ≤ a*p^10 := by
  have hPower := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ N^(-b)/2 by positivity) hp 10) ha
  refine (show (a/1024)*N^(-10*b) = a*(N^(-b)/2)^10 by
    rw [div_pow,← Real.rpow_natCast (N^(-b)) (10 : ℕ),← Real.rpow_mul hN.le]
    rw [show (-b)*(↑(10:ℕ) : ℝ) = -10*b by push_cast; ring]
    ring).trans_le hPower

theorem eventually_signed_menu_scale {b a K ε : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000)
    (ha : 0 < a) (hK : 0 < K) (hTolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ)^(-b)/2 ≤ p →
      (n : ℝ)^(1-15*b) < (n : ℝ)*(a*p^10)/4 ∧
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(a*p^10)^2/(64*K^2)))) < ε := by
  let A := a/1024
  let C := A^2/(64*K^2)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hLarge : ∀ᶠ n : ℕ in atTop, 8/A ≤ (n : ℝ)^(5*b) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 5*b)).comp hN).eventually (eventually_ge_atTop _)
  have hε : (0 : ℝ) < ε/(2*7^10) := by positivity
  have hα : 0 < 1-20*b := by linarith
  filter_upwards [hLarge,eventually_ge_atTop (1 : ℕ),eventually_polynomial_exp_small 10 hα hC hε] with
    n hPow hn hTail
  intro p hp
  let N : ℝ := n
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hP := dense_menu_mass_bound hN₀ ha.le hp
  have hPow' : 8 ≤ A*N^(5*b) := by
    have hh := (div_le_iff₀ hA).mp hPow
    simpa only [mul_comm] using hh
  constructor
  · have hBig := mul_le_mul_of_nonneg_left hP hN₀.le
    have hClose : 8*N^(1-15*b) ≤ A*N^(1-10*b) := by
      have h := mul_le_mul_of_nonneg_right hPow' (show 0 ≤ N^(1-15*b) by positivity)
      calc
        _ ≤ (A*N^(5*b))*N^(1-15*b) := h
        _ = _ := by rw [mul_assoc,← Real.rpow_add hN₀]; congr 2 <;> ring
    have hExp : N*(A*N^(-10*b)) = A*N^(1-10*b) := by
      calc
        _ = A*(N^(1 : ℝ)*N^(-10*b)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hN₀]; congr 2 <;> ring
    change N*(A*N^(-10*b)) ≤ N*(a*p^10) at hBig
    rw [hExp] at hBig
    have hpos : 0 < N^(1-15*b) := Real.rpow_pos_of_pos hN₀ _
    linarith
  · have hSquare := pow_le_pow_left₀ (show 0 ≤ A*N^(-10*b) by positivity) hP 2
    have hExponent : C*N^(1-20*b) ≤ N*(a*p^10)^2/(64*K^2) := by
      have hPow₂ : (N^(-10*b))^2 = N^(-20*b) := by
        rw [← Real.rpow_natCast (N^(-10*b)) (2 : ℕ),← Real.rpow_mul hN₀.le]
        congr 1
        push_cast
        ring
      calc
        _ = C*(N^(1 : ℝ)*N^(-20*b)) := by rw [← Real.rpow_add hN₀]; congr 2 <;> ring
        _ = N*(A*N^(-10*b))^2/(64*K^2) := by rw [Real.rpow_one,mul_pow,hPow₂]; unfold C; ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSquare hN₀.le) (by positivity)
    have hExp := Real.exp_le_exp.mpr (neg_le_neg hExponent)
    have hPolynomial : (1+6*N)^10 ≤ (7*N)^10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    calc
      _ ≤ (7*N)^10*(2*Real.exp (-(C*N^(1-20*b)))) :=
        mul_le_mul hPolynomial (mul_le_mul_of_nonneg_left hExp (by norm_num))
          (by positivity) (by positivity)
      _ = (2*7^10)*(N^10*Real.exp (-C*N^(1-20*b))) := by rw [mul_pow]; ring
      _ < _ := by
        have h := mul_lt_mul_of_pos_left hTail (show 0 < (2*7^10 : ℝ) by positivity)
        exact h.trans_eq (by field_simp)

end

end Lax902677Proofs.CompactDense
