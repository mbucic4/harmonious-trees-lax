import Lax902677Proofs.HallPaigeFanProbability

open Finset
open scoped BigOperators

namespace Lax902677Proofs.DenseExact

noncomputable section

def FiniteLaw.expect {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

theorem FiniteLaw.expect_le {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : μ.expect f ≤ μ.expect g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonnegative x))

@[simp] theorem FiniteLaw.expect_const {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (c : ℝ) :
    μ.expect (fun _ => c) = c := by
  rw [FiniteLaw.expect, ← Finset.sum_mul, μ.total, one_mul]

theorem FiniteLaw.expect_add {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  simp only [FiniteLaw.expect, mul_add, sum_add_distrib]

theorem FiniteLaw.expect_sub {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun x => f x - g x) = μ.expect f - μ.expect g := by
  simp only [FiniteLaw.expect, mul_sub, sum_sub_distrib]

theorem FiniteLaw.expect_mul_left {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.expect (fun x => a*f x) = a * μ.expect f := by
  unfold FiniteLaw.expect
  rw [mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by ring)

theorem FiniteLaw.expect_mul_right {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.expect (fun x => f x*a) = μ.expect f * a := by
  rw [mul_comm _ a, ← μ.expect_mul_left]
  exact congrArg μ.expect (funext (fun x => mul_comm (f x) a))

theorem FiniteLaw.expect_map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : FiniteLaw Ω)
    (g : Ω → Ω') (f : Ω' → ℝ) : (μ.map g).expect f = μ.expect (f ∘ g) := by
  classical
  change (∑ y, (∑ x, if g x = y then μ.weight x else 0)*f y) = _
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq, if_pos (mem_univ _)]
  rfl

theorem FiniteLaw.expect_pair {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : FiniteLaw Ω)
    (ν : FiniteLaw Ω') (f : Ω × Ω' → ℝ) :
    (μ.pair ν).expect f = μ.expect (fun x => ν.expect (fun y => f (x,y))) := by
  unfold FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_sum]
  exact Finset.sum_congr rfl (fun y _ => by simp only [FiniteLaw.pair]; ring)

theorem FiniteLaw.expect_product_cons {C : Type*} [Fintype C] (n : ℕ) (μ : FiniteLaw C)
    (f : (Fin (n+1) → C) → ℝ) :
    (FiniteLaw.product (fun _ : Fin (n+1) => μ)).expect f =
      μ.expect (fun c => (FiniteLaw.product (fun _ : Fin n => μ)).expect (fun x => f (Fin.cons c x))) := by
  unfold FiniteLaw.expect
  let e : (Fin (n+1) → C) ≃ C × (Fin n → C) := (Fin.consEquiv (fun _ : Fin (n+1) => C)).symm
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type' (fun c x => μ.weight c *
    ((FiniteLaw.product (fun _ : Fin n => μ)).weight x * f (Fin.cons c x)))]
  apply Fintype.sum_equiv e
  intro x
  change (∏ i : Fin (n+1), μ.weight (x i))*f x =
    μ.weight (x 0) * ((∏ i : Fin n, μ.weight (x i.succ))*f (Fin.cons (x 0) (Fin.tail x)))
  rw [Fin.prod_univ_succ, Fin.cons_self_tail, mul_assoc]

private theorem bounded_centered_exp {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f : Ω → ℝ)
    {C t : ℝ} (hC : 0 < C) (ht : 0 ≤ t) (ht₁ : t*C ≤ 1)
    (hRange : ∀ x y, |f x-f y| ≤ C) :
    μ.expect (fun x => Real.exp (t*(f x-μ.expect f))) ≤ Real.exp ((t*C)^2) := by
  let z (x : Ω) := (f x-μ.expect f)/C
  have hMean : μ.expect z = 0 := by
    simp only [z, div_eq_mul_inv, μ.expect_mul_right, μ.expect_sub, μ.expect_const, sub_self, zero_mul]
  have hAbs (x : Ω) : |z x| ≤ 1 := by
    have hL : f x - C ≤ μ.expect f := by
      rw [← μ.expect_const (f x-C)]
      exact μ.expect_le (fun y => by linarith [(abs_le.1 (hRange x y)).2])
    have hU : μ.expect f ≤ f x + C := by
      rw [← μ.expect_const (f x+C)]
      exact μ.expect_le (fun y => by linarith [(abs_le.1 (hRange x y)).1])
    rw [show |z x| = |f x-μ.expect f|/C by simp only [z, abs_div, abs_of_pos hC]]
    apply (div_le_one hC).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hExp := weighted_centered_exp μ z hMean hAbs (mul_nonneg ht hC.le) ht₁
  have hFn : (fun x => Real.exp (t*(f x-μ.expect f))) = (fun x => Real.exp (t*C*z x)) := by
    funext x
    congr 1
    dsimp only [z]
    field_simp [hC.ne']
  rw [hFn]
  exact hExp

def CoordinateLipschitz {I C : Type*} (f : (I → C) → ℝ) (bound : ℝ) : Prop :=
  ∀ i x y, (∀ j ≠ i, x j = y j) → |f x - f y| ≤ bound

theorem product_moment_of_single {C : Type*} [Fintype C]
    (μ : FiniteLaw C) (n : ℕ) (f : (Fin n → C) → ℝ) {bound t scale : ℝ}
    (hSingle : ∀ g : C → ℝ, (∀ x y, |g x - g y| ≤ bound) →
      μ.expect (fun x => Real.exp (t*(g x-μ.expect g))) ≤ Real.exp scale)
    (hLipschitz : CoordinateLipschitz f bound) :
    let law := FiniteLaw.product (fun _ : Fin n => μ)
    law.expect (fun x => Real.exp (t*(f x-law.expect f))) ≤ Real.exp ((n : ℝ)*scale) := by
  classical
  induction n with
  | zero =>
    let base : Fin 0 → C := fun i => Fin.elim0 i
    let law := FiniteLaw.product (fun _ : Fin 0 => μ)
    have hConst (x : Fin 0 → C) : x = base := funext (fun i => Fin.elim0 i)
    have hFn : f = (fun _ => f base) := funext (fun x => congrArg f (hConst x))
    have hMean := (congrArg law.expect hFn).trans (law.expect_const _)
    change law.expect _ ≤ _
    have hExp : (fun x => Real.exp (t*(f x-law.expect f))) = (fun _ => 1) := by
      funext x
      rw [hMean, hConst x, sub_self, mul_zero, Real.exp_zero]
    rw [hExp, law.expect_const]
    simp
  | succ n ih =>
    let tailLaw := FiniteLaw.product (fun _ : Fin n => μ)
    let g (c : C) := tailLaw.expect (fun x => f (Fin.cons c x))
    let law := FiniteLaw.product (fun _ : Fin (n+1) => μ)
    have hMean : law.expect f = μ.expect g := μ.expect_product_cons n f
    have hHead (a b : C) : |g a-g b| ≤ bound := by
      apply abs_le.2
      have hOne (x : Fin n → C) : |f (Fin.cons a x)-f (Fin.cons b x)| ≤ bound := by
        apply hLipschitz 0
        intro j hj
        refine Fin.cases (fun hz => (hz rfl).elim) (fun _ _ => rfl) j hj
      have hUpper : g a ≤ g b + bound := by
        rw [show g b + bound = tailLaw.expect (fun x => f (Fin.cons b x)+bound) by
          rw [tailLaw.expect_add, tailLaw.expect_const]]
        exact tailLaw.expect_le (fun x => by linarith [(abs_le.1 (hOne x)).2])
      have hLower : g b ≤ g a + bound := by
        rw [show g a + bound = tailLaw.expect (fun x => f (Fin.cons a x)+bound) by
          rw [tailLaw.expect_add, tailLaw.expect_const]]
        exact tailLaw.expect_le (fun x => by linarith [(abs_le.1 (hOne x)).1])
      exact ⟨by linarith, by linarith⟩
    have hTail (c : C) : CoordinateLipschitz (fun x : Fin n → C => f (Fin.cons c x)) bound := by
      intro i x y hxy
      apply hLipschitz i.succ
      intro j hj
      refine Fin.cases (fun _ => rfl) (fun k hk => hxy k (fun h => hk (congrArg Fin.succ h))) j hj
    have hTailMoment (c : C) := ih (fun x => f (Fin.cons c x)) (hTail c)
    change law.expect _ ≤ _
    rw [hMean, μ.expect_product_cons]
    have hPoint (c : C) : tailLaw.expect (fun x => Real.exp (t*(f (Fin.cons c x)-μ.expect g))) ≤
        Real.exp (t*(g c-μ.expect g)) * Real.exp ((n : ℝ)*scale) := by
      rw [show (fun x : Fin n → C => Real.exp (t*(f (Fin.cons c x)-μ.expect g))) =
          (fun x => Real.exp (t*(g c-μ.expect g))*Real.exp (t*(f (Fin.cons c x)-g c))) by
        funext x
        rw [← Real.exp_add]
        congr 1
        ring, tailLaw.expect_mul_left]
      exact mul_le_mul_of_nonneg_left (hTailMoment c) (Real.exp_nonneg _)
    refine (μ.expect_le hPoint).trans ?_
    rw [μ.expect_mul_right]
    apply (mul_le_mul_of_nonneg_right (hSingle g hHead) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add, Nat.cast_succ]
    congr 1
    ring

theorem product_bounded_difference_moment {C : Type*} [Fintype C]
    (μ : FiniteLaw C) (n : ℕ) (f : (Fin n → C) → ℝ) {bound t : ℝ}
    (hBound : 0 < bound) (ht : 0 ≤ t) (ht₁ : t*bound ≤ 1)
    (hLipschitz : CoordinateLipschitz f bound) :
    let law := FiniteLaw.product (fun _ : Fin n => μ)
    law.expect (fun x => Real.exp (t*(f x-law.expect f))) ≤ Real.exp ((n : ℝ)*(t*bound)^2) :=
  product_moment_of_single μ n f (fun g h => bounded_centered_exp μ g hBound ht ht₁ h) hLipschitz

theorem FiniteLaw.exponential_tail {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f : Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    μ.probability (fun x => d ≤ f x) ≤ Real.exp (-(t*d)) * μ.expect (fun x => Real.exp (t*f x)) := by
  classical
  rw [FiniteLaw.expect, mul_sum, FiniteLaw.probability]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : d ≤ f x
  · rw [if_pos hx, ← mul_left_comm, ← Real.exp_add]
    have hExp : 1 ≤ Real.exp (-(t*d) + t*f x) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hx ht])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp (μ.nonnegative x)
  · rw [if_neg hx]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (μ.nonnegative x) (Real.exp_nonneg _))

theorem product_tail_of_single {C : Type*} [Fintype C]
    (μ : FiniteLaw C) (n : ℕ) (f : (Fin n → C) → ℝ) {bound t scale : ℝ}
    (ht : 0 ≤ t)
    (hSingle : ∀ g : C → ℝ, (∀ x y, |g x - g y| ≤ bound) →
      μ.expect (fun x => Real.exp (t*(g x-μ.expect g))) ≤ Real.exp scale)
    (hLipschitz : CoordinateLipschitz f bound) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : Fin n => μ)
    law.probability (fun x => d ≤ |f x - law.expect f|) ≤
      2 * Real.exp (-(t*d)+(n : ℝ)*scale) := by
  let law := FiniteLaw.product (fun _ : Fin n => μ)
  change law.probability _ ≤ _
  have hOne := (law.exponential_tail (fun x => f x-law.expect f) ht d).trans
    (mul_le_mul_of_nonneg_left (product_moment_of_single μ n f hSingle hLipschitz) (Real.exp_nonneg _))
  rw [← Real.exp_add] at hOne
  have hLipNeg : CoordinateLipschitz (fun x => -f x) bound := by
    intro i x y h
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
    exact hLipschitz i x y h
  have hMean : law.expect (fun x => -f x) = -law.expect f := by
    have hNeg := law.expect_sub (fun _ => 0) f
    simpa only [zero_sub, law.expect_const] using hNeg
  have hTwo := (law.exponential_tail (fun x => -f x-law.expect (fun x => -f x)) ht d).trans
    (mul_le_mul_of_nonneg_left (product_moment_of_single μ n (fun x => -f x) hSingle hLipNeg)
      (Real.exp_nonneg _))
  rw [← Real.exp_add] at hTwo
  have hFn : (fun x => -f x-law.expect (fun x => -f x)) = fun x => -(f x-law.expect f) := by
    funext x
    rw [hMean]
    ring
  have hPred := congrArg (fun g : (Fin n → C) → ℝ => fun x => d ≤ g x) hFn
  rw [hPred] at hTwo
  apply (law.probability_mono (fun x hx => le_abs.1 hx)).trans
  exact (law.probability_or_le _ _).trans ((add_le_add hOne hTwo).trans_eq (by ring))

theorem product_bounded_difference_tail {C : Type*} [Fintype C]
    (μ : FiniteLaw C) (n : ℕ) (f : (Fin n → C) → ℝ) {bound t : ℝ}
    (hBound : 0 < bound) (ht : 0 ≤ t) (ht₁ : t*bound ≤ 1)
    (hLipschitz : CoordinateLipschitz f bound) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : Fin n => μ)
    law.probability (fun x => d ≤ |f x - law.expect f|) ≤
      2 * Real.exp (-(t*d)+(n : ℝ)*(t*bound)^2) :=
  product_tail_of_single μ n f ht (fun g h => bounded_centered_exp μ g hBound ht ht₁ h) hLipschitz d

theorem product_tail_of_single_fintype {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (μ : FiniteLaw C) (f : (I → C) → ℝ) {bound t scale : ℝ}
    (ht : 0 ≤ t)
    (hSingle : ∀ g : C → ℝ, (∀ x y, |g x - g y| ≤ bound) →
      μ.expect (fun x => Real.exp (t*(g x-μ.expect g))) ≤ Real.exp scale)
    (hLipschitz : CoordinateLipschitz f bound) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : I => μ)
    law.probability (fun x => d ≤ |f x - law.expect f|) ≤
      2 * Real.exp (-(t*d)+(Fintype.card I : ℝ)*scale) := by
  classical
  let e := Fintype.equivFin I
  let f' (x : Fin (Fintype.card I) → C) := f (x ∘ e)
  let μ' := FiniteLaw.product (fun _ : Fin (Fintype.card I) => μ)
  let law := FiniteLaw.product (fun _ : I => μ)
  have hLaw : μ'.map (fun x => x ∘ e) = law := FiniteLaw.restrict_product_sites μ e.toEmbedding
  have hMean : law.expect f = μ'.expect f' := by
    rw [← hLaw, FiniteLaw.expect_map]
    rfl
  have hLip' : CoordinateLipschitz f' bound := by
    intro i x y hEq
    apply hLipschitz (e.symm i)
    intro j hj
    exact hEq (e j) (fun he => hj (e.injective (he.trans (e.apply_symm_apply i).symm)))
  change law.probability _ ≤ _
  rw [hMean, ← hLaw, FiniteLaw.probability_map]
  exact product_tail_of_single μ _ f' ht hSingle hLip' d

theorem product_bounded_difference_tail_fintype {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
    (μ : FiniteLaw C) (f : (I → C) → ℝ) {bound t : ℝ}
    (hBound : 0 < bound) (ht : 0 ≤ t) (ht₁ : t*bound ≤ 1)
    (hLipschitz : CoordinateLipschitz f bound) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : I => μ)
    law.probability (fun x => d ≤ |f x - law.expect f|) ≤
      2 * Real.exp (-(t*d)+(Fintype.card I : ℝ)*(t*bound)^2) :=
  product_tail_of_single_fintype μ f ht (fun g h => bounded_centered_exp μ g hBound ht ht₁ h) hLipschitz d

end

end Lax902677Proofs.DenseExact
