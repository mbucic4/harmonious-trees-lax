import Lax902677Proofs.Core.ExactPerturbation
import Lax902677Proofs.Core.LocalIndependence
import Lax902677Proofs.Core.LocalTrials

/-! Concentration of the exact appendix's cardinality, pair and Fourier statistics. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n] {C : Type*} [Fintype C]

private theorem successful_membership_count (S : (ZMod n → C) → Finset (ZMod n)) (x : ZMod n → C) :
    successfulTrials univ (fun z y => z ∈ S y) x = S x := by
  ext z
  simp

theorem local_part_card_tail (μ : FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (sites : ZMod n → Finset (ZMod n)) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ z, ∀ x y, (∀ s ∈ sites z, x s = y s) → (z ∈ S x ↔ z ∈ S y))
    (hUse : ∀ s, ((univ : Finset (ZMod n)).filter (fun z => s ∈ sites z)).card ≤ K)
    {p : ℝ} (hP : ∀ z, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun x => z ∈ S x) = p)
    {t : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun x => d ≤ |((S x).card : ℝ)-n*p|) ≤ 2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  have hTail := local_trial_count_tail μ univ sites (fun z x => z ∈ S x) K hK
    (fun z _ => hLocal z) hUse ht htK d
  simpa only [successful_membership_count,hP,sum_const,card_univ,ZMod.card,nsmul_eq_mul] using hTail

theorem expected_pair_count_error (law : FiniteLaw (ZMod n → C))
    (E : ZMod n → (ZMod n → C) → Prop) (exceptional : Finset (ZMod n))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hP : ∀ z ∉ exceptional, law.probability (E z) = p) :
    |(∑ z, law.probability (E z))-(n : ℝ)*p| ≤ exceptional.card := by
  have hEq : (∑ z, law.probability (E z))-(n : ℝ)*p =
      ∑ z ∈ exceptional, (law.probability (E z)-p) := by
    have hSum : (∑ _z : ZMod n, p) = (n : ℝ)*p := by simp [ZMod.card,nsmul_eq_mul]
    rw [← hSum, ← sum_sub_distrib]
    exact (sum_subset (subset_univ exceptional) (fun z _ hz => by rw [hP z hz,sub_self])).symm
  rw [hEq]
  calc
    _ ≤ ∑ z ∈ exceptional, |law.probability (E z)-p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ exceptional, (1 : ℝ) := by
      apply sum_le_sum
      intro z _
      have hNonneg := law.probability_nonnegative (E z)
      have hUpper : law.probability (E z) ≤ 1 := by
        have hh := law.probability_nonnegative (fun x => ¬E z x)
        rw [FiniteLaw.probability_not] at hh
        linarith
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by simp

theorem pair_count_tail_with_exceptions (μ : FiniteLaw C)
    (E : ZMod n → (ZMod n → C) → Prop) (sites : ZMod n → Finset (ZMod n))
    (exceptional : Finset (ZMod n)) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ z, ∀ x y, (∀ s ∈ sites z, x s = y s) → (E z x ↔ E z y))
    (hUse : ∀ s, ((univ : Finset (ZMod n)).filter (fun z => s ∈ sites z)).card ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hP : ∀ z ∉ exceptional, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (E z) = p)
    {t : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun x => d + exceptional.card ≤ |((successfulTrials univ E x).card : ℝ)-n*p|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  have hError := expected_pair_count_error law E exceptional hp hp' hP
  have hTail := local_trial_count_tail μ univ sites E K hK (fun z _ => hLocal z) hUse ht htK d
  apply (FiniteLaw.probability_mono law (fun x hx => ?_)).trans
    (by simpa only [ZMod.card] using hTail)
  have hx' : |((successfulTrials univ E x).card : ℝ)-n*p| ≤
      |((successfulTrials univ E x).card : ℝ)-(∑ z, law.probability (E z))| + exceptional.card := by
    calc
      _ = |((successfulTrials univ E x).card : ℝ)-(∑ z, law.probability (E z)) +
        ((∑ z, law.probability (E z)) - n*p)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hError)
  linarith

private theorem dft_indicator_weighted (S : (ZMod n → C) → Finset (ZMod n))
    (x : ZMod n → C) (k : ZMod n) (p : ℂ →+ ℝ) :
    p (𝓕 (fun z => (indicator (S x) z : ℂ)) k) =
      weightedTrialCount univ (fun z y => z ∈ S y) (fun z => p (ZMod.stdAddChar (-(z*k)))) x := by
  classical
  rw [ZMod.dft_apply, map_sum, weightedTrialCount]
  apply sum_congr rfl
  intro z _
  by_cases hz : z ∈ S x <;> simp [indicator,hz]

/-- Apply the weighted bounded-differences estimate to the two real components
of any nontrivial character sum. -/
theorem local_part_fourier_tail (μ : FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (sites : ZMod n → Finset (ZMod n)) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ z, ∀ x y, (∀ s ∈ sites z, x s = y s) → (z ∈ S x ↔ z ∈ S y))
    (hUse : ∀ s, ((univ : Finset (ZMod n)).filter (fun z => s ∈ sites z)).card ≤ K)
    {p : ℝ} (hP : ∀ z, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun x => z ∈ S x) = p)
    (k : ZMod n) (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun x => 2*d ≤ ‖𝓕 (fun z => (indicator (S x) z : ℂ)) k‖) ≤
      4*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let c (z : ZMod n) : ℂ := ZMod.stdAddChar (-(z*k))
  let F (x : ZMod n → C) := 𝓕 (fun z => (indicator (S x) z : ℂ)) k
  have hNorm (z : ZMod n) : ‖c z‖ = 1 := by simp only [c,ZMod.stdAddChar_apply,Circle.norm_coe]
  have hZero : (∑ z, c z) = 0 := by
    have hh := dft_constant (n := n) (1 : ℂ) k
    simpa only [ZMod.dft_apply,smul_eq_mul,mul_one,if_neg hk] using hh
  have hTail (L : ℂ →+ ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
      law.probability (fun x => d ≤ |L (F x)|) ≤ 2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
    have hWeight (z : ZMod n) (_ : z ∈ univ) : |L (c z)| ≤ 1 := (hL _).trans_eq (hNorm z)
    have hTail := weighted_local_trial_count_tail μ univ sites (fun z x => z ∈ S x)
      (fun z => L (c z)) K hK hWeight (fun z _ => hLocal z) hUse ht htK d
    have hMean : (∑ z, L (c z)*law.probability (fun x => z ∈ S x)) = 0 := by
      simp only [law,hP, ← sum_mul, ← map_sum, hZero, map_zero, zero_mul]
    have hEq (x : ZMod n → C) :
        weightedTrialCount univ (fun z y => z ∈ S y) (fun z => L (c z)) x = L (F x) :=
      (dft_indicator_weighted S x k L).symm
    simpa only [law,hMean,hEq,sub_zero,ZMod.card] using hTail
  have hReal := hTail Complex.reAddGroupHom Complex.abs_re_le_norm
  have hImag := hTail Complex.imAddGroupHom Complex.abs_im_le_norm
  have hEvent (x : ZMod n → C) (hx : 2*d ≤ ‖F x‖) : d ≤ |(F x).re| ∨ d ≤ |(F x).im| := by
    by_contra! h
    linarith [Complex.norm_le_abs_re_add_abs_im (F x)]
  calc
    _ ≤ law.probability (fun x => d ≤ |(F x).re| ∨ d ≤ |(F x).im|) := FiniteLaw.probability_mono law hEvent
    _ ≤ law.probability (fun x => d ≤ |(F x).re|) + law.probability (fun x => d ≤ |(F x).im|) :=
      FiniteLaw.probability_or_le law _ _
    _ ≤ _ := (add_le_add hReal hImag).trans_eq (by ring)

end

end Lax902677Proofs.CompactDense
