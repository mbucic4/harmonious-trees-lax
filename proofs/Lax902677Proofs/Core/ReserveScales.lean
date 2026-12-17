import Lax902677Proofs.Core.ExactPerturbation
import Lax902677Proofs.Core.LocalTrials
import Lax902677Proofs.HallPaigeFanProbability

/-! ## Reserve Sampling -/

section

/-! Independent thinning of the reserve preserves a simultaneous supply of pairs. -/

open Finset
open scoped BigOperators symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

abbrev ReserveSite (n : ℕ) := Fin 3 × ZMod n

def thinnedParts (A : CyclicParts n) (draw : ReserveSite n → Bool) : CyclicParts n :=
  fun i => (A i).filter (fun x => draw (i,x) = true)

private theorem probability_true_coin (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (bernoulliLaw q hq hq').probability (fun c => c = true) = q := by
  rw [FiniteLaw.probability_atom]
  simp [bernoulliLaw,bernoulliWeight]

theorem thinned_part_card_tail (A : CyclicParts n) (i : Fin 3)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ReserveSite n => bernoulliLaw q hq hq')).probability
      (fun x => d ≤ |((thinnedParts A x i).card : ℝ)-(A i).card*q|) ≤
      2*Real.exp (-(t*d)+3*(n : ℝ)*t^2) := by
  classical
  let μ := bernoulliLaw q hq hq'
  let sites (x : ZMod n) : Finset (ReserveSite n) := {(i,x)}
  let event (x : ZMod n) (draw : ReserveSite n → Bool) : Prop := draw (i,x) = true
  have hLocal (x : ZMod n) (_ : x ∈ A i) (a b : ReserveSite n → Bool)
      (h : ∀ y ∈ sites x, a y = b y) : event x a ↔ event x b := by
    simp only [event]
    rw [h (i,x) (mem_singleton_self _)]
  have hUse (y : ReserveSite n) : ((A i).filter (fun x => y ∈ sites x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    exact congrArg Prod.snd ((mem_singleton.mp (mem_filter.mp hx).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hz).2))
  have hP (x : ZMod n) : (FiniteLaw.product (fun _ : ReserveSite n => μ)).probability (event x) = q := by
    have hEq : event x = (fun draw => ∀ y ∈ sites x, draw y = true) := by
      funext draw
      apply propext
      simp [sites,event]
    rw [hEq, product_probability_on_sites (fun _ => μ) (sites x) (fun _ c => c = true)]
    change (∏ _y ∈ ({(i,x)} : Finset (ReserveSite n)), μ.probability (fun c => c = true)) = q
    rw [prod_singleton]
    exact probability_true_coin q hq hq'
  have hSet (draw : ReserveSite n → Bool) :
      successfulTrials (A i) event draw = thinnedParts A draw i := by
    ext x
    simp [event,thinnedParts]
  have hTail := local_trial_count_tail μ (A i) sites event 1 (by decide) hLocal hUse ht (by simpa using ht') d
  dsimp only at hTail
  simp only [hP, hSet, sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] at hTail
  exact hTail

theorem thinned_pair_card_tail (A : CyclicParts n) {j k : Fin 3} (hjk : j ≠ k)
    (a : ZMod n) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ReserveSite n => bernoulliLaw q hq hq')).probability
      (fun x => d ≤ |((pairsFor (thinnedParts A x) j k a).card : ℝ)-(pairsFor A j k a).card*q^2|) ≤
      2*Real.exp (-(t*d)+3*(n : ℝ)*t^2) := by
  classical
  let μ := bernoulliLaw q hq hq'
  let all := pairsFor A j k a
  let sites (x : ZMod n) : Finset (ReserveSite n) := {(j,x),(k,-a-x)}
  let event (x : ZMod n) (draw : ReserveSite n → Bool) : Prop := ∀ z ∈ sites x, draw z = true
  have hLocal (x : ZMod n) (_ : x ∈ all) (u v : ReserveSite n → Bool)
      (h : ∀ z ∈ sites x, u z = v z) : event x u ↔ event x v := by
    unfold event
    constructor <;> intro hu z hz
    · rw [← h z hz]
      exact hu z hz
    · rw [h z hz]
      exact hu z hz
  have hUse (y : ReserveSite n) : (all.filter (fun x => y ∈ sites x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    have hx' : y = (j,x) ∨ y = (k,-a-x) := by simpa [sites] using (mem_filter.mp hx).2
    have hz' : y = (j,z) ∨ y = (k,-a-z) := by simpa [sites] using (mem_filter.mp hz).2
    rcases hx' with hx' | hx' <;> rcases hz' with hz' | hz'
    · exact congrArg Prod.snd (hx'.symm.trans hz')
    · exact (hjk (congrArg Prod.fst (hx'.symm.trans hz'))).elim
    · exact (hjk (congrArg Prod.fst (hz'.symm.trans hx'))).elim
    · exact sub_right_inj.mp (congrArg Prod.snd (hx'.symm.trans hz'))
  have hP (x : ZMod n) : (FiniteLaw.product (fun _ : ReserveSite n => μ)).probability (event x) = q^2 := by
    change (FiniteLaw.product (fun _ : ReserveSite n => μ)).probability
      (fun draw => ∀ z ∈ sites x, draw z = true) = q^2
    rw [product_probability_on_sites (fun _ => μ) (sites x) (fun _ c => c = true)]
    change (∏ _y ∈ ({(j,x),(k,-a-x)} : Finset (ReserveSite n)), μ.probability (fun c => c = true)) = q^2
    have hne : (j,x) ∉ ({(k,-a-x)} : Finset (ReserveSite n)) :=
      fun he => hjk (congrArg Prod.fst (mem_singleton.mp he))
    have hCoin : μ.probability (fun c => c = true) = q := probability_true_coin q hq hq'
    rw [prod_insert hne, prod_singleton, hCoin, pow_two]
  have hSet (draw : ReserveSite n → Bool) :
      successfulTrials all event draw = pairsFor (thinnedParts A draw) j k a := by
    ext x
    simp only [mem_successfulTrials, all, event, sites, pairsFor, thinnedParts, mem_filter,
      mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    tauto
  have hTail := local_trial_count_tail μ all sites event 1 (by decide) hLocal hUse ht (by simpa using ht') d
  dsimp only at hTail
  simp only [hSet, hP, sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] at hTail
  exact hTail

/-- An independent thinning followed by trimming yields equal-sized reserves.
The loss of pairs caused by trimming is at most the total number of deletions
from the two relevant parts. -/
theorem exists_equal_reserve (A : CyclicParts n) {s h : ℕ} (hCard : ∀ i, (A i).card = s)
    {q t d e : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hLarge : (h : ℝ)+d ≤ s*q)
    (hSmall : (s : ℝ)*q+d ≤ h+e)
    (hProbability : (3+9*(n : ℝ))*(2*Real.exp (-(t*d)+3*(n : ℝ)*t^2)) < 1) :
    ∃ R : CyclicParts n, (∀ i, R i ⊆ A i) ∧ (∀ i, (R i).card = h) ∧
      ∀ j k : Fin 3, j ≠ k → ∀ a : ZMod n,
        (pairsFor A j k a).card*q^2 - (d+2*e) ≤ ((pairsFor R j k a).card : ℝ) := by
  classical
  let law := FiniteLaw.product (fun _ : ReserveSite n => bernoulliLaw q hq hq')
  let f := 2*Real.exp (-(t*d)+3*(n : ℝ)*t^2)
  let Bad := Fin 3 ⊕ (Fin 3 × Fin 3 × ZMod n)
  let event (i : Bad) (x : ReserveSite n → Bool) : Prop :=
    match i with
    | .inl i => d ≤ |((thinnedParts A x i).card : ℝ)-(A i).card*q|
    | .inr (j,k,a) => j ≠ k ∧
      d ≤ |((pairsFor (thinnedParts A x) j k a).card : ℝ)-(pairsFor A j k a).card*q^2|
  have hEvent (i : Bad) : law.probability (event i) ≤ f := by
    rcases i with i | ⟨j,k,a⟩
    · exact thinned_part_card_tail A i hq hq' ht ht' d
    · by_cases he : j=k
      · subst k
        simp [event, FiniteLaw.probability, f, Real.exp_nonneg]
      · exact (FiniteLaw.probability_mono law (fun x hx => hx.2)).trans
          (thinned_pair_card_tail A he a hq hq' ht ht' d)
  have hProb : law.probability (fun x => ∃ i, event i x) < 1 := by
    apply (FiniteLaw.probability_exists_le_sum law event).trans_lt
    apply (sum_le_sum (fun i (_ : i ∈ univ) => hEvent i)).trans_lt
    simpa [sum_const, nsmul_eq_mul, Bad, Fintype.card_sum, Fintype.card_prod, ZMod.card,
      ← mul_assoc, show (3 : ℝ)*3 = 9 by norm_num, f]
      using hProbability
  have hDraw : ∃ x, ∀ i, ¬event i x := by
    by_contra! h
    have he : (fun x => ∃ i, event i x) = (fun _ => True) := by
      funext x
      exact propext ⟨fun _ => trivial,fun _ => h x⟩
    rw [he, FiniteLaw.probability_true] at hProb
    exact (lt_irrefl 1 hProb)
  obtain ⟨draw,hDraw⟩ := hDraw
  let B := thinnedParts A draw
  have hGood (i : Fin 3) : |((B i).card : ℝ)-s*q| < d := by
    have hh := not_le.mp (hDraw (Sum.inl i))
    simpa only [event,hCard] using hh
  have hEnough (i : Fin 3) : h ≤ (B i).card := by
    have hi := (abs_lt.mp (hGood i)).1
    exact_mod_cast (show (h : ℝ) ≤ (B i).card by linarith)
  choose R hR hRC using fun i => exists_subset_card_eq (hEnough i)
  have hCost (i : Fin 3) : ((B i ∆ R i).card : ℝ) ≤ e := by
    rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr (hR i), union_empty, card_sdiff_of_subset (hR i),
      Nat.cast_sub (card_le_card (hR i)), hRC]
    have hi := (abs_lt.mp (hGood i)).2
    linarith
  refine ⟨R, fun i => (hR i).trans (filter_subset _ _), hRC, ?_⟩
  intro j k hjk a
  have hPair : |((pairsFor B j k a).card : ℝ)-(pairsFor A j k a).card*q^2| < d := by
    apply not_le.mp
    exact fun hi => hDraw (Sum.inr (j,k,a)) ⟨hjk,hi⟩
  have hMove := (abs_le.mp (pairsFor_card_change B R j k a)).2
  linarith [(abs_lt.mp hPair).1, hCost j, hCost k]

end

end Lax902677Proofs.CompactDense

end

/-! ## Reserve Scales -/

section

/-! Asymptotic sizes in the compact appendix's reserve sampling. -/

open Finset Filter
open scoped BigOperators Topology

namespace Lax902677Proofs.CompactDense

noncomputable section

def denseExactReserveSize (n : ℕ) (b : ℝ) : ℕ := ⌊(n : ℝ)^(1-40*b)⌋₊

private theorem eventually_thinning_error :
    ∀ᶠ n : ℕ in atTop,
      (3+9*(n : ℝ))*(2*Real.exp (-(n : ℝ)^(1/5 : ℝ)/12)) < 1 := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hBase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 : ℝ) (1/12 : ℝ)
    (by norm_num : (0 : ℝ) < 1/12)
  have hPow : Tendsto (fun n : ℕ => (n : ℝ)^(1/5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hN
  have hSmall : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ)^(1/5 : ℝ))^(5 : ℝ)*Real.exp (-(1/12)*((n : ℝ)^(1/5 : ℝ))) < 1/24 :=
    (hBase.comp hPow).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/24))
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with n hSmall hn
  have hN₀ : 0 ≤ (n : ℝ) := by positivity
  have hN₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_mul hN₀, show ((1/5 : ℝ)*5) = 1 by norm_num, Real.rpow_one,
    show ∀ x : ℝ, -(1/12)*x = -x/12 by intro; ring] at hSmall
  have hConst : 3+9*(n : ℝ) ≤ 12*(n : ℝ) := by linarith
  calc
    _ ≤ (12*(n : ℝ))*(2*Real.exp (-(n : ℝ)^(1/5 : ℝ)/12)) :=
      mul_le_mul_of_nonneg_right hConst (by positivity)
    _ = 24*((n : ℝ)*Real.exp (-(n : ℝ)^(1/5 : ℝ)/12)) := by ring
    _ < _ := by linarith

set_option maxHeartbeats 950000 in
theorem eventually_has_pair_reserve {b : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A : CyclicParts n) (s : ℕ),
      (∀ i, (A i).card = s) →
      (n : ℝ)^(1-b)/2 ≤ s → (s : ℝ) ≤ 2*(n : ℝ)^(1-b) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) → (n : ℝ)^(1-2*b)/8 ≤ (pairsFor A j k a).card) →
      ∃ R : CyclicParts n, (∀ i, R i ⊆ A i) ∧ (∀ i, (R i).card = denseExactReserveSize n b) ∧
        ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
          (a ≠ 0 ∨ i = 2) → 6*denseExactApproxCutoff n < (pairsFor R j k a).card := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hCut : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ)^(1-40*b) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1-40*b)).comp hN).eventually (eventually_ge_atTop 2)
  have hGrow : ∀ᶠ n : ℕ in atTop, 16 ≤ (n : ℝ)^(39*b) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 39*b)).comp hN).eventually (eventually_ge_atTop 16)
  have hGap : ∀ᶠ n : ℕ in atTop, 1536 ≤ (n : ℝ)^(1/100-80*b) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1/100-80*b)).comp hN).eventually (eventually_ge_atTop 1536)
  filter_upwards [hCut,hGrow,hGap,eventually_thinning_error,eventually_ge_atTop (1 : ℕ)]
    with n hCut hGrow hGap hError hn
  intro inst A s hs hLower hUpper hPairs
  let N : ℝ := n
  let S : ℝ := s
  let h := denseExactReserveSize n b
  let d := N^(3/5 : ℝ)
  let t := d/(6*N)
  let q := ((h : ℝ)+d)/S
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hS₀ : 0 < S := (by positivity : 0 < N^(1-b)/2).trans_le hLower
  have hHLower : N^(1-40*b)/2 ≤ (h : ℝ) := by
    have hFloor := Nat.lt_floor_add_one (N^(1-40*b))
    change N^(1-40*b) < (h : ℝ)+1 at hFloor
    linarith
  have hHUpper : (h : ℝ) ≤ N^(1-40*b) := Nat.floor_le (by positivity)
  have hDUpper : d ≤ N^(1-40*b) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hDLinear : d ≤ N := by
    simpa only [d,Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (3/5 : ℝ) ≤ 1)
  have ht : 0 ≤ t := by dsimp only [t,d]; positivity
  have ht' : t ≤ 1 := by
    apply (div_le_one (show 0 < 6*N by positivity)).mpr
    linarith
  have hq : 0 ≤ q := by dsimp only [q,d]; positivity
  have hQUpper : q ≤ 4*N^(-(39*b)) := by
    apply (div_le_iff₀ hS₀).mpr
    have hEq : (4*N^(-(39*b)))*(N^(1-b)/2) = 2*N^(1-40*b) := by
      calc
        _ = 2*(N^(-(39*b))*N^(1-b)) := by ring
        _ = _ := by rw [← Real.rpow_add hN₀]; congr 2; ring
    have hBound := mul_le_mul_of_nonneg_left hLower (show 0 ≤ 4*N^(-(39*b)) by positivity)
    rw [hEq] at hBound
    linarith
  have hq' : q ≤ 1/4 := by
    apply hQUpper.trans
    rw [Real.rpow_neg hN₀.le, ← div_eq_mul_inv]
    apply (div_le_iff₀ (show 0 < N^(39*b) by positivity)).mpr
    linarith
  have hQLower : N^(-(39*b))/4 ≤ q := by
    apply (le_div_iff₀ hS₀).mpr
    have hEq : (N^(-(39*b))/4)*(2*N^(1-b)) = N^(1-40*b)/2 := by
      calc
        _ = (N^(-(39*b))*N^(1-b))/2 := by ring
        _ = _ := by rw [← Real.rpow_add hN₀]; congr 2; ring
    have hBound := mul_le_mul_of_nonneg_left hUpper (show 0 ≤ N^(-(39*b))/4 by positivity)
    rw [hEq] at hBound
    linarith [show 0 ≤ d by positivity]
  have hFail : (3+9*N)*(2*Real.exp (-(t*d)+3*N*t^2)) < 1 := by
    have hPower : d^2 = N^(6/5 : ℝ) := by
      change (N^(3/5 : ℝ))^2 = _
      rw [← Real.rpow_natCast (N^(3/5 : ℝ)) (2:ℕ), ← Real.rpow_mul hN₀.le]; norm_num
    have hExp : -(t*d)+3*N*t^2 = -N^(1/5 : ℝ)/12 := by
      calc
        _ = -(d^2)/(12*N) := by dsimp only [t]; field_simp; ring
        _ = _ := by
          rw [hPower, show (6/5 : ℝ) = 1/5+1 by norm_num, Real.rpow_add hN₀, Real.rpow_one]
          field_simp
    rwa [hExp]
  have hMean : S*q = (h : ℝ)+d := by
    dsimp only [q]
    field_simp
  obtain ⟨R,hR,hCards,hCount⟩ := exists_equal_reserve A hs hq hq' ht ht'
    hMean.symm.le (show S*q+d ≤ (h : ℝ)+2*d by rw [hMean]; linarith) hFail
  refine ⟨R,hR,hCards,fun i j k hij hik hjk a hAllowed => ?_⟩
  have hDensity := hPairs i j k hij hik hjk a hAllowed
  have hNonneg : 0 ≤ N^(-(39*b))/4 := by positivity
  have hPairDensity :
      N^(1-80*b)/128 ≤ ((pairsFor A j k a).card : ℝ)*q^2 := by
    calc
      _ = (N^(1-2*b)/8)*(N^(-(39*b))/4)^2 := by
        symm
        rw [div_pow, ← Real.rpow_natCast (N^(-(39*b))) (2:ℕ), ← Real.rpow_mul hN₀.le]
        calc
          _ = (N^(1-2*b)*N^(-(39*b)*(2 : ℕ)))/128 := by ring
          _ = _ := by rw [← Real.rpow_add hN₀]; congr 2; push_cast; ring
      _ ≤ _ := mul_le_mul hDensity (pow_le_pow_left₀ hNonneg hQLower 2) (by positivity) (by positivity)
  have hPairLarge : 12*N^(99/100 : ℝ) ≤ N^(1-80*b)/128 := by
    have hh := mul_le_mul_of_nonneg_left hGap (show 0 ≤ N^(99/100 : ℝ) by positivity)
    change N^(99/100 : ℝ)*1536 ≤ N^(99/100 : ℝ)*N^(1/100-80*b) at hh
    rw [← Real.rpow_add hN₀, show (99/100 : ℝ)+(1/100-80*b)=1-80*b by ring] at hh
    linarith
  have hCutUpper : (denseExactApproxCutoff n : ℝ) ≤ N^(99/100 : ℝ) := Nat.floor_le (by positivity)
  have hSmallD : d ≤ N^(99/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have hPos : 0 < N^(99/100 : ℝ) := by positivity
  have hFinal := hCount j k hjk a
  exact_mod_cast (show 6*(denseExactApproxCutoff n : ℝ) < ((pairsFor R j k a).card : ℝ) by
    linarith [hPairLarge.trans hPairDensity])

end

end Lax902677Proofs.CompactDense

end
