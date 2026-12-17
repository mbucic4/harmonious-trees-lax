import Lax902677Proofs.FiniteExpectations

/-! Counting trials constrained by finitely many sites of a product law. -/

namespace Lax902677Proofs.CompactDense

open DenseExact Finset
open scoped BigOperators

noncomputable section

variable {S C J : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq J]

theorem product_probability_on_sites (μ : S → FiniteLaw C) (sites : Finset S)
    (test : S → C → Prop) :
    (FiniteLaw.product μ).probability (fun x => ∀ s ∈ sites, test s (x s)) =
      ∏ s ∈ sites, (μ s).probability (test s) := by
  classical
  rw [FiniteLaw.product_probability_all μ (fun s c => s ∈ sites → test s c)]
  have hOff (s : S) (hs : s ∉ sites) :
      (μ s).probability (fun c => s ∈ sites → test s c) = 1 := by
    simp [FiniteLaw.probability, hs, (μ s).total]
  rw [← Finset.prod_subset (Finset.subset_univ sites) (fun s _ hs => hOff s hs)]
  exact Finset.prod_congr rfl fun s hs => by simp [hs]

def successfulTrials (trials : Finset J) (event : J → (S → C) → Prop) (bits : S → C) : Finset J := by
  classical
  exact trials.filter (fun j => event j bits)

@[simp] theorem mem_successfulTrials (trials : Finset J) (event : J → (S → C) → Prop)
    (bits : S → C) (j : J) : j ∈ successfulTrials trials event bits ↔ j ∈ trials ∧ event j bits := by
  classical
  simp only [successfulTrials, mem_filter]

theorem local_trial_count_lipschitz (trials : Finset J) (sites : J → Finset S)
    (event : J → (S → C) → Prop)
    (hLocal : ∀ j ∈ trials, ∀ x y : S → C, (∀ s ∈ sites j, x s = y s) → (event j x ↔ event j y))
    {K : ℕ} (hUse : ∀ s, (trials.filter (fun j => s ∈ sites j)).card ≤ K) :
    CoordinateLipschitz (fun x => ((successfulTrials trials event x).card : ℝ)) K := by
  classical
  intro i x y hSame
  let near := trials.filter (fun j => i ∈ sites j)
  have hSub (a b : S → C) (h : ∀ s ≠ i, a s = b s) :
      successfulTrials trials event a ⊆ successfulTrials trials event b ∪ near := by
    intro j hj
    obtain ⟨hMember,hHit⟩ := (mem_successfulTrials trials event a j).mp hj
    by_cases hi : i ∈ sites j
    · exact mem_union_right _ (mem_filter.mpr ⟨hMember,hi⟩)
    · exact mem_union_left _ ((mem_successfulTrials trials event b j).mpr ⟨hMember,
        (hLocal j hMember a b (fun s hs => h s (fun e => hi (e ▸ hs)))).mp hHit⟩)
  have hCard (a b : S → C) (h : ∀ s ≠ i, a s = b s) :
      (successfulTrials trials event a).card ≤ (successfulTrials trials event b).card + K :=
    (card_le_card (hSub a b h)).trans ((card_union_le _ _).trans (Nat.add_le_add_left (hUse i) _))
  have h₁ : ((successfulTrials trials event x).card : ℝ) ≤ (successfulTrials trials event y).card + K := by
    exact_mod_cast hCard x y hSame
  have h₂ : ((successfulTrials trials event y).card : ℝ) ≤ (successfulTrials trials event x).card + K := by
    exact_mod_cast hCard y x (fun s hs => (hSame s hs).symm)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem expected_trial_count (law : FiniteLaw (S → C)) (trials : Finset J)
    (event : J → (S → C) → Prop) :
    law.expect (fun x => ((successfulTrials trials event x).card : ℝ)) =
      ∑ j ∈ trials, law.probability (event j) := by
  classical
  rw [FiniteLaw.expect]
  simp only [successfulTrials, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, FiniteLaw.probability, mul_sum, mul_ite, mul_one, mul_zero]
  exact Finset.sum_comm

theorem local_trial_count_tail (μ : FiniteLaw C) (trials : Finset J) (sites : J → Finset S)
    (event : J → (S → C) → Prop) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ j ∈ trials, ∀ x y : S → C, (∀ s ∈ sites j, x s = y s) → (event j x ↔ event j y))
    (hUse : ∀ s, (trials.filter (fun j => s ∈ sites j)).card ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (htK : t * K ≤ 1) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : S => μ)
    law.probability (fun x => d ≤ |(successfulTrials trials event x).card -
        ∑ j ∈ trials, law.probability (event j)|) ≤
      2 * Real.exp (-(t*d) + (Fintype.card S : ℝ)*(t*K)^2) := by
  dsimp only
  rw [← expected_trial_count]
  exact product_bounded_difference_tail_fintype μ _ (by exact_mod_cast hK) ht htK
    (local_trial_count_lipschitz trials sites event hLocal hUse) d

/-- A uniform bound on each trial's success probability gives a lower-tail estimate
without having to evaluate the expectation exactly. -/
theorem local_trial_count_lower_tail (μ : FiniteLaw C) (trials : Finset J) (sites : J → Finset S)
    (event : J → (S → C) → Prop) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ j ∈ trials, ∀ x y : S → C, (∀ s ∈ sites j, x s = y s) → (event j x ↔ event j y))
    (hUse : ∀ s, (trials.filter (fun j => s ∈ sites j)).card ≤ K)
    {t q d : ℝ} (ht : 0 ≤ t) (htK : t * K ≤ 1)
    (hChance : ∀ j ∈ trials, q ≤ (FiniteLaw.product (fun _ : S => μ)).probability (event j)) :
    (FiniteLaw.product (fun _ : S => μ)).probability
        (fun x => ((successfulTrials trials event x).card : ℝ) ≤ trials.card * q - d) ≤
      2 * Real.exp (-(t*d) + (Fintype.card S : ℝ)*(t*K)^2) := by
  let law := FiniteLaw.product (fun _ : S => μ)
  have hMean : (trials.card : ℝ)*q ≤ ∑ j ∈ trials, law.probability (event j) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hChance
  apply (FiniteLaw.probability_mono law (fun x hx => ?_)).trans
    (local_trial_count_tail μ trials sites event K hK hLocal hUse ht htK d)
  exact (show d ≤ -(((successfulTrials trials event x).card : ℝ) -
    ∑ j ∈ trials, law.probability (event j)) by linarith).trans (neg_le_abs _)

def weightedTrialCount (trials : Finset J) (event : J → (S → C) → Prop) (w : J → ℝ)
    (bits : S → C) : ℝ := by
  classical
  exact ∑ j ∈ trials, if event j bits then w j else 0

theorem expected_weighted_trial_count (law : FiniteLaw (S → C)) (trials : Finset J)
    (event : J → (S → C) → Prop) (w : J → ℝ) :
    law.expect (weightedTrialCount trials event w) = ∑ j ∈ trials, w j * law.probability (event j) := by
  classical
  simp only [FiniteLaw.expect, weightedTrialCount, FiniteLaw.probability, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro x hx
  rw [mul_comm (law.weight x)]

theorem weighted_local_trial_count_lipschitz (trials : Finset J) (sites : J → Finset S)
    (event : J → (S → C) → Prop) (w : J → ℝ) (hW : ∀ j ∈ trials, |w j| ≤ 1)
    (hLocal : ∀ j ∈ trials, ∀ x y : S → C, (∀ s ∈ sites j, x s = y s) → (event j x ↔ event j y))
    {K : ℕ} (hUse : ∀ s, (trials.filter (fun j => s ∈ sites j)).card ≤ K) :
    CoordinateLipschitz (weightedTrialCount trials event w) K := by
  classical
  intro i x y hSame
  let near := trials.filter (fun j => i ∈ sites j)
  let changeAt (j : J) : ℝ := (if event j x then w j else 0)-(if event j y then w j else 0)
  have hEq : weightedTrialCount trials event w x-weightedTrialCount trials event w y =
      ∑ j ∈ near, changeAt j := by
    simp only [weightedTrialCount, ← sum_sub_distrib]
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    have hi : i ∉ sites j := fun he => hn (mem_filter.mpr ⟨hj,he⟩)
    have hEvent := hLocal j hj x y (fun s hs => hSame s (fun e => hi (e ▸ hs)))
    simp only [changeAt,hEvent,sub_self]
  rw [hEq]
  calc
    _ ≤ ∑ j ∈ near, |changeAt j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ near, (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      have hw := hW j (mem_filter.mp hj).1
      by_cases hx : event j x <;> by_cases hy : event j y <;> simp [changeAt,hx,hy,hw]
    _ ≤ K := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hUse i

theorem weighted_local_trial_count_tail (μ : FiniteLaw C) (trials : Finset J) (sites : J → Finset S)
    (event : J → (S → C) → Prop) (w : J → ℝ) (K : ℕ) (hK : 0 < K)
    (hW : ∀ j ∈ trials, |w j| ≤ 1)
    (hLocal : ∀ j ∈ trials, ∀ x y : S → C, (∀ s ∈ sites j, x s = y s) → (event j x ↔ event j y))
    (hUse : ∀ s, (trials.filter (fun j => s ∈ sites j)).card ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (htK : t * K ≤ 1) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : S => μ)
    law.probability (fun x => d ≤ |weightedTrialCount trials event w x -
      ∑ j ∈ trials, w j * law.probability (event j)|) ≤
      2 * Real.exp (-(t*d) + (Fintype.card S : ℝ)*(t*K)^2) := by
  dsimp only
  rw [← expected_weighted_trial_count]
  exact product_bounded_difference_tail_fintype μ _ (by exact_mod_cast hK) ht htK
    (weighted_local_trial_count_lipschitz trials sites event w hW hLocal hUse) d

end

end Lax902677Proofs.CompactDense
