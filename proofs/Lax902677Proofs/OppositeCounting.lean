import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The weighted-pair bound and conflict estimate for opposite shifts. -/

open scoped BigOperators

namespace Lax902677Proofs.Opposite

def crossingAt (pairs : Finset (ℕ × ℕ)) (r : ℕ) : Finset (ℕ × ℕ) :=
  pairs.filter fun p => p.1 ≤ r ∧ r < p.2

/-- Expand each paired weight difference over the cuts that the pair crosses. -/
theorem surplus_eq_sum_cuts (L : ℕ) (pairs : Finset (ℕ × ℕ))
    (hRank : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ L + 1)
    (w a : ℕ → ℝ) :
    ∑ p ∈ pairs, a p.1 * (w p.1 - w p.2) =
      ∑ r ∈ Finset.Ico 1 (L + 1), (w r - w (r + 1)) * ∑ p ∈ crossingAt pairs r, a p.1 := by
  have hExpand (p : ℕ × ℕ) (hp : p ∈ pairs) :
      a p.1 * (w p.1 - w p.2) = ∑ r ∈ Finset.Ico 1 (L + 1),
        if p.1 ≤ r ∧ r < p.2 then (w r - w (r + 1)) * a p.1 else 0 := by
    have hBounds := hRank p hp
    have hInterval : (Finset.Ico 1 (L + 1)).filter (fun r => p.1 ≤ r ∧ r < p.2) =
        Finset.Ico p.1 p.2 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hInterval, ← Finset.sum_mul]
    have hTel := Finset.sum_Ico_sub (fun r => -w r) hBounds.2.1
    simp only [neg_sub_neg] at hTel
    rw [hTel, mul_comm]
  calc
    _ = ∑ p ∈ pairs, ∑ r ∈ Finset.Ico 1 (L + 1),
        if p.1 ≤ r ∧ r < p.2 then (w r - w (r + 1)) * a p.1 else 0 := Finset.sum_congr rfl hExpand
    _ = ∑ r ∈ Finset.Ico 1 (L + 1), ∑ p ∈ pairs,
        if p.1 ≤ r ∧ r < p.2 then (w r - w (r + 1)) * a p.1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_filter, crossingAt, Finset.mul_sum]

private theorem sum_weight_differences (L : ℕ) (w : ℕ → ℝ) (hLast : w (L + 1) = 0) :
    ∑ r ∈ Finset.Ico 1 (L + 1), (w r - w (r + 1)) * r = ∑ r ∈ Finset.Ico 1 (L + 1), w r := by
  let g (r : ℕ) : ℝ := (r - 1 : ℕ) * w r
  have hForm (r : ℕ) (hr : r ∈ Finset.Ico 1 (L + 1)) :
      (w r - w (r + 1)) * (r : ℝ) = w r - (g (r + 1) - g r) := by
    have hr1 := (Finset.mem_Ico.mp hr).1
    dsimp [g]
    rw [Nat.cast_sub hr1, Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl hForm, Finset.sum_sub_distrib, Finset.sum_Ico_sub g (by omega)]
  simp [g, hLast]

/-- If at most `b` pairs cross any cut and each earlier rank `i` has magnitude
at most `C*i`, their total weighted surplus is at most `b*C` times the total weight. -/
theorem weighted_pair_surplus (L b : ℕ) (pairs : Finset (ℕ × ℕ))
    (hRank : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ L + 1)
    (hCross : ∀ r ∈ Finset.Ico 1 (L + 1), (crossingAt pairs r).card ≤ b)
    (w a : ℕ → ℝ) (hw : Antitone w) (hLast : w (L + 1) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hMagnitude : ∀ p ∈ pairs, a p.1 ≤ C * p.1) :
    ∑ p ∈ pairs, a p.1 * (w p.1 - w p.2) ≤
      (b : ℝ) * C * ∑ r ∈ Finset.Ico 1 (L + 1), w r := by
  have hInner (r : ℕ) (hr : r ∈ Finset.Ico 1 (L + 1)) :
      ∑ p ∈ crossingAt pairs r, a p.1 ≤ (b : ℝ) * C * r := by
    calc
      _ ≤ ∑ _p ∈ crossingAt pairs r, C * (r : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp, hFirst, _⟩ := Finset.mem_filter.mp hp
        exact (hMagnitude p hp).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hFirst) hC)
      _ = ((crossingAt pairs r).card : ℝ) * (C * r) := by simp
      _ ≤ (b : ℝ) * C * r := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCross r hr) (by positivity)
  rw [surplus_eq_sum_cuts L pairs hRank w a, ← sum_weight_differences L w hLast, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  calc
    _ ≤ (w r - w (r + 1)) * ((b : ℝ) * C * r) :=
      mul_le_mul_of_nonneg_left (hInner r hr) (sub_nonneg.mpr (hw (Nat.le_succ r)))
    _ = _ := by ring

/-- The induction for the pairwise-conflict bound. `mass J` is the probability
that the requests in `J` have no conflicts. The recurrence follows from a union
bound and independence outside the two conflicting requests. -/
theorem positive_mass_of_pair_conflicts {Req : Type*} [DecidableEq Req]
    (mass : Finset Req → ℝ) (collision : Req → Req → ℝ)
    (hEmpty : 0 < mass ∅) (hNonneg : ∀ i j, 0 ≤ collision i j)
    (s : Finset Req)
    (hSmall : ∀ t ⊆ s, ∀ i ∈ t, ∑ j ∈ t.erase i, collision i j ≤ 1 / 4)
    (hRecurrence : ∀ t ⊆ s, ∀ i ∈ t,
      mass (t.erase i) - (∑ j ∈ t.erase i, collision i j * mass ((t.erase i).erase j)) ≤ mass t) :
    0 < mass s ∧ ∀ i ∈ s, mass (s.erase i) ≤ 2 * mass s := by
  have go (t : Finset Req) : t ⊆ s → 0 < mass t ∧ ∀ i ∈ t, mass (t.erase i) ≤ 2 * mass t := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      intro hSub
      by_cases hNull : t = ∅
      · subst t
        exact ⟨hEmpty, by simp⟩
      have hEarlier (i : Req) (hi : i ∈ t) :=
        ih (t.erase i) (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans hSub)
      have hOne (i : Req) (hi : i ∈ t) : mass (t.erase i) / 2 ≤ mass t := by
        have hErase := hEarlier i hi
        have hSum : (∑ j ∈ t.erase i, collision i j * mass ((t.erase i).erase j)) ≤
            (∑ j ∈ t.erase i, collision i j) * (2 * mass (t.erase i)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hErase.2 j hj) (hNonneg i j))
        have hBound := hSum.trans (mul_le_mul_of_nonneg_right (hSmall t hSub i hi) (by linarith [hErase.1]))
        linarith [hRecurrence t hSub i hi]
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hNull
      have hErased := (hEarlier i hi).1
      exact ⟨lt_of_lt_of_le (by linarith) (hOne i hi), fun j hj => by linarith [hOne j hj]⟩
  exact go s (Finset.Subset.refl _)

end Lax902677Proofs.Opposite
