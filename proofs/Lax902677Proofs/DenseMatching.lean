import Lax902677Proofs.DenseExact

open Finset
open scoped BigOperators symmDiff

namespace Lax902677Proofs.DenseExact

def PerfectSumMatching {G : Type*} [AddCommGroup G] (A : Triple G) : Prop :=
  ∃ (m₁ : A 0 ≃ A 1) (m₂ : A 0 ≃ A 2), ∀ x : A 0,
    (x : G) + (m₁ x : G) = (m₂ x : G)

def RobustSumMatching {G : Type*} [DecidableEq G] [AddCommGroup G] (R : Triple G) (r : ℝ) : Prop :=
  ∀ A : Triple G, (A 0).card = (A 1).card → (A 0).card = (A 2).card →
    (differenceSize R A : ℝ) ≤ r →
    (∑ x ∈ A 0, x) + (∑ x ∈ A 1, x) = (∑ x ∈ A 2, x) →
    (∀ i, 0 ∉ A i) → PerfectSumMatching A

private def negateEquiv {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    A ≃ negateSet A where
  toFun x := ⟨-(x : G), by simp⟩
  invFun x := ⟨-(x : G), (mem_negateSet A _).1 x.property⟩
  left_inv x := Subtype.ext (neg_neg (x : G))
  right_inv x := Subtype.ext (neg_neg (x : G))

theorem sum_matching_flip {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Triple G) :
    PerfectZeroSumMatching (flipThird A) ↔ PerfectSumMatching A := by
  have h₀ : flipThird A 0 = A 0 := rfl
  have h₁ : flipThird A 1 = A 1 := rfl
  have h₂ : flipThird A 2 = negateSet (A 2) := rfl
  unfold PerfectZeroSumMatching PerfectSumMatching
  rw [h₀, h₁, h₂]
  constructor
  · rintro ⟨m₁, m₂, hEq⟩
    refine ⟨m₁, m₂.trans (negateEquiv (A 2)).symm, fun x => ?_⟩
    change (x : G) + (m₁ x : G) = -(m₂ x : G)
    exact eq_neg_of_add_eq_zero_left (hEq x)
  · rintro ⟨m₁, m₂, hEq⟩
    refine ⟨m₁, m₂.trans (negateEquiv (A 2)), fun x => ?_⟩
    change (x : G) + (m₁ x : G) + -(m₂ x : G) = 0
    rw [hEq, add_neg_cancel]

@[simp] theorem flipThird_involutive {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Triple G) : flipThird (flipThird A) = A := by
  funext i
  fin_cases i <;> simp [flipThird]

private theorem negateSet_symmDiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : negateSet A ∆ negateSet B = negateSet (A ∆ B) := by
  ext x
  simp only [mem_symmDiff, mem_negateSet]

@[simp] theorem differenceSize_flipThird {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Triple G) : differenceSize (flipThird A) (flipThird B) = differenceSize A B := by
  unfold differenceSize
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change _ + _ + (negateSet (A 2) ∆ negateSet (B 2)).card = _
  rw [negateSet_symmDiff, card_negateSet]
  rfl

private theorem sum_negateSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ∑ x ∈ negateSet A, x = -(∑ x ∈ A, x) := by
  unfold negateSet
  rw [Finset.sum_image (fun _ _ _ _ h => neg_injective h), Finset.sum_neg_distrib]

private theorem flipThird_sum_zero {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Triple G) : (∑ i, ∑ x ∈ flipThird A i, x) = 0 ↔
      (∑ x ∈ A 0, x) + (∑ x ∈ A 1, x) = (∑ x ∈ A 2, x) := by
  rw [Fin.sum_univ_three]
  change (∑ x ∈ A 0, x) + (∑ x ∈ A 1, x) + (∑ x ∈ negateSet (A 2), x) = 0 ↔ _
  rw [sum_negateSet, ← sub_eq_add_neg, sub_eq_zero]

/-- Negating the third coordinate gives the matching equation and sum
condition used for the leaf-labeling application. -/
theorem robust_sum_matching_flip {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Triple G) (r : ℝ) : Robust (flipThird A) r ↔ RobustSumMatching A r := by
  have card_flip (B : Triple G) (i : Fin 3) : (flipThird B i).card = (B i).card := by
    fin_cases i <;> simp [flipThird]
  have zero_flip (B : Triple G) (i : Fin 3) : 0 ∈ flipThird B i ↔ 0 ∈ B i := by
    fin_cases i <;> simp [flipThird]
  constructor
  · intro h B h₁ h₂ hD hS hZ
    apply (sum_matching_flip B).1
    apply h (flipThird B) (by simpa only [card_flip]) (by simpa only [card_flip])
    · simpa only [differenceSize_flipThird] using hD
    · exact (flipThird_sum_zero B).2 hS
    · simpa only [zero_flip] using hZ
  · intro h B h₁ h₂ hD hS hZ
    let C := flipThird B
    have hC : flipThird C = B := flipThird_involutive B
    rw [← hC]
    apply (sum_matching_flip C).2
    apply h C (by simpa only [C, card_flip]) (by simpa only [C, card_flip])
    · rw [← differenceSize_flipThird A C, hC]
      exact hD
    · apply (flipThird_sum_zero C).1
      simpa only [hC] using hS
    · simpa only [C, zero_flip] using hZ

end Lax902677Proofs.DenseExact
