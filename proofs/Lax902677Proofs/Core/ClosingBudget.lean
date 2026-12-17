import Lax902677Proofs.Core.PreparedClosing
import Lax902677Proofs.Core.RoundBounds

/-! ## Round Uniform -/

section

/-! Uniform numerical bounds for all rounds at one layer. The bound
depends on how many earlier sites are occupied, while shifts still use
the labels fixed before the layer. -/

namespace Lax902677Proofs.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {g : Fin 3 → ClosingGroup} {ordinary : List ℤ} {negative : Fin 3 → List ℤ}
  {S : Finset ℤ} {aHub bHub : ℤ} (Q : IntegralClosing g ordinary negative S aHub bHub)

def uniformCoordinateCap (M : ℕ) (H : ℤ) (occupied : ℕ) : ℤ :=
  ((M:ℤ)+2)*H+(M:ℤ)^3*((2*M*(M+occupied)+1 : ℕ) : ℤ)

theorem uniform_coordinate_bound {M : ℕ} {H : ℤ}
    (hCoeffs : ∀ i, (g i).terminal.coeff.1 ≤ M ∧ (g i).terminal.coeff.2 ≤ M)
    (hOffset : ∀ i, |ClosingLayout.C g i| ≤ H)
    (hCard : Fintype.card (SignedSite g (closingOffsets ordinary Q.capacity) negative) ≤ M) :
    ∀ i, |Q.coordinates i| ≤ uniformCoordinateCap M H S.card := by
  let n := Fintype.card (SignedSite g (closingOffsets ordinary Q.capacity) negative)
  have hH := (abs_nonneg _).trans (hOffset 0)
  have hM : (0:ℤ) ≤ M := by positivity
  have hB (i : Fin 3) : ClosingLayout.B g i ≤ (M:ℤ) := by
    unfold ClosingLayout.B
    exact_mod_cast (hCoeffs i).2
  have hA (i : Fin 3) : ClosingLayout.A g i ≤ (M:ℤ) := by
    unfold ClosingLayout.A
    exact_mod_cast (hCoeffs i).1
  have hC : |ClosingLayout.A g 2 * ClosingLayout.C g 1| ≤ (M:ℤ)*H := by
    rw [abs_mul,abs_of_nonneg (by unfold ClosingLayout.A; positivity)]
    exact mul_le_mul (hA 2) (hOffset 1) (abs_nonneg _) hM
  have hThree : scale g ≤ (M:ℤ)^3 := by
    rw [scale,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul (hB 0) (hB 1) (B_pos _ _).le hM) (hB 2)
      (B_pos _ _).le (by positivity)
  have hf : (2*n*(n+S.card)+1 : ℕ) ≤ 2*M*(M+S.card)+1 := by
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hCard) (Nat.add_le_add_right hCard _)
  have hTerm : scale g * ((2*n*(n+S.card)+1 : ℕ) : ℤ) ≤
      (M:ℤ)^3 * ((2*M*(M+S.card)+1 : ℕ) : ℤ) :=
    mul_le_mul hThree (by exact_mod_cast hf) (by positivity) (by positivity)
  intro i
  have hh := Q.coordinate_bound i
  change |Q.coordinates i| ≤ |ClosingLayout.A g 2*ClosingLayout.C g 1|+
    |ClosingLayout.C g 2|+|ClosingLayout.C g 1|+scale g*((2*n*(n+S.card)+1 : ℕ) : ℤ) at hh
  unfold uniformCoordinateCap
  linarith [hOffset 1,hOffset 2]

theorem uniform_input_bound {M : ℕ} {H C : ℤ}
    (hC : ∀ i, |Q.coordinates i| ≤ C) (hH : 0 ≤ H)
    (hLength : ordinary.length ≤ M) (hShifts : ∀ a ∈ ordinary, |a| ≤ H) :
    ∀ i, |Q.input i| ≤ C+(M:ℤ)*H := by
  intro i
  have hR := abs_output_le (w := 0) hShifts
  rw [abs_zero,zero_add] at hR
  have hLen : (ordinary.length : ℤ) ≤ M := by exact_mod_cast hLength
  have hBound := hR.trans (mul_le_mul_of_nonneg_right hLen hH)
  have hOff : |inputOffset (output Int.add 0 ordinary) i| ≤ (M:ℤ)*H := by
    fin_cases i
    · exact hBound
    · simp [inputOffset]
      positivity
    · simp [inputOffset]
      positivity
  exact (abs_add_le _ _).trans (add_le_add (hC i) hOff)

theorem uniform_parameter_bound {M : ℕ} {C W H : ℤ}
    (hCoeffs : ∀ i, (g i).terminal.coeff.1 ≤ M ∧ (g i).terminal.coeff.2 ≤ M)
    (hOffset : ∀ i, |ClosingLayout.C g i| ≤ H)
    (hCoordinate : ∀ i, |Q.coordinates i| ≤ C) (hInput : ∀ i, |Q.input i| ≤ W) :
    ∀ i, |Q.parameters i| ≤ C+(M:ℤ)+(M:ℤ)*W+H := by
  intro i
  have hDef : |Q.deficit| ≤ (M:ℤ) := by
    rw [abs_of_nonneg Q.deficit_nonneg]
    exact Q.deficit_lt.le.trans (by unfold ClosingLayout.B; exact_mod_cast (hCoeffs 0).2)
  have hOut : |outputOffset Q.deficit i| ≤ (M:ℤ) := by
    fin_cases i <;> simp [outputOffset,hDef]
  have hOne := (abs_add_le (Q.coordinates (i+1)) (outputOffset Q.deficit i)).trans
    (add_le_add (hCoordinate _) hOut)
  have hTwo : |ClosingLayout.A g i * Q.input i| ≤ (M:ℤ)*W := by
    rw [abs_mul,abs_of_nonneg (by unfold ClosingLayout.A; positivity)]
    exact mul_le_mul (by unfold ClosingLayout.A; exact_mod_cast (hCoeffs i).1)
      (hInput i) (abs_nonneg _) (by positivity)
  exact (Q.parameter_bound i).trans (add_le_add (add_le_add hOne hTwo) (hOffset i))

end Lax902677Proofs.Compact.IntegralClosing

end

/-! ## Closing Budget -/

section

/-! One bound works for every batch of a layer, even when the earlier
batches have added new labels to the set of occupied sites. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains ClosingLayout

def closingLayerCap (ambient sites : ℕ) (H : ℤ) : ℤ :=
  let C := IntegralClosing.uniformCoordinateCap sites H (ambient+sites)
  let W := C+(sites:ℤ)*H
  let X := C+(sites:ℤ)+(sites:ℤ)*W+H
  let signed := max ((sites:ℤ)*W+(sites:ℤ)*X+H)
    (max (C+max ((sites:ℤ)*H) (sites:ℤ)) (H+X))
  let cycles := ((sites*(ambient+sites)+1 : ℕ):ℤ)+(sites:ℤ)*H
  let aux := 5*((20*(10+ambient+24+2*sites)+1 : ℕ):ℤ) + 6*(2*H+X+W)
  max signed (max cycles aux)

namespace IntegralClosing

variable {g : Fin 3 → ClosingGroup} {ordinary : List ℤ} {negative : Fin 3 → List ℤ}
  {S : Finset ℤ} {aHub bHub : ℤ} (Q : IntegralClosing g ordinary negative S aHub bHub)

theorem closingLayerCap_controls (ambient sites : ℕ) {H : ℤ} (hH : 0 ≤ H)
    (hS : S.card ≤ ambient+sites)
    (hSize : Fintype.card (SignedSite g (closingOffsets ordinary Q.capacity) negative) ≤ sites)
    (hCapacity : Q.capacity ≤ sites)
    (hCoeffs : ∀ i, (g i).terminal.coeff.1 ≤ sites ∧ (g i).terminal.coeff.2 ≤ sites)
    (hRaw : ∀ i r, r ∈ (g i).rows → rowBound sites H r)
    (hOffset : ∀ i, |ClosingLayout.C g i| ≤ H)
    (hNegative : ∀ i d, d ∈ negative i → |d| ≤ H)
    (hLength : ordinary.length ≤ sites) (hShifts : ∀ a ∈ ordinary, |a| ≤ H)
    (more : Finset ℤ) (hMore : more.card ≤ sites) :
    (∀ a ∈ Q.reserved, |a| ≤ closingLayerCap ambient sites H) ∧
      (∀ i, auxiliaryClosingBound ambient (Q.reserved ∪ more).card H (Q.input i) (Q.parameters i) ≤
        closingLayerCap ambient sites H) := by
  let C := uniformCoordinateCap sites H (ambient+sites)
  let W := C+(sites:ℤ)*H
  let X := C+(sites:ℤ)+(sites:ℤ)*W+H
  have hCoord (i : Fin 3) : |Q.coordinates i| ≤ C := by
    refine (Q.uniform_coordinate_bound hCoeffs hOffset hSize i).trans ?_
    unfold C uniformCoordinateCap
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show 2*sites*(sites+S.card)+1 ≤ 2*sites*(sites+(ambient+sites))+1 from
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hS _)) _)
  have hInput := Q.uniform_input_bound hCoord hH hLength hShifts
  have hParam := Q.uniform_parameter_bound hCoeffs hOffset hCoord hInput
  have hOrd (a : ℤ) (ha : a ∈ labels Int.add 0 ordinary) : |a| ≤ (sites:ℤ)*H := by
    have hh := abs_chain_labels_le hH hShifts ha
    rw [abs_zero,zero_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLength) hH)
  have hReserved : Q.reserved.card ≤ sites := by
    exact Finset.card_image_le.trans (by simpa only [Finset.card_univ] using hSize)
  have hAll : (Q.reserved ∪ more).card ≤ 2*sites := by
    have hL := Finset.card_union_le Q.reserved more
    omega
  refine ⟨?_,?_⟩
  · intro a ha
    have hh := Q.reserved_abs_bound hCoord hInput hParam hRaw hNegative hOrd a ha
    apply hh.trans (le_trans ?_ (le_max_left _ _))
    apply max_le_max le_rfl
    apply max_le_max _ le_rfl
    exact add_le_add le_rfl (max_le_max le_rfl (by exact_mod_cast hCapacity))
  · intro i
    change auxiliaryClosingBound ambient (Q.reserved ∪ more).card H (Q.input i) (Q.parameters i) ≤
      closingLayerCap ambient sites H
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    unfold auxiliaryClosingBound
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by decide)
      exact_mod_cast (show 20*(10+ambient+24+(Q.reserved ∪ more).card)+1 ≤
        20*(10+ambient+24+2*sites)+1 by omega)
    · exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (hParam i)) (hInput i)) (by decide)

theorem closingLayerCap_cycle {ambient sites count : ℕ} {H a : ℤ}
    (hH : 0 ≤ H) (hCount : count ≤ sites)
    (hA : |a| ≤ ((count*(ambient+count)+1 : ℕ):ℤ)+(count:ℤ)*H) :
    |a| ≤ closingLayerCap ambient sites H := by
  apply hA.trans (le_trans _ ((le_max_left _ _).trans (le_max_right _ _)))
  apply add_le_add
  · exact_mod_cast (show count*(ambient+count)+1 ≤ sites*(ambient+sites)+1 from
      Nat.add_le_add_right (Nat.mul_le_mul hCount (Nat.add_le_add_left hCount _)) _)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) hH

end IntegralClosing

end Lax902677Proofs.Compact

end
