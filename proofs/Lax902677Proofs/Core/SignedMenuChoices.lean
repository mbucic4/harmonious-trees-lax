import Lax902677Proofs.Core.CyclicFibres
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! ## Signed Menus -/

section

/-! A finite catalogue covers every list of at most ten signed affine requests. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

abbrev SignedRequest (n : ℕ) := Bool × ZMod n × Fin 3

abbrev SignedMenu (n : ℕ) := Fin 10 → Option (SignedRequest n)

def signedMenuActive (M : SignedMenu n) : Finset (Fin 10) :=
  univ.filter (fun j => (M j).isSome)

def signedMenuData (M : SignedMenu n) (j : Fin 10) : SignedRequest n :=
  (M j).getD (true,0,0)

def signedMenuSlope (M : SignedMenu n) (j : Fin 10) : ℤ :=
  if (signedMenuData M j).1 then 1 else -1

theorem signedMenuSlope_natAbs (M : SignedMenu n) (j : Fin 10) :
    (signedMenuSlope M j).natAbs = 1 := by
  unfold signedMenuSlope
  split <;> decide

theorem card_signedMenu (n : ℕ) [NeZero n] : Fintype.card (SignedMenu n) = (1+6*n)^10 := by
  simp only [SignedMenu,SignedRequest,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,ZMod.card]
  ring

theorem signed_menu_represents {J : Type*} [DecidableEq J] (requests : Finset J)
    (hSmall : requests.card ≤ 10) (slope : J → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (hSlope : ∀ j ∈ requests, slope j = 1 ∨ slope j = -1) :
    ∃ (M : SignedMenu n) (e : requests ≃ signedMenuActive M), ∀ j : requests,
      signedMenuSlope M (e j) = slope j.val ∧ (signedMenuData M (e j)).2.1 = c j.val ∧
        (signedMenuData M (e j)).2.2 = part j.val := by
  classical
  have hCard : Fintype.card requests ≤ Fintype.card (Fin 10) := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using hSmall
  obtain ⟨place⟩ : Nonempty (requests ↪ Fin 10) := Function.Embedding.nonempty_of_card_le hCard
  let pick (j : requests) : SignedRequest n := (decide (slope j.val = 1),c j.val,part j.val)
  let M (i : Fin 10) := if hi : i ∈ Set.range place then some (pick hi.choose) else none
  have hAt (j : requests) : M (place j) = some (pick j) := by
    have hj : place j ∈ Set.range place := ⟨j,rfl⟩
    simp only [M,dif_pos hj]
    rw [place.injective hj.choose_spec]
  have hRange (i : Fin 10) : i ∈ signedMenuActive M ↔ i ∈ Set.range place := by
    simp only [signedMenuActive,mem_filter,mem_univ,true_and]
    by_cases hi : i ∈ Set.range place
    · simp only [M,dif_pos hi,Option.isSome_some,hi]
    · simp only [M,dif_neg hi,Option.isSome_none,hi,Bool.false_eq_true]
  let e : requests ≃ signedMenuActive M :=
    ⟨fun j => ⟨place j,(hRange (place j)).mpr ⟨j,rfl⟩⟩,
      fun i => ((hRange i.val).mp i.property).choose,
      fun j => place.injective (((hRange (place j)).mp ((hRange (place j)).mpr ⟨j,rfl⟩)).choose_spec),
      fun i => Subtype.ext (((hRange i.val).mp i.property).choose_spec)⟩
  refine ⟨M,e,fun j => ?_⟩
  change signedMenuSlope M (place j) = slope j.val ∧
    (signedMenuData M (place j)).2.1 = c j.val ∧ (signedMenuData M (place j)).2.2 = part j.val
  rcases hSlope j.val j.property with h | h
  · simp [signedMenuSlope,signedMenuData,hAt,pick,h]
  · simp [signedMenuSlope,signedMenuData,hAt,pick,h]

end

end Lax902677Proofs.CompactDense

end

/-! ## Catalogue Validity -/

section

/-! The invalid choices for a signed affine catalogue occupy bounded fibres. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

variable {n : ℕ} [NeZero n] {J : Type*} [DecidableEq J]

def affineComparisonChoices (tests : Finset (J × J × ZMod n)) (slope : J → ℤ)
    (offset : J → ZMod n) : Finset (ZMod n) :=
  univ.filter (fun x => ∀ e ∈ tests,
    (slope e.1 : ZMod n)*x+offset e.1-((slope e.2.1 : ZMod n)*x+offset e.2.1) ≠ e.2.2)

theorem invalid_affine_choices_le (tests : Finset (J × J × ZMod n)) (slope : J → ℤ)
    (offset : J → ZMod n) (C : ℕ)
    (hSlope : ∀ e ∈ tests, (slope e.1-slope e.2.1).natAbs ≤ C)
    (hNonconstant : ∀ e ∈ tests, slope e.1 = slope e.2.1 → offset e.1-offset e.2.1 ≠ e.2.2) :
    (univ \ affineComparisonChoices tests slope offset).card ≤ tests.card*C := by
  classical
  let fibre (e : J × J × ZMod n) := (univ : Finset (ZMod n)).filter (fun x =>
    ((slope e.1-slope e.2.1 : ℤ) : ZMod n)*x+(offset e.1-offset e.2.1)=e.2.2)
  have hSub : univ \ affineComparisonChoices tests slope offset ⊆ tests.biUnion fibre := by
    intro x hx
    have hp := (mem_sdiff.mp hx).2
    simp only [affineComparisonChoices,mem_filter,mem_univ,true_and] at hp
    push_neg at hp
    obtain ⟨e,he,hEq⟩ := hp
    apply mem_biUnion.mpr
    refine ⟨e,he,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    push_cast
    linear_combination hEq
  have hF (e : J × J × ZMod n) (he : e ∈ tests) : (fibre e).card ≤ C := by
    by_cases h : slope e.1=slope e.2.1
    · have hEmpty : fibre e = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hNonconstant e he h (by simpa [h] using (mem_filter.mp hx).2)
      simp [hEmpty]
    · exact (int_affine_fibre_card_le (sub_ne_zero.mpr h) (offset e.1-offset e.2.1) e.2.2).trans (hSlope e he)
  exact (card_le_card hSub).trans (card_biUnion_le.trans (by simpa using sum_le_sum hF))

theorem affine_comparison_choices_card (tests : Finset (J × J × ZMod n)) (slope : J → ℤ)
    (offset : J → ZMod n) (C : ℕ)
    (hSlope : ∀ e ∈ tests, (slope e.1-slope e.2.1).natAbs ≤ C)
    (hNonconstant : ∀ e ∈ tests, slope e.1 = slope e.2.1 → offset e.1-offset e.2.1 ≠ e.2.2) :
    n-tests.card*C ≤ (affineComparisonChoices tests slope offset).card := by
  have hBad := invalid_affine_choices_le tests slope offset C hSlope hNonconstant
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card] at hBad
  omega

end Lax902677Proofs.CompactDense

end

/-! ## Signed Menu Choices -/

section

/-! Every compatible signed menu has all but a bounded number of cyclic trials. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

def signedMenuPart (M : SignedMenu n) (j : Fin 10) : Fin 3 := (signedMenuData M j).2.2

def signedMenuOffset (M : SignedMenu n) (j : Fin 10) : ZMod n := (signedMenuData M j).2.1

def signedMenuValue (M : SignedMenu n) (j : Fin 10) (x : ZMod n) : ZMod n :=
  (signedMenuSlope M j : ZMod n)*x + signedMenuOffset M j

def signedMenuTests (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) :
    Finset (Fin 10 × Fin 10 × ZMod n) :=
  (((signedMenuActive M) ×ˢ (signedMenuActive M)).filter (fun ij => ij.1 ≠ ij.2)).biUnion
    (fun ij => (shifts (signedMenuPart M ij.1) (signedMenuPart M ij.2)).image (fun a => (ij.1,ij.2,a)))

theorem mem_signedMenuTests (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (i j : Fin 10) (δ : ZMod n) :
    (i,j,δ) ∈ signedMenuTests M shifts ↔
      i ∈ signedMenuActive M ∧ j ∈ signedMenuActive M ∧ i ≠ j ∧
        δ ∈ shifts (signedMenuPart M i) (signedMenuPart M j) := by
  simp only [signedMenuTests,mem_biUnion,mem_filter,mem_product,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hne⟩,a,ha,hEq⟩
    rcases hEq with ⟨rfl,rfl,rfl⟩
    exact ⟨hu,hv,hne,ha⟩
  · rintro ⟨hi,hj,hne,hδ⟩
    exact ⟨(i,j),⟨⟨hi,hj⟩,hne⟩,δ,hδ,rfl,rfl,rfl⟩

def signedMenuCompatible (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) : Prop :=
  ∀ e ∈ signedMenuTests M shifts, signedMenuSlope M e.1 = signedMenuSlope M e.2.1 →
    signedMenuOffset M e.1 - signedMenuOffset M e.2.1 ≠ e.2.2

def signedMenuTrials (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) :
    Finset (ZMod n) :=
  affineComparisonChoices (signedMenuTests M shifts) (signedMenuSlope M) (signedMenuOffset M)

theorem signed_menu_trial_no_conflict (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    {i j : Fin 10} (hi : i ∈ signedMenuActive M) (hj : j ∈ signedMenuActive M) (hne : i ≠ j)
    {δ : ZMod n} (hδ : δ ∈ shifts (signedMenuPart M i) (signedMenuPart M j))
    {x : ZMod n} (hx : x ∈ signedMenuTrials M shifts) :
    signedMenuValue M i x - signedMenuValue M j x ≠ δ := by
  simp only [signedMenuTrials,affineComparisonChoices,mem_filter,mem_univ,true_and] at hx
  exact hx _ ((mem_signedMenuTests M shifts i j δ).mpr ⟨hi,hj,hne,hδ⟩)

theorem signed_menu_trial_injective (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hZero : ∀ i j, 0 ∈ shifts i j) {x : ZMod n} (hx : x ∈ signedMenuTrials M shifts) :
    Set.InjOn (fun i => signedMenuValue M i x) (signedMenuActive M : Set (Fin 10)) := by
  intro i hi j hj hEq
  by_contra hne
  exact signed_menu_trial_no_conflict M shifts hi hj hne (hZero _ _) hx (sub_eq_zero.mpr hEq)

theorem signed_menu_tests_card (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) : (signedMenuTests M shifts).card ≤ 100*B := by
  have hActive : (signedMenuActive M).card ≤ 10 := by
    exact (card_le_card (subset_univ _)).trans_eq (by simp)
  let P := ((signedMenuActive M) ×ˢ (signedMenuActive M)).filter (fun ij => ij.1 ≠ ij.2)
  have hP : P.card ≤ 100 := by
    exact (card_le_card (filter_subset _ _)).trans ((card_product ..).trans_le
      ((Nat.mul_le_mul hActive hActive).trans_eq (by decide)))
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun ij (_ : ij ∈ P) => card_image_le.trans (hShift _ _))).trans ?_
  rw [sum_const]
  change P.card*B ≤ 100*B
  exact Nat.mul_le_mul_right B hP

theorem signed_menu_trials_card (M : SignedMenu n) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) (hCompatible : signedMenuCompatible M shifts) :
    n-200*B ≤ (signedMenuTrials M shifts).card := by
  have hSlope (e : Fin 10 × Fin 10 × ZMod n) :
      (signedMenuSlope M e.1-signedMenuSlope M e.2.1).natAbs ≤ 2 := by
    unfold signedMenuSlope
    split <;> split <;> decide
  have hCount := affine_comparison_choices_card (signedMenuTests M shifts)
    (signedMenuSlope M) (signedMenuOffset M) 2 (fun e _ => hSlope e) hCompatible
  have hBad : (signedMenuTests M shifts).card*2 ≤ 200*B := by
    calc
      _ ≤ (100*B)*2 := Nat.mul_le_mul_right 2 (signed_menu_tests_card M shifts B hShift)
      _ = _ := by ring
  exact (Nat.sub_le_sub_left hBad n).trans hCount

end

end Lax902677Proofs.CompactDense

end
