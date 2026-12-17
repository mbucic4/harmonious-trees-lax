import Lax902677Proofs.Core.Segments

/-! ## Palette Moves -/

section

/-! Two initial random steps preserve the palette segment bounds. -/

namespace Lax902677Proofs.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]

noncomputable def shiftAverage (shift : I → G) (μ : I → ℝ) (f : G → ℝ) (x : G) : ℝ :=
  ∑ i, μ i * f (x + shift i)

omit [DecidableEq G] in
theorem shiftAverage_mono (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    {f g : G → ℝ} (hfg : ∀ x, f x ≤ g x) (x : G) :
    shiftAverage shift μ f x ≤ shiftAverage shift μ g x :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hfg _) (hμ i))

omit [Fintype I] in
private theorem shiftSegment_image_add (r : ℕ) (x a step : G) :
    (shiftSegment r x step).image (fun y => y + a) = shiftSegment r (x + a) step := by
  rw [shiftSegment, image_image, shiftSegment]
  exact image_congr (fun j _ => by dsimp; abel)

theorem shiftAverage_segment_le (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hTotal : ∑ i, μ i = 1) {r : ℕ} (step : G) (f : G → ℝ) (δ : ℝ)
    (hSegment : ∀ x, ∑ y ∈ shiftSegment r x step, f y ≤ δ) (x : G) :
    ∑ y ∈ shiftSegment r x step, shiftAverage shift μ f y ≤ δ := by
  classical
  simp only [shiftAverage]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, μ i * δ := by
      apply sum_le_sum
      intro i _
      rw [← mul_sum, ← sum_image (add_left_injective (shift i)).injOn, shiftSegment_image_add]
      exact mul_le_mul_of_nonneg_left (hSegment _) (hμ i)
    _ = _ := by rw [← sum_mul, hTotal, one_mul]

/-- One row step followed by a column step costs at most the column segment bound.
In the reverse order, a hit at the middle vertex costs at most one additional bound. -/
theorem palette_two_step_deletion_bounds (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hTotal : ∑ i, μ i = 1) (deletedRows deletedCols : Finset G) (r : ℕ) (step : G) (δ : ℝ) :
    let P := shiftAverage shift μ
    let Pstar := shiftAverage (fun i => -shift i) μ
    let A (x : G) : ℝ := if x ∈ deletedRows then 1 else 0
    let B (y : G) : ℝ := if y ∈ deletedCols then 1 else 0
    let u (x : G) := if x ∈ deletedRows then 0 else P B x
    let v := Pstar A
    (∀ x, ∑ y ∈ shiftSegment r x step, u y ≤ δ) →
    (∀ x, ∑ y ∈ shiftSegment r x step, v y ≤ δ) →
    (∀ x, ∑ y ∈ shiftSegment r x step, P v y ≤ δ) ∧
      ∀ x, ∑ y ∈ shiftSegment r x step, Pstar (P B) y ≤ 2 * δ := by
  dsimp only
  intro hU hV
  refine ⟨shiftAverage_segment_le shift μ hμ hTotal step _ δ hV, ?_⟩
  let A (x : G) : ℝ := if x ∈ deletedRows then 1 else 0
  let B (y : G) : ℝ := if y ∈ deletedCols then 1 else 0
  let u (x : G) := if x ∈ deletedRows then 0 else shiftAverage shift μ B x
  let Pstar := shiftAverage (fun i => -shift i) μ
  have hPoint (y : G) : shiftAverage shift μ B y ≤ A y + u y := by
    by_cases hy : y ∈ deletedRows
    · have hOne : shiftAverage shift μ B y ≤ shiftAverage shift μ (fun _ => 1) y :=
        shiftAverage_mono shift μ hμ (fun x => by by_cases hx : x ∈ deletedCols <;> simp [B, hx]) y
      simpa [shiftAverage, hTotal, A, u, hy] using hOne
    · simp [A, u, hy]
  have hAdd (y : G) : Pstar (fun x => A x + u x) y = Pstar A y + Pstar u y := by
    simp only [Pstar, shiftAverage, mul_add, sum_add_distrib]
  intro x
  change (∑ y ∈ shiftSegment r x step, Pstar (shiftAverage shift μ B) y) ≤ _
  calc
    _ ≤ ∑ y ∈ shiftSegment r x step, (Pstar A y + Pstar u y) :=
      sum_le_sum (fun y _ => (shiftAverage_mono _ μ hμ hPoint y).trans_eq (hAdd y))
    _ = _ + _ := sum_add_distrib
    _ ≤ δ + δ := add_le_add (hV x) (shiftAverage_segment_le _ μ hμ hTotal step u δ hU x)
    _ = _ := by ring

section Mass

variable [Fintype G]

/-- Restricting the starting sites can only decrease the mass that lands on
the deleted sites. On the whole group the mass equals the number deleted. -/
theorem total_shiftAverage_deletion_le (shift : I → G) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hTotal : ∑ i, μ i = 1) (starts deleted : Finset G) :
    (∑ x ∈ starts, shiftAverage shift μ (fun y => if y ∈ deleted then 1 else 0) x) ≤ deleted.card := by
  classical
  let f (y : G) : ℝ := if y ∈ deleted then 1 else 0
  have hf (y : G) : 0 ≤ f y := by dsimp [f]; split_ifs <;> norm_num
  have hMass (i : I) : ∑ x, f (x + shift i) = (deleted.card : ℝ) := by
    calc
      _ = ∑ y, f y := Fintype.sum_equiv (Equiv.addRight (shift i)) _ _ (fun _ => rfl)
      _ = _ := by dsimp [f]; rw [← sum_filter, filter_mem_eq_inter, univ_inter]; simp
  calc
    _ ≤ ∑ x, shiftAverage shift μ f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      sum_nonneg (fun i _ => mul_nonneg (hμ i) (hf _)))
    _ = _ := by
      simp only [shiftAverage]
      rw [sum_comm]
      simp only [← mul_sum, hMass, ← sum_mul, hTotal, one_mul]

end Mass

end Lax902677Proofs.Compact

end

/-! ## Palette Incidence Sums -/

section

/-! Express the path segment bounds as weighted row and colour incidences. -/

namespace Lax902677Proofs.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]

theorem row_segment_incidence_sum (shift : I → G) (μ : I → ℝ)
    (sites deletedRows deletedColours : Finset G) :
    (∑ x ∈ sites, if x ∈ deletedRows then 0 else
      shiftAverage shift μ (fun y => if y ∈ deletedColours then 1 else 0) x) =
      ∑ i, μ i * ((deletedColours.filter (fun y => y - shift i ∈ sites ∧ y - shift i ∉ deletedRows)).card : ℝ) := by
  classical
  have hStep (x : G) :
      (if x ∈ deletedRows then 0 else shiftAverage shift μ (fun y => if y ∈ deletedColours then 1 else 0) x) =
        ∑ i, μ i * (if x + shift i ∈ deletedColours ∧ x ∉ deletedRows then 1 else 0) := by
    by_cases hx : x ∈ deletedRows <;> simp [shiftAverage, hx]
  simp_rw [hStep]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  let sources := sites.filter (fun x => x + shift i ∈ deletedColours ∧ x ∉ deletedRows)
  let targets := deletedColours.filter (fun y => y - shift i ∈ sites ∧ y - shift i ∉ deletedRows)
  have hImage : sources.image (fun x => x + shift i) = targets := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxS, hxT, hxLive⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxT, by simpa only [add_sub_cancel_right] using And.intro hxS hxLive⟩
    · intro hy
      obtain ⟨hyT, hyS, hyLive⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨y - shift i, mem_filter.mpr
        ⟨hyS, by simpa only [sub_add_cancel] using And.intro hyT hyLive⟩, sub_add_cancel ..⟩
  rw [← sum_filter]
  change (∑ _ ∈ sources, (1 : ℝ)) = (targets.card : ℝ)
  rw [← hImage, card_image_of_injective _ (add_left_injective _)]
  simp

theorem column_segment_incidence_sum (shift : I → G) (μ : I → ℝ)
    (sites deletedRows : Finset G) :
    (∑ y ∈ sites, shiftAverage (fun i => -shift i) μ (fun x => if x ∈ deletedRows then 1 else 0) y) =
      ∑ i, μ i * ((deletedRows.filter (fun x => x + shift i ∈ sites)).card : ℝ) := by
  classical
  simp only [shiftAverage, ← sub_eq_add_neg]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  let sources := sites.filter (fun y => y - shift i ∈ deletedRows)
  let targets := deletedRows.filter (fun x => x + shift i ∈ sites)
  have hImage : sources.image (fun y => y - shift i) = targets := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hyS, hyT⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hyT, by rwa [sub_add_cancel]⟩
    · intro hx
      obtain ⟨hxT, hxS⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨x + shift i, mem_filter.mpr ⟨hxS, by rwa [add_sub_cancel_right]⟩, add_sub_cancel_right ..⟩
  rw [← sum_filter]
  change (∑ _ ∈ sources, (1 : ℝ)) = (targets.card : ℝ)
  have hInj : Function.Injective (fun y : G => y - shift i) := (Equiv.subRight (shift i)).injective
  rw [← hImage, card_image_of_injective _ hInj]
  simp

theorem weighted_label_hits_le (label : I → G) (hInj : Function.Injective label) (μ : I → ℝ)
    (test : Finset G) {M : ℝ} (hM : ∀ i, μ i ≤ M) :
    (∑ i, if label i ∈ test then μ i else 0) ≤ M * ((univ.image label ∩ test).card : ℝ) := by
  classical
  let hits := (univ : Finset I).filter (fun i => label i ∈ test)
  have hImage : hits.image label = univ.image label ∩ test := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hi).2⟩
    · intro hy
      obtain ⟨hy, ht⟩ := mem_inter.mp hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
  have hCount : hits.card = (univ.image label ∩ test).card := by rw [← hImage, card_image_of_injective _ hInj]
  rw [← sum_filter]
  calc
    _ ≤ ∑ _i ∈ hits, M := sum_le_sum (fun i _ => hM i)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, hCount, mul_comm]

end Lax902677Proofs.Compact

end
