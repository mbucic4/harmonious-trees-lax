import Lax902677Proofs.Core.CyclicFibres
import Mathlib.Data.Int.Interval

/-! Incidence tests for palette segments. -/

namespace Lax902677Proofs.Compact

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def shiftSegment (r : ℕ) (x step : G) : Finset G :=
  (range (r + 1)).image (fun j => x + j • step)

omit [DecidableEq G] in
private theorem nsmul_negate (j : ℕ) (x : G) : j • (-x) = -(j • x) := by
  rw [← natCast_zsmul, zsmul_neg, natCast_zsmul]

theorem shiftSegment_neg (r : ℕ) (x step : G) :
    shiftSegment r x (-step) = shiftSegment r (x - r • step) step := by
  ext y
  simp only [shiftSegment, mem_image, mem_range]
  constructor <;> rintro ⟨j, hj, rfl⟩
  · refine ⟨r - j, by omega, ?_⟩
    rw [sub_nsmul step (Nat.le_of_lt_succ hj), nsmul_negate]
    abel
  · refine ⟨r - j, by omega, ?_⟩
    rw [nsmul_negate, sub_nsmul step (Nat.le_of_lt_succ hj)]
    abel

omit [DecidableEq G] in
private theorem sorted_segment_two_hits {r : ℕ} {a b h step : G}
    {a₀ a₁ b₀ b₁ : ℕ} (ha : a₀ < a₁) (ha₁ : a₁ ≤ r) (hb₀ : b₀ ≤ r) (hb₁ : b₁ ≤ r)
    (h₀ : a + a₀ • h = b + b₀ • step) (h₁ : a + a₁ • h = b + b₁ • step) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ ∃ k : ℤ, -(r : ℤ) ≤ k ∧ k ≤ r ∧ j • h = k • step := by
  refine ⟨a₁ - a₀, by omega, by omega, (b₁ : ℤ) - b₀, by omega, by omega, ?_⟩
  rw [sub_nsmul h ha.le, sub_zsmul, natCast_zsmul, natCast_zsmul]
  calc
    _ = (a + a₁ • h) - (a + a₀ • h) := by abel
    _ = (b + b₁ • step) - (b + b₀ • step) := by rw [h₀, h₁]
    _ = _ := by abel

theorem shift_segments_intersect_at_most_once (r : ℕ) (a b h step : G)
    (hAvoid : ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ r → j • h ≠ k • step) :
    (shiftSegment r a h ∩ shiftSegment r b step).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a₀, ha₀, hax⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨a₁, ha₁, hay⟩ := mem_image.mp (mem_inter.mp hy).1
  obtain ⟨b₀, hb₀, hbx⟩ := mem_image.mp (mem_inter.mp hx).2
  obtain ⟨b₁, hb₁, hby⟩ := mem_image.mp (mem_inter.mp hy).2
  have hA₀ := Nat.le_of_lt_succ (mem_range.mp ha₀)
  have hA₁ := Nat.le_of_lt_succ (mem_range.mp ha₁)
  have hB₀ := Nat.le_of_lt_succ (mem_range.mp hb₀)
  have hB₁ := Nat.le_of_lt_succ (mem_range.mp hb₁)
  have h₀ := hax.trans hbx.symm
  have h₁ := hay.trans hby.symm
  by_contra hxy
  have hDiff : a₀ ≠ a₁ := fun he => hxy (hax.symm.trans (he ▸ hay))
  have hSome := (lt_or_gt_of_ne hDiff).elim
    (fun hLt => sorted_segment_two_hits hLt hA₁ hB₀ hB₁ h₀ h₁)
    (fun hLt => sorted_segment_two_hits hLt hA₀ hB₁ hB₀ h₁ h₀)
  obtain ⟨j, hj₀, hj₁, k, hk₀, hk₁, he⟩ := hSome
  exact hAvoid j hj₀ hj₁ k hk₀ hk₁ he

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem cast_segment_injective {s k : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (x : ZMod n) :
    Set.InjOn (fun i : ℕ => x + i • (s : ZMod n)) (Set.Iio k) := by
  intro i hi j hj he
  have hi' : i * s < n := (Nat.mul_lt_mul_of_pos_right hi hs).trans_le hk
  have hj' : j * s < n := (Nat.mul_lt_mul_of_pos_right hj hs).trans_le hk
  have he' : ((i * s : ℕ) : ZMod n) = ((j * s : ℕ) : ZMod n) := by
    simpa only [nsmul_eq_mul, Nat.cast_mul] using add_left_cancel he
  have hVal := congrArg ZMod.val he'
  rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hVal
  exact Nat.eq_of_mul_eq_mul_right hs hVal

omit [NeZero n] in
/-- Visiting the same position of a digit word over its repetitions costs at
most the mass on one path segment, with no wrapping multiplicities. -/
theorem sum_cast_segment_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (x : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ y, 0 ≤ mass y) :
    (∑ i ∈ range k, mass (x + i • (s : ZMod n))) ≤
      ∑ y ∈ shiftSegment r x (s : ZMod n), mass y := by
  let f (i : ℕ) := x + i • (s : ZMod n)
  have hInj : Set.InjOn f (range k : Set ℕ) := by
    intro a ha b hb hab
    exact cast_segment_injective hs hk x (mem_range.mp ha) (mem_range.mp hb) hab
  rw [← sum_image hInj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_image (range_subset_range.mpr hkr))
    (fun y _ _ => hMass y)

omit [NeZero n] in
theorem sum_cast_negative_segment_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (x : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ y, 0 ≤ mass y) :
    (∑ i ∈ range k, mass (x + i • -(s : ZMod n))) ≤
      ∑ y ∈ shiftSegment r (x - r • (s : ZMod n)) (s : ZMod n), mass y := by
  have hPos := sum_cast_segment_le hs hk hkr (-x) (fun y => mass (-y)) (fun y => hMass (-y))
  have hImage : (shiftSegment r (-x) (s : ZMod n)).image Neg.neg = shiftSegment r x (-(s : ZMod n)) := by
    simp only [shiftSegment, image_image, Function.comp_def, neg_add, neg_neg, nsmul_negate]
  rw [← sum_image neg_injective.injOn, hImage, shiftSegment_neg] at hPos
  simpa only [neg_add, neg_neg, nsmul_negate] using hPos

/-- Possible increments for a trade segment that has two points on a path segment. -/
noncomputable def badSegmentIncrements (r : ℕ) (step : ZMod n) : Finset (ZMod n) :=
  (Icc 1 r).biUnion fun j => (Icc (-(r : ℤ)) r).biUnion fun k =>
    univ.filter (fun h => (j : ZMod n) * h = k • step)

theorem mem_badSegmentIncrements {r : ℕ} {h step : ZMod n} :
    h ∈ badSegmentIncrements r step ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ ∃ k : ℤ, -(r : ℤ) ≤ k ∧ k ≤ r ∧ j • h = k • step := by
  simp only [badSegmentIncrements, mem_biUnion, mem_Icc, mem_filter, mem_univ, true_and,
    nsmul_eq_mul]
  aesop

theorem card_badSegmentIncrements (r : ℕ) (step : ZMod n) :
    (badSegmentIncrements r step).card ≤ r * (2 * r + 1) * r := by
  classical
  have hNat : (Icc 1 r : Finset ℕ).card = r := by simp
  have hInt : (Icc (-(r : ℤ)) r).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  unfold badSegmentIncrements
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ Icc 1 r, (2 * r + 1) * r := by
      apply sum_le_sum
      intro j hj
      have hjPos : 0 < j := (mem_Icc.mp hj).1
      have hjLe : j ≤ r := (mem_Icc.mp hj).2
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _k ∈ Icc (-(r : ℤ)) r, r := by
          apply sum_le_sum
          intro k _
          exact (by simpa using
            CompactDense.nat_affine_fibre_card_le hjPos 0 (k • step) :
            (univ.filter (fun h : ZMod n => (j : ZMod n) * h = k • step)).card ≤ j).trans hjLe
        _ = _ := by rw [sum_const, hInt, smul_eq_mul]
    _ = _ := by rw [sum_const, hNat, smul_eq_mul, Nat.mul_assoc]

theorem exists_bad_palette_congruences {D : ℕ} (r : ℕ) (step : Fin D → ZMod n) :
    ∃ bad : Finset (ZMod n), bad.card ≤ D * (r * (2 * r + 1) * r) ∧
      ∀ h ∉ bad, ∀ j (m : ℕ), 1 ≤ m → m ≤ r →
        ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ r → m • h ≠ k • step j := by
  classical
  let bad := (univ : Finset (Fin D)).biUnion fun j => badSegmentIncrements r (step j)
  refine ⟨bad, card_biUnion_le.trans ?_, ?_⟩
  · simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin D))) => card_badSegmentIncrements r (step j))
  · intro h hh j m hmL hmU k hkL hkU he
    exact hh (mem_biUnion.mpr ⟨j, mem_univ _, mem_badSegmentIncrements.mpr
      ⟨m, hmL, hmU, k, hkL, hkU, he⟩⟩)

/-- A single exceptional set works simultaneously for every translate of every path segment. -/
theorem exists_bad_palette_increments {D : ℕ} (r : ℕ) (step : Fin D → ZMod n) :
    ∃ bad : Finset (ZMod n), bad.card ≤ D * (r * (2 * r + 1) * r) ∧
      ∀ h ∉ bad, ∀ j a b,
        (shiftSegment r a h ∩ shiftSegment r b (step j)).card ≤ 1 := by
  obtain ⟨bad, hCard, hTest⟩ := exists_bad_palette_congruences r step
  exact ⟨bad, hCard, fun h hh j a b => shift_segments_intersect_at_most_once r a b h (step j) (hTest h hh j)⟩

end Lax902677Proofs.Compact
