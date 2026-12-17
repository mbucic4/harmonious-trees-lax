import Lax902677Proofs.Core.BalancedWeights
import Lax902677Proofs.Core.PaletteWalks
import Lax902677Proofs.Core.Segments
import Lax902677Proofs.TradePlacement

/-! The geometric footprints of walks formed by repeating a single pair. -/

namespace Lax902677Proofs.Compact

open Finset TradeWalk CycleTrades TradePlacement

variable {G I : Type*} [AddCommGroup G] [DecidableEq G]

private theorem mem_segment_offset {r j : ℕ} (hj : j ≤ r) (x h : G) :
    x + j • h ∈ shiftSegment r x h :=
  mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩

/-- Batching copies of a pair for a trade confines its row and column
vertices to one translate of its increment segment on each side. -/
theorem repeatedPair_regions (shift : I → G) (x : G) (i j : I) {k r : ℕ} (hk : k ≤ r) :
    let h := shift i - shift j
    ∀ e ∈ realisedWord shift (repeatWord [(i, j)] k) (.inl x),
      isLiveEdge (shiftSegment r x h) (shiftSegment r (x + shift i) h) e := by
  let h := shift i - shift j
  dsimp only
  rw [realisedWord_repeat]
  intro e he
  obtain ⟨t, ht, hPair⟩ := List.mem_flatMap.mp he
  have htLt := List.mem_range.mp ht
  have htU : t ≤ r := by omega
  have htNext : t + 1 ≤ r := by omega
  have hShift : shiftSum shift [(i, j)] = h := by simp [shiftSum, h]
  simp only [hShift, realisedFinish, realisedWord, steps, arcs, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hPair
  have hColumn : x + t • h + shift i = x + shift i + t • h := by abel
  have hRow : x + t • h + shift i - shift j = x + (t + 1) • h := by
    rw [succ_nsmul]
    dsimp [h]
    abel
  rcases hPair with rfl | rfl
  · change x + t • h ∈ shiftSegment r x h ∧ x + t • h + shift i ∈ shiftSegment r (x + shift i) h
    rw [hColumn]
    exact ⟨mem_segment_offset htU x h, mem_segment_offset htU (x + shift i) h⟩
  · change x + t • h + shift i - shift j ∈ shiftSegment r x h ∧
      x + t • h + shift i ∈ shiftSegment r (x + shift i) h
    rw [hRow, hColumn]
    exact ⟨mem_segment_offset htNext x h, mem_segment_offset htU (x + shift i) h⟩

section WeightedVisits

variable {n : ℕ} [NeZero n]

def traversalType {G I : Type*} : Edge I G → I
  | .positive i _ _ | .negative i _ _ => i

def traversalRow {G I : Type*} : Edge I G → G
  | .positive _ x _ | .negative _ x _ => x

/-- With a start at every group element, the starts that can use a fixed edge
at one word position are all distinct sites on one digit segment. -/
theorem weighted_digit_visits_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (forward : Bool) (offset target : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x)
    (H : ℝ) (hSegment : ∀ b, ∑ x ∈ shiftSegment r b (s : ZMod n), mass x ≤ H) :
    let step : ZMod n := if forward then s else -(s : ZMod n)
    (∑ start : ZMod n, mass start * (∑ t ∈ range k, if start + t • step + offset = target then 1 else 0)) ≤ H := by
  classical
  let step : ZMod n := if forward then s else -(s : ZMod n)
  change (∑ start : ZMod n, mass start * (∑ t ∈ range k,
    if start + t • step + offset = target then 1 else 0)) ≤ H
  have hSum : (∑ start : ZMod n, mass start * (∑ t ∈ range k,
      if start + t • step + offset = target then 1 else 0)) =
      ∑ t ∈ range k, mass (target - offset + t • (-step)) := by
    simp only [mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have he (start : ZMod n) : start + t • step + offset = target ↔
        start = target - offset + t • (-step) := by
      have hd : t • (-step) = -(t • step) := by simp
      rw [hd, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    simp only [he, sum_ite_eq', mem_univ, ite_true]
  rw [hSum]
  cases forward
  · have hs₁ : -step = (s : ZMod n) := by simp [step]
    rw [hs₁]
    exact (sum_cast_segment_le hs hk hkr _ mass hMass).trans (hSegment _)
  · have hs₁ : -step = -(s : ZMod n) := by simp [step]
    rw [hs₁]
    exact (sum_cast_negative_segment_le hs hk hkr _ mass hMass).trans (hSegment _)

variable [DecidableEq I]

omit [NeZero n] in
private theorem translated_traversal_count (e : Edge I (ZMod n)) (i : I) (target t : ZMod n) :
    |edgeContribution i target (edgeTranslation t e)| =
      if traversalType e = i ∧ t + traversalRow e = target then 1 else 0 := by
  cases e with
  | positive j x y =>
    by_cases h : j = i ∧ t + x = target <;>
      simp [edgeTranslation, edgeContribution, traversalType, traversalRow, add_comm x t, h]
  | negative j x y =>
    by_cases h : j = i ∧ t + x = target <;>
      simp [edgeTranslation, edgeContribution, traversalType, traversalRow, add_comm x t, h]

/-- Repeating any word with a digit displacement charges at most one segment's
mass for each position of the specified type, even if the word has repeated edges. -/
theorem weighted_digit_traversals_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (forward : Bool) (word : List (Edge I (ZMod n))) (i : I) (target : ZMod n)
    (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x)
    (H : ℝ) (hSegment : ∀ b, ∑ x ∈ shiftSegment r b (s : ZMod n), mass x ≤ H) :
    let step : ZMod n := if forward then s else -(s : ZMod n)
    (∑ start : ZMod n, mass start * ∑ t ∈ range k,
      pathLoad (word.map (edgeTranslation (start + t • step))) i target) ≤
      ((word.map traversalType).count i : ℝ) * H := by
  classical
  let step : ZMod n := if forward then s else -(s : ZMod n)
  change (∑ start : ZMod n, mass start * ∑ t ∈ range k,
    pathLoad (word.map (edgeTranslation (start + t • step))) i target) ≤ _
  induction word with
  | nil => simp [pathLoad]
  | cons e rest ih =>
    simp only [List.map_cons, pathLoad, List.sum_cons, sum_add_distrib, mul_add,
      translated_traversal_count, List.count_cons, beq_iff_eq]
    have hFirst : (∑ start : ZMod n, mass start * (∑ t ∈ range k,
        if traversalType e = i ∧ start + t • step + traversalRow e = target then 1 else 0)) ≤
        (if traversalType e = i then H else 0) := by
      by_cases h : traversalType e = i
      · simpa only [h, true_and, ite_true] using weighted_digit_visits_le hs hk hkr forward
          (traversalRow e) target mass hMass H hSegment
      · simp [h]
    have hBound := add_le_add hFirst ih
    by_cases h : traversalType e = i
    · simpa only [pathLoad, h, ite_true, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm H, add_assoc, and_true] using hBound
    · simpa only [pathLoad, h, ite_false, and_false, add_zero, zero_add] using hBound

end WeightedVisits

end Lax902677Proofs.Compact
