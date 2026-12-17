import Lax902677Proofs.Core.PaletteRepeatSurvival
import Lax902677Proofs.Core.PaletteTraversal
import Lax902677Proofs.Core.UniformWalk

/-! ## Palette Block Survival -/

section

/-! Adding the visit bounds for all successive digit blocks of a palette walk. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades DenseExact TradeWalk

variable {n : ℕ} [NeZero n] {I : Type*}

structure PaletteDigitBlock (shift : I → ZMod n) (r : ℕ) where
  word : List (I × I)
  step : ℕ
  copies : ℕ
  positive : 0 < step
  bounded : copies ≤ r + 1
  noWrap : copies * step ≤ n
  displacement : shiftSum shift word = (step : ZMod n)

def PaletteDigitBlock.concatenate {shift : I → ZMod n} {r : ℕ}
    (blocks : List (PaletteDigitBlock shift r)) : List (I × I) :=
  blocks.flatMap (fun block => repeatWord block.word block.copies)

theorem expected_dead_digit_blocks_le [Fintype I] {shift : I → ZMod n} {r : ℕ}
    (law : FiniteLaw I) (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n))
    (blocks : List (PaletteDigitBlock shift r)) (H : ℝ)
    (hRows : ∀ block ∈ blocks, ∀ z, ∑ x ∈ shiftSegment r z (block.step : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) x ≤ H)
    (hColumns : ∀ block ∈ blocks, ∀ z, ∑ x ∈ shiftSegment r z (block.step : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) x ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (PaletteDigitBlock.concatenate blocks) (sideVertex forward (base + initialStepShift shift forward p)))) ≤
        ((blocks.map (fun b => 2 * (b.word.length : ℝ))).sum) * H := by
  induction blocks generalizing base with
  | nil =>
    have he (p : I × I) : realisedWord shift (PaletteDigitBlock.concatenate (shift := shift) (r := r) [])
        (sideVertex forward (base + initialStepShift shift forward p)) = [] := by
      cases forward <;> rfl
    simp [he, deadTargetCount]
  | cons block rest ih =>
    let d := (block.copies : ℕ) • (block.step : ZMod n)
    let start' := if forward then base + d else base - d
    have hTail (p : I × I) : realisedFinish d (sideVertex forward (base + initialStepShift shift forward p)) =
        sideVertex forward (start' + initialStepShift shift forward p) := by
      cases forward
      · change (.inr ((base + initialStepShift shift false p) - d) : Sum (ZMod n) (ZMod n)) =
            .inr ((base - d) + initialStepShift shift false p)
        congr 1
        abel
      · change (.inl ((base + initialStepShift shift true p) + d) : Sum (ZMod n) (ZMod n)) =
            .inl ((base + d) + initialStepShift shift true p)
        congr 1
        abel
    have hHead := expected_dead_digit_block_le block.positive block.noWrap block.bounded shift law forward base
      rows columns block.word H block.displacement (hRows _ (List.mem_cons_self ..)) (hColumns _ (List.mem_cons_self ..))
    have hRest := ih start' (fun b hb => hRows b (List.mem_cons_of_mem _ hb))
      (fun b hb => hColumns b (List.mem_cons_of_mem _ hb))
    have hDisp : shiftSum shift (repeatWord block.word block.copies) = d := by
      rw [shiftSum_repeatWord, block.displacement]
    simp only [PaletteDigitBlock.concatenate, List.flatMap_cons, realisedWord_append, hDisp, hTail,
      deadTargetCount_append, FiniteLaw.expect_add, List.map_cons, List.sum_cons]
    exact (add_le_add hHead hRest).trans_eq (by ring)

def paletteDigitBlock (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (j : Fin D) : PaletteDigitBlock shift r where
  word := (group j).word
  step := r ^ j.val
  copies := DigitTrades.digit r z.val j.val
  positive := pow_pos hr _
  bounded := (Nat.mod_lt _ hr).le.trans (Nat.le_succ _)
  noWrap := (digit_displacement_le r z.val j.val).trans z.val_lt.le
  displacement := by simpa only [nsmul_eq_mul, mul_one] using (group j).shift_of_word

theorem paletteDigitBlock_concatenate (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) :
    PaletteDigitBlock.concatenate ((List.finRange D).map (paletteDigitBlock shift hr z group)) =
      digitWord shift 1 r D z.val group := by
  simp only [PaletteDigitBlock.concatenate, List.flatMap_map]
  rfl

theorem expected_dead_palette_digits_le [Fintype I] (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (law : FiniteLaw I) (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n))
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) (H : ℝ)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) y ≤ H)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) y ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (digitWord shift 1 r D z.val group) (sideVertex forward (base + initialStepShift shift forward p)))) ≤
        (4 * (D : ℝ)) * H := by
  let block := paletteDigitBlock shift hr z group
  let blocks := (List.finRange D).map block
  have hConcat : PaletteDigitBlock.concatenate blocks = digitWord shift 1 r D z.val group :=
    paletteDigitBlock_concatenate shift hr z group
  have hBudget : ((blocks.map (fun b => 2 * (b.word.length : ℝ))).sum) = 4 * (D : ℝ) := by
    norm_num [blocks, block, paletteDigitBlock, DigitPathGroup.word, List.map_map, Function.comp_def,
      List.map_const', mul_comm]
  have hb := expected_dead_digit_blocks_le law forward base rows columns blocks H
    (fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; exact hRows j)
    (fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; exact hColumns j)
  simpa only [hConcat, hBudget] using hb

omit [NeZero n] in
theorem realisedFinish_initialPair (shift : I → ZMod n) (forward : Bool) (x : ZMod n) (p : I × I) :
    realisedFinish (shiftSum shift [p]) (sideVertex forward x) =
      sideVertex forward (x + initialStepShift shift forward p) := by
  cases forward <;> simp [realisedFinish, sideVertex, initialStepShift, shiftSum, sub_eq_add_neg, add_comm]

omit [NeZero n] in
theorem expected_dead_initial_pair_le [Fintype I] (shift : I → ZMod n) (law : FiniteLaw I)
    (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n)) (H : ℝ)
    (hFirst : shiftAverage (fun i => if forward then shift i else -shift i) law.weight
      (deletedSiteIndicator (if forward then columns else rows)) base ≤ H)
    (hSecond : doubleAverage shift law.weight forward (deletedSiteIndicator (if forward then rows else columns)) base ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns (realisedWord shift [p] (sideVertex forward base))) ≤
      2 * H := by
  let first (p : I × I) := deletedSiteIndicator (if forward then columns else rows)
    (base + (if forward then shift p.1 else -shift p.1))
  let second (p : I × I) := deletedSiteIndicator (if forward then rows else columns)
    (base + initialStepShift shift forward p)
  have hScore (p : I × I) : deadTargetCount rows columns (realisedWord shift [p] (sideVertex forward base)) =
      first p + second p := by
    cases forward
    · have he : realisedWord shift [p] (.inr base) =
          [.negative p.1 (base + -shift p.1) base,
            .positive p.2 (base + -shift p.1) (base + -shift p.1 - -shift p.2)] := rfl
      simp only [sideVertex, Bool.false_eq_true, ite_false, he, deadTargetCount, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, Edge.target, liveSite, first, second, deletedSiteIndicator,
        initialStepShift, sub_neg_eq_add, add_assoc]
      by_cases h₁ : base + -shift p.1 ∈ rows <;>
        by_cases h₂ : base + (-shift p.1 + shift p.2) ∈ columns <;> simp only [h₁, h₂, ite_true, ite_false]
    · simp only [sideVertex, ite_true, realisedWord, steps, CycleTrades.arcs, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, deadTargetCount, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Edge.target, liveSite, first, second, deletedSiteIndicator, initialStepShift,
        sub_eq_add_neg, add_assoc]
      by_cases h₁ : base + shift p.1 ∈ columns <;>
        by_cases h₂ : base + (shift p.1 + -shift p.2) ∈ rows <;> simp only [h₁, h₂, ite_true, ite_false]
  simp_rw [hScore, FiniteLaw.expect_add]
  have hAvg₁ : (law.pair law).expect first ≤ H := by
    rw [FiniteLaw.expect_pair]
    simp only [first, FiniteLaw.expect_const]
    exact hFirst
  have hAvg₂ : (law.pair law).expect second ≤ H :=
    (expect_initialStepShift shift law forward (deletedSiteIndicator (if forward then rows else columns)) base).le.trans hSecond
  linarith

theorem expected_dead_palette_word_le [Fintype I] (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (law : FiniteLaw I) (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n))
    (z : ZMod n) (group : ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ)) (H : ℝ)
    (hFirst : shiftAverage (fun i => if forward then shift i else -shift i) law.weight
      (deletedSiteIndicator (if forward then columns else rows)) base ≤ H)
    (hSecond : doubleAverage shift law.weight forward
      (deletedSiteIndicator (if forward then rows else columns)) base ≤ H)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) y ≤ H)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) y ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (paletteWord shift r D p z group) (sideVertex forward base))) ≤
        (2 + 4 * (D : ℝ)) * H := by
  let word := digitWord shift 1 r D z.val (fun j => by simpa [nsmul_eq_mul] using group j)
  have hWord (p : I × I) : paletteWord shift r D p z group = [p] ++ word := rfl
  simp_rw [hWord, realisedWord_append, realisedFinish_initialPair, deadTargetCount_append, FiniteLaw.expect_add]
  rw [add_mul]
  exact add_le_add (expected_dead_initial_pair_le shift law forward base rows columns H hFirst hSecond)
    (expected_dead_palette_digits_le shift hr law forward base rows columns z _ H hRows hColumns)

/-- The digit choices may use any law independent of the first two moves. -/
theorem probability_dead_palette_word_le {A : Type*} [Fintype A] [Fintype I] (shift : I → ZMod n)
    {r D : ℕ} (hr : 0 < r) (law : FiniteLaw I) (digits : FiniteLaw A)
    (residue : A → ZMod n) (groups : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n)) (H : ℝ)
    (hStart : liveSite rows columns (sideVertex forward base))
    (hFirst : shiftAverage (fun i => if forward then shift i else -shift i) law.weight
      (deletedSiteIndicator (if forward then columns else rows)) base ≤ H)
    (hSecond : doubleAverage shift law.weight forward
      (deletedSiteIndicator (if forward then rows else columns)) base ≤ H)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) y ≤ H)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) y ≤ H) :
    (digits.pair (law.pair law)).probability (fun p => ¬ ∀ e ∈
      realisedWord shift (paletteWord shift r D p.2 (residue p.1) (groups p.1)) (sideVertex forward base),
        isLiveEdge rows columns e) ≤ (2 + 4 * (D : ℝ)) * H := by
  let word (p : A × (I × I)) := paletteWord shift r D p.2 (residue p.1) (groups p.1)
  let start := sideVertex forward base
  refine (probability_dead_walk_le_expect (digits.pair (law.pair law)) rows columns
    (fun p => realisedWord shift (word p) start) start
    (fun p => realisedFinish (shiftSum shift (word p)) start) hStart
      (fun p => realisedWord_traces shift (word p) start)).trans ?_
  rw [FiniteLaw.expect_pair, ← digits.expect_const ((2 + 4 * (D : ℝ)) * H)]
  exact digits.expect_le (fun a => expected_dead_palette_word_le shift hr law forward base
    rows columns (residue a) (groups a) H hFirst hSecond hRows hColumns)

end Lax902677Proofs.Compact

end

/-! ## Palette Raw Load -/

section

/-! A repeated digit block uses at most one segment of source mass per word position. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades TradeWalk TradePlacement DenseExact

variable {n : ℕ} [NeZero n] {I : Type*} [DecidableEq I]

omit [NeZero n] in
private theorem repeat_load_sum (f : ℕ → List (Edge I (ZMod n))) (k : ℕ) (i : I) (x : ZMod n) :
    pathLoad ((List.range k).flatMap f) i x = ∑ t ∈ range k, pathLoad (f t) i x := by
  induction k with
  | zero => simp [pathLoad]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, pathLoad_append, sum_range_succ, ih]

theorem weighted_digit_block_load_le {shift : I → ZMod n} {r : ℕ} (block : PaletteDigitBlock shift r)
    (forward : Bool) (base : ZMod n) (i : I) (target : ZMod n)
    (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) (H : ℝ)
    (hSegment : ∀ z, ∑ x ∈ shiftSegment r z (block.step : ZMod n), mass x ≤ H) :
    (∑ x, mass x * pathLoad
      (realisedWord shift (repeatWord block.word block.copies) (sideVertex forward (x + base))) i target) ≤
        (((realisedWord shift block.word (sideVertex forward 0)).map traversalType).count i : ℝ) * H := by
  classical
  let step : ZMod n := if forward then block.step else -(block.step : ZMod n)
  let w := realisedWord shift block.word (sideVertex forward 0)
  let mass' (x : ZMod n) := mass (x - base)
  have hReindex (f : ZMod n → ℝ) : (∑ x, mass x * f (x + base)) = ∑ x, mass' x * f x := by
    exact Fintype.sum_equiv (Equiv.addRight base) _ _ (fun x => by
      change mass x * f (x + base) = mass ((x + base) - base) * f (x + base)
      rw [add_sub_cancel_right])
  have hSegment' (z : ZMod n) : ∑ x ∈ shiftSegment r z (block.step : ZMod n), mass' x ≤ H := by
    have hImage : (shiftSegment r z (block.step : ZMod n)).image (fun x => x - base) =
        shiftSegment r (z - base) (block.step : ZMod n) := by
      rw [shiftSegment, image_image, shiftSegment]
      exact image_congr (fun j _ => by dsimp; abel)
    rw [show (∑ x ∈ shiftSegment r z (block.step : ZMod n), mass' x) =
      ∑ x ∈ (shiftSegment r z (block.step : ZMod n)).image (fun x => x - base), mass x from
        (sum_image (Equiv.subRight base).injective.injOn).symm, hImage]
    exact hSegment _
  rw [hReindex (fun y => pathLoad (realisedWord shift (repeatWord block.word block.copies)
    (sideVertex forward y)) i target)]
  have he (y : ZMod n) := realisedWord_repeat_as_translates shift block.word block.copies forward y
    (block.step : ZMod n) block.displacement
  simp_rw [he, repeat_load_sum]
  exact weighted_digit_traversals_le block.positive block.noWrap block.bounded forward w i target mass'
    (fun x => hMass (x - base)) H hSegment'

/-- Offsets from earlier digit blocks translate an entire segment. They
do not increase the source mass available to a later word position. -/
theorem weighted_digit_blocks_load_le {shift : I → ZMod n} {r : ℕ} (blocks : List (PaletteDigitBlock shift r))
    (forward : Bool) (base : ZMod n) (i : I) (target : ZMod n)
    (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) (H : ℝ)
    (hSegment : ∀ block ∈ blocks, ∀ z, ∑ x ∈ shiftSegment r z (block.step : ZMod n), mass x ≤ H) :
    (∑ x, mass x * pathLoad (realisedWord shift (PaletteDigitBlock.concatenate blocks)
      (sideVertex forward (x + base))) i target) ≤
        ((blocks.map (fun b => (((realisedWord shift b.word (sideVertex forward 0)).map traversalType).count i : ℝ))).sum) * H := by
  induction blocks generalizing base with
  | nil =>
    have he (x : ZMod n) : realisedWord shift (PaletteDigitBlock.concatenate (shift := shift) (r := r) [])
        (sideVertex forward (x + base)) = [] := by cases forward <;> rfl
    simp [he, pathLoad]
  | cons block rest ih =>
    let d := block.copies • (block.step : ZMod n)
    let base' := if forward then base + d else base - d
    have hMove (x : ZMod n) : realisedFinish d (sideVertex forward (x + base)) =
        sideVertex forward (x + base') := by
      cases forward <;> simp [realisedFinish, sideVertex, base', sub_eq_add_neg, add_assoc]
    have hDisp : shiftSum shift (repeatWord block.word block.copies) = d := by
      rw [shiftSum_repeatWord, block.displacement]
    have hWord : PaletteDigitBlock.concatenate (block :: rest) =
        repeatWord block.word block.copies ++ PaletteDigitBlock.concatenate rest := rfl
    simp only [hWord, realisedWord_append, hDisp, hMove, pathLoad_append, mul_add, sum_add_distrib,
      List.map_cons, List.sum_cons, add_mul]
    exact add_le_add
      (weighted_digit_block_load_le block forward base i target mass hMass H (hSegment _ (List.mem_cons_self ..)))
      (ih base' (fun b hb => hSegment b (List.mem_cons_of_mem _ hb)))

omit [NeZero n] in
theorem initial_pair_type_count (shift : I → ZMod n) (forward : Bool) (p : I × I) (i : I) :
    (((realisedWord shift [p] (sideVertex forward 0)).map traversalType).count i : ℝ) =
      (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0) := by
  have he : (realisedWord shift [p] (sideVertex forward 0)).map traversalType = [p.1, p.2] := by
    cases forward <;> rfl
  rw [he]
  by_cases h₁ : p.1 = i <;> by_cases h₂ : p.2 = i <;>
    norm_num [h₁, h₂, eq_comm]

theorem weighted_initial_pair_load_le [Fintype I] (shift : I → ZMod n) (law : FiniteLaw I)
    (forward : Bool) (i : I) (target : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x)
    (r : ℕ) (H : ℝ) (hSegment : ∀ x, ∑ y ∈ shiftSegment r x (1 : ZMod n), mass y ≤ H) :
    (law.pair law).expect (fun p => ∑ x, mass x * pathLoad (realisedWord shift [p] (sideVertex forward x)) i target) ≤
      2 * H * law.weight i := by
  classical
  let count (p : I × I) : ℝ := (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)
  have hEach (p : I × I) :
      (∑ x, mass x * pathLoad (realisedWord shift [p] (sideVertex forward x)) i target) ≤ count p * H := by
    have hShift (x : ZMod n) : sideVertex forward x = vertexTranslation x (sideVertex forward 0) := by
      cases forward
      · change (.inr x : Sum (ZMod n) (ZMod n)) = .inr (0 + x)
        rw [zero_add]
      · change (.inl x : Sum (ZMod n) (ZMod n)) = .inl (0 + x)
        rw [zero_add]
    have hEq : (∑ x, mass x * pathLoad (realisedWord shift [p] (sideVertex forward x)) i target) =
        ∑ x, mass x * pathLoad ((realisedWord shift [p] (sideVertex forward 0)).map (edgeTranslation x)) i target := by
      apply sum_congr rfl
      intro x _
      rw [hShift x, realisedWord_translate]
    rw [hEq]
    have h := weighted_digit_traversals_le (s := 1) (k := 1) (r := r) (by decide) (by
      simpa only [one_mul] using (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))) (Nat.le_add_left 1 r)
      forward (realisedWord shift [p] (sideVertex forward 0)) i target mass hMass H
      (by simpa only [Nat.cast_one] using hSegment)
    simpa only [sum_range_one, zero_nsmul, add_zero, initial_pair_type_count, count] using h
  apply ((law.pair law).expect_le hEach).trans_eq
  rw [FiniteLaw.expect_mul_right]
  have hCount : (law.pair law).expect count = law.weight i + law.weight i := by
    have hAtom : law.expect (fun j => if j = i then 1 else 0) = law.weight i := by
      simp only [FiniteLaw.expect, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [FiniteLaw.expect_pair]
    have hInner (x : I) : law.expect (fun y => count (x, y)) =
        (if x = i then 1 else 0) + law.weight i := by
      change law.expect (fun y => (if x = i then 1 else 0) + (if y = i then 1 else 0)) = _
      rw [FiniteLaw.expect_add, FiniteLaw.expect_const, hAtom]
    simp_rw [hInner]
    rw [FiniteLaw.expect_add, FiniteLaw.expect_const, hAtom]
  rw [hCount]
  ring

theorem weighted_palette_digits_load_le (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (forward : Bool) (base : ZMod n) (z : ZMod n)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (i : I) (target : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) (H : ℝ)
    (hSegment : ∀ j : Fin D, ∀ v, ∑ x ∈ shiftSegment r v ((r ^ j.val : ℕ) : ZMod n), mass x ≤ H) :
    (∑ x, mass x * pathLoad (realisedWord shift (digitWord shift 1 r D z.val group)
      (sideVertex forward (x + base))) i target) ≤
      (∑ j : Fin D, (((realisedWord shift (group j).word (sideVertex forward 0)).map traversalType).count i : ℝ)) * H := by
  let blocks := (List.finRange D).map (paletteDigitBlock shift hr z group)
  rw [← paletteDigitBlock_concatenate shift hr z group]
  have h := weighted_digit_blocks_load_le blocks forward base i target mass hMass H
    (fun b hb => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; exact hSegment j)
  have hSum : ((blocks.map (fun b => (((realisedWord shift b.word (sideVertex forward 0)).map traversalType).count i : ℝ))).sum) =
      ∑ j : Fin D, (((realisedWord shift (group j).word (sideVertex forward 0)).map traversalType).count i : ℝ) := by
    rw [show blocks = (List.finRange D).map (paletteDigitBlock shift hr z group) from rfl, List.map_map,
      ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
    rfl
  exact h.trans_eq (congrArg (· * H) hSum)

theorem weighted_palette_word_load_le [Fintype I] (shift : I → ZMod n) {r D : ℕ}
    (hr : 0 < r) (hD : 0 < D) (law : FiniteLaw I) (forward : Bool) (z : ZMod n)
    (group : ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ)) (i : I) (target : ZMod n)
    (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) (H : ℝ)
    (hSegment : ∀ j : Fin D, ∀ v, ∑ x ∈ shiftSegment r v ((r ^ j.val : ℕ) : ZMod n), mass x ≤ H) :
    (law.pair law).expect (fun p => ∑ x, mass x * pathLoad
      (realisedWord shift (paletteWord shift r D p z group) (sideVertex forward x)) i target) ≤
      2 * H * law.weight i +
      (∑ j : Fin D, (((realisedWord shift (group j).word (sideVertex forward 0)).map traversalType).count i : ℝ)) * H := by
  let gr (j : Fin D) : DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)) := by
    simpa [nsmul_eq_mul] using group j
  let digits := digitWord shift 1 r D z.val gr
  have hWord (p : I × I) : paletteWord shift r D p z group = [p] ++ digits := rfl
  simp_rw [hWord, realisedWord_append, realisedFinish_initialPair, pathLoad_append, mul_add,
    sum_add_distrib, FiniteLaw.expect_add]
  have hFirst := weighted_initial_pair_load_le shift law forward i target mass hMass r H (fun x => by
    simpa only [Fin.val_zero, pow_zero, Nat.cast_one] using hSegment (⟨0, hD⟩ : Fin D) x)
  apply add_le_add hFirst
  let cap := (∑ j : Fin D, (((realisedWord shift (group j).word (sideVertex forward 0)).map traversalType).count i : ℝ)) * H
  change _ ≤ cap
  rw [← (law.pair law).expect_const cap]
  refine (law.pair law).expect_le (fun p => ?_)
  have hCast {d e : ZMod n} {g : DigitPathGroup shift d} {g' : DigitPathGroup shift e}
      (hde : d = e) (h : HEq g g') : g.word = g'.word := by
    subst e
    exact congrArg DigitPathGroup.word (eq_of_heq h)
  have hWordCast (j : Fin D) : (gr j).word = (group j).word := hCast (by simp [nsmul_eq_mul]) (by
    dsimp only [gr]
    exact (cast_heq _ _).trans (cast_heq _ _))
  simpa only [hWordCast, cap, digits] using weighted_palette_digits_load_le shift hr forward
    (initialStepShift shift forward p) z gr i target mass hMass H hSegment

end Lax902677Proofs.Compact

end
