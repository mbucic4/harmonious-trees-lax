import Lax902677Proofs.Core.BalancedWeights
import Lax902677Proofs.Core.PaletteIncidenceSums
import Lax902677Proofs.Core.PaletteWalks
import Lax902677Proofs.FiniteExpectations
import Lax902677Proofs.TradePlacement

/-! ## Palette Survival -/

section

/-! Bounding the probability that a raw path hits a deleted site. -/

namespace Lax902677Proofs.Compact

open List CycleTrades WalkCycles DenseExact

variable {G I : Type*}

def liveSite (rows columns : Finset G) : Sum G G → Prop
  | .inl x => x ∈ rows
  | .inr y => y ∈ columns

theorem isLiveEdge_iff_sites (rows columns : Finset G) (e : Edge I G) :
    isLiveEdge rows columns e ↔ liveSite rows columns e.source ∧ liveSite rows columns e.target := by
  cases e <;> simp [isLiveEdge, liveSite, Edge.source, Edge.target, and_comm]

theorem live_walk_iff_targets (rows columns : Finset G) (path : List (Edge I G))
    {start finish : Sum G G} (hTrace : Traces Edge.source Edge.target path start finish)
    (hStart : liveSite rows columns start) :
    (∀ e ∈ path, isLiveEdge rows columns e) ↔ ∀ e ∈ path, liveSite rows columns e.target := by
  constructor
  · intro h e he
    exact ((isLiveEdge_iff_sites rows columns e).mp (h e he)).2
  · induction path generalizing start with
    | nil => simp
    | cons e rest ih =>
      intro hTargets f hf
      obtain ⟨hFirst, hTail⟩ := hTrace
      have hSite := hTargets e (mem_cons_self ..)
      rcases mem_cons.mp hf with rfl | hRest
      · exact (isLiveEdge_iff_sites rows columns f).mpr ⟨hFirst ▸ hStart, hSite⟩
      · exact ih hTail hSite (fun g hg => hTargets g (mem_cons_of_mem _ hg)) f hRest

noncomputable def deadTargetCount (rows columns : Finset G) (path : List (Edge I G)) : ℝ := by
  classical
  exact (path.map fun e => if liveSite rows columns e.target then 0 else (1 : ℝ)).sum

theorem deadTargetCount_append (rows columns : Finset G) (left right : List (Edge I G)) :
    deadTargetCount rows columns (left ++ right) =
      deadTargetCount rows columns left + deadTargetCount rows columns right := by
  simp only [deadTargetCount, List.map_append, List.sum_append]

/-- The sum includes multiplicities, since a walk may return to a site. -/
theorem probability_dead_walk_le_expect {A : Type*} [Fintype A] (law : FiniteLaw A)
    (rows columns : Finset G) (path : A → List (Edge I G))
    (start : Sum G G) (finish : A → Sum G G) (hStart : liveSite rows columns start)
    (hTrace : ∀ p, Traces Edge.source Edge.target (path p) start (finish p)) :
    law.probability (fun p => ¬ ∀ e ∈ path p, isLiveEdge rows columns e) ≤
      law.expect (fun p => deadTargetCount rows columns (path p)) := by
  classical
  let failed (p : A) := ¬ ∀ e ∈ path p, isLiveEdge rows columns e
  let f (p : A) : ℝ := if failed p then 1 else 0
  have hProb : law.probability failed = law.expect f := by
    unfold FiniteLaw.probability FiniteLaw.expect
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : failed p <;> simp [f, h]
  change law.probability failed ≤ _
  rw [hProb]
  apply law.expect_le
  intro p
  let score (e : Edge I G) : ℝ := if liveSite rows columns e.target then 0 else 1
  have hNonneg (l : List (Edge I G)) : 0 ≤ (l.map score).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hy
    dsimp [score]
    split_ifs <;> norm_num
  by_cases h : failed p
  · have hTargets : ¬ ∀ e ∈ path p, liveSite rows columns e.target :=
      fun hall => h ((live_walk_iff_targets rows columns _ (hTrace p) hStart).mpr hall)
    push Not at hTargets
    obtain ⟨e, he, hDead⟩ := hTargets
    obtain ⟨before, after, hList⟩ := List.append_of_mem he
    change (if failed p then 1 else 0) ≤ ((path p).map score).sum
    rw [if_pos h, hList, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have heValue : score e = 1 := by simp [score, hDead]
    linarith [hNonneg before, hNonneg after]
  · change (if failed p then 1 else 0) ≤ ((path p).map score).sum
    rw [if_neg h]
    exact hNonneg _

end Lax902677Proofs.Compact

end

/-! ## Palette Step Law -/

section

/-! The two-step transition law used before the digit words. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {G I : Type*} [AddCommGroup G] [Fintype I]

def initialStepShift (shift : I → G) (forward : Bool) (p : I × I) : G :=
  if forward then shift p.1 - shift p.2 else -shift p.1 + shift p.2

noncomputable def doubleAverage (shift : I → G) (μ : I → ℝ) (forward : Bool) (f : G → ℝ) : G → ℝ :=
  if forward then shiftAverage shift μ (shiftAverage (fun i => -shift i) μ f)
    else shiftAverage (fun i => -shift i) μ (shiftAverage shift μ f)

theorem expect_initialStepShift (shift : I → G) (law : FiniteLaw I) (forward : Bool) (f : G → ℝ) (x : G) :
    (law.pair law).expect (fun p => f (x + initialStepShift shift forward p)) =
      doubleAverage shift law.weight forward f x := by
  rw [FiniteLaw.expect_pair]
  unfold FiniteLaw.expect
  cases forward
  · simp only [initialStepShift, doubleAverage, Bool.false_eq_true, ite_false, shiftAverage, add_assoc]
  · simp only [initialStepShift, doubleAverage, ite_true, shiftAverage, sub_eq_add_neg, add_assoc]

theorem doubleAverage_agrees (shift : I → G) (μ : I → ℝ) (f : G → ℝ) (x : G) :
    doubleAverage shift μ false f x = doubleAverage shift μ true f x := by
  simp only [doubleAverage, Bool.false_eq_true, ite_false, ite_true, shiftAverage, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show x + -shift j + shift i = x + shift i + -shift j by abel]
  ring

variable {n : ℕ} [NeZero n]

/-- After the first two random steps, the expected tests from one word
position over all digit repetitions cost at most one segment bound. -/
theorem expected_initial_steps_digit_probe {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (shift : I → ZMod n) (law : FiniteLaw I) (forward : Bool) (base offset : ZMod n)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (H : ℝ)
    (hSegment : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n), doubleAverage shift law.weight forward f x ≤ H) :
    let step : ZMod n := if forward then s else -(s : ZMod n)
    (law.pair law).expect (fun p => ∑ t ∈ range k,
      f (base + initialStepShift shift forward p + offset + t • step)) ≤ H := by
  classical
  let step : ZMod n := if forward then s else -(s : ZMod n)
  let Q := doubleAverage shift law.weight forward f
  change (law.pair law).expect (fun p => ∑ t ∈ range k,
    f (base + initialStepShift shift forward p + offset + t • step)) ≤ H
  have hExpect : (law.pair law).expect (fun p => ∑ t ∈ range k,
      f (base + initialStepShift shift forward p + offset + t • step)) =
      ∑ t ∈ range k, Q (base + offset + t • step) := by
    unfold FiniteLaw.expect
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have he (p : I × I) : base + initialStepShift shift forward p + offset + t • step =
        base + offset + t • step + initialStepShift shift forward p := by abel
    simp only [he]
    exact expect_initialStepShift shift law forward f _
  rw [hExpect]
  have hQ (x : ZMod n) : 0 ≤ Q x := by
    rw [show Q x = (law.pair law).expect (fun p => f (x + initialStepShift shift forward p)) from
      (expect_initialStepShift shift law forward f x).symm]
    exact sum_nonneg (fun p _ => mul_nonneg ((law.pair law).nonnegative _) (hf _))
  cases forward
  · have he : step = -(s : ZMod n) := rfl
    rw [he]
    exact (sum_cast_negative_segment_le hs hk hkr _ Q hQ).trans (hSegment _)
  · have he : step = (s : ZMod n) := rfl
    rw [he]
    exact (sum_cast_segment_le hs hk hkr _ Q hQ).trans (hSegment _)

end Lax902677Proofs.Compact

end

/-! ## Palette Repeat Survival -/

section

/-! Testing all visited sites of a repeated digit block after the two initial moves. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades DenseExact TradePlacement

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I]

noncomputable def deletedSiteIndicator (live : Finset (ZMod n)) (x : ZMod n) : ℝ :=
  if x ∈ live then 0 else 1

theorem expected_dead_translated_word_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (shift : I → ZMod n) (law : FiniteLaw I) (forward : Bool) (base : ZMod n)
    (rows columns : Finset (ZMod n)) (word : List (Edge I (ZMod n))) (H : ℝ)
    (hRows : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) x ≤ H)
    (hColumns : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) x ≤ H) :
    let step : ZMod n := if forward then s else -(s : ZMod n)
    (law.pair law).expect (fun p => ∑ t ∈ range k, deadTargetCount rows columns
      (word.map (edgeTranslation (base + initialStepShift shift forward p + t • step)))) ≤ (word.length : ℝ) * H := by
  classical
  intro step
  let x (p : I × I) (t : ℕ) := base + initialStepShift shift forward p + t • step
  let bad (e : Edge I (ZMod n)) (t : ZMod n) : ℝ :=
    if liveSite rows columns (vertexTranslation t e.target) then 0 else 1
  have hScore (e : Edge I (ZMod n)) :
      (law.pair law).expect (fun p => ∑ t ∈ range k, bad e (x p t)) ≤ H := by
    cases hSite : e.target with
    | inl off =>
      have he (p : I × I) (t : ℕ) : bad e (x p t) = deletedSiteIndicator rows
          (base + initialStepShift shift forward p + off + t • step) := by
        have hAdd : off + x p t = base + initialStepShift shift forward p + off + t • step := by dsimp [x]; abel
        have hv : vertexTranslation (x p t) (.inl off : Sum (ZMod n) (ZMod n)) = .inl (off + x p t) := rfl
        change (if liveSite rows columns (vertexTranslation (x p t) e.target) then 0 else 1) = _
        rw [hSite, hv, ← hAdd]
        by_cases hx : off + x p t ∈ rows <;> simp only [liveSite, deletedSiteIndicator, hx, ite_true, ite_false]
      simp only [he]
      exact expected_initial_steps_digit_probe hs hk hkr shift law forward base off (deletedSiteIndicator rows)
        (fun y => by unfold deletedSiteIndicator; split_ifs <;> norm_num) H hRows
    | inr off =>
      have he (p : I × I) (t : ℕ) : bad e (x p t) = deletedSiteIndicator columns
          (base + initialStepShift shift forward p + off + t • step) := by
        have hAdd : off + x p t = base + initialStepShift shift forward p + off + t • step := by dsimp [x]; abel
        have hv : vertexTranslation (x p t) (.inr off : Sum (ZMod n) (ZMod n)) = .inr (off + x p t) := rfl
        change (if liveSite rows columns (vertexTranslation (x p t) e.target) then 0 else 1) = _
        rw [hSite, hv, ← hAdd]
        by_cases hx : off + x p t ∈ columns <;> simp only [liveSite, deletedSiteIndicator, hx, ite_true, ite_false]
      simp only [he]
      exact expected_initial_steps_digit_probe hs hk hkr shift law forward base off (deletedSiteIndicator columns)
        (fun y => by unfold deletedSiteIndicator; split_ifs <;> norm_num) H hColumns
  change (law.pair law).expect (fun p => ∑ t ∈ range k, deadTargetCount rows columns
    (word.map (edgeTranslation (x p t)))) ≤ _
  induction word with
  | nil => simp [deadTargetCount]
  | cons e rest ih =>
    have hCons (p : I × I) (t : ℕ) : deadTargetCount rows columns ((e :: rest).map (edgeTranslation (x p t))) =
      bad e (x p t) + deadTargetCount rows columns (rest.map (edgeTranslation (x p t))) := by
      simp only [deadTargetCount, List.map_cons, List.sum_cons, bad, target_edgeTranslation]
    simp_rw [hCons, sum_add_distrib, FiniteLaw.expect_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (hScore e) ih).trans_eq (by ring)

omit [NeZero n] [Fintype I] in
private theorem deadTargetCount_flatMap_range (rows columns : Finset (ZMod n))
    (path : ℕ → List (Edge I (ZMod n))) (k : ℕ) :
    deadTargetCount rows columns ((List.range k).flatMap path) = ∑ t ∈ range k, deadTargetCount rows columns (path t) := by
  induction k with
  | zero => simp [deadTargetCount]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, sum_range_succ]
    have hAppend : deadTargetCount rows columns ((List.range k).flatMap path ++ path k) =
        deadTargetCount rows columns ((List.range k).flatMap path) + deadTargetCount rows columns (path k) := by
      simp only [deadTargetCount, List.map_append, List.sum_append]
    rw [hAppend, ih]

theorem expected_dead_digit_block_le {s k r : ℕ} (hs : 0 < s) (hk : k * s ≤ n) (hkr : k ≤ r + 1)
    (shift : I → ZMod n) (law : FiniteLaw I) (forward : Bool) (base : ZMod n)
    (rows columns : Finset (ZMod n)) (word : List (I × I)) (H : ℝ)
    (hWord : TradeWalk.shiftSum shift word = (s : ZMod n))
    (hRows : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator rows) x ≤ H)
    (hColumns : ∀ z, ∑ x ∈ shiftSegment r z (s : ZMod n),
      doubleAverage shift law.weight forward (deletedSiteIndicator columns) x ≤ H) :
    (law.pair law).expect (fun p => deadTargetCount rows columns
      (realisedWord shift (repeatWord word k) (sideVertex forward (base + initialStepShift shift forward p)))) ≤
        (2 * (word.length : ℝ)) * H := by
  have hRealise (p : I × I) := realisedWord_repeat_as_translates shift word k forward
    (base + initialStepShift shift forward p) (s : ZMod n) hWord
  simp_rw [hRealise, deadTargetCount_flatMap_range]
  have hBound := expected_dead_translated_word_le hs hk hkr shift law forward base rows columns
    (realisedWord shift word (sideVertex forward 0)) H hRows hColumns
  simpa only [realisedWord_length, Nat.cast_mul, Nat.cast_ofNat] using hBound

end Lax902677Proofs.Compact

end
