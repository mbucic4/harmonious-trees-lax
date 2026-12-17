import Lax902677Proofs.Core.AdaptiveTail
import Lax902677Proofs.Core.PaletteCombinedHistory
import Lax902677Proofs.Core.PalettePairTests
import Lax902677Proofs.Core.PaletteProbeScales
import Lax902677Proofs.Core.PaletteSchedule

/-! ## Palette Increment Law -/

section

/-! Reject the exceptional trade increments together with the graph tests. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

private theorem law_after_test {A : Type*} [Fintype A]
    (law : FiniteLaw A) (good : A → Prop) (hHalf : 1 / 2 ≤ law.probability good) :
    ∃ next : FiniteLaw A, (∀ p, 0 < next.weight p → good p ∧ 0 < law.weight p) ∧
      (∀ f : A → ℝ, (∀ x, 0 ≤ f x) → next.expect f ≤ 2 * law.expect f) := by
  classical
  let total := law.probability good
  have hPos : 0 < total := by dsimp only [total]; linarith
  let next : FiniteLaw A := {
    weight := fun x => (if good x then law.weight x else 0) / total
    nonnegative := fun x => div_nonneg (by split_ifs <;> first | exact law.nonnegative _ | rfl) hPos.le
    total := by
      rw [← sum_div]
      change total / total = 1
      exact div_self hPos.ne' }
  refine ⟨next, ?_, ?_⟩
  · intro p hp
    change 0 < (if good p then law.weight p else 0) / total at hp
    by_cases h : good p
    · exact ⟨h, (div_pos_iff_of_pos_right hPos).mp (by simpa only [h, ite_true] using hp)⟩
    · simp [h] at hp
  · intro f hf
    simp only [FiniteLaw.expect, mul_sum]
    apply sum_le_sum
    intro x _
    have hw : next.weight x ≤ 2 * law.weight x := by
      change (if good x then law.weight x else 0) / total ≤ _
      rw [div_le_iff₀ hPos]
      by_cases h : good x
      · rw [if_pos h]
        have ht : 1 ≤ 2 * total := by dsimp only [total]; linarith
        nlinarith [mul_le_mul_of_nonneg_left ht (law.nonnegative x)]
      · rw [if_neg h]
        exact mul_nonneg (mul_nonneg zero_le_two (law.nonnegative x)) hPos.le
    exact (mul_le_mul_of_nonneg_right hw (hf x)).trans_eq (by ring)

theorem exists_increment_tested_law {n : ℕ} [NeZero n]
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (d : ZMod n) (bad : Finset (ZMod n))
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ x, 0 ≤ f x) →
      law.expect f ≤ 2 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f)
    (hBudget : 8 * bad.card ≤ n) :
    ∃ next : FiniteLaw (ZMod n × ZMod n × ZMod n),
      (∀ p, 0 < next.weight p → 0 < law.weight p ∧
        quartet d p 1 - quartet d p 0 ∉ bad ∧ quartet d p 3 - quartet d p 2 ∉ bad) ∧
      (∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ x, 0 ≤ f x) →
        next.expect f ≤ 4 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) := by
  let E (p : ZMod n × ZMod n × ZMod n) := quartet d p 1 - quartet d p 0 ∈ bad
  let F (p : ZMod n × ZMod n × ZMod n) := quartet d p 3 - quartet d p 2 ∈ bad
  let good (p : ZMod n × ZMod n × ZMod n) := ¬ E p ∧ ¬ F p
  have hE : law.probability E ≤ 2 * (bad.card : ℝ) / n := by
    refine (probability_le_of_expect_domination law _ 2 hDom E).trans_eq ?_
    rw [show (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability E = (bad.card : ℝ) / n from
      by simpa only [ZMod.card] using quartet_probability_increment d (show (0 : Fin 4) ≠ 1 by decide) bad]
    ring
  have hF : law.probability F ≤ 2 * (bad.card : ℝ) / n := by
    refine (probability_le_of_expect_domination law _ 2 hDom F).trans_eq ?_
    rw [show (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability F = (bad.card : ℝ) / n from
      by simpa only [ZMod.card] using quartet_probability_increment d (show (2 : Fin 4) ≠ 3 by decide) bad]
    ring
  have hFail : law.probability (fun p => ¬ good p) ≤ 1 / 2 := by
    have hEvent (p : ZMod n × ZMod n × ZMod n) : ¬ good p → E p ∨ F p := by
      dsimp only [good]
      tauto
    have h := (law.probability_mono hEvent).trans ((law.probability_or_le E F).trans (add_le_add hE hF))
    refine h.trans ?_
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hb : 8 * (bad.card : ℝ) ≤ n := by exact_mod_cast hBudget
    rw [← add_div, div_le_iff₀ hn]
    linarith
  rw [FiniteLaw.probability_not] at hFail
  obtain ⟨next, hSupport, hLoad⟩ := law_after_test law good (by linarith)
  refine ⟨next, fun p hp => ?_, fun f hf => ?_⟩
  · obtain ⟨h, hl⟩ := hSupport p hp
    exact ⟨hl, h.1, h.2⟩
  · linarith [hLoad f hf, hDom f hf]

end Lax902677Proofs.Compact

end

/-! ## Palette Filtered Schedule -/

section

/-! The palette schedule can reject bad digit increments at each exposure. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n]

theorem exists_palette_schedule_with_good_increments (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → ZMod n) (prescribed : Finset V) (hInitial : RainbowOn T prescribed initial)
    (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n) (k : ℕ)
    (hDisj : ∀ j < k, Disjoint (stageVertices prescribed batch j) (batch j))
    (hIndependent : ∀ j < k, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (hBudget : ∀ j < k, ∀ label : V → ZMod n,
      let old := stageVertices prescribed batch j
      let E := BatchEdges T old (batch j)
      2 * (4 * (old.image label).card + Fintype.card E * (batchOldColours T old label).card +
        16 + (Fintype.card E) ^ 2) ≤ Fintype.card (ZMod n))
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n) :
    ∃ next : ∀ j, (Fin j → ZMod n × ZMod n × ZMod n) → FiniteLaw (ZMod n × ZMod n × ZMod n),
      (∀ j history f, (∀ p, 0 ≤ f p) → (next j history).expect f ≤
        4 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) ∧
      ∀ j ≤ k, ∀ history, supportedHistory next j history →
        RainbowOn T (stageVertices prescribed batch j)
          (paletteScheduleLabel initial batch slot d j history) ∧
        ∀ i : Fin j,
          quartet (d i) (history i) 1 - quartet (d i) (history i) 0 ∉ bad ∧
          quartet (d i) (history i) 3 - quartet (d i) (history i) 2 ∉ bad := by
  classical
  obtain ⟨base, hDom, hSupport⟩ := exists_palette_schedule_law T initial prescribed hInitial
    batch slot d k hDisj hIndependent hBudget
  have hTest (j : ℕ) (history : Fin j → ZMod n × ZMod n × ZMod n) :=
    exists_increment_tested_law (base j history) (d j) bad (hDom j history) hBad
  choose next hNext hCost using hTest
  have hKeep (j : ℕ) (history : Fin j → ZMod n × ZMod n × ZMod n) (h : supportedHistory next j history) :
      supportedHistory base j history ∧ ∀ i : Fin j,
        quartet (d i) (history i) 1 - quartet (d i) (history i) 0 ∉ bad ∧
        quartet (d i) (history i) 3 - quartet (d i) (history i) 2 ∉ bad := by
    induction j with
    | zero => exact ⟨trivial, fun i => i.elim0⟩
    | succ j ih =>
      obtain ⟨hPast, hWeight⟩ := h
      obtain ⟨hBase, hPrev⟩ := ih (Fin.init history) hPast
      obtain ⟨hLast, hInc⟩ := hNext j (Fin.init history) (history (Fin.last j)) hWeight
      refine ⟨⟨hBase, hLast⟩, fun i => ?_⟩
      by_cases hi : i.val = j
      · have he : i = Fin.last j := Fin.ext hi
        exact he.symm ▸ hInc
      · let i₀ : Fin j := ⟨i.val, by have := i.isLt; omega⟩
        exact hPrev i₀
  exact ⟨next, hCost, fun j hj history hp =>
    ⟨hSupport j hj history (hKeep j history hp).1, (hKeep j history hp).2⟩⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Joint Tail -/

section

/-! Simultaneous occupancy and weighted incidence bounds from one exposure history. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {A C B : Type*} [Fintype A] [Fintype C] [Fintype B]

omit [Fintype A] in
private theorem historyScore_prefix_le
    (increment : ∀ j, (Fin j → A) → A → ℝ) (hNonneg : ∀ j h a, 0 ≤ increment j h a)
    {n : ℕ} (history : Fin n → A) {i : ℕ} (hi : i ≤ n) :
    historyScore increment i (fun j => history (Fin.castLE hi j)) ≤ historyScore increment n history := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact le_rfl
  | succ n ih =>
    by_cases he : i = n + 1
    · subst i
      exact le_rfl
    · have h₀ : i ≤ n := by omega
      exact (ih (Fin.init history) h₀).trans
        (le_add_of_nonneg_right (hNonneg n (Fin.init history) (history (Fin.last n))))

private theorem supportedHistory_prefix
    (next : ∀ j, (Fin j → A) → FiniteLaw A) {n : ℕ} (history : Fin n → A)
    (hSupport : supportedHistory next n history) {i : ℕ} (hi : i ≤ n) :
    supportedHistory next i (fun j => history (Fin.castLE hi j)) := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    trivial
  | succ n ih =>
    by_cases he : i = n + 1
    · subst i
      exact hSupport
    · exact ih (Fin.init history) hSupport.1 (by omega)

theorem exists_history_with_guarded_palette_bounds
    (next : ∀ j, (Fin j → A) → FiniteLaw A)
    (prelim : C → ∀ j, (Fin j → A) → A → ℝ)
    (pairs : B → ∀ j, (Fin j → A) → A → ℝ)
    (preMean : C → ℕ → ℝ) (pairMean : B → ℕ → ℝ)
    (preCap : C → ℝ) (pairCap : B → ℝ)
    (hPreCap : ∀ c, 0 < preCap c) (hPairCap : ∀ b, 0 < pairCap b)
    (failPre : C → ℝ) (failPair : B → ℝ) (k : ℕ)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hFail : (∑ c, Real.exp (-failPre c)) + ∑ b, Real.exp (-failPair b) < 1)
    (hRange : ∀ c j h a, 0 ≤ prelim c j h a ∧ prelim c j h a ≤ preCap c)
    (hPreMean : ∀ c j h, (next j h).expect (prelim c j h) ≤ preMean c j)
    (hPreNonneg : ∀ c j, 0 ≤ preMean c j) (hPairNonneg : ∀ b j, 0 ≤ pairMean b j) :
    let threshold (c : C) := w * (∑ j ∈ range k, preMean c j) + failPre c * preCap c / Real.log w
    let good (j : ℕ) (h : Fin j → A) :=
      j < k ∧ supportedHistory next j h ∧ ∀ c, historyScore (prelim c) j h ≤ threshold c
    (∀ b j h a, good j h → 0 ≤ pairs b j h a ∧ pairs b j h a ≤ pairCap b) →
    (∀ b j h, good j h → (next j h).expect (pairs b j h) ≤ pairMean b j) →
    ∃ history : Fin k → A, supportedHistory next k history ∧
      (∀ c, historyScore (prelim c) k history < threshold c) ∧
      ∀ b, historyScore (pairs b) k history <
        w * (∑ j ∈ range k, pairMean b j) + failPair b * pairCap b / Real.log w := by
  classical
  intro threshold good hPairRange hPairMean
  let guarded (b : B) := guardedHistoryIncrement good (pairs b)
  let all : C ⊕ B → ∀ j, (Fin j → A) → A → ℝ := Sum.elim prelim guarded
  let mean : C ⊕ B → ℕ → ℝ := Sum.elim preMean pairMean
  let cap : C ⊕ B → ℝ := Sum.elim preCap pairCap
  let fail : C ⊕ B → ℝ := Sum.elim failPre failPair
  have hAllRange : ∀ c j h a, 0 ≤ all c j h a ∧ all c j h a ≤ cap c := by
    intro c j h a
    cases c with
    | inl c => exact hRange c j h a
    | inr b =>
      change 0 ≤ guarded b j h a ∧ guarded b j h a ≤ pairCap b
      simp only [guarded, guardedHistoryIncrement]
      split_ifs with hg
      · exact hPairRange b j h a hg
      · exact ⟨le_rfl, (hPairCap b).le⟩
  have hAllMean : ∀ c j h, (next j h).expect (all c j h) ≤ mean c j := by
    intro c j h
    cases c with
    | inl c => exact hPreMean c j h
    | inr b =>
      exact guardedHistoryIncrement_mean_le next good (pairs b) (pairMean b)
        (hPairNonneg b) (hPairMean b) j h
  have hCap : ∀ c, 0 < cap c := Sum.rec hPreCap hPairCap
  have hNonneg : ∀ c j, 0 ≤ mean c j := Sum.rec hPreNonneg hPairNonneg
  have hAllFail : (∑ c, Real.exp (-fail c)) < 1 := by
    rw [Fintype.sum_sum_type]
    exact hFail
  obtain ⟨history, hSupport, hScore⟩ := exists_history_palette_bounds_varying next all mean
    cap hCap hw hLog hAllRange hAllMean hNonneg k fail hAllFail
  have hPre (c : C) : historyScore (prelim c) k history < threshold c := hScore (.inl c)
  refine ⟨history, hSupport, hPre, fun b => ?_⟩
  have hGood : ∀ i (hi : i < k), good i (fun j => history (Fin.castLE hi.le j)) := by
    intro i hi
    refine ⟨hi, supportedHistory_prefix next history hSupport hi.le, fun c => ?_⟩
    exact (historyScore_prefix_le (prelim c) (fun j h a => (hRange c j h a).1) history hi.le).trans
      (hPre c).le
  have hb : historyScore (guarded b) k history <
      w * (∑ j ∈ range k, pairMean b j) + failPair b * pairCap b / Real.log w := hScore (.inr b)
  rw [show guarded b = guardedHistoryIncrement good (pairs b) from rfl,
    historyScore_guarded_eq good (pairs b) k history hGood] at hb
  exact hb

end Lax902677Proofs.Compact

end

/-! ## Palette Core Tail -/

section

/-! Joint choice of the core labels, the quartet increments and the directed incidence bounds. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n D : ℕ} [NeZero n]

structure PaletteCoreEstimates (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (f : V → ZMod n) (parent : I → V) (μ : I → ℝ) (r B : ℕ)
    (step : Fin D → ZMod n) (slope : ZMod n) (w M : ℝ) : Prop where
  rainbow : RainbowOn T sites f
  occupancy : ∀ c, let P := paletteProbeSet r step slope c
    ((sites.image f ∩ P).card : ℝ) + ((batchOldColours T sites f ∩ P).card : ℝ) ≤
      paletteCoreProbeBound n sites.card P.card w
  row : ∀ j x (R : Finset (ZMod n)), sites.image f ⊆ R →
    (∑ y ∈ shiftSegment r x (step j), if y ∈ R then 0 else
      shiftAverage (f ∘ parent) μ (fun z => if z ∈ batchOldColours T sites f then 1 else 0) y) ≤
        paletteCoreSegmentBound n sites.card r B w M
  column : ∀ j x,
    (∑ y ∈ shiftSegment r x (step j), shiftAverage (fun i => -f (parent i)) μ
      (fun z => if z ∈ sites.image f then 1 else 0) y) ≤ paletteCoreSegmentBound n sites.card r B w M

set_option maxHeartbeats 1200000 in
theorem exists_palette_core_history (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (initial : V → ZMod n) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n)
    (k : ℕ) (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (hEdges : ∀ j, Fintype.card (BatchEdges T (stageVertices ∅ batch j) (batch j)) ≤ (batch j).card * 8)
    (hBudget : ∀ j < k, ∀ label : V → ZMod n,
      let old := stageVertices ∅ batch j
      let E := BatchEdges T old (batch j)
      2 * (4 * (old.image label).card + Fintype.card E * (batchOldColours T old label).card +
        16 + (Fintype.card E) ^ 2) ≤ Fintype.card (ZMod n))
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n)
    (parent : I ↪ V) (hParent : ∀ i, parent i ∈ stageVertices ∅ batch k)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (r B : ℕ) (step : Fin D → ZMod n) (slope : ZMod n)
    {w M : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hM : 0 < M) (hUpper : ∀ i, μ i ≤ M)
    (hFail : D + 1 + D < n ^ 2) (hB : 1 ≤ B)
    (hSmall : paletteCoreProbeBound n (stageVertices ∅ batch k).card ((r + 1) ^ 2) w ≤ B) :
    ∃ history : Fin k → ZMod n × ZMod n × ZMod n,
      PaletteCoreEstimates T (stageVertices ∅ batch k) (paletteScheduleLabel initial batch slot d k history)
        parent μ r B step slope w M ∧
      ∀ i : Fin k, quartet (d i) (history i) 1 - quartet (d i) (history i) 0 ∉ bad ∧
        quartet (d i) (history i) 3 - quartet (d i) (history i) 2 ∉ bad := by
  classical
  have hEmpty : RainbowOn T (∅ : Finset V) initial := by simp [RainbowOn, Set.InjOn]
  obtain ⟨next,hDom,hLegal⟩ := exists_palette_schedule_with_good_increments T initial ∅ hEmpty batch slot d k
    (fun j _ => hDisj j) (fun j _ => hInd j) hBudget bad hBad
  let old := stageVertices ∅ batch
  let label := paletteScheduleLabel initial batch slot d
  let P := paletteProbeSet r step slope
  let S (b : Fin D × ZMod n) := shiftSegment r b.2 (step b.1)
  let pre (c : PaletteProbe n D) (j : ℕ) (h : Fin j → ZMod n × ZMod n × ZMod n) :=
    quartetOccupancy (d j) (batchCoordinate T (old j) (batch j) (slot j))
      (batchOffset T (old j) (batch j) (label j h)) (P c)
  let pair (b : Fin D × ZMod n) (j : ℕ) (h : Fin j → ZMod n × ZMod n × ZMod n)
      (p : ZMod n × ZMod n × ZMod n) := paletteJointIncrement T (old j) (batch j) parent μ (S b)
        (extendQuartet (batch j) (slot j) (label j h) (d j) p)
  let a (c : PaletteProbe n D) (j : ℕ) := 36 * ((batch j).card : ℝ) * (P c).card / n
  let m (b : Fin D × ZMod n) (j : ℕ) :=
    4 * (2 * ((S b).card : ℝ) / n) * paletteJointMass T (old j) (batch j) parent μ
  let th (c : PaletteProbe n D) := w * (∑ j ∈ range k, a c j) + 4 * Real.log n * 36 / Real.log w
  have hTh (c) : th c = paletteCoreProbeBound n (old k).card (P c).card w :=
    palette_core_probe_sum batch hDisj k _ w
  have hCard (j) : (Fintype.card (BatchObservation T (old j) (batch j)) : ℝ) ≤
      9 * ((batch j).card : ℝ) := by
    exact_mod_cast batch_observations_card T (old j) (batch j) (hEdges j)
  have hRange (c j h p) : 0 ≤ pre c j h p ∧ pre c j h p ≤ 36 := by
    have hN : (batch j).card ≤ 4 := by simpa using Fintype.card_le_of_injective (slot j) (slot j).injective
    have hC : ((batch j).card : ℝ) ≤ 4 := by exact_mod_cast hN
    unfold pre
    refine ⟨(quartetOccupancy_range ..).1, (quartetOccupancy_range ..).2.trans ((hCard j).trans ?_)⟩
    linarith only [hC]
  have hMean (c j h) : (next j h).expect (pre c j h) ≤ a c j := by
    unfold pre a
    refine (quartetOccupancy_mean_factor_le _ _ _ _ _ 4 (hDom j h)).trans ?_
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hCard j]
  have hMn (b j) : 0 ≤ m b j :=
    mul_nonneg (by positivity) (paletteJointMass_nonnegative T (old j) (batch j) parent μ hμ)
  have hBpos : 0 < B := hB
  have hTail := exists_history_with_guarded_palette_bounds next pre pair a m (fun _ => 36)
    (fun _ => 328 * B * M) (fun _ => by norm_num) (fun _ => by positivity)
    (fun _ => 4 * Real.log n) (fun _ => 4 * Real.log n) k hw hLog
    (palette_joint_failure_lt_one hFail) hRange hMean (fun _ _ => by unfold a; positivity) hMn
  have hOcc (j) (h : Fin j → ZMod n × ZMod n × ZMod n)
      (hPre : ∀ c, historyScore (pre c) j h ≤ th c) (c : PaletteProbe n D) :
      (((old j).image (label j h) ∩ P c).card : ℝ) +
        ((batchOldColours T (old j) (label j h) ∩ P c).card : ℝ) ≤
          paletteCoreProbeBound n (old k).card (P c).card w :=
    (paletteSchedule_occupation_le_history T initial batch slot d (P c) j (fun l _ => hDisj l)
      (fun l _ => hInd l) h).trans ((hPre c).trans_eq (hTh c))
  have hGuard (b : Fin D × ZMod n) j h p
      (hg : j < k ∧ supportedHistory next j h ∧ ∀ c, historyScore (pre c) j h ≤ th c) :
      0 ≤ pair b j h p ∧ pair b j h p ≤ 328 * B * M := by
    have hBoth (x : ZMod n) :
        (((old j).image (label j h) ∩ shiftSegment r x (step b.1)).card : ℝ) +
        ((batchOldColours T (old j) (label j h) ∩ shiftSegment r x (step b.1)).card : ℝ) ≤ B := by
      have hh := hOcc j h hg.2.2 (.inl (b.1, 0, x))
      simp only [P, paletteProbeSet, paletteDifferenceProbe_zero] at hh
      exact hh.trans (palette_core_probe_small hw.le hSmall
        ((shiftSegment_card_le r x (step b.1)).trans (by nlinarith)))
    exact paletteJointIncrement_range T (old j) (batch j) (hDisj j) (slot j) (label j h)
      (hLegal j hg.1.le h hg.2.1).1 (d j) p r b.2 (step b.1) parent μ hM.le hB hμ hUpper (hEdges j)
      (fun x => Nat.cast_le.mp ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hBoth x)))
      (fun x => Nat.cast_le.mp ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hBoth x)))
  obtain ⟨hist, hHist, hPre, hPairs⟩ := hTail hGuard (fun b j h _ =>
    paletteJointIncrement_mean_le T (old j) (batch j) (hDisj j) (slot j) (label j h)
      (d j) parent (S b) μ hμ (next j h) (hDom j h))
  obtain ⟨hRainbow, hIncs⟩ := hLegal k le_rfl hist hHist
  have hSum := sum_paletteJointMass_le T hT batch k parent μ hμ hTotal hDisj hInd (label k hist) hRainbow
  have hBound (b) : historyScore (pair b) k hist ≤ paletteCoreSegmentBound n (old k).card r B w M := by
    refine (hPairs b).le.trans ?_
    unfold m paletteCoreSegmentBound
    rw [← mul_sum]
    have hS : ((S b).card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast shiftSegment_card_le r b.2 (step b.1)
    have hPos : 0 ≤ ∑ j ∈ range k, paletteJointMass T (old j) (batch j) parent μ :=
      sum_nonneg fun _ _ => paletteJointMass_nonnegative _ _ _ _ μ hμ
    gcongr
  have hBoth (b) := palette_joint_core_history T initial batch slot d parent μ hμ (S b)
    hDisj hInd k hist hParent
  exact ⟨hist, ⟨hRainbow, hOcc k hist (fun c => (hPre c).le),
    fun j x R hR => ((hBoth (j,x)).1 R hR).trans (hBound (j,x)),
    fun j x => (hBoth (j,x)).2.trans (hBound (j,x))⟩, hIncs⟩

end Lax902677Proofs.Compact

end
