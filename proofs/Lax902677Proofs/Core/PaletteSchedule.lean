import Lax902677Proofs.Core.AdaptiveTail
import Lax902677Proofs.Core.PaletteExposure
import Lax902677Proofs.RankedGraphSchedule

/-! Adaptive exposure over an ordered schedule of independent batches. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def paletteScheduleLabel (initial : V → G) (batch : ℕ → Finset V)
    (slot : ∀ j, batch j ↪ Fin 4) (displacement : ℕ → G) : ∀ j, (Fin j → G × G × G) → V → G
  | 0, _ => initial
  | j + 1, history => extendQuartet (batch j) (slot j)
      (paletteScheduleLabel initial batch slot displacement j (Fin.init history)) (displacement j) (history (Fin.last j))

theorem exists_palette_schedule_law (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → G) (prescribed : Finset V) (hInitial : RainbowOn T prescribed initial)
    (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (displacement : ℕ → G) (k : ℕ)
    (hDisj : ∀ j < k, Disjoint (stageVertices prescribed batch j) (batch j))
    (hIndependent : ∀ j < k, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (hBudget : ∀ j < k, ∀ label : V → G,
      let old := stageVertices prescribed batch j
      let E := BatchEdges T old (batch j)
      2 * (4 * (old.image label).card + Fintype.card E * (batchOldColours T old label).card +
        16 + (Fintype.card E) ^ 2) ≤ Fintype.card G) :
    ∃ next : ∀ j, (Fin j → G × G × G) → FiniteLaw (G × G × G),
      (∀ j history f, (∀ p, 0 ≤ f p) → (next j history).expect f ≤
        2 * (FiniteLaw.uniform (G × G × G)).expect f) ∧
      ∀ j ≤ k, ∀ history, supportedHistory next j history →
        RainbowOn T (stageVertices prescribed batch j)
          (paletteScheduleLabel initial batch slot displacement j history) := by
  classical
  let base := FiniteLaw.uniform (G × G × G)
  let f (j : ℕ) := paletteScheduleLabel initial batch slot displacement j
  let old (j : ℕ) := stageVertices prescribed batch j
  have hLaw (j : ℕ) (hj : j < k) (history : Fin j → G × G × G) (hPast : RainbowOn T (old j) (f j history)) :=
    exists_palette_batch_extension T (old j) (batch j) (hDisj j hj) (hIndependent j hj)
      (slot j) (f j history) hPast (displacement j) (hBudget j hj (f j history))
  choose law hSupport hDom using hLaw
  let next (j : ℕ) (history : Fin j → G × G × G) :=
    if hj : j < k then
      if hPast : RainbowOn T (old j) (f j history) then law j hj history hPast else base
    else base
  have hBase (g : G × G × G → ℝ) (hg : ∀ p, 0 ≤ g p) : base.expect g ≤ 2 * base.expect g := by
    have hNonneg := base.expect_le (f := fun _ => 0) hg
    rw [FiniteLaw.expect_const] at hNonneg
    linarith
  refine ⟨next, ?_, ?_⟩
  · intro j history g hg
    unfold next
    split_ifs with hj hPast
    · exact hDom j hj history hPast g hg
    · exact hBase g hg
    · exact hBase g hg
  · intro j
    induction j with
    | zero => exact fun _ _ _ => hInitial
    | succ j ih =>
      intro hj history hHistory
      obtain ⟨hPrefix, hLast⟩ := hHistory
      have hj' : j < k := by omega
      have hPast := ih (Nat.le_of_lt hj') (Fin.init history) hPrefix
      have hPast' : RainbowOn T (old j) (f j (Fin.init history)) := hPast
      have hAccept : 0 < (law j hj' (Fin.init history) hPast').weight (history (Fin.last j)) := by
        simpa only [next, dif_pos hj', dif_pos hPast'] using hLast
      exact hSupport j hj' (Fin.init history) hPast' (history (Fin.last j)) hAccept

omit [DecidableEq G] in
/-- Fixed probe sets can be tested simultaneously during adaptive exposure.
At every stage each observation is one current coordinate plus a known offset. -/
theorem exists_palette_exposure_with_probes {C : Type*} [Fintype C]
    (next : ∀ j, (Fin j → G × G × G) → FiniteLaw (G × G × G))
    (hDom : ∀ j history f, (∀ p, 0 ≤ f p) → (next j history).expect f ≤
      2 * (FiniteLaw.uniform (G × G × G)).expect f)
    (Observation : ℕ → Type*) [∀ j, Fintype (Observation j)]
    (coordinate : ∀ j, Observation j → Fin 4)
    (offset : ∀ j, (Fin j → G × G × G) → Observation j → G)
    (displacement : ℕ → G) (probe : C → Finset G)
    {H w : ℝ} (hH : 0 < H) (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hSize : ∀ j, (Fintype.card (Observation j) : ℝ) ≤ H) (k : ℕ) (b : C → ℝ)
    (hBudget : ∑ c, Real.exp (-b c) < 1) :
    ∃ path, supportedHistory next k path ∧ ∀ c,
      historyScore (fun j history => quartetOccupancy (displacement j) (coordinate j) (offset j history) (probe c))
          k path <
        w * (∑ j ∈ range k, 2 * (Fintype.card (Observation j) : ℝ) * (probe c).card / Fintype.card G) +
          b c * H / Real.log w := by
  apply exists_history_palette_bounds next _ _ hH hw hLog _ _ _ k b hBudget
  · intro c j history p
    have h := quartetOccupancy_range (displacement j) (coordinate j) (offset j history) (probe c) p
    exact ⟨h.1, h.2.trans (hSize j)⟩
  · intro c j history
    exact quartetOccupancy_mean_le (displacement j) (coordinate j) (offset j history) (probe c) _ (hDom j history)
  · intro c j
    positivity

omit [Fintype G] [DecidableEq G] in
/-- A later batch does not alter the labels exposed in an earlier prefix. -/
theorem paletteScheduleLabel_prefix_stable (initial : V → G) (prescribed : Finset V)
    (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (displacement : ℕ → G) {k : ℕ}
    (hDisj : ∀ j < k, Disjoint (stageVertices prescribed batch j) (batch j))
    (history : Fin k → G × G × G) {j : ℕ} (hj : j ≤ k) {x : V}
    (hx : x ∈ stageVertices prescribed batch j) :
    paletteScheduleLabel initial batch slot displacement k history x =
      paletteScheduleLabel initial batch slot displacement j (fun t => history (Fin.castLE hj t)) x := by
  induction k generalizing j with
  | zero =>
    have h0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rfl
  | succ k ih =>
    by_cases hjk : j = k + 1
    · subst j
      rfl
    · have hJ : j ≤ k := by omega
      have hDisj₀ (i : ℕ) (hi : i < k) := hDisj i (by omega)
      have hOld : x ∈ stageVertices prescribed batch k := by
        have hMono : Monotone (stageVertices prescribed batch) := monotone_nat_of_le_succ
          (fun _ => subset_union_left)
        exact hMono hJ hx
      have hNot : x ∉ batch k := fun h => (disjoint_left.mp (hDisj k (by omega))) hOld h
      rw [paletteScheduleLabel, extendQuartet, dif_neg hNot]
      exact ih hDisj₀ (Fin.init history) hJ hx

omit [Fintype G] [DecidableEq G] in
theorem paletteScheduleLabel_at_batch (initial : V → G) (prescribed : Finset V)
    (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (displacement : ℕ → G) {k j : ℕ}
    (hDisj : ∀ j < k, Disjoint (stageVertices prescribed batch j) (batch j))
    (history : Fin k → G × G × G) (hj : j < k) (x : batch j) :
    paletteScheduleLabel initial batch slot displacement k history x.val =
      quartet (displacement j) (history ⟨j, hj⟩) (slot j x) := by
  rw [paletteScheduleLabel_prefix_stable initial prescribed batch slot displacement hDisj history hj
    (group_subset_stageVertices prescribed batch (Nat.lt_succ_self j) x.property)]
  rw [paletteScheduleLabel, extendQuartet, dif_pos x.property]
  rfl

omit [DecidableEq V] in
/-- Acyclicity bounds the number of known colours by the number of known vertices,
so the rejection budget can be determined before any labels are exposed. -/
theorem palette_batch_budget (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (old new : Finset V) (label : V → G) {b E : ℕ} (hOld : old.card ≤ b)
    (hEdges : Fintype.card (BatchEdges T old new) ≤ E)
    (hSize : 2 * ((4 + E) * b + 16 + E ^ 2) ≤ Fintype.card G) :
    2 * (4 * (old.image label).card + Fintype.card (BatchEdges T old new) *
      (batchOldColours T old label).card + 16 + (Fintype.card (BatchEdges T old new)) ^ 2) ≤ Fintype.card G := by
  have hl : (old.image label).card ≤ b := card_image_le.trans hOld
  have hc : (batchOldColours T old label).card ≤ b := (card_batchOldColours_le T hT old label).trans hOld
  calc
    _ ≤ 2 * (4 * b + E * b + 16 + E ^ 2) := by gcongr
    _ = 2 * ((4 + E) * b + 16 + E ^ 2) := by ring
    _ ≤ _ := hSize

end Lax902677Proofs.Compact
