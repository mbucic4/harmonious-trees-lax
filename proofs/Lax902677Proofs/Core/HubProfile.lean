import Lax902677Proofs.SortedQuotas
import Mathlib.Topology.Sequences

/-! Selecting the fixed hubs supplied by a bounded prefix of the quota array. -/

namespace Lax902677Proofs.Compact

open Filter Finset SortedQuotas
open scoped BigOperators Topology

structure HubProfile (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) where
  count : ℕ
  count_pos : 0 < count
  hubs : ∀ i, Fin count ↪ Fin (n i)
  limit : Fin count → ℝ
  positive_limit : ∀ j, 0 < limit j
  quota_limit : ∀ j,
    Tendsto (fun i => (leafNeighbourCount (G i) (hubs i j) : ℝ) / n i) atTop (𝓝 (limit j))
  off_hub_little_o : ∀ j, Tendsto (fun i =>
    ((n i : ℝ) - ∑ l : Fin count, (leafNeighbourCount (G i) (hubs i l) : ℝ)) /
      (leafNeighbourCount (G i) (hubs i j) : ℝ)) atTop (𝓝 0)

def HubCompletion : Prop := ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
  Tendsto n atTop atTop → (∀ i, (G i).IsTree) → HubProfile n G →
  ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

/-- Extract the positive limits of a bounded prefix of sorted quotas. -/
private theorem positive_prefix_limits (T : ℕ → RainbowCounterexample) {K : ℕ}
    (hPrefix : Tendsto (fun i => ∑ j ∈ range K, normalized (T i).graph j) atTop (𝓝 1)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (l : ℕ → ℝ), StrictMono φ ∧ 0 < k ∧ k ≤ K ∧
      (∑ j ∈ range k, l j) = 1 ∧ ∀ j < k,
        0 < l j ∧ Tendsto (fun i => normalized (T (φ i)).graph j) atTop (𝓝 (l j)) := by
  classical
  let v (i : ℕ) (j : Fin K) := normalized (T i).graph j.val
  have hV (i : ℕ) : v i ∈ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) 1) := by
    intro j _
    exact ⟨normalized_nonnegative _ _, by simpa [v] using normalized_mass_le_one (T i).graph {j.val}⟩
  obtain ⟨l, hl, φ, hφ, hVlimit⟩ := (isCompact_univ_pi fun _ : Fin K => isCompact_Icc).isSeqCompact hV
  let limit (j : ℕ) : ℝ := if hj : j < K then l ⟨j, hj⟩ else 0
  have hLimit (j : ℕ) (hj : j < K) :
      Tendsto (fun i => normalized (T (φ i)).graph j) atTop (𝓝 (limit j)) := by
    simpa [v, limit, hj, Function.comp_def] using tendsto_pi_nhds.mp hVlimit (⟨j, hj⟩ : Fin K)
  have hNonneg (j : ℕ) : 0 ≤ limit j := by
    by_cases hj : j < K
    · have hMem := Set.mem_pi.mp hl (⟨j, hj⟩ : Fin K) (Set.mem_univ _)
      simpa [limit, hj] using hMem.1
    · simp [limit, hj]
  have hOrder : Antitone limit := by
    intro i j hij
    by_cases hj : j < K
    · exact le_of_tendsto_of_tendsto' (hLimit j hj) (hLimit i (hij.trans_lt hj))
        (fun t => normalized_antitone (T (φ t)).graph hij)
    · simpa [limit, hj] using hNonneg i
  have hSum : ∑ j ∈ range K, limit j = 1 := tendsto_nhds_unique
    (tendsto_finsetSum _ (fun j hj => hLimit j (mem_range.mp hj))) (hPrefix.comp hφ.tendsto_atTop)
  let positive := (range K).filter fun j => 0 < limit j
  have hSumPositive : ∑ j ∈ positive, limit j = 1 := by
    have hParts := sum_filter_add_sum_filter_not (range K) (fun j => 0 < limit j) limit
    have hZero : ∑ j ∈ (range K).filter (fun j => ¬0 < limit j), limit j = 0 :=
      sum_eq_zero fun j hj => le_antisymm (le_of_not_gt (mem_filter.mp hj).2) (hNonneg j)
    rw [hZero, add_zero, hSum] at hParts
    exact hParts
  have hPositive : positive.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hSumPositive
    simp at hSumPositive
  let last := positive.max' hPositive
  let k := last + 1
  have hLast : last < K ∧ 0 < limit last := by
    have hm : last ∈ positive := Finset.max'_mem positive hPositive
    exact ⟨mem_range.mp (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  have hk : k ≤ K := Nat.succ_le_of_lt hLast.1
  have hRange : positive = range k := by
    ext j
    rw [mem_range]
    constructor
    · exact fun hj => Nat.lt_succ_of_le (Finset.le_max' positive j hj)
    · intro hj
      have hle : j ≤ last := Nat.le_of_lt_succ hj
      exact mem_filter.mpr ⟨mem_range.mpr (hle.trans_lt hLast.1), hLast.2.trans_le (hOrder hle)⟩
  refine ⟨φ, k, limit, hφ, Nat.succ_pos _, hk, hRange ▸ hSumPositive, ?_⟩
  intro j hj
  exact ⟨hLast.2.trans_le (hOrder (Nat.le_of_lt_succ hj)), hLimit j (hj.trans_le hk)⟩

/-- The vertices outside the direct leaves of the selected hubs are
sublinear in every selected quota. -/
theorem exists_hub_profile_subsequence (T : ℕ → RainbowCounterexample)
    (hStrict : StrictMono (fun i => (T i).order)) {K : ℕ}
    (hPrefix : Tendsto (fun i => ∑ j ∈ range K, normalized (T i).graph j) atTop (𝓝 1)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Nonempty (HubProfile (fun i => (T (ψ i)).order) (fun i => (T (ψ i)).graph)) := by
  obtain ⟨φ, k, l, hφ, hk, hK, hSum, hLim⟩ := positive_prefix_limits T hPrefix
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((hStrict.comp hφ).tendsto_atTop.eventually_ge_atTop k)
  have hShift : StrictMono (fun i : ℕ => a + i) := fun _ _ hij => Nat.add_lt_add_left hij a
  let ψ (i : ℕ) := φ (a + i)
  have hψ : StrictMono ψ := hφ.comp hShift
  have hSize (i : ℕ) : k ≤ (T (ψ i)).order := ha _ (by omega)
  let hub (i : ℕ) : Fin k ↪ Fin (T (ψ i)).order :=
    ⟨fun j => orderedVertex (T (ψ i)).graph (Fin.castLE (hSize i) j),
      (orderedVertex_bijective _).injective.comp (Fin.castLE_injective _)⟩
  let q (i : ℕ) (j : Fin k) : ℝ := leafNeighbourCount (T (ψ i)).graph (hub i j)
  have hq (j : Fin k) : Tendsto (fun i => q i j / (T (ψ i)).order) atTop (𝓝 (l j.val)) := by
    apply ((hLim j.val j.isLt).2.comp hShift.tendsto_atTop).congr
    intro i
    change (raw (T (ψ i)).graph j.val : ℝ) / (T (ψ i)).order = q i j / (T (ψ i)).order
    exact congrArg (fun x : ℕ => (x : ℝ) / (T (ψ i)).order)
      (raw_eq_vertex (T (ψ i)).graph (Fin.castLE (hSize i) j))
  have hLimitSum : (∑ j : Fin k, l j.val) = 1 := by
    rw [Fin.sum_univ_eq_sum_range, hSum]
  have hRatioSum : Tendsto (fun i => ∑ j : Fin k, q i j / (T (ψ i)).order) atTop (𝓝 1) := by
    rw [← hLimitSum]
    exact tendsto_finsetSum _ (fun j _ => hq j)
  have hOrderPos (i : ℕ) : 0 < ((T (ψ i)).order : ℝ) := by
    have hTwo := (T (ψ i)).atLeastTwo
    exact_mod_cast (by omega : 0 < (T (ψ i)).order)
  have hOff : Tendsto (fun i => ((T (ψ i)).order - ∑ j : Fin k, q i j) / (T (ψ i)).order)
      atTop (𝓝 0) := by
    have hDiff := (tendsto_const_nhds (x := (1 : ℝ))).sub hRatioSum
    rw [sub_self] at hDiff
    refine hDiff.congr (fun i => ?_)
    rw [sub_div, div_self (hOrderPos i).ne', sum_div]
  refine ⟨ψ, hψ, ⟨⟨k, hk, hub, (fun j => l j.val), (fun j => (hLim _ j.isLt).1), hq, ?_⟩⟩⟩
  intro j
  have hRat := hOff.div (hq j) (hLim _ j.isLt).1.ne'
  rw [zero_div] at hRat
  exact hRat.congr (fun i => div_div_div_cancel_right₀ (hOrderPos i).ne' _ _)

end Lax902677Proofs.Compact
