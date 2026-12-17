import Lax902677Proofs.SortedQuotas
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-! ## Active Mass -/

section

open Finset Filter
open scoped BigOperators Topology

namespace Lax902677Proofs.ActiveMass

open SortedQuotas

set_option maxRecDepth 8192

variable {n : ℕ}

noncomputable def leafSet (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => IsLeafAt G w v

theorem mem_leafSet (G : SimpleGraph (Fin n)) {v w : Fin n} :
    w ∈ leafSet G v ↔ IsLeafAt G w v := by
  classical
  simp [leafSet]

theorem card_leafSet (G : SimpleGraph (Fin n)) (v : Fin n) :
    (leafSet G v).card = leafNeighbourCount G v := by
  have h : (leafSet G v : Set (Fin n)) = leafNeighbours G v := by
    ext w
    exact mem_leafSet G
  rw [← Set.ncard_coe_finset, h]

/-- Vertices of degree one, with each listed once. -/
noncomputable def leafVertices (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.biUnion (leafSet G)

theorem mem_leafVertices (G : SimpleGraph (Fin n)) (v : Fin n) :
    v ∈ leafVertices G ↔ ∃ u, IsLeafAt G v u := by
  simp [leafVertices, mem_leafSet]

/-- The complement of the leaves. In a connected graph on at least two
vertices, these are exactly the vertices of degree at least two. -/
noncomputable def nonleaves (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ \ leafVertices G

theorem mem_nonleaves_iff_degree_ge_two (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ n) (v : Fin n) :
    v ∈ nonleaves G ↔ 2 ≤ G.degree v := by
  have hNontrivial : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by simpa using (show 1 < n by omega))
  have hPositive : 0 < G.degree v :=
    (G.degree_pos_iff_exists_adj v).2 (hG.preconnected.exists_adj_of_nontrivial v)
  have hLeaf : (∃ u, IsLeafAt G v u) ↔ G.degree v = 1 := by
    rw [G.degree_eq_one_iff_existsUnique_adj]
    rfl
  simp only [nonleaves, Finset.mem_sdiff, mem_univ, true_and, mem_leafVertices, hLeaf]
  omega

theorem raw_sum_add_nonleaves (G : SimpleGraph (Fin n)) :
    (∑ i ∈ range n, raw G i) + (nonleaves G).card = n := by
  have hDisjoint : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (leafSet G) := by
    intro u _ v _ huv
    apply disjoint_left.2
    intro w hwu hwv
    exact huv (((mem_leafSet G).1 hwu).2 v ((mem_leafSet G).1 hwv).1).symm
  have hSum : (∑ i ∈ range n, raw G i) = (leafVertices G).card := by
    rw [leafVertices, card_biUnion hDisjoint, ← Fin.sum_univ_eq_sum_range]
    simp only [raw_eq_vertex, card_leafSet]
    exact Fintype.sum_bijective (orderedVertex G) (orderedVertex_bijective G) _ _ (fun _ => rfl)
  rw [hSum, nonleaves, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hle : (leafVertices G).card ≤ n := by
    simpa using card_le_card (subset_univ (leafVertices G))
  omega

/-- A pair of adjacent leaves forms its own component. -/
private theorem walk_of_adjacent_leaves (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hu : IsLeafAt G u v) (hv : IsLeafAt G v u) {start finish : Fin n}
    (p : G.Walk start finish) (hStart : start = u ∨ start = v) :
    finish = u ∨ finish = v := by
  induction p with
  | nil => exact hStart
  | cons hAdj p ih =>
    apply ih
    rcases hStart with rfl | rfl
    · exact Or.inr (hu.2 _ hAdj)
    · exact Or.inl (hv.2 _ hAdj)

noncomputable def parents (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => 0 < leafNeighbourCount G v

theorem parents_subset_nonleaves (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n) :
    parents G ⊆ nonleaves G := by
  intro v hv
  have hPos := (mem_filter.1 hv).2
  have hNonempty : (leafSet G v).Nonempty :=
    card_pos.1 (by rwa [card_leafSet])
  obtain ⟨u, hu⟩ := hNonempty
  have hLeafU := (mem_leafSet G).1 hu
  refine mem_sdiff.2 ⟨mem_univ v, ?_⟩
  intro hLeafV
  obtain ⟨w, hw⟩ := (mem_leafVertices G v).1 hLeafV
  have hwu : u = w := hw.2 _ hLeafU.1.symm
  subst w
  have hSubset : (univ : Finset (Fin n)) ⊆ {u, v} := by
    intro t _
    obtain ⟨p⟩ := hG.preconnected u t
    simpa only [mem_insert, mem_singleton] using
      walk_of_adjacent_leaves G hLeafU hw p (Or.inl rfl)
  have hCard : n ≤ ({u, v} : Finset (Fin n)).card := by
    simpa using card_le_card hSubset
  have hTwo : ({u, v} : Finset (Fin n)).card ≤ 2 :=
    (card_pair hLeafU.1.ne).le
  omega

theorem count_parents_le_nonleaves (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n) :
    (parents G).card ≤ (nonleaves G).card :=
  card_le_card (parents_subset_nonleaves G hG hn)

noncomputable def positiveRanks (G : SimpleGraph (Fin n)) : Finset ℕ :=
  (range n).filter (fun j => 0 < raw G j)

theorem card_positiveRanks_le (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n) :
    (positiveRanks G).card ≤ (nonleaves G).card := by
  let vertex (j : ℕ) : Fin n :=
    if h : j < n then orderedVertex G ⟨j, h⟩ else ⟨0, by omega⟩
  have hIndex {j : ℕ} (hj : j ∈ positiveRanks G) : j < n :=
    mem_range.1 (mem_filter.1 hj).1
  have hInj : Set.InjOn vertex (positiveRanks G : Set ℕ) := by
    intro i hi j hj h
    have hOrdered := (orderedVertex_bijective G).1
      (show orderedVertex G ⟨i, hIndex hi⟩ = orderedVertex G ⟨j, hIndex hj⟩ by
        simpa only [vertex, dif_pos (hIndex hi), dif_pos (hIndex hj)] using h)
    exact congrArg Fin.val hOrdered
  have hSubset : (positiveRanks G).image vertex ⊆ parents G := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h := (mem_filter.1 hj).2
    simpa only [raw, vertex, dif_pos (hIndex hj)] using h
  rw [← card_image_of_injOn hInj]
  exact (card_le_card hSubset).trans (count_parents_le_nonleaves G hG hn)

noncomputable def smallThreshold (n : ℕ) : ℝ := (Real.log n) ^ (200000 : ℕ)

/-- The intermediate parents have quota at least the logarithmic cutoff
and fall below the active cutoff. The indices are in the sorted array. -/
noncomputable def intermediate (G : SimpleGraph (Fin n)) : Finset ℕ :=
  (range n \ active G).filter (fun j => smallThreshold n ≤ (raw G j : ℝ))

theorem mem_intermediate (G : SimpleGraph (Fin n)) (hn : 0 < n) (j : ℕ) :
    j ∈ intermediate G ↔ j < n ∧
      (Real.log n) ^ 200000 ≤ (raw G j : ℝ) ∧ (raw G j : ℝ) < (n : ℝ) ^ (999 / 1000 : ℝ) := by
  rw [intermediate, mem_filter, Finset.mem_sdiff, mem_range, mem_active_iff_raw G hn, not_le,
    smallThreshold]
  tauto

noncomputable def intermediateLeaves (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ j ∈ intermediate G, raw G j

private noncomputable def smallRanks (G : SimpleGraph (Fin n)) : Finset ℕ :=
  ((range n \ active G).filter (fun j => ¬ smallThreshold n ≤ (raw G j : ℝ))).filter
    (fun j => 0 < raw G j)

private theorem small_sum_le (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    (hLog : 0 ≤ Real.log n) :
    (∑ j ∈ smallRanks G, (raw G j : ℝ)) ≤ ((nonleaves G).card : ℝ) * smallThreshold n := by
  have hSubset : smallRanks G ⊆ positiveRanks G := by
    intro j hj
    exact mem_filter.2 ⟨(Finset.mem_sdiff.1 (mem_filter.1 (mem_filter.1 hj).1).1).1,
      (mem_filter.1 hj).2⟩
  calc
    _ ≤ ∑ _j ∈ smallRanks G, smallThreshold n := by
      apply sum_le_sum
      intro j hj
      have h : ¬ smallThreshold n ≤ (raw G j : ℝ) :=
        (mem_filter.1 (mem_filter.1 hj).1).2
      exact (le_total (raw G j : ℝ) (smallThreshold n)).resolve_right h
    _ = ((smallRanks G).card : ℝ) * smallThreshold n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_le_card hSubset).trans (card_positiveRanks_le G hG hn))
      (pow_nonneg hLog _)

private theorem quota_partition (G : SimpleGraph (Fin n)) :
    (∑ j ∈ active G, raw G j) + intermediateLeaves G +
        (∑ j ∈ smallRanks G, raw G j) + (nonleaves G).card = n := by
  have hActive : active G ⊆ range n := by unfold active; exact filter_subset _ _
  have hPart := sum_sdiff (f := raw G) hActive
  have hSplit := sum_filter_add_sum_filter_not (range n \ active G)
    (fun j => smallThreshold n ≤ (raw G j : ℝ)) (raw G)
  have hDropZero :
      (∑ j ∈ smallRanks G, raw G j) =
        ∑ j ∈ (range n \ active G).filter (fun j => ¬ smallThreshold n ≤ (raw G j : ℝ)),
          raw G j := by
    rw [smallRanks, sum_filter]
    exact sum_congr rfl (fun j _ => by split_ifs with hj <;> omega)
  have hInter : intermediateLeaves G =
      ∑ j ∈ (range n \ active G).filter (fun j => smallThreshold n ≤ (raw G j : ℝ)),
        raw G j := rfl
  have hTotal := raw_sum_add_nonleaves G
  omega

/-- The concentration bound used once the dense and diffuse cases are
excluded. The hypotheses are their concrete numerical consequences. -/
theorem active_normalized_sum_ge (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    (hLog : 2 ≤ Real.log n)
    (hNonleaves : ((nonleaves G).card : ℝ) ≤ (n : ℝ) / (Real.log n) ^ 500000)
    (hIntermediate : (intermediateLeaves G : ℝ) < (n : ℝ) / (2 * (Real.log n) ^ 500)) :
    1 - 1 / (Real.log n) ^ 500 ≤ ∑ j ∈ active G, normalized G j := by
  let l := Real.log n
  have hl : 2 ≤ l := hLog
  have hlPos : 0 < l := by linarith
  have hnPos : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hParts : (∑ j ∈ active G, (raw G j : ℝ)) + (intermediateLeaves G : ℝ) +
      (∑ j ∈ smallRanks G, (raw G j : ℝ)) + ((nonleaves G).card : ℝ) = (n : ℝ) := by
    exact_mod_cast quota_partition G
  have hSmall : (∑ j ∈ smallRanks G, (raw G j : ℝ)) ≤ (n : ℝ) / l ^ 300000 := calc
    _ ≤ ((nonleaves G).card : ℝ) * l ^ 200000 := small_sum_le G hG hn hlPos.le
    _ ≤ ((n : ℝ) / l ^ 500000) * l ^ 200000 :=
      mul_le_mul_of_nonneg_right hNonleaves (pow_nonneg hlPos.le _)
    _ = _ := by
      have hPow : l ^ 500000 = l ^ 300000 * l ^ 200000 := by rw [← pow_add]
      rw [hPow, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ hlPos.ne')]
  have hSmallBudget (k : ℕ) (hk : 502 ≤ k) :
      (n : ℝ) / l ^ k ≤ (n : ℝ) / (4 * l ^ 500) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
    calc
      4 * l ^ 500 ≤ l ^ 2 * l ^ 500 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hl]) (pow_nonneg hlPos.le _)
      _ = l ^ 502 := by rw [← pow_add]
      _ ≤ l ^ k := pow_le_pow_right₀ (by linarith) hk
  have hBigBudget :
      (n : ℝ) / (4 * l ^ 500) + (n : ℝ) / (4 * l ^ 500) + (n : ℝ) / (2 * l ^ 500) =
        (n : ℝ) / l ^ 500 := by
    simp only [div_mul_eq_div_div_swap]
    ring
  have hActive : (n : ℝ) - (n : ℝ) / l ^ 500 ≤ ∑ j ∈ active G, (raw G j : ℝ) := by
    have h1 := hNonleaves.trans (hSmallBudget 500000 (by decide))
    have h2 := hSmall.trans (hSmallBudget 300000 (by decide))
    have h3 : (intermediateLeaves G : ℝ) < (n : ℝ) / (2 * l ^ 500) := hIntermediate
    linarith only [h1, h2, h3, hBigBudget, hParts]
  simp only [normalized, ← sum_div]
  apply (le_div_iff₀ hnPos).2
  change (1 - 1 / l ^ 500) * (n : ℝ) ≤ _
  calc
    _ = (n : ℝ) - (n : ℝ) / l ^ 500 := by ring
    _ ≤ _ := hActive

theorem eventually_active_mass (T : ℕ → RainbowCounterexample)
    (hOrder : StrictMono (fun i => (T i).order))
    (hNonleaves : ∀ᶠ i in atTop, ((nonleaves (T i).graph).card : ℝ) ≤
      ((T i).order : ℝ) / (Real.log (T i).order) ^ 500000)
    (hIntermediate : ∀ᶠ i in atTop, (intermediateLeaves (T i).graph : ℝ) <
      ((T i).order : ℝ) / (2 * (Real.log (T i).order) ^ 500)) :
    ∀ᶠ i in atTop, 1 - 1 / (Real.log (T i).order) ^ 500 ≤
      ∑ j ∈ active (T i).graph, normalized (T i).graph j := by
  have hRealOrder : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hOrder.tendsto_atTop
  have hLogLimit : Tendsto (fun i => Real.log (T i).order) atTop atTop :=
    Real.tendsto_log_atTop.comp hRealOrder
  filter_upwards [hLogLimit.eventually_ge_atTop 2, hOrder.tendsto_atTop.eventually_ge_atTop 3,
    hNonleaves, hIntermediate] with i hLog hn hI hM
  exact active_normalized_sum_ge (T i).graph (T i).tree.connected hn hLog hI hM

end Lax902677Proofs.ActiveMass

end

/-! ## Quota Limits -/

section

/-!
Limits of normalized quotas, indexed starting from zero.
The geometric results are represented by the exclusion of their sufficient
patterns on a sequence of failures.
-/

open Filter Set
open scoped Topology BigOperators

namespace Lax902677Proofs.QuotaLimits

/-- The total normalized quota of the first `k` parents. -/
def prefixMass (quota : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, quota i j

theorem prefixMass_two (quota : ℕ → ℕ → ℝ) (i : ℕ) :
    prefixMass quota 2 i = quota i 0 + quota i 1 := by
  simp [prefixMass, Finset.sum_range_succ]

/-- Any fixed positive quota is eventually above a threshold tending to zero. -/
theorem eventually_heavy_active (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ)
    (threshold : ℕ → ℝ) (hthreshold : Tendsto threshold atTop (𝓝 0))
    (hactive : ∀ i j, threshold i ≤ quota i j → j ∈ active i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j, ε ≤ quota i j → j ∈ active i := by
  intro ε hε
  filter_upwards [hthreshold.eventually (Iio_mem_nhds hε)] with i hi j hj
  exact hactive i j ((mem_Iio.1 hi).le.trans hj)

/-- The second sufficient regime of `thm:many`. -/
def FixedHeavyPattern (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ) (count : ℕ) : Prop :=
  ∃ (ε : ℝ) (φ : ℕ → ℕ), 0 < ε ∧ StrictMono φ ∧
    ∀ i j, j < count → j ∈ active (φ i) ∧ ε ≤ quota (φ i) j

/-- The first sufficient regime of `thm:many`. The selected active quotas
have mass bounded below, while their largest entry tends to zero. -/
def DiffusePattern (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ) : Prop :=
  ∃ (ε : ℝ) (φ : ℕ → ℕ) (selected : ℕ → Finset ℕ) (bound : ℕ → ℝ),
    0 < ε ∧ StrictMono φ ∧ Tendsto bound atTop (𝓝 0) ∧ ∀ i,
      selected i ⊆ active (φ i) ∧ ε ≤ ∑ j ∈ selected i, quota (φ i) j ∧
        ∀ j ∈ selected i, quota (φ i) j ≤ bound i

private theorem frequently_large_of_not_tendsto (f : ℕ → ℝ)
    (hnonnegative : ∀ i, 0 ≤ f i) (hnot : ¬ Tendsto f atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop, ε ≤ f i := by
  by_contra hex
  apply hnot
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfreq : ¬ ∃ᶠ i in atTop, ε ≤ f i := fun h => hex ⟨ε, hε, h⟩
  have hsmall : ∀ᶠ i in atTop, f i < ε := by
    simpa only [Filter.Frequently, not_not, not_le] using hfreq
  filter_upwards [hsmall] with i hi
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hnonnegative i)] using hi

/-- The bounded-prefix conclusion of `cor:finite`. The assumption
`hactiveHeavy` is an abstract consequence of a normalized activity
threshold tending to zero. -/
theorem bounded_prefix_captures_mass (quota : ℕ → ℕ → ℝ) (active : ℕ → Finset ℕ) (k : ℕ)
    (hnonnegative : ∀ i j, 0 ≤ quota i j)
    (hsorted : ∀ i, Antitone (quota i))
    (hmass : ∀ i s, (∑ j ∈ s, quota i j) ≤ 1)
    (hactiveMass : Tendsto (fun i => ∑ j ∈ active i, quota i j) atTop (𝓝 1))
    (hactiveHeavy : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ j, ε ≤ quota i j → j ∈ active i)
    (hnoHeavy : ¬ FixedHeavyPattern quota active (k + 1))
    (hnoDiffuse : ¬ DiffusePattern quota active) :
    Tendsto (prefixMass quota k) atTop (𝓝 1) := by
  have homitted : Tendsto (fun i => quota i k) atTop (𝓝 0) := by
    by_contra hnot
    obtain ⟨ε, hε, hfreq⟩ := frequently_large_of_not_tendsto _ (fun i => hnonnegative i k) hnot
    obtain ⟨φ, hφ, hsub⟩ := extraction_of_frequently_atTop (hfreq.and_eventually (hactiveHeavy ε hε))
    apply hnoHeavy
    refine ⟨ε, φ, hε, hφ, ?_⟩
    intro i j hj
    have hjε := (hsub i).1.trans (hsorted (φ i) (show j ≤ k by omega))
    exact ⟨(hsub i).2 j hjε, hjε⟩
  let outside (i : ℕ) := (active i).filter (k ≤ ·)
  have houtside : Tendsto (fun i => ∑ j ∈ outside i, quota i j) atTop (𝓝 0) := by
    by_contra hnot
    obtain ⟨ε, hε, hfreq⟩ := frequently_large_of_not_tendsto _
      (fun i => Finset.sum_nonneg fun j _ => hnonnegative i j) hnot
    obtain ⟨φ, hφ, hsub⟩ := extraction_of_frequently_atTop hfreq
    apply hnoDiffuse
    refine ⟨ε, φ, (outside ∘ φ), (fun i => quota (φ i) k), hε, hφ,
      homitted.comp hφ.tendsto_atTop, ?_⟩
    intro i
    refine ⟨Finset.filter_subset _ _, hsub i, ?_⟩
    intro j hj
    exact hsorted (φ i) (Finset.mem_filter.1 hj).2
  have hlower : Tendsto (fun i => (∑ j ∈ active i, quota i j) -
      ∑ j ∈ outside i, quota i j) atTop (𝓝 1) := by
    simpa only [sub_zero] using hactiveMass.sub houtside
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro i
    have hpart := Finset.sum_filter_add_sum_filter_not (active i) (· < k) (quota i)
    have hsubset : (active i).filter (· < k) ⊆ Finset.range k := by
      intro j hj
      exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => hnonnegative i j)
    simp only [not_lt] at hpart
    change (∑ j ∈ (active i).filter (· < k), quota i j) +
      (∑ j ∈ outside i, quota i j) = ∑ j ∈ active i, quota i j at hpart
    unfold prefixMass
    linarith only [hpart, hle]
  · intro i
    exact hmass i (Finset.range k)

/-- The regime of `thm:finite-three`. `eligible` can be instantiated with
the pointwise quantitative lower bound on the mass of the active quotas. -/
def FiniteThreePattern (quota : ℕ → ℕ → ℝ) (eligible : ℕ → Prop) : Prop :=
  ∃ (φ : ℕ → ℕ) (count : ℕ) (limit : ℕ → ℝ), StrictMono φ ∧ 3 ≤ count ∧
    (∀ᶠ i in atTop, eligible (φ i)) ∧ (∑ j ∈ Finset.range count, limit j) = 1 ∧
    ∀ j < count, 0 < limit j ∧ Tendsto (fun i => quota (φ i) j) atTop (𝓝 (limit j))

/-- The numerical part of `cor:top-two`. A bounded prefix with limiting
mass one forces the same limit for the first two quotas, provided the
three-or-more positive limits regime is excluded on every subsequence. -/
theorem two_largest_capture_mass (quota : ℕ → ℕ → ℝ) (eligible : ℕ → Prop) (k : ℕ)
    (hnonnegative : ∀ i j, 0 ≤ quota i j)
    (hsorted : ∀ i, Antitone (quota i))
    (hmass : ∀ i s, (∑ j ∈ s, quota i j) ≤ 1)
    (hprefix : Tendsto (prefixMass quota k) atTop (𝓝 1))
    (heligible : ∀ᶠ i in atTop, eligible i)
    (hnoThree : ¬ FiniteThreePattern quota eligible) :
    Tendsto (prefixMass quota 2) atTop (𝓝 1) := by
  by_cases hk : k ≤ 2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le hprefix tendsto_const_nhds ?_ ?_
    · intro i
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun j _ _ => hnonnegative i j)
    · intro i
      exact hmass i _
  by_contra hnot
  have hrestNot : ¬ Tendsto (fun i => 1 - prefixMass quota 2 i) atTop (𝓝 0) := by
    intro h
    apply hnot
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero, sub_sub_cancel] using hone.sub h
  obtain ⟨ε, hε, hfreq⟩ := frequently_large_of_not_tendsto _
    (fun i => sub_nonneg.2 (hmass i _)) hrestNot
  obtain ⟨φ, hφ, hgap⟩ := extraction_of_frequently_atTop hfreq
  let vector (i : ℕ) (j : Fin k) := quota (φ i) j
  have hvector (i : ℕ) : vector i ∈ Set.pi univ (fun _ : Fin k => Icc (0 : ℝ) 1) := by
    intro j _
    have hj := hmass (φ i) {j.val}
    exact ⟨hnonnegative (φ i) j, by simpa [vector] using hj⟩
  obtain ⟨limits, hlimits, ψ, hψ, hvectorLimit⟩ :=
    (isCompact_univ_pi fun _ : Fin k => isCompact_Icc).isSeqCompact hvector
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  let limit (j : ℕ) := if hj : j < k then limits ⟨j, hj⟩ else 0
  have hcoordinate (j : ℕ) (hj : j < k) :
      Tendsto (fun i => quota (θ i) j) atTop (𝓝 (limit j)) := by
    simpa [vector, θ, limit, hj, Function.comp_def] using
      tendsto_pi_nhds.1 hvectorLimit (⟨j, hj⟩ : Fin k)
  have hlimNonnegative (j : ℕ) : 0 ≤ limit j := by
    by_cases hj : j < k
    · have hs := Set.mem_pi.1 hlimits (⟨j, hj⟩ : Fin k) (Set.mem_univ _)
      simpa [limit, hj] using hs.1
    · simp [limit, hj]
  have hlimSorted : Antitone limit := by
    intro i j hij
    by_cases hj : j < k
    · exact le_of_tendsto_of_tendsto' (hcoordinate j hj)
        (hcoordinate i (lt_of_le_of_lt hij hj)) (fun t => hsorted (θ t) hij)
    · simpa [limit, hj] using hlimNonnegative i
  have hprefixLimit (r : ℕ) (hr : r ≤ k) :
      Tendsto (prefixMass quota r ∘ θ) atTop (𝓝 (∑ j ∈ Finset.range r, limit j)) :=
    tendsto_finsetSum _ fun j hj => hcoordinate j ((Finset.mem_range.1 hj).trans_le hr)
  have hlimSum : ∑ j ∈ Finset.range k, limit j = 1 :=
    tendsto_nhds_unique (hprefixLimit k le_rfl) (hprefix.comp hθ.tendsto_atTop)
  have hlimPair : (∑ j ∈ Finset.range 2, limit j) ≤ 1 - ε := by
    refine le_of_tendsto_of_tendsto' (hprefixLimit 2 (by omega)) tendsto_const_nhds ?_
    intro i
    have him := hgap (ψ i)
    dsimp [θ, prefixMass]
    linarith only [him]
  let positive := (Finset.range k).filter (fun j => 0 < limit j)
  have hpositiveSum : ∑ j ∈ positive, limit j = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j => 0 < limit j) limit
    have hzero : (∑ j ∈ (Finset.range k).filter (fun j => ¬ 0 < limit j), limit j) = 0 := by
      exact Finset.sum_eq_zero fun j hj =>
        le_antisymm (le_of_not_gt (Finset.mem_filter.1 hj).2) (hlimNonnegative j)
    rw [hzero, add_zero, hlimSum] at hsplit
    exact hsplit
  have hpositive : positive.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    simp [hempty] at hpositiveSum
  let last := positive.max' hpositive
  let count := last + 1
  have hlast : last < k ∧ 0 < limit last := by
    have hm : last ∈ positive := Finset.max'_mem positive hpositive
    simpa [positive] using hm
  have hpositiveRange : positive = Finset.range count := by
    ext j
    rw [Finset.mem_range]
    constructor
    · intro hj
      exact Nat.lt_succ_of_le (Finset.le_max' positive j hj)
    · intro hj
      have hjlast : j ≤ last := Nat.le_of_lt_succ hj
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hjlast.trans_lt hlast.1),
        hlast.2.trans_le (hlimSorted hjlast)⟩
  have hcount : 3 ≤ count := by
    by_contra h
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show count ≤ 2 by omega))
      (fun j _ _ => hlimNonnegative j)
    rw [← hpositiveRange, hpositiveSum] at hle
    linarith only [hle, hlimPair, hε]
  apply hnoThree
  refine ⟨θ, count, limit, hθ, hcount, hθ.tendsto_atTop.eventually heligible,
    hpositiveRange ▸ hpositiveSum, ?_⟩
  intro j hj
  have hm : j ∈ positive := by
    rw [hpositiveRange]
    exact Finset.mem_range.2 hj
  have hdata : j < k ∧ 0 < limit j := by simpa [positive] using hm
  exact ⟨hdata.2, hcoordinate j hdata.1⟩

end Lax902677Proofs.QuotaLimits

end

/-! ## Quota Reduction -/

section

/-!
The application of the quota limits to trees.
-/

open Filter
open scoped Topology BigOperators

namespace Lax902677Proofs

open SortedQuotas QuotaLimits

noncomputable def denseExponentLoss : ℝ := 1 / (10 : ℝ) ^ (200 : ℕ)

/-- The dense-tree theorem excludes this many nonleaves in sufficiently large failures. -/
def DenseCompletion : Prop :=
  ∃ N : ℕ, ∀ T : RainbowCounterexample, N ≤ T.order →
    ((ActiveMass.nonleaves T.graph).card : ℝ) < (T.order : ℝ) ^ (1 - denseExponentLoss)

/-- The intermediate quota proposition, stated on rainbow counterexamples. -/
def IntermediateParentsCompletion : Prop :=
  ∃ N : ℕ, ∀ T : RainbowCounterexample, N ≤ T.order →
    ((ActiveMass.nonleaves T.graph).card : ℝ) ≤ (T.order : ℝ) / (Real.log T.order) ^ (500000 : ℕ) →
    (ActiveMass.intermediateLeaves T.graph : ℝ) < (T.order : ℝ) / (2 * (Real.log T.order) ^ (500 : ℕ))

/-- All but the stated logarithmic allowance belong to active parents. -/
def RainbowCounterexample.hasConcentratedQuotas (T : RainbowCounterexample) : Prop :=
  1 - 1 / (Real.log (T.order : ℝ)) ^ (500 : ℕ) ≤
    ∑ j ∈ active T.graph, normalized T.graph j

/-- The combined dense and intermediate quota reductions, on sequences of failures. -/
def ConcentratedQuotaReduction : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    ∀ᶠ i in atTop, (T i).hasConcentratedQuotas

set_option maxRecDepth 8192 in
private theorem eventual_dense_bound : ∀ᶠ x : ℝ in atTop,
    x ^ (1 - denseExponentLoss) ≤ x / (Real.log x) ^ (500000 : ℕ) := by
  have hLoss : 0 < denseExponentLoss := by unfold denseExponentLoss; positivity
  have hSmall := (isLittleO_log_rpow_rpow_atTop (500000 : ℕ) hLoss).bound one_pos
  filter_upwards [hSmall, eventually_gt_atTop (1 : ℝ)] with x hx hxOne
  have hx0 : 0 < x := zero_lt_one.trans hxOne
  have hLog : 0 < Real.log x := Real.log_pos hxOne
  have hPower : (Real.log x) ^ (500000 : ℕ) ≤ x ^ denseExponentLoss := by
    change ‖(Real.log x) ^ ((500000 : ℕ) : ℝ)‖ ≤ 1 * ‖x ^ denseExponentLoss‖ at hx
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog.le _), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    exact hx
  refine (le_div_iff₀ (pow_pos hLog _)).mpr ?_
  calc
    _ ≤ x ^ (1 - denseExponentLoss) * x ^ denseExponentLoss :=
      mul_le_mul_of_nonneg_left hPower (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 - denseExponentLoss + denseExponentLoss) := (Real.rpow_add hx0 _ _).symm
    _ = x := by rw [sub_add_cancel, Real.rpow_one]

set_option maxRecDepth 8192 in
theorem concentrated_of_dense_and_intermediate (hDense : DenseCompletion)
    (hIntermediate : IntermediateParentsCompletion) : ConcentratedQuotaReduction := by
  obtain ⟨N, hDense⟩ := hDense
  obtain ⟨M, hIntermediate⟩ := hIntermediate
  intro T hOrder
  have hRealOrder : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hOrder.tendsto_atTop
  have hNonleaves : ∀ᶠ i in atTop, ((ActiveMass.nonleaves (T i).graph).card : ℝ) ≤
      (T i).order / (Real.log (T i).order) ^ (500000 : ℕ) := by
    filter_upwards [hRealOrder.eventually eventual_dense_bound,
      hOrder.tendsto_atTop.eventually_ge_atTop N] with i hi hN
    exact (hDense (T i) hN).le.trans hi
  have hMid : ∀ᶠ i in atTop, (ActiveMass.intermediateLeaves (T i).graph : ℝ) <
      (T i).order / (2 * (Real.log (T i).order) ^ (500 : ℕ)) := by
    filter_upwards [hNonleaves, hOrder.tendsto_atTop.eventually_ge_atTop M] with i hi hM
    exact hIntermediate (T i) hM hi
  exact ActiveMass.eventually_active_mass T hOrder hNonleaves hMid

/-- The two regimes of `thm:many` imply that neither can occur in a failure sequence. -/
def ManyActiveParentsCompletion : Prop :=
  ∃ k : ℕ, ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    (∀ᶠ i in atTop, (T i).hasConcentratedQuotas) →
    (¬ FixedHeavyPattern (fun i => normalized (T i).graph) (fun i => active (T i).graph) (k + 1)) ∧
      ¬ DiffusePattern (fun i => normalized (T i).graph) (fun i => active (T i).graph)

/-- The `thm:finite-three` regime cannot occur in a failure sequence. -/
def ThreeActiveParentsCompletion : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    ¬ FiniteThreePattern (fun i => normalized (T i).graph) (fun i => (T i).hasConcentratedQuotas)

theorem activeMass_tendsto_one (T : ℕ → RainbowCounterexample)
    (hOrder : StrictMono (fun i => (T i).order)) (hMass : ∀ᶠ i in atTop, (T i).hasConcentratedQuotas) :
    Tendsto (fun i => ∑ j ∈ active (T i).graph, normalized (T i).graph j) atTop (𝓝 1) := by
  have hOrderReal : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hOrder.tendsto_atTop
  have hLog : Tendsto (fun i => Real.log ((T i).order : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hOrderReal
  have hPow : Tendsto (fun i => (Real.log ((T i).order : ℝ)) ^ (500 : ℕ)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (500 : ℕ) ≠ 0)).comp hLog
  have hInv : Tendsto (fun i => 1 / (Real.log ((T i).order : ℝ)) ^ (500 : ℕ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hPow
  have hLower := (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
  simp only [sub_zero] at hLower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds hMass
    (Eventually.of_forall fun i => normalized_mass_le_one (T i).graph _)

theorem bounded_prefix_of_many_active (hConcentrated : ConcentratedQuotaReduction)
    (hMany : ManyActiveParentsCompletion) :
    ∃ k : ℕ, ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
      Tendsto (prefixMass (fun i => normalized (T i).graph) k) atTop (𝓝 1) := by
  obtain ⟨k, hMany⟩ := hMany
  refine ⟨k, fun T hOrder => ?_⟩
  have hEligible := hConcentrated T hOrder
  obtain ⟨hHeavy, hDiffuse⟩ := hMany T hOrder hEligible
  exact bounded_prefix_captures_mass _ _ k (fun i => normalized_nonnegative (T i).graph)
    (fun i => normalized_antitone (T i).graph) (fun i => normalized_mass_le_one (T i).graph)
    (activeMass_tendsto_one T hOrder hEligible) (SortedQuotas.eventually_heavy_active T hOrder)
    hHeavy hDiffuse

theorem topTwo_of_active_parent_completions (hConcentrated : ConcentratedQuotaReduction)
    (hMany : ManyActiveParentsCompletion) (hThree : ThreeActiveParentsCompletion) : TopTwoStability := by
  obtain ⟨k, hPrefix⟩ := bounded_prefix_of_many_active hConcentrated hMany
  apply topTwoStability_of_normalized_sum
  intro T hOrder
  have hTopTwo := two_largest_capture_mass (fun i => normalized (T i).graph)
    (fun i => (T i).hasConcentratedQuotas) k
    (fun i => normalized_nonnegative (T i).graph) (fun i => normalized_antitone (T i).graph)
    (fun i => normalized_mass_le_one (T i).graph) (hPrefix T hOrder)
    (hConcentrated T hOrder) (hThree T hOrder)
  exact hTopTwo.congr (prefixMass_two _)

/-- The main theorem reduced to the substantive embedding and rooted-labelling cases. -/
theorem main_of_active_parent_and_hub_completions (hConcentrated : ConcentratedQuotaReduction)
    (hMany : ManyActiveParentsCompletion) (hThree : ThreeActiveParentsCompletion)
    (hOneHub : OneHubCompletion) (hTwoHubs : TwoHubCompletion)
    (hRooted : RootedIntegerTheorem) : MainTheorem :=
  main_of_stability_hubs_rooted (topTwo_of_active_parent_completions hConcentrated hMany hThree)
    hOneHub hTwoHubs hRooted

theorem main_of_completion_cases (hDense : DenseCompletion)
    (hIntermediate : IntermediateParentsCompletion) (hMany : ManyActiveParentsCompletion)
    (hThree : ThreeActiveParentsCompletion) (hOneHub : OneHubCompletion)
    (hTwoHubs : TwoHubCompletion) (hRooted : RootedIntegerTheorem) : MainTheorem :=
  main_of_active_parent_and_hub_completions (concentrated_of_dense_and_intermediate hDense hIntermediate)
    hMany hThree hOneHub hTwoHubs hRooted

end Lax902677Proofs

end
