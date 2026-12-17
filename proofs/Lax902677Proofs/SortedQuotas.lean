import Lax902677Proofs.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.Sort
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-! ## Rainbow Limits -/

section

/-!
The numerical subsequence argument in the concluding rainbow proof.
-/

open Filter Set
open scoped Topology

namespace Lax902677Proofs.RainbowLimits

/-- If the first two leaf quotas account for all but `o(n)` vertices,
there is a subsequence meeting one of the two hub hypotheses. The first
branch also needs the assumed divergence of the deficit from a star. -/
theorem rainbow_subsequence_split (n q₁ q₂ : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hq₂ : ∀ i, 0 ≤ q₂ i)
    (hq_order : ∀ i, q₂ i ≤ q₁ i)
    (hq_sum : ∀ i, q₁ i + q₂ i ≤ n i)
    (hrest : Tendsto (fun i => (n i - q₁ i - q₂ i) / n i) atTop (𝓝 0))
    (hstar : Tendsto (fun i => n i - 1 - q₁ i) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (n ∘ φ) atTop atTop ∧
      ((Tendsto (fun i => (n (φ i) - 1 - q₁ (φ i)) / n (φ i)) atTop (𝓝 0) ∧
          Tendsto (fun i => n (φ i) - 1 - q₁ (φ i)) atTop atTop) ∨
        (Tendsto
            (fun i => (n (φ i) - q₁ (φ i) - q₂ (φ i)) / min (q₁ (φ i)) (q₂ (φ i)))
            atTop (𝓝 0) ∧
          Tendsto (fun i => min (q₁ (φ i)) (q₂ (φ i))) atTop atTop)) := by
  have hbounded (i : ℕ) : q₂ i / n i ∈ Icc (0 : ℝ) 1 := by
    have hn₀ : 0 ≤ n i := by linarith [hq₂ i, hq_order i, hq_sum i]
    refine ⟨div_nonneg (hq₂ i) hn₀, ?_⟩
    by_cases hpos : 0 < n i
    · exact (div_le_one hpos).2 (by linarith [hq₂ i, hq_order i, hq_sum i])
    · have hz : n i = 0 := le_antisymm (le_of_not_gt hpos) hn₀
      simp [hz]
  obtain ⟨l, hl, φ, hφ, hlimit⟩ := isCompact_Icc.isSeqCompact hbounded
  have hφtop := hφ.tendsto_atTop
  have hnφ := hn.comp hφtop
  have hrestφ := hrest.comp hφtop
  change Tendsto (fun i => q₂ (φ i) / n (φ i)) atTop (𝓝 l) at hlimit
  change Tendsto (fun i => (n (φ i) - q₁ (φ i) - q₂ (φ i)) / n (φ i)) atTop (𝓝 0) at hrestφ
  refine ⟨φ, hφ, hnφ, ?_⟩
  by_cases hzero : l = 0
  · left
    refine ⟨?_, hstar.comp hφtop⟩
    have hinv : Tendsto (fun i => 1 / n (φ i)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnφ
    rw [hzero] at hlimit
    have htotal := (hrestφ.add hlimit).sub hinv
    simp only [add_zero, sub_zero] at htotal
    refine htotal.congr ?_
    intro i
    rw [← add_div, ← sub_div]
    congr 1
    ring
  · right
    have hlpos : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hzero)
    have hn_positive : ∀ᶠ i in atTop, 0 < n (φ i) := hnφ.eventually_gt_atTop 0
    have hratio_lower : ∀ᶠ i in atTop, l / 2 < q₂ (φ i) / n (φ i) :=
      hlimit.eventually (Ioi_mem_nhds (by linarith))
    have hquota_lower : ∀ᶠ i in atTop, (l / 2) * n (φ i) ≤ q₂ (φ i) := by
      filter_upwards [hn_positive, hratio_lower] with i hn_i hr_i
      exact le_of_lt ((lt_div_iff₀ hn_i).1 hr_i)
    have hquota_diverges : Tendsto (fun i => q₂ (φ i)) atTop atTop :=
      tendsto_atTop_mono' atTop hquota_lower (hnφ.const_mul_atTop (by linarith))
    have hmin (i : ℕ) : min (q₁ (φ i)) (q₂ (φ i)) = q₂ (φ i) := min_eq_right (hq_order (φ i))
    refine ⟨?_, hquota_diverges.congr (fun i => (hmin i).symm)⟩
    have hquot := hrestφ.div hlimit hzero
    simp only [zero_div] at hquot
    refine hquot.congr' ?_
    filter_upwards [hn_positive] with i hn_i
    dsimp
    rw [hmin i, div_div_div_cancel_right₀ (ne_of_gt hn_i)]

end Lax902677Proofs.RainbowLimits

end

/-! ## Rainbow Reduction -/

section

/-!
The order statistics of leaf quotas and the counterexample-sequence reduction
used in the proof of `thm:rainbow` in the manuscript (lines 5832–5844).
-/

namespace Lax902677Proofs

open Filter
open scoped Topology

noncomputable def largestQuota {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (leafNeighbourCount G)

abbrev DistinctPair (V : Type*) := {p : V × V // p.1 ≠ p.2}

noncomputable def secondQuota {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Finset.univ.sup (fun p : DistinctPair V =>
    min (leafNeighbourCount G p.val.1) (leafNeighbourCount G p.val.2))

theorem leafNeighbourCount_le_largestQuota {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : leafNeighbourCount G v ≤ largestQuota G :=
  Finset.le_sup (Finset.mem_univ v)

theorem exists_topTwoQuotas {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    ∃ u v : V, u ≠ v ∧ largestQuota G = leafNeighbourCount G u ∧
      secondQuota G = leafNeighbourCount G v ∧ leafNeighbourCount G v ≤ leafNeighbourCount G u := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (leafNeighbourCount G)
  have hNonempty : (Finset.univ.erase u).Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne u
    exact ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩
  obtain ⟨v, hv, hMax⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase u) hNonempty
    (leafNeighbourCount G)
  have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
  have hOrder := leafNeighbourCount_le_largestQuota G v
  change largestQuota G = leafNeighbourCount G u at hu
  rw [hu] at hOrder
  have hAway (w : V) (hw : w ≠ u) : leafNeighbourCount G w ≤ leafNeighbourCount G v := by
    rw [← hMax]
    exact Finset.le_sup (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
  refine ⟨u, v, hvu.symm, hu, le_antisymm ?_ ?_, hOrder⟩
  · unfold secondQuota
    apply Finset.sup_le
    intro p _
    by_cases h : p.val.1 = u
    · have hne : p.val.2 ≠ u := by
        intro hy
        exact p.property (h.trans hy.symm)
      exact (min_le_right _ _).trans (hAway _ hne)
    · exact (min_le_left _ _).trans (hAway _ h)
  · unfold secondQuota
    let p : DistinctPair V := ⟨(u, v), hvu.symm⟩
    have hPair := Finset.le_sup (f := fun p : DistinctPair V =>
      min (leafNeighbourCount G p.val.1) (leafNeighbourCount G p.val.2)) (Finset.mem_univ p)
    simpa only [p, min_eq_right hOrder] using hPair

theorem secondQuota_le_largestQuota {V : Type*} [Fintype V] (G : SimpleGraph V) :
    secondQuota G ≤ largestQuota G := by
  classical
  unfold secondQuota
  exact Finset.sup_le fun p _ => (min_le_left _ _).trans (leafNeighbourCount_le_largestQuota G p.val.1)

theorem largestQuota_add_secondQuota_le_card {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) : largestQuota G + secondQuota G ≤ Nat.card V := by
  obtain ⟨u, v, huv, hu, hv, _⟩ := exists_topTwoQuotas G
  have hd : Disjoint (leafNeighbours G u) (leafNeighbours G v) := Set.disjoint_left.mpr (by
    intro w hw hu'
    exact huv (hw.2 v hu'.1).symm)
  rw [hu, hv]
  exact (Set.ncard_union_eq hd).ge.trans (Set.ncard_le_card _)

/-- A finite tree of at least two vertices with no rainbow bijection. -/
structure RainbowCounterexample where
  order : ℕ
  atLeastTwo : 2 ≤ order
  graph : SimpleGraph (Fin order)
  tree : graph.IsTree
  noRainbow : ¬ ∃ label : Fin order → ZMod order, IsRainbowBijection graph label

noncomputable def RainbowCounterexample.q₁ (T : RainbowCounterexample) : ℕ := largestQuota T.graph

noncomputable def RainbowCounterexample.q₂ (T : RainbowCounterexample) : ℕ := secondQuota T.graph

theorem RainbowCounterexample.q₂_le_q₁ (T : RainbowCounterexample) : T.q₂ ≤ T.q₁ :=
  secondQuota_le_largestQuota _

theorem RainbowCounterexample.q₁_add_q₂_le_order (T : RainbowCounterexample) :
    T.q₁ + T.q₂ ≤ T.order := by
  have hn : 1 < T.order := by have := T.atLeastTwo; omega
  let : Nontrivial (Fin T.order) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  simpa [RainbowCounterexample.q₁, RainbowCounterexample.q₂] using
    largestQuota_add_secondQuota_le_card T.graph

private theorem exists_counterexample (h : ¬ RainbowTheorem) (K N : ℕ) :
    ∃ T : RainbowCounterexample, N ≤ T.order ∧ K ≤ T.order - 1 - T.q₁ := by
  classical
  unfold RainbowTheorem at h
  push Not at h
  obtain ⟨n, hn, G, hTree, hQuota, hNo⟩ := h K (max N 2)
  have hn₂ : 2 ≤ n := by omega
  have hn' : 1 < n := by omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn')
  obtain ⟨u, _, _, hu, _, _⟩ := exists_topTwoQuotas G
  refine ⟨⟨n, hn₂, G, hTree, fun ⟨label, hLabel⟩ => hNo label hLabel⟩,
    le_trans (le_max_left N 2) hn, ?_⟩
  change K ≤ n - 1 - largestQuota G
  have := hQuota u
  omega

/-- Negating the rainbow theorem gives counterexamples of strictly increasing order. -/
theorem counterexample_sequence (h : ¬ RainbowTheorem) :
    ∃ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) ∧
      ∀ i, i ≤ (T i).order - 1 - (T i).q₁ := by
  classical
  choose pick hOrder hDeficit using exists_counterexample h
  let T : ℕ → RainbowCounterexample := fun i => Nat.rec (pick 0 2)
    (fun k previous => pick (k + 1) (previous.order + 1)) i
  refine ⟨T, strictMono_nat_of_lt_succ (fun i => ?_), ?_⟩
  · exact hOrder (i + 1) ((T i).order + 1)
  · intro i
    cases i with
    | zero => exact hDeficit 0 2
    | succ i => exact hDeficit (i + 1) ((T i).order + 1)

/-- The top-two quota stability conclusion, applied to rainbow counterexamples. -/
def TopTwoStability : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    Tendsto (fun i => ((T i).order - ((T i).q₁ : ℝ) - (T i).q₂) / (T i).order) atTop (𝓝 0)

/-- The one-hub conclusion of the manuscript, stated as absence of counterexamples. -/
def OneHubCompletion : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    Tendsto (fun i => ((T i).order - 1 - ((T i).q₁ : ℝ)) / (T i).order) atTop (𝓝 0) →
    Tendsto (fun i => (T i).order - 1 - ((T i).q₁ : ℝ)) atTop atTop → False

/-- The two-hub conclusion of the manuscript, stated as absence of counterexamples. -/
def TwoHubCompletion : Prop :=
  ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
    Tendsto (fun i => ((T i).order - ((T i).q₁ : ℝ) - (T i).q₂) /
      min ((T i).q₁ : ℝ) (T i).q₂) atTop (𝓝 0) →
    Tendsto (fun i => min ((T i).q₁ : ℝ) (T i).q₂) atTop atTop → False

/-- Subsequence argument deriving the rainbow theorem from stability and the two hub cases. -/
theorem rainbow_of_stability_and_hubs (hTopTwo : TopTwoStability)
    (hOneHub : OneHubCompletion) (hTwoHubs : TwoHubCompletion) : RainbowTheorem := by
  classical
  by_contra hFail
  obtain ⟨T, hStrict, hDeficit⟩ := counterexample_sequence hFail
  have hNatCast : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hOrder : Tendsto (fun i : ℕ => ((T i).order : ℝ)) atTop atTop :=
    hNatCast.comp hStrict.tendsto_atTop
  have hStar : Tendsto (fun i => (T i).order - 1 - ((T i).q₁ : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hNatCast
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hBound := hDeficit i
    have hSum : i + 1 + (T i).q₁ ≤ (T i).order := by omega
    have hSumCast : (i : ℝ) + 1 + (T i).q₁ ≤ (T i).order := by exact_mod_cast hSum
    linarith
  obtain ⟨f, hf, _, hCase⟩ := RainbowLimits.rainbow_subsequence_split
    (fun i => (T i).order) (fun i => (T i).q₁) (fun i => (T i).q₂) hOrder
    (fun _ => Nat.cast_nonneg _) (fun i => by exact_mod_cast (T i).q₂_le_q₁)
    (fun i => by exact_mod_cast (T i).q₁_add_q₂_le_order) (hTopTwo T hStrict) hStar
  rcases hCase with ⟨hSmall, hBig⟩ | ⟨hSmall, hBig⟩
  · exact hOneHub (T ∘ f) (hStrict.comp hf) hSmall hBig
  · exact hTwoHubs (T ∘ f) (hStrict.comp hf) hSmall hBig

/-- The manuscript's final two reductions, composed without new axioms. -/
theorem main_of_stability_hubs_rooted (hTopTwo : TopTwoStability)
    (hOneHub : OneHubCompletion) (hTwoHubs : TwoHubCompletion)
    (hRooted : RootedIntegerTheorem) : MainTheorem :=
  main_of_rainbow_and_rooted (rainbow_of_stability_and_hubs hTopTwo hOneHub hTwoHubs) hRooted

end Lax902677Proofs

end

/-! ## Sorted Quotas -/

section

open Filter Finset
open scoped BigOperators Topology

namespace Lax902677Proofs.SortedQuotas

variable {n : ℕ}

/-- The parent vertices in nonincreasing order of the numbers of their leaf neighbours. -/
noncomputable def quotaOrder (G : SimpleGraph (Fin n)) : List (Fin n) :=
  (univ : Finset (Fin n)).toList.mergeSort
    (fun u v => decide (leafNeighbourCount G v ≤ leafNeighbourCount G u))

theorem quotaOrder_length (G : SimpleGraph (Fin n)) : (quotaOrder G).length = n := by
  simp [quotaOrder]

private theorem quotaOrder_nodup (G : SimpleGraph (Fin n)) : (quotaOrder G).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)

private theorem quotaOrder_sorted (G : SimpleGraph (Fin n)) :
    (quotaOrder G).Pairwise (fun u v => leafNeighbourCount G v ≤ leafNeighbourCount G u) := by
  let cmp (u v : Fin n) := decide (leafNeighbourCount G v ≤ leafNeighbourCount G u)
  have hTrans (u v w : Fin n) (huv : cmp u v) (hvw : cmp v w) : cmp u w :=
    decide_eq_true ((of_decide_eq_true hvw).trans (of_decide_eq_true huv))
  have hTotal (u v : Fin n) : cmp u v || cmp v u := by
    change (decide (leafNeighbourCount G v ≤ leafNeighbourCount G u) ||
      decide (leafNeighbourCount G u ≤ leafNeighbourCount G v)) = true
    simp [le_total]
  have h := List.pairwise_mergeSort hTrans hTotal (univ : Finset (Fin n)).toList
  exact h.imp (fun hlt => of_decide_eq_true hlt)

noncomputable def orderedVertex (G : SimpleGraph (Fin n)) (i : Fin n) : Fin n :=
  (quotaOrder G)[i.val]'(by rw [quotaOrder_length]; exact i.isLt)

theorem orderedVertex_bijective (G : SimpleGraph (Fin n)) : Function.Bijective (orderedVertex G) := by
  apply Function.Injective.bijective_of_finite
  intro i j hij
  exact Fin.ext ((quotaOrder_nodup G).getElem_inj_iff.1 hij)

/-- Raw quota, extended by zero beyond the list of vertices. -/
noncomputable def raw (G : SimpleGraph (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then leafNeighbourCount G (orderedVertex G ⟨i, h⟩) else 0

theorem raw_eq_vertex (G : SimpleGraph (Fin n)) (i : Fin n) :
    raw G i = leafNeighbourCount G (orderedVertex G i) := dif_pos i.isLt

theorem raw_eq_zero (G : SimpleGraph (Fin n)) {i : ℕ} (hi : n ≤ i) : raw G i = 0 :=
  dif_neg (not_lt.2 hi)

theorem raw_antitone (G : SimpleGraph (Fin n)) : Antitone (raw G) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  by_cases hj : j < n
  · have hi := hij.trans hj
    rw [raw, dif_pos hj, raw, dif_pos hi]
    exact List.pairwise_iff_getElem.1 (quotaOrder_sorted G)
      i j (by rwa [quotaOrder_length]) (by rwa [quotaOrder_length]) hij
  · rw [raw_eq_zero G (not_lt.1 hj)]
    exact Nat.zero_le _

/-- The normalized quota array used in the manuscript's limit arguments. -/
noncomputable def normalized (G : SimpleGraph (Fin n)) (i : ℕ) : ℝ :=
  (raw G i : ℝ) / (n : ℝ)

theorem normalized_nonnegative (G : SimpleGraph (Fin n)) (i : ℕ) : 0 ≤ normalized G i := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem normalized_antitone (G : SimpleGraph (Fin n)) : Antitone (normalized G) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast raw_antitone G hij) (Nat.cast_nonneg _)

theorem sum_leafNeighbourCount_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∑ v, leafNeighbourCount G v) ≤ Fintype.card V := by
  classical
  let leaves (v : V) : Finset V := univ.filter (fun w => IsLeafAt G w v)
  have hCard (v : V) : (leaves v).card = leafNeighbourCount G v := by
    have hSet : (leaves v : Set V) = leafNeighbours G v := by
      ext w
      simp [leaves, leafNeighbours]
    rw [← Set.ncard_coe_finset, hSet]
  have hDisjoint : ((univ : Finset V) : Set V).PairwiseDisjoint leaves := by
    intro u _ v _ huv
    apply disjoint_left.mpr
    intro w hwu hwv
    have hu : IsLeafAt G w u := (mem_filter.1 hwu).2
    have hv : IsLeafAt G w v := (mem_filter.1 hwv).2
    exact huv (hu.2 v hv.1).symm
  simpa only [hCard, card_biUnion hDisjoint, card_univ] using
    (card_le_card (subset_univ ((univ : Finset V).biUnion leaves)))

theorem raw_sum_le_order (G : SimpleGraph (Fin n)) (s : Finset ℕ) :
    (∑ i ∈ s, raw G i) ≤ n := by
  have hPadded : (∑ i ∈ s.filter (· < n), raw G i) = ∑ i ∈ s, raw G i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · exact (raw_eq_zero G (not_lt.1 hi)).symm
  have hSubset : s.filter (· < n) ⊆ range n := fun i hi =>
    mem_range.2 (mem_filter.1 hi).2
  have hFull : (∑ i ∈ range n, raw G i) = ∑ v, leafNeighbourCount G v := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [raw_eq_vertex]
    exact Fintype.sum_bijective (orderedVertex G) (orderedVertex_bijective G) _ _ (fun _ => rfl)
  rw [← hPadded]
  calc
    _ ≤ ∑ i ∈ range n, raw G i := sum_le_sum_of_subset_of_nonneg hSubset (by simp)
    _ ≤ n := by rw [hFull]; simpa using sum_leafNeighbourCount_le_card G

theorem normalized_mass_le_one (G : SimpleGraph (Fin n)) (s : Finset ℕ) :
    (∑ i ∈ s, normalized G i) ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [normalized]
  · have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    simp only [normalized, ← sum_div, div_le_one hnR, ← Nat.cast_sum]
    exact_mod_cast raw_sum_le_order G s

theorem top_raw (T : RainbowCounterexample) : raw T.graph 0 = T.q₁ := by
  have h0 : 0 < T.order := by have := T.atLeastTwo; omega
  have hLower : raw T.graph 0 ≤ T.q₁ := by
    rw [raw, dif_pos h0]
    exact leafNeighbourCount_le_largestQuota T.graph _
  apply le_antisymm hLower
  change largestQuota T.graph ≤ _
  unfold largestQuota
  apply Finset.sup_le
  intro v _
  obtain ⟨i, rfl⟩ := (orderedVertex_bijective T.graph).2 v
  rw [← raw_eq_vertex]
  exact raw_antitone T.graph (Nat.zero_le i.val)

theorem second_raw (T : RainbowCounterexample) : raw T.graph 1 = T.q₂ := by
  classical
  have h1 : 1 < T.order := by have := T.atLeastTwo; omega
  have h0 : 0 < T.order := by omega
  let i₀ : Fin T.order := ⟨0, h0⟩
  let i₁ : Fin T.order := ⟨1, h1⟩
  let v₀ := orderedVertex T.graph i₀
  let v₁ := orderedVertex T.graph i₁
  have hDistinct : v₀ ≠ v₁ := fun h =>
    (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val ((orderedVertex_bijective T.graph).1 h))
  have hFirst : raw T.graph 0 = leafNeighbourCount T.graph v₀ := raw_eq_vertex T.graph i₀
  have hSecond : raw T.graph 1 = leafNeighbourCount T.graph v₁ := raw_eq_vertex T.graph i₁
  have hDescending : leafNeighbourCount T.graph v₁ ≤ leafNeighbourCount T.graph v₀ := by
    rw [← hFirst, ← hSecond]
    exact raw_antitone T.graph (by omega)
  have hLower : raw T.graph 1 ≤ T.q₂ := by
    rw [hSecond]
    change leafNeighbourCount T.graph v₁ ≤ secondQuota T.graph
    unfold secondQuota
    let _ : DecidableEq (Fin T.order) := fun u v => Classical.propDecidable (u = v)
    let p : {p : Fin T.order × Fin T.order // p.1 ≠ p.2} := ⟨(v₀, v₁), hDistinct⟩
    have hp := Finset.le_sup
      (f := fun p : {p : Fin T.order × Fin T.order // p.1 ≠ p.2} =>
        min (leafNeighbourCount T.graph p.val.1) (leafNeighbourCount T.graph p.val.2))
      (mem_univ p)
    simpa only [p, min_eq_right hDescending] using hp
  have hOther (w : Fin T.order) (hw : w ≠ v₀) :
      leafNeighbourCount T.graph w ≤ raw T.graph 1 := by
    obtain ⟨i, rfl⟩ := (orderedVertex_bijective T.graph).2 w
    have hi : 1 ≤ i.val := by
      by_contra! hi
      have he : i = i₀ := Fin.ext (by change i.val = 0; omega)
      exact hw (congrArg (orderedVertex T.graph) he)
    rw [← raw_eq_vertex]
    exact raw_antitone T.graph hi
  apply le_antisymm hLower
  change secondQuota T.graph ≤ _
  unfold secondQuota
  apply Finset.sup_le
  intro p _
  by_cases hp : p.val.1 = v₀
  · have hne : p.val.2 ≠ v₀ := fun h => p.property (hp.trans h.symm)
    exact (min_le_right _ _).trans (hOther _ hne)
  · exact (min_le_left _ _).trans (hOther _ hp)

theorem top_normalized (T : RainbowCounterexample) :
    normalized T.graph 0 = (T.q₁ : ℝ) / (T.order : ℝ) := by
  rw [normalized, top_raw T]

theorem second_normalized (T : RainbowCounterexample) :
    normalized T.graph 1 = (T.q₂ : ℝ) / (T.order : ℝ) := by
  rw [normalized, second_raw T]

theorem sum_top_two_normalized (T : RainbowCounterexample) :
    normalized T.graph 0 + normalized T.graph 1 =
      (↑(T.q₁ + T.q₂) : ℝ) / (T.order : ℝ) := by
  rw [top_normalized T, second_normalized T, ← add_div, Nat.cast_add]

/-- The activity threshold after dividing the leaf counts by the graph order. -/
noncomputable def normalizedThreshold (n : ℕ) : ℝ := (n : ℝ) ^ (-(1 / 1000 : ℝ))

noncomputable def active (G : SimpleGraph (Fin n)) : Finset ℕ := by
  classical
  exact (range n).filter (fun j => (n : ℝ) ^ (999 / 1000 : ℝ) ≤ (raw G j : ℝ))

theorem mem_active_iff_raw (G : SimpleGraph (Fin n)) (hn : 0 < n) (j : ℕ) :
    j ∈ active G ↔ (n : ℝ) ^ (999 / 1000 : ℝ) ≤ (raw G j : ℝ) := by
  classical
  rw [active, mem_filter, mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  by_contra! hj
  rw [raw_eq_zero G hj, Nat.cast_zero] at h
  exact (not_le.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _)) h

theorem mem_active_iff_normalized (G : SimpleGraph (Fin n)) (hn : 0 < n) (j : ℕ) :
    j ∈ active G ↔ normalizedThreshold n ≤ normalized G j := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hExponent : (999 / 1000 : ℝ) - 1 = -(1 / 1000 : ℝ) := by norm_num
  have hDivide : (n : ℝ) ^ (999 / 1000 : ℝ) / (n : ℝ) = normalizedThreshold n := by
    rw [← Real.rpow_sub_one hnR.ne', hExponent, normalizedThreshold]
  rw [mem_active_iff_raw G hn, normalized, ← hDivide]
  exact (div_le_div_iff_of_pos_right hnR).symm

theorem active_downward_closed (G : SimpleGraph (Fin n)) (hn : 0 < n)
    {i j : ℕ} (hij : i ≤ j) (hj : j ∈ active G) : i ∈ active G := by
  rw [mem_active_iff_normalized G hn] at hj ⊢
  exact hj.trans (normalized_antitone G hij)

theorem active_card_le (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    ((active G).card : ℝ) ≤ (n : ℝ) ^ (1 / 1000 : ℝ) := by
  have hMul : ((active G).card : ℝ) * normalizedThreshold n ≤ 1 := calc
    _ = ∑ _j ∈ active G, normalizedThreshold n := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ active G, normalized G j := by
      exact sum_le_sum (fun j hj => (mem_active_iff_normalized G hn j).1 hj)
    _ ≤ 1 := normalized_mass_le_one G _
  have hPos : 0 < (n : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
  rw [normalizedThreshold, Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv] at hMul
  simpa only [one_mul] using (div_le_iff₀ hPos).1 hMul

theorem normalizedThreshold_tendsto {order : ℕ → ℕ} (ho : Tendsto order atTop atTop) :
    Tendsto (fun i => normalizedThreshold (order i)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show 0 < (1 / 1000 : ℝ) by norm_num)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ho)

theorem eventually_heavy_active (T : ℕ → RainbowCounterexample)
    (ho : StrictMono (fun i => (T i).order)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j, ε ≤ normalized (T i).graph j → j ∈ active (T i).graph := by
  filter_upwards [(normalizedThreshold_tendsto ho.tendsto_atTop).eventually (Iio_mem_nhds hε)]
    with i hi j hj
  have hPos : 0 < (T i).order := by have := (T i).atLeastTwo; omega
  exact (mem_active_iff_normalized (T i).graph hPos j).2 ((Set.mem_Iio.1 hi).le.trans hj)

theorem topTwoStability_of_normalized_sum
    (hMass : ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
      Tendsto (fun i => normalized (T i).graph 0 + normalized (T i).graph 1) atTop (𝓝 1)) :
    TopTwoStability := by
  intro T hOrder
  have hFormula :
      (fun i => ((T i).order - ((T i).q₁ : ℝ) - (T i).q₂) / (T i).order) =
        fun i => 1 - (normalized (T i).graph 0 + normalized (T i).graph 1) := by
    funext i
    rw [sum_top_two_normalized, Nat.cast_add]
    have hn : 0 < ((T i).order : ℝ) :=
      Nat.cast_pos.2 (by have := (T i).atLeastTwo; omega)
    field_simp [hn.ne']
    ring
  rw [hFormula]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (hMass T hOrder)

end Lax902677Proofs.SortedQuotas

end
