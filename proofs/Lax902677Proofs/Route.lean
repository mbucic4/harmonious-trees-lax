import Lax902677.Harmonious
import Lax902677.Multiplicities
import Lax902677Proofs.Conclusion

/-! A second, modular route through the two direct proofs in Results.lean. -/

namespace Lax902677Proofs.Route

open Filter Finset Compact SortedQuotas
open Lax902677.Labels Lax902677.Skeleton Lax902677.Spread Lax902677.RootLabels Lax902677.BelowRoot
open scoped Topology Classical

universe u

private theorem same_filter {α : Type} (s : Finset α) (p : α → Prop)
    (d e : DecidablePred p) :
    @Finset.filter α p d s = @Finset.filter α p e s := by
  rw [Subsingleton.elim d e]

private theorem parent_count {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [ft : Fintype (core T)] :
    Lax902677.Skeleton.parents T = (@CompactDense.denseLeafParents (Fin n) _ T ft).card := by
  unfold Lax902677.Skeleton.parents CompactDense.denseLeafParents
  apply congrArg Finset.card
  exact same_filter _ _ _ _

/--
---
conclusion: Lax902677.Paths.rainbow_from_paths
assumptions:
---
The skeleton has few leaves and hence few branch points. Select disjoint path segments with degree-two interiors. The construction leaves three gaps per selected path, then fills the gaps while controlling both labels and sums.
-/
theorem paths :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      [Fintype (core G)], G.IsTree →
      (n : ℝ) ^ (1 - δ) ≤ (Fintype.card (core G) : ℝ) →
      (Lax902677.Skeleton.parents G : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ) → rainbow G := by
  have h : CompactDense.DensePathCompletion := CompactDense.dense_path_completion
  unfold CompactDense.DensePathCompletion at h
  filter_upwards [h] with n hn
  intro z G dec ft ht hc hp
  rw [@parent_count n G dec ft] at hp
  exact @hn z G dec ft ht hc hp

/--
---
conclusion: Lax902677.Parents.rainbow_from_parents
assumptions:
---
Hold back leaves at distinct parents. For each reserved leaf the two resources used by a choice are a vertex label and that label translated by the parent's label. A matching argument and the final repairs allocate both resources.
-/
theorem parents :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      [Fintype (core G)], G.IsTree →
      (n : ℝ) ^ (1 - δ) ≤ (Fintype.card (core G) : ℝ) →
      (n : ℝ) ^ (1 - 2 * δ) ≤ (Lax902677.Skeleton.parents G : ℝ) → rainbow G := by
  filter_upwards [CompactDense.eventually_dense_leaf_branch] with n hn
  intro z G dec ft ht hc hp
  rw [@parent_count n G dec ft] at hp
  exact @hn z G dec ft ht hc hp

private theorem quota_eq {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    Lax902677.Spread.quota G j = SortedQuotas.raw G j := by
  have hlen : (ranking G).length = n := quotaOrder_length G
  unfold Lax902677.Spread.quota SortedQuotas.raw
  by_cases h : j < n
  · rw [dif_pos (show j < (ranking G).length by rwa [hlen]), dif_pos h]
    rfl
  · rw [dif_neg (show ¬ j < (ranking G).length by rwa [hlen]), dif_neg h]

/--
---
conclusion: Lax902677.Dense.large_skeleton
assumptions:
  - Lax902677.Paths.rainbow_from_paths
  - Lax902677.Parents.rainbow_from_parents
---
A nonleaf of a nontrivial tree belongs to the skeleton. Split at $n^{1-2\delta}$ leaf parents. At equality either construction applies. Take the larger of the two thresholds.
-/
theorem dense :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (n : ℝ) ^ (1 - δ) ≤ (internalCount G : ℝ) → rainbow G := by
  apply eventually_atTop.1
  filter_upwards [Lax902677.Parents.rainbow_from_parents, Lax902677.Paths.rainbow_from_paths, eventually_ge_atTop (2:ℕ)] with n hL hP hn
  intro T hT hI
  have z : NeZero n := ⟨by omega⟩
  let ft : Fintype (skeletonVertices T) := Fintype.ofFinite _
  let : Fintype (skeletonVertices T) := ft
  let : Fintype (core T) := ft
  have hc : Fintype.card (skeletonVertices T) = (ActiveMass.nonleaves T).card := by
    rw [← Nat.card_eq_fintype_card, skeleton_eq_nonleaves T hT.connected hn]
    change Nat.card ↥(ActiveMass.nonleaves T) = _
    exact Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
  change (n : ℝ) ^ (1 - denseExponent) ≤ ((ActiveMass.nonleaves T).card : ℝ) at hI
  rw [← hc] at hI
  rcases le_total ((CompactDense.denseLeafParents T).card:ℝ) ((n:ℝ)^(1-2*denseExponent)) with h|h
  · apply @hP z T _ ft hT hI
    rw [@parent_count n T _ ft]
    exact h
  · apply @hL z T _ ft hT hI
    rw [@parent_count n T _ ft]
    exact h

/--
---
conclusion: Lax902677.Spread.spread_leaves
assumptions:
---
The index $j$ gives $j+1$ groups of size at least $q_j$. The construction takes equal parts from those groups and completes the labelling in stages. The formal proof identifies the displayed decreasing counts with the sorted list used in the construction.
-/
theorem spread :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (internalCount G : ℝ) ≤ (n : ℝ) / Lax902677.Spread.scale n ^ (100 : ℕ) →
      (∃ j ≥ K, (n : ℝ) / Lax902677.Spread.scale n ≤ ((j + 1 : ℕ) : ℝ) * quota G j) →
      rainbow G := by
  obtain ⟨K, N, h⟩ := Compact.flat_quota_completion
  refine ⟨K, N, ?_⟩
  rintro n hn G ht hs ⟨j, hj, hq⟩
  rw [quota_eq] at hq
  exact h n hn G ht hs ⟨j, hj, hq⟩

/--
---
conclusion: Lax902677.Concentration.bounded_prefix
assumptions:
  - Lax902677.Dense.large_skeleton
  - Lax902677.Spread.spread_leaves
---
A putative counterexample eventually avoids both successful constructions. The first exclusion leaves only a vanishing fraction of nonleaves. The second bounds the leaf counts after rank $K$ by a harmonic tail. Together they force the first $K$ parents to account for almost every vertex.
-/
theorem concentration :
    ∃ K : ℕ, ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
      StrictMono n → (∀ i, 2 ≤ n i) → (∀ i, (G i).IsTree) → (∀ i, ¬ rainbow (G i)) →
      Tendsto (fun i => ∑ j ∈ Finset.range K, (quota (G i) j : ℝ) / n i) atTop (𝓝 1) := by
  have flat : FlatQuotaCompletion := by
    obtain ⟨K, N, h⟩ := Lax902677.Spread.spread_leaves
    refine ⟨K, N, ?_⟩
    rintro n hn G ht hs ⟨j, hj, hq⟩
    apply h n hn G ht hs
    exact ⟨j, hj, by rw [quota_eq]; exact hq⟩
  obtain ⟨K, h⟩ := prefix_mass_converges Lax902677.Dense.large_skeleton flat
  refine ⟨K, ?_⟩
  intro n G hmono hn ht hbad
  let T : ℕ → RainbowCounterexample := fun i => ⟨n i, hn i, G i, ht i, hbad i⟩
  simp only [quota_eq]
  exact h T hmono

/--
---
conclusion: Lax902677.Hubs.hub_completion
assumptions:
---
Remove the leaves at the hubs and study the remaining skeleton. The proof separates the ordinary construction from the case where extra vertices must be kept in reserve. Both give assignments that can be extended at the hubs.
-/
theorem hubs :
    ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i, (G i).IsTree) →
      ∀ (k : ℕ), 0 < k → ∀ (v : ∀ i, Fin k ↪ Fin (n i)) (a : Fin k → ℝ),
      (∀ j, 0 < a j) →
      (∀ j, Tendsto (fun i => (leaves (G i) (v i j) : ℝ) / n i) atTop (𝓝 (a j))) →
      (∀ j, Tendsto (fun i =>
        ((n i : ℝ) - ∑ l : Fin k, (leaves (G i) (v i l) : ℝ)) /
          (leaves (G i) (v i j) : ℝ)) atTop (𝓝 0)) →
      (∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leaves (G i) (v i j)) atTop atTop) →
      ∀ᶠ i in atTop, rainbow (G i) := by
  intro n G hn ht k hk v a ha hv hsmall hgrowing
  exact hub_completion_from_growing_skeleton
    (growing_hubs_of_branches ordinary_hub_branch reservoir_hub_branch)
    n G hn ht ⟨k, hk, v, a, ha, hv, hsmall⟩ hgrowing

/--
---
conclusion: Lax902677.Rainbow.rainbow_away_from_stars
assumptions:
  - Lax902677.Concentration.bounded_prefix
  - Lax902677.Hubs.hub_completion
---
Suppose the conclusion fails. We could choose larger and larger counterexamples whose distance from a star tends to infinity.

# Extract the hubs

Concentration gives a fixed number of parents accounting for almost all leaves. Take a subsequence on which their normalized leaf counts converge. Keep exactly those with positive limits. They form a nonempty set of hubs.

# The contradiction

Every hub has growing deficit, even the largest one. Hub completion gives rainbow bijections along the subsequence for all sufficiently large indices. Each tree of the subsequence was chosen to have none.
-/
theorem rainbowBijection :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (∀ r, K + 1 + leaves G r ≤ n) → rainbow G := by
  change RainbowTheorem
  by_contra hFail
  obtain ⟨T, hT, hDeficit⟩ := counterexample_sequence hFail
  obtain ⟨K, hPrefix⟩ := Lax902677.Concentration.bounded_prefix
  have hLim := hPrefix (fun i => (T i).order) (fun i => (T i).graph) hT
    (fun i => (T i).atLeastTwo) (fun i => (T i).tree) (fun i => (T i).noRainbow)
  simp only [quota_eq] at hLim
  obtain ⟨ψ, hψ, ⟨hub⟩⟩ := exists_hub_profile_subsequence T hT (K := K) hLim
  have hGrowing (j : Fin hub.count) : Tendsto (fun i => ((T (ψ i)).order : ℝ) - 1 -
      leafNeighbourCount (T (ψ i)).graph (hub.hubs i j)) atTop atTop := by
    have hIndex : Tendsto (fun i => (ψ i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
    apply tendsto_atTop_mono' _ _ hIndex
    filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop 1] with i hOne
    have hMax := leafNeighbourCount_le_largestQuota (T (ψ i)).graph (hub.hubs i j)
    have hSize := hDeficit (ψ i)
    change ψ i ≤ (T (ψ i)).order - 1 - largestQuota (T (ψ i)).graph at hSize
    have hSum : ψ i + 1 + leafNeighbourCount (T (ψ i)).graph (hub.hubs i j) ≤ (T (ψ i)).order := by omega
    have hReal : (ψ i : ℝ) + 1 + leafNeighbourCount (T (ψ i)).graph (hub.hubs i j) ≤ (T (ψ i)).order := by
      exact_mod_cast hSum
    linarith
  have hRainbow := Lax902677.Hubs.hub_completion (fun i => (T (ψ i)).order)
    (fun i => (T (ψ i)).graph) (hT.comp hψ).tendsto_atTop (fun i => (T (ψ i)).tree)
    hub.count hub.count_pos hub.hubs hub.limit hub.positive_limit hub.quota_limit
    hub.off_hub_little_o hGrowing
  obtain ⟨i, hi⟩ := hRainbow.exists
  exact (T (ψ i)).noRainbow hi

/--
---
conclusion: Lax902677.SingleLeaf.restore_one
assumptions:
  - Lax902677.Rainbow.rainbow_away_from_stars
---
Deleting a leaf decreases the order by one and can increase another vertex's leaf count by at most one. The two units of slack preserve the rainbow hypothesis.

# The extension formula

If the missing sum is $c$ and the neighbour of the deleted leaf has label $a$, give the leaf $c-a$. The only new edge now has sum $c$. The old bijection already used every residue.
-/
theorem oneLeaf :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (∀ r, K + 3 + leaves G r ≤ n) → harmonious G := by
  obtain ⟨K, N, h⟩ := Lax902677.Rainbow.rainbow_away_from_stars
  refine ⟨K, max 2 (N + 1), ?_⟩
  intro n hn G ht hq
  exact harmonious_of_rainbow_delete_leaf (K := K) (by omega) G ht hq (h (n - 1) (by omega))

/--
---
conclusion: Lax902677.AtRoot.two_at_root
assumptions:
---
With only two nontrivial branches at the root, the construction chooses integer labels for both branches together. It permits zero to occur twice so the edge sums can stay among the vertex labels.
-/
theorem atRoot :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ r,
      (∀ v, G.Adj v r → ¬ leafAt G v r) → (G.neighborSet r).ncard = 2 →
      ∃ f, good G r f := rootedCoreCompletion_two

/--
---
conclusion: Lax902677.BelowRoot.two_below_root
assumptions:
---
The designated root has just one neighbour. In the two-branch configuration below it, the proof distinguishes a fork at distance three from the remaining paired configuration. In both constructions the original root keeps label zero.
-/
theorem belowRoot :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ r p (h : leafAt G r p),
        (continuing (G.induce {v | v ≠ r}) ⟨p, h.1.ne.symm⟩).ncard = 2 →
        ∃ f, good G r f := rootedBelowLeaf_two

/--
---
conclusion: Lax902677.Integer.rooted_integers
assumptions:
  - Lax902677.AtRoot.two_at_root
  - Lax902677.BelowRoot.two_below_root
---
Count the nontrivial branches after setting aside leaves adjacent to the root. The general reduction leaves two exceptional configurations. One is centred at the root. In the other, the root is a leaf and the two branches occur at its neighbour. Insert the two constructions into that reduction.
-/
theorem integers :
    ∀ n, ∀ G : SimpleGraph (Fin n), G.IsTree → ∀ r, ∃ f, good G r f := rootedInteger_of_two_core_cases Lax902677.AtRoot.two_at_root Lax902677.BelowRoot.two_below_root

/--
---
conclusion: Lax902677.Modular.uniform_modulus
assumptions:
  - Lax902677.Integer.rooted_integers
---
There are finitely many rooted graphs of bounded order on numbered vertices. Choose an integer labelling of each rooted tree and bound the largest difference of labels. All edge sums are labels, so this same bound protects their distinctness after reduction.
-/
theorem reduceModulo :
    ∀ L : ℕ, ∃ B : ℕ, ∀ n ≤ L, ∀ G : SimpleGraph (Fin n), G.IsTree →
      ∀ r m, B ≤ m → ∃ f : Fin n → ZMod m,
        f r = 0 ∧ distinct G f ∧ Set.MapsTo (colour f) G.edgeSet (Set.range f) := uniform_modular_rooted Lax902677.Integer.rooted_integers

/--
---
conclusion: Lax902677.ManyLeaves.restore_many
assumptions:
  - Lax902677.Modular.uniform_modulus
---
Remove the leaves at the chosen root. The remaining core has at most $K+2$ vertices, so the uniform modulus bound applies. At the root, the new edge sum equals the new leaf label.

# Why the counts fit exactly

If $t$ leaves were removed, the old tree has $m-t$ edges and hence precisely $t$ unused sums modulo $m$. Assign these sums to the $t$ leaves. Every missing vertex label belongs to this set because every old sum is already an old vertex label.
-/
theorem manyLeaves :
    ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (∃ r, n < K + 3 + leaves G r) → harmonious G := by
  classical
  intro K
  obtain ⟨B, hB⟩ := Lax902677.Modular.uniform_modulus (K + 2)
  refine ⟨max 2 (B + 1), ?_⟩
  rintro n hn G hG ⟨root, hQuota⟩
  change ∃ label : Fin n → ZMod (n - 1), IsHarmoniousLabelling G label
  let S := leafNeighbours G root
  have hRoot : root ∉ S := fun h => h.ne rfl
  let oldGraph := G.induce Sᶜ
  have hOldTree : oldGraph.IsTree :=
    induce_compl_leaves_isTree hG S ⟨root, hRoot⟩ fun _ hv => hv.subsingleton_neighborSet
  have hOldSize : Nat.card (Sᶜ : Set (Fin n)) ≤ K + 2 := by
    change (Sᶜ : Set (Fin n)).ncard ≤ K + 2
    rw [Set.ncard_compl, Nat.card_fin]
    change n < K + 3 + S.ncard at hQuota
    omega
  let : Fintype (Sᶜ : Set (Fin n)) := Fintype.ofFinite _
  have hCardFin : Fintype.card (Sᶜ : Set (Fin n)) = Nat.card (Sᶜ : Set (Fin n)) :=
    Nat.card_eq_fintype_card.symm
  let f := oldGraph.overFinIso hCardFin
  let r : (Sᶜ : Set (Fin n)) := ⟨root, hRoot⟩
  obtain ⟨label, hZero, hDistinct, hColours⟩ :=
    hB _ hOldSize _ (f.isTree_iff.mp hOldTree) (f r) (n - 1) (by omega)
  change HasDistinctEdgeSums (oldGraph.overFin hCardFin) label at hDistinct
  apply restoreLeavesAtRoot (by omega) (by rw [Nat.card_fin]; omega) S r
    (fun _ hv => hv) hOldTree (label ∘ f) hZero (hDistinct.comp_iso f)
  intro e he
  rw [edgeSum_comp]
  obtain ⟨v, hv⟩ := hColours (f.map_mem_edgeSet_iff.mpr he)
  refine ⟨f.symm v, ?_⟩
  change label (f (f.symm v)) = _
  rw [f.apply_symm_apply]
  exact hv

/--
---
conclusion: Lax902677.Harmonious.sufficiently_large_trees_are_harmonious
assumptions:
  - Lax902677.SingleLeaf.restore_one
  - Lax902677.ManyLeaves.restore_many
---
Count the leaves adjacent to each vertex. Let $K$ come from the single-leaf result. The many-leaf result works for **every** $K$, so use it with this same value and take the larger size threshold.

# The split

* If $q(v)+K+3\le n$ everywhere, delete a leaf, take a rainbow bijection and restore the missing sum.
* Otherwise a root has more than $n-K-3$ leaf neighbours. Strip them all, label the bounded core and return the leaves.

Both constructions give a surjection modulo $n-1$ with distinct sums. Numbering the vertices does not change the graph or its edge count, which is $n-1$.
-/
theorem byCases :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ label : V → ZMod G.edgeSet.ncard, Function.Surjective label ∧
        ∀ ⦃v w x y : V⦄, G.Adj v w → G.Adj x y →
          label v + label w = label x + label y → s(v,w) = s(x,y) := by
  classical
  have indexed : MainTheorem := by
    obtain ⟨K, A, ha⟩ := Lax902677.SingleLeaf.restore_one
    obtain ⟨B, hb⟩ := Lax902677.ManyLeaves.restore_many K
    refine ⟨max 2 (max A B), by omega, ?_⟩
    intro n hn G ht
    by_cases h : ∀ r, K + 3 + leaves G r ≤ n
    · exact ha n (by omega) G ht h
    · push Not at h
      exact hb n (by omega) G ht h
  obtain ⟨N,hN,hMain⟩ := indexed
  refine ⟨N,hN,?_⟩
  intro V inst G hSize hTree
  let : Fintype V := Fintype.ofFinite V
  let n := Nat.card V
  let e := G.overFinIso (show Fintype.card V = n from Nat.card_eq_fintype_card.symm)
  obtain ⟨f,hf⟩ := hMain n hSize _ (e.isTree_iff.mp hTree)
  have hEdges := (tree_edge_count hTree)
  have hm : G.edgeSet.ncard = n - 1 := by unfold n; omega
  rw [hm]
  exact ⟨f ∘ e,hf.1.comp e.surjective,(hasDistinctEdgeSums_iff G (f ∘ e)).mp (hf.2.comp_iso e)⟩

/-- A surjection with a single extra point has one double fibre. -/
private theorem one_double_fibre {V : Type u} [Finite V] {A : Type} [Fintype A]
    {f : V → A} (hs : Function.Surjective f) (hc : Nat.card V = Fintype.card A + 1) :
    ∃ c : A, Nat.card {v // f v = c} = 2 ∧ ∀ d ≠ c, Nat.card {v // f v = d} = 1 := by
  classical
  let _ := Fintype.ofFinite V
  let count (d : A) := Fintype.card {v // f v = d}
  have pos (d : A) : 1 ≤ count d := by
    obtain ⟨v, hv⟩ := hs d
    exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
  have total : ∑ d, count d = Fintype.card A + 1 := by
    unfold count
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f),
      ← Nat.card_eq_fintype_card, hc]
  obtain ⟨c, _, h⟩ := Finset.exists_lt_of_sum_lt
    (show (∑ _ : A, (1 : ℕ)) < ∑ d, count d by rw [total]; simp)
  let expected (d : A) : ℕ := 1 + if d = c then 1 else 0
  have lower (d : A) (_ : d ∈ Finset.univ) : expected d ≤ count d := by
    by_cases hd : d = c
    · subst d
      simpa [expected] using (show 2 ≤ count c from h)
    · simpa [expected, hd] using pos d
  have eq := (Finset.sum_eq_sum_iff_of_le lower).mp
    (show ∑ d, expected d = ∑ d, count d by rw [total]; simp [expected, Finset.sum_add_distrib])
  refine ⟨c, ?_, fun d hd => ?_⟩
  · simpa [expected, count, Nat.card_eq_fintype_card] using (eq c (Finset.mem_univ c)).symm
  · simpa [expected, count, hd, Nat.card_eq_fintype_card] using (eq d (Finset.mem_univ d)).symm

/--
---
conclusion: Lax902677.Multiplicities.harmonious_trees_exact_counts
assumptions:
  - Lax902677.Harmonious.sufficiently_large_trees_are_harmonious
---
All $m$ residues occur among the $m+1$ vertex labels. Each fibre has at least one element and there is just one extra element. The $m$ edge sums lie in a set of size $m$, so their injectivity gives bijectivity.
-/
theorem byCounting :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ (label : V → ZMod G.edgeSet.ncard) (c : ZMod G.edgeSet.ncard),
        Nat.card {v // label v = c} = 2 ∧
        (∀ d ≠ c, Nat.card {v // label v = d} = 1) ∧
        Function.Bijective (fun e : G.edgeSet => edgeSum label e) := by
  obtain ⟨N, hN, hMain⟩ := Lax902677.Harmonious.sufficiently_large_trees_are_harmonious.{u}
  refine ⟨N, hN, ?_⟩
  intro V inst G hSize hTree
  obtain ⟨f, hs, hd⟩ := hMain V G hSize hTree
  have hEdges := (tree_edge_count hTree)
  let _ : NeZero G.edgeSet.ncard := ⟨by omega⟩
  obtain ⟨c, hTwo, hOne⟩ := one_double_fibre hs (by rw [ZMod.card, hEdges])
  refine ⟨f, c, hTwo, hOne, (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩⟩
  · intro e e' he
    exact Subtype.ext ((hasDistinctEdgeSums_iff G f).mpr hd e.property e'.property he)
  · rw [Nat.card_eq_fintype_card (α := ZMod G.edgeSet.ncard), ZMod.card]
    rfl

end Lax902677Proofs.Route
