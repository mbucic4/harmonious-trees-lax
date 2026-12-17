import Lax902677Proofs.Core.DenseLastCase
import Lax902677Proofs.Core.DensePathBranch
import Lax902677Proofs.TreeCounts

/-! # Harmonious labellings of sufficiently large trees

The dense construction splits according to the number of distinct leaf parents.
The other cases and the reduction to the harmonious modulus are in the imports
of Lax902677Proofs.Compact.DenseLastCase. The main theorem spells out the conclusion
using only finite trees, surjectivity and equality of sums on unordered edges.
The final corollary counts the occurrences of each label and each edge sum.
-/

namespace Lax902677Proofs

namespace CompactDense

theorem dense_path_completion : DensePathCompletion :=
  eventually_dense_path_branch (a := Compact.denseExponent) (b := 1/10000)
    (by norm_num [Compact.denseExponent]) (by norm_num [Compact.denseExponent]) le_rfl

theorem dense_completion : Compact.DenseCompletion :=
  dense_of_paths dense_path_completion

end CompactDense

/-- The rainbow theorem away from stars. The deficit from a star
must be at least a fixed constant independent of the order of the tree. -/
theorem rainbow_beyond_star : RainbowTheorem :=
  Compact.rainbow_beyond_star_of_completion CompactDense.dense_completion
    Compact.flat_quota_completion
    (Compact.hub_completion_from_growing_skeleton
      (Compact.growing_hubs_of_branches Compact.ordinary_hub_branch Compact.reservoir_hub_branch))

/-- Every sufficiently large finite tree admits a harmonious labelling. -/
theorem harmonious_finite_trees : MainTheoremOnFiniteTrees :=
  finiteTrees_of_rainbow rainbow_beyond_star

/-- In the indexed version the vertices are in Fin n and the labels in ZMod (n - 1). -/
theorem harmonious_trees : MainTheorem :=
  mainTheorem_iff_finiteTrees.mpr harmonious_finite_trees

universe u

/-- The modulus is the number of edges. All residues occur, and equality of
two edge sums forces equality of the corresponding unordered edges. -/
theorem sufficiently_large_trees_are_harmonious :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ label : V → ZMod G.edgeSet.ncard, Function.Surjective label ∧
        ∀ ⦃v w x y : V⦄, G.Adj v w → G.Adj x y →
          label v + label w = label x + label y → s(v,w) = s(x,y) := by
  classical
  obtain ⟨N,hN,hMain⟩ := harmonious_trees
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

/-- Exactly one vertex label is repeated and each residue occurs on exactly one edge. -/
theorem harmonious_trees_exact_counts :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ (label : V → ZMod G.edgeSet.ncard) (c : ZMod G.edgeSet.ncard),
        Nat.card {v // label v = c} = 2 ∧
        (∀ d ≠ c, Nat.card {v // label v = d} = 1) ∧
        Function.Bijective (fun e : G.edgeSet => edgeSum label e) := by
  obtain ⟨N, hN, hMain⟩ := sufficiently_large_trees_are_harmonious.{u}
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

end Lax902677Proofs
