import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Edge counts for trees and forests on arbitrary finite vertex types. -/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V}

theorem tree_edge_count [Finite V] (h : G.IsTree) :
    G.edgeSet.ncard + 1 = Nat.card V :=
  (SimpleGraph.isTree_iff_connected_and_card.mp h).2

/-- Complete a forest to a tree without introducing any new vertices. -/
theorem forest_edge_bound [Finite V] [Nonempty V] (h : G.IsAcyclic) :
    G.edgeSet.ncard + 1 ≤ Nat.card V := by
  obtain ⟨T, hGT, _, hT⟩ := (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
    (H := G) le_top h
  exact (Nat.add_le_add_right (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hGT)) 1).trans
    (tree_edge_count hT).le

theorem pair_of_out {α : Type*} (z : Sym2 α) : s(z.out.1, z.out.2) = z :=
  z.out_eq

end Lax902677Proofs
