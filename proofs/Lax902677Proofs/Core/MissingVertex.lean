import Lax902677Proofs.BoundedSkeletonGraph
import Lax902677Proofs.TreeCounts
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Selecting the final nonleaf in the preliminary palette labelling. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

private theorem degree_sum_le_twice_card {U : Type*} [Fintype U] [Nonempty U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    ∑ v, G.degree v ≤ 2 * Fintype.card U := by
  have hForest := forest_edge_bound hG
  have hCard : G.edgeFinset.card ≤ Fintype.card U := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← Nat.card_eq_fintype_card]
    omega
  rw [G.sum_degrees_eq_twice_card_edges]
  omega

theorem exists_missing_colour_vertex (hT : T.IsTree) [Fintype (skeletonVertices T)]
    (hK : 0 < Fintype.card (skeletonVertices T)) :
    ∃ v : skeletonVertices T, (T.induce (skeletonVertices T)).degree v ≤ 2 ∧
      T.degree v.val * Fintype.card (skeletonVertices T) ≤ 8 * Fintype.card V := by
  classical
  let S := skeletonVertices T
  let k := Fintype.card S
  let N := Fintype.card V
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hK
  let _ : Nonempty S := ⟨u⟩
  let _ : Nonempty V := ⟨u.val⟩
  let U := T.induce S
  have hInterior : ∑ v : S, U.degree v ≤ 2 * k :=
    degree_sum_le_twice_card U (skeleton_isTree hT u.property).isAcyclic
  have hOuter : ∑ v : S, T.degree v.val ≤ 2 * N := by
    calc
      _ = ∑ v ∈ (univ : Finset S).image Subtype.val, T.degree v :=
        (sum_image Subtype.val_injective.injOn).symm
      _ ≤ ∑ v : V, T.degree v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := degree_sum_le_twice_card T hT.isAcyclic
  let highInside := (univ : Finset S).filter (fun v => 2 < U.degree v)
  let highOutside := (univ : Finset S).filter (fun v => 8 * N < T.degree v.val * k)
  have hInside : 3 * highInside.card ≤ 2 * k := by
    calc
      _ = ∑ _v ∈ highInside, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ highInside, U.degree v := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
      _ ≤ ∑ v : S, U.degree v :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hInterior
  have hOutsideRaw : (8 * N) * highOutside.card ≤ (2 * N) * k := by
    calc
      _ = ∑ _v ∈ highOutside, 8 * N := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ highOutside, T.degree v.val * k :=
        sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
      _ ≤ ∑ v : S, T.degree v.val * k :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hOuter
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨u.val⟩
  have hOutside : 4 * highOutside.card ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * N by positivity)
    convert hOutsideRaw using 1
    ring
  have hUnion : (highInside ∪ highOutside).card < k :=
    (card_union_le highInside highOutside).trans_lt (by change 0 < k at hK; omega)
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (by simpa only [card_univ] using hUnion)
  have hIn : U.degree v ≤ 2 := by
    apply le_of_not_gt
    exact fun h => hv (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hOut : T.degree v.val * k ≤ 8 * N := by
    apply le_of_not_gt
    exact fun h => hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  exact ⟨v, hIn, hOut⟩

end Lax902677Proofs.Compact
