import Lax902677Proofs.HallPaigeAssembly

/-! Assemble disjoint block matchings once the auxiliary occurrences have been paired. -/

open Finset

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]

def tripleUnion (S : Finset J) (B : J → Triple G) : Triple G :=
  fun i => S.biUnion (fun j => B j i)

theorem perfect_tripleUnion (S : Finset J) (B : J → Triple G)
    (hPerfect : ∀ j ∈ S, PerfectZeroSumMatching (B j))
    (hDisj : ∀ i, Set.PairwiseDisjoint (S : Set J) (fun j => B j i)) :
    PerfectZeroSumMatching (tripleUnion S B) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let M : Finset (Edge G) := ∅
    have hM : Matching M := ⟨by simp [M], by simp [M, Set.InjOn]⟩
    convert hM.perfect_covered using 1
    funext i
    simp [M, covered, tripleUnion]
  | insert j S hj ih =>
    have hS : PerfectZeroSumMatching (tripleUnion S B) := ih
      (fun a ha => hPerfect a (mem_insert_of_mem ha)) (fun i a ha b hb h =>
        hDisj i (mem_insert_of_mem ha) (mem_insert_of_mem hb) h)
    have hDS (i : Fin 3) : Disjoint (B j i) (tripleUnion S B i) := by
      apply Finset.disjoint_left.2
      intro x hx hx'
      obtain ⟨a,ha,ha'⟩ := mem_biUnion.1 hx'
      have hja : j ≠ a := fun h => hj (h ▸ ha)
      exact Finset.disjoint_left.1 (hDisj i (mem_insert_self j S) (mem_insert_of_mem ha) hja) hx ha'
    have h := perfect_union (hPerfect j (mem_insert_self j S)) hS hDS
    have hUnion : tripleUnion (insert j S) B = (fun i => B j i ∪ tripleUnion S B i) := by
      funext i
      exact biUnion_insert
    rwa [hUnion]

/-- Every block's new vertices are matched alone unless the block is selected
for the partition, in which case its second matching is used. -/
theorem perfect_assemble_selected_blocks (all selected : Finset J) (hSub : selected ⊆ all)
    (B E : J → Triple G)
    (hAlone : ∀ j ∈ all, PerfectZeroSumMatching (E j))
    (hWith : ∀ j ∈ all, PerfectZeroSumMatching (fun i => E j i ∪ B j i))
    (hSeparate : ∀ i, Set.PairwiseDisjoint (all : Set J) (fun j => E j i))
    (hFresh : ∀ i j k, Disjoint (E j i) (B k i))
    (hChosen : ∀ i, Set.PairwiseDisjoint (selected : Set J) (fun j => B j i)) :
    PerfectZeroSumMatching (fun i => tripleUnion all E i ∪ tripleUnion selected B i) := by
  classical
  let C (j : J) (i : Fin 3) := E j i ∪ (if j ∈ selected then B j i else ∅)
  have hLocal (j : J) (hj : j ∈ all) : PerfectZeroSumMatching (C j) := by
    by_cases h : j ∈ selected
    · simpa only [C, if_pos h] using hWith j hj
    · simpa only [C, if_neg h, union_empty] using hAlone j hj
  have hMembers (j : J) (i : Fin 3) (x : G) : x ∈ C j i ↔ x ∈ E j i ∨ (j ∈ selected ∧ x ∈ B j i) := by
    by_cases hj : j ∈ selected <;> simp [C,hj]
  have hDisj (i : Fin 3) : Set.PairwiseDisjoint (all : Set J) (fun j => C j i) := by
    intro j hj k hk hNe
    apply Finset.disjoint_left.2
    intro x hx hx'
    rcases (hMembers j i x).1 hx with hE | ⟨hSel,hB⟩
    · rcases (hMembers k i x).1 hx' with hE' | ⟨_,hB'⟩
      · exact Finset.disjoint_left.1 (hSeparate i hj hk hNe) hE hE'
      · exact Finset.disjoint_left.1 (hFresh i j k) hE hB'
    · rcases (hMembers k i x).1 hx' with hE' | ⟨hSel',hB'⟩
      · exact Finset.disjoint_left.1 (hFresh i k j) hE' hB
      · exact Finset.disjoint_left.1 (hChosen i hSel hSel' hNe) hB hB'
  have hUnion : tripleUnion all C = (fun i => tripleUnion all E i ∪ tripleUnion selected B i) := by
    funext i
    ext x
    simp only [tripleUnion, mem_biUnion, mem_union, hMembers]
    constructor
    · rintro ⟨j,hj,hx | ⟨hSel,hx⟩⟩
      · exact Or.inl ⟨j,hj,hx⟩
      · exact Or.inr ⟨j,hSel,hx⟩
    · rintro (⟨j,hj,hx⟩ | ⟨j,hj,hx⟩)
      · exact ⟨j,hj,Or.inl hx⟩
      · exact ⟨j,hSub hj,Or.inr ⟨hj,hx⟩⟩
  rw [← hUnion]
  exact perfect_tripleUnion all C hLocal hDisj

/-- A partition supplied by the digit relations makes the family of local
two-matching blocks into a universal absorber for balanced reserve subsets. -/
theorem absorber_from_block_partitions (all : Finset J) (Aux R : Triple G) (B E : J → Triple G)
    (hAlone : ∀ j ∈ all, PerfectZeroSumMatching (E j))
    (hWith : ∀ j ∈ all, PerfectZeroSumMatching (fun i => E j i ∪ B j i))
    (hSeparate : ∀ i, Set.PairwiseDisjoint (all : Set J) (fun j => E j i))
    (hFresh : ∀ i j k, Disjoint (E j i) (B k i))
    (hPartition : ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
      ∃ selected ⊆ all, (∀ i, Set.PairwiseDisjoint (selected : Set J) (fun j => B j i)) ∧
        tripleUnion selected B = (fun i => Aux i ∪ S i)) :
    ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
      PerfectZeroSumMatching (fun i => (tripleUnion all E i ∪ Aux i) ∪ S i) := by
  intro S hS hSR
  obtain ⟨selected,hSub,hChosen,hPartition'⟩ := hPartition S hS hSR
  have h := perfect_assemble_selected_blocks all selected hSub B E hAlone hWith hSeparate hFresh hChosen
  rw [hPartition'] at h
  simpa only [union_assoc] using h

end Lax902677Proofs.CompactDense
