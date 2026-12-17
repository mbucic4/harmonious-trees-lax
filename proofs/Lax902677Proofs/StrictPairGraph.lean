import Lax902677Proofs.BelowLeafTwoCases
import Lax902677Proofs.BoundaryOrderedForest
import Lax902677Proofs.RemainingTwoPartition
import Lax902677Proofs.TwoChainGraph

/-! ## Remaining Classification -/

section

/-!
Selection of the six distinguished vertices in the two residual branch configurations.
-/

namespace Lax902677Proofs.RootedOrientation

variable {W : Type*} {H : SimpleGraph W} {p : W}
local notation "Node" => {v : W // v ≠ p}

def AtMostOneChild (O : RootedOrientation H p) (u : W) : Prop :=
  ∀ a b : Node, O.parent a = u → O.parent b = u → a = b

structure OneInternalOneLeaf (O : RootedOrientation H p) (u : W) where
  internal : Node
  leaf : Node
  internalParent : O.parent internal = u
  leafParent : O.parent leaf = u
  internalIsInternal : O.Internal internal.val
  leafIsLeaf : ¬ O.Internal leaf.val
  allChildren : ∀ w : Node, O.parent w = u → w = internal ∨ w = leaf

namespace OneInternalOneLeaf

variable {O : RootedOrientation H p} {u : W}

theorem leaf_ne_internal (shape : O.OneInternalOneLeaf u) : shape.leaf ≠ shape.internal :=
  fun he => shape.leafIsLeaf (he.symm ▸ shape.internalIsInternal)

theorem other_child_leaf (shape : O.OneInternalOneLeaf u) (w : Node)
    (hw : O.parent w = u) (hne : w ≠ shape.internal) : ¬ O.Internal w.val := by
  obtain rfl := (shape.allChildren w hw).resolve_left hne
  exact shape.leafIsLeaf

end OneInternalOneLeaf

noncomputable def children (O : RootedOrientation H p) [Finite W] (u : W) : Finset Node := by
  classical
  let : Fintype Node := Fintype.ofFinite _
  exact Finset.univ.filter (fun w => O.parent w = u)

@[simp] theorem mem_children (O : RootedOrientation H p) [Finite W] (u : W) (w : Node) :
    w ∈ O.children u ↔ O.parent w = u := by
  classical
  simp [children]

theorem atMostOneChild_iff_card (O : RootedOrientation H p) [Finite W] (u : W) :
    O.AtMostOneChild u ↔ (O.children u).card ≤ 1 := by
  rw [Finset.card_le_one]
  simp only [AtMostOneChild, O.mem_children]
  constructor
  · intro h a ha b hb
    exact h a b ha hb
  · intro h a b ha hb
    exact h a ha b hb

theorem oneInternalOneLeaf_of_card [Finite W] (O : RootedOrientation H p) (u : W)
    (hChildren : (O.children u).card = 2)
    (hNonleaf : ∃ w : Node, O.parent w = u ∧ O.Internal w.val)
    (hUnique : ∀ a b : Node, O.parent a = u → O.parent b = u →
      O.Internal a.val → O.Internal b.val → a = b) : Nonempty (O.OneInternalOneLeaf u) := by
  classical
  obtain ⟨a, ha, haI⟩ := hNonleaf
  obtain ⟨leaf, hLeafMem, hLeafNotSingleton⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a}) (t := O.children u) (by simp [hChildren])
  have hLeafNe : leaf ≠ a := by simpa using hLeafNotSingleton
  have hLeafParent := (O.mem_children u leaf).mp hLeafMem
  have hLeaf : ¬ O.Internal leaf.val := fun hInt => hLeafNe (hUnique leaf a hLeafParent ha hInt haI)
  have hSubset : {a, leaf} ⊆ O.children u := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact hw.elim (fun he => he.symm ▸ (O.mem_children u a).mpr ha)
      (fun he => he.symm ▸ hLeafMem)
  have hEq : {a, leaf} = O.children u := Finset.eq_of_subset_of_card_le hSubset
    (by rw [hChildren]; simp [hLeafNe.symm])
  refine ⟨⟨a, leaf, ha, hLeafParent, haI, hLeaf, ?_⟩⟩
  intro w hw
  have hMem := (O.mem_children u w).mpr hw
  rw [← hEq] at hMem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hMem

private noncomputable def remainingChartOfChildren
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (a b : Node) (ha : O.parent a = u.val.val) (hb : O.parent b = v.val.val)
    (haI : O.Internal a.val) (hbI : O.Internal b.val)
    (haFork : ¬ O.Fork a.val) (hbFork : ¬ O.Fork b.val) : O.RemainingSix :=
  let aVertex : O.BranchVertex u := ⟨a, O.child_branch_of (O.branchRoot u) ha⟩
  let bVertex : O.BranchVertex v := ⟨b, O.child_branch_of (O.branchRoot v) hb⟩
  let cSpec := O.select_child haI haFork
  let dSpec := O.select_child hbI hbFork
  let cVertex : O.BranchVertex u := ⟨cSpec.choose, O.child_branch_of aVertex cSpec.choose_spec.1⟩
  let dVertex : O.BranchVertex v := ⟨dSpec.choose, O.child_branch_of bVertex dSpec.choose_spec.1⟩
  ⟨u, v, hne, hBranches, aVertex, bVertex, cVertex, dVertex, ha, hb,
    cSpec.choose_spec.1, dSpec.choose_spec.1, cSpec.choose_spec.2, dSpec.choose_spec.2⟩

theorem exists_remainingSix_of_nonshallow [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    ∃ Q : O.RemainingSix, Q.left = u ∧ Q.right = v ∧ O.Internal Q.a.val.val ∧ O.Internal Q.b.val.val := by
  obtain ⟨a, ha, haI⟩ := O.exists_nonleaf_child_of_not_shallow hu huDeep
  obtain ⟨b, hb, hbI⟩ := O.exists_nonleaf_child_of_not_shallow hv hvDeep
  exact ⟨remainingChartOfChildren O u v hne hBranches a b ha hb haI hbI
    (hNoFork a (Or.inl ha)) (hNoFork b (Or.inr hb)), rfl, rfl, haI, hbI⟩

theorem exists_remaining_oneChild [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val)
    (hOnly : O.AtMostOneChild u.val.val ∨ O.AtMostOneChild v.val.val) :
    ∃ Q : O.RemainingSix, ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val := by
  rcases hOnly with huOnly | hvOnly
  · obtain ⟨Q, hLeft, _, _, _⟩ :=
      O.exists_remainingSix_of_nonshallow u v hne hBranches hu hv huDeep hvDeep hNoFork
    refine ⟨Q, fun w hw => huOnly w Q.a.val ?_ ?_⟩
    · change O.parent w = Q.left.val.val at hw
      rwa [hLeft] at hw
    · rw [← hLeft]
      exact Q.parent_a
  · obtain ⟨Q, hLeft, _, _, _⟩ := O.exists_remainingSix_of_nonshallow v u hne.symm
      (fun side => (hBranches side).symm) hv hu hvDeep huDeep (fun w hw => hNoFork w hw.symm)
    refine ⟨Q, fun w hw => hvOnly w Q.a.val ?_ ?_⟩
    · change O.parent w = Q.left.val.val at hw
      rwa [hLeft] at hw
    · rw [← hLeft]
      exact Q.parent_a

theorem exists_remaining_twoEach [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.OneInternalOneLeaf u.val.val) (hv : O.OneInternalOneLeaf v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    ∃ Q : O.RemainingSix, Nonempty Q.TwoEach := by
  let Q := remainingChartOfChildren O u v hne hBranches hu.internal hv.internal
    hu.internalParent hv.internalParent hu.internalIsInternal hv.internalIsInternal
    (hNoFork _ (Or.inl hu.internalParent)) (hNoFork _ (Or.inr hv.internalParent))
  obtain ⟨cInternal, hcParent, hcInternal⟩ :=
    O.exists_deeper_nonleaf_of_not_shallow huDeep hu.internal hu.internalParent hu.other_child_leaf
  obtain ⟨dInternal, hdParent, hdInternal⟩ :=
    O.exists_deeper_nonleaf_of_not_shallow hvDeep hv.internal hv.internalParent hv.other_child_leaf
  have hc : cInternal = Q.c.val := by
    by_contra hNe
    exact Q.otherAChildrenLeaves cInternal hcParent hNe hcInternal
  have hd : dInternal = Q.d.val := by
    by_contra hNe
    exact Q.otherBChildrenLeaves dInternal hdParent hNe hdInternal
  obtain ⟨firstC, hFirstC⟩ := hc ▸ hcInternal
  obtain ⟨firstD, hFirstD⟩ := hd ▸ hdInternal
  let extraU : O.BranchVertex Q.left := ⟨hu.leaf, O.child_branch_of Q.u hu.leafParent⟩
  let extraV : O.BranchVertex Q.right := ⟨hv.leaf, O.child_branch_of Q.v hv.leafParent⟩
  let firstCV : O.BranchVertex Q.left := ⟨firstC, O.child_branch_of Q.c hFirstC⟩
  let firstDV : O.BranchVertex Q.right := ⟨firstD, O.child_branch_of Q.d hFirstD⟩
  exact ⟨Q, ⟨⟨extraU, extraV, hu.leafParent, hv.leafParent,
    (fun he => hu.leaf_ne_internal (congrArg Subtype.val he)),
    (fun he => hv.leaf_ne_internal (congrArg Subtype.val he)),
    hu.leafIsLeaf, hv.leafIsLeaf, hu.allChildren, hv.allChildren,
    firstCV, firstDV, hFirstC, hFirstD⟩⟩⟩

/-- Once the two roots are nonshallow and their children do not fork, the
remaining alternatives are the two explicit charts or the strict pairing. -/
theorem remaining_or_strict_pairs [Finite W]
    (O : RootedOrientation H p) (u v : O.Branch) (hne : u ≠ v)
    (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : Node, (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    (∃ Q : O.RemainingSix, ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val) ∨
      (∃ Q : O.RemainingSix, Nonempty Q.TwoEach) ∨
      ∃ pair : Lax902677Proofs.ChildPairs (O.children u.val.val) (O.children v.val.val)
        (fun w => O.Internal w.val), pair.HasStrictWitness := by
  classical
  by_cases hSingleU : (O.children u.val.val).card ≤ 1
  · exact Or.inl (O.exists_remaining_oneChild u v hne hBranches hu hv huDeep hvDeep hNoFork
      (Or.inl ((O.atMostOneChild_iff_card _).mpr hSingleU)))
  by_cases hSingleV : (O.children v.val.val).card ≤ 1
  · exact Or.inl (O.exists_remaining_oneChild u v hne hBranches hu hv huDeep hvDeep hNoFork
      (Or.inr ((O.atMostOneChild_iff_card _).mpr hSingleV)))
  have huInternal := O.exists_nonleaf_child_of_not_shallow hu huDeep
  have hvInternal := O.exists_nonleaf_child_of_not_shallow hv hvDeep
  have huMember : ∃ w ∈ O.children u.val.val, O.Internal w.val := by
    simpa only [O.mem_children] using huInternal
  have hvMember : ∃ w ∈ O.children v.val.val, O.Internal w.val := by
    simpa only [O.mem_children] using hvInternal
  let leftChildren := O.children u.val.val
  let rightChildren := O.children v.val.val
  let internal (w : Node) := O.Internal w.val
  have hLeft : 2 ≤ leftChildren.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hSingleU)
  have hRight : 2 ≤ rightChildren.card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hSingleV)
  by_cases hStrict : 2 < leftChildren.card ∨ 2 < rightChildren.card ∨
      1 < (leftChildren.filter internal).card ∨ 1 < (rightChildren.filter internal).card
  · obtain ⟨pair, hPair⟩ :=
      Lax902677Proofs.exists_two_child_pairs leftChildren rightChildren internal hLeft hRight huMember hvMember
    exact Or.inr (Or.inr ⟨pair, hPair hStrict⟩)
  · have huSize : leftChildren.card = 2 :=
      Nat.le_antisymm (Nat.le_of_not_gt (fun h => hStrict (Or.inl h))) hLeft
    have hvSize : rightChildren.card = 2 :=
      Nat.le_antisymm (Nat.le_of_not_gt (fun h => hStrict (Or.inr (Or.inl h)))) hRight
    have huUnique : (leftChildren.filter internal).card ≤ 1 :=
      Nat.le_of_not_gt (fun h => hStrict (Or.inr (Or.inr (Or.inl h))))
    have hvUnique : (rightChildren.filter internal).card ≤ 1 :=
      Nat.le_of_not_gt (fun h => hStrict (Or.inr (Or.inr (Or.inr h))))
    obtain ⟨U⟩ := O.oneInternalOneLeaf_of_card u.val.val huSize huInternal
      (fun a b ha hb haI hbI =>
        Finset.card_le_one_iff.mp huUnique
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr ha, haI⟩)
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr hb, hbI⟩))
    obtain ⟨V⟩ := O.oneInternalOneLeaf_of_card v.val.val hvSize hvInternal
      (fun a b ha hb haI hbI =>
        Finset.card_le_one_iff.mp hvUnique
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr ha, haI⟩)
          (Finset.mem_filter.mpr ⟨(O.mem_children _ _).mpr hb, hbI⟩))
    exact Or.inr (Or.inl (O.exists_remaining_twoEach u v hne hBranches U V huDeep hvDeep hNoFork))

end Lax902677Proofs.RootedOrientation

end

/-! ## Strict Pair Partition -/

section

/-!
The six parent-closed regions for the strict opposite-parent pairing at p.
-/

namespace Lax902677Proofs.RootedOrientation

open Relation

variable {W : Type*} {H : SimpleGraph W} {p : W}
local notation "Node" => {v : W // v ≠ p}

structure StrictPairChart (O : RootedOrientation H p) [Finite W] (u v : O.Branch) where
  pair : Lax902677Proofs.ChildPairs (O.children u.val.val) (O.children v.val.val)
    (fun w => O.Internal w.val)
  rootsNe : u ≠ v
  branchesCover : ∀ s : O.Branch, s = u ∨ s = v

namespace StrictPairChart

variable {O : RootedOrientation H p} {u v : O.Branch}

inductive Block
  | leftForest | rightForest | leftFirst | rightFirst | leftSecond | rightSecond
  deriving DecidableEq

def ParentStep (O : RootedOrientation H p) (w a : Node) : Prop :=
  O.parent w = a.val

abbrev Below (O : RootedOrientation H p) (w a : Node) : Prop :=
  ReflTransGen (ParentStep O) w a

private theorem parentStep_unique : Relator.RightUnique (ParentStep O) := by
  intro w a b ha hb
  exact Subtype.ext ((show O.parent w = a.val from ha).symm.trans hb)

private theorem step_distance {w a : Node} (h : ParentStep O w a) :
    H.dist a.val p + 1 = H.dist w.val p := by
  have hw := O.parentDistance w
  rwa [show O.parent w = a.val from h] at hw

private theorem below_rank_le {w a : Node} (h : Below O w a) :
    H.dist a.val p ≤ H.dist w.val p := by
  induction h with
  | refl => exact le_rfl
  | tail _ hStep ih =>
    have h := step_distance hStep
    omega

private theorem below_rank_lt {w a : Node} (h : Below O w a) (hne : w ≠ a) :
    H.dist a.val p < H.dist w.val p := by
  rcases h.cases_tail with he | ⟨b, hb, hba⟩
  · exact (hne he.symm).elim
  · have hRank := below_rank_le hb
    have h := O.parentDistance b
    rw [show O.parent b = a.val from hba] at h
    omega

private theorem below_unique_at_rank {w a b : Node} (ha : Below O w a) (hb : Below O w b)
    (hRank : H.dist a.val p = H.dist b.val p) : a = b := by
  by_contra hne
  rcases ha.total_of_right_unique parentStep_unique hb with h | h
  · have ht := below_rank_lt h hne
    omega
  · have ht := below_rank_lt h (fun he => hne he.symm)
    omega

private theorem below_branch_root (O : RootedOrientation H p) {s : O.Branch}
    (w : O.BranchVertex s) : Below O w.val s.val :=
  ReflTransGen.lift (r := O.ChildOf (b := s)) (p := ParentStep O)
    (fun a : O.BranchVertex s => a.val) (fun _ _ h => h) _ _ (O.branch_descends_root w)

variable [Finite W]

def Immediate : Node → Prop :=
  fun a => O.parent a = u.val.val ∨ O.parent a = v.val.val

private theorem branch_vertices_ne (C : O.StrictPairChart u v) : u.val.val ≠ v.val.val :=
  fun he => C.rootsNe (Subtype.ext (Subtype.ext he))

private theorem left_right_ne (C : O.StrictPairChart u v) {a b : Node}
    (ha : O.parent a = u.val.val) (hb : O.parent b = v.val.val) : a ≠ b := by
  intro he
  exact C.branch_vertices_ne (ha.symm.trans ((congrArg O.parent he).trans hb))

theorem leftFirst_parent (C : O.StrictPairChart u v) : O.parent C.pair.leftFirst = u.val.val :=
  (O.mem_children _ _).mp C.pair.leftFirst_mem

theorem rightFirst_parent (C : O.StrictPairChart u v) : O.parent C.pair.rightFirst = v.val.val :=
  (O.mem_children _ _).mp C.pair.rightFirst_mem

theorem leftSecond_parent (C : O.StrictPairChart u v) : O.parent C.pair.leftSecond = u.val.val :=
  (O.mem_children _ _).mp C.pair.leftSecond_mem

theorem rightSecond_parent (C : O.StrictPairChart u v) : O.parent C.pair.rightSecond = v.val.val :=
  (O.mem_children _ _).mp C.pair.rightSecond_mem

omit [Finite W] in
private theorem immediate_rank {a : Node} (ha : Immediate (u := u) (v := v) a) :
    H.dist a.val p = 2 := by
  have h := O.parentDistance a
  rcases ha with hu | hv
  · rw [hu] at h
    have hRank := O.branchRoot_rank u
    rw [show H.dist u.val.val p = 1 from hRank] at h
    exact h.symm
  · rw [hv] at h
    have hRank := O.branchRoot_rank v
    rw [show H.dist v.val.val p = 1 from hRank] at h
    exact h.symm

def boundary (C : O.StrictPairChart u v) : Block → Node
  | .leftForest => u.val
  | .rightForest => v.val
  | .leftFirst => C.pair.leftFirst
  | .rightFirst => C.pair.rightFirst
  | .leftSecond => C.pair.leftSecond
  | .rightSecond => C.pair.rightSecond

noncomputable def blockOf (C : O.StrictPairChart u v) (w : Node) : Block := by
  classical
  exact if w = C.pair.leftFirst then .leftFirst
    else if w = C.pair.rightFirst then .rightFirst
    else if w = C.pair.leftSecond then .leftSecond
    else if w = C.pair.rightSecond then .rightSecond
    else if O.parent w = u.val.val then .leftForest else .rightForest

theorem blockOf_selected_leftFirst (C : O.StrictPairChart u v) :
    C.blockOf C.pair.leftFirst = .leftFirst := by
  classical
  simp [blockOf]

theorem blockOf_selected_rightFirst (C : O.StrictPairChart u v) :
    C.blockOf C.pair.rightFirst = .rightFirst := by
  classical
  simp [blockOf, (C.left_right_ne C.leftFirst_parent C.rightFirst_parent).symm]

theorem blockOf_selected_leftSecond (C : O.StrictPairChart u v) :
    C.blockOf C.pair.leftSecond = .leftSecond := by
  classical
  simp [blockOf, C.pair.left_distinct.symm, C.left_right_ne C.leftSecond_parent C.rightFirst_parent]

theorem blockOf_selected_rightSecond (C : O.StrictPairChart u v) :
    C.blockOf C.pair.rightSecond = .rightSecond := by
  classical
  simp [blockOf, (C.left_right_ne C.leftFirst_parent C.rightSecond_parent).symm,
    (C.left_right_ne C.leftSecond_parent C.rightSecond_parent).symm, C.pair.right_distinct.symm]

def fullRegion (C : O.StrictPairChart u v) (block : Block) : Set Node :=
  {w | ∃ a : Node, Immediate (u := u) (v := v) a ∧ C.blockOf a = block ∧ Below O w a}

def region (C : O.StrictPairChart u v) (block : Block) : Set Node :=
  {w | w ∈ C.fullRegion block ∧ w ≠ C.boundary block}

theorem disjoint_fullRegions (C : O.StrictPairChart u v) {i j : Block} (hne : i ≠ j) :
    Disjoint (C.fullRegion i) (C.fullRegion j) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨a, ha, hai, hwa⟩ ⟨b, hb, hbj, hwb⟩
  have he := below_unique_at_rank hwa hwb ((immediate_rank ha).trans (immediate_rank hb).symm)
  exact hne (hai.symm.trans (he ▸ hbj))

theorem disjoint_regions (C : O.StrictPairChart u v) {i j : Block} (hne : i ≠ j) :
    Disjoint (C.region i) (C.region j) :=
  (C.disjoint_fullRegions hne).mono (fun _ h => h.1) (fun _ h => h.1)

private theorem boundary_or_parent (C : O.StrictPairChart u v) {a : Node}
    (ha : Immediate (u := u) (v := v) a) :
    a = C.boundary (C.blockOf a) ∨ O.parent a = (C.boundary (C.blockOf a)).val := by
  classical
  unfold blockOf
  split_ifs with hL1 hR1 hL2 hR2 hLeft
  · exact Or.inl hL1
  · exact Or.inl hR1
  · exact Or.inl hL2
  · exact Or.inl hR2
  · exact Or.inr hLeft
  · exact Or.inr (ha.resolve_left hLeft)

theorem parent_closed (C : O.StrictPairChart u v) (block : Block) (w : C.region block) :
    O.parent w.val = (C.boundary block).val ∨ ∃ parent : C.region block, parent.val.val = O.parent w.val := by
  obtain ⟨⟨a, ha, haBlock, hBelow⟩, hNotBoundary⟩ := w.property
  rcases hBelow.cases_head with he | ⟨q, hStep, hqa⟩
  · have hs := C.boundary_or_parent ha
    rw [haBlock] at hs
    exact Or.inl (he.symm ▸ hs.resolve_left (fun hb => hNotBoundary (he.trans hb)))
  · by_cases he : q = C.boundary block
    · exact Or.inl ((show O.parent w.val = q.val from hStep).trans (congrArg Subtype.val he))
    · exact Or.inr ⟨⟨q, ⟨⟨a, ha, haBlock, hqa⟩, he⟩⟩, (show O.parent w.val = q.val from hStep).symm⟩

private theorem boundary_cases (C : O.StrictPairChart u v) (block : Block) :
    C.boundary block = u.val ∨ C.boundary block = v.val ∨ C.boundary block ∈ C.fullRegion block := by
  cases block
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, Or.inl C.leftFirst_parent, C.blockOf_selected_leftFirst, ReflTransGen.refl⟩)
  · exact Or.inr (Or.inr ⟨_, Or.inr C.rightFirst_parent, C.blockOf_selected_rightFirst, ReflTransGen.refl⟩)
  · exact Or.inr (Or.inr ⟨_, Or.inl C.leftSecond_parent, C.blockOf_selected_leftSecond, ReflTransGen.refl⟩)
  · exact Or.inr (Or.inr ⟨_, Or.inr C.rightSecond_parent, C.blockOf_selected_rightSecond, ReflTransGen.refl⟩)

private theorem root_not_fullRegion (C : O.StrictPairChart u v) (i : Block) (root : Node)
    (hr : H.dist root.val p = 1) : root ∉ C.fullRegion i := by
  rintro ⟨a, ha, _, hDown⟩
  have hLow := below_rank_le hDown
  have hA := immediate_rank ha
  omega

theorem boundary_not_region (C : O.StrictPairChart u v) (i j : Block) :
    C.boundary i ∉ C.region j := by
  intro h
  by_cases hij : i = j
  · subst j
    exact h.2 rfl
  · rcases C.boundary_cases i with hu | hv | hr
    · have hd : H.dist (C.boundary i).val p = 1 := hu.symm ▸ O.branchRoot_rank u
      exact C.root_not_fullRegion j _ hd h.1
    · have hd : H.dist (C.boundary i).val p = 1 := hv.symm ▸ O.branchRoot_rank v
      exact C.root_not_fullRegion j _ hd h.1
    · exact Set.disjoint_left.mp (C.disjoint_fullRegions hij) hr h.1

theorem boundary_injective (C : O.StrictPairChart u v) : Function.Injective C.boundary := by
  classical
  let decoder (a : Node) : Block :=
    if a = u.val then .leftForest else if a = v.val then .rightForest else C.blockOf a
  apply Function.LeftInverse.injective (g := decoder)
  intro i
  have hNeUV : u.val ≠ v.val := fun h => C.branch_vertices_ne (congrArg Subtype.val h)
  have selected (i : Block) (hImmediate : Immediate (u := u) (v := v) (C.boundary i))
      (hBlock : C.blockOf (C.boundary i) = i) : decoder (C.boundary i) = i := by
    have hRank := immediate_rank hImmediate
    have hU : C.boundary i ≠ u.val := by
      intro he
      rw [he] at hRank
      have hu : H.dist u.val.val p = 1 := O.branchRoot_rank u
      omega
    have hV : C.boundary i ≠ v.val := by
      intro he
      rw [he] at hRank
      have hv : H.dist v.val.val p = 1 := O.branchRoot_rank v
      omega
    simp [decoder, hU, hV, hBlock]
  cases i
  · simp [decoder, boundary]
  · simp [decoder, boundary, hNeUV.symm]
  · exact selected .leftFirst (Or.inl C.leftFirst_parent) C.blockOf_selected_leftFirst
  · exact selected .rightFirst (Or.inr C.rightFirst_parent) C.blockOf_selected_rightFirst
  · exact selected .leftSecond (Or.inl C.leftSecond_parent) C.blockOf_selected_leftSecond
  · exact selected .rightSecond (Or.inr C.rightSecond_parent) C.blockOf_selected_rightSecond

theorem vertex_cover (C : O.StrictPairChart u v) (w : Node) :
    ∃ block : Block, w = C.boundary block ∨ w ∈ C.region block := by
  classical
  have cover_of_child (a : Node) (ha : Immediate (u := u) (v := v) a) (hDown : Below O w a) :
      ∃ block : Block, w = C.boundary block ∨ w ∈ C.region block := by
    let block := C.blockOf a
    by_cases he : w = C.boundary block
    · exact ⟨block, Or.inl he⟩
    · exact ⟨block, Or.inr ⟨⟨a, ha, rfl, hDown⟩, he⟩⟩
  rcases C.branchesCover (O.branchOf w) with hu | hv
  · rcases (below_branch_root O (⟨w, hu⟩ : O.BranchVertex u)).cases_tail with he | ⟨a, hwa, hau⟩
    · exact ⟨.leftForest, Or.inl he.symm⟩
    · exact cover_of_child a (Or.inl hau) hwa
  · rcases (below_branch_root O (⟨w, hv⟩ : O.BranchVertex v)).cases_tail with he | ⟨a, hwa, hav⟩
    · exact ⟨.rightForest, Or.inl he.symm⟩
    · exact cover_of_child a (Or.inr hav) hwa

@[instance_reducible] noncomputable def regionFintype
    (C : O.StrictPairChart u v) (block : Block) : Fintype (C.region block) :=
  Fintype.ofFinite _

noncomputable def indexed (C : O.StrictPairChart u v) (block : Block) :
    O.IndexedForest ([C.boundary block].map Subtype.val) (C.region block)
      (@Fintype.card _ (C.regionFintype block)) := by
  let : Fintype (C.region block) := C.regionFintype block
  apply O.indexedForest
  intro w
  rcases C.parent_closed block w with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr h

noncomputable def order (C : O.StrictPairChart u v) (block : Block) : List Node :=
  List.ofFn (fun i => ((C.indexed block).vertex i).val)

noncomputable def ordered (C : O.StrictPairChart u v) (block : Block) :
    O.OrderedForest [C.boundary block] (C.order block) :=
  (C.indexed block).ordered

theorem order_mem (C : O.StrictPairChart u v) (block : Block) (w : Node) :
    w ∈ C.order block ↔ w ∈ C.region block := by
  rw [order, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((C.indexed block).vertex i).property
  · intro hw
    obtain ⟨i, hi⟩ := (C.indexed block).vertex.surjective ⟨w, hw⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem order_nodup (C : O.StrictPairChart u v) (block : Block) : (C.order block).Nodup := by
  rw [order, List.nodup_ofFn]
  intro a b hab
  exact (C.indexed block).vertex.injective (Subtype.ext hab)

theorem order_disjoint (C : O.StrictPairChart u v) {i j : Block} (hne : i ≠ j) :
    (C.order i).Disjoint (C.order j) := by
  apply List.disjoint_left.mpr
  intro a ha hb
  exact Set.disjoint_left.mp (C.disjoint_regions hne)
    ((C.order_mem i a).mp ha) ((C.order_mem j a).mp hb)

def blocks : List Block :=
  [.leftForest, .rightForest, .leftFirst, .rightFirst, .leftSecond, .rightSecond]

@[simp] theorem mem_blocks (b : Block) : b ∈ blocks := by
  cases b <;> simp [blocks]

theorem blocks_nodup : blocks.Nodup := by decide

noncomputable def vertices (C : O.StrictPairChart u v) : List Node :=
  blocks.map C.boundary ++ (blocks.map C.order).flatten

theorem vertices_mem (C : O.StrictPairChart u v) (w : Node) : w ∈ C.vertices := by
  rw [vertices, List.mem_append]
  obtain ⟨i, hi | hi⟩ := C.vertex_cover w
  · exact Or.inl (List.mem_map.mpr ⟨i, mem_blocks i, hi.symm⟩)
  · exact Or.inr (List.mem_flatten.mpr ⟨C.order i, List.mem_map_of_mem (mem_blocks i),
      (C.order_mem i w).mpr hi⟩)

theorem vertices_nodup (C : O.StrictPairChart u v) : C.vertices.Nodup := by
  refine (blocks_nodup.map C.boundary_injective).append ?_ ?_
  · rw [List.nodup_flatten]
    refine ⟨?_, (List.pairwise_map.mpr (blocks_nodup.imp (fun h => C.order_disjoint h)))⟩
    intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact C.order_nodup i
  · apply List.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
    exact C.boundary_not_region i j ((C.order_mem j _).mp hm)

private theorem block_owner_of_selected (C : O.StrictPairChart u v) {a : Node} {block : Block}
    (h : C.blockOf a = block) (hLeft : block ≠ .leftForest) (hRight : block ≠ .rightForest) :
    a = C.boundary block := by
  classical
  unfold blockOf at h
  split_ifs at h with he₁ he₂ he₃ he₄ he₅
  · rw [← h]
    exact he₁
  · rw [← h]
    exact he₂
  · rw [← h]
    exact he₃
  · rw [← h]
    exact he₄
  · exact (hLeft h.symm).elim
  · exact (hRight h.symm).elim

private theorem selected_anchor (C : O.StrictPairChart u v) (block : Block)
    (hLeft : block ≠ .leftForest) (hRight : block ≠ .rightForest) :
    Immediate (u := u) (v := v) (C.boundary block) ∧ C.blockOf (C.boundary block) = block := by
  cases block
  · exact (hLeft rfl).elim
  · exact (hRight rfl).elim
  · exact ⟨Or.inl C.leftFirst_parent, C.blockOf_selected_leftFirst⟩
  · exact ⟨Or.inr C.rightFirst_parent, C.blockOf_selected_rightFirst⟩
  · exact ⟨Or.inl C.leftSecond_parent, C.blockOf_selected_leftSecond⟩
  · exact ⟨Or.inr C.rightSecond_parent, C.blockOf_selected_rightSecond⟩

/-- A selected block is exactly the proper descendants of its prescribed centre. -/
theorem mem_selected_region (C : O.StrictPairChart u v) {block : Block}
    (hLeft : block ≠ .leftForest) (hRight : block ≠ .rightForest) (w : Node) :
    w ∈ C.region block ↔ Below O w (C.boundary block) ∧ w ≠ C.boundary block := by
  constructor
  · rintro ⟨⟨a, _, hb, hw⟩, hne⟩
    exact ⟨C.block_owner_of_selected hb hLeft hRight ▸ hw, hne⟩
  · rintro ⟨hw, hne⟩
    have ⟨ha, hb⟩ := C.selected_anchor block hLeft hRight
    exact ⟨⟨C.boundary block, ha, hb, hw⟩, hne⟩

private theorem selected_order_nonempty (C : O.StrictPairChart u v) {block : Block}
    (hLeft : block ≠ .leftForest) (hRight : block ≠ .rightForest)
    (hInt : O.Internal (C.boundary block).val) : C.order block ≠ [] := by
  obtain ⟨a, ha⟩ := hInt
  have hChild : ParentStep O a (C.boundary block) := ha
  have hne : a ≠ C.boundary block := by
    have hRank := step_distance hChild
    intro he
    rw [he] at hRank
    omega
  have hIn := (C.order_mem block a).mpr
    ((C.mem_selected_region hLeft hRight a).mpr ⟨ReflTransGen.single hChild, hne⟩)
  intro he
  rw [he] at hIn
  exact List.not_mem_nil hIn

theorem first_group_nonempty (C : O.StrictPairChart u v) :
    C.order .leftFirst ≠ [] ∨ C.order .rightFirst ≠ [] :=
  C.pair.first_nontrivial.elim
    (fun h => Or.inl (C.selected_order_nonempty (by decide) (by decide) h))
    (fun h => Or.inr (C.selected_order_nonempty (by decide) (by decide) h))

theorem second_group_nonempty (C : O.StrictPairChart u v) :
    C.order .leftSecond ≠ [] ∨ C.order .rightSecond ≠ [] :=
  C.pair.second_nontrivial.elim
    (fun h => Or.inl (C.selected_order_nonempty (by decide) (by decide) h))
    (fun h => Or.inr (C.selected_order_nonempty (by decide) (by decide) h))

theorem spare_left_mem (C : O.StrictPairChart u v) {a : Node} (hParent : O.parent a = u.val.val)
    (hFirst : a ≠ C.pair.leftFirst) (hSecond : a ≠ C.pair.leftSecond) : a ∈ C.region .leftForest := by
  classical
  have hBlock : C.blockOf a = .leftForest := by
    simp [blockOf, hFirst, hSecond, hParent, C.left_right_ne hParent C.rightFirst_parent,
      C.left_right_ne hParent C.rightSecond_parent]
  have hRank := immediate_rank (u := u) (v := v) (Or.inl hParent)
  refine ⟨⟨a, Or.inl hParent, hBlock, ReflTransGen.refl⟩, fun he => ?_⟩
  change a = u.val at he
  rw [he] at hRank
  have hu : H.dist u.val.val p = 1 := O.branchRoot_rank u
  omega

theorem spare_right_mem (C : O.StrictPairChart u v) {a : Node} (hParent : O.parent a = v.val.val)
    (hFirst : a ≠ C.pair.rightFirst) (hSecond : a ≠ C.pair.rightSecond) : a ∈ C.region .rightForest := by
  classical
  have hBlock : C.blockOf a = .rightForest := by
    have hLeft : O.parent a ≠ u.val.val := fun he => C.branch_vertices_ne (he.symm.trans hParent)
    simp [blockOf, hFirst, hSecond, hLeft, (C.left_right_ne C.leftFirst_parent hParent).symm,
      (C.left_right_ne C.leftSecond_parent hParent).symm]
  have hRank := immediate_rank (u := u) (v := v) (Or.inr hParent)
  refine ⟨⟨a, Or.inr hParent, hBlock, ReflTransGen.refl⟩, fun he => ?_⟩
  change a = v.val at he
  rw [he] at hRank
  have hv : H.dist v.val.val p = 1 := O.branchRoot_rank v
  omega

theorem strict_orders (C : O.StrictPairChart u v) (hStrict : C.pair.HasStrictWitness) :
    (C.order .leftFirst ≠ [] ∧ C.order .rightFirst ≠ []) ∨
      (C.order .leftSecond ≠ [] ∧ C.order .rightSecond ≠ []) ∨
      C.order .leftForest ≠ [] ∨ C.order .rightForest ≠ [] := by
  rcases hStrict with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨a, ha, ha₁, ha₂⟩ | ⟨a, ha, ha₁, ha₂⟩
  · exact Or.inl ⟨C.selected_order_nonempty (by decide) (by decide) hl,
      C.selected_order_nonempty (by decide) (by decide) hr⟩
  · exact Or.inr (Or.inl ⟨C.selected_order_nonempty (by decide) (by decide) hl,
      C.selected_order_nonempty (by decide) (by decide) hr⟩)
  · refine Or.inr (Or.inr (Or.inl (fun hEmpty => ?_)))
    have hMem := (C.order_mem .leftForest a).mpr (C.spare_left_mem ((O.mem_children _ _).mp ha) ha₁ ha₂)
    rw [hEmpty] at hMem
    exact List.not_mem_nil hMem
  · refine Or.inr (Or.inr (Or.inr (fun hEmpty => ?_)))
    have hMem := (C.order_mem .rightForest a).mpr (C.spare_right_mem ((O.mem_children _ _).mp ha) ha₁ ha₂)
    rw [hEmpty] at hMem
    exact List.not_mem_nil hMem

end StrictPairChart

end Lax902677Proofs.RootedOrientation

end

/-! ## Strict Pair Graph -/

section

/-!
Use the strict opposite-parent pairing to repeat zero at the neighbour of the
original root leaf.
-/

namespace Lax902677Proofs.RootedOrientation.StrictPairChart

open TwoRootedChains

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W}
  {O : RootedOrientation H p} {u v : O.Branch}

noncomputable def chainTree (C : O.StrictPairChart u v) (block : Block) : O.ChainTree :=
  ⟨C.boundary block, C.order block, C.ordered block⟩

noncomputable def firstGroup (C : O.StrictPairChart u v) : O.ChainGroup where
  first := C.chainTree .leftFirst
  second := some (C.chainTree .rightFirst)
  nontrivial := by
    intro he
    obtain ⟨hLeft, hRight⟩ := List.append_eq_nil_iff.mp he
    exact C.first_group_nonempty.elim (fun h => h hLeft) (fun h => h hRight)

noncomputable def secondGroup (C : O.StrictPairChart u v) : O.ChainGroup where
  first := C.chainTree .rightSecond
  second := some (C.chainTree .leftSecond)
  nontrivial := by
    intro he
    obtain ⟨hRight, hLeft⟩ := List.append_eq_nil_iff.mp he
    exact C.second_group_nonempty.elim (fun h => h hLeft) (fun h => h hRight)

noncomputable def signedForest (C : O.StrictPairChart u v) (block : Block) : O.SignedForest where
  seeds := [(C.boundary block).val]
  order := C.order block
  parentOrder := (C.ordered block).asBoundary
  multiples := [1]
  length_eq := rfl
  positive := by simp

noncomputable def graph (C : O.StrictPairChart u v) (hStrict : C.pair.HasStrictWitness) : O.TwoChainGraph where
  e := C.signedForest .rightForest
  f := C.signedForest .leftForest
  first := C.firstGroup
  second := C.secondGroup
  strict := by
    rcases C.strict_orders hStrict with ⟨hLeft, hRight⟩ | ⟨hLeft, hRight⟩ | hLeft | hRight
    · exact Or.inr (Or.inr (Or.inl ⟨hLeft, hRight⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hRight, hLeft⟩))
    · exact Or.inr (Or.inl hLeft)
    · exact Or.inl hRight

def old (_ : O.StrictPairChart u v) : List {x : W // x ≠ p} := [u.val, v.val]

theorem graph_order_perm (C : O.StrictPairChart u v) (hStrict : C.pair.HasStrictWitness) :
    (C.old ++ (C.graph hStrict).order).Perm C.vertices := by
  let part : ℕ → List {x : W // x ≠ p}
    | 0 => [u.val]
    | 1 => [v.val]
    | 2 => [C.pair.leftFirst]
    | 3 => [C.pair.rightFirst]
    | 4 => [C.pair.leftSecond]
    | 5 => [C.pair.rightSecond]
    | 6 => C.order .leftForest
    | 7 => C.order .rightForest
    | 8 => C.order .leftFirst
    | 9 => C.order .rightFirst
    | 10 => C.order .leftSecond
    | _ => C.order .rightSecond
  have h : ([0, 1, 2, 3, 5, 4, 7, 8, 9, 6, 11, 10] : List ℕ).Perm
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  simpa [part, old, graph, TwoChainGraph.order, firstGroup, secondGroup, ChainGroup.roots,
    ChainGroup.proper, chainTree, signedForest, vertices, blocks, boundary, List.append_assoc] using
      (h.map part).flatten

end Lax902677Proofs.RootedOrientation.StrictPairChart

namespace Lax902677Proofs

open RootedOrientation TwoRootedChains

/-- A strict pairing on the two surviving branches gives a rooted integer
labelling with a second zero at the neighbour p of the root leaf. -/
theorem rootedInteger_of_strict_pairs_at_p {V : Type} [Finite V] {G : SimpleGraph V}
    (hTree : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch)
    (C : O.StrictPairChart u v) (hStrict : C.pair.HasStrictWitness) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let S := C.graph hStrict
  let r := belowLeafRoot hLeaf
  let value (w : {x : V // x ≠ g}) : ℤ :=
    if w = u.val.val then 1 else if w = v.val.val then -1 else 0
  have huv : u.val.val ≠ v.val.val := fun he => C.rootsNe (Subtype.ext (Subtype.ext he))
  have hRoot : value r = 0 := by
    simp [value, r, u.val.property.symm, v.val.property.symm]
  have hU : value u.val.val = 1 := by simp [value]
  have hV : value v.val.val = -1 := by simp [value, huv.symm]
  have hOldCover (w) : w ∈ C.old ++ S.order :=
    (C.graph_order_perm hStrict).mem_iff.mpr (C.vertices_mem w)
  have hOldDistinct : (C.old ++ S.order).Nodup :=
    (C.graph_order_perm hStrict).nodup_iff.mpr C.vertices_nodup
  have hInitialDistinct : (value r :: C.old.map (value ∘ Subtype.val)).Nodup := by
    simp only [StrictPairChart.old, List.map_cons, Function.comp_def, List.map_nil, hRoot, hU, hV]
    decide
  have hOldColours : (value r :: C.old.map (fun w => value w.val + value (O.parent w))).Perm
      (value r :: C.old.map (value ∘ Subtype.val)) := by
    simp only [StrictPairChart.old, List.map_cons, List.map_nil, Function.comp_def,
      show O.parent u.val = r from u.property, show O.parent v.val = r from v.property, hRoot, add_zero]
    exact List.Perm.refl _
  have hOldParents : ∀ w ∈ C.old ++ S.first.roots ++ S.second.roots,
      O.parent w = r ∨ ∃ q ∈ C.old, q.val = O.parent w := by
    intro w hw
    have hw' : w ∈ [u.val, v.val, C.pair.leftFirst, C.pair.rightFirst, C.pair.rightSecond,
        C.pair.leftSecond] := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl u.property
    · exact Or.inl v.property
    · exact Or.inr ⟨u.val, List.mem_cons_self, C.leftFirst_parent.symm⟩
    · exact Or.inr ⟨v.val, by simp [StrictPairChart.old], C.rightFirst_parent.symm⟩
    · exact Or.inr ⟨v.val, by simp [StrictPairChart.old], C.rightSecond_parent.symm⟩
    · exact Or.inr ⟨u.val, List.mem_cons_self, C.leftSecond_parent.symm⟩
  have hFixedSeeds : ∀ w ∈ S.e.seeds ++ S.f.seeds, w = r ∨ ∃ q ∈ C.old, q.val = w := by
    intro w hw
    have h : w = v.val.val ∨ w = u.val.val := by simpa [S, StrictPairChart.graph,
      StrictPairChart.signedForest, StrictPairChart.boundary] using hw
    rcases h with rfl | rfl
    · exact Or.inr ⟨v.val, by simp [StrictPairChart.old], rfl⟩
    · exact Or.inr ⟨u.val, List.mem_cons_self, rfl⟩
  have hE : S.e.seeds.map value = S.e.multiples.map (fun m => -(m : ℤ)) := by
    change [value v.val.val] = [-1]
    rw [hV]
  have hF : S.f.seeds.map value = S.f.multiples.map (fun m => (m : ℤ)) := by
    change [value u.val.val] = [1]
    rw [hU]
  have hFirst : S.first.roots.map (value ∘ O.parent) = S.first.plan.rootShifts true := by
    change [value (O.parent C.pair.leftFirst), value (O.parent C.pair.rightFirst)] = [1, -1]
    rw [C.leftFirst_parent, C.rightFirst_parent, hU, hV]
  have hSecond : S.second.roots.map (value ∘ O.parent) = S.second.plan.rootShifts false := by
    change [value (O.parent C.pair.rightSecond), value (O.parent C.pair.leftSecond)] = [-1, 1]
    rw [C.rightSecond_parent, C.leftSecond_parent, hV, hU]
  obtain ⟨label, hLabel, hZeros⟩ := rootedInteger_of_graph_two_chains hTree hLeaf O S C.old value
    hOldCover hOldDistinct hInitialDistinct hOldColours hOldParents hFixedSeeds hE hF hFirst hSecond
  exact ⟨label, hLabel, hZeros r (Or.inl rfl) hRoot⟩

end Lax902677Proofs

end
