import Lax902677Proofs.DeepestForkPartition

/-! ## Remaining Partition -/

section

/-!
The six distinguished vertices and the remaining vertex sets in the final
rooted configurations.
-/

namespace Lax902677Proofs.RootedOrientation

variable {V : Type*} {G : SimpleGraph V} {p : V}

structure RemainingSix (O : RootedOrientation G p) where
  left : O.Branch
  right : O.Branch
  branchesNe : left ≠ right
  branchesCover : ∀ s : O.Branch, s = left ∨ s = right
  a : O.BranchVertex left
  b : O.BranchVertex right
  c : O.BranchVertex left
  d : O.BranchVertex right
  aChild : O.ChildOf a (O.branchRoot left)
  bChild : O.ChildOf b (O.branchRoot right)
  cChild : O.ChildOf c a
  dChild : O.ChildOf d b
  otherAChildrenLeaves : ∀ w : {v : V // v ≠ p},
    O.parent w = a.val.val → w ≠ c.val → ¬ O.Internal w.val
  otherBChildrenLeaves : ∀ w : {v : V // v ≠ p},
    O.parent w = b.val.val → w ≠ d.val → ¬ O.Internal w.val

namespace RemainingSix

variable {O : RootedOrientation G p}
local notation "Node" => {v : V // v ≠ p}

def u (Q : O.RemainingSix) : O.BranchVertex Q.left := O.branchRoot Q.left

def v (Q : O.RemainingSix) : O.BranchVertex Q.right := O.branchRoot Q.right

theorem parent_u (Q : O.RemainingSix) : O.parent Q.u.val = p := Q.left.property

theorem parent_v (Q : O.RemainingSix) : O.parent Q.v.val = p := Q.right.property

theorem parent_a (Q : O.RemainingSix) : O.parent Q.a.val = Q.u.val.val := Q.aChild

theorem parent_b (Q : O.RemainingSix) : O.parent Q.b.val = Q.v.val.val := Q.bChild

theorem parent_c (Q : O.RemainingSix) : O.parent Q.c.val = Q.a.val.val := Q.cChild

theorem parent_d (Q : O.RemainingSix) : O.parent Q.d.val = Q.b.val.val := Q.dChild

theorem opposite_ne (Q : O.RemainingSix) (l : O.BranchVertex Q.left) (r : O.BranchVertex Q.right) :
    l.val ≠ r.val := by
  intro h
  exact Q.branchesNe (l.property.symm.trans ((congrArg O.branchOf h).trans r.property))

private theorem child_ne (O : RootedOrientation G p) (x y : Node)
    (h : O.parent x = y.val) : x ≠ y := by
  intro he
  have hr := O.parentDistance x
  rw [he, show O.parent y = y.val from he ▸ h] at hr
  omega

private theorem grandchild_ne (O : RootedOrientation G p) (x y z : Node)
    (hxy : O.parent x = y.val) (hyz : O.parent y = z.val) : x ≠ z := by
  have hx := O.parentDistance x
  have hy := O.parentDistance y
  rw [hxy] at hx
  rw [hyz] at hy
  intro he
  rw [he] at hx
  omega

theorem only_root_children (Q : O.RemainingSix) (w : Node) (hw : O.parent w = p) :
    w = Q.u.val ∨ w = Q.v.val := by
  rcases Q.branchesCover ⟨w, hw⟩ with hl | hr
  · exact Or.inl (congrArg Subtype.val hl)
  · exact Or.inr (congrArg Subtype.val hr)

def special (Q : O.RemainingSix) : List Node :=
  [Q.u.val, Q.a.val, Q.b.val, Q.v.val, Q.c.val, Q.d.val]

def seeds (Q : O.RemainingSix) : List Node := [Q.v.val, Q.d.val, Q.c.val]

def ALeaf (Q : O.RemainingSix) (w : Node) : Prop :=
  O.parent w = Q.a.val.val ∧ w ≠ Q.c.val

def BLeaf (Q : O.RemainingSix) (w : Node) : Prop :=
  O.parent w = Q.b.val.val ∧ w ≠ Q.d.val

def Older (Q : O.RemainingSix) (w : Node) : Prop :=
  w ∉ Q.special ∧ ¬ Q.ALeaf w ∧ ¬ Q.BLeaf w

theorem special_mem (Q : O.RemainingSix) (w : Node) :
    w ∈ Q.special ↔ w = Q.u.val ∨ w = Q.a.val ∨ w = Q.b.val ∨
      w = Q.v.val ∨ w = Q.c.val ∨ w = Q.d.val := by
  simp [special]

theorem special_nodup (Q : O.RemainingSix) : Q.special.Nodup := by
  have hau := child_ne O _ _ Q.parent_a
  have hca := child_ne O _ _ Q.parent_c
  have hcu := grandchild_ne O _ _ _ Q.parent_c Q.parent_a
  have hbv := child_ne O _ _ Q.parent_b
  have hdb := child_ne O _ _ Q.parent_d
  have hdv := grandchild_ne O _ _ _ Q.parent_d Q.parent_b
  simp [special, List.nodup_cons, Ne.symm hau, Ne.symm hca, Ne.symm hcu, hbv, Ne.symm hdb,
    Ne.symm hdv, Q.opposite_ne, fun r l => (Q.opposite_ne l r).symm]

theorem aleaf_not_bleaf (Q : O.RemainingSix) {w : Node} (ha : Q.ALeaf w) (hb : Q.BLeaf w) : False :=
  Q.opposite_ne Q.a Q.b (Subtype.ext (ha.1.symm.trans hb.1))

theorem aleaf_not_special (Q : O.RemainingSix) {w : Node} (hw : Q.ALeaf w) :
    w ∉ Q.special := by
  intro hm
  rcases (Q.special_mem w).mp hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q.a.val.property (hw.1.symm.trans Q.parent_u)
  · exact child_ne O _ _ hw.1 rfl
  · exact Q.opposite_ne Q.a Q.v (Subtype.ext (hw.1.symm.trans Q.parent_b))
  · exact Q.a.val.property (hw.1.symm.trans Q.parent_v)
  · exact hw.2 rfl
  · exact Q.opposite_ne Q.a Q.b (Subtype.ext (hw.1.symm.trans Q.parent_d))

theorem bleaf_not_special (Q : O.RemainingSix) {w : Node} (hw : Q.BLeaf w) :
    w ∉ Q.special := by
  intro hm
  rcases (Q.special_mem w).mp hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Q.b.val.property (hw.1.symm.trans Q.parent_u)
  · exact Q.opposite_ne Q.u Q.b (Subtype.ext (Q.parent_a.symm.trans hw.1))
  · exact child_ne O _ _ hw.1 rfl
  · exact Q.b.val.property (hw.1.symm.trans Q.parent_v)
  · exact Q.opposite_ne Q.a Q.b (Subtype.ext (Q.parent_c.symm.trans hw.1))
  · exact hw.2 rfl

theorem older_parent_of_parent_ne_u (Q : O.RemainingSix) (w : Node)
    (hw : Q.Older w) (hNotU : O.parent w ≠ Q.u.val.val) :
    ∃ parent : Node, O.parent w = parent.val ∧ (parent ∈ Q.seeds ∨ Q.Older parent) := by
  classical
  have hRoot : O.parent w ≠ p := by
    intro hp
    rcases Q.only_root_children w hp with he | he
    · exact hw.1 ((Q.special_mem w).mpr (Or.inl he))
    · exact hw.1 ((Q.special_mem w).mpr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
  let parent : Node := ⟨O.parent w, hRoot⟩
  refine ⟨parent, rfl, ?_⟩
  by_cases hSeeds : parent ∈ Q.seeds
  · exact Or.inl hSeeds
  · right
    refine ⟨?_, ?_, ?_⟩
    · intro hSpecial
      rcases (Q.special_mem parent).mp hSpecial with hu | ha | hb | hv | hc | hd
      · exact hNotU (congrArg Subtype.val hu)
      · have hParent : O.parent w = Q.a.val.val := congrArg Subtype.val ha
        have hc : w ≠ Q.c.val := fun he => hw.1 ((Q.special_mem w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))
        exact hw.2.1 ⟨hParent, hc⟩
      · have hParent : O.parent w = Q.b.val.val := congrArg Subtype.val hb
        have hd : w ≠ Q.d.val := fun he => hw.1 ((Q.special_mem w).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he))))))
        exact hw.2.2 ⟨hParent, hd⟩
      · exact hSeeds (by simp [seeds, hv])
      · exact hSeeds (by simp [seeds, hc])
      · exact hSeeds (by simp [seeds, hd])
    · intro hLeaf
      exact Q.otherAChildrenLeaves parent hLeaf.1 hLeaf.2 ⟨w, rfl⟩
    · intro hLeaf
      exact Q.otherBChildrenLeaves parent hLeaf.1 hLeaf.2 ⟨w, rfl⟩

theorem older_parent_one_child (Q : O.RemainingSix)
    (hOnly : ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val)
    (w : Node) (hw : Q.Older w) :
    ∃ parent : Node, O.parent w = parent.val ∧ (parent ∈ Q.seeds ∨ Q.Older parent) :=
  Q.older_parent_of_parent_ne_u w hw
    (fun h => hw.1 ((Q.special_mem w).mpr (Or.inr (Or.inl (hOnly w h)))))

noncomputable def aLeaves (Q : O.RemainingSix) [Finite V] : List Node := by
  classical
  let : Fintype Node := Fintype.ofFinite _
  exact (Finset.univ.filter Q.ALeaf).toList

noncomputable def bLeaves (Q : O.RemainingSix) [Finite V] : List Node := by
  classical
  let : Fintype Node := Fintype.ofFinite _
  exact (Finset.univ.filter Q.BLeaf).toList

theorem aLeaves_mem (Q : O.RemainingSix) [Finite V] (w : Node) : w ∈ Q.aLeaves ↔ Q.ALeaf w := by
  classical
  simp [aLeaves]

theorem bLeaves_mem (Q : O.RemainingSix) [Finite V] (w : Node) : w ∈ Q.bLeaves ↔ Q.BLeaf w := by
  classical
  simp [bLeaves]

theorem aLeaves_nodup (Q : O.RemainingSix) [Finite V] : Q.aLeaves.Nodup := by
  classical
  exact Finset.nodup_toList _

theorem bLeaves_nodup (Q : O.RemainingSix) [Finite V] : Q.bLeaves.Nodup := by
  classical
  exact Finset.nodup_toList _

@[instance_reducible] noncomputable def olderFintype (Q : O.RemainingSix) [Finite V] :
    Fintype {w : Node // Q.Older w} :=
  Fintype.ofFinite _

noncomputable def olderIndex (Q : O.RemainingSix) [Finite V] :
    Fin (@Fintype.card _ Q.olderFintype) ≃ {w : Node // Q.Older w} :=
  @increasingEnumeration _ Q.olderFintype (fun w => G.dist w.val.val p)

/-- The vertices processed before closing the branch labels, ordered by depth. -/
noncomputable def older (Q : O.RemainingSix) [Finite V] : List Node :=
  List.ofFn (fun i => (Q.olderIndex i).val)

theorem older_mem (Q : O.RemainingSix) [Finite V] (w : Node) :
    w ∈ Q.older ↔ Q.Older w := by
  rw [older, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (Q.olderIndex i).property
  · intro hw
    obtain ⟨i, hi⟩ := Q.olderIndex.surjective ⟨w, hw⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem older_nodup (Q : O.RemainingSix) [Finite V] : Q.older.Nodup := by
  rw [older, List.nodup_ofFn]
  intro i j hij
  exact Q.olderIndex.injective (Subtype.ext hij)

theorem older_depth_order (Q : O.RemainingSix) [Finite V] :
    Q.older.Pairwise (fun u v => G.dist u.val p ≤ G.dist v.val p) := by
  rw [older, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact @increasingEnumeration_monotone _ Q.olderFintype
    (fun w => G.dist w.val.val p) _ _ (Nat.le_of_lt hij)

theorem parent_index_of_depth_order {seeds order : List Node}
    (hDepth : order.Pairwise (fun u v => G.dist u.val p ≤ G.dist v.val p))
    (hParent : ∀ w ∈ order, ∃ parent : Node, O.parent w = parent.val ∧
      (parent ∈ seeds ∨ parent ∈ order))
    (i : Fin order.length) :
    ∃ j : Fin (seeds ++ order).length, j.val < seeds.length + i.val ∧
      O.parent (order.get i) = ((seeds ++ order).get j).val := by
  obtain ⟨parent, hp, hpSeed | hpOrder⟩ := hParent _ (List.get_mem order i)
  · obtain ⟨j, hj, hAt⟩ := List.getElem_of_mem hpSeed
    refine ⟨⟨j, by rw [List.length_append]; omega⟩, ?_, ?_⟩
    · change j < seeds.length + i.val
      omega
    have hAtAll := (List.getElem_append_left' hj order).symm.trans hAt
    exact hp.trans (congrArg Subtype.val hAtAll).symm
  · obtain ⟨j, hj, hAt⟩ := List.getElem_of_mem hpOrder
    have hDistance := O.parentDistance (order.get i)
    rw [hp] at hDistance
    have hjEarlier : j < i.val := by
      by_contra hn
      rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with hij | he
      · have hSorted := (List.pairwise_iff_getElem.mp hDepth) _ _ i.isLt hj hij
        rw [hAt] at hSorted
        change G.dist (order.get i).val p ≤ G.dist parent.val p at hSorted
        omega
      · have hiAt : order.get i = parent := by
          simpa only [List.get_eq_getElem, he] using hAt
        rw [hiAt] at hDistance
        omega
    refine ⟨⟨j + seeds.length, by rw [List.length_append]; omega⟩, ?_, ?_⟩
    · change j + seeds.length < seeds.length + i.val
      omega
    have hAtAll := (List.getElem_append_right' seeds hj).symm.trans hAt
    exact hp.trans (congrArg Subtype.val hAtAll).symm

theorem older_parent_index_one_child (Q : O.RemainingSix) [Finite V]
    (hOnly : ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val)
    (i : Fin Q.older.length) :
    ∃ j : Fin (Q.seeds ++ Q.older).length, j.val < Q.seeds.length + i.val ∧
      O.parent (Q.older.get i) = ((Q.seeds ++ Q.older).get j).val := by
  apply parent_index_of_depth_order Q.older_depth_order _ i
  intro w hw
  obtain ⟨parent, hp, hs | ho⟩ := Q.older_parent_one_child hOnly w ((Q.older_mem _).mp hw)
  · exact ⟨parent, hp, Or.inl hs⟩
  · exact ⟨parent, hp, Or.inr ((Q.older_mem _).mpr ho)⟩

noncomputable def vertices (Q : O.RemainingSix) [Finite V] : List Node :=
  Q.special ++ (Q.older ++ (Q.aLeaves ++ Q.bLeaves))

theorem vertices_mem (Q : O.RemainingSix) [Finite V] (w : Node) : w ∈ Q.vertices := by
  classical
  simp only [vertices, List.mem_append, older_mem, aLeaves_mem, bLeaves_mem, Older]
  tauto

theorem vertices_nodup (Q : O.RemainingSix) [Finite V] : Q.vertices.Nodup := by
  refine Q.special_nodup.append
    (Q.older_nodup.append (Q.aLeaves_nodup.append Q.bLeaves_nodup ?_) ?_) ?_
  · apply List.disjoint_left.mpr
    intro w ha hb
    exact Q.aleaf_not_bleaf ((Q.aLeaves_mem w).mp ha) ((Q.bLeaves_mem w).mp hb)
  · apply List.disjoint_left.mpr
    intro w hOlder hLeaf
    have hw := (Q.older_mem w).mp hOlder
    rcases List.mem_append.mp hLeaf with ha | hb
    · exact hw.2.1 ((Q.aLeaves_mem w).mp ha)
    · exact hw.2.2 ((Q.bLeaves_mem w).mp hb)
  · apply List.disjoint_left.mpr
    intro w hSpecial hOther
    rcases List.mem_append.mp hOther with hOlder | hLeaf
    · exact ((Q.older_mem w).mp hOlder).1 hSpecial
    · rcases List.mem_append.mp hLeaf with ha | hb
      · exact Q.aleaf_not_special ((Q.aLeaves_mem w).mp ha) hSpecial
      · exact Q.bleaf_not_special ((Q.bLeaves_mem w).mp hb) hSpecial

end RemainingSix

end Lax902677Proofs.RootedOrientation

end

/-! ## Remaining Two Partition -/

section

/-!
The spare leaves and the ordered descendant forest when both distinguished
branches have exactly two children.
-/

namespace Lax902677Proofs.RootedOrientation.RemainingSix

variable {V : Type*} {G : SimpleGraph V} {p : V} {O : RootedOrientation G p}
local notation "Node" => {v : V // v ≠ p}

/-- Exchange the two branches while keeping the same distinguished root. -/
def flip (Q : O.RemainingSix) : O.RemainingSix where
  left := Q.right
  right := Q.left
  branchesNe := Q.branchesNe.symm
  branchesCover := fun branch => (Q.branchesCover branch).symm
  a := Q.b
  b := Q.a
  c := Q.d
  d := Q.c
  aChild := Q.bChild
  bChild := Q.aChild
  cChild := Q.dChild
  dChild := Q.cChild
  otherAChildrenLeaves := Q.otherBChildrenLeaves
  otherBChildrenLeaves := Q.otherAChildrenLeaves

@[simp] theorem flip_aLeaves (Q : O.RemainingSix) [Finite V] :
    Q.flip.aLeaves = Q.bLeaves := rfl

@[simp] theorem flip_bLeaves (Q : O.RemainingSix) [Finite V] :
    Q.flip.bLeaves = Q.aLeaves := rfl

structure TwoEach (Q : O.RemainingSix) where
  extraU : O.BranchVertex Q.left
  extraV : O.BranchVertex Q.right
  extraUChild : O.ChildOf extraU Q.u
  extraVChild : O.ChildOf extraV Q.v
  extraUNeA : extraU ≠ Q.a
  extraVNeB : extraV ≠ Q.b
  extraULeaf : ¬ O.Internal extraU.val.val
  extraVLeaf : ¬ O.Internal extraV.val.val
  childrenU : ∀ w : Node, O.parent w = Q.u.val.val → w = Q.a.val ∨ w = extraU.val
  childrenV : ∀ w : Node, O.parent w = Q.v.val.val → w = Q.b.val ∨ w = extraV.val
  firstC : O.BranchVertex Q.left
  firstD : O.BranchVertex Q.right
  firstCChild : O.ChildOf firstC Q.c
  firstDChild : O.ChildOf firstD Q.d

namespace TwoEach

variable {Q : O.RemainingSix}

def flip (T : Q.TwoEach) : Q.flip.TwoEach where
  extraU := T.extraV
  extraV := T.extraU
  extraUChild := T.extraVChild
  extraVChild := T.extraUChild
  extraUNeA := T.extraVNeB
  extraVNeB := T.extraUNeA
  extraULeaf := T.extraVLeaf
  extraVLeaf := T.extraULeaf
  childrenU := T.childrenV
  childrenV := T.childrenU
  firstC := T.firstD
  firstD := T.firstC
  firstCChild := T.firstDChild
  firstDChild := T.firstCChild

def seeds (_ : Q.TwoEach) : List Node := [Q.d.val, Q.c.val]

def selected (T : Q.TwoEach) : List Node :=
  [T.extraU.val, T.extraV.val, T.firstC.val, T.firstD.val]

private theorem left_older (Q : O.RemainingSix) (w : O.BranchVertex Q.left)
    (hu : w.val ≠ Q.u.val) (ha : w.val ≠ Q.a.val) (hc : w.val ≠ Q.c.val)
    (hParent : O.parent w.val ≠ Q.a.val.val) : Q.Older w.val := by
  refine ⟨?_, fun h => hParent h.1, ?_⟩
  · simp [Q.special_mem, hu, ha, hc, Q.opposite_ne]
  · intro hb
    exact Q.branchesNe (w.property.symm.trans (O.child_branch_of Q.b hb.1))

private theorem right_older (Q : O.RemainingSix) (w : O.BranchVertex Q.right)
    (hv : w.val ≠ Q.v.val) (hb : w.val ≠ Q.b.val) (hd : w.val ≠ Q.d.val)
    (hParent : O.parent w.val ≠ Q.b.val.val) : Q.Older w.val := by
  refine ⟨?_, ?_, fun h => hParent h.1⟩
  · simp [Q.special_mem, hv, hb, hd, fun r l => (Q.opposite_ne l r).symm]
  · intro ha
    exact Q.branchesNe ((O.child_branch_of Q.a ha.1).symm.trans w.property)

private theorem extraU_older (T : Q.TwoEach) : Q.Older T.extraU.val := by
  have hExtra := childOf_rank T.extraUChild
  have hA : O.branchRank Q.u + 1 = O.branchRank Q.a := childOf_rank Q.aChild
  have hC := childOf_rank Q.cChild
  apply left_older Q
  · intro he
    have h := congrArg O.branchRank (show T.extraU = Q.u from Subtype.ext he)
    omega
  · exact fun he => T.extraUNeA (Subtype.ext he)
  · intro he
    have h := congrArg O.branchRank (show T.extraU = Q.c from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.u.val.val = Q.a.val.val := T.extraUChild.symm.trans he
    have h := congrArg O.branchRank (show Q.u = Q.a from Subtype.ext (Subtype.ext hParent))
    omega

private theorem extraV_older (T : Q.TwoEach) : Q.Older T.extraV.val := by
  have hExtra := childOf_rank T.extraVChild
  have hB : O.branchRank Q.v + 1 = O.branchRank Q.b := childOf_rank Q.bChild
  have hD := childOf_rank Q.dChild
  apply right_older Q
  · intro he
    have h := congrArg O.branchRank (show T.extraV = Q.v from Subtype.ext he)
    omega
  · exact fun he => T.extraVNeB (Subtype.ext he)
  · intro he
    have h := congrArg O.branchRank (show T.extraV = Q.d from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.v.val.val = Q.b.val.val := T.extraVChild.symm.trans he
    have h := congrArg O.branchRank (show Q.v = Q.b from Subtype.ext (Subtype.ext hParent))
    omega

private theorem firstC_older (T : Q.TwoEach) : Q.Older T.firstC.val := by
  have hFirst := childOf_rank T.firstCChild
  have hA : O.branchRank Q.u + 1 = O.branchRank Q.a := childOf_rank Q.aChild
  have hC := childOf_rank Q.cChild
  apply left_older Q
  · intro he
    have h := congrArg O.branchRank (show T.firstC = Q.u from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstC = Q.a from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstC = Q.c from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.c.val.val = Q.a.val.val := T.firstCChild.symm.trans he
    have h := congrArg O.branchRank (show Q.c = Q.a from Subtype.ext (Subtype.ext hParent))
    omega

private theorem firstD_older (T : Q.TwoEach) : Q.Older T.firstD.val := by
  have hFirst := childOf_rank T.firstDChild
  have hB : O.branchRank Q.v + 1 = O.branchRank Q.b := childOf_rank Q.bChild
  have hD := childOf_rank Q.dChild
  apply right_older Q
  · intro he
    have h := congrArg O.branchRank (show T.firstD = Q.v from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstD = Q.b from Subtype.ext he)
    omega
  · intro he
    have h := congrArg O.branchRank (show T.firstD = Q.d from Subtype.ext he)
    omega
  · intro he
    have hParent : Q.d.val.val = Q.b.val.val := T.firstDChild.symm.trans he
    have h := congrArg O.branchRank (show Q.d = Q.b from Subtype.ext (Subtype.ext hParent))
    omega

theorem selected_mem_older (T : Q.TwoEach) {w : Node} (hw : w ∈ T.selected) : Q.Older w := by
  simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact T.extraU_older
  · exact T.extraV_older
  · exact T.firstC_older
  · exact T.firstD_older

theorem selected_nodup (T : Q.TwoEach) : T.selected.Nodup := by
  have hUC : T.extraU.val ≠ T.firstC.val := by
    intro he
    have h : Q.u.val.val = Q.c.val.val :=
      T.extraUChild.symm.trans ((congrArg O.parent he).trans T.firstCChild)
    have hEq : Q.u = Q.c := Subtype.ext (Subtype.ext h)
    have hA : O.branchRank Q.u + 1 = O.branchRank Q.a := childOf_rank Q.aChild
    have hC := childOf_rank Q.cChild
    rw [hEq] at hA
    omega
  have hVD : T.extraV.val ≠ T.firstD.val := by
    intro he
    have h : Q.v.val.val = Q.d.val.val :=
      T.extraVChild.symm.trans ((congrArg O.parent he).trans T.firstDChild)
    have hEq : Q.v = Q.d := Subtype.ext (Subtype.ext h)
    have hB : O.branchRank Q.v + 1 = O.branchRank Q.b := childOf_rank Q.bChild
    have hD := childOf_rank Q.dChild
    rw [hEq] at hB
    omega
  simp [selected, List.nodup_cons, Q.opposite_ne, fun r l => (Q.opposite_ne l r).symm, hUC, hVD]

noncomputable def continuation (T : Q.TwoEach) [Finite V] : List Node := by
  classical
  exact Q.older.filter (fun w => w ∉ T.selected)

theorem continuation_mem (T : Q.TwoEach) [Finite V] (w : Node) :
    w ∈ T.continuation ↔ Q.Older w ∧ w ∉ T.selected := by
  classical
  simp [continuation, Q.older_mem]

theorem continuation_nodup (T : Q.TwoEach) [Finite V] : T.continuation.Nodup :=
  Q.older_nodup.sublist List.filter_sublist

theorem continuation_depth_order (T : Q.TwoEach) [Finite V] :
    T.continuation.Pairwise (fun u v => G.dist u.val p ≤ G.dist v.val p) :=
  Q.older_depth_order.sublist List.filter_sublist

noncomputable def order (T : Q.TwoEach) [Finite V] : List Node :=
  T.firstC.val :: T.firstD.val :: T.continuation

def prior (T : Q.TwoEach) : List Node :=
  T.seeds ++ [T.firstC.val, T.firstD.val]

theorem continuation_parent (T : Q.TwoEach) [Finite V] {w : Node} (hw : w ∈ T.continuation) :
    ∃ parent : Node, O.parent w = parent.val ∧ (parent ∈ T.prior ∨ parent ∈ T.continuation) := by
  classical
  obtain ⟨hOlder, hNotSelected⟩ := (T.continuation_mem w).mp hw
  have hNotU : O.parent w ≠ Q.u.val.val := by
    intro he
    rcases T.childrenU w he with ha | hu
    · exact hOlder.1 ((Q.special_mem w).mpr (Or.inr (Or.inl ha)))
    · exact hNotSelected (by simp [selected, hu])
  have hNotV : O.parent w ≠ Q.v.val.val := by
    intro he
    rcases T.childrenV w he with hb | hv
    · exact hOlder.1 ((Q.special_mem w).mpr (Or.inr (Or.inr (Or.inl hb))))
    · exact hNotSelected (by simp [selected, hv])
  obtain ⟨parent, hp, hSeed | hRem⟩ := Q.older_parent_of_parent_ne_u w hOlder hNotU
  · refine ⟨parent, hp, Or.inl ?_⟩
    simp only [RemainingSix.seeds, List.mem_cons, List.not_mem_nil, or_false] at hSeed
    rcases hSeed with hv | hd | hc
    · exact (hNotV (hp.trans (congrArg Subtype.val hv))).elim
    · simp [prior, seeds, hd]
    · simp [prior, seeds, hc]
  · refine ⟨parent, hp, ?_⟩
    by_cases hParentSelected : parent ∈ T.selected
    · left
      simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at hParentSelected
      rcases hParentSelected with rfl | rfl | hc | hd
      · exact (T.extraULeaf ⟨w, hp⟩).elim
      · exact (T.extraVLeaf ⟨w, hp⟩).elim
      · simp [prior, hc]
      · simp [prior, hd]
    · exact Or.inr ((T.continuation_mem parent).mpr ⟨hRem, hParentSelected⟩)

theorem parent_index (T : Q.TwoEach) [Finite V] (i : Fin T.order.length) :
    ∃ j : Fin (T.seeds ++ T.order).length, j.val < T.seeds.length + i.val ∧
      O.parent (T.order.get i) = ((T.seeds ++ T.order).get j).val := by
  revert i
  unfold order
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ⟨⟨1, by simp [seeds]⟩, by change 1 < 2; decide, T.firstCChild⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨⟨0, by simp [seeds]⟩, by change 0 < 3; decide, T.firstDChild⟩
    · obtain ⟨j, hj, he⟩ := parent_index_of_depth_order (seeds := T.prior)
        T.continuation_depth_order (fun _ hw => T.continuation_parent hw) i
      refine ⟨j, ?_, he⟩
      simpa [prior, seeds, Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj

noncomputable def vertices (T : Q.TwoEach) [Finite V] : List Node :=
  Q.special ++ (T.selected ++ (T.continuation ++ (Q.aLeaves ++ Q.bLeaves)))

theorem vertices_split (T : Q.TwoEach) [Finite V] :
    T.vertices = Q.special ++ (T.extraU.val :: T.extraV.val ::
      (T.order ++ (Q.aLeaves ++ Q.bLeaves))) := by rfl

theorem vertices_mem (T : Q.TwoEach) [Finite V] (w : Node) : w ∈ T.vertices := by
  classical
  simp only [vertices, List.mem_append, T.continuation_mem, Q.aLeaves_mem, Q.bLeaves_mem, Older]
  tauto

theorem vertices_nodup (T : Q.TwoEach) [Finite V] : T.vertices.Nodup := by
  have hLeaves : (Q.aLeaves ++ Q.bLeaves).Nodup :=
    Q.aLeaves_nodup.append Q.bLeaves_nodup (List.disjoint_left.mpr (fun {w} hA hB =>
      Q.aleaf_not_bleaf ((Q.aLeaves_mem w).mp hA) ((Q.bLeaves_mem w).mp hB)))
  have hNoLeaves (w : Node) (hw : Q.Older w) : w ∉ Q.aLeaves ++ Q.bLeaves := by
    simpa only [List.mem_append, Q.aLeaves_mem, Q.bLeaves_mem, not_or] using hw.2
  refine Q.special_nodup.append
    (T.selected_nodup.append (T.continuation_nodup.append hLeaves ?_) ?_) ?_
  · exact List.disjoint_left.mpr (fun {w} hRest => hNoLeaves w ((T.continuation_mem w).mp hRest).1)
  · apply List.disjoint_left.mpr
    intro w hFour hRest
    rcases List.mem_append.mp hRest with hTail | hLeaf
    · exact ((T.continuation_mem w).mp hTail).2 hFour
    · exact hNoLeaves w (T.selected_mem_older hFour) hLeaf
  · apply List.disjoint_left.mpr
    intro w hSpecial hOther
    rcases List.mem_append.mp hOther with hFour | hRest
    · exact (T.selected_mem_older hFour).1 hSpecial
    · rcases List.mem_append.mp hRest with hTail | hLeaf
      · exact ((T.continuation_mem w).mp hTail).1.1 hSpecial
      · rcases List.mem_append.mp hLeaf with ha | hb
        · exact Q.aleaf_not_special ((Q.aLeaves_mem w).mp ha) hSpecial
        · exact Q.bleaf_not_special ((Q.bLeaves_mem w).mp hb) hSpecial

end TwoEach

end Lax902677Proofs.RootedOrientation.RemainingSix

end
