import Lax902677Proofs.BelowLeafTwoCases
import Lax902677Proofs.RemainingGraphCertificates
import Lax902677Proofs.RemainingRooted
import Lax902677Proofs.RemainingTwoPartition
import Lax902677Proofs.StrictPairGraph

/-! ## Pruned Below Leaf -/

section

/-!
Remove leaf neighbours of the second zero while retaining the original root.
-/

namespace Lax902677Proofs

open RootedOrientation

variable {V : Type*} {G : SimpleGraph V}

def secondZeroLeaves (G : SimpleGraph V) (g p : V) : Set V :=
  {v | IsLeafAt G v p ∧ v ≠ g}

abbrev SecondZeroCoreVertices (G : SimpleGraph V) (g p : V) : Type _ :=
  ↑((secondZeroLeaves G g p)ᶜ : Set V)

def secondZeroCore (G : SimpleGraph V) (g p : V) : SimpleGraph (SecondZeroCoreVertices G g p) :=
  G.induce (secondZeroLeaves G g p)ᶜ

def secondZeroCoreG (G : SimpleGraph V) (g p : V) : SecondZeroCoreVertices G g p :=
  ⟨g, fun h => h.2 rfl⟩

def secondZeroCoreP (G : SimpleGraph V) (g p : V) : SecondZeroCoreVertices G g p :=
  ⟨p, fun h => h.1.ne rfl⟩

theorem secondZeroCore_isTree (hG : G.IsTree) (g p : V) : (secondZeroCore G g p).IsTree :=
  induce_compl_leaves_isTree hG _ ⟨p, (secondZeroCoreP G g p).property⟩
    (fun _ h => h.1.subsingleton_neighborSet)

theorem secondZeroCoreG_leaf {g p : V} (hLeaf : IsLeafAt G g p) :
    IsLeafAt (secondZeroCore G g p) (secondZeroCoreG G g p) (secondZeroCoreP G g p) :=
  ⟨hLeaf.1, fun w hw => Subtype.ext (hLeaf.2 w.val hw)⟩

theorem restore_from_secondZeroCore [Finite V] {g p : V} (hLeaf : IsLeafAt G g p)
    (old : SecondZeroCoreVertices G g p → ℤ)
    (hOld : IsRootedIntegerLabelling (secondZeroCore G g p) (secondZeroCoreG G g p) old)
    (hZero : old (secondZeroCoreP G g p) = 0) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 :=
  restoreIntegerLeavesAtSecondZero _ (secondZeroCoreG G g p) (secondZeroCoreP G g p)
    (fun h => hLeaf.ne (congrArg Subtype.val h)) (fun _ h => h.1) old hOld hZero

theorem belowLeaf_isLeafAt_iff {g p : V} (hLeaf : IsLeafAt G g p) (u : {v : V // v ≠ g}) :
    IsLeafAt (belowLeaf G g) u (belowLeafRoot hLeaf) ↔ IsLeafAt G u.val p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro w hw
    have hwg : w ≠ g := by
      intro he
      subst w
      have hAdj : G.Adj u.val p := h.1
      exact hAdj.ne (hLeaf.2 u.val hw.symm)
    exact congrArg Subtype.val (h.2 ⟨w, hwg⟩ hw)
  · intro h
    exact ⟨h.1, fun w hw => Subtype.ext (h.2 w.val hw)⟩

theorem secondZeroCore_isLeafAt_iff {g p : V} (u : SecondZeroCoreVertices G g p) :
    IsLeafAt (secondZeroCore G g p) u (secondZeroCoreP G g p) ↔ IsLeafAt G u.val p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro w hw
    have hwS : w ∉ secondZeroLeaves G g p := by
      intro hRem
      have hAdj : G.Adj u.val p := h.1
      exact hAdj.ne (hRem.1.2 u.val hw.symm)
    exact congrArg Subtype.val (h.2 ⟨w, hwS⟩ hw)
  · intro h
    exact ⟨h.1, fun w hw => Subtype.ext (h.2 w.val hw)⟩

theorem secondZeroCore_below_has_no_leaf_branch {g p : V} (hLeaf : IsLeafAt G g p)
    (u : {v : SecondZeroCoreVertices G g p // v ≠ secondZeroCoreG G g p}) :
    ¬ IsLeafAt (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)) u
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf)) := by
  intro h
  have hCoreLeaf := (belowLeaf_isLeafAt_iff (secondZeroCoreG_leaf hLeaf) u).mp h
  have hOriginal := (secondZeroCore_isLeafAt_iff u.val).mp hCoreLeaf
  exact u.val.property ⟨hOriginal, fun he => u.property (Subtype.ext he)⟩

theorem secondZeroCore_below_nontrivial_count {g p : V} (hLeaf : IsLeafAt G g p) :
    (nontrivialBranchRoots (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p))
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf))).ncard =
      (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)).ncard := by
  let coreLeaf := secondZeroCoreG_leaf hLeaf
  let A := nontrivialBranchRoots (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p))
    (belowLeafRoot coreLeaf)
  let B := nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)
  change Nat.card A = Nat.card B
  apply Nat.card_congr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    have hg : w.val.val.val ≠ g := fun h => w.val.property (Subtype.ext h)
    have hNoLeaf : ¬ IsLeafAt G w.val.val.val p :=
      fun h => w.val.val.property ⟨h, hg⟩
    exact ⟨⟨w.val.val.val, hg⟩, w.property.1, fun h =>
      hNoLeaf ((belowLeaf_isLeafAt_iff hLeaf _).mp h)⟩
  · intro w
    have hNoLeaf : ¬ IsLeafAt G w.val.val p := fun h => w.property.2
      ((belowLeaf_isLeafAt_iff hLeaf w.val).mpr h)
    let u : SecondZeroCoreVertices G g p := ⟨w.val.val, fun h => hNoLeaf h.1⟩
    let v : {v : SecondZeroCoreVertices G g p // v ≠ secondZeroCoreG G g p} :=
      ⟨u, fun h => w.val.property (congrArg Subtype.val h)⟩
    exact ⟨v, w.property.1, secondZeroCore_below_has_no_leaf_branch hLeaf v⟩
  · intro w
    exact Subtype.ext (Subtype.ext (Subtype.ext rfl))
  · intro w
    exact Subtype.ext (Subtype.ext rfl)

abbrev SecondZeroBelowVertices (G : SimpleGraph V) (g p : V) : Type _ :=
  {v : SecondZeroCoreVertices G g p // v ≠ secondZeroCoreG G g p}

def secondZeroBelowForget {g p : V} (w : SecondZeroBelowVertices G g p) : {v : V // v ≠ g} :=
  ⟨w.val.val, fun h => w.property (Subtype.ext h)⟩

theorem secondZeroBelowForget_injective {g p : V} :
    Function.Injective (secondZeroBelowForget (G := G) (g := g) (p := p)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun w : {v : V // v ≠ g} => w.val) h))

def secondZeroBelowInclude {g p : V} (w : {v : V // v ≠ g})
    (hw : w.val ∉ secondZeroLeaves G g p) : SecondZeroBelowVertices G g p :=
  ⟨⟨w.val, hw⟩, fun h => w.property (congrArg Subtype.val h)⟩

def secondZeroBelowHom {g p : V} :
    (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)) →g (belowLeaf G g) :=
  ⟨secondZeroBelowForget, fun h => h⟩

abbrev SecondZeroBelowNode {g p : V} (hLeaf : IsLeafAt G g p) : Type _ :=
  {v : SecondZeroBelowVertices G g p // v ≠ belowLeafRoot (secondZeroCoreG_leaf hLeaf)}

def secondZeroBelowForgetNode {g p : V} (hLeaf : IsLeafAt G g p)
    (w : SecondZeroBelowNode hLeaf) : {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf} :=
  ⟨secondZeroBelowForget w.val, fun h => w.property (secondZeroBelowForget_injective h)⟩

theorem secondZeroBelowForgetNode_injective {g p : V} (hLeaf : IsLeafAt G g p) :
    Function.Injective (secondZeroBelowForgetNode hLeaf) :=
  fun _ _ h => Subtype.ext (secondZeroBelowForget_injective (congrArg Subtype.val h))

def secondZeroBelowIncludeNode {g p : V} (hLeaf : IsLeafAt G g p)
    (w : {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf})
    (hw : w.val.val ∉ secondZeroLeaves G g p) : SecondZeroBelowNode hLeaf :=
  ⟨secondZeroBelowInclude w.val hw, fun h =>
    w.property (congrArg secondZeroBelowForget h)⟩

theorem secondZeroOriginalParent_kept {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (v : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf}) :
    (O.parent v).val ∉ secondZeroLeaves G g p := by
  intro h
  exact v.property (Subtype.ext (h.1.2 v.val.val (O.adjacent v).symm))

theorem secondZeroOriginalChild_kept {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (v w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (hChild : O.parent v = w.val) : v.val.val ∉ secondZeroLeaves G g p := by
  intro h
  have hAdj : G.Adj v.val.val w.val.val := by rw [← hChild]; exact O.adjacent v
  exact w.property (Subtype.ext (h.1.2 w.val.val hAdj))

def secondZeroPrunedParent {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (v : SecondZeroBelowNode hLeaf) : SecondZeroBelowVertices G g p :=
  secondZeroBelowInclude (O.parent (secondZeroBelowForgetNode hLeaf v))
    (secondZeroOriginalParent_kept hLeaf O (secondZeroBelowForgetNode hLeaf v))

theorem secondZeroBelow_dist {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (w : SecondZeroBelowVertices G g p) :
    (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)).dist w
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf)) =
    (belowLeaf G g).dist (secondZeroBelowForget w) (belowLeafRoot hLeaf) := by
  let core := belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p)
  let pr := belowLeafRoot (secondZeroCoreG_leaf hLeaf)
  have hTree := belowLeaf_isTree (secondZeroCore_isTree hG g p) (secondZeroCoreG_leaf hLeaf)
  apply Nat.le_antisymm
  · suffices ∀ n : ℕ, ∀ v : SecondZeroBelowVertices G g p,
        (belowLeaf G g).dist (secondZeroBelowForget v) (belowLeafRoot hLeaf) = n →
        core.dist v pr ≤ n from this _ w rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hV
      by_cases he : v = pr
      · rw [he, SimpleGraph.dist_self]
        exact Nat.zero_le _
      · let x : SecondZeroBelowNode hLeaf := ⟨v, he⟩
        let q := secondZeroPrunedParent hLeaf O x
        have hOrig : (belowLeaf G g).dist (secondZeroBelowForget q) (belowLeafRoot hLeaf) + 1 = n :=
          (O.parentDistance (secondZeroBelowForgetNode hLeaf x)).trans hV
        have hLower := ih _ (by omega) q rfl
        have hAdj : core.Adj v q := O.adjacent (secondZeroBelowForgetNode hLeaf x)
        have hTri := hTree.connected.dist_triangle (u := v) (v := q) (w := pr)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hAdj] at hTri
        change core.dist v pr ≤ 1 + core.dist q pr at hTri
        omega
  · obtain ⟨walk, hw⟩ := (hTree.connected w pr).exists_walk_length_eq_dist
    have h := SimpleGraph.dist_le (walk.map secondZeroBelowHom)
    rw [SimpleGraph.Walk.length_map, hw] at h
    exact h

def secondZeroCoreOrientation {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) :
    RootedOrientation (belowLeaf (secondZeroCore G g p) (secondZeroCoreG G g p))
      (belowLeafRoot (secondZeroCoreG_leaf hLeaf)) where
  parent := secondZeroPrunedParent hLeaf O
  adjacent v := O.adjacent (secondZeroBelowForgetNode hLeaf v)
  parentDistance v := by
    rw [secondZeroBelow_dist hG hLeaf O, secondZeroBelow_dist hG hLeaf O]
    exact O.parentDistance (secondZeroBelowForgetNode hLeaf v)

@[simp] theorem secondZeroCoreOrientation_parent {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (w : SecondZeroBelowNode hLeaf) :
    secondZeroBelowForget ((secondZeroCoreOrientation hG hLeaf O).parent w) =
      O.parent (secondZeroBelowForgetNode hLeaf w) := rfl

theorem secondZeroCoreOrientation_child_iff {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).parent u = v.val ↔
      O.parent (secondZeroBelowForgetNode hLeaf u) = (secondZeroBelowForgetNode hLeaf v).val := by
  rw [← secondZeroBelowForget_injective.eq_iff]
  rfl

theorem secondZeroCoreOrientation_lift_child {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf)
    (u : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (hChild : O.parent u = (secondZeroBelowForgetNode hLeaf v).val) :
    ∃ u' : SecondZeroBelowNode hLeaf, secondZeroBelowForgetNode hLeaf u' = u ∧
      (secondZeroCoreOrientation hG hLeaf O).parent u' = v.val := by
  let u' := secondZeroBelowIncludeNode hLeaf u
    (secondZeroOriginalChild_kept hLeaf O u (secondZeroBelowForgetNode hLeaf v) hChild)
  exact ⟨u', rfl, (secondZeroCoreOrientation_child_iff hG hLeaf O u' v).mpr hChild⟩

theorem secondZeroCoreOrientation_internal {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).Internal v.val ↔
      O.Internal (secondZeroBelowForgetNode hLeaf v).val := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨secondZeroBelowForgetNode hLeaf u, (secondZeroCoreOrientation_child_iff hG hLeaf O u v).mp hu⟩
  · rintro ⟨u, hu⟩
    obtain ⟨u', _, hParent⟩ := secondZeroCoreOrientation_lift_child hG hLeaf O v u hu
    exact ⟨u', hParent⟩

theorem secondZeroCoreOrientation_fork_imp {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).Fork v.val →
      O.Fork (secondZeroBelowForgetNode hLeaf v).val := by
  rintro ⟨u, w, hNe, hu, hw, huInt, hwInt⟩
  exact ⟨secondZeroBelowForgetNode hLeaf u, secondZeroBelowForgetNode hLeaf w,
    fun h => hNe (secondZeroBelowForgetNode_injective hLeaf h),
    (secondZeroCoreOrientation_child_iff hG hLeaf O u v).mp hu,
    (secondZeroCoreOrientation_child_iff hG hLeaf O w v).mp hw,
    (secondZeroCoreOrientation_internal hG hLeaf O u).mp huInt,
    (secondZeroCoreOrientation_internal hG hLeaf O w).mp hwInt⟩

theorem secondZeroCoreOrientation_shallow_imp {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (v : SecondZeroBelowNode hLeaf) :
    (secondZeroCoreOrientation hG hLeaf O).ShallowAt v.val →
      O.ShallowAt (secondZeroBelowForgetNode hLeaf v).val := by
  rintro ⟨z, hz, hSiblings, hChildren⟩
  refine ⟨secondZeroBelowForgetNode hLeaf z, (secondZeroCoreOrientation_child_iff hG hLeaf O z v).mp hz,
    ?_, ?_⟩
  · intro w hw hNe hInt
    obtain ⟨w', hW, hParent⟩ := secondZeroCoreOrientation_lift_child hG hLeaf O v w hw
    have hNe' : w' ≠ z := fun h => hNe (hW.symm.trans (congrArg (secondZeroBelowForgetNode hLeaf) h))
    exact hSiblings w' hParent hNe' ((secondZeroCoreOrientation_internal hG hLeaf O w').mpr (hW.symm ▸ hInt))
  · intro w hw hInt
    obtain ⟨w', hW, hParent⟩ := secondZeroCoreOrientation_lift_child hG hLeaf O z w hw
    exact hChildren w' hParent ((secondZeroCoreOrientation_internal hG hLeaf O w').mpr (hW.symm ▸ hInt))

theorem secondZeroOriginalInternal_kept {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf}) (hu : O.Internal u.val) :
    u.val.val ∉ secondZeroLeaves G g p := by
  obtain ⟨w, hw⟩ := hu
  intro hLeafU
  have hAdj : G.Adj w.val.val u.val.val := by rw [← hw]; exact O.adjacent w
  exact w.property (Subtype.ext (hLeafU.1.2 w.val.val hAdj.symm))

def secondZeroCoreBranch {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u : O.Branch) (hu : O.Internal u.val.val) : (secondZeroCoreOrientation hG hLeaf O).Branch :=
  ⟨secondZeroBelowIncludeNode hLeaf u.val (secondZeroOriginalInternal_kept hLeaf O u.val hu),
    secondZeroBelowForget_injective u.property⟩

def secondZeroForgetBranch {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u : (secondZeroCoreOrientation hG hLeaf O).Branch) : O.Branch :=
  ⟨secondZeroBelowForgetNode hLeaf u.val, congrArg secondZeroBelowForget u.property⟩

theorem secondZeroForgetBranch_injective {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) :
    Function.Injective (secondZeroForgetBranch hG hLeaf O) :=
  fun _ _ h => Subtype.ext (secondZeroBelowForgetNode_injective hLeaf (congrArg Subtype.val h))

@[simp] theorem secondZeroForgetBranch_core {g p : V} (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u : O.Branch) (hu : O.Internal u.val.val) :
    secondZeroForgetBranch hG hLeaf O (secondZeroCoreBranch hG hLeaf O u hu) = u := rfl

theorem secondZeroCoreBranches_cover {g p : V} [Finite V] (hG : G.IsTree) (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val)
    (b : (secondZeroCoreOrientation hG hLeaf O).Branch) :
    b = secondZeroCoreBranch hG hLeaf O u hu ∨ b = secondZeroCoreBranch hG hLeaf O v hv := by
  classical
  let O' := secondZeroCoreOrientation hG hLeaf O
  have hTree := belowLeaf_isTree (secondZeroCore_isTree hG g p) (secondZeroCoreG_leaf hLeaf)
  have hNonleaf := secondZeroCore_below_has_no_leaf_branch hLeaf b.val.val
  have hI : O'.Internal b.val.val := by
    apply (O'.internal_iff_not_leafAt_parent hTree b.val).mpr
    rwa [b.property]
  let orig := secondZeroForgetBranch hG hLeaf O b
  have hOrig : O.Internal orig.val.val := (secondZeroCoreOrientation_internal hG hLeaf O b.val).mp hI
  by_cases h : orig = u
  · exact Or.inl (secondZeroForgetBranch_injective hG hLeaf O (h.trans
      (secondZeroForgetBranch_core hG hLeaf O u hu).symm))
  · have h' : orig = v := by by_contra hNe; exact hOther orig h hNe hOrig
    exact Or.inr (secondZeroForgetBranch_injective hG hLeaf O (h'.trans
      (secondZeroForgetBranch_core hG hLeaf O v hv).symm))

end Lax902677Proofs

end

/-! ## Remaining Two Graph -/

section

/-!
The exceptional two-children case, including the change of graph edge order
when there is one residual child.
-/

namespace Lax902677Proofs

open RootedOrientation RootedChains ShallowBranches RemainingRooted

def twoEachChainA {X : Type*} (a extraU : X) (r t : ℕ) : List X :=
  if r + t = 1 then [a] else [a, extraU]

def twoEachChainB {X : Type*} (b extraU extraV : X) (aLeaves bLeaves : List X) : List X :=
  if aLeaves.length + bLeaves.length = 1 then [b] ++ (aLeaves ++ [extraV, extraU])
  else [b, extraV] ++ (bLeaves ++ aLeaves)

theorem twoEachChains_perm {X : Type*} (a b extraU extraV : X) (aLeaves bLeaves : List X)
    (hOrder : bLeaves.length ≤ aLeaves.length) :
    (twoEachChainA a extraU aLeaves.length bLeaves.length ++
      twoEachChainB b extraU extraV aLeaves bLeaves).Perm
      ([a, extraU, b, extraV] ++ (aLeaves ++ bLeaves)) := by
  by_cases hm : aLeaves.length + bLeaves.length = 1
  · have hb : bLeaves = [] := List.length_eq_zero_iff.mp (by omega)
    have h₁ : ([extraU, b, extraV] ++ aLeaves).Perm (b :: extraV :: (aLeaves ++ [extraU])) :=
      (List.perm_append_singleton extraU (b :: extraV :: aLeaves)).symm
    have h₂ : (b :: extraV :: (aLeaves ++ [extraU])).Perm (b :: (aLeaves ++ [extraV, extraU])) :=
      (List.perm_middle (a := extraV) (l₁ := aLeaves) (l₂ := [extraU])).symm.cons b
    rw [twoEachChainA, twoEachChainB, if_pos hm, if_pos hm, hb]
    simpa only [List.append_nil, List.cons_append,
      List.nil_append] using ((h₁.trans h₂).symm.cons a)
  · simpa only [twoEachChainA, twoEachChainB, if_neg hm, List.cons_append, List.nil_append] using
      (List.perm_append_comm (l₁ := bLeaves) (l₂ := aLeaves)).append_left [a, extraU, b, extraV]

private theorem evaluate_pair_add (base : ℤ) (x y : LinearCoeff) :
    evaluatePair base (addPair x y) = evaluatePair base x + evaluatePair base y := by
  simp [evaluatePair, evaluate, addPair]
  ring

set_option maxHeartbeats 800000 in
theorem rootedInteger_of_remaining_two_chart {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v a b c d extraU extraV : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (older aLeaves bLeaves : List {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (F : O.OrderedForest [d, c] older) (plan : List ℕ) (hSlots : F.slots = 0 :: 2 :: plan)
    (hu : O.parent u = belowLeafRoot hLeaf) (hv : O.parent v = belowLeafRoot hLeaf)
    (ha : O.parent a = u.val) (hb : O.parent b = v.val)
    (hc : O.parent c = a.val) (hd : O.parent d = b.val)
    (hExtraU : O.parent extraU = u.val) (hExtraV : O.parent extraV = v.val)
    (hA : ∀ w ∈ aLeaves, O.parent w = a.val) (hB : ∀ w ∈ bLeaves, O.parent w = b.val)
    (hOrder : bLeaves.length ≤ aLeaves.length)
    (hKeys : ([u, v] ++ (([a, extraU, b, extraV] ++ (aLeaves ++ bLeaves)) ++
      ([c, d] ++ older))).Nodup)
    (hCover : ∀ w, w ∈ [u, v] ++ (([a, extraU, b, extraV] ++ (aLeaves ++ bLeaves)) ++
      ([c, d] ++ older))) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let pOld := belowLeafRoot hLeaf
  let r := aLeaves.length
  let t := bLeaves.length
  let run := extremeRun 1 1 [1, -1] (0 :: 2 :: plan)
  let P := twoEachPlan run.high run.depth r t
  have hValid : ValidSlots 4 plan := by
    have h : ValidSlots 2 F.slots := F.slots_valid
    rw [hSlots] at h
    exact h.2.2
  obtain ⟨base, hNodup, hPerm⟩ := remaining_two_children plan hValid r t hOrder
  let f := evaluatePair base
  let axis := f ∘ doubledAxis
  let aChain := twoEachChainA a extraU r t
  let bChain := twoEachChainB b extraU extraV aLeaves bLeaves
  let aValues := (labels addPair pairA P.aShifts).map f
  let bValues := (labels addPair pairB P.bShifts).map f
  let aRows := (aChain.map Subtype.val).zip aValues
  let bRows := (bChain.map Subtype.val).zip bValues
  let oRows := (older.map Subtype.val).zip (run.rows.map axis)
  let rows := [(pOld, (0 : ℤ)), (u.val, f P.u), (v.val, f P.v)] ++
    (aRows ++ (bRows ++ ([(c.val, axis 1), (d.val, axis (-1))] ++ oRows)))
  have hALength : (aChain.map Subtype.val).length = aValues.length := by
    by_cases hm : r + t = 1 <;>
      simp [aChain, twoEachChainA, aValues, P, twoEachPlan, TwoEachPlan.aShifts, hm]
  have hBLength : (bChain.map Subtype.val).length = bValues.length := by
    by_cases hm : r + t = 1 <;>
      simp [bChain, twoEachChainB, bValues, P, twoEachPlan, TwoEachPlan.bShifts, hm, r, t]
    omega
  have hOLength : (older.map Subtype.val).length = (run.rows.map axis).length := by
    have h := F.slots_length
    rw [hSlots] at h
    simpa [run] using h.symm
  have hAFst : aRows.map Prod.fst = aChain.map Subtype.val := List.map_fst_zip hALength.le
  have hBFst : bRows.map Prod.fst = bChain.map Subtype.val := List.map_fst_zip hBLength.le
  have hOFst : oRows.map Prod.fst = older.map Subtype.val := List.map_fst_zip hOLength.le
  have hASnd : aRows.map Prod.snd = aValues := List.map_snd_zip hALength.ge
  have hBSnd : bRows.map Prod.snd = bValues := List.map_snd_zip hBLength.ge
  have hOSnd : oRows.map Prod.snd = run.rows.map axis := List.map_snd_zip hOLength.ge
  have hListPerm := ((twoEachChains_perm a b extraU extraV aLeaves bLeaves hOrder).append_right
    ([c, d] ++ older)).append_left [u, v]
  let keys := [u, v] ++ ((aChain ++ bChain) ++ ([c, d] ++ older))
  have hLocalKeys : keys.Nodup := hListPerm.nodup_iff.mpr hKeys
  have hLocalCover (w : {w : {x : V // x ≠ g} // w ≠ pOld}) : w ∈ keys :=
    hListPerm.mem_iff.mpr (hCover w)
  have hRowKeys : rows.map Prod.fst = pOld :: keys.map Subtype.val := by
    simp only [rows, keys, List.map_append, List.map_cons, List.cons_append,
      List.nil_append, hAFst, hBFst, hOFst, List.append_assoc]
  have hTableKeys : (rows.map Prod.fst).Nodup := by
    rw [hRowKeys]
    refine List.nodup_cons.mpr ⟨?_, hLocalKeys.map Subtype.val_injective⟩
    intro h
    obtain ⟨w, _, he⟩ := List.mem_map.mp h
    exact w.property he
  let old := rowLabel rows
  let label (w : V) : ℤ := if hw : w ≠ g then old ⟨w, hw⟩ else 0
  have hLabel (w : {x : V // x ≠ g}) : label w.val = old w := by
    change (if hw : w.val ≠ g then old ⟨w.val, hw⟩ else 0) = old w
    rw [dif_pos w.property]
  have hVal {w : {x : V // x ≠ g}} {value : ℤ} (h : (w, value) ∈ rows) : label w.val = value :=
    (hLabel w).trans (rowLabel_of_mem hTableKeys h)
  have hp0 : label p = 0 := hVal (w := pOld) (by simp [rows])
  have hU : label u.val.val = f P.u := hVal (w := u.val) (by simp [rows])
  have hV : label v.val.val = f P.v := hVal (w := v.val) (by simp [rows])
  have hC : label c.val.val = axis 1 := hVal (w := c.val) (by simp [rows])
  have hD : label d.val.val = axis (-1) := hVal (w := d.val) (by simp [rows])
  have hZipped (vertices : List {w : {x : V // x ≠ g} // w ≠ pOld}) (values : List ℤ)
      (hLen : (vertices.map Subtype.val).length = values.length)
      (hInc : ∀ entry ∈ (vertices.map Subtype.val).zip values, entry ∈ rows) :
      vertices.map (fun w => label w.val.val) = values := by
    have h := rowLabel_map_of_rows hTableKeys hInc
    rw [List.map_fst_zip hLen.le, List.map_snd_zip hLen.ge] at h
    simpa only [List.map_map, Function.comp_def, hLabel] using h
  have hAMap : aChain.map (fun w => label w.val.val) = aValues := hZipped aChain aValues hALength
    (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw))
  have hBMap : bChain.map (fun w => label w.val.val) = bValues := hZipped bChain bValues hBLength
    (fun w hw => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))
  have hOMap : older.map (fun w => label w.val.val) = run.rows.map axis := hZipped older _ hOLength
    (fun w hw => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hw))))
  have hAValue : label a.val.val = f pairA := by
    have h := congrArg List.head? hAMap
    by_cases he : r + t = 1 <;>
      simpa only [aChain, twoEachChainA, he, ite_true, ite_false, aValues, TwoEachPlan.aShifts,
        labels, List.map_cons, List.head?_cons, Option.some.injEq] using h
  have hBValue : label b.val.val = f pairB := by
    have h := congrArg List.head? hBMap
    by_cases he : aLeaves.length + bLeaves.length = 1 <;>
      simpa only [bChain, twoEachChainB, he, ite_true, ite_false, bValues, TwoEachPlan.bShifts,
        labels, List.map_cons, List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] using h
  have hALeafMap : aLeaves.map (fun w => label (O.parent w).val) = List.replicate r (f pairA) := by
    rw [← List.map_const]
    apply List.map_congr_left
    intro w hw
    rw [hA w hw, hAValue]
    rfl
  have hBLeafMap : bLeaves.map (fun w => label (O.parent w).val) = List.replicate t (f pairB) := by
    rw [← List.map_const]
    apply List.map_congr_left
    intro w hw
    rw [hB w hw, hBValue]
    rfl
  have hAParents : aChain.map (fun w => label (O.parent w).val) = P.aShifts.map f := by
    by_cases hm : r + t = 1 <;>
      simp [aChain, twoEachChainA, P, twoEachPlan, TwoEachPlan.aShifts, hm, ha, hExtraU, hU]
  have hBParents : bChain.map (fun w => label (O.parent w).val) = P.bShifts.map f := by
    by_cases hm : r + t = 1
    · have hr : r = 1 := by omega
      have hm' : aLeaves.length + bLeaves.length = 1 := hm
      have hP : P = ⟨exceptionalU run.depth, exceptionalV run.high run.depth, [],
        [pairA, exceptionalV run.high run.depth, exceptionalU run.depth]⟩ := if_pos hm
      rw [hP] at hU hV ⊢
      simp only [bChain, twoEachChainB, if_pos hm', List.map_append, List.map_cons, List.map_nil,
        hALeafMap, hr, List.replicate_succ, List.replicate_zero, hb, hExtraV, hExtraU, hU, hV,
        TwoEachPlan.bShifts, List.cons_append, List.nil_append]
    · have hm' : ¬ aLeaves.length + bLeaves.length = 1 := hm
      simp only [bChain, twoEachChainB, if_neg hm', List.map_append, List.map_cons,
        hBLeafMap, hALeafMap, hb, hExtraV, hV, P, twoEachPlan, if_neg hm,
        TwoEachPlan.bShifts, List.map_replicate, List.cons_append, List.nil_append]
  let colour (w : {w : {x : V // x ≠ g} // w ≠ pOld}) := label w.val.val + label (O.parent w).val
  have hAdd : ∀ x y, f (addPair x y) = f x + f y := evaluate_pair_add base
  have hAxisAdd (x y : ℤ) : axis (x + y) = axis x + axis y := by
    change f (doubledAxis (x + y)) = f (doubledAxis x) + f (doubledAxis y)
    rw [← hAdd]
    apply congrArg f
    simp only [doubledAxis, addPair]
    apply Prod.ext <;> ring
  have hChainColours (vertices : List {w : {x : V // x ≠ g} // w ≠ pOld})
      (input : LinearCoeff) (shifts : List LinearCoeff)
      (hV : vertices.map (fun w => label w.val.val) = (labels addPair input shifts).map f)
      (hP : vertices.map (fun w => label (O.parent w).val) = shifts.map f) :
      vertices.map colour = (colours addPair input shifts).map f := by
    change vertices.map (fun w => Int.add (label w.val.val) (label (O.parent w).val)) = _
    rw [map_endpoint_sums _ Int.add, hV, hP, ← map_chain_labels addPair Int.add f hAdd,
      ← map_chain_colours addPair Int.add f hAdd, colours_eq_zip_labels]
  have hAColours := hChainColours aChain pairA P.aShifts hAMap hAParents
  have hBColours := hChainColours bChain pairB P.bShifts hBMap hBParents
  have hOColours : older.map colour = run.colours.map axis := by
    rw [show run = extremeRun 1 1 [1, -1] F.slots by rw [hSlots]]
    apply F.mapped_edge_colours (fun w => label w.val) (· + ·) axis hAxisAdd 1 1 [1, -1]
    · simp only [List.map_cons, Function.comp_def, hD, hC]
      rfl
    · simpa only [hSlots, run, Function.comp_def] using hOMap
  have hCu : colour u = f P.u := by
    change label u.val.val + label (O.parent u).val = f P.u
    rw [hu, hU, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCv : colour v = f P.v := by
    change label v.val.val + label (O.parent v).val = f P.v
    rw [hv, hV, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCc : colour c = f (addPair pairA (doubledAxis 1)) := by
    change label c.val.val + label (O.parent c).val = f (addPair pairA (doubledAxis 1))
    rw [hc, hC, hAValue, hAdd, add_comm]
    rfl
  have hCd : colour d = f (addPair pairB (doubledAxis (-1))) := by
    change label d.val.val + label (O.parent d).val = f (addPair pairB (doubledAxis (-1)))
    rw [hd, hD, hBValue, hAdd, add_comm]
    rfl
  let ordering := [u, v, d] ++ (aChain ++ ([c] ++ (bChain ++ older)))
  have hOrdering (w : {w : {x : V // x ≠ g} // w ≠ pOld}) : w ∈ ordering := by
    have h := hLocalCover w
    simp only [ordering, keys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    clear * - h
    tauto
  have hVertices (w : {x : V // x ≠ g}) : w ∈ rows.map Prod.fst := by
    rw [hRowKeys]
    by_cases he : w = pOld
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Subtype.val) (hLocalCover ⟨w, he⟩))
  have hFZero : f (0, 0) = 0 := by simp [f, evaluatePair, evaluate]
  have hValues : (rows.map Prod.fst).map (fun w => label w.val) =
      (((0, 0) : LinearCoeff) :: (P.rows ++ ([1, -1] ++ run.rows).map doubledAxis)).map f := by
    have hEval : (rows.map Prod.fst).map (fun w => label w.val) = rows.map Prod.snd :=
      (List.map_congr_left (fun w _ => hLabel w)).trans (map_rowLabel hTableKeys)
    rw [hEval]
    simp only [rows, TwoEachPlan.rows, List.map_append, List.map_cons, hASnd, hBSnd,
      hOSnd, List.map_map, hFZero, axis, aValues, bValues, List.cons_append, List.nil_append,
      List.append_assoc, Function.comp_apply]
  have hColours : 0 :: ordering.map colour =
      ([((0, 0) : LinearCoeff), P.u, P.v] ++
        ((addPair pairB (doubledAxis (-1)) :: colours addPair pairA P.aShifts) ++
          ((addPair pairA (doubledAxis 1) :: colours addPair pairB P.bShifts) ++
            run.colours.map doubledAxis))).map f := by
    simp only [ordering, List.map_cons, List.map_append, hCu, hCv, hCc, hCd,
      hAColours, hBColours, hOColours, hFZero, axis, List.map_map, List.cons_append, List.nil_append]
  change ((((0, 0) : LinearCoeff) :: (P.rows ++ ([1, -1] ++ run.rows).map doubledAxis)).map f).Nodup at hNodup
  change (([((0, 0) : LinearCoeff), P.u, P.v] ++
      ((addPair pairB (doubledAxis (-1)) :: colours addPair pairA P.aShifts) ++
        ((addPair pairA (doubledAxis 1) :: colours addPair pairB P.bShifts) ++
          run.colours.map doubledAxis))).map f).Perm
    ((((0, 0) : LinearCoeff) :: (P.rows ++ ([1, -1] ++ run.rows).map doubledAxis)).map f) at hPerm
  rw [← hValues] at hNodup
  rw [← hColours, ← hValues] at hPerm
  exact ⟨label, rootedInteger_of_belowLeaf_double_zero hG hLeaf label (by simp [label]) hp0 O
    (rows.map Prod.fst) hVertices ordering hOrdering hNodup hPerm, hp0⟩

end Lax902677Proofs

end

/-! ## Remaining Two Adapter -/

section

namespace Lax902677Proofs

open RootedOrientation

private theorem rootedInteger_of_remaining_two_oriented {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (Q : O.RemainingSix) (T : Q.TwoEach) (hOrder : Q.bLeaves.length ≤ Q.aLeaves.length) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let index (i : Fin T.order.length) := (T.parent_index i).choose
  let F : O.OrderedForest T.seeds T.order :=
    ⟨fun i => (index i).val, fun i => (T.parent_index i).choose_spec.1,
      fun i => (T.parent_index i).choose_spec.2⟩
  obtain ⟨plan, hSlots⟩ := F.two_seed_slots (d := Q.d.val) (c := Q.c.val)
    (x := T.firstC.val) (y := T.firstD.val) (Q.opposite_ne Q.c Q.d).symm
    (Q.opposite_ne T.firstC Q.d).symm T.firstCChild T.firstDChild
  let name : Fin 8 → {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf} :=
    ![Q.u.val, Q.a.val, Q.b.val, Q.v.val, Q.c.val, Q.d.val, T.extraU.val, T.extraV.val]
  have hHead : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Perm [0, 3, 1, 6, 2, 7, 4, 5] := by decide
  have hHead' : (Q.special ++ [T.extraU.val, T.extraV.val]).Perm
      ([Q.u.val, Q.v.val, Q.a.val, T.extraU.val, Q.b.val, T.extraV.val] ++ [Q.c.val, Q.d.val]) := by
    simpa [name, RemainingSix.special] using hHead.map name
  have hPerm : T.vertices.Perm ([Q.u.val, Q.v.val] ++
      (([Q.a.val, T.extraU.val, Q.b.val, T.extraV.val] ++ (Q.aLeaves ++ Q.bLeaves)) ++
        ([Q.c.val, Q.d.val] ++ T.order))) := by
    have h₁ := hHead'.append_right (T.order ++ (Q.aLeaves ++ Q.bLeaves))
    have h₂ := (List.perm_append_comm (l₁ := [Q.c.val, Q.d.val] ++ T.order)
      (l₂ := Q.aLeaves ++ Q.bLeaves)).append_left
        [Q.u.val, Q.v.val, Q.a.val, T.extraU.val, Q.b.val, T.extraV.val]
    rw [T.vertices_split]
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  exact rootedInteger_of_remaining_two_chart hG hLeaf O Q.u.val Q.v.val Q.a.val Q.b.val Q.c.val Q.d.val
    T.extraU.val T.extraV.val T.order Q.aLeaves Q.bLeaves F plan hSlots
    Q.parent_u Q.parent_v Q.parent_a Q.parent_b Q.parent_c Q.parent_d
    T.extraUChild T.extraVChild (fun w hw => ((Q.aLeaves_mem w).mp hw).1)
    (fun w hw => ((Q.bLeaves_mem w).mp hw).1) hOrder (hPerm.nodup_iff.mp T.vertices_nodup)
    (fun w => hPerm.mem_iff.mp (T.vertices_mem w))

theorem rootedInteger_of_remaining_two_children {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (Q : O.RemainingSix) (T : Q.TwoEach) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  by_cases h : Q.bLeaves.length ≤ Q.aLeaves.length
  · exact rootedInteger_of_remaining_two_oriented hG hLeaf O Q T h
  · exact rootedInteger_of_remaining_two_oriented hG hLeaf O Q.flip T.flip
      (by simpa only [Q.flip_aLeaves, Q.flip_bLeaves] using (le_of_lt (lt_of_not_ge h)))

end Lax902677Proofs

end

/-! ## Remaining One Graph -/

section

/-!
Apply the exceptional one-child construction to actual edges, once its
ordered descendant forest and the two lists of remaining leaf children are
given.
-/

namespace Lax902677Proofs

open RootedOrientation RootedChains ShallowBranches RemainingRooted

theorem rootedInteger_of_remaining_one_chart {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v a b c d : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (older aLeaves bLeaves : List {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (F : O.OrderedForest [v, d, c] older)
    (hu : O.parent u = belowLeafRoot hLeaf) (hv : O.parent v = belowLeafRoot hLeaf)
    (ha : O.parent a = u.val) (hb : O.parent b = v.val)
    (hc : O.parent c = a.val) (hd : O.parent d = b.val)
    (hA : ∀ w ∈ aLeaves, O.parent w = a.val) (hB : ∀ w ∈ bLeaves, O.parent w = b.val)
    (hKeys : ([u, a, b, v, c, d] ++ (older ++ (aLeaves ++ bLeaves))).Nodup)
    (hCover : ∀ w, w ∈ [u, a, b, v, c, d] ++ (older ++ (aLeaves ++ bLeaves))) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let pOld := belowLeafRoot hLeaf
  let r := aLeaves.length
  let t := bLeaves.length
  let run := extremeRun 2 2 [2, -2, 1] F.slots
  let B := run.depth + 1
  let aValue := -B - 2
  let bValue := -B
  let uValue := run.high + (r + 1 : ℕ) * (B + 2) + (t : ℤ) * B
  let before := uValue + aValue
  let shifts := List.replicate r aValue ++ List.replicate t bValue
  let leaves := aLeaves ++ bLeaves
  let olderRows := (older.map Subtype.val).zip run.rows
  let leafRows := (leaves.map Subtype.val).zip (labels Int.add before shifts)
  let rows := [(pOld, (0 : ℤ)), (u.val, uValue), (a.val, aValue), (b.val, bValue),
    (v.val, 1), (c.val, 2), (d.val, -2)] ++ (olderRows ++ leafRows)
  have hOLen : (older.map Subtype.val).length = run.rows.length := by simp [run]
  have hLLen : (leaves.map Subtype.val).length = (labels Int.add before shifts).length := by
    simp [leaves, shifts, r, t]
  have hOFst : olderRows.map Prod.fst = older.map Subtype.val := List.map_fst_zip hOLen.le
  have hLFst : leafRows.map Prod.fst = leaves.map Subtype.val := List.map_fst_zip hLLen.le
  have hOSnd : olderRows.map Prod.snd = run.rows := List.map_snd_zip hOLen.ge
  have hLSnd : leafRows.map Prod.snd = labels Int.add before shifts := List.map_snd_zip hLLen.ge
  have hRowsFst : rows.map Prod.fst = pOld ::
      ([u, a, b, v, c, d] ++ (older ++ (aLeaves ++ bLeaves))).map Subtype.val := by
    simp only [rows, List.map_append, List.map_cons, hOFst, hLFst, leaves,
      List.cons_append, List.nil_append]
  have hTableKeys : (rows.map Prod.fst).Nodup := by
    rw [hRowsFst]
    refine List.nodup_cons.mpr ⟨?_, hKeys.map Subtype.val_injective⟩
    intro h
    obtain ⟨w, _, hw⟩ := List.mem_map.mp h
    exact w.property hw
  let old := rowLabel rows
  let label (w : V) : ℤ := if hw : w ≠ g then old ⟨w, hw⟩ else 0
  have hLabel (w : {x : V // x ≠ g}) : label w.val = old w := by
    change (if hw : w.val ≠ g then old ⟨w.val, hw⟩ else 0) = old w
    rw [dif_pos w.property]
  have hVal {w : {x : V // x ≠ g}} {value : ℤ} (h : (w, value) ∈ rows) : label w.val = value :=
    (hLabel w).trans (rowLabel_of_mem hTableKeys h)
  have hp0 : label p = 0 := hVal (w := pOld) (by simp [rows])
  have hU : label u.val.val = uValue := hVal (w := u.val) (by simp [rows])
  have hV : label v.val.val = 1 := hVal (w := v.val) (by simp [rows])
  have hAValue : label a.val.val = aValue := hVal (w := a.val) (by simp [rows])
  have hBValue : label b.val.val = bValue := hVal (w := b.val) (by simp [rows])
  have hC : label c.val.val = 2 := hVal (w := c.val) (by simp [rows])
  have hD : label d.val.val = -2 := hVal (w := d.val) (by simp [rows])
  have hOMap : older.map (fun w => label w.val.val) = run.rows := by
    have h := rowLabel_map_of_rows hTableKeys (localRows := olderRows)
      (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw))
    rw [hOFst, hOSnd] at h
    simpa only [List.map_map, Function.comp_def, hLabel] using h
  have hLMap : leaves.map (fun w => label w.val.val) = labels Int.add before shifts := by
    have h := rowLabel_map_of_rows hTableKeys (localRows := leafRows)
      (fun w hw => List.mem_append_right _ (List.mem_append_right _ hw))
    rw [hLFst, hLSnd] at h
    simpa only [List.map_map, Function.comp_def, hLabel] using h
  have hLParent : leaves.map (fun w => label (O.parent w).val) = shifts := by
    have ha' : aLeaves.map (fun w => label (O.parent w).val) = List.replicate r aValue := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro w hw
      rw [hA w hw, hAValue]
      rfl
    have hb' : bLeaves.map (fun w => label (O.parent w).val) = List.replicate t bValue := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro w hw
      rw [hB w hw, hBValue]
      rfl
    simp only [leaves, shifts, List.map_append, ha', hb']
  let colour (w : {w : {x : V // x ≠ g} // w ≠ pOld}) := label w.val.val + label (O.parent w).val
  have hLColours : leaves.map colour = colours Int.add before shifts := by
    change leaves.map (fun w => Int.add (label w.val.val) (label (O.parent w).val)) = _
    rw [map_endpoint_sums _ Int.add, hLMap, hLParent, colours_eq_zip_labels]
  have hOColours : older.map colour = run.colours := by
    apply F.edge_colours (fun w => label w.val) 2 2 [2, -2, 1]
    · simp only [List.map_cons, Function.comp_def, hV, hD, hC]
      rfl
    · exact hOMap
  have hCu : colour u = uValue := by
    change label u.val.val + label (O.parent u).val = uValue
    rw [hu, hU, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCv : colour v = 1 := by
    change label v.val.val + label (O.parent v).val = 1
    rw [hv, hV, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCa : colour a = before := by
    change label a.val.val + label (O.parent a).val = uValue + aValue
    rw [ha, hAValue, hU, add_comm]
  have hCb : colour b = 1 + bValue := by
    change label b.val.val + label (O.parent b).val = 1 + bValue
    rw [hb, hBValue, hV, add_comm]
  have hCc : colour c = aValue + 2 := by
    change label c.val.val + label (O.parent c).val = aValue + 2
    rw [hc, hC, hAValue, add_comm]
  have hCd : colour d = bValue - 2 := by
    change label d.val.val + label (O.parent d).val = bValue - 2
    rw [hd, hD, hBValue]
    omega
  let ordering := [u, d, c, v, a] ++ (leaves ++ ([b] ++ older))
  have hOrdering (w : {w : {x : V // x ≠ g} // w ≠ pOld}) : w ∈ ordering := by
    have h := hCover w
    simp only [ordering, leaves, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  have hVertices (w : {x : V // x ≠ g}) : w ∈ rows.map Prod.fst := by
    rw [hRowsFst]
    by_cases he : w = pOld
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Subtype.val) (hCover ⟨w, he⟩))
  have hValues : (rows.map Prod.fst).map (fun w => label w.val) =
      [0, uValue, aValue, bValue, 1, 2, -2] ++ (run.rows ++ labels Int.add before shifts) := by
    have hEval : (rows.map Prod.fst).map (fun w => label w.val) = rows.map Prod.snd :=
      (List.map_congr_left (fun w _ => hLabel w)).trans (map_rowLabel hTableKeys)
    rw [hEval]
    simp only [rows, List.map_append, List.map_cons, List.map_nil, hOSnd, hLSnd]
  have hColours : 0 :: ordering.map colour = [0, uValue, bValue - 2, aValue + 2, 1] ++
      ((before :: colours Int.add before shifts) ++ ((1 + bValue) :: run.colours)) := by
    simp only [ordering, List.map_append, List.map_cons, hCu, hCd, hCc, hCv,
      hCa, hCb, hOColours, hLColours, List.cons_append, List.nil_append]
  have hSchedule : ValidSlots 3 F.slots := F.slots_valid
  have cert := remaining_one_child F.slots hSchedule r t
  change ([0, uValue, aValue, bValue, 1, 2, -2] ++ (run.rows ++ labels Int.add before shifts)).Nodup ∧
    ([0, uValue, bValue - 2, aValue + 2, 1] ++
      ((before :: colours Int.add before shifts) ++ ((1 + bValue) :: run.colours))).Perm
      ([0, uValue, aValue, bValue, 1, 2, -2] ++ (run.rows ++ labels Int.add before shifts)) at cert
  rw [← hValues, ← hColours] at cert
  exact ⟨label, rootedInteger_of_belowLeaf_double_zero hG hLeaf label (by simp [label]) hp0 O
    (rows.map Prod.fst) hVertices ordering hOrdering cert.1 cert.2, hp0⟩

theorem rootedInteger_of_remaining_one_child {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (Q : O.RemainingSix)
    (hOnly : ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
      O.parent w = Q.u.val.val → w = Q.a.val) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let index (i : Fin Q.older.length) := (Q.older_parent_index_one_child hOnly i).choose
  let F : O.OrderedForest Q.seeds Q.older :=
    ⟨fun i => (index i).val, fun i => (Q.older_parent_index_one_child hOnly i).choose_spec.1,
      fun i => (Q.older_parent_index_one_child hOnly i).choose_spec.2⟩
  exact rootedInteger_of_remaining_one_chart hG hLeaf O Q.u.val Q.v.val Q.a.val Q.b.val Q.c.val Q.d.val
    Q.older Q.aLeaves Q.bLeaves F Q.parent_u Q.parent_v Q.parent_a Q.parent_b Q.parent_c Q.parent_d
    (fun w hw => ((Q.aLeaves_mem w).mp hw).1) (fun w hw => ((Q.bLeaves_mem w).mp hw).1)
    Q.vertices_nodup Q.vertices_mem

end Lax902677Proofs

end

/-! ## Below Leaf Residual Cases -/

section

/-!
Once the root's neighbour has two nonshallow branches and their children do
not fork, dispatch the two exceptional constructions and expose the strict
child pairing used by the other case.
-/

namespace Lax902677Proofs

open RootedOrientation

theorem rootedInteger_of_residual_or_strict_pairs {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (hne : u ≠ v) (hBranches : ∀ s : O.Branch, s = u ∨ s = v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
      (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    (∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0) ∨
      ∃ pair : ChildPairs (O.children u.val.val) (O.children v.val.val) (fun w => O.Internal w.val),
        pair.HasStrictWitness := by
  rcases O.remaining_or_strict_pairs u v hne hBranches hu hv huDeep hvDeep hNoFork with
    ⟨Q, hOnly⟩ | ⟨Q, ⟨T⟩⟩ | hPairs
  · exact Or.inl (rootedInteger_of_remaining_one_child hG hLeaf O Q hOnly)
  · exact Or.inl (rootedInteger_of_remaining_two_children hG hLeaf O Q T)
  · exact Or.inr hPairs

theorem rootedInteger_of_no_child_fork_or_pruned_pairs {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (hne : u ≠ v)
    (hu : O.Internal u.val.val) (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val)
    (huDeep : ¬ O.ShallowAt u.val.val) (hvDeep : ¬ O.ShallowAt v.val.val)
    (hNoFork : ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
      (O.parent w = u.val.val ∨ O.parent w = v.val.val) → ¬ O.Fork w.val) :
    let coreO := secondZeroCoreOrientation hG hLeaf O
    let U := secondZeroCoreBranch hG hLeaf O u hu
    let W := secondZeroCoreBranch hG hLeaf O v hv
    (∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0) ∨
      ∃ pair : ChildPairs (coreO.children U.val.val) (coreO.children W.val.val)
        (fun w => coreO.Internal w.val), pair.HasStrictWitness := by
  dsimp only
  let coreO := secondZeroCoreOrientation hG hLeaf O
  let U := secondZeroCoreBranch hG hLeaf O u hu
  let W := secondZeroCoreBranch hG hLeaf O v hv
  have hNe' : U ≠ W := fun h => hne (congrArg (secondZeroForgetBranch hG hLeaf O) h)
  have hBranches := secondZeroCoreBranches_cover hG hLeaf O u v hu hv hOther
  have hU : coreO.Internal U.val.val := (secondZeroCoreOrientation_internal hG hLeaf O U.val).mpr hu
  have hW : coreO.Internal W.val.val := (secondZeroCoreOrientation_internal hG hLeaf O W.val).mpr hv
  have hUDeep : ¬ coreO.ShallowAt U.val.val :=
    fun h => huDeep (secondZeroCoreOrientation_shallow_imp hG hLeaf O U.val h)
  have hWDeep : ¬ coreO.ShallowAt W.val.val :=
    fun h => hvDeep (secondZeroCoreOrientation_shallow_imp hG hLeaf O W.val h)
  have hNoFork' (w : SecondZeroBelowNode hLeaf)
      (hw : coreO.parent w = U.val.val ∨ coreO.parent w = W.val.val) : ¬ coreO.Fork w.val := by
    intro hf
    have hParent : O.parent (secondZeroBelowForgetNode hLeaf w) = u.val.val ∨
        O.parent (secondZeroBelowForgetNode hLeaf w) = v.val.val := by
      rcases hw with h | h
      · exact Or.inl (congrArg secondZeroBelowForget h)
      · exact Or.inr (congrArg secondZeroBelowForget h)
    exact hNoFork _ hParent (secondZeroCoreOrientation_fork_imp hG hLeaf O w hf)
  rcases rootedInteger_of_residual_or_strict_pairs (secondZeroCore_isTree hG g p) (secondZeroCoreG_leaf hLeaf)
      coreO U W hNe' hBranches hU hW hUDeep hWDeep hNoFork' with ⟨label, hLabel, hZero⟩ | hPairs
  · exact Or.inl (restore_from_secondZeroCore hLeaf label hLabel hZero)
  · exact Or.inr hPairs

/-- The only remaining inputs for the count-two case are the two applications
of the two-chain construction. -/
theorem rootedBelowLeaf_two_of_fork_and_strict_pairs
    (forkCase : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ g p (hLeaf : IsLeafAt G g p)
      (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch),
      u ≠ v → O.Internal u.val.val → O.Internal v.val.val →
      (∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val) →
      ∀ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
        O.parent w = u.val.val → O.Fork w.val → ∃ label, IsRootedIntegerLabelling G g label)
    (strictCase : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ g p (hLeaf : IsLeafAt G g p)
      (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch),
      u ≠ v → (∀ b : O.Branch, b = u ∨ b = v) →
      ∀ pair : ChildPairs (O.children u.val.val) (O.children v.val.val) (fun w => O.Internal w.val),
        pair.HasStrictWitness → ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0) :
    RootedBelowLeafCompletion 2 := by
  classical
  apply rootedBelowLeaf_two_of_nonshallow
  intro V _ G hG g p hLeaf O u v hne hu hv hOther huDeep hvDeep
  by_cases hFork : ∃ w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf},
    (O.parent w = u.val.val ∨ O.parent w = v.val.val) ∧ O.Fork w.val
  · obtain ⟨w, hParent | hParent, hf⟩ := hFork
    · exact forkCase V G hG g p hLeaf O u v hne hu hv hOther w hParent hf
    · exact forkCase V G hG g p hLeaf O v u hne.symm hv hu
        (fun b hbV hbU => hOther b hbU hbV) w hParent hf
  have hNoFork (w : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
      (hw : O.parent w = u.val.val ∨ O.parent w = v.val.val) : ¬ O.Fork w.val :=
    fun h => hFork ⟨w, hw, h⟩
  rcases rootedInteger_of_no_child_fork_or_pruned_pairs hG hLeaf O u v hne hu hv hOther
    huDeep hvDeep hNoFork with ⟨label, hLabel, _⟩ | ⟨pair, hPair⟩
  · exact ⟨label, hLabel⟩
  · let coreO := secondZeroCoreOrientation hG hLeaf O
    let U := secondZeroCoreBranch hG hLeaf O u hu
    let W := secondZeroCoreBranch hG hLeaf O v hv
    have hNe' : U ≠ W := fun h => hne (congrArg (secondZeroForgetBranch hG hLeaf O) h)
    have hBranches := secondZeroCoreBranches_cover hG hLeaf O u v hu hv hOther
    obtain ⟨old, hOld, hOldZero⟩ := strictCase _ (secondZeroCore G g p) (secondZeroCore_isTree hG g p)
      _ _ (secondZeroCoreG_leaf hLeaf) coreO U W hNe' hBranches pair hPair
    obtain ⟨label, hLabel, _⟩ := restore_from_secondZeroCore hLeaf old hOld hOldZero
    exact ⟨label, hLabel⟩

end Lax902677Proofs

end
