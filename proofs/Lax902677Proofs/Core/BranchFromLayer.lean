import Lax902677Proofs.Core.BranchStart
import Lax902677Proofs.Core.LightBranches
import Lax902677Proofs.Core.OrdinaryBudget
import Lax902677Proofs.Core.OrdinaryDomain
import Lax902677Proofs.Core.OrdinaryLightProfile
import Lax902677Proofs.Core.OrdinaryProfile
import Lax902677Proofs.Core.PlaceSchedule
import Lax902677Proofs.Core.ProfileRankSeed
import Lax902677Proofs.Core.TrunkGeometry

/-! ## Branch Geometry -/

section

/-! Lift the dominant positive layer of the skeleton to disjoint
bounded branch blocks in the original tree. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

theorem dominant_branches_in_original {core : Set V} [Fintype core]
    (hRoot : P.root ∈ core) (hClosed : ∀ v ∈ core, P.parent v ∈ core)
    (trunk : Finset core) (hTrunk : (P.restrict core hRoot hClosed).root ∈ trunk)
    {i K : ℕ} (hi : 0 < i) (ambient : Finset V)
    (hTrunkClosed : ∀ v ∈ trunk, 0 < (P.restrict core hRoot hClosed).depth v →
      (P.restrict core hRoot hClosed).parent v ∈ trunk)
    (hDom : ordinaryDepth*(Finset.univ.filter (fun v : core =>
        (P.restrict core hRoot hClosed).layer hTrunk v < i)).card ≤
      (Finset.univ.filter (fun v : core => (P.restrict core hRoot hClosed).layer hTrunk v = i)).card)
    (hSmall : 2*ambient.card ≤ (K+1)*
      (Finset.univ.filter (fun v : core => (P.restrict core hRoot hClosed).layer hTrunk v = i)).card)
    (hAmbient : ∀ v : core, (P.restrict core hRoot hClosed).layer hTrunk v = i →
      P.descendantSet v.val ⊆ ambient) :
    let Q := P.restrict core hRoot hClosed
    let D := trunk.image Subtype.val
    let hD : P.root ∈ D := Finset.mem_image_of_mem Subtype.val hTrunk
    let roots := (Finset.univ.filter (fun v : core => Q.layer hTrunk v = i)).image Subtype.val
    let fixed := (Finset.univ.filter (fun v : core => Q.layer hTrunk v < i)).image Subtype.val
    ∃ retained : Finset V, retained ⊆ roots ∧ roots.card ≤ 2*retained.card ∧
      (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧ P.parent v ∈ fixed ∧ P.layer hD v = i) ∧
      (retained : Set V).PairwiseDisjoint P.descendantSet ∧
      ordinaryDepth*fixed.card ≤ roots.card ∧
      ∃ blocks : SiblingBlocks retained P.parent 8, roots.card ≤ 400*blocks.blocks.card := by
  classical
  intro Q D hD roots fixed
  have hDclosed (v : V) (hv : v ∈ D) (hp : 0 < P.depth v) : P.parent v ∈ D := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem Subtype.val (hTrunkClosed w hw hp)
  have hRootCard : roots.card = (Finset.univ.filter (fun v : core => Q.layer hTrunk v = i)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hFixedCard : fixed.card = (Finset.univ.filter (fun v : core => Q.layer hTrunk v < i)).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hProper (v : V) (hv : v ∈ roots) : P.layer hD v = i := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (P.restrict_layer core hRoot hClosed trunk hTrunk w).trans (Finset.mem_filter.mp hw).2
  have hParent (v : V) (hv : v ∈ roots) : P.parent v ∈ fixed := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    have hLayer := (Finset.mem_filter.mp hw).2
    have hOut : w ∉ trunk := fun hn => (Nat.ne_of_gt hi)
      (hLayer.symm.trans ((Q.layer_zero_iff hTrunk w).mpr hn))
    have hPar := Q.layer_parent hTrunk hOut
    exact Finset.mem_image_of_mem Subtype.val
      (show Q.parent w ∈ Finset.univ.filter (fun u => Q.layer hTrunk u < i) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have hRegion (v : V) (hv : v ∈ roots) : P.descendantSet v ⊆ ambient := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact hAmbient w (Finset.mem_filter.mp hw).2
  have hDom' : ordinaryDepth*fixed.card ≤ roots.card := by
    rw [hFixedCard,hRootCard]
    exact hDom
  have hSmall' : 2*ambient.card ≤ (K+1)*roots.card := by rw [hRootCard]; exact hSmall
  obtain ⟨retained,hRet,hHalf,hCap,hDis⟩ :=
    P.bounded_layer_branches_in hD hDclosed roots ambient hi hProper hRegion hSmall'
  obtain ⟨blocks⟩ := exists_sibling_blocks retained P.parent (by decide : 0 < 8)
  have hSites : (retained.image P.parent).card ≤ fixed.card :=
    Finset.card_le_card (fun _ h => by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact hParent v (hRet hv))
  have hCount := blocks.count.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hSites) _)
  exact ⟨retained,hRet,hHalf,fun v hv => ⟨hCap v hv,hParent v (hRet hv),hProper v (hRet hv)⟩,
    hDis,hDom',blocks,enough_sibling_places hDom' hHalf hCount⟩

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Ordinary Places -/

section

/-! Select a dominant family of path windows or sibling branches in each
large tree of the ordinary hub profile. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core) (hClosed : ∀ v ∈ core, P.parent v ∈ core)

theorem original_trunk_parent (H ends : Finset core)
    (v : V) (hv : v ∈ ((P.restrict core hRoot hClosed).trunk H ends).image Subtype.val)
    (hp : 0 < P.depth v) :
    P.parent v ∈ ((P.restrict core hRoot hClosed).trunk H ends).image Subtype.val := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem Subtype.val ((P.restrict core hRoot hClosed).trunk_parent hw hp)

noncomputable def priorCore (trunk : Finset core) (hg : (P.restrict core hRoot hClosed).root ∈ trunk) (i : ℕ) :
    Finset core :=
  Finset.univ.filter (fun v => (P.restrict core hRoot hClosed).layer hg v < i)

theorem priorCore_parent (trunk : Finset core)
    (hg : (P.restrict core hRoot hClosed).root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, 0 < (P.restrict core hRoot hClosed).depth v →
      (P.restrict core hRoot hClosed).parent v ∈ trunk)
    {i : ℕ} {v : core} (hv : v ∈ P.priorCore hRoot hClosed trunk hg i)
    (hp : 0 < P.depth v.val) :
    (P.restrict core hRoot hClosed).parent v ∈ P.priorCore hRoot hClosed trunk hg i := by
  let Q := P.restrict core hRoot hClosed
  have hL := (Finset.mem_filter.mp hv).2
  change Q.layer hg v < i at hL
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change Q.layer hg (Q.parent v) < i
  by_cases h : v ∈ trunk
  · exact ((Q.layer_zero_iff hg (Q.parent v)).mpr (hTrunk v h hp)).symm ▸
      (show 0 < i from Nat.zero_lt_of_lt hL)
  · have hPar := Q.layer_parent hg h
    omega

end Lax902677Proofs.Compact.ParentDepth

namespace Lax902677Proofs.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def ordinaryHullLimit (L : ℕ) : ℕ :=
  800*(L+1)*(2*ordinaryDenominator)

theorem select_ordinary_places (i L : ℕ) (hT : (G i).IsTree) (j : Fin profile.count)
    (hHub : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    [Fintype (skeletonVertices (G i))]
    (H ends : Finset (skeletonVertices (G i))) (r : ℕ)
    (hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ profile.distinguished i L) :
    let g := profile.hubs i j
    let P := ParentDepth.ofTree hT g
    let Q := ParentDepth.skeletonOrientation hT (hHub j)
    let D := Q.trunk H ends
    let hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    let hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
    let d := (Finset.univ.filter (fun v => Q.layer hD v = r)).card
    let K := ordinaryHullLimit L
    let ambient := profile.lightAmbient i L (g := g) hT
    let main := D.image Subtype.val
    let mainRoot : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
    (ordinaryDepth+1)*ends.card ≤ D.card →
    ordinaryDepth*(H.card+(Finset.univ.filter (fun v => Q.layer hD v < r)).card) ≤ d →
    (profile.coreVertices i).card ≤ 2*ordinaryDenominator*d →
    1000 ≤ d →
    (r = 0 ∧ ∃ retained : Finset (skeletonVertices (G i) × ℕ),
      ∃ hSplit : Q.root ∈ Q.splitVertices D H,
        retained ⊆ Q.pathPlaces hSplit ∧ d ≤ 400*retained.card ∧
        ordinaryDepth*(Q.fixedShort hSplit).card ≤ 300*d ∧
        (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j)
          (ParentDepth.ofTree_skeleton_closed hT (hHub j)) s)).card ≤ K ∧
          P.sideHull mainRoot (P.fullWindow (hHub j) (ParentDepth.ofTree_skeleton_closed hT (hHub j)) s) ⊆ ambient) ∧
        (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint
          (P.fullWindow (hHub j) (ParentDepth.ofTree_skeleton_closed hT (hHub j)))) ∨
    (0 < r ∧ ∃ retained : Finset (Fin (n i)),
      (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧
        P.parent v ∈ (P.priorCore (hHub j) (ParentDepth.ofTree_skeleton_closed hT (hHub j)) D hD r).image Subtype.val ∧
        P.layer mainRoot v = r ∧ v ∈ skeletonVertices (G i) ∧ P.descendantSet v ⊆ ambient) ∧
      (retained : Set (Fin (n i))).PairwiseDisjoint P.descendantSet ∧
      ∃ blocks : SiblingBlocks retained P.parent 8, d ≤ 400*blocks.blocks.card) := by
  classical
  intro g P Q D hHg hD d K ambient main mainRoot hEnds hDom hCore hLarge
  let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
  have hAmbient : ambient.card ≤ (L+1)*(profile.coreVertices i).card :=
    profile.lightAmbient_card i L hT (hHub j)
  have hMainCore : main ⊆ profile.coreVertices i := by
    rintro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (profile.core_mem_iff i _).mpr w.property
  have hDist : profile.distinguished i L ⊆ main := by
    intro w hw
    let v : skeletonVertices (G i) := ⟨w,
      (profile.core_mem_iff i _).mp (profile.distinguished_subset_core i L hHub hw)⟩
    exact Finset.mem_image_of_mem Subtype.val (Q.terminals_in_trunk
      (Finset.mem_union_left _ ((hH v).mpr hw)))
  have hLight (v : Fin (n i)) (hv : v ∉ profile.coreVertices i) :
      v ∈ Finset.univ \ profile.coreVertices i ∧ P.parent v ∈ profile.coreVertices i :=
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩,(profile.parent_leaf i hT (hHub j) hv).2⟩
  have hRootCard : 2*ambient.card ≤ (K/400)*d := by
    have hh := Nat.mul_le_mul_left (2*(L+1)) hCore
    have ha := Nat.mul_le_mul_left 2 hAmbient
    apply ha.trans
    calc
      2*((L+1)*(profile.coreVertices i).card) = (2*(L+1))*(profile.coreVertices i).card := by ring
      _ ≤ (2*(L+1))*(2*ordinaryDenominator*d) := hh
      _ = (K/400)*d := by
        have he : K = 400*(2*(L+1)*(2*ordinaryDenominator)) := by dsimp [K,ordinaryHullLimit]; ring
        rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 400)]
        ring
  by_cases hR : r = 0
  · have hNE : (Finset.univ.filter (fun v => Q.layer hD v = r)) = D := by
      ext v
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hR,Q.layer_zero_iff]
    have hDCard : d = D.card := congrArg Finset.card hNE
    let hSplit : Q.root ∈ Q.splitVertices D H := Finset.mem_union_left _ (Finset.mem_union_left _ hHg)
    have hDH : ordinaryDepth*H.card ≤ D.card := by
      rw [← hDCard]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hDom
    have hSize := Q.trunk_case_budget H ends hHg H.card le_rfl hDH hEnds (hDCard ▸ hLarge)
    have hAvg : 2*ambient.card ≤ (K+1)*(Q.pathPlaces hSplit).card := by
      apply hRootCard.trans
      rw [hDCard]
      have hh := Nat.mul_le_mul_left (K/400) hSize.2
      refine hh.trans ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left (K/400) (by decide : 200 ≤ 400)).trans
        ((Nat.div_mul_le_self K 400).trans (Nat.le_succ _)))
    have hWindow (s : skeletonVertices (G i) × ℕ) (hs : s ∈ Q.pathPlaces hSplit) :
        P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ ambient := by
      apply P.sideHull_in_lightPool mainRoot hMainCore hDist _ hLight
      have hEq : H.image Subtype.val = profile.distinguished i L := by
        ext x
        constructor
        · rintro he
          obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
          exact (hH w).mp hw
        · intro hx
          let w : skeletonVertices (G i) := ⟨x,
            (profile.core_mem_iff i _).mp (profile.distinguished_subset_core i L hHub hx)⟩
          exact Finset.mem_image_of_mem Subtype.val ((hH w).mpr hx)
      rw [← hEq]
      exact P.fullWindow_avoids_distinguished (hHub j) closed hSplit hs
    obtain ⟨ret,hRet,hCount,hBudget,hBound,hDis⟩ :=
      P.dominant_trunk_windows_in_original (hHub j) closed H ends hHg H.card le_rfl hDH hEnds
        (hDCard ▸ hLarge) ambient K hWindow hAvg
    exact Or.inl ⟨hR,ret,hSplit,hRet,hDCard.symm ▸ hCount,hDCard.symm ▸ hBudget,
      fun s hs => ⟨hBound s hs,hWindow s (hRet hs)⟩,hDis⟩
  · have hRpos : 0 < r := Nat.pos_of_ne_zero hR
    have hAvg : 2*ambient.card ≤ (K+1)*d :=
      hRootCard.trans (Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans (Nat.le_succ _)))
    have hDom' := (Nat.mul_le_mul_left ordinaryDepth (Nat.le_add_left _ H.card)).trans hDom
    have hBelow (v : skeletonVertices (G i)) (hv : Q.layer hD v = r) :
        P.descendantSet v.val ⊆ ambient := by
      apply P.outside_branch_in_lightPool (P.original_trunk_parent (hHub j) closed H ends) hDist hLight
        ((profile.core_mem_iff i _).mpr v.property)
      rintro hIn
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hIn
      exact hR (hv.symm.trans ((Q.layer_zero_iff hD v).mpr ((Subtype.ext he : w = v) ▸ hw)))
    obtain ⟨ret,hRet,hHalf,hBound,hDis,hFixed,blocks,hNum⟩ :=
      P.dominant_branches_in_original (hHub j) closed D hD hRpos ambient
        (fun _ hv hPos => Q.trunk_parent hv hPos) hDom' hAvg hBelow
    have hh : ((Finset.univ.filter (fun v : skeletonVertices (G i) => Q.layer hD v = r)).image
        Subtype.val).card = d :=
      Finset.card_image_of_injective _ Subtype.val_injective
    refine Or.inr ⟨hRpos,ret,?_,hDis,blocks,hh ▸ hNum⟩
    intro v hv
    obtain ⟨a,b,c⟩ := hBound v hv
    refine ⟨a,b,c,?_⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (hRet hv)
    exact ⟨w.property,hBelow w (Finset.mem_filter.mp hw).2⟩

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Ordinary Initial Allocation -/

section

/-! Combine the dominant graph geometry with its actual initial labels
and the exact repair-place allocation. -/

namespace Lax902677Proofs.Compact.HubProfile

open RankedAffine
open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

attribute [local irreducible] ordinaryDepth ordinaryDenominator

theorem ordinary_initial_allocation (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (hHub : ∀ j, p.hubs i j ∈ skeletonVertices (G i))
    [Fintype (skeletonVertices (G i))]
    (H ends : Finset (skeletonVertices (G i))) (r : ℕ)
    (hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ p.distinguished i L)
    (initial : RankedPartial (p.hubs i j) (orientationChild i hT (p.hubs i j))
      (p.hubVertices i) (p.hubVertices i) ∅)
    (C : ℕ) (hC : ∀ j', |initial.label (p.hubs i j')| ≤ (C:ℤ)) (saved : ℕ) (hSaved : saved ≤ 1) :
    let g := p.hubs i j
    let P := ParentDepth.ofTree hT g
    let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
    let Q := ParentDepth.skeletonOrientation hT (hHub j)
    let D := Q.trunk H ends
    let hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    let hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
    let d := (Finset.univ.filter (fun v => Q.layer hD v = r)).card
    let K := ordinaryHullLimit L
    let main := D.image Subtype.val
    let mainRoot : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
    let h := (p.offHubVertices i).card
    let B := ordinaryMagnitudeBound p.count 0+C
    (ordinaryDepth+1)*ends.card ≤ D.card →
    ordinaryDepth*(H.card+(Finset.univ.filter (fun v => Q.layer hD v < r)).card) ≤ d →
    (p.coreVertices i).card ≤ 2*ordinaryDenominator*d →
    10000 ≤ d →
    (r = 0 ∧ ∃ retained : Finset (skeletonVertices (G i) × ℕ),
      ∃ hSplit : Q.root ∈ Q.splitVertices D H,
        let fixed := (Q.fixedShort hSplit).image Subtype.val
        ∃ table : p.InitialOrdinaryTable i L hT j fixed (initial.label ∘ p.hubs i)
          (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
        ∃ A : ReservedPlaces retained table.requests.claims.length saved,
          retained ⊆ Q.pathPlaces hSplit ∧ d ≤ 800*A.remaining.card ∧
          (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j) closed s)).card ≤ K ∧
            P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ p.lightAmbient i L (g := g) hT) ∧
          (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint (P.fullWindow (hHub j) closed)) ∨
    (0 < r ∧ ∃ retained : Finset (Fin (n i)), ∃ blocks : SiblingBlocks retained P.parent 8,
      let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
      ∃ table : p.InitialOrdinaryTable i L hT j fixed (initial.label ∘ p.hubs i)
        (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
      ∃ A : ReservedPlaces blocks.blocks table.requests.claims.length saved,
        (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧ P.parent v ∈ fixed ∧ P.layer mainRoot v = r ∧
          v ∈ skeletonVertices (G i) ∧ P.descendantSet v ⊆ p.lightAmbient i L (g := g) hT) ∧
        (retained : Set (Fin (n i))).PairwiseDisjoint P.descendantSet ∧ d ≤ 800*A.remaining.card) := by
  classical
  intro g P closed Q D hHg hD d K main mainRoot h B hEnds hDom hCore hLarge
  have hDist : H.image Subtype.val = p.distinguished i L := by
    ext v
    constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (hH w).mp hw
    · intro hv
      let w : skeletonVertices (G i) := ⟨v,
        (p.core_mem_iff i v).mp (p.distinguished_subset_core i L hHub hv)⟩
      exact Finset.mem_image_of_mem Subtype.val ((hH w).mpr hv)
  have hLift (F : Finset (skeletonVertices (G i))) : F.image Subtype.val ⊆ p.coreVertices i := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
    exact (p.core_mem_iff i _).mpr w.property
  rcases p.select_ordinary_places i L hT j hHub H ends r hH hEnds hDom hCore (le_trans (by decide : 1000 ≤ 10000) hLarge) with
    ⟨hr,ret,hSplit,hRet,hRCount,hFixCount,hHull,hDis⟩|⟨hr,ret,hHull,hDis,blocks,hRCount⟩
  · let fixed := (Q.fixedShort hSplit).image Subtype.val
    have hSub : p.distinguished i L ⊆ fixed := by
      rw [← hDist]
      exact Finset.image_subset_image (fun v hv => Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
    obtain ⟨tab⟩ := p.exists_initial_ordinary_table i L hT j (hHub j) fixed (hLift _) hSub initial C hC
    have hFix : ordinaryDepth*fixed.card ≤ 300*d := by
      dsimp only [fixed]
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hFixCount
    obtain ⟨A,hA⟩ := closing_places_after_repairs ret hLarge hFix hRCount tab.repairCount hSaved
    exact Or.inl ⟨hr,ret,hSplit,tab,A,hRet,hA,hHull,hDis⟩
  · let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
    have hSub : p.distinguished i L ⊆ fixed := by
      rw [← hDist]
      apply Finset.image_subset_image
      intro v hv
      have hd : v ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hv)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Q.layer_zero_iff hD v).mpr hd).symm ▸ hr⟩
    obtain ⟨tab⟩ := p.exists_initial_ordinary_table i L hT j (hHub j) fixed (hLift _) hSub initial C hC
    have hFix₀ : ordinaryDepth*fixed.card ≤ d := by
      dsimp only [fixed]
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ H.card)).trans hDom
    obtain ⟨A,hA⟩ := closing_places_after_repairs blocks.blocks hLarge
      (hFix₀.trans (by omega)) hRCount tab.repairCount hSaved
    exact Or.inr ⟨hr,ret,blocks,tab,A,hHull,hDis,hA⟩

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Ordinary Allocated -/

section

/-! On a growing skeleton with few heavy parents, construct the initial rows
and a disjoint supply of bounded places for every sufficiently large tree. -/

namespace Lax902677Proofs.Compact.HubProfile

open RankedAffine Filter BoundedSkeletonResidues
open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def OrdinaryAllocated (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (C saved M : ℕ) : Prop :=
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  ∃ hHub : ∀ a, p.hubs i a ∈ skeletonVertices (G i),
  ∃ (H ends : Finset (skeletonVertices (G i))) (r : ℕ),
  ∃ hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ p.distinguished i L,
    let g := p.hubs i j
    let P := ParentDepth.ofTree hT g
    let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
    let Q := ParentDepth.skeletonOrientation hT (hHub j)
    let D := Q.trunk H ends
    let hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    let hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
    let d := (Finset.univ.filter (fun v => Q.layer hD v = r)).card
    let K := ordinaryHullLimit L
    let main := D.image Subtype.val
    let mainRoot : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
    let h := (p.offHubVertices i).card
    let B := ordinaryMagnitudeBound p.count 0+C
    (∀ v, Q.layer hD v ≤ ordinaryDepth) ∧ r ≤ ordinaryDepth ∧
    (p.coreVertices i).card ≤ 2*ordinaryDenominator*d ∧ M ≤ d ∧
    (
    (r = 0 ∧ ∃ retained : Finset (skeletonVertices (G i) × ℕ),
      ∃ hSplit : Q.root ∈ Q.splitVertices D H,
        let fixed := (Q.fixedShort hSplit).image Subtype.val
        ∃ table : p.InitialOrdinaryTable i L hT j fixed shift
          (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
        ∃ A : ReservedPlaces retained table.requests.claims.length saved,
          retained ⊆ Q.pathPlaces hSplit ∧ d ≤ 800*A.remaining.card ∧
          (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j) closed s)).card ≤ K ∧
            P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ p.lightAmbient i L (g := g) hT) ∧
          (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint (P.fullWindow (hHub j) closed)) ∨
    (0 < r ∧ ∃ retained : Finset (Fin (n i)), ∃ blocks : SiblingBlocks retained P.parent 8,
      let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
      ∃ table : p.InitialOrdinaryTable i L hT j fixed shift
        (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
      ∃ A : ReservedPlaces blocks.blocks table.requests.claims.length saved,
        (∀ v ∈ retained, (P.descendantSet v).card ≤ K ∧ P.parent v ∈ fixed ∧ P.layer mainRoot v = r ∧
          v ∈ skeletonVertices (G i) ∧ P.descendantSet v ⊆ p.lightAmbient i L (g := g) hT) ∧
        (retained : Set (Fin (n i))).PairwiseDisjoint P.descendantSet ∧ d ≤ 800*A.remaining.card))

set_option maxHeartbeats 800000 in
theorem eventually_ordinary_allocated (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : p.SmallHeavy) (j : Fin p.count) (shift : Fin p.count → ℤ)
    (hZero : shift j=0) (hInj : Function.Injective shift)
    (hAvoid : ∀ {a b}, a ≠ j → b ≠ j → a ≠ b → ∀ c, shift a+shift b ≠ shift c)
    (hPair : ∀ {a b c d}, a ≠ j → b ≠ j → c ≠ j → d ≠ j → a ≠ b → c ≠ d →
      shift a+shift b = shift c+shift d → SameEndpoints (a,b) (c,d))
    (C saved : ℕ) (hC : ∀ a, |shift a| ≤ (C:ℤ)) (hSaved : saved ≤ 1) :
    ∃ L, ∀ M, ∀ᶠ i in atTop, p.OrdinaryAllocated i L (hTree i) j shift C saved M := by
  classical
  obtain ⟨L,hTrunk⟩ := p.eventually_ordinary_trunk hn hTree hGrowing hFew j 10000
  refine ⟨L,fun M => ?_⟩
  filter_upwards [hTrunk,p.eventually_hubs_in_skeleton hn,
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator*M)] with i hT hHub hM
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  obtain ⟨hr,H,ends,r,hg,hH,hR,_,hEnds,hLayers,hDom,hLarge,hCore⟩ := hT
  let child := orientationChild i (hTree i) (p.hubs i j)
  let initial : RankedPartial (p.hubs i j) child (p.hubVertices i) (p.hubVertices i) ∅ :=
    RankedPartial.prescribe _ _ _ _ (embeddedHubLabel (p.hubs i) shift)
      ((embeddedHubLabel_apply (p.hubs i) shift j).trans hZero)
      (embeddedHubKeyValues_injective (p.hubs i) shift j hInj hAvoid hPair)
  have hInitial : initial.label ∘ p.hubs i=shift :=
    funext (fun a => embeddedHubLabel_apply (p.hubs i) shift a)
  have hSize := (p.coreVertices_card i).le.trans hCore
  have hD := Nat.le_of_mul_le_mul_left (hM.trans hCore)
    (Nat.mul_pos (by decide : 0 < 2) ordinaryDenominator_pos)
  have hAlloc := p.ordinary_initial_allocation i L (hTree i) j hHub H ends r hH initial C
    (fun a => by rw [show initial.label (p.hubs i a)=shift a from congrFun hInitial a]; exact hC a)
    saved hSaved hEnds hDom hSize hLarge
  rw [hInitial] at hAlloc
  exact ⟨hHub,H,ends,r,hH,hLayers,hR,hSize,hD,hAlloc⟩

theorem eventually_ordinary_one_hub_allocated (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : p.SmallHeavy) (hk : p.count=1) (j : Fin p.count) :
    ∃ L, ∀ M, ∀ᶠ i in atTop, p.OrdinaryAllocated i L (hTree i) j (fun _ => 0) 0 0 M := by
  have hOnly (a : Fin p.count) : a=j := Fin.ext (by omega)
  exact p.eventually_ordinary_allocated hn hTree hGrowing hFew j (fun _ => 0) rfl
    (fun a b _ => (hOnly a).trans (hOnly b).symm)
    (fun {a _} h => (h (hOnly a)).elim) (fun {a _ _ _} h => (h (hOnly a)).elim)
    0 0 (by simp) (by decide)

theorem eventually_ordinary_multi_hub_allocated (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : p.SmallHeavy) (labels : MultiHubLabels p.limit) :
    ∃ L, ∀ M, ∀ᶠ i in atTop,
      p.OrdinaryAllocated i L (hTree i) labels.root labels.label labels.B 1 M := by
  refine p.eventually_ordinary_allocated hn hTree hGrowing hFew labels.root labels.label labels.zero
    labels.injective labels.sumAvoids labels.sumDistinct labels.B 1 ?_ le_rfl
  intro a
  by_cases hr : a=labels.root
  · rw [hr,labels.zero,abs_zero]
    exact Int.natCast_nonneg _
  by_cases hp : a=labels.positive
  · rw [hp,labels.positiveShift,abs_of_nonneg (Int.natCast_nonneg _)]
  obtain ⟨h₁,h₂⟩ := labels.negativeRange a hr hp
  exact abs_le.mpr ⟨h₁.le,h₂.le.trans (Int.natCast_nonneg _)⟩

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Branch From Layer -/

section

/-! Pass from the allocated dominant layer to the finite sibling plan
or the remaining window case. -/

namespace Lax902677Proofs.Compact.HubProfile

open scoped Classical

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

def WindowAllocated (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (B saved M : ℕ) : Prop :=
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  ∃ hHub : ∀ a, p.hubs i a ∈ skeletonVertices (G i),
  ∃ H ends : Finset (skeletonVertices (G i)),
  ∃ hH : ∀ v : skeletonVertices (G i), v ∈ H ↔ v.val ∈ p.distinguished i L,
    let g := p.hubs i j
    let P := ParentDepth.ofTree hT g
    let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
    let Q := ParentDepth.skeletonOrientation hT (hHub j)
    let D := Q.trunk H ends
    let hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    let hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
    let main := D.image Subtype.val
    let mainRoot : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
    let h := (p.offHubVertices i).card
    (∀ v, P.layer mainRoot v ≤ ordinaryDepth+1) ∧
    (p.coreVertices i).card ≤ 2*ordinaryDenominator*D.card ∧ M ≤ D.card ∧
    ∃ retained : Finset (skeletonVertices (G i) × ℕ),
    ∃ hSplit : Q.root ∈ Q.splitVertices D H,
      let fixed := (Q.fixedShort hSplit).image Subtype.val
      ∃ table : p.InitialOrdinaryTable i L hT j fixed shift (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ),
      ∃ A : ReservedPlaces retained table.requests.claims.length saved,
        retained ⊆ Q.pathPlaces hSplit ∧ D.card ≤ 800*A.remaining.card ∧
        (∀ s ∈ retained, (P.sideHull mainRoot (P.fullWindow (hHub j) closed s)).card ≤ ordinaryHullLimit L ∧
          P.sideHull mainRoot (P.fullWindow (hHub j) closed s) ⊆ p.lightAmbient i L (g := g) hT) ∧
        (retained : Set (skeletonVertices (G i) × ℕ)).PairwiseDisjoint (P.fullWindow (hHub j) closed)

set_option maxHeartbeats 1500000 in
theorem ordinary_split (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (C saved M : ℕ) (hM : batchesDivisor ordinaryDepth 800 ≤ M)
    (h : p.OrdinaryAllocated i L hT j shift C saved M) :
    let B := ordinaryMagnitudeBound p.count 0+C
    p.WindowAllocated i L hT j shift B saved M ∨
      Nonempty (p.SiblingPlan i L hT j shift B (ordinaryHullLimit L) saved) := by
  classical
  intro B
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  obtain ⟨hHub,H,ends,r,hH,hLayers,_,hCore,hLarge,hCase⟩ := h
  let g := p.hubs i j
  let P := ParentDepth.ofTree hT g
  let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
  let Q := ParentDepth.skeletonOrientation hT (hHub j)
  let D := Q.trunk H ends
  have hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hD : Q.root ∈ D := Q.terminals_in_trunk (Finset.mem_union_left _ hHg)
  let main := D.image Subtype.val
  have hg : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD
  have hDepth : ∀ v, P.layer hg v ≤ ordinaryDepth+1 := by
    apply (P.full_layer_bound (hHub j) closed _ D hD hLayers).2
    intro v hv
    have hNot : v ∉ p.coreVertices i := fun a => hv ((p.core_mem_iff _ _).mp a)
    exact (p.core_mem_iff _ _).mp (p.parent_leaf i hT (hHub j) hNot).2
  rcases hCase with ⟨hr,ret,hs,tab,A,hSub,hMany,hHull,hDis⟩|⟨hr,ret,blocks,tab,A,hRet,hDis,hMany⟩
  · have he : Finset.univ.filter (fun v => Q.layer hD v = r) = D := by
      ext v
      simp [hr,Q.layer_zero_iff]
    have he' := congrArg Finset.card he
    exact Or.inl ⟨hHub,H,ends,hH,hDepth,he' ▸ hCore,he' ▸ hLarge,ret,hs,tab,A,
      hSub,he' ▸ hMany,hHull,hDis⟩
  · let fixed := (P.priorCore (hHub j) closed D hD r).image Subtype.val
    let d := (Finset.univ.filter (fun v => Q.layer hD v = r)).card
    have hMain : main ⊆ fixed := by
      apply Finset.image_subset_image
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Q.layer_zero_iff hD v).mpr hv).symm ▸ hr⟩
    have hIn : fixed ⊆ p.coreVertices i := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
      exact (p.core_mem_iff i _).mpr w.property
    have hDist : p.distinguished i L ⊆ fixed := by
      intro v hv
      let w : skeletonVertices (G i) := ⟨v,
        (p.core_mem_iff i _).mp (p.distinguished_subset_core i L hHub hv)⟩
      exact hMain (Finset.mem_image_of_mem Subtype.val (Q.terminals_in_trunk
        (Finset.mem_union_left _ ((hH w).mpr hv))))
    have hClosed (v) (hv : v ∈ fixed) (hne : v ≠ g) : P.parent v ∈ fixed := by
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      have hp : 0 < P.depth w.val := Nat.pos_of_ne_zero (fun e => hne (P.eq_root _ e))
      exact Finset.mem_image_of_mem Subtype.val (P.priorCore_parent (hHub j) closed D hD
        (fun _ hu hPos => Q.trunk_parent hu hPos) hw hp)
    have hSmall : d ≤ (p.offHubVertices i).card := by
      apply le_trans _ (Finset.card_le_card (p.core_subset_offHub i))
      rw [p.coreVertices_card,Nat.card_eq_fintype_card]
      exact Finset.card_le_univ _
    refine Or.inr ⟨⟨hHub j,fixed,main,hg,hMain,hIn,hDist,hClosed,hDepth,tab,ret,blocks,A,?_,
      hDis,d,hMany,hM.trans hLarge,hCore,hSmall⟩⟩
    intro v hv
    obtain ⟨hK,hPar,hLevel,hvCore,hLight⟩ := hRet v hv
    refine ⟨hvCore,?_,hPar,hK,hLight⟩
    intro hFix
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hFix
    have he : Q.layer hD w = r :=
      (P.restrict_layer _ (hHub j) closed D hD w).symm.trans hLevel
    exact (Nat.ne_of_lt (Finset.mem_filter.mp hw).2) he

end Lax902677Proofs.Compact.HubProfile

end
