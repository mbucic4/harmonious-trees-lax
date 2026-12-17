import Lax902677Proofs.Core.HeldRegions
import Lax902677Proofs.Core.IntervalPlaces
import Lax902677Proofs.Core.LightBranches
import Lax902677Proofs.Core.OrdinaryBudget

/-! ## Trunk Case -/

section

/-! In the trunk-dominant case the fixed rows and the available long
intervals obey the manuscript's linear budgets. -/

namespace Lax902677Proofs.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {D H : Finset V}

noncomputable def fixedShort (hRoot : P.root ∈ P.splitVertices D H) : Finset V :=
  P.splitVertices D H ∪
    ((P.runEnds D H).filter (fun v => P.runLength hRoot v < 54)).biUnion (P.run hRoot)

theorem fixedShort_card (hRoot : P.root ∈ P.splitVertices D H) :
    (P.fixedShort hRoot).card ≤ 54*(P.splitVertices D H).card := by
  let small := (P.runEnds D H).filter (fun v => P.runLength hRoot v < 54)
  have hEach (v : V) (hv : v ∈ small) : (P.run hRoot v).card ≤ 53 := by
    have hShort := (Finset.mem_filter.mp hv).2
    have hUsed := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    have hPos := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hUsed).1 (P.eq_root v h))
    rw [P.run_card hRoot hPos]
    omega
  have hSub : small ⊆ P.splitVertices D H :=
    fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hUnion : (small.biUnion (P.run hRoot)).card ≤ 53*(P.splitVertices D H).card := calc
    _ ≤ ∑ v ∈ small,(P.run hRoot v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ small,53 := Finset.sum_le_sum hEach
    _ = 53*small.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hSub)
  have hCard := Finset.card_union_le (P.splitVertices D H) (small.biUnion (P.run hRoot))
  change (P.fixedShort hRoot).card ≤ _ at hCard
  omega

theorem fixedShort_disjoint_places (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) :
    Disjoint (P.fixedShort hRoot) (P.placeVertices s) := by
  apply Finset.disjoint_left.mpr
  intro v hFix hPlace
  rcases Finset.mem_union.mp hFix with hSplit|hr
  · exact Finset.disjoint_left.mp (P.place_avoids_split hRoot hs) hPlace hSplit
  · obtain ⟨w,hw,hMem⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hEnd,hLen⟩ := Finset.mem_filter.mp hw
    have hOn := P.place_mem_run hRoot hs hPlace
    have hSite := (Finset.mem_filter.mp hs).2.1
    by_cases he : s.1 = w
    · have h := (Finset.mem_filter.mp hs).2.2
      rw [he] at h
      omega
    · have hDis := (P.run_partition hRoot hClosed).2
      exact Finset.disjoint_left.mp (hDis hSite hEnd he) hOn hMem

theorem trunk_case_budget (H ends : Finset V) (hg : P.root ∈ H) (seed : ℕ)
    (hH : H.card ≤ seed)
    (hDom : ordinaryDepth*seed ≤ (P.trunk H ends).card)
    (hEnd : (ordinaryDepth+1)*ends.card ≤ (P.trunk H ends).card)
    (hLarge : 1000 ≤ (P.trunk H ends).card) :
    let D := P.trunk H ends
    let hRoot : P.root ∈ P.splitVertices D H :=
      Finset.mem_union_left _ (Finset.mem_union_left _ hg)
    ordinaryDepth*(P.fixedShort hRoot).card ≤ 300*D.card ∧
      D.card ≤ 200*(P.pathPlaces hRoot).card := by
  intro D hRoot
  have hClosed (v : V) (hv : v ∈ D) (hPos : 0 < P.depth v) : P.parent v ∈ D :=
    P.trunk_parent hv hPos
  have hgD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
  have hSplit := P.splitVertices_card D H hgD hClosed
  have hLeaves := (Finset.card_le_card (P.trunkLeaves_subset H ends)).trans
    (Finset.card_union_le _ _)
  rw [P.terminalVertices_trunk H ends] at hSplit
  change ordinaryDepth*seed ≤ D.card at hDom
  change (ordinaryDepth+1)*ends.card ≤ D.card at hEnd
  have hSplitBound : ordinaryDepth*(P.splitVertices D H).card ≤ 5*D.card := by
    simp only [ordinaryDepth] at hDom hEnd ⊢
    omega
  have hFixed := P.fixedShort_card hRoot
  have hCover := P.pathPlaces_cover_count hRoot hClosed
  have hEndsSmall : (P.runEnds D H).card ≤ (P.splitVertices D H).card :=
    Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)
  have hCount : D.card-1 ≤ 150*(P.pathPlaces hRoot).card+149*(P.runEnds D H).card := by
    have hErase := Finset.card_erase_add_one hgD
    omega
  refine ⟨?_,enough_trunk_places hLarge ?_ hCount⟩
  · simp only [ordinaryDepth] at hSplitBound ⊢
    omega
  · exact (Nat.mul_le_mul_left _ hEndsSmall).trans hSplitBound

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Side Hulls -/

section

/-! Attach each off-trunk vertex to its closest point of the trunk.
The side forests of disjoint windows are then disjoint weighted pieces. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V) {D : Finset V}

noncomputable def anchor (hD : P.root ∈ D) (v : V) : V :=
  P.ancestor (P.layer hD v) v

theorem anchor_mem (hD : P.root ∈ D) (v : V) : P.anchor hD v ∈ D :=
  P.layer_spec hD v

theorem anchor_fixed (hD : P.root ∈ D) {v : V} (hv : v ∈ D) : P.anchor hD v = v := by
  rw [anchor,(P.layer_zero_iff hD v).mpr hv]
  rfl

theorem anchor_parent (hD : P.root ∈ D) {v : V} (hv : v ∉ D) :
    P.anchor hD (P.parent v) = P.anchor hD v := by
  rw [anchor,anchor,P.ancestor_parent,P.layer_parent hD hv]

noncomputable def sideHull (hD : P.root ∈ D) (window : Finset V) : Finset V :=
  Finset.univ.filter (fun v => P.anchor hD v ∈ window)

theorem sideHull_disjoint (hD : P.root ∈ D) {A B : Finset V} (h : Disjoint A B) :
    Disjoint (P.sideHull hD A) (P.sideHull hD B) :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem held_inside_sideHull (hD : P.root ∈ D) {window fixed starts : Finset V}
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    (hStarts : starts ⊆ P.sideHull hD window)
    (hBoundary : ∀ v ∈ D, P.parent v ∈ window → v ∉ window → v ∈ fixed) :
    P.heldRegion fixed starts ⊆ (P.sideHull hD window : Set V) := by
  apply P.heldRegion_subset (fun v hv => hStarts hv)
  intro v hPos hf hp
  have hp' := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_cases h : v ∈ D
  · have hPar := hClosed v h hPos
    rw [P.anchor_fixed hD hPar] at hp'
    rw [P.anchor_fixed hD h]
    exact not_not.mp (fun hn => hf (hBoundary v h hp' hn))
  · rwa [← P.anchor_parent hD h]

theorem sideHull_in_lightPool (hD : P.root ∈ D) {core distinguished leaves window : Finset V}
    (hCore : D ⊆ core) (hDist : distinguished ⊆ D)
    (hWindow : Disjoint window distinguished)
    (hLeaf : ∀ v, v ∉ core → v ∈ leaves ∧ P.parent v ∈ core) :
    P.sideHull hD window ⊆ P.lightPool core distinguished leaves := by
  intro v hv
  by_cases hc : v ∈ core
  · exact Finset.mem_union_left _ hc
  · obtain ⟨hLv,hPc⟩ := hLeaf v hc
    have hd : v ∉ D := fun hd => hc (hCore hd)
    have hP : P.parent v ∉ distinguished := by
      intro hd'
      have hV := (Finset.mem_filter.mp hv).2
      rw [← P.anchor_parent hD hd,P.anchor_fixed hD (hDist hd')] at hV
      exact Finset.disjoint_left.mp hWindow hV hd'
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLv,Finset.mem_sdiff.mpr ⟨hPc,hP⟩⟩)

theorem bounded_side_hulls {Site : Type*} (hD : P.root ∈ D)
    (sites : Finset Site) (window : Site → Finset V) (ambient : Finset V) (K : ℕ)
    (hDis : (sites : Set Site).PairwiseDisjoint window)
    (hAmbient : ∀ a ∈ sites, P.sideHull hD (window a) ⊆ ambient)
    (hSize : 2*ambient.card ≤ (K+1)*sites.card) :
    ∃ retained : Finset Site, retained ⊆ sites ∧ sites.card ≤ 2*retained.card ∧
      ∀ a ∈ retained, (P.sideHull hD (window a)).card ≤ K := by
  classical
  let retained := sites.filter (fun a => (P.sideHull hD (window a)).card ≤ K)
  have hHullDis : (sites : Set Site).PairwiseDisjoint (fun a => P.sideHull hD (window a)) := by
    intro a ha b hb hNe
    exact P.sideHull_disjoint hD (hDis ha hb hNe)
  exact ⟨retained,Finset.filter_subset _ _,
    card_small_pieces_in sites (fun a => P.sideHull hD (window a)) ambient K hHullDis hAmbient hSize,
    fun a ha => (Finset.mem_filter.mp ha).2⟩

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Trunk Geometry -/

section

/-! Lift the disjoint long windows of the dominant trunk to the
original tree, and retain a bounded side forest at enough windows. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core}

def fullWindow (s : core × ℕ) : Finset V :=
  ((P.restrict core hRoot hClosed).placeVertices s).image Subtype.val

noncomputable def fullPathPlace
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit) : PathPlace P.parent := by
  let Q := (P.restrict core hRoot hClosed).concretePlace hSplit hs
  exact ⟨fun j => (Q.vertex j).val,fun _ _ he => Q.injective (Subtype.ext he),
    fun i => congrArg Subtype.val (Q.step i)⟩

theorem fullPathPlace_mem
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit) (j : Fin 25) :
    (P.fullPathPlace hRoot hClosed hSplit hs).vertex j ∈ P.fullWindow hRoot hClosed s := by
  let Q := P.restrict core hRoot hClosed
  have he : (Q.concretePlace hSplit hs).vertex j ∈ Q.orderedPlace s := by
    exact List.mem_ofFn.mpr ⟨j,rfl⟩
  exact Finset.mem_image_of_mem _ (Q.orderedPlace_mem.mp he)

theorem fullWindow_pairwise
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    (hD : ∀ v ∈ D, 0 < (P.restrict core hRoot hClosed).depth v →
      (P.restrict core hRoot hClosed).parent v ∈ D) :
    ((P.restrict core hRoot hClosed).pathPlaces hSplit : Set (core × ℕ)).PairwiseDisjoint
      (P.fullWindow hRoot hClosed) := by
  intro a ha b hb he
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,hEq⟩ := Finset.mem_image.mp hw
  have hf := (P.restrict core hRoot hClosed).place_disjoint_of_ne hSplit hD ha hb he
  exact Finset.disjoint_left.mp hf hx ((Subtype.ext hEq : y = x) ▸ hy)

theorem fullWindow_avoids_distinguished
    (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
    {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit) :
    Disjoint (P.fullWindow hRoot hClosed s) (H.image Subtype.val) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hw
  have hY : x ∈ (P.restrict core hRoot hClosed).splitVertices D H :=
    Finset.mem_union_left _ (Finset.mem_union_left _ ((Subtype.ext he : y = x) ▸ hy))
  exact Finset.disjoint_left.mp ((P.restrict core hRoot hClosed).place_avoids_split hSplit hs) hx hY

theorem dominant_trunk_windows_in_original (H ends : Finset core)
    (hg : (P.restrict core hRoot hClosed).root ∈ H) (seed : ℕ)
    (hDistinguished : H.card ≤ seed)
    (hDom : ordinaryDepth*seed ≤ ((P.restrict core hRoot hClosed).trunk H ends).card)
    (hEnds : (ordinaryDepth+1)*ends.card ≤ ((P.restrict core hRoot hClosed).trunk H ends).card)
    (hLarge : 1000 ≤ ((P.restrict core hRoot hClosed).trunk H ends).card)
    (ambient : Finset V) (K : ℕ) :
    let Q := P.restrict core hRoot hClosed
    let D := Q.trunk H ends
    let hSplit : Q.root ∈ Q.splitVertices D H := Finset.mem_union_left _ (Finset.mem_union_left _ hg)
    let hD : P.root ∈ D.image Subtype.val :=
      Finset.mem_image_of_mem Subtype.val (Q.terminals_in_trunk (Finset.mem_union_left _ hg))
    (∀ s ∈ Q.pathPlaces hSplit, P.sideHull hD (P.fullWindow hRoot hClosed s) ⊆ ambient) →
    2*ambient.card ≤ (K+1)*(Q.pathPlaces hSplit).card →
    ∃ retained : Finset (core × ℕ), retained ⊆ Q.pathPlaces hSplit ∧
      D.card ≤ 400*retained.card ∧
      ordinaryDepth*(Q.fixedShort hSplit).card ≤ 300*D.card ∧
      (∀ s ∈ retained, (P.sideHull hD (P.fullWindow hRoot hClosed s)).card ≤ K) ∧
      (retained : Set (core × ℕ)).PairwiseDisjoint (P.fullWindow hRoot hClosed) := by
  intro Q D hSplit hD hAmbient hSize
  have hh : ∀ v ∈ D, 0 < Q.depth v → Q.parent v ∈ D := fun v hv hp => Q.trunk_parent hv hp
  have hDis := P.fullWindow_pairwise hRoot hClosed hSplit hh
  obtain ⟨retained,hRet,hHalf,hCap⟩ := P.bounded_side_hulls hD (Q.pathPlaces hSplit)
    (P.fullWindow hRoot hClosed) ambient K hDis hAmbient hSize
  obtain ⟨hFix,hNum⟩ := Q.trunk_case_budget H ends hg seed hDistinguished hDom hEnds hLarge
  change D.card ≤ 200*(Q.pathPlaces hSplit).card at hNum
  refine ⟨retained,hRet,by omega,hFix,hCap,?_⟩
  exact fun _ ha _ hb he => hDis (hRet ha) (hRet hb) he

end Lax902677Proofs.Compact.ParentDepth

end
