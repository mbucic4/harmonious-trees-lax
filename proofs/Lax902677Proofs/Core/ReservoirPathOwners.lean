import Lax902677Proofs.Core.CoreInventory
import Lax902677Proofs.Core.GraphChildPacking
import Lax902677Proofs.Core.GraphReturnPath
import Lax902677Proofs.Core.RankPartition
import Lax902677Proofs.Core.ReservoirSetup
import Lax902677Proofs.Core.ReturnRequests

/-! ## Reservoir Request Layout -/

section

/-! Allocate digits for the actual list of matched and unmatched core-arrow
requests. Exceptional starting children use the adjusted displacement. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

abbrev exceptionalVertices : Finset V := exceptionalParents Finset.univ core.providers O.totalParent B (I / B)

variable (requests : List (CoreReturnRequest {v : V // v ≠ g}))

noncomputable def actualRequestShifts (i : Fin requests.length) : ℕ :=
  let child := requests[i.val].first
  (ProviderLayout.childDisplacement core child (decide (child.val ∈ core.exceptionalVertices))).natAbs

def actualRequestStarts (i : Fin requests.length) : Finset V :=
  requests[i.val].startVertices Subtype.val core.exceptionalVertices

theorem exists_actual_request_layout (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) {k M : ℕ}
    (hM : 0 < M) (hCount : requests.length ≤ I + k)
    (hParent : ∀ i : Fin requests.length, O.parent requests[i.val].first ∉ core.providers ∧
      O.parent requests[i.val].first ≠ g)
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (core.ProviderLayout (Finset.univ : Finset (Fin requests.length))
      (core.actualRequestShifts requests) M (core.actualRequestStarts requests)) := by
  refine core.exists_provider_layout Finset.univ (core.actualRequestShifts requests) M (core.actualRequestStarts requests)
    hB hM (by simpa using hCount) ?_ ?_ ?_ hMargin
  · intro i _
    let child := requests[i.val].first
    exact (ProviderLayout.fixed_parent_displacement core hg hQ child (hParent i).1 (hParent i).2
      (decide (child.val ∈ core.exceptionalVertices))).2.1
  · intro i _
    exact requests[i.val].startVertices_card _ _
  · intro i _ x hx
    exact requests[i.val].startVertices_ordinary _ _ hx

theorem actual_request_first_avoids_marked_exception (hg : g ∈ hubs) (i : Fin requests.length) :
    decide (requests[i.val].first.val ∈ core.exceptionalVertices) = true → requests[i.val].first.val ∉ core.providers := by
  intro h hp
  exact Finset.disjoint_left.mp (core.exceptional_not_marked hg) (of_decide_eq_true h) (Finset.mem_insert_of_mem hp)

theorem exists_primary_request_paths (hg : g ∈ hubs) (hQ : 0 < Q) {M : ℕ}
    (layout : core.ProviderLayout (Finset.univ : Finset (Fin requests.length))
      (core.actualRequestShifts requests) M (core.actualRequestStarts requests))
    (hM : 0 < M) (hMQ : M ≤ Q)
    (hParent : ∀ i : Fin requests.length, O.parent requests[i.val].first ∉ core.providers ∧
      O.parent requests[i.val].first ≠ g) :
    ∃ path : Fin requests.length → TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      ∀ i : Fin requests.length,
        let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
        let child := requests[i.val].first
        let exceptional := decide (child.val ∈ core.exceptionalVertices)
        (path i).first = layout.allocation.batchFor req true ∧
        (path i).second = layout.allocation.batchFor req false ∧
        (path i).orientation = (ProviderLayout.childDisplacement core child exceptional).sign ∧
        ∀ values : ProviderLayout.Batch core layout → ℤ,
          let x := ProviderLayout.integerLabel core layout values child.val
          let y := x + ProviderLayout.integerLabel core layout values (O.parent child)
          (path i).start.eval values = (if child.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
          (path i).finish.eval values = (if child.val ∈ core.providers then y + x else y) := by
  classical
  suffices hp : ∀ i : Fin requests.length,
    let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
    let child := requests[i.val].first
    let exceptional := decide (child.val ∈ core.exceptionalVertices)
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor req true ∧ path.second = layout.allocation.batchFor req false ∧
      path.orientation = (ProviderLayout.childDisplacement core child exceptional).sign ∧
      ∀ values : ProviderLayout.Batch core layout → ℤ,
        let x := ProviderLayout.integerLabel core layout values child.val
        let y := x + ProviderLayout.integerLabel core layout values (O.parent child)
        path.start.eval values = (if child.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
        path.finish.eval values = (if child.val ∈ core.providers then y + x else y) by
    choose path hPaths using hp
    exact ⟨path, hPaths⟩
  intro i
  let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
  let child := requests[i.val].first
  let exceptional := decide (child.val ∈ core.exceptionalVertices)
  have hShift := ProviderLayout.fixed_parent_displacement core hg hQ child (hParent i).1 (hParent i).2 exceptional
  refine ProviderLayout.exists_core_child_return core layout req child exceptional
    (core.actual_request_first_avoids_marked_exception requests hg i) ?_ (hParent i).1 hShift.1 hM hMQ hShift.2.1 rfl
  intro hf
  exact (requests[i.val]).startVertices_mem Subtype.val core.exceptionalVertices (List.mem_cons_self ..) (of_decide_eq_false hf)

theorem exists_secondary_core_request_path (hg : g ∈ hubs) (hQ : 0 < Q) {M : ℕ}
    (layout : core.ProviderLayout (Finset.univ : Finset (Fin requests.length))
      (core.actualRequestShifts requests) M (core.actualRequestStarts requests))
    (hM : 0 < M) (hMQ : M ≤ Q) (i : Fin requests.length) (v : {v : V // v ≠ g})
    (hSecond : requests[i.val].second = some v) (hParent : O.parent v ∉ core.providers) (hAway : O.parent v ≠ g)
    (hOpposite : ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) =
      -ProviderLayout.childDisplacement core requests[i.val].first (decide (requests[i.val].first.val ∈ core.exceptionalVertices))) :
    let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
    let exceptional := decide (v.val ∈ core.exceptionalVertices)
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor req true ∧ path.second = layout.allocation.batchFor req false ∧
      path.orientation = -(ProviderLayout.childDisplacement core requests[i.val].first
        (decide (requests[i.val].first.val ∈ core.exceptionalVertices))).sign ∧
      ∀ values : ProviderLayout.Batch core layout → ℤ,
        let x := ProviderLayout.integerLabel core layout values v.val
        let y := x + ProviderLayout.integerLabel core layout values (O.parent v)
        path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
        path.finish.eval values = (if v.val ∈ core.providers then y + x else y) := by
  classical
  let req := (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin requests.length)))
  let exceptional := decide (v.val ∈ core.exceptionalVertices)
  have hExc : exceptional = true → v.val ∉ core.providers := fun h hp =>
    (Finset.disjoint_left.mp (core.exceptional_not_marked hg)) (of_decide_eq_true h) (Finset.mem_insert_of_mem hp)
  have hStarts : exceptional = false → v.val ∈ core.actualRequestStarts requests i := by
    intro h
    apply (requests[i.val]).startVertices_mem _ _ _ (of_decide_eq_false h)
    simp [CoreReturnRequest.coreChildren, hSecond]
  have hBound := ProviderLayout.fixed_parent_displacement core hg hQ v hParent hAway exceptional
  have hMag : core.actualRequestShifts requests i = (ProviderLayout.childDisplacement core v exceptional).natAbs := by
    change _ = (ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices))).natAbs
    rw [hOpposite, Int.natAbs_neg]
    rfl
  obtain ⟨path, hFirst, hNext, hSign, hValues⟩ := ProviderLayout.exists_core_child_return core layout req v exceptional
    hExc hStarts hParent hBound.1 hM hMQ (hMag.trans_le hBound.2.1) hMag
  refine ⟨path, hFirst, hNext, ?_, hValues⟩
  rw [hSign]
  change (ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices))).sign = _
  rw [hOpposite, Int.sign_neg]

end Lax902677Proofs.Compact.ReservoirCoreSetup

end

/-! ## Weighted Groups -/

section

/-! Turn the rank-pair bound into a bound on the total child displacement. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

variable {Index : Type*} [Fintype Index] {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}

namespace GroupedRankPairs

variable (P : GroupedRankPairs classes exceptions L)

def realEnds (p : ℕ × ℕ) (L : ℕ) : Finset ℕ :=
  if p.2 ≤ L then {p.1, p.2} else {p.1}

private theorem realEnds_iff {p : ℕ × ℕ} {r L : ℕ} (h : r ≤ L) :
    r ∈ realEnds p L ↔ p.1 = r ∨ p.2 = r := by
  by_cases hp : p.2 ≤ L
  · simp [realEnds, hp, eq_comm]
  · have hne : p.2 ≠ r := by omega
    simp [realEnds, hp, hne, eq_comm]

private theorem realEnds_range {p : ℕ × ℕ} (hp : p ∈ P.pairs) : realEnds p L ⊆ Finset.Icc 1 L := by
  obtain ⟨h1, h2, h3⟩ := P.rankBounds p hp
  intro r hr
  by_cases he : p.2 ≤ L
  · simp only [realEnds, if_pos he, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hr' : r = p.1 := by simpa [realEnds, he] using hr
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem realEnds_partition :
    P.pairs.biUnion (fun p => realEnds p L) = Finset.Icc 1 L ∧
      (↑P.pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => realEnds p L) := by
  classical
  let ends (p : ℕ × ℕ) := realEnds p L
  have hUnion : P.pairs.biUnion ends = Finset.Icc 1 L := by
    ext r
    constructor
    · intro hr
      obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp hr
      exact P.realEnds_range hp he
    · intro hr
      obtain ⟨p, ⟨hp, he⟩, _⟩ := P.cover r hr
      exact Finset.mem_biUnion.mpr ⟨p, hp, (realEnds_iff (Finset.mem_Icc.mp hr).2).mpr he⟩
  have hDisj : (↑P.pairs : Set (ℕ × ℕ)).PairwiseDisjoint ends := by
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro r hP hQ
    have hr := P.realEnds_range hp hP
    have hmax := (Finset.mem_Icc.mp hr).2
    exact hn ((P.cover r hr).unique ⟨hp, (realEnds_iff hmax).mp hP⟩ ⟨hq, (realEnds_iff hmax).mp hQ⟩)
  exact ⟨hUnion, hDisj⟩

theorem realEnds_inventory :
    (P.pairs.toList.flatMap (fun p => (realEnds p L).toList)).Perm (Finset.Icc 1 L : Finset ℕ).toList := by
  obtain ⟨hUnion, hDisjoint⟩ := P.realEnds_partition
  have hNo : (P.pairs.toList.flatMap (fun p => (realEnds p L).toList)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => Finset.nodup_toList _, ?_⟩
    exact (Finset.nodup_toList P.pairs).imp_of_mem (fun hp hq hn => by
      apply List.disjoint_left.mpr
      intro r hr hs
      exact Finset.disjoint_left.mp (hDisjoint (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hn)
        (Finset.mem_toList.mp hr) (Finset.mem_toList.mp hs))
  apply (List.perm_ext_iff_of_nodup hNo (Finset.nodup_toList _)).mpr
  intro r
  rw [Finset.mem_toList, ← hUnion, Finset.mem_biUnion, List.mem_flatMap]
  simp only [Finset.mem_toList]

theorem realEnds_flatMap {A : Type*} (f : ℕ → List A) (hLast : f (L + 1) = []) :
    (P.pairs.toList.flatMap (fun p => f p.1 ++ f p.2)).Perm
      ((Finset.Icc 1 L : Finset ℕ).toList.flatMap f) := by
  have hExpand : (P.pairs.toList.flatMap (fun p => f p.1 ++ f p.2)).Perm
      (P.pairs.toList.flatMap (fun p => (realEnds p L).toList.flatMap f)) := by
    apply List.Perm.flatMap_left
    intro p hp
    have hRank := P.rankBounds p (Finset.mem_toList.mp hp)
    by_cases hSecond : p.2 ≤ L
    · have hNe : p.1 ∉ ({p.2} : Finset ℕ) := by simp [hRank.2.1.ne]
      rw [realEnds, if_pos hSecond]
      have he := (Finset.toList_insert hNe).flatMap_right f
      simpa only [Finset.toList_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil] using he.symm
    · have hEnd : p.2 = L + 1 := by omega
      simp [realEnds, hSecond, hEnd, hLast]
  have hPerm := P.realEnds_inventory.flatMap_right f
  rw [List.flatMap_assoc] at hPerm
  exact hExpand.trans hPerm

/-- Summing by ranks or by groups gives the same displacement, with final
singletons interpreted as paired to the zero-weight sentinel. -/
theorem weighted_identity (weight label magnitude : ℕ → ℝ) (hZero : weight (L + 1) = 0)
    (hLeft : ∀ p ∈ P.pairs, label p.1 = magnitude p.1)
    (hRight : ∀ p ∈ P.pairs, p.2 ≤ L → label p.2 = -magnitude p.1) :
    ∑ r ∈ Finset.Icc 1 L, label r * weight r =
      ∑ p ∈ P.pairs, magnitude p.1 * (weight p.1 - weight p.2) := by
  classical
  obtain ⟨hUnion, hDisj⟩ := P.realEnds_partition
  rw [← hUnion, Finset.sum_biUnion hDisj]
  apply Finset.sum_congr rfl
  intro p hp
  have hStrict := (P.rankBounds p hp).2.1
  by_cases hSecond : p.2 ≤ L
  · change (∑ r ∈ realEnds p L, label r * weight r) = _
    rw [realEnds, if_pos hSecond, Finset.sum_insert (by simp [hStrict.ne]),
      Finset.sum_singleton, hLeft p hp, hRight p hp hSecond]
    ring
  · have hLast : p.2 = L + 1 := by have := (P.rankBounds p hp).2.2; omega
    change (∑ r ∈ realEnds p L, label r * weight r) = _
    rw [realEnds, if_neg hSecond, Finset.sum_singleton, hLeft p hp, hLast, hZero, sub_zero]

theorem total_child_displacement (weight label magnitude : ℕ → ℝ) (hW : Antitone weight)
    (hZero : weight (L + 1) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hMagnitude : ∀ p ∈ P.pairs, magnitude p.1 ≤ C * p.1)
    (hLeft : ∀ p ∈ P.pairs, label p.1 = magnitude p.1)
    (hRight : ∀ p ∈ P.pairs, p.2 ≤ L → label p.2 = -magnitude p.1) :
    ∑ r ∈ Finset.Icc 1 L, label r * weight r ≤
      ((Fintype.card Index + exceptions.card : ℕ) : ℝ) * C * ∑ r ∈ Finset.Ico 1 (L + 1), weight r := by
  rw [P.weighted_identity weight label magnitude hZero hLeft hRight]
  exact P.weighted_surplus weight magnitude hW hZero hC hMagnitude

end GroupedRankPairs

end Lax902677Proofs.Compact

end

/-! ## Grouped Inventory -/

section

/-! Every core edge at a nonhub parent is present once in the grouped child
inventory. Its child is matched with a core vertex, matched with a leaf, or
left to the auxiliary walk. -/

namespace Lax902677Proofs.Compact

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V}
variable {hubs providers forced : Finset V} {q : V} {I : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I}

private theorem afterReserve_filterMap_core {C L : Type*} (lists : CoreChildLists C L) (reserve : ℕ) :
    (lists.afterReserve reserve).filterMap MatchedChildren.coreVertex = lists.coreChildren := by
  simp [CoreChildLists.afterReserve, MatchedChildren.coreVertex, List.filterMap_map, Function.comp_def]
  intro a ha
  obtain ⟨w, _, hw⟩ := List.mem_map.mp ((List.drop_sublist reserve _).subset ha)
  cases hw

private theorem flatMap_ranked_core_children (O : RootedOrientation G g) (available : V → Finset Leaf)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) :
    ((Finset.Icc 1 I : Finset ℕ).toList.flatMap (fun r => (rankedCoreChildLists O available rank r).coreChildren)).Perm
      ((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) := by
  classical
  let ranks := (Finset.Icc 1 I : Finset ℕ).toList
  let byRank (i : ℕ) := (rankedCoreChildLists O available rank i).coreChildren
  let target := (Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList
  have hList (i : ℕ) (hi : i ∈ ranks) : byRank i = (children O (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).val).toList := by
    unfold byRank rankedCoreChildLists
    rw [dif_pos (Finset.mem_toList.mp hi)]
  have hMember (i : ℕ) (hi : i ∈ ranks) (w : {v : V // v ≠ g}) :
      w ∈ byRank i ↔ O.parent w = (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).val := by
    rw [hList i hi]
    simp [children]
  have hNodup : (ranks.flatMap byRank).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i hi => by rw [hList i hi]; exact Finset.nodup_toList _, ?_⟩
    apply (Finset.nodup_toList (Finset.Icc 1 I : Finset ℕ)).imp_of_mem
    intro i j hi hj hn
    apply List.disjoint_left.mpr
    intro w hw hjw
    let r : Rank I := ⟨i, Finset.mem_toList.mp hi⟩
    let s : Rank I := ⟨j, Finset.mem_toList.mp hj⟩
    have hv : (rank.symm r).val = (rank.symm s).val := ((hMember i hi w).mp hw).symm.trans ((hMember j hj w).mp hjw)
    exact hn (congrArg (fun a : Rank I => a.val) (rank.symm.injective (Subtype.ext hv)))
  apply (List.perm_ext_iff_of_nodup hNodup (Finset.nodup_toList _)).mpr
  intro w
  change w ∈ ranks.flatMap byRank ↔ w ∈ target
  simp only [List.mem_flatMap, target, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hw⟩
    rw [(hMember i hi w).mp hw]
    exact (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).property
  · intro h
    let r := rank ⟨O.parent w, h⟩
    have hr : r.val ∈ ranks := Finset.mem_toList.mpr r.property
    refine ⟨r.val, hr, (hMember r.val hr w).mpr ?_⟩
    exact (congrArg (fun a : {v : V // v ∉ hubs} => a.val) (rank.symm_apply_apply ⟨O.parent w, h⟩)).symm

theorem grouped_core_child_inventory (O : RootedOrientation G g) (available : V → Finset Leaf)
    (part : CoreRankPartition G hubs providers forced q I rank)
    (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p))) :
    (part.grouped.pairs.attach.toList.flatMap (fun p =>
        ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices ++
          (packing p).leftRest.filterMap MatchedChildren.coreVertex ++
          (packing p).rightRest.filterMap MatchedChildren.coreVertex)).Perm
      ((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) := by
  classical
  let childLists (r : ℕ) := (rankedCoreChildLists O available rank r).coreChildren
  have hPack : (part.grouped.pairs.attach.toList.flatMap (fun p =>
        ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices ++
          (packing p).leftRest.filterMap MatchedChildren.coreVertex ++
          (packing p).rightRest.filterMap MatchedChildren.coreVertex)).Perm
      (part.grouped.pairs.attach.toList.flatMap (fun p => childLists p.val.1 ++ childLists p.val.2)) := by
    apply List.Perm.flatMap_left
    intro p hp
    simpa only [List.filterMap_append, afterReserve_filterMap_core, childLists] using MatchedChildren.core_inventory (packing p)
  have hAttach : (part.grouped.pairs.attach.toList.map Subtype.val).Perm part.grouped.pairs.toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
    intro p
    simp only [Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun hx => ⟨⟨p, hx⟩, rfl⟩⟩
  have hDropAttach : (part.grouped.pairs.attach.toList.flatMap (fun p => childLists p.val.1 ++ childLists p.val.2)).Perm
      (part.grouped.pairs.toList.flatMap (fun p => childLists p.1 ++ childLists p.2)) := by
    simpa only [List.flatMap_map, Function.comp_def] using hAttach.flatMap_right (fun p : ℕ × ℕ => childLists p.1 ++ childLists p.2)
  have hLast : childLists (I + 1) = [] := by simp [childLists, rankedCoreChildLists]
  exact hPack.trans (hDropAttach.trans
    ((part.grouped.realEnds_flatMap childLists hLast).trans (flatMap_ranked_core_children O available rank)))

noncomputable def hubChildrenAway (O : RootedOrientation G g) (hubs : Finset V) : List {v : V // v ≠ g} :=
  (Finset.univ.filter (fun w => O.parent w ∈ hubs ∧ O.parent w ≠ g)).toList

theorem nonhub_hub_children_inventory (O : RootedOrientation G g) (hubs : Finset V) (hg : g ∈ hubs) :
    (((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) ++ hubChildrenAway O hubs).Perm
      O.otherChildren := by
  classical
  have hNo : (((Finset.univ.filter (fun w : {v : V // v ≠ g} => O.parent w ∉ hubs)).toList) ++
      hubChildrenAway O hubs).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hEq
    subst b
    simp only [hubChildrenAway, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact ha hb.1
  refine (List.perm_ext_iff_of_nodup hNo (Finset.nodup_toList _)).mpr ?_
  intro v
  simp only [RootedOrientation.otherChildren, hubChildrenAway, List.mem_append,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : O.parent v ∈ hubs
  · simp [h]
  · have hNe : O.parent v ≠ g := fun he => h (he.symm ▸ hg)
    simp [h, hNe]

theorem grouped_requests_inventory [Fintype G.edgeSet] (O : RootedOrientation G g) (hg : g ∈ hubs)
    (available : V → Finset Leaf) (part : CoreRankPartition G hubs providers forced q I rank)
    (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p))) :
    let matched := part.grouped.pairs.attach.toList.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
    let unmatched := (part.grouped.pairs.attach.toList.flatMap (fun p =>
      (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
        hubChildrenAway O hubs
    let requests := CoreReturnRequest.gather matched unmatched
    (requests.flatMap CoreReturnRequest.coreChildren ++ matched.flatMap CoreReturnRequest.immediate).Nodup ∧
      (requests.flatMap CoreReturnRequest.coreChildren ++ matched.flatMap CoreReturnRequest.immediate).Perm O.otherChildren ∧
      requests.length ≤ O.otherChildren.length := by
  classical
  let groups := part.grouped.pairs.attach.toList
  let matched := groups.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
  let rest := groups.flatMap (fun p => (packing p).leftRest.filterMap MatchedChildren.coreVertex ++
    (packing p).rightRest.filterMap MatchedChildren.coreVertex)
  have hTogether : (matched.flatMap MatchedChildren.coreVertices ++ rest).Perm
      (groups.flatMap (fun p => ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices ++
        (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) := by
    simpa only [matched, rest, List.flatMap_assoc, List.append_assoc] using
      List.flatMap_append_perm groups
        (fun p => ((packing p).pairs.map MatchedChildren.classify).flatMap MatchedChildren.coreVertices)
        (fun p => (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)
  have hNonhub := hTogether.trans (grouped_core_child_inventory O available part reserve packing)
  have hHub := nonhub_hub_children_inventory O hubs hg
  have hAway := (hNonhub.append_right (hubChildrenAway O hubs)).trans hHub
  refine CoreReturnRequest.gather_covers matched (rest ++ hubChildrenAway O hubs) O.otherChildren ?_ (Finset.nodup_toList _)
  simpa only [List.append_assoc] using hAway

theorem provider_children_have_immediate_return (O : RootedOrientation G g) (available : V → Finset Leaf)
    (part : CoreRankPartition G hubs providers forced q I rank) (hDisj : Disjoint hubs providers)
    (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (hProvider : ∀ p : part.grouped.pairs, p.val.1 ∈ part.classes none →
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.1).coreChildren,
        ∃ l : Leaf, (Sum.inl x, Sum.inr l) ∈ (packing p).pairs) ∧
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.2).coreChildren,
        ∃ l : Leaf, (Sum.inr l, Sum.inl x) ∈ (packing p).pairs))
    (c : {v : V // v ≠ g}) (hParent : O.parent c ∈ providers) :
    let matched := part.grouped.pairs.attach.toList.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
    c ∈ matched.flatMap CoreReturnRequest.immediate := by
  let u : {v : V // v ∉ hubs} := ⟨O.parent c, fun h => Finset.disjoint_left.mp hDisj h hParent⟩
  let r := rank u
  let p := part.grouped.owner r
  have hr : r.val ∈ part.classes none := (part.providerClass u).mpr hParent
  have hp : p.val.1 ∈ part.classes none := (part.owner_first_providerClass r).mpr hr
  have hCore (i : ℕ) (he : i = r.val) : c ∈ (rankedCoreChildLists O available rank i).coreChildren := by
    subst i
    apply (rankedCoreChildLists_core_mem O available rank r c).mpr
    change O.parent c = (rank.symm (rank u)).val
    simp [u]
  have hMatched : ∃ p' ∈ (packing p).pairs, c ∈ CoreReturnRequest.immediate (MatchedChildren.classify p') := by
    rcases part.grouped.owner_contains r with h | h
    · obtain ⟨l, hPair⟩ := (hProvider p hp).1 c (hCore _ h)
      exact ⟨(Sum.inl c, Sum.inr l), hPair, List.mem_cons_self ..⟩
    · obtain ⟨l, hPair⟩ := (hProvider p hp).2 c (hCore _ h)
      exact ⟨(Sum.inr l, Sum.inl c), hPair, List.mem_cons_self ..⟩
  obtain ⟨p', hp', hi⟩ := hMatched
  exact List.mem_flatMap.mpr ⟨MatchedChildren.classify p',
    List.mem_flatMap.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_attach _ _), List.mem_map_of_mem hp'⟩, hi⟩

theorem requested_core_child_has_fixed_parent (O : RootedOrientation G g) (hg : g ∈ hubs)
    (available : V → Finset Leaf) (part : CoreRankPartition G hubs providers forced q I rank)
    (hDisj : Disjoint hubs providers) (reserve : part.grouped.pairs → ℕ)
    (packing : ∀ p : part.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (hProvider : ∀ p : part.grouped.pairs, p.val.1 ∈ part.classes none →
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.1).coreChildren,
        ∃ l : Leaf, (Sum.inl x, Sum.inr l) ∈ (packing p).pairs) ∧
      (∀ x ∈ (rankedCoreChildLists O available rank p.val.2).coreChildren,
        ∃ l : Leaf, (Sum.inr l, Sum.inl x) ∈ (packing p).pairs)) :
    let matched := part.grouped.pairs.attach.toList.flatMap (fun p => (packing p).pairs.map MatchedChildren.classify)
    let unmatched := (part.grouped.pairs.attach.toList.flatMap (fun p =>
      (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
        hubChildrenAway O hubs
    ∀ c ∈ (CoreReturnRequest.gather matched unmatched).flatMap CoreReturnRequest.coreChildren,
      O.parent c ∉ providers ∧ O.parent c ≠ g := by
  intro matched unmatched c hc
  obtain ⟨hNo, hInventory, _⟩ := grouped_requests_inventory O hg available part reserve packing
  have hAway := hInventory.mem_iff.mp (List.mem_append_left _ hc)
  refine ⟨fun h => ?_, by simpa [RootedOrientation.otherChildren] using hAway⟩
  exact (List.nodup_append.mp hNo).2.2 c hc c
    (provider_children_have_immediate_return O available part hDisj reserve packing hProvider c h) rfl

theorem matched_core_arrows_opposite {O : RootedOrientation G g} [Fintype G.edgeSet]
    {hTree : G.IsTree} {candidates : Finset V} {hubLabel : V → ℤ} {Q : ℤ} {B : ℕ}
    (core : ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank)
    (available : V → Finset Leaf) (reserve : core.partition.grouped.pairs → ℕ)
    (packing : ∀ p : core.partition.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (v w : {x : V // x ≠ g})
    (hMatch : MatchedChildren.coreCore v w ∈ core.partition.grouped.pairs.attach.toList.flatMap
      (fun p => (packing p).pairs.map MatchedChildren.classify))
    (hV : O.parent v ∉ core.providers) (hW : O.parent w ∉ core.providers) :
    let exc := exceptionalParents Finset.univ core.providers O.totalParent B (I / B)
    core.fixed.label (O.parent w) = -core.fixed.label (O.parent v) ∧ v.val ∉ exc ∧ w.val ∉ exc := by
  obtain ⟨p, _, hLocal⟩ := List.mem_flatMap.mp hMatch
  obtain ⟨pair, hPair, hKind⟩ := List.mem_map.mp hLocal
  have hLeft : pair.1 = Sum.inl v := by
    have h := congrArg MatchedChildren.left hKind
    rw [MatchedChildren.left_classify] at h
    exact h
  have hRight : pair.2 = Sum.inl w := by
    have h := congrArg MatchedChildren.right hKind
    rw [MatchedChildren.right_classify] at h
    exact h
  have hVList := (packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hPair))
  have hWList := (packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hPair))
  rw [hLeft] at hVList
  rw [hRight] at hWList
  obtain ⟨hFirst, hVParent⟩ := packed_core_parent O available rank p.val.1 (reserve p) v hVList
  obtain ⟨hSecond, hWParent⟩ := packed_core_parent O available rank p.val.2 (reserve p) w hWList
  let u := rank.symm (⟨p.val.1, hFirst⟩ : Rank I)
  let z := rank.symm (⟨p.val.2, hSecond⟩ : Rank I)
  have hu : (rank u).val = p.val.1 := by simp [u]
  have hz : (rank z).val = p.val.2 := by simp [z]
  have hOrdinary : p.val.1 ∉ core.partition.classes none := by
    intro h
    exact hV (hVParent.symm ▸ (core.partition.providerClass u).mp (hu.symm ▸ h))
  have hOpposite := core.fixed_pair_opposite p hOrdinary hSecond
  have hUOwn := (core.partition.grouped.owner_eq_iff (rank u) p).mpr (Or.inl hu.symm)
  have hZOwn := (core.partition.grouped.owner_eq_iff (rank z) p).mpr (Or.inr hz.symm)
  refine ⟨by rw [hVParent, hWParent]; exact hOpposite, ?_, ?_⟩
  · intro h
    have hp : O.parent v ∉ hubs := hVParent.symm ▸ u.property
    have hEq : (⟨O.parent v, hp⟩ : {x : V // x ∉ hubs}) = u := Subtype.ext hVParent
    have hTail := core.exceptional_child_parent_single v h hp hV
    rw [hEq, hUOwn] at hTail
    have hMax := (Finset.mem_Icc.mp hSecond).2
    omega
  · intro h
    have hp : O.parent w ∉ hubs := hWParent.symm ▸ z.property
    have hEq : (⟨O.parent w, hp⟩ : {x : V // x ∉ hubs}) = z := Subtype.ext hWParent
    have hTail := core.exceptional_child_parent_single w h hp hW
    rw [hEq, hZOwn] at hTail
    have hMax := (Finset.mem_Icc.mp hSecond).2
    omega

end Lax902677Proofs.Compact

end

/-! ## Reservoir Unmatched -/

section

/-! The unmatched ordinary children carry positive shifts. Only hub children
can need guard steps, and an exceptional correction increases its shift by Q. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

theorem right_rest_empty_of_ranked_weights (available : V → Finset Leaf)
    (plan : ∀ p : core.partition.grouped.pairs,
      ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) (rankedCoreWeights O available rank) p.val)
    (hSort : Antitone (rankedCoreWeights O available rank)) (p : core.partition.grouped.pairs) :
    (plan p).packing.rightRest = [] := by
  have hOrder := hSort (core.partition.grouped.rankBounds p.val p.property).2.1.le
  have hL := (plan p).leftWeight
  have hR := (plan p).rightWeight
  exact (plan p).packing.nonnegative_side_only (by omega)

theorem unmatched_adjusted_shifts_allowed (available : V → Finset Leaf) (reserve : core.partition.grouped.pairs → ℕ)
    (packing : ∀ p : core.partition.grouped.pairs, ChildPacking
      ((rankedCoreChildLists O available rank p.val.1).afterReserve (reserve p))
      ((rankedCoreChildLists O available rank p.val.2).afterReserve (reserve p)))
    (hRight : ∀ p, (packing p).rightRest = []) (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ}
    (hGuard : 0 < guard) (hHub : ∀ u ∈ hubs, u ≠ g → -guard < core.fixed.label u) :
    let unmatched := (core.partition.grouped.pairs.attach.toList.flatMap (fun p =>
      (packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
        hubChildrenAway O hubs
    let exc := exceptionalParents Finset.univ core.providers O.totalParent B (I / B)
    (∀ v ∈ unmatched, O.parent v ∉ core.providers ∧ O.parent v ≠ g) →
    ∀ v ∈ unmatched, AllowedShift guard (ProviderLayout.childDisplacement core v (decide (v.val ∈ exc))) := by
  classical
  intro unmatched exc hParents v hv
  obtain ⟨hParent, hAway⟩ := hParents v hv
  let flag := decide (v.val ∈ exc)
  have hDv := ProviderLayout.fixed_parent_displacement core hg hQ v hParent hAway flag
  refine ⟨hDv.1, ?_⟩
  by_cases hFlag : flag = true
  · exact (by omega : -guard < 0).trans (hDv.2.2 hFlag)
  · have hFlag₀ : flag = false := (Bool.eq_false_or_eq_true flag).resolve_left hFlag
    change -guard < adjustedShift (Q : ℤ) (core.fixed.label (O.parent v), flag)
    rw [hFlag₀]
    simp only [adjustedShift, Bool.false_eq_true, ite_false, add_zero]
    rcases List.mem_append.mp hv with hRest | hHubChild
    · obtain ⟨p, _, hIn⟩ := List.mem_flatMap.mp hRest
      have hLeft : v ∈ (packing p).leftRest.filterMap MatchedChildren.coreVertex := by simpa [hRight p] using hIn
      have hMem : Sum.inl v ∈ (packing p).leftRest := by
        obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hLeft
        cases a with
        | inl x => exact (congrArg Sum.inl (Option.some.inj he)) ▸ ha
        | inr _ => cases he
      have hSide := (packing p).left_perm.mem_iff.mp (List.mem_append_right _ hMem)
      obtain ⟨hi, hEq⟩ := packed_core_parent O available rank p.val.1 (reserve p) v hSide
      let u := rank.symm (⟨p.val.1, hi⟩ : Rank I)
      have hRank : (rank u).val = p.val.1 := by simp [u]
      have hOrdinary : p.val.1 ∉ core.partition.classes none := fun h =>
        hParent (hEq.symm ▸ (core.partition.providerClass u).mp (hRank.symm ▸ h))
      have hPos := core.fixed_first_positive (show 0 < (Q : ℤ) by exact_mod_cast hQ) p hOrdinary
      exact (by omega : -guard < 0).trans (hEq.symm ▸ hPos)
    · have hIn : O.parent v ∈ hubs := (Finset.mem_filter.mp (Finset.mem_toList.mp hHubChild)).2.1
      exact hHub _ hIn hAway

end Lax902677Proofs.Compact.ReservoirCoreSetup

end

/-! ## Reservoir Request Seed -/

section

/-! Combine the actual per-parent child packs, the request inventory, and
the available digit allocation on the rooted core. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

noncomputable def pairReserve (p : core.partition.grouped.pairs) : ℕ :=
  if p.val.1 ∈ core.partition.classes none then B else 0

structure RequestSeed (available : V → Finset Leaf) where
  plan : ∀ p : core.partition.grouped.pairs,
    ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) (rankedCoreWeights O available rank) p.val
  packing : ∀ p : core.partition.grouped.pairs, ChildPacking
    ((rankedCoreChildLists O available rank p.val.1).afterReserve (core.pairReserve p))
    ((rankedCoreChildLists O available rank p.val.2).afterReserve (core.pairReserve p))
  agrees : ∀ p, (plan p).reserve = core.pairReserve p ∧ (packing p).pairs = (plan p).packing.pairs ∧
    (packing p).leftRest = (plan p).packing.leftRest ∧ (packing p).rightRest = (plan p).packing.rightRest
  providersPaired : ∀ p, p.val.1 ∈ core.partition.classes none →
    (∀ x ∈ (rankedCoreChildLists O available rank p.val.1).coreChildren,
      ∃ l : Leaf, (Sum.inl x, Sum.inr l) ∈ (packing p).pairs) ∧
    (∀ x ∈ (rankedCoreChildLists O available rank p.val.2).coreChildren,
      ∃ l : Leaf, (Sum.inr l, Sum.inl x) ∈ (packing p).pairs)

theorem exists_request_seed (available : V → Finset Leaf)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) : Nonempty (core.RequestSeed available) := by
  have hEven : core.providers.card % 2 = 0 := by rw [core.providerCount]; omega
  have hDegree (v : V) (hv : v ∈ core.providers) : G.degree v ≤ B := (core.marked v (Finset.mem_insert_of_mem hv)).2.2
  have hMany (v : V) (hv : v ∈ core.providers) : 4 * B ≤ (available v).card :=
    hLeaves v (core.marked v (Finset.mem_insert_of_mem hv)).1
  obtain ⟨plan, packing, hAgree, hProvider⟩ := exists_core_packing_family O available core.partition core.hubsDisjoint hEven hDegree hMany
  exact ⟨⟨plan, packing, hAgree, hProvider⟩⟩

namespace RequestSeed

variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable def matched : List (MatchedChildren {v : V // v ≠ g} Leaf) :=
  core.partition.grouped.pairs.attach.toList.flatMap (fun p => (seed.packing p).pairs.map MatchedChildren.classify)

noncomputable def unmatched : List {v : V // v ≠ g} :=
  (core.partition.grouped.pairs.attach.toList.flatMap (fun p =>
    (seed.packing p).leftRest.filterMap MatchedChildren.coreVertex ++ (seed.packing p).rightRest.filterMap MatchedChildren.coreVertex)) ++
      hubChildrenAway O hubs

noncomputable def requests : List (CoreReturnRequest {v : V // v ≠ g}) :=
  CoreReturnRequest.gather (matched core seed) (unmatched core seed)

noncomputable abbrev RequestIndex := Fin (requests core seed).length

noncomputable abbrev RequestLayout (M : ℕ) :=
  core.ProviderLayout (Finset.univ : Finset (RequestIndex core seed))
    (core.actualRequestShifts (requests core seed)) M (core.actualRequestStarts (requests core seed))

theorem request_inventory (hg : g ∈ hubs) :
    ((requests core seed).flatMap CoreReturnRequest.coreChildren ++ (matched core seed).flatMap CoreReturnRequest.immediate).Nodup ∧
      ((requests core seed).flatMap CoreReturnRequest.coreChildren ++ (matched core seed).flatMap CoreReturnRequest.immediate).Perm
        O.otherChildren ∧ (requests core seed).length ≤ O.otherChildren.length :=
  grouped_requests_inventory O hg available core.partition core.pairReserve seed.packing

theorem parent_fixed (hg : g ∈ hubs) {v : {v : V // v ≠ g}}
    (hv : v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren) :
    O.parent v ∉ core.providers ∧ O.parent v ≠ g :=
  requested_core_child_has_fixed_parent O hg available core.partition core.hubsDisjoint core.pairReserve seed.packing
    seed.providersPaired v hv

theorem first_parent_fixed (hg : g ∈ hubs) (i : Fin (requests core seed).length) :
    O.parent (requests core seed)[i.val].first ∉ core.providers ∧ O.parent (requests core seed)[i.val].first ≠ g :=
  parent_fixed core seed hg (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, List.mem_cons_self ..⟩)

theorem actualRequestShift_le (hg : g ∈ hubs) (hQ : 0 < Q) (i : RequestIndex core seed) :
    core.actualRequestShifts (requests core seed) i ≤ 2 * Q :=
  (ProviderLayout.fixed_parent_displacement core hg hQ (requests core seed)[i.val].first
    (first_parent_fixed core seed hg i).1 (first_parent_fixed core seed hg i).2 _).2.1

theorem unmatched_shift_allowed (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ} (hGuard : 0 < guard)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) {v : {v : V // v ≠ g}} (hv : v ∈ unmatched core seed) :
    AllowedShift guard (ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices))) := by
  have hRight (p : core.partition.grouped.pairs) : (seed.packing p).rightRest = [] :=
    (seed.agrees p).2.2.2.trans (right_rest_empty_of_ranked_weights core available seed.plan hSort p)
  refine unmatched_adjusted_shifts_allowed core available core.pairReserve seed.packing hRight hg hQ hGuard hHub ?_ v hv
  intro w hw
  apply parent_fixed core seed hg
  refine List.mem_flatMap.mpr ⟨⟨w, none⟩, ?_, List.mem_cons_self ..⟩
  apply List.mem_append_right
  exact List.mem_map_of_mem hw

theorem secondary_opposite (hg : g ∈ hubs) (i : Fin (requests core seed).length) (v : {v : V // v ≠ g})
    (hv : (requests core seed)[i.val].second = some v) :
    O.parent v ∉ core.providers ∧ O.parent v ≠ g ∧
      ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) =
        -ProviderLayout.childDisplacement core (requests core seed)[i.val].first
          (decide ((requests core seed)[i.val].first.val ∈ core.exceptionalVertices)) := by
  let r := (requests core seed)[i.val]
  have hv' : r.second = some v := hv
  have hr : r ∈ requests core seed := List.getElem_mem _
  have hMem : v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren :=
    List.mem_flatMap.mpr ⟨r, hr, by simp [CoreReturnRequest.coreChildren, hv']⟩
  have hV := parent_fixed core seed hg hMem
  have hPaired : MatchedChildren.coreCore r.first v ∈ matched core seed :=
    CoreReturnRequest.paired_of_second (matched core seed) (unmatched core seed) hr hv
  have hU := first_parent_fixed core seed hg i
  obtain ⟨hOpp, hFirst, hSecond⟩ := matched_core_arrows_opposite core available core.pairReserve seed.packing
    r.first v hPaired hU.1 hV.1
  refine ⟨hV.1, hV.2, ?_⟩
  change ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) =
    -ProviderLayout.childDisplacement core r.first (decide (r.first.val ∈ core.exceptionalVertices))
  have hF : decide (r.first.val ∈ core.exceptionalVertices) = false := decide_eq_false hFirst
  have hS : decide (v.val ∈ core.exceptionalVertices) = false := decide_eq_false hSecond
  rw [hF, hS]
  simpa only [ProviderLayout.childDisplacement, adjustedShift, Bool.false_eq_true, ite_false, add_zero] using hOpp

theorem exists_digit_layout (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) {k M : ℕ}
    (hM : 0 < M) (hCard : Fintype.card V ≤ I + k)
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (core.ProviderLayout (Finset.univ : Finset (Fin (requests core seed).length))
      (core.actualRequestShifts (requests core seed)) M (core.actualRequestStarts (requests core seed))) := by
  have hCount := (request_inventory core seed hg).2.2
  have hAway := O.otherChildren_length_add_one
  exact core.exists_actual_request_layout (requests core seed) hg hQ hB hM (by omega)
    (first_parent_fixed core seed hg) hMargin

noncomputable def unmatchedShifts : List ℤ :=
  (unmatched core seed).map (fun v => ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)))

noncomputable def auxiliaryRequest (i : Fin (unmatched core seed).length) : Fin (requests core seed).length :=
  (CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed) i).val

noncomputable def auxiliaryEntry (guard initial : ℤ) (i : Fin (unmatched core seed).length) : ℤ × ℤ :=
  (auxiliaryEntries guard initial (unmatchedShifts core seed))[i.val]'(by
    have h := congrArg List.length (auxiliaryEntries_shifts guard initial (unmatchedShifts core seed))
    simp only [List.length_map, unmatchedShifts] at h
    exact h.symm ▸ i.isLt)

theorem auxiliaryEntry_shift (guard initial : ℤ) (i : Fin (unmatched core seed).length) :
    (auxiliaryEntry core seed guard initial i).2 =
      ProviderLayout.childDisplacement core (unmatched core seed)[i.val]
        (decide ((unmatched core seed)[i.val].val ∈ core.exceptionalVertices)) := by
  have hLeft : i.val < ((auxiliaryEntries guard initial (unmatchedShifts core seed)).map Prod.snd).length := by
    rw [auxiliaryEntries_shifts, unmatchedShifts, List.length_map]
    exact i.isLt
  have hRight : i.val < (unmatchedShifts core seed).length := by simpa only [unmatchedShifts, List.length_map] using i.isLt
  have h := congrArg (fun xs : List ℤ => xs[i.val]?) (auxiliaryEntries_shifts guard initial (unmatchedShifts core seed))
  rw [List.getElem?_eq_getElem hLeft, List.getElem?_eq_getElem hRight, List.getElem_map] at h
  have hv := Option.some.inj h
  simpa only [auxiliaryEntry, unmatchedShifts, List.getElem_map] using hv

theorem unmatchedShifts_allowed (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ} (hGuard : 0 < guard)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) :
    ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d := by
  intro d hd
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
  exact unmatched_shift_allowed core seed hg hQ hGuard hHub hSort (v := v) hv

theorem single_hub_no_guards (hg : g ∈ hubs) (hOnly : ∀ v ∈ hubs, v = g) (hQ : 0 < Q)
    (hSort : Antitone (rankedCoreWeights O available rank)) :
    (unmatchedShifts core seed).countP (fun d => decide (d < 0)) = 0 := by
  have hPos (d : ℤ) (hd : d ∈ unmatchedShifts core seed) : ¬d < 0 := by
    obtain ⟨_, h⟩ := unmatchedShifts_allowed core seed hg hQ (guard := 1) (by decide)
      (fun v hv hne => (hne (hOnly v hv)).elim) hSort d hd
    omega
  generalize unmatchedShifts core seed = shifts at hPos ⊢
  induction shifts with
  | nil => rfl
  | cons d ds ih =>
    have h := hPos d (List.mem_cons_self ..)
    simp [h, ih (fun z hz => hPos z (List.mem_cons_of_mem _ hz))]

theorem exists_auxiliary_request_path (hg : g ∈ hubs) (hQ : 0 < Q) {M : ℕ}
    (layout : core.ProviderLayout (Finset.univ : Finset (Fin (requests core seed).length))
      (core.actualRequestShifts (requests core seed)) M (core.actualRequestStarts (requests core seed)))
    (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard) (initial : ℤ)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) (i : Fin (unmatched core seed).length) :
    let req := (⟨auxiliaryRequest core seed i, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin (requests core seed).length)))
    let entry := auxiliaryEntry core seed guard initial i
    let block := walkBlock guard entry.1 entry.2
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor req true ∧ path.second = layout.allocation.batchFor req false ∧
      path.orientation = -entry.2.sign ∧
      ∀ values : ProviderLayout.Batch core layout → ℤ,
        path.start.eval values = block.source ∧ path.finish.eval values = block.target := by
  let j := auxiliaryRequest core seed i
  let req := (⟨j, Finset.mem_univ j⟩ : (Finset.univ : Finset (Fin (requests core seed).length)))
  let entry := auxiliaryEntry core seed guard initial i
  let v := (unmatched core seed)[i.val]
  have hEntry : entry.2 = ProviderLayout.childDisplacement core v (decide (v.val ∈ core.exceptionalVertices)) :=
    auxiliaryEntry_shift core seed guard initial i
  have hAllowed : AllowedShift guard entry.2 := hEntry.symm ▸
    unmatched_shift_allowed core seed hg hQ hGuard hHub hSort (List.getElem_mem _)
  have hChild : (requests core seed)[j.val].first = v :=
    CoreReturnRequest.auxiliaryRequestEquiv_child (matched core seed) (unmatched core seed) i
  have hParents := first_parent_fixed core seed hg j
  rw [hChild] at hParents
  have hBound := ProviderLayout.fixed_parent_displacement core hg hQ v hParents.1 hParents.2
    (decide (v.val ∈ core.exceptionalVertices))
  have hMag : core.actualRequestShifts (requests core seed) req.val = entry.2.natAbs := by
    unfold actualRequestShifts
    rw [show req.val = j from rfl, hChild, hEntry]
  exact ProviderLayout.exists_auxiliary_step_return core layout req hGuard hAllowed hM hMQ
    (hMag.trans_le (hEntry.symm ▸ hBound.2.1)) hMag

end RequestSeed

end Lax902677Proofs.Compact.ReservoirCoreSetup

end

/-! ## Reservoir Prepared Paths -/

section

/-! Assemble both orientations of every actual return request, including its
core-core or core-auxiliary partner. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable abbrev Path := TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B)))

abbrev CoreEndpointSpec (v : {w : V // w ≠ g}) (path : Path core seed layout) : Prop :=
  ∀ values : ProviderLayout.Batch core layout → ℤ,
    let x := ProviderLayout.integerLabel core layout values v.val
    let y := x + ProviderLayout.integerLabel core layout values (O.parent v)
    let exceptional := decide (v.val ∈ core.exceptionalVertices)
    path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y)

abbrev AuxiliaryEndpointSpec (guard initial : ℤ) (i : Fin (unmatched core seed).length) (path : Path core seed layout) : Prop :=
  ∀ values : ProviderLayout.Batch core layout → ℤ,
    let entry := auxiliaryEntry core seed guard initial i
    let block := walkBlock guard entry.1 entry.2
    path.start.eval values = block.source ∧ path.finish.eval values = block.target

structure PreparedPaths (guard initial : ℤ) where
  path : RequestIndex core seed → Bool → Path core seed layout
  firstBatch : ∀ i s, (path i s).first = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ true
  secondBatch : ∀ i s, (path i s).second = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ false
  opposite : ∀ i, (path i false).orientation = -(path i true).orientation
  firstCore : ∀ i, CoreEndpointSpec core seed layout (requests core seed)[i.val].first (path i true)
  secondCore : ∀ i v, (requests core seed)[i.val].second = some v → CoreEndpointSpec core seed layout v (path i false)
  auxiliary : ∀ j, AuxiliaryEndpointSpec core seed layout guard initial j (path (auxiliaryRequest core seed j) false)

theorem exists_prepared_paths (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q)
    {guard : ℤ} (hGuard : 0 < guard) (initial : ℤ)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) : Nonempty (PreparedPaths core seed layout guard initial) := by
  classical
  let rs := requests core seed
  let aux := CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed)
  obtain ⟨first, hFirst⟩ := core.exists_primary_request_paths rs hg hQ layout hM hMQ (first_parent_fixed core seed hg)
  have hAux (j : Fin (unmatched core seed).length) : ∃ p : Path core seed layout,
      p.first = layout.allocation.batchFor ⟨auxiliaryRequest core seed j, Finset.mem_univ _⟩ true ∧
      p.second = layout.allocation.batchFor ⟨auxiliaryRequest core seed j, Finset.mem_univ _⟩ false ∧
      p.orientation = -(auxiliaryEntry core seed guard initial j).2.sign ∧
      AuxiliaryEndpointSpec core seed layout guard initial j p :=
    exists_auxiliary_request_path core seed hg hQ layout hM hMQ hGuard initial hHub hSort j
  choose lastAux hLastAux using hAux
  have hSecondary (i : RequestIndex core seed) : ∃ p : Path core seed layout,
      p.first = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ true ∧
      p.second = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ false ∧
      p.orientation = -(first i).orientation ∧
      (∀ v, rs[i.val].second = some v → CoreEndpointSpec core seed layout v p) ∧
      (∀ j, auxiliaryRequest core seed j = i → AuxiliaryEndpointSpec core seed layout guard initial j p) := by
    by_cases hExists : rs[i.val].second ≠ none
    · obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.mp hExists
      have hOpp := secondary_opposite core seed hg i v h
      obtain ⟨p, hA, hB, hSign, hCore⟩ := core.exists_secondary_core_request_path rs hg hQ layout hM hMQ i v h
        hOpp.1 hOpp.2.1 hOpp.2.2
      refine ⟨p, hA, hB, hSign.trans (congrArg Neg.neg (hFirst i).2.2.1.symm), ?_, ?_⟩
      · intro w hw
        have he : w = v := Option.some.inj (hw.symm.trans h)
        exact he.symm ▸ hCore
      · intro j hj
        have hNone : rs[i.val].second = none := hj ▸ (aux j).property
        exact (Option.some_ne_none _ (h.symm.trans hNone)).elim
    · have h : rs[i.val].second = none := not_not.mp hExists
      let j := aux.symm ⟨i, h⟩
      have hj : auxiliaryRequest core seed j = i := congrArg Subtype.val (aux.apply_symm_apply ⟨i, h⟩)
      have hChild : rs[i.val].first = (unmatched core seed)[j.val] := by
        have he := CoreReturnRequest.auxiliaryRequestEquiv_child (matched core seed) (unmatched core seed) j
        change rs[(auxiliaryRequest core seed j).val].first = _ at he
        have hGet := congrArg (fun k : RequestIndex core seed => (rs[k.val]'k.isLt).first) hj
        exact hGet.symm.trans he
      have hEntry := auxiliaryEntry_shift core seed guard initial j
      have hOrientation : (first i).orientation = (auxiliaryEntry core seed guard initial j).2.sign := by
        rw [(hFirst i).2.2.1, hEntry, ← hChild]
      obtain ⟨hA, hB, hSign, hEnd⟩ := hLastAux j
      refine ⟨lastAux j, hj ▸ hA, hj ▸ hB, hSign.trans (congrArg Neg.neg hOrientation.symm), ?_, ?_⟩
      · intro v hv
        exact (Option.some_ne_none _ (hv.symm.trans h)).elim
      · intro k hk
        have he : aux k = aux j := Subtype.ext (hk.trans hj.symm)
        exact (aux.injective he).symm ▸ hEnd
  choose last hLast using hSecondary
  let paths (i : RequestIndex core seed) (b : Bool) := if b then first i else last i
  refine ⟨⟨paths, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i s
    cases s
    · exact (hLast i).1
    · exact (hFirst i).1
  · intro i s
    cases s
    · exact (hLast i).2.1
    · exact (hFirst i).2.1
  · exact fun i => (hLast i).2.2.1
  · exact fun i => (hFirst i).2.2.2
  · exact fun i v h => (hLast i).2.2.2.1 v h
  · exact fun j => (hLast (auxiliaryRequest core seed j)).2.2.2.2 j rfl

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Path Owners -/

section

/-! Give each of the two return paths in a request its original core child
or its unique auxiliary walk block. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable abbrev PathIndex := RequestIndex core seed × Bool
noncomputable abbrev AuxIndex := Fin (unmatched core seed).length
noncomputable abbrev ReturnOwner := {v : V // v ≠ g} ⊕ AuxIndex core seed

def AtOwner (a : PathIndex core seed) : ReturnOwner core seed → Prop
  | .inl v => (requests core seed)[a.1.val].childAt a.2 = some v
  | .inr j => a.2 = false ∧ auxiliaryRequest core seed j = a.1

theorem exists_path_owner (a : PathIndex core seed) : ∃ x, AtOwner core seed a x := by
  rcases a with ⟨i, side⟩
  cases side
  · cases h : (requests core seed)[i.val].second with
    | none =>
      let equiv := CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed)
      refine ⟨.inr (equiv.symm ⟨i, h⟩), rfl, ?_⟩
      exact congrArg Subtype.val (equiv.apply_symm_apply ⟨i, h⟩)
    | some v => exact ⟨.inl v, h⟩
  · exact ⟨.inl (requests core seed)[i.val].first, rfl⟩

noncomputable def pathOwner (a : PathIndex core seed) : ReturnOwner core seed :=
  (exists_path_owner core seed a).choose

theorem pathOwner_has_role (a : PathIndex core seed) : AtOwner core seed a (pathOwner core seed a) :=
  (exists_path_owner core seed a).choose_spec

theorem auxiliaryRequest_injective : Function.Injective (auxiliaryRequest core seed) := by
  intro j k he
  let equiv := CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed)
  exact equiv.injective (Subtype.ext he)

theorem pathOwner_unique (a : PathIndex core seed) (x y : ReturnOwner core seed)
    (hx : AtOwner core seed a x) (hy : AtOwner core seed a y) : x = y := by
  have hNo (v : {w : V // w ≠ g}) (j : AuxIndex core seed)
      (hc : AtOwner core seed a (.inl v)) (hw : AtOwner core seed a (.inr j)) : False := by
    have h := (CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed) j).property
    change (requests core seed)[(auxiliaryRequest core seed j).val].second = none at h
    have he := congrArg (fun i : RequestIndex core seed => ((requests core seed)[i.val]'i.isLt).second) hw.2
    have hNone : (requests core seed)[a.1.val].second = none := he.symm.trans h
    change (requests core seed)[a.1.val].childAt a.2 = some v at hc
    rw [hw.1] at hc
    exact Option.some_ne_none v (hc.symm.trans hNone)
  rcases x with v | j <;> rcases y with w | k
  · exact congrArg Sum.inl (Option.some.inj (hx.symm.trans hy))
  · exact (hNo _ _ hx hy).elim
  · exact (hNo _ _ hy hx).elim
  · exact congrArg Sum.inr (auxiliaryRequest_injective core seed (hx.2.trans hy.2.symm))

theorem pathOwner_core_covers (v : {w : V // w ≠ g})
    (hv : v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren) :
    ∃ a : PathIndex core seed, pathOwner core seed a = .inl v := by
  obtain ⟨a, ha⟩ := CoreReturnRequest.childAt_covers (requests core seed) hv
  exact ⟨a, pathOwner_unique core seed a _ _ (pathOwner_has_role core seed a) ha⟩

theorem pathOwner_auxiliary (j : AuxIndex core seed) : pathOwner core seed (auxiliaryRequest core seed j, false) = .inr j :=
  pathOwner_unique core seed (auxiliaryRequest core seed j, false) _ _ (pathOwner_has_role core seed _) ⟨rfl, rfl⟩

theorem pathOwner_injective (hg : g ∈ hubs) : Function.Injective (pathOwner core seed) := by
  intro a b he
  have ha := pathOwner_has_role core seed a
  have hb := he.symm ▸ pathOwner_has_role core seed b
  cases h : pathOwner core seed a with
  | inl v =>
    rw [h] at ha hb
    exact CoreReturnRequest.childAt_injective (requests core seed)
      (List.nodup_append.mp (request_inventory core seed hg).1).1 a b ha hb
  | inr j =>
    rw [h] at ha hb
    exact Prod.ext (ha.2.symm.trans hb.2) (ha.1.trans hb.1.symm)

theorem pathOwner_child (hg : g ∈ hubs) (a : PathIndex core seed) (v : {w : V // w ≠ g})
    (hOwn : pathOwner core seed a = .inl v) :
    v ∈ ((requests core seed).flatMap CoreReturnRequest.coreChildren) ∧
      O.parent v ∉ core.providers ∧ O.parent v ≠ g := by
  have hRole := pathOwner_has_role core seed a
  rw [hOwn] at hRole
  have hIn : v ∈ ((requests core seed).flatMap CoreReturnRequest.coreChildren) :=
    List.mem_flatMap.mpr ⟨_, List.getElem_mem _, CoreReturnRequest.childAt_mem hRole⟩
  exact ⟨hIn, parent_fixed core seed hg hIn⟩

theorem preparedPath_coreEndpoints {M : ℕ} (layout : RequestLayout core seed M) {guard initial : ℤ}
    (paths : PreparedPaths core seed layout guard initial) (a : PathIndex core seed) (v : {w : V // w ≠ g})
    (hOwn : pathOwner core seed a = .inl v) : CoreEndpointSpec core seed layout v (paths.path a.1 a.2) := by
  have ha := pathOwner_has_role core seed a
  rw [hOwn] at ha
  rcases a with ⟨i, s⟩
  cases s
  · exact paths.secondCore i v ha
  · have hV : (requests core seed)[i.val].first = v := Option.some.inj ha
    exact hV ▸ paths.firstCore i

theorem preparedPath_auxiliaryEndpoints {M : ℕ} (layout : RequestLayout core seed M) {guard initial : ℤ}
    (paths : PreparedPaths core seed layout guard initial) (a : PathIndex core seed) (j : AuxIndex core seed)
    (hOwn : pathOwner core seed a = .inr j) :
    AuxiliaryEndpointSpec core seed layout guard initial j (paths.path a.1 a.2) := by
  have h := pathOwner_has_role core seed a
  rw [hOwn] at h
  rw [h.1, ← h.2]
  exact paths.auxiliary j

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
