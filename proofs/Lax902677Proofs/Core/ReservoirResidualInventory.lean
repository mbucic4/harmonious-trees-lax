import Lax902677Proofs.Core.ProviderExtensions
import Lax902677Proofs.Core.ReservoirImmediate
import Lax902677Proofs.Core.ReservoirPathOwners
import Lax902677Proofs.Core.ReservoirRouteNetwork

/-! ## Reservoir Reserved Leaves -/

section

/-! The first B leaves at each provider are kept out of every ordinary
child match, and remain available for the digit and extension demands. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] [DecidableEq Leaf] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable def reservedAt (v : V) : Finset Leaf :=
  if v ∈ core.providers then ((available v).toList.take B).toFinset else ∅

theorem reservedAt_subset (v : V) : reservedAt core (available := available) v ⊆ available v := by
  intro w h
  by_cases hv : v ∈ core.providers
  · rw [reservedAt, if_pos hv] at h
    exact Finset.mem_toList.mp ((List.take_sublist _ _).subset (List.mem_toFinset.mp h))
  · simpa [reservedAt, hv] using h

theorem reservedAt_card (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) (v : core.providers) :
    (reservedAt core (available := available) v.val).card = B := by
  have hEnough := hLeaves v.val (core.marked v.val (Finset.mem_insert_of_mem v.property)).1
  have hList := Finset.nodup_toList (available v.val)
  have hTake : B ≤ (available v.val).toList.length := by simpa using (show B ≤ (available v.val).card by omega)
  rw [reservedAt, if_pos v.property, List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup hList),
    List.length_take, Nat.min_eq_left hTake]

theorem matched_leaf_available (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed)
    (w : Leaf) (hW : m.left = .inr w ∨ m.right = .inr w) : w ∈ available (owner w) := by
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hAt (i : ℕ) (hi : Sum.inr w ∈ (rankedCoreChildLists O available rank i).afterReserve (core.pairReserve p)) :
      w ∈ available (owner w) := by
    obtain ⟨hr, hw⟩ := packed_leaf_parent O available rank i (core.pairReserve p) w hi
    have hAvail := Finset.mem_toList.mp ((List.drop_sublist _ _).subset hw)
    exact (hOwner _ w hAvail).symm ▸ hAvail
  rcases hW with hl | hr
  · rw [MatchedChildren.left_classify] at hl
    have hLeft := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hq))
    rw [hl] at hLeft
    exact hAt p.val.1 hLeft
  · rw [MatchedChildren.right_classify] at hr
    have hRight := (seed.packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hq))
    rw [hr] at hRight
    exact hAt p.val.2 hRight

theorem matched_leaf_not_reserved (owner : Leaf → V)
    (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed)
    (w : Leaf) (hW : m.left = .inr w ∨ m.right = .inr w) : w ∉ reservedAt core (available := available) (owner w) := by
  classical
  by_cases ho : owner w ∈ core.providers
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hLeft := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hq))
    have hRight := (seed.packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hq))
    have hDrop (i : ℕ) (hs : Sum.inr w ∈ (rankedCoreChildLists O available rank i).afterReserve (core.pairReserve p)) :
        ∃ hi : i ∈ Rank I, owner w = (rank.symm ⟨i, hi⟩).val ∧
          w ∈ (available (owner w)).toList.drop (core.pairReserve p) := by
      obtain ⟨hi, hw⟩ := packed_leaf_parent O available rank i (core.pairReserve p) w hs
      have h := hOwner _ w (Finset.mem_toList.mp ((List.drop_sublist _ _).subset hw))
      exact ⟨hi, h, h.symm ▸ hw⟩
    have hClass (i : ℕ) (hi : i ∈ Rank I) (he : owner w = (rank.symm ⟨i, hi⟩).val) : i ∈ core.partition.classes none := by
      simpa only [Equiv.apply_symm_apply] using (core.partition.providerClass (rank.symm ⟨i, hi⟩)).mpr (he ▸ ho)
    have hResult : p.val.1 ∈ core.partition.classes none ∧ w ∈ (available (owner w)).toList.drop (core.pairReserve p) := by
      rcases hW with h | h
      · rw [MatchedChildren.left_classify] at h
        rw [h] at hLeft
        obtain ⟨hi, he, hw⟩ := hDrop p.val.1 hLeft
        exact ⟨hClass p.val.1 hi he, hw⟩
      · rw [MatchedChildren.right_classify] at h
        rw [h] at hRight
        obtain ⟨hi, he, hw⟩ := hDrop p.val.2 hRight
        let r : Rank I := ⟨p.val.2, hi⟩
        have hOwn : core.partition.grouped.owner r = p :=
          (core.partition.grouped.owner_eq_iff r p).mpr (Or.inr rfl)
        have hFirst := (core.partition.owner_first_providerClass r).mpr (hClass p.val.2 hi he)
        rw [hOwn] at hFirst
        exact ⟨hFirst, hw⟩
    have hReserve : core.pairReserve p = B := if_pos hResult.1
    rw [hReserve] at hResult
    rw [reservedAt, if_pos ho]
    intro hTake
    have hn := List.nodup_append.mp ((List.take_append_drop B (available (owner w)).toList).symm ▸ Finset.nodup_toList _)
    exact hn.2.2 w (List.mem_toFinset.mp hTake) w hResult.2 rfl
  · simp [reservedAt, ho]

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Leaf Inventory -/

section

/-! Restore the provider reserves to the child packing's exact leaf
inventory, keeping each immediate, paired, and unmatched occurrence. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs
open scoped List

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

private theorem filter_leaf_afterReserve {C L : Type*} (c : CoreChildLists C L) (reserve : ℕ) :
    (c.afterReserve reserve).filterMap MatchedChildren.leafVertex = c.leafChildren.drop reserve := by
  simp only [CoreChildLists.afterReserve, List.filterMap_append, ← List.map_drop, List.filterMap_map,
    MatchedChildren.leafVertex, Function.comp_def, Sum.elim_inl, Sum.elim_inr, List.filterMap_none,
    List.filterMap_some, List.nil_append]

theorem group_leaf_inventory (p : core.partition.grouped.pairs) :
    let left := (rankedCoreChildLists O available rank p.val.1).leafChildren
    let right := (rankedCoreChildLists O available rank p.val.2).leafChildren
    let reserve := core.pairReserve p
    let pack := seed.packing p
    let pairs := pack.pairs.map MatchedChildren.classify
    let matched := pairs.flatMap (fun m => m.directLeaves ++ m.cycleLeaves)
    let rest := pack.leftRest.filterMap MatchedChildren.leafVertex ++ pack.rightRest.filterMap MatchedChildren.leafVertex
    ((matched ++ rest) ++ (left.take reserve ++ right.take reserve)).Perm (left ++ right) := by
  intro left right reserve pack pairs matched rest
  have hp := MatchedChildren.leaf_inventory pack
  have hUsed : (matched ++ rest).Perm (left.drop reserve ++ right.drop reserve) := by
    simpa only [pairs, matched, rest, List.append_assoc, List.filterMap_append, filter_leaf_afterReserve, left, right] using hp
  refine (hUsed.append_right _).trans ?_
  have hSwap : (left.drop reserve ++ right.drop reserve ++ (left.take reserve ++ right.take reserve)).Perm
      ((left.take reserve ++ left.drop reserve) ++ (right.take reserve ++ right.drop reserve)) := by
    calc
      _ ~ (left.take reserve ++ right.take reserve) ++ (left.drop reserve ++ right.drop reserve) := List.perm_append_comm
      _ ~ (left.take reserve ++ left.drop reserve) ++ (right.take reserve ++ right.drop reserve) := by
        simpa only [List.append_assoc] using (List.perm_append_comm_assoc (right.take reserve) (left.drop reserve)
          (right.drop reserve)).append_left (left.take reserve)
  simpa only [List.take_append_drop] using hSwap

theorem grouped_leaf_inventory :
    let groups := core.partition.grouped.pairs.attach.toList
    let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
    let byGroup := fun p : core.partition.grouped.pairs =>
      let pack := seed.packing p
      let pairs := pack.pairs.map MatchedChildren.classify
      let chosen := pairs.flatMap (fun m => m.directLeaves ++ m.cycleLeaves)
      let rest := pack.leftRest.filterMap MatchedChildren.leafVertex ++ pack.rightRest.filterMap MatchedChildren.leafVertex
      (chosen ++ rest) ++ ((leaves p.val.1).take (core.pairReserve p) ++ (leaves p.val.2).take (core.pairReserve p))
    (groups.flatMap byGroup).Perm ((Finset.Icc 1 I : Finset ℕ).toList.flatMap leaves) := by
  intro groups leaves byGroup
  have hOne : (groups.flatMap byGroup).Perm (groups.flatMap (fun p => leaves p.val.1 ++ leaves p.val.2)) := by
    apply List.Perm.flatMap_left
    exact fun p _ => group_leaf_inventory core seed p
  have hGroups : (groups.map Subtype.val).Perm core.partition.grouped.pairs.toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
    intro p
    simp [groups]
  have hTail : leaves (I + 1) = [] := by
    have h : I + 1 ∉ (Finset.Icc 1 I : Finset ℕ) := fun h => by have := (Finset.mem_Icc.mp h).2; omega
    simp only [leaves, rankedCoreChildLists, dif_neg h]
  refine hOne.trans ?_
  have hByValue := hGroups.flatMap_right (fun p : ℕ × ℕ => leaves p.1 ++ leaves p.2)
  rw [List.flatMap_map] at hByValue
  exact hByValue.trans (core.partition.grouped.realEnds_flatMap leaves hTail)

theorem nonhub_leaf_lists_nodup (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    ((Finset.Icc 1 I : Finset ℕ).toList.flatMap (fun i => (rankedCoreChildLists O available rank i).leafChildren)).Nodup := by
  classical
  let ranks := (Finset.Icc 1 I : Finset ℕ).toList
  let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
  have hList (i : ℕ) (hi : i ∈ ranks) : leaves i = (available (rank.symm ⟨i, Finset.mem_toList.mp hi⟩).val).toList := by
    unfold leaves rankedCoreChildLists
    rw [dif_pos (Finset.mem_toList.mp hi)]
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro i hi
    change (leaves i).Nodup
    rw [hList i hi]
    exact Finset.nodup_toList _
  · apply (Finset.nodup_toList (Finset.Icc 1 I : Finset ℕ)).imp_of_mem
    intro i j hi hj hne
    apply List.disjoint_left.mpr
    intro w h₁ h₂
    change w ∈ leaves i at h₁
    change w ∈ leaves j at h₂
    rw [hList i hi] at h₁
    rw [hList j hj] at h₂
    have h := (hOwner _ w (Finset.mem_toList.mp h₁)).symm.trans (hOwner _ w (Finset.mem_toList.mp h₂))
    exact hne (congrArg Subtype.val (rank.symm.injective (Subtype.ext h)))

theorem matched_leaf_lists_nodup (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    ((matched core seed).flatMap MatchedChildren.directLeaves ++ (matched core seed).flatMap MatchedChildren.cycleLeaves).Nodup := by
  classical
  let groups := core.partition.grouped.pairs.attach.toList
  let matchedBy := fun p : core.partition.grouped.pairs => (seed.packing p).pairs.map MatchedChildren.classify
  let role (m : MatchedChildren {v : V // v ≠ g} Leaf) := m.directLeaves ++ m.cycleLeaves
  let raw (p : core.partition.grouped.pairs) :=
    let pack := seed.packing p
    let left := (rankedCoreChildLists O available rank p.val.1).leafChildren
    let right := (rankedCoreChildLists O available rank p.val.2).leafChildren
    let r := core.pairReserve p
    (matchedBy p).flatMap role ++ (pack.leftRest.filterMap MatchedChildren.leafVertex ++ pack.rightRest.filterMap MatchedChildren.leafVertex) ++
      (left.take r ++ right.take r)
  have hRaw : (groups.flatMap raw).Nodup := (grouped_leaf_inventory core seed).nodup_iff.mpr (nonhub_leaf_lists_nodup owner hOwner)
  have hOnly : ((matched core seed).flatMap role) <+ groups.flatMap raw := by
    change ((groups.flatMap matchedBy).flatMap role) <+ _
    rw [List.flatMap_assoc]
    apply List.Sublist.flatMap_right
    intro p _
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  exact (List.flatMap_append_perm (matched core seed) MatchedChildren.directLeaves MatchedChildren.cycleLeaves).nodup_iff.mpr
    (hOnly.nodup hRaw)

theorem ranked_reserve_inventory [DecidableEq Leaf] (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    let groups := core.partition.grouped.pairs.attach.toList
    let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
    (groups.flatMap (fun p => (leaves p.val.1).take (core.pairReserve p) ++ (leaves p.val.2).take (core.pairReserve p))).Perm
      ((Finset.univ : Finset core.providers).toList.flatMap (fun v => (reservedAt core (available := available) v.val).toList)) := by
  classical
  intro groups leaves
  let reserves (i : ℕ) := (leaves i).take (if i ∈ core.partition.classes none then B else 0)
  have hSentinel : leaves (I + 1) = [] := by
    have hn : I + 1 ∉ (Finset.Icc 1 I : Finset ℕ) := fun h => by have := (Finset.mem_Icc.mp h).2; omega
    simp only [leaves, rankedCoreChildLists, dif_neg hn]
  have hLocal (p : core.partition.grouped.pairs) : (leaves p.val.2).take (core.pairReserve p) = reserves p.val.2 := by
    by_cases hr : p.val.2 ∈ (Finset.Icc 1 I : Finset ℕ)
    · let r : Rank I := ⟨p.val.2, hr⟩
      have hOwn := (core.partition.grouped.owner_eq_iff r p).mpr (Or.inr rfl)
      have hg := core.partition.owner_first_providerClass r
      rw [hOwn] at hg
      change (leaves p.val.2).take (if p.val.1 ∈ core.partition.classes none then B else 0) = reserves p.val.2
      simp only [reserves, hg, r]
    · have hRank := core.partition.grouped.rankBounds p.val p.property
      have hTail : p.val.2 = I + 1 := by
        have hToo : ¬(1 ≤ p.val.2 ∧ p.val.2 ≤ I) := by simpa using hr
        omega
      simp [reserves, hTail, hSentinel]
  have hp : (groups.flatMap (fun p => (leaves p.val.1).take (core.pairReserve p) ++ (leaves p.val.2).take (core.pairReserve p))).Perm
      (groups.flatMap (fun p => reserves p.val.1 ++ reserves p.val.2)) := by
    exact List.Perm.flatMap_left _ (fun p _ => List.Perm.of_eq (by rw [hLocal p]; rfl))
  have hGroups : (groups.map Subtype.val).Perm core.partition.grouped.pairs.toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
    intro p
    simp only [groups, Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
    exact ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  have hByValue := hGroups.flatMap_right (fun p : ℕ × ℕ => reserves p.1 ++ reserves p.2)
  rw [List.flatMap_map] at hByValue
  have hAll := core.partition.grouped.realEnds_flatMap reserves (by simp [reserves, hSentinel])
  refine hp.trans (hByValue.trans (hAll.trans ?_))
  let ranks := (Finset.Icc 1 I : Finset ℕ).toList
  have hRankNo : (ranks.flatMap reserves).Nodup := by
    have hSub : (ranks.flatMap reserves) <+ ranks.flatMap leaves :=
      List.Sublist.flatMap_right _ (fun _ _ => List.take_sublist _ _)
    exact hSub.nodup (nonhub_leaf_lists_nodup owner hOwner)
  have hProviderNo : ((Finset.univ : Finset core.providers).toList.flatMap
      (fun v => (reservedAt core (available := available) v.val).toList)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => Finset.nodup_toList _, ?_⟩
    apply (Finset.nodup_toList (Finset.univ : Finset core.providers)).imp
    intro v w hNe
    apply List.disjoint_left.mpr
    intro x hv hw
    have he := (hOwner _ _ (reservedAt_subset core _ (Finset.mem_toList.mp hv))).symm.trans
      (hOwner _ _ (reservedAt_subset core _ (Finset.mem_toList.mp hw)))
    exact hNe (Subtype.ext he)
  have hAt (i : ℕ) (hi : i ∈ Rank I) (w : Leaf) :
      w ∈ reserves i ↔ w ∈ reservedAt core (available := available) (rank.symm ⟨i, hi⟩).val := by
    let v := rank.symm (⟨i, hi⟩ : Rank I)
    have hv : (rank v).val = i := by simp [v]
    have hClass : i ∈ core.partition.classes none ↔ v.val ∈ core.providers := by
      simpa only [hv] using core.partition.providerClass v
    simp only [reserves, leaves, rankedCoreChildLists, dif_pos hi, reservedAt]
    change w ∈ (available v.val).toList.take (if i ∈ core.partition.classes none then B else 0) ↔
      w ∈ (if v.val ∈ core.providers then ((available v.val).toList.take B).toFinset else ∅)
    by_cases h : v.val ∈ core.providers
    · rw [if_pos (hClass.mpr h), if_pos h]
      exact List.mem_toFinset.symm
    · rw [if_neg (fun h' => h (hClass.mp h')), if_neg h]
      simp
  apply (List.perm_ext_iff_of_nodup hRankNo hProviderNo).mpr
  intro w
  constructor
  · intro hw
    obtain ⟨i, hi, hIn⟩ := List.mem_flatMap.mp hw
    let r : Rank I := ⟨i, Finset.mem_toList.mp hi⟩
    let v := rank.symm r
    have hr := (hAt i r.property w).mp hIn
    have hv : v.val ∈ core.providers := by
      by_contra h
      change w ∈ reservedAt core (available := available) v.val at hr
      rw [reservedAt, if_neg h] at hr
      exact Finset.notMem_empty w hr
    exact List.mem_flatMap.mpr ⟨⟨v.val, hv⟩, Finset.mem_toList.mpr (Finset.mem_univ _), Finset.mem_toList.mpr hr⟩
  · intro hw
    obtain ⟨v, _, hIn⟩ := List.mem_flatMap.mp hw
    have hv : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
    let r := rank ⟨v.val, hv⟩
    have hz : (rank.symm r).val = v.val := by simp [r]
    refine List.mem_flatMap.mpr ⟨r.val, Finset.mem_toList.mpr r.property, (hAt _ r.property _).mpr ?_⟩
    exact hz.symm ▸ Finset.mem_toList.mp hIn

theorem separated_nonhub_leaf_inventory [DecidableEq Leaf] (owner : Leaf → V)
    (hOwner : ∀ u w, w ∈ available u → owner w = u) :
    let groups := core.partition.grouped.pairs.attach.toList
    let leaves (i : ℕ) := (rankedCoreChildLists O available rank i).leafChildren
    let direct := (matched core seed).flatMap MatchedChildren.directLeaves
    let cycles := (matched core seed).flatMap MatchedChildren.cycleLeaves
    let rest := groups.flatMap (fun p => (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++
      (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex)
    let reserves := (Finset.univ : Finset core.providers).toList.flatMap (fun v => (reservedAt core (available := available) v.val).toList)
    ((Finset.Icc 1 I : Finset ℕ).toList.flatMap leaves).Perm (direct ++ cycles ++ rest ++ reserves) := by
  intro groups leaves direct cycles rest reserves
  let pick (p : core.partition.grouped.pairs) :=
    ((seed.packing p).pairs.map MatchedChildren.classify).flatMap (fun m => m.directLeaves ++ m.cycleLeaves)
  let left (p : core.partition.grouped.pairs) := (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++
    (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex
  let reserve (p : core.partition.grouped.pairs) := (leaves p.val.1).take (core.pairReserve p) ++
    (leaves p.val.2).take (core.pairReserve p)
  have h := (grouped_leaf_inventory core seed).symm
  change (_ : List Leaf).Perm (groups.flatMap (fun p => (pick p ++ left p) ++ reserve p)) at h
  have hOne := (List.flatMap_append_perm groups (fun p => pick p ++ left p) reserve).symm
  have hTwo := (List.flatMap_append_perm groups pick left).symm.append_right (groups.flatMap reserve)
  have hPick : (groups.flatMap pick).Perm (direct ++ cycles) := by
    change (groups.flatMap pick).Perm ((matched core seed).flatMap MatchedChildren.directLeaves ++
      (matched core seed).flatMap MatchedChildren.cycleLeaves)
    simpa only [matched, pick, groups, List.flatMap_assoc] using
      (List.flatMap_append_perm (matched core seed) MatchedChildren.directLeaves MatchedChildren.cycleLeaves).symm
  exact h.trans (hOne.trans (hTwo.trans ((hPick.append_right rest).append (ranked_reserve_inventory core owner hOwner))))

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Digit Inventory -/

section

/-! An exact inventory of the eight leaves requested by each pair of
prepared two-digit paths. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable abbrev AllocatedRequest := (Finset.univ : Finset (RequestIndex core seed))

noncomputable def allocatedRequests : List (AllocatedRequest core seed) := (Finset.univ : Finset (AllocatedRequest core seed)).toList

theorem allocatedRequests_exact : (allocatedRequests core seed).Nodup ∧ ∀ r, r ∈ allocatedRequests core seed :=
  ⟨Finset.nodup_toList _, fun r => Finset.mem_toList.mpr (Finset.mem_univ r)⟩

theorem prepared_digit_requests {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    {guard initial : ℤ} (paths : PreparedPaths core seed layout guard initial) (values : Batch core layout → ℤ) :
    let keys := allocatedRequests core seed
    let demands := keys.flatMap ProviderAllocation.requestLeafDemands
    let label := integerLabel core layout values
    let slot := vertexSlots core layout
    let byRequest := fun r : AllocatedRequest core seed =>
      ((paths.path r.val true).leafRoute values).arrows ++ ((paths.path r.val false).leafRoute values).arrows
    demands.Nodup ∧ (∀ d, d ∈ demands) ∧
      ((keys.flatMap byRequest).map (fun a => a.2 - a.1)).Perm
        (demands.map (fun d => label (layout.allocation.batchLeafParent slot d).val)) := by
  intro keys demands label slot byRequest
  have hKeys := allocatedRequests_exact core seed
  have hDemands := ProviderAllocation.all_requestLeafDemands keys hKeys.1 hKeys.2
  refine ⟨hDemands.1, hDemands.2, ?_⟩
  unfold label
  rw [integerLabel_eq_coreLabel core layout values]
  exact layout.allocation.all_return_pairs_use_reserved_leaves slot core.fixed.label values keys
    (fun r => paths.path r.val) (fun r s => paths.firstBatch r.val s) (fun r s => paths.secondBatch r.val s)
    (fun r => paths.opposite r.val)

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Route Demands -/

section

/-! Sum the shift inventories of the core and auxiliary returns. The
ordinary digit demand is independent of the extra extension and guard leaves. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout
open scoped List

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
variable (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)

def shifts (route : LeafRoute) : List ℤ := route.arrows.map (fun a => a.2 - a.1)

noncomputable def childCorrections (label : V → ℤ) (v : {w : V // w ≠ g}) : List ℤ :=
  if v.val ∈ core.providers then [label v.val, -label v.val]
  else if v.val ∈ core.exceptionalVertices then [(Q : ℤ)] else []

theorem routed_core_shift_inventory :
    let label := integerLabel core layout values
    let vs := (routedChildren core seed).attach.toList
    let actual := vs.map (fun v => routeByChild core seed layout paths values v.val)
    let pure := vs.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)
    (actual.flatMap shifts).Perm (pure.flatMap shifts ++ vs.flatMap (fun v => childCorrections core label v.val)) := by
  intro label vs actual pure
  have hByChild : (actual.flatMap shifts).Perm
      (vs.flatMap (fun v => shifts ((coreReturnPath core seed layout paths v).leafRoute values) ++ childCorrections core label v.val)) := by
    change ((vs.map (fun v => routeByChild core seed layout paths values v.val)).flatMap shifts).Perm _
    rw [List.flatMap_map]
    apply List.Perm.flatMap_left
    intro v _
    exact (routeByChild_prepared core seed layout paths values v).2.2.2
  refine hByChild.trans ?_
  change _ ~ ((vs.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)).flatMap shifts) ++ _
  rw [List.flatMap_map]
  exact (List.flatMap_append_perm vs _ _).symm

theorem immediate_core_shift_inventory (hg : g ∈ hubs) (owner : Leaf → V)
    (hOpposite : ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.left +
        Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.right = 0) :
    ((((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values)).flatMap shifts) =
      ((matched core seed).flatMap MatchedChildren.directLeaves).map (integerLabel core layout values ∘ owner) := by
  let label := integerLabel core layout values
  let arrow := integerCoreArrow (O := O) label
  have hRoutes : ((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values) =
      (matched core seed).flatMap (MatchedChildren.immediateRoutes arrow) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro m hm
    cases m with
    | coreCore _ _ => rfl
    | leafLeaf _ _ => rfl
    | coreLeaf c l =>
      have hc := immediate_child_not_routed core seed hg (.coreLeaf c l) hm List.mem_cons_self
      simp [CoreReturnRequest.immediate, MatchedChildren.immediateRoutes, routeByChild, hc, arrow, integerCoreArrow, label]
    | leafCore l c =>
      have hc := immediate_child_not_routed core seed hg (.leafCore l c) hm List.mem_cons_self
      simp [CoreReturnRequest.immediate, MatchedChildren.immediateRoutes, routeByChild, hc, arrow, integerCoreArrow, label]
  rw [hRoutes]
  have h := matched_immediate_shifts core seed label owner hOpposite
  rw [List.map_flatMap] at h
  exact h

theorem reservoir_network_shift_inventory [Nonempty (Batch core layout)] (hg : g ∈ hubs) (owner : Leaf → V)
    (hOpposite : ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.left +
        Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) (integerLabel core layout values)))
          (integerLabel core layout values ∘ owner) m.right = 0)
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let label := integerLabel core layout values
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let digit := (allocatedRequests core seed).flatMap ProviderAllocation.requestLeafDemands
    let digitShifts := digit.map (fun d => label (layout.allocation.batchLeafParent (vertexSlots core layout) d).val)
    let extra := (routedChildren core seed).attach.toList.flatMap (fun v => childCorrections core label v.val)
    let qShifts := List.replicate 70 (Q : ℤ)
    let guardShifts := List.replicate (2 * (unmatchedShifts core seed).countP (fun d => decide (d < 0))) guard
    let immediate := ((matched core seed).flatMap MatchedChildren.directLeaves).map (label ∘ owner)
    ((routes.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1)).Perm
      (digitShifts ++ extra ++ qShifts ++ guardShifts ++ immediate) := by
  intro label routes digit digitShifts extra qShifts guardShifts immediate
  let aux := List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)
  let pureCore := (routedChildren core seed).attach.toList.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)
  let coreRoutes := O.otherChildren.map (routeByChild core seed layout paths values)
  let W := reservoirWalkReturn Q guard (unmatchedShifts core seed) inside
  have hAux : (shifts W).Perm (qShifts ++ (aux.flatMap shifts ++ guardShifts)) := by
    have h := (reservoir_walk_prepared_inventory core seed layout paths values inside hInside).2
    simp only [List.map_flatMap] at h
    exact h
  have hCore : (coreRoutes.flatMap shifts).Perm (pureCore.flatMap shifts ++ extra ++ immediate) := by
    have hCover := (core_return_coverage core seed layout paths values hg).symm.flatMap_right shifts
    have hActive : (((routedChildren core seed).toList.map (routeByChild core seed layout paths values)).flatMap shifts).Perm
        (pureCore.flatMap shifts ++ extra) := by
      have hAttach : ((routedChildren core seed).attach.toList.map Subtype.val).Perm (routedChildren core seed).toList := by
        refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
        intro v
        simp only [Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
        exact ⟨fun ⟨w, hw⟩ => hw ▸ w.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
      have h := (hAttach.map (routeByChild core seed layout paths values)).flatMap_right shifts
      refine h.symm.trans ?_
      simpa only [List.map_map, Function.comp_def, pureCore, extra] using routed_core_shift_inventory core seed layout paths values
    rw [List.flatMap_append, immediate_core_shift_inventory core seed layout paths values hg owner hOpposite] at hCover
    exact hCover.trans (hActive.append_right _)
  have hDigit : ((pureCore ++ aux).flatMap shifts).Perm digitShifts := by
    have hParts := (prepared_routes_partition core seed layout paths values hg).flatMap_right shifts
    have hRequests : ((allocatedRequests core seed).map Subtype.val).Perm (Finset.univ : Finset (RequestIndex core seed)).toList := by
      apply (List.perm_ext_iff_of_nodup ((allocatedRequests_exact core seed).1.map Subtype.val_injective) (Finset.nodup_toList _)).mpr
      intro i
      refine iff_of_true ?_ (Finset.mem_toList.mpr (Finset.mem_univ _))
      exact List.mem_map.mpr ⟨⟨i, Finset.mem_univ _⟩, (allocatedRequests_exact core seed).2 _, rfl⟩
    have hRel := hRequests.symm.flatMap_right (fun i => [((paths.path i true).leafRoute values), ((paths.path i false).leafRoute values)])
    have hRoute := hParts.trans (hRel.flatMap_right shifts)
    refine hRoute.trans ?_
    have hDigit := (prepared_digit_requests core seed layout paths values).2.2
    simpa only [List.flatMap_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_flatMap, List.map_append, shifts, digitShifts, digit, label] using hDigit
  rw [List.map_flatMap]
  change ((shifts W) ++ coreRoutes.flatMap shifts).Perm _
  refine (hAux.append hCore).trans ?_
  rw [List.flatMap_append] at hDigit
  have hSwap : (qShifts ++ (aux.flatMap shifts ++ guardShifts) ++ (pureCore.flatMap shifts ++ extra ++ immediate)).Perm
      ((pureCore.flatMap shifts ++ aux.flatMap shifts) ++ extra ++ qShifts ++ guardShifts ++ immediate) := by
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    ac_rfl
  exact hSwap.trans ((((hDigit.append_right extra).append_right qShifts).append_right guardShifts).append_right immediate)

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Leaf Selection -/

section

/-! Select the actual graph leaves for digits, provider corrections, and
the fixed or guarded steps. All selections are injective on the demands. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable abbrev ProviderDemands (extended : Finset core.providers) :=
  ProviderAllocation.BatchLeafDemand (requests := (Finset.univ : Finset (RequestIndex core seed))) ⊕ ProviderOpposite.Demand extended

noncomputable def providerDemandParent (extended : Finset core.providers) : ProviderDemands core seed extended → core.providers :=
  Sum.elim (layout.allocation.batchLeafParent (vertexSlots core layout))
    (ProviderOpposite.extensionParent (vertexSlots core layout) extended)

theorem choose_reservoir_provider_leaves (hB : 100 ≤ B) (extended : Finset core.providers)
    (embed : V ↪ U) (ambientAvailable : U → Finset U)
    (hAmbient : ∀ v, ambientAvailable (embed v) = available v)
    (hGraphLeaves : ∀ v w, w ∈ ambientAvailable v → IsLeafAt T w v)
    (hMany : ∀ v ∈ candidates, 4 * B ≤ (available v).card) :
    ∃ selected : ProviderDemands core seed extended ↪ U,
      (∀ d, let parent := (providerDemandParent core seed layout extended d).val
        selected d ∈ reservedAt core (available := available) parent ∧ IsLeafAt T (selected d) (embed parent)) ∧
      ∀ v : core.providers,
        (reservedAt core (available := available) v.val \ Finset.univ.map selected).card =
          (reservedAt core (available := available) (ProviderOpposite.opposite (vertexSlots core layout) v).val \
            Finset.univ.map selected).card := by
  classical
  let project : core.providers ↪ U := (⟨Subtype.val, Subtype.val_injective⟩ : core.providers ↪ V).trans embed
  let reserved (u : U) : Finset U := if h : ∃ v : core.providers, project v = u then
    reservedAt core (available := available) h.choose.val else ∅
  have hProject (v : core.providers) : reserved (project v) = reservedAt core (available := available) v.val := by
    have h : ∃ w : core.providers, project w = project v := ⟨v, rfl⟩
    change (if hw : ∃ w : core.providers, project w = project v then reservedAt core (available := available) hw.choose.val else ∅) = _
    rw [dif_pos h, project.injective h.choose_spec]
  have hAt (u w : U) (hw : w ∈ reserved u) : IsLeafAt T w u := by
    by_cases h : ∃ v : core.providers, project v = u
    · obtain ⟨v, rfl⟩ := h
      rw [hProject] at hw
      exact hGraphLeaves (embed v.val) w (by rw [hAmbient]; exact reservedAt_subset core v.val hw)
    · change w ∈ (if hv : ∃ v : core.providers, project v = u then reservedAt core (available := available) hv.choose.val else ∅) at hw
      rw [dif_neg h] at hw
      exact (Finset.notMem_empty _ hw).elim
  obtain ⟨selected, hSel⟩ := layout.allocation.exists_reserve_leaf_selection (vertexSlots core layout) extended project
    reserved hB hAt (fun v => by rw [hProject, reservedAt_card core hMany v])
  refine ⟨selected, ?_, ?_⟩
  · intro d
    have hd := hSel d
    have hp : Sum.elim (project ∘ layout.allocation.batchLeafParent (vertexSlots core layout))
        (project ∘ ProviderOpposite.extensionParent (vertexSlots core layout) extended) d =
        project (providerDemandParent core seed layout extended d) := by cases d <;> rfl
    rw [hp, hProject] at hd
    exact hd
  · intro v
    have hSizes (w : core.providers) : (reserved (project w)).card =
        (reserved (project (ProviderOpposite.opposite (vertexSlots core layout) w))).card := by
      rw [hProject, hProject, reservedAt_card core hMany w, reservedAt_card core hMany]
    have hEq := layout.allocation.remaining_reserve_counts_equal (vertexSlots core layout) extended project reserved hAt
      selected (fun d => (hSel d).1) hSizes v
    rw [hProject, hProject] at hEq
    exact hEq

theorem choose_reservoir_fixed_leaves (embed : V ↪ U) (ambientAvailable : U → Finset U)
    (hAmbient : ∀ v, ambientAvailable (embed v) = available v)
    (hGraphLeaves : ∀ v w, w ∈ ambientAvailable v → IsLeafAt T w v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs) (hMany : ∀ v ∈ candidates, 4 * B ≤ (available v).card)
    {nSpecial nGuards : ℕ} (hSpecial : 70 + nSpecial ≤ 4 * B) (hGuards : nGuards ≤ (available guardParent).card) :
    ∃ selected : Fin (70 + nSpecial) ⊕ Fin nGuards ↪ U,
      ∀ d, let v := Sum.elim (fun _ => core.high) (fun _ => guardParent) d
        selected d ∈ available v ∧ IsLeafAt T (selected d) (embed v) := by
  have hNe : embed core.high ≠ embed guardParent := fun h => core.highNonhub ((embed.injective h).symm ▸ hGuardHub)
  have hHigh := hMany core.high (core.marked _ (Finset.mem_insert_self _ _)).1
  obtain ⟨selected, hSelected⟩ := choose_two_leaf_quotas ambientAvailable hGraphLeaves (embed core.high) (embed guardParent) hNe
    (nQ := 70 + nSpecial) (nGuard := nGuards) (by rw [hAmbient]; exact hSpecial.trans hHigh) (by rwa [hAmbient])
  refine ⟨selected, ?_⟩
  rintro (d | d)
  · simpa only [Sum.elim_inl, hAmbient] using hSelected (.inl d)
  · simpa only [Sum.elim_inr, hAmbient] using hSelected (.inr d)

noncomputable def directLeavesSet : Finset U := ((matched core seed).flatMap MatchedChildren.directLeaves).toFinset

theorem direct_leaf_roles (owner : U → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (d : directLeavesSet core seed) : d.val ∈ available (owner d.val) ∧ d.val ∉ reservedAt core (available := available) (owner d.val) := by
  obtain ⟨m, hm, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp d.property)
  have hRole : m.left = .inr d.val ∨ m.right = .inr d.val := by
    cases m <;> simp_all [MatchedChildren.directLeaves, MatchedChildren.left, MatchedChildren.right]
  exact ⟨matched_leaf_available core seed owner hOwner m hm d.val hRole,
    matched_leaf_not_reserved core seed owner hOwner m hm d.val hRole⟩

theorem reserve_picks_disjoint_direct (extended : Finset core.providers) (owner : U → V)
    (hOwner : ∀ u w, w ∈ available u → owner w = u) (selected : ProviderDemands core seed extended ↪ U)
    (hSelected : ∀ d, selected d ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val) :
    ∀ d k, selected d ≠ (k : directLeavesSet core seed).val := by
  intro d k he
  have hv := hOwner _ _ (reservedAt_subset core _ (hSelected d))
  have hMem := hSelected d
  rw [he, ← hv, he] at hMem
  exact (direct_leaf_roles core seed owner hOwner k).2 hMem

noncomputable abbrev RouteDemands (extended : Finset core.providers) (nSpecial nGuards : ℕ) :=
  (ProviderDemands core seed extended ⊕ (Fin (70 + nSpecial) ⊕ Fin nGuards)) ⊕ directLeavesSet core seed

noncomputable def routeDemandParent (extended : Finset core.providers) (guardParent : V) {nSpecial nGuards : ℕ}
    (owner : U → V) : RouteDemands core seed extended nSpecial nGuards → V :=
  Sum.elim (Sum.elim (fun d => (providerDemandParent core seed layout extended d).val)
    (Sum.elim (fun _ => core.high) (fun _ => guardParent))) (owner ∘ Subtype.val)

theorem choose_reservoir_route_leaves (hB : 100 ≤ B) (extended : Finset core.providers)
    (embed : V ↪ U) (ambientAvailable : U → Finset U)
    (hAmbient : ∀ v, ambientAvailable (embed v) = available v)
    (hGraphLeaves : ∀ v w, w ∈ ambientAvailable v → IsLeafAt T w v)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hDirectAway : ∀ d : directLeavesSet core seed, owner d.val ∉ insert core.high hubs)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs) (hMany : ∀ v ∈ candidates, 4 * B ≤ (available v).card)
    {nSpecial nGuards : ℕ} (hSpecial : 70 + nSpecial ≤ 4 * B) (hGuards : nGuards ≤ (available guardParent).card) :
    ∃ chosen : RouteDemands core seed extended nSpecial nGuards ↪ U,
      (∀ d : directLeavesSet core seed, chosen (.inr d) = d.val) ∧
      (∀ d : ProviderDemands core seed extended,
        chosen (.inl (.inl d)) ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val) ∧
      (∀ d, let p := routeDemandParent core seed layout extended guardParent owner d
        chosen d ∈ available p ∧ IsLeafAt T (chosen d) (embed p)) ∧
      ∀ v : core.providers,
        (reservedAt core (available := available) v.val \ Finset.univ.map chosen).card =
          (reservedAt core (available := available) (ProviderOpposite.opposite (vertexSlots core layout) v).val \
            Finset.univ.map chosen).card := by
  classical
  obtain ⟨provider, hp, hSame⟩ := choose_reservoir_provider_leaves core seed layout hB extended embed ambientAvailable hAmbient hGraphLeaves hMany
  obtain ⟨fixed, hf⟩ := choose_reservoir_fixed_leaves core embed ambientAvailable hAmbient hGraphLeaves guardParent hGuardHub hMany hSpecial hGuards
  let pOwner (d : ProviderDemands core seed extended) := (providerDemandParent core seed layout extended d).val
  let fOwner : Fin (70 + nSpecial) ⊕ Fin nGuards → V := Sum.elim (fun _ => core.high) (fun _ => guardParent)
  have hFixedOwner (d) : fOwner d ∈ insert core.high hubs := by
    cases d with
    | inl d => exact Finset.mem_insert_self _ _
    | inr d => exact Finset.mem_insert_of_mem hGuardHub
  have hProviderOwner (d) : pOwner d ∉ insert core.high hubs := by
    intro he
    have hv := (providerDemandParent core seed layout extended d).property
    rcases Finset.mem_insert.mp he with he | hg
    · exact core.highNotProvider (he ▸ hv)
    · exact Finset.disjoint_left.mp core.hubsDisjoint hg hv
  have hPF : ∀ a b, provider a ≠ fixed b := leaf_selections_disjoint provider fixed (embed ∘ pOwner) (embed ∘ fOwner)
    (fun d => (hp d).2) (fun d => (hf d).2) (fun a b he => hProviderOwner a ((embed.injective he).symm ▸ hFixedOwner b))
  let direct : directLeavesSet core seed ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  have hDirectLeaf (d : directLeavesSet core seed) : IsLeafAt T (direct d) (embed (owner d.val)) :=
    hGraphLeaves _ _ (by rw [hAmbient]; exact (direct_leaf_roles core seed owner hOwner d).1)
  have hFD : ∀ a b, fixed a ≠ direct b := leaf_selections_disjoint fixed direct (embed ∘ fOwner) (embed ∘ owner ∘ Subtype.val)
    (fun d => (hf d).2) hDirectLeaf (fun a b he => by
      have he' : fOwner a = owner b.val := embed.injective he
      apply hDirectAway b
      rw [← he']
      exact hFixedOwner a)
  have hPD := reserve_picks_disjoint_direct core seed layout extended owner hOwner provider (fun d => (hp d).1)
  let nonDirect := disjointDemandEmbedding provider fixed hPF
  have hD : ∀ a b, nonDirect a ≠ direct b := by
    rintro (d | d) b
    · exact hPD d b
    · exact hFD d b
  let chosen := disjointDemandEmbedding nonDirect direct hD
  refine ⟨chosen, fun _ => rfl, fun d => (hp d).1, ?_, ?_⟩
  · rintro ((d | d) | d)
    · exact ⟨reservedAt_subset core _ (hp d).1, (hp d).2⟩
    · exact hf d
    · exact ⟨(direct_leaf_roles core seed owner hOwner d).1, hDirectLeaf d⟩
  · have hReplace (v : core.providers) : reservedAt core (available := available) v.val \ Finset.univ.map chosen =
        reservedAt core (available := available) v.val \ Finset.univ.map provider := by
      ext w
      have hIn (hw : w ∈ reservedAt core (available := available) v.val) :
          w ∈ Finset.univ.map chosen ↔ w ∈ Finset.univ.map provider := by
        constructor
        · intro h
          obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp h
          rcases d with (d | d) | d
          · exact Finset.mem_map_of_mem _ (Finset.mem_univ d)
          · have hV := hOwner v.val (fixed d) (reservedAt_subset core _ hw)
            have hf' := hOwner _ _ (hf d).1
            have hFixed : fOwner d = v.val := hf'.symm.trans hV
            rcases Finset.mem_insert.mp (hFixed ▸ hFixedOwner d) with he | he
            · exact (core.highNotProvider (he ▸ v.property)).elim
            · exact (Finset.disjoint_left.mp core.hubsDisjoint he v.property).elim
          · have hV := hOwner v.val d.val (reservedAt_subset core _ hw)
            rw [← hV] at hw
            exact ((direct_leaf_roles core seed owner hOwner d).2 hw).elim
        · intro h
          obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp h
          exact Finset.mem_map.mpr ⟨.inl (.inl d), Finset.mem_univ _, rfl⟩
      exact ⟨fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hh => (Finset.mem_sdiff.mp h).2 ((hIn (Finset.mem_sdiff.mp h).1).mpr hh)⟩,
        fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hh => (Finset.mem_sdiff.mp h).2 ((hIn (Finset.mem_sdiff.mp h).1).mp hh)⟩⟩
    intro v
    rw [hReplace, hReplace]
    exact hSame v

theorem selected_hub_leaves_are_guards (extended : Finset core.providers) (guardParent : V) (hGuard : guardParent ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hDirectAway : ∀ d : directLeavesSet core seed, owner d.val ∉ hubs)
    {nSpecial nGuards : ℕ} (chosen : RouteDemands core seed extended nSpecial nGuards ↪ U)
    (hDirect : ∀ d : directLeavesSet core seed, chosen (.inr d) = d.val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent core seed layout extended guardParent owner d)) (w : U) :
    (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔ ∃ i : Fin nGuards, chosen (.inl (.inr (.inr i))) = w := by
  constructor
  · rintro ⟨⟨d, rfl⟩, hHub⟩
    rcases d with (d | d) | d
    · have hv := hOwner _ _ (hChosen (.inl (.inl d)))
      rw [hv] at hHub
      exact (Finset.disjoint_left.mp core.hubsDisjoint hHub (providerDemandParent core seed layout extended d).property).elim
    · rcases d with d | d
      · have h := hOwner _ _ (hChosen (.inl (.inr (.inl d))))
        rw [h] at hHub
        exact (core.highNonhub hHub).elim
      · exact ⟨d, rfl⟩
    · rw [hDirect d] at hHub
      exact (hDirectAway d hHub).elim
  · rintro ⟨i, rfl⟩
    exact ⟨⟨.inl (.inr (.inr i)), rfl⟩, (hOwner _ _ (hChosen (.inl (.inr (.inr i))))).symm ▸ hGuard⟩

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Residual Inventory -/

section

/-! Remove the selected return leaves from the nonhub leaf inventory.
Matched leaf pairs stay intact, and the remaining reserve is taken at each
provider after subtracting the selected graph leaves. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable def nonhubLeaves (_core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank) : List U :=
  (Finset.Icc 1 I : Finset ℕ).toList.flatMap (fun i => (rankedCoreChildLists O available rank i).leafChildren)

theorem nonhubLeaves_mem (w : U) : w ∈ nonhubLeaves core (available := available) ↔ ∃ v ∉ hubs, w ∈ available v := by
  classical
  constructor
  · intro hw
    obtain ⟨i, hi, hIn⟩ := List.mem_flatMap.mp hw
    let r : Rank I := ⟨i, Finset.mem_toList.mp hi⟩
    let v := rank.symm r
    refine ⟨v.val, v.property, ?_⟩
    have hi' : i ∈ Finset.Icc 1 I := Finset.mem_toList.mp hi
    rw [rankedCoreChildLists, dif_pos hi'] at hIn
    exact Finset.mem_toList.mp hIn
  · rintro ⟨v, hv, hw⟩
    let r := rank ⟨v, hv⟩
    refine List.mem_flatMap.mpr ⟨r.val, Finset.mem_toList.mpr r.property, ?_⟩
    rw [rankedCoreChildLists, dif_pos r.property]
    change w ∈ (available (rank.symm (rank ⟨v,hv⟩)).val).toList
    rwa [Equiv.symm_apply_apply, Finset.mem_toList]

theorem residual_nonhub_inventory (extended : Finset core.providers) (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) {nSpecial nGuards : ℕ}
    (chosen : RouteDemands core seed extended nSpecial nGuards ↪ U)
    (hDirect : ∀ d : directLeavesSet core seed, chosen (.inr d) = d.val)
    (hReserve : ∀ d : ProviderDemands core seed extended,
      chosen (.inl (.inl d)) ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent core seed layout extended guardParent owner d)) :
    let picked := (Finset.univ : Finset (RouteDemands core seed extended nSpecial nGuards)).map chosen
    let cycles := (matched core seed).flatMap MatchedChildren.cycleLeaves
    let rest := (unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex
    let reserves := (Finset.univ : Finset core.providers).toList.flatMap
      (fun v => (reservedAt core (available := available) v.val \ picked).toList)
    ((nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))).Perm
      (cycles ++ rest.filter (fun w => decide (w ∉ picked)) ++ reserves) := by
  classical
  intro picked cycles rest reserves
  let valid (w : U) := decide (w ∉ picked)
  let direct := (matched core seed).flatMap MatchedChildren.directLeaves
  let reserveBefore := (Finset.univ : Finset core.providers).toList.flatMap (fun v => (reservedAt core (available := available) v.val).toList)
  have hInventory := separated_nonhub_leaf_inventory core seed owner hOwner
  change (nonhubLeaves core (available := available)).Perm (direct ++ cycles ++
    (core.partition.grouped.pairs.attach.toList.flatMap (fun p => (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++
      (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex)) ++ reserveBefore) at hInventory
  have hRest : rest = core.partition.grouped.pairs.attach.toList.flatMap
      (fun p => (seed.packing p).leftRest.filterMap MatchedChildren.leafVertex ++ (seed.packing p).rightRest.filterMap MatchedChildren.leafVertex) := by
    simp only [rest, unmatchedNonhubChildren, List.filterMap_flatMap, List.filterMap_append]
  rw [← hRest] at hInventory
  have hDirectFilter : direct.filter valid = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw
    let d : directLeavesSet core seed := ⟨w, List.mem_toFinset.mpr hw⟩
    have he : w ∈ picked := Finset.mem_map.mpr ⟨.inr d, Finset.mem_univ _, hDirect d⟩
    simp [valid, he]
  have hCycleFilter : cycles.filter valid = cycles := by
    apply List.filter_eq_self.mpr
    intro w hw
    apply decide_eq_true
    intro hp
    obtain ⟨m, hm, hmw⟩ := List.mem_flatMap.mp hw
    have hRole : m.left = .inr w ∨ m.right = .inr w := by
      cases m <;> simp [MatchedChildren.cycleLeaves, MatchedChildren.left, MatchedChildren.right] at hmw ⊢ <;> grind only
    have hNoReserve := matched_leaf_not_reserved core seed owner hOwner m hm w hRole
    have hAway := matched_owner_away_from_high_hubs core seed owner hOwner m hm
    have hAwayW : owner w ∉ insert core.high hubs := by rcases hRole with h | h <;> rw [h] at hAway <;> tauto
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp hp
    rcases d with (d | d) | d
    · have he := hOwner _ _ (hChosen (.inl (.inl d)))
      exact hNoReserve (he.symm ▸ hReserve d)
    · apply hAwayW
      have he := hOwner _ _ (hChosen (.inl (.inr d)))
      rw [he]
      cases d with
      | inl d => exact Finset.mem_insert_self _ _
      | inr d => exact Finset.mem_insert_of_mem hGuardHub
    · rw [hDirect d] at hw
      exact (List.nodup_append.mp (matched_leaf_lists_nodup core seed owner hOwner)).2.2 d.val
        (List.mem_toFinset.mp d.property) d.val hw rfl
  have hReserveFilter : (reserveBefore.filter valid).Perm reserves := by
    rw [List.filter_flatMap]
    apply List.Perm.flatMap_left
    intro v _
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr ?_
    intro w
    simp [valid, Finset.mem_sdiff]
  have hp := hInventory.filter valid
  simp only [List.filter_append, hDirectFilter, hCycleFilter, List.nil_append] at hp
  exact hp.trans (hReserveFilter.append_left _)

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
