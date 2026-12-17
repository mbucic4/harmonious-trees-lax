import Lax902677Proofs.Core.GraphChildPacking
import Lax902677Proofs.Core.GraphReturnPath
import Lax902677Proofs.Core.LeafRoutes
import Lax902677Proofs.Core.ReservoirPathOwners
import Lax902677Proofs.Core.ReturnRequests

/-! ## Group Labels -/

section

/-! Read the actual evaluated core labels in rank-pair order. Each real pair
has opposite labels and all magnitudes satisfy the same linear rank bound. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.ProviderLayout

open GroupedRankPairs
open scoped BigOperators

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}
variable (layout : core.ProviderLayout requests shift M starts)

theorem integerLabel_providers_neg (values : Batch core layout → ℤ) (u v : core.providers) (huv : u ≠ v)
    (hOwner : core.ownerPair u.val = core.ownerPair v.val) :
    integerLabel core layout values v.val = -integerLabel core layout values u.val := by
  let p := vertexSlots core layout u
  let q := vertexSlots core layout v
  have hP := vertexSlots_pair_owner core layout u
  have hQ := vertexSlots_pair_owner core layout v
  have hEq : p.1 = q.1 := layout.slots.pairAt.injective (Subtype.ext (hP.trans (hOwner.trans hQ.symm)))
  have hNe : p.2 ≠ q.2 := fun h => huv ((vertexSlots core layout).injective (Prod.ext hEq h))
  simp only [integerLabel, dif_pos u.property, dif_pos v.property]
  change (if q.2 then (-1 : ℤ) else 1) * (values q.1.1 - if q.1.2 then layout.allocation.batchDigit q.1.1 else 0) =
    -((if p.2 then (-1 : ℤ) else 1) * (values p.1.1 - if p.1.2 then layout.allocation.batchDigit p.1.1 else 0))
  rw [hEq]
  cases hp : p.2 <;> cases hq : q.2 <;> simp_all [hp, hq]

theorem group_labels (values : Batch core layout → ℤ) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    {K : ℕ} (hScale : Q = K * I) (p : core.partition.grouped.pairs) :
    let first := rank.symm (⟨p.val.1, core.partition.grouped.first_rank_mem p⟩ : Rank I)
    let value := integerLabel core layout values first.val
    0 < value ∧ value ≤ (max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B) * p.val.1 : ℕ) ∧
      ∀ hp : p.val.2 ∈ Finset.Icc 1 I,
        integerLabel core layout values (rank.symm (⟨p.val.2, hp⟩ : Rank I)).val = -value := by
  classical
  let P := core.partition.grouped
  let u := rank.symm (⟨p.val.1, P.first_rank_mem p⟩ : Rank I)
  let qRank := rank ⟨core.high, core.highNonhub⟩
  let value := integerLabel core layout values u.val
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  change 0 < value ∧ value ≤ (C * p.val.1 : ℕ) ∧ ∀ hp : p.val.2 ∈ Finset.Icc 1 I,
    integerLabel core layout values (rank.symm (⟨p.val.2, hp⟩ : Rank I)).val = -value
  have hu : (rank u).val = p.val.1 := by simp [u]
  have hUOwn : P.owner (rank u) = p := (P.owner_eq_iff (rank u) p).mpr (Or.inl hu.symm)
  have hUSign : reservoirSign P hubs rank u.val = 1 := by
    rw [reservoirSign, dif_neg u.property, GroupedRankPairs.sign, hUOwn, hu]
    simp
  have hSecond (hp : p.val.2 ∈ Finset.Icc 1 I) :
      let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
      P.owner (rank v) = p ∧ reservoirSign P hubs rank v.val = -1 := by
    let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
    have hv : (rank v).val = p.val.2 := by simp [v]
    have hOwner : P.owner (rank v) = p := (P.owner_eq_iff (rank v) p).mpr (Or.inr hv.symm)
    refine ⟨hOwner, ?_⟩
    rw [reservoirSign, dif_neg v.property, GroupedRankPairs.sign, hOwner, hv]
    simp [((P.rankBounds p.val p.property).2.1.ne).symm]
  have hLargeRank (hMark : u.val ∈ insert core.high core.providers) : value ≤ (C * p.val.1 : ℕ) := by
    have hAt := (core.marked u.val hMark).2.1
    rw [rankOfNonhub, dif_pos u.property, hu] at hAt
    have hAbs := (abs_le.mp (integerLabel_abs_le core layout values hM hMQ hShift hValues u.val)).2
    have hCast : 13 * (Q : ℤ) = ((13 * (K * I) : ℕ) : ℤ) := by exact_mod_cast congrArg (fun n : ℕ => 13 * n) hScale
    have hMag : value ≤ (13 * (K * I) : ℕ) := hAbs.trans_eq hCast
    exact (marked_magnitude_from_rank hB hAt hMag).trans
      (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (le_max_right _ _)))
  by_cases hProvider : p.val.1 ∈ core.partition.classes none
  · have hU : u.val ∈ core.providers := (core.partition.providerClass u).mp (hu.symm ▸ hProvider)
    let pos := vertexSlots core layout ⟨u.val, hU⟩
    have hSigned : (if pos.2 then (-1 : ℤ) else 1) = 1 :=
      (vertexSlots_sign core layout ⟨u.val, hU⟩).trans hUSign
    have hQ : 0 < (Q : ℤ) := by omega
    have hMag := provider_magnitude_range hQ (layout.allocation.batchDigit_interval hM hMQ hShift pos.1.1)
      (hValues pos.1.1) pos.1.2
    have hPositive : 0 < value := by
      rw [show value = integerLabel core layout values u.val from rfl, integerLabel, dif_pos hU]
      change 0 < (if pos.2 then (-1 : ℤ) else 1) * _
      rw [hSigned, one_mul]
      exact (by omega : 0 < 2 * (Q : ℤ)).trans_le hMag.1
    refine ⟨hPositive, hLargeRank (Finset.mem_insert_of_mem hU), fun hp => ?_⟩
    let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
    have hv : (rank v).val = p.val.2 := by simp [v]
    have hVClass := core.partition.providerPair_second core.hubsDisjoint
      (by rw [core.providerCount]; omega) p hProvider
    have hV : v.val ∈ core.providers := (core.partition.providerClass v).mp (hv.symm ▸ hVClass)
    have hDiff : (⟨u.val, hU⟩ : core.providers) ≠ ⟨v.val, hV⟩ := by
      intro h
      have hUV : u = v := Subtype.ext (congrArg (fun z : core.providers => z.val) h)
      have he := hu.symm.trans ((congrArg (fun w : {v : V // v ∉ hubs} => (rank w).val) hUV).trans hv)
      exact (P.rankBounds p.val p.property).2.1.ne he
    have hPair : core.ownerPair u.val = core.ownerPair v.val := by
      rw [ownerPair, ownerPair, dif_pos u.property, dif_pos v.property]
      exact congrArg Subtype.val (hUOwn.trans (hSecond hp).1.symm)
    exact integerLabel_providers_neg core layout values ⟨u.val, hU⟩ ⟨v.val, hV⟩ hDiff hPair
  · have hU : u.val ∉ core.providers := fun h => hProvider (hu ▸ (core.partition.providerClass u).mpr h)
    by_cases hHigh : u.val = core.high
    · have hValue : value = (Q : ℤ) := by
        rw [show value = integerLabel core layout values u.val from rfl, integerLabel, dif_neg hU, hHigh, core.highValue]
      have hEx : p.val.1 ∈ core.partition.exceptions := hu ▸
        (core.partition.forcedSingles u).mpr ⟨hU, Or.inl hHigh⟩
      have hTail := core.partition.exception_pair_tail p hEx
      refine ⟨by rw [hValue]; omega, hLargeRank (Finset.mem_insert.mpr (Or.inl hHigh)), fun hp => ?_⟩
      have hMax := (Finset.mem_Icc.mp hp).2
      omega
    · have hHighRank : qRank.val ∈ core.partition.exceptions :=
        (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
      have hActive : p ∈ core.partition.ordinaryPairs qRank := by
        rw [← hUOwn, core.partition.mem_ordinaryPairs qRank hHighRank]
        exact ⟨hu.symm ▸ hProvider, fun h => hHigh (congrArg Subtype.val (rank.injective h))⟩
      have hValue : value = core.magnitude p := by
        simp only [value, integerLabel, dif_neg hU]
        rw [core.ordinaryValues u (hUOwn.symm ▸ hActive), hUSign, one_mul, hUOwn]
      have hMag := core.magnitudeBound p hActive
      refine ⟨by rw [hValue]; omega, ?_, fun hp => ?_⟩
      · rw [hValue]
        exact hMag.2.trans (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (le_max_left _ _)))
      · let v := rank.symm (⟨p.val.2, hp⟩ : Rank I)
        obtain ⟨hVOwn, hVSign⟩ := hSecond hp
        have hVA : P.owner (rank v) ∈ core.partition.ordinaryPairs qRank := hVOwn.symm ▸ hActive
        have hV : v.val ∉ core.providers := fun h => by
          have hh := (core.partition.mem_ordinaryPairs qRank hHighRank (rank v)).mp hVA
          exact hh.1 ((core.partition.providerClass v).mpr h)
        change integerLabel core layout values v.val = -value
        rw [integerLabel, dif_neg hV, core.ordinaryValues v hVA, hVSign, hVOwn, hValue]
        simp

noncomputable def rankMagnitude (values : Batch core layout → ℤ) (i : ℕ) : ℤ :=
  if hi : i ∈ Finset.Icc 1 I then integerLabel core layout values (rank.symm ⟨i, hi⟩).val else 0

theorem unmatched_core_children_bound {Leaf : Type*} (available : V → Finset Leaf)
    (hSorted : ∀ u v : {v : V // v ∉ hubs}, (rank u).val ≤ (rank v).val →
      (children O v.val).card + (available v.val).card ≤ (children O u.val).card + (available u.val).card)
    (plan : ∀ p : core.partition.grouped.pairs,
      ReservedChildPacking ({v : V // v ≠ g} ⊕ Leaf) (rankedCoreWeights O available rank) p.val)
    (values : Batch core layout → ℤ) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    {K : ℕ} (hScale : Q = K * I) :
    let shifts := core.partition.grouped.unmatchedChildrenShifts (rankedCoreWeights O available rank) plan
      (rankMagnitude core layout values)
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (∀ d ∈ shifts, 0 < d) ∧
      (shifts.sum : ℝ) ≤ ((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
        ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ) := by
  classical
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  let w := rankedCoreWeights O available rank
  let P := core.partition.grouped
  let magn := rankMagnitude core layout values
  have hSorted' := rankedCoreWeights_antitone O available rank hSorted
  have hMagnitude (p : ℕ × ℕ) (hp : p ∈ P.pairs) :
      0 < magn p.1 ∧ magn p.1 ≤ (C * p.1 : ℕ) := by
    have hLabel := group_labels core layout values hB hM hMQ hShift hValues hScale ⟨p, hp⟩
    simpa only [magn, rankMagnitude, dif_pos (P.first_rank_mem ⟨p, hp⟩), C] using
      And.intro hLabel.1 hLabel.2.1
  refine ⟨P.unmatchedChildrenShifts_pos w plan magn hSorted' (fun p hp => (hMagnitude p hp).1), ?_⟩
  have hBound := P.unmatchedChildrenShifts_bound w plan magn hSorted' (rankedCoreWeights_sentinel O available rank)
    (C := (C : ℝ)) (by positivity) (fun p hp => by exact_mod_cast (hMagnitude p hp).2)
  have hCard : Fintype.card (Option (Fin 2)) = 3 := by decide
  simpa only [hCard] using hBound

end Lax902677Proofs.Compact.ReservoirCoreSetup.ProviderLayout

end

/-! ## Matched Arrows -/

section

/-! Immediate returns use the leaf matched to a core arrow. Two matched leaves
give a pair of opposite parent shifts for the terminal cycles. -/

namespace Lax902677Proofs.Compact.MatchedChildren

variable {Core Leaf : Type*}

def coreArrowShift (arrow : Core → ℤ × ℤ) (c : Core) : ℤ := (arrow c).2 - (arrow c).1

def immediateRoutes (arrow : Core → ℤ × ℤ) : MatchedChildren Core Leaf → List LeafRoute
  | .coreLeaf c _ => [LeafRoute.direct (arrow c).2 (arrow c).1]
  | .leafCore _ c => [LeafRoute.direct (arrow c).2 (arrow c).1]
  | _ => []

theorem immediateRoutes_shifts (arrow : Core → ℤ × ℤ) (label : Leaf → ℤ) (p : MatchedChildren Core Leaf)
    (hOpposite : Sum.elim (coreArrowShift arrow) label p.left + Sum.elim (coreArrowShift arrow) label p.right = 0) :
    ((p.immediateRoutes arrow).flatMap LeafRoute.arrows |>.map (fun a => a.2 - a.1)) =
      p.directLeaves.map label := by
  cases p with
  | coreCore _ _ => rfl
  | leafLeaf _ _ => rfl
  | coreLeaf c l =>
    change coreArrowShift arrow c + label l = 0 at hOpposite
    have h : (arrow c).1 - (arrow c).2 = label l := by unfold coreArrowShift at hOpposite; omega
    simp [immediateRoutes, directLeaves, h]
  | leafCore l c =>
    change label l + coreArrowShift arrow c = 0 at hOpposite
    have h : (arrow c).1 - (arrow c).2 = label l := by unfold coreArrowShift at hOpposite; omega
    simp [immediateRoutes, directLeaves, h]

theorem immediateRoutes_endpoints (arrow : Core → ℤ × ℤ) (p : MatchedChildren Core Leaf) :
    (p.immediateRoutes arrow).map LeafRoute.source = (CoreReturnRequest.immediate p).map (Prod.snd ∘ arrow) ∧
      (p.immediateRoutes arrow).map LeafRoute.target = (CoreReturnRequest.immediate p).map (Prod.fst ∘ arrow) := by
  cases p <;> exact ⟨rfl, rfl⟩

theorem cycleLeaves_shifts (arrow : Core → ℤ × ℤ) (label : Leaf → ℤ) (p : MatchedChildren Core Leaf)
    (hOpposite : Sum.elim (coreArrowShift arrow) label p.left + Sum.elim (coreArrowShift arrow) label p.right = 0)
    (hNonzero : ∀ w ∈ p.cycleLeaves, label w ≠ 0) :
    ∃ magnitude : List ℤ, (∀ x ∈ magnitude, 0 < x) ∧
      (p.cycleLeaves.map label).Perm (magnitude.flatMap (fun a => [a, -a])) := by
  cases p with
  | coreCore _ _ => exact ⟨[], by simp, .nil⟩
  | coreLeaf _ _ => exact ⟨[], by simp, .nil⟩
  | leafCore _ _ => exact ⟨[], by simp, .nil⟩
  | leafLeaf l r =>
    have hL : label l ≠ 0 := hNonzero l (List.mem_cons_self ..)
    change label l + label r = 0 at hOpposite
    by_cases hp : 0 < label l
    · refine ⟨[label l], by simp [hp], ?_⟩
      have hr : label r = -label l := by omega
      simp [cycleLeaves, hr]
    · have hr : 0 < label r := by omega
      refine ⟨[label r], by simp [hr], ?_⟩
      have hl : -label r = label l := by omega
      simpa [cycleLeaves, hl] using List.Perm.swap (label r) (label l) []

theorem all_cycleLeaves_shifts (arrow : Core → ℤ × ℤ) (label : Leaf → ℤ) (matched : List (MatchedChildren Core Leaf))
    (maximum : ℤ)
    (hOpposite : ∀ p ∈ matched, Sum.elim (coreArrowShift arrow) label p.left + Sum.elim (coreArrowShift arrow) label p.right = 0)
    (hLabel : ∀ w ∈ matched.flatMap cycleLeaves, label w ≠ 0 ∧ label w ≤ maximum) :
    ∃ pairs : List ℤ, (∀ a ∈ pairs, 0 < a ∧ a ≤ maximum) ∧
      ((matched.flatMap cycleLeaves).map label).Perm (pairs.flatMap (fun a => [a, -a])) := by
  induction matched with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons p ms ih =>
    have hFirst (w) (hw : w ∈ p.cycleLeaves) := hLabel w (List.mem_flatMap.mpr ⟨p, List.mem_cons_self .., hw⟩)
    obtain ⟨head, hHead, hPerm⟩ := cycleLeaves_shifts arrow label p (hOpposite p (List.mem_cons_self ..))
      (fun w hw => (hFirst w hw).1)
    obtain ⟨tail, hTail, hRest⟩ := ih (fun x hx => hOpposite x (List.mem_cons_of_mem _ hx))
      (fun w hw => by obtain ⟨m, hm, hw⟩ := List.mem_flatMap.mp hw; exact hLabel w (List.mem_flatMap.mpr ⟨m, List.mem_cons_of_mem _ hm, hw⟩))
    refine ⟨head ++ tail, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have hIn : a ∈ head.flatMap (fun a => [a, -a]) := List.mem_flatMap.mpr ⟨a, ha, List.mem_cons_self ..⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mpr hIn)
        exact ⟨hHead _ ha, (hFirst w hw).2⟩
      · exact hTail a ha
    · simp only [List.flatMap_cons, List.map_append, List.flatMap_append]
      exact hPerm.append hRest

end Lax902677Proofs.Compact.MatchedChildren

end

/-! ## Reservoir Immediate -/

section

/-! Realize the immediate matched arrows and record the opposite shifts of
the matched terminal leaf pairs. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem packed_owner_rank (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (i r : ℕ) (z : {v : V // v ≠ g} ⊕ Leaf)
    (hz : z ∈ (rankedCoreChildLists O available rank i).afterReserve r) :
    ∃ hi : i ∈ Rank I, Sum.elim O.parent owner z = (rank.symm ⟨i, hi⟩).val := by
  cases z with
  | inl v => exact packed_core_parent O available rank i r v hz
  | inr w =>
    obtain ⟨hi, hw⟩ := packed_leaf_parent O available rank i r w hz
    exact ⟨hi, hOwner _ w (Finset.mem_toList.mp ((List.drop_sublist _ _).subset hw))⟩

theorem matched_owner_ranks (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed) :
    ∃ p : core.partition.grouped.pairs, ∃ h₁ : p.val.1 ∈ Rank I, ∃ h₂ : p.val.2 ∈ Rank I,
      Sum.elim O.parent owner m.left = (rank.symm ⟨p.val.1, h₁⟩).val ∧
      Sum.elim O.parent owner m.right = (rank.symm ⟨p.val.2, h₂⟩).val := by
  classical
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hLeft := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hq))
  have hRight := (seed.packing p).right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hq))
  obtain ⟨h₁, hl⟩ := packed_owner_rank owner hOwner _ _ _ hLeft
  obtain ⟨h₂, hr⟩ := packed_owner_rank owner hOwner _ _ _ hRight
  exact ⟨p, h₁, h₂, by simpa only [MatchedChildren.left_classify] using hl,
    by simpa only [MatchedChildren.right_classify] using hr⟩

theorem matched_owner_away_from_high_hubs (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (m : MatchedChildren {v : V // v ≠ g} Leaf) (hm : m ∈ matched core seed) :
    Sum.elim O.parent owner m.left ∉ insert core.high hubs ∧ Sum.elim O.parent owner m.right ∉ insert core.high hubs := by
  obtain ⟨p, h₁, h₂, hl, hr⟩ := matched_owner_ranks core seed owner hOwner m hm
  let qRank := rank ⟨core.high, core.highNonhub⟩
  have hExc : qRank.val ∈ core.partition.exceptions :=
    (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
  have hNo (r : Rank I) (hOwn : core.partition.grouped.owner r = p) : (rank.symm r).val ∉ insert core.high hubs := by
    intro hin
    rcases Finset.mem_insert.mp hin with h | h
    · have hqr : r = qRank := by
        have he : rank.symm r = (⟨core.high, core.highNonhub⟩ : {x : V // x ∉ hubs}) := Subtype.ext h
        exact (rank.apply_symm_apply r).symm.trans (congrArg rank he)
      have hP := (core.partition.owner_first_eq_exception r qRank hExc).mpr hqr
      rw [hOwn] at hP
      have hh := core.partition.exception_pair_tail p (hP.symm ▸ hExc)
      have hj := (Finset.mem_Icc.mp h₂).2
      omega
    · exact (rank.symm r).property h
  rw [hl, hr]
  exact ⟨hNo ⟨p.val.1, h₁⟩ ((core.partition.grouped.owner_eq_iff _ p).mpr (Or.inl rfl)),
    hNo ⟨p.val.2, h₂⟩ ((core.partition.grouped.owner_eq_iff _ p).mpr (Or.inr rfl))⟩

def integerCoreArrow (label : V → ℤ) (v : {v : V // v ≠ g}) : ℤ × ℤ :=
  (label v.val, label v.val + label (O.parent v))

theorem matched_integer_shifts {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (values : Batch core layout → ℤ) (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I) :
    let label := integerLabel core layout values
    let arrow := integerCoreArrow (O := O) label
    ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift arrow) (label ∘ owner) m.left +
      Sum.elim (MatchedChildren.coreArrowShift arrow) (label ∘ owner) m.right = 0 := by
  intro label arrow m hm
  obtain ⟨p, h₁, h₂, hLeft, hRight⟩ := matched_owner_ranks core seed owner hOwner m hm
  have hGroup := group_labels core layout values hB hM hMQ
    (fun i _ => (fixed_parent_displacement core hg hQ (requests core seed)[i.val].first
      (first_parent_fixed core seed hg i).1 (first_parent_fixed core seed hg i).2 _).2.1) hValues hScale p
  have hEq (child : {v : V // v ≠ g} ⊕ Leaf) :
      Sum.elim (MatchedChildren.coreArrowShift arrow) (label ∘ owner) child = label (Sum.elim O.parent owner child) := by
    cases child <;> simp [arrow, integerCoreArrow, MatchedChildren.coreArrowShift]
  rw [hEq, hEq, hLeft, hRight]
  exact (congrArg (fun z => label (rank.symm ⟨p.val.1, h₁⟩).val + z) (hGroup.2.2 h₂)).trans (add_neg_cancel _)

theorem matched_immediate_shifts (label : V → ℤ) (owner : Leaf → V)
    (hOpposite : ∀ m ∈ matched core seed,
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) label)) (label ∘ owner) m.left +
      Sum.elim (MatchedChildren.coreArrowShift (integerCoreArrow (O := O) label)) (label ∘ owner) m.right = 0) :
    (((matched core seed).flatMap (MatchedChildren.immediateRoutes (integerCoreArrow (O := O) label))).flatMap LeafRoute.arrows).map
        (fun a => a.2 - a.1) = ((matched core seed).flatMap MatchedChildren.directLeaves).map (label ∘ owner) := by
  rw [List.flatMap_assoc, List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr (fun m hm => MatchedChildren.immediateRoutes_shifts _ _ m (hOpposite m hm))

noncomputable def unmatchedNonhubChildren : List ({v : V // v ≠ g} ⊕ Leaf) :=
  core.partition.grouped.pairs.attach.toList.flatMap (fun p => (seed.packing p).leftRest ++ (seed.packing p).rightRest)

theorem unmatched_nonhub_numeric_inventory {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ) :
    let rest := unmatchedNonhubChildren core seed
    let label := integerLabel core layout values
    rest.map (label ∘ Sum.elim O.parent owner) =
      core.partition.grouped.unmatchedChildrenShifts (rankedCoreWeights O available rank) seed.plan
        (rankMagnitude core layout values) := by
  intro rest label
  rw [show rest = unmatchedNonhubChildren core seed from rfl, unmatchedNonhubChildren, GroupedRankPairs.unmatchedChildrenShifts,
    List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  have hPlan := right_rest_empty_of_ranked_weights core available seed.plan hSort p
  have hPack : (seed.packing p).rightRest = [] := (seed.agrees p).2.2.2.trans hPlan
  simp only [hPack, List.append_nil, ReservedChildPacking.unmatchedShifts, hPlan, List.map_nil]
  rw [← (seed.agrees p).2.2.1]
  apply List.map_congr_left
  intro z hz
  have hLocal := (seed.packing p).left_perm.mem_iff.mp (List.mem_append_right _ hz)
  obtain ⟨hi, hp⟩ := packed_owner_rank owner hOwner _ _ _ hLocal
  change label (Sum.elim O.parent owner z) = rankMagnitude core layout values p.val.1
  rw [hp, rankMagnitude, dif_pos hi]

theorem separate_child_shifts {C L : Type*} (children : List (C ⊕ L)) (c : C → ℤ) (l : L → ℤ) :
    (children.map (Sum.elim c l)).Perm
      ((children.filterMap MatchedChildren.coreVertex).map c ++ (children.filterMap MatchedChildren.leafVertex).map l) := by
  induction children with
  | nil => exact .nil
  | cons child rest ih =>
    cases child with
    | inl v =>
      change (c v :: rest.map (Sum.elim c l)).Perm
        (c v :: ((rest.filterMap MatchedChildren.coreVertex).map c ++ (rest.filterMap MatchedChildren.leafVertex).map l))
      exact ih.cons (c v)
    | inr w =>
      change (l w :: rest.map (Sum.elim c l)).Perm
        ((rest.filterMap MatchedChildren.coreVertex).map c ++ l w :: (rest.filterMap MatchedChildren.leafVertex).map l)
      exact (ih.cons (l w)).trans List.perm_middle.symm

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
