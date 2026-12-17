import Lax902677Proofs.Core.OrdinaryCore
import Lax902677Proofs.Core.RankPartition
import Lax902677Proofs.RankedGraphSchedule
import Lax902677Proofs.RootedOrientation
import Lax902677Proofs.TreeCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! ## Large Core Label -/

section

/-! Insert the positive vertex labelled `Q` into a core whose existing
labels are small relative to it. -/

namespace Lax902677Proofs.Compact

open RankedAffine

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- The new row has value `Q` and the new colours are `Q` plus distinct
nonzero neighbour labels. They stay disjoint from every previous row or
colour. Edges at zero require no separate colour. -/
theorem insert_large_core_label {g q : V} {child : G.edgeSet → V} {used prescribed : Finset V}
    (current : RankedPartial g child prescribed used ∅) (hg : g ∈ used) (hQ : q ∉ used)
    (Q : ℤ) (hPositive : 0 < Q)
    (hSmall : ∀ v ∈ used, |10 * current.label v| ≤ Q)
    (hChild : ∀ e, child e ∈ e.val) :
    ∃ next : RankedPartial g child prescribed (insert q used) ∅,
      next.label q = Q ∧ ∀ v ∈ used, next.label v = current.label v := by
  classical
  let after := insert q used
  let value := Function.update current.label q Q
  let oldEdges := rankedEdges G g used
  let edges := rankedEdges G g after
  let oldKeys := keys used oldEdges
  let allKeys := keys after edges
  have hKeep (v : V) (hv : v ∈ used) : value v = current.label v :=
    Function.update_of_ne (fun he : v = q => hQ (he ▸ hv)) _ _
  have hLarge : value q = Q := Function.update_self ..
  have hAbsBounds (v : V) (hv : v ∈ used) : -Q ≤ 10 * current.label v ∧ 10 * current.label v ≤ Q :=
    abs_le.mp (hSmall v hv)
  have hFirst (v : V) (hv : v ∈ used) : Sum.inl v ∈ oldKeys := mem_key_left.mpr hv
  have hValueEq (e : G.edgeSet) (he : e ∈ oldEdges) : edgeSum value e.val = edgeSum current.label e.val := by
    obtain ⟨hl, hr, _, _⟩ := mem_rankedEdges.mp he
    rw [← pair_eq_out e, edgeSum_mk, edgeSum_mk, hKeep _ hl, hKeep _ hr]
  have hOldKey (k : V ⊕ G.edgeSet) (hk : k ∈ oldKeys) : keyValue value k = keyValue current.label k := by
    rcases k with v | e
    · exact hKeep _ (mem_key_left.mp hk)
    · exact hValueEq _ (mem_key_right.mp hk)
  have hOldSmall (k : V ⊕ G.edgeSet) (hk : k ∈ oldKeys) : 10 * keyValue value k ≤ 2 * Q := by
    rw [hOldKey k hk]
    rcases k with v | e
    · exact (hAbsBounds v (mem_key_left.mp hk)).2.trans (by omega)
    · have he := mem_key_right.mp hk
      obtain ⟨hl, hr, _, _⟩ := mem_rankedEdges.mp he
      have hL := (hAbsBounds _ hl).2
      have hR := (hAbsBounds _ hr).2
      change 10 * edgeSum current.label e.val ≤ 2 * Q
      rw [← pair_eq_out e, edgeSum_mk]
      omega
  have hNewEnds (e : G.edgeSet) (he : e ∈ edges) (heOld : e ∉ oldEdges) :
      ∃ v ∈ used, v ≠ g ∧ s(q, v) = e.val := by
    obtain ⟨hL, hR, hLg, hRg⟩ := mem_rankedEdges.mp he
    rcases Finset.mem_insert.mp hL with h | h
    · have hne : e.val.out.2 ≠ q := by
        intro hn
        have heq := (congrArg₂ (fun u v => s(u, v)) h.symm hn.symm).trans (pair_eq_out e)
        have hLoop : s(q, q) ∈ G.edgeSet := heq.symm ▸ e.property
        exact G.loopless.irrefl q hLoop
      have hv := (Finset.mem_insert.mp hR).resolve_left hne
      exact ⟨e.val.out.2, hv, hRg, by rw [← h, pair_eq_out]⟩
    · rcases Finset.mem_insert.mp hR with hr | hr
      · exact ⟨e.val.out.1, h, hLg, by rw [← hr, Sym2.eq_swap, pair_eq_out]⟩
      · exact (heOld (mem_rankedEdges.mpr ⟨h, hr, hLg, hRg⟩)).elim
  let arc (v : V) : Sym2 V := s(q, v)
  have hNewKey (k : V ⊕ G.edgeSet) (hk : k ∈ allKeys) (hn : k ∉ oldKeys) :
      ∃ v ∈ used, keyValue value k = Q + current.label v ∧
        (v = g ∧ k = Sum.inl q ∨ v ≠ g ∧ ∃ e : G.edgeSet, k = Sum.inr e ∧ e.val = arc v) := by
    rcases k with v | e
    · have hv : v ∈ after := mem_key_left.mp hk
      have hvOld : v ∉ used := fun h => hn (hFirst v h)
      have he := (Finset.mem_insert.mp hv).resolve_right hvOld
      subst v
      exact ⟨g, hg, by change value q = Q + current.label g; rw [hLarge, current.zero, add_zero],
        Or.inl ⟨rfl, rfl⟩⟩
    · have he := mem_key_right.mp hk
      obtain ⟨v, hv, hvg, hp⟩ := hNewEnds e he (fun h => hn (mem_key_right.mpr h))
      refine ⟨v, hv, ?_, Or.inr ⟨hvg, e, rfl, hp.symm⟩⟩
      change edgeSum value e.val = _
      rw [← hp, edgeSum_mk, hLarge, hKeep v hv]
  have hNewSmall (k : V ⊕ G.edgeSet) (hk : k ∈ allKeys) (hn : k ∉ oldKeys) : 2 * Q < 10 * keyValue value k := by
    obtain ⟨v, hv, he, _⟩ := hNewKey k hk hn
    have h := (hAbsBounds _ hv).1
    omega
  have hNewInj {k l : V ⊕ G.edgeSet} (hk : k ∈ allKeys) (hl : l ∈ allKeys)
      (hn : k ∉ oldKeys) (hm : l ∉ oldKeys) (he : keyValue value k = keyValue value l) : k = l := by
    obtain ⟨v, hv, hValueV, hK⟩ := hNewKey k hk hn
    obtain ⟨w, hw, hValueW, hL⟩ := hNewKey l hl hm
    have hEq : v = w := by
      have h : current.label v = current.label w := by omega
      exact Sum.inl.inj (current.distinct (hFirst v hv) (hFirst w hw) h)
    subst w
    rcases hK with ⟨hgV, rfl⟩ | ⟨hnV, e, rfl, hEdge⟩ <;>
      rcases hL with ⟨hgW, rfl⟩ | ⟨hnW, f, rfl, hOther⟩
    · rfl
    · exact (hnW hgV).elim
    · exact (hnV hgW).elim
    · exact congrArg Sum.inr (Subtype.ext (hEdge.trans hOther.symm))
  have hDistinct : Set.InjOn (keyValue value) (allKeys : Set (V ⊕ G.edgeSet)) := by
    intro k hk l hl he
    by_cases hkOld : k ∈ oldKeys <;> by_cases hlOld : l ∈ oldKeys
    · exact current.distinct hkOld hlOld (by simpa only [hOldKey k hkOld, hOldKey l hlOld] using he)
    · exact (not_lt_of_ge (hOldSmall k hkOld)) (he.symm ▸ hNewSmall l hl hlOld) |>.elim
    · exact (not_lt_of_ge (hOldSmall l hlOld)) (he ▸ hNewSmall k hk hkOld) |>.elim
    · exact hNewInj hk hl hkOld hlOld he
  refine ⟨⟨value, (hKeep _ hg).trans current.zero, hDistinct, by simp, ?_⟩, hLarge, hKeep⟩
  intro e he hPrescribed
  by_cases hOldEdge : e ∈ oldEdges
  · have hChildOld : child e ∈ used := by
      obtain ⟨ha, hb, _, _⟩ := mem_rankedEdges.mp hOldEdge
      have hEnd := Sym2.mem_iff.mp ((pair_eq_out e).symm ▸ hChild e)
      exact hEnd.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
    rw [hValueEq e hOldEdge, hKeep _ hChildOld]
    exact current.edge_tests e hOldEdge hPrescribed
  · obtain ⟨v, hv, _, hp⟩ := hNewEnds e he hOldEdge
    have hEnds : child e = q ∨ child e = v := Sym2.mem_iff.mp (hp.symm ▸ hChild e)
    have hSum : edgeSum value e.val = Q + current.label v := by
      rw [← hp, edgeSum_mk, hLarge, hKeep v hv]
    have hB := (hAbsBounds v hv).1
    rw [hSum]
    rcases hEnds with h | h
    · rw [h, hLarge]
      omega
    · rw [h, hKeep v hv]
      omega

end Lax902677Proofs.Compact

end

/-! ## Initial Core -/

section

/-! Label the actual rooted core, excluding only the variable providers. -/

namespace Lax902677Proofs.Compact

open RankedAffine GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem castUsed_label {g : V} {child : G.edgeSet → V} {hubs used after : Finset V}
    {forbidden : Finset ℤ} (h : used = after) (p : RankedPartial g child hubs used forbidden) :
    (h ▸ p : RankedPartial g child hubs after forbidden).label = p.label := by
  subst after
  rfl

theorem exists_fixed_reservoir_core {g q : V} {child : G.edgeSet → V} {hubs providers forced : Finset V}
    {I : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I} (part : CoreRankPartition G hubs providers forced q I rank)
    (hForest : G.IsAcyclic) (hChild : ∀ e, child e ∈ e.val) (hg : g ∈ hubs)
    (hQNoHub : q ∉ hubs) (hQNoProvider : q ∉ providers) (hProviderDisj : Disjoint hubs providers)
    (Q : ℤ) (hQ : 0 < Q) (initial : RankedPartial g child hubs hubs ∅)
    (hHubSmall : ∀ v ∈ hubs, |10 * initial.label v| ≤ Q)
    (hScale : (10 * (ordinaryMagnitudeBound hubs.card 0 * I) : ℕ) ≤ Q) :
    let active := part.ordinaryPairs (rank ⟨q, hQNoHub⟩)
    ∃ (fixed : RankedPartial g child hubs (Finset.univ \ providers) ∅) (magnitudes : part.grouped.pairs → ℤ),
      fixed.label q = Q ∧ (∀ v ∈ hubs, fixed.label v = initial.label v) ∧
      (∀ v ∉ providers, v ≠ q → |10 * fixed.label v| ≤ Q) ∧
      (∀ pair ∈ active, 1 ≤ magnitudes pair ∧
        magnitudes pair ≤ (ordinaryMagnitudeBound hubs.card 0 * pair.val.1 : ℕ)) ∧
      (∀ v : {v : V // v ∉ hubs}, part.grouped.owner (rank v) ∈ active →
        fixed.label v.val = reservoirSign part.grouped hubs rank v.val * magnitudes (part.grouped.owner (rank v))) := by
  classical
  let qRank := rank ⟨q, hQNoHub⟩
  let active := part.ordinaryPairs qRank
  have hSpecialRank : qRank.val ∈ part.exceptions :=
    (part.forcedSingles ⟨q, hQNoHub⟩).mpr ⟨hQNoProvider, Or.inl rfl⟩
  have hActive (v : {v : V // v ∉ hubs}) : part.grouped.owner (rank v) ∈ active ↔ v.val ∉ providers ∧ v.val ≠ q := by
    rw [part.mem_ordinaryPairs qRank hSpecialRank, part.providerClass]
    refine and_congr_right (fun _ => ?_)
    exact ⟨fun hn he => hn (congrArg rank (Subtype.ext he)),
      fun hn he => hn (congrArg Subtype.val (rank.injective he))⟩
  let used := (Finset.univ \ providers).erase q
  have hUsed : vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs = used := by
    ext v
    by_cases hv : v ∈ hubs
    · have hVNoProvider : v ∉ providers := fun h => Finset.disjoint_left.mp hProviderDisj hv h
      have hVNe : v ≠ q := fun he => hQNoHub (he ▸ hv)
      simp [vertexBatches, used, hv, hVNe, hVNoProvider]
    · let p := part.grouped.owner (rank ⟨v, hv⟩)
      have hGroup : reservoirGroup part.grouped hubs rank v = Sum.inl p := by simp [reservoirGroup, hv, p]
      have hImage : Sum.inl p ∈ active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs) ↔ p ∈ active := by
        constructor
        · intro h
          obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
          exact Sum.inl.inj he ▸ hu
        · exact Finset.mem_image_of_mem _
      simp only [vertexBatches, used, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Finset.mem_sdiff, hv, false_or, hGroup, hImage, p, hActive ⟨v, hv⟩]
      exact and_comm
  obtain ⟨ordinary, magnitudes, hHub, hMag, hLabel⟩ := exists_ordinary_core_labels hForest hg hChild initial
    part.grouped rank rank.injective part.independent active
  have hSmall : ∀ v ∈ vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs,
      |10 * ordinary.label v| ≤ Q := by
    intro v hv
    by_cases hh : v ∈ hubs
    · rw [hHub v hh]
      exact hHubSmall v hh
    · rw [hUsed] at hv
      have hm : part.grouped.owner (rank ⟨v, hh⟩) ∈ active := (hActive ⟨v, hh⟩).mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2, (Finset.mem_erase.mp hv).1⟩
      have hB := hMag _ hm
      have hRank := (Finset.mem_Icc.mp (part.grouped.first_rank_mem (part.grouped.owner (rank ⟨v, hh⟩)))).2
      have hUpper := (hB.2).trans (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hRank))
      have hUpper10 := (Int.mul_le_mul_of_nonneg_left hUpper (by decide : 0 ≤ (10 : ℤ))).trans
        (show 10 * ((ordinaryMagnitudeBound hubs.card 0 * I : ℕ) : ℤ) ≤ Q by exact_mod_cast hScale)
      rw [hLabel ⟨v, hh⟩ hm, abs_mul, abs_mul]
      have hSign := part.grouped.sign_unit (rank ⟨v, hh⟩)
      have hAbs : |reservoirSign part.grouped hubs rank v| = 1 := by
        simp only [reservoirSign, dif_neg hh]
        rcases hSign with h | h <;> simp [h]
      simpa [hAbs, abs_of_nonneg (show 0 ≤ magnitudes (part.grouped.owner (rank ⟨v, hh⟩)) by omega)] using hUpper10
  have hOldRoot : g ∈ vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs := by
    exact Finset.mem_union_left _ hg
  have hQFresh : q ∉ vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs := by
    rw [hUsed]
    exact Finset.notMem_erase _ _
  obtain ⟨fixed, hAtQ, hKeeps⟩ := insert_large_core_label ordinary hOldRoot hQFresh Q hQ hSmall hChild
  have hAfter : insert q (vertexBatches (reservoirGroup part.grouped hubs rank)
      (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs) = Finset.univ \ providers := by
    rw [hUsed]
    exact Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hQNoProvider⟩)
  let value : RankedPartial g child hubs (Finset.univ \ providers) ∅ := hAfter ▸ fixed
  have hValue (v : V) : value.label v = fixed.label v := congrFun (castUsed_label hAfter fixed) v
  have hOld (v : V) (hp : v ∉ providers) (hq : v ≠ q) :
      v ∈ vertexBatches (reservoirGroup part.grouped hubs rank)
        (active.image (Sum.inl : part.grouped.pairs → part.grouped.pairs ⊕ hubs)) hubs := by
    rw [hUsed]
    exact Finset.mem_erase.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp⟩⟩
  refine ⟨value, magnitudes, (hValue q).trans hAtQ, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ((hValue v).trans (hKeeps v (Finset.mem_union_left _ hv))).trans (hHub v hv)
  · intro v hp hh
    rw [hValue, hKeeps v (hOld v hp hh)]
    exact hSmall v (hOld v hp hh)
  · simpa only [Finset.card_empty] using hMag
  · intro v hv
    obtain ⟨hp, hq⟩ := (hActive v).mp hv
    exact ((hValue v.val).trans (hKeeps v.val (hOld v.val hp hq))).trans (hLabel v hv)

end Lax902677Proofs.Compact

end

/-! ## Marked -/

section

/-! Select enough independent providers, and bound the number of vertices
with exceptionally many provider children. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem low_rank_count (candidates : Finset V) (rank : V → ℕ) (m : ℕ)
    (hInj : Set.InjOn rank (candidates : Set V)) (hPos : ∀ v ∈ candidates, 0 < rank v) :
    (candidates.filter (fun v => rank v ≤ m)).card ≤ m := by
  let low := candidates.filter (fun v => rank v ≤ m)
  have hMap (v : V) (hv : v ∈ low) : rank v ∈ Finset.Icc 1 m := by
    obtain ⟨hv, hm⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_Icc.mpr ⟨hPos v hv, hm⟩
  have hCard := Finset.card_le_card_of_injOn rank hMap
    (fun _ hu _ hv he => hInj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 he)
  simpa [Nat.card_Icc] using hCard

omit [DecidableEq V] in
private theorem high_degree_count (candidates : Finset V) (degree : V → ℕ) {I k B : ℕ}
    (hB : 0 < B) (hSum : ∑ v ∈ candidates, degree v ≤ 2 * (I + k)) :
    (candidates.filter (fun v => B < degree v)).card ≤ 2 * (I / B) + 2 + 2 * k := by
  let high := candidates.filter (fun v => B < degree v)
  have hCount : B * high.card ≤ 2 * (I + k) := calc
    _ = ∑ _v ∈ high, B := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ high, degree v := Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.le)
    _ ≤ ∑ v ∈ candidates, degree v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := hSum
  have hI : I ≤ B * (I / B + 1) := by
    have hDiv := Nat.div_add_mod I B
    have hRem := Nat.mod_lt I hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hK : k ≤ B * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ B by omega)
  apply Nat.le_of_mul_le_mul_left _ hB
  calc
    _ ≤ 2 * (I + k) := hCount
    _ ≤ 2 * (B * (I / B + 1) + B * k) := Nat.mul_le_mul_left _ (Nat.add_le_add hI hK)
    _ = _ := by ring

/-- The marked vertices lie in one bipartition class, above the rank cut,
and have degree at most `B`. One is available for `Q` and the other `48m`
vertices supply opposite pairs. -/
theorem exists_marked_in_one_class (candidates : Finset V) (rank degree : V → ℕ) (colour : V → Bool)
    {I k B : ℕ} (hB : 0 < B) (hLarge : 4 + 2 * k ≤ I / B)
    (hCandidates : 100 * (I / B) ≤ candidates.card)
    (hRankInj : Set.InjOn rank (candidates : Set V)) (hRankPos : ∀ v ∈ candidates, 0 < rank v)
    (hDegree : ∑ v ∈ candidates, degree v ≤ 2 * (I + k)) :
    ∃ (chosen : Finset V) (c : Bool), chosen.card = 48 * (I / B) + 1 ∧
      ∀ v ∈ chosen, v ∈ candidates ∧ I / B < rank v ∧ degree v ≤ B ∧ colour v = c := by
  let low := candidates.filter (fun v => rank v ≤ I / B)
  let high := candidates.filter (fun v => B < degree v)
  let after := candidates \ (low ∪ high)
  have hLow : low.card ≤ I / B := low_rank_count candidates rank _ hRankInj hRankPos
  have hHigh : high.card ≤ 2 * (I / B) + 2 + 2 * k := high_degree_count candidates degree hB hDegree
  have hUnion := Finset.card_union_le low high
  have hRemaining : candidates.card ≤ after.card + (low ∪ high).card := Finset.card_le_card_sdiff_add_card
  have hEnough : 2 * (48 * (I / B) + 1) ≤ after.card := by omega
  let yes := after.filter (fun v => colour v = true)
  let no := after.filter (fun v => colour v = false)
  have hByColour : yes.card + no.card = after.card := by
    have h := Finset.card_filter_add_card_filter_not (s := after) (fun v => colour v = true)
    have he : (after.filter (fun v => ¬colour v = true)) = no := by
      ext v
      cases colour v <;> simp [no, *]
    rwa [he] at h
  have hLargeClass : ∃ c : Bool, 48 * (I / B) + 1 ≤ (after.filter fun v => colour v = c).card := by
    by_cases h : 48 * (I / B) + 1 ≤ yes.card
    · exact ⟨true, h⟩
    · exact ⟨false, show 48 * (I / B) + 1 ≤ no.card by omega⟩
  obtain ⟨c, hClass⟩ := hLargeClass
  obtain ⟨chosen, hChosen, hCard⟩ := Finset.exists_subset_card_eq hClass
  refine ⟨chosen, c, hCard, fun v hv => ?_⟩
  obtain ⟨hAfter, hc⟩ := Finset.mem_filter.mp (hChosen hv)
  obtain ⟨hBefore, hBlocked⟩ := Finset.mem_sdiff.mp hAfter
  refine ⟨hBefore, ?_, ?_, hc⟩
  · by_contra! bad
    exact hBlocked (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hBefore, bad⟩))
  · by_contra! bad
    exact hBlocked (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBefore, bad⟩))

/-- The graph-level marking. The forest degree sum and its bipartition
supply the inputs to the counting argument. -/
theorem exists_marked_providers [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (candidates : Finset V) (rank : V → ℕ) {I k B : ℕ}
    (hCard : Fintype.card V ≤ I + k) (hB : 0 < B) (hLarge : 4 + 2 * k ≤ I / B)
    (hCandidates : 100 * (I / B) ≤ candidates.card)
    (hRankInj : Set.InjOn rank (candidates : Set V)) (hRankPos : ∀ v ∈ candidates, 0 < rank v) :
    ∃ (q : V) (providers : Finset V), q ∉ providers ∧ providers.card = 48 * (I / B) ∧
      (∀ v ∈ insert q providers, v ∈ candidates ∧ I / B < rank v ∧ G.degree v ≤ B) ∧
      ∀ u ∈ insert q providers, ∀ v ∈ insert q providers, ¬G.Adj u v := by
  have hNE : candidates.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, _⟩ := hNE
  let _ : Nonempty V := ⟨x⟩
  have hEdges : G.edgeFinset.card ≤ Fintype.card V := by
    have hForest := forest_edge_bound hG
    have hCount : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [hCount, ← Nat.card_eq_fintype_card]
    omega
  have hDegree : ∑ v ∈ candidates, G.degree v ≤ 2 * (I + k) := calc
    _ ≤ ∑ v, G.degree v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ (hEdges.trans hCard)
  let two := hG.coloringTwo
  let colour (v : V) : Bool := decide (two v = 1)
  have hColourInj : Function.Injective (fun i : Fin 2 => decide (i = 1)) := by decide
  obtain ⟨chosen, c, hChosen, hSpec⟩ := exists_marked_in_one_class candidates rank (fun v => G.degree v) colour
    hB hLarge hCandidates hRankInj hRankPos hDegree
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < chosen.card)
  let providers := chosen.erase q
  have hProviders : providers.card = 48 * (I / B) := by
    rw [Finset.card_erase_of_mem hq, hChosen]
    omega
  have hSet : insert q providers = chosen := Finset.insert_erase hq
  refine ⟨q, providers, Finset.notMem_erase q chosen, hProviders, ?_, ?_⟩
  · intro v hv
    have h := hSpec v (hSet ▸ hv)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro u hu v hv hadj
    have hU := (hSpec u (hSet ▸ hu)).2.2.2
    have hV := (hSpec v (hSet ▸ hv)).2.2.2
    exact two.valid hadj (hColourInj (hU.trans hV.symm))

variable {P : Type*} [DecidableEq P]

def providerChildren (providers : Finset P) (parent : P → V) (v : V) : Finset P :=
  providers.filter (fun p => parent p = v)

def exceptionalParents (vertices : Finset V) (providers : Finset P) (parent : P → V)
    (B m : ℕ) : Finset V :=
  vertices.filter fun v => 16 * m / B < (providerChildren providers parent v).card

omit [DecidableEq P] in
/-- More than `16m/B` provider children at each exceptional vertex and a
total of at most `48m` provider children give at most `3B` exceptions. -/
theorem exceptionalParents_card (vertices : Finset V) (providers : Finset P) (parent : P → V)
    {B m : ℕ} (hB : 0 < B) (hProviders : providers.card ≤ 48 * m) :
    (exceptionalParents vertices providers parent B m).card ≤ 3 * B := by
  let exc := exceptionalParents vertices providers parent B m
  let cutoff := 16 * m / B + 1
  have hTotal : cutoff * exc.card ≤ 48 * m := calc
    _ = ∑ _v ∈ exc, cutoff := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ exc, (providerChildren providers parent v).card :=
      Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    _ = (providers.filter (fun p => parent p ∈ exc)).card := by
      exact Finset.sum_card_fiberwise_eq_card_filter providers exc parent
    _ ≤ providers.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ _ := hProviders
  have hStep : 16 * m < cutoff * B := by
    have hDiv := Nat.div_add_mod (16 * m) B
    have hRem := Nat.mod_lt (16 * m) hB
    have hComm : (16 * m / B) * B = B * (16 * m / B) := Nat.mul_comm _ _
    unfold cutoff
    rw [Nat.add_mul, Nat.one_mul, hComm]
    omega
  by_contra! bad
  have hHigh : 48 * m < cutoff * (3 * B) := by
    have h := Nat.mul_lt_mul_of_pos_left hStep (show 0 < 3 by decide)
    convert h using 1 <;> ring
  exact (Nat.not_lt_of_ge hTotal) (hHigh.trans_le (Nat.mul_le_mul_left _ bad.le))

omit [DecidableEq P] in
theorem exceptionalParents_disjoint_marked {G : SimpleGraph V} (vertices marked : Finset V)
    (providers : Finset P) (vertex parent : P → V) (B m : ℕ)
    (hMarked : ∀ p ∈ providers, vertex p ∈ marked)
    (hParent : ∀ p ∈ providers, G.Adj (vertex p) (parent p))
    (hIndependent : ∀ u ∈ marked, ∀ v ∈ marked, ¬G.Adj u v) :
    Disjoint (exceptionalParents vertices providers parent B m) marked := by
  apply Finset.disjoint_left.mpr
  intro v hv hMark
  have hMany := (Finset.mem_filter.mp hv).2
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hMany)
  obtain ⟨hp', he⟩ := Finset.mem_filter.mp hp
  exact hIndependent (vertex p) (hMarked p hp') v hMark (he ▸ hParent p hp')

end Lax902677Proofs.Compact

end

/-! ## Graph Exclusions -/

section

/-! A starting child can exclude its own provider pair, that of its parent,
and those of its provider children. -/

namespace Lax902677Proofs.RootedOrientation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {g : V}

def totalParent (O : RootedOrientation G g) (v : V) : V :=
  if hv : v ≠ g then O.parent ⟨v, hv⟩ else g

noncomputable def childOfEdge [Finite V] (O : RootedOrientation G g) (hG : G.IsTree) (e : G.edgeSet) : V :=
  ((O.edgeEquiv hG).symm e).val

theorem childOfEdge_mem [Finite V] (O : RootedOrientation G g) (hG : G.IsTree) (e : G.edgeSet) :
    O.childOfEdge hG e ∈ e.val := by
  let v := (O.edgeEquiv hG).symm e
  have he : O.edgeFromChild v = e := (O.edgeEquiv hG).apply_symm_apply e
  change v.val ∈ e.val
  rw [← he]
  change v.val ∈ s(v.val, O.parent v)
  exact Sym2.mem_iff.mpr (Or.inl rfl)

theorem adj_totalParent_or_totalParent [Finite V] (O : RootedOrientation G g) (hG : G.IsTree)
    {u v : V} (h : G.Adj u v) : O.totalParent u = v ∨ O.totalParent v = u := by
  obtain ⟨w, he⟩ := (O.edgeEquiv hG).surjective ⟨s(u, v), h⟩
  have he' : s(w.val, O.parent w) = s(u, v) := congrArg Subtype.val he
  rcases (Sym2.mk_eq_mk_iff (p := (w.val, O.parent w)) (q := (u, v))).mp he' with hh | hh
  · have hU : w.val = u := congrArg Prod.fst hh
    have hV : O.parent w = v := congrArg Prod.snd hh
    refine Or.inl ?_
    subst u
    simpa [totalParent, w.property] using hV
  · have hV : w.val = v := congrArg Prod.fst hh
    have hU : O.parent w = u := congrArg Prod.snd hh
    refine Or.inr ?_
    subst v
    simpa [totalParent, w.property] using hU

end Lax902677Proofs.RootedOrientation

namespace Lax902677Proofs.Compact

variable {V P : Type*} [DecidableEq V] [DecidableEq P] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V}

def adjacentProviderPairs (providers : Finset V) (owner : V → P) (x : V) : Finset P :=
  (providers.filter fun v => v = x ∨ G.Adj v x).image owner

theorem adjacentProviderPairs_card (O : RootedOrientation G g) (hG : G.IsTree)
    (providers : Finset V) (owner : V → P) (x : V) {B m : ℕ}
    (hOrdinary : x ∉ exceptionalParents Finset.univ providers O.totalParent B m) :
    (adjacentProviderPairs (G := G) providers owner x).card ≤ 2 + 16 * m / B := by
  let children := providerChildren providers O.totalParent x
  have hSmall : children.card ≤ 16 * m / B := by
    simpa [children, exceptionalParents] using hOrdinary
  have hSubset : (providers.filter fun v => v = x ∨ G.Adj v x) ⊆ insert x (insert (O.totalParent x) children) := by
    intro v hv
    obtain ⟨hProvider, he | hadj⟩ := Finset.mem_filter.mp hv
    · exact Finset.mem_insert.mpr (Or.inl he)
    · rcases O.adj_totalParent_or_totalParent hG hadj with hChild | hParent
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hProvider, hChild⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hParent.symm))
  have h := (Finset.card_insert_le x (insert (O.totalParent x) children)).trans
    (Nat.add_le_add_right (Finset.card_insert_le (O.totalParent x) children) 1)
  exact Finset.card_image_le.trans ((Finset.card_le_card hSubset).trans (h.trans (by omega)))

end Lax902677Proofs.Compact

end

/-! ## Reservoir Setup -/

section

/-! Select the providers in the actual tree and label every constant core vertex. -/

namespace Lax902677Proofs.Compact

open RankedAffine GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}

noncomputable def rankOfNonhub {hubs : Finset V} {I : ℕ} (rank : {v : V // v ∉ hubs} ≃ Rank I) (v : V) : ℕ :=
  if h : v ∉ hubs then (rank ⟨v, h⟩).val else 0

structure ReservoirCoreSetup (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (Q : ℤ) (I B : ℕ)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) where
  high : V
  providers : Finset V
  highNotProvider : high ∉ providers
  highNonhub : high ∉ hubs
  hubsDisjoint : Disjoint hubs providers
  providerCount : providers.card = 48 * (I / B)
  marked : ∀ v ∈ insert high providers, v ∈ candidates ∧ I / B < rankOfNonhub rank v ∧ G.degree v ≤ B
  independent : ∀ u ∈ insert high providers, ∀ v ∈ insert high providers, ¬G.Adj u v
  partition : CoreRankPartition G hubs providers
    ((exceptionalParents Finset.univ providers O.totalParent B (I / B)).image O.totalParent) high I rank
  fewExceptions : partition.exceptions.card ≤ 3 * B + 1
  fixed : RankedPartial g (O.childOfEdge hTree) hubs (Finset.univ \ providers) ∅
  highValue : fixed.label high = Q
  hubValues : ∀ v ∈ hubs, fixed.label v = hubLabel v
  fixedSmall : ∀ v ∉ providers, v ≠ high → |10 * fixed.label v| ≤ Q
  magnitude : partition.grouped.pairs → ℤ
  magnitudeBound : ∀ pair ∈ partition.ordinaryPairs (rank ⟨high, highNonhub⟩),
    1 ≤ magnitude pair ∧ magnitude pair ≤ (ordinaryMagnitudeBound hubs.card 0 * pair.val.1 : ℕ)
  ordinaryValues : ∀ v : {v : V // v ∉ hubs},
    partition.grouped.owner (rank v) ∈ partition.ordinaryPairs (rank ⟨high, highNonhub⟩) →
    fixed.label v.val = reservoirSign partition.grouped hubs rank v.val * magnitude (partition.grouped.owner (rank v))

theorem exists_reservoir_core_setup (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (hg : g ∈ hubs) (hZero : hubLabel g = 0)
    (hHubInj : Set.InjOn (keyValue hubLabel) (keys hubs (rankedEdges G g hubs) : Set (V ⊕ G.edgeSet)))
    {I B k : ℕ} (rank : {v : V // v ∉ hubs} ≃ Rank I)
    (hCoreCard : Fintype.card V ≤ I + k) (hB : 0 < B) (hLarge : 4 + 2 * k ≤ I / B)
    (hCandidateCount : 100 * (I / B) ≤ candidates.card) (hCandidateDisjoint : Disjoint hubs candidates)
    (Q : ℤ) (hQ : 0 < Q) (hHubSmall : ∀ v ∈ hubs, |10 * hubLabel v| ≤ Q)
    (hScale : (10 * (ordinaryMagnitudeBound hubs.card 0 * I) : ℕ) ≤ Q) :
    Nonempty (ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank) := by
  classical
  have hNoHub (v : V) (hv : v ∈ candidates) : v ∉ hubs := fun h => Finset.disjoint_left.mp hCandidateDisjoint h hv
  have hRankInj : Set.InjOn (rankOfNonhub rank) (candidates : Set V) := by
    intro v hv w hw he
    simp only [rankOfNonhub, dif_pos (hNoHub v hv), dif_pos (hNoHub w hw)] at he
    exact congrArg Subtype.val (rank.injective (Subtype.ext he))
  have hRankPos (v : V) (hv : v ∈ candidates) : 0 < rankOfNonhub rank v := by
    rw [rankOfNonhub, dif_pos (hNoHub v hv)]
    exact (Finset.mem_Icc.mp (rank ⟨v, hNoHub v hv⟩).property).1
  obtain ⟨q, providers, hFresh, hCount, hMarked, hIndependent⟩ := exists_marked_providers hTree.isAcyclic
    candidates (rankOfNonhub rank) hCoreCard hB hLarge hCandidateCount hRankInj hRankPos
  have hNoHubQ := hNoHub q ((hMarked q (Finset.mem_insert_self _ _)).1)
  have hProviderDisj : Disjoint hubs providers := Finset.disjoint_left.mpr
    (fun v hv hp => hNoHub v ((hMarked v (Finset.mem_insert_of_mem hp)).1) hv)
  let exc := exceptionalParents Finset.univ providers O.totalParent B (I / B)
  let forced := exc.image O.totalParent
  have hForced : forced.card ≤ 3 * B := Finset.card_image_le.trans
    (exceptionalParents_card Finset.univ providers O.totalParent hB hCount.le)
  obtain ⟨part⟩ := exists_core_rank_partition (G := G) (providers := providers) (forced := forced) (q := q)
    hTree.isAcyclic rank (fun u hu v hv => hIndependent u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
  let initial : RankedPartial g (O.childOfEdge hTree) hubs hubs ∅ :=
    RankedPartial.prescribe g (O.childOfEdge hTree) hubs ∅ hubLabel hZero hHubInj
  obtain ⟨fixed, magnitude, hValue, hHubs, hSmall, hMagnitude, hOrdinary⟩ := exists_fixed_reservoir_core part
    hTree.isAcyclic (O.childOfEdge_mem hTree) hg hNoHubQ hFresh hProviderDisj Q hQ initial hHubSmall hScale
  exact ⟨⟨q, providers, hFresh, hNoHubQ, hProviderDisj, hCount, hMarked, hIndependent,
    part, part.exceptionCount.trans (Nat.add_le_add_right hForced _), fixed, hValue, hHubs,
    hSmall, magnitude, hMagnitude, hOrdinary⟩⟩

namespace ReservoirCoreSetup

variable {O : RootedOrientation G g} {hTree : G.IsTree} {hubs candidates : Finset V}
variable {hubLabel : V → ℤ} {Q : ℤ} {I B : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank)

theorem exceptional_not_marked (hg : g ∈ hubs) :
    Disjoint (exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
      (insert core.high core.providers) := by
  refine exceptionalParents_disjoint_marked Finset.univ (insert core.high core.providers) core.providers id O.totalParent
    B (I / B) (fun p hp => Finset.mem_insert_of_mem hp) ?_ core.independent
  intro p hp
  have hNotRoot : p ≠ g := fun he => (Finset.disjoint_left.mp core.hubsDisjoint hg) (he ▸ hp)
  rw [RootedOrientation.totalParent, dif_pos hNotRoot]
  exact O.adjacent ⟨p, hNotRoot⟩

theorem exceptional_child_parent_single (v : {u : V // u ≠ g})
    (hExc : v.val ∈ exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
    (hOrdinary : O.parent v ∉ hubs) (hNoProvider : O.parent v ∉ core.providers) :
    (core.partition.grouped.owner (rank ⟨O.parent v, hOrdinary⟩)).val.2 = I + 1 := by
  let p : {u : V // u ∉ hubs} := ⟨O.parent v, hOrdinary⟩
  have hForced : p.val ∈ (exceptionalParents Finset.univ core.providers O.totalParent B (I / B)).image O.totalParent := by
    have he : O.totalParent v.val = p.val := by simp [RootedOrientation.totalParent, v.property, p]
    exact he ▸ Finset.mem_image_of_mem _ hExc
  have hEx : (rank p).val ∈ core.partition.exceptions := (core.partition.forcedSingles p).mpr
    ⟨hNoProvider, Or.inr hForced⟩
  let group := core.partition.grouped.owner (rank p)
  have hFirst : group.val.1 = (rank p).val :=
    (core.partition.owner_first_eq_exception (rank p) (rank p) hEx).mpr rfl
  exact core.partition.exception_pair_tail group (hFirst.symm ▸ hEx)

theorem fixed_pair_opposite (p : core.partition.grouped.pairs) (hOrdinary : p.val.1 ∉ core.partition.classes none)
    (hSecond : p.val.2 ∈ Finset.Icc 1 I) :
    let u := rank.symm (⟨p.val.1, core.partition.grouped.first_rank_mem p⟩ : Rank I)
    let v := rank.symm (⟨p.val.2, hSecond⟩ : Rank I)
    core.fixed.label v.val = -core.fixed.label u.val := by
  let P := core.partition.grouped
  let qRank := rank ⟨core.high, core.highNonhub⟩
  let u := rank.symm (⟨p.val.1, P.first_rank_mem p⟩ : Rank I)
  let v := rank.symm (⟨p.val.2, hSecond⟩ : Rank I)
  have hRankU : p.val.1 = (rank u).val := by simp [u]
  have hRankV : p.val.2 = (rank v).val := by simp [v]
  have hOwnerU : P.owner (rank u) = p := (P.owner_eq_iff (rank u) p).mpr (Or.inl hRankU)
  have hOwnerV : P.owner (rank v) = p := (P.owner_eq_iff (rank v) p).mpr (Or.inr hRankV)
  have hHigh : qRank.val ∈ core.partition.exceptions :=
    (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
  have hExclusion : rank u ≠ qRank := by
    intro he
    have hRank : p.val.1 = qRank.val := hRankU.trans (congrArg (fun a : Rank I => a.val) he)
    have hTail := core.partition.exception_pair_tail p (hRank.symm ▸ hHigh)
    have hBound := (Finset.mem_Icc.mp hSecond).2
    omega
  have hActive : p ∈ core.partition.ordinaryPairs qRank := hOwnerU ▸
    (core.partition.mem_ordinaryPairs qRank hHigh (rank u)).mpr ⟨hRankU ▸ hOrdinary, hExclusion⟩
  have hu := core.ordinaryValues u (hOwnerU.symm ▸ hActive)
  have hv := core.ordinaryValues v (hOwnerV.symm ▸ hActive)
  have hSignU : reservoirSign P hubs rank u.val = 1 := by
    simp only [reservoirSign, dif_neg u.property]
    exact P.sign_first (rank u) p hRankU
  have hSignV : reservoirSign P hubs rank v.val = -1 := by
    simp only [reservoirSign, dif_neg v.property]
    exact P.sign_second (rank v) p hRankV
  change core.fixed.label v.val = -core.fixed.label u.val
  rw [hu, hv, hSignU, hSignV, hOwnerU, hOwnerV, one_mul, neg_one_mul]

theorem fixed_first_positive (hQ : 0 < Q) (p : core.partition.grouped.pairs)
    (hOrdinary : p.val.1 ∉ core.partition.classes none) :
    0 < core.fixed.label (rank.symm (⟨p.val.1, core.partition.grouped.first_rank_mem p⟩ : Rank I)).val := by
  let P := core.partition.grouped
  let u := rank.symm (⟨p.val.1, P.first_rank_mem p⟩ : Rank I)
  let qRank := rank ⟨core.high, core.highNonhub⟩
  change 0 < core.fixed.label u.val
  by_cases hHigh : u.val = core.high
  · rw [hHigh, core.highValue]
    exact hQ
  · have hRankU : p.val.1 = (rank u).val := by simp [u]
    have hOwnerU : P.owner (rank u) = p := (P.owner_eq_iff (rank u) p).mpr (Or.inl hRankU)
    have hHighRank : qRank.val ∈ core.partition.exceptions :=
      (core.partition.forcedSingles ⟨core.high, core.highNonhub⟩).mpr ⟨core.highNotProvider, Or.inl rfl⟩
    have hActive : P.owner (rank u) ∈ core.partition.ordinaryPairs qRank :=
      (core.partition.mem_ordinaryPairs qRank hHighRank (rank u)).mpr
        ⟨hRankU ▸ hOrdinary, fun h => hHigh (congrArg Subtype.val (rank.injective h))⟩
    have hMag := (core.magnitudeBound p (hOwnerU ▸ hActive)).1
    rw [core.ordinaryValues u hActive, reservoirSign, dif_neg u.property,
      P.sign_first (rank u) p hRankU, hOwnerU, one_mul]
    omega

end ReservoirCoreSetup

end Lax902677Proofs.Compact

end
