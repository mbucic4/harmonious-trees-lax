import Lax902677Proofs.Core.ProviderExtensions
import Lax902677Proofs.Core.ReservoirImmediate
import Lax902677Proofs.Core.ReservoirResidualInventory
import Lax902677Proofs.Core.ReservoirWalk
import Mathlib.Data.List.FinRange

/-! ## Reservoir Surplus -/

section

/-! Charge both the ordinary unmatched core arrows and the terminal
unmatched nonhub leaves to the same weighted surplus. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout
open scoped BigOperators

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem unmatched_nonhub_core_split :
    unmatched core seed = (unmatchedNonhubChildren core seed).filterMap MatchedChildren.coreVertex ++ hubChildrenAway O hubs := by
  simp only [unmatched, unmatchedNonhubChildren, List.filterMap_flatMap, List.filterMap_append]

theorem unmatched_nonhub_surplus {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I) :
    let label := integerLabel core layout values
    let rest := unmatchedNonhubChildren core seed
    let coreShifts := (rest.filterMap MatchedChildren.coreVertex).map (label ∘ O.parent)
    let leafShifts := (rest.filterMap MatchedChildren.leafVertex).map (label ∘ owner)
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (∀ d ∈ coreShifts ++ leafShifts, 0 < d) ∧
      ((coreShifts ++ leafShifts).sum : ℝ) ≤ ((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
        ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ) := by
  intro label rest coreShifts leafShifts C
  have hRankWeight (u : {v : V // v ∉ hubs}) :
      rankedCoreWeights O available rank (rank u).val = (children O u.val).card + (available u.val).card := by
    have hr := (rank u).property
    rw [rankedCoreWeights_at_rank O available rank (Finset.mem_Icc.mp hr).1]
    simp only [rankedCoreChildLists, dif_pos hr, CoreChildLists.weight, Finset.length_toList]
    have he : (⟨(rank u).val, hr⟩ : Rank I) = rank u := Subtype.ext rfl
    rw [he, Equiv.symm_apply_apply]
  have hSorted (u v : {v : V // v ∉ hubs}) (hRank : (rank u).val ≤ (rank v).val) :
      (children O v.val).card + (available v.val).card ≤ (children O u.val).card + (available u.val).card := by
    rw [← hRankWeight v, ← hRankWeight u]
    exact hSort hRank
  have h := unmatched_core_children_bound core layout available hSorted seed.plan values hB hM hMQ
    (fun i _ => actualRequestShift_le core seed hg hQ i) hValues hScale
  let all := core.partition.grouped.unmatchedChildrenShifts (rankedCoreWeights O available rank) seed.plan
    (rankMagnitude core layout values)
  have hInventory : all.Perm (coreShifts ++ leafShifts) := by
    unfold all
    rw [← unmatched_nonhub_numeric_inventory core seed layout owner hOwner hSort values]
    have he (z : {v : V // v ≠ g} ⊕ Leaf) : label (Sum.elim O.parent owner z) =
        Sum.elim (label ∘ O.parent) (label ∘ owner) z := by cases z <;> rfl
    simpa only [all, label, rest, coreShifts, leafShifts, Function.comp_def, he] using
      separate_child_shifts rest (label ∘ O.parent) (label ∘ owner)
  exact ⟨fun d hd => h.1 d (hInventory.mem_iff.mpr hd), by rw [← hInventory.sum_eq]; exact h.2⟩

theorem unmatched_nodup (hg : g ∈ hubs) : (unmatched core seed).Nodup := by
  have h := CoreReturnRequest.gather_inventory (matched core seed) (unmatched core seed)
  exact (List.nodup_append.mp (h.nodup_iff.mp (request_inventory core seed hg).1)).2.1

theorem unmatched_mem_routed (v : {w : V // w ≠ g}) (hv : v ∈ unmatched core seed) :
    v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren := by
  refine List.mem_flatMap.mpr ⟨⟨v, none⟩, ?_, List.mem_cons_self ..⟩
  exact List.mem_append_right _ (List.mem_map_of_mem hv)

theorem unmatched_correction_count (hg : g ∈ hubs) (hB : 100 ≤ B) :
    ((unmatched core seed).countP (fun v => decide (v.val ∈ core.exceptionalVertices))) ≤ 3 * B := by
  classical
  let xs := (unmatched core seed).filter (fun v => decide (v.val ∈ core.exceptionalVertices))
  have hNo : xs.Nodup := (unmatched_nodup core seed hg).filter _
  have hSub : xs.toFinset.card ≤ core.exceptionalVertices.card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro v hv
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
    · exact Subtype.val_injective.injOn
  rw [List.toFinset_card_of_nodup hNo] at hSub
  have hCount : (unmatched core seed).countP (fun v => decide (v.val ∈ core.exceptionalVertices)) ≤ core.exceptionalVertices.card := by
    rw [List.countP_eq_length_filter]
    exact hSub
  exact hCount.trans (exceptionalParents_card Finset.univ core.providers O.totalParent (by omega : 0 < B) core.providerCount.le)

private theorem sum_le_length_mul (l : List ℤ) (cap : ℤ) (h : ∀ x ∈ l, x ≤ cap) : l.sum ≤ cap * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega

theorem reservoir_sum_budget {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I)
    (hubCap : ℕ) (hHubCap : ∀ u ∈ hubs, hubLabel u ≤ hubCap) :
    let label := integerLabel core layout values
    let rest := unmatchedNonhubChildren core seed
    let leafShifts := (rest.filterMap MatchedChildren.leafVertex).map (label ∘ owner)
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (∀ a ∈ leafShifts, 0 < a) ∧
      (((unmatchedShifts core seed).sum + leafShifts.sum : ℤ) : ℝ) ≤
        (((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
          ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ)) +
          (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) := by
  intro label rest leafShifts C
  let coreShifts := (rest.filterMap MatchedChildren.coreVertex).map (label ∘ O.parent)
  let base := (unmatched core seed).map (core.fixed.label ∘ O.parent)
  let hubsPart := (hubChildrenAway O hubs).map (label ∘ O.parent)
  have hSurplus := unmatched_nonhub_surplus core seed layout owner hOwner hSort values hg hQ (by omega) hM hMQ hValues hScale
  have hBase : base = coreShifts ++ hubsPart := by
    have hEq : base = (unmatched core seed).map (label ∘ O.parent) := by
      apply List.map_congr_left
      intro v hv
      have hn := (parent_fixed core seed hg (unmatched_mem_routed core seed v hv)).1
      simp [label, Function.comp_def, integerLabel, hn]
    rw [hEq, unmatched_nonhub_core_split core seed, List.map_append]
  have hHubSum : hubsPart.sum ≤ (hubCap : ℤ) * Fintype.card V := by
    have h := sum_le_length_mul hubsPart (hubCap : ℤ) (fun a ha => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      have hMem : O.parent v ∈ hubs := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2.1
      have hn : O.parent v ∉ core.providers := fun hp => Finset.disjoint_left.mp core.hubsDisjoint hMem hp
      simpa [Function.comp_def, label, integerLabel, hn, core.hubValues _ hMem] using hHubCap _ hMem)
    have hLen : hubsPart.length ≤ Fintype.card V := by
      have hp := nonhub_hub_children_inventory O hubs hg
      have hLen := hp.length_eq
      simp only [List.length_append] at hLen
      have hAway := O.otherChildren_length_add_one
      simp only [hubsPart, List.length_map]
      omega
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) (Int.natCast_nonneg _))
  let x := (unmatched core seed).map (fun v => (core.fixed.label (O.parent v), decide (v.val ∈ core.exceptionalVertices)))
  have hCount : x.countP Prod.snd ≤ 3 * B := by
    simpa only [x, List.countP_map, Function.comp_def] using unmatched_correction_count core seed hg hB
  have hBaseBudget : (x.map Prod.fst).sum ≤ base.sum := by simp [x, base, List.map_map, Function.comp_def]
  have hAdjusted : (unmatchedShifts core seed).sum ≤ base.sum + (Q : ℤ) * (3 * (B : ℤ)) := by
    simpa [unmatchedShifts, x, List.map_map, Function.comp_def, ProviderLayout.childDisplacement] using
      adjustedShift_sum_le (Q := (Q : ℤ)) (Int.natCast_nonneg Q) x hBaseBudget hCount
  rw [hBase, List.sum_append] at hAdjusted
  have hx : (((unmatchedShifts core seed).sum + leafShifts.sum : ℤ) : ℝ) ≤
      ((coreShifts.sum + leafShifts.sum : ℤ) : ℝ) + (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) := by
    have hi : (unmatchedShifts core seed).sum + leafShifts.sum ≤
      coreShifts.sum + leafShifts.sum + (hubCap : ℤ) * Fintype.card V + (Q : ℤ) * (3 * (B : ℤ)) := by omega
    exact_mod_cast hi
  refine ⟨fun a ha => hSurplus.1 a (List.mem_append_right _ ha), hx.trans ?_⟩
  have hLeft : ((coreShifts.sum + leafShifts.sum : ℤ) : ℝ) ≤
      (((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
        ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ)) := by
    simpa only [List.sum_append] using hSurplus.2
  linarith

theorem unmatched_length_le_core (hg : g ∈ hubs) : (unmatched core seed).length ≤ Fintype.card V := by
  have hParts := (CoreReturnRequest.gather_inventory (matched core seed) (unmatched core seed)).length_eq
  have hAll := (request_inventory core seed hg).2.1.length_eq
  rw [show CoreReturnRequest.gather (matched core seed) (unmatched core seed) = requests core seed from rfl] at hParts
  have hAway := O.otherChildren_length_add_one
  simp only [List.length_append] at hParts hAll
  omega

theorem reservoir_terminal_lower_budget {M : ℕ} (layout : RequestLayout core seed M)
    (owner : Leaf → V) (hOwner : ∀ u w, w ∈ available u → owner w = u)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I)
    (hubCap : ℕ) (hHubCap : ∀ u ∈ hubs, hubLabel u ≤ hubCap) {guard : ℤ} (hGuard : 0 ≤ guard)
    (positive : List ℤ)
    (hPositiveSum : positive.sum ≤ (((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).map
      (integerLabel core layout values ∘ owner)).sum) :
    let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
    (-((70 : ℝ) * Q + (((3 + core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
      ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available rank r : ℝ)) +
      (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) + 2 * (guard : ℝ) * Fintype.card V)) ≤
        ((reservoirWalkLeast Q guard (unmatchedShifts core seed) - positive.sum : ℤ) : ℝ) := by
  intro C
  have hSum := (reservoir_sum_budget core seed layout owner hOwner hSort values hg hQ hB hM hMQ hValues hScale hubCap hHubCap).2
  have hLen : (unmatchedShifts core seed).length ≤ Fintype.card V := by
    simpa only [unmatchedShifts, List.length_map] using unmatched_length_le_core core seed hg
  have hCount : (((unmatchedShifts core seed).countP (fun d => decide (d < 0))) : ℝ) ≤ Fintype.card V :=
    by exact_mod_cast List.countP_le_length.trans hLen
  have hGuardMass := mul_le_mul_of_nonneg_left hCount (show 0 ≤ 2 * (guard : ℝ) by positivity)
  have hPos : (positive.sum : ℝ) ≤ ((((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).map
    (integerLabel core layout values ∘ owner)).sum : ℤ) := by exact_mod_cast hPositiveSum
  rw [reservoirWalkLeast_formula]
  dsimp only [C]
  push_cast at hSum hPos ⊢
  linarith

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Remaining Reserves -/

section

/-! Enumerate every leftover provider reserve as a pair of opposite
shifts. This supplies the provider contribution to terminal two-cycles. -/

namespace Lax902677Proofs.Compact.ProviderOpposite

open scoped List

variable {V Batch W : Type*} [DecidableEq V] [DecidableEq Batch] [Fintype Batch] [Nonempty Batch]
variable {providers : Finset V} (slots : providers ≃ (Batch × Bool) × Bool)

theorem all_paired_reserve_values (remaining : providers → Finset W)
    (hSame : ∀ v, (remaining v).card = (remaining (opposite slots v)).card)
    (old : V → ℤ) (digit values : Batch → ℤ) (maximum : ℤ)
    (hPos : ∀ k : Batch × Bool, let v := slots.symm (k, false)
      0 < coreLabel providers (ProviderTags.fromSlots slots) old digit values v.val ∧
        coreLabel providers (ProviderTags.fromSlots slots) old digit values v.val ≤ maximum) :
    let label := coreLabel providers (ProviderTags.fromSlots slots) old digit values
    ∃ pairs : List ℤ, (∀ a ∈ pairs, 0 < a ∧ a ≤ maximum) ∧
      ((Finset.univ : Finset providers).toList.flatMap (fun v => (remaining v).toList.map (fun _ => label v.val))).Perm
        (pairs.flatMap (fun a => [a, -a])) := by
  classical
  intro label
  let keys := (Finset.univ : Finset (Batch × Bool)).toList
  let pos (k : Batch × Bool) := slots.symm (k, false)
  let neg (k : Batch × Bool) := slots.symm (k, true)
  let shifts (v : providers) := (remaining v).toList.map (fun _ => label v.val)
  let perPair (k : Batch × Bool) := List.replicate (remaining (pos k)).card (label (pos k).val)
  let pairs := keys.flatMap perPair
  refine ⟨pairs, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, _, ha⟩ := List.mem_flatMap.mp ha
    rw [(List.mem_replicate.mp ha).2]
    exact hPos k
  have hKeys : (keys.flatMap (fun k => [pos k, neg k])).Perm (Finset.univ : Finset providers).toList := by
    have hPairs : (keys.flatMap (fun k => [pos k, neg k])).Nodup := by
      have h := (Finset.nodup_toList (Finset.univ : Finset (Batch × Bool))).product (l₂ := [false, true]) (by decide)
      have hMapped := h.map slots.symm.injective
      simpa only [keys, SProd.sprod, List.product, List.map_flatMap, List.map_cons, List.map_nil, pos, neg] using hMapped
    refine (List.perm_ext_iff_of_nodup hPairs (Finset.nodup_toList _)).mpr (fun v => iff_of_true ?_ (Finset.mem_toList.mpr (Finset.mem_univ _)))
    let s := slots v
    have hv : slots.symm (s.1, s.2) = v := slots.symm_apply_apply v
    refine List.mem_flatMap.mpr ⟨s.1, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    cases he : s.2
    · exact List.mem_cons.mpr (Or.inl (by simpa only [he, pos] using hv.symm))
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (by simpa only [he, neg] using hv.symm))))
  have hOpp (k : Batch × Bool) : opposite slots (pos k) = neg k := by simp [opposite, pos, neg]
  have hLocal (k : Batch × Bool) : (shifts (pos k) ++ shifts (neg k)).Perm ((perPair k).flatMap (fun a => [a, -a])) := by
    have h := paired_reserve_values slots remaining hSame old digit values (pos k)
    rw [hOpp k] at h
    change (shifts (pos k) ++ shifts (neg k)).Perm ((List.replicate (remaining (pos k)).card [label (pos k).val, -label (pos k).val]).flatten) at h
    have hRep (n : ℕ) (a : ℤ) : (List.replicate n [a, -a]).flatten = (List.replicate n a).flatMap (fun a => [a, -a]) := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
    simpa only [perPair, hRep] using h
  refine (hKeys.symm.flatMap_right shifts).trans ?_
  simp only [pairs, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.Perm.flatMap_left _ (fun k _ => hLocal k)

end Lax902677Proofs.Compact.ProviderOpposite

end

/-! ## Reservoir Terminal Shifts -/

section

/-! Account for the shifts of all terminal nonhub leaves, preserving the
opposite provider and ordinary pairs after the initial routes are placed. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]

noncomputable def remainingUnmatchedLeaves (picked : Finset U) : List U :=
  ((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).filter (fun w => decide (w ∉ picked))

private theorem map_filter_sum_le {A : Type*} (xs : List A) (pick : A → Bool) (f : A → ℤ)
    (h : ∀ x ∈ xs, 0 ≤ f x) : ((xs.filter pick).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (List.mem_cons_self ..)
    by_cases hp : pick x <;> simp [hp, List.sum_cons] <;> omega

theorem terminal_nonhub_shift_inventory (extended : Finset core.providers) (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) {nSpecial nGuards : ℕ}
    (chosen : RouteDemands core seed extended nSpecial nGuards ↪ U)
    (hDirect : ∀ d : directLeavesSet core seed, chosen (.inr d) = d.val)
    (hReserve : ∀ d : ProviderDemands core seed extended,
      chosen (.inl (.inl d)) ∈ reservedAt core (available := available) (providerDemandParent core seed layout extended d).val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent core seed layout extended guardParent owner d))
    (hSame : ∀ v : core.providers,
      (reservedAt core (available := available) v.val \ Finset.univ.map chosen).card =
        (reservedAt core (available := available) (ProviderOpposite.opposite (vertexSlots core layout) v).val \
          Finset.univ.map chosen).card)
    (hSort : Antitone (rankedCoreWeights O available rank)) (values : Batch core layout → ℤ)
    (hInjective : Function.Injective (integerLabel core layout values)) (hZero : integerLabel core layout values g = 0)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) {K : ℕ} (hScale : Q = K * I) :
    let picked := (Finset.univ : Finset (RouteDemands core seed extended nSpecial nGuards)).map chosen
    let label := integerLabel core layout values
    let positive := (remainingUnmatchedLeaves core seed picked).map (label ∘ owner)
    let allPositive := ((unmatchedNonhubChildren core seed).filterMap MatchedChildren.leafVertex).map (label ∘ owner)
    let leftover := (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))
    (∀ a ∈ positive, 0 < a) ∧ positive.sum ≤ allPositive.sum ∧
      ∃ pairs : List ℤ, (∀ a ∈ pairs, 0 < a ∧ a ≤ 13 * (Q : ℤ)) ∧
        (leftover.map (label ∘ owner)).Perm (positive ++ pairs.flatMap (fun a => [a, -a])) := by
  classical
  intro picked label positive allPositive leftover
  let slot := vertexSlots core layout
  let wraps (v : core.providers) := reservedAt core (available := available) v.val \ picked
  let digit := layout.allocation.batchDigit (m := 12 * (I / B))
  let cycles := (matched core seed).flatMap MatchedChildren.cycleLeaves
  have hSh (i) (_ : i ∈ (Finset.univ : Finset (RequestIndex core seed))) := actualRequestShift_le core seed hg hQ i
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hMag (v : V) : |label v| ≤ 13 * (Q : ℤ) := integerLabel_abs_le core layout values hM hMQ hSh hValues v
  have hCyc w (hw : w ∈ cycles) : (label ∘ owner) w ≠ 0 ∧ (label ∘ owner) w ≤ 13 * (Q : ℤ) := by
    obtain ⟨m, hm, hw⟩ := List.mem_flatMap.mp hw
    have hRole : m.left = .inr w ∨ m.right = .inr w := by
      cases m <;> simp [MatchedChildren.cycleLeaves, MatchedChildren.left, MatchedChildren.right] at hw ⊢
      exact hw.imp Eq.symm Eq.symm
    have hAway := matched_owner_away_from_high_hubs core seed owner hOwner m hm
    have hNoHub : owner w ∉ hubs := by
      intro hw
      rcases hRole with h | h
      · rw [h] at hAway
        exact hAway.1 (Finset.mem_insert_of_mem hw)
      · rw [h] at hAway
        exact hAway.2 (Finset.mem_insert_of_mem hw)
    refine ⟨?_, (abs_le.mp (hMag _)).2⟩
    intro he
    exact hNoHub ((hInjective (he.trans hZero.symm)).symm ▸ hg)
  have hOpp := matched_integer_shifts core seed layout owner hOwner values hg hQ hB hM hMQ hValues hScale
  obtain ⟨ordinary, hOrdinary, hOrdPerm⟩ := MatchedChildren.all_cycleLeaves_shifts (integerCoreArrow (O := O) label) (label ∘ owner)
    (matched core seed) (13 * (Q : ℤ)) hOpp hCyc
  have hTagged : coreLabel core.providers (ProviderTags.fromSlots slot) core.fixed.label digit values = label :=
    (integerLabel_eq_coreLabel core layout values).symm
  have hPositiveProvider (k : Batch core layout × Bool) : 0 < label (slot.symm (k, false)).val ∧
      label (slot.symm (k, false)).val ≤ 13 * (Q : ℤ) := by
    let v := slot.symm (k, false)
    have hSlot : slot ⟨v.val, v.property⟩ = (k, false) := slot.apply_symm_apply _
    change 0 < label v.val ∧ label v.val ≤ 13 * (Q : ℤ)
    rw [← hTagged, ProviderTags.fromSlots_label_of_mem _ v.property, hSlot]
    simp only [Bool.false_eq_true, ite_false, one_mul]
    have h := provider_magnitude_range hQi (layout.allocation.batchDigit_interval hM hMQ hSh k.1) (hValues k.1) k.2
    exact ⟨(by omega : 0 < 2 * (Q : ℤ)).trans_le h.1, h.2⟩
  obtain ⟨reservePairs, hReservePairs, hReservePerm⟩ := ProviderOpposite.all_paired_reserve_values slot wraps hSame
    core.fixed.label digit values (13 * (Q : ℤ)) (by simpa only [hTagged] using hPositiveProvider)
  have hReserveLabel : ((Finset.univ : Finset core.providers).toList.flatMap (fun v => (wraps v).toList)).map (label ∘ owner) =
      ((Finset.univ : Finset core.providers).toList.flatMap (fun v => (wraps v).toList.map (fun _ => label v.val))) := by
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro v _
    apply List.map_congr_left
    intro w hw
    have h := hOwner v.val w (reservedAt_subset core _ ((Finset.mem_sdiff.mp (Finset.mem_toList.mp hw)).1))
    simp [h]
  have hInventory := residual_nonhub_inventory core seed layout extended guardParent hGuardHub owner hOwner chosen hDirect hReserve hChosen
  have hPos (a : ℤ) (ha : a ∈ allPositive) : 0 < a := by
    have h := unmatched_nonhub_surplus core seed layout owner hOwner hSort values hg hQ hB hM hMQ hValues hScale
    exact h.1 a (List.mem_append_right _ ha)
  refine ⟨?_, ?_, ordinary ++ reservePairs, ?_, ?_⟩
  · intro a ha
    obtain ⟨w, hIn, rfl⟩ := List.mem_map.mp ha
    exact hPos _ (List.mem_map_of_mem (List.mem_filter.mp hIn).1)
  · exact map_filter_sum_le _ _ _ (fun w hw => (hPos _ (List.mem_map_of_mem hw)).le)
  · intro a ha
    exact (List.mem_append.mp ha).elim (hOrdinary a) (hReservePairs a)
  · refine (hInventory.map (label ∘ owner)).trans ?_
    simp only [List.map_append, List.flatMap_append]
    rw [hReserveLabel]
    have hStock := hOrdPerm.append ((List.Perm.refl positive).append (by simpa only [hTagged] using hReservePerm))
    simp only [List.append_assoc] at hStock ⊢
    exact hStock.trans (List.perm_append_comm_assoc _ _ _)

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
