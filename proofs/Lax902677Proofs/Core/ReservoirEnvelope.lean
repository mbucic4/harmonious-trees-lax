import Lax902677Proofs.Core.GraphChildPacking
import Lax902677Proofs.Core.ProfileQuotas
import Lax902677Proofs.Core.ProfileRankSeed
import Lax902677Proofs.Core.ReservoirAffineBudget
import Lax902677Proofs.Core.ReservoirDemandLedger
import Lax902677Proofs.Core.ReservoirFinish
import Lax902677Proofs.Core.ReservoirHubQuotas
import Lax902677Proofs.Core.ReservoirNetworkBounds
import Lax902677Proofs.Core.ReservoirProfileModel
import Lax902677Proofs.Core.ReservoirTerminalShifts

/-! ## Reservoir Preliminary -/

section

/-! Label the core and every leaf used by the reservoir route network.
The sole missing colour is the physical auxiliary walk's least label. -/

namespace Lax902677Proofs.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

theorem reservoir_exception_count (hB : 100 ≤ B) : (routedExceptional model.core model.seed).card ≤ 3 * B := by
  classical
  refine (Finset.card_le_card_of_injOn Subtype.val (fun v hv => (Finset.mem_filter.mp hv).2) Subtype.val_injective.injOn).trans ?_
  exact exceptionalParents_card Finset.univ model.core.providers O.totalParent (by omega : 0 < B) model.core.providerCount.le

noncomputable def guardDemands : ℕ := 2 * (unmatchedShifts model.core model.seed).countP (fun d => decide (d < 0))

noncomputable abbrev Demand := RouteDemands model.core model.seed (extendedProviders model.core model.seed)
  (routedExceptional model.core model.seed).card (guardDemands model)

theorem exists_preliminary_reservoir_labelling {skeleton : Set U} (iso : G ≃g T.induce skeleton)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hMass : 0 < I / B)
    (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q) {K : ℕ} (hScale : Q = K * I)
    (ambientAvailable : U → Finset U) (hAmbient : ∀ v, ambientAvailable (iso v).val = available v)
    (hGraphLeaves : ∀ u w, w ∈ ambientAvailable u → IsLeafAt T w u)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeleton)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (hGuardLabel : ∀ _ : Fin (guardDemands model), hubLabel guardParent = guard)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) (hGuards : guardDemands model ≤ (available guardParent).card) :
    let parent := routeDemandParent model.core model.seed model.layout (extendedProviders model.core model.seed)
      guardParent owner (nSpecial := (routedExceptional model.core model.seed).card) (nGuards := guardDemands model)
    let W := reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed)
    ∃ values : Batch model.core model.layout → ℤ, ∃ selected : Demand model ↪ U,
      (∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) ∧
      (∀ d : directLeavesSet model.core model.seed, selected (.inr d) = d.val) ∧
      (∀ d : ProviderDemands model.core model.seed (extendedProviders model.core model.seed),
        selected (.inl (.inl d)) ∈ reservedAt model.core (available := available)
          (providerDemandParent model.core model.seed model.layout (extendedProviders model.core model.seed) d).val) ∧
      (∀ d, selected d ∈ available (parent d) ∧ IsLeafAt T (selected d) (iso (parent d)).val) ∧
      (∀ v : model.core.providers,
        (reservedAt model.core (available := available) v.val \ Finset.univ.map selected).card =
          (reservedAt model.core (available := available)
            (ProviderOpposite.opposite (vertexSlots model.core model.layout) v).val \ Finset.univ.map selected).card) ∧
      ∃ label : (skeleton ∪ Set.range selected : Set U) → ℤ,
        Function.Injective label ∧ HasDistinctEdgeSums (T.induce (skeleton ∪ Set.range selected)) label ∧
        (∀ v : V, label ⟨(iso v).val, Or.inl (iso v).property⟩ = integerLabel model.core model.layout values v) ∧
        (∀ v, label v ∈ Set.Icc W (45 * (Q : ℤ))) ∧ W ∈ Set.range label ∧
        Set.range (fun e : (T.induce (skeleton ∪ Set.range selected)).edgeSet => edgeSum label e.val) = Set.range label \ {W} := by
  classical
  intro parent W
  let c := model.core
  let seed := model.seed
  let layout := model.layout
  let paths := model.paths
  letI : Nonempty (Batch c layout) := batch_nonempty c layout hMass
  obtain ⟨values, hValues, hVal⟩ := choose_prepared_reservoir_values c seed layout hg hQ hB hM hMQ hGuard
    model.shiftsAllowed h₁ h₂ hSize paths
  obtain ⟨inside, hInside⟩ := exists_auxiliary_inside c seed layout hGuard model.shiftsAllowed paths values
  let embed : V ↪ U := iso.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hD (d : directLeavesSet c seed) : owner d.val ∉ insert c.high hubs := by
    obtain ⟨m, hm, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp d.property)
    have hAway := matched_owner_away_from_high_hubs c seed owner hOwner m hm
    cases m with
    | coreCore _ _ => simp [MatchedChildren.directLeaves] at hd
    | leafLeaf _ _ => simp [MatchedChildren.directLeaves] at hd
    | coreLeaf a w =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he]
      exact hAway.2
    | leafCore w a =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he]
      exact hAway.1
  have hN := reservoir_exception_count model hB
  obtain ⟨selected, hDirect, hReserve, hSelected, hRemaining⟩ := choose_reservoir_route_leaves c seed layout hB (extendedProviders c seed) embed ambientAvailable hAmbient
    hGraphLeaves owner hOwner hD guardParent hGuardHub hLeaves (nSpecial := (routedExceptional model.core model.seed).card) (by omega) hGuards
  have hGuardValue (i : Fin (guardDemands model)) : integerLabel c layout values guardParent = guard := by
    have hn : guardParent ∉ c.providers := fun h => Finset.disjoint_left.mp c.hubsDisjoint hGuardHub h
    rw [integerLabel, dif_neg hn, c.hubValues _ hGuardHub, hGuardLabel i]
  have hEarlier : Function.Injective (fun k => ((actualEarlier c seed layout guard k).form layout.allocation.batchDigit).eval values) :=
    hVal.comp Sum.inl_injective
  have hOpp := matched_integer_shifts c seed layout owner hOwner values hg hQ (by omega) hM hMQ hValues hScale
  have hRouteShifts := reservoir_network_shift_inventory c seed layout paths values hg owner hOpp inside hInside
  have hDemands := reservoirDemandKeys_values c seed layout hg owner hOwner guardParent values guard (guardDemands model) hGuardValue
  have hKeys := reservoirDemandKeys_exact c seed (guardDemands model)
  have hLeavesAt (d : Demand model) : IsLeafAt T (selected d) (iso (parent d)).val := (hSelected d).2
  have hChosen (d : Demand model) : selected d ∉ skeleton := hOutside (parent d) _ (hSelected d).1
  have hFootprint := reservoir_footprint_nodup c seed layout hg paths values hVal inside hInside
  have hFootBounds := reservoir_network_bounds c seed layout hg hQ hM hMQ hGuard model.shiftsAllowed paths values hValues inside hInside
  obtain ⟨label, hInj, hSums, hKeep, hInterval, hLeast, hBalance⟩ :=
    complete_reservoir_network_from_shifts c seed layout paths values iso hg hEarlier inside (45 * (Q : ℤ)) selected
      (iso ∘ parent) hChosen hLeavesAt (reservoirDemandKeys c seed (guardDemands model)) hKeys.1 hKeys.2
      hFootprint hFootBounds (by simpa [guardDemands, parent, Function.comp_def] using hDemands.trans hRouteShifts.symm)
  exact ⟨values, selected, hValues, hDirect, hReserve, hSelected, hRemaining, label, hInj, hSums,
    fun v => (hKeep (iso v)).trans (congrArg (integerLabel c layout values) (iso.toEquiv.symm_apply_apply v)), hInterval, hLeast, hBalance⟩

end Lax902677Proofs.Compact.PreparedReservoirModel

end

/-! ## Reservoir Completion -/

section

/-! Complete the integer labelling after the reservoir routes are placed,
leaving precisely the unused direct hub leaves outside the graph. -/

namespace Lax902677Proofs.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

theorem finish_preliminary_reservoir_labelling (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard) (hMass : 0 < I / B)
    {K : ℕ} (hScale : Q = K * I) (values : Batch model.core model.layout → ℤ)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs) (chosen : Demand model ↪ U)
    (hDirect : ∀ d : directLeavesSet model.core model.seed, chosen (.inr d) = d.val)
    (hReserve : ∀ d : ProviderDemands model.core model.seed (extendedProviders model.core model.seed),
      chosen (.inl (.inl d)) ∈ reservedAt model.core (available := available)
        (providerDemandParent model.core model.seed model.layout (extendedProviders model.core model.seed) d).val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent model.core model.seed model.layout
      (extendedProviders model.core model.seed) guardParent owner d))
    (hSame : ∀ v : model.core.providers,
      (reservedAt model.core (available := available) v.val \ Finset.univ.map chosen).card =
        (reservedAt model.core (available := available)
          (ProviderOpposite.opposite (vertexSlots model.core model.layout) v).val \ Finset.univ.map chosen).card)
    (old : (skeletonVertices T ∪ Set.range chosen : Set U) → ℤ) (hInj : Function.Injective old)
    (hSums : HasDistinctEdgeSums (T.induce (skeletonVertices T ∪ Set.range chosen)) old)
    (hKeep : ∀ v : V, old ⟨(iso v).val, Or.inl (iso v).property⟩ = integerLabel model.core model.layout values v)
    (hOld : ∀ v, old v ∈ Set.Icc (reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed)) (45 * (Q : ℤ)))
    (hLeast : reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed) ∈ Set.range old)
    (hColour : Set.range (fun e : (T.induce (skeletonVertices T ∪ Set.range chosen)).edgeSet => edgeSum old e.val) =
      Set.range old \ {reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed)}) :
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let picked := (Finset.univ : Finset (Demand model)).map chosen
    let positive := (remainingUnmatchedLeaves model.core model.seed picked).map (integerLabel model.core model.layout values ∘ owner)
    let allPositive := ((unmatchedNonhubChildren model.core model.seed).filterMap MatchedChildren.leafVertex).map
      (integerLabel model.core model.layout values ∘ owner)
    let leftover := (nonhubLeaves model.core (available := available)).filter (fun w => decide (w ∉ picked))
    let lo := reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed) - positive.sum
    let hi := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
    positive.sum ≤ allPositive.sum ∧ ∃ label : (excludedᶜ : Set U) → ℤ,
      Function.Injective label ∧ HasDistinctEdgeSums (T.induce excludedᶜ) label ∧
      (∀ w : (skeletonVertices T ∪ Set.range chosen : Set U), ∃ hw : w.val ∉ excluded, label ⟨w.val, hw⟩ = old w) ∧
      (∀ v, label v ∈ Set.Icc lo hi) ∧
      Set.range (fun e : (T.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {lo} := by
  classical
  intro excluded picked positive allPositive leftover lo hi
  let c := model.core
  let seed := model.seed
  let layout := model.layout
  let W := reservoirWalkLeast Q guard (unmatchedShifts c seed)
  let lab := integerLabel c layout values
  let used : Set U := skeletonVertices T ∪ Set.range chosen
  letI : Nonempty (Batch c layout) := batch_nonempty c layout hMass
  have hUsedMem := residual_graph_leaf_membership c iso hT chosen owner hOwner hAvailable hOutside
  have hUsed : used ⊆ excludedᶜ := hUsedMem.1
  obtain ⟨keys, hKeys, hCover, hKeysVal⟩ := residual_graph_leaf_keys c iso hT chosen owner hOwner hAvailable hOutside
  let parent (w : residualLeaves excluded used) : ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set U)) :=
    let p := iso (owner w.val.val)
    ⟨⟨p.val, hUsed (Or.inl p.property)⟩, not_not.mpr (Or.inl p.property)⟩
  have hAt (w : residualLeaves excluded used) : w.val.val ∈ available (owner w.val.val) := by
    have hw : w.val.val ∈ leftover := (hUsedMem.2 _).mpr ⟨w.val.property, w.property⟩
    obtain ⟨v, _, hv⟩ := (nonhubLeaves_mem c w.val.val).mp (List.mem_filter.mp hw).1
    exact (hOwner _ _ hv).symm ▸ hv
  have hParent (w : residualLeaves excluded used) : IsLeafAt (T.induce excludedᶜ) w.val (parent w).val := by
    have h := (hAvailable _ _).mp (hAt w)
    exact ⟨h.1, fun u hu => Subtype.ext (h.2 u.val hu)⟩
  have hLabel : Function.Injective lab := by
    intro a b he
    have h := hInj ((hKeep a).trans (he.trans (hKeep b).symm))
    exact iso.injective (Subtype.ext (congrArg (fun w : used => w.val) h))
  have hZero : lab g = 0 := by
    have hn : g ∉ c.providers := fun h => Finset.disjoint_left.mp c.hubsDisjoint hg h
    simp [lab, integerLabel, hn, c.fixed.zero]
  obtain ⟨hPos, hPosSum, pairs, hPairs, hPerm⟩ := terminal_nonhub_shift_inventory c seed layout (extendedProviders c seed)
    guardParent hGuardHub owner hOwner chosen hDirect hReserve hChosen hSame model.antitone values hLabel hZero hg hQ hB hM hMQ hValues hScale
  have hShift : (keys.map (old ∘ residualComplementIso T hUsed ∘ parent)).Perm
      (positive ++ (pairs.map (fun a => [a, -a])).flatten) := by
    have he (w : residualLeaves excluded used) : (old ∘ residualComplementIso T hUsed ∘ parent) w = lab (owner w.val.val) := by
      exact hKeep (owner w.val.val)
    have he' : keys.map (old ∘ residualComplementIso T hUsed ∘ parent) = keys.map ((lab ∘ owner) ∘ fun w => w.val.val) := by
      exact List.map_congr_left (fun w _ => he w)
    rw [he', ← List.map_map, hKeysVal]
    simpa only [List.flatMap_def, lab] using hPerm
  have hW : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts c seed) model.shiftsAllowed
  obtain ⟨f, hFInj, hFColours, hFKeep, hFInterval, hFBalance⟩ :=
    finish_reservoir_nonhub_leaves_linear (G := T) hUsed parent hParent old hInj hSums W (45 * (Q : ℤ)) (13 * (Q : ℤ))
      positive pairs hLeast hOld hColour keys hKeys hCover hShift (by omega) hPos hPairs
  have hCount := reservoir_terminal_site_count T hUsed old hInj keys hKeys hCover
  exact ⟨hPosSum, f, hFInj, hFColours, fun w => ⟨hUsed w.property, hFKeep w⟩,
    by simpa only [lo, hi, hCount, ← Nat.cast_add] using hFInterval, hFBalance⟩

end Lax902677Proofs.Compact.PreparedReservoirModel

end

/-! ## Reservoir Integer -/

section

/-! Complete the reservoir's integer labelling and retain its explicit
span and the unchanged prescribed hub labels. -/

namespace Lax902677Proofs.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

noncomputable def reservoirLowerBound (K hubCap : ℕ) : ℝ :=
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  (-((70 : ℝ) * Q + (((3 + model.core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
    ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) +
      (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) + 2 * (guard : ℝ) * Fintype.card V))

theorem exists_reservoir_integer_labelling (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hMass : 0 < I / B)
    (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q) {K : ℕ} (hScale : Q = K * I)
    (ambientAvailable : U → Finset U) (hAmbient : ∀ v, ambientAvailable (iso v).val = available v)
    (hGraphLeaves : ∀ u w, w ∈ ambientAvailable u → IsLeafAt T w u)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (hGuardLabel : ∀ _ : Fin (guardDemands model), hubLabel guardParent = guard)
    (hubCap : ℕ) (hHubCap : ∀ v ∈ hubs, hubLabel v ≤ hubCap)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) (hGuards : guardDemands model ≤ (available guardParent).card) :
    ∃ chosen : Demand model ↪ U,
      (∀ i : Fin (guardDemands model), chosen (.inl (.inr (.inr i))) ∈ available guardParent) ∧
      (∀ w, (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔
        ∃ i : Fin (guardDemands model), chosen (.inl (.inr (.inr i))) = w) ∧
      let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
      let hi := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
      ∃ least : ℤ, reservoirLowerBound model K hubCap ≤ (least : ℝ) ∧ ∃ label : (excludedᶜ : Set U) → ℤ,
        Function.Injective label ∧ HasDistinctEdgeSums (T.induce excludedᶜ) label ∧
        (∀ v ∈ hubs, ∃ hv : (iso v).val ∉ excluded, label ⟨(iso v).val, hv⟩ = hubLabel v) ∧
        (∀ v, label v ∈ Set.Icc least hi) ∧
        Set.range (fun e : (T.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  classical
  obtain ⟨values, chosen, hValues, hDirect, hReserve, hSelected, hRemaining, old, hInj, hSums, hKeep, hOld, hLeast, hColour⟩ :=
    exists_preliminary_reservoir_labelling model iso hg hQ hB hM hMQ hGuard h₁ h₂ hMass hSize hScale
      ambientAvailable hAmbient hGraphLeaves hOutside owner hOwner guardParent hGuardHub hGuardLabel hLeaves hGuards
  have hChosen d := (hSelected d).1
  have hDirectAway (d : directLeavesSet model.core model.seed) : owner d.val ∉ hubs := by
    obtain ⟨m, hm, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp d.property)
    have hAway := matched_owner_away_from_high_hubs model.core model.seed owner hOwner m hm
    intro hh
    cases m with
    | coreCore _ _ => simp [MatchedChildren.directLeaves] at hd
    | leafLeaf _ _ => simp [MatchedChildren.directLeaves] at hd
    | coreLeaf a w =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he] at hh
      exact hAway.2 (Finset.mem_insert_of_mem hh)
    | leafCore w a =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he] at hh
      exact hAway.1 (Finset.mem_insert_of_mem hh)
  have hGuardUsed := selected_hub_leaves_are_guards model.core model.seed model.layout
    (extendedProviders model.core model.seed) guardParent hGuardHub owner hOwner hDirectAway chosen hDirect hChosen
  obtain ⟨hPositiveSum, label, hLabelInj, hLabelSums, hLabelKeep, hBounds, hBalance⟩ := finish_preliminary_reservoir_labelling
    model iso hT hg hQ (by omega) hM hMQ hGuard hMass hScale values hValues hAvailable hOutside owner hOwner guardParent hGuardHub
    chosen hDirect hReserve hChosen hRemaining old hInj hSums hKeep hOld hLeast hColour
  have hLower := reservoir_terminal_lower_budget model.core model.seed model.layout owner hOwner model.antitone values hg hQ hB hM hMQ
    hValues hScale hubCap hHubCap hGuard.le _ hPositiveSum
  refine ⟨chosen, fun i => (hSelected (.inl (.inr (.inr i)))).1,
    hGuardUsed, _, hLower, label, hLabelInj, hLabelSums, ?_, hBounds, hBalance⟩
  intro v hv
  obtain ⟨hv', hEq⟩ := hLabelKeep ⟨(iso v).val, Or.inl (iso v).property⟩
  have hFixed : integerLabel model.core model.layout values v = hubLabel v := by
    rw [integerLabel, dif_neg (fun h => Finset.disjoint_left.mp model.core.hubsDisjoint hv h), model.core.hubValues _ hv]
  exact ⟨hv', hEq.trans ((hKeep v).trans hFixed)⟩

end Lax902677Proofs.Compact.PreparedReservoirModel

end

/-! ## Reservoir Weight Budget -/

section

/-! Charge all ranked child weights to disjoint vertices off the hub-leaf
set, using the actual rooted-core orientation and leaf owners. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U} [Finite U]
variable {g : V} {hubs : Finset V} {I : ℕ} {rank : {v : V // v ∉ hubs} ≃ Rank I}

theorem core_card_le_offHub (iso : G ≃g T.induce (skeletonVertices T)) (available : V → Finset U)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    Fintype.card V ≤ Nat.card ((allHubLeaves available hubs)ᶜ : Set U) := by
  let off := (allHubLeaves available hubs)ᶜ
  let embedOff (v : V) : off := ⟨(iso v).val, fun h => by
    obtain ⟨p, _, hp⟩ := h
    exact hOutside p _ hp (iso v).property⟩
  have hInj : Function.Injective embedOff := fun x y he => iso.injective (Subtype.ext (congrArg (fun w : off => w.val) he))
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective embedOff hInj

theorem ranked_weight_sum_le_offHub (O : RootedOrientation G g) [DecidableRel G.Adj]
    (iso : G ≃g T.induce (skeletonVertices T)) (available : V → Finset U)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    ∑ r ∈ Finset.Ico 1 (I + 1), rankedCoreWeights O available rank r ≤ Nat.card ((allHubLeaves available hubs)ᶜ : Set U) := by
  classical
  let off := (allHubLeaves available hubs)ᶜ
  let into : {v : V // v ≠ g} ↪ U :=
    (⟨Subtype.val, Subtype.val_injective⟩ : {v : V // v ≠ g} ↪ V).trans
      (iso.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
  let core (r : Rank I) := (children O (rank.symm r).val).map into
  let leaves (r : Rank I) := available (rank.symm r).val
  let all (r : Rank I) := core r ∪ leaves r
  have hCore (r : Rank I) {w : U} (hw : w ∈ core r) : w ∈ skeletonVertices T ∧
      ∃ v : {v : V // v ≠ g}, O.parent v = (rank.symm r).val ∧ into v = w := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨(iso v.val).property, v, (Finset.mem_filter.mp hv).2, rfl⟩
  have hLeaf (r : Rank I) {w : U} (hw : w ∈ leaves r) : w ∉ skeletonVertices T ∧ owner w = (rank.symm r).val :=
    ⟨hOutside _ _ hw, hOwner _ _ hw⟩
  have hAt (r : Rank I) : Disjoint (core r) (leaves r) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (hLeaf r h₂).1 (hCore r h₁).1)
  have hDisj : ((Finset.univ : Finset (Rank I)) : Set (Rank I)).PairwiseDisjoint all := by
    intro r _ s _ hne
    apply Finset.disjoint_left.mpr
    intro w hr hs
    have noEq (h : (rank.symm r).val = (rank.symm s).val) : False := hne (rank.symm.injective (Subtype.ext h))
    rcases Finset.mem_union.mp hr with hr | hr <;> rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨_, v, hv, he⟩ := hCore r hr
      obtain ⟨_, u, hu, hf⟩ := hCore s hs
      have hvu := into.injective (he.trans hf.symm)
      exact noEq (hv.symm.trans (hvu.symm ▸ hu))
    · exact (hLeaf s hs).1 (hCore r hr).1
    · exact (hLeaf r hr).1 (hCore s hs).1
    · exact noEq ((hLeaf r hr).2.symm.trans (hLeaf s hs).2)
  have hOff (r : Rank I) {w : U} (hw : w ∈ all r) : w ∈ off := by
    rintro ⟨v, hv, hW⟩
    rcases Finset.mem_union.mp hw with hk | hl
    · exact hOutside v w hW (hCore r hk).1
    · exact (rank.symm r).property (((hLeaf r hl).2.symm.trans (hOwner _ _ hW)).symm ▸ hv)
  have hCard (r : Rank I) : (all r).card = rankedCoreWeights O available rank r.val := by
    have hr := r.property
    rw [rankedCoreWeights_at_rank O available rank (Finset.mem_Icc.mp hr).1]
    simp only [all, Finset.card_union_of_disjoint (hAt r), core, leaves, Finset.card_map, rankedCoreChildLists,
      dif_pos hr, CoreChildLists.weight, Finset.length_toList]
  have hSum : ∑ r : Rank I, (all r).card ≤ Nat.card off := by
    rw [← Finset.card_biUnion hDisj]
    let s := (Finset.univ : Finset (Rank I)).biUnion all
    let embedOff (w : s) : off := ⟨w.val, by obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp w.property; exact hOff r hr⟩
    have hTo : Function.Injective embedOff := fun _ _ h => Subtype.ext (congrArg (fun w : off => w.val) h)
    have h := Nat.card_le_card_of_injective embedOff hTo
    rwa [show Nat.card s = s.card from Nat.card_eq_fintype_card.trans (Fintype.card_coe s)] at h
  have hEquiv : ∑ r : Rank I, (all r).card = ∑ r ∈ Finset.Icc 1 I, rankedCoreWeights O available rank r := by
    simp only [hCard]
    exact Finset.sum_attach (Finset.Icc 1 I) (rankedCoreWeights O available rank)
  have hInterval : (Finset.Ico 1 (I + 1) : Finset ℕ) = Finset.Icc 1 I := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rwa [hEquiv, ← hInterval] at hSum

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Width -/

section

/-! Bound the reservoir interval and its hub consumption by a fixed
multiple of the number of vertices off the direct hub leaves. -/

namespace Lax902677Proofs.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

def reservoirSpanCoefficient (B K k hubCap guardCap : ℕ) : ℕ :=
  (115 + 3 * B) * K + 7 + (3 * B + 4) * max (ordinaryMagnitudeBound k 0) (13 * K * B) + hubCap + 2 * guardCap

theorem reservoir_guard_count_le (hg : g ∈ hubs) : guardDemands model ≤ 2 * Fintype.card V := by
  exact Nat.mul_le_mul_left 2 (List.countP_le_length.trans (by
    simpa only [unmatchedShifts, List.length_map] using unmatched_length_le_core model.core model.seed hg))

theorem reservoir_width_linear (iso : G ≃g T.induce (skeletonVertices T)) (hg : g ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    {K : ℕ} (hScale : Q = K * I) (hubCap guardCap : ℕ) (hGuardCap : guard ≤ guardCap)
    (chosen : Demand model ↪ U) (hUsedHub : ∀ w, (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔
      ∃ i : Fin (guardDemands model), chosen (.inl (.inr (.inr i))) = w)
    {least : ℤ} (hLeast : reservoirLowerBound model K hubCap ≤ (least : ℝ)) :
    let off := Nat.card ((allHubLeaves available hubs)ᶜ : Set U)
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let hi := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
    guardDemands model ≤ 2 * off ∧
      hi - least ≤ (reservoirSpanCoefficient B K hubs.card hubCap guardCap * off : ℕ) := by
  classical
  intro off excluded hi
  let guardSelected : Fin (guardDemands model) ↪ U :=
    ⟨fun i => chosen (.inl (.inr (.inr i))), fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (chosen.injective h)))⟩
  have hCore : Fintype.card V ≤ off := core_card_le_offHub (hubs := hubs) iso available hOutside
  have hGuard : guardDemands model ≤ 2 * off := (reservoir_guard_count_le model hg).trans (Nat.mul_le_mul_left 2 hCore)
  have hI : I ≤ Fintype.card V := by
    have h := Fintype.card_le_of_injective (Subtype.val : {v : V // v ∉ hubs} → V) Subtype.val_injective
    rw [Fintype.card_congr model.rank] at h
    simpa [Rank, Nat.card_Icc] using h
  have hOff : 1 ≤ off := ((Fintype.card_pos_iff.mpr ⟨g⟩).trans_le hCore)
  have hQ : Q ≤ K * off := by rw [hScale]; exact Nat.mul_le_mul_left K (hI.trans hCore)
  have hWeight : (∑ r ∈ Finset.Ico 1 (I + 1), rankedCoreWeights O available model.rank r) ≤ off :=
    ranked_weight_sum_le_offHub O iso available owner hOwner hOutside
  have hRetained : Nat.card (excludedᶜ : Set U) ≤ 3 * off :=
    (reservoir_retained_count_le available chosen owner hOwner guardSelected hUsedHub).trans (by omega)
  have hHi : hi ≤ ((45 * K + 7) * off : ℕ) := by
    have hQr : (Q : ℤ) ≤ (K : ℤ) * off := by exact_mod_cast hQ
    have hOffi : 1 ≤ (off : ℤ) := by exact_mod_cast hOff
    have hRi : (Nat.card (excludedᶜ : Set U) : ℤ) ≤ 3 * (off : ℤ) := by exact_mod_cast hRetained
    apply max_le
    · push_cast
      nlinarith
    · push_cast
      nlinarith
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  have hWr : (∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) ≤ off := by exact_mod_cast hWeight
  have hFr : (Fintype.card V : ℝ) ≤ off := by exact_mod_cast hCore
  have hQr : (Q : ℝ) ≤ (K : ℝ) * off := by exact_mod_cast hQ
  have hCr : ((3 + model.core.partition.exceptions.card : ℕ) : ℝ) ≤ 3 * (B : ℝ) + 4 := by
    exact_mod_cast (show 3 + model.core.partition.exceptions.card ≤ 3 * B + 4 by have := model.core.fewExceptions; omega)
  have hGr : (guard : ℝ) ≤ (guardCap : ℝ) := by exact_mod_cast hGuardCap
  have hWeighted : ((3 + model.core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
      (∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) ≤
      (3 * (B : ℝ) + 4) * (C : ℝ) * off :=
    mul_le_mul (mul_le_mul_of_nonneg_right hCr (by positivity)) hWr (by positivity) (by positivity)
  have hHub : (hubCap : ℝ) * Fintype.card V ≤ (hubCap : ℝ) * off := mul_le_mul_of_nonneg_left hFr (by positivity)
  have hGd : 2 * (guard : ℝ) * Fintype.card V ≤ (2 * (guardCap : ℝ)) * off :=
    mul_le_mul (mul_le_mul_of_nonneg_left hGr (by positivity)) hFr (by positivity) (by positivity)
  have hQParts : 70 * (Q : ℝ) + (Q : ℝ) * (3 * (B : ℝ)) ≤ (70 + 3 * (B : ℝ)) * (K : ℝ) * off := by
    have h := mul_le_mul_of_nonneg_left hQr (show 0 ≤ 70 + 3 * (B : ℝ) by positivity)
    nlinarith only [h]
  have hHi' : (hi : ℝ) ≤ (((45 * K + 7) * off : ℕ) : ℝ) := by exact_mod_cast hHi
  have hSpanR : (hi : ℝ) - least ≤ ((reservoirSpanCoefficient B K hubs.card hubCap guardCap * off : ℕ) : ℝ) := by
    change -((70 : ℝ) * Q + (((3 + model.core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
      ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) +
      (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) + 2 * (guard : ℝ) * Fintype.card V) ≤ (least : ℝ) at hLeast
    simp only [reservoirSpanCoefficient]
    dsimp only [C] at hLeast hWeighted
    push_cast at hHi' hLeast hWeighted ⊢
    nlinarith only [hLeast, hQParts, hWeighted, hHub, hGd, hHi']
  exact ⟨hGuard, by exact_mod_cast hSpanR⟩

end Lax902677Proofs.Compact.PreparedReservoirModel

end

/-! ## Reservoir Quota Bridge -/

section

/-! Transport the remaining finite quotas from skeleton vertices back to
the fixed hub indices of the profile. -/

namespace Lax902677Proofs.Compact.MultiHubLabels

open ReservoirCoreSetup.RequestSeed
open scoped BigOperators

variable {V U D : Type*} [DecidableEq V] [DecidableEq U] [Fintype D]
variable {k : ℕ} {lim : Fin k → ℝ} (labels : MultiHubLabels lim)

theorem negativeReservoirHubs_mem (embed : Fin k ↪ V) (v : V) :
    v ∈ negativeReservoirHubs (Finset.univ.map embed) (embed labels.positive) (embed labels.root) ↔
      ∃ j ∈ labels.negativeIndices, embed j = v := by
  constructor
  · intro hv
    obtain ⟨hHub, hNeg⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hHub
    refine ⟨j, (labels.mem_negativeIndices j).mpr ⟨?_, ?_⟩, rfl⟩
    · intro h
      apply hNeg
      exact Finset.mem_insert.mpr (Or.inl (congrArg embed h))
    · intro h
      apply hNeg
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg embed h)))
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hRoot, hPos⟩ := (labels.mem_negativeIndices j).mp hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim (fun he => hRoot (embed.injective he)) (fun he => hPos (embed.injective he))

theorem embedded_negative_quota_perm (embed : Fin k ↪ V) (available : V → Finset U) (chosen : D ↪ U) :
    (remainingHubQuotas available (embeddedHubLabel embed labels.label) chosen (Finset.univ.map embed)
      (embed labels.positive) (embed labels.root)).Perm
    (labels.negativeQuotas (fun j => (unusedAt available chosen (embed j)).card)) := by
  let neg := negativeReservoirHubs (Finset.univ.map embed) (embed labels.positive) (embed labels.root)
  have hPerm : neg.toList.Perm (labels.negativeIndices.toList.map embed) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).map embed.injective)).mpr ?_
    intro v
    simpa only [List.mem_map, Finset.mem_toList] using labels.negativeReservoirHubs_mem embed v
  let f (v : V) := ((embeddedHubLabel embed labels.label v).natAbs, (unusedAt available chosen v).card)
  change (neg.toList.map f).Perm _
  simpa only [List.map_map, Function.comp_def, f, embeddedHubLabel_apply, negativeQuotas] using hPerm.map f

theorem embedded_quota_displacement (embed : Fin k ↪ V) (available : V → Finset U) (chosen : D ↪ U) :
    let quotas := remainingHubQuotas available (embeddedHubLabel embed labels.label) chosen (Finset.univ.map embed)
      (embed labels.positive) (embed labels.root)
    let q (j : Fin k) := (unusedAt available chosen (embed j)).card
    (quotaShifts labels.B (q labels.positive) quotas).sum = ∑ j, labels.label j * (q j : ℤ) := by
  intro quotas q
  have hPerm := labels.embedded_negative_quota_perm embed available chosen
  have hShift := (hPerm.map (fun p : ℕ × ℕ => List.replicate p.2 (-(p.1 : ℤ)))).flatten
  have hSums : (quotaShifts labels.B (q labels.positive) quotas).sum =
      (quotaShifts labels.B (q labels.positive) (labels.negativeQuotas q)).sum := by
    exact (List.Perm.append_left (List.replicate (q labels.positive) (labels.B : ℤ)) hShift).sum_eq
  exact hSums.trans (labels.quota_displacement q)

end Lax902677Proofs.Compact.MultiHubLabels

end

/-! ## Reservoir Profile Stage -/

section

/-! Complete all nonhub work and expose the exact remaining positive
hub quota to the normalized profile argument. -/

namespace Lax902677Proofs.Compact.HubProfile

open ReservoirCoreSetup.RequestSeed PreparedReservoirModel
open scoped BigOperators

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def afterReservoir (labels : MultiHubLabels profile.limit) (i used : ℕ) (j : Fin profile.count) : ℕ :=
  leafNeighbourCount (G i) (profile.hubs i j) - if j = labels.positive then used else 0

structure ReservoirStage (labels : MultiHubLabels profile.limit) (C i : ℕ) where
  used : ℕ
  used_small : used ≤ 2 * (profile.offHubVertices i).card
  used_available : used ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive)
  close :
    let q := profile.afterReservoir labels i used
    let balance := ∑ j, labels.label j * (q j : ℤ)
    0 < balance →
    (labels.B : ℤ) * ((C * (profile.offHubVertices i).card + 1 : ℕ) : ℤ) +
      ((labels.B : ℤ) - 1) * (balance + (labels.B : ℤ)^3) ≤ (labels.B : ℤ) * (q labels.root : ℤ) →
    ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

theorem exists_profile_reservoir_stage (labels : MultiHubLabels profile.limit) (i : ℕ) (hTree : (G i).IsTree)
    (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    {B K : ℕ} (hB : 100 ≤ B) (hK : 0 < K) (hKSize : 2 * (16 * B + 24) * 27 ≤ K)
    (hCandidates : 100 * ((profile.nonhubParents i).card / B) ≤ (profile.reservoirCoreCandidates i).card)
    (hLeaves : ∀ v ∈ profile.reservoirCoreCandidates i, 4 * B ≤ (profile.reservoirCoreLeaves i v).card)
    (hGuards : 2 * (profile.offHubVertices i).card ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive))
    (hScales : let I := (profile.nonhubParents i).card
      4 + 2 * profile.count ≤ I / B ∧ profile.count ≤ I ∧ 3 * B + 70 ≤ I ∧
      10 * labels.B ≤ K * I ∧ 10 * (ordinaryMagnitudeBound profile.count 0 * I) ≤ K * I ∧
      0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ K * I ∧
      12 + 12 * profile.count + 2 * (2 * (K * I) / ceilSquareRoot I + 1 + ceilSquareRoot I) +
        4 * batchCapacity B ≤ I / B) :
    Nonempty (profile.ReservoirStage labels (reservoirSpanCoefficient B K profile.count labels.B labels.B) i) := by
  classical
  let S := skeletonVertices (G i)
  letI : Fintype S := Fintype.ofFinite _
  letI : DecidableRel ((G i).induce S).Adj := Classical.decRel _
  letI : NeZero (n i) := ⟨Nat.ne_of_gt ((Nat.zero_le _).trans_lt (profile.hubs i labels.root).isLt)⟩
  let H := profile.reservoirCoreHubs i hCore
  let e := profile.reservoirHubEmbedding i hCore
  let root := e labels.root
  let positive := e labels.positive
  let hT := skeleton_isTree hTree (hCore labels.root)
  let iso := SimpleGraph.Iso.refl (G := (G i).induce S)
  let I := (profile.nonhubParents i).card
  let Q := K * I
  let M := ceilSquareRoot I
  let shift := embeddedHubLabel e labels.label
  let available := profile.reservoirCoreLeaves i
  change 4 + 2 * profile.count ≤ I / B ∧ profile.count ≤ I ∧ 3 * B + 70 ≤ I ∧
    10 * labels.B ≤ Q ∧ 10 * (ordinaryMagnitudeBound profile.count 0 * I) ≤ Q ∧
    0 < M ∧ M ≤ Q ∧ 12 + 12 * profile.count + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B at hScales
  obtain ⟨hMass, h₁, h₂, hHubBound, hLabelBound, hM, hMQ, hMargin⟩ := hScales
  have hCaps (j : Fin profile.count) : |labels.label j| ≤ (labels.B : ℤ) := by
    by_cases hr : j = labels.root
    · rw [hr, labels.zero, abs_zero]
      positivity
    by_cases hu : j = labels.positive
    · rw [hu, labels.positiveShift, abs_of_nonneg (by positivity)]
    exact abs_le.mpr ⟨(labels.negativeRange j hr hu).1.le, (labels.negativeRange j hr hu).2.le.trans (by positivity)⟩
  have hGuard (j : Fin profile.count) (hj : j ≠ labels.root) : -(labels.B : ℤ) < labels.label j := by
    by_cases he : j = labels.positive
    · rw [he, labels.positiveShift]
      have h := Int.natCast_pos.mpr labels.stepB_pos
      omega
    exact (labels.negativeRange j hj he).1
  obtain ⟨model⟩ := profile.exists_profile_reservoir_model i hTree hCore labels.root labels.label labels.zero
    labels.injective labels.sumAvoids labels.sumDistinct hB labels.stepB_pos hCaps hGuard hCandidates hLeaves
    hMass hHubBound hLabelBound hK hM hMQ hMargin
  have hH : H.card = profile.count := profile.reservoirCoreHubs_card i hCore
  have hRoot : root ∈ H := Finset.mem_map.mpr ⟨labels.root, Finset.mem_univ _, rfl⟩
  have hPos : positive ∈ H := Finset.mem_map.mpr ⟨labels.positive, Finset.mem_univ _, rfl⟩
  have hAway : positive ≠ root := e.injective.ne labels.different
  have hPosVal : shift positive = (labels.B : ℤ) := (embeddedHubLabel_apply e labels.label _).trans labels.positiveShift
  have hZero : shift root = 0 := (embeddedHubLabel_apply e labels.label _).trans labels.zero
  have hI : 0 < I := by have h := Nat.div_le_self I B; omega
  have hQ : 0 < Q := Nat.mul_pos hK hI
  have hUse : 0 < I / B := by omega
  obtain ⟨owner, hOwner⟩ := profile.exists_reservoir_leaf_owner i root
  have hAv (v : S) (w : Fin (n i)) : w ∈ available v ↔ IsLeafAt (G i) w (iso v).val := by
    unfold available
    rw [profile.reservoirCoreLeaves_eq, mem_directLeavesFinset] <;> rfl
  have hOut (v : S) (w : Fin (n i)) (hw : w ∈ available v) : w ∉ S := leaf_outside_skeleton ((hAv _ _).mp hw)
  have hOff : Nat.card ((allHubLeaves available H)ᶜ : Set (Fin (n i))) = (profile.offHubVertices i).card := by
    change ((allHubLeaves available H)ᶜ : Set (Fin (n i))).ncard = _
    exact (congrArg Set.ncard (profile.reservoir_offHub_set i hCore).symm).trans (Set.ncard_coe_finset _)
  have hCoreOff := core_card_le_offHub (hubs := H) iso available hOut
  rw [hOff] at hCoreOff
  have hUseSmall := (reservoir_guard_count_le model hRoot).trans (Nat.mul_le_mul_left 2 hCoreOff)
  have hAvailPos : (available positive).card = leafNeighbourCount (G i) (profile.hubs i labels.positive) :=
    profile.reservoirCoreLeaves_card i positive
  have hUseAvail : guardDemands model ≤ (available positive).card := by rw [hAvailPos]; exact hUseSmall.trans hGuards
  have hHi (v : S) (hv : v ∈ H) : shift v ≤ (labels.B : ℤ) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    change embeddedHubLabel e labels.label (e j) ≤ _
    rw [embeddedHubLabel_apply]
    exact (le_abs_self _).trans (hCaps j)
  obtain ⟨selected, hGuardUsed, hSelectedHub, least, hLeast, old, hInj, hOldSums, hKeep, hBounds, hBalance⟩ :=
    exists_reservoir_integer_labelling model iso hTree.connected hRoot hQ hB hM hMQ (by exact_mod_cast labels.stepB_pos)
      (hH.symm ▸ h₁) h₂ hUse (Nat.mul_le_mul_right I hKSize) rfl (directLeavesFinset (G i))
      (fun v => (profile.reservoirCoreLeaves_eq i v).symm) (fun _ _ hw => mem_directLeavesFinset.mp hw) hAv hOut
      owner hOwner positive hPos (fun _ => hPosVal) labels.B hHi hLeaves hUseAvail
  have hWidth := (reservoir_width_linear model iso hRoot owner hOwner hOut rfl labels.B labels.B le_rfl selected hSelectedHub hLeast).2
  rw [hOff, hH] at hWidth
  let pick : Fin (guardDemands model) ↪ Fin (n i) :=
    ⟨fun j => selected (.inl (.inr (.inr j))),
      fun _ _ hj => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (selected.injective hj)))⟩
  have hGuardRange (w : Fin (n i)) : (w ∈ Set.range selected ∧ owner w ∈ H) ↔ w ∈ Set.range pick :=
    hSelectedHub w
  have hUnused (j : Fin profile.count) :
      (unusedAt available selected (e j)).card = profile.afterReservoir labels i (guardDemands model) j := by
    have hTest : (e j = positive) ↔ j = labels.positive := e.injective.eq_iff
    rw [unused_hub_count available selected positive owner hOwner pick hGuardUsed hGuardRange (e j)
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)]
    simp only [hTest]
    change (profile.reservoirCoreLeaves i (e j)).card - _ = _
    rw [profile.reservoirCoreLeaves_card] <;> rfl
  have hZeroFresh (w : Fin (n i)) (hw : w ∈ available root) : w ∉ Set.range selected := by
    intro h
    obtain ⟨j, hEq⟩ := (hSelectedHub w).mp ⟨h, (hOwner _ _ hw).symm ▸ hRoot⟩
    have ht := hOwner positive _ (hGuardUsed j)
    rw [hEq] at ht
    exact hAway (ht.symm.trans (hOwner root w hw))
  refine ⟨⟨guardDemands model, hUseSmall, by rwa [hAvailPos] at hUseAvail, ?_⟩⟩
  intro q balance hPositive hMargin
  let quotas := remainingHubQuotas available shift selected H positive root
  let actual := fun j => (unusedAt available selected (e j)).card
  have hActual : actual = q := funext hUnused
  have hPerm : quotas.Perm (labels.negativeQuotas q) := by
    rw [← hActual]
    exact labels.embedded_negative_quota_perm e available selected
  have hQSum : (quotaShifts labels.B (actual labels.positive) quotas).sum = balance := by
    have h := labels.embedded_quota_displacement e available selected
    change (quotaShifts labels.B (actual labels.positive) quotas).sum = ∑ j, labels.label j * (actual j : ℤ) at h
    rw [h, hActual]
  have hStrict : 0 < (quotaShifts labels.B (actual labels.positive) quotas).sum := by
    rw [hQSum]
    exact hPositive
  obtain ⟨hQuotas, hCap, hLen⟩ := labels.quotas_bounds q
  have hHoles := reservoir_quota_holes_of_margin labels.stepB_pos quotas
    (fun p hp => hQuotas p (hPerm.mem_iff.mp hp)) (fun p hp => hCap p (hPerm.mem_iff.mp hp))
    (hPerm.length_eq.le.trans hLen) (width := ((reservoirSpanCoefficient B K profile.count labels.B labels.B *
      (profile.offHubVertices i).card + 1 : ℕ) : ℤ)) (zeroQuota := (q labels.root : ℤ))
    hStrict (by rw [hQSum]; exact hMargin)
  have hNeg (v : S) (hv : v ∈ negativeReservoirHubs H positive root) : shift v < 0 := by
    obtain ⟨j, hj, rfl⟩ := (labels.negativeReservoirHubs_mem e v).mp hv
    rw [show shift (e j) = labels.label j from embeddedHubLabel_apply e _ _]
    exact (labels.negativeRange j ((labels.mem_negativeIndices j).mp hj).1 ((labels.mem_negativeIndices j).mp hj).2).2
  apply rainbow_of_remaining_hub_quotas available shift selected iso hTree (Nat.card_fin _) hRoot positive hPos hAway
    labels.stepB_pos hZero hPosVal hNeg owner hOwner hAv hOut hZeroFresh old hInj hOldSums hKeep hBounds hBalance hStrict
  rw [show (leafNeighbours (G i) (iso root).val).ncard = q labels.root from by
    change leafNeighbourCount (G i) (profile.hubs i labels.root) = q labels.root
    simp [q, afterReservoir, labels.different.symm]]
  have hEq : ((unusedAt available selected positive).card) = actual labels.positive := rfl
  rw [hEq]
  rw [Nat.cast_add,Nat.cast_one] at hHoles
  unfold quotas at hHoles
  linarith only [hWidth,hHoles,Int.natCast_nonneg ((Set.range old).ncard)]

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Reservoir One Hub -/

section

/-! Reduce the single-hub reservoir labelling modulo the full order and
complete it with the direct leaves of the zero hub. -/

namespace Lax902677Proofs.Compact.PreparedReservoirModel

open ReservoirCoreSetup ReservoirCoreSetup.RequestSeed

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

include model in
theorem reservoir_single_hub_rainbow (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (hg : g ∈ hubs) (hOnly : ∀ u ∈ hubs, u = g) (hZero : hubLabel g = 0)
    (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hMass : 0 < I / B)
    (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q) {K : ℕ} (hScale : Q = K * I)
    (ambientAvailable : U → Finset U) (hAmbient : ∀ v, ambientAvailable (iso v).val = available v)
    (hGraphLeaves : ∀ u w, w ∈ ambientAvailable u → IsLeafAt T w u)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) {n : ℕ} [NeZero n] (hCard : Nat.card U = n)
    (guardCap : ℕ) (hGuardCap : guard ≤ guardCap)
    (hSpan : reservoirSpanCoefficient B K hubs.card 0 guardCap * Nat.card ((allHubLeaves available hubs)ᶜ : Set U) < n) :
    ∃ full : U → ZMod n, IsRainbowBijection T full := by
  classical
  have hNoGuards : guardDemands model = 0 := by
    rw [guardDemands, single_hub_no_guards model.core model.seed hg hOnly hQ model.antitone, mul_zero]
  have hHubCap (v : V) (hv : v ∈ hubs) : hubLabel v ≤ (0 : ℕ) := by rw [hOnly v hv, hZero]; norm_num
  obtain ⟨chosen, _, hSelectedHub, least, hLeast, label, hInj, hSums, hLabels, hBounds, hBalance⟩ :=
    exists_reservoir_integer_labelling model iso hT hg hQ hB hM hMQ hGuard h₁ h₂ hMass hSize hScale
      ambientAvailable hAmbient hGraphLeaves hAvailable hOutside owner hOwner g hg
      (fun i => ((Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hNoGuards).elim) 0 hHubCap hLeaves (by rw [hNoGuards]; exact Nat.zero_le _)
  let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
  have hExcluded : excluded = leafNeighbours T (iso g).val := by
    apply unusedHubLeaves_eq_single iso chosen hg hOnly hAvailable
    intro d hd
    have hw := hOwner g (chosen d) hd
    obtain ⟨i, _⟩ := (hSelectedHub (chosen d)).mp ⟨⟨d, rfl⟩, hw.symm ▸ hg⟩
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)) hNoGuards
  obtain ⟨hg', hgVal⟩ := hLabels g hg
  let hub : (excludedᶜ : Set U) := ⟨(iso g).val, hg'⟩
  have hZeroLeaves (v : excluded) : IsLeafAt T v.val hub.val := hExcluded.subset v.property
  let hi : ℤ := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
  have ht := (reservoir_width_linear model iso hg owner hOwner hOutside hScale 0 guardCap hGuardCap chosen hSelectedHub hLeast).2
  have hSpan' : hi - least < (n : ℤ) := ht.trans_lt (by exact_mod_cast hSpan)
  exact rainbow_of_reservoir_single_hub hCard excluded hub hZeroLeaves label (hgVal.trans hZero) hInj hSums
    hBounds hSpan' hBalance

end Lax902677Proofs.Compact.PreparedReservoirModel

end

/-! ## Reservoir Envelope -/

section

/-! On a growing skeleton with frequently many heavy parents, the
reservoir construction completes the profile at arbitrarily large indices. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter PreparedReservoirModel ReservoirCoreSetup.RequestSeed
open scoped Topology

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

theorem eventually_reservoir_span_small (hn : Tendsto n atTop atTop) (C : ℕ) :
    ∀ᶠ i in atTop, C * (profile.offHubVertices i).card < n i := by
  have h := (profile.offHub_normalized_zero hn).const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)), hn.eventually_ge_atTop 1] with i hi hn'
  have hn0 : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
  change (C : ℝ) * ((profile.offHubVertices i).card / (n i : ℝ)) < 1 at hi
  rw [← mul_div_assoc] at hi
  have hCut := (div_lt_iff₀ hn0).mp hi
  rw [one_mul] at hCut
  exact_mod_cast hCut

theorem frequently_reservoir_stage (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) (labels : MultiHubLabels profile.limit) :
    ∃ C, ∃ᶠ i in atTop, Nonempty (profile.ReservoirStage labels C i) := by
  classical
  let B := reservoirBlockSize
  obtain ⟨hB, hMany⟩ := profile.frequently_reservoir_core_candidates hHeavy
  obtain ⟨K, I₀, hK, hKSize, hScales⟩ := eventually_reservoir_scales B profile.count labels.B hB
  have hAvailable : ∀ᶠ i in atTop,
      2 * (profile.offHubVertices i).card ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive) :=
    (profile.eventually_offHub_small hn (1 / 2) (by norm_num) labels.positive).mono fun i hi => by
      have he : (2 : ℝ) * (profile.offHubVertices i).card ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive) := by
        linarith
      exact_mod_cast he
  refine ⟨reservoirSpanCoefficient B K profile.count labels.B labels.B,
    ((hMany.and_eventually (profile.eventually_reservoir_nonhub_size hn hGrowing I₀)).and_eventually hAvailable).mono ?_⟩
  rintro i ⟨⟨⟨hCandidates, hLeaves⟩, hCore, hI⟩, hGuards⟩
  exact profile.exists_profile_reservoir_stage labels i (hTree i) hCore hB hK hKSize hCandidates hLeaves hGuards
    (hScales _ hI)

theorem frequently_reservoir_rainbow_multihub (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) (hk : 2 ≤ profile.count) :
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  obtain ⟨labels⟩ := exists_multi_hub_labels profile.limit profile.positive_limit hk
  obtain ⟨C, hStage⟩ := profile.frequently_reservoir_stage hn hTree hGrowing hHeavy labels
  let count (i : ℕ) := if h : Nonempty (profile.ReservoirStage labels C i) then (Classical.choice h).used else 0
  let used (i : ℕ) (j : Fin profile.count) := if j = labels.positive then count i else 0
  have hCount (i : ℕ) : count i ≤ 2 * (profile.offHubVertices i).card ∧
      count i ≤ leafNeighbourCount (G i) (profile.hubs i labels.positive) := by
    unfold count
    split
    · rename_i h
      exact ⟨(Classical.choice h).used_small, (Classical.choice h).used_available⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ 2 * (profile.offHubVertices i).card := .of_forall fun i j => by
    by_cases hj : j = labels.positive <;> simp [used, hj, (hCount i).1]
  have hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (profile.hubs i j) := .of_forall fun i j => by
    by_cases hj : j = labels.positive
    · subst j
      simpa only [used, if_pos rfl] using (hCount i).2
    · simp [used, hj]
  have hBudget := profile.eventual_remaining_rotation_budget hn used labels.label labels.root labels.B labels.stepB_pos
    (C := C) hUsed hAvailable labels.displacement labels.margin
  refine (hStage.and_eventually hBudget).mono fun i ⟨hi, hP, hM⟩ => ?_
  have hCountEq : count i = (Classical.choice hi).used := dif_pos hi
  exact (Classical.choice hi).close (by simpa [afterReservoir, used, hCountEq] using hP)
    (by simpa [afterReservoir, used, hCountEq] using hM)

theorem frequently_reservoir_rainbow_onehub (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) (hk : profile.count = 1) :
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let root : Fin profile.count := ⟨0, profile.count_pos⟩
  have hOnly (j : Fin profile.count) : j = root := Fin.ext (by have h := j.isLt; change j.val = 0; omega)
  let shift : Fin profile.count → ℤ := fun _ => 0
  let B := reservoirBlockSize
  obtain ⟨hB, hMany⟩ := profile.frequently_reservoir_core_candidates hHeavy
  obtain ⟨K, I₀, hK, hKSize, hScales⟩ := eventually_reservoir_scales B profile.count 0 hB
  let C := reservoirSpanCoefficient B K profile.count 0 1
  refine ((hMany.and_eventually (profile.eventually_reservoir_nonhub_size hn hGrowing I₀)).and_eventually
    (profile.eventually_reservoir_span_small hn C)).mono ?_
  rintro i ⟨⟨⟨hCandidates, hLeaves⟩, hCore, hLarge⟩, hSpan⟩
  let S := skeletonVertices (G i)
  letI : Fintype S := Fintype.ofFinite _
  letI : DecidableRel ((G i).induce S).Adj := Classical.decRel _
  letI : NeZero (n i) := ⟨Nat.ne_of_gt ((Nat.zero_le _).trans_lt (profile.hubs i root).isLt)⟩
  let e := profile.reservoirHubEmbedding i hCore
  let g := e root
  let H := profile.reservoirCoreHubs i hCore
  let iso := SimpleGraph.Iso.refl (G := (G i).induce S)
  let I := (profile.nonhubParents i).card
  let Q := K * I
  let M := ceilSquareRoot I
  let available := profile.reservoirCoreLeaves i
  obtain ⟨hMass, h₁, h₂, hCap, hLabelBound, hM, hMQ, hMargin⟩ := hScales I hLarge
  obtain ⟨model⟩ := profile.exists_profile_reservoir_model i (hTree i) hCore root shift rfl
    (fun a b _ => (hOnly a).trans (hOnly b).symm)
    (fun {a b} ha _ _ _ => (ha (hOnly a)).elim) (fun {a b c d} ha _ _ _ _ _ _ => (ha (hOnly a)).elim)
    hB (by decide : 0 < (1 : ℕ)) (by intro j; simp [shift]) (by intro j hj; exact (hj (hOnly j)).elim)
    hCandidates hLeaves hMass hCap hLabelBound hK hM hMQ hMargin
  have hH : H.card = profile.count := profile.reservoirCoreHubs_card i hCore
  have hg : g ∈ H := Finset.mem_map.mpr ⟨root, Finset.mem_univ _, rfl⟩
  have hSingle (v : S) (hv : v ∈ H) : v = g := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact congrArg e (hOnly j)
  have hQ : 0 < Q := Nat.mul_pos hK (by have hD := Nat.div_le_self I B; omega)
  have hUse : 0 < I / B := by omega
  have hAv (v : S) (w : Fin (n i)) : w ∈ available v ↔ IsLeafAt (G i) w (iso v).val := by
    unfold available
    rw [profile.reservoirCoreLeaves_eq, mem_directLeavesFinset] <;> rfl
  have hOut (v : S) (w : Fin (n i)) (hw : w ∈ available v) : w ∉ S := leaf_outside_skeleton ((hAv _ _).mp hw)
  have hOff : Nat.card ((allHubLeaves available H)ᶜ : Set (Fin (n i))) = (profile.offHubVertices i).card := by
    change ((allHubLeaves available H)ᶜ : Set (Fin (n i))).ncard = _
    exact (congrArg Set.ncard (profile.reservoir_offHub_set i hCore).symm).trans (Set.ncard_coe_finset _)
  obtain ⟨owner, hOwner⟩ := profile.exists_reservoir_leaf_owner i g
  exact reservoir_single_hub_rainbow model iso (hTree i).connected hg hSingle (embeddedHubLabel_apply e shift root)
    hQ hB hM hMQ (by decide) (hH.symm ▸ h₁) h₂ hUse (Nat.mul_le_mul_right I hKSize) rfl
    (directLeavesFinset (G i)) (fun v => (profile.reservoirCoreLeaves_eq i v).symm)
    (fun _ _ hw => mem_directLeavesFinset.mp hw) hAv hOut owner hOwner hLeaves (Nat.card_fin _) 1 le_rfl
    (by rw [hOff, hH]; exact hSpan)

theorem frequently_reservoir_rainbow (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hHeavy : ¬profile.SmallHeavy) :
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  by_cases hk : profile.count = 1
  · exact profile.frequently_reservoir_rainbow_onehub hn hTree hGrowing hHeavy hk
  · exact profile.frequently_reservoir_rainbow_multihub hn hTree hGrowing hHeavy (by have := profile.count_pos; omega)

end Lax902677Proofs.Compact.HubProfile

end
