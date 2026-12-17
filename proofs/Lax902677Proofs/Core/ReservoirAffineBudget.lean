import Lax902677Proofs.Core.CoreForms
import Lax902677Proofs.Core.LayoutBudget
import Lax902677Proofs.Core.LeafRoutes
import Lax902677Proofs.Core.ReservoirCoreRoutes
import Lax902677Proofs.Core.ReservoirRouteNetwork
import Lax902677Proofs.TreeCounts
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! ## Layout Sites -/

section

/-! Once the affine valuation is injective, the occupied sites and all
return interiors form one duplicate-free numerical inventory. -/

namespace Lax902677Proofs.Compact

variable {Batch Req Old : Type*} [DecidableEq Batch] [Fintype Batch]

theorem layout_sites_nodup {digit : Batch → ℤ} (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (values : Batch → ℤ) (hVal : Function.Injective (fun s => (layoutForm old paths s).eval values))
    (oldKeys : List Old) (requestKeys : List Req) (hOldKeys : oldKeys.Nodup) (hRequests : requestKeys.Nodup) :
    (oldKeys.map (fun i => ((old i).form digit).eval values) ++
      requestKeys.flatMap (fun r => ((paths r).leafRoute values).interior)).Nodup := by
  classical
  let positions : List Interior := [.last, .middle, .first]
  let ends := requestKeys.flatMap (fun r => positions.map (fun i => (r, i)))
  have hPositions : positions.Nodup := by decide
  have hEnds : ends.Nodup := by
    change (List.product requestKeys positions).Nodup
    exact hRequests.product hPositions
  let pointValues := fun s => (layoutForm old paths s).eval values
  let sites := (oldKeys.map Sum.inl : List (Old ⊕ (Req × Interior))) ++ ends.map Sum.inr
  have hSites : sites.Nodup := by
    refine List.nodup_append.mpr ⟨hOldKeys.map Sum.inl_injective, hEnds.map Sum.inr_injective, ?_⟩
    intro a ha b hb he
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
    cases he
  have hEqual : sites.map pointValues = oldKeys.map (fun i => ((old i).form digit).eval values) ++
      requestKeys.flatMap (fun r => ((paths r).leafRoute values).interior) := by
    simp only [sites, List.map_append, List.map_map, pointValues, Function.comp_def, layoutForm, Sum.elim_inl, Sum.elim_inr]
    congr 1
    simp only [ends, List.map_flatMap]
    apply congrArg (fun f => requestKeys.flatMap f)
    funext r
    rfl
  exact hEqual ▸ hSites.map hVal

end Lax902677Proofs.Compact

end

/-! ## Reservoir Affine Layout -/

section

/-! Establish the syntactic hypotheses of the affine test for the actual
reservoir return paths. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem auxiliary_path_constant_data {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (a : PathIndex core seed)
    (j : AuxIndex core seed) (hOwn : pathOwner core seed a = .inr j) :
    (paths.path a.1 a.2).start.constant = auxEndpoint core seed guard j false ∧
    (paths.path a.1 a.2).finish.constant = auxEndpoint core seed guard j true := by
  have h := preparedPath_auxiliaryEndpoints core seed layout paths a j hOwn (fun _ => 0)
  simpa [AffineForm.eval, auxEndpoint, blockAt] using h

theorem prepared_paths_forms_injective {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) :
    Function.Injective (layoutForm (actualEarlier core seed layout guard) (fun a : PathIndex core seed => paths.path a.1 a.2)) := by
  classical
  let old := actualEarlier core seed layout guard
  let path (a : PathIndex core seed) := paths.path a.1 a.2
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hOld := actualEarlier_valid_injective core seed layout hg hQ hGuard hShifts
  have hDigits := layout.allocation.batchDigit_bounds (m := 12 * (I / B)) hM hMQ
    (fun i _ => actualRequestShift_le core seed hg hQ i)
  obtain ⟨start, hStart⟩ := exists_actual_endpoints core seed layout hg hGuard hShifts paths false
  obtain ⟨finish, hFinish⟩ := exists_actual_endpoints core seed layout hg hGuard hShifts paths true
  have hStartInj : Function.Injective (fun a => (path a).start) :=
    keyed_layout_forms_injective hQi (fun b => (hDigits b).1) old hOld.1 hOld.2 _ start hStart
  have hFinishInj : Function.Injective (fun a => (path a).finish) :=
    keyed_layout_forms_injective hQi (fun b => (hDigits b).1) old hOld.1 hOld.2 _ finish hFinish
  have hConst (a : PathIndex core seed) (v : {w : V // w ≠ g}) (hv : pathOwner core seed a = .inl v)
      (hc : (path a).start.coeff = 0) :
      v.val ∉ core.providers ∧ (path a).start.constant = core.fixed.label v.val -
        (if v.val ∈ core.exceptionalVertices then (Q : ℤ) else 0) ∧
      (path a).finish.constant = core.fixed.label v.val + core.fixed.label (O.parent v) := by
    simpa only [decide_eq_true_eq] using constant_actual_core_endpoints core layout v (decide (v.val ∈ core.exceptionalVertices))
      (pathOwner_child core seed hg a v hv).2.1 (path a) (preparedPath_coreEndpoints core seed layout paths a v hv) hc
  have hSizes (a : PathIndex core seed) (hc : (path a).start.coeff = 0) :
      (|(path a).start.constant| ≤ 2 * (Q : ℤ) ∨ (path a).start.constant ≤ -40 * (Q : ℤ)) ∧
      (|(path a).finish.constant| ≤ 2 * (Q : ℤ) ∨ (path a).finish.constant ≤ -40 * (Q : ℤ)) := by
    cases h : pathOwner core seed a with
    | inl v =>
      obtain ⟨hv, hs, hf⟩ := hConst a v h hc
      have hx := abs_le.mp (fixedLabel_abs_le core v.val hv)
      have hp := abs_le.mp (fixedLabel_abs_le core (O.parent v) (pathOwner_child core seed hg a v h).2.1)
      rw [hs, hf]
      refine ⟨Or.inl (abs_le.mpr ?_), Or.inl (abs_le.mpr (by omega))⟩
      split <;> omega
    | inr j =>
      obtain ⟨hs, hf⟩ := auxiliary_path_constant_data core seed layout paths a j h
      have hx := ((auxiliaryEndpoint_inventory core seed hGuard hShifts false).2 j).2.2
      have hy := ((auxiliaryEndpoint_inventory core seed hGuard hShifts true).2 j).2.2
      refine ⟨Or.inr ?_, Or.inr ?_⟩
      · change (paths.path a.1 a.2).start.constant ≤ _; rw [hs]; omega
      · change (paths.path a.1 a.2).finish.constant ≤ _; rw [hf]; omega
  have hUnitCore (k : ActualOldKey core seed guard) {b : Batch core layout} {s n : ℤ} {t : Bool}
      (hk : old k = .provider b s t n) (hs : s = 1 ∨ s = -1) :
      ∃ k' : CoreSites G g, k = .inl k' :=
    core.unit_slope_graphEarlier_from_core _ _ _ (placement core layout)
      (fun _ hv => ProviderTags.fromSlots_sign_unit _ hv) (fun _ hv => (Finset.mem_filter.mp hv).2) k hk hs
  have hProtect (a : PathIndex core seed) (k : ActualOldKey core seed guard) (b : Batch core layout)
      (s : ℤ) (t : Bool) (n : ℤ) (hk : old k = .provider b s t n) (hs : s = 1 ∨ s = -1)
      (hc : (path a).start.coeff = 0) :
      (b = (path a).first → (path a).start.constant ≠ n) ∧ (b = (path a).second → (path a).finish.constant ≠ n) := by
    have hn : |10 * n| ≤ (Q : ℤ) := by
      have ht := hOld.2 k
      change (old k).valid Q at ht
      rw [hk] at ht
      exact ht.2
    cases h : pathOwner core seed a with
    | inr j =>
      obtain ⟨hx, hy⟩ := auxiliary_path_constant_data core seed layout paths a j h
      have hx' := ((auxiliaryEndpoint_inventory core seed hGuard hShifts false).2 j).2.2
      have hy' := ((auxiliaryEndpoint_inventory core seed hGuard hShifts true).2 j).2.2
      change (b = (path a).first → (paths.path a.1 a.2).start.constant ≠ n) ∧
        (b = (path a).second → (paths.path a.1 a.2).finish.constant ≠ n)
      rw [hx, hy]
      exact ⟨fun _ => walk_endpoint_avoids_neighbour hQi (by omega) hn,
        fun _ => walk_endpoint_avoids_neighbour hQi (by omega) hn⟩
    | inl v =>
      obtain ⟨hv, hx, hy⟩ := hConst a v h hc
      obtain ⟨k', rfl⟩ := hUnitCore k hk hs
      obtain ⟨_, hP, hAway⟩ := pathOwner_child core seed hg a v h
      have hCore : coreEarlierSite core.providers (placement core layout) core.fixed.label k'.val = .provider b s t n := hk
      rw [hx, hy]
      refine ⟨?_, fun _ => core_earlier_colour_protection core hg _ v hv hP hAway k' hCore⟩
      intro hb
      by_cases he : v.val ∈ core.exceptionalVertices
      · simp only [he, ite_true]
        have hNotHigh : v.val ≠ core.high := fun hh => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
          he (Finset.mem_insert.mpr (Or.inl hh))
        exact exceptional_start_avoids_neighbour hQi (core.fixedSmall _ hv hNotHigh) hn
      · simp only [he, ite_false, sub_zero]
        apply core_earlier_child_protection core hg (placement core layout) v hv k' hCore
        intro w hw hAdj
        have hRole := pathOwner_has_role core seed a
        rw [h] at hRole
        have hStart := (requests core seed)[a.1.val].startVertices_mem Subtype.val core.exceptionalVertices
          (CoreReturnRequest.childAt_mem hRole) he
        rw [hb]
        change (placement core layout).batch w ≠ (paths.path a.1 a.2).first
        rw [paths.firstBatch]
        simpa [placement, ProviderTags.fromSlots, hw] using
          vertexSlots_excludes_start core layout ⟨a.1, Finset.mem_univ _⟩ true hStart ⟨w, hw⟩ (Or.inr hAdj)
  exact layoutForm_injective hQi hDigits old path hOld.1 hOld.2 hStartInj hFinishInj
    (fun r hc => (hSizes r hc).1) (fun r hc => (hSizes r hc).2)
    (fun r k b s t n hk hs hb hc => (hProtect r k b s t n hk hs hc).1 hb)
    (fun r k b s t n hk hs hb hc => (hProtect r k b s t n hk hs hc).2 hb)

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Footprint Keys -/

section

/-! Enumerate the earlier site keys used by the reservoir footprint. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout RankedAffine

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable def baseFootprintKeys (_core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank) :
    List (CoreSites G g) :=
  let k (v : V) : CoreSites G g := ⟨.inl v, mem_key_left.mpr (Finset.mem_univ v)⟩
  (k g :: O.rootChildren.map (k ∘ Subtype.val) ++ O.otherChildren.map (k ∘ Subtype.val)) ++
    O.otherChildren.attach.map (fun d => ⟨.inr (O.edgeFromChild d.val), mem_key_right.mpr
      (O.child_in_rankedEdges ((Finset.mem_filter.mp (Finset.mem_toList.mp d.property)).2))⟩)

noncomputable def walkFootprintKeys (guard : ℤ) :
    List (ExtraSite (routedExceptional core seed) (routedDoubled core seed) (Fin (earlierWalk core seed guard).length)) :=
  List.ofFn ExtraSite.walk

noncomputable def correctionFootprintKeys (guard : ℤ) (v : routedChildren core seed) :
    List (ExtraSite (routedExceptional core seed) (routedDoubled core seed) (Fin (earlierWalk core seed guard).length)) :=
  if hp : v.val.val ∈ core.providers then
    let k : routedDoubled core seed := ⟨v.val, Finset.mem_filter.mpr ⟨v.property, hp⟩⟩
    [.provider k true, .provider k false]
  else if he : v.val.val ∈ core.exceptionalVertices then
    [.exception ⟨v.val, Finset.mem_filter.mpr ⟨v.property, he⟩⟩]
  else []

noncomputable def earlierFootprintKeys (guard : ℤ) : List (ActualOldKey core seed guard) :=
  (baseFootprintKeys core).map Sum.inl ++ ((walkFootprintKeys core seed guard ++
    (routedChildren core seed).attach.toList.flatMap (correctionFootprintKeys core seed guard)).map Sum.inr)

theorem baseFootprint_values [Nonempty (Batch core layout)] (hg : g ∈ hubs) (guard : ℤ)
    (values : Batch core layout → ℤ) (hZero : integerLabel core layout values g = 0) :
    let label := integerLabel core layout values
    let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
    ((baseFootprintKeys core).map (eval ∘ Sum.inl)) =
      0 :: (O.rootChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (label ∘ Subtype.val) ++
        O.otherChildren.map (O.childColour label))) := by
  intro label eval
  have hKey (k : CoreSites G g) : eval (.inl k) = keyValue label k.val := by
    change ((core.graphEarlier _ _ _ (placement core layout) (.inl k)).form layout.allocation.batchDigit).eval values = _
    rw [graphEarlier_core_eval core hg, ← integerLabel_eq_coreLabel core layout values]
  have hEdge (d : {w : {v : V // v ≠ g} // w ∈ O.otherChildren}) :
      edgeSum label (O.edgeFromChild d.val).val = O.childColour label d.val := rfl
  change label g = 0 at hZero
  unfold baseFootprintKeys
  simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def, hKey, keyValue, Sum.elim_inl,
    Sum.elim_inr, hZero, List.cons_append, List.append_assoc, hEdge, List.attach_map_val]

theorem walkFootprint_values [Nonempty (Batch core layout)] (guard : ℤ) (values : Batch core layout → ℤ) :
    let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
    (walkFootprintKeys core seed guard).map (eval ∘ Sum.inr) = earlierWalk core seed guard := by
  intro eval
  let walk := earlierWalk core seed guard
  have he (i : Fin walk.length) : eval (.inr (.walk i)) = walk[i.val] := by
    change ((EarlierSite.constant walk[i.val]).form layout.allocation.batchDigit).eval values = _
    simp [EarlierSite.form, AffineForm.eval]
  simp only [walkFootprintKeys, List.map_ofFn, Function.comp_def, he]
  exact List.ofFn_getElem

theorem correctionFootprint_values [Nonempty (Batch core layout)] (hg : g ∈ hubs) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (v : routedChildren core seed) :
    let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
    let p := coreReturnPath core seed layout paths v
    (correctionFootprintKeys core seed guard v).map (eval ∘ Sum.inr) =
      if v.val.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
      else if v.val.val ∈ core.exceptionalVertices then [p.start.eval values] else [] := by
  classical
  intro eval p
  let walk := earlierWalk core seed guard
  obtain ⟨hP, hAway⟩ := parent_fixed core seed hg (List.mem_toFinset.mp v.property)
  let domain : EndpointDomain core (routedExceptional core seed) (routedDoubled core seed) :=
    ⟨v.val, hAway, fun he => Finset.mem_filter.mpr ⟨v.property, he⟩, fun hp => Finset.mem_filter.mpr ⟨v.property, hp⟩⟩
  have hForms := core_child_endpoint_forms core layout v.val (decide (v.val.val ∈ core.exceptionalVertices)) hP p
    (preparedPath_coreEndpoints core seed layout paths (coreReturnIndex core seed v) v.val (coreReturnIndex_owner core seed v))
  have hKey (finish : Bool) : eval (coreEndpointKey core walk domain finish) =
      (if finish then p.finish else p.start).eval values := by
    change ((core.graphEarlier _ _ walk (placement core layout) (coreEndpointKey core walk domain finish)).form
      layout.allocation.batchDigit).eval values = _
    rw [coreEndpointKey_agrees core layout walk domain hP finish]
    cases finish
    · exact congrArg (fun f => f.eval values) hForms.1.symm
    · exact congrArg (fun f => f.eval values) hForms.2.symm
  by_cases hp : v.val.val ∈ core.providers
  · rw [correctionFootprintKeys, dif_pos hp, if_pos hp]
    have hTrue := hKey true
    have hFalse := hKey false
    rw [coreEndpointKey, dif_pos hp] at hTrue hFalse
    simp only [List.map_cons, List.map_nil, Function.comp_apply]
    rw [hTrue, hFalse]
    rfl
  · rw [correctionFootprintKeys, dif_neg hp, if_neg hp]
    by_cases he : v.val.val ∈ core.exceptionalVertices
    · rw [dif_pos he, if_pos he]
      have hFalse := hKey false
      simp only [coreEndpointKey, domain, dif_neg hp, Bool.false_eq_true, ite_false, dif_pos he] at hFalse
      exact congrArg (fun z => [z]) hFalse
    · rw [dif_neg he, if_neg he]
      rfl

private def correctionChild {exceptional doubled : Finset {v : V // v ≠ g}} {Walk : Type*} :
    ExtraSite exceptional doubled Walk → Option {v : V // v ≠ g}
  | .exception v => some v.val
  | .provider v _ => some v.val
  | .walk _ => none

theorem earlierFootprintKeys_nodup [Nonempty (Batch core layout)] (hg : g ∈ hubs) (guard : ℤ)
    (values : Batch core layout → ℤ)
    (hVal : Function.Injective (fun k => ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values)) :
    (earlierFootprintKeys core seed guard).Nodup := by
  classical
  let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
  have hCore := actualEarlier_core_labelled core seed layout hg guard values hVal
  have hBase : (baseFootprintKeys core).Nodup := by
    apply List.Nodup.of_map (eval ∘ Sum.inl)
    rw [baseFootprint_values core seed layout hg guard values hCore.1]
    exact hCore.2.2.2.2.2.2
  have hCorrection (v : routedChildren core seed) : (correctionFootprintKeys core seed guard v).Nodup ∧
      ∀ k ∈ correctionFootprintKeys core seed guard v, correctionChild k = some v.val := by
    unfold correctionFootprintKeys
    split
    · constructor
      · simp [ExtraSite.provider.injEq]
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> rfl
    · split
      · exact ⟨by simp, by intro k hk; cases List.mem_singleton.mp hk; rfl⟩
      · simp
  have hExtras : ((routedChildren core seed).attach.toList.flatMap (correctionFootprintKeys core seed guard)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => (hCorrection v).1, ?_⟩
    apply (Finset.nodup_toList _).imp
    intro v w hvw
    apply List.disjoint_left.mpr
    intro k hv hw
    exact hvw (Subtype.ext (Option.some.inj (((hCorrection v).2 k hv).symm.trans ((hCorrection w).2 k hw))))
  have hWalk : (walkFootprintKeys core seed guard).Nodup := List.nodup_ofFn_ofInjective (fun _ _ h => ExtraSite.walk.inj h)
  have hBoth : (walkFootprintKeys core seed guard ++ (routedChildren core seed).attach.toList.flatMap
      (correctionFootprintKeys core seed guard)).Nodup := by
    refine List.nodup_append.mpr ⟨hWalk, hExtras, ?_⟩
    intro k hk l hl he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    obtain ⟨v, _, hl⟩ := List.mem_flatMap.mp hl
    have hv := (hCorrection v).2 l hl
    rw [← he] at hv
    cases hv
  refine List.nodup_append.mpr ⟨hBase.map Sum.inl_injective, hBoth.map Sum.inr_injective, ?_⟩
  intro a ha b hb he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hb
  cases he

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Footprint -/

section

/-! Compare the network's actual label/colour footprint to the affine site
table, including every extension, physical walk site and return interior. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout RankedAffine

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]

theorem reservoir_footprint_nodup (hg : g ∈ hubs) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (hVal : Function.Injective (fun s =>
      (layoutForm (actualEarlier core seed layout guard) (fun a : PathIndex core seed => paths.path a.1 a.2) s).eval values))
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let label := integerLabel core layout values
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    (W :: 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++
      (O.otherChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (O.childColour label) ++ routes.flatMap LeafRoute.interior)))).Nodup := by
  classical
  intro label routes W
  let earlier := actualEarlier core seed layout guard
  let eval (k : ActualOldKey core seed guard) := ((earlier k).form layout.allocation.batchDigit).eval values
  let requests := (Finset.univ : Finset (RequestIndex core seed)).toList
  let path (a : PathIndex core seed) := paths.path a.1 a.2
  let pathKeys := List.product requests [true, false]
  let pure := pathKeys.flatMap (fun a => ((path a).leafRoute values).interior)
  let vs := (routedChildren core seed).attach.toList
  let base := 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (label ∘ Subtype.val) ++
    O.otherChildren.map (O.childColour label)))
  let walk := reservoirWalkSites Q guard (unmatchedShifts core seed)
  let aux := (List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)).flatMap LeafRoute.interior
  let pureCore := vs.flatMap (fun v => ((coreReturnPath core seed layout paths v).leafRoute values).interior)
  let extra (v : routedChildren core seed) : List ℤ :=
    let p := coreReturnPath core seed layout paths v
    if v.val.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
    else if v.val.val ∈ core.exceptionalVertices then [p.start.eval values] else []
  have hOld : Function.Injective eval := hVal.comp Sum.inl_injective
  have hCore := actualEarlier_core_labelled core seed layout hg guard values hOld
  have hPathKeys : pathKeys.Nodup := (Finset.nodup_toList _).product (by decide)
  have hNo := layout_sites_nodup earlier path values hVal (earlierFootprintKeys core seed guard) pathKeys
    (earlierFootprintKeys_nodup core seed layout hg guard values hOld) hPathKeys
  have hBase := baseFootprint_values core seed layout hg guard values hCore.1
  have hWalk := walkFootprint_values core seed layout guard values
  have hExtra := correctionFootprint_values core seed layout hg paths values
  have hSites : (earlierFootprintKeys core seed guard).map eval = base ++ (W :: walk) ++ vs.flatMap extra := by
    have hExtras : ((vs.flatMap (correctionFootprintKeys core seed guard)).map (eval ∘ Sum.inr)) = vs.flatMap extra := by
      rw [List.map_flatMap]
      exact List.flatMap_congr (fun v _ => hExtra v)
    change (List.map eval (List.map Sum.inl (baseFootprintKeys core) ++
      List.map Sum.inr (walkFootprintKeys core seed guard ++ vs.flatMap (correctionFootprintKeys core seed guard)))) = _
    rw [List.map_append, List.map_map, List.map_map, List.map_append, hExtras]
    change (baseFootprintKeys core).map (eval ∘ Sum.inl) = base at hBase
    change (walkFootprintKeys core seed guard).map (eval ∘ Sum.inr) = W :: walk at hWalk
    rw [hBase, hWalk, List.append_assoc]
  have hPure : (pureCore ++ aux).Perm pure := by
    have h := (prepared_routes_partition core seed layout paths values hg).flatMap_right LeafRoute.interior
    simpa only [pureCore, aux, pure, pathKeys, path, requests, vs, List.product, List.flatMap_append,
      List.flatMap_map, List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h
  have hAux : (reservoirWalkReturn Q guard (unmatchedShifts core seed) inside).interior.Perm (walk ++ aux) :=
    (reservoir_walk_prepared_inventory core seed layout paths values inside hInside).1
  have hCoreReturns : ((O.otherChildren.map (routeByChild core seed layout paths values)).flatMap LeafRoute.interior).Perm
      (pureCore ++ vs.flatMap extra) := by
    have hActive : (vs.flatMap (fun v => (routeByChild core seed layout paths values v.val).interior)).Perm
        (pureCore ++ vs.flatMap extra) := by
      refine (List.Perm.flatMap_left vs (fun v _ => (routeByChild_prepared core seed layout paths values v).2.2.1)).trans ?_
      exact (List.flatMap_append_perm vs _ _).symm
    have hAttach : (vs.map Subtype.val).Perm (routedChildren core seed).toList := by
      refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
      intro v
      simp only [vs, Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
      exact ⟨fun ⟨w, hw⟩ => hw ▸ w.property, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    have hEmpty : (((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values)).flatMap
        LeafRoute.interior = [] := by
      rw [List.flatMap_map]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp hz
      obtain ⟨m, hm, hvm⟩ := List.mem_flatMap.mp hv
      simp [routeByChild, immediate_child_not_routed core seed hg m hm hvm, LeafRoute.direct] at he
    have hPart := (core_return_coverage core seed layout paths values hg).symm.flatMap_right LeafRoute.interior
    rw [List.flatMap_append, hEmpty, List.append_nil] at hPart
    have hFirst := hAttach.symm.flatMap_right (fun v => (routeByChild core seed layout paths values v).interior)
    simp only [List.flatMap_map] at hFirst hPart ⊢
    exact hPart.trans (hFirst.trans hActive)
  have hFull : (routes.flatMap LeafRoute.interior).Perm ((walk ++ aux) ++ (pureCore ++ vs.flatMap extra)) :=
    hAux.append hCoreReturns
  change ((earlierFootprintKeys core seed guard).map eval ++ pure).Nodup at hNo
  rw [hSites] at hNo
  suffices h : ([W] ++ base ++ routes.flatMap LeafRoute.interior).Perm (base ++ (W :: walk) ++ vs.flatMap extra ++ pure) by
    simpa only [base, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using h.nodup_iff.mpr hNo
  refine (((hFull.append_left base).append_left [W])).trans ?_
  refine List.Perm.trans ?_ (hPure.append_left (base ++ (W :: walk) ++ vs.flatMap extra))
  apply Multiset.coe_eq_coe.mp
  rw [show W :: walk = [W] ++ walk from rfl]
  simp only [← Multiset.coe_add]
  ac_rfl

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Core Support -/

section

/-! One batch variable can occur on at most four provider labels and in the
edge colours incident to those providers. -/

namespace Lax902677Proofs.Compact

open RankedAffine
open scoped BigOperators

variable {V Batch : Type*} [Fintype V] [DecidableEq V] [Fintype Batch] [DecidableEq Batch]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj]

private theorem support_provider_batch {digit : Batch → ℤ} {b x : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : x ∈ ((EarlierSite.provider b s t n).form digit).support) : x = b := by
  by_contra hNe
  exact ((AffineForm.mem_support _ _).mp h) (by simp [EarlierSite.form, providerForm, singleAxis, hNe])

theorem coreEarlierSite_support_card (providers used : Finset V) (g : V) (tag : ProviderTags V Batch)
    (digit : Batch → ℤ) (old : V → ℤ) {B : ℕ} (b : Batch)
    (hFour : (providers.filter (fun v => tag.batch v = b)).card ≤ 4)
    (hDegree : ∀ v ∈ providers, G.degree v ≤ B) :
    ((keys (used ∪ providers) (rankedEdges G g (used ∪ providers))).filter
      (fun k => b ∈ ((coreEarlierSite providers tag old k).form digit).support)).card ≤ 4 * (B + 1) := by
  classical
  let active := providers.filter (fun v => tag.batch v = b)
  let incident (v : V) := (Finset.univ : Finset G.edgeSet).filter (fun e => v ∈ e.val)
  let edges := active.biUnion incident
  let sites := (keys (used ∪ providers) (rankedEdges G g (used ∪ providers))).filter
    (fun k => b ∈ ((coreEarlierSite providers tag old k).form digit).support)
  have hSub : sites ⊆ active.disjSum edges := by
    intro k hk
    have hs := (Finset.mem_filter.mp hk).2
    rcases k with v | e
    · by_cases hp : v ∈ providers
      · have hh : b ∈ ((tag.site v 0).form digit).support := by simpa [coreEarlierSite, hp] using hs
        have hb : b = tag.batch v := support_provider_batch hh
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, hb.symm⟩)
      · simp [coreEarlierSite, hp, EarlierSite.form, AffineForm.mem_support] at hs
    · let x := e.val.out.1
      let y := e.val.out.2
      have hi (v : V) (hp : v ∈ providers) (hb : b = tag.batch v) (he : v ∈ e.val) :
          e ∈ edges := Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨hp, hb.symm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      by_cases hx : x ∈ providers
      · have hsite : b ∈ ((tag.site x (old y)).form digit).support := by
          simpa [coreEarlierSite, show e.val.out.1 ∈ providers from hx] using hs
        have hb : b = tag.batch x := support_provider_batch hsite
        exact Finset.inr_mem_disjSum.mpr (hi x hx hb (Sym2.out_fst_mem e.val))
      · by_cases hy : y ∈ providers
        · have hsite : b ∈ ((tag.site y (old x)).form digit).support := by
            simpa [coreEarlierSite, show e.val.out.1 ∉ providers from hx,
              show e.val.out.2 ∈ providers from hy] using hs
          have hb : b = tag.batch y := support_provider_batch hsite
          exact Finset.inr_mem_disjSum.mpr (hi y hy hb (Sym2.out_snd_mem e.val))
        · simp [coreEarlierSite, EarlierSite.form, AffineForm.mem_support,
            show e.val.out.1 ∉ providers from hx, show e.val.out.2 ∉ providers from hy] at hs
  have hIncident (v : V) : (incident v).card ≤ G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree]
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro e he
      exact SimpleGraph.mem_incidenceFinset.mpr (G.edge_mem_incidenceSet_iff.mpr (Finset.mem_filter.mp he).2)
    · exact Subtype.val_injective.injOn
  have hEdges : edges.card ≤ active.card * B := calc
    _ ≤ ∑ v ∈ active, (incident v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ active, B := Finset.sum_le_sum (fun v hv => (hIncident v).trans
      (hDegree v (Finset.mem_filter.mp hv).1))
    _ = _ := by simp
  calc
    sites.card ≤ (active.disjSum edges).card := Finset.card_le_card hSub
    _ = active.card + edges.card := Finset.card_disjSum _ _
    _ ≤ active.card + active.card * B := Nat.add_le_add_left hEdges _
    _ = active.card * (B + 1) := by ring
    _ ≤ 4 * (B + 1) := Nat.mul_le_mul_right _ hFour

end Lax902677Proofs.Compact

end

/-! ## Reservoir Affine Budget -/

section

/-! Bound the number of actual sites and the occurrences of each batch
variable in the reservoir layout. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout RankedAffine
open scoped Classical

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem core_vertex_count (rank : {v : V // v ∉ hubs} ≃ Rank I) : Fintype.card V = I + hubs.card := by
  classical
  let used := (Finset.univ : Finset V) \ hubs
  have hCount : used.card = I := by
    let e : used ≃ Rank I := (Equiv.subtypeEquivRight (p := fun v => v ∈ used) (q := fun v => v ∉ hubs)
      (fun _ => by simp [used])).trans rank
    simpa [Fintype.card_coe, Rank, Nat.card_Icc] using Fintype.card_congr e
  rw [show Fintype.card V = (Finset.univ : Finset V).card from Finset.card_univ.symm]
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hubs)
  change used.card + hubs.card = (Finset.univ : Finset V).card at h
  omega

theorem reservoirLayoutCard_le {guard : ℤ} (hg : g ∈ hubs) (hB : 100 ≤ B)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) :
    Fintype.card (ActualOldKey core seed guard ⊕ (PathIndex core seed × Interior)) ≤ 27 * I := by
  classical
  let k := hubs.card
  have hVertices := core_vertex_count rank
  have hLength := O.otherChildren_length_add_one
  have hReq : (requests core seed).length ≤ I + k := by
    have h := (request_inventory core seed hg).2.2
    omega
  have hAway : (unmatched core seed).length ≤ I + k := by
    refine le_trans ?_ hReq
    simp only [requests, CoreReturnRequest.gather, List.length_append, List.length_map]
    omega
  have hCore : Fintype.card (CoreSites G g) ≤ 2 * (I + k) := by
    have hEdge := (tree_edge_count hTree)
    change Nat.card G.edgeSet + 1 = Nat.card V at hEdge
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hEdge
    have hSub : (keys Finset.univ (rankedEdges G g Finset.univ)).card ≤ Fintype.card (V ⊕ G.edgeSet) :=
      Finset.card_le_univ _
    rw [Fintype.card_sum] at hSub
    rw [Fintype.card_coe]
    exact hSub.trans (by omega)
  have hExc : (routedExceptional core seed).card ≤ 3 * B := by
    refine (Finset.card_le_card_of_injOn Subtype.val (fun v hv => (Finset.mem_filter.mp hv).2) Subtype.val_injective.injOn).trans ?_
    exact exceptionalParents_card Finset.univ core.providers O.totalParent (by omega : 0 < B) core.providerCount.le
  have hDouble : 2 * (routedDoubled core seed).card ≤ 2 * (I + k) := by
    have hSub : (routedDoubled core seed).card ≤ (routedChildren core seed).card := Finset.card_filter_le _ _
    have h := (request_inventory core seed hg).2.1.length_eq
    have hn := List.toFinset_card_le ((requests core seed).flatMap CoreReturnRequest.coreChildren)
    change (routedChildren core seed).card ≤ _ at hn
    simp only [List.length_append] at h
    omega
  have hWalk : (earlierWalk core seed guard).length ≤ 70 + 3 * (I + k) :=
    (reservoirWalkSites_length_le Q guard (unmatchedShifts core seed)).trans
      (by simpa only [unmatchedShifts, List.length_map] using Nat.add_le_add_left (Nat.mul_le_mul_left 3 hAway) 70)
  have hAll := reservoir_layout_total_bound h₁ h₂ hCore hExc hDouble hWalk hReq
  have hExtra := Fintype.card_congr (ExtraSite.equiv (routedExceptional core seed) (routedDoubled core seed)
    (Fin (earlierWalk core seed guard).length))
  have hInterior : Fintype.card Interior = 3 := by decide
  change Fintype.card ((CoreSites G g ⊕ ExtraSite (routedExceptional core seed) (routedDoubled core seed)
    (Fin (earlierWalk core seed guard).length)) ⊕ ((Fin (requests core seed).length × Bool) × Interior)) ≤ _
  simp only [Fintype.card_sum, Fintype.card_prod, hExtra, Fintype.card_coe, Fintype.card_bool,
    Fintype.card_fin, hInterior]
  rw [Fintype.card_coe] at hAll
  omega

set_option maxHeartbeats 600000 in
theorem graphEarlierSupport_le {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (guard : ℤ) (b : Batch core layout) :
    ((Finset.univ : Finset (ActualOldKey core seed guard)).filter (fun k =>
      b ∈ ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).support)).card ≤ 4 * (B + 1) + 8 := by
  classical
  let tag := placement core layout
  let digit := layout.allocation.batchDigit (m := 12 * (I / B))
  let ex := routedExceptional core seed
  let ds := routedDoubled core seed
  let walk := earlierWalk core seed guard
  let A := Finset.univ.filter (fun k : CoreSites G g => b ∈ ((coreEarlierSite core.providers tag core.fixed.label k.val).form digit).support)
  let T := restrictedProviderTags ds tag
  let E := Finset.univ.filter (fun k : ExtraSite ex ds (Fin walk.length) => b ∈ ((extraEarlierForm (Q : ℤ)
    (fun v : ex => core.fixed.label v.val.val) T (fun v : ds => core.fixed.label (O.parent v.val)) (fun i => walk[i.val]) k).form digit).support)
  have hSub : (Finset.univ.filter (fun k : ActualOldKey core seed guard =>
      b ∈ ((actualEarlier core seed layout guard k).form digit).support)) ⊆ A.disjSum E := by
    intro k hk
    cases k with
    | inl k => exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    | inr k => exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
  have hFour := ProviderTags.fromSlots_at_most_four (vertexSlots core layout) b
  have hA : A.card ≤ 4 * (B + 1) := by
    have hBudget := coreEarlierSite_support_card (G := G) core.providers Finset.univ g tag digit core.fixed.label b hFour
      (fun v hv => (core.marked v (Finset.mem_insert_of_mem hv)).2.2)
    rw [Finset.union_eq_left.mpr (Finset.subset_univ core.providers)] at hBudget
    have hInject : A.card ≤ ((keys Finset.univ (rankedEdges G g Finset.univ)).filter
        (fun k => b ∈ ((coreEarlierSite core.providers tag core.fixed.label k).form digit).support)).card :=
      Finset.card_le_card_of_injOn Subtype.val (fun k hk => Finset.mem_filter.mpr ⟨k.property, (Finset.mem_filter.mp hk).2⟩)
        Subtype.val_injective.injOn
    apply hInject.trans
    convert hBudget using 1
    congr 2 <;> exact Subsingleton.elim _ _
  have hE : E.card ≤ 8 := by
    have hd := extraEarlier_support Q (fun v : ex => core.fixed.label v.val.val) T
      (fun v : ds => core.fixed.label (O.parent v.val)) (fun i : Fin walk.length => walk[i.val]) digit b
    have hCount : ((Finset.univ : Finset ds).filter (fun x => T.batch x = b)).card ≤
        (core.providers.filter (fun x => tag.batch x = b)).card := by
      apply Finset.card_le_card_of_injOn (fun v : ds => v.val.val)
      · intro v hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp v.property).2, (Finset.mem_filter.mp hv).2⟩
      · exact (Subtype.val_injective.comp Subtype.val_injective).injOn
    have hDs : ((Finset.univ : Finset ds).filter (fun x => T.batch x = b)).card ≤ 4 := hCount.trans hFour
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hDs)
    convert hd using 1 <;> congr 1 <;> ext z <;> simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl
  exact (Finset.card_le_card hSub).trans (by rw [Finset.card_disjSum]; exact Nat.add_le_add hA hE)

theorem graphStartSupport_le {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) {guard : ℤ} (paths : PreparedPaths core seed layout guard (-50 * Q)) (b : Batch core layout) :
    ((Finset.univ : Finset (PathIndex core seed)).filter
      (fun a : PathIndex core seed => b ∈ (paths.path a.1 a.2).start.support)).card ≤ 4 := by
  classical
  let active := (Finset.univ : Finset (PathIndex core seed)).filter (fun a => b ∈ (paths.path a.1 a.2).start.support)
  have hEntry (a : active) : ∃ v : {w : V // w ≠ g}, pathOwner core seed a.val = .inl v ∧
      v.val ∈ core.providers ∧ (placement core layout).batch v.val = b := by
    have hs := (AffineForm.mem_support _ _).mp (Finset.mem_filter.mp a.property).2
    cases h : pathOwner core seed a.val with
    | inr j =>
      have ha := preparedPath_auxiliaryEndpoints core seed layout paths a.val j h
      have hEq : (paths.path a.val.1 a.val.2).start = ⟨0, auxEndpoint core seed guard j false⟩ := by
        apply AffineForm.eq_of_eval_eq
        intro values
        simpa [AffineForm.eval, auxEndpoint, blockAt] using (ha values).1
      exact (hs (by rw [hEq]; rfl)).elim
    | inl v =>
      have hv := pathOwner_child core seed hg a.val v h
      have he := (core_child_endpoint_forms core layout v (decide (v.val ∈ core.exceptionalVertices)) hv.2.1 _
        (preparedPath_coreEndpoints core seed layout paths a.val v h)).1
      rw [he, earlierCoreEndpoint] at hs
      by_cases hp : v.val ∈ core.providers
      · refine ⟨v, rfl, hp, ?_⟩
        by_contra hNe
        have hBatch : b ≠ (vertexSlots core layout ⟨v.val, hp⟩).1.1 := fun he => hNe (by
          simpa [placement, ProviderTags.fromSlots, hp] using he.symm)
        exact hs (by rw [dif_pos hp]; simp [EarlierSite.form, providerForm, singleAxis, hBatch])
      · exact (hs (by rw [dif_neg hp]; rfl)).elim
  choose v hv using hEntry
  let tag := placement core layout
  have hInj : Function.Injective (fun a : active => (v a).val) := by
    intro a c he
    have hChild : v a = v c := Subtype.ext he
    exact Subtype.ext (pathOwner_injective core seed hg ((hv a).1.trans ((congrArg Sum.inl hChild).trans (hv c).1.symm)))
  let into (a : active) : (core.providers.filter (fun v => tag.batch v = b)) :=
    ⟨(v a).val, Finset.mem_filter.mpr (hv a).2⟩
  have h := Fintype.card_le_of_injective into (fun a c he => hInj
    (congrArg (fun z : core.providers.filter (fun v => tag.batch v = b) => z.val) he))
  simp only [Fintype.card_coe] at h
  exact h.trans (ProviderTags.fromSlots_at_most_four _ _)

theorem reservoirLayoutSupport_le {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hB : 100 ≤ B) {guard : ℤ} (paths : PreparedPaths core seed layout guard (-50 * Q))
    (b : Batch core layout) :
    ((Finset.univ : Finset (ActualOldKey core seed guard ⊕ (PathIndex core seed × Interior))).filter
      (fun s => b ∈ (layoutForm (actualEarlier core seed layout guard) (fun a : PathIndex core seed => paths.path a.1 a.2) s).support)).card
      ≤ 16 * B + 24 := by
  classical
  let path (a : PathIndex core seed) := paths.path a.1 a.2
  have hBudget := layoutSupport_card_le (actualEarlier core seed layout guard) path b
  have hOld := graphEarlierSupport_le core seed layout guard b
  have hStart := graphStartSupport_le core seed layout hg paths b
  have hBatchSide (side : Bool) : ((Finset.univ : Finset (PathIndex core seed)).filter
      (fun a => layout.allocation.batchFor ⟨a.1, Finset.mem_univ _⟩ side = b)).card ≤ 2 * B := by
    have h := layout.allocation.batchFor_return_load b side hB
    refine (Finset.card_le_card_of_injOn (fun (a : PathIndex core seed) => (⟨a.1, Finset.mem_univ _⟩, a.2))
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩) ?_).trans h
    intro a _ c _ he
    exact Prod.ext (congrArg (fun (s : ↥(Finset.univ : Finset (RequestIndex core seed)) × Bool) => s.1.val) he)
      (congrArg (fun (s : ↥(Finset.univ : Finset (RequestIndex core seed)) × Bool) => s.2) he)
  have hFirst : ((Finset.univ : Finset (PathIndex core seed)).filter (fun a => (path a).first = b)).card ≤ 2 * B := by
    simpa only [path, paths.firstBatch] using hBatchSide true
  have hSecond : ((Finset.univ : Finset (PathIndex core seed)).filter (fun a => (path a).second = b)).card ≤ 2 * B := by
    simpa only [path, paths.secondBatch] using hBatchSide false
  dsimp only at hBudget
  have hS : ((Finset.univ : Finset (PathIndex core seed)).filter (fun r => b ∈ (path r).start.support)).card ≤ 4 := hStart
  have hs := Nat.add_le_add hOld (Nat.mul_le_mul_left 3
    (Nat.add_le_add (Nat.add_le_add hS hFirst) hSecond))
  have hMid := hs.trans (show 4 * (B + 1) + 8 + 3 * (4 + 2*B + 2*B) ≤ 16 * B + 24 by omega)
  have hFinal := hBudget.trans (c := 16 * B + 24) (by
    convert hMid using 1 <;> congr 7 <;> exact Subsingleton.elim _ _)
  convert hFinal using 1 <;> congr 4 <;> exact Subsingleton.elim _ _

theorem choose_prepared_reservoir_values {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) :
    ∃ values : Batch core layout → ℤ, (∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) ∧
      Function.Injective (fun s => (layoutForm (actualEarlier core seed layout guard)
        (fun a : PathIndex core seed => paths.path a.1 a.2) s).eval values) := by
  refine choose_layout_values (show 0 < (Q : ℤ) by exact_mod_cast hQ) _ _
    (prepared_paths_forms_injective core seed layout hg hQ hM hMQ hGuard hShifts paths) (fun b => ?_)
  rw [Int.toNat_natCast]
  have hSites := reservoirLayoutCard_le core seed (guard := guard) hg hB h₁ h₂
  have hSupport := reservoirLayoutSupport_le core seed layout hg hB paths b
  have hEstimate := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hSupport) hSites
  rw [← Nat.mul_assoc] at hEstimate
  apply Nat.lt_succ_of_le
  convert hEstimate.trans hSize using 1
  congr 4 <;> exact Subsingleton.elim _ _

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
