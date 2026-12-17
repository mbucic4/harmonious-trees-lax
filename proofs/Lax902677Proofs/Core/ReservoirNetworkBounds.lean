import Lax902677Proofs.Core.ReservoirCoreRoutes
import Lax902677Proofs.Core.ReservoirRouteNetwork

/-! ## Reservoir Site Bounds -/

section

/-! The auxiliary least label lies strictly below the core and every
new return site. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem preparedPath_interiors_bounded {M : ℕ} (layout : RequestLayout core seed M)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) (a : PathIndex core seed) :
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    let p := paths.path a.1 a.2
    p.start.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) ∧
    p.finish.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) ∧
      ∀ x ∈ (p.leafRoute values).interior, x ∈ Set.Icc (W + 2 * Q) (45 * Q) := by
  classical
  intro W p
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hLeast : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts core seed) hShifts
  have hShift (i : RequestIndex core seed) : core.actualRequestShifts (requests core seed) i ≤ 2 * Q :=
    actualRequestShift_le core seed hg hQ i
  have hDigit : -(4 * (Q : ℤ)) ≤ layout.allocation.batchDigit p.second ∧
      layout.allocation.batchDigit p.second ≤ -(3 * (Q : ℤ)) := by
    change -(4 * (Q : ℤ)) ≤ layout.allocation.batchDigit (paths.path a.1 a.2).second ∧ _
    rw [paths.secondBatch, layout.allocation.batchFor_eq_digit]
    have h := digit_bounds hM hMQ (hShift a.1)
    exact ⟨h.2.2.1, h.2.2.2.le⟩
  suffices he : p.start.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) ∧
      p.finish.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) by
    refine ⟨he.1, he.2, ?_⟩
    intro x hx
    exact p.interior_in_reservoir_interval values hQi hValues hDigit he.1 he.2 x (by simpa [TwoDigitPath.leafRoute] using hx)
  cases hOwn : pathOwner core seed a with
  | inl v =>
    have hP := (pathOwner_child core seed hg a v hOwn).2.1
    let x := integerLabel core layout values v.val
    let z := integerLabel core layout values (O.parent v)
    have hx := abs_le.mp (integerLabel_abs_le core layout values hM hMQ (fun i _ => hShift i) hValues v.val)
    change -(13 * (Q : ℤ)) ≤ x ∧ x ≤ 13 * Q at hx
    have hz : -(Q : ℤ) ≤ z ∧ z ≤ Q := by
      rw [show z = core.fixed.label (O.parent v) from by simp [z, integerLabel, hP]]
      exact abs_le.mp (fixedLabel_abs_le core _ hP)
    have h := preparedPath_coreEndpoints core seed layout paths a v hOwn values
    have h₁ : p.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if v.val ∈ core.exceptionalVertices then Q else 0) :=
      by simpa [p, x] using h.1
    have h₂ : p.finish.eval values = (if v.val ∈ core.providers then x + z + x else x + z) := h.2
    rw [h₁, h₂]
    simp only [Set.mem_Icc]
    by_cases hv : v.val ∈ core.providers
    · simp only [hv, ite_true]
      omega
    · by_cases he : v.val ∈ core.exceptionalVertices <;> simp [hv, he] <;> omega
  | inr j =>
    have h := preparedPath_auxiliaryEndpoints core seed layout paths a j hOwn values
    have hStart := (auxiliaryEndpoint_inventory core seed hGuard hShifts false).2 j
    have hFinish := (auxiliaryEndpoint_inventory core seed hGuard hShifts true).2 j
    change p.start.eval values = auxEndpoint core seed guard j false ∧
      p.finish.eval values = auxEndpoint core seed guard j true at h
    rw [h.1, h.2]
    exact ⟨⟨hStart.2.1, by have hp := hStart.2.2; omega⟩, ⟨hFinish.2.1, by have hp := hFinish.2.2; omega⟩⟩

theorem actualEarlier_bounded {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (values : Batch core layout → ℤ) (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    (k : ActualOldKey core seed guard) :
    ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values ∈
      Set.Icc (reservoirWalkLeast Q guard (unmatchedShifts core seed)) (45 * (Q : ℤ)) := by
  classical
  let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
  let label := integerLabel core layout values
  let digit := layout.allocation.batchDigit (m := 12 * (I / B))
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hW : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts core seed) hShifts
  have hShift (i) (_ : i ∈ (Finset.univ : Finset (RequestIndex core seed))) := actualRequestShift_le core seed hg hQ i
  have hAbs (v : V) : -(13 * (Q : ℤ)) ≤ label v ∧ label v ≤ 13 * Q :=
    abs_le.mp (integerLabel_abs_le core layout values hM hMQ hShift hValues v)
  cases k with
  | inl k =>
    rw [actualEarlier, graphEarlier_core_eval core hg, ← integerLabel_eq_coreLabel core layout values]
    rcases k with ⟨(v | e), hk⟩
    · change label v ∈ Set.Icc W (45 * (Q : ℤ))
      exact ⟨by have h := (hAbs v).1; omega, by have h := (hAbs v).2; omega⟩
    · change edgeSum label e.val ∈ Set.Icc W (45 * (Q : ℤ))
      have hL := hAbs e.val.out.1
      have hR := hAbs e.val.out.2
      rw [← RankedAffine.pair_eq_out e, edgeSum_mk]
      simp only [Set.mem_Icc]
      omega
  | inr k =>
    cases k with
    | exception v =>
      rw [actualEarlier, earlier_exceptional_value]
      have he := (Finset.mem_filter.mp v.property).2
      have hp : v.val.val ∉ core.providers := fun hp => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
        he (Finset.mem_insert_of_mem hp)
      have h := abs_le.mp (fixedLabel_abs_le core v.val.val hp)
      simp only [EarlierSite.form, AffineForm.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Set.mem_Icc]
      omega
    | provider v finish =>
      let x := v.val.val
      have hx : x ∈ core.providers := (Finset.mem_filter.mp v.property).2
      have hP := (parent_fixed core seed hg (List.mem_toFinset.mp (Finset.mem_filter.mp v.property).1)).1
      have hParent := abs_le.mp (fixedLabel_abs_le core (O.parent v.val) hP)
      have hLabel := hAbs x
      rw [actualEarlier, earlier_doubled_value]
      have hx' : v.val.val ∈ core.providers := hx
      simp only [placement, ProviderTags.fromSlots, dif_pos hx']
      let pos := vertexSlots core layout ⟨x, hx⟩
      let sign : ℤ := if pos.2 then -1 else 1
      let mag := values pos.1.1 - if pos.1.2 then digit pos.1.1 else 0
      have hX : label x = sign * mag := by simp only [label, integerLabel, dif_pos hx]; rfl
      change (providerForm digit pos.1.1 (2 * sign) pos.1.2
        (if finish then core.fixed.label (O.parent v.val) else 0)).eval values ∈ Set.Icc W (45 * (Q : ℤ))
      rw [providerForm_eval, mul_assoc, show sign * (values pos.1.1 - if pos.1.2 then digit pos.1.1 else 0) = label x from hX.symm]
      cases finish <;> simp only [Bool.false_eq_true, ite_false, ite_true, Set.mem_Icc] <;> omega
    | walk i =>
      let walk := earlierWalk core seed guard
      change ((EarlierSite.constant walk[i.val]).form digit).eval values ∈ Set.Icc W (45 * (Q : ℤ))
      simp only [EarlierSite.form, AffineForm.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rcases List.mem_cons.mp (List.getElem_mem (l := walk) i.isLt) with h | h
      · rw [h]
        exact ⟨le_rfl, by omega⟩
      · obtain ⟨hLow, hHigh⟩ := (reservoirWalkSites_distinct hQi hGuard (unmatchedShifts core seed) hShifts).2 _ h
        refine ⟨hLow.le, ?_⟩
        rcases hHigh with hNeg | ⟨j, _, _, hNeg⟩
        · exact hNeg.trans (by omega)
        · rw [hNeg]
          exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg j)) hQi.le).trans (by omega)

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Network Bounds -/

section

/-! Verify the integer interval for the full route footprint, with the
physical walk's last site giving the least label. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

theorem reservoir_network_bounds (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q)
    {guard : ℤ} (hGuard : 0 < guard) (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let label := integerLabel core layout values
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    let footprint := W :: 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++
      (O.otherChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (O.childColour label) ++ routes.flatMap LeafRoute.interior)))
    ∀ x ∈ footprint, x ∈ Set.Icc W (45 * (Q : ℤ)) := by
  classical
  intro label routes W footprint x hx
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hW : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts core seed) hShifts
  have hShift (i) (_ : i ∈ (Finset.univ : Finset (RequestIndex core seed))) := actualRequestShift_le core seed hg hQ i
  have hAbs (v : V) : -(13 * (Q : ℤ)) ≤ label v ∧ label v ≤ 13 * Q :=
    abs_le.mp (integerLabel_abs_le core layout values hM hMQ hShift hValues v)
  have hLabel (v : V) : label v ∈ Set.Icc W (45 * (Q : ℤ)) := by
    have h := hAbs v
    exact ⟨by omega, by omega⟩
  have hPure (a : PathIndex core seed) := preparedPath_interiors_bounded core seed layout hg hQ hM hMQ hGuard hShifts paths values hValues a
  have hPureInterior (a : PathIndex core seed) (y : ℤ) (hy : y ∈ ((paths.path a.1 a.2).leafRoute values).interior) :
      y ∈ Set.Icc W (45 * (Q : ℤ)) := by
    obtain ⟨hyL, hyU⟩ := (hPure a).2.2 y hy
    exact ⟨by omega, hyU⟩
  simp only [footprint, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | h | h | h | h
  · exact ⟨le_rfl, by omega⟩
  · exact ⟨by omega, by omega⟩
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact hLabel v.val
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact hLabel v.val
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    have hV := hAbs v.val
    have hP := hAbs (O.parent v)
    change label v.val + label (O.parent v) ∈ Set.Icc W _
    exact ⟨by omega, by omega⟩
  · let walk := reservoirWalkReturn Q guard (unmatchedShifts core seed) inside
    change x ∈ walk.interior ++ (O.otherChildren.map (routeByChild core seed layout paths values)).flatMap LeafRoute.interior at h
    rcases List.mem_append.mp h with hWalk | hCore
    · have hp := (reservoir_walk_prepared_inventory core seed layout paths values inside hInside).1
      rcases List.mem_append.mp (hp.mem_iff.mp hWalk) with hPhysical | hReturn
      · obtain ⟨hxLow, hxUp⟩ := (reservoirWalkSites_distinct hQi hGuard (unmatchedShifts core seed) hShifts).2 _ hPhysical
        refine ⟨hxLow.le, ?_⟩
        rcases hxUp with hxNeg | ⟨n, _, _, hn⟩
        · omega
        · rw [hn]
          exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg n)) hQi.le).trans (by omega)
      · obtain ⟨r, hr, hxIn⟩ := List.mem_flatMap.mp hReturn
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
        exact hPureInterior (auxiliaryRequest core seed j, false) x hxIn
    · rw [List.flatMap_map] at hCore
      obtain ⟨v, _, hxIn⟩ := List.mem_flatMap.mp hCore
      by_cases hv : v ∈ routedChildren core seed
      · let rv : routedChildren core seed := ⟨v, hv⟩
        let a := coreReturnIndex core seed rv
        let p := paths.path a.1 a.2
        have hInv := (routeByChild_prepared core seed layout paths values rv).2.2.1
        rcases List.mem_append.mp (hInv.mem_iff.mp hxIn) with hReturn | hExtra
        · exact hPureInterior a x hReturn
        · have hEnd : p.finish.eval values ∈ Set.Icc W (45 * (Q : ℤ)) :=
            ⟨by have h := (hPure a).2.1.1; unfold p; omega, by have h := (hPure a).2.1.2; unfold p; omega⟩
          have hStart : p.start.eval values ∈ Set.Icc W (45 * (Q : ℤ)) :=
            ⟨by have h := (hPure a).1.1; unfold p; omega, by have h := (hPure a).1.2; unfold p; omega⟩
          change x ∈ (if v.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
              else if v.val ∈ core.exceptionalVertices then [p.start.eval values] else []) at hExtra
          split at hExtra
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hExtra
            rcases hExtra with rfl | rfl
            · exact hEnd
            · exact hStart
          · split at hExtra
            · simp only [List.mem_singleton] at hExtra
              exact hExtra.symm ▸ hStart
            · simp at hExtra
      · simp [routeByChild, hv, LeafRoute.direct] at hxIn

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
