import Lax902677Proofs.Core.ReservoirResidualInventory

/-! ## Reservoir Correction Demands -/

section

/-! Identify the two opposite extension shifts of every doubled provider
child with the two actual provider leaf demands. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)

noncomputable def doubledProvider : (routedDoubled core seed) ↪ core.providers :=
  ⟨fun v => ⟨v.val.val, (Finset.mem_filter.mp v.property).2⟩,
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : core.providers => v.val) h))⟩

noncomputable def extendedProviders : Finset core.providers :=
  (routedDoubled core seed).attach.map (doubledProvider core seed)

noncomputable def extendedProviderEquiv : routedDoubled core seed ≃ extendedProviders core seed := by
  let toProvider (v : routedDoubled core seed) : extendedProviders core seed :=
    ⟨doubledProvider core seed v, Finset.mem_map.mpr ⟨v, Finset.mem_attach _ _, rfl⟩⟩
  refine Equiv.ofBijective toProvider ⟨fun _ _ h => (doubledProvider core seed).injective (congrArg (fun w : extendedProviders core seed => w.val) h), ?_⟩
  intro w
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp w.property
  exact ⟨v, Subtype.ext hv⟩

@[simp] theorem extendedProviderEquiv_value (v : routedDoubled core seed) :
    (extendedProviderEquiv core seed v).val.val = v.val.val := rfl

noncomputable def correctionKeys : List (ProviderOpposite.Demand (extendedProviders core seed)) :=
  (routedDoubled core seed).attach.toList.flatMap
    (fun v => [(extendedProviderEquiv core seed v, false), (extendedProviderEquiv core seed v, true)])

theorem correctionKeys_exact : (correctionKeys core seed).Nodup ∧ ∀ d, d ∈ correctionKeys core seed := by
  let e := extendedProviderEquiv core seed
  refine ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro v _
    simp
  · apply (Finset.nodup_toList (routedDoubled core seed).attach).imp
    intro v w hn
    apply List.disjoint_left.mpr
    intro x hx hy
    have hFirst : x.1 = e v := by
      have h : x = (e v, false) ∨ x = (e v, true) := by simpa using hx
      exact h.elim (congrArg Prod.fst) (congrArg Prod.fst)
    have hSecond : x.1 = e w := by
      have h : x = (e w, false) ∨ x = (e w, true) := by simpa using hy
      exact h.elim (congrArg Prod.fst) (congrArg Prod.fst)
    exact hn (e.injective (hFirst.symm.trans hSecond))
  · rintro ⟨v, s⟩
    obtain ⟨j, rfl⟩ := e.surjective v
    refine List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩
    cases s <;> simp [e]

theorem correctionKeys_shifts {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (values : Batch core layout → ℤ) :
    let label := integerLabel core layout values
    let parent := ProviderOpposite.extensionParent (vertexSlots core layout) (extendedProviders core seed)
    (correctionKeys core seed).map (fun d => label (parent d).val) =
      ((routedDoubled core seed).attach.toList.flatMap (fun v => [label v.val.val, -label v.val.val])) := by
  intro label parent
  change (((routedDoubled core seed).attach.toList.flatMap
    (fun v => [(extendedProviderEquiv core seed v, false), (extendedProviderEquiv core seed v, true)])).map
    (fun d => label (parent d).val)) = _
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro v _
  let p := extendedProviderEquiv core seed v
  have hOpp : label (ProviderOpposite.opposite (vertexSlots core layout) p.val).val = -label p.val.val := by
    have h := integerLabel_eq_coreLabel core layout values
    change integerLabel core layout values _ = -integerLabel core layout values _
    rw [h]
    exact ProviderOpposite.opposite_label _ _ _ _ _
  change [label p.val.val, label (ProviderOpposite.opposite (vertexSlots core layout) p.val).val] =
    [label v.val.val, -label v.val.val]
  simpa only [hOpp, p, extendedProviderEquiv_value]

private theorem attach_values_perm {A : Type*} [DecidableEq A] (s : Finset A) :
    (s.attach.toList.map Subtype.val).Perm s.toList := by
  refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
  intro x
  simp only [Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
  exact ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

private theorem flatMap_filter_perm {A C : Type*} [DecidableEq A] (s : Finset A) (p : A → Prop) [DecidablePred p]
    (f : A → List C) :
    (s.toList.flatMap (fun x => if p x then f x else [])).Perm ((s.filter p).toList.flatMap f) := by
  have hFilter (xs : List A) : xs.flatMap (fun x => if p x then f x else []) = (xs.filter (fun x => decide (p x))).flatMap f := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : p x <;> simp [h, ih]
  rw [hFilter]
  apply List.Perm.flatMap_right
  refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr ?_
  intro x
  simp

theorem reservoir_correction_shift_inventory {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (values : Batch core layout → ℤ) :
    let label := integerLabel core layout values
    let parent := ProviderOpposite.extensionParent (vertexSlots core layout) (extendedProviders core seed)
    ((routedChildren core seed).attach.toList.flatMap (fun v => childCorrections core label v.val)).Perm
      ((correctionKeys core seed).map (fun d => label (parent d).val) ++ List.replicate (routedExceptional core seed).card (Q : ℤ)) := by
  classical
  intro label parent
  let c := routedChildren core seed
  let d := routedDoubled core seed
  let e := routedExceptional core seed
  let provider (v : {w : V // w ≠ g}) := if v.val ∈ core.providers then [label v.val, -label v.val] else []
  let exception (v : {w : V // w ≠ g}) := if v.val ∈ core.exceptionalVertices then [(Q : ℤ)] else []
  have hEach (v : {w : V // w ≠ g}) : childCorrections core label v = provider v ++ exception v := by
    by_cases h : v.val ∈ core.providers
    · have hn : v.val ∉ core.exceptionalVertices := fun he => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
        he (Finset.mem_insert_of_mem h)
      simp [childCorrections, provider, exception, h, hn]
    · simp [childCorrections, provider, exception, h]
  have hC := (attach_values_perm c).flatMap_right (childCorrections core label)
  rw [List.flatMap_map] at hC
  refine hC.trans ?_
  rw [show childCorrections core label = fun v => provider v ++ exception v from funext hEach]
  refine (List.flatMap_append_perm c.toList provider exception).symm.trans ?_
  have hD := flatMap_filter_perm c (fun v => v.val ∈ core.providers) (fun v => [label v.val, -label v.val])
  have hE := flatMap_filter_perm c (fun v => v.val ∈ core.exceptionalVertices) (fun _ => [(Q : ℤ)])
  refine (hD.append hE).trans ?_
  have hD' := ((attach_values_perm d).flatMap_right (fun v => [label v.val, -label v.val])).symm
  rw [List.flatMap_map] at hD'
  have hD'' := correctionKeys_shifts core seed layout values
  change _ = d.attach.toList.flatMap (fun v => [label v.val.val, -label v.val.val]) at hD''
  have hE'' : e.toList.flatMap (fun _ => [(Q : ℤ)]) = List.replicate e.card (Q : ℤ) := by
    rw [← Finset.length_toList]
    generalize e.toList = xs
    induction xs with
    | nil => rfl
    | cons v vs ih => simp [ih, List.replicate_succ]
  simpa only [d, e, routedDoubled, routedExceptional, hE''] using (hD'.trans (.of_eq hD''.symm)).append (.of_eq hE'')

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Demand Ledger -/

section

/-! Enumerate every actual reservoir leaf demand, and verify its parent
label against the combined shifts of the route network. -/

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

def joinKeys {A C : Type*} (xs : List A) (ys : List C) : List (A ⊕ C) :=
  xs.map Sum.inl ++ ys.map Sum.inr

private theorem joinKeys_exact {A C : Type*} {xs : List A} {ys : List C}
    (hx : xs.Nodup ∧ ∀ a, a ∈ xs) (hy : ys.Nodup ∧ ∀ c, c ∈ ys) :
    (joinKeys xs ys).Nodup ∧ ∀ d, d ∈ joinKeys xs ys := by
  refine ⟨List.nodup_append.mpr ⟨hx.1.map Sum.inl_injective, hy.1.map Sum.inr_injective, ?_⟩, ?_⟩
  · intro a ha b hb he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    cases he
  · rintro (a | c)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hx.2 a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hy.2 c))

noncomputable def reservoirDemandKeys (nGuards : ℕ) :
    List (RouteDemands core seed (extendedProviders core seed) (routedExceptional core seed).card nGuards) :=
  joinKeys (joinKeys
    (joinKeys ((allocatedRequests core seed).flatMap ProviderAllocation.requestLeafDemands) (correctionKeys core seed))
    (joinKeys (List.finRange (70 + (routedExceptional core seed).card)) (List.finRange nGuards)))
    (Finset.univ : Finset (directLeavesSet core seed)).toList

theorem reservoirDemandKeys_exact (nGuards : ℕ) :
    (reservoirDemandKeys core seed nGuards).Nodup ∧ ∀ d, d ∈ reservoirDemandKeys core seed nGuards := by
  have ha := allocatedRequests_exact core seed
  exact joinKeys_exact (joinKeys_exact
    (joinKeys_exact (ProviderAllocation.all_requestLeafDemands _ ha.1 ha.2) (correctionKeys_exact core seed))
    (joinKeys_exact ⟨List.nodup_finRange _, List.mem_finRange⟩ ⟨List.nodup_finRange _, List.mem_finRange⟩))
    ⟨Finset.nodup_toList _, fun d => Finset.mem_toList.mpr (Finset.mem_univ d)⟩

theorem reservoirDemandKeys_values [Nonempty (Batch core layout)] (hg : g ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) (guardParent : V)
    (values : Batch core layout → ℤ) (guard : ℤ) (nGuards : ℕ)
    (hGuardLabel : ∀ _ : Fin nGuards, integerLabel core layout values guardParent = guard) :
    let label := integerLabel core layout values
    let parent := routeDemandParent core seed layout (extendedProviders core seed) guardParent owner
      (nSpecial := (routedExceptional core seed).card) (nGuards := nGuards)
    let digit := ((allocatedRequests core seed).flatMap ProviderAllocation.requestLeafDemands).map
      (fun d => label (layout.allocation.batchLeafParent (vertexSlots core layout) d).val)
    let extra := (routedChildren core seed).attach.toList.flatMap (fun v => childCorrections core label v.val)
    let qShifts := List.replicate 70 (Q : ℤ)
    let guardShifts := List.replicate nGuards guard
    let direct := ((matched core seed).flatMap MatchedChildren.directLeaves).map (label ∘ owner)
    ((reservoirDemandKeys core seed nGuards).map (label ∘ parent)).Perm (digit ++ extra ++ qShifts ++ guardShifts ++ direct) := by
  classical
  intro label parent digit extra qShifts guardShifts direct
  let extParent := ProviderOpposite.extensionParent (vertexSlots core layout) (extendedProviders core seed)
  let extShifts := (correctionKeys core seed).map (fun d => label (extParent d).val)
  have hHigh : label core.high = (Q : ℤ) := by simp [label, integerLabel, core.highNotProvider, core.highValue]
  have hFixed : (List.finRange (70 + (routedExceptional core seed).card)).map (fun _ => label core.high) =
      qShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ) := by
    rw [hHigh, ← List.replicate_add]
    have mapConst (l : List (Fin (70 + (routedExceptional core seed).card))) :
        l.map (fun _ => (Q : ℤ)) = List.replicate l.length (Q : ℤ) := by
      induction l with
      | nil => rfl
      | cons v l ih => simp [ih, List.replicate_succ]
    rw [mapConst, List.length_finRange]
  have hGuard : (List.finRange nGuards).map (fun _ => label guardParent) = guardShifts := by
    calc
      _ = (List.finRange nGuards).map (fun _ => guard) := List.map_congr_left (fun i _ => hGuardLabel i)
      _ = _ := by
        have mapConst (l : List (Fin nGuards)) : l.map (fun _ => guard) = List.replicate l.length guard := by
          induction l with
          | nil => rfl
          | cons v l ih => simp [ih, List.replicate_succ]
        rw [mapConst, List.length_finRange]
  have hDirect : (((Finset.univ : Finset (directLeavesSet core seed)).toList).map (label ∘ owner ∘ Subtype.val)).Perm direct := by
    have hp : ((Finset.univ : Finset (directLeavesSet core seed)).toList.map Subtype.val).Perm
        ((matched core seed).flatMap MatchedChildren.directLeaves) := by
      refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective)
        (List.nodup_append.mp (matched_leaf_lists_nodup core seed owner hOwner)).1).mpr ?_
      intro d
      simp only [Finset.mem_toList, List.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv⟩ => hv ▸ List.mem_toFinset.mp v.property,
        fun hd => ⟨⟨d, List.mem_toFinset.mpr hd⟩, rfl⟩⟩
    simpa only [direct, List.map_map, Function.comp_assoc] using hp.map (label ∘ owner)
  have hExtra : extra.Perm (extShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ)) :=
    reservoir_correction_shift_inventory core seed layout hg values
  have hValues : ((reservoirDemandKeys core seed nGuards).map (label ∘ parent)) =
      (digit ++ extShifts) ++ (qShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ) ++ guardShifts) ++
        ((Finset.univ : Finset (directLeavesSet core seed)).toList.map (label ∘ owner ∘ Subtype.val)) := by
    simp only [reservoirDemandKeys, joinKeys, List.map_append, List.map_map]
    change (digit ++ extShifts) ++ ((List.finRange _).map (fun _ => label core.high) ++
      (List.finRange _).map (fun _ => label guardParent)) ++ _ = _
    rw [hFixed, hGuard]
    rfl
  rw [hValues]
  refine ((List.Perm.refl _).append hDirect).trans ?_
  have hSwap : ((digit ++ extShifts) ++ (qShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ) ++ guardShifts) ++ direct).Perm
      ((digit ++ (extShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ))) ++ qShifts ++ guardShifts ++ direct) := by
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    ac_rfl
  exact hSwap.trans ((((hExtra.symm.append_left digit).append_right qShifts).append_right guardShifts).append_right direct)

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
