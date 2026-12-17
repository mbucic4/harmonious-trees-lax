import Lax902677Proofs.ArrowAssignment
import Lax902677Proofs.Core.LeafRoutes
import Lax902677Proofs.Core.ReservoirCoreRoutes
import Lax902677Proofs.Core.ReservoirPathOwners
import Lax902677Proofs.Core.ReservoirWalk
import Lax902677Proofs.LeafMatching

/-! ## Arrow Extension -/

section

/-! Realize a balanced plan of integer arrows by the pending leaves of a graph. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} {G : SimpleGraph V}

private theorem range_indexed_arrow {T : Type*} (arrows : List (ℤ × ℤ))
    (equiv : Fin arrows.length ≃ T) (value : ℤ × ℤ → ℤ) :
    Set.range (fun t => value (arrows[(equiv.symm t).val])) = {x | x ∈ arrows.map value} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
  · intro hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨equiv ⟨i, hi⟩, by simp⟩

/-- Each new row determines a distinct leaf and each new column is its edge
sum. The old labels stay fixed and the row and colour sets are exact. -/
theorem extend_from_arrow_plan (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (arrows : List (ℤ × ℤ)) (hShift : (keys.map (old ∘ parent)).Perm (arrows.map (fun a => a.2 - a.1)))
    (hRows : (arrows.map Prod.fst).Nodup) (hCols : (arrows.map Prod.snd).Nodup)
    (hFresh : ∀ a ∈ arrows, a.1 ∉ Set.range old)
    (hDisjoint : ∀ a ∈ arrows, a.2 ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val)) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      Set.range label = Set.range old ∪ {x | x ∈ arrows.map Prod.fst} ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) =
        Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) ∪
          {x | x ∈ arrows.map Prod.snd} := by
  classical
  obtain ⟨index, hIndex⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) arrows hShift
  let arrow (v : pending) := arrows[(index.symm v).val]
  let row (v : pending) := (arrow v).1
  let col (v : pending) := (arrow v).2
  have hMember (v : pending) : arrow v ∈ arrows := List.getElem_mem _
  have hAdd (v : pending) : row v + old (parent v) = col v := by
    have h := hIndex (index.symm v)
    rw [index.apply_symm_apply] at h
    change col v - row v = old (parent v) at h
    omega
  have hInjective {value : ℤ × ℤ → ℤ} (hNo : (arrows.map value).Nodup) :
      Function.Injective (fun v : pending => value (arrow v)) := by
    intro u v he
    apply index.symm.injective
    apply Fin.ext
    apply (hNo.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using he
  obtain ⟨label, hInj, hLabelColours, hOldValue, hNewValue, hColourRange⟩ :=
    extend_injective_leaf_labelling pending parent hLeaf old hOldInj hOldColours row (hInjective hRows)
      (fun v => hFresh _ (hMember v))
      (fun u v he => hInjective hCols (by simpa only [hAdd] using he))
      (fun v e he => hDisjoint _ (hMember v) ⟨e, he.symm.trans (hAdd v)⟩)
  have hNewRows : Set.range row = {x | x ∈ arrows.map Prod.fst} := range_indexed_arrow arrows index Prod.fst
  have hNewCols : Set.range col = {x | x ∈ arrows.map Prod.snd} := range_indexed_arrow arrows index Prod.snd
  refine ⟨label, hInj, hLabelColours, hOldValue, ?_, ?_⟩
  · rw [← hNewRows]
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ pending
      · exact Or.inr ⟨⟨v, hv⟩, (hNewValue ⟨v, hv⟩).symm⟩
      · exact Or.inl ⟨⟨v, hv⟩, (hOldValue ⟨v, hv⟩).symm⟩
    · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨v.val, hOldValue v⟩
      · exact ⟨v.val, hNewValue v⟩
  · rw [hColourRange, show (fun v : pending => row v + old (parent v)) = col from funext hAdd, hNewCols]

/-- A balanced arrow plan gives an integer labelling in which the only
missing edge sum is the specified least label. -/
theorem extend_from_balanced_arrow_plan (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (arrows : List (ℤ × ℤ)) (hShift : (keys.map (old ∘ parent)).Perm (arrows.map (fun a => a.2 - a.1)))
    (hRows : (arrows.map Prod.fst).Nodup) (hCols : (arrows.map Prod.snd).Nodup)
    (hFresh : ∀ a ∈ arrows, a.1 ∉ Set.range old)
    (hDisjoint : ∀ a ∈ arrows, a.2 ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val))
    (least upper : ℤ)
    (hOldBound : ∀ v, old v ∈ Set.Icc least upper)
    (hNewBound : ∀ a ∈ arrows, a.1 ∈ Set.Icc least upper)
    (hBalance : Set.range old ∪ {x | x ∈ arrows.map Prod.fst} = insert least
      (Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) ∪ {x | x ∈ arrows.map Prod.snd}))
    (hMissing : least ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) ∪
      {x | x ∈ arrows.map Prod.snd}) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧ (∀ v, label v ∈ Set.Icc least upper) ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  obtain ⟨label, hInj, hColours, hOld, hLabelRange, hColourRange⟩ :=
    extend_from_arrow_plan pending parent hLeaf old hOldInj hOldColours keys hKeys hCover arrows
      hShift hRows hCols hFresh hDisjoint
  refine ⟨label, hInj, hColours, hOld, fun v => ?_, ?_⟩
  · have hv : label v ∈ Set.range label := ⟨v, rfl⟩
    rw [hLabelRange] at hv
    rcases hv with ⟨w, hw⟩ | ha
    · exact hw ▸ hOldBound w
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
      exact he ▸ hNewBound a ha
  · rw [hLabelRange, hColourRange, hBalance]
    ext x
    constructor
    · intro hx
      exact ⟨Set.mem_insert_of_mem _ hx, fun he => hMissing (he ▸ hx)⟩
    · rintro ⟨h, hn⟩
      exact (Set.mem_insert_iff.mp h).resolve_left hn

end Lax902677Proofs.Compact

end

/-! ## Selected Routes -/

section

/-! Apply an arrow inventory to the induced subgraph consisting of the core
and the specifically selected leaves. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem extend_selected_arrow_plan (core : Set V) (old : core → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce core) old) (arrows : List (ℤ × ℤ))
    (chosen : Fin arrows.length ↪ V) (parent : Fin arrows.length → core)
    (hChosen : ∀ i, chosen i ∉ core) (hLeaf : ∀ i, IsLeafAt G (chosen i) (parent i).val)
    (hShift : ∀ i, old (parent i) = arrows[i.val].2 - arrows[i.val].1)
    (hRows : (arrows.map Prod.fst).Nodup) (hCols : (arrows.map Prod.snd).Nodup)
    (hFresh : ∀ a ∈ arrows, a.1 ∉ Set.range old)
    (hDisjoint : ∀ a ∈ arrows, a.2 ∉ Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val)) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val, Or.inl v.property⟩ = old v) ∧
      Set.range label = Set.range old ∪ {x | x ∈ arrows.map Prod.fst} ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) =
        Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) ∪ {x | x ∈ arrows.map Prod.snd} := by
  classical
  let used : Set V := core ∪ Set.range chosen
  let pending : Set used := {v | v.val ∉ core}
  let leafOf (i : Fin arrows.length) : pending := ⟨⟨chosen i, Or.inr ⟨i, rfl⟩⟩, hChosen i⟩
  have hLeafBij : Function.Bijective leafOf := by
    constructor
    · intro i j he
      exact chosen.injective (congrArg (fun w : pending => w.val.val) he)
    · intro w
      obtain ⟨i, hi⟩ := w.val.property.resolve_left w.property
      exact ⟨i, Subtype.ext (Subtype.ext hi)⟩
  let index := Equiv.ofBijective leafOf hLeafBij
  let e : ((G.induce used).induce pendingᶜ) ≃g G.induce core := by
    refine ⟨⟨fun v => ⟨v.val.val, not_not.mp v.property⟩,
      fun w => ⟨⟨w.val, Or.inl w.property⟩, not_not.mpr w.property⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro a b
    rfl
  let owner : pending → (pendingᶜ : Set used) := fun w => e.symm (parent (index.symm w))
  let labelCore := old ∘ e
  have hOwner (w : pending) : IsLeafAt (G.induce used) w.val (owner w).val := by
    have h := hLeaf (index.symm w)
    have hByIdx : chosen (index.symm w) = w.val.val := by
      exact congrArg (fun z : pending => z.val.val) (index.apply_symm_apply w)
    constructor
    · change G.Adj w.val.val (parent (index.symm w)).val
      exact hByIdx ▸ h.1
    · intro x hx
      apply Subtype.ext
      change G.Adj w.val.val x.val at hx
      exact h.2 _ (hByIdx.symm ▸ hx)
  have hCoreInj : Function.Injective labelCore := hOldInj.comp e.injective
  have hCoreColours : HasDistinctEdgeSums ((G.induce used).induce pendingᶜ) labelCore := hOldColours.comp_iso e
  have hRowsRange : Set.range labelCore = Set.range old := by
    exact e.surjective.range_comp _
  have hColourRange : Set.range (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum labelCore a.val) =
      Set.range (fun a : (G.induce core).edgeSet => edgeSum old a.val) := by
    have he (a : ((G.induce used).induce pendingᶜ).edgeSet) : edgeSum labelCore a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum labelCore a.val) =
      (fun a : (G.induce core).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext he]
    exact e.mapEdgeSet.surjective.range_comp (fun a : (G.induce core).edgeSet => edgeSum old a.val)
  let keys := List.ofFn index
  have hKeys : keys.Nodup := List.nodup_ofFn.mpr index.injective
  have hCover (w : pending) : w ∈ keys := List.mem_ofFn.mpr ⟨index.symm w, index.apply_symm_apply w⟩
  have hInventory : (keys.map (labelCore ∘ owner)).Perm (arrows.map (fun a => a.2 - a.1)) := by
    apply List.Perm.of_eq
    rw [show keys = List.ofFn index from rfl, List.map_ofFn,
      ← List.ofFn_getElem_eq_map arrows (fun a => a.2 - a.1)]
    congr 1
    funext i
    simp only [labelCore, owner, Function.comp_apply, index.symm_apply_apply]
    rw [e.apply_symm_apply]
    exact hShift i
  obtain ⟨label, hInj, hColours, hKeep, hLabelRange, hEdgeRange⟩ :=
    extend_from_arrow_plan pending owner hOwner labelCore hCoreInj hCoreColours keys hKeys hCover
      arrows hInventory hRows hCols (fun a ha => by rw [hRowsRange]; exact hFresh a ha)
      (fun a ha => by rw [hColourRange]; exact hDisjoint a ha)
  refine ⟨label, hInj, hColours, fun v => ?_, hLabelRange.trans ?_, hEdgeRange.trans ?_⟩
  · exact hKeep (e.symm v)
  · rw [hRowsRange]
  · rw [hColourRange]

theorem complete_selected_routes (core : Set V) (old : core → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce core) old) (routes : List LeafRoute)
    (shared sources targets : List ℤ) (least upper : ℤ)
    (hRows : Set.range old = {x | x ∈ (0 :: shared ++ sources)})
    (hCols : Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) = {x | x ∈ shared ++ targets})
    (hSources : (routes.map LeafRoute.source).Perm (least :: targets))
    (hTargets : (routes.map LeafRoute.target).Perm (0 :: sources))
    (hFootprint : (least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior)))).Nodup)
    (hBounds : ∀ x ∈ least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior))),
      x ∈ Set.Icc least upper)
    (chosen : Fin (routes.flatMap LeafRoute.arrows).length ↪ V)
    (parent : Fin (routes.flatMap LeafRoute.arrows).length → core)
    (hChosen : ∀ i, chosen i ∉ core) (hLeaf : ∀ i, IsLeafAt G (chosen i) (parent i).val)
    (hShift : ∀ i, old (parent i) =
      (routes.flatMap LeafRoute.arrows)[i.val].2 - (routes.flatMap LeafRoute.arrows)[i.val].1) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val, Or.inl v.property⟩ = old v) ∧ (∀ v, label v ∈ Set.Icc least upper) ∧
      least ∈ Set.range label ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  classical
  let arrows := routes.flatMap LeafRoute.arrows
  obtain ⟨hRowUsed, hColUsed, hPerm, hMissing⟩ := LeafRoute.completion_inventory routes shared sources targets least
    hSources hTargets hFootprint
  obtain ⟨_, hNewRows, hFresh⟩ := List.nodup_append.mp hRowUsed
  obtain ⟨_, hNewCols, hDisjoint⟩ := List.nodup_append.mp hColUsed
  obtain ⟨label, hLabelInj, hColours, hKeep, hLabelSet, hColourSet⟩ :=
    extend_selected_arrow_plan core old hInj hOld arrows chosen parent hChosen hLeaf hShift hNewRows hNewCols
      (fun a ha hx => by rw [hRows] at hx; exact hFresh _ hx _ (List.mem_map_of_mem ha) rfl)
      (fun a ha hx => by rw [hCols] at hx; exact hDisjoint _ hx _ (List.mem_map_of_mem ha) rfl)
  have hRange (x : ℤ) : x ∈ Set.range label ↔ x ∈ (0 :: shared ++ sources) ++ arrows.map Prod.fst := by
    rw [hLabelSet, hRows, List.mem_append]
    rfl
  refine ⟨label, hLabelInj, hColours, hKeep, fun v => hBounds _ ?_, (hRange _).mpr (hPerm.mem_iff.mpr (by simp)), ?_⟩
  · have h := (hRange (label v)).mp ⟨v, rfl⟩
    rcases List.mem_append.mp h with hOldRow | hNewRow
    · simp only [List.mem_cons, List.mem_append] at hOldRow ⊢
      tauto
    · have hProj := (LeafRoute.row_inventory routes).trans (hSources.append_right _)
      have hx := hProj.mem_iff.mp hNewRow
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      tauto
  · rw [hColourSet, hCols]
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, hRange]
    rw [← List.mem_append]
    constructor
    · intro hx
      exact ⟨hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hx), fun he => hMissing (he ▸ hx)⟩
    · rintro ⟨hx, he⟩
      exact (List.mem_cons.mp (hPerm.mem_iff.mp hx)).resolve_left he

theorem complete_selected_routes_from_shifts {Demand : Type*}
    (core : Set V) (old : core → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce core) old) (routes : List LeafRoute)
    (shared sources targets : List ℤ) (least upper : ℤ)
    (hRows : Set.range old = {x | x ∈ (0 :: shared ++ sources)})
    (hCols : Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) = {x | x ∈ shared ++ targets})
    (hSources : (routes.map LeafRoute.source).Perm (least :: targets))
    (hTargets : (routes.map LeafRoute.target).Perm (0 :: sources))
    (hFootprint : (least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior)))).Nodup)
    (hBounds : ∀ x ∈ least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap LeafRoute.interior))),
      x ∈ Set.Icc least upper)
    (chosen : Demand ↪ V) (parent : Demand → core)
    (hChosen : ∀ d, chosen d ∉ core) (hLeaf : ∀ d, IsLeafAt G (chosen d) (parent d).val)
    (keys : List Demand) (hKeys : keys.Nodup) (hCover : ∀ d, d ∈ keys)
    (hShift : (keys.map (old ∘ parent)).Perm
      (routes.flatMap LeafRoute.arrows |>.map (fun a => a.2 - a.1))) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val, Or.inl v.property⟩ = old v) ∧ (∀ v, label v ∈ Set.Icc least upper) ∧
      least ∈ Set.range label ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  classical
  let arrows := routes.flatMap LeafRoute.arrows
  obtain ⟨e, he⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) arrows hShift
  let placed := e.toEmbedding.trans chosen
  have hUsed : Set.range placed = Set.range chosen := e.surjective.range_comp chosen
  have hResult := complete_selected_routes core old hInj hOld routes shared sources targets least upper hRows hCols
    hSources hTargets hFootprint hBounds placed (parent ∘ e) (fun i => hChosen (e i)) (fun i => hLeaf (e i)) (fun i => (he i).symm)
  dsimp only at hResult ⊢
  rwa [hUsed] at hResult

end Lax902677Proofs.Compact

end

/-! ## Reservoir Auxiliary Routes -/

section

/-! Replace each auxiliary step by the corresponding prepared secondary
return path and retain the exact inventory of shifts and sites. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem exists_auxiliary_inside {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
    (hGuard : 0 < guard) (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ) :
    ∃ inside : ℤ → ℤ → List ℤ, ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior := by
  classical
  let initial : ℤ := -50 * Q
  let entries := auxiliaryEntries guard initial (unmatchedShifts core seed)
  let entry := auxiliaryEntry core seed guard initial
  have hNo := (auxiliaryEntries_distinct hGuard initial (unmatchedShifts core seed) hShifts).1
  have hLen : entries.length = (unmatched core seed).length := by
    have h := congrArg List.length (auxiliaryEntries_shifts guard initial (unmatchedShifts core seed))
    simpa only [entries, unmatchedShifts, List.length_map] using h
  have hInj : Function.Injective entry := by
    intro i j he
    have hI : i.val < (entries.map Prod.fst).length := by simpa [hLen] using i.isLt
    have hJ : j.val < (entries.map Prod.fst).length := by simpa [hLen] using j.isLt
    apply Fin.ext
    exact hNo.getElem_inj_iff.mp (show (entries.map Prod.fst)[i.val]'hI = (entries.map Prod.fst)[j.val]'hJ from by
      simp only [List.getElem_map]
      exact congrArg Prod.fst he)
  let inside (current shift : ℤ) : List ℤ :=
    if h : ∃ j, entry j = (current, shift) then
      ((paths.path (auxiliaryRequest core seed h.choose) false).leafRoute values).interior
    else []
  refine ⟨inside, fun j => ?_⟩
  have h : ∃ k, entry k = ((entry j).1, (entry j).2) := ⟨j, rfl⟩
  change inside (entry j).1 (entry j).2 = _
  simp only [inside, dif_pos h]
  rw [hInj (show entry h.choose = entry j from h.choose_spec)]

theorem reservoir_walk_prepared_inventory {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (inside : ℤ → ℤ → List ℤ) (hInside : ∀ j : AuxIndex core seed,
      let e := auxiliaryEntry core seed guard (-50 * Q) j
      inside e.1 e.2 = ((paths.path (auxiliaryRequest core seed j) false).leafRoute values).interior) :
    let walk := reservoirWalkReturn Q guard (unmatchedShifts core seed) inside
    let returns := List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)
    walk.interior.Perm (reservoirWalkSites Q guard (unmatchedShifts core seed) ++ returns.flatMap LeafRoute.interior) ∧
    (walk.arrows.map (fun a => a.2 - a.1)).Perm
      (List.replicate 70 (Q : ℤ) ++ ((returns.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1) ++
        List.replicate (2 * (unmatchedShifts core seed).countP (fun d => decide (d < 0))) guard)) := by
  intro walk returns
  let initial : ℤ := -50 * Q
  let shifts := unmatchedShifts core seed
  let entries := auxiliaryEntries guard initial shifts
  let make (e : ℤ × ℤ) : LeafRoute :=
    let b := walkBlock guard e.1 e.2
    ⟨b.target, b.source, inside e.1 e.2⟩
  have hLength : (unmatched core seed).length = entries.length := by
    have h := congrArg List.length (auxiliaryEntries_shifts guard initial shifts)
    simpa only [entries, shifts, unmatchedShifts, List.length_map] using h.symm
  have hRoutes : entries.map make = returns := by
    apply List.ext_getElem
    · simp only [returns, List.length_map, List.length_ofFn]
      exact hLength.symm
    · intro i hi hj
      let j : AuxIndex core seed := ⟨i, by simpa only [returns, List.length_ofFn] using hj⟩
      have he := paths.auxiliary j values
      simp only [returns, List.getElem_map, List.getElem_ofFn]
      change (make (auxiliaryEntry core seed guard initial j)) = (paths.path (auxiliaryRequest core seed j) false).leafRoute values
      let p := paths.path (auxiliaryRequest core seed j) false
      let e := auxiliaryEntry core seed guard initial j
      let b := walkBlock guard e.1 e.2
      change LeafRoute.mk b.target b.source (inside e.1 e.2) = LeafRoute.mk (p.finish.eval values) (p.start.eval values) (p.leafRoute values).interior
      rw [he.2, he.1, hInside j]
  have hSites : auxiliaryReturnSites guard inside initial shifts = returns.flatMap LeafRoute.interior := by
    rw [auxiliaryReturnSites_eq_flatMap, ← hRoutes, List.flatMap_map]
  have hDemand : auxiliaryPureReturnDemand guard inside initial shifts =
      (returns.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1) := by
    rw [auxiliaryPureReturnDemand_eq_flatMap, ← hRoutes, List.flatMap_map, List.map_flatMap]
  constructor
  · rw [← hSites]
    exact reservoirWalkReturn_inventory Q guard shifts inside
  · rw [← hDemand]
    exact reservoirWalkReturn_shifts Q guard shifts inside

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Route Network -/

section

/-! The reservoir's route network has one return for each nonroot core
colour and one return from the physical walk's least label to the root. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
variable (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)

noncomputable def reservoirReturnNetwork (inside : ℤ → ℤ → List ℤ) : List LeafRoute :=
  reservoirWalkReturn Q guard (unmatchedShifts core seed) inside ::
    O.otherChildren.map (routeByChild core seed layout paths values)

theorem reservoirReturnNetwork_endpoints (inside : ℤ → ℤ → List ℤ) :
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let label := integerLabel core layout values
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    routes.map LeafRoute.source = W :: O.otherChildren.map (O.childColour label) ∧
    routes.map LeafRoute.target = 0 :: O.otherChildren.map (label ∘ Subtype.val) := by
  intro routes label W
  simp only [routes, reservoirReturnNetwork, List.map_cons, reservoirWalkReturn_source, reservoirWalkReturn_target, List.map_map]
  refine ⟨congrArg (List.cons W) ?_, congrArg (List.cons 0) ?_⟩ <;> apply List.map_congr_left
  · intro v _
    exact (routeByChild_endpoints core seed layout paths values v).1
  · intro v _
    exact (routeByChild_endpoints core seed layout paths values v).2

theorem complete_reservoir_network_from_shifts {U Demand : Type*} {T : SimpleGraph U} {skeleton : Set U}
    (iso : G ≃g T.induce skeleton) [Nonempty (Batch core layout)] (hg : g ∈ hubs)
    (hVal : Function.Injective (fun k => ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values))
    (inside : ℤ → ℤ → List ℤ) (upper : ℤ) (chosen : Demand ↪ U) (parent : Demand → skeleton)
    (hChosen : ∀ d, chosen d ∉ skeleton) (hLeaf : ∀ d, IsLeafAt T (chosen d) (parent d).val)
    (keys : List Demand) (hKeys : keys.Nodup) (hCover : ∀ d, d ∈ keys) :
    let label := integerLabel core layout values
    let old := label ∘ iso.symm
    let routes := reservoirReturnNetwork core seed layout paths values inside
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    let footprint := W :: 0 :: (O.rootChildren.map (label ∘ Subtype.val) ++
      (O.otherChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (O.childColour label) ++ routes.flatMap LeafRoute.interior)))
    footprint.Nodup → (∀ x ∈ footprint, x ∈ Set.Icc W upper) →
    (keys.map (old ∘ parent)).Perm ((routes.flatMap LeafRoute.arrows).map (fun a => a.2 - a.1)) →
      ∃ label : (skeleton ∪ Set.range chosen : Set U) → ℤ,
        Function.Injective label ∧ HasDistinctEdgeSums (T.induce (skeleton ∪ Set.range chosen)) label ∧
        (∀ v : skeleton, label ⟨v.val, Or.inl v.property⟩ = old v) ∧
        (∀ v, label v ∈ Set.Icc W upper) ∧ W ∈ Set.range label ∧
        Set.range (fun e : (T.induce (skeleton ∪ Set.range chosen)).edgeSet => edgeSum label e.val) = Set.range label \ {W} := by
  classical
  intro label old routes W footprint hSites hBounds hShift
  have hCore := actualEarlier_core_labelled core seed layout hg guard values hVal
  have hEndpoints := reservoirReturnNetwork_endpoints core seed layout paths values inside
  have hRows : Set.range old = Set.range label := iso.symm.surjective.range_comp _
  have hColours : Set.range (fun e : (T.induce skeleton).edgeSet => edgeSum old e.val) =
      Set.range (fun e : G.edgeSet => edgeSum label e.val) := by
    have he (e : (T.induce skeleton).edgeSet) : edgeSum old e.val = edgeSum label (iso.symm.mapEdgeSet e).val :=
      edgeSum_comp iso.symm label e.val
    rw [show (fun e : (T.induce skeleton).edgeSet => edgeSum old e.val) =
      (fun e : G.edgeSet => edgeSum label e.val) ∘ iso.symm.mapEdgeSet from funext he]
    exact iso.symm.mapEdgeSet.surjective.range_comp _
  exact complete_selected_routes_from_shifts skeleton old (hCore.2.2.1.comp iso.symm.injective)
    (hCore.2.2.2.1.comp_iso iso.symm) routes _ _ _ W upper (hRows.trans hCore.2.2.2.2.1)
    (hColours.trans hCore.2.2.2.2.2.1) (.of_eq hEndpoints.1) (.of_eq hEndpoints.2) hSites hBounds chosen parent
    hChosen hLeaf keys hKeys hCover hShift

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
