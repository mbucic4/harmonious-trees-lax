import Lax902677Proofs.Core.FreePacket
import Lax902677Proofs.Core.GraphClosingRound
import Lax902677Proofs.Core.HeldForestOrder
import Lax902677Proofs.Core.PreparedClosing
import Lax902677Proofs.Core.TripleFinish
import Lax902677Proofs.Core.TripleSupplies

/-! ## Free Forest -/

section

/-! A real or simulated zero child and its attached forest realize one
graph closing group. -/

namespace Lax902677Proofs.Compact.FreePacket

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root} (F : FreePacket P)

def seedRows : List RawRow := (F.rows.map Prod.snd).map (fun o => ⟨(0,1),o⟩)

theorem seedRows_length : F.seedRows.length = (F.rows.map Prod.fst).length := by
  simp [seedRows]

theorem seedRows_nodup : F.seedRows.Nodup := by
  apply F.offsets_nodup.map
  intro _ _ he
  exact congrArg RawRow.offset he

theorem seedRows_positive (r : RawRow) (h : r ∈ F.seedRows) :
    r.coeff.1 = 0 ∧ 0 < r.coeff.2 := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,Nat.zero_lt_one⟩

variable {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def closingGroup (schedule : O.BoundaryOrderedForest (F.rows.map Prod.fst) order)
    (hOrder : order ≠ []) : ClosingGroup :=
  ClosingForest.group schedule F.seedRows F.seedRows_length F.seedRows_nodup
    F.seedRows_positive hOrder

theorem install_closing_group
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (schedule : O.BoundaryOrderedForest (F.rows.map Prod.fst) order) (hOrder : order ≠ [])
    (w x : ℤ)
    (hOld : ∀ y ∈ (F.translated x).map Prod.snd, y ∉ P.rows.map Prod.snd)
    (hDistinct : (order.map Subtype.val).Nodup)
    (hNewKeys : ∀ v ∈ order.map Subtype.val, v ∉ P.used ∧ v ∉ F.rows.map Prod.fst)
    (hValN : ((F.closingGroup schedule hOrder).chainLabels.map (evalRaw w x)).Nodup)
    (hNewValues : ∀ y ∈ (F.closingGroup schedule hOrder).chainLabels.map (evalRaw w x),
      y ∉ P.rows.map Prod.snd ∧ y ∉ (F.translated x).map Prod.snd) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = F.rows.map Prod.fst ++ order.map Subtype.val ∧
      Q.newRows.map Prod.snd = (F.translated x).map Prod.snd ++
        (F.closingGroup schedule hOrder).chainLabels.map (evalRaw w x) ∧
      Q.restore = ∅ ∧ Q.newTemporary = F.temporary ∧
      Q.Transfer [w] [evalRaw w x (F.closingGroup schedule hOrder).terminal] := by
  obtain ⟨Q,hPreRows,hPreRestore,hPreTemp,hPre,hPreLabels⟩ := F.install x hOld
  let g := F.closingGroup schedule hOrder
  have hSeedLabels : (F.rows.map Prod.fst).map Q.apply.value = F.seedRows.map (evalRaw w x) := by
    simp only [seedRows,List.map_map,Function.comp_def]
    apply List.map_congr_left
    rintro ⟨v,o⟩ hv
    rw [hPreLabels v o hv]
    simp [evalRaw]
  have hSeedsReady (v : V) (hv : v ∈ F.rows.map Prod.fst) : v ∈ Q.apply.used := by
    rw [Q.used_append,hPreRows,F.translated_keys]
    exact List.mem_append_right _ hv
  have hOrderReady (v : V) (hv : v ∈ order.map Subtype.val) : v ∉ Q.apply.used := by
    rw [Q.used_append,hPreRows,F.translated_keys,List.mem_append]
    exact not_or_intro (hNewKeys v hv).1 (hNewKeys v hv).2
  have hValReady (y : ℤ) (hy : y ∈ g.chainLabels.map (evalRaw w x)) :
      y ∉ Q.apply.rows.map Prod.snd := by
    rw [Q.values_append,hPreRows,List.mem_append]
    exact not_or_intro (hNewValues y hy).1 (hNewValues y hy).2
  obtain ⟨R,hForestKeys,hForestVals,hRestore,hTemp,hCols⟩ :=
    ClosingForest.exists_forest_patch Q.apply hActual schedule F.seedRows w x hSeedLabels hSeedsReady
      hDistinct hOrderReady hValN hValReady
  have hTransfer : R.Transfer [w] [evalRaw w x g.terminal] :=
    PartialRows.Patch.forest_transfer R _ w x hRestore hForestVals hCols
  refine ⟨Q.compose R,?_,?_,?_,?_,?_⟩
  · change (Q.newRows ++ R.newRows).map Prod.fst = _
    rw [List.map_append,hForestKeys,hPreRows,F.translated_keys]
  · change (Q.newRows ++ R.newRows).map Prod.snd = _
    rw [List.map_append,hForestVals,hPreRows]
    rfl
  · change Q.restore ∪ (R.restore ∩ P.temporary) = ∅
    rw [hPreRestore,hRestore,Finset.empty_inter,Finset.empty_union]
  · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
    rw [hPreTemp,hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
  · simpa only [List.nil_append] using PartialRows.Patch.transfer_compose hPre hTransfer

end Lax902677Proofs.Compact.FreePacket

end

/-! ## Prepared Free -/

section

/-! Prepare a real or simulated branch and its bounded forest as a
closing place. -/

namespace Lax902677Proofs.Compact.FreePacket

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)
  {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def prepareClosing
    (schedule : O.BoundaryOrderedForest (F.rows.map Prod.fst) order) (hOrder : order ≠ [])
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hDistinct : (order.map Subtype.val).Nodup)
    (hDisjoint : (order.map Subtype.val).Disjoint (F.rows.map Prod.fst)) :
    PreparedClosing base where
  group := F.closingGroup schedule hOrder
  negative := []
  negative_nodup := List.nodup_nil
  keys := (F.rows.map Prod.fst ++ order.map Subtype.val).toFinset
  restore := ∅
  install := by
    intro w x K reserved P hKeep hBase hKeyFresh hRes hValN hValFresh
    let R := F.rebase P hKeep (fun v hv => hKeyFresh v (List.mem_toFinset.mpr
      (List.mem_append_left _ hv)))
    let g := F.closingGroup schedule hOrder
    have hLabels : (R.translated x).map Prod.snd ++ g.chainLabels.map (evalRaw w x) =
        preparedValues g [] w x := by
      simp only [preparedValues,ClosingGroup.rows,List.map_append,List.map_nil,List.append_nil]
      congr 1
      change (R.translated x).map Prod.snd = F.seedRows.map (evalRaw w x)
      simp only [seedRows,translated_labels,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro a _
      simp [evalRaw]
    have hFullN : ((R.translated x).map Prod.snd ++ g.chainLabels.map (evalRaw w x)).Nodup := by
      rw [hLabels]
      exact hValN
    have hFresh (a : ℤ)
        (ha : a ∈ (R.translated x).map Prod.snd ++ g.chainLabels.map (evalRaw w x)) :
        a ∉ P.rows.map Prod.snd := hValFresh a (hLabels ▸ ha)
    obtain ⟨Q,hQKey,hQVal,hQRes,hQTemp,hQTransfer⟩ := R.install_closing_group hActual
      schedule hOrder w x (fun a ha => hFresh a (List.mem_append_left _ ha)) hDistinct
      (fun v hv => ⟨hKeyFresh v (List.mem_toFinset.mpr (List.mem_append_right _ hv)),
        fun h => hDisjoint hv h⟩) (List.nodup_append.mp hFullN).2.1
      (fun a ha => ⟨hFresh a (List.mem_append_right _ ha),fun hm =>
        (List.nodup_append.mp hFullN).2.2 _ hm _ ha rfl⟩)
    refine ⟨Q,congrArg List.toFinset hQKey,hQRes,hQTemp.trans hTemp,hQTransfer,?_⟩
    intro a ha
    exact Or.inl ((hQVal.trans hLabels) ▸ ha)

end Lax902677Proofs.Compact.FreePacket

end

/-! ## Held Free -/

section

/-! The free positive rows of a prepared branch determine its whole
remaining parent-ordered forest. -/

namespace Lax902677Proofs.Compact.FreePacket

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)
  {T : SimpleGraph V} (O : RootedOrientation T root) (depth : ParentDepth V)

theorem prepare_held_branch_data (hParent : depth.parent = parent) (hRoot : depth.root = root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hFreshSpare : F.spare ∉ base.used) :
    ∃ P : PreparedClosing base,
      P.negative = [] ∧ P.restore = ∅ ∧
      P.group.seeds = F.seedRows ∧ P.group.seeds.length+P.group.shifts.length = P.keys.card ∧
      (∀ v, v ∈ P.keys ↔ v ∈ depth.heldRegion base.used.toFinset (F.rows.map Prod.fst).toFinset) := by
  classical
  let seeds := F.rows.map Prod.fst
  let fixed := base.used.toFinset
  have hRootFixed : root ∈ fixed := List.mem_toFinset.mpr base.root_used
  obtain ⟨order,⟨schedule⟩,hDistinct,hOrder⟩ := depth.exists_held_forest_order O fixed seeds hRootFixed
    (fun v => hParent.symm ▸ hActual v)
  have hNonempty : order ≠ [] := by
    have hHead : F.head ∈ seeds := List.mem_map_of_mem F.head_row
    have hHeadFresh : F.head ∉ fixed := fun h => F.fresh _ hHead (List.mem_toFinset.mp h)
    have hHeld : F.head ∈ depth.heldRegion fixed seeds.toFinset :=
      depth.held_not_fixed_start (List.mem_toFinset.mpr hHead) hHeadFresh
    have hSNe : F.spare ≠ depth.root := fun he => hFreshSpare ((he.trans hRoot).symm ▸ base.root_used)
    have hd : 0 < depth.depth F.spare :=
      Nat.pos_of_ne_zero (fun h => hSNe (depth.eq_root _ h))
    have hPar : depth.parent F.spare = F.head := hParent.symm ▸ F.spare_parent
    have hSpare : F.spare ∈ depth.heldRegion fixed seeds.toFinset :=
      depth.parent_held_of_not_fixed (fun h => hFreshSpare (List.mem_toFinset.mp h)) hd (hPar.symm ▸ hHeld)
    have hMem := (hOrder F.spare).mpr ⟨hSpare,F.spare_unused⟩
    intro he
    simp [he] at hMem
  have hDisjoint : (order.map Subtype.val).Disjoint seeds := by
    intro v hv hs
    exact ((hOrder v).mp hv).2 hs
  let P := F.prepareClosing schedule hNonempty hActual hTemp hDistinct hDisjoint
  refine ⟨P,rfl,rfl,rfl,?_,?_⟩
  · have hn : (seeds ++ order.map Subtype.val).Nodup :=
      List.nodup_append.mpr ⟨F.keys_nodup,hDistinct,fun _ ha _ hb he => hDisjoint hb (he ▸ ha)⟩
    change F.seedRows.length+(rawShifts F.seedRows rawStart schedule.parents).length =
      (seeds ++ order.map Subtype.val).toFinset.card
    rw [F.seedRows_length,rawShifts_length,List.toFinset_card_of_nodup hn,List.length_append,
      List.length_map]
    simp [seeds,RootedOrientation.BoundaryOrderedForest.parents]
  intro v
  change v ∈ (seeds ++ order.map Subtype.val).toFinset ↔
    v ∈ depth.heldRegion fixed seeds.toFinset
  rw [List.mem_toFinset,List.mem_append,hOrder]
  constructor
  · rintro (hs|⟨hh,_⟩)
    · exact depth.held_not_fixed_start (List.mem_toFinset.mpr hs)
        (fun h => F.fresh v hs (List.mem_toFinset.mp h))
    · exact hh
  · intro hv
    exact (em (v ∈ seeds)).imp id (fun hn => ⟨hv,hn⟩)

theorem prepare_held_branch (hParent : depth.parent = parent) (hRoot : depth.root = root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hFreshSpare : F.spare ∉ base.used) :
    ∃ P : PreparedClosing base,
      P.negative = [] ∧ P.restore = ∅ ∧
      (∀ v, v ∈ P.keys ↔ v ∈ depth.heldRegion base.used.toFinset (F.rows.map Prod.fst).toFinset) := by
  obtain ⟨P,hN,hR,_,_,hK⟩ := F.prepare_held_branch_data O depth hParent hRoot hActual hTemp hFreshSpare
  exact ⟨P,hN,hR,hK⟩

end Lax902677Proofs.Compact.FreePacket

end

/-! ## Scaled Packet -/

section

/-! Scale a packet together with the initial rows. Its vertices and the
permutation certifying the preliminary colour balance are unchanged. -/

namespace Lax902677Proofs.Compact.FreePacket

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)

def scale (c : ℤ) (hc : c ≠ 0) : FreePacket (base.scaleRows c hc) where
  rows := F.rows.map (fun p => (p.1,c*p.2))
  head := F.head
  spare := F.spare
  temporary := F.temporary
  head_row := List.mem_map.mpr ⟨(F.head,0),F.head_row,by simp⟩
  spare_parent := F.spare_parent
  spare_unused := by simpa only [List.map_map,Function.comp_def] using F.spare_unused
  keys_nodup := by simpa only [List.map_map,Function.comp_def] using F.keys_nodup
  offsets_nodup := by
    rw [List.map_map]
    change (F.rows.map ((c*·) ∘ Prod.snd)).Nodup
    rw [← List.map_map]
    exact F.offsets_nodup.map (fun _ _ h => mul_left_cancel₀ hc h)
  fresh := by simpa only [List.map_map,Function.comp_def,PartialRows.scaleRows_used] using F.fresh
  temporary_member := by simpa only [List.map_map,Function.comp_def] using F.temporary_member
  parent_ready := by simpa only [List.map_map,Function.comp_def,PartialRows.scaleRows_used] using F.parent_ready
  neutral := by
    have h := F.neutral.map (c*·)
    rw [List.map_map,List.map_map] at h
    rw [List.map_map,List.map_map]
    refine List.Perm.trans (List.Perm.of_eq ?_) h
    apply List.map_congr_left
    rintro ⟨v,o⟩ hv
    by_cases hT : v ∈ F.temporary
    · simp [hT]
    · have hp := F.parent_ready v (List.mem_map.mpr ⟨(v,o),hv,rfl⟩) hT
      simp [hT,base.scaleRows_value hc hp,mul_add]

@[simp] theorem scale_keys (c : ℤ) (hc : c ≠ 0) :
    (F.scale c hc).rows.map Prod.fst = F.rows.map Prod.fst := by
  simp [scale,List.map_map,Function.comp_def]

@[simp] theorem scale_offsets (c : ℤ) (hc : c ≠ 0) :
    (F.scale c hc).rows.map Prod.snd = (F.rows.map Prod.snd).map (c*·) := by
  simp [scale,List.map_map,Function.comp_def]

theorem scale_in_rows (c : ℤ) (hc : c ≠ 0) (h : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    {a : ℤ} (ha : a ∈ (F.scale c hc).rows.map Prod.snd) :
    a ∈ (base.scaleRows c hc).rows.map Prod.snd := by
  rw [scale_offsets] at ha
  rw [PartialRows.scaleRows_values]
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
  exact List.mem_map_of_mem (h o ho)

end Lax902677Proofs.Compact.FreePacket

end

/-! ## Held Branch Closing -/

section

/-! A reserved packet and its unlabelled descendants yield one closing
assignment at every scale, with a uniform bound in terms of the hull. -/

namespace Lax902677Proofs.Compact

open TwoRootedChains

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {root : V}

noncomputable def ParentDepth.heldSet (D : ParentDepth V) (fixed starts : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ D.heldRegion fixed starts)

@[simp] theorem ParentDepth.mem_heldSet {D : ParentDepth V} {fixed starts : Finset V} {v : V} :
    v ∈ D.heldSet fixed starts ↔ v ∈ D.heldRegion fixed starts := by
  classical
  simp [heldSet]

namespace FreePacket

variable {base : PartialRows parent root} (F : FreePacket base)
  {T : SimpleGraph V} (O : RootedOrientation T root) (depth : ParentDepth V)

theorem held_closing (hParent : depth.parent = parent) (hRoot : depth.root = root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hFresh : F.spare ∉ base.used)
    (hOffsets : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (K : ℕ) (hK : (depth.heldSet base.used.toFinset (F.rows.map Prod.fst).toFinset).card ≤ K) :
    ReusableClosing base (depth.heldSet base.used.toFinset (F.rows.map Prod.fst).toFinset) ∅ (K+2^K) := by
  intro c hc H hH hB
  obtain ⟨P,hN,hR,hSeeds,hSize,hKeys⟩ :=
    (F.scale c hc).prepare_held_branch_data O depth hParent hRoot hActual hTemp
      (by rw [PartialRows.scaleRows_used]; exact hFresh)
  have he : P.keys = depth.heldSet base.used.toFinset (F.rows.map Prod.fst).toFinset := by
    ext v
    rw [hKeys,ParentDepth.mem_heldSet,PartialRows.scaleRows_used,scale_keys]
  have hSeed (r : RawRow) (hr : r ∈ P.group.seeds) :
      rowBound 1 ((1:ℤ)*H) r ∧ c ∣ r.offset := by
    rw [hSeeds] at hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    have hA := hB a (F.scale_in_rows c hc hOffsets ha)
    rw [scale_offsets] at ha
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨Nat.zero_le _,le_rfl,by simpa using hA⟩,dvd_mul_right _ _⟩
  refine ⟨P,he,hR,?_⟩
  simpa only [Nat.mul_one] using P.small_of_seeds K 1 le_rfl c H hH
    (by rw [hSize,hN,he]; exact hK) (fun r hr => (hSeed r hr).1)
    (by simp [hN]) (fun r hr => (hSeed r hr).2)

end FreePacket
end Lax902677Proofs.Compact

end

/-! ## Triple Allocation -/

section

/-! Complete the ordinary levels given the disjoint closing assignments
and the forest of remaining vertices with parent order. -/

namespace Lax902677Proofs.Compact.ClosingFields

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} {target ambient U : Finset V}
  {K M levels batches : ℕ} {A B c : ℤ}
  (F : ClosingFields (Fin levels × Fin batches) base target U K)
  (X : ExposedPacking parent base.used.toFinset U levels batches M)
  (L : TripleSupplies (Fin levels × Fin batches) base target ambient K A B c)

theorem schedule (hUse : ∀ v ∈ base.used, v ∈ target) (hAmbient : target ⊆ ambient) :
    TripleSchedule base (F.task X L) ambient K M A B c := by
  refine ⟨F.task_prepared X L,L.plan,?_,F.independent X L,?_,?_,L.positive,L.negative⟩
  · intro j
    exact Finset.union_subset ((F.sub_target X L j).trans hAmbient)
      ((F.optional_outside X L j).trans Finset.sdiff_subset)
  · intro j
    constructor
    · intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · rcases (F.required_iff X L j v).mp h with h|⟨i,h⟩
        · exact F.free v (X.domain j h)
        · exact F.fresh _ v h
      · exact fun hu => (Finset.mem_sdiff.mp (L.subset j h)).2 (hUse v hu)
    · intro v hv
      obtain ⟨i,hi⟩ := (F.restore_iff X L j v).mp hv
      exact F.temporary _ hi
  · intro j v hv
    rcases X.before j v (Finset.mem_toList.mp hv) with h|⟨i,hi,h⟩
    · exact Or.inl (List.mem_toFinset.mp h)
    · exact Or.inr ⟨i,hi,(F.required_iff X L i _).mpr (.inl h)⟩

include F X L in
theorem finish (hUse : ∀ v ∈ base.used, v ∈ target) (hAmbient : target ⊆ ambient)
    (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hOld : base.Balanced 0) (H : ℤ) (hH : 0 ≤ H)
    (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (saved boundary : Finset V) (hSaved : saved ⊆ target)
    (hCover : ∀ v ∈ target, v ∉ saved → v ∈ base.used ∨ v ∈ U ∨ ∃ i, v ∈ F.keys i)
    (hAway : ∀ v ∈ saved, v ∉ base.used ∧ v ∉ U ∧ ∀ i, v ∉ F.keys i)
    (hRestore : ∀ v, v ∈ boundary ↔ v ∈ base.temporary ∧ ¬ ∃ i, v ∈ F.restore i) :
    ∃ P : PartialRows parent root, RowPhase base P ambient target saved boundary (c^levels)
      (layerHeight ambient.card K M A B c H levels) := by
  apply (F.schedule X L hUse hAmbient).finish hc hAB hMoves (fun v hv => hAmbient (hUse _ hv))
    hOld H hH hB target saved boundary
  · intro v hv hs
    rcases hCover v hv hs with h|h|⟨⟨j,i⟩,hi⟩
    · exact Or.inl h
    · obtain ⟨j,hj⟩ := X.complete _ h
      exact Or.inr ⟨j,(F.required_iff X L _ _).mpr (.inl hj)⟩
    · exact Or.inr ⟨j,(F.required_iff X L _ _).mpr (.inr ⟨i,hi⟩)⟩
  · intro v hv
    obtain ⟨hb,hu,hk⟩ := hAway _ hv
    refine ⟨hb,?_⟩
    intro j hj
    rcases Finset.mem_union.mp hj with h|h
    · rcases (F.required_iff X L j v).mp h with h|⟨i,h⟩
      · exact hu (X.domain j h)
      · exact hk _ h
    · exact (Finset.mem_sdiff.mp (L.subset j h)).2 (hSaved hv)
  · intro v
    rw [hRestore]
    simp only [F.restore_iff X L,Prod.exists]

end Lax902677Proofs.Compact.ClosingFields

end

/-! ## Held Allocation -/

section

/-! A partition of the held forest into closing assignments and the
saved place supplies the entire ordinary layer execution. -/

namespace Lax902677Proofs.Compact

variable {V J : Type*} [Fintype V] [DecidableEq V]

structure HeldAllocation (J : Type*) (D : ParentDepth V) (base : PartialRows D.parent D.root)
    (target saved boundary : Finset V) (K : ℕ) where
  starts : Finset V
  keys : J × Fin 3 → Finset V
  restore : J × Fin 3 → Finset V
  prepared : ∀ i, ReusableClosing base (keys i) (restore i) K
  keysDisjoint : Pairwise (fun i j => Disjoint (keys i) (keys j))
  restoreDisjoint : Pairwise (fun i j => Disjoint (restore i) (restore j))
  targetKeys : ∀ i, keys i ⊆ target
  targetSaved : saved ⊆ target
  away : ∀ i, Disjoint saved (keys i)
  held : ∀ v, v ∈ D.heldRegion base.used.toFinset starts ↔ v ∈ saved ∨ ∃ i, v ∈ keys i
  temporary : ∀ i, restore i ⊆ base.temporary
  left : ∀ v, v ∈ boundary ↔ v ∈ base.temporary ∧ ¬ ∃ i, v ∈ restore i

namespace HeldAllocation

variable {D : ParentDepth V} {base : PartialRows D.parent D.root}
  {target saved boundary ambient : Finset V} {K : ℕ}

noncomputable def fields (R : HeldAllocation J D base target saved boundary K) :
    ClosingFields J base target (D.ordinaryRemaining target base.used.toFinset R.starts) K where
  keys := R.keys
  restore := R.restore
  prepared := R.prepared
  keysDisjoint := R.keysDisjoint
  restoreDisjoint := R.restoreDisjoint
  targetKeys := R.targetKeys
  fresh := fun i v hv hu => D.held_avoids_fixed ((R.held v).mpr (.inr ⟨i,hv⟩)) (List.mem_toFinset.mpr hu)
  temporary := R.temporary
  exposed := fun i => Finset.disjoint_left.mpr (fun v hv hk =>
    (D.mem_ordinaryRemaining.mp hv).2.2 ((R.held v).mpr (.inr ⟨i,hk⟩)))
  targetExposed := fun _ hv => (D.mem_ordinaryRemaining.mp hv).1
  free := fun _ hv he => (D.mem_ordinaryRemaining.mp hv).2.1 (List.mem_toFinset.mpr he)

set_option maxHeartbeats 600000 in
theorem finish {levels batches M : ℕ} (R : HeldAllocation (Fin (levels+1) × Fin batches)
      D base target saved boundary K)
    {A B c : ℤ} (L : TripleSupplies (Fin (levels+1) × Fin batches) base target ambient K A B c)
    (trunk : Finset V) (hg : D.root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, v ∉ D.heldRegion base.used.toFinset R.starts → v ∈ base.used)
    (hParent : ∀ v ∈ target, D.parent v ∈ target)
    (hBound : ∀ v, D.layer hg v ≤ levels+1)
    (hSize : (target \ base.used.toFinset).card ≤ batches*M)
    (hUse : ∀ v ∈ base.used, v ∈ target) (hAmbient : target ⊆ ambient)
    (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hOld : base.Balanced 0) (H : ℤ) (hH : 0 ≤ H)
    (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H) :
    ∃ P : PartialRows D.parent D.root, RowPhase base P ambient target saved boundary (c^(levels+1))
      (layerHeight ambient.card K M A B c H (levels+1)) := by
  have hSub : D.ordinaryRemaining target base.used.toFinset R.starts ⊆ target \ base.used.toFinset :=
    fun _ hv => Finset.mem_sdiff.mpr ⟨(D.mem_ordinaryRemaining.mp hv).1,(D.mem_ordinaryRemaining.mp hv).2.1⟩
  obtain ⟨X⟩ := D.exposed_packing target base.used.toFinset R.starts trunk hg
    (fun v hv hn => List.mem_toFinset.mpr (hTrunk v hv hn)) (fun v hv => Or.inl (hParent v hv)) hBound
    ((Finset.card_le_card hSub).trans hSize)
  apply R.fields.finish X L hUse hAmbient hc hAB hMoves hOld H hH hB saved boundary R.targetSaved _ _ R.left
  · intro v hv hn
    by_cases h : v ∈ base.used
    · exact Or.inl h
    by_cases hh : v ∈ D.heldRegion base.used.toFinset R.starts
    · exact Or.inr (Or.inr (((R.held v).mp hh).resolve_left hn))
    · exact Or.inr (Or.inl (D.mem_ordinaryRemaining.mpr ⟨hv,by simpa using h,hh⟩))
  · intro v hv
    have hh := (R.held v).mpr (.inl hv)
    exact ⟨fun h => D.held_avoids_fixed hh (List.mem_toFinset.mpr h),
      fun h => (D.mem_ordinaryRemaining.mp h).2.2 hh,fun i => Finset.disjoint_left.mp (R.away i) hv⟩

end HeldAllocation
end Lax902677Proofs.Compact

end
