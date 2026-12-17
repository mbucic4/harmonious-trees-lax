import Lax902677Proofs.Core.ArrowPatch
import Lax902677Proofs.Core.ClosingLayout
import Lax902677Proofs.Core.FreePacket
import Lax902677Proofs.Core.GraphClosingRound
import Lax902677Proofs.Core.HeldAllocation
import Lax902677Proofs.Core.HeldForestOrder
import Lax902677Proofs.Core.HeldRegions
import Lax902677Proofs.Core.IntervalPlaces
import Lax902677Proofs.Core.PreparedClosing
import Lax902677Proofs.Core.RestoreGap
import Lax902677Proofs.Core.SideActivation
import Lax902677Proofs.Core.SideEndpoints

/-! ## Side Seed Rows -/

section

/-! The side-path vertices supply positive-slope parents for the attached
forest and three negative-slope internal rows. -/

namespace Lax902677Proofs.Compact.SidePaths

open Lax902677Proofs.TwoRootedChains

def seed (c : ℕ) (a b : ℤ) (i : Fin 3) (j : Fin c) : RawRow :=
  ⟨(0,j.val+1),y c a b 0 i (j.val+1)⟩

def negativeOffsets (a b : ℤ) : List ℤ := List.ofFn (u a b 0)

theorem seed_evaluation (c : ℕ) (a b x w : ℤ) (i : Fin 3) (j : Fin c) :
    evalRaw w x (seed c a b i j) = y c a b x i (j.val+1) := by
  rw [y_affine c a b x i]
  simp [evalRaw,seed]

theorem seed_slope_positive (c : ℕ) (a b : ℤ) (i : Fin 3) (j : Fin c) :
    (seed c a b i j).coeff.1 = 0 ∧ 0 < (seed c a b i j).coeff.2 := by
  simp [seed]

private theorem cyclic_neighbours {i j : Fin 3} (h : i ≠ j) : i+1 = j ∨ j+1 = i := by
  fin_cases i <;> fin_cases j <;> simp_all

theorem seed_injective {c : ℕ} {a b : ℤ}
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j) :
    Function.Injective (fun s : Fin 3 × Fin c => seed c a b s.1 s.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have hJ := congrArg (fun r : RawRow => r.coeff.2) he
  have hJL : j = l := by
    apply Fin.ext
    change j.val+1 = l.val+1 at hJ
    omega
  subst l
  have hY := congrArg RawRow.offset he
  change y c a b 0 i (j.val+1) = y c a b 0 k (j.val+1) at hY
  by_cases h : i = k
  · subst k
    rfl
  · have hj : j.val+1 ≤ c := Nat.succ_le_of_lt j.isLt
    rcases cyclic_neighbours h with he|he
    · exact (hOffsets i _ (by omega) hj (he.symm ▸ hY.symm)).elim
    · exact (hOffsets k _ (by omega) hj (he.symm ▸ hY)).elim

theorem u_injective {a b x : ℤ} (hp : ∀ i, p a b i ≠ 0) :
    Function.Injective (u a b x) := by
  intro i j he
  by_contra h
  rcases cyclic_neighbours h with hn|hn
  · have hU : u a b x i+p a b i = u a b x j := (u_advance a b x i).trans (congrArg _ hn)
    exact hp i (by omega)
  · have hU : u a b x j+p a b j = u a b x i := (u_advance a b x j).trans (congrArg _ hn)
    exact hp j (by omega)

theorem negativeOffsets_nodup {a b : ℤ} (hp : ∀ i, p a b i ≠ 0) :
    (negativeOffsets a b).Nodup :=
  List.nodup_ofFn_ofInjective (u_injective hp)

theorem negative_evaluation_mem (a b x : ℤ) (i : Fin 3) :
    u a b x i ∈ (negativeOffsets a b).map (fun o => o-x) := by
  apply List.mem_map.mpr
  refine ⟨u a b 0 i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  rw [u_affine a b x i,u_affine a b 0 i]
  omega

theorem negative_evaluation (a b x : ℤ) (i : Fin 3) :
    (negativeOffsets a b).get (Fin.cast (by simp [negativeOffsets]) i)-x =
      u a b x i := by
  simp only [u_affine a b x i,negativeOffsets,List.get_ofFn]
  rw [sub_eq_add_neg,add_comm]
  congr 2

end Lax902677Proofs.Compact.SidePaths

end

/-! ## Side Forest -/

section

/-! Activate three short side passages and their attached forest as one
graph closing group. -/

namespace Lax902677Proofs.Compact.SidePaths.Place

noncomputable section

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {c : ℕ}
  (P : Place parent c)

def seedIndices (c : ℕ) : List (Fin 3 × Fin c) :=
  (Finset.univ : Finset (Fin 3 × Fin c)).toList

def seedKeys : List V := (seedIndices c).map (fun s => P.children s.1 s.2)

def seedRows (c : ℕ) (a b : ℤ) : List RawRow :=
  (seedIndices c).map (fun s => seed c a b s.1 s.2)

theorem seedRows_nodup {a b : ℤ}
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j) :
    (seedRows c a b).Nodup :=
  (Finset.nodup_toList _).map (seed_injective hOffsets)

theorem seedRows_positive (a b : ℤ) (r : RawRow) (h : r ∈ seedRows c a b) :
    r.coeff.1 = 0 ∧ 0 < r.coeff.2 := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp h
  exact seed_slope_positive c a b i j

variable {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def closingGroup (a b : ℤ)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (schedule : O.BoundaryOrderedForest P.seedKeys order) (hOrder : order ≠ []) : ClosingGroup :=
  ClosingForest.group schedule (seedRows c a b) (by simp [seedKeys,seedRows])
    (seedRows_nodup hOffsets) (seedRows_positive a b) hOrder

theorem install_closing_group (old : PartialRows parent root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (schedule : O.BoundaryOrderedForest P.seedKeys order) (hOrder : order ≠ [])
    (w x : ℤ)
    (hUp : ∀ i, P.upper i ∈ old.used ∧ old.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ old.temporary ∧ old.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup)
    (hKeyN : P.newVertices.Nodup) (hKeyFresh : ∀ v ∈ P.newVertices, v ∉ old.used)
    (hValN : ((P.sideRows a b x).map Prod.snd).Nodup)
    (hValFresh : ∀ t ∈ (P.sideRows a b x).map Prod.snd, t ∉ old.rows.map Prod.snd)
    (hDistinct : (order.map Subtype.val).Nodup)
    (hNewKeys : ∀ v ∈ order.map Subtype.val, v ∉ old.used ∧ v ∉ P.newVertices)
    (hChainN : ((P.closingGroup a b hOffsets schedule hOrder).chainLabels.map
      (evalRaw w x)).Nodup)
    (hChainFresh : ∀ t ∈ (P.closingGroup a b hOffsets schedule hOrder).chainLabels.map
        (evalRaw w x), t ∉ old.rows.map Prod.snd ∧ t ∉ (P.sideRows a b x).map Prod.snd) :
    ∃ Q : old.Patch, Q.newRows.map Prod.fst = P.newVertices ++ order.map Subtype.val ∧
      Q.newRows.map Prod.snd = (P.sideRows a b x).map Prod.snd ++
        (P.closingGroup a b hOffsets schedule hOrder).chainLabels.map (evalRaw w x) ∧
      Q.restore = P.lowerVertices.toFinset ∧ Q.newTemporary = ∅ ∧
      Q.Transfer [w] [evalRaw w x (P.closingGroup a b hOffsets schedule hOrder).terminal] := by
  obtain ⟨Q,hPreRows,hPreRestore,hPreTemp,hPre⟩ :=
    P.activate old hc a b x hUp hLow hLowN hKeyN hKeyFresh hValN hValFresh
  let g := P.closingGroup a b hOffsets schedule hOrder
  have hSeedLabels : P.seedKeys.map Q.apply.value = (seedRows c a b).map (evalRaw w x) := by
    simp only [seedKeys,seedRows,List.map_map,Function.comp_def]
    apply List.map_congr_left
    rintro ⟨i,j⟩ _
    rw [seed_evaluation]
    exact Q.value_added _ _ (hPreRows.symm ▸ P.sideRows_child_mem a b x i j)
  have hSeedsReady (v : V) (hv : v ∈ P.seedKeys) : v ∈ Q.apply.used := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hv
    rw [Q.used_append,hPreRows]
    exact List.mem_append_right _
      (List.mem_map_of_mem (f := Prod.fst) (P.sideRows_child_mem a b x i j))
  have hOrderReady (v : V) (hv : v ∈ order.map Subtype.val) : v ∉ Q.apply.used := by
    rw [Q.used_append,hPreRows,P.row_keys,List.mem_append]
    exact not_or_intro (hNewKeys v hv).1 (hNewKeys v hv).2
  have hValReady (t : ℤ) (ht : t ∈ g.chainLabels.map (evalRaw w x)) :
      t ∉ Q.apply.rows.map Prod.snd := by
    rw [Q.values_append,hPreRows,List.mem_append]
    exact not_or_intro (hChainFresh t ht).1 (hChainFresh t ht).2
  obtain ⟨R,hForestKeys,hForestVals,hRestore,hTemp,hCols⟩ :=
    ClosingForest.exists_forest_patch Q.apply hActual schedule (seedRows c a b) w x
      hSeedLabels hSeedsReady hDistinct hOrderReady hChainN hValReady
  have hTransfer : R.Transfer [w] [evalRaw w x g.terminal] :=
    PartialRows.Patch.forest_transfer R _ w x hRestore hForestVals hCols
  refine ⟨Q.compose R,?_,?_,?_,?_,?_⟩
  · change (Q.newRows ++ R.newRows).map Prod.fst = _
    rw [List.map_append,hForestKeys,hPreRows,P.row_keys]
  · change (Q.newRows ++ R.newRows).map Prod.snd = _
    rw [List.map_append,hForestVals,hPreRows]
    rfl
  · change Q.restore ∪ (R.restore ∩ old.temporary) = _
    rw [hPreRestore,hRestore,Finset.empty_inter,Finset.union_empty]
  · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
    rw [hPreTemp,hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
  · simpa only [List.nil_append] using PartialRows.Patch.transfer_compose hPre hTransfer

end

end Lax902677Proofs.Compact.SidePaths.Place

end

/-! ## Prepared Side -/

section

/-! Prepare a triple of side passages and their bounded attached forest
for the signed placement used in a closing round. -/

namespace Lax902677Proofs.Compact.SidePaths.Place

noncomputable section

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {c : ℕ}
  (P : Place parent c)

private theorem seedMem (a b : ℤ) (i : Fin 3) (j : Fin c) :
    seed c a b i j ∈ seedRows c a b :=
  List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (i,j)))

private theorem seedValueMem (a b w x : ℤ) (i : Fin 3) (j : Fin c) :
    y c a b x i (j.val+1) ∈ (seedRows c a b).map (evalRaw w x) := by
  rw [← seed_evaluation c a b x w i j]
  exact List.mem_map_of_mem (seedMem a b i j)

theorem sideValueMem (a b w x : ℤ) {z : ℤ} (hz : z ∈ (P.sideRows a b x).map Prod.snd) :
    z ∈ (seedRows c a b).map (evalRaw w x) ∨
      z ∈ (negativeOffsets a b).map (fun o => o-x) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  rcases P.sideRows_classify a b x hr with ⟨i,rfl⟩|⟨i,j,rfl⟩
  · exact Or.inr (negative_evaluation_mem a b x i)
  · exact Or.inl (seedValueMem a b w x i j)

theorem sideValuesNodup (a b w x : ℤ)
    (hP : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hKeys : P.newVertices.Nodup) (hSeedN : ((seedRows c a b).map (evalRaw w x)).Nodup)
    (hDisjoint : ((seedRows c a b).map (evalRaw w x)).Disjoint
      ((negativeOffsets a b).map (fun o => o-x))) :
    ((P.sideRows a b x).map Prod.snd).Nodup := by
  have hN : (P.sideRows a b x).Nodup := by
    apply List.Nodup.of_map Prod.fst
    rwa [P.row_keys]
  apply (List.nodup_map_iff_inj_on hN).mpr
  intro r hr s hs he
  rcases P.sideRows_classify a b x hr with ⟨i,rfl⟩|⟨i,j,rfl⟩
  · rcases P.sideRows_classify a b x hs with ⟨k,rfl⟩|⟨k,l,rfl⟩
    · have hh := u_injective hP he
      subst k
      rfl
    · change u a b x i = y c a b x k (l.val+1) at he
      exact (hDisjoint (seedValueMem a b w x k l) (he ▸ negative_evaluation_mem a b x i)).elim
  · rcases P.sideRows_classify a b x hs with ⟨k,rfl⟩|⟨k,l,rfl⟩
    · change y c a b x i (j.val+1) = u a b x k at he
      exact (hDisjoint (seedValueMem a b w x i j) (he.symm ▸ negative_evaluation_mem a b x k)).elim
    · have hRawEq : evalRaw w x (seed c a b i j) = evalRaw w x (seed c a b k l) := by
        rwa [seed_evaluation,seed_evaluation]
      have hPair : (i,j) = (k,l) :=
        seed_injective hOffsets (a₁ := (i,j)) (a₂ := (k,l))
          (List.inj_on_of_nodup_map hSeedN (seedMem a b i j) (seedMem a b k l) hRawEq)
      have hIJ := congrArg Prod.fst hPair
      have hKL := congrArg Prod.snd hPair
      cases hIJ
      cases hKL
      rfl

variable {T : SimpleGraph V} {O : RootedOrientation T root}
  {order : List {v : V // v ≠ root}}

def prepareClosing (base : PartialRows parent root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hNonzero : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (schedule : O.BoundaryOrderedForest P.seedKeys order) (hOrder : order ≠ [])
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup) (hKeyN : P.newVertices.Nodup)
    (hDistinct : (order.map Subtype.val).Nodup)
    (hDisjoint : (order.map Subtype.val).Disjoint P.newVertices) :
    PreparedClosing base where
  group := P.closingGroup a b hOffsets schedule hOrder
  negative := negativeOffsets a b
  negative_nodup := negativeOffsets_nodup hNonzero
  keys := (P.newVertices ++ order.map Subtype.val).toFinset
  restore := P.lowerVertices.toFinset
  install := by
    intro w x K reserved old hKeep hBase hKeyFresh hRes hValN hValFresh
    let g := P.closingGroup a b hOffsets schedule hOrder
    let seedValues := (seedRows c a b).map (evalRaw w x)
    let chainValues := g.chainLabels.map (evalRaw w x)
    let negValues := (negativeOffsets a b).map (fun o => o-x)
    have hRows : preparedValues g (negativeOffsets a b) w x = (seedValues ++ chainValues) ++ negValues := by
      simp [preparedValues,ClosingGroup.rows,seedValues,chainValues,negValues]
      rfl
    have hPlan : ((seedValues ++ chainValues) ++ negValues).Nodup := hRows ▸ hValN
    have hFresh (z : ℤ) (hz : z ∈ (seedValues ++ chainValues) ++ negValues) :
        z ∉ old.rows.map Prod.snd := hValFresh z (hRows.symm ▸ hz)
    have hN := List.nodup_append.mp hPlan
    have hS := List.nodup_append.mp hN.1
    have hValFresh' (z : ℤ) (hz : z ∈ (P.sideRows a b x).map Prod.snd) :
        z ∉ old.rows.map Prod.snd := by
      rcases P.sideValueMem a b w x hz with h|h
      · exact hFresh z (List.mem_append_left _ (List.mem_append_left _ h))
      · exact hFresh z (List.mem_append_right _ h)
    have hPlanDisjoint : seedValues.Disjoint negValues := by
      intro z hs hn
      exact hN.2.2 _ (List.mem_append_left _ hs) _ hn rfl
    have hN' := P.sideValuesNodup a b w x hNonzero hOffsets hKeyN hS.1 hPlanDisjoint
    obtain ⟨Q,hQKey,hQVal,hQRes,hQTemp,hQTransfer⟩ := P.install_closing_group old hActual hc a b
      hOffsets schedule hOrder w x
      (fun i => ⟨(hKeep _ (hUp i).1).1,((hKeep _ (hUp i).1).2).trans (hUp i).2⟩)
      (fun i => ⟨hRes (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)),
        ((hKeep _ (hLow i).1).2).trans (hLow i).2⟩)
      hLowN hKeyN (fun v hv => hKeyFresh v (List.mem_toFinset.mpr (List.mem_append_left _ hv)))
      hN' hValFresh' hDistinct (fun v hv =>
        ⟨hKeyFresh v (List.mem_toFinset.mpr (List.mem_append_right _ hv)),fun h => hDisjoint hv h⟩)
      hS.2.1 (fun z hz => ⟨hFresh z (List.mem_append_left _ (List.mem_append_right _ hz)),fun h => by
        rcases P.sideValueMem a b w x h with h|h
        · exact hS.2.2 _ h _ hz rfl
        · exact hN.2.2 _ (List.mem_append_right _ hz) _ h rfl⟩)
    refine ⟨Q,congrArg List.toFinset hQKey,hQRes,hQTemp,hQTransfer,?_⟩
    intro z hz
    apply Or.inl
    change z ∈ preparedValues g (negativeOffsets a b) w x
    rw [hRows]
    rcases List.mem_append.mp (hQVal ▸ hz) with hs|hf
    · rcases P.sideValueMem a b w x hs with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_append_right _ hf)

end

end Lax902677Proofs.Compact.SidePaths.Place

end

/-! ## Held Side -/

section

/-! The side-path seeds hold exactly the remaining descendants up to
their already assigned successor boundaries. -/

namespace Lax902677Proofs.Compact.SidePaths.Place

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {root : V}
  {c : ℕ} (P : Place parent c)

theorem mem_newVertices_seed_or_first {v : V} :
    v ∈ P.newVertices ↔ v ∈ P.seedKeys ∨ ∃ i, P.first i = v := by
  rw [← P.row_keys 0 0 0]
  constructor
  · intro hv
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hv
    rcases P.sideRows_classify 0 0 0 hr with ⟨i,rfl⟩|⟨i,j,rfl⟩
    · exact Or.inr ⟨i,he⟩
    · exact Or.inl (List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),he⟩)
  · rintro (h|⟨i,rfl⟩)
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (P.sideRows_child_mem 0 0 0 i j)
    · exact List.mem_map_of_mem (P.sideRows_first_mem 0 0 0 i)

variable {base : PartialRows parent root} {T : SimpleGraph V} (O : RootedOrientation T root)
  (depth : ParentDepth V)

theorem prepare_held_side_data (hParent : depth.parent = parent)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hNonzero : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup) (hKeyN : P.newVertices.Nodup)
    (hFreshSeeds : ∀ v ∈ P.seedKeys, v ∉ base.used)
    (hFirstOutside : ∀ i, P.first i ∉ depth.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (hExtra : ∃ v, v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys) :
    ∃ Q : PreparedClosing base, Q.negative = negativeOffsets a b ∧
      Q.restore = P.lowerVertices.toFinset ∧ Q.group.seeds = seedRows c a b ∧
      Q.group.seeds.length + Q.group.shifts.length + Q.negative.length = Q.keys.card ∧
      (∀ v, v ∈ Q.keys ↔ (∃ i, P.first i = v) ∨
        v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset) := by
  let fixed := base.used.toFinset
  have hRootFixed : root ∈ fixed := List.mem_toFinset.mpr base.root_used
  obtain ⟨order,⟨schedule⟩,hDistinct,hOrder⟩ :=
    depth.exists_held_forest_order O fixed P.seedKeys hRootFixed (fun v => hParent.symm ▸ hActual v)
  have hNonempty : order ≠ [] := by
    obtain ⟨v,hv,hs⟩ := hExtra
    have hh := (hOrder v).mpr ⟨hv,hs⟩
    intro he
    simp [he] at hh
  have hDis : (order.map Subtype.val).Disjoint P.newVertices := by
    intro v hv hn
    obtain ⟨hm,hSeed⟩ := (hOrder v).mp hv
    rcases P.mem_newVertices_seed_or_first.mp hn with hs|⟨i,rfl⟩
    · exact hSeed hs
    · exact hFirstOutside i hm
  let Q := P.prepareClosing base hActual hc a b hNonzero hOffsets schedule hNonempty hUp hLow
    hLowN hKeyN hDistinct hDis
  refine ⟨Q,rfl,rfl,rfl,?_,?_⟩
  · have hn : (P.newVertices ++ order.map Subtype.val).Nodup :=
      List.nodup_append.mpr ⟨hKeyN,hDistinct,fun _ ha _ hb he => hDis hb (he ▸ ha)⟩
    change (seedRows c a b).length+(rawShifts (seedRows c a b) rawStart schedule.parents).length+
      (negativeOffsets a b).length = (P.newVertices ++ order.map Subtype.val).toFinset.card
    rw [rawShifts_length,List.toFinset_card_of_nodup hn,List.length_append,List.length_map]
    simp [seedRows,seedIndices,negativeOffsets,newVertices,threeLists,
      RootedOrientation.BoundaryOrderedForest.parents]
    <;> omega
  intro v
  change v ∈ (P.newVertices ++ order.map Subtype.val).toFinset ↔ _
  rw [List.mem_toFinset,List.mem_append,P.mem_newVertices_seed_or_first,hOrder]
  constructor
  · rintro ((hs|hs)|⟨hv,_⟩)
    · exact Or.inr (depth.held_not_fixed_start (List.mem_toFinset.mpr hs)
        (fun h => hFreshSeeds v hs (List.mem_toFinset.mp h)))
    · exact Or.inl hs
    · exact Or.inr hv
  · rintro (h|h)
    · exact Or.inl (Or.inr h)
    · by_cases hs : v ∈ P.seedKeys
      · exact Or.inl (Or.inl hs)
      · exact Or.inr ⟨h,hs⟩

theorem prepare_held_side (hParent : depth.parent = parent)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hNonzero : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup) (hKeyN : P.newVertices.Nodup)
    (hFreshSeeds : ∀ v ∈ P.seedKeys, v ∉ base.used)
    (hFirstOutside : ∀ i, P.first i ∉ depth.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (hExtra : ∃ v, v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys) :
    ∃ Q : PreparedClosing base, Q.negative = negativeOffsets a b ∧
      Q.restore = P.lowerVertices.toFinset ∧
      (∀ v, v ∈ Q.keys ↔ (∃ i, P.first i = v) ∨
        v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset) := by
  obtain ⟨Q,hN,hR,_,_,hK⟩ := P.prepare_held_side_data O depth hParent hActual hc a b hNonzero
    hOffsets hUp hLow hLowN hKeyN hFreshSeeds hFirstOutside hExtra
  exact ⟨Q,hN,hR,hK⟩

end Lax902677Proofs.Compact.SidePaths.Place

end

/-! ## Bare Forest -/

section

/-! Activate the middle edge of a bare interval and restore the two
adjacent paths. The bridges protect all preselected closing sites. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains

def bareSeed : RawRow := ⟨(0,1),0⟩

def bareClosingGroup : ClosingGroup where
  seeds := [bareSeed]
  shifts := [bareSeed]
  seeds_nodup := by simp
  seeds_coeff := by simp [bareSeed]
  nonempty := by simp
  earlier := ⟨List.mem_cons_self,trivial⟩

theorem bareClosing_terminal (w x : ℤ) :
    evalRaw w x bareClosingGroup.terminal = w+x := by
  simp [bareClosingGroup,ClosingGroup.terminal,rawStart,rawAdd,output,evalRaw,bareSeed,plus,start]

namespace PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem install_bare_closing_group (P : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hNew : ∀ v ∈ [head,spare] ++ left ++ right, v ∉ P.used)
    (hp : p ∈ P.used) (hq : q ∈ P.temporary)
    (hp₀ : P.value p ≠ 0) (hq₀ : P.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a))
    (w x : ℤ) (hXw : x ≠ w) (hw : w ∉ P.rows.map Prod.snd) (hx : x ∉ P.rows.map Prod.snd)
    (protect : Finset ℤ) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = [head,spare] ++ left ++ right ∧
      Q.restore = {q} ∧ Q.newTemporary = ∅ ∧
      Q.Transfer [w] [evalRaw w x bareClosingGroup.terminal] ∧
      (∀ t ∈ Q.newRows.map Prod.snd, t = x ∨ t = w ∨
        (t ∉ protect ∧ |t| ≤
          5*((20*(10+(P.rows.map Prod.snd).toFinset.card+24+protect.card)+1 : ℕ) : ℤ) +
            6*(|P.value p|+|P.value q|+|x|+|w|))) := by
  classical
  have hqUsed := (P.temporary_used q hq).1
  have hHeadFresh : head ∉ P.used := hNew _ (by simp)
  have hSpareFresh : spare ∉ P.used := hNew _ (by simp)
  have hTwo := (List.nodup_append.mp (List.nodup_append.mp hKeys).1).1
  have hNe : spare ≠ head := by simpa [List.nodup_cons,ne_comm] using hTwo
  let F := FreePacket.real P head spare hHeadFresh hNe hEdge
  obtain ⟨Q,hQR,hQRest,hQTemp,hQT,hQValues⟩ :=
    F.install x (by simpa [F,FreePacket.real] using hx)
  have hQRows : Q.newRows = [(head,x)] := by simpa [F,FreePacket.real,FreePacket.translated] using hQR
  have hQUsed : Q.apply.used = P.used ++ [head] := by rw [Q.used_append,hQRows]; rfl
  have hQHead : Q.apply.value head = x :=
    Q.value_added _ _ (hQRows.symm ▸ List.mem_cons_self)
  have hQTemp' : Q.apply.temporary = P.temporary ∪ {head} := by
    change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [hQRest,Finset.sdiff_empty,hQTemp]
    rfl
  have hWQ : w ∉ Q.apply.rows.map Prod.snd := by
    rw [Q.values_append,hQRows]
    simpa [hw,Ne.symm hXw]
  have hQSpare : spare ∉ Q.apply.used := by rw [hQUsed]; simpa [hSpareFresh,hNe]
  have hQHeadUsed : head ∈ Q.apply.used := by rw [hQUsed]; simp
  let edges := [(w,w+x)]
  obtain ⟨R,hRK,hRV,hRRest,hRTemp,hRC⟩ := Q.apply.exists_arrow_patch [spare] (by simp)
    (by simpa using hQSpare) (by simpa [hEdge] using hQHeadUsed) edges
    (by simp [edges,hEdge,hQHead]) (by simp [edges]) (by simpa [edges] using hWQ)
  have hRKeys : R.newRows.map Prod.fst = [spare] := List.perm_singleton.mp hRK
  have hRValues : R.newRows.map Prod.snd = [w] := hRV
  have hRTransfer : R.Transfer [w] [w+x] :=
    R.arrow_transfer edges hRRest hRV hRC (by simp [edges])
  have hRUsed : R.apply.used = (P.used ++ [head]) ++ [spare] := by
    rw [R.used_append,hQUsed,hRKeys]
  have hRTemp' : R.apply.temporary = P.temporary ∪ {head} := by
    change (Q.apply.temporary \ R.restore) ∪ R.newTemporary = _
    rw [hRRest,Finset.sdiff_empty,hRTemp,Finset.union_empty,hQTemp']
  have hRHead : R.apply.value head = x := (R.value_kept _ hQHeadUsed).trans hQHead
  have hRSpare : R.apply.value spare = w := by
    have he : spare ∈ R.newRows.map Prod.fst := hRKeys.symm ▸ List.mem_cons_self
    obtain ⟨⟨v,z⟩,hz,rfl⟩ := List.mem_map.mp he
    have hwz : z ∈ R.newRows.map Prod.snd := List.mem_map_of_mem hz
    rw [hRValues] at hwz
    rcases List.mem_singleton.mp hwz with rfl
    exact R.value_added _ _ hz
  have hRLeftFresh (v : V) (hv : v ∈ left) : v ∉ R.apply.used := by
    rw [hRUsed,List.append_assoc]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hNew v (List.mem_append_left _ (List.mem_append_right _ hv)) h
    · exact (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.2 v h v hv rfl
  have hRp : p ∈ R.apply.used := by rw [hRUsed]; exact List.mem_append_left _ (List.mem_append_left _ hp)
  have hRh : head ∈ R.apply.temporary := by rw [hRTemp']; simp
  have hRp₀ : R.apply.value p ≠ 0 := by
    rw [R.value_kept p (by rw [hQUsed]; exact List.mem_append_left _ hp),Q.value_kept _ hp]
    exact hp₀
  have hRh₀ : R.apply.value head ≠ 0 := by
    rw [hRHead]
    exact fun h => hx (h ▸ by simpa only [P.root_value] using P.value_mem_rows P.root_used)
  obtain ⟨L,hLK,hLR,hLT,hLTransfer,hLBound⟩ := R.apply.exists_restore_short_gap_transfer left
    (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.1 hRLeftFresh hRp hRh
    hRp₀ hRh₀ hLeft hLeftLen protect
  have hLUsed : L.apply.used = (P.used ++ [head] ++ [spare]) ++ left := by
    rw [L.used_append,hRUsed,hLK]
  have hLTemp : L.apply.temporary = P.temporary := by
    change ((R.apply.temporary \ L.restore) ∪ L.newTemporary) = _
    rw [hRTemp',hLR,hLT,Finset.union_empty]
    ext v
    have hh : head ∉ P.temporary := fun h => hHeadFresh (P.temporary_used _ h).1
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton]
    constructor
    · intro h
      exact h.1.resolve_right h.2
    · intro h
      exact ⟨Or.inl h,fun e => hh (e ▸ h)⟩
  have hFreshRight (v : V) (hv : v ∈ right) : v ∉ L.apply.used := by
    rw [hLUsed,List.append_assoc P.used,List.append_assoc P.used]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hNew v (List.mem_append_right _ hv) h
    · exact (List.nodup_append.mp hKeys).2.2 _ (by
        simpa only [List.singleton_append,List.cons_append,List.nil_append] using h) v hv rfl
  have hRspare : spare ∈ R.apply.used := by rw [hRUsed]; simp
  have hLspare : spare ∈ L.apply.used := by rw [L.used_append]; exact List.mem_append_left _ hRspare
  have hLspare₀ : L.apply.value spare ≠ 0 := by
    rw [L.value_kept _ hRspare,hRSpare]
    exact fun h => hw (h ▸ by simpa only [P.root_value] using P.value_mem_rows P.root_used)
  have hQq : q ∈ Q.apply.used := by rw [hQUsed]; exact List.mem_append_left _ hqUsed
  have hRq : q ∈ R.apply.used := by rw [R.used_append]; exact List.mem_append_left _ hQq
  have hLq₀ : L.apply.value q ≠ 0 := by
    rw [L.value_kept _ hRq,R.value_kept _ hQq,Q.value_kept _ hqUsed]
    exact hq₀
  obtain ⟨U,hUK,hUR,hUT,hUTransfer,hUBound⟩ := L.apply.exists_restore_short_gap_transfer right
    (List.nodup_append.mp hKeys).2.1 hFreshRight hLspare (hLTemp.symm ▸ hq)
    hLspare₀ hLq₀ hRight hRightLen protect
  have hValueCard (W : PartialRows parent root) :
      (W.rows.map Prod.snd).toFinset.card = W.used.length := by
    rw [List.toFinset_card_of_nodup W.values_nodup]
    simp [PartialRows.used]
  have hRCard : (R.apply.rows.map Prod.snd).toFinset.card =
      (P.rows.map Prod.snd).toFinset.card+2 := by
    rw [hValueCard,hValueCard,hRUsed]
    simp
  have hLCard : (L.apply.rows.map Prod.snd).toFinset.card =
      (P.rows.map Prod.snd).toFinset.card+12 := by
    rw [hValueCard,hValueCard,hLUsed]
    simp [hLeftLen]
  have hRpValue : R.apply.value p = P.value p := by
    rw [R.value_kept p (by rw [hQUsed]; exact List.mem_append_left _ hp),Q.value_kept _ hp]
  have hLqValue : L.apply.value q = P.value q := by
    rw [L.value_kept _ hRq,R.value_kept _ hQq,Q.value_kept _ hqUsed]
  have hLspareValue : L.apply.value spare = w := by rw [L.value_kept _ hRspare,hRSpare]
  let Z := Q.compose (R.compose (L.compose U))
  have hLRestore : (L.compose U).restore = {head} ∪ {q} := by
    change L.restore ∪ (U.restore ∩ R.apply.temporary) = _
    rw [hLR,hUR,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr
      (by rw [hRTemp']; exact Finset.mem_union_left _ hq))]
  have hRRestore : (R.compose (L.compose U)).restore = {head} ∪ {q} := by
    change R.restore ∪ ((L.compose U).restore ∩ Q.apply.temporary) = _
    rw [hRRest,Finset.empty_union,hLRestore,Finset.inter_eq_left.mpr]
    rw [hQTemp']
    simp only [Finset.union_subset_iff,Finset.singleton_subset_iff,Finset.mem_union]
    exact ⟨Or.inr (Finset.mem_singleton_self _),Or.inl hq⟩
  refine ⟨Z,?_,?_,?_,?_,?_⟩
  · change (Q.newRows ++ (R.newRows ++ (L.newRows ++ U.newRows))).map Prod.fst = _
    rw [List.map_append,List.map_append,List.map_append,hQRows,hRKeys,hLK,hUK,List.append_assoc]
    rfl
  · change Q.restore ∪ ((R.compose (L.compose U)).restore ∩ P.temporary) = _
    rw [hQRest,Finset.empty_union,hRRestore]
    ext v
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨he|he,hp⟩
      · subst v
        exact (hHeadFresh (P.temporary_used _ hp).1).elim
      · exact he
    · rintro rfl
      exact ⟨Or.inr rfl,hq⟩
  · change (Q.newTemporary \ (R.compose (L.compose U)).restore) ∪
      ((R.newTemporary \ (L.compose U).restore) ∪
        ((L.newTemporary \ U.restore) ∪ U.newTemporary)) = _
    rw [hQTemp,hRRestore,hRTemp,hLT,hUT]
    rw [show F.temporary = {head} from rfl]
    simp
  · rw [bareClosing_terminal]
    have hBoth := PartialRows.Patch.transfer_compose hLTransfer hUTransfer
    have hRBoth := PartialRows.Patch.transfer_compose hRTransfer hBoth
    simpa only [List.append_nil,List.nil_append] using PartialRows.Patch.transfer_compose hQT hRBoth
  · intro v hv
    change v ∈ (Q.newRows ++ (R.newRows ++ (L.newRows ++ U.newRows))).map Prod.snd at hv
    simp only [List.map_append,hQRows,List.map_cons,List.map_nil,hRValues,List.mem_append,
      List.mem_singleton] at hv
    rcases hv with rfl|(rfl|hl|hu)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨hFresh,hBound⟩ := hLBound _ hl
      rw [hRCard,hRpValue,hRHead] at hBound
      exact Or.inr (Or.inr ⟨hFresh,hBound.trans (by
        push_cast
        linarith [abs_nonneg (P.value q),abs_nonneg w])⟩)
    · obtain ⟨hFresh,hBound⟩ := hUBound _ hu
      rw [hLCard,hLspareValue,hLqValue] at hBound
      exact Or.inr (Or.inr ⟨hFresh,hBound.trans (by
        push_cast
        linarith [abs_nonneg (P.value p),abs_nonneg x])⟩)

end PartialRows

end Lax902677Proofs.Compact

end

/-! ## Prepared Bare -/

section

/-! Prepare a bare interval for placement by a closing round. -/

namespace Lax902677Proofs.Compact.PartialRows

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem bare_prepared_values (w x : ℤ) :
    preparedValues bareClosingGroup [] w x = [x,w] := by
  simp [preparedValues,bareClosingGroup,ClosingGroup.rows,ClosingGroup.chainLabels,
    RootedChains.labels,rawStart,bareSeed,evalRaw,RootedChains.start]

def prepareBareClosing (base : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hp : p ∈ base.used) (hq : q ∈ base.used)
    (hp₀ : base.value p ≠ 0) (hq₀ : base.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a)) :
    PreparedClosing base where
  group := bareClosingGroup
  negative := []
  negative_nodup := List.nodup_nil
  keys := ([head,spare] ++ left ++ right).toFinset
  restore := {q}
  install := by
    intro w x K reserved old hKeep hBase hKeyFresh hRes hValN hValFresh
    have hTemp : q ∈ old.temporary := hRes (Finset.mem_singleton_self _)
    have hPX := hKeep p hp
    have hQX := hKeep q hq
    have hhValN : ([x,w] : List ℤ).Nodup := bare_prepared_values _ _ ▸ hValN
    have hNe : x ≠ w := by simpa using hhValN
    have hX : x ∉ old.rows.map Prod.snd := hValFresh x
      ((bare_prepared_values w x).symm ▸ List.mem_cons_self)
    have hW : w ∉ old.rows.map Prod.snd := hValFresh w
      ((bare_prepared_values w x).symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨Q,hQKeys,hQRes,hQTemp,hQT,hQB⟩ := old.install_bare_closing_group left right hKeys
      hLeftLen hRightLen (fun v hv => hKeyFresh v (List.mem_toFinset.mpr hv))
      hPX.1 hTemp (hPX.2.symm ▸ hp₀) (hQX.2.symm ▸ hq₀) hEdge hLeft hRight w x
      hNe hW hX reserved
    refine ⟨Q,congrArg List.toFinset hQKeys,hQRes,hQTemp,hQT,?_⟩
    intro a ha
    rw [bare_prepared_values]
    rcases hQB a ha with rfl|rfl|⟨hFresh,hBound⟩
    · exact Or.inl List.mem_cons_self
    · exact Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact Or.inr ⟨hFresh,hBound.trans (by
        rw [hPX.2,hQX.2]
        have hPBound := hBase _ (base.value_mem_rows hp)
        have hQBound := hBase _ (base.value_mem_rows hq)
        unfold auxiliaryClosingBound
        linarith)⟩

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Bare Geometry -/

section

/-! A concrete 24-edge place supplies the vertices and two bridges of
the bare gadget. -/

namespace Lax902677Proofs.Compact.PathPlace

variable {V : Type*} {parent : V → V} (P : PathPlace parent)

theorem atPos_injective {i j : ℕ} (hi : i < 25) (hj : j < 25)
    (h : P.atPos i = P.atPos j) : i = j := by
  have hFin := P.injective h
  simpa only [atPos,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val hFin

def bareInternal : List V := [P.atPos 12,P.atPos 13] ++ P.middleVertices 1 ++ P.middleVertices 13

theorem bareInternal_perm :
    P.bareInternal.Perm ((List.range 22).map (fun i => P.atPos (i+2))) := by
  have hIndex : ([12,13] ++ (List.range 10).map (fun i => 1+i+1) ++
    (List.range 10).map (fun i => 13+i+1)).Perm ((List.range 22).map (fun i => i+2)) := by decide
  simpa only [bareInternal,middleVertices,List.map_append,List.map_cons,List.map_nil,List.map_map,
    Function.comp_def] using hIndex.map P.atPos

theorem bareInternal_nodup : P.bareInternal.Nodup := by
  apply P.bareInternal_perm.nodup_iff.mpr
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj he
  have hI := List.mem_range.mp hi
  have hJ := List.mem_range.mp hj
  have hEq := P.atPos_injective (by omega) (by omega) he
  omega

theorem mem_bareInternal {v : V} :
    v ∈ P.bareInternal ↔ ∃ i, 2 ≤ i ∧ i ≤ 23 ∧ P.atPos i = v := by
  rw [P.bareInternal_perm.mem_iff,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i+2,by omega,?_,rfl⟩
    have := List.mem_range.mp hi
    omega
  · rintro ⟨i,hi,hj,rfl⟩
    refine ⟨i-2,List.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel hi]

def prepareBare [DecidableEq V] {root : V} (old : PartialRows parent root)
    (hp : P.atPos 1 ∈ old.used) (hq : P.atPos 24 ∈ old.used)
    (hp₀ : old.value (P.atPos 1) ≠ 0) (hq₀ : old.value (P.atPos 24) ≠ 0) :
    PreparedClosing old :=
  old.prepareBareClosing (P.middleVertices 1) (P.middleVertices 13) P.bareInternal_nodup
    (by simp [middleVertices]) (by simp [middleVertices]) hp hq hp₀ hq₀
    P.bare_middle_edge P.bare_first_gap P.bare_second_gap

end Lax902677Proofs.Compact.PathPlace

end

/-! ## Bare Held -/

section

/-! A bare interval holds exactly its twenty-two internal vertices. -/

namespace Lax902677Proofs.Compact.PathPlace

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V}
  (P : PathPlace parent) (depth : ParentDepth V)

theorem bare_held_exact (B : P.Bare) (hParent : depth.parent = parent)
    (fixed : Finset V) (hRoot : depth.root ∈ fixed)
    (hInterior : ∀ v ∈ P.bareInternal, v ∉ fixed) (hEnd : P.atPos 24 ∈ fixed) :
    depth.heldRegion fixed ({P.atPos 2} : Finset V) = {v | v ∈ P.bareInternal} := by
  ext v
  constructor
  · apply depth.heldRegion_subset (region := {v | v ∈ P.bareInternal}) _ _
    · intro w hw
      rcases Finset.mem_singleton.mp hw with rfl
      exact P.mem_bareInternal.mpr ⟨2,by decide,by decide,rfl⟩
    · intro w hD hFix hp
      obtain ⟨i,hi,hj,he⟩ := P.mem_bareInternal.mp hp
      rw [hParent] at he
      have hW := B.no_side_child i hi hj w he.symm
      by_cases hI : i = 23
      · subst i
        exact (hFix (hW.symm ▸ hEnd)).elim
      · exact P.mem_bareInternal.mpr ⟨i+1,by omega,by omega,hW.symm⟩
  · intro hv
    obtain ⟨i,hi,hj,rfl⟩ := P.mem_bareInternal.mp hv
    have hI : ∀ j, 2 ≤ j → j ≤ 23 → P.atPos j ∈ depth.heldRegion fixed ({P.atPos 2} : Finset V) := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hLo hHi
        have hN : P.atPos j ∉ fixed := hInterior _ (P.mem_bareInternal.mpr ⟨j,hLo,hHi,rfl⟩)
        by_cases hJ : j = 2
        · subst j
          exact depth.held_not_fixed_start (Finset.mem_singleton_self _) hN
        · have hd : 0 < depth.depth (P.atPos j) :=
            Nat.pos_of_ne_zero (fun h => hN ((depth.eq_root _ h).symm ▸ hRoot))
          have hp : depth.parent (P.atPos j) = P.atPos (j-1) := by
            rw [hParent]
            have h := P.adjacent_positions (i := j-1) (by omega)
            rwa [show j-1+1 = j by omega] at h
          exact depth.parent_held_of_not_fixed hN hd
            (hp.symm ▸ ih (j-1) (by omega) (by omega) (by omega))
    exact hI i hi hj

end Lax902677Proofs.Compact.PathPlace

end

/-! ## Window Scales -/

section

/-! Common scaling of the two endpoint constructions. -/

namespace Lax902677Proofs.Compact

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def windowWidth (K : ℕ) := 6 + (3*K + 2^(3*K)*(2*K+2))

theorem PathPlace.reusable_bare (P : PathPlace parent) (base : PartialRows parent root)
    (hp : P.atPos 1 ∈ base.used) (hq : P.atPos 24 ∈ base.used)
    (hp₀ : base.value (P.atPos 1) ≠ 0) (hq₀ : base.value (P.atPos 24) ≠ 0) (K : ℕ) :
    ReusableClosing base P.bareInternal.toFinset {P.atPos 24} (windowWidth K) := by
  intro d hd H hH _
  let Q := P.prepareBare (base.scaleRows d hd) (by simpa using hp) (by simpa using hq)
    (by rw [base.scaleRows_value hd hp]; exact mul_ne_zero hd hp₀)
    (by rw [base.scaleRows_value hd hq]; exact mul_ne_zero hd hq₀)
  refine ⟨Q,rfl,rfl,?_⟩
  have h : Q.Small (2+2^2*1) d H := by
    apply Q.small_of_seeds 2 1 le_rfl d H hH
    · exact le_rfl
    · change ∀ r ∈ [bareSeed], rowBound 1 ((1:ℤ)*H) r
      simp [rowBound,bareSeed,hH]
    · change ∀ o ∈ ([] : List ℤ), |o| ≤ (1:ℤ)*H
      simp
    · change ∀ r ∈ [bareSeed], d ∣ r.offset
      simp [bareSeed]
  exact h.mono hH (Nat.le_add_right 6 _)

namespace SidePaths

theorem r_scale (d a b : ℤ) (i : Fin 3) : r (d*a) (d*b) i = d * r a b i := by
  fin_cases i <;> simp [r] <;> ring

theorem p_scale (d a b : ℤ) (i : Fin 3) : p (d*a) (d*b) i = d*p a b i := by
  simp only [p,r_scale]
  ring

theorem q_scale (c : ℕ) (d a b : ℤ) (i : Fin 3) : q c (d*a) (d*b) i = d*q c a b i := by
  simp only [q,r_scale]
  ring

theorem u_scale (d a b : ℤ) (i : Fin 3) : u (d*a) (d*b) 0 i = d*u a b 0 i := by
  fin_cases i <;> simp [u,p_scale] <;> ring

theorem y_scale (c : ℕ) (d a b : ℤ) (i : Fin 3) (j : ℕ) :
    y c (d*a) (d*b) 0 i j = d*y c a b 0 i j := by
  simp only [y,q_scale,u_scale]
  ring

theorem u_abs (a b H : ℤ) (hH : 0 ≤ H) (hp : ∀ i, |p a b i| ≤ H) (i : Fin 3) :
    |u a b 0 i| ≤ 2*H := by
  fin_cases i
  · simpa [u] using (show 0 ≤ 2*H by omega)
  · simpa [u] using (hp 0).trans (show H ≤ 2*H by omega)
  · simpa [u,two_mul] using (abs_add_le (p a b 0) (p a b 1)).trans (add_le_add (hp 0) (hp 1))

theorem seed_bound {a b d H : ℤ} {c K : ℕ} (hH : 0 ≤ H) (hc : c ≤ K)
    (hp : ∀ i, |p (d*a) (d*b) i| ≤ H) (hq : ∀ i, |q c (d*a) (d*b) i| ≤ H)
    {r : RawRow} (hr : r ∈ Place.seedRows c (d*a) (d*b)) :
    rowBound (2*K+2) (((2*K+2 : ℕ):ℤ)*H) r ∧ d ∣ r.offset := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hr
  have hj : j.val+1 ≤ K := j.isLt.trans_le hc
  refine ⟨⟨Nat.zero_le _,show j.val+1 ≤ 2*K+2 by omega,?_⟩,?_⟩
  · change |y c (d*a) (d*b) 0 i (j.val+1)| ≤ _
    unfold y
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    refine (add_le_add (hq i) (mul_le_mul (show ((j.val+1:ℕ):ℤ) ≤ K by exact_mod_cast hj)
      (u_abs _ _ _ hH hp i) (abs_nonneg _) (Int.natCast_nonneg _))).trans ?_
    push_cast
    linarith
  · change d ∣ y c (d*a) (d*b) 0 i (j.val+1)
    rw [y_scale]
    exact dvd_mul_right _ _

end SidePaths
end Lax902677Proofs.Compact

end

/-! ## Window Side Closing -/

section

/-! Triples of side intervals can be used by any later layer. -/

namespace Lax902677Proofs.Compact.SidePaths.Place

open TwoRootedChains

variable {V : Type*} [DecidableEq V] [Fintype V] {parent : V → V} {root : V}
  {c : ℕ} (P : Place parent c) (base : PartialRows parent root)
  {T : SimpleGraph V} (O : RootedOrientation T root) (D : ParentDepth V)

set_option maxHeartbeats 800000 in
theorem reusable_side (hPar : D.parent = parent)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i ∧ p a b i ≠ 0)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i ∧ q c a b i ≠ 0)
    (hOff : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hLower : P.lowerVertices.Nodup) (hNew : P.newVertices.Nodup)
    (hFresh : ∀ v ∈ P.seedKeys, v ∉ base.used)
    (hFirst : ∀ i, P.first i ∉ D.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (hExtra : ∃ v, v ∈ D.heldRegion base.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys)
    (keys : Finset V) (hKeys : ∀ v, v ∈ keys ↔ (∃ i, P.first i = v) ∨
        v ∈ D.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (K : ℕ) (hcK : c ≤ K) (hK : keys.card ≤ 3*K) :
    ReusableClosing base keys P.lowerVertices.toFinset (windowWidth K) := by
  intro d hd H hH hB
  let B := base.scaleRows d hd
  have hu (i) : P.upper i ∈ B.used ∧ B.value (P.upper i) = p (d*a) (d*b) i := by
    refine ⟨by simpa [B] using (hUp i).1,?_⟩
    rw [p_scale,base.scaleRows_value hd (hUp i).1,(hUp i).2.1]
  have hl (i) : P.lower i ∈ B.used ∧ B.value (P.lower i) = q c (d*a) (d*b) i := by
    refine ⟨by simpa [B] using (hLow i).1,?_⟩
    rw [q_scale,base.scaleRows_value hd (hLow i).1,(hLow i).2.1]
  obtain ⟨Q,hN,hR,hS,hSize,hMem⟩ := P.prepare_held_side_data (base := B) O D hPar hActual hc
    (d*a) (d*b) (fun i => by rw [p_scale]; exact mul_ne_zero hd (hUp i).2.2)
    (by intro i j hj he; rw [y_scale,y_scale]; exact fun h => hOff i j hj he (mul_left_cancel₀ hd h))
    hu hl hLower hNew (by simpa [B] using hFresh)
    (by simpa [B] using hFirst) (by simpa [B] using hExtra)
  have he : Q.keys = keys := by
    ext v
    rw [hMem,hKeys]
    simp [B]
  have hp (i) : |p (d*a) (d*b) i| ≤ H := (hu i).2 ▸ hB _ (B.value_mem_rows (hu i).1)
  have hq (i) : |q c (d*a) (d*b) i| ≤ H := (hl i).2 ▸ hB _ (B.value_mem_rows (hl i).1)
  have hSeed (r : RawRow) (hr : r ∈ Q.group.seeds) :
      rowBound (2*K+2) (((2*K+2 : ℕ):ℤ)*H) r ∧ d ∣ r.offset :=
    seed_bound hH hcK hp hq (hS ▸ hr)
  have hNeg (o) (ho : o ∈ Q.negative) : |o| ≤ ((2*K+2 : ℕ):ℤ)*H := by
    rw [hN] at ho
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
    exact (u_abs _ _ _ hH hp i).trans (mul_le_mul_of_nonneg_right (by omega) hH)
  refine ⟨Q,he,hR,?_⟩
  exact (Q.small_of_seeds (3*K) (2*K+2) (by omega) d H hH (by rw [hSize,he]; exact hK)
    (fun r hr => (hSeed r hr).1) hNeg (fun r hr => (hSeed r hr).2)).mono hH (Nat.le_add_left _ _)

end Lax902677Proofs.Compact.SidePaths.Place

end
