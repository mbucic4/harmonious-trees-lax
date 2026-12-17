import Lax902677Proofs.Core.HeldForestOrder
import Lax902677Proofs.Core.IntervalPlaces
import Lax902677Proofs.Core.PreparedRepair
import Lax902677Proofs.Core.RestoreGap
import Lax902677Proofs.Core.RoundPieces
import Lax902677Proofs.Core.SideActivation
import Lax902677Proofs.Core.TrunkGeometry
import Lax902677Proofs.Core.WindowSideClosing

/-! ## Repair Bridges -/

section

/-! Restore both actual bridges around an already assigned middle edge. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem restore_repair_bridges (P : PartialRows parent root)
    {upper lower head child : V} (left right : List V)
    (hKeys : (left ++ right).Nodup)
    (hL : ∀ v ∈ left ++ right, v ∉ P.used)
    (hlLen : left.length = 10) (hrLen : right.length = 10)
    (hUpper : upper ∈ P.used) (hLower : lower ∈ P.temporary)
    (hHead : head ∈ P.temporary) (hChild : child ∈ P.used) (hNe : lower ≠ head)
    (hU₀ : P.value upper ≠ 0) (hL₀ : P.value lower ≠ 0)
    (hH₀ : P.value head ≠ 0) (hC₀ : P.value child ≠ 0)
    (hLeft : (upper :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (child :: right ++ [lower]).IsChain (fun a b => parent b = a))
    (reserve : Finset ℤ) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = left ++ right ∧ Q.restore = {head,lower} ∧
      Q.newTemporary = ∅ ∧ Q.Transfer [] [] ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ∉ reserve ∧
        |y| ≤ 5*((20*(20+(P.rows.map Prod.snd).toFinset.card+reserve.card)+1 : ℕ) : ℤ) +
          6*(|P.value upper|+|P.value lower|+|P.value head|+|P.value child|) := by
  have hN := List.nodup_append.mp hKeys
  obtain ⟨L,hLK,hLR,hLT,hLTransfer,hLBound⟩ :=
    P.exists_restore_short_gap_transfer left hN.1 (fun v hv => hL v (List.mem_append_left _ hv))
      hUpper hHead hU₀ hH₀ hLeft hlLen reserve
  have hRightFresh (v : V) (hv : v ∈ right) : v ∉ L.apply.used := by
    rw [L.used_append,hLK,List.mem_append]
    exact not_or_intro (hL v (List.mem_append_right _ hv)) (fun h => hN.2.2 v h v hv rfl)
  have hLowerUsed := (P.temporary_used lower hLower).1
  have hLowerTemp : lower ∈ L.apply.temporary := by
    change lower ∈ (P.temporary \ L.restore) ∪ L.newTemporary
    rw [hLR,hLT,Finset.union_empty,Finset.mem_sdiff,Finset.mem_singleton]
    exact ⟨hLower,hNe⟩
  have hChildUsed : child ∈ L.apply.used := by
    rw [L.used_append]
    exact List.mem_append_left _ hChild
  obtain ⟨R,hRK,hRR,hRT,hRTransfer,hRBound⟩ := L.apply.exists_restore_short_gap_transfer right
    hN.2.1 hRightFresh hChildUsed hLowerTemp ((L.value_kept _ hChild).symm ▸ hC₀)
    ((L.value_kept _ hLowerUsed).symm ▸ hL₀) hRight hrLen reserve
  have hValueCard (W : PartialRows parent root) :
      (W.rows.map Prod.snd).toFinset.card = W.used.length := by
    rw [List.toFinset_card_of_nodup W.values_nodup]
    simp [PartialRows.used]
  have hCard : (L.apply.rows.map Prod.snd).toFinset.card =
      (P.rows.map Prod.snd).toFinset.card+10 := by
    rw [hValueCard,hValueCard,L.used_append,hLK,List.length_append,hlLen]
  refine ⟨L.compose R,?_,?_,?_,?_,?_⟩
  · change (L.newRows ++ R.newRows).map Prod.fst = _
    rw [List.map_append,hLK,hRK]
  · change L.restore ∪ (R.restore ∩ P.temporary) = _
    rw [hLR,hRR,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hLower)]
    ext v
    simp
  · change (L.newTemporary \ R.restore) ∪ R.newTemporary = _
    simp [hLT,hRT]
  · exact Patch.transfer_compose hLTransfer hRTransfer
  · intro y hy
    change y ∈ (L.newRows ++ R.newRows).map Prod.snd at hy
    rw [List.map_append,List.mem_append] at hy
    rcases hy with hy|hy
    · obtain ⟨hFresh,hBound⟩ := hLBound y hy
      refine ⟨hFresh,hBound.trans ?_⟩
      push_cast
      linarith [abs_nonneg (P.value lower),abs_nonneg (P.value child)]
    · obtain ⟨hFresh,hBound⟩ := hRBound y hy
      rw [hCard,L.value_kept _ hChild,L.value_kept _ hLowerUsed] at hBound
      refine ⟨hFresh,hBound.trans ?_⟩
      push_cast
      linarith [abs_nonneg (P.value upper),abs_nonneg (P.value head)]

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Repair Path Piece -/

section

/-! Treat the two bridges around a repaired middle edge as one neutral
piece of the protected repair. -/

namespace Lax902677Proofs.Compact.RoundPiece

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def repairBridges (left right : List V) (head lower : V) : RoundPiece V :=
  ⟨(left ++ right).toFinset,{head,lower},∅,[],[]⟩

theorem repairBridges_installable (base : PartialRows parent root)
    {upper lower head child : V} (left right : List V)
    (hKeys : (left ++ right).Nodup) (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hUpper : upper ∈ base.used) (hLower : lower ∈ base.used)
    (hHead : head ∈ base.used) (hChild : child ∈ base.used) (hNe : lower ≠ head)
    (hU₀ : base.value upper ≠ 0) (hL₀ : base.value lower ≠ 0)
    (hH₀ : base.value head ≠ 0) (hC₀ : base.value child ≠ 0)
    (hLeft : (upper :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (child :: right ++ [lower]).IsChain (fun a b => parent b = a))
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ)
    (hC : 5*((20*(20+ambient.card+reserve.card)+1 : ℕ):ℤ) +
      6*(|base.value upper|+|base.value lower|+|base.value head|+|base.value child|) ≤ C) :
    (repairBridges left right head lower).Installable base ambient reserve (fun a => |a| ≤ C) := by
  intro P hKeep hAmbient hReady
  have hU := hKeep _ hUpper
  have hL := hKeep _ hLower
  have hH := hKeep _ hHead
  have hC' := hKeep _ hChild
  have hLo : lower ∈ P.temporary := hReady.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hHd : head ∈ P.temporary := hReady.2.1 (Finset.mem_insert_self _ _)
  obtain ⟨Q,hQKey,hQR,hQT,hTransfer,hBound⟩ := P.restore_repair_bridges left right hKeys
    (fun v hv => hReady.1 v (List.mem_toFinset.mpr hv)) hLeftLen hRightLen hU.1 hLo hHd hC'.1 hNe
    (hU.2.symm ▸ hU₀) (hL.2.symm ▸ hL₀) (hH.2.symm ▸ hH₀) (hC'.2.symm ▸ hC₀) hLeft hRight reserve
  have hCard : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  refine ⟨Q,⟨congrArg List.toFinset hQKey,hQR,hQT,hTransfer,fun a ha => Or.inr (hBound a ha).1,?_⟩⟩
  intro a ha
  have h := (hBound a ha).2
  rw [hU.2,hL.2,hH.2,hC'.2] at h
  refine h.trans (le_trans ?_ hC)
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by decide)
  exact_mod_cast (show 20*(20+(P.rows.map Prod.snd).toFinset.card+reserve.card)+1 ≤
      20*(20+ambient.card+reserve.card)+1 by omega)

end Lax902677Proofs.Compact.RoundPiece

end

/-! ## Path Repair Task -/

section

/-! Repair one request using the two middle edges of the reserved windows,
then fill the four neutral bridges to restore their actual paths. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace PathPlace

def bridgeKeys (P : PathPlace parent) : List V := P.middleVertices 1 ++ P.middleVertices 13

def windowSites (P : PathPlace parent) : Finset V := Finset.univ.image P.vertex

theorem atPos_mem (P : PathPlace parent) (i : ℕ) : P.atPos i ∈ P.windowSites :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem atPos_ne (P : PathPlace parent) {i j : ℕ} (hi : i < 25) (hj : j < 25) (h : i ≠ j) :
    P.atPos i ≠ P.atPos j := by
  intro he
  exact h (by simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val (P.injective he))

theorem bridgeKeys_pos (P : PathPlace parent) {v : V} (hv : v ∈ P.bridgeKeys) :
    ∃ i, (2 ≤ i ∧ i ≤ 11 ∨ 14 ≤ i ∧ i ≤ 23) ∧ v = P.atPos i := by
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have ht := List.mem_range.mp hi
    exact ⟨1+i+1,Or.inl ⟨by omega,by omega⟩,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have ht := List.mem_range.mp hi
    exact ⟨13+i+1,Or.inr ⟨by omega,by omega⟩,rfl⟩

theorem bridgeKeys_nodup (P : PathPlace parent) : P.bridgeKeys.Nodup := by
  have hUnique {s : ℕ} (hs : s+10 < 25) : (P.middleVertices s).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    by_contra h
    exact P.atPos_ne (by omega) (by omega) (show s+i+1 ≠ s+j+1 by omega) he
  apply List.nodup_append.mpr
  refine ⟨hUnique (by decide),hUnique (by decide),?_⟩
  intro a ha b hb he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  exact P.atPos_ne (by omega) (by omega) (show 1+i+1 ≠ 13+j+1 by omega) he

end PathPlace

namespace RepairClaim

variable {base : PartialRows parent root} (claim : RepairClaim base)

def pathTask (L R : PathPlace parent) : RepairTask V :=
  ⟨⟨([L.atPos 12,R.atPos 12,L.atPos 13,R.atPos 13] ++ L.bridgeKeys ++ R.bridgeKeys).toFinset,
    ∅,claim.edges ∪ {L.atPos 24,R.atPos 24}⟩,claim.output⟩

private theorem path_window_disjoint {L R : PathPlace parent} (h : Disjoint L.windowSites R.windowSites)
    (a b : ℕ) : L.atPos a ≠ R.atPos b :=
  fun he => Finset.disjoint_left.mp h (L.atPos_mem a) (he ▸ R.atPos_mem b)

private theorem rows_le_ambient (P : PartialRows parent root)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient) :
    (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
  have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ hm => hAmbient _ (List.mem_toFinset.mp hm)
  rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
  simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h

theorem pathTask_installable (L R : PathPlace parent)
    (hDis : Disjoint L.windowSites R.windowSites) (hLower : Disjoint claim.edges {L.atPos 24,R.atPos 24})
    (hUpL : L.atPos 1 ∈ base.used) (hUpR : R.atPos 1 ∈ base.used)
    (hUpL₀ : L.atPos 1 ≠ root) (hUpR₀ : R.atPos 1 ≠ root)
    (ambient : Finset V) (reserve : Finset ℤ) (C missing E F : ℤ)
    (hCen : (6*(4+ambient.card+reserve.card)+1 : ℕ) + |claim.output|+|claim.input| ≤ E)
    (hEnds : |base.value (L.atPos 1)|+|base.value (L.atPos 24)| ≤ F ∧
      |base.value (R.atPos 1)|+|base.value (R.atPos 24)| ≤ F)
    (hLowL : L.atPos 24 ∈ base.used) (hLowR : R.atPos 24 ∈ base.used)
    (hFinal : E ≤ C ∧ 5*((20*(64+ambient.card+reserve.card)+1 : ℕ):ℤ)+6*(F+2*E) ≤ C) :
    (claim.pathTask L R).Installable base ambient reserve C missing := by
  intro P hKeep hAmbient hReady hBal
  let A := claim.pathTask L R
  let centers := [L.atPos 12,R.atPos 12,L.atPos 13,R.atPos 13]
  let lo : Finset V := {L.atPos 24,R.atPos 24}
  have hReadyKeys (v : V) (hv : v ∈ centers ++ L.bridgeKeys ++ R.bridgeKeys) : v ∉ P.used :=
    hReady.1.1 v (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  have hCenterN : centers.Nodup := by
    simp [centers,path_window_disjoint hDis,(path_window_disjoint hDis _ _).symm,
      L.atPos_ne (i := 12) (j := 13) (by decide) (by decide) (by decide),
      R.atPos_ne (i := 12) (j := 13) (by decide) (by decide) (by decide)]
  let U := FreePacket.real P (L.atPos 12) (L.atPos 13) (hReadyKeys _ (by simp [centers]))
    (L.atPos_ne (by decide) (by decide) (by decide)) L.bare_middle_edge
  let W := FreePacket.real P (R.atPos 12) (R.atPos 13) (hReadyKeys _ (by simp [centers]))
    (R.atPos_ne (by decide) (by decide) (by decide)) R.bare_middle_edge
  have hChart : U.rows.map Prod.fst ++ W.rows.map Prod.fst ++ [U.spare,W.spare] = centers := rfl
  have hRequest : claim.edges ⊆ P.temporary := fun _ h => hReady.1.2 (Finset.mem_union_left _ h)
  have hLow : lo ⊆ P.temporary := fun _ h => hReady.1.2 (Finset.mem_union_right _ h)
  have hY : claim.output ∉ P.rows.map Prod.snd := hReady.2
  have hY₀ : claim.output ≠ 0 := fun h => hY (h.symm ▸
    (P.root_value ▸ P.value_mem_rows P.root_used))
  obtain ⟨Q,hKeys,hQR,hQT,hQB,hQProtect,hQBound⟩ :=
    FreePacket.exists_packet_repair_bundle P U W claim.edges hRequest
      (fun v hv => (hKeep _ (claim.parents _ hv)).1)
      ⟨hReadyKeys _ (by simp [centers,U,FreePacket.real]),hReadyKeys _ (by simp [centers,W,FreePacket.real])⟩
      (hChart.symm ▸ hCenterN) claim.output claim.input hReady.2 (by simpa [U,FreePacket.real] using hY₀)
      (claim.replacement_kept P hKeep hRequest) reserve hBal
  rw [hChart] at hKeys
  have hTemp : Q.newTemporary = {L.atPos 12,R.atPos 12} := by
    rw [hQT]
    ext x
    simp [U,W,FreePacket.real]
  have hOldCount := rows_le_ambient P ambient hAmbient
  have hCap : FreePacket.repairBound P U W reserve claim.output claim.input ≤ E := by
    have hh : (insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card ≤
        ambient.card+reserve.card+1 := by
      have h₁ := Finset.card_insert_le claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)
      have h₂ := Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve
      omega
    change ((2*((insert claim.output ({0} : Finset ℤ)).card+1)*
      ((insert claim.output ({0} : Finset ℤ)).card+1+
        (insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card)+1 : ℕ):ℤ) +
        |claim.output|+|claim.input|+0+0 ≤ _
    rw [Finset.card_insert_of_notMem (by simpa using hY₀),Finset.card_singleton]
    push_cast at hCen ⊢
    linarith [show ((insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card : ℤ) ≤
      (ambient.card : ℤ)+reserve.card+1 by exact_mod_cast hh]
  let B₁ := RoundPiece.repairBridges (L.middleVertices 1) (L.middleVertices 13) (L.atPos 12) (L.atPos 24)
  let B₂ := RoundPiece.repairBridges (R.middleVertices 1) (R.middleVertices 13) (R.atPos 12) (R.atPos 24)
  let extra := ambient ∪ centers.toFinset ∪ L.bridgeKeys.toFinset ∪ R.bridgeKeys.toFinset
  have hExtra : extra.card ≤ ambient.card+44 := by
    have h₁ := Finset.card_union_le ambient centers.toFinset
    have h₂ := Finset.card_union_le (ambient ∪ centers.toFinset) L.bridgeKeys.toFinset
    have h₃ := Finset.card_union_le (ambient ∪ centers.toFinset ∪ L.bridgeKeys.toFinset) R.bridgeKeys.toFinset
    have h₄ : centers.toFinset.card ≤ 4 := List.toFinset_card_le centers
    have h₅ : L.bridgeKeys.toFinset.card ≤ 20 := by
      simpa only [PathPlace.bridgeKeys,PathPlace.middleVertices,List.length_append,List.length_map,
        List.length_range,Nat.reduceAdd] using List.toFinset_card_le L.bridgeKeys
    have h₆ : R.bridgeKeys.toFinset.card ≤ 20 := by
      simpa only [PathPlace.bridgeKeys,PathPlace.middleVertices,List.length_append,List.length_map,
        List.length_range,Nat.reduceAdd] using List.toFinset_card_le R.bridgeKeys
    dsimp only [extra]
    omega
  have hCentUse (v : V) (hv : v ∈ centers) : v ∈ Q.apply.used := by
    rw [Q.used_append,hKeys]
    exact List.mem_append_right _ hv
  have hCentBound (v : V) (hv : v ∈ centers) : |Q.apply.value v| ≤ E := by
    obtain ⟨⟨w,y⟩,hw,hV⟩ := List.mem_map.mp (hKeys.symm ▸ hv)
    have hKey : w = v := hV
    subst w
    rw [Q.value_added _ _ hw]
    exact (hQBound y (List.mem_map_of_mem hw)).trans hCap
  have hCentNotRoot (v : V) (hv : v ∈ centers) : v ≠ root := by
    intro h
    exact hReadyKeys v (List.mem_append_left _ (List.mem_append_left _ hv)) (h.symm ▸ P.root_used)
  have hSide (T : PathPlace parent) (hPosT : ∀ v ∈ T.bridgeKeys, v ∉ Q.apply.used)
      (hA : T.atPos 1 ∈ base.used) (hA₀ : T.atPos 1 ≠ root)
      (hB : T.atPos 24 ∈ base.used) (hBL : T.atPos 24 ∈ lo)
      (hHead : T.atPos 12 ∈ centers) (hChild : T.atPos 13 ∈ centers)
      (hAHead : T.atPos 12 ∈ Q.newTemporary)
      (hEnd : |base.value (T.atPos 1)|+|base.value (T.atPos 24)| ≤ F) :
      let piece := RoundPiece.repairBridges (T.middleVertices 1) (T.middleVertices 13) (T.atPos 12) (T.atPos 24)
      piece.Ready Q.apply ∧ piece.Installable Q.apply extra reserve (fun a => |a| ≤ C) := by
    intro piece
    have hLTemp : T.atPos 24 ∈ Q.apply.temporary := by
      change T.atPos 24 ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hLow hBL,fun h =>
        Finset.disjoint_left.mp hLower (hQR ▸ h) hBL⟩)
    have hHeadTemp : T.atPos 12 ∈ Q.apply.temporary := Finset.mem_union_right _ hAHead
    have hUp := hKeep.extend Q _ hA
    have hLo := hKeep.extend Q _ hB
    have hLo₀ := (Q.apply.temporary_used _ hLTemp).2
    have hNe := T.atPos_ne (i := 24) (j := 12) (by decide) (by decide) (by decide)
    refine ⟨⟨fun v h => hPosT v (List.mem_toFinset.mp h),?_,fun z hz => (Finset.notMem_empty z hz).elim⟩,?_⟩
    · intro v hv
      simp only [piece,RoundPiece.repairBridges,Finset.mem_insert,Finset.mem_singleton] at hv
      exact hv.elim (fun h => h.symm ▸ hHeadTemp) (fun h => h.symm ▸ hLTemp)
    apply RoundPiece.repairBridges_installable Q.apply _ _ T.bridgeKeys_nodup
      (by simp [PathPlace.middleVertices]) (by simp [PathPlace.middleVertices])
      hUp.1 hLo.1 (hCentUse _ hHead) (hCentUse _ hChild) hNe
      (Q.apply.value_nonzero_of_ne_root hUp.1 hA₀) (Q.apply.value_nonzero_of_ne_root hLo.1 hLo₀)
      (Q.apply.value_nonzero_of_ne_root (hCentUse _ hHead) (hCentNotRoot _ hHead))
      (Q.apply.value_nonzero_of_ne_root (hCentUse _ hChild) (hCentNotRoot _ hChild))
      T.bare_first_gap T.bare_second_gap
    rw [hUp.2,hLo.2]
    have hSite : ((20*(20+extra.card+reserve.card)+1 : ℕ):ℤ) ≤
        ((20*(64+ambient.card+reserve.card)+1 : ℕ):ℤ) := by
      exact_mod_cast (show 20*(20+extra.card+reserve.card)+1 ≤ 20*(64+ambient.card+reserve.card)+1 by omega)
    linarith [hFinal.2,hCentBound _ hHead,hCentBound _ hChild,hEnd]
  have hBridgeFresh (T : PathPlace parent) (hT : T = L ∨ T = R) :
      ∀ v ∈ T.bridgeKeys, v ∉ Q.apply.used := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := T.bridgeKeys_pos hv
    have hOld : T.atPos i ∉ P.used := by
      apply hReadyKeys
      rcases hT with rfl|rfl
      · exact List.mem_append_left _ (List.mem_append_right _ hv)
      · exact List.mem_append_right _ hv
    rw [Q.used_append,hKeys,List.mem_append]
    refine not_or_intro hOld ?_
    have hSame12 := T.atPos_ne (i := i) (j := 12) (by omega) (by decide) (by omega)
    have hSame13 := T.atPos_ne (i := i) (j := 13) (by omega) (by decide) (by omega)
    rcases hT with rfl|rfl
    · simp [centers,hSame12,hSame13,path_window_disjoint hDis]
    · simp [centers,hSame12,hSame13,(path_window_disjoint hDis _ _).symm]
  obtain ⟨hB₁Ready,hB₁Inst⟩ := hSide L (hBridgeFresh L (Or.inl rfl)) hUpL hUpL₀ hLowL
    (Finset.mem_insert_self _ _) (by simp [centers]) (by simp [centers])
    (hTemp.symm ▸ Finset.mem_insert_self _ _) hEnds.1
  obtain ⟨hB₂Ready,hB₂Inst⟩ := hSide R (hBridgeFresh R (Or.inr rfl)) hUpR hUpR₀ hLowR
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by simp [centers]) (by simp [centers])
    (hTemp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hEnds.2
  have hIndependent : B₁.Independent B₂ := by
    refine ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,by simp [B₁,B₂,RoundPiece.repairBridges]⟩
    · intro v hl hr
      obtain ⟨i,_,he⟩ := L.bridgeKeys_pos (List.mem_toFinset.mp hl)
      obtain ⟨j,_,hf⟩ := R.bridgeKeys_pos (List.mem_toFinset.mp hr)
      exact path_window_disjoint hDis i j (he.symm.trans hf)
    · intro v hl hr
      simp only [B₁,B₂,RoundPiece.repairBridges,Finset.mem_insert,Finset.mem_singleton] at hl hr
      rcases hl with rfl|rfl <;> rcases hr with h|h <;> exact path_window_disjoint hDis _ _ h
  have hAmbient' : ∀ v ∈ Q.apply.used, v ∈ extra := by
    intro v hv
    rw [Q.used_append,hKeys,List.mem_append] at hv
    rcases hv with hv|hv
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hAmbient v hv)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hv)))
  obtain ⟨S,hS⟩ := RoundPiece.exists_glued_realization [B₁,B₂]
    (by simpa using hIndependent) Q.apply Q.apply (RoundPiece.Keeps.refl _) extra hAmbient'
    (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      rcases hB with rfl|rfl
      · exact fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      · exact Finset.subset_union_right)
    reserve (fun a => |a| ≤ C) (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      rcases hB with rfl|rfl <;> exact Finset.empty_subset _)
    (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      exact hB.elim (fun he => he.symm ▸ hB₁Ready) (fun he => he.symm ▸ hB₂Ready))
    (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      exact hB.elim (fun e => e.symm ▸ hB₁Inst) (fun e => e.symm ▸ hB₂Inst))
  have hRest : S.restore = {L.atPos 12,L.atPos 24,R.atPos 12,R.atPos 24} := by
    rw [hS.restore]
    ext v
    simp only [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges,Finset.union_empty,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hKeysS : (S.newRows.map Prod.fst).toFinset = L.bridgeKeys.toFinset ∪ R.bridgeKeys.toFinset := by
    rw [hS.keys]
    simp [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges,PathPlace.bridgeKeys]
  have hRestore : S.restore ∩ P.temporary = lo := by
    rw [hRest]
    ext v
    constructor
    · rintro hv
      obtain ⟨hv,ht⟩ := Finset.mem_inter.mp hv
      have hOld := (P.temporary_used _ ht).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact (hReadyKeys _ (by simp [centers]) hOld).elim
      · exact Finset.mem_insert_self _ _
      · exact (hReadyKeys _ (by simp [centers]) hOld).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro hv
      apply Finset.mem_inter.mpr
      refine ⟨?_,hLow hv⟩
      simp only [lo,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
      tauto
  have hNone : Q.newTemporary ⊆ S.restore := by
    rw [hTemp,hRest]
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
    tauto
  have hQAll : ((Q.compose S).newRows.map Prod.fst).toFinset = A.support.required := by
    change ((Q.newRows ++ S.newRows).map Prod.fst).toFinset =
      (centers ++ L.bridgeKeys ++ R.bridgeKeys).toFinset
    rw [List.map_append,List.toFinset_append,hKeys,hKeysS,List.toFinset_append,List.toFinset_append,
      Finset.union_assoc]
  refine ⟨Q.compose S,⟨hQAll.symm ▸ le_rfl,hQAll ▸ Finset.subset_union_left,?_,?_,?_,?_⟩,?_⟩
  · change Q.restore ∪ (S.restore ∩ P.temporary) = claim.edges ∪ lo
    rw [hQR,hRestore]
  · change (Q.newTemporary \ S.restore) ∪ S.newTemporary = _
    rw [hS.no_temp,Finset.union_empty,Finset.sdiff_eq_empty_iff_subset.mpr hNone]
  · rw [PartialRows.Patch.compose_apply]
    exact hS.transfer.balance hQB (by simp [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges])
  · intro a ha
    change a ∈ (Q.newRows ++ S.newRows).map Prod.snd at ha
    rw [List.map_append,List.mem_append] at ha
    exact ha.elim (fun h => ((hQBound _ h).trans hCap).trans hFinal.1) (hS.bound _)
  · intro a ha
    change a ∈ (Q.newRows ++ S.newRows).map Prod.snd at ha
    rw [List.map_append,List.mem_append] at ha
    rcases ha with h|h
    · by_cases hY : a = claim.output
      · exact Or.inl hY
      · exact Or.inr (hQProtect _ h hY)
    · have he := hS.fresh _ h
      exact Or.inr (by simpa [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges] using he)

end RepairClaim
end Lax902677Proofs.Compact

end

/-! ## Side Geometry -/

section

/-! Choose concrete three-edge side passages with all their first
internal vertices' children in the correct order. -/

namespace Lax902677Proofs.Compact.PathPlace.Side

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {P : PathPlace parent}

def childPool (S : P.Side) : Finset V :=
  Finset.univ.filter (fun v => parent v = P.atPos (S.second-1))

theorem second_mem_childPool (S : P.Side) : P.atPos S.second ∈ S.childPool :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,S.segment.2.1⟩

theorem childPool_pos (S : P.Side) : 0 < S.childPool.card :=
  Finset.card_pos.mpr ⟨_,S.second_mem_childPool⟩

noncomputable def childrenLast (S : P.Side) {c : ℕ} (hC : S.childPool.card = c) :
    Fin c ≃ S.childPool := by
  classical
  have hc : 0 < c := hC ▸ S.childPool_pos
  let e : Fin c ≃ S.childPool :=
    (Fintype.equivFinOfCardEq (show Fintype.card S.childPool = c by simpa using hC)).symm
  let j : Fin c := ⟨c-1,by omega⟩
  let z : S.childPool := ⟨P.atPos S.second,S.second_mem_childPool⟩
  exact (Equiv.swap j (e.symm z)).trans e

theorem childrenLast_last (S : P.Side) {c : ℕ} (hC : S.childPool.card = c) (hc : 0 < c) :
    (S.childrenLast hC ⟨c-1,by omega⟩).val = P.atPos S.second := by
  simp [childrenLast]

theorem childrenLast_parent (S : P.Side) {c : ℕ} (hC : S.childPool.card = c) (j : Fin c) :
    parent (S.childrenLast hC j).val = P.atPos (S.second-1) :=
  (Finset.mem_filter.mp (S.childrenLast hC j).property).2

variable (windows : Fin 3 → PathPlace parent) (S : ∀ i, (windows i).Side)

noncomputable def triple {c : ℕ} (hC : ∀ i, (S i).childPool.card = c) :
    SidePaths.Place parent c := by
  let child (i : Fin 3) (j : ℕ) : V :=
    if hj : j < c then ((S i).childrenLast (hC i) ⟨j,hj⟩).val
      else (windows i).atPos ((S i).second-1)
  have hc : 0 < c := hC 0 ▸ (S 0).childPool_pos
  refine ⟨fun i => (windows i).atPos ((S i).second-2),
    fun i => (windows i).atPos ((S i).second-1),child,
    fun i => (windows i).atPos ((S i).second+1),fun i => (S i).segment.1,?_,?_⟩
  · intro i j hj
    simpa [child,hj] using (S i).childrenLast_parent (hC i) ⟨j,hj⟩
  · intro i
    have h : c-1 < c := by omega
    simp only [child,dif_pos h,(S i).childrenLast_last (hC i) hc,(S i).segment.2.2]

theorem triple_children_injective {c : ℕ} (hC : ∀ i, (S i).childPool.card = c) (i : Fin 3) :
    Function.Injective (fun j : Fin c => (triple windows S hC).children i j) := by
  intro j k he
  have hh : ((S i).childrenLast (hC i) j).val = ((S i).childrenLast (hC i) k).val := by
    simpa [triple,j.isLt,k.isLt] using he
  exact ((S i).childrenLast (hC i)).injective (Subtype.ext hh)

theorem triple_children_onto {c : ℕ} (hC : ∀ i, (S i).childPool.card = c) (i : Fin 3)
    {v : V} (hv : parent v = (triple windows S hC).first i) :
    ∃ j : Fin c, (triple windows S hC).children i j = v := by
  let w : (S i).childPool := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨j,hj⟩ := ((S i).childrenLast (hC i)).surjective w
  exact ⟨j,by simpa [triple,j.isLt,w] using congrArg Subtype.val hj⟩

theorem triple_keys_nodup {c : ℕ} (hC : ∀ i, (S i).childPool.card = c)
    (hNotSelf : ∀ i, parent ((triple windows S hC).first i) ≠ (triple windows S hC).first i)
    (hulls : Fin 3 → Finset V)
    (hSeparate : Pairwise (fun i j => Disjoint (hulls i) (hulls j)))
    (hFirst : ∀ i, (triple windows S hC).first i ∈ hulls i)
    (hChildren : ∀ i j, j < c → (triple windows S hC).children i j ∈ hulls i) :
    (triple windows S hC).newVertices.Nodup := by
  let Q := triple windows S hC
  let block (i : Fin 3) := Q.first i :: (List.range c).map (Q.children i)
  have hBlock (i : Fin 3) : (block i).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨j,hj,he⟩ := List.mem_map.mp h
      have hP := Q.children_parent i j (List.mem_range.mp hj)
      rw [he] at hP
      exact hNotSelf i hP
    · apply List.Nodup.map_on _ List.nodup_range
      intro j hj k hk he
      let a : Fin c := ⟨j,List.mem_range.mp hj⟩
      let b : Fin c := ⟨k,List.mem_range.mp hk⟩
      exact congrArg Fin.val (triple_children_injective windows S hC i (a₁ := a) (a₂ := b) he)
  have hBelongs (i : Fin 3) (v : V) (hv : v ∈ block i) : v ∈ hulls i := by
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hFirst i
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      exact hChildren i j (List.mem_range.mp hj)
  have hCross {i j : Fin 3} (hij : i ≠ j) (a : V) (ha : a ∈ block i) (b : V) (hb : b ∈ block j) :
      a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (hSeparate hij) (hBelongs i _ ha) (hBelongs j _ hb)
  change ((block 0 ++ block 1) ++ block 2).Nodup
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨hBlock 0,hBlock 1,hCross (by decide)⟩,hBlock 2,?_⟩
  intro a ha b hb
  exact (List.mem_append.mp ha).elim (fun h => hCross (by decide : (0:Fin 3) ≠ 2) a h b hb)
    (fun h => hCross (by decide : (1:Fin 3) ≠ 2) a h b hb)

theorem triple_forest_nonempty {c : ℕ} (hC : ∀ i, (S i).childPool.card = c)
    (depth : ParentDepth V) (hParent : depth.parent = parent)
    (fixed : Finset V) (hRootFixed : depth.root ∈ fixed) (i : Fin 3)
    (hNotFixed : (S i).witness ∉ fixed)
    (hSecondNotFixed : (windows i).atPos (S i).second ∉ fixed)
    (hNotSeed : (S i).witness ∉ (triple windows S hC).seedKeys) :
    ∃ v, v ∈ depth.heldRegion fixed (triple windows S hC).seedKeys.toFinset ∧
      v ∉ (triple windows S hC).seedKeys := by
  let second := (windows i).atPos (S i).second
  let Q := triple windows S hC
  have hs : parent second = Q.first i := (S i).segment.2.1
  obtain ⟨j,hj⟩ := triple_children_onto windows S hC i hs
  have hS : second ∈ Q.seedKeys := by
    rw [← hj]
    exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  have hPar : depth.parent (S i).witness = second := hParent.symm ▸ (S i).witness_parent
  have hDepth : 0 < depth.depth (S i).witness :=
    Nat.pos_of_ne_zero (fun hzero => hNotFixed ((depth.eq_root _ hzero).symm ▸ hRootFixed))
  exact ⟨(S i).witness,depth.parent_held_of_not_fixed hNotFixed hDepth
    (hPar.symm ▸ depth.held_not_fixed_start (List.mem_toFinset.mpr hS) hSecondNotFixed),hNotSeed⟩

end Lax902677Proofs.Compact.PathPlace.Side

end

/-! ## Window Hull -/

section

/-! A selected interval has exactly one trunk child at every internal
position. Its other children and their side forests remain in the same
bounded hull. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core) {D H : Finset core}
  (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
  (hD₀ : (P.restrict core hRoot hClosed).root ∈ D)
  (hD : ∀ v ∈ D, 0 < (P.restrict core hRoot hClosed).depth v →
    (P.restrict core hRoot hClosed).parent v ∈ D)
  {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit)

include hSplit hD hs in
theorem fullWindow_subset_trunk : P.fullWindow hRoot hClosed s ⊆ D.image Subtype.val := by
  intro v hv
  let Q := P.restrict core hRoot hClosed
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem Subtype.val
    (Finset.mem_of_mem_erase (Q.run_subset hSplit hD (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
      (Q.place_mem_run hSplit hs hw)))

theorem windowSites_eq_fullWindow :
    (P.fullPathPlace hRoot hClosed hSplit hs).windowSites = P.fullWindow hRoot hClosed s := by
  let Q := P.restrict core hRoot hClosed
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact P.fullPathPlace_mem hRoot hClosed hSplit hs j
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,he⟩ := List.mem_ofFn.mp (Q.orderedPlace_mem.mpr hw)
    have hh : (Q.concretePlace hSplit hs).vertex j = w := he
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val hh⟩

theorem fullPath_ne_root (j : ℕ) :
    (P.fullPathPlace hRoot hClosed hSplit hs).atPos j ≠ P.root := by
  intro he
  let Q := P.restrict core hRoot hClosed
  let k : Fin 25 := ⟨j % 25,Nat.mod_lt _ (by decide)⟩
  have hv : (Q.concretePlace hSplit hs).vertex k ∈ Q.placeVertices s :=
    Q.orderedPlace_mem.mp (List.mem_ofFn.mpr ⟨k,rfl⟩)
  have hRootValue : (Q.concretePlace hSplit hs).vertex k = Q.root := Subtype.ext he
  exact Finset.disjoint_left.mp (Q.place_avoids_split hSplit hs) hv (hRootValue.symm ▸ hSplit)

include hD in
theorem fullPath_unique_trunk_child {j : ℕ} (hj : j+1 < 25) {v : V}
    (hv : v ∈ D.image Subtype.val) (hv₀ : v ≠ P.root)
    (hParent : P.parent v = (P.fullPathPlace hRoot hClosed hSplit hs).atPos j) :
    v = (P.fullPathPlace hRoot hClosed hSplit hs).atPos (j+1) := by
  let Q := P.restrict core hRoot hClosed
  let p := P.fullPathPlace hRoot hClosed hSplit hs
  let c := Q.concretePlace hSplit hs
  let x := c.atPos j
  let y := c.atPos (j+1)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have hx : x ∈ Q.placeVertices s :=
    Q.orderedPlace_mem.mp (List.mem_ofFn.mpr ⟨_,rfl⟩)
  have hy : y ∈ Q.placeVertices s :=
    Q.orderedPlace_mem.mp (List.mem_ofFn.mpr ⟨_,rfl⟩)
  have hSub := Q.run_subset hSplit hD (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
  have hxD := Finset.mem_of_mem_erase (hSub (Q.place_mem_run hSplit hs hx))
  have hyD := Finset.mem_of_mem_erase (hSub (Q.place_mem_run hSplit hs hy))
  have hX : x ∉ Q.splitVertices D H := fun h =>
    Finset.disjoint_left.mp (Q.place_avoids_split hSplit hs) hx h
  have hY : y ≠ Q.root := fun h => Finset.disjoint_left.mp (Q.place_avoids_split hSplit hs) hy (h.symm ▸ hSplit)
  have hC : (Q.trunkChildren D x).card = 1 := Q.single_trunk_child_of_not_split hxD hX
  have hW' : w ∈ Q.trunkChildren D x := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨fun h => hv₀ (congrArg Subtype.val h),hw⟩,Subtype.ext hParent⟩
  have hY' : y ∈ Q.trunkChildren D x := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hY,hyD⟩,c.adjacent_positions hj⟩
  have he := Finset.card_le_one.mp hC.le w hW' y hY'
  exact congrArg Subtype.val he

include hD in
theorem fullPath_children_in_hull {j : ℕ} (hj : j+1 < 25)
    (hRootPar : P.parent P.root = P.root)
    {v : V} (hv : P.parent v = (P.fullPathPlace hRoot hClosed hSplit hs).atPos j) :
    v ∈ P.sideHull (D := D.image Subtype.val) (Finset.mem_image_of_mem Subtype.val hD₀)
      (P.fullWindow hRoot hClosed s) := by
  let main := D.image Subtype.val
  have hm : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD₀
  let p := P.fullPathPlace hRoot hClosed hSplit hs
  have hW (k : ℕ) : p.atPos k ∈ P.fullWindow hRoot hClosed s := by
    rw [← P.windowSites_eq_fullWindow hRoot hClosed hSplit hs]
    exact p.atPos_mem _
  have hParIn : P.parent v ∈ main := by
    rw [hv]
    exact P.fullWindow_subset_trunk hRoot hClosed hSplit hD hs (hW j)
  have hNe : v ≠ P.root := by
    intro he
    rw [he,hRootPar] at hv
    exact P.fullPath_ne_root hRoot hClosed hSplit hs j hv.symm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_cases h : v ∈ main
  · rw [P.anchor_fixed hm h,P.fullPath_unique_trunk_child hRoot hClosed hSplit hD hs hj h hNe hv]
    exact hW _
  · rw [← P.anchor_parent hm h,P.anchor_fixed hm hParIn,hv]
    exact hW _

end Lax902677Proofs.Compact.ParentDepth

end
