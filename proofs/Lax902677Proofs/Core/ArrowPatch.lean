import Lax902677Proofs.ArrowAssignment
import Lax902677Proofs.Core.PartialRows

/-! Install a finite arrow plan on actual exposed vertices with assigned
parents, preserving all old vertex labels. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem exists_arrow_patch (P : PartialRows parent root) (keys : List V)
    (hKeys : keys.Nodup) (hFresh : ∀ v ∈ keys, v ∉ P.used)
    (hParent : ∀ v ∈ keys, parent v ∈ P.used)
    (arrows : List (ℤ × ℤ))
    (hShift : (keys.map (P.value ∘ parent)).Perm (arrows.map (fun e => e.2-e.1)))
    (hVals : (arrows.map Prod.fst).Nodup)
    (hFreshVal : ∀ y ∈ arrows.map Prod.fst, y ∉ P.rows.map Prod.snd) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst).Perm keys ∧
      Q.newRows.map Prod.snd = arrows.map Prod.fst ∧ Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧
      (Q.newRows.map Prod.fst).map Q.apply.colour = arrows.map Prod.snd := by
  obtain ⟨order,hOrder,hOrderShift⟩ := exists_reorder_of_map_perm (P.value ∘ parent) keys _ hShift
  have hLen : order.length = arrows.length := by
    simpa only [List.length_map] using congrArg List.length hOrderShift
  let entries := order.zip (arrows.map Prod.fst)
  have hKey : entries.map Prod.fst = order := List.map_fst_zip (by simp only [List.length_map]; omega)
  have hVal : entries.map Prod.snd = arrows.map Prod.fst :=
    List.map_snd_zip (by simp only [List.length_map]; omega)
  let Q : P.Patch := ⟨entries,∅,∅,hKey.symm ▸ hOrder.nodup_iff.mpr hKeys,
    hVal.symm ▸ hVals,fun v hv => hFresh v (hOrder.mem_iff.mp (hKey ▸ hv)),
    fun y hy => hFreshVal y (hVal ▸ hy),Finset.empty_subset _,
    fun v hv => (Finset.notMem_empty v hv).elim,
    fun v hv => (Finset.notMem_empty v hv).elim,
    fun v hv _ => List.mem_append_left _ (hParent v (hOrder.mem_iff.mp (hKey ▸ hv)))⟩
  refine ⟨Q,hKey.symm ▸ hOrder,hVal,rfl,rfl,?_⟩
  change (entries.map Prod.fst).map Q.apply.colour = arrows.map Prod.snd
  rw [hKey]
  apply List.ext_getElem
  · simp [hLen]
  · intro i hI hJ
    have hi : i < order.length := by simpa only [List.length_map] using hI
    have hj : i < arrows.length := by simpa only [List.length_map] using hJ
    have hIndex : i < entries.length := by simp [entries,hLen,hj]
    have hEntry : (order[i],arrows[i].1) ∈ entries := by
      have hm := List.getElem_mem hIndex
      dsimp only [entries] at hm
      rwa [List.getElem_zip,List.getElem_map] at hm
    have hColour : Q.apply.colour order[i] = arrows[i].2 := by
      have hV := Q.value_added _ _ hEntry
      have hP := Q.value_kept _ (hParent _ (hOrder.mem_iff.mp (List.getElem_mem hi)))
      have hVKey : order[i] ∈ Q.newRows.map Prod.fst := hKey.symm ▸ List.getElem_mem hi
      have he := congrArg (fun l : List ℤ => l[i]?) hOrderShift
      rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj] at he
      have hShiftI := Option.some.inj he
      dsimp only [Function.comp_apply] at hShiftI
      rw [Q.new_actual_colour hVKey (Finset.notMem_empty _),hV,hP]
      omega
    simpa only [List.getElem_map] using hColour

theorem balance_arrow_patch (P : PartialRows parent root) {Q : P.Patch}
    (hRestore : Q.restore = ∅) (arrows : List (ℤ × ℤ))
    (hRows : Q.newRows.map Prod.snd = arrows.map Prod.fst)
    (hColour : (Q.newRows.map Prod.fst).map Q.apply.colour = arrows.map Prod.snd)
    {missing missing' : ℤ} (hP : P.Balanced missing)
    (hArrow : (missing' :: arrows.map Prod.snd).Perm (missing :: arrows.map Prod.fst)) :
    Q.apply.Balanced missing' := by
  have hNo : Q.restoredChildren = [] := by simp [Patch.restoredChildren,hRestore]
  apply Q.balance hP
  simpa only [hNo,List.cons_append,List.nil_append,List.map_nil,hRows,hColour] using hArrow

end Lax902677Proofs.Compact.PartialRows
