import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Assign a multiset of arrow shifts to its original occurrences. -/

namespace Lax902677Proofs

/-- A permutation of the images of a list is induced by some permutation of the original list,
including when several original entries have the same image. -/
theorem exists_reorder_of_map_perm {U A : Type*} (shift : U → A) (keys : List U) (shifts : List A)
    (h : (keys.map shift).Perm shifts) : ∃ order : List U, order.Perm keys ∧ order.map shift = shifts := by
  classical
  induction shifts generalizing keys with
  | nil =>
    have hKey : keys = [] := by
      have h' := h.length_eq
      simpa using h'
    exact ⟨[], hKey.symm ▸ List.Perm.nil, rfl⟩
  | cons a shifts ih =>
    have ha : a ∈ keys.map shift := h.mem_iff.mpr List.mem_cons_self
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hFirst := List.perm_cons_erase hx
    have hRest := (hFirst.map shift).symm.trans h
    obtain ⟨tail, hTail, hMap⟩ := ih (keys.erase x) (List.Perm.cons_inv hRest)
    exact ⟨x :: tail, (hTail.cons x).trans hFirst.symm, by simp [hMap]⟩

/-- Reindex all prescribed shifts to the arrows that realize them. -/
theorem index_matching_arrows {U : Type*} (keys : List U) (hKeys : keys.Nodup) (hCover : ∀ u, u ∈ keys)
    (shift : U → ℤ) (arrows : List (ℤ × ℤ))
    (hShift : (keys.map shift).Perm (arrows.map (fun e => e.2 - e.1))) :
    ∃ e : Fin arrows.length ≃ U, ∀ i, arrows[i.val].2 - arrows[i.val].1 = shift (e i) := by
  obtain ⟨order, hp, hMap⟩ := exists_reorder_of_map_perm shift keys _ hShift
  have hLength : order.length = arrows.length := by simpa using congrArg List.length hMap
  have hNo := hp.nodup_iff.mpr hKeys
  let rank : Fin order.length ≃ U := by
    apply Equiv.ofBijective order.get
    constructor
    · intro i j hij
      apply Fin.ext
      exact (hNo.getElem_inj_iff).mp hij
    · intro v
      exact List.mem_iff_get.mp (hp.mem_iff.mpr (hCover v))
  let e := (finCongr hLength.symm).trans rank
  refine ⟨e, fun i => ?_⟩
  have hi : i.val < order.length := hLength.symm ▸ i.isLt
  have h := congrArg (fun l : List ℤ => l[i.val]?) hMap
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem i.isLt] at h
  exact (Option.some.inj h).symm

end Lax902677Proofs
