import Lax902677Proofs.ParentSchedule
import Lax902677Proofs.RootedOrientation

/-!
The parent-before-child schedules used by the integer labelling constructions,
now obtained from the branches of a finite rooted graph.
-/

namespace Lax902677Proofs.RootedOrientation

open RootedChains

variable {V : Type*} {G : SimpleGraph V} {root : V}

structure IndexedBranch (O : RootedOrientation G root) (b : O.Branch) (n : ℕ) where
  vertex : Fin (n + 1) ≃ O.BranchVertex b
  first : vertex 0 = O.branchRoot b
  parentIndex : Fin n → Fin (n + 1)
  parentEarlier : ∀ i, parentIndex i < i.succ
  parentVertex : ∀ i, (vertex (parentIndex i)).val.val = O.parent (vertex i.succ).val

/-- Index a branch by its depth order, with its root at index zero. -/
noncomputable def indexedBranch (O : RootedOrientation G root) (b : O.Branch) (n : ℕ)
    [Fintype (O.BranchVertex b)] (hCard : Fintype.card (O.BranchVertex b) = n + 1) :
    O.IndexedBranch b n := by
  let enumeration : Fin (n + 1) ≃ O.BranchVertex b :=
    (finCongr hCard.symm).trans O.branchEnumeration
  have hFirst : enumeration 0 = O.branchRoot b := by
    exact O.branchEnumeration_zero (by omega)
  have hParent (i : Fin n) : O.parent (enumeration i.succ).val ≠ root := by
    apply O.parent_ne_root_of_ne_branchRoot
    intro he
    exact Fin.succ_ne_zero i (enumeration.injective (he.trans hFirst.symm))
  let index (i : Fin n) := enumeration.symm (O.branchParent (enumeration i.succ) (hParent i))
  refine ⟨enumeration, hFirst, index, ?_, ?_⟩
  · intro i
    have hOrder := O.branchEnumeration_parent_earlier (enumeration i.succ) (hParent i)
    have hIndex : ((finCongr hCard.symm) i.succ).val = i.succ.val := rfl
    rw [show O.branchEnumeration.symm (enumeration i.succ) = (finCongr hCard.symm) i.succ by
      simp [enumeration]] at hOrder
    exact hOrder
  · intro i
    have he : enumeration (index i) = O.branchParent (enumeration i.succ) (hParent i) :=
      enumeration.apply_symm_apply _
    exact congrArg (fun v : O.BranchVertex b => v.val.val) he

namespace IndexedBranch

variable {O : RootedOrientation G root} {b : O.Branch} {n : ℕ}

def indices (C : O.IndexedBranch b n) : List ℕ := List.ofFn (fun i => (C.parentIndex i).val)

theorem indices_valid (C : O.IndexedBranch b n) : ValidParents 1 C.indices := by
  apply validParents_ofFn
  intro i
  have hi := C.parentEarlier i
  change (C.parentIndex i).val < i.succ.val at hi
  simp only [Fin.val_succ] at hi
  omega

def shifts (C : O.IndexedBranch b n) : List Coeff :=
  scheduleShifts [RootedChains.root] start C.indices

theorem shifts_earlier (C : O.IndexedBranch b n) : EarlierParents [RootedChains.root] start C.shifts :=
  scheduleShifts_earlier C.indices_valid (fun _ h => h)

@[simp] theorem shifts_length (C : O.IndexedBranch b n) : C.shifts.length = n := by
  simp [shifts, scheduleShifts_length, indices]

def coefficientRows (C : O.IndexedBranch b n) : List Coeff :=
  RootedChains.root :: labels plus start C.shifts

@[simp] theorem coefficientRows_length (C : O.IndexedBranch b n) : C.coefficientRows.length = n + 1 := by
  simp [coefficientRows]

def coeffAt (C : O.IndexedBranch b n) (i : Fin (n + 1)) : Coeff :=
  C.coefficientRows[i.val]?.getD RootedChains.root

@[simp] theorem coeffAt_root (C : O.IndexedBranch b n) : C.coeffAt 0 = RootedChains.root := rfl

theorem coefficients_in_order (C : O.IndexedBranch b n) :
    List.ofFn C.coeffAt = C.coefficientRows := by
  apply List.ext_getElem
  · simp
  · intro i hL hR
    rw [List.getElem_ofFn]
    simp [coeffAt, List.getElem?_eq_getElem hR]

/-- The computed colour at each proper vertex is the sum of the coefficients at its actual endpoints. -/
theorem properColours_in_order (C : O.IndexedBranch b n) :
    colours plus start C.shifts = List.ofFn (fun i => plus (C.coeffAt i.succ) (C.coeffAt (C.parentIndex i))) := by
  have hCompute := scheduled_colours_eq_edge_sums
    (prior := [RootedChains.root]) (input := start) (parents := C.indices) C.indices_valid
  change colours plus start C.shifts = (labels plus start C.shifts).zipWith plus
    (C.indices.map fun i => C.coefficientRows[i]?.getD RootedChains.root) at hCompute
  rw [hCompute]
  apply List.ext_getElem
  · simp [indices]
  · intro i hL hR
    have hi : i < n := by simpa using hR
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
      List.getElem?_zipWith, List.getElem?_map]
    simp [indices, hi, coeffAt, coefficientRows]

end IndexedBranch

end Lax902677Proofs.RootedOrientation
