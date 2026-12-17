import Lax902677Proofs.BranchSchedule
import Lax902677Proofs.RemainingGraphCertificates
import Lax902677Proofs.TwoRootedChains

/-! ## Indexed Forest -/

section

/-! Parent-before-child indexing for forests whose starting parents have fixed labels. -/

namespace Lax902677Proofs.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W}

structure IndexedForest (O : RootedOrientation H p) (boundary : List W)
    (region : Set {x : W // x ≠ p}) (n : ℕ) where
  vertex : Fin n ≃ region
  parentIndex : Fin n → ℕ
  parentEarlier : ∀ i, parentIndex i < boundary.length + i.val
  parentActual : ∀ i,
    (boundary ++ List.ofFn (fun j => (vertex j).val.val))[parentIndex i]? =
      some (O.parent (vertex i).val)

/-- Sort the new vertices by distance, with a prefix of already assigned boundary parents. -/
noncomputable def indexedForest (O : RootedOrientation H p) (boundary : List W)
    (region : Set {x : W // x ≠ p}) [Fintype region]
    (hClosed : ∀ v : region, O.parent v.val ∈ boundary ∨ ∃ w : region, w.val.val = O.parent v.val) :
    O.IndexedForest boundary region (Fintype.card region) := by
  classical
  let rank (v : region) := H.dist v.val.val p
  let vertex := increasingEnumeration rank
  let index (i : Fin (Fintype.card region)) : ℕ :=
    if h : O.parent (vertex i).val ∈ boundary then boundary.idxOf (O.parent (vertex i).val) else
      boundary.length + (vertex.symm ((hClosed (vertex i)).resolve_left h).choose).val
  refine ⟨vertex, index, ?_, ?_⟩
  · intro i
    unfold index
    split
    · rename_i h
      exact (List.idxOf_lt_length_of_mem h).trans_le (Nat.le_add_right _ _)
    · rename_i h
      let q := ((hClosed (vertex i)).resolve_left h).choose
      have hq : q.val.val = O.parent (vertex i).val := ((hClosed (vertex i)).resolve_left h).choose_spec
      have hRank : rank q < rank (vertex i) := by
        unfold rank
        rw [hq]
        have hd := O.parentDistance (vertex i).val
        omega
      have hEarlier := increasingEnumeration_earlier (rank := rank) hRank
      have hi : (vertex.symm (vertex i)).val = i.val := by simp
      change boundary.length + (vertex.symm q).val < boundary.length + i.val
      exact Nat.add_lt_add_left (hi ▸ hEarlier) _
  · intro i
    unfold index
    split
    · rename_i h
      have hBound := List.idxOf_lt_length_of_mem h
      rw [List.getElem?_append_left hBound, List.getElem?_eq_getElem hBound, List.getElem_idxOf]
    · rename_i h
      let q := ((hClosed (vertex i)).resolve_left h).choose
      have hq : q.val.val = O.parent (vertex i).val := ((hClosed (vertex i)).resolve_left h).choose_spec
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      change (List.ofFn (fun j => (vertex j).val.val))[(vertex.symm q).val]? = _
      have hBound : (vertex.symm q).val < (List.ofFn (fun j => (vertex j).val.val)).length := by
        simpa only [List.length_ofFn] using (vertex.symm q).isLt
      rw [List.getElem?_eq_getElem hBound, List.getElem_ofFn]
      change some (vertex (vertex.symm q)).val.val = _
      rw [Equiv.apply_symm_apply, hq]

namespace IndexedForest

variable {O : RootedOrientation H p} {boundary : List W} {region : Set {x : W // x ≠ p}} {n : ℕ}

def indices (C : O.IndexedForest boundary region n) : List ℕ := List.ofFn C.parentIndex

theorem indices_valid (C : O.IndexedForest boundary region n) : ValidParents boundary.length C.indices :=
  validParents_ofFn _ _ C.parentEarlier

def plan (C : O.IndexedForest boundary region n) (multiples : List ℕ)
    (hLength : multiples.length = boundary.length) (hPositive : ∀ m ∈ multiples, 0 < m) : ForestPlan where
  multiples := multiples
  shifts := scheduleShifts (forestParents multiples) start C.indices
  positive := hPositive
  valid := scheduleShifts_earlier (by simpa [forestParents, hLength] using C.indices_valid) (fun _ h => h)

theorem plan_shifts_length (C : O.IndexedForest boundary region n) (multiples : List ℕ)
    (hLength : multiples.length = boundary.length) (hPositive : ∀ m ∈ multiples, 0 < m) :
    (C.plan multiples hLength hPositive).shifts.length = n := by
  simp [plan, scheduleShifts_length, indices]

theorem plan_shifts_parent_lookup (C : O.IndexedForest boundary region n) (multiples : List ℕ)
    (hLength : multiples.length = boundary.length) (hPositive : ∀ m ∈ multiples, 0 < m) :
    let F := C.plan multiples hLength hPositive
    F.shifts = List.ofFn (fun i => (forestParents multiples ++ F.rows)[C.parentIndex i]?.getD root) := by
  have h := scheduleShifts_eq_final_lookup (prior := forestParents multiples) (input := start)
    (by simpa [forestParents, hLength] using C.indices_valid)
  simpa [plan, ForestPlan.rows, indices, List.map_ofFn, Function.comp_def] using h

end IndexedForest

end Lax902677Proofs.RootedOrientation

end

/-! ## Two Chain Forest -/

section

/-! Evaluate the colours of a parent-ordered forest after an additive change of forms. -/

namespace Lax902677Proofs.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

/-- Reuse the chronological forest construction with a boundary of nonroot vertices. -/
def IndexedForest.ordered {seeds : List {x : W // x ≠ p}} {region : Set {x : W // x ≠ p}} {n : ℕ}
    (C : O.IndexedForest (seeds.map Subtype.val) region n) :
    O.OrderedForest seeds (List.ofFn fun i => (C.vertex i).val) where
  parentIndex i := C.parentIndex ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  earlier i := by simpa only [List.length_map] using
    C.parentEarlier ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  parentActual i := by
    let j : Fin n := ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    have h := C.parentActual j
    have hBound : C.parentIndex j < (seeds ++ List.ofFn (fun i => (C.vertex i).val)).length := by
      have hEarlier := C.parentEarlier j
      simp only [List.length_map] at hEarlier
      simp only [List.length_append, List.length_ofFn]
      exact hEarlier.trans_le (Nat.add_le_add_left j.isLt.le _)
    change ((seeds.map Subtype.val) ++ List.ofFn (Subtype.val ∘ fun i => (C.vertex i).val))[C.parentIndex j]? = _ at h
    rw [← List.map_ofFn, ← List.map_append, List.getElem?_map, List.getElem?_eq_getElem hBound] at h
    rw [List.getElem_ofFn]
    exact (Option.some.inj h).symm

namespace OrderedForest

variable {seeds order : List {v : W // v ≠ p}}

/-- The actual forest colours follow the additive images of the computed shifts, provided the
fixed boundary and forest vertices have their computed values. -/
theorem mapped_chain_colours {A : Type} (F : O.OrderedForest seeds order)
    (value : W → A) (add : A → A → A) (evaluate : Coeff → A)
    (hAdd : ∀ u v, evaluate (plus u v) = add (evaluate u) (evaluate v))
    (input : Coeff) (prior : List Coeff)
    (hSeeds : seeds.map (value ∘ Subtype.val) = prior.map evaluate)
    (hRows : order.map (value ∘ Subtype.val) =
      (labels plus input (scheduleShifts prior input F.parents)).map evaluate) :
    order.map (fun v => add (value v.val) (value (O.parent v))) =
      (colours plus input (scheduleShifts prior input F.parents)).map evaluate := by
  have hN : prior.length = seeds.length := by
    simpa only [List.length_map] using congrArg List.length hSeeds.symm
  have h := scheduled_colours_eq_edge_sums (prior := prior) (input := input) (hN.symm ▸ F.parents_valid)
  rw [map_endpoint_sums]
  change List.zipWith add (order.map (value ∘ Subtype.val)) (order.map (value ∘ O.parent)) = _
  rw [F.parent_values value (evaluate root), hRows, h, List.map_append, hSeeds, hRows,
    ← List.map_append, List.map_zipWith, List.zipWith_map]
  simp only [List.getElem?_map, Option.getD_map, hAdd]
  rw [List.zipWith_map_right]

end OrderedForest

end Lax902677Proofs.RootedOrientation

end

/-! ## Boundary Ordered Forest -/

section

/-!
A parent-ordered forest may use the graph root itself as a fixed boundary
parent.
-/

namespace Lax902677Proofs.RootedOrientation

open RootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

structure BoundaryOrderedForest (O : RootedOrientation H p)
    (seeds : List W) (order : List {w : W // w ≠ p}) where
  parentIndex : Fin order.length → ℕ
  earlier : ∀ i, parentIndex i < seeds.length + i.val
  parentActual : ∀ i,
    (seeds ++ order.map Subtype.val)[parentIndex i]? = some (O.parent order[i.val])

def IndexedForest.boundaryOrdered {seeds : List W} {region : Set {w : W // w ≠ p}} {n : ℕ}
    (C : O.IndexedForest seeds region n) :
    O.BoundaryOrderedForest seeds (List.ofFn fun i => (C.vertex i).val) where
  parentIndex i := C.parentIndex ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  earlier i := C.parentEarlier ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
  parentActual i := by
    simp only [List.map_ofFn, List.getElem_ofFn]
    exact C.parentActual ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩

def OrderedForest.asBoundary {seeds order : List {w : W // w ≠ p}} (F : O.OrderedForest seeds order) :
    O.BoundaryOrderedForest (seeds.map Subtype.val) order where
  parentIndex := F.parentIndex
  earlier i := by simpa only [List.length_map] using F.earlier i
  parentActual i := by
    have hLen : F.parentIndex i < (seeds ++ order).length := by
      rw [List.length_append]
      exact (F.earlier i).trans_le (Nat.add_le_add_left i.isLt.le _)
    rw [← List.map_append, List.getElem?_map, List.getElem?_eq_getElem hLen, Option.map_some]
    exact congrArg some (F.parentActual i).symm

namespace BoundaryOrderedForest

variable {seeds : List W} {order : List {w : W // w ≠ p}}

def parents (F : O.BoundaryOrderedForest seeds order) : List ℕ :=
  List.ofFn F.parentIndex

theorem parents_valid (F : O.BoundaryOrderedForest seeds order) : ValidParents seeds.length F.parents :=
  validParents_ofFn _ _ F.earlier

theorem parent_values {A : Type*} (F : O.BoundaryOrderedForest seeds order) (value : W → A) (fallback : A) :
    order.map (value ∘ O.parent) =
      F.parents.map (fun i => ((seeds ++ order.map Subtype.val).map value)[i]?.getD fallback) := by
  apply List.ext_getElem
  · simp [parents]
  · intro i hLeft hRight
    have hi : i < order.length := by simpa using hLeft
    let j : Fin order.length := ⟨i, hi⟩
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, parents,
      List.getElem?_ofFn, hi, dif_pos, Option.some.injEq, Function.comp_def]
    rw [show (seeds ++ order.map Subtype.val)[F.parentIndex ⟨i, hi⟩]? =
      some (O.parent order[i]) from F.parentActual j]
    rfl

theorem mapped_chain_colours {A : Type} (F : O.BoundaryOrderedForest seeds order)
    (value : W → A) (add : A → A → A) (evaluate : Coeff → A)
    (hAdd : ∀ u v, evaluate (plus u v) = add (evaluate u) (evaluate v))
    (input : Coeff) (prior : List Coeff)
    (hSeeds : seeds.map value = prior.map evaluate)
    (hRows : order.map (value ∘ Subtype.val) =
      (labels plus input (scheduleShifts prior input F.parents)).map evaluate) :
    order.map (fun v => add (value v.val) (value (O.parent v))) =
      (colours plus input (scheduleShifts prior input F.parents)).map evaluate := by
  have hN : prior.length = seeds.length := by
    simpa only [List.length_map] using congrArg List.length hSeeds.symm
  have h := scheduled_colours_eq_edge_sums (prior := prior) (input := input) (hN.symm ▸ F.parents_valid)
  rw [map_endpoint_sums]
  change List.zipWith add (order.map (value ∘ Subtype.val)) (order.map (value ∘ O.parent)) = _
  rw [F.parent_values value (evaluate root), hRows, h, List.map_append, List.map_map, hSeeds, hRows,
    ← List.map_append, List.map_zipWith, List.zipWith_map]
  simp only [List.getElem?_map, Option.getD_map, hAdd]
  rw [List.zipWith_map_right]

end BoundaryOrderedForest

end Lax902677Proofs.RootedOrientation

end
