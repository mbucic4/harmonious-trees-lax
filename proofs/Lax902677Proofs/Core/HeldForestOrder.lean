import Lax902677Proofs.BoundaryOrderedForest
import Lax902677Proofs.Core.HeldRegions

/-! The reserved descendants of the positive-slope seeds form an
actual parent-ordered forest up to every fixed successor boundary. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {root : V}
  (P : ParentDepth V) (O : RootedOrientation G root)

theorem exists_held_forest_order (fixed : Finset V) (seeds : List V)
    (hRoot : root ∈ fixed)
    (hParent : ∀ v : {v : V // v ≠ root}, P.parent v.val = O.parent v) :
    ∃ order : List {v : V // v ≠ root}, Nonempty (O.BoundaryOrderedForest seeds order) ∧
      (order.map Subtype.val).Nodup ∧
      ∀ v, v ∈ order.map Subtype.val ↔ v ∈ P.heldRegion fixed seeds.toFinset ∧ v ∉ seeds := by
  classical
  let region : Set {v : V // v ≠ root} :=
    {v | v.val ∈ P.heldRegion fixed seeds.toFinset ∧ v.val ∉ seeds}
  letI : Fintype region := Fintype.ofFinite _
  have hClosed (v : region) : O.parent v.val ∈ seeds ∨
      ∃ w : region, w.val.val = O.parent v.val := by
    have hParent' := hParent v.val
    have hv : v.val.val ∈ P.heldRegion fixed seeds.toFinset ∧ v.val.val ∉ seeds := v.property
    rcases P.held_parent_or_start hv.1 with hS|hH
    · exact ((hv.2 (List.mem_toFinset.mp hS))).elim
    rw [hParent'] at hH
    by_cases hS : O.parent v.val ∈ seeds
    · exact Or.inl hS
    · have hNe : O.parent v.val ≠ root := by
        intro he
        exact P.held_avoids_fixed hH (he.symm ▸ hRoot)
      exact Or.inr ⟨⟨⟨_,hNe⟩,⟨hH,hS⟩⟩,rfl⟩
  let F := O.indexedForest seeds region hClosed
  let order : List {v : V // v ≠ root} := List.ofFn (fun i => (F.vertex i).val)
  have hInj : Function.Injective (fun i => (F.vertex i).val.val) := by
    intro i j he
    exact F.vertex.injective (Subtype.ext (Subtype.ext he))
  refine ⟨order,⟨F.boundaryOrdered⟩,?_,?_⟩
  · change ((List.ofFn fun i => (F.vertex i).val).map Subtype.val).Nodup
    rw [List.map_ofFn]
    exact List.nodup_ofFn_ofInjective hInj
  · intro v
    change v ∈ (List.ofFn fun i => (F.vertex i).val).map Subtype.val ↔ _
    rw [List.map_ofFn,List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact (F.vertex i).property
    · rintro ⟨hv,hs⟩
      have hNe : v ≠ root := fun he => P.held_avoids_fixed hv (he.symm ▸ hRoot)
      let member : region := ⟨⟨v,hNe⟩,hv,hs⟩
      exact ⟨F.vertex.symm member,by simp [member]⟩

end Lax902677Proofs.Compact.ParentDepth
