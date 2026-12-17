import Lax902677Proofs.Core.PartialRows
import Lax902677Proofs.Core.PatchTransfer
import Lax902677Proofs.Core.SimulatedGraph

/-! A neutral zero-child packet translates all its labels by a free
parameter and leaves a specified child available for a repair or chain. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure FreePacket (P : PartialRows parent root) where
  rows : List (V × ℤ)
  temporary : Finset V
  head : V
  spare : V
  head_row : (head,0) ∈ rows
  spare_parent : parent spare = head
  spare_unused : spare ∉ (rows.map Prod.fst)
  keys_nodup : (rows.map Prod.fst).Nodup
  offsets_nodup : (rows.map Prod.snd).Nodup
  fresh : ∀ v ∈ rows.map Prod.fst, v ∉ P.used
  temporary_member : ∀ v ∈ temporary, v ∈ rows.map Prod.fst
  parent_ready : ∀ v ∈ rows.map Prod.fst, v ∉ temporary → parent v ∈ P.used
  neutral :
    (rows.map (fun (v,o) => if v ∈ temporary then o else o + P.value (parent v))).Perm
      (rows.map Prod.snd)

namespace FreePacket

variable {P : PartialRows parent root} (F : FreePacket P)

/-- Reuse a prepared packet after assignments on disjoint graph vertices. -/
def rebase (R : PartialRows parent root)
    (hKept : ∀ v ∈ P.used, v ∈ R.used ∧ R.value v = P.value v)
    (hFresh : ∀ v ∈ F.rows.map Prod.fst, v ∉ R.used) : FreePacket R where
  rows := F.rows
  temporary := F.temporary
  head := F.head
  spare := F.spare
  head_row := F.head_row
  spare_parent := F.spare_parent
  spare_unused := F.spare_unused
  keys_nodup := F.keys_nodup
  offsets_nodup := F.offsets_nodup
  fresh := hFresh
  temporary_member := F.temporary_member
  parent_ready := fun v hv ht => (hKept _ (F.parent_ready v hv ht)).1
  neutral := by
    have hEq :
        F.rows.map (fun (v,o) => if v ∈ F.temporary then o else o+R.value (parent v)) =
          F.rows.map (fun (v,o) => if v ∈ F.temporary then o else o+P.value (parent v)) := by
      apply List.map_congr_left
      rintro ⟨v,o⟩ hv
      by_cases ht : v ∈ F.temporary
      · simp [ht]
      · have hu : v ∈ F.rows.map Prod.fst := List.mem_map_of_mem hv
        simp [ht,(hKept _ (F.parent_ready _ hu ht)).2]
    rw [hEq]
    exact F.neutral

def translated (x : ℤ) : List (V × ℤ) := F.rows.map (fun (v,a) => (v,x+a))

@[simp] theorem translated_keys (x : ℤ) : (F.translated x).map Prod.fst = F.rows.map Prod.fst := by
  simp [translated,List.map_map,Function.comp_def]

@[simp] theorem translated_labels (x : ℤ) :
    (F.translated x).map Prod.snd = (F.rows.map Prod.snd).map (x+·) := by
  simp [translated,List.map_map,Function.comp_def]

theorem translated_head (x : ℤ) : (F.head,x) ∈ F.translated x := by
  exact List.mem_map.mpr ⟨(F.head,0),F.head_row,by simp⟩

theorem neutral_in_patch (x : ℤ) (Q : P.Patch)
    (hRows : ∀ r ∈ F.translated x, r ∈ Q.newRows)
    (hTemp : ∀ v ∈ F.rows.map Prod.fst, v ∈ Q.newTemporary ↔ v ∈ F.temporary) :
    ((F.rows.map Prod.fst).map Q.apply.colour).Perm ((F.translated x).map Prod.snd) := by
  have hLocal :
      ((F.rows.map Prod.fst).map Q.apply.colour) =
        (F.rows.map (fun (v,o) => if v ∈ F.temporary then o else o+P.value (parent v))).map (x+·) := by
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left
    rintro ⟨v,o⟩ h
    have hv : v ∈ F.rows.map Prod.fst := List.mem_map.mpr ⟨(v,o),h,rfl⟩
    have hNew : (v,x+o) ∈ Q.newRows := hRows _ (List.mem_map.mpr ⟨(v,o),h,rfl⟩)
    have hVal := Q.value_added v _ hNew
    by_cases hT : v ∈ F.temporary
    · simp only [if_pos hT]
      exact (Q.new_temporary_colour ((hTemp v hv).mpr hT)).trans hVal
    · have hKey : v ∈ Q.newRows.map Prod.fst := List.mem_map.mpr ⟨(v,x+o),hNew,rfl⟩
      simp only [if_neg hT]
      rw [Q.new_actual_colour hKey (fun e => hT ((hTemp v hv).mp e)),hVal,
        Q.value_kept _ (F.parent_ready v hv hT),add_assoc]
  rw [hLocal,F.translated_labels]
  exact F.neutral.map (x+·)

theorem install (x : ℤ) (hOld : ∀ y ∈ (F.translated x).map Prod.snd, y ∉ P.rows.map Prod.snd) :
    ∃ Q : P.Patch, Q.newRows = F.translated x ∧ Q.restore = ∅ ∧
      Q.newTemporary = F.temporary ∧ Q.Transfer [] [] ∧
      (∀ v o, (v,o) ∈ F.rows → Q.apply.value v = x+o) := by
  let L := F.translated x
  have hKeys : L.map Prod.fst = F.rows.map Prod.fst := F.translated_keys x
  have hValsN : (L.map Prod.snd).Nodup := by
    rw [F.translated_labels]
    exact F.offsets_nodup.map (fun _ _ he => add_left_cancel he)
  let Q : P.Patch :=
    ⟨L,∅,F.temporary,hKeys.symm ▸ F.keys_nodup,hValsN,
      fun v hv => F.fresh v (hKeys ▸ hv),hOld,Finset.empty_subset _,
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun v hv => hKeys.symm ▸ F.temporary_member v hv,
      fun v hv hn => List.mem_append_left _ (F.parent_ready v (hKeys ▸ hv) hn)⟩
  have hNeutral := F.neutral_in_patch x Q (fun _ h => h) (fun _ _ => Iff.rfl)
  have hRestore : Q.restoredChildren = [] := by simp [PartialRows.Patch.restoredChildren,Q]
  have hB : Q.Transfer [] [] := by
    change ([] ++ (Q.restoredChildren ++ L.map Prod.fst).map Q.apply.colour).Perm
      (Q.restoredChildren.map P.colour ++ L.map Prod.snd ++ [])
    simpa only [hRestore,hKeys,List.nil_append,List.append_nil,List.map_nil] using hNeutral
  refine ⟨Q,rfl,rfl,rfl,hB,?_⟩
  intro v o hv
  exact Q.value_added v (x+o) (List.mem_map.mpr ⟨(v,o),hv,rfl⟩)

def real (P : PartialRows parent root) (head spare : V)
    (hHead : head ∉ P.used) (hSpare : spare ≠ head) (hEdge : parent spare = head) :
    FreePacket P where
  rows := [(head,0)]
  temporary := {head}
  head := head
  spare := spare
  head_row := List.mem_cons_self
  spare_parent := hEdge
  spare_unused := by simpa using hSpare
  keys_nodup := by simp
  offsets_nodup := by simp
  fresh := fun v h => by simpa only [List.map_cons,List.map_nil,List.mem_singleton.mp h] using hHead
  temporary_member := fun v h => by simpa using h
  parent_ready := fun v hv hn => (hn (by simpa using hv)).elim
  neutral := by simp

def realAtRoot (P : PartialRows parent root) (head spare : V)
    (hHead : head ∉ P.used) (hSpare : spare ≠ head) (hEdge : parent spare = head)
    (hRoot : parent head = root) : FreePacket P :=
  { real P head spare hHead hSpare hEdge with
    temporary := ∅
    temporary_member := fun v h => (Finset.notMem_empty v h).elim
    parent_ready := fun v hv _ => by
      have he : v = head := by simpa [real] using hv
      subst v
      exact hRoot.symm ▸ P.root_used
    neutral := by simp [real,hRoot,P.root_value] }

def simulated (P : PartialRows parent root) {site : V} (place : SimulatedPlace parent site) (X : ℤ)
    (hSite : site ∈ P.used) (hPreUsed : ∀ i, place.preliminary i ∈ P.used)
    (hPre : ∀ i, P.value (place.preliminary i) = simulatedPrelim (P.value site) X i)
    (hFresh : ∀ i, place.free i ∉ P.used) (hp : P.value site ≠ 0)
    (h₁ : X+P.value site ≠ 0) (h₂ : X+2*P.value site ≠ 0) : FreePacket P where
  rows := [(place.children 7,0),(place.below 1,P.value site),(place.below 6,X+2*P.value site)]
  temporary := ∅
  head := place.children 7
  spare := place.below 7
  head_row := List.mem_cons_self
  spare_parent := place.below_parent 7
  spare_unused := by
    have hChild := (place.disjoint 7 7).symm
    have hOne : place.below 7 ≠ place.below 1 :=
      fun h => (by decide : (7 : Fin 8) ≠ 1) (place.below_injective h)
    have hSix : place.below 7 ≠ place.below 6 :=
      fun h => (by decide : (7 : Fin 8) ≠ 6) (place.below_injective h)
    simp [hChild,hOne,hSix]
  keys_nodup := by
    have hDiff : place.below 1 ≠ place.below 6 :=
      fun h => (by decide : (1 : Fin 8) ≠ 6) (place.below_injective h)
    simp [place.disjoint,hDiff]
  offsets_nodup := by
    have h : P.value site ≠ X+2*P.value site := by omega
    simp [Ne.symm hp,Ne.symm h₂,h]
  fresh := by
    intro v hv
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact hFresh 0
    · exact hFresh 1
    · exact hFresh 2
  temporary_member := fun v hv => (Finset.notMem_empty v hv).elim
  parent_ready := by
    intro v hv _
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · rwa [place.child_parent]
    · rw [place.below_parent]
      exact hPreUsed 1
    · rw [place.below_parent]
      exact hPreUsed 6
  neutral := by
    let p := P.value site
    have hA : P.value (place.children 1) = X+p := hPre 1
    have hB : P.value (place.children 6) = -(X+2*p) := hPre 6
    have h : (simulatedFree p X 0) = ![(0:ℤ),p,X+2*p] := by
      funext i
      fin_cases i <;> simp [simulatedFree]
    have hNeutral := simulatedFree_neutral p X 0
    rw [h] at hNeutral
    simpa [place.child_parent,place.below_parent,hA,hB,simulatedFreeParent,List.ofFn_succ,
      add_comm,p] using hNeutral

end FreePacket

end Lax902677Proofs.Compact
