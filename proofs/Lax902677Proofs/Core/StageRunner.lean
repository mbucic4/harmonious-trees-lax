import Lax902677Proofs.Core.RoundPieces

/-! Run one layer of closing rounds. Earlier rows remain fixed, while a
round may choose its labels and draw from its allotted hub leaves. -/

namespace Lax902677Proofs.Compact

structure StageBatch (V : Type*) where
  required : Finset V
  optional : Finset V
  restore : Finset V

namespace StageBatch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def footprint (B : StageBatch V) : Finset V := B.required ∪ B.optional

def Independent (A B : StageBatch V) : Prop :=
  Disjoint A.footprint B.footprint ∧ Disjoint A.restore B.restore

def Ready (B : StageBatch V) (P : PartialRows parent root) : Prop :=
  (∀ v ∈ B.footprint, v ∉ P.used) ∧ B.restore ⊆ P.temporary

structure Finished (B : StageBatch V) (P : PartialRows parent root)
    (C missing : ℤ) (Q : P.Patch) : Prop where
  required : B.required ⊆ (Q.newRows.map Prod.fst).toFinset
  footprint : (Q.newRows.map Prod.fst).toFinset ⊆ B.footprint
  restore : Q.restore = B.restore
  no_temp : Q.newTemporary = ∅
  balanced : Q.apply.Balanced missing
  magnitude : ∀ a ∈ Q.newRows.map Prod.snd, |a| ≤ C

def Installable (B : StageBatch V) (base : PartialRows parent root) (ambient : Finset V)
    (C missing : ℤ) : Prop :=
  ∀ P : PartialRows parent root, RoundPiece.Keeps base P →
    (∀ v ∈ P.used, v ∈ ambient) → B.Ready P → P.Balanced missing →
    ∃ Q : P.Patch, B.Finished P C missing Q

theorem Ready.after {A B : StageBatch V} {P : PartialRows parent root}
    {C missing : ℤ} {Q : P.Patch} (h : B.Ready P)
    (hI : A.Independent B) (hQ : A.Finished P C missing Q) : B.Ready Q.apply := by
  refine ⟨?_,?_⟩
  · intro v hv hu
    rw [Q.used_append,List.mem_append] at hu
    rcases hu with hu|hu
    · exact h.1 v hv hu
    · exact Finset.disjoint_left.mp hI.1 (hQ.footprint (List.mem_toFinset.mpr hu)) hv
  · intro v hv
    change v ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary
    apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨h.2 hv,fun hu =>
      Finset.disjoint_left.mp hI.2 (hQ.restore ▸ hu) hv⟩

def merge : List (StageBatch V) → StageBatch V
  | [] => ⟨∅,∅,∅⟩
  | A :: rest => ⟨A.required ∪ (merge rest).required,A.optional ∪ (merge rest).optional,
      A.restore ∪ (merge rest).restore⟩

theorem merge_restore_subset {batches : List (StageBatch V)} {T : Finset V}
    (h : ∀ A ∈ batches, A.restore ⊆ T) : (merge batches).restore ⊆ T := by
  induction batches with
  | nil => exact Finset.empty_subset _
  | cons A rest ih =>
    exact Finset.union_subset (h A List.mem_cons_self) (ih (fun B hB => h B (List.mem_cons_of_mem _ hB)))

theorem exists_stage_patch (batches : List (StageBatch V)) (hI : batches.Pairwise Independent)
    (base P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ A ∈ batches, A.footprint ⊆ ambient)
    (C missing : ℤ) (hOld : P.Balanced missing)
    (hReady : ∀ B ∈ batches, B.Ready P)
    (hInstall : ∀ B ∈ batches, B.Installable base ambient C missing) :
    ∃ Q : P.Patch, (merge batches).Finished P C missing Q := by
  induction batches generalizing P with
  | nil =>
    let Q : P.Patch := ⟨[],∅,∅,List.nodup_nil,List.nodup_nil,
      fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim,
      Finset.empty_subset _,fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim,fun _ h => (List.not_mem_nil h).elim⟩
    refine ⟨Q,⟨Finset.empty_subset _,?_,rfl,rfl,?_,fun _ h => (List.not_mem_nil h).elim⟩⟩
    · exact Finset.empty_subset _
    · apply Q.balance hOld
      simp [PartialRows.Patch.restoredChildren,Q]
  | cons A rest ih =>
    obtain ⟨hCross,hTail⟩ := List.pairwise_cons.mp hI
    obtain ⟨Q,hQ⟩ := hInstall A List.mem_cons_self P hKeep hAmbient (hReady A List.mem_cons_self) hOld
    have hOldReady (B : StageBatch V) (hB : B ∈ rest) : B.Ready P :=
      hReady B (List.mem_cons_of_mem _ hB)
    have hNewAmbient (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient := by
      rw [Q.used_append,List.mem_append] at hv
      exact hv.elim (hAmbient v)
        (fun hu => hDomain A List.mem_cons_self (hQ.footprint (List.mem_toFinset.mpr hu)))
    obtain ⟨R,hR⟩ := ih hTail Q.apply (hKeep.extend Q) hNewAmbient
      (fun B hB => hDomain B (List.mem_cons_of_mem _ hB)) hQ.balanced
      (fun B hB => (hOldReady B hB).after (hCross B hB) hQ)
      (fun B hB => hInstall B (List.mem_cons_of_mem _ hB))
    refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · change A.required ∪ (merge rest).required ⊆
        ((Q.newRows ++ R.newRows).map Prod.fst).toFinset
      rw [List.map_append,List.toFinset_append]
      exact Finset.union_subset_union hQ.required hR.required
    · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset ⊆ (merge (A::rest)).footprint
      rw [List.map_append,List.toFinset_append]
      have h := Finset.union_subset_union hQ.footprint hR.footprint
      simpa only [merge,footprint,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using h
    · change Q.restore ∪ (R.restore ∩ P.temporary) = _
      have hr : (merge rest).restore ⊆ P.temporary :=
        merge_restore_subset (fun B hB => (hOldReady B hB).2)
      rw [hQ.restore,hR.restore,Finset.inter_eq_left.mpr hr]
      rfl
    · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
      simp [hQ.no_temp,hR.no_temp]
    · rw [PartialRows.Patch.compose_apply]
      exact hR.balanced
    · intro z hz
      change z ∈ (Q.newRows ++ R.newRows).map Prod.snd at hz
      rw [List.map_append,List.mem_append] at hz
      exact hz.elim (hQ.magnitude z) (hR.magnitude z)

end StageBatch

end Lax902677Proofs.Compact
