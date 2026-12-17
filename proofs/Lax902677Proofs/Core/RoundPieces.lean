import Lax902677Proofs.Core.PatchTransfer

/-! Install a finite round of predetermined graph operations. All its
numerical sites remain reserved while its pieces are installed. -/

namespace Lax902677Proofs.Compact

structure RoundPiece (V : Type*) where
  keys : Finset V
  restore : Finset V
  sites : Finset ℤ
  input : List ℤ
  output : List ℤ

namespace RoundPiece

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def Independent (A B : RoundPiece V) : Prop :=
  Disjoint A.keys B.keys ∧ Disjoint A.restore B.restore ∧ Disjoint A.sites B.sites

def Keeps (base current : PartialRows parent root) : Prop :=
  ∀ v ∈ base.used, v ∈ current.used ∧ current.value v = base.value v

theorem Keeps.refl (P : PartialRows parent root) : Keeps P P := fun v h => ⟨h,rfl⟩

theorem Keeps.trans {base middle current : PartialRows parent root}
    (hb : Keeps base middle) (hc : Keeps middle current) : Keeps base current := by
  intro v hv
  obtain ⟨hu,he⟩ := hb v hv
  obtain ⟨hu',he'⟩ := hc v hu
  exact ⟨hu',he'.trans he⟩

theorem Keeps.extend {base P : PartialRows parent root} (h : Keeps base P) (Q : P.Patch) :
    Keeps base Q.apply := by
  intro v hv
  obtain ⟨hu,he⟩ := h v hv
  refine ⟨?_,(Q.value_kept _ hu).trans he⟩
  rw [Q.used_append]
  exact List.mem_append_left _ hu

def Ready (A : RoundPiece V) (P : PartialRows parent root) : Prop :=
  (∀ v ∈ A.keys, v ∉ P.used) ∧ A.restore ⊆ P.temporary ∧
    (∀ z ∈ A.sites, z ∉ P.rows.map Prod.snd)

structure Realization (A : RoundPiece V) (P : PartialRows parent root)
    (reserved : Finset ℤ) (accept : ℤ → Prop) (Q : P.Patch) : Prop where
  keys : (Q.newRows.map Prod.fst).toFinset = A.keys
  restore : Q.restore = A.restore
  no_temp : Q.newTemporary = ∅
  transfer : Q.Transfer A.input A.output
  fresh : ∀ z ∈ Q.newRows.map Prod.snd, z ∈ A.sites ∨ z ∉ reserved
  bound : ∀ z ∈ Q.newRows.map Prod.snd, accept z

def Installable (A : RoundPiece V) (base : PartialRows parent root)
    (ambient : Finset V) (reserved : Finset ℤ) (accept : ℤ → Prop) : Prop :=
  ∀ P : PartialRows parent root, Keeps base P → (∀ v ∈ P.used, v ∈ ambient) → A.Ready P →
    ∃ Q : P.Patch, A.Realization P reserved accept Q

theorem Ready.after {A B : RoundPiece V} {P : PartialRows parent root}
    {reserved : Finset ℤ} {accept : ℤ → Prop} {Q : P.Patch}
    (h : B.Ready P) (hI : A.Independent B) (hProtected : B.sites ⊆ reserved)
    (hQ : A.Realization P reserved accept Q) : B.Ready Q.apply := by
  refine ⟨?_,?_,?_⟩
  · intro v hv hu
    rw [Q.used_append,List.mem_append] at hu
    rcases hu with hu|hu
    · exact h.1 v hv hu
    · exact Finset.disjoint_left.mp hI.1 (hQ.keys ▸ List.mem_toFinset.mpr hu) hv
  · intro v hv
    change v ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary
    apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨h.2.1 hv,fun hu =>
      Finset.disjoint_left.mp hI.2.1 (hQ.restore ▸ hu) hv⟩
  · intro z hz hu
    rw [Q.values_append,List.mem_append] at hu
    rcases hu with hu|hu
    · exact h.2.2 z hz hu
    · rcases hQ.fresh z hu with hu|hu
      · exact Finset.disjoint_left.mp hI.2.2 hu hz
      · exact hu (hProtected hz)

def glue : List (RoundPiece V) → RoundPiece V
  | [] => ⟨∅,∅,∅,[],[]⟩
  | A :: rest => ⟨A.keys ∪ (glue rest).keys,A.restore ∪ (glue rest).restore,
      A.sites ∪ (glue rest).sites,A.input ++ (glue rest).input,A.output ++ (glue rest).output⟩

private theorem glue_restore_subset {pieces : List (RoundPiece V)} {D : Finset V}
    (h : ∀ A ∈ pieces, A.restore ⊆ D) : (glue pieces).restore ⊆ D := by
  induction pieces with
  | nil => exact Finset.empty_subset _
  | cons A rest ih =>
    apply Finset.union_subset (h A List.mem_cons_self)
    exact ih (fun B hB => h B (List.mem_cons_of_mem _ hB))

theorem exists_glued_realization (pieces : List (RoundPiece V))
    (hI : pieces.Pairwise Independent) (base P : PartialRows parent root)
    (hKeep : Keeps base P) (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ A ∈ pieces, A.keys ⊆ ambient) (reserved : Finset ℤ) (accept : ℤ → Prop)
    (hProtected : ∀ A ∈ pieces, A.sites ⊆ reserved)
    (hReady : ∀ A ∈ pieces, A.Ready P)
    (hInstall : ∀ A ∈ pieces, A.Installable base ambient reserved accept) :
    ∃ Q : P.Patch, (glue pieces).Realization P reserved accept Q := by
  induction pieces generalizing P with
  | nil =>
    let Q : P.Patch := ⟨[],∅,∅,List.nodup_nil,List.nodup_nil,
      fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim,
      Finset.empty_subset _,fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim,fun _ h => (List.not_mem_nil h).elim⟩
    refine ⟨Q,⟨rfl,rfl,rfl,?_,?_,?_⟩⟩
    · simp [PartialRows.Patch.Transfer,PartialRows.Patch.support,
        PartialRows.Patch.restoredChildren,Q,glue]
    · exact fun _ h => (List.not_mem_nil h).elim
    · exact fun _ h => (List.not_mem_nil h).elim
  | cons A rest ih =>
    obtain ⟨hCross,hTail⟩ := List.pairwise_cons.mp hI
    obtain ⟨Q,hQ⟩ := hInstall A List.mem_cons_self P hKeep hAmbient (hReady A List.mem_cons_self)
    have hOldReady (B : RoundPiece V) (hB : B ∈ rest) : B.Ready P :=
      hReady B (List.mem_cons_of_mem _ hB)
    have hP (B : RoundPiece V) (hB : B ∈ rest) : B.sites ⊆ reserved :=
      hProtected B (List.mem_cons_of_mem _ hB)
    have hNewAmbient (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient := by
      rw [Q.used_append,List.mem_append] at hv
      exact hv.elim (hAmbient v)
        (fun h => hDomain A List.mem_cons_self (hQ.keys ▸ List.mem_toFinset.mpr h))
    obtain ⟨R,hR⟩ := ih hTail Q.apply (hKeep.extend Q) hNewAmbient
      (fun B hB => hDomain B (List.mem_cons_of_mem _ hB)) hP
      (fun B hB => (hOldReady B hB).after (hCross B hB) (hP B hB) hQ)
      (fun B hB => hInstall B (List.mem_cons_of_mem _ hB))
    refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset = _
      rw [List.map_append,List.toFinset_append,hQ.keys,hR.keys]
      rfl
    · change Q.restore ∪ (R.restore ∩ P.temporary) = _
      have hr : (glue rest).restore ⊆ P.temporary :=
        glue_restore_subset (fun B hB => (hOldReady B hB).2.1)
      rw [hQ.restore,hR.restore,Finset.inter_eq_left.mpr hr]
      rfl
    · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
      simp [hQ.no_temp,hR.no_temp]
    · exact PartialRows.Patch.transfer_compose hQ.transfer hR.transfer
    · intro z hz
      change z ∈ (Q.newRows ++ R.newRows).map Prod.snd at hz
      rw [List.map_append,List.mem_append] at hz
      rcases hz with hz|hz
      · exact (hQ.fresh z hz).imp (Finset.mem_union_left _) id
      · exact (hR.fresh z hz).imp (Finset.mem_union_right _) id
    · intro z hz
      change z ∈ (Q.newRows ++ R.newRows).map Prod.snd at hz
      rw [List.map_append,List.mem_append] at hz
      exact hz.elim (hQ.bound z) (hR.bound z)

theorem exists_balanced_round (pieces : List (RoundPiece V))
    (hI : pieces.Pairwise Independent) (P : PartialRows parent root)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ A ∈ pieces, A.keys ⊆ ambient)
    (reserved : Finset ℤ) (accept : ℤ → Prop) (missing : ℤ)
    (hProtected : ∀ A ∈ pieces, A.sites ⊆ reserved)
    (hReady : ∀ A ∈ pieces, A.Ready P)
    (hInstall : ∀ A ∈ pieces, A.Installable P ambient reserved accept)
    (hCycle : (glue pieces).output.Perm (glue pieces).input) (hOld : P.Balanced missing) :
    ∃ Q : P.Patch, (glue pieces).Realization P reserved accept Q ∧ Q.apply.Balanced missing := by
  obtain ⟨Q,hQ⟩ := exists_glued_realization pieces hI P P (Keeps.refl _) ambient hAmbient
    hDomain reserved accept hProtected hReady hInstall
  exact ⟨Q,hQ,hQ.transfer.balance hOld (hCycle.cons _)⟩

end RoundPiece

end Lax902677Proofs.Compact
