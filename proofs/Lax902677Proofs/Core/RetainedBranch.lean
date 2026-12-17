import Lax902677Proofs.Core.FreePacket
import Lax902677Proofs.Core.HeldAllocation
import Lax902677Proofs.Core.LightBranches
import Lax902677Proofs.Core.RestoreGap
import Lax902677Proofs.Core.RoundPieces
import Lax902677Proofs.Core.SideActivation
import Lax902677Proofs.Core.SideEndpoints
import Lax902677Proofs.Core.SimulatedGraph

/-! ## Setup Schedule -/

section

/-! Prepare all selected graph places before repairs and closing rounds.
Their numeric data persist as unrelated rows are added. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure SetupJob (parent : V → V) (root : V) where
  keys : Finset V
  guard : Finset V
  keys_guard : keys ⊆ guard
  temporary : Finset V
  predicate : PartialRows parent root → Prop
  stable : ∀ {base current}, RoundPiece.Keeps base current → predicate base → predicate current

namespace SetupJob

structure Realization (job : SetupJob parent root) (P : PartialRows parent root)
    (reserve : Finset ℤ) (C : ℤ) (Q : P.Patch) : Prop where
  keys : (Q.newRows.map Prod.fst).toFinset = job.keys
  restore : Q.restore = ∅
  temporary : Q.newTemporary = job.temporary
  balanced : Q.Transfer [] []
  prepared : job.predicate Q.apply
  bounds : ∀ a ∈ Q.newRows.map Prod.snd, a ∉ reserve ∧ |a| ≤ C

def Installable (job : SetupJob parent root) (base : PartialRows parent root)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ) : Prop :=
  ∀ old : PartialRows parent root, RoundPiece.Keeps base old →
    (∀ v ∈ old.used, v ∈ ambient) → (∀ v ∈ job.guard, v ∉ old.used) →
    ∃ Q : old.Patch, job.Realization old reserve C Q

def glue : List (SetupJob parent root) → SetupJob parent root
  | [] => ⟨∅,∅,Finset.empty_subset _,∅,fun _ => True,fun _ _ => trivial⟩
  | A :: rest => ⟨A.keys ∪ (glue rest).keys,A.guard ∪ (glue rest).guard,
      Finset.union_subset_union A.keys_guard (glue rest).keys_guard,A.temporary ∪ (glue rest).temporary,
      fun P => A.predicate P ∧ (glue rest).predicate P,
      fun hR hP => ⟨A.stable hR hP.1,(glue rest).stable hR hP.2⟩⟩

theorem glue_predicate {jobs : List (SetupJob parent root)} {P : PartialRows parent root}
    (h : (glue jobs).predicate P) {job : SetupJob parent root} (hj : job ∈ jobs) :
    job.predicate P := by
  induction jobs with
  | nil => exact (List.not_mem_nil hj).elim
  | cons A rest ih =>
    rcases List.mem_cons.mp hj with rfl|ht
    · exact h.1
    · exact ih h.2 ht

theorem glue_keys_iff {jobs : List (SetupJob parent root)} (v : V) :
    v ∈ (glue jobs).keys ↔ ∃ job ∈ jobs, v ∈ job.keys := by
  induction jobs with
  | nil => simp [glue]
  | cons A rest ih =>
    change v ∈ A.keys ∪ (glue rest).keys ↔ _
    rw [Finset.mem_union,ih]
    exact ⟨fun h => h.elim (fun h => ⟨A,List.mem_cons_self,h⟩)
      (fun ⟨job,hj,hv⟩ => ⟨job,List.mem_cons_of_mem _ hj,hv⟩),
      fun ⟨job,hj,hv⟩ => (List.mem_cons.mp hj).elim (fun h => Or.inl (h ▸ hv))
        (fun h => Or.inr ⟨job,h,hv⟩)⟩

theorem glue_temporary_iff {jobs : List (SetupJob parent root)} (v : V) :
    v ∈ (glue jobs).temporary ↔ ∃ job ∈ jobs, v ∈ job.temporary := by
  induction jobs with
  | nil => simp [glue]
  | cons A rest ih =>
    change v ∈ A.temporary ∪ (glue rest).temporary ↔ _
    rw [Finset.mem_union,ih]
    exact ⟨fun h => h.elim (fun h => ⟨A,List.mem_cons_self,h⟩)
      (fun ⟨job,hj,hv⟩ => ⟨job,List.mem_cons_of_mem _ hj,hv⟩),
      fun ⟨job,hj,hv⟩ => (List.mem_cons.mp hj).elim (fun h => Or.inl (h ▸ hv))
        (fun h => Or.inr ⟨job,h,hv⟩)⟩

theorem Realization.used_iff {job : SetupJob parent root} {P : PartialRows parent root}
    {reserve : Finset ℤ} {C : ℤ} {Q : P.Patch} (h : job.Realization P reserve C Q) (v : V) :
    v ∈ Q.apply.used ↔ v ∈ P.used ∨ v ∈ job.keys := by
  rw [Q.used_append,List.mem_append,← h.keys,List.mem_toFinset]

theorem Realization.temporary_iff {job : SetupJob parent root} {P : PartialRows parent root}
    {reserve : Finset ℤ} {C : ℤ} {Q : P.Patch} (h : job.Realization P reserve C Q) (v : V) :
    v ∈ Q.apply.temporary ↔ v ∈ P.temporary ∨ v ∈ job.temporary := by
  change v ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary ↔ _
  rw [h.restore,h.temporary,Finset.sdiff_empty,Finset.mem_union]

theorem exists_setup_schedule (jobs : List (SetupJob parent root))
    (hDis : jobs.Pairwise (fun A B => Disjoint A.keys B.guard))
    (base P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ)
    (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ job ∈ jobs, job.keys ⊆ ambient)
    (hFresh : ∀ job ∈ jobs, ∀ v ∈ job.guard, v ∉ P.used)
    (hInstall : ∀ job ∈ jobs, job.Installable base ambient reserve C) :
    ∃ Q : P.Patch, (glue jobs).Realization P reserve C Q := by
  induction jobs generalizing P with
  | nil =>
    let Q : P.Patch := ⟨[],∅,∅,.nil,.nil,fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim,Finset.empty_subset _,
      fun _ h => (Finset.notMem_empty _ h).elim,fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (List.not_mem_nil h).elim⟩
    refine ⟨Q,⟨rfl,rfl,rfl,?_,trivial,fun _ h => (List.not_mem_nil h).elim⟩⟩
    simp [PartialRows.Patch.Transfer,PartialRows.Patch.support,PartialRows.Patch.restoredChildren,Q]
  | cons A rest ih =>
    obtain ⟨hc,hTail⟩ := List.pairwise_cons.mp hDis
    obtain ⟨Q,hQ⟩ := hInstall A List.mem_cons_self P hKeep hAmbient (hFresh A List.mem_cons_self)
    have hNode (v : V) (hv : v ∈ Q.apply.used) : v ∈ P.used ∨ v ∈ A.keys := by
      rw [Q.used_append,List.mem_append] at hv
      exact hv.imp id (fun he => hQ.keys ▸ List.mem_toFinset.mpr he)
    have hAmb (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient :=
      (hNode v hv).elim (hAmbient v) (fun he => hDomain A List.mem_cons_self he)
    have hReady (B : SetupJob parent root) (hB : B ∈ rest) (v : V) (hv : v ∈ B.guard) : v ∉ Q.apply.used := by
      intro h
      exact (hNode v h).elim (hFresh B (List.mem_cons_of_mem _ hB) v hv)
        (fun he => Finset.disjoint_left.mp (hc B hB) he hv)
    obtain ⟨R,hR⟩ := ih hTail Q.apply (hKeep.extend Q) hAmb
      (fun B hB => hDomain B (List.mem_cons_of_mem _ hB)) hReady
      (fun B hB => hInstall B (List.mem_cons_of_mem _ hB))
    refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩⟩
    · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset = _
      rw [List.map_append,List.toFinset_append,hQ.keys,hR.keys]
      rfl
    · change Q.restore ∪ (R.restore ∩ P.temporary) = _
      simp [hQ.restore,hR.restore]
    · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
      rw [hQ.temporary,hR.restore,Finset.sdiff_empty,hR.temporary]
      rfl
    · exact PartialRows.Patch.transfer_compose hQ.balanced hR.balanced
    · rw [PartialRows.Patch.compose_apply]
      exact ⟨A.stable ((RoundPiece.Keeps.refl _).extend R) hQ.prepared,hR.prepared⟩
    · intro a ha
      change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
      rw [List.map_append,List.mem_append] at ha
      exact ha.elim (hQ.bounds a) (hR.bounds a)

end SetupJob

end Lax902677Proofs.Compact

end

/-! ## Temporary Rows -/

section

/-! Assign chosen boundary labels as temporary zero edges. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem exists_temporary_rows (P : PartialRows parent root) (rows : List (V × ℤ))
    (hKeyN : (rows.map Prod.fst).Nodup) (hValN : (rows.map Prod.snd).Nodup)
    (hFresh : ∀ v ∈ rows.map Prod.fst, v ∉ P.used)
    (hVals : ∀ a ∈ rows.map Prod.snd, a ∉ P.rows.map Prod.snd) :
    ∃ Q : P.Patch, Q.newRows = rows ∧ Q.restore = ∅ ∧
      Q.newTemporary = (rows.map Prod.fst).toFinset ∧ Q.Transfer [] [] := by
  let Q : P.Patch := ⟨rows,∅,(rows.map Prod.fst).toFinset,hKeyN,hValN,hFresh,hVals,
    Finset.empty_subset _,fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => List.mem_toFinset.mp h,fun _ h hn => (hn (List.mem_toFinset.mpr h)).elim⟩
  refine ⟨Q,rfl,rfl,rfl,?_⟩
  have hEmpty : Q.restoredChildren = [] := by simp [Patch.restoredChildren,Q]
  have hC : (rows.map Prod.fst).map Q.apply.colour = rows.map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨v,a⟩ hv
    change Q.apply.colour v = a
    have ht : v ∈ Q.newTemporary := List.mem_toFinset.mpr (List.mem_map_of_mem hv)
    exact (Q.new_temporary_colour ht).trans (Q.value_added _ _ hv)
  change ([] ++ (Q.restoredChildren ++ rows.map Prod.fst).map Q.apply.colour).Perm
    (Q.restoredChildren.map P.colour ++ rows.map Prod.snd ++ [])
  simp only [hEmpty,List.nil_append,List.map_nil,List.append_nil,hC,List.Perm.refl]

theorem exists_fresh_temporary_rows (P : PartialRows parent root) (keys : List V)
    (hKeys : keys.Nodup) (hFresh : ∀ v ∈ keys, v ∉ P.used) (reserve : Finset ℤ) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = keys ∧ Q.restore = ∅ ∧
      Q.newTemporary = keys.toFinset ∧ Q.Transfer [] [] ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a ∉ reserve ∧
        0 < a ∧ a ≤ (((P.rows.map Prod.snd).toFinset.card+reserve.card+keys.length : ℕ) : ℤ) := by
  classical
  let N := (P.rows.map Prod.snd).toFinset.card+reserve.card+keys.length
  let choices := Finset.Icc 1 (N:ℤ)
  let avoid := (P.rows.map Prod.snd).toFinset ∪ reserve
  have hCard : choices.card = N := positive_interval_card _
  have hAvoid : avoid.card ≤ (P.rows.map Prod.snd).toFinset.card+reserve.card := Finset.card_union_le _ _
  have hHave : keys.length ≤ (choices \ avoid).card := by
    have hc := Finset.card_sdiff_add_card_inter choices avoid
    have ha := Finset.card_le_card (Finset.inter_subset_right (s₁ := choices) (s₂ := avoid))
    dsimp [N] at hCard
    omega
  obtain ⟨labels,hSub,hSize⟩ := Finset.exists_subset_card_eq hHave
  let vals := labels.toList
  have hLen : vals.length = keys.length := by simpa only [vals,Finset.length_toList] using hSize
  let rows := keys.zip vals
  have hk : rows.map Prod.fst = keys := List.map_fst_zip hLen.ge
  have hv : rows.map Prod.snd = vals := List.map_snd_zip hLen.le
  have hOk (z : ℤ) (hz : z ∈ vals) : z ∈ choices ∧ z ∉ avoid :=
    Finset.mem_sdiff.mp (hSub (Finset.mem_toList.mp hz))
  obtain ⟨Q,hR,hRest,hTemp,hTransfer⟩ := P.exists_temporary_rows rows (hk.symm ▸ hKeys)
    (hv.symm ▸ labels.nodup_toList) (fun v h => hFresh v (hk ▸ h))
    (fun z hz h => (hOk z (hv ▸ hz)).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr h)))
  refine ⟨Q,(congrArg (List.map Prod.fst) hR).trans hk,hRest,?_,hTransfer,?_⟩
  · rwa [hk] at hTemp
  · intro z hz
    rw [hR,hv] at hz
    obtain ⟨hc,ha⟩ := hOk z hz
    have hi := Finset.mem_Icc.mp hc
    exact ⟨fun he => ha (Finset.mem_union_right _ he),by omega,hi.2⟩

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Side Setup -/

section

/-! Give a prepared side triple six temporary endpoint rows with the
joint labels required by its later graph closing. -/

namespace Lax902677Proofs.Compact.SidePaths.Place

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {c : ℕ}
  (P : Place parent c)

def endpointsKeys : List V := List.ofFn P.upper ++ List.ofFn P.lower

theorem assign_endpoints (old : PartialRows parent root) (hc : 0 < c) (reserve : Finset ℤ)
    (hKeys : P.endpointsKeys.Nodup) (hFresh : ∀ v ∈ P.endpointsKeys, v ∉ old.used) :
    ∃ a b : ℤ, ∃ Q : old.Patch, Q.newRows.map Prod.fst = P.endpointsKeys ∧
      Q.newTemporary = P.endpointsKeys.toFinset ∧ Q.restore = ∅ ∧ Q.Transfer [] [] ∧
      (∀ i, Q.apply.value (P.upper i) = p a b i ∧ p a b i ≠ 0) ∧
      (∀ i, Q.apply.value (P.lower i) = q c a b i ∧ q c a b i ≠ 0) ∧
      (∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j) ∧
      ∀ z ∈ Q.newRows.map Prod.snd, z ∉ reserve ∧
        |z| ≤ ((6+2*c : ℕ) : ℤ) * ((37+6*((old.rows.map Prod.snd).toFinset ∪ reserve).card+3*c : ℕ) : ℤ) := by
  let S := (old.rows.map Prod.snd).toFinset ∪ reserve
  obtain ⟨a,b,ha,haB,hb,hbB,hValN,hValFresh,hOffset⟩ := exists_side_endpoints hc S
  let rows := List.ofFn (fun i => (P.upper i,p a b i)) ++ List.ofFn (fun i => (P.lower i,q c a b i))
  have hK : rows.map Prod.fst = P.endpointsKeys := by simp [rows,endpointsKeys]
  have hV : rows.map Prod.snd = List.ofFn (endpoints c a b) := by
    apply List.ext_getElem
    · simp [rows]
    · intro i hi hj
      have hI : i < 6 := by simpa using hj
      interval_cases i <;> norm_num [rows,endpoints,List.getElem_append,List.length_ofFn]
  have hN : (rows.map Prod.snd).Nodup := hV.symm ▸ List.nodup_ofFn_ofInjective hValN
  have hFl (z : ℤ) (hz : z ∈ rows.map Prod.snd) : z ∉ S := by
    rw [hV] at hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact hValFresh i
  obtain ⟨Q,hRows,hQRest,hQTemp,hQTransfer⟩ := old.exists_temporary_rows rows (hK.symm ▸ hKeys) hN
    (fun v hv => hFresh v (hK ▸ hv))
    (fun z hz ho => hFl z hz (Finset.mem_union_left _ (List.mem_toFinset.mpr ho)))
  have hZ : 0 ∈ S := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (by simpa only [old.root_value] using old.value_mem_rows old.root_used))
  have hBound (i : Fin 6) :
      |endpoints c a b i| ≤ ((6+2*c : ℕ) : ℤ) * ((37+6*S.card+3*c : ℕ) : ℤ) := by
    have ha' : |a| ≤ ((37+6*S.card+3*c : ℕ) : ℤ) := by simpa [abs_of_pos ha] using haB
    have hb' : |b| ≤ ((37+6*S.card+3*c : ℕ) : ℤ) := by simpa [abs_of_pos hb] using hbB
    have addBound : |a+b| ≤ 2*((37+6*S.card+3*c : ℕ) : ℤ) := by
      linarith [abs_add_le a b]
    fin_cases i
    · change |p a b 0| ≤ _
      rw [show p a b 0 = -2*a+b by simp [p,r]; ring]
      have hh := abs_add_le (-2*a) b
      rw [abs_mul,show |(-2:ℤ)| = 2 by decide] at hh
      push_cast at *
      nlinarith [show 0 ≤ (c:ℤ) by positivity,show (0:ℤ) ≤ (37+6*S.card+3*c : ℕ) by positivity]
    · change |p a b 1| ≤ _
      rw [show p a b 1 = -a-3*b by simp [p,r]; ring]
      rw [show -a-3*b = (-a)+(-3)*b by ring]
      have hh := abs_add_le (-a) ((-3)*b)
      rw [abs_neg,abs_mul,show |(-3:ℤ)| = 3 by decide] at hh
      push_cast at *
      nlinarith [show 0 ≤ (c:ℤ) by positivity,show (0:ℤ) ≤ (37+6*S.card+3*c : ℕ) by positivity]
    · change |p a b 2| ≤ _
      rw [show p a b 2 = 3*a+2*b by simp [p,r]; ring]
      have hh := abs_add_le (3*a) (2*b)
      rw [abs_mul,abs_mul,show |(3:ℤ)| = 3 by decide,show |(2:ℤ)| = 2 by decide] at hh
      push_cast at *
      nlinarith [show 0 ≤ (c:ℤ) by positivity,show (0:ℤ) ≤ (37+6*S.card+3*c : ℕ) by positivity]
    · change |(c:ℤ)*a| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (c:ℤ))]
      exact (mul_le_mul_of_nonneg_left ha' (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity))
    · change |(c:ℤ)*b| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (c:ℤ))]
      exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity))
    · change |(c:ℤ)*(-a-b)| ≤ _
      rw [show -a-b = -(a+b) by ring,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (c:ℤ))]
      have hh := mul_le_mul_of_nonneg_left addBound (show 0 ≤ (c:ℤ) by positivity)
      push_cast at *
      nlinarith
  refine ⟨a,b,Q,(congrArg (List.map Prod.fst) hRows).trans hK,?_,hQRest,hQTransfer,?_,?_,hOffset,?_⟩
  · rwa [hK] at hQTemp
  · intro i
    have hh : (P.upper i,p a b i) ∈ rows := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact ⟨Q.value_added _ _ (hRows.symm ▸ hh), fun hz => hFl _ (List.mem_map_of_mem hh) (hz.symm ▸ hZ)⟩
  · intro i
    have hh : (P.lower i,q c a b i) ∈ rows := List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact ⟨Q.value_added _ _ (hRows.symm ▸ hh), fun hz => hFl _ (List.mem_map_of_mem hh) (hz.symm ▸ hZ)⟩
  · intro z hz
    have hr : z ∈ rows.map Prod.snd := hRows ▸ hz
    refine ⟨fun he => hFl z hr (Finset.mem_union_right _ he),?_⟩
    rw [hV] at hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hBound i

end Lax902677Proofs.Compact.SidePaths.Place

end

/-! ## Endpoint Jobs -/

section

/-! Register the endpoint assignments in the protected preparation
schedule. A bare or long interval needs independently fresh endpoints,
whereas a side triple needs the six joint affine labels. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

private theorem used_site_count (P : PartialRows parent root)
    {ambient : Finset V} (hAmbient : ∀ v ∈ P.used, v ∈ ambient) :
    (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
  have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
  rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
  simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h

namespace SetupJob

def independentEndpoints (keys : List V) (guard : Finset V) (hGuard : keys.toFinset ⊆ guard) :
    SetupJob parent root where
  keys := keys.toFinset
  guard := guard
  keys_guard := hGuard
  temporary := keys.toFinset
  predicate := fun P => ∀ v ∈ keys, v ∈ P.used ∧ 0 < P.value v
  stable := fun hKeep hPred v hv =>
    let h := hKeep v (hPred v hv).1
    ⟨h.1,h.2.symm ▸ (hPred v hv).2⟩

theorem independentEndpoints_installable
    (base : PartialRows parent root) (keys : List V) (guard : Finset V)
    (hGuard : keys.toFinset ⊆ guard) (hKeys : keys.Nodup) (ambient : Finset V)
    (reserve : Finset ℤ) (C : ℤ)
    (hC : ((ambient.card+reserve.card+keys.length : ℕ) : ℤ) ≤ C) :
    (independentEndpoints keys guard hGuard).Installable base ambient reserve C := by
  intro P _ hAmbient hFresh
  obtain ⟨Q,hKey,hRestore,hTemporary,hTransfer,hBound⟩ :=
    P.exists_fresh_temporary_rows keys hKeys (fun _ hv => hFresh _ (hGuard (List.mem_toFinset.mpr hv))) reserve
  have hCount := used_site_count P hAmbient
  refine ⟨Q,⟨congrArg List.toFinset hKey,hRestore,hTemporary,hTransfer,?_,?_⟩⟩
  · intro v hv
    have hu : v ∈ Q.apply.used := by
      rw [Q.used_append,hKey]
      exact List.mem_append_right _ hv
    have hs : v ∈ Q.newRows.map Prod.fst := hKey.symm ▸ hv
    obtain ⟨⟨u,y⟩,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨hu,(Q.value_added _ _ hr).symm ▸ (hBound _ (List.mem_map_of_mem hr)).2.1⟩
  · intro a ha
    obtain ⟨hF,hPos,hA⟩ := hBound a ha
    refine ⟨hF,?_⟩
    rw [abs_of_pos hPos]
    apply (hA.trans ?_).trans hC
    exact_mod_cast (show (P.rows.map Prod.snd).toFinset.card+reserve.card+keys.length ≤
      ambient.card+reserve.card+keys.length by omega)

end SetupJob

namespace SidePaths.Place

variable {c : ℕ} (place : Place parent c)

def endpointJob (guard : Finset V) (hGuard : place.endpointsKeys.toFinset ⊆ guard) :
    SetupJob parent root where
  keys := place.endpointsKeys.toFinset
  guard := guard
  keys_guard := hGuard
  temporary := place.endpointsKeys.toFinset
  predicate := fun P => ∃ a b : ℤ,
    (∀ i, place.upper i ∈ P.used ∧ P.value (place.upper i) = p a b i ∧ p a b i ≠ 0) ∧
    (∀ i, place.lower i ∈ P.used ∧ P.value (place.lower i) = q c a b i ∧ q c a b i ≠ 0) ∧
    (∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
  stable := by
    rintro P R hKeep ⟨a,b,hUp,hLow,hOffsets⟩
    refine ⟨a,b,fun i => ?_,fun i => ?_,hOffsets⟩
    · have h := hKeep _ (hUp i).1
      exact ⟨h.1,h.2.trans (hUp i).2.1,(hUp i).2.2⟩
    · have h := hKeep _ (hLow i).1
      exact ⟨h.1,h.2.trans (hLow i).2.1,(hLow i).2.2⟩

theorem endpointJob_installable (base : PartialRows parent root)
    (guard : Finset V) (hGuard : place.endpointsKeys.toFinset ⊆ guard)
    (hc : 0 < c) (hKeys : place.endpointsKeys.Nodup) (ambient : Finset V)
    (reserve : Finset ℤ) (C : ℤ)
    (hC : ((6+2*c : ℕ) : ℤ)*((37+6*(ambient.card+reserve.card)+3*c : ℕ) : ℤ) ≤ C) :
    (place.endpointJob guard hGuard).Installable base ambient reserve C := by
  intro P _ hAmbient hFresh
  obtain ⟨a,b,Q,hKey,hTemp,hRest,hTransfer,hUp,hLow,hOffsets,hBound⟩ :=
    place.assign_endpoints P hc reserve hKeys (fun _ hv => hFresh _ (hGuard (List.mem_toFinset.mpr hv)))
  have hSite (v : V) (hv : v ∈ place.endpointsKeys) : v ∈ Q.apply.used := by
    rw [Q.used_append,hKey]
    exact List.mem_append_right _ hv
  have hCount := (Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve).trans
    (Nat.add_le_add_right (used_site_count P hAmbient) _)
  refine ⟨Q,⟨congrArg List.toFinset hKey,hRest,hTemp,hTransfer,?_,?_⟩⟩
  · refine ⟨a,b,fun i => ⟨hSite _ ?_,hUp i⟩,fun i => ⟨hSite _ ?_,hLow i⟩,hOffsets⟩
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro d hd
    refine ⟨(hBound d hd).1,((hBound d hd).2.trans ?_).trans hC⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show 37+6*((P.rows.map Prod.snd).toFinset ∪ reserve).card+3*c ≤
      37+6*(ambient.card+reserve.card)+3*c by omega)

end SidePaths.Place
end Lax902677Proofs.Compact

end

/-! ## Packet Setup -/

section

/-! Install the eleven fixed labels of a simulated packet and keep its
three affine positions free for a later repair or closing forest. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem exists_simulated_packet_setup_transfer (P : PartialRows parent root) {v : V}
    (place : SimulatedPlace parent v) (protect : Finset ℤ) (hv : v ∈ P.used)
    (hPre : ∀ i, place.preliminary i ∉ P.used) (hFree : ∀ i, place.free i ∉ P.used)
    (hp : P.value v ≠ 0) :
    ∃ (Q : P.Patch) (F : FreePacket Q.apply),
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.Transfer [] [] ∧
      (∀ a ∈ Q.newRows.map Prod.snd, a ∉ protect) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = P.value v ∨ a ∉ protect) ∧
      F.head = place.children 7 ∧ F.spare = place.below 7 ∧
      F.temporary = ∅ ∧ F.rows.map Prod.fst = List.ofFn place.free ∧
      Q.newRows.map Prod.fst = List.ofFn place.preliminary ∧
      ∃ X : ℤ, 0 < X ∧ X ≤ ((22*(11+((P.rows.map Prod.snd).toFinset ∪ protect).card)+1 : ℕ):ℤ) ∧
        (∀ i, Q.apply.value (place.preliminary i) = simulatedPrelim (P.value v) X i) ∧
        Q.newRows.map Prod.snd = List.ofFn (simulatedPrelim (P.value v) X) ∧
        (∀ a ∈ Q.newRows.map Prod.snd, |a| ≤ 2*X+5*|P.value v|) ∧
        F.rows.map Prod.snd = [0,P.value v,X+2*P.value v] := by
  let S := (P.rows.map Prod.snd).toFinset ∪ protect
  obtain ⟨X,hX,hXBound,hInj,hFresh,hMagnitude⟩ := exists_simulated_prelim S hp
  let labels := simulatedPrelim (P.value v) X
  let L := List.ofFn (fun i => (place.preliminary i,labels i))
  have hKeys : L.map Prod.fst = List.ofFn place.preliminary := by simp [L]
  have hLabels : L.map Prod.snd = List.ofFn labels := by simp [L]
  have hKeyN : (L.map Prod.fst).Nodup :=
    hKeys.symm ▸ List.nodup_ofFn_ofInjective place.preliminary_injective
  have hValN : (L.map Prod.snd).Nodup :=
    hLabels.symm ▸ List.nodup_ofFn_ofInjective hInj
  have hLFresh : ∀ a ∈ L.map Prod.snd, a ∉ S := by
    rw [hLabels]
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hFresh i
  have hChild (i : Fin 7) : place.children (i.castSucc) ∈ L.map Prod.fst := by
    rw [hKeys]
    exact List.mem_ofFn.mpr ⟨⟨i.val,i.isLt.trans (by decide)⟩,by fin_cases i <;> rfl⟩
  have hpReady (i : Fin 11) : parent (place.preliminary i) ∈ P.used ++ L.map Prod.fst := by
    fin_cases i
    all_goals try solve | simpa [SimulatedPlace.preliminary,place.child_parent] using
      (List.mem_append_left (L.map Prod.fst) hv)
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 2))
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 3))
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 4))
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 0))
  let Q : P.Patch :=
    ⟨L,∅,∅,hKeyN,hValN,fun w hw => by
        rw [hKeys] at hw
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
        exact hPre i,
      fun a ha hUsed => hLFresh a ha (Finset.mem_union_left _ (List.mem_toFinset.mpr hUsed)),
      Finset.empty_subset _,
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun w hw _ => by
        rw [hKeys] at hw
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
        exact hpReady i⟩
  have hUse (i : Fin 11) : place.preliminary i ∈ Q.apply.used := by
    change place.preliminary i ∈ (P.rows ++ L).map Prod.fst
    rw [List.map_append,hKeys]
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hvKeep : Q.apply.value v = P.value v := Q.value_kept v hv
  have hAssign (i : Fin 11) : Q.apply.value (place.preliminary i) = labels i :=
    Q.value_added _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hFreeFresh (i : Fin 3) : place.free i ∉ Q.apply.used := by
    intro h
    change place.free i ∈ (P.rows ++ L).map Prod.fst at h
    rw [List.map_append,hKeys] at h
    rcases List.mem_append.mp h with ho|hn
    · exact hFree i ho
    · obtain ⟨j,he⟩ := List.mem_ofFn.mp hn
      exact place.free_ne_preliminary i j he.symm
  have hpColour (i : Fin 11) : Q.apply.value (parent (place.preliminary i)) =
      simulatedPrelimParent (P.value v) X i := by
    have h₂ := hAssign (2 : Fin 11)
    have h₃ := hAssign (3 : Fin 11)
    have h₄ := hAssign (4 : Fin 11)
    have h₀ := hAssign (0 : Fin 11)
    fin_cases i <;>
      simp [labels,SimulatedPlace.preliminary,place.child_parent,place.below_parent,
        simulatedPrelimParent,simulatedPrelim,hvKeep] at h₂ h₃ h₄ h₀ ⊢ <;> assumption
  have hIncoming (i : Fin 11) : Q.apply.colour (place.preliminary i) =
      simulatedPrelimParent (P.value v) X i+labels i := by
    have hKey : place.preliminary i ∈ Q.newRows.map Prod.fst := by
      change place.preliminary i ∈ L.map Prod.fst
      rw [hKeys]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [Q.new_actual_colour hKey (by simp [Q]),hAssign,hpColour,add_comm]
  have hB : Q.Transfer [] [] := by
    have hRestore : Q.restoredChildren = [] := by simp [PartialRows.Patch.restoredChildren,Q]
    have hIn : (List.ofFn place.preliminary).map Q.apply.colour =
        List.ofFn (fun i => simulatedPrelimParent (P.value v) X i+labels i) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext hIncoming)
    change ([] ++ (Q.restoredChildren ++ L.map Prod.fst).map Q.apply.colour).Perm
      (Q.restoredChildren.map P.colour ++ L.map Prod.snd ++ [])
    rw [hRestore,hKeys,hLabels]
    simpa only [List.nil_append,List.map_nil,List.append_nil,hIn,labels] using
      simulatedPrelim_neutral (P.value v) X
  have hZero : 0 ∈ S := Finset.mem_union_left _ (List.mem_toFinset.mpr (by
    simpa only [P.root_value] using P.value_mem_rows P.root_used))
  have hOne : X+P.value v ≠ 0 := by
    intro h
    apply hFresh 1
    change X+P.value v ∈ S
    rwa [h]
  have hTwo : X+2*P.value v ≠ 0 := by
    intro h
    apply hFresh 2
    change X+2*P.value v ∈ S
    rwa [h]
  have hV : v ∈ Q.apply.used := List.mem_map.mpr (by
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hv
    exact ⟨r,List.mem_append_left L hr,he⟩)
  let F := FreePacket.simulated Q.apply place X hV hUse
    (by simpa only [hvKeep,labels] using hAssign) hFreeFresh
    (hvKeep.symm ▸ hp) (hvKeep.symm ▸ hOne) (hvKeep.symm ▸ hTwo)
  refine ⟨Q,F,rfl,rfl,hB,?_,?_,rfl,rfl,rfl,?_,hKeys,⟨X,hX,hXBound,hAssign,hLabels,?_,?_⟩⟩
  · intro a ha h
    exact hLFresh a ha (Finset.mem_union_right _ h)
  · intro a ha
    change a ∈ [0,Q.apply.value v,X+2*Q.apply.value v] at ha
    rw [hvKeep] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (fun h => hFresh 2 (Finset.mem_union_right _ h)))
  · simp [F,FreePacket.simulated,SimulatedPlace.free,List.ofFn_succ]
  · intro a ha
    change a ∈ L.map Prod.snd at ha
    rw [hLabels] at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hMagnitude i
  · change [0,Q.apply.value v,X+2*Q.apply.value v] = _
    rw [hvKeep]

theorem exists_simulated_packet_setup (P : PartialRows parent root) {v : V}
    (place : SimulatedPlace parent v) (protect : Finset ℤ) (hv : v ∈ P.used)
    (hPre : ∀ i, place.preliminary i ∉ P.used) (hFree : ∀ i, place.free i ∉ P.used)
    (hp : P.value v ≠ 0) {missing : ℤ} (hP : P.Balanced missing) :
    ∃ (Q : P.Patch) (F : FreePacket Q.apply),
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced missing ∧
      (∀ a ∈ Q.newRows.map Prod.snd, a ∉ protect) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = P.value v ∨ a ∉ protect) ∧
      F.head = place.children 7 ∧ F.spare = place.below 7 ∧
      F.temporary = ∅ ∧ F.rows.map Prod.fst = List.ofFn place.free ∧
      Q.newRows.map Prod.fst = List.ofFn place.preliminary ∧
      ∃ X : ℤ, 0 < X ∧ X ≤ ((22*(11+((P.rows.map Prod.snd).toFinset ∪ protect).card)+1 : ℕ):ℤ) ∧
        (∀ i, Q.apply.value (place.preliminary i) = simulatedPrelim (P.value v) X i) ∧
        Q.newRows.map Prod.snd = List.ofFn (simulatedPrelim (P.value v) X) ∧
        (∀ a ∈ Q.newRows.map Prod.snd, |a| ≤ 2*X+5*|P.value v|) ∧
        F.rows.map Prod.snd = [0,P.value v,X+2*P.value v] := by
  obtain ⟨Q,F,hR,hT,hTransfer,hRest⟩ := exists_simulated_packet_setup_transfer P place protect hv hPre hFree hp
  exact ⟨Q,F,hR,hT,hTransfer.balance hP (by rfl),hRest⟩

end Lax902677Proofs.Compact

end

/-! ## Branch Place -/

section

/-! Eight retained sibling branches realize a simulated zero-child place. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [Fintype V] [DecidableEq V]
  {T : SimpleGraph V} {g : V}

theorem exists_branch_place (hT : T.IsTree) (O : RootedOrientation T g)
    (upper : V) (roots : Finset {v : V // v ≠ g}) (hSize : roots.card = 8)
    (hCore : ∀ v ∈ roots, v.val ∈ skeletonVertices T)
    (hSib : ∀ v ∈ roots, O.parent v = upper) :
    let parent : V → V := fun v => if h : v ≠ g then O.parent ⟨v,h⟩ else g
    ∃ place : SimulatedPlace parent upper,
      (∀ i, ∃ v ∈ roots, place.children i = v.val) ∧
      ∀ i, place.below i ≠ g := by
  classical
  let parent : V → V := fun v => if h : v ≠ g then O.parent ⟨v,h⟩ else g
  have hCard : Fintype.card roots = 8 := (Fintype.card_coe roots).trans hSize
  let e : Fin 8 ≃ roots := (finCongr hCard.symm).trans (Fintype.equivFin roots).symm
  let child (i : Fin 8) : {v : V // v ≠ g} := (e i).val
  have hChild (i : Fin 8) : child i ∈ roots := (e i).property
  have hExists (i : Fin 8) : ∃ u : {v : V // v ≠ g}, O.parent u = (child i).val :=
    ParentDepth.nonroot_nonleaf_has_child hT O (child i) (hCore _ (hChild i))
  let below (i : Fin 8) := (hExists i).choose
  have hBelow (i : Fin 8) : O.parent (below i) = (child i).val := (hExists i).choose_spec
  have hParent (v : {v : V // v ≠ g}) : parent v.val = O.parent v := by simp [parent,v.property]
  have hChildParent (i : Fin 8) : parent (child i).val = upper :=
    (hParent _).trans (hSib _ (hChild i))
  have hBelowParent (i : Fin 8) : parent (below i).val = (child i).val :=
    (hParent _).trans (hBelow i)
  have hDis (i j : Fin 8) : (child i).val ≠ (below j).val := by
    intro h
    have he : upper = (child j).val :=
      (hChildParent i).symm.trans ((congrArg parent h).trans (hBelowParent j))
    have hDepth := O.parentDistance (child j)
    rw [hSib _ (hChild j),he] at hDepth
    omega
  let place : SimulatedPlace parent upper :=
    ⟨fun i => (child i).val,fun i => (below i).val,hChildParent,hBelowParent,
      fun _ _ e' => e.injective (Subtype.ext (Subtype.ext e')),hDis⟩
  exact ⟨place,fun i => ⟨child i,hChild i,rfl⟩,fun i => (below i).property⟩

end Lax902677Proofs.Compact

end

/-! ## Branch Setup -/

section

/-! Prepare a selected sibling block on the actual tree and keep every
prepared vertex inside its retained branch union. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {root : V}

theorem exists_branch_packet_setup (hT : T.IsTree)
    (upper : V) (roots : Finset {v : V // v ≠ root}) (hSize : roots.card = 8)
    (hCore : ∀ v ∈ roots, v.val ∈ skeletonVertices T)
    (hSib : ∀ v ∈ roots, (RootedOrientation.ofTree hT root).parent v = upper)
    (hull : Finset V)
    (hHull : ∀ v ∈ roots, (ParentDepth.ofTree hT root).descendantSet v.val ⊆ hull)
    (P : PartialRows (ParentDepth.ofTree hT root).parent root)
    (hUpper : upper ∈ P.used) (hp : P.value upper ≠ 0)
    (hFresh : ∀ v ∈ hull, v ∉ P.used) (reserve : Finset ℤ)
    {missing : ℤ} (hP : P.Balanced missing) :
    ∃ (Q : P.Patch) (F : FreePacket Q.apply),
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced missing ∧ F.temporary = ∅ ∧
      (∀ v ∈ Q.newRows.map Prod.fst, v ∈ hull) ∧
      (∀ v ∈ F.rows.map Prod.fst, v ∈ hull) ∧ F.spare ∈ hull ∧ F.spare ∉ Q.apply.used ∧
      (∀ a ∈ Q.newRows.map Prod.snd, a ∉ reserve) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = P.value upper ∨ a ∉ reserve) ∧
      ∃ X : ℤ, 0 < X ∧ X ≤ ((22*(11+((P.rows.map Prod.snd).toFinset ∪ reserve).card)+1 : ℕ):ℤ) ∧
        (∀ a ∈ Q.newRows.map Prod.snd, |a| ≤ 2*X+5*|P.value upper|) ∧
        F.rows.map Prod.snd = [0,P.value upper,X+2*P.value upper] := by
  let D := ParentDepth.ofTree hT root
  let O := RootedOrientation.ofTree hT root
  obtain ⟨place,hChild,hBelow⟩ := exists_branch_place hT O upper roots hSize hCore hSib
  have hParent : (fun v => if h : v ≠ root then O.parent ⟨v,h⟩ else root) = D.parent := by
    funext v
    by_cases h : v ≠ root <;> simp [D,ParentDepth.ofTree,O,h]
  let pl : SimulatedPlace D.parent upper :=
    ⟨place.children,place.below,fun i => by rw [← hParent]; exact place.child_parent i,
      fun i => by rw [← hParent]; exact place.below_parent i,place.children_injective,place.disjoint⟩
  have hPlChild (i : Fin 8) : ∃ v ∈ roots, pl.children i = v.val := hChild i
  have hChildIn (i : Fin 8) : pl.children i ∈ hull := by
    obtain ⟨v,hv,he⟩ := hPlChild i
    rw [he]
    exact hHull v hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.mem_segment.mpr
      ⟨0,Nat.zero_le _,rfl⟩⟩)
  have hBelowIn (i : Fin 8) : pl.below i ∈ hull := by
    obtain ⟨v,hv,he⟩ := hPlChild i
    apply hHull v hv
    have hPar : D.parent (pl.below i) = v.val := (pl.below_parent i).trans he
    have hNe : pl.below i ≠ root := hBelow i
    have hD : 0 < D.depth (pl.below i) := Nat.pos_of_ne_zero fun h => hNe (D.eq_root _ h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.mem_segment.mpr
      ⟨1,hD,by simpa only [D.ancestor_succ,D.ancestor_zero] using hPar⟩⟩
  have hPre (i : Fin 11) : pl.preliminary i ∈ hull := by
    fin_cases i <;> simp [SimulatedPlace.preliminary,hChildIn,hBelowIn]
  have hFree (i : Fin 3) : pl.free i ∈ hull := by
    fin_cases i <;> simp [SimulatedPlace.free,hChildIn,hBelowIn]
  obtain ⟨Q,F,hRes,hTemp,hBal,hAssigned,hOffset,hHead,hSpare,hFT,hFK,hKeys,
    X,hX,hXBound,hPreVals,_,hBound,hOffsets⟩ :=
    exists_simulated_packet_setup P pl reserve hUpper (fun i => hFresh _ (hPre i))
      (fun i => hFresh _ (hFree i)) hp hP
  refine ⟨Q,F,hRes,hTemp,hBal,hFT,?_,?_,?_,?_,hAssigned,hOffset,X,hX,hXBound,hBound,hOffsets⟩
  · intro v hv
    rw [hKeys] at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hPre i
  · intro v hv
    rw [hFK] at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact hFree i
  · rw [hSpare]
    exact hBelowIn _
  · rw [hSpare]
    intro hv
    rw [Q.used_append,hKeys,List.mem_append] at hv
    rcases hv with hv|hv
    · exact hFresh _ (hBelowIn _) hv
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv
      fin_cases i <;> simp [SimulatedPlace.preliminary] at hi
      all_goals first | exact pl.disjoint _ _ hi
                      | exact (by decide : (_ : Fin 8) ≠ 7) (pl.below_injective hi)

end Lax902677Proofs.Compact

end

/-! ## Simulated Setup Job -/

section

/-! Prepare the fixed rows of a simulated branch and retain its
parameters for the later repair or closing stage. -/

namespace Lax902677Proofs.Compact.SimulatedPlace

variable {V : Type*} [DecidableEq V] {parent : V → V} {root site : V}
  (place : SimulatedPlace parent site)

def setupJob (reserve : Finset ℤ) : SetupJob parent root where
  keys := (List.ofFn place.preliminary).toFinset
  guard := (List.ofFn place.preliminary).toFinset ∪ ((List.ofFn place.free).toFinset ∪ {place.below 7})
  keys_guard := Finset.subset_union_left
  temporary := ∅
  predicate := fun P => site ∈ P.used ∧ ∃ X : ℤ, (X+2*P.value site ∉ reserve) ∧
    ∀ i, place.preliminary i ∈ P.used ∧ P.value (place.preliminary i) = simulatedPrelim (P.value site) X i
  stable := by
    rintro P R hKeep ⟨hs,X,hX,hPre⟩
    have hp := hKeep _ hs
    refine ⟨hp.1,X,?_,?_⟩
    · rwa [hp.2]
    · intro i
      obtain ⟨hu,hv⟩ := hKeep _ (hPre i).1
      exact ⟨hu,hv.trans (hp.2.symm ▸ (hPre i).2)⟩

theorem setupJob_installable (base : PartialRows parent root) (ambient : Finset V)
    (reserve : Finset ℤ) (C : ℤ) (hSite : site ∈ base.used) (hNZ : base.value site ≠ 0)
    (hC : 2*((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ)+5*|base.value site| ≤ C) :
    (place.setupJob (root := root) reserve).Installable base ambient reserve C := by
  intro P hKeep hAmbient hFresh
  have hp := hKeep _ hSite
  have hPre (i : Fin 11) : place.preliminary i ∉ P.used :=
    hFresh _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have hFree (i : Fin 3) : place.free i ∉ P.used :=
    hFresh _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))))
  -- The preliminary assignment is neutral independently of the old colour set.
  obtain ⟨Q,F,hR,hT,hTransfer,hReserve,_,_,_,_,_,hKeys,X,hX,hXBound,hData,hSites,hBounds,hOff⟩ :=
    exists_simulated_packet_setup_transfer P place reserve hp.1 hPre hFree (hp.2.symm ▸ hNZ)
  have hs : site ∈ Q.apply.used := by rw [Q.used_append]; exact List.mem_append_left _ hp.1
  have hVal := Q.value_kept site hp.1
  have hUsed (i : Fin 11) : place.preliminary i ∈ Q.apply.used := by
    rw [Q.used_append,hKeys]
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hXRows : X+2*P.value site ∈ Q.newRows.map Prod.snd := by
    rw [hSites]
    exact List.mem_ofFn.mpr ⟨2,rfl⟩
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  have hCount := (Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve).trans
    (Nat.add_le_add_right hOldCount _)
  have hW := hXBound.trans (show ((22*(11+((P.rows.map Prod.snd).toFinset ∪ reserve).card)+1 : ℕ):ℤ) ≤
      ((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ) by exact_mod_cast (show
        22*(11+((P.rows.map Prod.snd).toFinset ∪ reserve).card)+1 ≤
          22*(11+ambient.card+reserve.card)+1 by omega))
  refine ⟨Q,⟨congrArg List.toFinset hKeys,hR,hT,hTransfer,?_,?_⟩⟩
  · refine ⟨hs,X,?_,?_⟩
    · rw [hVal]
      exact hReserve _ hXRows
    · intro i
      exact ⟨hUsed i,hVal.symm ▸ hData i⟩
  · intro a ha
    refine ⟨hReserve a ha,(hBounds a ha).trans ?_⟩
    rw [hp.2]
    linarith

theorem packet_of_prepared (P : PartialRows parent root) (reserve : Finset ℤ)
    (hPrepared : (place.setupJob (root := root) reserve).predicate P)
    (hSite : site ≠ root) (hPreRoot : ∀ i, place.preliminary i ≠ root)
    (hFree : ∀ i, place.free i ∉ P.used) :
    ∃ F : FreePacket P, F.temporary = ∅ ∧
      F.rows.map Prod.fst = List.ofFn place.free ∧ F.spare = place.below 7 ∧
      ∃ X : ℤ, F.rows.map Prod.snd = [0,P.value site,X+2*P.value site] ∧ X+2*P.value site ∉ reserve := by
  obtain ⟨hp,X,hReserve,hPre⟩ := hPrepared
  have hOne := P.value_nonzero_of_ne_root (hPre 1).1 (hPreRoot 1)
  have hTwo := P.value_nonzero_of_ne_root (hPre 2).1 (hPreRoot 2)
  rw [(hPre 1).2,simulatedPrelim] at hOne
  rw [(hPre 2).2,simulatedPrelim] at hTwo
  let F := FreePacket.simulated P place X hp (fun i => (hPre i).1) (fun i => (hPre i).2)
    hFree (P.value_nonzero_of_ne_root hp hSite) hOne hTwo
  refine ⟨F,rfl,?_,rfl,X,rfl,hReserve⟩
  simp [F,FreePacket.simulated,free,List.ofFn_succ,List.ofFn_zero]

end Lax902677Proofs.Compact.SimulatedPlace

end

/-! ## Retained Branch -/

section

/-! Give each retained sibling block one reusable graph descriptor. At a
nonzero parent it has the simulated packet, and at zero it can use its
last real branch directly. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {g : V}

namespace ParentDepth

theorem mem_descendant_self (P : ParentDepth V) (v : V) : v ∈ P.descendantSet v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.mem_segment.mpr ⟨0,Nat.zero_le _,rfl⟩⟩

end ParentDepth

structure RetainedBranch (P : ParentDepth V) where
  roots : Finset V
  site : V
  geometry : SimulatedPlace P.parent site
  roots_spec : ∀ i, geometry.children i ∈ roots
  below_nonroot : ∀ i, geometry.below i ≠ P.root
  children_nonroot : ∀ i, geometry.children i ≠ P.root

namespace RetainedBranch

variable {P : ParentDepth V} (B : RetainedBranch P)

noncomputable def hull : Finset V := B.roots.biUnion P.descendantSet

theorem child_mem_hull (i : Fin 8) : B.geometry.children i ∈ B.hull :=
  Finset.mem_biUnion.mpr ⟨_,B.roots_spec i,P.mem_descendant_self _⟩

theorem below_mem_hull (i : Fin 8) : B.geometry.below i ∈ B.hull := by
  have hD : 0 < P.depth (B.geometry.below i) := Nat.pos_of_ne_zero
    (fun h => B.below_nonroot i (P.eq_root _ h))
  exact Finset.mem_biUnion.mpr ⟨_,B.roots_spec i,P.descendant_mem_of_parent
    ((B.geometry.below_parent i).symm ▸ P.mem_descendant_self _) hD⟩

theorem preliminary_mem_hull (i : Fin 11) : B.geometry.preliminary i ∈ B.hull := by
  fin_cases i <;> simp [SimulatedPlace.preliminary,B.child_mem_hull,B.below_mem_hull]

theorem free_mem_hull (i : Fin 3) : B.geometry.free i ∈ B.hull := by
  fin_cases i <;> simp [SimulatedPlace.free,B.child_mem_hull,B.below_mem_hull]

theorem preliminary_ne_root (i : Fin 11) : B.geometry.preliminary i ≠ P.root := by
  fin_cases i <;> simp [SimulatedPlace.preliminary,B.children_nonroot,B.below_nonroot]

theorem setup_guard_subset (reserve : Finset ℤ) :
    (B.geometry.setupJob (root := P.root) reserve).guard ⊆ B.hull := by
  intro v hv
  change v ∈ (List.ofFn B.geometry.preliminary).toFinset ∪
    ((List.ofFn B.geometry.free).toFinset ∪ {B.geometry.below 7}) at hv
  rcases Finset.mem_union.mp hv with h|h
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
    exact B.preliminary_mem_hull i
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
      exact B.free_mem_hull i
    · exact (Finset.mem_singleton.mp h).symm ▸ B.below_mem_hull 7

theorem hull_card (K : ℕ) (hSize : B.roots.card ≤ 8) (hCap : ∀ v ∈ B.roots, (P.descendantSet v).card ≤ K) :
    B.hull.card ≤ 8*K := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ B.roots, K := Finset.sum_le_sum hCap
    _ = B.roots.card*K := by simp [Nat.mul_comm]
    _ ≤ 8*K := Nat.mul_le_mul_right _ hSize

theorem held_subset_hull (fixed : Finset V) {starts : Finset V} (hS : starts ⊆ B.hull) :
    P.heldRegion fixed starts ⊆ (B.hull : Set V) := by
  apply P.heldRegion_subset (fun v hv => hS hv)
  intro v hPos _ hv
  obtain ⟨w,hw,hp⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨w,hw,P.descendant_mem_of_parent hp hPos⟩

theorem hull_disjoint {A B : RetainedBranch P} (hab : Disjoint A.roots B.roots)
    (hPair : ((A.roots ∪ B.roots : Finset V) : Set V).PairwiseDisjoint P.descendantSet) :
    Disjoint A.hull B.hull := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,ha,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨b,hb,hw⟩ := Finset.mem_biUnion.mp hw
  have hNe : a ≠ b := fun e => Finset.disjoint_left.mp hab ha (e.symm ▸ hb)
  exact Finset.disjoint_left.mp (hPair (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) hNe) hv hw

theorem exists_packet (rows : PartialRows P.parent P.root) (reserve : Finset ℤ)
    (hMode : B.site = P.root ∨ (B.geometry.setupJob (root := P.root) reserve).predicate rows)
    (hFree : ∀ i, B.geometry.free i ∉ rows.used) (hSpare : B.geometry.below 7 ∉ rows.used) :
    ∃ F : FreePacket rows,
      F.temporary = ∅ ∧ F.head = B.geometry.children 7 ∧ F.spare = B.geometry.below 7 ∧
      F.spare ∉ rows.used ∧ F.spare ∈ B.hull ∧
      (∀ v ∈ F.rows.map Prod.fst, v ∈ B.hull) ∧
      (∀ a ∈ F.rows.map Prod.snd, a ∈ rows.rows.map Prod.snd) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = rows.value B.site ∨ a ∉ reserve) := by
  by_cases h : B.site = P.root
  · let F := FreePacket.realAtRoot rows (B.geometry.children 7) (B.geometry.below 7)
      (hFree 0) (B.geometry.disjoint 7 7).symm (B.geometry.below_parent 7)
      ((B.geometry.child_parent 7).trans h)
    refine ⟨F,rfl,rfl,rfl,hSpare,B.below_mem_hull 7,?_,?_,?_⟩
    · intro v hv
      have he : v = B.geometry.children 7 := by simpa [F,FreePacket.realAtRoot,FreePacket.real] using hv
      exact he.symm ▸ B.child_mem_hull 7
    · intro a ha
      have he : a = 0 := by simpa [F,FreePacket.realAtRoot,FreePacket.real] using ha
      exact (he.trans rows.root_value.symm).symm ▸ rows.value_mem_rows rows.root_used
    · intro a ha
      exact Or.inl (by simpa [F,FreePacket.realAtRoot,FreePacket.real] using ha)
  · obtain ⟨hp,X,hReserve,hPre⟩ := hMode.resolve_left h
    have hOne := rows.value_nonzero_of_ne_root (hPre 1).1 (B.preliminary_ne_root 1)
    have hTwo := rows.value_nonzero_of_ne_root (hPre 2).1 (B.preliminary_ne_root 2)
    rw [(hPre 1).2,simulatedPrelim] at hOne
    rw [(hPre 2).2,simulatedPrelim] at hTwo
    let F := FreePacket.simulated rows B.geometry X hp (fun i => (hPre i).1) (fun i => (hPre i).2)
      hFree (rows.value_nonzero_of_ne_root hp h) hOne hTwo
    refine ⟨F,rfl,rfl,rfl,hSpare,B.below_mem_hull 7,?_,?_,?_⟩
    · intro v hv
      simp only [F,FreePacket.simulated,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact B.child_mem_hull 7
      · exact B.below_mem_hull 1
      · exact B.below_mem_hull 6
    · intro a ha
      simp only [F,FreePacket.simulated,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact rows.root_value ▸ rows.value_mem_rows rows.root_used
      · exact rows.value_mem_rows hp
      · have h := rows.value_mem_rows (hPre 2).1
        rw [(hPre 2).2,simulatedPrelim] at h
        exact h
    · intro a ha
      simp only [F,FreePacket.simulated,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hReserve)

end RetainedBranch

theorem exists_retained_branch (hT : T.IsTree) (roots : Finset V) (site : V)
    (hRoot : ∀ v ∈ roots, v ≠ g) (hCard : roots.card = 8)
    (hCore : ∀ v ∈ roots, v ∈ skeletonVertices T)
    (hSite : ∀ v ∈ roots, (ParentDepth.ofTree hT g).parent v = site) :
    ∃ B : RetainedBranch (ParentDepth.ofTree hT g), B.roots = roots ∧ B.site = site := by
  classical
  let P := ParentDepth.ofTree hT g
  let O := RootedOrientation.ofTree hT g
  let raw := roots.attach.map (show roots ↪ {v : V // v ≠ g} from
    ⟨fun v => ⟨v.val,hRoot v.val v.property⟩,fun v w h =>
      Subtype.ext (congrArg (fun a : {v : V // v ≠ g} => a.val) h)⟩)
  have hMember (v : {v : V // v ≠ g}) (hv : v ∈ raw) : v.val ∈ roots := by
    obtain ⟨w,_,he⟩ := Finset.mem_map.mp hv
    exact (congrArg Subtype.val he) ▸ w.property
  obtain ⟨S,hS,hBelow⟩ := exists_branch_place hT O site raw (by simp [raw,hCard])
    (fun v hv => hCore v.val (hMember v hv))
    (fun v hv => (ParentDepth.ofTree_parent_eq hT v.property).symm.trans (hSite _ (hMember v hv)))
  have hParent : (fun v => if h : v ≠ g then O.parent ⟨v,h⟩ else g) = P.parent := by
    funext v
    by_cases h : v ≠ g <;> simp [P,ParentDepth.ofTree,O,h]
  let pl : SimulatedPlace P.parent site :=
    ⟨S.children,S.below,fun j => by rw [← hParent]; exact S.child_parent j,
      fun j => by rw [← hParent]; exact S.below_parent j,S.children_injective,S.disjoint⟩
  have hKeys (j : Fin 8) : ∃ v ∈ raw, pl.children j = v.val := by
    simpa [pl,hParent] using hS j
  refine ⟨⟨roots,site,pl,?_,?_,?_⟩,rfl,rfl⟩
  · intro j
    obtain ⟨v,hv,he⟩ := hKeys j
    exact he.symm ▸ hMember v hv
  · intro j
    exact hBelow j
  · intro j
    obtain ⟨v,hv,he⟩ := hKeys j
    exact he.symm ▸ v.property

end Lax902677Proofs.Compact

end
