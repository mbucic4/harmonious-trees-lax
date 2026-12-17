import Lax902677Proofs.Core.MarkedPaths
import Lax902677Proofs.Core.OrdinaryDomain
import Lax902677Proofs.Core.PacketClaims
import Lax902677Proofs.Core.PreparedRepair
import Lax902677Proofs.Core.RetainedBranch
import Lax902677Proofs.Core.WindowSideClosing

/-! ## Window Repair Task -/

section

/-! Interpret a pair of reserved long windows as one repair job.
Its support consists of all internal positions and its additional
restorations are exactly the two lower endpoints. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace MarkedPath

theorem long_inside (s : MarkedPath parent) (h : s.slice = PathSlice.long) :
    s.inside = s.path.bareInternal.toFinset := by
  ext x
  rw [s.inside_iff,List.mem_toFinset,PathPlace.mem_bareInternal,h]
  exact exists_congr fun i => and_congr (by simp only [PathSlice.long]; omega)
    (and_congr (by simp only [PathSlice.long]; omega) Iff.rfl)

theorem upper_of_long (s : MarkedPath parent) (h : s.slice = PathSlice.long) :
    s.upper = s.path.atPos 1 := by rw [upper,h]; rfl

theorem lower_of_long (s : MarkedPath parent) (h : s.slice = PathSlice.long) :
    s.lower = s.path.atPos 24 := by rw [lower,h]; rfl

end MarkedPath

def windowRepairCost (n r : ℕ) (H : ℤ) :=
  let E : ℤ := ((6*(4+n+r)+1:ℕ):ℤ)+H+H
  max E (5*((20*(64+n+r)+1:ℕ):ℤ)+6*(2*H+2*E))

namespace RepairClaim

variable {base : PartialRows parent root} (A : RepairClaim base) (L R : MarkedPath parent)

def windowTask : RepairTask V :=
  ⟨⟨L.inside ∪ R.inside,∅,A.edges ∪ {L.lower,R.lower}⟩,A.output⟩

theorem windowTask_eq (hl : L.slice = PathSlice.long) (hr : R.slice = PathSlice.long) :
    A.windowTask L R = A.pathTask L.path R.path := by
  unfold windowTask pathTask
  rw [L.long_inside hl,R.long_inside hr,L.lower_of_long hl,R.lower_of_long hr]
  suffices he : L.path.bareInternal.toFinset ∪ R.path.bareInternal.toFinset =
      ([L.path.atPos 12,R.path.atPos 12,L.path.atPos 13,R.path.atPos 13] ++
        L.path.bridgeKeys ++ R.path.bridgeKeys).toFinset by rw [he]
  ext v
  simp only [Finset.mem_union,List.mem_toFinset,PathPlace.bareInternal,PathPlace.bridgeKeys,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem install_window (hl : L.slice = PathSlice.long) (hr : R.slice = PathSlice.long)
    (hDis : Disjoint L.path.windowSites R.path.windowSites)
    (hAway : Disjoint A.edges {L.lower,R.lower})
    (hUp : L.upper ∈ base.used ∧ R.upper ∈ base.used)
    (hNonzero : L.upper ≠ root ∧ R.upper ≠ root)
    (hLow : L.lower ∈ base.used ∧ R.lower ∈ base.used)
    (ambient : Finset V) (reserve : Finset ℤ)
    (H : ℤ) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hA : |A.output| ≤ H ∧ |A.input| ≤ H) :
    (A.windowTask L R).Installable base ambient reserve (windowRepairCost ambient.card reserve.card H) 0 := by
  rw [A.windowTask_eq L R hl hr]
  rw [L.upper_of_long hl,R.upper_of_long hr] at hUp hNonzero
  rw [L.lower_of_long hl,R.lower_of_long hr] at hAway hLow
  let E : ℤ := ((6*(4+ambient.card+reserve.card)+1 : ℕ):ℤ)+H+H
  refine A.pathTask_installable L.path R.path hDis hAway hUp.1 hUp.2 hNonzero.1 hNonzero.2
    ambient reserve _ 0 E (2*H) (add_le_add (add_le_add le_rfl hA.1) hA.2)
    ?_ hLow.1 hLow.2 ⟨le_max_left _ _,le_max_right _ _⟩
  rw [two_mul]
  exact ⟨add_le_add (hB _ (base.value_mem_rows hUp.1)) (hB _ (base.value_mem_rows hLow.1)),
    add_le_add (hB _ (base.value_mem_rows hUp.2)) (hB _ (base.value_mem_rows hLow.2))⟩

end RepairClaim
end Lax902677Proofs.Compact

end

/-! ## Window Setup -/

section

/-! Prepare window endpoints jointly where required, protecting the
fixed-edge repair sites until their claims are installed. -/

namespace Lax902677Proofs.Compact

variable {V I : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

structure ReadyWindows (mark : I → MarkedPath parent) (S : FixedRepair.Requests base)
    (P : PartialRows parent root) (H : ℤ) : Prop where
  keeps : RoundPiece.Keeps base P
  balanced : P.Balanced 0
  used : ∀ v, v ∈ P.used ↔ v ∈ base.used ∨ ∃ i, v ∈ (mark i).endpoints
  temp : ∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∨ ∃ i, v ∈ (mark i).endpoints
  protect : ∀ a ∈ P.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ S.reserve
  bound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H

theorem prepare_windows (mark : I → MarkedPath parent) (S : FixedRepair.Requests base)
    (jobs : List (SetupJob parent root)) (ambient : Finset V) (H : ℤ)
    (hB : base.Balanced 0) (hOld : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hUse : ∀ v ∈ base.used, v ∈ ambient)
    (hInside : ∀ i, (mark i).span ⊆ ambient)
    (hDis : jobs.Pairwise (fun A B => Disjoint A.keys B.guard))
    (hKeys : ∀ v, (∃ job ∈ jobs, v ∈ job.keys) ↔ ∃ i, v ∈ (mark i).endpoints)
    (hTemp : ∀ job ∈ jobs, job.temporary = job.keys)
    (hFresh : ∀ job ∈ jobs, ∀ v ∈ job.guard, v ∉ base.used)
    (hInstall : ∀ job ∈ jobs, job.Installable base ambient S.reserve H) :
    ∃ P : PartialRows parent root, ReadyWindows mark S P H ∧ ∀ job ∈ jobs, job.predicate P := by
  obtain ⟨Q,hQ⟩ := SetupJob.exists_setup_schedule jobs hDis base base (RoundPiece.Keeps.refl _)
    ambient S.reserve H hUse (by
      intro job hj v hv
      obtain ⟨i,hi⟩ := (hKeys _).mp ⟨job,hj,hv⟩
      exact hInside i (Finset.mem_union_left _ hi)) hFresh hInstall
  refine ⟨Q.apply,⟨(RoundPiece.Keeps.refl _).extend Q,hQ.balanced.balance hB (by rfl),?_,?_,?_,?_⟩,
    fun _ hj => SetupJob.glue_predicate hQ.prepared hj⟩
  · intro v
    rw [hQ.used_iff,SetupJob.glue_keys_iff,hKeys]
  · intro v
    rw [hQ.temporary_iff,SetupJob.glue_temporary_iff,← hKeys]
    apply or_congr_right
    exact exists_congr fun j => and_congr_right fun hj => by rw [hTemp j hj]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.imp id (fun h => (hQ.bounds a h).1)
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.elim (hOld a) (fun h => (hQ.bounds a h).2)

namespace ReadyWindows

variable {mark : I → MarkedPath parent} {S : FixedRepair.Requests base}
  {P : PartialRows parent root} {H : ℤ} (R : ReadyWindows mark S P H)

include R in
theorem temps : base.temporary ⊆ P.temporary := fun v hv => (R.temp v).mpr (.inl hv)

include R in
theorem endpoint (i : I) {v} (hv : v ∈ (mark i).endpoints) :
    v ∈ P.used ∧ v ∈ P.temporary :=
  ⟨(R.used v).mpr (.inr ⟨i,hv⟩),(R.temp v).mpr (.inr ⟨i,hv⟩)⟩

include R in
theorem inside_fresh
    (hDis : Pairwise (fun i j => Disjoint (mark i).path.windowSites (mark j).path.windowSites))
    (hFresh : ∀ i v, v ∈ (mark i).span → v ∉ base.used)
    (i : I) {v} (hv : v ∈ (mark i).inside) : v ∉ P.used := by
  intro h
  rcases (R.used v).mp h with h|⟨j,hj⟩
  · exact hFresh _ _ ((mark i).inside_subset hv) h
  by_cases he : i = j
  · subst j; exact Finset.disjoint_left.mp (mark i).inside_away hv hj
  exact Finset.disjoint_left.mp (hDis he) ((mark i).span_subset ((mark i).inside_subset hv))
    ((mark j).span_subset (Finset.mem_union_left _ hj))

end ReadyWindows

end Lax902677Proofs.Compact

end

/-! ## Window Repair -/

section

/-! Apply all fixed-edge claims to disjoint pairs of long windows.
The remaining temporary rows consist of the unrepaired old rows, all
upper ends and just the lower ends that have been set aside. -/

namespace Lax902677Proofs.Compact

variable {V I : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base P : PartialRows parent root} {mark : I → MarkedPath parent}
  {S : FixedRepair.Requests base} {H : ℤ}

theorem MarkedPath.cross (hDis : Pairwise (fun i j =>
    Disjoint (mark i).path.windowSites (mark j).path.windowSites)) {i j : I} (he : i ≠ j) :
    Disjoint (mark i).span (mark j).span :=
  Disjoint.mono (mark i).span_subset (mark j).span_subset (hDis he)

theorem MarkedPath.lower_injective (hDis : Pairwise (fun i j =>
    Disjoint (mark i).path.windowSites (mark j).path.windowSites)) :
    Function.Injective (fun i => (mark i).lower) := by
  intro i j he
  change (mark i).lower = (mark j).lower at he
  by_contra h
  exact Finset.disjoint_left.mp (MarkedPath.cross hDis h) (mark i).lower_mem
    (he.symm ▸ (mark j).lower_mem)

theorem MarkedPath.upper_ne_any_lower (hDis : Pairwise (fun i j =>
    Disjoint (mark i).path.windowSites (mark j).path.windowSites)) (i j : I) :
    (mark i).upper ≠ (mark j).lower := by
  by_cases h : i = j
  · subst j; exact (mark i).upper_ne_lower
  intro he
  exact Finset.disjoint_left.mp (MarkedPath.cross hDis h) (mark i).upper_mem
    (he.symm ▸ (mark j).lower_mem)

namespace ReadyWindows

variable (R : ReadyWindows mark S P H)

include R in
set_option maxHeartbeats 1200000 in
theorem repair (pick : (Fin S.claims.length × Fin 2) ↪ I)
    (hLong : ∀ j, (mark (pick j)).slice = PathSlice.long)
    (hDis : Pairwise (fun i j => Disjoint (mark i).path.windowSites (mark j).path.windowSites))
    (hFresh : ∀ i v, v ∈ (mark i).span → v ∉ base.used)
    (ambient : Finset V) (hUse : ∀ v ∈ base.used, v ∈ ambient)
    (hInside : ∀ i, (mark i).span ⊆ ambient)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ H ∧ |A.input| ≤ H) :
    ∃ Q : PartialRows parent root, RoundPiece.Keeps P Q ∧ Q.Balanced 0 ∧
      (∀ v, v ∈ Q.used ↔ v ∈ P.used ∨ ∃ i, v ∈ (mark (pick i)).inside) ∧
      (∀ v, v ∈ Q.temporary ↔ v ∈ P.temporary ∧
        (¬ ∃ A ∈ S.claims, v ∈ A.edges) ∧ ¬ ∃ i, (mark (pick i)).lower = v) ∧
      ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ max H (windowRepairCost ambient.card S.reserve.card H) := by
  let claim (i : Fin S.claims.length) := FixedRepair.liftClaim (S.claims.get i) R.keeps R.temps
  let m (i : Fin S.claims.length) (a : Fin 2) := mark (pick (i,a))
  let task (i : Fin S.claims.length) := (claim i).windowTask (m i 0) (m i 1)
  have hKeys (i) : (task i).support.footprint = (m i 0).inside ∪ (m i 1).inside :=
    Finset.union_empty _
  have hUp (i a) : (m i a).upper ∈ P.used :=
    (R.endpoint (pick (i,a)) (by simp [MarkedPath.endpoints,m])).1
  have hLow (i a) : (m i a).lower ∈ P.used ∧ (m i a).lower ∈ P.temporary :=
    R.endpoint (pick (i,a)) (by simp [MarkedPath.endpoints,m])
  have hLoFree (i a) : (m i a).lower ∉ base.used :=
    hFresh _ _ (m i a).lower_mem
  have hCross (i j) : Disjoint (claim i).edges {(m j 0).lower,(m j 1).lower} := by
    apply Finset.disjoint_left.mpr
    intro v hv he
    have hu : v ∈ base.used := (base.temporary_used _ ((S.claims.get i).virtual hv)).1
    rcases Finset.mem_insert.mp he with he|he
    · exact hLoFree j 0 (he ▸ hu)
    · exact hLoFree j 1 (Finset.mem_singleton.mp he ▸ hu)
  have hInd ⦃i j⦄ (h : i < j) : (task i).support.Independent (task j).support := by
    have hPair (a b : Fin 2) : Disjoint (m i a).span (m j b).span :=
      MarkedPath.cross hDis (pick.injective.ne (fun he => h.ne (congrArg Prod.fst he)))
    have hi (a b) : Disjoint (m i a).inside (m j b).inside :=
      Disjoint.mono (m i a).inside_subset (m j b).inside_subset (hPair a b)
    have hl (a b) : (m i a).lower ≠ (m j b).lower := fun he =>
      Finset.disjoint_left.mp (hPair a b) (m i a).lower_mem (he.symm ▸ (m j b).lower_mem)
    constructor
    · rw [hKeys,hKeys,Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
      exact ⟨⟨hi _ _,hi _ _⟩,hi _ _,hi _ _⟩
    · change Disjoint ((claim i).edges ∪ {(m i 0).lower,(m i 1).lower})
        ((claim j).edges ∪ {(m j 0).lower,(m j 1).lower})
      rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
      exact ⟨⟨S.edges_disjoint h,hCross i j⟩,(hCross j i).symm,by
        simp [hl 0 0,hl 0 1,hl 1 0,hl 1 1,Ne.symm (hl 0 0),Ne.symm (hl 0 1),
          Ne.symm (hl 1 0),Ne.symm (hl 1 1)]⟩
  have hReady (i) : (task i).support.Ready P := by
    refine ⟨?_,Finset.union_subset (claim i).virtual ?_⟩
    · rw [hKeys]
      intro v hv
      rcases Finset.mem_union.mp hv with hv|hv
      · exact R.inside_fresh hDis hFresh (pick (i,0)) hv
      · exact R.inside_fresh hDis hFresh (pick (i,1)) hv
    · exact Finset.insert_subset_iff.mpr ⟨(hLow i 0).2,Finset.singleton_subset_iff.mpr (hLow i 1).2⟩
  have hInstall (i) : (task i).Installable P ambient S.reserve
      (windowRepairCost ambient.card S.reserve.card H) 0 := by
    have hNe (a) : (m i a).upper ≠ root := fun he =>
      hFresh _ _ (m i a).upper_mem (he.symm ▸ base.root_used)
    exact (claim i).install_window (m i 0) (m i 1) (hLong _) (hLong _)
      (hDis (pick.injective.ne (fun he => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he))))
      (hCross i i) ⟨hUp _ _,hUp _ _⟩ ⟨hNe _,hNe _⟩ ⟨(hLow _ _).1,(hLow _ _).1⟩
      ambient S.reserve H R.bound (hA _ (List.get_mem S.claims i))
  have hP (v) (hv : v ∈ P.used) : v ∈ ambient := by
    rcases (R.used v).mp hv with hv|⟨i,hi⟩
    · exact hUse v hv
    · exact hInside i (Finset.mem_union_left _ hi)
  obtain ⟨Q,hKeep,hB,hUsed,hTmp,hBound⟩ := S.perform P ambient _ task R.balanced hP (fun _ => rfl)
    R.protect (fun _ => rfl) (fun i => by
      rw [hKeys]
      exact Finset.union_subset ((m i 0).inside_subset.trans (hInside _))
        ((m i 1).inside_subset.trans (hInside _))) hInd hReady hInstall
  refine ⟨Q,hKeep,hB,?_,?_,?_⟩
  · intro v
    rw [hUsed]
    apply or_congr_right
    constructor
    · rintro ⟨i,hv⟩
      exact (Finset.mem_union.mp hv).elim (fun h => ⟨(i,0),h⟩) (fun h => ⟨(i,1),h⟩)
    · rintro ⟨⟨i,a⟩,hv⟩
      refine ⟨i,?_⟩
      fin_cases a
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ hv
  · intro v
    rw [hTmp]
    apply and_congr_right
    intro _
    constructor
    · intro h
      constructor
      · rintro ⟨a,ha,hv⟩
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
        exact h ⟨i,Finset.mem_union_left _ hv⟩
      · rintro ⟨⟨i,a⟩,rfl⟩
        apply h
        refine ⟨i,Finset.mem_union_right _ ?_⟩
        fin_cases a <;> simp [m]
    · rintro ⟨ha,hb⟩ ⟨i,hi⟩
      rcases Finset.mem_union.mp hi with h|h
      · exact ha ⟨_,List.get_mem S.claims i,h⟩
      · rcases Finset.mem_insert.mp h with h|h
        · exact hb ⟨(i,0),h.symm⟩
        · exact hb ⟨(i,1),(Finset.mem_singleton.mp h).symm⟩
  · intro a ha
    exact (hBound a ha).elim (fun h => le_max_of_le_left (R.bound a h)) le_max_of_le_right

end ReadyWindows
end Lax902677Proofs.Compact

end

/-! ## Window Flags -/

section

/-! Remove temporary flags on actual children of zero, while keeping
the lower endpoints of selected subpaths pending. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def keepFlags (P : PartialRows parent root) (flags : Finset V) (hSub : flags ⊆ P.temporary)
    (hRoot : ∀ v ∈ P.temporary, v ∉ flags → parent v = root) : PartialRows parent root where
  rows := P.rows
  temporary := flags
  keys_nodup := P.keys_nodup
  values_nodup := P.values_nodup
  root_row := P.root_row
  temporary_used := fun v hv => P.temporary_used _ (hSub hv)
  parent_used := by
    intro v hv hn h
    by_cases ht : v ∈ P.temporary
    · rw [hRoot v ht h]
      exact P.root_used
    · exact P.parent_used v hv hn ht

theorem keepFlags_balance (P : PartialRows parent root) (flags : Finset V) (hSub : flags ⊆ P.temporary)
    (hRoot : ∀ v ∈ P.temporary, v ∉ flags → parent v = root)
    {z : ℤ} (hP : P.Balanced z) : (P.keepFlags flags hSub hRoot).Balanced z := by
  have he : (P.keepFlags flags hSub hRoot).colour = P.colour := by
    funext v
    change (if v ∈ flags then P.value v else P.value v + P.value (parent v)) = _
    by_cases h : v ∈ flags
    · simp [colour,h,hSub h]
    by_cases hv : v ∈ P.temporary
    · simp [colour,h,hv,hRoot _ hv h,P.root_value]
    · simp [colour,h,hv]
  unfold Balanced colours
  rw [he]
  exact hP

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Trunk Restore -/

section

/-! After repairing the fixed edges, fill all unmarked trunk gaps. Only
the held subpaths may now have temporary lower endpoints. -/

namespace Lax902677Proofs.Compact

variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [Fintype J]
  {D : ParentDepth V} {fixed trunk : Finset V}
  {mark : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}

structure BeforeGaps (D : ParentDepth V) (fixed trunk : Finset V)
    (mark : I → MarkedPath D.parent) (hold : Finset I) (P : PartialRows D.parent D.root) : Prop where
  old : ∀ v ∈ fixed, v ∈ P.used
  ends : ∀ i v, v ∈ (mark i).endpoints → v ∈ P.used
  inner : ∀ i v, v ∈ (mark i).inside → (v ∈ P.used ↔ i ∉ hold)
  only : ∀ v ∈ trunk, v ∈ P.used → v ∈ fixed ∨ ∃ i, v ∈ (mark i).span
  flags : ∀ v, v ∈ P.temporary ↔
    (v ∈ fixed ∧ v ≠ D.root ∧ (D.parent v ∉ fixed ∨ D.parent v = D.root)) ∨
    (∃ i, (mark i).upper = v) ∨ ∃ i ∈ hold, (mark i).lower = v

namespace TrunkPartition

variable (T : TrunkPartition D fixed trunk mark gap)

include T in
theorem span_disjoint : Pairwise (fun i j => Disjoint (mark i).span (mark j).span) :=
  fun {_ _} h => Disjoint.mono (MarkedPath.span_subset _) (MarkedPath.span_subset _) (T.windows h)

include T in
theorem lower_not_gap {i j} : (mark i).lower ≠ (gap j).bottom := by
  intro he
  rcases (T.bottom _).mp ⟨j,he.symm⟩ with h|⟨k,hk⟩
  · exact Finset.disjoint_left.mp (T.spanFixed i) (mark i).lower_mem h.1
  · by_cases h : k = i
    · subst k; exact (mark i).upper_ne_lower hk
    · exact Finset.disjoint_left.mp (T.span_disjoint h) (mark k).upper_mem (hk.symm ▸ (mark i).lower_mem)

include T in
set_option maxHeartbeats 700000 in
theorem restore (hold : Finset I) (P : PartialRows D.parent D.root)
    (h : BeforeGaps D fixed trunk mark hold P) (hBal : P.Balanced 0)
    (ambient : Finset V) (hUse : ∀ v ∈ P.used, v ∈ ambient) (hTrunk : trunk ⊆ ambient)
    (H : ℤ) (hH : 0 ≤ H) (hBound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    ∃ R : PartialRows D.parent D.root, RoundPiece.Keeps P R ∧ R.Balanced 0 ∧
      (∀ v ∈ R.used, v ∈ ambient) ∧
      (∀ v ∈ trunk, v ∈ R.used ∨ ∃ i ∈ hold, v ∈ (mark i).inside) ∧
      (∀ i ∈ hold, ∀ v ∈ (mark i).inside, v ∉ R.used) ∧
      R.temporary = hold.image (fun i => (mark i).lower) ∧
      ∀ a ∈ R.rows.map Prod.snd, |a| ≤ TrunkGap.height ambient.card H := by
  have hTop (j) : (gap j).top ∈ P.used := by
    rcases T.top j with hv|⟨i,he⟩
    · exact h.old _ hv
    · exact h.ends i _ (by rw [← he]; simp [MarkedPath.endpoints])
  have hBottom (j) : (gap j).bottom ∈ P.temporary := by
    rw [h.flags]
    rcases (T.bottom _).mp ⟨j,rfl⟩ with ⟨hv,hn,hp⟩|hu
    · exact .inl ⟨hv,hn,.inl hp⟩
    · exact .inr (.inl hu)
  have hFresh (j) (v) (hv : v ∈ (gap j).middle) : v ∉ P.used := by
    obtain ⟨ht,hf,hm⟩ := T.middle j v hv
    intro hu
    rcases h.only v ht hu with hf'|⟨i,hi⟩
    · exact hf hf'
    · exact hm i hi
  obtain ⟨Q,hKept,hB,hKeys,hTmp,hQ⟩ := TrunkGap.run gap T.gapDisjoint T.unique P hBal
    ambient hUse hTop hBottom (fun j v hv => hTrunk (T.middle j v (List.mem_toFinset.mp hv)).1)
    hFresh H hH hBound
  let flags := hold.image (fun i => (mark i).lower)
  have hs : flags ⊆ Q.temporary := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    refine (hTmp _).mpr ⟨(h.flags _).mpr (.inr (.inr ⟨i,hi,rfl⟩)),?_⟩
    rintro ⟨j,he⟩
    exact T.lower_not_gap he.symm
  have hr (v) (hv : v ∈ Q.temporary) (hn : v ∉ flags) : D.parent v = D.root := by
    obtain ⟨ht,hg⟩ := (hTmp v).mp hv
    rw [T.bottom] at hg
    rcases (h.flags v).mp ht with ⟨hf,hv,hp|hp⟩|hu|hl
    · exact (hg (.inl ⟨hf,hv,hp⟩)).elim
    · exact hp
    · exact (hg (.inr hu)).elim
    · exact (hn (Finset.mem_image.mpr hl)).elim
  refine ⟨Q.keepFlags flags hs hr,hKept,Q.keepFlags_balance flags hs hr hB,?_,?_,?_,rfl,hQ⟩
  · intro v hv
    rcases (hKeys _).mp hv with h'|⟨j,hj⟩
    · exact hUse _ h'
    · exact hTrunk (T.middle j v hj).1
  · intro v hv
    rcases T.cover _ hv with h'|⟨i,hi⟩|⟨j,hj⟩
    · exact Or.inl (hKept v (h.old _ h')).1
    · rcases Finset.mem_union.mp hi with he|he
      · exact Or.inl (hKept v (h.ends i v he)).1
      by_cases hh : i ∈ hold
      · exact Or.inr ⟨i,hh,he⟩
      · exact Or.inl (hKept v ((h.inner i v he).mpr hh)).1
    · exact Or.inl ((hKeys v).mpr (.inr ⟨j,hj⟩))
  · intro i hi v hv hu
    rcases (hKeys _).mp hu with he|⟨j,hj⟩
    · exact (h.inner i v hv).mp he hi
    · exact (T.middle j v hj).2.2 i ((mark i).inside_subset hv)

end TrunkPartition
end Lax902677Proofs.Compact

end

/-! ## Window Before -/

section

/-! Match the endpoint repair calculation to the trunk decomposition. -/

namespace Lax902677Proofs.Compact.TrunkPartition

variable {V I J : Type*} [DecidableEq V]
  {D : ParentDepth V} {fixed trunk : Finset V}
  {mark : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}
  (T : TrunkPartition D fixed trunk mark gap)
  {base P : PartialRows D.parent D.root} {S : FixedRepair.Requests base} {H : ℤ}

include T in
theorem span_fresh (hOld : ∀ v ∈ trunk, v ∈ base.used ↔ v ∈ fixed) :
    ∀ i v, v ∈ (mark i).span → v ∉ base.used :=
  fun i v h hv => Finset.disjoint_left.mp (T.spanFixed i) h ((hOld v (T.spanTrunk i h)).mp hv)

include T in
set_option maxHeartbeats 1200000 in
theorem before (R : ReadyWindows mark S P H)
    (hOld : ∀ v ∈ trunk, v ∈ base.used ↔ v ∈ fixed) (hFixed : fixed ⊆ trunk)
    (hFlags : ∀ v, v ∈ base.temporary ∧ (¬ ∃ A ∈ S.claims, v ∈ A.edges) ↔
      v ∈ fixed ∧ v ≠ D.root ∧ (D.parent v ∉ fixed ∨ D.parent v = D.root))
    (pick : (Fin S.claims.length × Fin 2) ↪ I)
    (hLong : ∀ j, (mark (pick j)).slice = PathSlice.long)
    (hold : Finset I) (hh : ∀ i, i ∈ hold ↔ i ∉ Set.range pick)
    (ambient : Finset V) (hUse : ∀ v ∈ base.used, v ∈ ambient) (hTrunk : trunk ⊆ ambient)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ H ∧ |A.input| ≤ H) :
    ∃ Q : PartialRows D.parent D.root, RoundPiece.Keeps P Q ∧ Q.Balanced 0 ∧
      (∀ v ∈ Q.used, v ∈ ambient) ∧ BeforeGaps D fixed trunk mark hold Q ∧
      ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ max H (windowRepairCost ambient.card S.reserve.card H) := by
  have hf := T.span_fresh hOld
  obtain ⟨Q,hKeep,hB,hU,hT,hBound⟩ := R.repair pick hLong T.windows hf ambient hUse
    (fun i => (T.spanTrunk i).trans hTrunk) hA
  have hNew (i) (v) (hv : v ∈ (mark i).span) : ¬ ∃ A ∈ S.claims, v ∈ A.edges := by
    rintro ⟨A,_,ha⟩
    exact hf i v hv (base.temporary_used _ (A.virtual ha)).1
  refine ⟨Q,hKeep,hB,?_,⟨?_,?_,?_,?_,?_⟩,hBound⟩
  · intro v hv
    rw [hU,R.used] at hv
    rcases hv with (h|⟨i,hi⟩)|⟨i,hi⟩
    · exact hUse v h
    · exact hTrunk (T.spanTrunk i (Finset.mem_union_left _ hi))
    · exact hTrunk (T.spanTrunk _ ((mark _).inside_subset hi))
  · intro v hv
    exact (hKeep _ ((R.used v).mpr (.inl ((hOld v (hFixed hv)).mpr hv)))).1
  · exact fun i v hv => (hKeep _ (R.endpoint i hv).1).1
  · intro i v hv
    rw [hU,or_iff_right (R.inside_fresh T.windows hf i hv),hh,not_not]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,?_⟩
      by_contra hn
      exact Finset.disjoint_left.mp (MarkedPath.cross T.windows hn)
        ((mark _).inside_subset hj) ((mark _).inside_subset hv)
    · rintro ⟨j,rfl⟩
      exact ⟨j,hv⟩
  · intro v hv hu
    rw [hU,R.used] at hu
    rcases hu with (h|⟨i,hi⟩)|⟨i,hi⟩
    · exact .inl ((hOld _ hv).mp h)
    · exact .inr ⟨i,Finset.mem_union_left _ hi⟩
    · exact .inr ⟨_,(mark _).inside_subset hi⟩
  · intro v
    rw [hT,R.temp]
    constructor
    · rintro ⟨h|⟨i,hi⟩,ha,hn⟩
      · exact .inl ((hFlags v).mp ⟨h,ha⟩)
      · rcases Finset.mem_insert.mp hi with h|h
        · exact .inr (.inl ⟨i,h.symm⟩)
        · have e := (Finset.mem_singleton.mp h).symm
          refine .inr (.inr ⟨i,(hh _).mpr ?_,e⟩)
          rintro ⟨j,rfl⟩
          exact hn ⟨j,e⟩
    · rintro (ho|⟨i,rfl⟩|⟨i,hi,rfl⟩)
      · obtain ⟨ht,ha⟩ := (hFlags _).mpr ho
        refine ⟨.inl ht,ha,?_⟩
        rintro ⟨j,rfl⟩
        exact Finset.disjoint_left.mp (T.spanFixed _) (mark _).lower_mem ho.1
      · exact ⟨.inr ⟨i,by simp [MarkedPath.endpoints]⟩,hNew _ _ (mark i).upper_mem,
          fun ⟨j,hj⟩ => MarkedPath.upper_ne_any_lower T.windows i (pick j) hj.symm⟩
      · exact ⟨.inr ⟨i,by simp [MarkedPath.endpoints]⟩,hNew _ _ (mark i).lower_mem,
          fun ⟨j,hj⟩ => (hh i).mp hi ⟨j,MarkedPath.lower_injective T.windows hj⟩⟩

end Lax902677Proofs.Compact.TrunkPartition

end

/-! ## Window Table -/

section

/-! Trunk repair on the original tree, leaving exactly the marked
places assigned to the closing batches or to the saved minimum. -/

namespace Lax902677Proofs.Compact

def endpointCost (K h r : ℕ) (C : ℤ) :=
  C + ((6+2*K : ℕ) : ℤ)*((37+6*(h+r)+3*K : ℕ) : ℤ)

def windowCost (K h r : ℕ) (C : ℤ) :=
  let H := endpointCost K h r C
  TrunkGap.height h (max H (windowRepairCost h r H))

namespace HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed trunk : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)
  {I J : Type*} [DecidableEq I] [Fintype J]

theorem flags (hFixed : fixed ⊆ p.coreVertices i) (v : Fin (n i)) :
    v ∈ tab.rows.temporary ∧ (¬ ∃ A ∈ tab.requests.claims, v ∈ A.edges) ↔
      v ∈ fixed ∧ v ≠ p.hubs i j ∧
        ((ParentDepth.ofTree hT (p.hubs i j)).parent v ∉ fixed ∨
         (ParentDepth.ofTree hT (p.hubs i j)).parent v = p.hubs i j) := by
  have hf (h : v ∈ fixed) : v ∉ tab.unmatched := by
    intro hv
    obtain ⟨_,_,hl⟩ := (tab.pairInventory v).mp (List.mem_append_left _ hv)
    exact leaf_outside_skeleton hl ((p.core_mem_iff i v).mp (hFixed h))
  rw [tab.temporary,Finset.mem_union,List.mem_toFinset,tab.restorations,
    Finset.mem_erase,FixedRepair.sites,Finset.mem_filter]
  tauto

set_option maxHeartbeats 1500000 in
theorem repair_windows (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hFixed : fixed ⊆ trunk) (hTrunk : trunk ⊆ p.coreVertices i)
    {mark : I → MarkedPath (ParentDepth.ofTree hT (p.hubs i j)).parent}
    {gap : J → TrunkGap (ParentDepth.ofTree hT (p.hubs i j)).parent}
    (T : TrunkPartition (ParentDepth.ofTree hT (p.hubs i j)) fixed trunk mark gap)
    (pick : (Fin tab.requests.claims.length × Fin 2) ↪ I)
    (hLong : ∀ j, (mark (pick j)).slice = PathSlice.long)
    (hold : Finset I) (hh : ∀ i, i ∈ hold ↔ i ∉ Set.range pick)
    (K : ℕ) (jobs : List (SetupJob (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)))
    (hDis : jobs.Pairwise (fun A B => Disjoint A.keys B.guard))
    (hKeys : ∀ v, (∃ job ∈ jobs, v ∈ job.keys) ↔ ∃ a, v ∈ (mark a).endpoints)
    (hGuard : ∀ job ∈ jobs, job.guard = job.keys ∧ job.temporary = job.keys)
    (hInstall : ∀ job ∈ jobs, job.Installable tab.rows tab.active tab.requests.reserve
      (endpointCost K tab.active.card tab.requests.reserve.card C)) :
    let D := ParentDepth.ofTree hT (p.hubs i j)
    ∃ R : PartialRows D.parent D.root, RoundPiece.Keeps tab.rows R ∧ R.Balanced 0 ∧
      (∀ v ∈ R.used, v ∈ tab.active) ∧
      (∀ v ∈ R.used, v ∈ trunk ∨ v ∈ tab.rows.used) ∧
      (∀ v ∈ trunk, v ∈ R.used ∨ ∃ a ∈ hold, v ∈ (mark a).inside) ∧
      (∀ a ∈ hold, ∀ v ∈ (mark a).inside, v ∉ R.used) ∧
      R.temporary = hold.image (fun a => (mark a).lower) ∧
      (∀ a ∈ R.rows.map Prod.snd, |a| ≤ windowCost K tab.active.card tab.requests.reserve.card C) ∧
      ∀ job ∈ jobs, job.predicate R := by
  intro D
  have ho (v) (hv : v ∈ trunk) : v ∈ tab.rows.used ↔ v ∈ fixed := by
    rw [tab.use,or_iff_left]
    intro hu
    obtain ⟨_,_,hl⟩ := (tab.pairInventory _).mp (List.mem_append_left _ hu)
    exact leaf_outside_skeleton hl ((p.core_mem_iff i _).mp (hTrunk hv))
  have ha : trunk ⊆ tab.active := hTrunk.trans (Finset.subset_union_left.trans (tab.light_active hg))
  have hu := tab.rows_active hg (hFixed.trans hTrunk)
  have hc : 0 ≤ C := (abs_nonneg _).trans (tab.rowMagnitude _ (tab.rows.value_mem_rows tab.rows.root_used))
  let H := endpointCost K tab.active.card tab.requests.reserve.card C
  have he : C ≤ H := le_add_of_nonneg_right (by positivity)
  obtain ⟨P,hP,hJob⟩ := prepare_windows mark tab.requests jobs tab.active H tab.balanced
    (fun a h => (tab.rowMagnitude a h).trans he) hu (fun a => (T.spanTrunk a).trans ha) hDis hKeys
    (fun x hx => (hGuard x hx).2) (by
      intro x hx v hv
      rw [(hGuard x hx).1] at hv
      obtain ⟨a,he⟩ := (hKeys v).mp ⟨x,hx,hv⟩
      exact T.span_fresh ho a _ (Finset.mem_union_left _ he)) hInstall
  let small := trunk ∪ tab.rows.used.toFinset
  have hSmall : small ⊆ tab.active :=
    Finset.union_subset ha (fun v h => hu v (List.mem_toFinset.mp h))
  obtain ⟨Q,hQ,hB,hAct,hBefore,hBound⟩ := T.before hP ho hFixed (tab.flags (hFixed.trans hTrunk))
    pick hLong hold hh small (fun _ h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      Finset.subset_union_left
    (fun A h => ⟨(tab.repairMagnitude A h).1.trans he,(tab.repairMagnitude A h).2.trans he⟩)
  obtain ⟨R,hR,hBal,hUse,hCover,hFresh,hTemp,hCost⟩ := T.restore hold Q hBefore hB small
    hAct Finset.subset_union_left _ (le_max_of_le_left (hc.trans he)) hBound
  refine ⟨R,hP.keeps.trans (hQ.trans hR),hBal,fun v hv => hSmall (hUse _ hv),?_,hCover,hFresh,hTemp,?_,
    fun x hx => x.stable (hQ.trans hR) (hJob x hx)⟩
  · intro v hv
    exact (Finset.mem_union.mp (hUse v hv)).imp id List.mem_toFinset.mp
  · intro a h
    have hs := Finset.card_le_card hSmall
    refine (hCost a h).trans ?_
    change TrunkGap.height small.card (max H (windowRepairCost small.card tab.requests.reserve.card H)) ≤
      TrunkGap.height tab.active.card (max H (windowRepairCost tab.active.card tab.requests.reserve.card H))
    unfold TrunkGap.height windowRepairCost
    dsimp only
    omega

end HubProfile.InitialOrdinaryTable
end Lax902677Proofs.Compact

end
