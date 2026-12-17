import Lax902677Proofs.Core.WindowHull
import Lax902677Proofs.Core.WindowSideClosing
import Lax902677Proofs.Core.WindowTable

/-! ## Local Window -/

section

/-! Local conditions for restoring a group of marked intervals. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V}
  {R : PartialRows D.parent D.root} {m : MarkedPath D.parent} {hull : Finset V}

structure LocalWindow (D : ParentDepth V) (R : PartialRows D.parent D.root)
    (m : MarkedPath D.parent) (hull : Finset V) : Prop where
  upper : m.upper ∈ R.used
  lower : m.lower ∈ R.used
  fresh : ∀ v ∈ m.inside, v ∉ R.used
  only : ∀ j, m.slice.first < j → j < m.slice.last → ∀ v, D.parent v = m.path.atPos j →
    v ∈ R.used → v = m.path.atPos (j+1) ∧ j+1 = m.slice.last
  held : D.heldSet R.used.toFinset m.inside ⊆ hull

namespace LocalWindow

variable (W : LocalWindow D R m hull)

include W in
theorem in_hull {v : V} (hv : v ∈ m.inside) : v ∈ hull :=
  W.held (ParentDepth.mem_heldSet.mpr (D.held_not_fixed_start hv
    (fun h => W.fresh v hv (List.mem_toFinset.mp h))))

include W in
theorem bare (hLong : m.slice = PathSlice.long) (hBare : m.path.Bare)
    (hp : R.value m.upper ≠ 0) (hq : R.value m.lower ≠ 0) (K : ℕ) :
    ReusableClosing R (D.heldSet R.used.toFinset m.inside) {m.lower} (windowWidth K) := by
  have hEq := m.long_inside hLong
  have hP := W.upper
  have hQ := W.lower
  rw [m.upper_of_long hLong] at hp hP
  rw [m.lower_of_long hLong] at hq hQ ⊢
  have hBareHeld := m.path.bare_held_exact D hBare rfl R.used.toFinset
    (List.mem_toFinset.mpr R.root_used) (fun v hv hf =>
      W.fresh v (hEq.symm ▸ List.mem_toFinset.mpr hv) (List.mem_toFinset.mp hf))
    (List.mem_toFinset.mpr hQ)
  have he : D.heldSet R.used.toFinset m.inside = m.path.bareInternal.toFinset := by
    ext v
    rw [ParentDepth.mem_heldSet,List.mem_toFinset]
    constructor
    · apply D.heldRegion_subset (region := {v | v ∈ m.path.bareInternal})
      · intro w hw
        rw [hEq] at hw
        exact List.mem_toFinset.mp hw
      · intro w hd hn hp'
        rw [← hBareHeld] at hp' ⊢
        exact D.parent_held_of_not_fixed hn hd hp'
    · intro hv
      exact D.held_not_fixed_start (hEq.symm ▸ List.mem_toFinset.mpr hv)
        (fun h => W.fresh _ (hEq.symm ▸ List.mem_toFinset.mpr hv) (List.mem_toFinset.mp h))
  rw [he]
  exact m.path.reusable_bare R hP hQ hp hq K

variable (S : m.path.Side) (hShort : m.slice = PathSlice.short S)

include hShort in
theorem short_inside {v : V} : v ∈ m.inside ↔
    v = m.path.atPos (S.second-1) ∨ v = m.path.atPos S.second := by
  have hlo := S.lower_bound
  rw [m.inside_iff,hShort]
  simp only [PathSlice.short]
  constructor
  · rintro ⟨j,hj,hj',rfl⟩
    have he : j = S.second-1 ∨ j = S.second := by omega
    rcases he with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨_,by omega,by omega,rfl⟩
    · exact ⟨_,by omega,by omega,rfl⟩

include W hShort in
theorem child_fresh {v : V} (hv : D.parent v = m.path.atPos (S.second-1)) :
    v ∉ R.used ∧ v ∈ hull := by
  have hlo := S.lower_bound
  have hf : v ∉ R.used := by
    intro hu
    have h := (W.only (S.second-1) (by rw [hShort]; simp only [PathSlice.short]; omega)
      (by rw [hShort]; simp only [PathSlice.short]; omega) v hv hu).2
    rw [hShort] at h
    simp only [PathSlice.short] at h
    omega
  have hn : v ∉ R.used.toFinset := fun h => hf (List.mem_toFinset.mp h)
  have hd := Nat.pos_of_ne_zero (fun h => hf ((D.eq_root v h).symm ▸ R.root_used))
  have hInside : D.parent v ∈ m.inside := (short_inside S hShort).mpr (.inl hv)
  exact ⟨hf,W.held (ParentDepth.mem_heldSet.mpr (D.parent_held_of_not_fixed hn hd
    (D.held_not_fixed_start hInside (fun h => W.fresh _ hInside (List.mem_toFinset.mp h)))))⟩

include W hShort in
theorem witness_fresh : S.witness ∉ R.used := by
  intro h
  have hlo := S.lower_bound
  exact S.witness_off (W.only S.second (by rw [hShort]; simp only [PathSlice.short]; omega)
    (by rw [hShort]; simp only [PathSlice.short]; omega) _ S.witness_parent h).1

end LocalWindow
end Lax902677Proofs.Compact

end

/-! ## Window Side Region -/

section

/-! The side interval starts with a vertex of negative slope. Its
children are exactly the positive seeds of the remaining forest. -/

namespace Lax902677Proofs.Compact.SidePaths.Place

variable {V : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V} {c : ℕ}
  (R : PartialRows D.parent D.root) (P : Place D.parent c)
  (hUp : ∀ i, P.upper i ∈ R.used)
  (hFree : ∀ i, P.first i ∉ R.used)
  (hOnto : ∀ v, (∃ i, D.parent v = P.first i) → v ∈ P.seedKeys)

theorem seed_parent {v} (hv : v ∈ P.seedKeys) : ∃ i, D.parent v = P.first i := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨i,P.children_parent i j j.isLt⟩

include hUp hFree in
theorem first_outside (i) : P.first i ∉ D.heldRegion R.used.toFinset P.seedKeys.toFinset := by
  intro hv
  rcases D.held_parent_or_start hv with h|h
  · obtain ⟨j,hj⟩ := P.seed_parent (List.mem_toFinset.mp h)
    rw [P.first_parent] at hj
    exact hFree j (hj ▸ hUp i)
  · rw [P.first_parent] at h
    exact D.held_avoids_fixed h (List.mem_toFinset.mpr (hUp i))

include hUp in
theorem no_seed_below_child {v} (hv : D.parent (D.parent v) ∉ R.used) : v ∉ P.seedKeys := by
  intro h
  obtain ⟨i,hi⟩ := P.seed_parent h
  rw [hi,P.first_parent] at hv
  exact hv (hUp i)

include hFree hOnto in
theorem side_region (hSeed : ∀ v ∈ P.seedKeys, v ∉ R.used) (starts : Finset V) (hFirst : ∀ i, P.first i ∈ starts)
    (hStarts : ∀ v ∈ starts, (∃ i, P.first i = v) ∨ v ∈ P.seedKeys)
    (v : V) : v ∈ D.heldSet R.used.toFinset starts ↔ (∃ i, P.first i = v) ∨
      v ∈ D.heldRegion R.used.toFinset P.seedKeys.toFinset := by
  let fixed := R.used.toFinset
  have hd (w) (hw : w ∉ fixed) : 0 < D.depth w :=
    Nat.pos_of_ne_zero fun h => hw (List.mem_toFinset.mpr ((D.eq_root _ h).symm ▸ R.root_used))
  have hf (i) : P.first i ∈ D.heldRegion fixed starts :=
    D.held_not_fixed_start (hFirst i) (fun h => hFree i (List.mem_toFinset.mp h))
  rw [ParentDepth.mem_heldSet]
  constructor
  · intro hv
    refine D.heldRegion_subset (region := {w | (∃ i, P.first i = w) ∨
        w ∈ D.heldRegion fixed P.seedKeys.toFinset}) (fixed := fixed)
        (starts := starts) ?_ ?_ hv
    · intro w hw
      rcases hStarts w hw with hs|hs
      · exact Or.inl hs
      · exact Or.inr (D.held_not_fixed_start (List.mem_toFinset.mpr hs)
          (fun h => hSeed _ hs (List.mem_toFinset.mp h)))
    · intro w hpos hnf hp
      refine Or.inr ?_
      rcases hp with ⟨i,hi⟩|hp
      · exact D.held_not_fixed_start (List.mem_toFinset.mpr (hOnto _ ⟨i,hi.symm⟩)) hnf
      · exact D.parent_held_of_not_fixed hnf hpos hp
  · rintro (⟨i,rfl⟩|hv)
    · exact hf i
    · exact D.heldRegion_subset (region := D.heldRegion fixed starts)
        (fixed := fixed) (starts := P.seedKeys.toFinset) (by
          intro w hw
          obtain ⟨i,hi⟩ := P.seed_parent (List.mem_toFinset.mp hw)
          have hn : w ∉ fixed := fun h => hSeed _ (List.mem_toFinset.mp hw) (List.mem_toFinset.mp h)
          exact D.parent_held_of_not_fixed hn (hd w hn) (hi.symm ▸ hf i))
        (fun _ hd hn hp => D.parent_held_of_not_fixed hn hd hp) hv

end Lax902677Proofs.Compact.SidePaths.Place

end

/-! ## Window Bundle -/

section

/-! A group takes one bare path, or three paths with equal child counts.
In either case its setup job owns exactly its endpoints. -/

namespace Lax902677Proofs.Compact

variable {V I : Type*} [Fintype V] [DecidableEq V] {D : ParentDepth V}
  {parent : V → V} {root : V} {w K : ℕ}

namespace MarkedPath

def freeJob (m : MarkedPath parent) : SetupJob parent root :=
  SetupJob.independentEndpoints [m.upper,m.lower] m.endpoints (by simp [endpoints])

theorem freeJob_installable (m : MarkedPath parent) (base : PartialRows parent root)
    (ambient : Finset V) (reserve : Finset ℤ) (K : ℕ) (C : ℤ) (hC : 0 ≤ C) :
    m.freeJob.Installable base ambient reserve (endpointCost K ambient.card reserve.card C) := by
  apply SetupJob.independentEndpoints_installable
  · simp [m.upper_ne_lower]
  · simp only [List.length_cons,List.length_nil,endpointCost]
    refine le_add_of_nonneg_of_le hC ?_
    have h : (1:ℤ) ≤ ((6+2*K:ℕ):ℤ) := by omega
    exact le_trans (show (((ambient.card+reserve.card+(0+1+1):ℕ):ℤ)) ≤
      ((37+6*(ambient.card+reserve.card)+3*K:ℕ):ℤ) by omega)
      (le_mul_of_one_le_left (by positivity) h)

theorem freeJob_keys (m : MarkedPath parent) :
    (m.freeJob (root := root)).keys = m.endpoints := by
  simp [freeJob,SetupJob.independentEndpoints,endpoints]

theorem freeJob_positive (m : MarkedPath parent) {R : PartialRows parent root}
    (h : m.freeJob.predicate R) : 0 < R.value m.upper ∧ 0 < R.value m.lower :=
  ⟨(h m.upper (by simp)).2,(h m.lower (by simp)).2⟩

end MarkedPath

structure WindowBundle (D : ParentDepth V) (m : Fin w → MarkedPath D.parent) (K : ℕ) where
  job : SetupJob D.parent D.root
  keys : ∀ v, v ∈ job.keys ↔ ∃ a, v ∈ (m a).endpoints
  guard : job.guard = job.keys
  temp : job.temporary = job.keys
  install : ∀ (base : PartialRows D.parent D.root) (ambient : Finset V) (reserve : Finset ℤ)
    (C : ℤ), 0 ≤ C → job.Installable base ambient reserve (endpointCost K ambient.card reserve.card C)
  closing : ∀ {T : SimpleGraph V} (O : RootedOrientation T D.root),
    (∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v) →
    ∀ (R : PartialRows D.parent D.root) (hull : Fin w → Finset V),
    Pairwise (fun i j => Disjoint (hull i) (hull j)) → (∀ i, (hull i).card ≤ K) →
    (∀ i, LocalWindow D R (m i) (hull i)) → job.predicate R →
    ReusableClosing R (D.heldSet R.used.toFinset (Finset.univ.biUnion (fun a => (m a).inside)))
      (Finset.univ.image (fun a => (m a).lower)) (windowWidth K)

namespace WindowBundle

def bare (m : Fin 1 → MarkedPath D.parent) (K : ℕ) (hLong : (m 0).slice = PathSlice.long)
    (B : (m 0).path.Bare) : WindowBundle D m K where
  job := (m 0).freeJob
  keys := by
    intro v
    rw [MarkedPath.freeJob_keys]
    exact ⟨fun h => ⟨0,h⟩,by rintro ⟨i,hi⟩; rwa [Subsingleton.elim i 0] at hi⟩
  guard := (m 0).freeJob_keys.symm
  temp := rfl
  install := fun base s r C => (m 0).freeJob_installable base s r K C
  closing := by
    intro T O hA R hull hDis hCard hLocal hJob
    obtain ⟨hp,hq⟩ := (m 0).freeJob_positive hJob
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide,Finset.singleton_biUnion,
      Finset.image_singleton]
    exact (hLocal 0).bare hLong B hp.ne' hq.ne' K

end WindowBundle
end Lax902677Proofs.Compact

end

/-! ## Window Side Bundle -/

section

/-! Use actual children of the first vertex, with the next path vertex
ordered last. The side child at the second vertex guarantees that there
is a nonempty forest after seeding. -/

namespace Lax902677Proofs.Compact.WindowBundle

open PathPlace.Side

variable {V : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V} {c K : ℕ}

set_option maxHeartbeats 1800000 in
noncomputable def side (m : Fin 3 → MarkedPath D.parent)
    (hDis : Pairwise (fun a b => Disjoint (m a).path.windowSites (m b).path.windowSites))
    (S : ∀ a, (m a).path.Side) (hs : ∀ a, (m a).slice = PathSlice.short (S a))
    (hC : ∀ a, (S a).childPool.card = c) (hcK : c ≤ K) : WindowBundle D m K := by
  let path := fun a => (m a).path
  let P := triple path S hC
  have hc : 0 < c := hC 0 ▸ (S 0).childPool_pos
  have hu (a) : P.upper a = (m a).upper := by rw [MarkedPath.upper,hs]; rfl
  have hl (a) : P.lower a = (m a).lower := by rw [MarkedPath.lower,hs]; rfl
  have hU : Function.Injective P.upper := by
    intro i j he
    rw [hu,hu] at he
    by_contra h
    exact Finset.disjoint_left.mp (MarkedPath.cross hDis h)
      (m i).upper_mem (he.symm ▸ (m j).upper_mem)
  have hL : Function.Injective P.lower := by
    intro i j he
    rw [hl,hl] at he
    exact MarkedPath.lower_injective hDis he
  have he : P.endpointsKeys.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_ofFn_ofInjective hU,List.nodup_ofFn_ofInjective hL,?_⟩
    intro x hx y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    rw [hu,hl]
    exact MarkedPath.upper_ne_any_lower hDis i j
  refine ⟨P.endpointJob P.endpointsKeys.toFinset (Finset.Subset.refl _),?_,rfl,rfl,?_,?_⟩
  · intro v
    change v ∈ P.endpointsKeys.toFinset ↔ _
    simp only [List.mem_toFinset,SidePaths.Place.endpointsKeys,List.mem_append,List.mem_ofFn,hu,hl,
      MarkedPath.endpoints,Finset.mem_insert,Finset.mem_singleton]
    aesop
  · intro base ambient reserve C hPos
    apply P.endpointJob_installable base _ _ hc he
    unfold endpointCost
    apply le_add_of_nonneg_of_le hPos
    exact mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
  intro T O hA R hull hD hCard hW hJob
  obtain ⟨a,b,hUp,hLow,hOff⟩ := hJob
  let starts := Finset.univ.biUnion (fun i => (m i).inside)
  let keys := D.heldSet R.used.toFinset starts
  have hRestore : Finset.univ.image (fun a => (m a).lower) = P.lowerVertices.toFinset := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset,
      SidePaths.Place.lowerVertices,List.mem_ofFn,hl]
  rw [hRestore]
  have hf (i) : P.first i ∈ (m i).inside :=
    (LocalWindow.short_inside (S i) (hs i)).mpr (.inl rfl)
  have hFree (i) : P.first i ∉ R.used := (hW i).fresh _ (hf i)
  have hSeed (v) (hv : v ∈ P.seedKeys) : v ∉ R.used := by
    obtain ⟨i,hi⟩ := P.seed_parent hv
    exact ((hW i).child_fresh (S i) (hs i) hi).1
  have hOnto (v) (hv : ∃ i, D.parent v = P.first i) : v ∈ P.seedKeys := by
    obtain ⟨i,hi⟩ := hv
    obtain ⟨j,hj⟩ := triple_children_onto path S hC i hi
    exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),hj⟩
  have hNot (i) : D.parent (P.first i) ≠ P.first i := by
    rw [P.first_parent]
    exact fun e => hFree i (e ▸ (hUp i).1)
  have hn := triple_keys_nodup path S hC hNot hull hD (fun i => (hW i).in_hull (hf i))
    (fun i j hj => ((hW i).child_fresh (S i) (hs i) (P.children_parent i j hj)).2)
  have hUpper (i) := (hUp i).1
  have hExtra : ∃ v, v ∈ D.heldRegion R.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys := by
    apply triple_forest_nonempty path S hC D rfl R.used.toFinset (List.mem_toFinset.mpr R.root_used) 0
    · exact fun h => (hW 0).witness_fresh (S 0) (hs 0) (List.mem_toFinset.mp h)
    · exact fun h => (hW 0).fresh _ ((LocalWindow.short_inside (S 0) (hs 0)).mpr (.inr rfl))
        (List.mem_toFinset.mp h)
    · apply SidePaths.Place.no_seed_below_child R P hUpper
      rw [(S 0).witness_parent,(S 0).segment.2.1]
      exact hFree 0
  refine P.reusable_side R O D rfl hA hc a b hUp hLow hOff (List.nodup_ofFn_ofInjective hL)
    hn hSeed (P.first_outside R hUpper hFree) hExtra keys ?_ K hcK ?_
  · apply P.side_region R hFree hOnto hSeed starts
    · exact fun i => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf i⟩
    · intro v hv
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
      rcases (LocalWindow.short_inside (S i) (hs i)).mp hi with h|h
      · exact .inl ⟨i,h.symm⟩
      · exact .inr (hOnto _ ⟨i,h.symm ▸ (S i).segment.2.1⟩)
  · have hSub : keys ⊆ Finset.univ.biUnion hull := by
      intro v hv
      obtain ⟨i,hi,hh⟩ := (D.heldRegion_biUnion _ _ _).mp (ParentDepth.mem_heldSet.mp hv)
      exact Finset.mem_biUnion.mpr ⟨i,hi,(hW i).held (ParentDepth.mem_heldSet.mpr hh)⟩
    exact (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hCard i)).trans (by simp)))

end Lax902677Proofs.Compact.WindowBundle

end

/-! ## Window Schedule -/

section

/-! The independent endpoints of repairs and the saved path may be
scheduled alongside all the closing groups. -/

namespace Lax902677Proofs.Compact

abbrev WindowSingles (n saved : ℕ) := (Fin n × Fin 2) ⊕ Fin saved
abbrev WindowIndex (n saved : ℕ) (J : Type*) (w : ℕ) := WindowSingles n saved ⊕ (J × Fin w)

namespace WindowIndex

variable {V J : Type*} [DecidableEq V] [Fintype V] [Fintype J]
  {D : ParentDepth V} {n s w K : ℕ}

def repairs : (Fin n × Fin 2) ↪ WindowIndex n s J w :=
  ⟨fun i => Sum.inl (.inl i),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩

noncomputable def hold : Finset (WindowIndex n s J w) := by
  classical
  exact Finset.univ.filter (· ∉ Set.range repairs)

theorem mem_hold (i : WindowIndex n s J w) : i ∈ hold ↔ i ∉ Set.range repairs := by
  classical
  simp [hold]

@[simp] theorem saved_mem (i : Fin s) : Sum.inl (.inr i) ∈ hold (n := n) (J := J) (w := w) := by
  rw [mem_hold]
  rintro ⟨a,h⟩
  cases h

@[simp] theorem closing_mem (j : J) (a : Fin w) :
    Sum.inr (j,a) ∈ hold (n := n) (s := s) := by
  rw [mem_hold]
  rintro ⟨b,h⟩
  cases h

theorem hold_iff {f : WindowIndex n s J w → Prop} :
    (∃ i ∈ hold, f i) ↔ (∃ a, f (.inl (.inr a))) ∨ ∃ j a, f (.inr (j,a)) := by
  constructor
  · rintro ⟨(i|⟨j,a⟩),h,hf⟩
    · rcases i with i|i
      · exact ((mem_hold _).mp h ⟨i,rfl⟩).elim
      · exact .inl ⟨i,hf⟩
    · exact .inr ⟨j,a,hf⟩
  · rintro (⟨i,hf⟩|⟨j,a,hf⟩)
    · exact ⟨_,saved_mem i,hf⟩
    · exact ⟨_,closing_mem j a,hf⟩

def owner : WindowIndex n s J w → WindowSingles n s ⊕ J := Sum.map id Prod.fst

set_option maxHeartbeats 800000 in
theorem jobs (m : WindowIndex n s J w → MarkedPath D.parent)
    (B : ∀ j, WindowBundle D (fun a => m (.inr (j,a))) K)
    (hDis : Pairwise (fun i j => Disjoint (m i).path.windowSites (m j).path.windowSites))
    (base : PartialRows D.parent D.root) (ambient : Finset V) (reserve : Finset ℤ)
    (C : ℤ) (hC : 0 ≤ C) :
    ∃ L : List (SetupJob D.parent D.root),
      L.Pairwise (fun A B => Disjoint A.keys B.guard) ∧
      (∀ v, (∃ job ∈ L, v ∈ job.keys) ↔ ∃ i, v ∈ (m i).endpoints) ∧
      (∀ job ∈ L, job.guard = job.keys ∧ job.temporary = job.keys) ∧
      (∀ job ∈ L, job.Installable base ambient reserve (endpointCost K ambient.card reserve.card C)) ∧
      ∀ R, (∀ job ∈ L, job.predicate R) →
        (∀ a : Fin s, 0 < R.value (m (.inl (.inr a))).upper ∧ 0 < R.value (m (.inl (.inr a))).lower) ∧
        ∀ j, (B j).job.predicate R := by
  classical
  let job : WindowSingles n s ⊕ J → SetupJob D.parent D.root :=
    Sum.elim (fun i => (m (.inl i)).freeJob) (fun j => (B j).job)
  let L := (Finset.univ : Finset (WindowSingles n s ⊕ J)).toList.map job
  have hL (j) : job j ∈ L := List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _))
  have hG (j) : (job j).guard = (job j).keys ∧ (job j).temporary = (job j).keys := by
    rcases j with i|j
    · exact ⟨(m _).freeJob_keys.symm,rfl⟩
    · exact ⟨(B j).guard,(B j).temp⟩
  have hK (j) (v) : v ∈ (job j).keys ↔ ∃ i, owner i = j ∧ v ∈ (m i).endpoints := by
    rcases j with i|j
    · change v ∈ ((m (.inl i)).freeJob (root := D.root)).keys ↔ _
      rw [MarkedPath.freeJob_keys]
      constructor
      · exact fun hv => ⟨.inl i,rfl,hv⟩
      · rintro ⟨(a|a),he,hv⟩
        · have e : a = i := Sum.inl.inj he
          exact e ▸ hv
        · cases he
    · rw [show job (.inr j) = (B j).job from rfl,(B j).keys]
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨.inr (j,a),rfl,ha⟩
      · rintro ⟨(a|⟨b,a⟩),he,hv⟩
        · cases he
        · have e : b = j := Sum.inr.inj he
          subst b
          exact ⟨a,hv⟩
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · rw [List.pairwise_map]
    apply (Finset.univ : Finset (WindowSingles n s ⊕ J)).nodup_toList.imp
    intro a b h
    apply Finset.disjoint_left.mpr
    intro v ha hb
    rw [(hG b).1] at hb
    obtain ⟨i,hi,hv⟩ := (hK a v).mp ha
    obtain ⟨j,hj,hu⟩ := (hK b v).mp hb
    have hn : i ≠ j := fun e => h (hi.symm.trans ((congrArg owner e).trans hj))
    exact Finset.disjoint_left.mp (MarkedPath.cross hDis hn)
      (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hu)
  · intro v
    constructor
    · rintro ⟨x,hx,hv⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,_,hi⟩ := (hK _ _).mp hv
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,hL (owner i),(hK _ _).mpr ⟨i,rfl,hi⟩⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact hG _
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rcases i with i|j
    · exact (m (.inl i)).freeJob_installable base ambient reserve K C hC
    · exact (B j).install base ambient reserve C hC
  · intro R hR
    exact ⟨fun a => (m _).freeJob_positive (hR _ (hL (.inl (.inr a)))),
      fun j => hR _ (hL (.inr j))⟩

end WindowIndex
end Lax902677Proofs.Compact

end

/-! ## Window Site -/

section

/-! An internal position has a unique child in the trunk. A held
descendant either follows that child or stays in the same side forest. -/

namespace Lax902677Proofs.Compact

variable {V I J : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V}
  {trunk fixed : Finset V} {hg : D.root ∈ trunk} {R : PartialRows D.parent D.root}

structure WindowSite (D : ParentDepth V) {trunk : Finset V} (hg : D.root ∈ trunk)
    (path : PathPlace D.parent) : Prop where
  inside : path.windowSites ⊆ trunk
  child : ∀ j, j+1 < 25 → ∀ v, D.parent v = path.atPos j →
    v ∈ D.sideHull hg path.windowSites
  unique : ∀ j, j+1 < 25 → ∀ v ∈ trunk, D.parent v = path.atPos j → v = path.atPos (j+1)

namespace WindowSite

variable {m : MarkedPath D.parent} (X : WindowSite D hg m.path)

include X in
theorem ready (hClosed : ∀ v ∈ trunk, 0 < D.depth v → D.parent v ∈ trunk)
    (hUpper : m.upper ∈ R.used) (hLower : m.lower ∈ R.used)
    (hFresh : ∀ v ∈ m.inside, v ∉ R.used)
    (hDom : ∀ v ∈ R.used, v ∈ D.sideHull hg m.path.windowSites → v ∈ trunk) :
    LocalWindow D R m (D.sideHull hg m.path.windowSites) := by
  have hb := m.slice.bound
  refine ⟨hUpper,hLower,hFresh,?_,?_⟩
  · intro j hj hk v hp hu
    have he := X.unique j (by omega) v (hDom v hu (X.child j (by omega) v hp)) hp
    refine ⟨he,?_⟩
    by_contra hn
    exact hFresh v (m.inside_iff.mpr ⟨j+1,by omega,by omega,he.symm⟩) hu
  · have hs : m.inside ⊆ D.sideHull hg m.inside := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [D.anchor_fixed hg (X.inside (m.span_subset (m.inside_subset hv)))]
        exact hv⟩
    have hStop (v) (hv : v ∈ trunk) (hp : D.parent v ∈ m.inside) (hn : v ∉ m.inside) :
        v ∈ R.used.toFinset := by
      obtain ⟨j,hj,hk,he⟩ := m.inside_iff.mp hp
      have eq := X.unique j (by omega) v hv he.symm
      have h : j+1 = m.slice.last := by
        by_contra hh
        exact hn (m.inside_iff.mpr ⟨j+1,by omega,by omega,eq.symm⟩)
      rw [eq,h]
      exact List.mem_toFinset.mpr hLower
    intro v hv
    have h : v ∈ D.sideHull hg m.inside :=
      D.held_inside_sideHull hg hClosed hs hStop (ParentDepth.mem_heldSet.mp hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,m.span_subset
      (m.inside_subset (Finset.mem_filter.mp h).2)⟩

end WindowSite

namespace TrunkPartition

variable {m : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}
  (T : TrunkPartition D fixed trunk m gap)

include T in
theorem local_of_cover (hg : D.root ∈ trunk) (hClosed : ∀ v ∈ trunk, 0 < D.depth v → D.parent v ∈ trunk)
    (hold : Finset I)
    (hCover : ∀ v ∈ trunk, v ∈ R.used ∨ ∃ a ∈ hold, v ∈ (m a).inside)
    (hFresh : ∀ a ∈ hold, ∀ v ∈ (m a).inside, v ∉ R.used)
    (i : I) (hi : i ∈ hold) (site : WindowSite D hg (m i).path)
    (hDom : ∀ v ∈ R.used, v ∈ D.sideHull hg (m i).path.windowSites → v ∈ trunk) :
    LocalWindow D R (m i) (D.sideHull hg (m i).path.windowSites) := by
  have he (v) (hv : v ∈ (m i).endpoints) : v ∈ R.used := by
    have hm : v ∈ (m i).span := Finset.mem_union_left _ hv
    rcases hCover _ (T.spanTrunk i hm) with h|⟨j,_,hj⟩
    · exact h
    by_cases hij : i = j
    · subst j
      exact (Finset.disjoint_left.mp (m i).inside_away hj hv).elim
    exact (Finset.disjoint_left.mp (MarkedPath.cross T.windows hij) hm ((m j).inside_subset hj)).elim
  exact site.ready hClosed (he _ (by simp [MarkedPath.endpoints]))
    (he _ (by simp [MarkedPath.endpoints])) (hFresh i hi) hDom

end TrunkPartition
end Lax902677Proofs.Compact

end
