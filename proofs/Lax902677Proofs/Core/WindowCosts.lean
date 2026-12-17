import Lax902677Proofs.Core.BranchFromLayer
import Lax902677Proofs.Core.BranchStart
import Lax902677Proofs.Core.HeldAllocation
import Lax902677Proofs.Core.MarkedPaths
import Lax902677Proofs.Core.PlaceSchedule
import Lax902677Proofs.Core.WindowSite

/-! ## Atlas Partition -/

section

/-! The concrete skeleton windows, lifted to the original tree, give
the marked path and gap partition used in the row construction. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core} (A : RunAtlas (P.restrict core hRoot hClosed) D H)

private theorem val_mem_image {s : Finset core} {v : core} :
    v.val ∈ s.image Subtype.val ↔ v ∈ s :=
  by
    constructor
    · intro h
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
      exact (Subtype.ext he : w = v) ▸ hw
    · exact Finset.mem_image_of_mem _

set_option maxHeartbeats 900000 in
theorem atlas_partition (hH : H ⊆ D) :
    TrunkPartition P (((P.restrict core hRoot hClosed).fixedShort A.split).image Subtype.val)
      (D.image Subtype.val) (P.atlasMark hRoot hClosed A) (P.originalGap hRoot hClosed A) := by
  let Q := P.restrict core hRoot hClosed
  let mark := P.atlasMark hRoot hClosed A
  have hUpper (s : A.selected) : (A.upper s.val).val = (mark s).upper :=
    P.atlas_upper hRoot hClosed A s
  have hLower (s : A.selected) : (A.lower s.val).val = (mark s).lower :=
    P.atlas_lower hRoot hClosed A s
  have hWindow (s : A.selected) : (mark s).path.windowSites = P.fullWindow hRoot hClosed s.val :=
    P.windowSites_eq_fullWindow hRoot hClosed A.split (A.valid s.property)
  refine ⟨?_,?_,?_,P.originalGap_disjoint hRoot hClosed A,P.originalGap_inj hRoot hClosed A,
    ?_,?_,?_,?_⟩
  · intro s t h
    change Disjoint (mark s).path.windowSites (mark t).path.windowSites
    rw [hWindow,hWindow]
    exact P.fullWindow_pairwise hRoot hClosed A.split A.closed
      (A.valid s.property) (A.valid t.property) (fun he => h (Subtype.ext he))
  · intro s
    rw [P.atlasMark_span]
    apply Finset.disjoint_left.mpr
    intro v hv hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp (Q.fixedShort_disjoint_places A.split A.closed (A.valid s.property))
      (val_mem_image.mp hf) (A.marked_subset _ hx)
  · intro s
    apply (mark s).span_subset.trans
    rw [hWindow]
    exact P.fullWindow_subset_trunk hRoot hClosed A.split A.closed (A.valid s.property)
  · intro j
    rcases A.gap_top j with h|⟨s,hs,he⟩
    · exact .inl (Finset.mem_image_of_mem Subtype.val h)
    · exact .inr ⟨⟨s,hs⟩,(hLower ⟨s,hs⟩).symm.trans (congrArg Subtype.val he)⟩
  · intro v
    have hB (x : core) : (∃ j, (P.originalGap hRoot hClosed A j).bottom = x.val) ↔
        x ∈ A.longEnds ∨ ∃ s ∈ A.selected, A.upper s = x := by
      rw [← A.gap_bottom_iff x]
      exact exists_congr (fun _ => Subtype.val_injective.eq_iff)
    constructor
    · rintro ⟨j,rfl⟩
      let x := (A.gap j).bottom
      rcases (hB x).mp ⟨j,rfl⟩ with h|⟨s,hs,he⟩
      · obtain ⟨hf,hn,hp⟩ := (A.fixed_boundary hH _).mp h
        refine .inl ⟨Finset.mem_image_of_mem Subtype.val hf,fun he => hn (Subtype.ext he),?_⟩
        exact fun he => hp ((val_mem_image (v := Q.parent x)).mp he)
      · exact .inr ⟨⟨s,hs⟩,(hUpper ⟨s,hs⟩).symm.trans (congrArg Subtype.val he)⟩
    · rintro (⟨hf,hn,hp⟩|⟨s,rfl⟩)
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
        exact (hB x).mpr (.inl ((A.fixed_boundary hH _).mpr
          ⟨hx,fun he => hn (congrArg Subtype.val he),fun h => hp (Finset.mem_image_of_mem Subtype.val h)⟩))
      · change ∃ j, (P.originalGap hRoot hClosed A j).bottom = (mark s).upper
        rw [← hUpper]
        exact (hB _).mpr (.inr ⟨s.val,s.property,rfl⟩)
  · intro j v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨hD,hf,hm⟩ := A.gap_inside j hx
    refine ⟨Finset.mem_image_of_mem Subtype.val hD,fun h => hf (val_mem_image.mp h),?_⟩
    intro s
    rw [P.atlasMark_span]
    exact fun h => hm _ s.property (val_mem_image.mp h)
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    rcases A.covers hx with h|⟨s,hs,h⟩|⟨j,h⟩
    · exact .inl (Finset.mem_image_of_mem Subtype.val h)
    · refine Or.inr (Or.inl ⟨⟨s,hs⟩,?_⟩)
      rw [P.atlasMark_span]
      exact Finset.mem_image_of_mem Subtype.val h
    · exact Or.inr (Or.inr ⟨j,List.mem_map_of_mem h⟩)

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Window Atlas -/

section

/-! Index the run atlas by the chosen marking plan. Intervals omitted
from the plan become part of the intervening gaps. -/

namespace Lax902677Proofs.Compact

variable {V I J U : Type*} [DecidableEq V] {D : ParentDepth V}
  {fixed trunk : Finset V} {m : I → MarkedPath D.parent} {gap : J → TrunkGap D.parent}

theorem TrunkPartition.relabel (T : TrunkPartition D fixed trunk m gap)
    (f : U → I) (hf : Function.Bijective f) (p : U → MarkedPath D.parent)
    (he : ∀ i, m (f i) = p i) : TrunkPartition D fixed trunk p gap := by
  have hp : p = m ∘ f := funext (fun i => (he i).symm)
  subst p
  refine ⟨fun {_ _} h => T.windows (hf.1.ne h),fun i => T.spanFixed _,fun i => T.spanTrunk _,
    T.gapDisjoint,T.unique,?_,?_,?_,?_⟩
  · intro j
    rcases T.top j with h|⟨i,hi⟩
    · exact .inl h
    obtain ⟨u,rfl⟩ := hf.2 i
    exact .inr ⟨u,hi⟩
  · intro v
    rw [T.bottom]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨u,rfl⟩ := hf.2 i
      exact ⟨u,hi⟩
    · rintro ⟨u,hu⟩
      exact ⟨f u,hu⟩
  · intro j v hv
    obtain ⟨a,b,c⟩ := T.middle j v hv
    exact ⟨a,b,fun i => c _⟩
  · intro v hv
    rcases T.cover v hv with h|⟨i,hi⟩|h
    · exact .inl h
    · obtain ⟨u,rfl⟩ := hf.2 i
      exact .inr (.inl ⟨u,hi⟩)
    · exact .inr (.inr h)

namespace ParentDepth

variable {W : Type} [DecidableEq W] [Fintype W] (P : ParentDepth W)
  {core : Set W} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core) {main H : Finset core}
  (hs : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices main H)
  (hD : ∀ v ∈ main, 0 < (P.restrict core hRoot hClosed).depth v →
    (P.restrict core hRoot hClosed).parent v ∈ main)

include hD in
set_option maxHeartbeats 800000 in
theorem partition_plan [Fintype I] (hH : H ⊆ main) {sites : Finset (core × ℕ)}
    (hSub : sites ⊆ (P.restrict core hRoot hClosed).pathPlaces hs)
    (e : I ↪ sites) (cut : I → PathSlice) :
    ∃ (G : Type) (_ : Fintype G) (gap : G → TrunkGap P.parent),
      TrunkPartition P (((P.restrict core hRoot hClosed).fixedShort hs).image Subtype.val)
        (main.image Subtype.val)
        (fun i => ⟨P.fullPathPlace hRoot hClosed hs (hSub (e i).property),cut i⟩) gap := by
  classical
  let Q := P.restrict core hRoot hClosed
  let f := fun i => (e i).val
  have hInj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let slice := fun u => if h : ∃ i, f i = u then cut h.choose else PathSlice.long
  have hSlice (i) : slice (f i) = cut i := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    dsimp only [slice]
    rw [dif_pos h,hInj h.choose_spec]
  let A : Q.RunAtlas main H := ⟨hs,hD,Finset.univ.image f,by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact hSub (e i).property,slice⟩
  let g : I → A.selected := fun i => ⟨f i,Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hb : Function.Bijective g := by
    refine ⟨fun i j h => hInj (congrArg (fun t : A.selected => t.val) h),?_⟩
    intro a
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp a.property
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨A.GapIndex,inferInstance,P.originalGap hRoot hClosed A,
    (P.atlas_partition hRoot hClosed A hH).relabel g hb _ ?_⟩
  intro i
  rw [← hSlice i]
  rfl

include hD in
theorem plan_site (hD₀ : (P.restrict core hRoot hClosed).root ∈ main)
    (hRootPar : P.parent P.root = P.root) {s : core × ℕ}
    (h : s ∈ (P.restrict core hRoot hClosed).pathPlaces hs) :
    WindowSite P (trunk := main.image Subtype.val) (Finset.mem_image_of_mem Subtype.val hD₀)
      (P.fullPathPlace hRoot hClosed hs h) := by
  refine ⟨?_,?_,?_⟩
  · rw [P.windowSites_eq_fullWindow]
    exact P.fullWindow_subset_trunk hRoot hClosed hs hD h
  · intro j hj v hv
    rw [P.windowSites_eq_fullWindow]
    exact P.fullPath_children_in_hull hRoot hClosed hs hD₀ hD h hj hRootPar hv
  · intro j hj v hv hp
    exact P.fullPath_unique_trunk_child hRoot hClosed hs hD h hj hv (by
      rintro rfl
      rw [hRootPar] at hp
      exact P.fullPath_ne_root hRoot hClosed hs h j hp.symm) hp

end ParentDepth
end Lax902677Proofs.Compact

end

/-! ## Window Allocation -/

section

/-! The untouched intervals have disjoint held forests. The temporary
edges belonging to the saved path survive all closing groups. -/

namespace Lax902677Proofs.Compact.WindowIndex

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {T : SimpleGraph V} {D : ParentDepth V} {n s w K : ℕ}

noncomputable def savedSet (P : PartialRows D.parent D.root)
    (m : WindowIndex n s J w → MarkedPath D.parent) : Finset V :=
  Finset.univ.biUnion fun a : Fin s => D.heldSet P.used.toFinset (m (.inl (.inr a))).inside

def boundary (m : WindowIndex n s J w → MarkedPath D.parent) : Finset V :=
  Finset.univ.image (fun a : Fin s => (m (.inl (.inr a))).lower)

set_option maxHeartbeats 1300000 in
theorem allocation (O : RootedOrientation T D.root)
    (hA : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (target trunk : Finset V)
    (m : WindowIndex n s (J × Fin 3) w → MarkedPath D.parent)
    (B : ∀ j, WindowBundle D (fun a => m (.inr (j,a))) K)
    (hPred : ∀ j, (B j).job.predicate P)
    (hDis : Pairwise (fun i j => Disjoint (m i).path.windowSites (m j).path.windowSites))
    (hull : WindowIndex n s (J × Fin 3) w → Finset V)
    (hPair : Pairwise (fun i j => Disjoint (hull i) (hull j)))
    (hSize : ∀ i, (hull i).card ≤ K) (hIn : ∀ i, hull i ⊆ target)
    (hLocal : ∀ i ∈ hold, LocalWindow D P (m i) (hull i))
    (hTmp : P.temporary = hold.image (fun i => (m i).lower))
    (hCover : ∀ v ∈ trunk, v ∈ P.used ∨ ∃ i ∈ hold, v ∈ (m i).inside) :
    ∃ R : HeldAllocation J D P target (savedSet P m) (boundary m) (windowWidth K),
      ∀ v ∈ trunk, v ∉ D.heldRegion P.used.toFinset R.starts → v ∈ P.used := by
  classical
  let starts := hold.biUnion (fun i => (m i).inside)
  let keys (j) := D.heldSet P.used.toFinset (Finset.univ.biUnion (fun a => (m (.inr (j,a))).inside))
  let restore (j) := Finset.univ.image (fun a => (m (.inr (j,a))).lower)
  let held (i) := D.heldSet P.used.toFinset (m i).inside
  have hk (j v) : v ∈ keys j ↔ ∃ a, v ∈ held (.inr (j,a)) := by
    simp only [keys,held,ParentDepth.mem_heldSet,D.heldRegion_biUnion,Finset.mem_univ,true_and]
  have hs (v) : v ∈ savedSet P m ↔ ∃ a : Fin s, v ∈ held (.inl (.inr a)) := by
    simp only [savedSet,held,Finset.mem_biUnion,Finset.mem_univ,true_and]
  have hl (j v) : v ∈ restore j ↔ ∃ a, (m (.inr (j,a))).lower = v := by
    simp [restore]
  have hReady (j) : ReusableClosing P (keys j) (restore j) (windowWidth K) :=
    (B j).closing O hA P (fun a => hull (.inr (j,a)))
      (fun {i k} h => hPair (fun he => h (congrArg Prod.snd (Sum.inr.inj he))))
      (fun _ => hSize _) (fun a => hLocal _ (closing_mem j a)) (hPred j)
  have hSub (i) (hi : i ∈ hold) : held i ⊆ hull i := (hLocal i hi).held
  have hSep {i j} (hi : i ∈ hold) (hj : j ∈ hold) (h : i ≠ j) : Disjoint (held i) (held j) :=
    Disjoint.mono (hSub _ hi) (hSub _ hj) (hPair h)
  have hTemp (v) : v ∈ P.temporary ↔ v ∈ boundary m ∨ ∃ j, v ∈ restore j := by
    rw [hTmp,Finset.mem_image,hold_iff]
    simp only [boundary,Finset.mem_image,Finset.mem_univ,true_and,hl]
  have hAway (v) (hv : v ∈ boundary m) (j) (hj : v ∈ restore j) : False := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb⟩ := (hl j _).mp hj
    cases MarkedPath.lower_injective hDis hb
  refine ⟨⟨starts,keys,restore,hReady,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro i j h
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,ha⟩ := (hk _ _).mp hi
    obtain ⟨b,hb⟩ := (hk _ _).mp hj
    exact Finset.disjoint_left.mp (hSep (closing_mem i a) (closing_mem j b)
      (fun he => h (congrArg Prod.fst (Sum.inr.inj he)))) ha hb
  · intro i j h
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,rfl⟩ := (hl _ _).mp hi
    obtain ⟨b,hb⟩ := (hl _ _).mp hj
    exact h (congrArg Prod.fst (Sum.inr.inj (MarkedPath.lower_injective hDis hb.symm)))
  · intro j v hv
    obtain ⟨a,ha⟩ := (hk _ _).mp hv
    exact hIn _ (hSub _ (closing_mem j a) ha)
  · intro v hv
    obtain ⟨a,ha⟩ := (hs _).mp hv
    exact hIn _ (hSub _ (saved_mem a) ha)
  · intro j
    apply Finset.disjoint_left.mpr
    intro v hv hj
    obtain ⟨a,ha⟩ := (hs _).mp hv
    obtain ⟨b,hb⟩ := (hk _ _).mp hj
    exact Finset.disjoint_left.mp (hSep (saved_mem a) (closing_mem j b) (by simp)) ha hb
  · intro v
    rw [D.heldRegion_biUnion,hold_iff,hs]
    simp only [hk,held,ParentDepth.mem_heldSet]
  · exact fun j v hv => (hTemp v).mpr (.inr ⟨j,hv⟩)
  · intro v
    refine ⟨fun hv => ⟨(hTemp v).mpr (.inl hv),fun ⟨j,hj⟩ => hAway _ hv _ hj⟩,
      fun h => ((hTemp v).mp h.1).resolve_right h.2⟩
  · intro v hv hn
    rcases hCover v hv with h|⟨i,hi,hv⟩
    · exact h
    exact (hn (D.held_not_fixed_start (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)
      (fun h => (hLocal i hi).fresh _ hv (List.mem_toFinset.mp h)))).elim

end Lax902677Proofs.Compact.WindowIndex

end

/-! ## Window Choice -/

section

/-! From the unassigned windows take one sufficiently large class. A
bare path has class zero. Otherwise the class counts all children of
the first internal vertex of a selected short passage. -/

namespace Lax902677Proofs.Compact

variable {V A J : Type*} [Fintype V] [DecidableEq V] [DecidableEq A] [Fintype J]
  {D : ParentDepth V} {trunk : Finset V} {hg : D.root ∈ trunk} {sites : Finset A} {n s K : ℕ}

def PathPlace.Kind {parent : V → V} (P : PathPlace parent) (c : ℕ) : Prop :=
  (c = 0 ∧ Nonempty P.Bare) ∨ ∃ S : P.Side, S.childPool.card = c

theorem WindowSite.kind {P : PathPlace D.parent} (X : WindowSite D hg P)
    (h : (D.sideHull hg P.windowSites).card ≤ K) : ∃ c : Fin (K+1), P.Kind c.val := by
  rcases P.bare_or_side with B|hS
  · exact ⟨0,.inl ⟨rfl,B⟩⟩
  let S := Classical.choice hS
  have hSub : S.childPool ⊆ D.sideHull hg P.windowSites := by
    intro v hv
    exact X.child (S.second-1) (by have := S.upper_bound; omega) v (Finset.mem_filter.mp hv).2
  exact ⟨⟨S.childPool.card,Nat.lt_succ_of_le ((Finset.card_le_card hSub).trans h)⟩,.inr ⟨S,rfl⟩⟩

namespace ReservedPlaces

variable (R : ReservedPlaces sites n s)

def freeSite (a : R.remaining) : sites := ⟨a.val,((R.remaining_spec a.val).mp a.property).choose⟩

theorem freeSite_injective : Function.Injective R.freeSite := fun _ _ he =>
  Subtype.ext (congrArg (fun t : sites => t.val) he)

def combined {U : Type*} (e : U ↪ R.remaining) : (WindowSingles n s ⊕ U) ↪ sites := by
  let g : WindowSingles n s → sites := Sum.elim R.repairs R.last
  have hfree (a) : R.freeSite a ∉ Set.range R.repairs ∧ R.freeSite a ∉ Set.range R.last :=
    ((R.remaining_spec a.val).mp a.property).choose_spec
  have hDis (i a) : g i ≠ R.freeSite (e a) := by
    rcases i with i|i
    · exact fun h => (hfree _).1 ⟨i,h⟩
    · exact fun h => (hfree _).2 ⟨i,h⟩
  have hg : Function.Injective g := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (R.repairs.injective h)
    · exact (Set.disjoint_left.mp R.repairs_disjoint_last ⟨i,rfl⟩ ⟨j,h.symm⟩).elim
    · exact (Set.disjoint_left.mp R.repairs_disjoint_last ⟨j,rfl⟩ ⟨i,h⟩).elim
    · exact congrArg Sum.inr (R.last.injective h)
  refine ⟨Sum.elim g (R.freeSite ∘ e),?_⟩
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hg h)
  · exact (hDis _ _ h).elim
  · exact (hDis _ _ h.symm).elim
  · exact congrArg Sum.inr (e.injective (R.freeSite_injective h))

theorem same_class (path : sites → PathPlace D.parent)
    (hKind : ∀ a, ∃ c : Fin (K+1), (path a).Kind c.val)
    (hSize : (K+1)*(Fintype.card J*3) ≤ R.remaining.card) :
    ∃ c : Fin (K+1), ∃ e : J × Fin 3 ↪ R.remaining,
      ∀ b, (path (R.freeSite (e b))).Kind c.val := by
  classical
  choose key hk using hKind
  let f (a : R.remaining) := key (R.freeSite a)
  let part (c) := Finset.univ.filter (fun a : R.remaining => f a = c)
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (K+1)))
    (fun c => (part c).card) Finset.univ_nonempty
  have hCard : Fintype.card J*3 ≤ (part c).card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K+1)
    calc
      _ ≤ R.remaining.card := hSize
      _ = ∑ x, (part x).card := by
        simpa [part] using (Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f).symm
      _ ≤ ∑ _x : Fin (K+1), (part c).card := Finset.sum_le_sum hc
      _ = _ := by simp
  obtain ⟨e⟩ : Nonempty ((J × Fin 3) ↪ part c) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hCard)
  refine ⟨c,⟨fun b => (e b).val,fun _ _ h => e.injective (Subtype.ext h)⟩,?_⟩
  intro b
  have he : key (R.freeSite (e b).val) = c := (Finset.mem_filter.mp (e b).property).2
  exact Eq.mp (congrArg (fun x : Fin (K+1) => (path (R.freeSite (e b).val)).Kind x.val) he)
    (hk (R.freeSite (e b).val))

end ReservedPlaces
end Lax902677Proofs.Compact

end

/-! ## Window Select -/

section

/-! Select just the windows actually used by a repair, by the saved
minimum, or by one of the complete batches. -/

namespace Lax902677Proofs.Compact

variable {V A J : Type*} [Fintype V] [DecidableEq V] [DecidableEq A] [Fintype J]
  {D : ParentDepth V} {trunk : Finset V} {hg : D.root ∈ trunk} {sites : Finset A} {n s K : ℕ}

set_option maxHeartbeats 800000 in
theorem ReservedPlaces.select_windows (R : ReservedPlaces sites n s)
    (path : sites → PathPlace D.parent)
    (hDis : Pairwise (fun a b => Disjoint (path a).windowSites (path b).windowSites))
    (hSite : ∀ i, WindowSite D hg (path i))
    (hCard : ∀ i, (D.sideHull hg (path i).windowSites).card ≤ K)
    (hSize : (K+1)*(Fintype.card J*3) ≤ R.remaining.card) :
    ∃ w : ℕ, ∃ e : WindowIndex n s J w ↪ sites, ∃ cut : WindowIndex n s J w → PathSlice,
      (∀ i, cut (.inl i) = PathSlice.long) ∧ ∀ j, Nonempty (WindowBundle D
        (fun a => ⟨path (e (.inr (j,a))),cut (.inr (j,a))⟩) K) := by
  classical
  obtain ⟨c,f,hF⟩ := R.same_class path (fun a => (hSite a).kind (hCard a)) hSize
  by_cases hz : c.val = 0
  · let g : J × Fin 1 ↪ J × Fin 3 := ⟨fun i => (i.1,0),by
      intro x y h
      exact Prod.ext (congrArg (fun i : J × Fin 3 => i.1) h) (Subsingleton.elim _ _)⟩
    let e := R.combined (g.trans f)
    refine ⟨1,e,fun _ => PathSlice.long,fun i => rfl,?_⟩
    intro j
    have hB : Nonempty (path (e (.inr (j,0)))).Bare := by
      rcases hF (j,0) with h|⟨S,hS⟩
      · exact h.2
      · have := S.childPool_pos
        omega
    exact ⟨WindowBundle.bare _ _ rfl (Classical.choice hB)⟩
  · have hS (b) : ∃ S : (path (R.freeSite (f b))).Side, S.childPool.card = c.val :=
      (hF b).resolve_left (fun h => hz h.1)
    choose S hC using hS
    let e := R.combined f
    let cut : WindowIndex n s J 3 → PathSlice := Sum.elim (fun _ => PathSlice.long)
      (fun b => PathSlice.short (S b))
    refine ⟨3,e,cut,fun _ => rfl,?_⟩
    intro j
    exact ⟨WindowBundle.side _ (fun {a b} h => hDis (e.injective.ne (fun he =>
      h (congrArg Prod.snd (Sum.inr.inj he))))) (fun a => S (j,a)) (fun _ => rfl)
      (fun a => hC (j,a)) (Nat.le_of_lt_succ c.isLt)⟩

def windowRatio (K : ℕ) := 3*(800*(K+1))

theorem choose_window_batches {d places R K : ℕ} (depth : ℕ)
    (hd : batchesDivisor depth (windowRatio K) ≤ d) (hMany : d ≤ 800*places) :
    ∃ b : ℕ, (K+1)*((depth+1)*b*3*3) ≤ places ∧ (depth+1)*b ≤ d ∧
      R*d ≤ b*ordinaryBatchCapacity depth (windowRatio K) R := by
  let m := batchesDivisor depth (windowRatio K)
  let b := d/m
  have hm : 0 < m := by unfold m batchesDivisor windowRatio; positivity
  have hb : 0 < b := Nat.div_pos hd hm
  have hLo : b*m ≤ d := Nat.div_mul_le_self d m
  have hHi : d ≤ 2*b*m := by
    have he : d < (b+1)*m := by
      rw [Nat.add_mul,Nat.one_mul]
      have h := Nat.div_add_mod d m
      have h' := Nat.mod_lt d hm
      rw [Nat.mul_comm m] at h
      unfold b
      omega
    exact he.le.trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨b,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 800)
    exact (show 800*((K+1)*((depth+1)*b*3*3)) = b*m by
      unfold m batchesDivisor windowRatio; ring).le.trans (hLo.trans hMany)
  · rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (show depth+1 ≤ m from le_trans
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 3))
      (Nat.le_mul_of_pos_right _ (show 0 < windowRatio K by unfold windowRatio; positivity)))).trans hLo
  · refine (Nat.mul_le_mul_left R hHi).trans ?_
    unfold ordinaryBatchCapacity m
    exact le_of_eq (by ring)

end Lax902677Proofs.Compact

end

/-! ## Window Ready -/

section

/-! Bridge from scheduled window repairs to the ordinary layer procedure.
The only exceptional region is the optional saved long path. -/

namespace Lax902677Proofs.Compact

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {D : ParentDepth V} {n s w K : ℕ}

structure WindowReady (J : Type*) (D : ParentDepth V) (P : PartialRows D.parent D.root)
    (target trunk : Finset V) (s K : ℕ) where
  saved : Finset V
  boundary : Finset V
  groups : HeldAllocation J D P target saved boundary (windowWidth K)
  cover : ∀ v ∈ trunk, v ∉ D.heldRegion P.used.toFinset groups.starts → v ∈ P.used
  empty : s = 0 → saved = ∅ ∧ boundary = ∅
  last : s = 1 → ∃ p : PathPlace D.parent, saved.card ≤ K ∧ boundary = {p.atPos 24} ∧
    p.bareInternal.toFinset ⊆ saved ∧ p.atPos 1 ∈ P.used ∧ p.atPos 24 ∈ P.used ∧
    0 < P.value (p.atPos 1) ∧ 0 < P.value (p.atPos 24)

namespace WindowIndex

set_option maxHeartbeats 800000 in
theorem ready {T : SimpleGraph V} (O : RootedOrientation T D.root)
    (hA : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (target trunk : Finset V)
    (m : WindowIndex n s (J × Fin 3) w → MarkedPath D.parent)
    (hLong : ∀ i, (m (.inl i)).slice = PathSlice.long)
    (B : ∀ j, WindowBundle D (fun a => m (.inr (j,a))) K)
    (hPos : ∀ a : Fin s, 0 < P.value (m (.inl (.inr a))).upper ∧ 0 < P.value (m (.inl (.inr a))).lower)
    (hPred : ∀ j, (B j).job.predicate P)
    (hDis : Pairwise (fun i j => Disjoint (m i).path.windowSites (m j).path.windowSites))
    (hull : WindowIndex n s (J × Fin 3) w → Finset V)
    (hPair : Pairwise (fun i j => Disjoint (hull i) (hull j)))
    (hSize : ∀ i, (hull i).card ≤ K) (hIn : ∀ i, hull i ⊆ target)
    (hLocal : ∀ i ∈ hold, LocalWindow D P (m i) (hull i))
    (hTmp : P.temporary = hold.image (fun i => (m i).lower))
    (hCover : ∀ v ∈ trunk, v ∈ P.used ∨ ∃ i ∈ hold, v ∈ (m i).inside) :
    Nonempty (WindowReady J D P target trunk s K) := by
  obtain ⟨G,hG⟩ := allocation O hA P target trunk m B hPred hDis hull hPair hSize hIn hLocal hTmp hCover
  refine ⟨⟨savedSet P m,boundary m,G,hG,?_,?_⟩⟩
  · rintro rfl
    simp [savedSet,boundary]
  rintro rfl
  let i : WindowIndex n 1 (J × Fin 3) w := .inl (.inr 0)
  have h := hLocal i (saved_mem _)
  have hl : (m i).slice = PathSlice.long := hLong _
  have hp : 0 < P.value (m i).upper ∧ 0 < P.value (m i).lower := hPos 0
  have hu := h.upper
  have hd := h.lower
  rw [(m i).upper_of_long hl] at hu hp
  rw [(m i).lower_of_long hl] at hd hp
  have hs : savedSet P m = D.heldSet P.used.toFinset (m i).inside := by
    unfold savedSet
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide,Finset.singleton_biUnion]
  refine ⟨(m i).path,?_,?_,?_,hu,hd,hp⟩
  · rw [hs]
    exact (Finset.card_le_card h.held).trans (hSize i)
  · unfold boundary
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide,Finset.image_singleton,
      ← (m i).lower_of_long hl]
  · rw [hs,← (m i).long_inside hl]
    intro v hv
    exact ParentDepth.mem_heldSet.mpr (D.held_not_fixed_start hv
      (fun he => h.fresh _ hv (List.mem_toFinset.mp he)))

end WindowIndex
end Lax902677Proofs.Compact

end

/-! ## Window Execution -/

section

/-! Run the preparation, fixed-edge repairs and all the intervening
gaps. On the light part of the tree these steps use only the trunk. -/

namespace Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed trunk : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)
  {J U : Type*} [Fintype J] [Fintype U] {s K w : ℕ}

set_option maxHeartbeats 1400000 in
theorem execute_windows (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hFixed : fixed ⊆ trunk) (hTrunk : trunk ⊆ p.coreVertices i)
    (hr : p.hubs i j ∈ trunk)
    (hClosed : ∀ v ∈ trunk, 0 < (ParentDepth.ofTree hT (p.hubs i j)).depth v →
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ trunk)
    (m : WindowIndex tab.requests.claims.length s (J × Fin 3) w →
      MarkedPath (ParentDepth.ofTree hT (p.hubs i j)).parent)
    (hLong : ∀ a, (m (.inl a)).slice = PathSlice.long)
    (B : ∀ b, WindowBundle (ParentDepth.ofTree hT (p.hubs i j)) (fun a => m (.inr (b,a))) K)
    (gap : U → TrunkGap (ParentDepth.ofTree hT (p.hubs i j)).parent)
    (T : TrunkPartition (ParentDepth.ofTree hT (p.hubs i j)) fixed trunk m gap)
    (hSite : ∀ a, WindowSite (ParentDepth.ofTree hT (p.hubs i j)) hr (m a).path)
    (hHull : ∀ a,
      let hull := (ParentDepth.ofTree hT (p.hubs i j)).sideHull
        (D := trunk) hr (m a).path.windowSites
      hull.card ≤ K ∧ hull ⊆ p.lightAmbient i L (g := p.hubs i j) hT) :
    let D := ParentDepth.ofTree hT (p.hubs i j)
    ∃ R : PartialRows D.parent D.root, RoundPiece.Keeps tab.rows R ∧ R.Balanced 0 ∧
      (∀ v ∈ R.used, v ∈ tab.active) ∧
      (∀ x ∈ R.rows.map Prod.snd, |x| ≤ windowCost K tab.active.card tab.requests.reserve.card C) ∧
      Nonempty (WindowReady J D R tab.active trunk s K) := by
  intro D
  have hc : 0 ≤ C := (abs_nonneg _).trans (tab.rowMagnitude _ (tab.rows.value_mem_rows tab.rows.root_used))
  obtain ⟨jobs,hPair,hKeys,hG,hInstall,hEnd⟩ := WindowIndex.jobs m B T.windows
    tab.rows tab.active tab.requests.reserve C hc
  obtain ⟨R,hKeep,hBal,hUse,hOld,hCover,hFresh,hTemp,hBound,hPred⟩ :=
    tab.repair_windows hg hFixed hTrunk T WindowIndex.repairs (fun a => hLong _)
      WindowIndex.hold WindowIndex.mem_hold K jobs hPair hKeys hG hInstall
  let hull := fun a => D.sideHull (D := trunk) hr (m a).path.windowSites
  have hLocal (a) (ha : a ∈ WindowIndex.hold) : LocalWindow D R (m a) (hull a) := by
    apply T.local_of_cover hr hClosed _ hCover hFresh a ha (hSite a)
    intro v hv hs
    rcases hOld v hv with h|h
    · exact h
    rcases (tab.use v).mp h with h|h
    · exact hFixed h
    · exact (tab.pairs_outside_light hg (List.mem_append_left _ h) ((hHull a).2 hs)).elim
  obtain ⟨hPos,hBundle⟩ := hEnd R hPred
  exact ⟨R,hKeep,hBal,hUse,hBound,WindowIndex.ready (RootedOrientation.ofTree hT (p.hubs i j))
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R tab.active trunk m hLong B hPos
    hBundle T.windows hull (fun {_ _} h => D.sideHull_disjoint hr (T.windows h))
    (fun a => (hHull a).1) (fun a => (hHull a).2.trans (tab.light_active hg)) hLocal hTemp hCover⟩

end Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

end

/-! ## Window Run -/

section

/-! A dominant trunk supplies the scheduled, repaired table and one
complete family of closing groups at every depth. -/

namespace Lax902677Proofs.Compact

theorem ParentDepth.short_subset {V : Type*} [Fintype V] [DecidableEq V] (Q : ParentDepth V)
    {D H : Finset V} (hs : Q.root ∈ Q.splitVertices D H)
    (hH : H ⊆ D) (hd : ∀ v ∈ D, 0 < Q.depth v → Q.parent v ∈ D) :
    Q.fixedShort hs ⊆ D := by
  apply Finset.union_subset
  · exact Finset.union_subset (Finset.union_subset hH (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  · intro v hv
    obtain ⟨u,hu,hh⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_of_mem_erase (Q.run_subset hs hd
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 hh)

namespace HubProfile

open scoped Classical

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure WindowRun (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (B K s : ℕ) where
  hg : p.hubs i j ∈ skeletonVertices (G i)
  fixed : Finset (Fin (n i))
  trunk : Finset (Fin (n i))
  gTrunk : p.hubs i j ∈ trunk
  inCore : fixed ⊆ p.coreVertices i
  contains : p.distinguished i L ⊆ fixed
  depth : ∀ v, (ParentDepth.ofTree hT (p.hubs i j)).layer gTrunk v ≤ ordinaryDepth+1
  tab : p.InitialOrdinaryTable i L hT j fixed shift
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ) ((B*(p.offHubVertices i).card : ℕ):ℤ)
  P : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)
  kept : RoundPiece.Keeps tab.rows P
  balanced : P.Balanced 0
  domain : ∀ v ∈ P.used, v ∈ tab.active
  bound : ∀ x ∈ P.rows.map Prod.snd, |x| ≤ windowCost K tab.active.card tab.requests.reserve.card
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ)
  batches : ℕ
  cost : (ordinaryDepth+1)*batches ≤ (p.offHubVertices i).card
  capacity : (tab.active \ P.used.toFinset).card ≤ batches*ordinaryCapacity (windowRatio K) L
  ready : WindowReady (Fin (ordinaryDepth+1) × Fin batches)
    (ParentDepth.ofTree hT (p.hubs i j)) P tab.active trunk s K

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8000 in
theorem prepare_window_run {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count}
    {shift : Fin p.count → ℤ} {B s : ℕ}
    (h : p.WindowAllocated i L hT j shift B s
      (batchesDivisor ordinaryDepth (windowRatio (ordinaryHullLimit L)))) :
    Nonempty (p.WindowRun i L hT j shift B (ordinaryHullLimit L) s) := by
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  obtain ⟨hHub,H,ends,hH,hLayers,hCore,hLarge,ret,hs,tab,A,hSub,hMany,hHull,hDis⟩ := h
  let g := p.hubs i j
  let P := ParentDepth.ofTree hT g
  let closed := ParentDepth.ofTree_skeleton_closed hT (hHub j)
  let Q := ParentDepth.skeletonOrientation hT (hHub j)
  let D := Q.trunk H ends
  let K := ordinaryHullLimit L
  have hHD : H ⊆ D := fun _ hv => Q.terminals_in_trunk (Finset.mem_union_left _ hv)
  have hHg : Q.root ∈ H := (hH _).mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have hD : Q.root ∈ D := hHD hHg
  have hDC (v) (hv : v ∈ D) (hd : 0 < Q.depth v) : Q.parent v ∈ D := Q.trunk_parent hv hd
  let trunk := D.image Subtype.val
  let fixed := (Q.fixedShort hs).image Subtype.val
  have hg : P.root ∈ trunk := Finset.mem_image_of_mem Subtype.val hD
  have hFixed : fixed ⊆ trunk := Finset.image_subset_image (Q.short_subset hs hHD hDC)
  have hTrunk : trunk ⊆ p.coreVertices i := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    exact (p.core_mem_iff i _).mpr x.property
  have hClosed (v) (hv : v ∈ trunk) (hd : 0 < P.depth v) : P.parent v ∈ trunk := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem Subtype.val (hDC x hx hd)
  have hDist : p.distinguished i L ⊆ fixed := by
    intro v hv
    let x : skeletonVertices (G i) := ⟨v,(p.core_mem_iff i _).mp
      (p.distinguished_subset_core i L hHub hv)⟩
    have hSplit : x ∈ Q.splitVertices D H :=
      Finset.mem_union_left _ (Finset.mem_union_left _ ((hH x).mpr hv))
    exact Finset.mem_image_of_mem Subtype.val (Finset.mem_union_left _ hSplit)
  have hSmall : D.card ≤ (p.offHubVertices i).card := by
    have hLe := Finset.card_le_card (hTrunk.trans (p.core_subset_offHub i))
    rwa [show trunk.card = D.card from Finset.card_image_of_injective _ Subtype.val_injective] at hLe
  obtain ⟨b,hCount,hCost,hCapacity⟩ := choose_window_batches
    (R := (L+1)*(2*ordinaryDenominator)) ordinaryDepth hLarge hMany
  let J := Fin (ordinaryDepth+1) × Fin b
  have hc : (K+1)*(Fintype.card (J × Fin 3)*3) ≤ A.remaining.card := by
    simpa only [J,Fintype.card_prod,Fintype.card_fin] using hCount
  let path := fun a : ret => P.fullPathPlace (hHub j) closed hs (hSub a.property)
  have hw (a) : (path a).windowSites = P.fullWindow (hHub j) closed a.val :=
    P.windowSites_eq_fullWindow (hHub j) closed hs (hSub a.property)
  have hd : Pairwise (fun a b => Disjoint (path a).windowSites (path b).windowSites) := by
    intro a b hab
    rw [hw,hw]
    exact hDis a.property b.property (fun he => hab (Subtype.ext he))
  have hSite (a) : WindowSite P hg (path a) :=
    P.plan_site (hHub j) closed hs hDC hD (ParentDepth.ofTree_root_parent hT) (hSub a.property)
  have hHulls (a) : (P.sideHull hg (path a).windowSites).card ≤ K ∧
      P.sideHull hg (path a).windowSites ⊆ p.lightAmbient i L (g := g) hT := by
    rw [hw]
    exact hHull _ a.property
  obtain ⟨w,e,cut,hLong,hB⟩ := A.select_windows path hd hSite (fun a => (hHulls a).1) hc
  obtain ⟨U,hU,gap,hGap⟩ := P.partition_plan (hHub j) closed hs hDC hHD hSub e cut
  letI : Fintype U := hU
  let m := fun a => (⟨path (e a),cut a⟩ : MarkedPath P.parent)
  obtain ⟨R,hKeep,hBal,hUse,hBound,⟨hReady⟩⟩ := tab.execute_windows (hHub j) hFixed hTrunk hg hClosed
    m hLong (fun j => Classical.choice (hB j)) gap hGap (fun a => hSite (e a)) (fun a => hHulls (e a))
  exact ⟨⟨hHub j,fixed,trunk,hg,hFixed.trans hTrunk,hDist,hLayers,tab,R,hKeep,hBal,hUse,hBound,
    b,hCost.trans hSmall,(tab.unassigned_bound (hHub j) hKeep hCore).trans hCapacity,hReady⟩⟩

end HubProfile
end Lax902677Proofs.Compact

end

/-! ## Window Costs -/

section

/-! For fixed parameters, every height incurred by a window construction
is at most a constant times the off-hub vertex count. -/

namespace Lax902677Proofs.Compact

theorem windowCost_nonneg (K h r : ℕ) {C : ℤ} (hc : 0 ≤ C) : 0 ≤ windowCost K h r C := by
  have he : 0 ≤ endpointCost K h r C := by unfold endpointCost; positivity
  have hm : 0 ≤ max (endpointCost K h r C) (windowRepairCost h r (endpointCost K h r C)) :=
    le_max_of_le_left he
  unfold windowCost TrunkGap.height
  dsimp only
  positivity

theorem windowCost_linear (K B : ℕ) :
    ∃ E : ℕ, ∀ h n r : ℕ, 0 < h → n ≤ h → r ≤ h+1 →
      windowCost K n r (((5*B)*h+1 : ℕ):ℤ) ≤ (E:ℤ)*h := by
  let e := 5*B+1+(6+2*K)*(55+3*K)
  let u := 43+2*e
  let v := 7000+12*(e+u)
  refine ⟨560012+12*v,?_⟩
  intro h n r hh hn hr
  let C := (((5*B)*h+1 : ℕ):ℤ)
  let H := endpointCost K n r C
  let U := ((6*(4+n+r)+1:ℕ):ℤ)+H+H
  have h₁ : 1 ≤ (h:ℤ) := by omega
  have h₂ : (n:ℤ) ≤ h := by omega
  have h₃ : (r:ℤ) ≤ (h:ℤ)+1 := by omega
  have hA : 37+6*(n+r)+3*K ≤ (55+3*K)*h := by
    rw [Nat.add_mul]
    have := Nat.le_mul_of_pos_right (3*K) hh
    omega
  have he : H ≤ (e:ℤ)*h := by
    have hB := Nat.mul_le_mul_left (6+2*K) hA
    dsimp only [H,endpointCost,e,C]
    norm_cast
    rw [Nat.add_mul (5*B+1),Nat.add_mul (5*B),Nat.one_mul,Nat.mul_assoc (6+2*K)]
    exact Nat.add_le_add (Nat.add_le_add_left hh _) hB
  have hu : U ≤ (u:ℤ)*h := by
    dsimp only [U,u]
    push_cast
    linarith
  have hv : max H (windowRepairCost n r H) ≤ (v:ℤ)*h := by
    change max H (max U (5*((20*(64+n+r)+1:ℕ):ℤ)+6*(2*H+2*U))) ≤ _
    have h₄ : 0 ≤ (e:ℤ)*h := by positivity
    have h₅ : 0 ≤ (u:ℤ)*h := by positivity
    dsimp only [v]
    push_cast
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  change TrunkGap.height n (max H (windowRepairCost n r H)) ≤ _
  unfold TrunkGap.height
  push_cast
  linarith

theorem windowFullHeight_linear (K B M levels D E : ℕ) (A Z c : ℤ) (hc : 0 ≤ c) :
    ∃ F : ℕ, ∀ (h n r m : ℕ), 0 < h → n ≤ h → r ≤ h+1 → m ≤ D*h →
      let H := windowCost K n r (((5*B)*h+1 : ℕ):ℤ)
      let L := layerHeight m (windowWidth K) M A Z c H levels
      L+((2*(m+h) : ℕ):ℤ)+c^levels*((E*h:ℕ):ℤ) ≤ (F:ℤ)*h := by
  obtain ⟨C,hC⟩ := windowCost_linear K B
  obtain ⟨G,hG⟩ := layerHeight_linear (windowWidth K) M D C A Z c hc levels
  refine ⟨G+2*(D+1)+c.toNat^levels*E,?_⟩
  intro h n r m hh hn hr hm H L
  have hL : L ≤ (G:ℤ)*h := hG h m H hh hm (windowCost_nonneg _ _ _ (by positivity)) (hC h n r hh hn hr)
  have hm' : (m:ℤ) ≤ (D:ℤ)*h := by exact_mod_cast hm
  push_cast
  rw [Int.toNat_of_nonneg hc]
  linarith

namespace HubProfile

attribute [local irreducible] ordinaryDepth ordinaryDenominator
variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

namespace WindowRun

variable {p} {i L B K s : ℕ} {hT : (G i).IsTree} {j : Fin p.count}
  {shift : Fin p.count → ℤ} (S : p.WindowRun i L hT j shift B K s)

noncomputable def height : ℤ :=
  windowCost K S.tab.active.card S.tab.requests.reserve.card
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ)

theorem height_nonneg : 0 ≤ S.height := windowCost_nonneg _ _ _ (by positivity)

include S in
theorem positive : 0 < (p.offHubVertices i).card :=
  Finset.card_pos.mpr ⟨_,p.core_subset_offHub i (S.inCore (S.contains (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))))⟩

theorem reserve_size : S.tab.requests.reserve.card ≤ (p.offHubVertices i).card+1 :=
  S.tab.reserve_card.trans (Nat.add_le_add_right
    (Finset.card_le_card (S.inCore.trans (p.core_subset_offHub i))) 1)

theorem heavy_fixed : p.heavy i L ⊆ S.fixed := fun _ hv => S.contains (Finset.mem_union_right _ hv)

theorem hub_fixed (a : Fin p.count) : p.hubs i a ∈ S.fixed :=
  S.contains (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))

end WindowRun
end HubProfile
end Lax902677Proofs.Compact

end
