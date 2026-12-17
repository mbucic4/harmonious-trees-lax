import Lax902677Proofs.Core.BridgeChain
import Lax902677Proofs.ParentSchedule
import Lax902677Proofs.RootedChains
import Lax902677Proofs.TradePlacement
import Mathlib.Tactic

/-! ## Open Walk -/

section

/-! Separating repeated positions of an ordinary exposed-vertex chain. -/

namespace Lax902677Proofs.WalkCycles

variable {E V : Type*}

private theorem repeated_source (source : E → V) (walk : List E)
    (h : ¬(walk.map source).Nodup) :
    ∃ (front middle back : List E) (first second : E),
      walk = front ++ first :: middle ++ second :: back ∧ source first = source second := by
  classical
  induction walk with
  | nil => simp at h
  | cons edge rest ih =>
    by_cases hm : source edge ∈ rest.map source
    · obtain ⟨second, hs, hSource⟩ := List.mem_map.mp hm
      obtain ⟨middle, back, hr⟩ := List.append_of_mem hs
      exact ⟨[], middle, back, edge, second, by simp [hr], hSource.symm⟩
    · obtain ⟨front, middle, back, first, second, hr, hSource⟩ := ih (by simpa [hm] using h)
      exact ⟨edge :: front, middle, back, first, second, by simp [hr], hSource⟩

/-- A walk partitions into a simple path including its final position and
simple cycles. Every original edge occurrence belongs to exactly one part. -/
theorem decompose_open_walk (source target : E → V) (walk : List E) {start finish : V}
    (hWalk : Traces source target walk start finish) :
    ∃ (path : List E) (cycles : List (List E)),
      (path ++ cycles.flatten).Perm walk ∧ Traces source target path start finish ∧
      (path.map source ++ [finish]).Nodup ∧
      ∀ cycle ∈ cycles, cycle ≠ [] ∧ (cycle.map source).Nodup ∧
        ∃ root, Traces source target cycle root root := by
  classical
  by_cases hSources : (walk.map source).Nodup
  · by_cases hFinish : finish ∈ walk.map source
    · obtain ⟨e, he, hEntry⟩ := List.mem_map.mp hFinish
      obtain ⟨front,back,heq⟩ := List.append_of_mem he
      have ⟨mid,hFront,hBack⟩ :=
        (tracesAppend source target front (e :: back) start finish).mp (heq ▸ hWalk)
      have hm : mid = finish := hBack.1.trans hEntry
      subst mid
      obtain ⟨parts,hPerm,hParts⟩ := decomposeClosedWalk source target (e :: back) finish hBack
      have hNodup : (front.map source ++ [finish]).Nodup := by
        have h := hSources
        rw [heq,List.map_append,List.nodup_append] at h
        refine List.nodup_append.mpr ⟨h.1, by simp,?_⟩
        intro a ha b hb hab
        subst b
        exact h.2.2 a ha a (by simp [List.mem_cons,hEntry,List.mem_singleton.mp hb]) rfl
      exact ⟨front,parts,(hPerm.append_left front).trans (.of_eq heq.symm),hFront,hNodup,hParts⟩
    · refine ⟨walk,[],by simp,hWalk,List.nodup_append.mpr ⟨hSources,by simp,?_⟩,by simp⟩
      intro a ha b hb hab
      have hb' : b = finish := List.mem_singleton.mp hb
      exact hFinish ((hab.trans hb') ▸ ha)
  · obtain ⟨front,middle,back,first,second,hSplit,hSame⟩ := repeated_source source walk hSources
    let inner := first :: middle
    let suffix := second :: back
    let outer := front ++ suffix
    have hEq : walk = front ++ (inner ++ suffix) := by simpa [inner,suffix] using hSplit
    obtain ⟨entry,hFront,hRest⟩ :=
      (tracesAppend source target front (inner ++ suffix) start finish).mp (hEq ▸ hWalk)
    obtain ⟨exit,hInner,hSuffix⟩ :=
      (tracesAppend source target inner suffix entry finish).mp hRest
    have hClose : entry = exit := hInner.1.trans (hSame.trans hSuffix.1.symm)
    subst exit
    have hOuter : Traces source target outer start finish :=
      (tracesAppend source target front suffix start finish).mpr ⟨entry,hFront,hSuffix⟩
    have hShort : outer.length < walk.length := by simp [hEq,outer,inner]
    obtain ⟨path,outerParts,hOuterPerm,hPath,hPathN,hOuterParts⟩ :=
      decompose_open_walk source target outer hOuter
    obtain ⟨innerParts,hInnerPerm,hInnerParts⟩ :=
      decomposeClosedWalk source target inner entry hInner
    refine ⟨path,outerParts ++ innerParts,?_,hPath,hPathN,?_⟩
    · rw [List.flatten_append,← List.append_assoc]
      apply (hOuterPerm.append hInnerPerm).trans
      rw [hEq]
      simpa only [outer,List.append_assoc] using (List.perm_append_comm (l₁ := suffix) (l₂ := inner)).append_left front
    · intro cycle hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hOuterParts cycle hc
      · exact hInnerParts cycle hc
termination_by walk.length

end Lax902677Proofs.WalkCycles

namespace Lax902677Proofs.Compact

open RootedChains WalkCycles

def shiftEdges (w : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => []
  | d :: rest => (w,w+d) :: shiftEdges (w+d) rest

def stepShifts (rows : List (ℤ × ℤ)) : List ℤ := rows.map (fun e => e.2-e.1)

theorem stepShifts_shiftEdges (w : ℤ) (steps : List ℤ) :
    stepShifts (shiftEdges w steps) = steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change (w+d-w) :: stepShifts (shiftEdges (w+d) rest) = d :: rest
    rw [ih]
    simp

theorem shiftEdges_trace (w : ℤ) (steps : List ℤ) :
    Traces Prod.fst Prod.snd (shiftEdges w steps) w (output Int.add w steps) := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih => exact ⟨rfl,ih (w+d)⟩

theorem traces_stepShifts {rows : List (ℤ × ℤ)} {w z : ℤ}
    (h : Traces Prod.fst Prod.snd rows w z) :
    labels Int.add w (stepShifts rows) = rows.map Prod.fst ∧
    output Int.add w (stepShifts rows) = z := by
  induction rows generalizing w with
  | nil => exact ⟨rfl,h⟩
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    rcases h with ⟨rfl,h⟩
    obtain ⟨hl,ho⟩ := ih h
    exact ⟨by simpa [stepShifts,labels] using hl, by simpa [stepShifts,output] using ho⟩

private theorem flatten_map_stepShifts (cycles : List (List (ℤ × ℤ))) :
    (cycles.map stepShifts).flatten = stepShifts cycles.flatten := by
  induction cycles with
  | nil => rfl
  | cons cycle rest ih =>
    change stepShifts cycle ++ (rest.map stepShifts).flatten = stepShifts (cycle ++ rest.flatten)
    rw [ih]
    exact List.map_append.symm

/-- The original shift occurrences can be allocated to simple neutral cycles
and one simple path, preserving the path's final displacement. -/
theorem exists_simple_shift_chains (steps : List ℤ) :
    ∃ (path : List ℤ) (cycles : List (List ℤ)),
      (path ++ cycles.flatten).Perm steps ∧
      output Int.add 0 path = output Int.add 0 steps ∧
      (labels Int.add 0 path ++ [output Int.add 0 steps]).Nodup ∧
      ∀ cycle ∈ cycles, cycle ≠ [] ∧
        ∃ w : ℤ, output Int.add w cycle = w ∧ (labels Int.add w cycle).Nodup := by
  obtain ⟨P,C,hPerm,hTr,hP,hC⟩ :=
    decompose_open_walk Prod.fst Prod.snd (shiftEdges 0 steps) (shiftEdges_trace 0 steps)
  obtain ⟨hLabels,hOutput⟩ := traces_stepShifts hTr
  refine ⟨stepShifts P,C.map stepShifts,?_,hOutput,hLabels ▸ hP,?_⟩
  · rw [flatten_map_stepShifts]
    have h : (stepShifts (P ++ C.flatten)).Perm (stepShifts (shiftEdges 0 steps)) := by
      unfold stepShifts
      exact hPerm.map (fun e : ℤ × ℤ => e.2-e.1)
    rw [stepShifts_shiftEdges] at h
    simpa only [stepShifts,List.map_append] using h
  · intro cycle hc
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hc
    obtain ⟨hn,hd,w,hw⟩ := hC c hc'
    obtain ⟨hl,ho⟩ := traces_stepShifts hw
    exact ⟨by simpa [stepShifts] using hn,w,ho,hl ▸ hd⟩

end Lax902677Proofs.Compact

end

/-! ## Chain Translations -/

section

/-! Translate each closed shift chain to fresh sites without changing its
edge shifts or its neutral colour balance. -/

namespace Lax902677Proofs.Compact

open RootedChains
open scoped BigOperators

theorem output_translate (x w : ℤ) (steps : List ℤ) :
    output Int.add (x+w) steps = x+output Int.add w steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change output Int.add ((x+w)+d) rest = x+output Int.add (w+d) rest
    rw [add_assoc,ih]

theorem labels_translate (x w : ℤ) (steps : List ℤ) :
    labels Int.add (x+w) steps = (labels Int.add w steps).map (x+·) := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change (x+w) :: labels Int.add ((x+w)+d) rest =
      (x+w) :: (labels Int.add (w+d) rest).map (x+·)
    rw [add_assoc,ih]

theorem exists_fresh_translate (sites : List ℤ) (S : Finset ℤ) :
    ∃ x : ℤ, 0 < x ∧ x ≤ ((sites.length*S.card+1 : ℕ) : ℤ) ∧
      ∀ v ∈ sites, x+v ∉ S := by
  classical
  let bad := sites.toFinset.biUnion (fun v => S.image (fun u => u-v))
  have hBad : bad.card ≤ sites.length*S.card := calc
    _ ≤ ∑ v ∈ sites.toFinset, (S.image (fun u => u-v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ sites.toFinset, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = sites.toFinset.card*S.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le sites)
  obtain ⟨x,hx,hBound,hFresh⟩ := exists_fresh_positive bad
    (N := sites.length*S.card+1) (by omega)
  refine ⟨x,hx,hBound,?_⟩
  intro v hv hu
  exact hFresh (Finset.mem_biUnion.mpr
    ⟨v,List.mem_toFinset.mpr hv,Finset.mem_image.mpr ⟨x+v,hu,Int.add_sub_cancel _ _⟩⟩)

theorem abs_output_le {steps : List ℤ} {w Q : ℤ} (hSteps : ∀ d ∈ steps, |d| ≤ Q) :
    |output Int.add w steps| ≤ |w| + (steps.length : ℤ)*Q := by
  induction steps generalizing w with
  | nil => simp [output]
  | cons d rest ih =>
    have hh := ih (w := w+d) (fun a ha => hSteps a (List.mem_cons_of_mem _ ha))
    have hTriangle := abs_add_le w d
    have hd := hSteps d (by simp)
    change |output Int.add (w+d) rest| ≤ |w| + ((rest.length+1 : ℕ) : ℤ)*Q
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem abs_chain_labels_le {steps : List ℤ} {w Q v : ℤ} (hQ : 0 ≤ Q)
    (hSteps : ∀ d ∈ steps, |d| ≤ Q) (hv : v ∈ labels Int.add w steps) :
    |v| ≤ |w| + (steps.length : ℤ)*Q := by
  induction steps generalizing w with
  | nil => simp [labels] at hv
  | cons d rest ih =>
    have hs : 0 ≤ ((rest.length : ℤ)+1)*Q := by positivity
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases List.mem_cons.mp hv with rfl | hv
    · linarith
    · have h := ih (w := w+d) (fun a ha => hSteps a (List.mem_cons_of_mem _ ha)) hv
      have hTriangle := abs_add_le w d
      have hd := hSteps d (by simp)
      rw [add_mul,one_mul]
      linarith

theorem exists_fresh_closed_chain (S : Finset ℤ) {steps : List ℤ} {w Q : ℤ}
    (hClosed : output Int.add w steps = w) (hUnique : (labels Int.add w steps).Nodup)
    (hQ : 0 ≤ Q) (hSteps : ∀ d ∈ steps, |d| ≤ Q) :
    ∃ x : ℤ, 0 < x ∧ (labels Int.add x steps).Nodup ∧
      (colours Int.add x steps).Perm (labels Int.add x steps) ∧
      ∀ v ∈ labels Int.add x steps, v ∉ S ∧
        |v| ≤ ((steps.length*S.card+1 : ℕ) : ℤ)+(steps.length : ℤ)*Q := by
  have hZ : output Int.add 0 steps = 0 := by
    have h := output_translate w 0 steps
    rw [add_zero,hClosed] at h
    omega
  have hLabels := labels_translate w 0 steps
  rw [add_zero] at hLabels
  have h0 : (labels Int.add 0 steps).Nodup := List.Nodup.of_map (w+·) (hLabels ▸ hUnique)
  obtain ⟨x,hx,hSize,hFresh⟩ := exists_fresh_translate (labels Int.add 0 steps) S
  have hX : output Int.add x steps = x := by
    simpa only [add_zero,hZ] using output_translate x 0 steps
  have hL : labels Int.add x steps = (labels Int.add 0 steps).map (x+·) := by
    simpa only [add_zero] using labels_translate x 0 steps
  refine ⟨x,hx,?_,closed_chain_colours_perm _ _ _ hX,?_⟩
  · rw [hL]
    exact h0.map (fun _ _ => add_left_cancel)
  intro v hv
  rw [hL] at hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have hMag := abs_chain_labels_le hQ hSteps hu
  have hTriangle := abs_add_le x u
  rw [abs_of_pos hx] at hTriangle
  simp only [chain_labels_length] at hSize
  simp only [abs_zero,zero_add] at hMag
  exact ⟨hFresh u hu,by linarith⟩

end Lax902677Proofs.Compact

end

/-! ## Ordinary Cycles -/

section

/-! Place all loop-erased cycles of the exposed list on disjoint fresh
integer sites, keeping every original shift occurrence. -/

namespace Lax902677Proofs.Compact

open RootedChains

theorem shiftEdges_targets (w : ℤ) (steps : List ℤ) :
    (shiftEdges w steps).map Prod.snd = colours Int.add w steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change (w+d) :: (shiftEdges (w+d) rest).map Prod.snd = (w+d) :: colours Int.add (w+d) rest
    rw [ih]

theorem shiftEdges_sources (w : ℤ) (steps : List ℤ) :
    (shiftEdges w steps).map Prod.fst = labels Int.add w steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change w :: (shiftEdges (w+d) rest).map Prod.fst = w :: labels Int.add (w+d) rest
    rw [ih]

theorem exists_ordinary_cycle_arrows (cycles : List (List ℤ)) (S : Finset ℤ) {C : ℤ}
    (hC : 0 ≤ C) (hShifts : ∀ ds ∈ cycles, ∀ d ∈ ds, |d| ≤ C)
    (hCycles : ∀ cycle ∈ cycles,
        ∃ w : ℤ, output Int.add w cycle = w ∧ (labels Int.add w cycle).Nodup) :
    ∃ arrows : List (ℤ × ℤ), stepShifts arrows = cycles.flatten ∧
      (arrows.map Prod.fst).Nodup ∧ (arrows.map Prod.snd).Perm (arrows.map Prod.fst) ∧
      ∀ a ∈ arrows.map Prod.fst, a ∉ S ∧
        |a| ≤ (((cycles.flatten.length * (S.card+cycles.flatten.length) + 1 : ℕ) : ℤ)) +
          (cycles.flatten.length : ℤ)*C := by
  induction cycles generalizing S with
  | nil => exact ⟨[],rfl,.nil,.nil,by simp⟩
  | cons ds rest ih =>
    obtain ⟨w,hClosed,hN⟩ := hCycles ds List.mem_cons_self
    obtain ⟨x,_,hXN,hXNeutral,hFresh⟩ :=
      exists_fresh_closed_chain S hClosed hN hC (hShifts ds List.mem_cons_self)
    let front := shiftEdges x ds
    let rows := labels Int.add x ds
    let protect := S ∪ rows.toFinset
    obtain ⟨back,hShift,hBackN,hBackNeutral,hBackFresh⟩ :=
      ih protect (fun ts ht => hShifts ts (List.mem_cons_of_mem _ ht))
        (fun ts ht => hCycles ts (List.mem_cons_of_mem _ ht))
    have hfront : front.map Prod.fst = rows := shiftEdges_sources x ds
    have hcols : front.map Prod.snd = colours Int.add x ds := shiftEdges_targets x ds
    have hP : protect.card ≤ S.card+ds.length :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((List.toFinset_card_le _).trans_eq (chain_labels_length _ _ _)) _)
    have hSum : (ds::rest).flatten.length = ds.length+rest.flatten.length := by simp
    refine ⟨front ++ back,?_,?_,?_,?_⟩
    · rw [stepShifts,List.map_append]
      change stepShifts front ++ stepShifts back = _
      rw [hShift,stepShifts_shiftEdges,List.flatten_cons]
    · rw [List.map_append,hfront]
      refine List.nodup_append.mpr ⟨hXN,hBackN,?_⟩
      intro a ha b hb he
      subst b
      exact (hBackFresh a hb).1 (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
    · simp only [List.map_append,hfront,hcols]
      exact hXNeutral.append hBackNeutral
    · rw [List.map_append,hfront]
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · refine ⟨(hFresh a ha).1,(hFresh a ha).2.trans ?_⟩
        rw [hSum]
        gcongr
        all_goals omega
      · refine ⟨fun h => (hBackFresh a ha).1 (Finset.mem_union_left _ h),
          (hBackFresh a ha).2.trans ?_⟩
        let k := rest.flatten.length
        let n := (ds::rest).flatten.length
        have hLen : k ≤ n := by dsimp [k,n]; simp
        have hOcc : protect.card+k ≤ S.card+n := by
          change (ds::rest).flatten.length = ds.length+k at hSum
          change n = ds.length+k at hSum
          omega
        have hMul := Nat.add_le_add_right (Nat.mul_le_mul hLen hOcc) 1
        exact add_le_add (by exact_mod_cast hMul)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) hC)

end Lax902677Proofs.Compact

end
