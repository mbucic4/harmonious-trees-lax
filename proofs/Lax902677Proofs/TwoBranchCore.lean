import Lax902677Proofs.BranchSchedule
import Lax902677Proofs.DeepestForkRows
import Lax902677Proofs.RootedReduction
import Lax902677Proofs.SpinePartition

/-! ## Deepest Fork Parts -/

section

/-!
The ordered vertex blocks at the deepest fork cover its entire branch exactly once.
-/

namespace Lax902677Proofs.RootedOrientation

open Relation

variable {V : Type*} {G : SimpleGraph V} {g : V} {O : RootedOrientation G g} {b : O.Branch}

namespace ParentRegion.Indexed

variable {R : O.ParentRegion b} {n : ℕ}

def properVertices (C : R.Indexed n) : List (O.BranchVertex b) :=
  List.ofFn fun i : Fin n => (C.vertex i.succ).val

theorem properVertices_mem (C : R.Indexed n) (w : O.BranchVertex b) :
    w ∈ C.properVertices ↔ R.contains w ∧ w ≠ R.center := by
  have hCenter : (C.vertex 0).val = R.center := congrArg Subtype.val C.first
  rw [properVertices, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(C.vertex i.succ).property, fun he => i.succ_ne_zero ?_⟩
    exact C.vertex.injective (Subtype.ext (he.trans hCenter.symm))
  · rintro ⟨hw, hNe⟩
    obtain ⟨i, hi⟩ := C.vertex.surjective ⟨w, hw⟩
    revert hi
    refine Fin.cases ?_ (fun j hj => ⟨j, congrArg Subtype.val hj⟩) i
    intro he
    exact (hNe ((congrArg Subtype.val he).symm.trans hCenter)).elim

theorem properVertices_nodup (C : R.Indexed n) : C.properVertices.Nodup := by
  rw [properVertices, List.nodup_ofFn]
  intro i j he
  exact Fin.succ_injective _ (C.vertex.injective (Subtype.ext he))

end ParentRegion.Indexed

namespace DeepestForkChart.Schedules

variable {D : O.DeepestForkChart b}

def specialVertices (D : O.DeepestForkChart b) : List (O.BranchVertex b) :=
  [D.u, D.z, D.v]

def properZVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  S.belowZ.properVertices

def properVVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  S.belowV.properVertices

theorem specialVertices_mem (D : O.DeepestForkChart b) (w : O.BranchVertex b) :
    w ∈ specialVertices D ↔ w = D.u ∨ w = D.z ∨ w = D.v := by
  simp [specialVertices]

theorem properZVertices_mem (S : D.Schedules) (w : O.BranchVertex b) :
    w ∈ S.properZVertices ↔ ProperBelow O D.z w :=
  S.belowZ.properVertices_mem w

theorem properVVertices_mem (S : D.Schedules) (w : O.BranchVertex b) :
    w ∈ S.properVVertices ↔ ProperBelow O D.v w :=
  S.belowV.properVertices_mem w

theorem properZVertices_nodup (S : D.Schedules) : S.properZVertices.Nodup :=
  S.belowZ.properVertices_nodup

theorem properVVertices_nodup (S : D.Schedules) : S.properVVertices.Nodup :=
  S.belowV.properVertices_nodup

private theorem z_descends_u (D : O.DeepestForkChart b) : O.Descends D.z D.u :=
  ReflTransGen.single D.zChild

private theorem u_ne_z (D : O.DeepestForkChart b) : D.u ≠ D.z := by
  have hr := childOf_rank D.zChild
  intro he
  rw [he] at hr
  omega

private theorem z_ne_v (D : O.DeepestForkChart b) : D.z ≠ D.v := by
  intro he
  exact D.subtrees_disjoint (z_descends_u D) (he.symm ▸ ReflTransGen.refl)

theorem specialVertices_nodup (D : O.DeepestForkChart b) : (specialVertices D).Nodup := by
  simp [specialVertices, u_ne_z D, D.uNeV, z_ne_v D]

private theorem properZ_ne_special {w : O.BranchVertex b} (hw : ProperBelow O D.z w) :
    w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
  refine ⟨?_, hw.2, ?_⟩
  · intro he
    have hDepth := descends_rank_le hw.1
    have hStep := childOf_rank D.zChild
    rw [he] at hDepth
    omega
  · intro he
    exact D.subtrees_disjoint (hw.1.trans (z_descends_u D)) (he.symm ▸ ReflTransGen.refl)

private theorem properV_ne_special {w : O.BranchVertex b} (hw : ProperBelow O D.v w) :
    w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
  refine ⟨?_, ?_, hw.2⟩
  · intro he
    exact D.subtrees_disjoint (he.symm ▸ ReflTransGen.refl) hw.1
  · intro he
    exact D.subtrees_disjoint (he.symm ▸ z_descends_u D) hw.1

private theorem residual_ne_special {w : O.BranchVertex b} (hw : D.ResidualLeaf w) :
    w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
  refine ⟨?_, hw.2, ?_⟩
  · intro he
    have hStep := childOf_rank hw.1
    rw [he] at hStep
    omega
  · intro he
    exact D.subtrees_disjoint (ReflTransGen.single hw.1) (he.symm ▸ ReflTransGen.refl)

private theorem properZ_not_residual {w : O.BranchVertex b} (hz : ProperBelow O D.z w)
    (hr : D.ResidualLeaf w) : False := by
  have hDepth := descends_rank_lt hz.1 hz.2
  have hzDepth := childOf_rank D.zChild
  have hwDepth := childOf_rank hr.1
  omega

noncomputable def branchVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  S.retainedVertices ++ (specialVertices D ++ (S.properZVertices ++ (S.properVVertices ++ S.residual)))

theorem branchVertices_mem (S : D.Schedules) (w : O.BranchVertex b) : w ∈ S.branchVertices := by
  simp only [branchVertices, List.mem_append, S.retainedVertices_mem, specialVertices_mem,
    S.properZVertices_mem, S.properVVertices_mem, S.residualMem]
  rcases D.partition w with hr | hz | hv | hl | hu | hz | hv
  · exact Or.inl hr
  · exact Or.inr (Or.inr (Or.inl hz))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hl)))
  · exact Or.inr (Or.inl (Or.inl hu))
  · exact Or.inr (Or.inl (Or.inr (Or.inl hz)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr hv)))

theorem retained_disjoint_other (S : D.Schedules) :
    S.retainedVertices.Disjoint
      (specialVertices D ++ (S.properZVertices ++ (S.properVVertices ++ S.residual))) := by
  apply List.disjoint_left.mpr
  intro w hRet hOther
  have hr := (S.retainedVertices_mem w).mp hRet
  simp only [List.mem_append, specialVertices_mem, S.properZVertices_mem,
    S.properVVertices_mem, S.residualMem] at hOther
  rcases hOther with (rfl | rfl | rfl) | hz | hv | hl
  · exact hr.1 ReflTransGen.refl
  · exact hr.1 (z_descends_u D)
  · exact hr.2 ReflTransGen.refl
  · exact hr.1 (hz.1.trans (z_descends_u D))
  · exact hr.2 hv.1
  · exact hr.1 (ReflTransGen.single hl.1)

theorem special_disjoint_proper (S : D.Schedules) :
    (specialVertices D).Disjoint (S.properZVertices ++ (S.properVVertices ++ S.residual)) := by
  apply List.disjoint_left.mpr
  intro w hSpecial hOther
  have hNe : w ≠ D.u ∧ w ≠ D.z ∧ w ≠ D.v := by
    simp only [List.mem_append, S.properZVertices_mem, S.properVVertices_mem, S.residualMem] at hOther
    rcases hOther with hz | hv | hl
    · exact properZ_ne_special hz
    · exact properV_ne_special hv
    · exact residual_ne_special hl
  rcases (specialVertices_mem D w).mp hSpecial with hu | hz | hv
  · exact hNe.1 hu
  · exact hNe.2.1 hz
  · exact hNe.2.2 hv

theorem properZ_disjoint_after (S : D.Schedules) :
    S.properZVertices.Disjoint (S.properVVertices ++ S.residual) := by
  apply List.disjoint_left.mpr
  intro w hZ hOther
  have hz := (S.properZVertices_mem w).mp hZ
  simp only [List.mem_append, S.properVVertices_mem, S.residualMem] at hOther
  rcases hOther with hv | hl
  · exact D.subtrees_disjoint (hz.1.trans (z_descends_u D)) hv.1
  · exact properZ_not_residual hz hl

theorem properV_disjoint_residual (S : D.Schedules) : S.properVVertices.Disjoint S.residual := by
  apply List.disjoint_left.mpr
  intro w hV hR
  exact D.subtrees_disjoint (ReflTransGen.single ((S.residualMem w).mp hR).1)
    ((S.properVVertices_mem w).mp hV).1

theorem branchVertices_nodup (S : D.Schedules) : S.branchVertices.Nodup :=
  S.retainedVertices_nodup.append
    ((specialVertices_nodup D).append
      (S.properZVertices_nodup.append
        (S.properVVertices_nodup.append S.residualNodup S.properV_disjoint_residual)
        S.properZ_disjoint_after)
      S.special_disjoint_proper)
    S.retained_disjoint_other

end DeepestForkChart.Schedules

end Lax902677Proofs.RootedOrientation

end

/-! ## Deepest Fork Colour Blocks -/

section

/-!
The deepest-fork edge colours in their separate chain segments.
-/

namespace Lax902677Proofs.RootedChains

private theorem constant_shift_colours (x p : ℤ) (k : ℕ) :
    colours Int.add x (List.replicate k p) =
      (labels Int.add x (List.replicate k p)).map (fun value => value + p) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, colours, labels, List.map_cons, ih]
    rfl

theorem deepestFork_special_zero (base f : ℤ) (t p : Coeff) :
    evaluateFork base (forkScale f (oldLift p)) +
      evaluateFork base (forkInOld t p (forkScale f forkU)) = 0 := by
  simp [evaluateFork, evaluate, forkU, forkScale, forkInOld, oldLift]
  grind

@[simp] theorem forkFirst_root : forkFirst root = forkZ := by decide

@[simp] theorem forkSecond_root (x : Coeff) : forkSecond x root = forkV := by
  simp [forkSecond, root, forkV]

theorem deepestFork_colour_blocks (base : ℤ) (as zs vs cs : List Coeff) (p : Coeff) (k : ℕ) :
    let t := output plus start as
    let x := output plus start zs
    let z := output plus start vs
    let s := output plus start cs
    let w := forkLeaf x z k
    let old u := evaluateFork base (forkScale s.2 (oldLift u))
    let mid u := evaluateFork base (forkInOld t p (forkScale s.2 u))
    let final u := evaluateFork base (forkInOld t p (forkFinal w s u))
    let fromZ u := mid (forkFirst u)
    let fromV u := mid (forkSecond x u)
    deepestForkColours base as zs vs cs p k =
      [old root, final root, old p + mid forkU, mid forkU + mid forkZ, old p + mid forkV] ++
      ((colours plus start as).map old ++ ((colours plus start zs).map fromZ ++
        ((colours plus start vs).map fromV ++ ((List.range k).map (fun j => mid (forkLeaf x z j) + mid forkU) ++
          (colours plus start cs).map final)))) := by
  dsimp only
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  let old (u : Coeff) := evaluateFork base (forkScale s.2 (oldLift u))
  let mid (u : ForkForm) := evaluateFork base (forkInOld t p (forkScale s.2 u))
  let final (u : Coeff) := evaluateFork base (forkInOld t p (forkFinal w s u))
  let fromZ (u : Coeff) := mid (forkFirst u)
  let fromV (u : Coeff) := mid (forkSecond x u)
  have hOldAdd (u v : Coeff) : old (plus u v) = old u + old v := by
    simp only [old, fork_old_add, fork_scale_add, evaluate_fork_add]
  have hMidAdd (u v : ForkForm) : mid (forkAdd u v) = mid u + mid v := by
    simp only [mid, fork_scale_add, fork_in_old_add, evaluate_fork_add]
  have hZAdd (u v : Coeff) : fromZ (plus u v) = fromZ u + fromZ v := by
    simp only [fromZ, fork_first_add, hMidAdd]
  have hVAdd (u v : Coeff) : fromV (plus u v) = fromV u + fromV v := by
    simp only [fromV, fork_second_add, hMidAdd]
  have hFinalAdd (u v : Coeff) : final (plus u v) = final u + final v := by
    simp only [final, fork_final_add, fork_in_old_add, evaluate_fork_add]
  have hInZ : fromZ start = old t := by
    simp only [fromZ, mid, old, fork_in_old_scale, fork_first_input]
  have hInV : fromV start = fromZ x := by simp only [fromV, fromZ, fork_second_input]
  have hInLeaf : mid (forkLeaf x z 0) = fromV z := by simp only [fromV, fork_leaf_input]
  have hInFinal : final start = mid w := by simp only [final, mid, fork_final_input]
  have hLeafOut := map_chain_output forkAdd Int.add mid hMidAdd
    (forkLeaf x z 0) (List.replicate k forkU)
  rw [List.map_replicate, fork_leaf_output, hInLeaf, Nat.zero_add] at hLeafOut
  have hLeafRows := map_chain_labels forkAdd Int.add mid hMidAdd
    (forkLeaf x z 0) (List.replicate k forkU)
  rw [List.map_replicate, fork_leaf_labels, hInLeaf, List.map_map] at hLeafRows
  have hLeafColours : colours Int.add (fromV z) (List.replicate k (mid forkU)) =
      (List.range k).map (fun j => mid (forkLeaf x z j) + mid forkU) := by
    rw [constant_shift_colours, hLeafRows, List.map_map]
    simp only [Nat.zero_add, Function.comp_def]
  change [old root, final root, old p + mid forkU, mid forkU + mid forkZ, old p + mid forkV] ++
    colours Int.add (old start)
      (as.map old ++ (zs.map fromZ ++ (vs.map fromV ++ (List.replicate k (mid forkU) ++ cs.map final)))) = _
  rw [chain_colours_append, map_chain_colours plus Int.add _ hOldAdd,
    map_chain_output plus Int.add _ hOldAdd, ← hInZ,
    chain_colours_append, map_chain_colours plus Int.add _ hZAdd,
    map_chain_output plus Int.add _ hZAdd, ← hInV,
    chain_colours_append, map_chain_colours plus Int.add _ hVAdd,
    map_chain_output plus Int.add _ hVAdd,
    chain_colours_append, hLeafOut, ← hInFinal, hLeafColours, map_chain_colours plus Int.add _ hFinalAdd]

end Lax902677Proofs.RootedChains

end

/-! ## Deepest Fork Graph -/

section

/-!
The scheduled forms give a rooted integer labelling of the actual graph in the
deepest-fork case.
-/

namespace Lax902677Proofs

open RootedOrientation RootedChains SpineRows

private theorem ofFn_val_eq_range (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_range]

set_option maxHeartbeats 1200000 in
theorem rootedInteger_of_two_branches_deepest_fork {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : V} (hG : G.IsTree) (O : RootedOrientation G g)
    (a b : O.Branch) (hab : a ≠ b) (hBranches : ∀ c : O.Branch, c = a ∨ c = b)
    (D : O.DeepestForkChart a) (S : D.Schedules) {n : ℕ} (hn : 0 < n) (C : O.IndexedBranch b n) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      edgeSum label (O.edgeFromChild D.u.val).val = 0 := by
  classical
  let as := S.retainedShifts
  let zs := S.belowZ.shifts
  let vs := S.belowV.shifts
  let cs := C.shifts
  let p := S.pCoefficient
  let k := S.residual.length
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  obtain ⟨base, hNodup, hPerm⟩ := S.deepestFork_schedule_certificate C hn
  let old (u : Coeff) := evaluateFork base (forkScale s.2 (oldLift u))
  let mid (u : ForkForm) := evaluateFork base (forkInOld t p (forkScale s.2 u))
  let final (u : Coeff) := evaluateFork base (forkInOld t p (forkFinal w s u))
  let fromZ (u : Coeff) := mid (forkFirst u)
  let fromV (u : Coeff) := mid (forkSecond x u)
  let pa (v : O.BranchVertex a) := v.val.val
  let pb (i : Fin (n + 1)) := (C.vertex i).val.val
  let ar := S.retainedEntries.map (fun entry => (pa entry.1, old entry.2))
  let sp := [(pa D.u, mid forkU), (pa D.z, mid forkZ), (pa D.v, mid forkV)]
  let zr := List.ofFn (fun i : Fin S.zCount =>
    (pa (S.belowZ.vertex i.succ).val, fromZ (S.belowZ.coeffAt i.succ)))
  let vr := List.ofFn (fun i : Fin S.vCount =>
    (pa (S.belowV.vertex i.succ).val, fromV (S.belowV.coeffAt i.succ)))
  let lr := List.ofFn (fun i : Fin k => (pa (S.residual.get i), mid (forkLeaf x z i.val)))
  let br := List.ofFn (fun i => (pb i, final (C.coeffAt i)))
  let all : List (V × ℤ) := (g, 0) :: (ar ++ (sp ++ (zr ++ (vr ++ (lr ++ br)))))
  let av := S.branchVertices.map pa
  let bv := List.ofFn pb
  have hAr : ar.map Prod.fst = S.retainedVertices.map pa := by
    simpa only [ar, List.map_map, Function.comp_def] using
      congrArg (List.map pa) S.retainedEntries_cover
  have hZr : zr.map Prod.fst = S.properZVertices.map pa := by
    simp only [zr, DeepestForkChart.Schedules.properZVertices,
      ParentRegion.Indexed.properVertices, List.map_ofFn, Function.comp_def]
  have hVr : vr.map Prod.fst = S.properVVertices.map pa := by
    simp only [vr, DeepestForkChart.Schedules.properVVertices,
      ParentRegion.Indexed.properVertices, List.map_ofFn, Function.comp_def]
  have hLr : lr.map Prod.fst = S.residual.map pa := by
    simpa only [lr, List.map_ofFn, Function.comp_def] using
      congrArg (List.map pa) (List.ofFn_get S.residual)
  have hAllKeys : all.map Prod.fst = g :: (av ++ bv) := by
    simp only [all, av, bv, DeepestForkChart.Schedules.branchVertices,
      DeepestForkChart.Schedules.specialVertices, List.map_append, List.map_cons,
      List.map_ofFn, Function.comp_def, hAr, hZr, hVr, hLr, sp, br,
      List.append_assoc, List.cons_append, List.nil_append]
  have hAVnodup : av.Nodup := S.branchVertices_nodup.map (fun _ _ h => Subtype.ext (Subtype.ext h))
  have hBVnodup : bv.Nodup := List.nodup_ofFn.mpr
    (fun _ _ h => C.vertex.injective (Subtype.ext (Subtype.ext h)))
  have hABdisjoint : ∀ u ∈ av, ∀ v ∈ bv, u ≠ v := by
    intro u hu v hv
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    intro he
    have hvEq : j.val = (C.vertex i).val := Subtype.ext he
    exact hab (j.property.symm.trans ((congrArg O.branchOf hvEq).trans (C.vertex i).property))
  have hGAv : g ∉ av := by
    intro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    exact v.val.property hv
  have hGBv : g ∉ bv := by
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact (C.vertex i).val.property hi
  have hKeys : (all.map Prod.fst).Nodup := by
    rw [hAllKeys, List.nodup_cons, List.mem_append, List.nodup_append]
    exact ⟨fun h => h.elim hGAv hGBv, hAVnodup, hBVnodup, hABdisjoint⟩
  have hCoverKeys (v : V) : v ∈ all.map Prod.fst := by
    rw [hAllKeys]
    by_cases hv : v = g
    · exact List.mem_cons.mpr (Or.inl hv)
    apply List.mem_cons_of_mem
    rcases hBranches (O.branchOf ⟨v, hv⟩) with ha | hb
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨⟨v, hv⟩, ha⟩, S.branchVertices_mem _, rfl⟩)
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨⟨v, hv⟩, hb⟩
      exact List.mem_append_right _ (List.mem_ofFn.mpr
        ⟨i, congrArg (fun w : O.BranchVertex b => w.val.val) hi⟩)
  have hCover (v : V) : ∃ x : ℤ, (v, x) ∈ all := by
    obtain ⟨⟨u, x⟩, hu, huv⟩ := List.mem_map.mp (hCoverKeys v)
    exact ⟨x, huv ▸ hu⟩
  let label (v : V) : ℤ := (hCover v).choose
  have hLabel {v : V} {x : ℤ} (h : (v, x) ∈ all) : label v = x :=
    congrArg Prod.snd (List.inj_on_of_nodup_map hKeys (hCover v).choose_spec h rfl)
  have hg : label g = 0 := hLabel List.mem_cons_self
  have hLabelA {v : O.BranchVertex a} {c : Coeff} (h : (v, c) ∈ S.retainedEntries) :
      label (pa v) = old c := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have hLabelSp {v : O.BranchVertex a} {value : ℤ} (h : (pa v, value) ∈ sp) : label (pa v) = value := by
    apply hLabel
    simp only [all, List.mem_cons, List.mem_append]
    tauto
  have hLabelZ (i : Fin (S.zCount + 1)) : label (pa (S.belowZ.vertex i).val) = fromZ (S.belowZ.coeffAt i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [S.belowZ.first, S.belowZ.coeffAt_root]
      change label (pa D.z) = fromZ RootedChains.root
      simpa only [fromZ, forkFirst_root] using
        (hLabelSp (v := D.z) (value := mid forkZ) (by simp [sp]))
    · apply hLabel
      have h : (pa (S.belowZ.vertex j.succ).val, fromZ (S.belowZ.coeffAt j.succ)) ∈ zr :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      simp only [all, List.mem_cons, List.mem_append]
      tauto
  have hLabelV (i : Fin (S.vCount + 1)) : label (pa (S.belowV.vertex i).val) = fromV (S.belowV.coeffAt i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [S.belowV.first, S.belowV.coeffAt_root]
      change label (pa D.v) = fromV RootedChains.root
      simpa only [fromV, forkSecond_root] using
        (hLabelSp (v := D.v) (value := mid forkV) (by simp [sp]))
    · apply hLabel
      have h : (pa (S.belowV.vertex j.succ).val, fromV (S.belowV.coeffAt j.succ)) ∈ vr :=
        List.mem_ofFn.mpr ⟨j, rfl⟩
      simp only [all, List.mem_cons, List.mem_append]
      tauto
  have hLabelL (i : Fin k) : label (pa (S.residual.get i)) = mid (forkLeaf x z i.val) := by
    apply hLabel
    have h : (pa (S.residual.get i), mid (forkLeaf x z i.val)) ∈ lr := List.mem_ofFn.mpr ⟨i, rfl⟩
    simp only [all, List.mem_cons, List.mem_append]
    tauto
  have hLabelB (i : Fin (n + 1)) : label (pb i) = final (C.coeffAt i) := by
    apply hLabel
    have h : (pb i, final (C.coeffAt i)) ∈ br := List.mem_ofFn.mpr ⟨i, rfl⟩
    simp only [all, List.mem_cons, List.mem_append]
    tauto
  let eA (v : O.BranchVertex a) := O.edgeFromChild v.val
  let eB (i : Fin (n + 1)) := O.edgeFromChild (C.vertex i).val
  let aEdges := S.retainedRows.map (fun row => eA row.child)
  let zEdges := List.ofFn (fun i : Fin S.zCount => eA (S.belowZ.vertex i.succ).val)
  let vEdges := List.ofFn (fun i : Fin S.vCount => eA (S.belowV.vertex i.succ).val)
  let lEdges := S.residual.map eA
  let bEdges := List.ofFn (fun i : Fin n => eB i.succ)
  let edges := [eA (O.branchRoot a), eB 0, eA D.u, eA D.z, eA D.v] ++
    (aEdges ++ (zEdges ++ (vEdges ++ (lEdges ++ bEdges))))
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    obtain ⟨v, hv, _⟩ := O.edge_is_parent_edge hG e
    subst e
    rcases hBranches (O.branchOf v) with ha | hb
    · let va : O.BranchVertex a := ⟨v, ha⟩
      change eA va ∈ edges
      have h := List.mem_map_of_mem (f := eA) (S.branchVertices_mem va)
      simp only [DeepestForkChart.Schedules.branchVertices, ← S.retainedEntries_vertices,
        DeepestForkChart.Schedules.specialVertices, DeepestForkChart.Schedules.properZVertices,
        DeepestForkChart.Schedules.properVVertices, ParentRegion.Indexed.properVertices,
        List.map_append, List.map_cons, List.map_nil, List.map_map, List.map_ofFn, Function.comp_def,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      change (eA va = eA (O.branchRoot a) ∨ eA va ∈ aEdges) ∨
        (eA va = eA D.u ∨ eA va = eA D.z ∨ eA va = eA D.v) ∨
        eA va ∈ zEdges ∨ eA va ∈ vEdges ∨ eA va ∈ lEdges at h
      simp only [edges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨v, hb⟩
      have he : eB i = O.edgeFromChild v :=
        congrArg (fun q : O.BranchVertex b => O.edgeFromChild q.val) hi
      rw [← he]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [edges]
      · have h : eB j.succ ∈ bEdges := List.mem_ofFn.mpr ⟨j, rfl⟩
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ h))))
  have hu : label (pa D.u) = mid forkU := hLabelSp (by simp [sp])
  have hz : label (pa D.z) = mid forkZ := hLabelSp (by simp [sp])
  have hv : label (pa D.v) = mid forkV := hLabelSp (by simp [sp])
  have hp : label (pa D.p) = old p := hLabelA S.retainedEntries_p
  have hRootA : edgeSum label (eA (O.branchRoot a)).val = old RootedChains.root := by
    change label (pa (O.branchRoot a)) + label (O.parent (O.branchRoot a).val) = _
    rw [show O.parent (O.branchRoot a).val = g from a.property, hg, add_zero]
    exact hLabelA S.retainedEntries_root
  have hRootB : edgeSum label (eB 0).val = final RootedChains.root := by
    change label (pb 0) + label (O.parent (C.vertex 0).val) = _
    rw [hLabelB, C.coeffAt_root, C.first, show O.parent (O.branchRoot b).val = g from b.property, hg, add_zero]
  have hSpecialU : edgeSum label (eA D.u).val = old p + mid forkU := by
    change label (pa D.u) + label (O.parent D.u.val) = _
    rw [show O.parent D.u.val = pa D.p from D.uChild, hu, hp, add_comm]
  have hSpecialZ : edgeSum label (eA D.z).val = mid forkU + mid forkZ := by
    change label (pa D.z) + label (O.parent D.z.val) = _
    rw [show O.parent D.z.val = pa D.u from D.zChild, hz, hu, add_comm]
  have hSpecialV : edgeSum label (eA D.v).val = old p + mid forkV := by
    change label (pa D.v) + label (O.parent D.v.val) = _
    rw [show O.parent D.v.val = pa D.p from D.vChild, hv, hp, add_comm]
  have hOldAdd (q r : Coeff) : old (plus q r) = old q + old r := by
    simp only [old, fork_old_add, fork_scale_add, evaluate_fork_add]
  have hMidAdd (q r : ForkForm) : mid (forkAdd q r) = mid q + mid r := by
    simp only [mid, fork_scale_add, fork_in_old_add, evaluate_fork_add]
  have hZAdd (q r : Coeff) : fromZ (plus q r) = fromZ q + fromZ r := by
    simp only [fromZ, fork_first_add, hMidAdd]
  have hVAdd (q r : Coeff) : fromV (plus q r) = fromV q + fromV r := by
    simp only [fromV, fork_second_add, hMidAdd]
  have hFinalAdd (q r : Coeff) : final (plus q r) = final q + final r := by
    simp only [final, fork_final_add, fork_in_old_add, evaluate_fork_add]
  have hAColours : aEdges.map (fun e => edgeSum label e.val) = (colours plus start as).map old := by
    change _ = (colours plus start S.retainedShifts).map old
    rw [← S.retainedRows_colours]
    unfold aEdges
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro row hRow
    obtain ⟨hEdge, hParent, hChild⟩ := S.retainedRows_actual hRow
    change label (pa row.child) + label (O.parent row.child.val) = old (plus row.label row.shift)
    rw [show O.parent row.child.val = pa row.parent from hEdge, hLabelA hChild, hLabelA hParent, hOldAdd]
  have hZColours : zEdges.map (fun e => edgeSum label e.val) = (colours plus start zs).map fromZ := by
    change _ = (colours plus start S.belowZ.shifts).map fromZ
    unfold zEdges
    rw [S.belowZ.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pa (S.belowZ.vertex i.succ).val) + label (O.parent (S.belowZ.vertex i.succ).val.val) =
      fromZ (plus (S.belowZ.coeffAt i.succ) (S.belowZ.coeffAt (S.belowZ.parentIndex i)))
    have h := S.belowZ.parentActual i
    change O.parent (S.belowZ.vertex i.succ).val.val = pa (S.belowZ.vertex (S.belowZ.parentIndex i)).val at h
    rw [h, hLabelZ, hLabelZ, hZAdd]
  have hVColours : vEdges.map (fun e => edgeSum label e.val) = (colours plus start vs).map fromV := by
    change _ = (colours plus start S.belowV.shifts).map fromV
    unfold vEdges
    rw [S.belowV.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pa (S.belowV.vertex i.succ).val) + label (O.parent (S.belowV.vertex i.succ).val.val) =
      fromV (plus (S.belowV.coeffAt i.succ) (S.belowV.coeffAt (S.belowV.parentIndex i)))
    have h := S.belowV.parentActual i
    change O.parent (S.belowV.vertex i.succ).val.val = pa (S.belowV.vertex (S.belowV.parentIndex i)).val at h
    rw [h, hLabelV, hLabelV, hVAdd]
  have hBColours : bEdges.map (fun e => edgeSum label e.val) = (colours plus start cs).map final := by
    change _ = (colours plus start C.shifts).map final
    unfold bEdges
    rw [C.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pb i.succ) + label (O.parent (C.vertex i.succ).val) =
      final (plus (C.coeffAt i.succ) (C.coeffAt (C.parentIndex i)))
    rw [← C.parentVertex, hLabelB, hLabelB, hFinalAdd]
  have hLColours : lEdges.map (fun e => edgeSum label e.val) =
      (List.range k).map (fun i => mid (forkLeaf x z i) + mid forkU) := by
    unfold lEdges
    rw [List.map_map, ← List.ofFn_getElem_eq_map, ← ofFn_val_eq_range, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (pa (S.residual.get i)) + label (O.parent (S.residual.get i).val) =
      mid (forkLeaf x z i.val) + mid forkU
    have hParent : O.parent (S.residual.get i).val = pa D.u :=
      ((S.residualMem _).mp (List.get_mem _ i)).1
    rw [hParent, hLabelL, hu]
  have hColours : edges.map (fun e => edgeSum label e.val) =
      deepestForkColours base as zs vs cs p k := by
    rw [deepestFork_colour_blocks]
    simp only [edges, List.map_append, List.map_cons, List.map_nil, hRootA, hRootB, hSpecialU,
      hSpecialZ, hSpecialV, hAColours, hZColours, hVColours, hLColours, hBColours]
    rfl
  have hArValues : ar.map Prod.snd = (RootedChains.root :: labels plus start as).map old := by
    simpa only [ar, List.map_map, Function.comp_def, as] using
      congrArg (List.map old) S.retainedEntries_coeffs
  have hZrValues : zr.map Prod.snd = (labels plus start zs).map fromZ := by
    simpa only [zr, List.map_ofFn, Function.comp_def, zs] using
      congrArg (List.map fromZ) S.belowZ.properCoefficients_in_order
  have hVrValues : vr.map Prod.snd = (labels plus start vs).map fromV := by
    simpa only [vr, List.map_ofFn, Function.comp_def, vs] using
      congrArg (List.map fromV) S.belowV.properCoefficients_in_order
  have hLrValues : lr.map Prod.snd = (List.range k).map (fun j => mid (forkLeaf x z j)) := by
    rw [← ofFn_val_eq_range, List.map_ofFn]
    simp only [List.map_ofFn, Function.comp_def]
  have hBrValues : br.map Prod.snd = (RootedChains.root :: labels plus start cs).map final := by
    simpa only [br, List.map_ofFn, Function.comp_def, IndexedBranch.coefficientRows, cs] using
      congrArg (List.map final) C.coefficients_in_order
  have hValues : (all.map Prod.fst).map label =
      0 :: (forkForms as zs vs cs p k).map (evaluateFork base) := by
    have hMap : (all.map Prod.fst).map label = all.map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left (fun _ h => hLabel h)
    rw [hMap]
    simp only [all, List.map_cons, List.map_append, hArValues, hZrValues, hVrValues, hLrValues, hBrValues,
      sp, List.map_nil, forkForms, forkSpecials, forkMiddle, List.map_map, List.append_assoc, Function.comp_def,
      old, fromZ, fromV, mid, final, t, x, z, s, w]
  let missing := old start
  obtain ⟨hInj, hRooted, _, _⟩ := rootedInteger_of_colour_permutation g label hg
    (all.map Prod.fst) edges missing hCoverKeys hEdges
    (hValues.symm ▸ hNodup) (by rw [hValues, hColours]; exact hPerm)
  exact ⟨label, hInj, hRooted, hSpecialU.trans (deepestFork_special_zero base s.2 t p)⟩

end Lax902677Proofs

end

/-! ## Two Branch Spine Graph -/

section

/-!
The graph-level spine case of the two-branch integer labelling construction.
-/

namespace Lax902677Proofs

open RootedOrientation RootedChains

theorem rootedInteger_of_two_branch_spine {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : V} (hG : G.IsTree) (O : RootedOrientation G g)
    (a b : O.Branch) (hab : a ≠ b) (hBranches : ∀ c : O.Branch, c = a ∨ c = b)
    (S : O.SpineBatchPartition a) {n : ℕ} (hn : 0 < n) (C : O.IndexedBranch b n) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      edgeSum label (O.edgeFromChild S.reserved.val).val = 0 := by
  classical
  let aShifts := spineShifts RootedChains.root start S.terminalLeafCount S.earlierLeafCounts
  let bShifts := C.shifts
  let p := spineParent RootedChains.root start S.earlierLeafCounts
  let s := output plus start bShifts
  have hBNonempty : bShifts ≠ [] := by
    intro he
    have h := C.shifts_length
    change bShifts.length = n at h
    simp [he] at h
    omega
  obtain ⟨first, rest, hCons⟩ : ∃ first rest, bShifts = first :: rest := by
    cases he : bShifts with
    | nil => exact (hBNonempty he).elim
    | cons x xs => exact ⟨x, xs, rfl⟩
  have hEarlier : EarlierParents [RootedChains.root] start (first :: rest) := hCons ▸ C.shifts_earlier
  obtain ⟨labA, labB, hAAdd, hBAdd, hJoin, hClose, hNodup, hPerm⟩ :=
    two_rooted_branches_spine_data S.terminalLeafCount S.earlierLeafCounts first rest hEarlier
  rw [← hCons] at hClose hNodup hPerm
  let ixA (w : O.BranchVertex a) := w.val.val
  let ixB (i : Fin (n + 1)) := (C.vertex i).val.val
  let A := S.entries.map (fun entry => (ixA entry.1, labA entry.2))
  let B := List.ofFn (fun i => (ixB i, labB (C.coeffAt i)))
  let R : List (V × ℤ) := (g, 0) :: (A ++ (B ++ [(ixA S.reserved, labB s)]))
  let AV := S.ordered.map ixA
  let BV := List.ofFn ixB
  have hAV : A.map Prod.fst ++ [ixA S.reserved] = AV := by
    unfold AV
    rw [← S.entries_vertices, List.map_append]
    simp [A, Function.comp_def]
  have hBV : B.map Prod.fst = BV := by simp [B, BV, Function.comp_def]
  have hAInj : Function.Injective ixA :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  have hBInj : Function.Injective ixB :=
    fun _ _ he => C.vertex.injective (Subtype.ext (Subtype.ext he))
  have hANodup : AV.Nodup := S.ordered_nodup.map hAInj
  have hBNodup : BV.Nodup := List.nodup_ofFn.mpr hBInj
  have hDisj : ∀ u ∈ AV, ∀ v ∈ BV, u ≠ v := by
    intro u hu v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    intro he
    have hw : w.val = (C.vertex i).val := Subtype.ext he
    exact hab (w.property.symm.trans ((congrArg O.branchOf hw).trans (C.vertex i).property))
  have hAVRoot : g ∉ AV := by
    intro h
    obtain ⟨v, _, hv⟩ := List.mem_map.mp h
    exact v.val.property hv
  have hBVRoot : g ∉ BV := by
    intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact (C.vertex i).val.property hi
  have hMove : (R.map Prod.fst).Perm (g :: (AV ++ BV)) := by
    simp only [R, List.map_cons, List.map_append, List.map_nil, hBV]
    rw [← hAV, List.append_assoc]
    apply List.Perm.cons
    apply List.Perm.append_left
    simpa only [List.singleton_append] using List.perm_append_singleton (ixA S.reserved) BV
  have hKeys : (R.map Prod.fst).Nodup := by
    apply hMove.nodup_iff.mpr
    rw [List.nodup_cons, List.mem_append, List.nodup_append]
    exact ⟨fun h => h.elim hAVRoot hBVRoot, hANodup, hBNodup, hDisj⟩
  have hCover (v : V) : ∃ x : ℤ, (v, x) ∈ R := by
    suffices v ∈ R.map Prod.fst by
      obtain ⟨⟨u, x⟩, hu, huv⟩ := List.mem_map.mp this
      exact ⟨x, huv ▸ hu⟩
    apply hMove.mem_iff.mpr
    by_cases hv : v = g
    · exact List.mem_cons.mpr (Or.inl hv)
    apply List.mem_cons_of_mem
    rcases hBranches (O.branchOf ⟨v, hv⟩) with ha | hb
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨⟨v, hv⟩, ha⟩, S.ordered_covers _, rfl⟩)
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨⟨v, hv⟩, hb⟩
      exact List.mem_append_right _ (List.mem_ofFn.mpr
        ⟨i, congrArg (fun w : O.BranchVertex b => w.val.val) hi⟩)
  let label (v : V) : ℤ := (hCover v).choose
  have hLabel {v : V} {x : ℤ} (h : (v, x) ∈ R) : label v = x :=
    congrArg Prod.snd (List.inj_on_of_nodup_map hKeys (hCover v).choose_spec h rfl)
  have hg : label g = 0 := hLabel List.mem_cons_self
  have hLabelA {w : O.BranchVertex a} {x : Coeff} (h : (w, x) ∈ S.entries) : label (ixA w) = labA x := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have hLabelB (i : Fin (n + 1)) : label (ixB i) = labB (C.coeffAt i) := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have hReserved : label (ixA S.reserved) = labB s := by
    apply hLabel
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
  let eA (v : O.BranchVertex a) := O.edgeFromChild v.val
  let eB (i : Fin (n + 1)) := O.edgeFromChild (C.vertex i).val
  let AEdges := S.scheduledRows.map (fun row => eA row.child)
  let BEdges := List.ofFn (fun i : Fin n => eB i.succ)
  let edges := eA (S.spine 0) :: eB 0 :: (AEdges ++ (BEdges ++ [eA S.reserved]))
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    obtain ⟨v, hv, _⟩ := O.edge_is_parent_edge hG e
    subst e
    rcases hBranches (O.branchOf v) with ha | hb
    · let w : O.BranchVertex a := ⟨v, ha⟩
      have hm := S.ordered_covers w
      rw [← S.entries_vertices, SpineBatchPartition.entries, List.map_cons, List.map_map, List.cons_append] at hm
      rcases List.mem_cons.mp hm with he | hm
      · exact List.mem_cons.mpr (Or.inl (congrArg eA he))
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨row, hr, hh⟩ := List.mem_map.mp hm
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (List.mem_map.mpr ⟨row, hr, congrArg eA hh⟩)))
        · have he := List.mem_singleton.mp hm
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr (congrArg eA he)))))
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨v, hb⟩
      have he : eB i = O.edgeFromChild v := congrArg (fun w : O.BranchVertex b => O.edgeFromChild w.val) hi
      rw [← he]
      refine Fin.cases ?_ (fun j => ?_) i
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))))
  have hEdgeA : edgeSum label (eA (S.spine 0)).val = labA RootedChains.root := by
    change label (ixA (S.spine 0)) + label (O.parent (S.spine 0).val) = _
    have hParent : O.parent (S.spine 0).val = g := by rw [S.spineRoot]; exact a.property
    rw [hParent, hg, add_zero]
    exact hLabelA List.mem_cons_self
  have hEdgeB : edgeSum label (eB 0).val = labB RootedChains.root := by
    change label (ixB 0) + label (O.parent (C.vertex 0).val) = _
    have hParent : O.parent (C.vertex 0).val = g := by rw [C.first]; exact b.property
    rw [hParent, hg, add_zero, hLabelB, C.coeffAt_root]
  have hEdgeReserved : edgeSum label (eA S.reserved).val = labB s + labA p := by
    change label (ixA S.reserved) + label (O.parent S.reserved.val) = _
    rw [S.reservedParent, hReserved, hLabelA S.terminal_parent_entry]
  have hAColours : AEdges.map (fun e => edgeSum label e.val) =
      colours Int.add (labA start) (aShifts.map labA) := by
    unfold AEdges
    rw [map_chain_colours plus Int.add _ hAAdd, ← S.scheduled_colours, List.map_map, List.map_map]
    apply List.map_congr_left
    intro row hr
    obtain ⟨hParent, hChild, hOld⟩ := S.scheduled_row_actual hr
    change label (ixA row.child) + label (O.parent row.child.val) = labA (plus row.label row.shift)
    rw [hParent, hLabelA hChild, hLabelA hOld, hAAdd]
  have hBColours : BEdges.map (fun e => edgeSum label e.val) =
      colours Int.add (labB start) (bShifts.map labB) := by
    unfold BEdges
    rw [map_chain_colours plus Int.add _ hBAdd]
    change _ = (colours plus start C.shifts).map labB
    rw [C.properColours_in_order, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change label (ixB i.succ) + label (O.parent (C.vertex i.succ).val) =
      labB (plus (C.coeffAt i.succ) (C.coeffAt (C.parentIndex i)))
    rw [← C.parentVertex, hLabelB, hLabelB, hBAdd]
  have hColours : edges.map (fun e => edgeSum label e.val) =
      labA RootedChains.root :: labB RootedChains.root ::
        colours Int.add (labA start) (aShifts.map labA ++ (bShifts.map labB ++ [labA p])) := by
    simp only [edges, List.map_cons, List.map_append, List.map_nil, hEdgeA, hEdgeB,
      hAColours, hBColours, hEdgeReserved, chain_colours_append]
    rw [map_chain_output plus Int.add _ hAAdd _ _, hJoin,
      map_chain_output plus Int.add _ hBAdd _ _]
    rfl
  have hSortedA : A.map Prod.snd = (RootedChains.root :: labels plus start aShifts).map labA := by
    simpa only [A, List.map_map, Function.comp_def] using congrArg (List.map labA) S.entries_coefficients
  have hSortedB : B.map Prod.snd = (RootedChains.root :: labels plus start bShifts).map labB := by
    unfold B
    rw [List.map_ofFn]
    change List.ofFn (labB ∘ C.coeffAt) = C.coefficientRows.map labB
    rw [← List.map_ofFn, C.coefficients_in_order]
  have hLabels : (R.map Prod.fst).map label = 0 ::
      (RootedChains.root :: labels plus start aShifts).map labA ++
      (((RootedChains.root :: labels plus start bShifts) ++ [s]).map labB) := by
    have hMap : (R.map Prod.fst).map label = R.map Prod.snd := by
      rw [List.map_map]
      exact List.map_congr_left (fun _ h => hLabel h)
    rw [hMap]
    simp [R, hSortedA, hSortedB]
  obtain ⟨hInj, hRooted, _, _⟩ := rootedInteger_of_colour_permutation g label hg
    (R.map Prod.fst) edges (labA start) (fun v => by
      obtain ⟨x, hx⟩ := hCover v
      exact List.mem_map.mpr ⟨(v, x), hx, rfl⟩) hEdges
    (hLabels.symm ▸ hNodup) (by rw [hLabels, hColours]; exact hPerm)
  exact ⟨label, hInj, hRooted, hEdgeReserved.trans hClose⟩

theorem rootedInteger_of_no_fork_two_branches {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : V} (hG : G.IsTree) (O : RootedOrientation G g)
    (a b : O.Branch) (hab : a ≠ b) (hBranches : ∀ c : O.Branch, c = a ∨ c = b)
    (ha : O.Internal (O.branchRoot a).val.val) (hb : O.Internal (O.branchRoot b).val.val)
    (hNoFork : ∀ w : O.BranchVertex a, ¬ O.Fork w.val.val) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∃ e ∈ G.edgeSet, edgeSum label e = 0 := by
  classical
  let : Fintype (O.BranchVertex a) := Fintype.ofFinite _
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  let S := O.spineBatchPartition a ha hNoFork
  obtain ⟨child, hChild⟩ := hb
  let w : O.BranchVertex b := ⟨child, O.child_branch_of (O.branchRoot b) hChild⟩
  have hne : w ≠ O.branchRoot b := by
    intro he
    have hp : O.parent child = g := by
      change O.parent w.val = g
      rw [he]
      exact b.property
    exact (O.branchRoot b).val.property (hChild.symm.trans hp)
  have : Nontrivial (O.BranchVertex b) := ⟨⟨w, O.branchRoot b, hne⟩⟩
  have hCard : 1 < Fintype.card (O.BranchVertex b) := Fintype.one_lt_card
  let n := Fintype.card (O.BranchVertex b) - 1
  let C := O.indexedBranch b n (by dsimp [n]; omega)
  obtain ⟨label, hInj, hRooted, hZero⟩ :=
    rootedInteger_of_two_branch_spine hG O a b hab hBranches S (n := n) (by dsimp [n]; omega) C
  exact ⟨label, hInj, hRooted, _, (O.edgeFromChild S.reserved.val).property, hZero⟩

end Lax902677Proofs

end

/-! ## Two Branch Core -/

section

/-!
The core with two nontrivial branches, with the spine and deepest-fork
alternatives distinguished in the actual rooted orientation.
-/

namespace Lax902677Proofs

open RootedOrientation

theorem exists_two_branches {V : Type*} [Finite V] {G : SimpleGraph V} {g : V}
    (O : RootedOrientation G g) (hCount : (G.neighborSet g).ncard = 2) :
    ∃ a b : O.Branch, a ≠ b ∧ ∀ c : O.Branch, c = a ∨ c = b := by
  classical
  let equiv : O.Branch ≃ G.neighborSet g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b
      have hAdj := O.adjacent b.val
      rw [b.property] at hAdj
      exact ⟨b.val.val, hAdj.symm⟩
    · intro v
      have hAdj : G.Adj g v.val := v.property
      let w : {x : V // x ≠ g} := ⟨v.val, hAdj.ne.symm⟩
      exact ⟨w, O.parent_eq_root_of_adj w hAdj.symm⟩
    · intro b
      exact Subtype.ext (Subtype.ext rfl)
    · intro v
      exact Subtype.ext rfl
  let : Fintype O.Branch := Fintype.ofFinite _
  have hCard : Fintype.card O.Branch = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr equiv]
    exact hCount
  let e : Fin 2 ≃ O.Branch := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨e 0, e 1, fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h), ?_⟩
  intro c
  obtain ⟨i, rfl⟩ := e.surjective c
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem rootedCoreCompletion_two_of_fork
    (hForkCase : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ (g : V) (O : RootedOrientation G g) (a b : O.Branch),
      a ≠ b → (∀ c : O.Branch, c = a ∨ c = b) →
      O.Internal (O.branchRoot b).val.val → (∃ w : O.BranchVertex a, O.Fork w.val.val) →
      ∃ label, IsRootedIntegerLabelling G g label) :
    RootedCoreCompletion 2 := by
  intro V _ G hG g hNoLeaf hCount
  classical
  let O := RootedOrientation.ofTree hG g
  obtain ⟨a, b, hab, hBranches⟩ := exists_two_branches O hCount
  have hInternal (branch : O.Branch) : O.Internal (O.branchRoot branch).val.val := by
    change O.Internal branch.val.val
    have hAdj := O.adjacent branch.val
    rw [branch.property] at hAdj
    apply (O.internal_iff_not_leafAt_parent hG branch.val).mpr
    rw [branch.property]
    exact hNoLeaf _ hAdj
  by_cases hf : ∃ w : O.BranchVertex a, O.Fork w.val.val
  · exact hForkCase V G hG g O a b hab hBranches (hInternal b) hf
  · obtain ⟨label, _, hLabel, _⟩ :=
      rootedInteger_of_no_fork_two_branches hG O a b hab hBranches (hInternal a) (hInternal b)
        (fun v hv => hf ⟨v, hv⟩)
    exact ⟨label, hLabel⟩

private theorem rootedCoreCompletion_two_of_indexed_fork
    (hFork : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ (g : V) (O : RootedOrientation G g) (a b : O.Branch),
      a ≠ b → (∀ c : O.Branch, c = a ∨ c = b) →
      ∀ (D : O.DeepestForkChart a) (_ : D.Schedules) (n : ℕ), 0 < n →
      O.IndexedBranch b n → ∃ label, IsRootedIntegerLabelling G g label) :
    RootedCoreCompletion 2 := by
  apply rootedCoreCompletion_two_of_fork
  intro V _ G hG g O a b hab hBranches hInt hExists
  classical
  obtain ⟨D⟩ := O.exists_deepestForkChart a hExists
  let S := D.schedules
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  obtain ⟨child, hChild⟩ := hInt
  let w : O.BranchVertex b := ⟨child, O.child_branch_of (O.branchRoot b) hChild⟩
  have hne : w ≠ O.branchRoot b := by
    intro he
    have hp : O.parent child = g := by
      change O.parent w.val = g
      rw [he]
      exact b.property
    exact (O.branchRoot b).val.property (hChild.symm.trans hp)
  have : Nontrivial (O.BranchVertex b) := ⟨⟨w, O.branchRoot b, hne⟩⟩
  have hCard : 1 < Fintype.card (O.BranchVertex b) := Fintype.one_lt_card
  let n := Fintype.card (O.BranchVertex b) - 1
  let C := O.indexedBranch b n (by dsimp [n]; omega)
  exact hFork V G hG g O a b hab hBranches D S n (by dsimp [n]; omega) C

/-- Two nontrivial branches suffice for the rooted integer labelling. -/
theorem rootedCoreCompletion_two : RootedCoreCompletion 2 := by
  apply rootedCoreCompletion_two_of_indexed_fork
  intro V _ G hG g O a b hab hBranches D S n hn C
  obtain ⟨label, _, hLabel, _⟩ :=
    rootedInteger_of_two_branches_deepest_fork hG O a b hab hBranches D S hn C
  exact ⟨label, hLabel⟩

end Lax902677Proofs

end
