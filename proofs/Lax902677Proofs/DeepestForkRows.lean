import Lax902677Proofs.BranchSchedule
import Lax902677Proofs.DeepestForkPartition

/-! ## Path Forests -/

section

/-!
Processing one forest at each vertex of a distinguished path preserves the
independence of the running label and the current path vertex.
-/

namespace Lax902677Proofs.RootedChains

def rebase (p x u : Coeff) : Coeff :=
  (u.1 * x.1 + u.2 * p.1, u.1 * x.2 + u.2 * p.2)

@[simp] theorem rebase_root (p x : Coeff) : rebase p x root = p := by simp [rebase, root]

@[simp] theorem rebase_start (p x : Coeff) : rebase p x start = x := by simp [rebase, start]

theorem rebase_add (p x u v : Coeff) : rebase p x (plus u v) = plus (rebase p x u) (rebase p x v) := by
  apply Prod.ext <;> simp only [rebase, plus] <;> ring

theorem rebase_linear (p x u : Coeff) :
    asLinear (rebase p x u) = combine u.2 u.1 (asLinear p) (asLinear x) := by
  apply Prod.ext <;> simp [rebase, combine, asLinear, add_comm]

theorem rebase_output (p x : Coeff) (sides : List Coeff) :
    output plus x (sides.map (rebase p x)) = rebase p x (output plus start sides) := by
  simpa only [rebase_start] using map_chain_output plus plus (rebase p x) (rebase_add p x) start sides

theorem rebase_labels (p x : Coeff) (sides : List Coeff) :
    labels plus x (sides.map (rebase p x)) = (labels plus start sides).map (rebase p x) := by
  simpa only [rebase_start] using map_chain_labels plus plus (rebase p x) (rebase_add p x) start sides

theorem rebase_colours (p x : Coeff) (sides : List Coeff) :
    colours plus x (sides.map (rebase p x)) = (colours plus start sides).map (rebase p x) := by
  simpa only [rebase_start] using map_chain_colours plus plus (rebase p x) (rebase_add p x) start sides

theorem rebase_earlier (f : Coeff → Coeff) (hAdd : ∀ u v, f (plus u v) = plus (f u) (f v))
    (p : Coeff) (seen shifts : List Coeff) (h : EarlierParents seen p shifts) :
    EarlierParents (seen.map f) (f p) (shifts.map f) := by
  induction shifts generalizing seen p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hMem, hRest⟩ := h
    simp only [List.map_cons, EarlierParents, ← hAdd]
    exact ⟨List.mem_map_of_mem hMem, ih (plus p x) (p :: seen) hRest⟩

private theorem earlier_mono (p : Coeff) (seen more shifts : List Coeff)
    (hIncl : ∀ x ∈ seen, x ∈ more) (h : EarlierParents seen p shifts) :
    EarlierParents more p shifts := by
  induction shifts generalizing seen more p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hMem, hRest⟩ := h
    exact ⟨hIncl x hMem, ih _ _ _ (fun w hw => (List.mem_cons.mp hw).elim
      (fun he => he ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (hIncl w h))) hRest⟩

theorem side_output_det (p x : Coeff) (sides : List Coeff) :
    det (asLinear p) (asLinear (output plus x (sides.map (rebase p x)))) =
      (output plus start sides).1 * det (asLinear p) (asLinear x) := by
  rw [rebase_output, rebase_linear, det_process_sides]

def pathForestShifts (p x : Coeff) (terminal : List Coeff) : List (List Coeff) → List Coeff
  | [] => terminal.map (rebase p x)
  | sides :: rest =>
    let shifted := sides.map (rebase p x)
    let q := output plus x shifted
    (shifted ++ [p]) ++ pathForestShifts q (plus q p) terminal rest

def pathForestParent (p x : Coeff) : List (List Coeff) → Coeff
  | [] => p
  | sides :: rest =>
    let q := output plus x (sides.map (rebase p x))
    pathForestParent q (plus q p) rest

theorem pathForest_det_ne (p x : Coeff) (terminal : List Coeff) (earlier : List (List Coeff))
    (h : det (asLinear p) (asLinear x) ≠ 0) :
    det (asLinear (pathForestParent p x earlier))
      (asLinear (output plus x (pathForestShifts p x terminal earlier))) ≠ 0 := by
  induction earlier generalizing p x with
  | nil =>
    rw [pathForestParent, pathForestShifts, side_output_det]
    exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt (forest_output_positive_input terminal)) h
  | cons sides rest ih =>
    let q := output plus x (sides.map (rebase p x))
    have hSide : det (asLinear p) (asLinear q) ≠ 0 := by
      unfold q
      rw [side_output_det]
      exact mul_ne_zero (by exact_mod_cast Nat.ne_of_gt (forest_output_positive_input sides)) h
    have hAdvance : det (asLinear q) (asLinear (plus q p)) ≠ 0 := by
      rw [show asLinear (plus q p) = combine 1 1 (asLinear q) (asLinear p) by
        apply Prod.ext <;> simp [asLinear, combine, plus], det_advance]
      exact neg_ne_zero.mpr hSide
    simpa only [pathForestParent, pathForestShifts, chain_output_append, output, q] using ih q (plus q p) hAdvance

theorem pathForest_parent_mem (p x : Coeff) (terminal : List Coeff) (earlier : List (List Coeff)) :
    pathForestParent p x earlier ∈ p :: labels plus x (pathForestShifts p x terminal earlier) := by
  induction earlier generalizing p x with
  | nil => exact List.mem_cons_self
  | cons sides rest ih =>
    let q := output plus x (sides.map (rebase p x))
    apply List.mem_cons_of_mem
    simp only [pathForestParent, pathForestShifts, chain_labels_append, chain_output_append, labels, output]
    rw [List.append_assoc]
    exact List.mem_append_right _ (ih q (plus q p))

theorem pathForest_earlier (p x : Coeff) (seen terminal : List Coeff) (earlier : List (List Coeff))
    (hp : p ∈ seen) (ht : EarlierParents [root] start terminal)
    (hs : ∀ sides ∈ earlier, EarlierParents [root] start sides) :
    EarlierParents seen x (pathForestShifts p x terminal earlier) := by
  have hSide (p x : Coeff) (seen sides : List Coeff)
      (hp : p ∈ seen) (h : EarlierParents [root] start sides) :
      EarlierParents seen x (sides.map (rebase p x)) := by
    have hMap := rebase_earlier _ (rebase_add p x) start [root] sides h
    simp only [List.map_cons, List.map_nil, rebase_root, rebase_start] at hMap
    apply earlier_mono _ [p] _ _ _ hMap
    intro u hu
    exact List.mem_singleton.mp hu ▸ hp
  induction earlier generalizing p x seen with
  | nil => exact hSide _ _ _ _ hp ht
  | cons sides rest ih =>
    let shifted := sides.map (rebase p x)
    let q := output plus x shifted
    have hLeft := hSide p x seen sides hp (hs _ List.mem_cons_self)
    have hPrefix : EarlierParents seen x (shifted ++ [p]) := by
      apply earlier_parents_append _ _ _ _ hLeft
      exact ⟨List.mem_append_right _ hp, trivial⟩
    apply earlier_parents_append _ _ _ _ hPrefix
    have hSeen : q ∈ (labels plus x (shifted ++ [p])).reverse ++ seen := by
      apply List.mem_append_left
      apply List.mem_reverse.mpr
      rw [chain_labels_append]
      exact List.mem_append_right _ List.mem_cons_self
    rw [chain_output_append]
    exact ih q (plus q p) _ hSeen (fun z hz => hs z (List.mem_cons_of_mem _ hz))

end Lax902677Proofs.RootedChains

end

/-! ## Deepest Fork Schedule -/

section

/-!
The side forests along the distinguished path and the two descendant
subtrees supply the input schedules for the deepest-fork construction.
-/

namespace Lax902677Proofs.RootedOrientation

open RootedChains Relation

variable {V : Type*} {G : SimpleGraph V} {g : V} {O : RootedOrientation G g} {b : O.Branch}

namespace ParentRegion.Indexed

variable {R : O.ParentRegion b} {n : ℕ}

def coefficientRows (C : R.Indexed n) : List Coeff :=
  RootedChains.root :: labels plus start C.shifts

@[simp] theorem coefficientRows_length (C : R.Indexed n) : C.coefficientRows.length = n + 1 := by
  simp [coefficientRows]

def coeffAt (C : R.Indexed n) (i : Fin (n + 1)) : Coeff :=
  C.coefficientRows[i.val]?.getD RootedChains.root

@[simp] theorem coeffAt_root (C : R.Indexed n) : C.coeffAt 0 = RootedChains.root := rfl

theorem coefficients_in_order (C : R.Indexed n) : List.ofFn C.coeffAt = C.coefficientRows := by
  apply List.ext_getElem
  · simp
  · intro i hL hR
    rw [List.getElem_ofFn]
    simp [coeffAt, List.getElem?_eq_getElem hR]

theorem properCoefficients_in_order (C : R.Indexed n) :
    List.ofFn (fun i : Fin n => C.coeffAt i.succ) = labels plus start C.shifts := by
  have h := C.coefficients_in_order
  rw [List.ofFn_succ, C.coeffAt_root, coefficientRows] at h
  exact List.cons.inj h |>.2

theorem shifts_in_order (C : R.Indexed n) :
    List.ofFn (fun i => C.coeffAt (C.parentIndex i)) = C.shifts := by
  have h := scheduleShifts_eq_final_lookup (prior := [RootedChains.root])
    (input := start) (parents := C.indices) C.indices_valid
  change C.shifts = C.indices.map (fun i => C.coefficientRows[i]?.getD RootedChains.root) at h
  rw [h]
  simp only [indices, List.map_ofFn, coeffAt, Function.comp_def]

theorem properColours_in_order (C : R.Indexed n) :
    colours plus start C.shifts = List.ofFn
      (fun i => plus (C.coeffAt i.succ) (C.coeffAt (C.parentIndex i))) := by
  have h := scheduled_colours_eq_edge_sums
    (prior := [RootedChains.root]) (input := start) (parents := C.indices) C.indices_valid
  change colours plus start C.shifts = (labels plus start C.shifts).zipWith plus
    (C.indices.map fun i => C.coefficientRows[i]?.getD RootedChains.root) at h
  rw [h]
  apply List.ext_getElem
  · simp [indices]
  · intro i hL hR
    have hi : i < n := by simpa using hR
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
      List.getElem?_zipWith, List.getElem?_map]
    simp [indices, hi, coeffAt, coefficientRows]

theorem size_positive_of_mem_ne_center (C : R.Indexed n) (w : R.Vertex)
    (hNe : w ≠ R.rootVertex) : 0 < n := by
  obtain ⟨i, rfl⟩ := C.vertex.surjective w
  have hIndex : i ≠ 0 := fun h => hNe (h ▸ C.first)
  have hPositive : 0 < i.val := by
    by_contra h
    apply hIndex
    apply Fin.ext
    have : i.val = 0 := by omega
    exact this
  have hi := i.isLt
  omega

theorem nonempty_shifts_of_mem_ne_center (C : R.Indexed n) (w : R.Vertex)
    (hne : w ≠ R.rootVertex) : C.shifts ≠ [] := by
  have h := C.size_positive_of_mem_ne_center w hne
  intro he
  have := C.shifts_length
  simp [he] at this
  omega

end ParentRegion.Indexed

namespace DeepestForkChart

structure Schedules (D : O.DeepestForkChart b) where
  sideCount : Fin (D.path.length + 1) → ℕ
  side : ∀ i, (D.sideRegion i).Indexed (sideCount i)
  zCount : ℕ
  belowZ : (O.descendantRegion D.z).Indexed zCount
  vCount : ℕ
  belowV : (O.descendantRegion D.v).Indexed vCount
  residual : List (O.BranchVertex b)
  residualNodup : residual.Nodup
  residualMem : ∀ w, w ∈ residual ↔ D.ResidualLeaf w

noncomputable def schedules [Finite V] (D : O.DeepestForkChart b) : D.Schedules := by
  classical
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  let family (i : Fin (D.path.length + 1)) := ParentRegion.exists_indexed (D.sideRegion i)
  let zSchedules := ParentRegion.exists_indexed (O.descendantRegion D.z)
  let vSchedules := ParentRegion.exists_indexed (O.descendantRegion D.v)
  let R := Finset.univ.filter D.ResidualLeaf
  refine ⟨fun i => (family i).choose, fun i => (family i).choose_spec.some,
    zSchedules.choose, zSchedules.choose_spec.some, vSchedules.choose, vSchedules.choose_spec.some,
    R.toList, Finset.nodup_toList R, ?_⟩
  intro w
  simp [R]

namespace Schedules

variable {D : O.DeepestForkChart b}

noncomputable def earlierSideShifts (S : D.Schedules) : List (List Coeff) :=
  List.ofFn fun i : Fin D.path.length => (S.side i.castSucc).shifts

noncomputable def terminalSideShifts (S : D.Schedules) : List Coeff :=
  (S.side (Fin.last D.path.length)).shifts

noncomputable def retainedShifts (S : D.Schedules) : List Coeff :=
  pathForestShifts RootedChains.root start S.terminalSideShifts S.earlierSideShifts

noncomputable def pCoefficient (S : D.Schedules) : Coeff :=
  pathForestParent RootedChains.root start S.earlierSideShifts

theorem retained_earlier (S : D.Schedules) :
    EarlierParents [RootedChains.root] start S.retainedShifts := by
  apply pathForest_earlier _ _ _ _ _ List.mem_cons_self
    (S.side (Fin.last D.path.length)).shifts_earlier
  intro shifts hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  exact (S.side i.castSucc).shifts_earlier

theorem p_mem (S : D.Schedules) :
    S.pCoefficient ∈ RootedChains.root :: labels plus start S.retainedShifts :=
  pathForest_parent_mem _ _ _ _

theorem p_independent (S : D.Schedules) :
    det (asLinear (output plus start S.retainedShifts)) (asLinear S.pCoefficient) ≠ 0 := by
  have h := pathForest_det_ne RootedChains.root start S.terminalSideShifts S.earlierSideShifts
    (by decide)
  intro he
  apply h
  change det (asLinear S.pCoefficient) (asLinear (output plus start S.retainedShifts)) = 0
  unfold det at he ⊢
  have h₁ := Int.sub_eq_zero.mp he
  exact Int.sub_eq_zero.mpr (by simpa only [Int.mul_comm] using h₁.symm)

noncomputable def sideVertices (S : D.Schedules) (i : Fin (D.path.length + 1)) :
    List (O.BranchVertex b) :=
  List.ofFn (fun j => ((S.side i).vertex j).val)

theorem sideVertices_mem (S : D.Schedules) (i : Fin (D.path.length + 1)) (v : O.BranchVertex b) :
    v ∈ S.sideVertices i ↔ v = D.path.vertex i ∨ D.Side i v := by
  rw [sideVertices, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ((S.side i).vertex j).property
  · intro hv
    obtain ⟨j, hj⟩ := (S.side i).vertex.surjective ⟨v, hv⟩
    exact ⟨j, congrArg Subtype.val hj⟩

theorem sideVertices_attach (S : D.Schedules) {i : Fin (D.path.length + 1)} {v : O.BranchVertex b}
    (hv : v ∈ S.sideVertices i) : D.path.attachment v = i := by
  rcases (S.sideVertices_mem i v).mp hv with rfl | hSide
  · exact D.path.attachment_self i
  · exact hSide.2.1

noncomputable def retainedVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  (List.ofFn S.sideVertices).flatten

theorem retainedVertices_mem (S : D.Schedules) (v : O.BranchVertex b) :
    v ∈ S.retainedVertices ↔ D.Retained v := by
  rw [retainedVertices, List.mem_flatten]
  constructor
  · rintro ⟨batch, hBatch, hm⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hBatch
    rcases (S.sideVertices_mem i v).mp hm with rfl | hSide
    · exact D.path_retained i
    · exact hSide.1
  · intro hv
    obtain ⟨i, hi⟩ := D.retained_path_partition hv
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (S.sideVertices_mem i v).mpr (hi.elim
      (fun he => Or.inl he.symm) Or.inr)⟩

theorem retainedVertices_nodup (S : D.Schedules) : S.retainedVertices.Nodup := by
  rw [retainedVertices, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    apply List.nodup_ofFn.mpr
    intro j k he
    exact (S.side i).vertex.injective (Subtype.ext he)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hLt
    rw [List.getElem_ofFn, List.getElem_ofFn]
    apply List.disjoint_left.mpr
    intro w hw₁ hw₂
    have h₁ := S.sideVertices_attach hw₁
    have h₂ := S.sideVertices_attach hw₂
    have he := congrArg Fin.val (h₁.symm.trans h₂)
    change i = j at he
    omega

theorem v_shifts_ne_nil (S : D.Schedules) : S.belowV.shifts ≠ [] := by
  obtain ⟨w, hw⟩ := D.vInternal
  let u : O.BranchVertex b := ⟨w, O.child_branch_of D.v hw⟩
  have hChild : O.ChildOf u D.v := hw
  let q : (O.descendantRegion D.v).Vertex := ⟨u, ReflTransGen.single hChild⟩
  apply S.belowV.nonempty_shifts_of_mem_ne_center q
  intro he
  have hEq : u = D.v := congrArg Subtype.val he
  have hRank := childOf_rank hChild
  rw [hEq] at hRank
  omega

/-- The actual retained, z-subtree, v-subtree and residual regions provide
the chain and determinant hypotheses of the deepest-fork calculation. -/
theorem deepestFork_schedule_certificate (S : D.Schedules) {c : O.Branch} {n : ℕ}
    (C : O.IndexedBranch c n) (hn : 0 < n) :
    ∃ base : ℤ,
      let as := S.retainedShifts
      let zs := S.belowZ.shifts
      let vs := S.belowV.shifts
      let cs := C.shifts
      let k := S.residual.length
      let p := S.pCoefficient
      let vertices := 0 :: (forkForms as zs vs cs p k).map (evaluateFork base)
      let input := evaluateFork base (forkScale (output plus start cs).2 (oldLift start))
      vertices.Nodup ∧ (input :: deepestForkColours base as zs vs cs p k).Perm vertices := by
  obtain ⟨vFirst, vRest, hVList⟩ := List.exists_cons_of_ne_nil S.v_shifts_ne_nil
  have hCNe : C.shifts ≠ [] := by
    intro he
    have hSize := C.shifts_length
    simp [he] at hSize
    omega
  obtain ⟨cFirst, cRest, hCList⟩ := List.exists_cons_of_ne_nil hCNe
  have hV : EarlierParents [RootedChains.root] start (vFirst :: vRest) :=
    hVList ▸ S.belowV.shifts_earlier
  have hC : EarlierParents [RootedChains.root] start (cFirst :: cRest) :=
    hCList ▸ C.shifts_earlier
  simpa only [← hVList, ← hCList] using two_rooted_branches_deepest_fork
    S.retainedShifts S.belowZ.shifts vFirst vRest cFirst cRest S.pCoefficient S.residual.length
    S.retained_earlier S.belowZ.shifts_earlier hV hC S.p_mem S.p_independent

end Schedules

end DeepestForkChart

end Lax902677Proofs.RootedOrientation

end

/-! ## Deepest Fork Rows -/

section

/-!
Graph incidences and coefficient rows for the retained path and its side
forests in the deepest-fork construction.
-/

namespace Lax902677Proofs.RootedOrientation

open RootedChains SpineRows

namespace PathRows

variable {α : Type*}

structure Block (α : Type*) where
  center : α
  rows : List (Row α)
  shifts : List Coeff
  shiftEq : rows.map Row.shift = shifts
  labelEq : rows.map Row.label = labels plus start shifts

def Block.entries (B : Block α) : List (α × Coeff) :=
  (B.center, RootedChains.root) :: B.rows.map Row.childEntry

def Block.Actual (B : Block α) (childOf : α → α → Prop) : Prop :=
  ∀ row ∈ B.rows, childOf row.child row.parent ∧ row.parentEntry ∈ B.entries

def Row.relabel (p x : Coeff) (row : Row α) : Row α :=
  ⟨row.child, row.parent, rebase p x row.label, rebase p x row.shift⟩

def Block.relabelled (B : Block α) (p x : Coeff) : List (Row α) :=
  B.rows.map (Row.relabel p x)

theorem Block.relabelled_shifts (B : Block α) (p x : Coeff) :
    (B.relabelled p x).map Row.shift = B.shifts.map (rebase p x) := by
  unfold Block.relabelled
  rw [List.map_map, ← B.shiftEq, List.map_map]
  rfl

theorem Block.relabelled_labels (B : Block α) (p x : Coeff) :
    (B.relabelled p x).map Row.label = labels plus x (B.shifts.map (rebase p x)) := by
  rw [rebase_labels, ← B.labelEq, Block.relabelled, List.map_map, List.map_map]
  rfl

theorem Block.relabelled_children (B : Block α) (p x : Coeff) :
    (B.relabelled p x).map Row.child = B.rows.map Row.child := by
  rw [Block.relabelled, List.map_map]
  rfl

theorem Block.relabelled_actual {childOf : α → α → Prop} {B : Block α}
    (h : B.Actual childOf) (p x : Coeff) {row : Row α} (hr : row ∈ B.relabelled p x) :
    childOf row.child row.parent ∧
      row.parentEntry ∈ (B.center, p) :: (B.relabelled p x).map Row.childEntry := by
  obtain ⟨r, hMem, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hEdge, hParent⟩ := h r hMem
  refine ⟨hEdge, ?_⟩
  have hMap := List.mem_map_of_mem (f := fun entry : α × Coeff => (entry.1, rebase p x entry.2)) hParent
  simpa only [Block.entries, List.map_cons, rebase_root, Block.relabelled, List.map_map,
    Function.comp_def, Row.childEntry, Row.parentEntry, Row.relabel] using hMap

def terminal (B : Block α) : List (Block α) → Block α
  | [] => B
  | C :: rest => terminal C rest

def preceding (B : Block α) : List (Block α) → List (List Coeff)
  | [] => []
  | C :: rest => B.shifts :: preceding C rest

def rows (B : Block α) (p x : Coeff) : List (Block α) → List (Row α)
  | [] => B.relabelled p x
  | C :: rest =>
    let q := output plus x (B.shifts.map (rebase p x))
    B.relabelled p x ++ ⟨C.center, B.center, q, p⟩ :: rows C q (plus q p) rest

def entries (B : Block α) (p x : Coeff) (rest : List (Block α)) : List (α × Coeff) :=
  (B.center, p) :: (rows B p x rest).map Row.childEntry

def Actual (childOf : α → α → Prop) (B : Block α) : List (Block α) → Prop
  | [] => B.Actual childOf
  | C :: rest => B.Actual childOf ∧ childOf C.center B.center ∧ Actual childOf C rest

theorem rows_shifts (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    (rows B p x rest).map Row.shift =
      pathForestShifts p x (terminal B rest).shifts (preceding B rest) := by
  induction rest generalizing B p x with
  | nil => exact B.relabelled_shifts p x
  | cons C rest ih =>
    simp only [rows, List.map_append, List.map_cons, B.relabelled_shifts, ih, terminal, preceding,
      pathForestShifts, List.append_assoc, List.singleton_append]

theorem rows_labels (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    (rows B p x rest).map Row.label =
      labels plus x (pathForestShifts p x (terminal B rest).shifts (preceding B rest)) := by
  induction rest generalizing B p x with
  | nil => exact B.relabelled_labels p x
  | cons C rest ih =>
    simp only [rows, List.map_append, List.map_cons, B.relabelled_labels, ih, terminal, preceding,
      pathForestShifts, chain_labels_append, labels, List.append_assoc, List.singleton_append]

theorem rows_children (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    B.center :: (rows B p x rest).map Row.child =
      ((B :: rest).map (fun C => C.center :: C.rows.map Row.child)).flatten := by
  induction rest generalizing B p x with
  | nil => simp only [rows, B.relabelled_children, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]
  | cons C rest ih =>
    simp only [rows, List.map_append, List.map_cons, B.relabelled_children, List.flatten_cons,
      List.cons_append]
    have h := ih C (output plus x (B.shifts.map (rebase p x)))
      (plus (output plus x (B.shifts.map (rebase p x))) p)
    rw [List.map_cons, List.flatten_cons, List.cons_append] at h
    exact congrArg (fun l => B.center :: (B.rows.map Row.child ++ l)) h

theorem rows_actual {childOf : α → α → Prop} (B : Block α) (p x : Coeff) (rest : List (Block α))
    (h : Actual childOf B rest) {row : Row α} (hr : row ∈ rows B p x rest) :
    childOf row.child row.parent ∧ row.parentEntry ∈ entries B p x rest := by
  induction rest generalizing B p x with
  | nil => exact B.relabelled_actual h p x hr
  | cons C rest ih =>
    obtain ⟨hB, hStep, hC⟩ := h
    rw [rows, List.mem_append, List.mem_cons] at hr
    rcases hr with hLeft | rfl | hRight
    · obtain ⟨hEdge, hParent⟩ := B.relabelled_actual hB p x hLeft
      refine ⟨hEdge, ?_⟩
      rw [entries, rows, List.map_append, ← List.cons_append]
      exact List.mem_append_left _ hParent
    · exact ⟨hStep, List.mem_cons_self⟩
    · let q := output plus x (B.shifts.map (rebase p x))
      obtain ⟨hEdge, hParent⟩ := ih C q (plus q p) hC hRight
      refine ⟨hEdge, List.mem_cons_of_mem _ ?_⟩
      rw [rows, List.map_append, List.map_cons]
      exact List.mem_append_right _ hParent

theorem terminal_entry (B : Block α) (p x : Coeff) (rest : List (Block α)) :
    ((terminal B rest).center, pathForestParent p x (preceding B rest)) ∈ entries B p x rest := by
  induction rest generalizing B p x with
  | nil => exact List.mem_cons_self
  | cons C rest ih =>
    apply List.mem_cons_of_mem
    rw [rows, List.map_append, List.map_cons]
    apply List.mem_append_right
    exact ih C _ _

theorem actual_ofFn (childOf : α → α → Prop) {n : ℕ} (block : Fin (n + 1) → Block α)
    (hLocal : ∀ i, (block i).Actual childOf)
    (hStep : ∀ i : Fin n, childOf (block i.succ).center (block i.castSucc).center) :
    Actual childOf (block 0) (List.ofFn (fun i : Fin n => block i.succ)) := by
  induction n with
  | zero => simpa only [List.ofFn_zero, Actual] using hLocal 0
  | succ n ih =>
    rw [List.ofFn_succ, Actual]
    exact ⟨hLocal 0, hStep 0, ih (block ∘ Fin.succ)
      (fun i => hLocal i.succ) (fun i => hStep i.succ)⟩

theorem preceding_ofFn {n : ℕ} (block : Fin (n + 1) → Block α) :
    preceding (block 0) (List.ofFn (fun i : Fin n => block i.succ)) =
      List.ofFn (fun i : Fin n => (block i.castSucc).shifts) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, preceding]
    exact congrArg (List.cons (block 0).shifts) (ih (block ∘ Fin.succ))

theorem terminal_ofFn {n : ℕ} (block : Fin (n + 1) → Block α) :
    terminal (block 0) (List.ofFn (fun i : Fin n => block i.succ)) = block (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, terminal]
    exact ih (block ∘ Fin.succ)

end PathRows

variable {V : Type*} {G : SimpleGraph V} {g : V} {O : RootedOrientation G g} {b : O.Branch}

namespace ParentRegion.Indexed

open PathRows

variable {R : O.ParentRegion b} {n : ℕ}

def graphBlock (C : R.Indexed n) : PathRows.Block (O.BranchVertex b) where
  center := R.center
  rows := List.ofFn (fun i : Fin n =>
    ⟨(C.vertex i.succ).val, (C.vertex (C.parentIndex i)).val,
      C.coeffAt i.succ, C.coeffAt (C.parentIndex i)⟩)
  shifts := C.shifts
  shiftEq := by simpa only [List.map_ofFn, Function.comp_def] using C.shifts_in_order
  labelEq := by simpa only [List.map_ofFn, Function.comp_def] using C.properCoefficients_in_order

theorem graphBlock_entry (C : R.Indexed n) (i : Fin (n + 1)) :
    ((C.vertex i).val, C.coeffAt i) ∈ C.graphBlock.entries := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [C.first, C.coeffAt_root]
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [graphBlock, List.map_ofFn]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩

theorem graphBlock_actual (C : R.Indexed n) : C.graphBlock.Actual O.ChildOf := by
  intro row hRow
  unfold graphBlock at hRow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hRow
  exact ⟨C.parentActual i, C.graphBlock_entry (C.parentIndex i)⟩

theorem graphBlock_vertices (C : R.Indexed n) :
    C.graphBlock.center :: C.graphBlock.rows.map Row.child = List.ofFn (fun i => (C.vertex i).val) := by
  rw [List.ofFn_succ]
  change R.center :: _ = (C.vertex 0).val :: _
  rw [C.first]
  simp only [graphBlock, List.map_ofFn, Function.comp_def, ParentRegion.rootVertex]

end ParentRegion.Indexed

namespace DeepestForkChart.Schedules

open PathRows

variable {D : O.DeepestForkChart b}

noncomputable def block (S : D.Schedules) (i : Fin (D.path.length + 1)) :
    PathRows.Block (O.BranchVertex b) :=
  (S.side i).graphBlock

noncomputable def laterBlocks (S : D.Schedules) : List (PathRows.Block (O.BranchVertex b)) :=
  List.ofFn (fun i : Fin D.path.length => S.block i.succ)

noncomputable def retainedRows (S : D.Schedules) : List (Row (O.BranchVertex b)) :=
  PathRows.rows (S.block 0) RootedChains.root start S.laterBlocks

noncomputable def retainedEntries (S : D.Schedules) : List (O.BranchVertex b × Coeff) :=
  PathRows.entries (S.block 0) RootedChains.root start S.laterBlocks

theorem retainedRows_shifts (S : D.Schedules) :
    S.retainedRows.map Row.shift = S.retainedShifts := by
  unfold retainedRows retainedShifts
  rw [PathRows.rows_shifts, laterBlocks, PathRows.preceding_ofFn, PathRows.terminal_ofFn]
  rfl

theorem retainedRows_labels (S : D.Schedules) :
    S.retainedRows.map Row.label = labels plus start S.retainedShifts := by
  unfold retainedRows retainedShifts
  rw [PathRows.rows_labels, laterBlocks, PathRows.preceding_ofFn, PathRows.terminal_ofFn]
  rfl

theorem retainedEntries_coeffs (S : D.Schedules) :
    S.retainedEntries.map Prod.snd = RootedChains.root :: labels plus start S.retainedShifts := by
  unfold retainedEntries PathRows.entries
  rw [List.map_cons, List.map_map]
  exact congrArg (List.cons RootedChains.root) S.retainedRows_labels

theorem retainedEntries_cover (S : D.Schedules) :
    S.retainedEntries.map Prod.fst = S.retainedVertices := by
  unfold retainedEntries PathRows.entries
  rw [List.map_cons, List.map_map]
  change (S.block 0).center :: S.retainedRows.map Row.child = S.retainedVertices
  rw [retainedRows, PathRows.rows_children]
  unfold retainedVertices
  have h : S.block 0 :: S.laterBlocks = List.ofFn S.block := by
    rw [laterBlocks, List.ofFn_succ]
  rw [h, List.map_ofFn]
  apply congrArg (List.flatten ∘ List.ofFn)
  funext i
  exact (S.side i).graphBlock_vertices

theorem retainedEntries_p (S : D.Schedules) : (D.p, S.pCoefficient) ∈ S.retainedEntries := by
  have hm := PathRows.terminal_entry (S.block 0) RootedChains.root start S.laterBlocks
  rw [laterBlocks, PathRows.preceding_ofFn, PathRows.terminal_ofFn] at hm
  change (D.path.vertex (Fin.last D.path.length), S.pCoefficient) ∈ S.retainedEntries at hm
  rwa [D.path.last] at hm

theorem retainedEntries_root (S : D.Schedules) :
    (O.branchRoot b, RootedChains.root) ∈ S.retainedEntries := by
  have h : (S.block 0).center = O.branchRoot b := D.path.first
  rw [← h]
  exact List.mem_cons_self

private theorem colours_zip (x : Coeff) (shifts : List Coeff) :
    colours plus x shifts = List.zipWith plus (labels plus x shifts) shifts := by
  induction shifts generalizing x with
  | nil => rfl
  | cons p xs ih => simp [colours, labels, ih]

theorem retainedRows_colours (S : D.Schedules) :
    S.retainedRows.map (fun row => plus row.label row.shift) = colours plus start S.retainedShifts := by
  rw [colours_zip, ← S.retainedRows_labels, ← S.retainedRows_shifts]
  induction S.retainedRows with
  | nil => rfl
  | cons row tail ih => simp only [List.map_cons, List.zipWith_cons_cons, ← ih]

theorem retainedEntries_vertices (S : D.Schedules) :
    O.branchRoot b :: S.retainedRows.map Row.child = S.retainedVertices := by
  rw [← S.retainedEntries_cover, retainedEntries, PathRows.entries, List.map_cons, List.map_map]
  have h : (S.block 0).center = O.branchRoot b := D.path.first
  rw [h]
  rfl

theorem retainedRows_actual (S : D.Schedules) {row : Row (O.BranchVertex b)}
    (hr : row ∈ S.retainedRows) :
    O.ChildOf row.child row.parent ∧ row.parentEntry ∈ S.retainedEntries ∧ row.childEntry ∈ S.retainedEntries := by
  have hActual := PathRows.actual_ofFn O.ChildOf S.block
    (fun i => (S.side i).graphBlock_actual) (fun i => D.path.step i)
  obtain ⟨hEdge, hParent⟩ := PathRows.rows_actual (S.block 0) RootedChains.root start S.laterBlocks hActual hr
  exact ⟨hEdge, hParent, List.mem_cons_of_mem _ (List.mem_map_of_mem hr)⟩

end DeepestForkChart.Schedules

end Lax902677Proofs.RootedOrientation

end
