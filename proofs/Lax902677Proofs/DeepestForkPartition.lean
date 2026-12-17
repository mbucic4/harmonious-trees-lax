import Lax902677Proofs.SpinePartition

/-!
The descendant regions and parent relations at a deepest fork.
-/

namespace Lax902677Proofs.RootedOrientation

open Relation

variable {V : Type*} {G : SimpleGraph V} {root : V}

def ChildOf (O : RootedOrientation G root) {b : O.Branch} (v p : O.BranchVertex b) : Prop :=
  O.parent v.val = p.val.val

abbrev Descends (O : RootedOrientation G root) {b : O.Branch} (v a : O.BranchVertex b) : Prop :=
  Relation.ReflTransGen O.ChildOf v a

variable {O : RootedOrientation G root} {b : O.Branch}

theorem childOf_right_unique : Relator.RightUnique (O.ChildOf (b := b)) := by
  intro v u w hu hw
  exact Subtype.ext (Subtype.ext (hu.symm.trans hw))

theorem childOf_rank {u v : O.BranchVertex b} (h : O.ChildOf u v) :
    O.branchRank v + 1 = O.branchRank u := by
  have hd := O.parentDistance u.val
  rw [show O.parent u.val = v.val.val from h] at hd
  exact hd

theorem descends_rank_le {u v : O.BranchVertex b} (h : O.Descends u v) :
    O.branchRank v ≤ O.branchRank u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hChild ih =>
    have hRank := childOf_rank hChild
    omega

theorem descends_rank_lt {u v : O.BranchVertex b} (h : O.Descends u v) (hne : u ≠ v) :
    O.branchRank v < O.branchRank u := by
  rcases h.cases_tail with he | ⟨w, hw, hChild⟩
  · exact (hne he.symm).elim
  · have h₁ := descends_rank_le hw
    have h₂ := childOf_rank hChild
    omega

theorem descends_ancestors_comparable {v u w : O.BranchVertex b}
    (hu : O.Descends v u) (hw : O.Descends v w) :
    O.Descends u w ∨ O.Descends w u := hu.total_of_right_unique childOf_right_unique hw

theorem descends_ancestor_unique_at_rank {v u w : O.BranchVertex b}
    (hu : O.Descends v u) (hw : O.Descends v w) (hRank : O.branchRank u = O.branchRank w) : u = w := by
  by_contra hne
  rcases descends_ancestors_comparable hu hw with h | h
  · have := descends_rank_lt h hne
    omega
  · have := descends_rank_lt h (fun he => hne he.symm)
    omega

theorem internal_of_proper_descendant {u v : O.BranchVertex b}
    (h : O.Descends u v) (hne : u ≠ v) : O.Internal v.val.val := by
  rcases h.cases_tail with he | ⟨w, _, hChild⟩
  · exact (hne he.symm).elim
  · exact ⟨w.val, hChild⟩

theorem descends_parent {u v : O.BranchVertex b} (hu : O.Descends u v) (hne : u ≠ v)
    {p : O.BranchVertex b} (hp : O.ChildOf u p) : O.Descends p v := by
  rcases hu.cases_head with he | ⟨w, hw, hwv⟩
  · exact (hne he).elim
  · exact childOf_right_unique hw hp ▸ hwv

theorem branch_descends_root (O : RootedOrientation G root) {b : O.Branch}
    (v : O.BranchVertex b) : O.Descends v (O.branchRoot b) := by
  suffices ∀ (n : ℕ) (v : O.BranchVertex b), O.branchRank v = n → O.Descends v (O.branchRoot b) from
    this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    by_cases he : w = O.branchRoot b
    · exact he ▸ ReflTransGen.refl
    · let p := O.branchParent w (O.parent_ne_root_of_ne_branchRoot he)
      have hChild : O.ChildOf w p := rfl
      have hRank := childOf_rank hChild
      exact ReflTransGen.head hChild (ih (O.branchRank p) (by omega) p rfl)

theorem descends_ancestor_at_rank {v a : O.BranchVertex b} (h : O.Descends v a)
    (d : ℕ) (hLow : O.branchRank a ≤ d) (hHigh : d ≤ O.branchRank v) :
    ∃ w : O.BranchVertex b, O.Descends v w ∧ O.Descends w a ∧ O.branchRank w = d := by
  suffices ∀ n : ℕ, ∀ u : O.BranchVertex b, O.branchRank u = n → O.Descends u a → d ≤ n →
      ∃ w : O.BranchVertex b, O.Descends u w ∧ O.Descends w a ∧ O.branchRank w = d from
    this _ v rfl h hHigh
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hRank hDesc hLe
    by_cases he : d = n
    · exact ⟨u, ReflTransGen.refl, hDesc, hRank.trans he.symm⟩
    · rcases hDesc.cases_head with hea | ⟨p, hp, hpa⟩
      · rw [hea] at hRank
        omega
      · have hNew := childOf_rank hp
        obtain ⟨w, hpw, hwa, hw⟩ := ih (O.branchRank p) (by omega) p rfl hpa (by omega)
        exact ⟨w, ReflTransGen.head hp hpw, hwa, hw⟩

structure RankedPath (O : RootedOrientation G root) {b : O.Branch} (p : O.BranchVertex b) where
  length : ℕ
  vertex : Fin (length + 1) → O.BranchVertex b
  first : vertex 0 = O.branchRoot b
  last : vertex (Fin.last length) = p
  reaches : ∀ i, O.Descends p (vertex i)
  rank : ∀ i, O.branchRank (vertex i) = i.val + 1
  step : ∀ i : Fin length, O.ChildOf (vertex i.succ) (vertex i.castSucc)

noncomputable def rankedPath (O : RootedOrientation G root) {b : O.Branch}
    (p : O.BranchVertex b) : O.RankedPath p := by
  have hRoot := O.branch_descends_root p
  have hRootRank := O.branchRoot_rank b
  have hLow := descends_rank_le hRoot
  let depth := O.branchRank p - 1
  have hDepth : depth + 1 = O.branchRank p := by dsimp [depth]; omega
  have hex (i : Fin (depth + 1)) :
      ∃ w : O.BranchVertex b, O.Descends p w ∧ O.Descends w (O.branchRoot b) ∧
        O.branchRank w = i.val + 1 :=
    descends_ancestor_at_rank hRoot _ (by omega) (by have h := i.isLt; omega)
  let path (i : Fin (depth + 1)) := (hex i).choose
  have hPrev (i : Fin (depth + 1)) : O.Descends p (path i) := (hex i).choose_spec.1
  have hRank (i : Fin (depth + 1)) : O.branchRank (path i) = i.val + 1 := (hex i).choose_spec.2.2
  refine ⟨depth, path, ?_, ?_, hPrev, hRank, ?_⟩
  · apply descends_ancestor_unique_at_rank (hPrev 0) hRoot
    rw [hRank, hRootRank]
    rfl
  · apply descends_ancestor_unique_at_rank (hPrev _) (ReflTransGen.refl (a := p))
    rw [hRank, Fin.val_last, hDepth]
  · intro i
    have hNe : path i.succ ≠ O.branchRoot b := by
      intro he
      have h := hRank i.succ
      rw [he, hRootRank, Fin.val_succ] at h
      omega
    let q := O.branchParent (path i.succ) (O.parent_ne_root_of_ne_branchRoot hNe)
    have hChild : O.ChildOf (path i.succ) q := rfl
    have hEq : q = path i.castSucc := by
      apply descends_ancestor_unique_at_rank (ReflTransGen.tail (hPrev i.succ) hChild)
        (hPrev i.castSucc)
      have h := childOf_rank hChild
      rw [hRank, Fin.val_succ] at h
      rw [hRank, Fin.val_castSucc]
      omega
    exact hEq ▸ hChild

namespace RankedPath

variable {p : O.BranchVertex b}

noncomputable def ancestorIndices (P : O.RankedPath p) (w : O.BranchVertex b) :
    Finset (Fin (P.length + 1)) := by
  classical
  exact Finset.univ.filter fun i => O.Descends w (P.vertex i)

private theorem mem_ancestorIndices (P : O.RankedPath p) (w : O.BranchVertex b)
    (i : Fin (P.length + 1)) : i ∈ P.ancestorIndices w ↔ O.Descends w (P.vertex i) := by
  classical
  simp [ancestorIndices]

theorem ancestorIndices_nonempty (P : O.RankedPath p) (w : O.BranchVertex b) :
    (P.ancestorIndices w).Nonempty := by
  refine ⟨0, (P.mem_ancestorIndices w 0).mpr ?_⟩
  rw [P.first]
  exact O.branch_descends_root w

/-- The deepest vertex of the distinguished path that is an ancestor of w. -/
noncomputable def attachment (P : O.RankedPath p) (w : O.BranchVertex b) :
    Fin (P.length + 1) :=
  (P.ancestorIndices w).max' (P.ancestorIndices_nonempty w)

theorem descends_attachment (P : O.RankedPath p) (w : O.BranchVertex b) :
    O.Descends w (P.vertex (P.attachment w)) :=
  (P.mem_ancestorIndices _ _).mp (Finset.max'_mem _ _)

theorem le_attachment (P : O.RankedPath p) {w : O.BranchVertex b} {i : Fin (P.length + 1)}
    (hi : O.Descends w (P.vertex i)) : i ≤ P.attachment w :=
  Finset.le_max' _ _ ((P.mem_ancestorIndices _ _).mpr hi)

theorem attachment_self (P : O.RankedPath p) (i : Fin (P.length + 1)) :
    P.attachment (P.vertex i) = i := by
  apply le_antisymm
  · have hRank := descends_rank_le (P.descends_attachment (P.vertex i))
    rw [P.rank, P.rank] at hRank
    exact (show (P.attachment (P.vertex i)).val ≤ i.val by omega)
  · exact P.le_attachment ReflTransGen.refl

theorem attachment_of_child_off_path (P : O.RankedPath p) {w q : O.BranchVertex b}
    (hChild : O.ChildOf w q) (hOff : w ≠ P.vertex (P.attachment w)) :
    P.attachment q = P.attachment w := by
  apply le_antisymm
  · apply P.le_attachment
    exact ReflTransGen.head hChild (P.descends_attachment q)
  · exact P.le_attachment (descends_parent (P.descends_attachment w) hOff hChild)

end RankedPath

structure DeepestForkChart (O : RootedOrientation G root) (b : O.Branch) where
  p : O.BranchVertex b
  u : O.BranchVertex b
  v : O.BranchVertex b
  z : O.BranchVertex b
  uNeV : u ≠ v
  uChild : O.ChildOf u p
  vChild : O.ChildOf v p
  zChild : O.ChildOf z u
  vInternal : O.Internal v.val.val
  otherChildLeaf : ∀ w : O.BranchVertex b, O.ChildOf w u → w ≠ z → ¬ O.Internal w.val.val

theorem exists_deepestForkChart [Finite V] (O : RootedOrientation G root) (b : O.Branch)
    (hFork : ∃ w : O.BranchVertex b, O.Fork w.val.val) : Nonempty (O.DeepestForkChart b) := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let region := Set.range (fun w : O.BranchVertex b => w.val.val)
  have hClosed : ∀ w : {v : V // v ≠ root}, O.parent w ∈ region → w.val ∈ region := by
    rintro w ⟨v, hv⟩
    exact ⟨⟨w, O.child_branch_of v hv.symm⟩, rfl⟩
  obtain ⟨w, hw⟩ := hFork
  obtain ⟨pVal, ⟨p, rfl⟩, ⟨u', v', hUne, hu, hv, huInternal, hvInternal⟩, hNoFork⟩ :=
    O.exists_deepest_fork region hClosed ⟨w.val.val, ⟨w, rfl⟩, hw⟩
  let u : O.BranchVertex b := ⟨u', O.child_branch_of p hu⟩
  let v : O.BranchVertex b := ⟨v', O.child_branch_of p hv⟩
  obtain ⟨z', hz, hOther⟩ := O.select_child huInternal (hNoFork u' hu)
  let z : O.BranchVertex b := ⟨z', O.child_branch_of u hz⟩
  refine ⟨⟨p, u, v, z, fun he => hUne (congrArg Subtype.val he), hu, hv, hz, hvInternal, ?_⟩⟩
  intro x hx hne
  exact hOther x.val hx (fun he => hne (Subtype.ext he))

namespace DeepestForkChart

def Retained (D : O.DeepestForkChart b) (w : O.BranchVertex b) : Prop :=
  ¬ O.Descends w D.u ∧ ¬ O.Descends w D.v

def ProperBelow (O : RootedOrientation G root) {b : O.Branch} (a w : O.BranchVertex b) : Prop :=
  O.Descends w a ∧ w ≠ a

def ResidualLeaf (D : O.DeepestForkChart b) (w : O.BranchVertex b) : Prop :=
  O.ChildOf w D.u ∧ w ≠ D.z

theorem p_retained (D : O.DeepestForkChart b) : D.Retained D.p := by
  constructor <;> intro h
  · have h₁ := childOf_rank D.uChild
    have h₂ := descends_rank_le h
    omega
  · have h₁ := childOf_rank D.vChild
    have h₂ := descends_rank_le h
    omega

theorem retained_ancestor (D : O.DeepestForkChart b) {w a : O.BranchVertex b}
    (hwa : O.Descends w a) (hw : D.Retained w) : D.Retained a :=
  ⟨fun h => hw.1 (hwa.trans h), fun h => hw.2 (hwa.trans h)⟩

theorem root_retained (D : O.DeepestForkChart b) : D.Retained (O.branchRoot b) :=
  D.retained_ancestor (O.branch_descends_root D.p) D.p_retained

protected noncomputable def path (D : O.DeepestForkChart b) : O.RankedPath D.p :=
  O.rankedPath D.p

def Side (D : O.DeepestForkChart b) (i : Fin (D.path.length + 1)) (w : O.BranchVertex b) : Prop :=
  D.Retained w ∧ D.path.attachment w = i ∧ w ≠ D.path.vertex i

theorem path_retained (D : O.DeepestForkChart b) (i : Fin (D.path.length + 1)) :
    D.Retained (D.path.vertex i) :=
  D.retained_ancestor (D.path.reaches i) D.p_retained

theorem retained_path_partition (D : O.DeepestForkChart b) {w : O.BranchVertex b}
    (h : D.Retained w) : ∃ i, D.path.vertex i = w ∨ D.Side i w := by
  let i := D.path.attachment w
  by_cases he : D.path.vertex i = w
  · exact ⟨i, Or.inl he⟩
  · exact ⟨i, Or.inr ⟨h, rfl, fun hEq => he hEq.symm⟩⟩

theorem side_excludes_path (D : O.DeepestForkChart b) {i j : Fin (D.path.length + 1)}
    {w : O.BranchVertex b} (hw : D.Side i w) : w ≠ D.path.vertex j := by
  rintro rfl
  have he := (D.path.attachment_self j).symm.trans hw.2.1
  exact hw.2.2 (congrArg D.path.vertex he)

theorem side_parent (D : O.DeepestForkChart b) {i : Fin (D.path.length + 1)}
    {w q : O.BranchVertex b} (hw : D.Side i w) (hChild : O.ChildOf w q) :
    q = D.path.vertex i ∨ D.Side i q := by
  by_cases he : q = D.path.vertex i
  · exact Or.inl he
  · have hOff : w ≠ D.path.vertex (D.path.attachment w) := D.side_excludes_path hw
    have hAttach := (D.path.attachment_of_child_off_path hChild hOff).trans hw.2.1
    exact Or.inr ⟨D.retained_ancestor (ReflTransGen.single hChild) hw.1, hAttach, he⟩

theorem subtrees_disjoint (D : O.DeepestForkChart b) {w : O.BranchVertex b}
    (hu : O.Descends w D.u) (hv : O.Descends w D.v) : False := by
  have hrU := childOf_rank D.uChild
  have hrV := childOf_rank D.vChild
  exact D.uNeV (descends_ancestor_unique_at_rank hu hv (by omega))

theorem residual_leaf (D : O.DeepestForkChart b) {w : O.BranchVertex b} (h : D.ResidualLeaf w) :
    ¬ O.Internal w.val.val :=
  D.otherChildLeaf w h.1 h.2

theorem below_u_partition (D : O.DeepestForkChart b) {w : O.BranchVertex b}
    (h : O.Descends w D.u) : w = D.u ∨ O.Descends w D.z ∨ D.ResidualLeaf w := by
  rcases h.cases_tail with h | ⟨x, hx, hChild⟩
  · exact Or.inl h.symm
  by_cases he : x = D.z
  · exact Or.inr (Or.inl (he ▸ hx))
  · have hxLeaf := D.otherChildLeaf x hChild he
    have hw : w = x := by
      by_contra hne
      exact hxLeaf (internal_of_proper_descendant hx hne)
    exact Or.inr (Or.inr (hw.symm ▸ ⟨hChild, he⟩))

/-- All vertices belong to the retained branch, one of the two subsequent
subtrees, a residual leaf, or one of the three special vertices. -/
theorem partition (D : O.DeepestForkChart b) (w : O.BranchVertex b) :
    D.Retained w ∨ ProperBelow O D.z w ∨ ProperBelow O D.v w ∨ D.ResidualLeaf w ∨
      w = D.u ∨ w = D.z ∨ w = D.v := by
  classical
  by_cases hu : O.Descends w D.u
  · rcases D.below_u_partition hu with h | hz | hl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · by_cases he : w = D.z
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
      · exact Or.inr (Or.inl ⟨hz, he⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hl)))
  · by_cases hv : O.Descends w D.v
    · by_cases he : w = D.v
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr he)))))
      · exact Or.inr (Or.inr (Or.inl ⟨hv, he⟩))
    · exact Or.inl ⟨hu, hv⟩

end DeepestForkChart

structure ParentRegion (O : RootedOrientation G root) (b : O.Branch) where
  center : O.BranchVertex b
  contains : O.BranchVertex b → Prop
  centerMem : contains center
  descendsCenter : ∀ w, contains w → O.Descends w center
  parentMem : ∀ {w q}, contains w → w ≠ center → O.ChildOf w q → contains q

def descendantRegion (O : RootedOrientation G root) {b : O.Branch} (a : O.BranchVertex b) :
    O.ParentRegion b :=
  ⟨a, fun v => O.Descends v a, ReflTransGen.refl, fun _ h => h,
    fun hw hNe hChild => descends_parent hw hNe hChild⟩

noncomputable def DeepestForkChart.sideRegion (D : O.DeepestForkChart b) (i : Fin (D.path.length + 1)) :
    O.ParentRegion b where
  center := D.path.vertex i
  contains w := w = D.path.vertex i ∨ D.Side i w
  centerMem := Or.inl rfl
  descendsCenter w hw := by
    rcases hw with h | h
    · exact h.symm ▸ ReflTransGen.refl
    · simpa only [h.2.1] using D.path.descends_attachment w
  parentMem hw hNe hChild := by
    exact D.side_parent (hw.resolve_left hNe) hChild

namespace ParentRegion

open RootedChains

abbrev Vertex (R : O.ParentRegion b) := {w : O.BranchVertex b // R.contains w}

def rootVertex (R : O.ParentRegion b) : R.Vertex := ⟨R.center, R.centerMem⟩

theorem center_rank_lt (R : O.ParentRegion b) (w : R.Vertex) (hne : w ≠ R.rootVertex) :
    O.branchRank R.center < O.branchRank w.val :=
  descends_rank_lt (R.descendsCenter w.val w.property) (fun he => hne (Subtype.ext he))

def parentVertex (R : O.ParentRegion b) (w : R.Vertex) (hne : w ≠ R.rootVertex) : R.Vertex := by
  have hNotBranchRoot : w.val ≠ O.branchRoot b := by
    intro h
    have hlt := R.center_rank_lt w hne
    rw [h] at hlt
    have hle := descends_rank_le (O.branch_descends_root R.center)
    omega
  let p := O.branchParent w.val (O.parent_ne_root_of_ne_branchRoot hNotBranchRoot)
  exact ⟨p, R.parentMem w.property (fun he => hne (Subtype.ext he)) (show O.ChildOf w.val p from rfl)⟩

theorem parentVertex_child (R : O.ParentRegion b) (w : R.Vertex) (hne : w ≠ R.rootVertex) :
    O.ChildOf w.val (R.parentVertex w hne).val := rfl

structure Indexed (R : O.ParentRegion b) (n : ℕ) where
  vertex : Fin (n + 1) ≃ R.Vertex
  first : vertex 0 = R.rootVertex
  parentIndex : Fin n → Fin (n + 1)
  parentEarlier : ∀ i, parentIndex i < i.succ
  parentActual : ∀ i, O.ChildOf (vertex i.succ).val (vertex (parentIndex i)).val

noncomputable def indexed (R : O.ParentRegion b) (n : ℕ) [Fintype R.Vertex]
    (hCard : Fintype.card R.Vertex = n + 1) : R.Indexed n := by
  let rank (w : R.Vertex) := O.branchRank w.val
  let order := increasingEnumeration rank
  let enumeration := (finCongr hCard.symm).trans order
  have hFirst : enumeration 0 = R.rootVertex := by
    by_contra hNe
    have hStrict := R.center_rank_lt (enumeration 0) hNe
    have hi : (finCongr hCard.symm) 0 ≤ order.symm R.rootVertex := Nat.zero_le _
    have hLe := increasingEnumeration_monotone rank hi
    have hLe' : O.branchRank (enumeration 0).val ≤ O.branchRank R.center := by
      simpa [order, enumeration, rank, Function.comp_apply, rootVertex] using hLe
    exact (not_le_of_gt hStrict) hLe'
  have hNe (i : Fin n) : enumeration i.succ ≠ R.rootVertex := by
    intro he
    exact i.succ_ne_zero (enumeration.injective (he.trans hFirst.symm))
  let idx (i : Fin n) := enumeration.symm (R.parentVertex (enumeration i.succ) (hNe i))
  refine ⟨enumeration, hFirst, idx, ?_, ?_⟩
  · intro i
    have hR := childOf_rank (R.parentVertex_child (enumeration i.succ) (hNe i))
    have hLt : rank (R.parentVertex (enumeration i.succ) (hNe i)) < rank (enumeration i.succ) := by
      dsimp [rank]
      omega
    have hIndex := increasingEnumeration_earlier (rank := rank) hLt
    rw [show order.symm (enumeration i.succ) = (finCongr hCard.symm) i.succ by simp [enumeration]] at hIndex
    exact hIndex
  · intro i
    have he : enumeration (idx i) = R.parentVertex (enumeration i.succ) (hNe i) :=
      enumeration.apply_symm_apply _
    rw [he]
    exact R.parentVertex_child _ _

namespace Indexed

variable {R : O.ParentRegion b} {n : ℕ}

def indices (C : R.Indexed n) : List ℕ := List.ofFn (fun i => (C.parentIndex i).val)

theorem indices_valid (C : R.Indexed n) : ValidParents 1 C.indices := by
  apply validParents_ofFn
  intro i
  have h : (C.parentIndex i).val < i.succ.val := C.parentEarlier i
  simp only [Fin.val_succ] at h
  omega

def shifts (C : R.Indexed n) : List Coeff :=
  scheduleShifts [RootedChains.root] start C.indices

theorem shifts_earlier (C : R.Indexed n) : EarlierParents [RootedChains.root] start C.shifts :=
  scheduleShifts_earlier C.indices_valid (fun _ h => h)

@[simp] theorem shifts_length (C : R.Indexed n) : C.shifts.length = n := by
  simp [shifts, scheduleShifts_length, indices]

end Indexed

theorem exists_indexed [Finite V] (R : O.ParentRegion b) :
    ∃ n : ℕ, Nonempty (R.Indexed n) := by
  classical
  let : Fintype R.Vertex := Fintype.ofFinite _
  let : Nonempty R.Vertex := ⟨R.rootVertex⟩
  have hPos : 0 < Fintype.card R.Vertex := Fintype.card_pos
  let n := Fintype.card R.Vertex - 1
  exact ⟨n, ⟨R.indexed n (by dsimp [n]; omega)⟩⟩

end ParentRegion

end Lax902677Proofs.RootedOrientation
