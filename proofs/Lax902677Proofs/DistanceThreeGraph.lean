import Lax902677Proofs.StrictPairGraph
import Lax902677Proofs.TwoChainGraph

/-! ## Distance Three Partition -/

section

/-!
The two single-tree groups, signed forest regions and fixed vertices when the
second zero is a child of one of the two branch roots.
-/

namespace Lax902677Proofs.RootedOrientation

open Relation StrictPairChart

variable {W : Type*} {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

local notation "Node" => {v : W // v ≠ p}

structure DistanceThreeChart (O : RootedOrientation H p) where
  u : O.Branch
  v : O.Branch
  uNeV : u ≠ v
  x : Node
  xChild : O.parent x = u.val.val
  first : Node
  second : Node
  firstNeSecond : first ≠ second
  firstChild : O.parent first = x.val
  secondChild : O.parent second = x.val
  firstInternal : O.Internal first.val
  secondInternal : O.Internal second.val

namespace DistanceThreeChart

theorem exists_chart (u v : O.Branch) (hne : u ≠ v) (x : Node)
    (hParent : O.parent x = u.val.val) (hf : O.Fork x.val) : Nonempty (O.DistanceThreeChart) := by
  obtain ⟨a, b, hab, ha, hb, haInt, hbInt⟩ := hf
  exact ⟨⟨u, v, hne, x, hParent, a, b, hab, ha, hb, haInt, hbInt⟩⟩

def Extra (C : O.DistanceThreeChart) (w : Node) : Prop :=
  O.parent w = C.x.val ∧ w ≠ C.first ∧ w ≠ C.second

def Fixed (C : O.DistanceThreeChart) (w : Node) : Prop := w = C.u.val ∨ w = C.x ∨ C.Extra w

def SideE (C : O.DistanceThreeChart) (w : Node) : Prop :=
  O.branchOf w ≠ C.u ∨ ∃ z, C.Extra z ∧ Below O w z ∧ w ≠ z

def SideF (C : O.DistanceThreeChart) (w : Node) : Prop :=
  O.branchOf w = C.u ∧ w ≠ C.u.val ∧ ¬ Below O w C.x

def ProperBelow (O : RootedOrientation H p) (center w : Node) : Prop :=
  Below O w center ∧ w ≠ center

private theorem parentStep_unique : Relator.RightUnique (ParentStep O) := by
  intro w a b ha hb
  exact Subtype.ext ((show O.parent w = a.val from ha).symm.trans hb)

theorem step_rank {w a : Node} (h : ParentStep O w a) :
    H.dist a.val p + 1 = H.dist w.val p := by
  have hw := O.parentDistance w
  rwa [show O.parent w = a.val from h] at hw

theorem below_rank_le {w a : Node} (h : Below O w a) :
    H.dist a.val p ≤ H.dist w.val p := by
  induction h with
  | refl => exact le_rfl
  | tail _ hStep ih =>
    have h := step_rank hStep
    omega

theorem below_rank_lt {w a : Node} (h : Below O w a) (hne : w ≠ a) :
    H.dist a.val p < H.dist w.val p := by
  rcases h.cases_tail with he | ⟨b, hb, hba⟩
  · exact (hne he.symm).elim
  · have hRank := below_rank_le hb
    have h := step_rank hba
    omega

theorem below_unique_at_rank {w a b : Node} (ha : Below O w a) (hb : Below O w b)
    (hRank : H.dist a.val p = H.dist b.val p) : a = b := by
  by_contra hne
  rcases ha.total_of_right_unique parentStep_unique hb with h | h
  · have ht := below_rank_lt h hne
    omega
  · have ht := below_rank_lt h (fun he => hne he.symm)
    omega

theorem below_branchOf {w a : Node} (h : Below O w a) : O.branchOf w = O.branchOf a := by
  induction h with
  | refl => rfl
  | tail _ hStep ih =>
    have ha : O.parent _ ≠ p := hStep ▸ Subtype.property _
    have hb := O.branchOf_parent _ ha
    exact ih.trans (hb.symm.trans (congrArg O.branchOf (Subtype.ext hStep)))

theorem below_own_branch (w : Node) : Below O w (O.branchOf w).val := by
  exact ReflTransGen.lift (r := O.ChildOf (b := O.branchOf w)) (p := ParentStep O)
    (fun v : O.BranchVertex (O.branchOf w) => v.val) (fun _ _ h => h) _ _
    (O.branch_descends_root (⟨w, rfl⟩ : O.BranchVertex (O.branchOf w)))

theorem below_parent {w a : Node} (h : ProperBelow O a w) :
    ∃ q : Node, O.parent w = q.val ∧ Below O q a := by
  rcases h.1.cases_head with he | ⟨q, hq, hqa⟩
  · exact (h.2 he).elim
  · exact ⟨q, hq, hqa⟩

theorem below_through_child {w a : Node} (h : ProperBelow O a w) :
    ∃ q : Node, O.parent q = a.val ∧ Below O w q := by
  rcases h.1.cases_tail with he | ⟨q, hwq, hqa⟩
  · exact (h.2 he.symm).elim
  · exact ⟨q, hqa, hwq⟩

theorem below_x_u (C : O.DistanceThreeChart) : Below O C.x C.u.val :=
  ReflTransGen.single C.xChild

theorem x_branch (C : O.DistanceThreeChart) : O.branchOf C.x = C.u :=
  (below_branchOf C.below_x_u).trans (O.branchOf_child C.u)

theorem below_children_disjoint (C : O.DistanceThreeChart) {w a b : Node}
    (ha : O.parent a = C.x.val) (hb : O.parent b = C.x.val) (hne : a ≠ b)
    (hwa : Below O w a) (hwb : Below O w b) : False := by
  have h₁ := step_rank (show ParentStep O a C.x from ha)
  have h₂ := step_rank (show ParentStep O b C.x from hb)
  exact hne (below_unique_at_rank hwa hwb (by omega))

theorem child_below_x (C : O.DistanceThreeChart) {a : Node} (h : O.parent a = C.x.val) :
    Below O a C.x :=
  ReflTransGen.single h

theorem covered (C : O.DistanceThreeChart) (w : Node) :
    C.Fixed w ∨ C.SideE w ∨ C.SideF w ∨ Below O w C.first ∨ Below O w C.second := by
  classical
  by_cases hBranch : O.branchOf w = C.u
  · by_cases hu : w = C.u.val
    · exact Or.inl (Or.inl hu)
    · by_cases hx : Below O w C.x
      · by_cases he : w = C.x
        · exact Or.inl (Or.inr (Or.inl he))
        · obtain ⟨q, hq, hwq⟩ := below_through_child ⟨hx, he⟩
          by_cases hFirst : q = C.first
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hFirst ▸ hwq))))
          · by_cases hSecond : q = C.second
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hSecond ▸ hwq))))
            · have hExtra : C.Extra q := ⟨hq, hFirst, hSecond⟩
              by_cases hEq : w = q
              · exact Or.inl (Or.inr (Or.inr (hEq.symm ▸ hExtra)))
              · exact Or.inr (Or.inl (Or.inr ⟨q, hExtra, hwq, hEq⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hBranch, hu, hx⟩))
  · exact Or.inr (Or.inl (Or.inl hBranch))

theorem above_x_rank (C : O.DistanceThreeChart) :
    H.dist C.u.val.val p + 1 = H.dist C.x.val p :=
  step_rank C.xChild

theorem fixed_below_u (C : O.DistanceThreeChart) {w : Node} (hw : C.Fixed w) :
    Below O w C.u.val := by
  rcases hw with rfl | rfl | he
  · exact ReflTransGen.refl
  · exact C.below_x_u
  · exact (C.child_below_x he.1).trans C.below_x_u

theorem fixed_not_e (C : O.DistanceThreeChart) {w : Node} (hw : C.Fixed w) (he : C.SideE w) : False := by
  rcases he with hn | ⟨z, hz, hwz, hNe⟩
  · exact hn ((below_branchOf (C.fixed_below_u hw)).trans (O.branchOf_child C.u))
  · have hW := below_rank_le hwz
    have hZ := step_rank (show ParentStep O z C.x from hz.1)
    rcases hw with hU | hX | hExtra
    · rw [hU] at hW
      have hRank := C.above_x_rank
      omega
    · rw [hX] at hW
      omega
    · have hRank := step_rank (show ParentStep O w C.x from hExtra.1)
      have hEq := below_unique_at_rank hwz (ReflTransGen.refl (a := w)) (by omega)
      exact hNe hEq.symm

theorem fixed_not_f (C : O.DistanceThreeChart) {w : Node} (hw : C.Fixed w) (hf : C.SideF w) : False := by
  rcases hw with hU | hX | hExtra
  · exact hf.2.1 hU
  · exact hf.2.2 (hX.symm ▸ ReflTransGen.refl)
  · exact hf.2.2 (C.child_below_x hExtra.1)

theorem fixed_not_selected (C : O.DistanceThreeChart) {w a : Node}
    (hw : C.Fixed w) (ha : O.parent a = C.x.val) (hSelected : ¬ C.Extra a)
    (h : Below O w a) : False := by
  have hW := below_rank_le h
  have hA := step_rank (show ParentStep O a C.x from ha)
  rcases hw with hU | hX | hExtra
  · rw [hU] at hW
    have hRank := C.above_x_rank
    omega
  · rw [hX] at hW
    omega
  · have hRank := step_rank (show ParentStep O w C.x from hExtra.1)
    have he := below_unique_at_rank h (ReflTransGen.refl (a := w)) (by omega)
    exact hSelected (he.symm ▸ hExtra)

theorem e_not_f (C : O.DistanceThreeChart) {w : Node} (he : C.SideE w) (hf : C.SideF w) : False := by
  rcases he with h | ⟨z, hz, hwz, _⟩
  · exact h hf.1
  · exact hf.2.2 (hwz.trans (C.child_below_x hz.1))

theorem e_not_selected (C : O.DistanceThreeChart) {w a : Node}
    (he : C.SideE w) (ha : O.parent a = C.x.val) (hSelected : ¬ C.Extra a)
    (h : Below O w a) : False := by
  rcases he with hb | ⟨z, hz, hwz, _⟩
  · exact hb ((below_branchOf (h.trans (C.child_below_x ha))).trans C.x_branch)
  · exact C.below_children_disjoint hz.1 ha (fun he => hSelected (he ▸ hz)) hwz h

theorem f_not_selected (C : O.DistanceThreeChart) {w a : Node}
    (hf : C.SideF w) (ha : O.parent a = C.x.val) (h : Below O w a) : False :=
  hf.2.2 (h.trans (C.child_below_x ha))

theorem proper_parent_closed {w z : Node} (h : ProperBelow O z w) :
    O.parent w = z.val ∨ ∃ q, ProperBelow O z q ∧ q.val = O.parent w := by
  classical
  obtain ⟨q, hp, hq⟩ := below_parent h
  by_cases he : q = z
  · exact Or.inl (hp.trans (congrArg Subtype.val he))
  · exact Or.inr ⟨q, ⟨hq, he⟩, hp.symm⟩

theorem f_parent_closed (C : O.DistanceThreeChart) {w : Node} (hw : C.SideF w) :
    O.parent w = C.u.val.val ∨ ∃ q, C.SideF q ∧ q.val = O.parent w := by
  classical
  have hDown : Below O w C.u.val := hw.1 ▸ below_own_branch w
  obtain ⟨q, hp, hq⟩ := below_parent ⟨hDown, hw.2.1⟩
  by_cases hU : q = C.u.val
  · exact Or.inl (hp.trans (congrArg Subtype.val hU))
  · have hBranch := (below_branchOf hq).trans (O.branchOf_child C.u)
    have hNotX : ¬ Below O q C.x := fun h => hw.2.2 (ReflTransGen.head hp h)
    exact Or.inr ⟨q, ⟨hBranch, hU, hNotX⟩, hp.symm⟩

theorem e_parent_closed (C : O.DistanceThreeChart) {w : Node} (hw : C.SideE w) :
    O.parent w = p ∨ (∃ z, C.Extra z ∧ O.parent w = z.val) ∨
      ∃ q, C.SideE q ∧ q.val = O.parent w := by
  classical
  rcases hw with hBranch | ⟨z, hz, hwz, hNot⟩
  · by_cases he : O.parent w = p
    · exact Or.inl he
    · let q : Node := ⟨O.parent w, he⟩
      have h : O.branchOf q ≠ C.u := fun hh => hBranch ((O.branchOf_parent w he).symm.trans hh)
      exact Or.inr (Or.inr ⟨q, Or.inl h, rfl⟩)
  · rcases proper_parent_closed ⟨hwz, hNot⟩ with he | ⟨q, hq, he⟩
    · exact Or.inr (Or.inl ⟨z, hz, he⟩)
    · exact Or.inr (Or.inr ⟨q, Or.inr ⟨z, hz, hq.1, hq.2⟩, he⟩)

theorem v_mem_e (C : O.DistanceThreeChart) : C.SideE C.v.val := by
  apply Or.inl
  rw [O.branchOf_child]
  exact C.uNeV.symm

variable [Finite W]

noncomputable def extras (C : O.DistanceThreeChart) : List Node := by
  classical
  let : Fintype Node := Fintype.ofFinite _
  exact (Finset.univ.filter C.Extra).toList

theorem extras_mem (C : O.DistanceThreeChart) (w : Node) : w ∈ C.extras ↔ C.Extra w := by
  classical
  simp [extras]

theorem extras_nodup (C : O.DistanceThreeChart) : C.extras.Nodup := by
  unfold extras
  exact Finset.nodup_toList _

noncomputable def old (C : O.DistanceThreeChart) : List Node := C.u.val :: C.x :: C.extras

theorem old_mem (C : O.DistanceThreeChart) (w : Node) : w ∈ C.old ↔ C.Fixed w := by
  simp only [old, Fixed, List.mem_cons, extras_mem]

theorem old_nodup (C : O.DistanceThreeChart) : C.old.Nodup := by
  rw [old, List.nodup_cons, List.nodup_cons, List.mem_cons]
  refine ⟨?_, ?_, C.extras_nodup⟩
  · intro h
    have h₁ := C.above_x_rank
    rcases h with h | h
    · rw [h] at h₁
      omega
    · have he := (C.extras_mem _).mp h
      have h₂ := step_rank (show ParentStep O C.u.val C.x from he.1)
      omega
  · intro h
    have he := (C.extras_mem _).mp h
    have h₂ := step_rank (show ParentStep O C.x C.x from he.1)
    omega

inductive Block
  | e | first | f | second
  deriving DecidableEq

def region (C : O.DistanceThreeChart) : Block → Set Node
  | .e => {w | C.SideE w}
  | .f => {w | C.SideF w}
  | .first => {w | ProperBelow O C.first w}
  | .second => {w | ProperBelow O C.second w}

noncomputable def boundary (C : O.DistanceThreeChart) : Block → List W
  | .e => p :: C.extras.map Subtype.val
  | .f => [C.u.val.val]
  | .first => [C.first.val]
  | .second => [C.second.val]

theorem parent_closed (C : O.DistanceThreeChart) (b : Block) (w : C.region b) :
    O.parent w.val ∈ C.boundary b ∨ ∃ q : C.region b, q.val.val = O.parent w.val := by
  cases b with
  | e =>
    rcases C.e_parent_closed w.property with h | ⟨z, hz, hParent⟩ | ⟨q, hq, he⟩
    · exact Or.inl (List.mem_cons.mpr (Or.inl h))
    · exact Or.inl (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨z, (C.extras_mem z).mpr hz, hParent.symm⟩))
    · exact Or.inr ⟨⟨q, hq⟩, he⟩
  | f =>
    rcases C.f_parent_closed w.property with h | ⟨q, hq, he⟩
    · exact Or.inl (List.mem_singleton.mpr h)
    · exact Or.inr ⟨⟨q, hq⟩, he⟩
  | first =>
    rcases proper_parent_closed (z := C.first) w.property with h | ⟨q, hq, he⟩
    · exact Or.inl (List.mem_singleton.mpr h)
    · exact Or.inr ⟨⟨q, hq⟩, he⟩
  | second =>
    rcases proper_parent_closed (z := C.second) w.property with h | ⟨q, hq, he⟩
    · exact Or.inl (List.mem_singleton.mpr h)
    · exact Or.inr ⟨⟨q, hq⟩, he⟩

@[instance_reducible] noncomputable def regionFintype (C : O.DistanceThreeChart) (b : Block) :
    Fintype (C.region b) := Fintype.ofFinite _

noncomputable def indexed (C : O.DistanceThreeChart) (b : Block) :
    O.IndexedForest (C.boundary b) (C.region b) (@Fintype.card _ (C.regionFintype b)) := by
  let : Fintype (C.region b) := C.regionFintype b
  exact O.indexedForest _ _ (C.parent_closed b)

noncomputable def order (C : O.DistanceThreeChart) (b : Block) : List Node :=
  List.ofFn (fun i => ((C.indexed b).vertex i).val)

theorem order_mem (C : O.DistanceThreeChart) (b : Block) (w : Node) :
    w ∈ C.order b ↔ w ∈ C.region b := by
  rw [order, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((C.indexed b).vertex i).property
  · intro hw
    obtain ⟨i, hi⟩ := (C.indexed b).vertex.surjective ⟨w, hw⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem order_nodup (C : O.DistanceThreeChart) (b : Block) : (C.order b).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j he
  exact (C.indexed b).vertex.injective (Subtype.ext he)

theorem e_nonempty (C : O.DistanceThreeChart) : C.order .e ≠ [] := by
  intro h
  have hm := (C.order_mem .e C.v.val).mpr C.v_mem_e
  rw [h] at hm
  exact List.not_mem_nil hm

private theorem order_nonempty_of_internal (C : O.DistanceThreeChart) (b : Block) (a : Node)
    (hRegion : C.region b = {w | ProperBelow O a w}) (hInt : O.Internal a.val) : C.order b ≠ [] := by
  obtain ⟨w, hw⟩ := hInt
  have hNe : w ≠ a := by
    have hr := step_rank (show ParentStep O w a from hw)
    intro he
    rw [he] at hr
    omega
  have hm : w ∈ C.region b := hRegion.symm ▸ (show ProperBelow O a w from ⟨ReflTransGen.single hw, hNe⟩)
  intro h
  have he := (C.order_mem b w).mpr hm
  rw [h] at he
  exact List.not_mem_nil he

theorem first_nonempty (C : O.DistanceThreeChart) : C.order .first ≠ [] :=
  C.order_nonempty_of_internal .first C.first rfl C.firstInternal

theorem second_nonempty (C : O.DistanceThreeChart) : C.order .second ≠ [] :=
  C.order_nonempty_of_internal .second C.second rfl C.secondInternal

omit [Finite W] in
theorem first_not_extra (C : O.DistanceThreeChart) : ¬ C.Extra C.first := fun h => h.2.1 rfl

omit [Finite W] in
theorem second_not_extra (C : O.DistanceThreeChart) : ¬ C.Extra C.second := fun h => h.2.2 rfl

omit [Finite W] in
theorem fixed_not_region (C : O.DistanceThreeChart) {w : Node} (hw : C.Fixed w) (i : Block) :
    w ∉ C.region i := by
  intro h
  cases i with
  | e => exact C.fixed_not_e hw h
  | first => exact C.fixed_not_selected hw C.firstChild C.first_not_extra h.1
  | f => exact C.fixed_not_f hw h
  | second => exact C.fixed_not_selected hw C.secondChild C.second_not_extra h.1

omit [Finite W] in
theorem first_not_region (C : O.DistanceThreeChart) (i : Block) : C.first ∉ C.region i := by
  intro h
  cases i with
  | e => exact C.e_not_selected h C.firstChild C.first_not_extra ReflTransGen.refl
  | first => exact h.2 rfl
  | f => exact C.f_not_selected h C.firstChild ReflTransGen.refl
  | second =>
    exact C.below_children_disjoint C.firstChild C.secondChild C.firstNeSecond ReflTransGen.refl h.1

omit [Finite W] in
theorem second_not_region (C : O.DistanceThreeChart) (i : Block) : C.second ∉ C.region i := by
  intro h
  cases i with
  | e => exact C.e_not_selected h C.secondChild C.second_not_extra ReflTransGen.refl
  | first =>
    exact C.below_children_disjoint C.firstChild C.secondChild C.firstNeSecond h.1 ReflTransGen.refl
  | f => exact C.f_not_selected h C.secondChild ReflTransGen.refl
  | second => exact h.2 rfl

omit [Finite W] in
theorem regions_disjoint (C : O.DistanceThreeChart) {i j : Block} (hne : i ≠ j) :
    Disjoint (C.region i) (C.region j) := by
  apply Set.disjoint_left.mpr
  intro w hi hj
  cases i <;> cases j
  · exact (hne rfl).elim
  · exact C.e_not_selected hi C.firstChild C.first_not_extra hj.1
  · exact C.e_not_f hi hj
  · exact C.e_not_selected hi C.secondChild C.second_not_extra hj.1
  · exact C.e_not_selected hj C.firstChild C.first_not_extra hi.1
  · exact (hne rfl).elim
  · exact C.f_not_selected hj C.firstChild hi.1
  · exact C.below_children_disjoint C.firstChild C.secondChild C.firstNeSecond hi.1 hj.1
  · exact C.e_not_f hj hi
  · exact C.f_not_selected hi C.firstChild hj.1
  · exact (hne rfl).elim
  · exact C.f_not_selected hi C.secondChild hj.1
  · exact C.e_not_selected hj C.secondChild C.second_not_extra hi.1
  · exact C.below_children_disjoint C.firstChild C.secondChild C.firstNeSecond hj.1 hi.1
  · exact C.f_not_selected hj C.secondChild hi.1
  · exact (hne rfl).elim

def blocks : List Block := [.e, .first, .f, .second]

@[simp] theorem mem_blocks (b : Block) : b ∈ blocks := by cases b <;> decide

theorem blocks_nodup : blocks.Nodup := by decide

noncomputable def vertices (C : O.DistanceThreeChart) : List Node :=
  (C.old ++ [C.first, C.second]) ++ (blocks.map C.order).flatten

theorem vertices_mem (C : O.DistanceThreeChart) (w : Node) : w ∈ C.vertices := by
  classical
  have regionMember (i : Block) (h : w ∈ C.region i) : w ∈ C.vertices :=
    List.mem_append_right _ (List.mem_flatten.mpr ⟨C.order i, List.mem_map_of_mem (mem_blocks i),
      (C.order_mem i w).mpr h⟩)
  rcases C.covered w with h | h | h | h | h
  · exact List.mem_append_left _ (List.mem_append_left _ ((C.old_mem w).mpr h))
  · exact regionMember .e h
  · exact regionMember .f h
  · by_cases he : w = C.first
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons.mpr (Or.inl he)))
    · exact regionMember .first ⟨h, he⟩
  · by_cases he : w = C.second
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_singleton.mpr he)))
    · exact regionMember .second ⟨h, he⟩

theorem vertices_nodup (C : O.DistanceThreeChart) : C.vertices.Nodup := by
  have hCenters : ([C.first, C.second] : List Node).Nodup := by simp [C.firstNeSecond]
  have hOld : (C.old ++ [C.first, C.second]).Nodup := by
    refine C.old_nodup.append hCenters (List.disjoint_left.mpr ?_)
    intro w hw hCenter
    have hFixed := (C.old_mem w).mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hCenter
    rcases hCenter with rfl | rfl
    · exact C.fixed_not_selected hFixed C.firstChild C.first_not_extra ReflTransGen.refl
    · exact C.fixed_not_selected hFixed C.secondChild C.second_not_extra ReflTransGen.refl
  refine hOld.append ?_ (List.disjoint_left.mpr ?_)
  · rw [List.nodup_flatten]
    refine ⟨?_, List.pairwise_map.mpr (blocks_nodup.imp ?_)⟩
    · intro l hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      exact C.order_nodup i
    · intro i j hne
      apply List.disjoint_left.mpr
      intro w hi hj
      exact Set.disjoint_left.mp (C.regions_disjoint hne) ((C.order_mem i w).mp hi) ((C.order_mem j w).mp hj)
  · intro w hw hs
    obtain ⟨l, hl, hm⟩ := List.mem_flatten.mp hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    have hRegion := (C.order_mem i w).mp hm
    rcases List.mem_append.mp hw with hw | hw
    · exact C.fixed_not_region ((C.old_mem w).mp hw) i hRegion
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact C.first_not_region i hRegion
      · exact C.second_not_region i hRegion

end DistanceThreeChart

end Lax902677Proofs.RootedOrientation

end

/-! ## Distance Three Graph -/

section

/-!
Repeat zero at distance three using two single-tree groups and signed forests.
The other children of the repeated zero receive fixed negative labels.
-/

namespace Lax902677Proofs.RootedOrientation.DistanceThreeChart

open RootedChains TwoRootedChains

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

noncomputable def magnitudes (C : O.DistanceThreeChart) : List ℕ :=
  List.ofFn (fun i : Fin C.extras.length => i.val + 2)

theorem magnitudes_pos (C : O.DistanceThreeChart) {m : ℕ} (h : m ∈ C.magnitudes) : 0 < m := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  omega

noncomputable def graph (C : O.DistanceThreeChart) : O.TwoChainGraph where
  e := ⟨C.boundary .e, C.order .e, (C.indexed .e).boundaryOrdered, 1 :: C.magnitudes,
    by simp [boundary, magnitudes], by
      intro m hm
      rcases List.mem_cons.mp hm with rfl | h
      · decide
      · exact C.magnitudes_pos h⟩
  f := ⟨C.boundary .f, C.order .f, (C.indexed .f).boundaryOrdered, [1], rfl, by simp⟩
  first := ⟨⟨C.first, C.order .first, (C.indexed .first).ordered (seeds := [C.first])⟩,
    none, by simpa using C.first_nonempty⟩
  second := ⟨⟨C.second, C.order .second, (C.indexed .second).ordered (seeds := [C.second])⟩,
    none, by simpa using C.second_nonempty⟩
  strict := Or.inl C.e_nonempty

theorem graph_vertices (C : O.DistanceThreeChart) : C.old ++ C.graph.order = C.vertices := by
  simp only [graph, TwoChainGraph.order, ChainGroup.roots, ChainGroup.proper, Option.toList_none,
    Option.map_none, Option.getD_none, List.append_nil, List.map_nil, vertices, blocks,
    List.flatten_cons, List.flatten_nil, List.map_cons, List.cons_append, List.nil_append,
    List.append_assoc]

noncomputable def extraValues (C : O.DistanceThreeChart) : List ℤ :=
  C.magnitudes.map (fun m : ℕ => -(m : ℤ))

noncomputable def extraTable (C : O.DistanceThreeChart) : List (W × ℤ) :=
  (C.extras.map Subtype.val).zip C.extraValues

theorem extraTable_keys (C : O.DistanceThreeChart) : C.extraTable.map Prod.fst = C.extras.map Subtype.val :=
  List.map_fst_zip (by simp [extraValues, magnitudes])

theorem extraTable_values (C : O.DistanceThreeChart) : C.extraTable.map Prod.snd = C.extraValues :=
  List.map_snd_zip (by simp [extraValues, magnitudes])

noncomputable def initialTable (C : O.DistanceThreeChart) : List (W × ℤ) :=
  [(p, -1), (C.u.val.val, 1), (C.x.val, 0)] ++ C.extraTable

theorem initialTable_keys_nodup (C : O.DistanceThreeChart) :
    (C.initialTable.map Prod.fst).Nodup := by
  have h : C.initialTable.map Prod.fst = p :: C.old.map Subtype.val := by
    simp only [initialTable, List.map_cons, extraTable_keys, old,
      List.cons_append, List.nil_append]
  rw [h]
  refine List.nodup_cons.mpr ⟨?_, C.old_nodup.map Subtype.val_injective⟩
  intro h
  obtain ⟨v, _, hv⟩ := List.mem_map.mp h
  exact v.property hv

noncomputable def initial (C : O.DistanceThreeChart) (w : W) : ℤ := by
  classical
  exact rowLabel C.initialTable w

theorem initial_root (C : O.DistanceThreeChart) : C.initial p = -1 := by
  classical
  exact rowLabel_of_mem C.initialTable_keys_nodup (by simp [initialTable])

theorem initial_u (C : O.DistanceThreeChart) : C.initial C.u.val.val = 1 := by
  classical
  exact rowLabel_of_mem C.initialTable_keys_nodup (by simp [initialTable])

theorem initial_x (C : O.DistanceThreeChart) : C.initial C.x.val = 0 := by
  classical
  exact rowLabel_of_mem C.initialTable_keys_nodup (by simp [initialTable])

theorem initial_extras (C : O.DistanceThreeChart) :
    C.extras.map (C.initial ∘ Subtype.val) = C.extraValues := by
  classical
  have h := rowLabel_map_of_rows C.initialTable_keys_nodup (localRows := C.extraTable)
    (fun _ hw => List.mem_append_right _ hw)
  rw [C.extraTable_keys, List.map_map, C.extraTable_values] at h
  exact h

theorem initial_values_nodup (C : O.DistanceThreeChart) :
    (C.initial p :: C.old.map (C.initial ∘ Subtype.val)).Nodup := by
  have hExtraNd : C.extraValues.Nodup := by
    rw [extraValues, magnitudes, List.map_ofFn, List.nodup_ofFn]
    intro i j h
    change -((i.val + 2 : ℕ) : ℤ) = -((j.val + 2 : ℕ) : ℤ) at h
    have he : i.val + 2 = j.val + 2 := by exact_mod_cast (neg_inj.mp h)
    exact Fin.ext (Nat.add_right_cancel he)
  have hLt (v : ℤ) (hv : v ∈ C.extraValues) : v < -1 := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    omega
  change (C.initial p :: C.initial C.u.val.val :: C.initial C.x.val ::
    C.extras.map (C.initial ∘ Subtype.val)).Nodup
  rw [C.initial_root, C.initial_u, C.initial_x, C.initial_extras]
  simp only [List.nodup_cons, hExtraNd, and_true, List.mem_cons, not_or]
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨⟨by decide, ?_⟩, ?_⟩⟩ <;>
    intro h <;> have hh := hLt _ h <;> omega

theorem initial_colours_perm (C : O.DistanceThreeChart) :
    (C.initial p :: C.old.map (fun w => C.initial w.val + C.initial (O.parent w))).Perm
      (C.initial p :: C.old.map (C.initial ∘ Subtype.val)) := by
  have hExtra : C.extras.map (fun w => C.initial w.val + C.initial (O.parent w)) =
      C.extras.map (C.initial ∘ Subtype.val) := by
    apply List.map_congr_left
    intro w hw
    rw [((C.extras_mem w).mp hw).1, C.initial_x, add_zero]
    rfl
  simp only [old, List.map_cons, Function.comp_apply, C.initial_root, C.initial_u, C.initial_x,
    C.u.property, C.xChild, hExtra]
  exact (List.Perm.swap 1 0 _).cons (-1)

theorem known_parents (C : O.DistanceThreeChart) (w : {x : W // x ≠ p})
    (hw : w ∈ C.old ++ C.graph.first.roots ++ C.graph.second.roots) :
    O.parent w = p ∨ ∃ q ∈ C.old, q.val = O.parent w := by
  have hx : C.x ∈ C.old := (C.old_mem C.x).mpr (Or.inr (Or.inl rfl))
  have hu : C.u.val ∈ C.old := (C.old_mem C.u.val).mpr (Or.inl rfl)
  simp only [graph, ChainGroup.roots, Option.toList_none, List.map_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, C.old_mem, Fixed] at hw
  rcases hw with ((rfl | rfl | he) | rfl) | rfl
  · exact Or.inl C.u.property
  · exact Or.inr ⟨C.u.val, hu, C.xChild.symm⟩
  · exact Or.inr ⟨C.x, hx, he.1.symm⟩
  · exact Or.inr ⟨C.x, hx, C.firstChild.symm⟩
  · exact Or.inr ⟨C.x, hx, C.secondChild.symm⟩

theorem seeds_known (C : O.DistanceThreeChart) (w : W) (hw : w ∈ C.graph.e.seeds ++ C.graph.f.seeds) :
    w = p ∨ ∃ q ∈ C.old, q.val = w := by
  simp only [graph, boundary, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (h | h) | h
  · exact Or.inl h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨v, (C.old_mem v).mpr (Or.inr (Or.inr ((C.extras_mem v).mp hv))), rfl⟩
  · exact Or.inr ⟨C.u.val, (C.old_mem C.u.val).mpr (Or.inl rfl), h.symm⟩

theorem e_initial (C : O.DistanceThreeChart) :
    C.graph.e.seeds.map C.initial = C.graph.e.multiples.map (fun m : ℕ => -(m : ℤ)) := by
  simp only [graph, boundary, List.map_cons, C.initial_root, List.map_map, C.initial_extras, extraValues]
  rfl

theorem f_initial (C : O.DistanceThreeChart) :
    C.graph.f.seeds.map C.initial = C.graph.f.multiples.map (fun m : ℕ => (m : ℤ)) := by
  simp only [graph, boundary, List.map_cons, List.map_nil, C.initial_u]
  rfl

theorem first_initial (C : O.DistanceThreeChart) :
    C.graph.first.roots.map (C.initial ∘ O.parent) = C.graph.first.plan.rootShifts true := by
  simp only [graph, ChainGroup.roots, ChainGroup.plan, GroupPlan.rootShifts, Option.isSome_none,
    Bool.false_eq_true, ite_false, Option.toList_none, List.map_nil, List.map_cons,
    Function.comp_apply, C.firstChild, C.initial_x]

theorem second_initial (C : O.DistanceThreeChart) :
    C.graph.second.roots.map (C.initial ∘ O.parent) = C.graph.second.plan.rootShifts false := by
  simp only [graph, ChainGroup.roots, ChainGroup.plan, GroupPlan.rootShifts, Option.isSome_none,
    Bool.false_eq_true, ite_false, Option.toList_none, List.map_nil, List.map_cons,
    Function.comp_apply, C.secondChild, C.initial_x]

end Lax902677Proofs.RootedOrientation.DistanceThreeChart

namespace Lax902677Proofs

open RootedOrientation

theorem rootedInteger_of_distance_three_chart {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (C : O.DistanceThreeChart) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label C.x.val.val = 0 := by
  obtain ⟨label, hLabel, hZeros⟩ := rootedInteger_of_graph_two_chains hG hLeaf O C.graph C.old C.initial
    (fun w => C.graph_vertices.symm ▸ C.vertices_mem w) (C.graph_vertices.symm ▸ C.vertices_nodup)
    C.initial_values_nodup C.initial_colours_perm C.known_parents C.seeds_known
    C.e_initial C.f_initial C.first_initial C.second_initial
  have hx : C.x ∈ C.old := (C.old_mem C.x).mpr (Or.inr (Or.inl rfl))
  exact ⟨label, hLabel, hZeros C.x.val (Or.inr ⟨C.x, hx, rfl⟩) C.initial_x⟩

theorem rootedInteger_of_fork_at_distance_three {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (u v : O.Branch) (hNe : u ≠ v)
    (x : {w : {w : V // w ≠ g} // w ≠ belowLeafRoot hLeaf}) (hx : O.parent x = u.val.val)
    (hFork : O.Fork x.val) : ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  obtain ⟨C⟩ := DistanceThreeChart.exists_chart u v hNe x hx hFork
  obtain ⟨label, hLabel, _⟩ := rootedInteger_of_distance_three_chart hG hLeaf O C
  exact ⟨label, hLabel⟩

end Lax902677Proofs

end
