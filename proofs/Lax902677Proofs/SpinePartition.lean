import Lax902677Proofs.BranchSchedule
import Lax902677Proofs.RootedCertificates
import Lax902677Proofs.RootedOrientation

/-! ## Branch Shapes -/

section

/-!
Structural choices used in the rooted integer labelling, including the deepest
fork in the two-branch case and uniqueness of the spine when no fork exists.
-/

namespace Lax902677Proofs.RootedOrientation

variable {V : Type*} {G : SimpleGraph V} {root : V}

def Internal (O : RootedOrientation G root) (v : V) : Prop :=
  ∃ w : {x : V // x ≠ root}, O.parent w = v

def Fork (O : RootedOrientation G root) (v : V) : Prop :=
  ∃ u w : {x : V // x ≠ root}, u ≠ w ∧ O.parent u = v ∧ O.parent w = v ∧
    O.Internal u.val ∧ O.Internal w.val

theorem internal_iff_not_leafAt_parent [Finite V] (hG : G.IsTree)
    (O : RootedOrientation G root) (v : {x : V // x ≠ root}) :
    O.Internal v.val ↔ ¬ IsLeafAt G v.val (O.parent v) := by
  constructor
  · rintro ⟨w, hw⟩ hLeaf
    have hAdj := (O.adjacent w).symm
    rw [hw] at hAdj
    have he := hLeaf.2 _ hAdj
    have hvDist := O.parentDistance v
    have hwDist := O.parentDistance w
    rw [hw, he] at hwDist
    omega
  · intro hLeaf
    by_contra hn
    apply hLeaf
    refine ⟨O.adjacent v, ?_⟩
    intro u hAdj
    obtain ⟨w, he, _⟩ := O.edge_is_parent_edge hG ⟨s(v.val, u), hAdj⟩
    have hEdge : s(w.val, O.parent w) = s(v.val, u) := congrArg Subtype.val he
    rcases (Sym2.mk_eq_mk_iff (p := (w.val, O.parent w)) (q := (v.val, u))).mp hEdge with he | he
    · have hwv : w = v := Subtype.ext (congrArg Prod.fst he)
      exact (congrArg Prod.snd he).symm.trans (congrArg O.parent hwv)
    · exact (hn ⟨w, congrArg Prod.snd he⟩).elim

/-- At a deepest fork in a downward closed region, neither child can itself be a fork. -/
theorem exists_deepest_fork [Fintype V] (O : RootedOrientation G root) (region : Set V)
    (hClosed : ∀ w : {x : V // x ≠ root}, O.parent w ∈ region → w.val ∈ region)
    (hExists : ∃ p ∈ region, O.Fork p) :
    ∃ p ∈ region, O.Fork p ∧ ∀ w : {x : V // x ≠ root}, O.parent w = p → ¬ O.Fork w.val := by
  classical
  let forks := Finset.univ.filter fun p => p ∈ region ∧ O.Fork p
  have hNonempty : forks.Nonempty := by
    obtain ⟨p, hp, hf⟩ := hExists
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hf⟩⟩
  obtain ⟨p, hp, hMax⟩ := Finset.exists_mem_eq_sup forks hNonempty (fun v => G.dist v root)
  obtain ⟨hReg, hFork⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨p, hReg, hFork, ?_⟩
  intro w hw hW
  have hwReg := hClosed w (by simpa [hw] using hReg)
  have hwIn : w.val ∈ forks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwReg, hW⟩
  have hLe := Finset.le_sup (f := fun v => G.dist v root) hwIn
  rw [hMax] at hLe
  have hDist := O.parentDistance w
  rw [hw] at hDist
  omega

/-- Below a non-fork, select its nonleaf child if one exists, or any child otherwise. -/
theorem select_child (O : RootedOrientation G root) {v : V} (hv : O.Internal v)
    (hNoFork : ¬ O.Fork v) :
    ∃ w : {x : V // x ≠ root}, O.parent w = v ∧
      ∀ u : {x : V // x ≠ root}, O.parent u = v → u ≠ w → ¬ O.Internal u.val := by
  classical
  by_cases h : ∃ w : {x : V // x ≠ root}, O.parent w = v ∧ O.Internal w.val
  · obtain ⟨w, hw, hwInternal⟩ := h
    exact ⟨w, hw, fun u hu hNe huInternal => hNoFork ⟨u, w, hNe, hu, hw, huInternal, hwInternal⟩⟩
  · obtain ⟨w, hw⟩ := hv
    exact ⟨w, hw, fun u hu _ huInternal => h ⟨u, hu, huInternal⟩⟩

/-- A leaf neighbouring the root is the sole vertex of its branch. -/
theorem branch_vertex_eq_of_leafRoot (O : RootedOrientation G root) (b : O.Branch)
    (hLeaf : IsLeafAt G b.val.val root) (v : O.BranchVertex b) : v = O.branchRoot b := by
  have hAt (d : ℕ) : ∀ w : {x : V // x ≠ root}, G.dist w.val root = d →
      O.branchOf w = b → w = b.val := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hw hBranch
      by_cases hp : O.parent w = root
      · let br : O.Branch := ⟨w, hp⟩
        have he : br = b := (O.branchOf_child br).symm.trans hBranch
        exact congrArg (fun x : O.Branch => x.val) he
      · let p : {x : V // x ≠ root} := ⟨O.parent w, hp⟩
        have hDepth : G.dist p.val root < d := by
          have hDist := O.parentDistance w
          change G.dist (O.parent w) root < d
          omega
        have hpBranch : O.branchOf p = b := (O.branchOf_parent w hp).trans hBranch
        have hpEq : p = b.val := ih _ hDepth p rfl hpBranch
        have hAdj := O.adjacent w
        change G.Adj w.val p.val at hAdj
        rw [hpEq] at hAdj
        exact (w.property (hLeaf.2 _ hAdj.symm)).elim
  exact Subtype.ext (hAt _ v.val rfl v.property)

/-- In a branch with no forks, there is at most one internal vertex at each depth. -/
theorem spine_unique_at_depth (O : RootedOrientation G root) (b : O.Branch)
    (hNoFork : ∀ v : O.BranchVertex b, ¬ O.Fork v.val.val) :
    ∀ u v : O.BranchVertex b, O.Internal u.val.val → O.Internal v.val.val →
      O.branchRank u = O.branchRank v → u = v := by
  have hAtDepth (d : ℕ) : ∀ u v : O.BranchVertex b, O.Internal u.val.val → O.Internal v.val.val →
      O.branchRank u = d → O.branchRank v = d → u = v := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u v hu hv huDepth hvDepth
      by_cases hRoot : u = O.branchRoot b
      · subst u
        by_contra hNe
        have hvLt := O.branchRoot_rank_lt (fun h => hNe h.symm)
        omega
      · have hNotRoot : v ≠ O.branchRoot b := by
          intro he
          have huLt := O.branchRoot_rank_lt hRoot
          rw [he] at hvDepth
          omega
        have hup := O.parent_ne_root_of_ne_branchRoot hRoot
        have hvp := O.parent_ne_root_of_ne_branchRoot hNotRoot
        let upar := O.branchParent u hup
        let vpar := O.branchParent v hvp
        have huEq : O.branchRank upar + 1 = d := (O.parentDistance u.val).trans huDepth
        have hvEq : O.branchRank vpar + 1 = d := (O.parentDistance v.val).trans hvDepth
        have hupar : O.Internal upar.val.val := ⟨u.val, rfl⟩
        have hvpar : O.Internal vpar.val.val := ⟨v.val, rfl⟩
        have hp : upar = vpar := ih (O.branchRank upar) (by omega) upar vpar hupar hvpar rfl (by omega)
        by_contra hNe
        have hVal : O.parent v.val = upar.val.val := congrArg (fun w : O.BranchVertex b => w.val.val) hp.symm
        exact hNoFork upar ⟨u.val, v.val, fun h => hNe (Subtype.ext h), rfl, hVal, hu, hv⟩
  intro u v hu hv he
  exact hAtDepth (O.branchRank v) u v hu hv he rfl

end Lax902677Proofs.RootedOrientation

end

/-! ## Spine Partition -/

section

/-!
The ordered spine and leaf batches of a branch with no fork, with one leaf
reserved at the final spine vertex. This is the graph decomposition needed by
the first case of the two-branch construction.
-/

namespace Lax902677Proofs.RootedOrientation

variable {V : Type*} {G : SimpleGraph V} {root : V}

theorem internal_ancestor_at_rank (O : RootedOrientation G root) {b : O.Branch}
    (v : O.BranchVertex b) (hv : O.Internal v.val.val) (d : ℕ)
    (hd : 1 ≤ d) (hle : d ≤ O.branchRank v) :
    ∃ u : O.BranchVertex b, O.Internal u.val.val ∧ O.branchRank u = d := by
  have aux (n : ℕ) : ∀ v : O.BranchVertex b, O.Internal v.val.val → O.branchRank v = n →
      ∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ u : O.BranchVertex b, O.Internal u.val.val ∧ O.branchRank u = d := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hRank d h₁ h₂
      by_cases he : d = n
      · exact ⟨v, hv, hRank.trans he.symm⟩
      · have hvRoot : v ≠ O.branchRoot b := by
          intro heq
          rw [heq, O.branchRoot_rank] at hRank
          omega
        have hParent := O.parent_ne_root_of_ne_branchRoot hvRoot
        let u := O.branchParent v hParent
        have hu : O.Internal u.val.val := ⟨v.val, rfl⟩
        have hDepth : O.branchRank u + 1 = n := (O.parentDistance v.val).trans hRank
        exact ih (O.branchRank u) (by omega) u hu rfl d h₁ (by omega)
  exact aux (O.branchRank v) v hv rfl d hd hle

/-- A child of a vertex in a branch lies in that same branch. -/
theorem child_branch_of (O : RootedOrientation G root) {b : O.Branch}
    (v : O.BranchVertex b) {w : {x : V // x ≠ root}} (hw : O.parent w = v.val.val) :
    O.branchOf w = b := by
  have hn : O.parent w ≠ root := hw ▸ v.val.property
  let p : {x : V // x ≠ root} := ⟨O.parent w, hn⟩
  have he : p = v.val := Subtype.ext hw
  calc
    O.branchOf w = O.branchOf p := (O.branchOf_parent w hn).symm
    _ = b := he ▸ v.property

structure SpineBatchPartition (O : RootedOrientation G root) (b : O.Branch) where
  depth : ℕ
  spine : Fin (depth + 1) → O.BranchVertex b
  reserved : O.BranchVertex b
  leaves : Fin (depth + 1) → List (O.BranchVertex b)
  spineRoot : spine 0 = O.branchRoot b
  spineInternal : ∀ i, O.Internal (spine i).val.val
  spineRank : ∀ i, O.branchRank (spine i) = i.val + 1
  spineParent : ∀ i : Fin depth, O.parent (spine i.succ).val = (spine i.castSucc).val.val
  spineCovers : ∀ v : O.BranchVertex b, O.Internal v.val.val → ∃ i, spine i = v
  reservedParent : O.parent reserved.val = (spine (Fin.last depth)).val.val
  reservedLeaf : ¬ O.Internal reserved.val.val
  leavesNodup : ∀ i, (leaves i).Nodup
  leafMem : ∀ i v, v ∈ leaves i ↔
    O.parent v.val = (spine i).val.val ∧ ¬ O.Internal v.val.val ∧ v ≠ reserved

/-- A no-fork branch consists of one downward spine, its ordered leaf batches,
and one reserved child of the deepest spine vertex. -/
noncomputable def spineBatchPartition (O : RootedOrientation G root) (b : O.Branch)
    [Fintype (O.BranchVertex b)] (hb : O.Internal (O.branchRoot b).val.val)
    (hNoFork : ∀ v : O.BranchVertex b, ¬ O.Fork v.val.val) : O.SpineBatchPartition b := by
  classical
  let internal := Finset.univ.filter fun v : O.BranchVertex b => O.Internal v.val.val
  have hn : internal.Nonempty :=
    ⟨O.branchRoot b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have existsP := Finset.exists_mem_eq_sup internal hn (fun v => O.branchRank v)
  let p := existsP.choose
  have hp : p ∈ internal := existsP.choose_spec.1
  have hMax : internal.sup (fun v => O.branchRank v) = O.branchRank p := existsP.choose_spec.2
  have hpi : O.Internal p.val.val := (Finset.mem_filter.mp hp).2
  have hle (u : O.BranchVertex b) (hu : O.Internal u.val.val) : O.branchRank u ≤ O.branchRank p := by
    rw [← hMax]
    exact Finset.le_sup (f := fun v : O.BranchVertex b => O.branchRank v)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  have hp₁ : 1 ≤ O.branchRank p := by simpa [O.branchRoot_rank b] using hle (O.branchRoot b) hb
  let depth := O.branchRank p - 1
  have hDepth : depth + 1 = O.branchRank p := by dsimp [depth]; omega
  have existsSpine (i : Fin (depth + 1)) :
      ∃ v : O.BranchVertex b, O.Internal v.val.val ∧ O.branchRank v = i.val + 1 :=
    O.internal_ancestor_at_rank p hpi (i.val + 1) (by omega) (by have h := i.isLt; omega)
  let spine (i : Fin (depth + 1)) := (existsSpine i).choose
  have hSpine (i : Fin (depth + 1)) : O.Internal (spine i).val.val ∧ O.branchRank (spine i) = i.val + 1 :=
    (existsSpine i).choose_spec
  have hfirst : spine 0 = O.branchRoot b := by
    by_contra he
    have hlt := O.branchRoot_rank_lt he
    rw [O.branchRoot_rank b, (hSpine 0).2] at hlt
    simp only [Fin.val_zero] at hlt
    omega
  have hlast : spine (Fin.last depth) = p := by
    apply O.spine_unique_at_depth b hNoFork _ _ (hSpine _).1 hpi
    rw [(hSpine _).2, Fin.val_last, hDepth]
  let child := hpi.choose
  have hChild : O.parent child = p.val.val := hpi.choose_spec
  let reserved : O.BranchVertex b := ⟨child, O.child_branch_of p hChild⟩
  have hReservedLeaf : ¬ O.Internal reserved.val.val := by
    intro he
    have hle' := hle reserved he
    have hdist : O.branchRank p + 1 = O.branchRank reserved := by
      have h := O.parentDistance child
      rw [hChild] at h
      exact h
    omega
  let leaves (i : Fin (depth + 1)) := (Finset.univ.filter fun v : O.BranchVertex b =>
    O.parent v.val = (spine i).val.val ∧ ¬ O.Internal v.val.val ∧ v ≠ reserved).toList
  refine ⟨depth, spine, reserved, leaves, hfirst, fun i => (hSpine i).1, fun i => (hSpine i).2,
    ?_, ?_, ?_, hReservedLeaf, ?_, ?_⟩
  · intro i
    have hNe : spine i.succ ≠ O.branchRoot b := by
      intro he
      have hRank := (hSpine i.succ).2
      rw [he, O.branchRoot_rank b] at hRank
      simp only [Fin.val_succ] at hRank
      omega
    have hpne := O.parent_ne_root_of_ne_branchRoot hNe
    let q := O.branchParent (spine i.succ) hpne
    have hqi : O.Internal q.val.val := ⟨(spine i.succ).val, rfl⟩
    have hqDist : O.branchRank q + 1 = O.branchRank (spine i.succ) := O.parentDistance (spine i.succ).val
    have hqeq : q = spine i.castSucc := by
      apply O.spine_unique_at_depth b hNoFork _ _ hqi (hSpine _).1
      have ha := (hSpine i.castSucc).2
      have hb := (hSpine i.succ).2
      simp only [Fin.val_castSucc, Fin.val_succ] at ha hb
      omega
    exact congrArg (fun w : O.BranchVertex b => w.val.val) hqeq
  · intro v hv
    have hLow : 1 ≤ O.branchRank v := by
      by_cases he : v = O.branchRoot b
      · rw [he, O.branchRoot_rank b]
      · have hlt := O.branchRoot_rank_lt he
        rw [O.branchRoot_rank b] at hlt
        omega
    have hHigh : O.branchRank v ≤ depth + 1 := by simpa only [hDepth] using hle v hv
    let i : Fin (depth + 1) := ⟨O.branchRank v - 1, by omega⟩
    refine ⟨i, O.spine_unique_at_depth b hNoFork _ _ (hSpine i).1 hv ?_⟩
    rw [(hSpine i).2]
    change O.branchRank v - 1 + 1 = O.branchRank v
    omega
  · rw [hlast]
    exact hChild
  · intro i
    exact Finset.nodup_toList _
  · intro i v
    simp [leaves]

namespace SpineBatchPartition

variable {O : RootedOrientation G root} {b : O.Branch}

theorem spine_injective (S : O.SpineBatchPartition b) : Function.Injective S.spine := by
  intro i j he
  apply Fin.ext
  have h := congrArg O.branchRank he
  rw [S.spineRank, S.spineRank] at h
  omega

theorem leaf_covers (S : O.SpineBatchPartition b) {v : O.BranchVertex b}
    (hv : ¬ O.Internal v.val.val) (hne : v ≠ S.reserved) : ∃ i, v ∈ S.leaves i := by
  have hNotRoot : v ≠ O.branchRoot b := by
    intro he
    apply hv
    rw [he, ← S.spineRoot]
    exact S.spineInternal 0
  have hpne := O.parent_ne_root_of_ne_branchRoot hNotRoot
  let p := O.branchParent v hpne
  have hpi : O.Internal p.val.val := ⟨v.val, rfl⟩
  obtain ⟨i, hi⟩ := S.spineCovers p hpi
  exact ⟨i, (S.leafMem i v).mpr ⟨(congrArg (fun w : O.BranchVertex b => w.val.val) hi).symm, hv, hne⟩⟩

/-- Read the spine in order. A block consists of its spine vertex followed
by the children at that vertex, with the reserved leaf excluded. -/
def ordered (S : O.SpineBatchPartition b) : List (O.BranchVertex b) :=
  (List.ofFn fun i => S.spine i :: S.leaves i).flatten ++ [S.reserved]

theorem ordered_covers (S : O.SpineBatchPartition b) (v : O.BranchVertex b) : v ∈ S.ordered := by
  by_cases he : v = S.reserved
  · exact List.mem_append_right _ (List.mem_singleton.mpr he)
  · apply List.mem_append_left
    apply List.mem_flatten.mpr
    by_cases hi : O.Internal v.val.val
    · obtain ⟨i, rfl⟩ := S.spineCovers v hi
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_cons_self⟩
    · obtain ⟨i, hm⟩ := S.leaf_covers hi he
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_cons_of_mem _ hm⟩

private theorem flatten_fin_nodup {α : Type*} {n : ℕ} (blocks : Fin n → List α)
    (hr : ∀ i, (blocks i).Nodup)
    (hij : ∀ ⦃i j⦄, i ≠ j → ∀ a ∈ blocks i, ∀ b ∈ blocks j, a ≠ b) :
    (List.ofFn blocks).flatten.Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.nodup_append]
    refine ⟨hr 0, ih _ (fun i => hr i.succ) ?_, ?_⟩
    · intro i j hne
      apply hij
      exact fun h => hne (Fin.succ_injective _ h)
    · intro a ha b hb
      obtain ⟨xs, hx, hb⟩ := List.mem_flatten.mp hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hij j.succ_ne_zero.symm a ha b hb

theorem ordered_nodup (S : O.SpineBatchPartition b) : S.ordered.Nodup := by
  unfold ordered
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · apply flatten_fin_nodup
    · intro i
      refine List.nodup_cons.mpr ⟨?_, S.leavesNodup i⟩
      intro hm
      exact ((S.leafMem i _).mp hm).2.1 (S.spineInternal i)
    · intro i j hij u hu v hv he
      subst v
      rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hv with he | hv
      · exact hij (S.spine_injective he)
      · exact ((S.leafMem j _).mp hv).2.1 (S.spineInternal i)
      · exact ((S.leafMem i _).mp hu).2.1 (he ▸ S.spineInternal j)
      · have h := ((S.leafMem i _).mp hu).1.symm.trans ((S.leafMem j _).mp hv).1
        have heq : S.spine i = S.spine j := Subtype.ext (Subtype.ext h)
        exact hij (S.spine_injective heq)
  · intro a ha b hb he
    have hb' := List.mem_singleton.mp hb
    subst b
    subst a
    obtain ⟨block, hblock, hm⟩ := List.mem_flatten.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hblock
    rcases List.mem_cons.mp hm with he | hm
    · exact S.reservedLeaf (he ▸ S.spineInternal i)
    · exact ((S.leafMem i _).mp hm).2.2 rfl

noncomputable def orderKey (S : O.SpineBatchPartition b) (v : O.BranchVertex b) : ℕ := by
  classical
  exact if v = S.reserved then 2 * S.depth + 4 else
    if O.Internal v.val.val then 2 * O.branchRank v else 2 * G.dist (O.parent v.val) root + 1

private theorem key_internal (S : O.SpineBatchPartition b) {v : O.BranchVertex b}
    (h : O.Internal v.val.val) : S.orderKey v = 2 * O.branchRank v := by
  classical
  have hne : v ≠ S.reserved := fun he => S.reservedLeaf (he ▸ h)
  simp [orderKey, hne, h]

private theorem key_spine (S : O.SpineBatchPartition b) (i : Fin (S.depth + 1)) :
    S.orderKey (S.spine i) = 2 * (i.val + 1) := by
  rw [S.key_internal (S.spineInternal i), S.spineRank]

private theorem key_leaf (S : O.SpineBatchPartition b) {i : Fin (S.depth + 1)}
    {v : O.BranchVertex b} (h : v ∈ S.leaves i) : S.orderKey v = 2 * (i.val + 1) + 1 := by
  classical
  obtain ⟨hParent, hLeaf, hne⟩ := (S.leafMem i v).mp h
  simp [orderKey, hParent, hLeaf, hne,
    show G.dist (S.spine i).val.val root = i.val + 1 from S.spineRank i]

private theorem key_mem_block (S : O.SpineBatchPartition b) {i : Fin (S.depth + 1)}
    {v : O.BranchVertex b} (h : v ∈ S.spine i :: S.leaves i) :
    2 * (i.val + 1) ≤ S.orderKey v ∧ S.orderKey v ≤ 2 * (i.val + 1) + 1 := by
  rcases List.mem_cons.mp h with rfl | h
  · rw [S.key_spine]
    omega
  · rw [S.key_leaf h]
    omega

private theorem flatten_fin_pairwise {α : Type*} {r : α → α → Prop} {n : ℕ}
    (blocks : Fin n → List α)
    (hr : ∀ i, (blocks i).Pairwise r)
    (hij : ∀ ⦃i j⦄, i < j → ∀ a ∈ blocks i, ∀ b ∈ blocks j, r a b) :
    (List.ofFn blocks).flatten.Pairwise r := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.pairwise_append]
    refine ⟨hr 0, ih _ (fun i => hr i.succ) ?_, ?_⟩
    · intro i j hlt
      exact hij (Fin.succ_lt_succ_iff.mpr hlt)
    · intro a ha b hb
      obtain ⟨block, hblock, hm⟩ := List.mem_flatten.mp hb
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hblock
      exact hij (show (0 : Fin (n + 1)) < j.succ from Nat.zero_lt_succ _) a ha b hm

theorem ordered_keys (S : O.SpineBatchPartition b) :
    S.ordered.Pairwise (fun u v => S.orderKey u ≤ S.orderKey v) := by
  classical
  unfold ordered
  rw [List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · apply flatten_fin_pairwise
    · intro i
      rw [List.pairwise_cons]
      refine ⟨fun v hv => (S.key_mem_block (List.mem_cons_of_mem _ hv)).1.trans_eq' (S.key_spine i).symm, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro k l hk hl _
      rw [S.key_leaf (List.getElem_mem hk), S.key_leaf (List.getElem_mem hl)]
    · intro i j hij u hu v hv
      have hii : i.val < j.val := hij
      have h₁ := (S.key_mem_block hu).2
      have h₂ := (S.key_mem_block hv).1
      omega
  · intro u hu v hv
    obtain ⟨block, hblock, hm⟩ := List.mem_flatten.mp hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hblock
    have hBound := (S.key_mem_block hm).2
    obtain rfl := List.mem_singleton.mp hv
    rw [show S.orderKey S.reserved = 2 * S.depth + 4 by simp [orderKey]]
    have hi := i.isLt
    omega

theorem parent_key_lt (S : O.SpineBatchPartition b) (v : O.BranchVertex b)
    (h : O.parent v.val ≠ root) : S.orderKey (O.branchParent v h) < S.orderKey v := by
  classical
  let p := O.branchParent v h
  have hpi : O.Internal p.val.val := ⟨v.val, rfl⟩
  have hParentRank : O.branchRank p + 1 = O.branchRank v := O.parentDistance v.val
  change S.orderKey p < S.orderKey v
  rw [S.key_internal hpi]
  by_cases he : v = S.reserved
  · have hEq : O.branchRank p = S.depth + 1 := by
      change G.dist (O.parent v.val) root = S.depth + 1
      rw [he, S.reservedParent]
      exact S.spineRank (Fin.last S.depth)
    rw [he, orderKey, if_pos rfl, hEq]
    omega
  · by_cases hi : O.Internal v.val.val
    · rw [S.key_internal hi]
      omega
    · rw [orderKey, if_neg he, if_neg hi]
      change 2 * O.branchRank p < 2 * O.branchRank p + 1
      omega

/-- An enumeration that follows the spine batches and ends at the reserved leaf. -/
noncomputable def orderedEquiv (S : O.SpineBatchPartition b) :
    Fin S.ordered.length ≃ O.BranchVertex b := by
  apply Equiv.ofBijective (fun i => S.ordered[i.val])
  constructor
  · intro i j he
    apply Fin.ext
    exact S.ordered_nodup.getElem_inj_iff.mp he
  · intro v
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (S.ordered_covers v)
    exact ⟨⟨i, hi⟩, he⟩

theorem ordered_starts (S : O.SpineBatchPartition b) :
    ∃ rest, S.ordered = S.spine 0 :: rest := by
  refine ⟨S.leaves 0 ++ (List.ofFn fun i : Fin S.depth => S.spine i.succ :: S.leaves i.succ).flatten
    ++ [S.reserved], ?_⟩
  simp only [ordered, List.ofFn_succ, List.flatten_cons, List.cons_append, List.append_assoc]

theorem ordered_length (S : O.SpineBatchPartition b) [Fintype (O.BranchVertex b)] :
    S.ordered.length = Fintype.card (O.BranchVertex b) := by
  simpa using Fintype.card_congr S.orderedEquiv

/-- The spine-batch order is an actual parent-before-child order. -/
noncomputable def indexedSpine (S : O.SpineBatchPartition b) (n : ℕ)
    (hlen : S.ordered.length = n + 1) : O.IndexedBranch b n := by
  let enumeration := (finCongr hlen.symm).trans S.orderedEquiv
  have hFirst : enumeration 0 = O.branchRoot b := by
    have hget : S.ordered[0] = S.spine 0 := by
      obtain ⟨rest, he⟩ := S.ordered_starts
      simp [he]
    exact hget.trans S.spineRoot
  have hParent (i : Fin n) : O.parent (enumeration i.succ).val ≠ root := by
    apply O.parent_ne_root_of_ne_branchRoot
    intro he
    exact Fin.succ_ne_zero i (enumeration.injective (he.trans hFirst.symm))
  let index (i : Fin n) := enumeration.symm (O.branchParent (enumeration i.succ) (hParent i))
  have hindex (i : Fin n) : enumeration (index i) = O.branchParent (enumeration i.succ) (hParent i) :=
    enumeration.apply_symm_apply _
  refine ⟨enumeration, hFirst, index, ?_, ?_⟩
  · intro i
    have hkey := S.parent_key_lt (enumeration i.succ) (hParent i)
    rw [← hindex] at hkey
    by_contra hn
    have hle : i.succ ≤ index i := le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hlt | he
    · have hi : i.succ.val < S.ordered.length := by simp [hlen]
      have hj : (index i).val < S.ordered.length := by rw [hlen]; exact (index i).isLt
      have ho : S.orderKey (enumeration i.succ) ≤ S.orderKey (enumeration (index i)) :=
        List.pairwise_iff_getElem.mp S.ordered_keys _ _ hi hj hlt
      exact (not_lt_of_ge ho) hkey
    · rw [he] at hkey
      exact (lt_irrefl _) hkey
  · intro i
    exact congrArg (fun v : O.BranchVertex b => v.val.val) (hindex i)

end SpineBatchPartition

namespace SpineRows

open RootedChains

variable {α : Type*}

structure Row (α : Type*) where
  child : α
  parent : α
  label : Coeff
  shift : Coeff

def Row.childEntry (r : Row α) : α × Coeff := (r.child, r.label)

def Row.parentEntry (r : Row α) : α × Coeff := (r.parent, r.shift)

def leafRows (parent : α) (p x : Coeff) (leaves : List α) : List (Row α) :=
  (leaves.zip (labels plus x (List.replicate leaves.length p))).map
    fun vc => ⟨vc.1, parent, vc.2, p⟩

private theorem leafRows_label (parent : α) (p x : Coeff) (leaves : List α) :
    (leafRows parent p x leaves).map Row.label = labels plus x (List.replicate leaves.length p) := by
  unfold leafRows
  rw [List.map_map]
  exact List.map_snd_zip (by simp)

private theorem leafRows_shift (parent : α) (p x : Coeff) (leaves : List α) :
    (leafRows parent p x leaves).map Row.shift = List.replicate leaves.length p := by
  simp [leafRows, List.map_map, Function.comp_def]

private theorem leafRows_child (parent : α) (p x : Coeff) (leaves : List α) :
    (leafRows parent p x leaves).map Row.child = leaves := by
  unfold leafRows
  rw [List.map_map]
  exact List.map_fst_zip (by simp)

private theorem leafRows_mem {parent : α} {p x : Coeff} {leaves : List α} {r : Row α}
    (h : r ∈ leafRows parent p x leaves) : r.child ∈ leaves ∧ r.parentEntry = (parent, p) := by
  obtain ⟨entry, hEntry, rfl⟩ := List.mem_map.mp h
  exact ⟨(List.of_mem_zip hEntry).1, rfl⟩

def rows (parent : α) (p x : Coeff) (leaves : List α) : List (α × List α) → List (Row α)
  | [] => leafRows parent p x leaves
  | (next, nextLeaves) :: rest =>
    let q := leafOutput p x leaves.length
    leafRows parent p x leaves ++
      ⟨next, parent, q, p⟩ :: rows next q (plus q p) nextLeaves rest

def earlierCounts (leaves : List α) : List (α × List α) → List ℕ
  | [] => []
  | (_, nextLeaves) :: rest => leaves.length :: earlierCounts nextLeaves rest

def terminalBatch (parent : α) (leaves : List α) : List (α × List α) → α × List α
  | [] => (parent, leaves)
  | (next, nextLeaves) :: rest => terminalBatch next nextLeaves rest

theorem terminalBatch_snd (parent parent' : α) (leaves : List α) (rest : List (α × List α)) :
    (terminalBatch parent leaves rest).2 = (terminalBatch parent' leaves rest).2 := by
  cases rest <;> simp [terminalBatch]

theorem rows_label (parent : α) (p x : Coeff) (leaves : List α) (rest : List (α × List α)) :
    (rows parent p x leaves rest).map Row.label =
      labels plus x (spineShifts p x (terminalBatch parent leaves rest).2.length (earlierCounts leaves rest)) := by
  induction rest generalizing parent p x leaves with
  | nil => exact leafRows_label parent p x leaves
  | cons t rest ih =>
    obtain ⟨next, nextLeaves⟩ := t
    simp only [rows, terminalBatch, earlierCounts, List.map_append, List.map_cons,
      leafRows_label, ih, spineShifts, chain_labels_append, output_replicate,
      labels, List.cons_append, List.append_assoc, List.nil_append]

theorem rows_shift (parent : α) (p x : Coeff) (leaves : List α) (rest : List (α × List α)) :
    (rows parent p x leaves rest).map Row.shift =
      spineShifts p x (terminalBatch parent leaves rest).2.length (earlierCounts leaves rest) := by
  induction rest generalizing parent p x leaves with
  | nil => exact leafRows_shift parent p x leaves
  | cons t rest ih =>
    obtain ⟨next, nextLeaves⟩ := t
    simp only [rows, terminalBatch, earlierCounts, List.map_append, List.map_cons,
      leafRows_shift, ih, spineShifts, List.cons_append, List.append_assoc, List.nil_append]

theorem rows_child (parent : α) (p x : Coeff) (leaves : List α) (rest : List (α × List α)) :
    parent :: (rows parent p x leaves rest).map Row.child =
      (parent :: leaves) ++ (rest.map fun block => block.1 :: block.2).flatten := by
  induction rest generalizing parent p x leaves with
  | nil => simp [rows, leafRows_child]
  | cons t rest ih =>
    obtain ⟨next, nextLeaves⟩ := t
    simp only [rows, List.map_append, List.map_cons, leafRows_child, List.flatten_cons,
      List.cons_append]
    suffices next :: (rows next (leafOutput p x leaves.length) (plus (leafOutput p x leaves.length) p)
        nextLeaves rest).map Row.child = next :: nextLeaves ++
        (rest.map fun block => block.1 :: block.2).flatten by
      rw [this, List.cons_append]
    simpa only [List.cons_append] using
      (ih next (leafOutput p x leaves.length) (plus (leafOutput p x leaves.length) p) nextLeaves)

def Actual (childOf : α → α → Prop) (parent : α) (leaves : List α) :
    List (α × List α) → Prop
  | [] => ∀ v ∈ leaves, childOf v parent
  | (next, nextLeaves) :: rest =>
    (∀ v ∈ leaves, childOf v parent) ∧ childOf next parent ∧ Actual childOf next nextLeaves rest

theorem actual_ofFn (childOf : α → α → Prop) {n : ℕ} (spine : Fin (n + 1) → α)
    (leaves : Fin (n + 1) → List α) (hLeaf : ∀ i v, v ∈ leaves i → childOf v (spine i))
    (hParent : ∀ i : Fin n, childOf (spine i.succ) (spine i.castSucc)) :
    Actual childOf (spine 0) (leaves 0)
      (List.ofFn fun i : Fin n => (spine i.succ, leaves i.succ)) := by
  induction n with
  | zero => simpa [Actual] using hLeaf 0
  | succ n ih =>
    rw [List.ofFn_succ, Actual]
    exact ⟨hLeaf 0, hParent 0, ih (spine ∘ Fin.succ) (leaves ∘ Fin.succ)
      (fun i => hLeaf i.succ) (fun i => hParent i.succ)⟩

theorem terminal_ofFn {n : ℕ} (spine : Fin (n + 1) → α) (leaves : Fin (n + 1) → List α) :
    terminalBatch (spine 0) (leaves 0) (List.ofFn fun i : Fin n => (spine i.succ, leaves i.succ)) =
      (spine (Fin.last n), leaves (Fin.last n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, terminalBatch]
    exact ih (spine ∘ Fin.succ) (leaves ∘ Fin.succ)

theorem actual_rows {childOf : α → α → Prop} (parent : α) (p x : Coeff)
    (leaves : List α) (rest : List (α × List α)) (h : Actual childOf parent leaves rest) :
    ∀ r ∈ rows parent p x leaves rest, childOf r.child r.parent ∧
      r.parentEntry ∈ (parent, p) :: (rows parent p x leaves rest).map Row.childEntry := by
  induction rest generalizing parent p x leaves with
  | nil =>
    intro r hr
    obtain ⟨hv, he⟩ := leafRows_mem hr
    refine ⟨?_, he ▸ List.mem_cons_self⟩
    rw [show r.parent = parent from congrArg Prod.fst he]
    exact h _ hv
  | cons t rest ih =>
    obtain ⟨next, nextLeaves⟩ := t
    obtain ⟨hLeaves, hNext, hRest⟩ := h
    intro r hr
    rw [rows, List.mem_append, List.mem_cons] at hr
    rcases hr with hLeaf | rfl | htail
    · obtain ⟨hv, he⟩ := leafRows_mem hLeaf
      refine ⟨?_, he ▸ List.mem_cons_self⟩
      rw [show r.parent = parent from congrArg Prod.fst he]
      exact hLeaves _ hv
    · exact ⟨hNext, List.mem_cons_self⟩
    · obtain ⟨hActual, hm⟩ := ih next (leafOutput p x leaves.length) (plus (leafOutput p x leaves.length) p)
        nextLeaves hRest r htail
      refine ⟨hActual, List.mem_cons_of_mem _ ?_⟩
      rw [rows, List.map_append, List.map_cons]
      exact List.mem_append_right _ hm

theorem terminal_entry (parent : α) (p x : Coeff) (leaves : List α) (rest : List (α × List α)) :
    ((terminalBatch parent leaves rest).1, spineParent p x (earlierCounts leaves rest)) ∈
      (parent, p) :: (rows parent p x leaves rest).map Row.childEntry := by
  induction rest generalizing parent p x leaves with
  | nil => exact List.mem_cons_self
  | cons t rest ih =>
    obtain ⟨next, nextLeaves⟩ := t
    apply List.mem_cons_of_mem
    rw [rows, List.map_append, List.map_cons]
    apply List.mem_append_right
    exact ih next (leafOutput p x leaves.length) (plus (leafOutput p x leaves.length) p) nextLeaves

private theorem colours_zip (x : Coeff) (shifts : List Coeff) :
    colours plus x shifts = List.zipWith plus (labels plus x shifts) shifts := by
  induction shifts generalizing x with
  | nil => rfl
  | cons shift rest ih => simp [colours, labels, ih]

theorem rows_colour (parent : α) (p x : Coeff) (leaves : List α) (rest : List (α × List α)) :
    (rows parent p x leaves rest).map (fun r => plus r.label r.shift) =
      colours plus x (spineShifts p x (terminalBatch parent leaves rest).2.length (earlierCounts leaves rest)) := by
  rw [colours_zip, ← rows_label, ← rows_shift]
  induction rows parent p x leaves rest with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ← ih]

end SpineRows

namespace SpineBatchPartition

open RootedChains SpineRows

variable {O : RootedOrientation G root} {b : O.Branch}

def laterBatches (S : O.SpineBatchPartition b) : List (O.BranchVertex b × List (O.BranchVertex b)) :=
  List.ofFn (fun i : Fin S.depth => (S.spine i.succ, S.leaves i.succ))

def earlierLeafCounts (S : O.SpineBatchPartition b) : List ℕ :=
  earlierCounts (S.leaves 0) S.laterBatches

def terminalLeafCount (S : O.SpineBatchPartition b) : ℕ :=
  (S.leaves (Fin.last S.depth)).length

def scheduledRows (S : O.SpineBatchPartition b) : List (Row (O.BranchVertex b)) :=
  rows (S.spine 0) RootedChains.root start (S.leaves 0) S.laterBatches

def entries (S : O.SpineBatchPartition b) : List (O.BranchVertex b × Coeff) :=
  (S.spine 0, RootedChains.root) :: S.scheduledRows.map Row.childEntry

theorem entries_vertices (S : O.SpineBatchPartition b) :
    S.entries.map Prod.fst ++ [S.reserved] = S.ordered := by
  rw [entries, List.map_cons, List.map_map]
  change (S.spine 0 :: S.scheduledRows.map Row.child) ++ [S.reserved] = S.ordered
  rw [scheduledRows, rows_child]
  simp only [ordered, laterBatches, List.map_ofFn, Function.comp_def, List.ofFn_succ,
    List.flatten_cons]

theorem entries_coefficients (S : O.SpineBatchPartition b) :
    S.entries.map Prod.snd = RootedChains.root ::
      labels plus start (spineShifts RootedChains.root start S.terminalLeafCount S.earlierLeafCounts) := by
  rw [entries, List.map_cons, List.map_map]
  change RootedChains.root :: S.scheduledRows.map Row.label = _
  rw [scheduledRows, rows_label]
  simp only [earlierLeafCounts, terminalLeafCount, laterBatches, terminal_ofFn]

theorem scheduled_colours (S : O.SpineBatchPartition b) :
    S.scheduledRows.map (fun r => plus r.label r.shift) =
      colours plus start (spineShifts RootedChains.root start S.terminalLeafCount S.earlierLeafCounts) := by
  rw [scheduledRows, rows_colour]
  simp only [earlierLeafCounts, terminalLeafCount, laterBatches, terminal_ofFn]

theorem scheduled_row_actual (S : O.SpineBatchPartition b) {r : Row (O.BranchVertex b)}
    (hr : r ∈ S.scheduledRows) :
    O.parent r.child.val = r.parent.val.val ∧ r.childEntry ∈ S.entries ∧ r.parentEntry ∈ S.entries := by
  have hValid := actual_ofFn (fun c p : O.BranchVertex b => O.parent c.val = p.val.val) S.spine S.leaves
    (fun i v hv => ((S.leafMem i v).mp hv).1) S.spineParent
  obtain ⟨hActual, hParent⟩ := actual_rows (S.spine 0) RootedChains.root start (S.leaves 0) S.laterBatches hValid _ hr
  exact ⟨hActual, List.mem_cons_of_mem _ (List.mem_map_of_mem hr), hParent⟩

theorem terminal_parent_entry (S : O.SpineBatchPartition b) :
    (S.spine (Fin.last S.depth), RootedChains.spineParent RootedChains.root start S.earlierLeafCounts) ∈ S.entries := by
  have h := terminal_entry (S.spine 0) RootedChains.root start (S.leaves 0) S.laterBatches
  simpa only [earlierLeafCounts, entries, scheduledRows, laterBatches, terminal_ofFn] using h

end SpineBatchPartition

end Lax902677Proofs.RootedOrientation

end
