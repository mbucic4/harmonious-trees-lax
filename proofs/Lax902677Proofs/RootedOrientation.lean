import Lax902677Proofs.Main
import Lax902677Proofs.TreeCounts

/-!
Graph-to-parent orientation for the rooted constructions. Each nonroot vertex
is assigned the neighbour one step closer to the root. Every undirected edge
appears exactly once in this orientation.
-/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V} {root : V}

structure RootedOrientation (G : SimpleGraph V) (root : V) where
  parent : {v : V // v ≠ root} → V
  adjacent : ∀ v, G.Adj v.val (parent v)
  parentDistance : ∀ v, G.dist (parent v) root + 1 = G.dist v.val root

namespace RootedOrientation

theorem exists_parent (hG : G.IsTree) (v : V) (hv : v ≠ root) :
    ∃ p, G.Adj v p ∧ G.dist p root + 1 = G.dist v root := by
  obtain ⟨path, hp⟩ := hG.connected.exists_walk_length_eq_dist v root
  have hNonempty : ¬ path.Nil := SimpleGraph.Walk.not_nil_of_ne hv
  let p := path.snd
  have hpAdj : G.Adj v p := path.adj_snd hNonempty
  have hTail : G.dist p root ≤ path.tail.length := SimpleGraph.dist_le path.tail
  have hLength := path.length_tail_add_one hNonempty
  have hTriangle := hG.connected.dist_triangle (u := v) (v := p) (w := root)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpAdj] at hTriangle
  exact ⟨p, hpAdj, by omega⟩

noncomputable def ofTree (hG : G.IsTree) (root : V) : RootedOrientation G root where
  parent v := (exists_parent hG v.val v.property).choose
  adjacent v := (exists_parent hG v.val v.property).choose_spec.1
  parentDistance v := (exists_parent hG v.val v.property).choose_spec.2

def edgeFromChild (O : RootedOrientation G root) (v : {x : V // x ≠ root}) : G.edgeSet :=
  ⟨s(v.val, O.parent v), O.adjacent v⟩

theorem edgeFromChild_injective (O : RootedOrientation G root) :
    Function.Injective O.edgeFromChild := by
  intro a b h
  have hEdges : s(a.val, O.parent a) = s(b.val, O.parent b) := congrArg Subtype.val h
  rcases (Sym2.mk_eq_mk_iff (p := (a.val, O.parent a)) (q := (b.val, O.parent b))).mp hEdges with
    hSame | hReverse
  · exact Subtype.ext (congrArg Prod.fst hSame)
  · have ha : a.val = O.parent b := congrArg Prod.fst hReverse
    have hb : O.parent a = b.val := congrArg Prod.snd hReverse
    have hDa := O.parentDistance a
    have hDb := O.parentDistance b
    rw [← ha] at hDb
    rw [hb] at hDa
    omega

/-- The child of each edge is uniquely determined by its distance from the root. -/
noncomputable def edgeEquiv [Finite V] (O : RootedOrientation G root) (hG : G.IsTree) :
    {v : V // v ≠ root} ≃ G.edgeSet := by
  apply Equiv.ofBijective O.edgeFromChild
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨O.edgeFromChild_injective, ?_⟩
  have hVertices : Nat.card {v : V // v ≠ root} + 1 = Nat.card V := by
    have hCount := Set.ncard_compl_add_ncard ({root} : Set V)
    rw [Set.ncard_singleton] at hCount
    exact hCount
  have hEdges := (tree_edge_count hG)
  change Nat.card G.edgeSet + 1 = Nat.card V at hEdges
  omega

theorem edge_is_parent_edge [Finite V] (O : RootedOrientation G root) (hG : G.IsTree) (e : G.edgeSet) :
    ∃! v, O.edgeFromChild v = e := by
  obtain ⟨v, hv⟩ := (O.edgeEquiv hG).surjective e
  exact ⟨v, hv, fun w hw => O.edgeFromChild_injective (hw.trans hv.symm)⟩

/-- A branch is identified with its first vertex below the root. -/
abbrev Branch (O : RootedOrientation G root) := {v : {x : V // x ≠ root} // O.parent v = root}

noncomputable def branchOf (O : RootedOrientation G root) (v : {x : V // x ≠ root}) : O.Branch := by
  classical
  exact if h : O.parent v = root then ⟨v, h⟩ else O.branchOf ⟨O.parent v, h⟩
termination_by G.dist v.val root
decreasing_by
  have hc := O.parentDistance v
  simp_wf
  omega

theorem branchOf_child (O : RootedOrientation G root) (v : O.Branch) : O.branchOf v.val = v := by
  rw [branchOf]
  simp [v.property]

theorem branchOf_parent (O : RootedOrientation G root) (v : {x : V // x ≠ root})
    (hv : O.parent v ≠ root) : O.branchOf ⟨O.parent v, hv⟩ = O.branchOf v := by
  conv_rhs => rw [branchOf]
  simp [hv]

theorem parent_eq_root_of_adj (O : RootedOrientation G root) (v : {x : V // x ≠ root})
    (hv : G.Adj v.val root) : O.parent v = root := by
  by_contra hn
  have hDist : G.dist v.val root = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hv
  have hParent := O.parentDistance v
  have hGrandparent := O.parentDistance ⟨O.parent v, hn⟩
  change G.dist (O.parent ⟨O.parent v, hn⟩) root + 1 = G.dist (O.parent v) root at hGrandparent
  omega

noncomputable def rankList {W : Type*} [Fintype W] (rank : W → ℕ) : List W :=
  Finset.univ.toList.mergeSort (fun u v => decide (rank u ≤ rank v))

theorem rankList_length {W : Type*} [Fintype W] (rank : W → ℕ) :
    (rankList rank).length = Fintype.card W := by simp [rankList]

theorem rankList_nodup {W : Type*} [Fintype W] (rank : W → ℕ) : (rankList rank).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

private theorem rankList_sorted {W : Type*} [Fintype W] (rank : W → ℕ) :
    (rankList rank).Pairwise (fun u v => rank u ≤ rank v) := by
  have hTrans (u v w : W) (huv : decide (rank u ≤ rank v)) (hvw : decide (rank v ≤ rank w)) :
      decide (rank u ≤ rank w) := decide_eq_true ((of_decide_eq_true huv).trans (of_decide_eq_true hvw))
  have hTotal (u v : W) : decide (rank u ≤ rank v) || decide (rank v ≤ rank u) := by
    simp [le_total]
  have h := List.pairwise_mergeSort hTrans hTotal (Finset.univ : Finset W).toList
  exact h.imp (fun hlt => of_decide_eq_true hlt)

/-- Enumerate a finite vertex set with weakly increasing rank. -/
noncomputable def increasingEnumeration {W : Type*} [Fintype W] (rank : W → ℕ) :
    Fin (Fintype.card W) ≃ W := by
  let f (i : Fin (Fintype.card W)) := (rankList rank)[i.val]'(by rw [rankList_length]; exact i.isLt)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simp⟩)
  intro i j h
  exact Fin.ext ((rankList_nodup rank).getElem_inj_iff.mp h)

theorem increasingEnumeration_monotone {W : Type*} [Fintype W] (rank : W → ℕ) :
    Monotone (rank ∘ increasingEnumeration rank) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (rankList_sorted rank)
      i.val j.val (by rw [rankList_length]; exact i.isLt) (by rw [rankList_length]; exact j.isLt) hij

theorem increasingEnumeration_earlier {W : Type*} [Fintype W] {rank : W → ℕ} {u v : W}
    (h : rank u < rank v) : (increasingEnumeration rank).symm u < (increasingEnumeration rank).symm v := by
  by_contra! hNot
  have hLe := increasingEnumeration_monotone rank hNot
  exact not_le_of_gt h (by simpa [Function.comp_apply] using hLe)

abbrev BranchVertex (O : RootedOrientation G root) (b : O.Branch) :=
  {v : {x : V // x ≠ root} // O.branchOf v = b}

def branchRoot (O : RootedOrientation G root) (b : O.Branch) : O.BranchVertex b :=
  ⟨b.val, O.branchOf_child b⟩

def branchParent (O : RootedOrientation G root) {b : O.Branch} (v : O.BranchVertex b)
    (h : O.parent v.val ≠ root) : O.BranchVertex b :=
  ⟨⟨O.parent v.val, h⟩, (O.branchOf_parent v.val h).trans v.property⟩

noncomputable def branchRank (O : RootedOrientation G root) {b : O.Branch} (v : O.BranchVertex b) : ℕ :=
  G.dist v.val.val root

theorem branchRoot_rank (O : RootedOrientation G root) (b : O.Branch) :
    O.branchRank (O.branchRoot b) = 1 := by
  have h := O.parentDistance b.val
  simpa [branchRank, branchRoot, b.property] using h.symm

theorem parent_ne_root_of_ne_branchRoot (O : RootedOrientation G root) {b : O.Branch}
    {v : O.BranchVertex b} (hNe : v ≠ O.branchRoot b) : O.parent v.val ≠ root := by
  intro hp
  let bv : O.Branch := ⟨v.val, hp⟩
  have hEq : bv = b := (O.branchOf_child bv).symm.trans v.property
  have hVertex := congrArg (fun w : O.Branch => w.val) hEq
  exact hNe (Subtype.ext hVertex)

theorem branchRoot_rank_lt (O : RootedOrientation G root) {b : O.Branch} {v : O.BranchVertex b}
    (hNe : v ≠ O.branchRoot b) : O.branchRank (O.branchRoot b) < O.branchRank v := by
  have h := O.parent_ne_root_of_ne_branchRoot hNe
  have hParent := O.parentDistance v.val
  have hGrandparent := O.parentDistance (O.branchParent v h).val
  rw [O.branchRoot_rank]
  change 1 < G.dist v.val.val root
  change G.dist (O.parent (O.branchParent v h).val) root + 1 = G.dist (O.parent v.val) root at hGrandparent
  omega

/-- Enumerate one branch beginning at its root, with each parent before its children. -/
noncomputable def branchEnumeration (O : RootedOrientation G root) {b : O.Branch}
    [Fintype (O.BranchVertex b)] : Fin (Fintype.card (O.BranchVertex b)) ≃ O.BranchVertex b :=
  increasingEnumeration O.branchRank

theorem branchEnumeration_zero (O : RootedOrientation G root) {b : O.Branch}
    [Fintype (O.BranchVertex b)] (h : 0 < Fintype.card (O.BranchVertex b)) :
    O.branchEnumeration ⟨0, h⟩ = O.branchRoot b := by
  let f : Fin (Fintype.card (O.BranchVertex b)) ≃ O.BranchVertex b := O.branchEnumeration
  by_contra hNe
  have hMin := O.branchRoot_rank_lt hNe
  have hLe := increasingEnumeration_monotone O.branchRank
    (show (⟨0, h⟩ : Fin (Fintype.card (O.BranchVertex b))) ≤ f.symm (O.branchRoot b) by
      exact Nat.zero_le _)
  change O.branchRank (f ⟨0, h⟩) ≤ O.branchRank (f (f.symm (O.branchRoot b))) at hLe
  rw [Equiv.apply_symm_apply] at hLe
  exact not_le_of_gt hMin hLe

theorem branchEnumeration_parent_earlier (O : RootedOrientation G root) {b : O.Branch}
    [Fintype (O.BranchVertex b)] (v : O.BranchVertex b) (h : O.parent v.val ≠ root) :
    O.branchEnumeration.symm (O.branchParent v h) < O.branchEnumeration.symm v := by
  apply increasingEnumeration_earlier
  have hDist := O.parentDistance v.val
  change G.dist (O.parent v.val) root < G.dist v.val.val root
  omega

end RootedOrientation

end Lax902677Proofs
