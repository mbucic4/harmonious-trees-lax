import Lax902677Proofs.Main

/-!
The skeleton and its available direct leaves for the bounded-routing
construction on a finite tree.
-/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V}

def skeletonVertices (G : SimpleGraph V) : Set V :=
  {x | ¬ (G.neighborSet x).Subsingleton}

theorem skeleton_isTree (hG : G.IsTree) {g : V} (hg : g ∈ skeletonVertices G) :
    (G.induce (skeletonVertices G)).IsTree := by
  let leaves : Set V := {x | (G.neighborSet x).Subsingleton}
  change (G.induce leavesᶜ).IsTree
  exact induce_compl_leaves_isTree hG leaves ⟨g, hg⟩ (fun _ hv => hv)

theorem leaf_outside_skeleton {leaf hub : V} (h : IsLeafAt G leaf hub) :
    leaf ∉ skeletonVertices G :=
  fun hn => hn h.subsingleton_neighborSet

private theorem reachable_mem_of_adj_closed {s : Set V}
    (hClosed : ∀ ⦃v w⦄, v ∈ s → G.Adj v w → w ∈ s)
    {a b : V} (hReach : G.Reachable a b) (ha : a ∈ s) : b ∈ s := by
  obtain ⟨walk⟩ := hReach
  induction walk with
  | nil => exact ha
  | cons hAdj _ ih => exact ih (hClosed ha hAdj)

theorem outside_skeleton_leaf_at_skeleton (hConnected : G.Connected)
    {g : V} (hg : g ∈ skeletonVertices G) {w : V} (hw : w ∉ skeletonVertices G) :
    ∃ v ∈ skeletonVertices G, IsLeafAt G w v := by
  classical
  have hW : (G.neighborSet w).Subsingleton := by simpa [skeletonVertices] using hw
  have hNe : w ≠ g := fun he => hw (he.symm ▸ hg)
  obtain ⟨walk⟩ := hConnected w g
  have hNonempty := SimpleGraph.Walk.not_nil_of_ne hNe (p := walk)
  let v := walk.snd
  have hWV : G.Adj w v := walk.adj_snd hNonempty
  have hLeafW : IsLeafAt G w v :=
    ⟨hWV, fun x hx => hW hx hWV⟩
  refine ⟨v, ?_, hLeafW⟩
  intro hV
  let pair : Set V := {w, v}
  have hClosed : ∀ ⦃a b⦄, a ∈ pair → G.Adj a b → b ∈ pair := by
    intro a b ha hb
    change a = w ∨ a = v at ha
    rcases ha with rfl | rfl
    · exact Or.inr (hLeafW.2 _ hb)
    · exact Or.inl (hV hb hWV.symm)
  have hG : g ∈ pair := reachable_mem_of_adj_closed hClosed (hConnected w g) (Or.inl rfl)
  rcases hG with he | he
  · exact hNe he.symm
  · exact (show g ∉ skeletonVertices G from he.symm ▸ not_not.mpr hV) hg

noncomputable def directLeavesFinset [Finite V] (G : SimpleGraph V) (hub : V) : Finset V := by
  classical
  let : Fintype V := Fintype.ofFinite _
  exact Finset.univ.filter (fun w => IsLeafAt G w hub)

@[simp] theorem mem_directLeavesFinset [Finite V] {hub leaf : V} :
    leaf ∈ directLeavesFinset G hub ↔ IsLeafAt G leaf hub := by
  classical
  simp [directLeavesFinset]

theorem directLeavesFinset_card [Finite V] (G : SimpleGraph V) (hub : V) :
    (directLeavesFinset G hub).card = (leafNeighbours G hub).ncard := by
  have h : (directLeavesFinset G hub : Set V) = leafNeighbours G hub := by
    ext w
    exact mem_directLeavesFinset
  rw [← h, Set.ncard_coe_finset]

theorem directLeavesFinset_disjoint [Finite V] {u v : V} (hne : u ≠ v) :
    Disjoint (directLeavesFinset G u) (directLeavesFinset G v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro w hu hv
  let hu' := mem_directLeavesFinset.mp hu
  let hv' := mem_directLeavesFinset.mp hv
  exact hne (hu'.2 _ hv'.1).symm

theorem hub_in_skeleton_of_two_direct_leaves [Finite V] {u : V}
    (hLeaves : 2 ≤ (directLeavesFinset G u).card) : u ∈ skeletonVertices G := by
  intro hNot
  have hFew : (directLeavesFinset G u).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    exact hNot (mem_directLeavesFinset.mp ha).1.symm (mem_directLeavesFinset.mp hb).1.symm
  omega

end Lax902677Proofs
