import Lax902677Proofs.Core.LightBranches
import Lax902677Proofs.Core.OrdinaryProfile

/-! Identify the retained light vertices in the original hub profile and
bound their number by the number of nonleaves. -/

namespace Lax902677Proofs.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

noncomputable def distinguished (i L : ℕ) : Finset (Fin (n i)) :=
  p.hubVertices i ∪ p.heavy i L

theorem core_mem_iff (i : ℕ) (v : Fin (n i)) :
    v ∈ p.coreVertices i ↔ v ∈ skeletonVertices (G i) := by
  classical
  simp [coreVertices]

theorem distinguished_subset_core (i L : ℕ) (hHub : ∀ j, p.hubs i j ∈ skeletonVertices (G i)) :
    p.distinguished i L ⊆ p.coreVertices i := by
  intro v hv
  rcases Finset.mem_union.mp hv with hh|hh
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hh
    exact (p.core_mem_iff i _).mpr (hHub j)
  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1

theorem parent_leaf (i : ℕ) (hT : (G i).IsTree) {g v : Fin (n i)}
    (hg : g ∈ skeletonVertices (G i)) (hV : v ∉ p.coreVertices i) :
    IsLeafAt (G i) v ((ParentDepth.ofTree hT g).parent v) ∧
      (ParentDepth.ofTree hT g).parent v ∈ p.coreVertices i := by
  have hv : v ∉ skeletonVertices (G i) := fun h => hV ((p.core_mem_iff i v).mpr h)
  obtain ⟨u,hu,hLeaf⟩ := outside_skeleton_leaf_at_skeleton hT.connected hg hv
  have hNe : v ≠ g := fun e => hv (e.symm ▸ hg)
  have hPar : (ParentDepth.ofTree hT g).parent v = u := by
    rw [ParentDepth.ofTree_parent_eq hT hNe]
    exact hLeaf.2 _ ((RootedOrientation.ofTree hT g).adjacent ⟨v,hNe⟩)
  rw [hPar]
  exact ⟨hLeaf,(p.core_mem_iff i _).mpr hu⟩

theorem parent_of_direct_leaf (i : ℕ) (hT : (G i).IsTree) {g v u : Fin (n i)}
    (hg : g ∈ skeletonVertices (G i)) (hv : v ∈ directLeavesFinset (G i) u) :
    (ParentDepth.ofTree hT g).parent v = u := by
  have hLeaf := mem_directLeavesFinset.mp hv
  have hNe : v ≠ g := fun e => leaf_outside_skeleton hLeaf (e.symm ▸ hg)
  rw [ParentDepth.ofTree_parent_eq hT hNe]
  exact hLeaf.2 _ ((RootedOrientation.ofTree hT g).adjacent ⟨v,hNe⟩)

noncomputable def lightAmbient (i L : ℕ) {g : Fin (n i)} (hT : (G i).IsTree) :
    Finset (Fin (n i)) :=
  (ParentDepth.ofTree hT g).lightPool (p.coreVertices i) (p.distinguished i L)
    (Finset.univ \ p.coreVertices i)

theorem lightAmbient_card (i L : ℕ) {g : Fin (n i)} (hT : (G i).IsTree)
    (hg : g ∈ skeletonVertices (G i)) :
    (p.lightAmbient i L (g := g) hT).card ≤ (L+1)*(p.coreVertices i).card := by
  apply ParentDepth.lightPool_card
  intro u hu
  have hHub : u ∉ p.hubVertices i := fun hv => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ hv)
  have hCore := (Finset.mem_sdiff.mp hu).1
  have hLight : leafNeighbourCount (G i) u ≤ L := by
    by_contra! hh
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hCore,hHub⟩,hh⟩))
  have hSub : ((Finset.univ \ p.coreVertices i).filter (fun v => (ParentDepth.ofTree hT g).parent v = u)) ⊆
      directLeavesFinset (G i) u := by
    intro v hv
    obtain ⟨hL,he⟩ := Finset.mem_filter.mp hv
    exact mem_directLeavesFinset.mpr (he ▸ (p.parent_leaf i hT hg (Finset.mem_sdiff.mp hL).2).1)
  exact (Finset.card_le_card hSub).trans (by simpa [directLeavesFinset_card] using hLight)

theorem lightAmbient_subset_offHub (i L : ℕ) {g : Fin (n i)} (hT : (G i).IsTree)
    (hg : g ∈ skeletonVertices (G i)) :
    p.lightAmbient i L (g := g) hT ⊆ p.offHubVertices i := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv|hv
  · exact p.core_subset_offHub i hv
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rintro he
    obtain ⟨j,_,hLeaf⟩ := Finset.mem_biUnion.mp he
    have hPar := (Finset.mem_filter.mp hv).2
    have h := parent_of_direct_leaf i hT hg hLeaf
    exact (Finset.mem_sdiff.mp hPar).2 (Finset.mem_union_left _ (h.symm ▸ Finset.mem_map.mpr
      ⟨j,Finset.mem_univ _,rfl⟩))

theorem lightAmbient_parent (i L : ℕ) {g : Fin (n i)} (hT : (G i).IsTree)
    (hg : g ∈ skeletonVertices (G i)) {v : Fin (n i)}
    (hv : v ∈ p.lightAmbient i L (g := g) hT) :
    (ParentDepth.ofTree hT g).parent v ∈ p.lightAmbient i L (g := g) hT := by
  have hCore : (ParentDepth.ofTree hT g).parent v ∈ p.coreVertices i := by
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (p.core_mem_iff i _).mpr (ParentDepth.ofTree_skeleton_closed hT hg v ((p.core_mem_iff i _).mp hv))
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2).1
  exact Finset.mem_union_left _ hCore

end Lax902677Proofs.Compact.HubProfile
