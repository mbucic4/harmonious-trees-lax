import Lax902677Proofs.BoundedSkeletonGraph

/-! Structure preserved by deleting one of at least three direct leaves of
the last hub in the bounded-routing construction. -/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V} {leaf g : V}

theorem isTree_delete_direct_leaf (hTree : G.IsTree) (hLeaf : IsLeafAt G leaf g) :
    (G.induce {w | w ≠ leaf}).IsTree := by
  apply induce_compl_leaves_isTree hTree ({leaf} : Set V)
  · exact ⟨g, hLeaf.ne.symm⟩
  · intro w hw
    have he : w = leaf := hw
    exact he.symm ▸ hLeaf.subsingleton_neighborSet

theorem card_delete_vertex [Finite V] (leaf : V) :
    Nat.card {w : V // w ≠ leaf} = Nat.card V - 1 := by
  change ({leaf} : Set V)ᶜ.ncard = Nat.card V - 1
  rw [Set.ncard_compl, Set.ncard_singleton]

/-- With two other direct leaves at the hub, it still lies in the skeleton
after deleting the selected leaf. -/
theorem hub_in_skeleton_delete_direct_leaf [Finite V] (hLeaf : IsLeafAt G leaf g)
    (hCount : 3 ≤ (leafNeighbours G g).ncard) :
    (⟨g, hLeaf.ne.symm⟩ : {w : V // w ≠ leaf}) ∈ skeletonVertices (G.induce {w | w ≠ leaf}) := by
  classical
  let other := (directLeavesFinset G g).erase leaf
  have hErase : other.card + 1 = (directLeavesFinset G g).card :=
    Finset.card_erase_add_one (mem_directLeavesFinset.mpr hLeaf)
  have hOld : 3 ≤ (directLeavesFinset G g).card := by
    simpa only [directLeavesFinset_card] using hCount
  obtain ⟨a, ha, b, hb, hNe⟩ := Finset.one_lt_card.mp (by omega : 1 < other.card)
  obtain ⟨haNe, haLeaf⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbNe, hbLeaf⟩ := Finset.mem_erase.mp hb
  intro hSingle
  have he : (⟨a, haNe⟩ : {w : V // w ≠ leaf}) = ⟨b, hbNe⟩ :=
    hSingle (mem_directLeavesFinset.mp haLeaf).1.symm (mem_directLeavesFinset.mp hbLeaf).1.symm
  exact hNe (congrArg Subtype.val he)

theorem mem_skeleton_delete_direct_leaf (hLeaf : IsLeafAt G leaf g)
    (hKeep : (⟨g, hLeaf.ne.symm⟩ : {w : V // w ≠ leaf}) ∈
      skeletonVertices (G.induce {w | w ≠ leaf})) (w : {w : V // w ≠ leaf}) :
    w ∈ skeletonVertices (G.induce {w | w ≠ leaf}) ↔ w.val ∈ skeletonVertices G := by
  constructor
  · intro hn hs
    exact hn (fun _ ha _ hb => Subtype.ext (hs ha hb))
  · intro hn
    by_cases he : w.val = g
    · exact (Subtype.ext he : w = ⟨g, hLeaf.ne.symm⟩) ▸ hKeep
    · intro hs
      apply hn
      intro a ha b hb
      have ha' : a ≠ leaf := fun h => he (hLeaf.2 _ (h ▸ ha.symm))
      have hb' : b ≠ leaf := fun h => he (hLeaf.2 _ (h ▸ hb.symm))
      have eq : (⟨a, ha'⟩ : {w : V // w ≠ leaf}) = ⟨b, hb'⟩ := hs ha hb
      exact congrArg Subtype.val eq

/-- Deleting a direct leaf while retaining the hub in the skeleton preserves
the entire skeleton. -/
def skeletonDeleteDirectLeafEquiv (hLeaf : IsLeafAt G leaf g)
    (hKeep : (⟨g, hLeaf.ne.symm⟩ : {w : V // w ≠ leaf}) ∈
      skeletonVertices (G.induce {w | w ≠ leaf})) :
    skeletonVertices (G.induce {w | w ≠ leaf}) ≃ skeletonVertices G where
  toFun w := ⟨w.val.val, (mem_skeleton_delete_direct_leaf hLeaf hKeep w.val).mp w.property⟩
  invFun w := by
    have hne : w.val ≠ leaf := fun he => leaf_outside_skeleton hLeaf (he ▸ w.property)
    exact ⟨⟨w.val, hne⟩, (mem_skeleton_delete_direct_leaf hLeaf hKeep _).mpr w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem skeletonDeleteDirectLeafEquiv_symm_val (hLeaf : IsLeafAt G leaf g)
    (hKeep : (⟨g, hLeaf.ne.symm⟩ : {w : V // w ≠ leaf}) ∈
      skeletonVertices (G.induce {w | w ≠ leaf})) (w : skeletonVertices G) :
    ((skeletonDeleteDirectLeafEquiv hLeaf hKeep).symm w).val.val = w.val := rfl

theorem image_leafNeighbours_delete_direct_leaf (hLeaf : IsLeafAt G leaf g)
    (hKeep : (⟨g, hLeaf.ne.symm⟩ : {w : V // w ≠ leaf}) ∈
      skeletonVertices (G.induce {w | w ≠ leaf})) (w : {w : V // w ≠ leaf}) :
    Subtype.val '' leafNeighbours (G.induce {w | w ≠ leaf}) w =
      leafNeighbours G w.val \ {leaf} := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨ha.1, ?_⟩, a.property⟩
    intro b hb
    have haNe : a.val ≠ g := by
      intro he
      have hA : a ∉ skeletonVertices (G.induce {w | w ≠ leaf}) := leaf_outside_skeleton ha
      exact hA ((Subtype.ext he : a = ⟨g, hLeaf.ne.symm⟩) ▸ hKeep)
    have hb' : b ≠ leaf := fun he => haNe (hLeaf.2 _ (he ▸ hb.symm))
    exact congrArg Subtype.val (ha.2 ⟨b, hb'⟩ hb)
  · rintro ⟨hx, hn⟩
    exact ⟨⟨x, hn⟩, ⟨hx.1, fun a ha => Subtype.ext (hx.2 a.val ha)⟩, rfl⟩

theorem leaf_count_delete_at_other_hub [Finite V] (hLeaf : IsLeafAt G leaf g)
    (hKeep : (⟨g, hLeaf.ne.symm⟩ : {w : V // w ≠ leaf}) ∈
      skeletonVertices (G.induce {w | w ≠ leaf})) (w : {w : V // w ≠ leaf}) (hw : w.val ≠ g) :
    (leafNeighbours (G.induce {w | w ≠ leaf}) w).ncard = (leafNeighbours G w.val).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_leafNeighbours_delete_direct_leaf hLeaf hKeep]
  congr 1
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    exact ⟨hx, fun he => hw (hLeaf.2 _ ((show x = leaf from he) ▸ hx.1))⟩

theorem card_off_hub_delete_direct_leaf [Finite V] (hLeaf : IsLeafAt G leaf g)
    (hKeep : (⟨g, hLeaf.ne.symm⟩ : {w : V // w ≠ leaf}) ∈
      skeletonVertices (G.induce {w | w ≠ leaf})) (w : {w : V // w ≠ leaf}) (hw : w.val = g) :
    Nat.card ((leafNeighbours (G.induce {w | w ≠ leaf}) w)ᶜ :
      Set {w : V // w ≠ leaf}) = Nat.card ((leafNeighbours G g)ᶜ : Set V) := by
  have hHub := Set.ncard_compl_add_ncard (leafNeighbours (G.induce {w | w ≠ leaf}) w)
  have hTotal := Set.ncard_compl_add_ncard (leafNeighbours G g)
  have hCount :
      (leafNeighbours (G.induce {w | w ≠ leaf}) w).ncard + 1 = (leafNeighbours G g).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_leafNeighbours_delete_direct_leaf hLeaf hKeep,
      hw, Set.ncard_sdiff_singleton_add_one (s := leafNeighbours G g) (a := leaf) hLeaf]
  have hDeleted := card_delete_vertex (V := V) leaf
  change Nat.card ((leafNeighbours (G.induce {w | w ≠ leaf}) w)ᶜ : Set {w : V // w ≠ leaf}) + _ =
    Nat.card {w : V // w ≠ leaf} at hHub
  change Nat.card ((leafNeighbours G g)ᶜ : Set V) + _ = Nat.card V at hTotal
  omega

/-- Use the missing colour of the smaller rainbow tree to restore the leaf. -/
theorem harmonious_of_direct_leaf_rainbow [Finite V] (hTree : G.IsTree)
    (hLeaf : IsLeafAt G leaf g) (hn : 2 ≤ Nat.card V)
    (hRainbow : ∃ label : {w : V // w ≠ leaf} → ZMod (Nat.card V - 1),
      IsRainbowBijection (G.induce {w | w ≠ leaf}) label) :
    ∃ label : V → ZMod (Nat.card V - 1), IsHarmoniousLabelling G label := by
  obtain ⟨old, hOld⟩ := hRainbow
  obtain ⟨missing, hMissing⟩ := exists_missingColour (isTree_delete_direct_leaf hTree hLeaf)
    (card_delete_vertex leaf) (by omega) (label := old)
  exact restoreLeafGraph hLeaf old hOld.1.surjective hOld.2 hMissing

end Lax902677Proofs
