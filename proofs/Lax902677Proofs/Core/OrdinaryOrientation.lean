import Lax902677Proofs.BoundedSkeletonGraph
import Lax902677Proofs.Core.ForestCut

/-! The original rooted orientation restricts to the nonleaf core. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} (P : ParentDepth V)

def restrict (D : Set V) (hRoot : P.root ∈ D) (hClosed : ∀ v ∈ D, P.parent v ∈ D) :
    ParentDepth D where
  parent := fun v => ⟨P.parent v.val,hClosed v.val v.property⟩
  root := ⟨P.root,hRoot⟩
  depth := fun v => P.depth v.val
  root_depth := P.root_depth
  eq_root := fun v hv => Subtype.ext (P.eq_root v.val hv)
  parent_depth := fun v hv => P.parent_depth v.val hv

theorem restrict_ancestor (D : Set V) (hRoot : P.root ∈ D)
    (hClosed : ∀ v ∈ D, P.parent v ∈ D) (i : ℕ) (v : D) :
    ((P.restrict D hRoot hClosed).ancestor i v).val = P.ancestor i v.val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ancestor_succ,ancestor_succ]
    change P.parent _ = P.parent _
    rw [ih]

theorem restrict_layer [Fintype V] [DecidableEq V]
    (D : Set V) [Fintype D] (hRoot : P.root ∈ D) (hClosed : ∀ v ∈ D, P.parent v ∈ D)
    (trunk : Finset D) (hTrunk : (P.restrict D hRoot hClosed).root ∈ trunk) (v : D) :
    P.layer (D := trunk.image Subtype.val) (Finset.mem_image_of_mem Subtype.val hTrunk) v.val =
      (P.restrict D hRoot hClosed).layer hTrunk v := by
  let Q := P.restrict D hRoot hClosed
  let K := trunk.image Subtype.val
  have hK : P.root ∈ K := Finset.mem_image_of_mem Subtype.val hTrunk
  change P.layer hK v.val = Q.layer hTrunk v
  have hMem (i : ℕ) : P.ancestor i v.val ∈ K ↔ Q.ancestor i v ∈ trunk := by
    rw [← P.restrict_ancestor D hRoot hClosed i v]
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
      exact (Subtype.ext he : a = Q.ancestor i v) ▸ ha
    · exact Finset.mem_image_of_mem _
  exact le_antisymm
    (P.layer_le hK ((hMem _).mpr (Q.layer_spec hTrunk v)))
    (Q.layer_le hTrunk ((hMem _).mp (P.layer_spec hK v.val)))

variable {T : SimpleGraph V}

theorem ofTree_parent_eq {g v : V} (hT : T.IsTree) (hv : v ≠ g) :
    (ofTree hT g).parent v = (RootedOrientation.ofTree hT g).parent ⟨v,hv⟩ := by
  simp [ofTree,hv]

theorem ofTree_root_parent {g : V} (hT : T.IsTree) : (ofTree hT g).parent g = g := by
  simp [ofTree]

theorem ofTree_skeleton_closed {g : V} (hT : T.IsTree) (hg : g ∈ skeletonVertices T) :
    ∀ v ∈ skeletonVertices T, (ofTree hT g).parent v ∈ skeletonVertices T := by
  classical
  intro v hv
  by_cases hvg : v = g
  · subst v
    simpa [ofTree_root_parent] using hg
  let O := RootedOrientation.ofTree hT g
  let u := O.parent ⟨v,hvg⟩
  rw [ofTree_parent_eq hT hvg]
  change u ∈ skeletonVertices T
  by_cases hUg : u = g
  · exact hUg ▸ hg
  · let w := O.parent ⟨u,hUg⟩
    have hUv : T.Adj u v := (O.adjacent ⟨v,hvg⟩).symm
    have hUw : T.Adj u w := O.adjacent ⟨u,hUg⟩
    have hNe : v ≠ w := by
      have h₁ := O.parentDistance ⟨v,hvg⟩
      have h₂ := O.parentDistance ⟨u,hUg⟩
      change T.dist u g+1 = T.dist v g at h₁
      change T.dist w g+1 = T.dist u g at h₂
      intro h
      rw [h] at h₁
      omega
    intro hSub
    exact hNe (hSub hUv hUw)

noncomputable def skeletonOrientation {g : V} (hT : T.IsTree) (hg : g ∈ skeletonVertices T) :
    ParentDepth (skeletonVertices T) :=
  (ofTree hT g).restrict _ hg (ofTree_skeleton_closed hT hg)

end Lax902677Proofs.Compact.ParentDepth
