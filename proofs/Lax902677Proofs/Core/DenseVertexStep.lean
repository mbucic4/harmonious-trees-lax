import Lax902677Proofs.Main
import Mathlib.Data.Finset.Card

/-! Extend a dense preliminary labelling by one vertex and its available incident colours. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A] [DecidableEq A]

def denseUsedEdges (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) : Finset (Sym2 V) :=
  T.edgeFinset.filter (fun e => e.toFinset ⊆ S)

def denseUsedColours (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → A) : Finset A :=
  (denseUsedEdges T S).image (edgeSum f)

def DensePartial (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → A) : Prop :=
  Set.InjOn f (S : Set V) ∧ Set.InjOn (edgeSum f) (denseUsedEdges T S : Set (Sym2 V))

theorem denseUsedEdges_mk (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (u v : V) :
    s(u,v) ∈ denseUsedEdges T S ↔ T.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  rw [denseUsedEdges,mem_filter,T.mem_edgeFinset,SimpleGraph.mem_edgeSet,Sym2.toFinset_mk_eq]
  simp [insert_subset_iff]

theorem dense_vertex_extension (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → A)
    (hPartial : DensePartial T S f) (v : V) (hv : v ∉ S) (x : A) (hx : x ∉ S.image f)
    (hFresh : ∀ w ∈ S, T.Adj v w → x+f w ∉ denseUsedColours T S f) :
    let g := Function.update f v x
    DensePartial T (insert v S) g ∧ (insert v S).image g=insert x (S.image f) ∧
      denseUsedColours T (insert v S) g = denseUsedColours T S f ∪
        (S ∩ T.neighborFinset v).image (fun w => x+f w) := by
  intro g
  let N := S ∩ T.neighborFinset v
  let newEdge (w : V) := s(v,w)
  have hFix (w : V) (hw : w ∈ S) : g w=f w := Function.update_of_ne (fun e : w=v => hv (e ▸ hw)) _ _
  have hG : g v=x := Function.update_self v x f
  have hEdges : denseUsedEdges T (insert v S) = denseUsedEdges T S ∪ N.image newEdge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u w =>
      simp only [mem_union,denseUsedEdges_mk]
      constructor
      · rintro ⟨hA,hu,hw⟩
        rcases mem_insert.mp hu with he | hu
        · subst u
          rcases mem_insert.mp hw with he | hw
          · exact (T.irrefl (he ▸ hA)).elim
          · exact Or.inr (mem_image.mpr ⟨w,mem_inter.mpr ⟨hw,(T.mem_neighborFinset v w).mpr hA⟩,rfl⟩)
        · rcases mem_insert.mp hw with he | hw
          · subst w
            exact Or.inr (mem_image.mpr ⟨u,mem_inter.mpr ⟨hu,(T.mem_neighborFinset v u).mpr hA.symm⟩,Sym2.eq_swap⟩)
          · exact Or.inl ⟨hA,hu,hw⟩
      · rintro (⟨hA,hu,hw⟩ | hh)
        · exact ⟨hA,mem_insert_of_mem hu,mem_insert_of_mem hw⟩
        · obtain ⟨z,hz,hh⟩ := mem_image.mp hh
          have hz' := mem_inter.mp hz
          have hAdj := (T.mem_neighborFinset v z).mp hz'.2
          have hIn : s(v,z) ∈ denseUsedEdges T (insert v S) :=
            (denseUsedEdges_mk T _ _ _).mpr ⟨hAdj,mem_insert_self _ _,mem_insert_of_mem hz'.1⟩
          exact (denseUsedEdges_mk T _ _ _).mp (hh ▸ hIn)
  have hOldEdge (e : Sym2 V) (he : e ∈ denseUsedEdges T S) : edgeSum g e=edgeSum f e := by
    induction e using Sym2.inductionOn with
    | _ u w =>
      obtain ⟨_,hu,hw⟩ := (denseUsedEdges_mk T S u w).mp he
      simp only [edgeSum_mk,hFix u hu,hFix w hw]
  have hNewEdge (w : V) (hw : w ∈ N) : edgeSum g (newEdge w)=x+f w := by
    change g v+g w=x+f w
    rw [hG,hFix w (mem_inter.mp hw).1]
  have hAvoid (w : V) (hw : w ∈ N) (e : Sym2 V) (he : e ∈ denseUsedEdges T S) :
      x+f w ≠ edgeSum f e := fun h =>
    hFresh w (mem_inter.mp hw).1 ((T.mem_neighborFinset v w).mp (mem_inter.mp hw).2) (mem_image.mpr ⟨e,he,h.symm⟩)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro a ha b hb h
    rcases mem_insert.mp ha with e₁ | ha <;> rcases mem_insert.mp hb with e₂ | hb
    · exact e₁.trans e₂.symm
    · rw [e₁,hG,hFix b hb] at h
      exact (hx (mem_image.mpr ⟨b,hb,h.symm⟩)).elim
    · rw [e₂,hG,hFix a ha] at h
      exact (hx (mem_image.mpr ⟨a,ha,h⟩)).elim
    · rw [hFix a ha,hFix b hb] at h
      exact hPartial.1 ha hb h
  · intro e he e' he' h
    rw [mem_coe,hEdges] at he he'
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp he' with he' | he'
    · exact hPartial.2 he he' ((hOldEdge e he).symm.trans (h.trans (hOldEdge e' he')))
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp he'
      exact (hAvoid w hw e he ((hNewEdge w hw).symm.trans (h.symm.trans (hOldEdge e he)))).elim
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      exact (hAvoid w hw e' he' ((hNewEdge w hw).symm.trans (h.trans (hOldEdge e' he')))).elim
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he'
      rw [hNewEdge w hw,hNewEdge z hz] at h
      exact congrArg newEdge (hPartial.1 (mem_inter.mp hw).1 (mem_inter.mp hz).1 (add_left_cancel h))
  · rw [image_insert,hG,image_congr (fun w hw => hFix w hw)]
  · rw [denseUsedColours,hEdges,image_union,image_image]
    congr 1
    · exact image_congr hOldEdge
    · exact image_congr hNewEdge

end

end Lax902677Proofs.CompactDense
