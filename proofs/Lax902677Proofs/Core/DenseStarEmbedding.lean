import Lax902677Proofs.Core.DenseVertexStep
import Lax902677Proofs.LeafMatching

/-! ## Dense Batch Extension -/

section

/-! Extend a partial rainbow labelling by one successful batch at a forest level. -/

namespace Lax902677Proofs.CompactDense

variable {V I A : Type*} [AddCommGroup A] {G : SimpleGraph V}

theorem extend_dense_successful_batch (core : Set V) (old : core → A) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (chosen : I ↪ V) (parent : I → core) (values : I → A)
    (hChosen : ∀ i, chosen i ∉ core)
    (hParent : ∀ i, G.Adj (chosen i) (parent i).val)
    (hOnly : ∀ i v, v ∈ core ∪ Set.range chosen → G.Adj (chosen i) v → v=(parent i).val)
    (hInj : Function.Injective values) (hFresh : ∀ i, values i ∉ Set.range old)
    (hCols : Function.Injective (fun i => values i+old (parent i)))
    (hColourFresh : ∀ (i : I) (e : (G.induce core).edgeSet), values i+old (parent i) ≠ edgeSum old e.val) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → A, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val,Or.inl v.property⟩=old v) ∧
      (∀ i, label ⟨chosen i,Or.inr ⟨i,rfl⟩⟩=values i) ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) =
        Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) ∪
        Set.range (fun i => values i+old (parent i)) := by
  classical
  let used : Set V := core ∪ Set.range chosen
  let pending : Set used := {v | v.val ∉ core}
  let leafOf (i : I) : pending := ⟨⟨chosen i,Or.inr ⟨i,rfl⟩⟩,hChosen i⟩
  have hLeafBij : Function.Bijective leafOf := by
    constructor
    · intro i j he
      exact chosen.injective (congrArg (fun w : pending => w.val.val) he)
    · intro w
      obtain ⟨i,hi⟩ := w.val.property.resolve_left w.property
      exact ⟨i,Subtype.ext (Subtype.ext hi)⟩
  let index := Equiv.ofBijective leafOf hLeafBij
  let e : ((G.induce used).induce pendingᶜ) ≃g G.induce core := by
    refine ⟨⟨fun v => ⟨v.val.val,not_not.mp v.property⟩,
      fun w => ⟨⟨w.val,Or.inl w.property⟩,not_not.mpr w.property⟩,fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro a b
    rfl
  let owner (w : pending) := e.symm (parent (index.symm w))
  let before := old ∘ e
  let incoming (w : pending) := values (index.symm w)
  have hOwner (w : pending) : IsLeafAt (G.induce used) w.val (owner w).val := by
    have he : chosen (index.symm w) = w.val.val :=
      congrArg (fun z : pending => z.val.val) (index.apply_symm_apply w)
    constructor
    · change G.Adj w.val.val (parent (index.symm w)).val
      exact he ▸ hParent (index.symm w)
    · intro x hx
      apply Subtype.ext
      change G.Adj w.val.val x.val at hx
      exact hOnly _ x.val x.property (he.symm ▸ hx)
  have hRows : Set.range before = Set.range old := e.surjective.range_comp _
  have hUsedColours :
      Set.range (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      Set.range (fun a : (G.induce core).edgeSet => edgeSum old a.val) := by
    have he (a : ((G.induce used).induce pendingᶜ).edgeSet) : edgeSum before a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      (fun a : (G.induce core).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext he]
    exact e.mapEdgeSet.surjective.range_comp _
  have hColour (w : pending) : incoming w+before (owner w) = values (index.symm w)+old (parent (index.symm w)) := by
    change _ + old (e (e.symm _)) = _
    rw [e.apply_symm_apply]
  obtain ⟨label,hInj,hDistinct,hOld,hNew,hRange⟩ := extend_injective_leaf_labelling pending owner
    hOwner before (hOldInj.comp e.injective) (hOldColours.comp_iso e) incoming
    (hInj.comp index.symm.injective) (fun w h => hFresh _ (hRows ▸ h))
    (fun a b h => index.symm.injective (hCols ((hColour a).symm.trans (h.trans (hColour b)))))
    (fun w edge h => hColourFresh (index.symm w) (e.mapEdgeSet edge)
      ((hColour w).symm.trans (h.trans (edgeSum_comp e old edge.val))))
  refine ⟨label,hInj,hDistinct,fun v => hOld (e.symm v),fun i => ?_,?_⟩
  · change label (leafOf i).val = _
    rw [hNew (leafOf i)]
    change values (index.symm (index i))=values i
    rw [index.symm_apply_apply]
  · rw [hRange,hUsedColours,show (fun w : pending => incoming w+before (owner w)) =
      (fun i : I => values i+old (parent i)) ∘ index.symm from funext hColour,
      index.symm.surjective.range_comp]

end Lax902677Proofs.CompactDense

end

/-! ## Dense Partial Induce -/

section

/-! Relate finite partial labellings to the induced graph on their labelled vertices. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A] [DecidableEq A]

theorem dense_used_edge_equiv (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) :
    ∃ e : (T.induce (S : Set V)).edgeSet ≃ denseUsedEdges T S, ∀ a, (e a).val=a.val.map Subtype.val := by
  have hSub (a : (T.induce (S : Set V)).edgeSet) : a.val.map Subtype.val ∈ denseUsedEdges T S := by
    obtain ⟨a,ha⟩ := a
    revert ha
    induction a using Sym2.inductionOn with
    | _ v w => exact fun ha => (denseUsedEdges_mk T S _ _).mpr ⟨ha,v.property,w.property⟩
  let f (a : (T.induce (S : Set V)).edgeSet) : denseUsedEdges T S := ⟨a.val.map Subtype.val,hSub a⟩
  have hInj : Function.Injective f := fun a b h => Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have hSurj : Function.Surjective f := by
    rintro ⟨a,ha⟩
    revert ha
    induction a using Sym2.inductionOn with
    | _ v w =>
      intro h
      obtain ⟨hAdj,hv,hw⟩ := (denseUsedEdges_mk T S _ _).mp h
      let v' : (S : Set V) := ⟨v,hv⟩
      let w' : (S : Set V) := ⟨w,hw⟩
      exact ⟨⟨s(v',w'),hAdj⟩,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hInj,hSurj⟩,fun _ => rfl⟩

theorem dense_partial_iff_induced (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → A) :
    DensePartial T S f ↔ Function.Injective (fun v : (S : Set V) => f v.val) ∧
      HasDistinctEdgeSums (T.induce (S : Set V)) (fun v : (S : Set V) => f v.val) := by
  obtain ⟨e,he⟩ := dense_used_edge_equiv T S
  let old (v : (S : Set V)) := f v.val
  have hSum (a : (T.induce (S : Set V)).edgeSet) : edgeSum old a.val=edgeSum f (e a).val := by
    rw [he]
    exact edgeSum_comp Subtype.val f a.val
  constructor
  · rintro ⟨hF,hColour⟩
    refine ⟨fun v w h => Subtype.ext (hF v.property w.property h),?_⟩
    intro a ha b hb h
    have hh : e ⟨a,ha⟩ = e ⟨b,hb⟩ := Subtype.ext (hColour (e ⟨a,ha⟩).property (e ⟨b,hb⟩).property
      ((hSum ⟨a,ha⟩).symm.trans (h.trans (hSum ⟨b,hb⟩))))
    exact congrArg Subtype.val (e.injective hh)
  · rintro ⟨hF,hColour⟩
    refine ⟨fun v hv w hw h => congrArg Subtype.val (hF (a₁ := ⟨v,hv⟩) (a₂ := ⟨w,hw⟩) h),?_⟩
    intro a ha b hb h
    obtain ⟨u,hu⟩ := e.surjective ⟨a,ha⟩
    obtain ⟨v,hv⟩ := e.surjective ⟨b,hb⟩
    have hEq (u : (T.induce (S : Set V)).edgeSet) (a : Sym2 V) (ha : a ∈ denseUsedEdges T S)
        (hE : e u=⟨a,ha⟩) : edgeSum old u.val=edgeSum f a := (hSum u).trans (congrArg (fun x => edgeSum f x.val) hE)
    have hOld : edgeSum old u.val=edgeSum old v.val :=
      (hEq u a ha hu).trans (h.trans (hEq v b hb hv).symm)
    have heq := hColour u.property v.property hOld
    exact congrArg Subtype.val (hu.symm.trans ((congrArg e (Subtype.ext heq)).trans hv))

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Embedding -/

section

/-! Place all retained star assignments in the graph with their translated colours. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

theorem embed_dense_star_positions (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f : V → ZMod n) (hPart : DensePartial T S f)
    (parent : I → S) (stars : I → Finset V) (positions : I → Finset (ZMod n))
    (hStars : ∀ i j, i ≠ j → Disjoint (stars i) (stars j))
    (hPositions : ∀ i j, i ≠ j → Disjoint (positions i) (positions j))
    (hOutside : ∀ i v, v ∈ stars i → v ∉ S) (hParent : ∀ i v, v ∈ stars i → T.Adj v (parent i).val)
    (hOnly : ∀ i v, v ∈ stars i → ∀ w, (w ∈ S ∨ ∃ j, w ∈ stars j) → T.Adj v w → w=(parent i).val)
    (hPlan : ∀ i, (positions i).card ≤ (stars i).card) (π : ZMod n ≃ ZMod n)
    (hLayout : ∀ i x, x ∈ positions i → π x=x+f (parent i))
    (hLabel : ∀ i x, x ∈ positions i → x ∉ S.image f)
    (hColour : ∀ i x, x ∈ positions i → π x ∉ denseUsedColours T S f) :
    ∃ (filled : I → Finset V) (row : ∀ i, filled i ≃ positions i) (g : V → ZMod n),
      (∀ i, filled i ⊆ stars i) ∧ DensePartial T (S ∪ univ.biUnion filled) g ∧
      (∀ v ∈ S, g v=f v) ∧ ∀ i v, g v.val=(row i v).val := by
  classical
  have hChoose (i : I) : ∃ filled : Finset V, filled ⊆ stars i ∧ filled.card=(positions i).card :=
    exists_subset_card_eq (hPlan i)
  choose filled hSub hCard using hChoose
  let row (i : I) : filled i ≃ positions i := Fintype.equivOfCardEq
    (by simp only [Fintype.card_coe]; exact hCard i)
  let X := Σ i, filled i
  have hOwner {x y : X} (h : x.2.val=y.2.val) : x.1=y.1 := by
    by_contra hne
    have hy : x.2.val ∈ stars y.1 := by rw [h]; exact hSub _ y.2.property
    exact disjoint_left.mp (hStars _ _ hne) (hSub _ x.2.property) hy
  let chosen : X ↪ V := ⟨fun x => x.2.val,fun ⟨i,v⟩ ⟨j,w⟩ h => by
    have he : i=j := hOwner (x := ⟨i,v⟩) (y := ⟨j,w⟩) h
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext h)⟩
  let values (x : X) : ZMod n := (row x.1 x.2).val
  have hInt (x : X) : values x ∈ positions x.1 := (row x.1 x.2).property
  have hVal : Function.Injective values := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    have he : i=j := by
      by_contra hne
      have hIn : (row i v).val ∈ positions j := by rw [show (row i v).val=(row j w).val from h]; exact (row j w).property
      exact disjoint_left.mp (hPositions i j hne) (row i v).property hIn
    subst j
    exact congrArg (Sigma.mk i) ((row i).injective (Subtype.ext h))
  let old (v : (S : Set V)) := f v.val
  obtain ⟨hL,hC⟩ := (dense_partial_iff_induced T S f).mp hPart
  have hShift (x : X) : values x+old (parent x.1)=π (values x) := (hLayout x.1 _ (hInt x)).symm
  obtain ⟨extEdges,hEdge⟩ := dense_used_edge_equiv T S
  have hOldColour (a : (T.induce (S : Set V)).edgeSet) : edgeSum old a.val ∈ denseUsedColours T S f := by
    refine mem_image.mpr ⟨(extEdges a).val,(extEdges a).property,?_⟩
    rw [hEdge]
    exact (edgeSum_comp Subtype.val f a.val).symm
  have hOnly' (i : X) (w : V) (hw : w ∈ (S : Set V) ∪ Set.range chosen) (ha : T.Adj (chosen i) w) :
      w=(parent i.1).val := by
    apply hOnly _ _ (hSub i.1 i.2.property) _ _ ha
    rcases hw with hw | ⟨j,rfl⟩
    · exact Or.inl hw
    · exact Or.inr ⟨j.1,hSub j.1 j.2.property⟩
  obtain ⟨q,hQ,hDistinct,hOld,hFill,_⟩ := extend_dense_successful_batch (G := T) (S : Set V) old hL hC
    chosen (fun x => parent x.1) values (fun x => hOutside _ _ (hSub x.1 x.2.property))
    (fun x => hParent _ _ (hSub x.1 x.2.property)) hOnly' hVal
    (fun x => fun ⟨v,h⟩ => hLabel _ _ (hInt x) (mem_image.mpr ⟨v.val,v.property,h⟩))
    (fun x y hh => hVal (π.injective ((hShift x).symm.trans (hh.trans (hShift y)))))
    (fun x a h => hColour _ _ (hInt x) (by rw [← hShift x, h]; exact hOldColour a))
  let joined := (S : Set V) ∪ Set.range chosen
  let g (v : V) := if h : v ∈ joined then q ⟨v,h⟩ else f v
  have hG (v : joined) : g v.val=q v := by simp [g,v.property]
  have hSet : ((S ∪ univ.biUnion filled : Finset V) : Set V) = joined := by
    ext w
    simp only [coe_union,Set.mem_union,mem_coe,mem_biUnion,mem_univ,true_and,joined,Set.mem_range]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨i,hi⟩
      exact ⟨⟨i,⟨w,hi⟩⟩,rfl⟩
    · rintro ⟨⟨i,v⟩,rfl⟩
      exact ⟨i,v.property⟩
  refine ⟨filled,row,g,hSub,?_,fun v hv => (hG ⟨v,Or.inl hv⟩).trans (hOld ⟨v,hv⟩),fun i v => ?_⟩
  · apply (dense_partial_iff_induced T _ g).mpr
    rw [hSet]
    simp_rw [hG]
    exact ⟨hQ,hDistinct⟩
  · exact (hG ⟨v.val,Or.inr ⟨⟨i,v⟩,rfl⟩⟩).trans (hFill ⟨i,v⟩)

end

end Lax902677Proofs.CompactDense

end
