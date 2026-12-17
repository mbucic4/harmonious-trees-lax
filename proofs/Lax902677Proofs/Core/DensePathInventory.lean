import Lax902677Proofs.Core.DensePathFill
import Lax902677Proofs.Core.DenseVertexStep
import Lax902677Proofs.MissingColour
import Lax902677Proofs.TreeCounts

/-! ## Dense Path Split -/

section

/-! Disjoint six-edge paths with degree-two interiors split the actual edge set. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

universe u
variable {V : Type u} {I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def denseInteriorIndex : Fin 3 ⊕ Fin 2 → Fin 7 := Sum.elim ![1,3,5] ![2,4]

theorem denseInteriorIndex_injective : Function.Injective denseInteriorIndex := by decide

theorem denseInteriorIndex_range (j : Fin 7) : (∃ k, denseInteriorIndex k=j) ↔ 0<j.val ∧ j.val<6 := by
  fin_cases j <;> decide

structure DensePathGraphSplit (T : SimpleGraph V) (path : I × Fin 7 ↪ V) where
  old : Type u
  oldEdge : Type u
  vertices : (old ⊕ (I × (Fin 3 ⊕ Fin 2))) ≃ V
  edges : (oldEdge ⊕ (I × Fin 6)) ≃ T.edgeSet
  ends : oldEdge → old × old
  upper : I → old
  lower : I → old
  old_edges : ∀ e, (edges (.inl e)).val =
    s(vertices (.inl (ends e).1),vertices (.inl (ends e).2))
  path_vertices : ∀ i j, vertices (densePathVertexIndex upper lower i j)=path (i,j)
  path_edges : ∀ i j, (edges (.inr (i,j))).val=s(path (i,j.castSucc),path (i,j.succ))

theorem split_dense_paths (T : SimpleGraph V) [DecidableRel T.Adj] (path : I × Fin 7 ↪ V)
    (hPath : ∀ (i : I) (j : Fin 6), T.Adj (path (i,j.castSucc)) (path (i,j.succ)))
    (hInternal : ∀ (i : I) j, 0<j.val → j.val<6 → T.degree (path (i,j))=2) :
    Nonempty (DensePathGraphSplit T path) := by
  let interior : I × (Fin 3 ⊕ Fin 2) → V := fun x => path (x.1,denseInteriorIndex x.2)
  let old := (Set.range interior)ᶜ
  let oldEdge := {e : T.edgeSet // ∀ v ∈ e.val, v ∈ old}
  have hInj : Function.Injective interior := by
    intro x y h
    have he := path.injective h
    exact Prod.ext (congrArg (fun q : I × Fin 7 => q.1) he)
      (denseInteriorIndex_injective (congrArg (fun q : I × Fin 7 => q.2) he))
  have hEnds (i : I) (j : Fin 7) (h : j=0 ∨ j=6) : path (i,j) ∈ old := by
    intro hn
    obtain ⟨⟨k,l⟩,he⟩ := hn
    have he' : denseInteriorIndex l=j := congrArg Prod.snd (path.injective he)
    have hInterior := (denseInteriorIndex_range j).mp ⟨l,he'⟩
    rcases h with rfl | rfl <;> norm_num at hInterior
  let upper (i : I) : old := ⟨path (i,0),hEnds i 0 (Or.inl rfl)⟩
  let lower (i : I) : old := ⟨path (i,6),hEnds i 6 (Or.inr rfl)⟩
  let table : old ⊕ (I × (Fin 3 ⊕ Fin 2)) → V := Sum.elim Subtype.val interior
  have hTable : Function.Bijective table := by
    constructor
    · rintro (u | i) (v | j) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (u.property ⟨j,h.symm⟩).elim
      · exact (v.property ⟨i,h⟩).elim
      · exact congrArg Sum.inr (hInj h)
    · intro v
      by_cases hv : v ∈ Set.range interior
      · obtain ⟨i,rfl⟩ := hv
        exact ⟨.inr i,rfl⟩
      · exact ⟨.inl ⟨v,hv⟩,rfl⟩
  let vertices := Equiv.ofBijective table hTable
  have hEndsOld (e : oldEdge) : ∃ uv : old × old, e.val.val=s(uv.1.val,uv.2.val) := by
    have he := e.property
    generalize h : e.val.val = a at he ⊢
    induction a using Sym2.inductionOn with
    | _ u v =>
      exact ⟨(⟨u,he u (by simp)⟩,⟨v,he v (by simp)⟩),rfl⟩
  let ends (e : oldEdge) := (hEndsOld e).choose
  let edge (x : I × Fin 6) : T.edgeSet :=
    ⟨s(path (x.1,x.2.castSucc),path (x.1,x.2.succ)),hPath x.1 x.2⟩
  have hEdgeInj : Function.Injective edge := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hE := congrArg Subtype.val h
    change s(path (i,j.castSucc),path (i,j.succ))=s(path (k,l.castSucc),path (k,l.succ)) at hE
    rcases (Sym2.mk_eq_mk_iff (p := (path (i,j.castSucc),path (i,j.succ)))
      (q := (path (k,l.castSucc),path (k,l.succ)))).mp hE with hSame | hFlip
    · have he := path.injective (congrArg Prod.fst hSame)
      exact Prod.ext (congrArg (fun q : I × Fin 7 => q.1) he)
        (Fin.castSucc_injective _ (congrArg (fun q : I × Fin 7 => q.2) he))
    · have h₁ : j.castSucc=l.succ := congrArg Prod.snd (path.injective (congrArg Prod.fst hFlip))
      have h₂ : j.succ=l.castSucc := congrArg Prod.snd (path.injective (congrArg Prod.snd hFlip))
      have hh₁ := congrArg Fin.val h₁
      have hh₂ := congrArg Fin.val h₂
      simp only [Fin.val_castSucc,Fin.val_succ] at hh₁ hh₂
      omega
  have hNeighbour (i : I) (j : Fin 7) (h₀ : 0<j.val) (h₆ : j.val<6) (w : V)
      (hAdj : T.Adj (path (i,j)) w) : ∃ l : Fin 6, (edge (i,l)).val=s(path (i,j),w) := by
    let low : Fin 6 := ⟨j.val-1,by omega⟩
    let high : Fin 6 := ⟨j.val,h₆⟩
    have hLow : low.succ=j := Fin.ext (by dsimp [low]; omega)
    have hHigh : high.castSucc=j := Fin.ext rfl
    have hn : path (i,low.castSucc) ≠ path (i,high.succ) := by
      intro he
      have h := congrArg (fun q : I × Fin 7 => q.2.val) (path.injective he)
      change j.val-1=j.val+1 at h
      omega
    have hPrev : path (i,low.castSucc) ∈ T.neighborFinset (path (i,j)) := by
      apply (T.mem_neighborFinset _ _).mpr
      rw [← hLow]
      exact (hPath i low).symm
    have hNext : path (i,high.succ) ∈ T.neighborFinset (path (i,j)) := by
      apply (T.mem_neighborFinset _ _).mpr
      rw [← hHigh]
      exact hPath i high
    have hSet : ({path (i,low.castSucc),path (i,high.succ)} : Finset V)=T.neighborFinset (path (i,j)) := by
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hPrev,singleton_subset_iff.mpr hNext⟩)
      rw [T.card_neighborFinset_eq_degree,hInternal i j h₀ h₆,card_pair hn]
    have hW := (T.mem_neighborFinset _ _).mpr hAdj
    rw [← hSet] at hW
    rcases mem_insert.mp hW with he | he
    · exact ⟨low,by rw [he,← hLow]; exact Sym2.eq_swap⟩
    · exact ⟨high,by rw [mem_singleton.mp he,← hHigh]⟩
  let edgeTable : oldEdge ⊕ (I × Fin 6) → T.edgeSet := Sum.elim Subtype.val edge
  have hNew (i : I) (j : Fin 6) : ¬∀ w ∈ (edge (i,j)).val, w ∈ old := by
    intro h
    let pos := if j.val=0 then j.succ else j.castSucc
    have hM : path (i,pos) ∈ (edge (i,j)).val := by
      dsimp only [pos,edge]
      split
      · exact Sym2.mem_mk_right _ _
      · exact Sym2.mem_mk_left _ _
    have hOld := h _ hM
    have hIndex : ∃ q, denseInteriorIndex q=pos := (denseInteriorIndex_range _).mpr (by
      dsimp only [pos]
      split <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> have := j.isLt <;> omega)
    obtain ⟨q,hq⟩ := hIndex
    exact hOld ⟨(i,q),congrArg (fun z => path (i,z)) hq⟩
  have hEdgeTable : Function.Bijective edgeTable := by
    constructor
    · rintro (u | ⟨i,j⟩) (v | ⟨k,l⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · change u.val=edge (k,l) at h
        exact (hNew k l (h ▸ u.property)).elim
      · change edge (i,j)=v.val at h
        exact (hNew i j (h.symm ▸ v.property)).elim
      · exact congrArg Sum.inr (hEdgeInj h)
    · rintro ⟨a,ha⟩
      by_cases hOld : ∀ v ∈ a, v ∈ old
      · exact ⟨.inl ⟨⟨a,ha⟩,hOld⟩,rfl⟩
      push Not at hOld
      obtain ⟨v,hv,hIn⟩ := hOld
      obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp hv
      have hRange : v ∈ Set.range interior := not_not.mp hIn
      obtain ⟨⟨i,j⟩,rfl⟩ := hRange
      obtain ⟨h₀,h₆⟩ := (denseInteriorIndex_range _).mp ⟨j,rfl⟩
      have hAdj : T.Adj (path (i,denseInteriorIndex j)) w := by rwa [hw] at ha
      obtain ⟨l,he⟩ := hNeighbour i _ h₀ h₆ w hAdj
      exact ⟨.inr (i,l),Subtype.ext (he.trans hw.symm)⟩
  let edges := Equiv.ofBijective edgeTable hEdgeTable
  refine ⟨⟨old,oldEdge,vertices,edges,ends,upper,lower,?_ ,?_ ,fun _ _ => rfl⟩⟩
  · exact fun e => (hEndsOld e).choose_spec
  · intro i j
    fin_cases j <;> rfl

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Fill Graph -/

section

/-! Put a mixture of ordinary and exceptional paths back in the given tree. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I J U : Type*} {n : ℕ} [NeZero n]

theorem PathRows.combine {K L : Finset (ZMod n)} {m : ℕ} {v : ZMod n → Fin m → ZMod n}
    (rows : PathRows K L v) (old : U → ZMod n) (hOld : Function.Injective old)
    (hUnused : ∀ u, old u ∉ L) (start : I ≃ K) (slot : J → Fin m) (hs : Function.Injective slot) :
    Function.Injective (Sum.elim old (fun q : I × J => v (start q.1).val (slot q.2))) := by
  intro a b h
  rcases a with u | ⟨i,j⟩ <;> rcases b with w | ⟨k,l⟩
  · exact congrArg Sum.inl (hOld h)
  · change old u = v (start k).val (slot l) at h
    exact (hUnused u (h.symm ▸ rows.mem _ (start k).property (slot l))).elim
  · change v (start i).val (slot j) = old w at h
    exact (hUnused w (h ▸ rows.mem _ (start i).property (slot j))).elim
  · obtain ⟨a,b⟩ := rows.inj _ (start i).property _ (start k).property (slot j) (slot l) h
    exact congrArg Sum.inr (Prod.ext (start.injective (Subtype.ext a)) (hs b))

def pathInnerNumber (p : Fin 3 ⊕ Fin 2) : Fin 5 :=
  p.elim ![0,2,4] ![1,3]

theorem pathInnerNumber_injective : Function.Injective pathInnerNumber := by decide

theorem rainbow_from_dense_path_fill [Fintype V] (T : SimpleGraph V) (hN : Fintype.card V=n)
    {path : I × Fin 7 ↪ V} (split : DensePathGraphSplit T path)
    (old : split.old → ZMod n) (hOld : Function.Injective old)
    (K L C : Finset (ZMod n)) (start : I ≃ K)
    (hUpper : ∀ i, old (split.upper i)=(start i).val)
    (hLower : ∀ i, old (split.lower i)=(start i).val+3 • (2 : ZMod n))
    (hUnused : ∀ u, old u ∉ L)
    (hOldColour : Function.Injective (fun e => old (split.ends e).1+old (split.ends e).2))
    (hUnusedColour : ∀ e, old (split.ends e).1+old (split.ends e).2 ∉ C)
    (fill : DensePathFill K L C) :
    ∃ f : V → ZMod n, IsRainbowBijection T f ∧ ∀ u, f (split.vertices (.inl u))=old u := by
  let table := Sum.elim old (fun q : I × (Fin 3 ⊕ Fin 2) =>
    pathInner fill.value (start q.1).val (pathInnerNumber q.2))
  let f := table ∘ split.vertices.symm
  have hLab (p) : f (split.vertices p) = table p := by simp [f]
  have hTable : Function.Injective table := fill.inner.combine old hOld hUnused start
    pathInnerNumber pathInnerNumber_injective
  have hBij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hTable.comp split.vertices.symm.injective,hN.trans (ZMod.card n).symm⟩
  have hPath (i : I) (j : Fin 7) : f (path (i,j)) = fill.value (start i).val j := by
    rw [← split.path_vertices,hLab]
    fin_cases j
    · exact (hUpper i).trans (fill.upper _ (start i).property).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (hLower i).trans (fill.lower _ (start i).property).symm
  let sums := Sum.elim (fun e => old (split.ends e).1+old (split.ends e).2)
    (fun q : I × Fin 6 => pathSums fill.value (start q.1).val q.2)
  have hSums : Function.Injective sums :=
    fill.sums.combine _ hOldColour hUnusedColour start id Function.injective_id
  have hVal (p) : edgeSum f (split.edges p).val = sums p := by
    rcases p with e | ⟨i,j⟩
    · rw [split.old_edges,edgeSum_mk,hLab,hLab]; rfl
    · rw [split.path_edges,edgeSum_mk,hPath,hPath]; rfl
  refine ⟨f,⟨hBij,?_⟩,fun u => hLab (.inl u)⟩
  intro e he g hg h
  let a : T.edgeSet := ⟨e,he⟩
  let b : T.edgeSet := ⟨g,hg⟩
  change edgeSum f a.val = edgeSum f b.val at h
  rw [← split.edges.apply_symm_apply a,← split.edges.apply_symm_apply b,hVal,hVal] at h
  exact congrArg Subtype.val (split.edges.symm.injective (hSums h))

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Inventory -/

section

/-! Recover the exact counts and missing-colour identity for the unlabelled
interiors of the six-edge paths in the original graph. -/

open Finset
open scoped Classical BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {path : I × Fin 7 ↪ V}
  {n : ℕ} [NeZero n]

def densePathInteriorVertices (path : I × Fin 7 ↪ V) : Finset V :=
  univ.image (fun q : I × Fin 5 => path (q.1,q.2.succ.castSucc))

def densePathNewEdge (path : I × Fin 7 ↪ V) (q : I × Fin 6) : Sym2 V :=
  s(path (q.1,q.2.castSucc),path (q.1,q.2.succ))

theorem densePathInterior_iff (path : I × Fin 7 ↪ V) (i : I) (j : Fin 7) :
    path (i,j) ∈ densePathInteriorVertices path ↔ 0<j.val ∧ j.val<6 := by
  constructor
  · intro h
    obtain ⟨⟨k,l⟩,_,he⟩ := mem_image.mp h
    have hh : l.succ.castSucc=j := congrArg Prod.snd (path.injective he)
    rw [← hh]
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  · intro h
    let l : Fin 5 := ⟨j.val-1,by omega⟩
    have he : l.succ.castSucc=j := Fin.ext (by simp [l]; omega)
    exact mem_image.mpr ⟨(i,l),mem_univ _,by simp only [he]⟩

theorem DensePathGraphSplit.old_mem (D : DensePathGraphSplit G path) (u : D.old) :
    D.vertices (.inl u) ∈ (densePathInteriorVertices path)ᶜ := by
  apply mem_compl.mpr
  intro h
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h
  change path (i,j.succ.castSucc) = _ at he
  rw [← D.path_vertices] at he
  have hBad := D.vertices.injective he
  fin_cases j <;> simp [densePathVertexIndex] at hBad

theorem DensePathGraphSplit.old_edge_mem (D : DensePathGraphSplit G path) (e : D.oldEdge) :
    (D.edges (.inl e)).val ∈ denseUsedEdges G (densePathInteriorVertices path)ᶜ := by
  have h := (D.edges (.inl e)).property
  rw [D.old_edges] at h ⊢
  exact (denseUsedEdges_mk _ _ _ _).mpr ⟨h,D.old_mem _,D.old_mem _⟩

theorem DensePathGraphSplit.new_edges (D : DensePathGraphSplit G path) :
    Function.Injective (densePathNewEdge path) ∧
    G.edgeFinset \ denseUsedEdges G (densePathInteriorVertices path)ᶜ =
      univ.image (densePathNewEdge path) := by
  have hKey (q : I × Fin 6) : (D.edges (.inr q)).val=densePathNewEdge path q :=
    D.path_edges q.1 q.2
  constructor
  · intro p q he
    rw [← hKey,← hKey] at he
    exact Sum.inr.inj (D.edges.injective (Subtype.ext he))
  ext e
  constructor
  · intro he
    obtain ⟨hm,hout⟩ := mem_sdiff.mp he
    let x : G.edgeSet := ⟨e,G.mem_edgeFinset.mp hm⟩
    obtain ⟨u,hu⟩ := D.edges.surjective x
    have h : (D.edges u).val=e := congrArg Subtype.val hu
    rcases u with a | q
    · exact (hout (h ▸ D.old_edge_mem a)).elim
    · exact mem_image.mpr ⟨q,mem_univ _,(hKey q).symm.trans h⟩
  · intro he
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    refine mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (by rw [← hKey]; exact Subtype.property _),?_⟩
    intro h
    obtain ⟨_,h₁,h₂⟩ := (denseUsedEdges_mk G _ (path (i,j.castSucc)) (path (i,j.succ))).mp h
    rw [mem_compl,densePathInterior_iff] at h₁ h₂
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega

def pathUnusedLabels (path : I × Fin 7 ↪ V) (f : V → ZMod n) :=
  univ \ ((densePathInteriorVertices path)ᶜ : Finset V).image f

def pathUnusedColours (G : SimpleGraph V) [DecidableRel G.Adj] (path : I × Fin 7 ↪ V) (f : V → ZMod n) :=
  let S := (densePathInteriorVertices path)ᶜ
  univ.erase (reservedColour G S 2 f) \ denseUsedColours G S f

set_option maxHeartbeats 600000 in
theorem DensePathGraphSplit.inventory (D : DensePathGraphSplit G path) (hTree : G.IsTree)
    (hN : Fintype.card V=n) (K : Finset (ZMod n)) (start : I ≃ K)
    (f : V → ZMod n) (hUpper : ∀ i, f (path (i,0))=(start i).val)
    (hLower : ∀ i, f (path (i,6))=(start i).val+3 • (2 : ZMod n)) :
    let S := (densePathInteriorVertices path)ᶜ
    let L := pathUnusedLabels path f
    let C := pathUnusedColours G path f
    DensePartial G S f → reservedColour G S 2 f ∉ denseUsedColours G S f →
    L.card=5*K.card ∧ C.card=6*K.card ∧
    (∑ z ∈ C,z)=2 • ((∑ x ∈ K,x)+(∑ y ∈ L,y))+(3*K.card) • (2 : ZMod n) := by
  intro S L C hLabel hReserve
  let c := reservedColour G S 2 f
  have hI : Fintype.card I = K.card := (Fintype.card_congr start).trans (Fintype.card_coe _)
  have hVertices : (densePathInteriorVertices path).card=5*K.card := by
    have hInj : Function.Injective (fun q : I × Fin 5 => path (q.1,q.2.succ.castSucc)) := by
      rintro ⟨i,j⟩ ⟨k,l⟩ h
      have he : (i,j.succ.castSucc)=(k,l.succ.castSucc) := path.injective h
      exact Prod.ext (congrArg (fun q : I × Fin 7 => q.1) he)
        (Fin.succ_injective _ (Fin.castSucc_injective _ (congrArg Prod.snd he)))
    rw [densePathInteriorVertices,card_image_of_injective _ hInj,card_univ,Fintype.card_prod,
      Fintype.card_fin,hI,Nat.mul_comm]
  have hL : L.card=5*K.card := by
    change (univ \ S.image f).card=_
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,card_image_of_injOn hLabel.1]
    have hs : S.card+(densePathInteriorVertices path).card = Fintype.card V := card_compl_add_card _
    omega
  have hSub : denseUsedEdges G S ⊆ G.edgeFinset := filter_subset _ _
  obtain ⟨hEdgeInj,hEdges⟩ := D.new_edges
  have hCols : (denseUsedEdges G S).image (edgeSum f) ⊆ univ.erase c := by
    intro x hx
    change c ∉ (denseUsedEdges G S).image (edgeSum f) at hReserve
    exact mem_erase.mpr ⟨fun h => hReserve (h ▸ hx),mem_univ _⟩
  have hC : C.card=6*K.card := by
    change (univ.erase c \ (denseUsedEdges G S).image (edgeSum f)).card=_
    rw [card_sdiff_of_subset hCols,card_image_of_injOn hLabel.2,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    have hTreeCard : G.edgeFinset.card+1=n := by
      rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset]
      simpa only [Nat.card_eq_fintype_card,hN] using (tree_edge_count hTree)
    have hCount := congrArg card hEdges
    change (G.edgeFinset \ denseUsedEdges G S).card = _ at hCount
    rw [card_sdiff_of_subset hSub,card_image_of_injective _ hEdgeInj,card_univ,Fintype.card_prod,
      Fintype.card_fin,hI] at hCount
    omega
  refine ⟨hL,hC,?_⟩
  let g (v : V) : ZMod n := if v ∈ S then f v else 0
  have hOld : (∑ e ∈ denseUsedEdges G S,edgeSum g e) = ∑ e ∈ denseUsedEdges G S,edgeSum f e := by
    apply sum_congr rfl
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨_,hv,hw⟩ := (denseUsedEdges_mk G S v w).mp he
      simp [edgeSum_mk,g,hv,hw]
  have hNew : (∑ e ∈ G.edgeFinset \ denseUsedEdges G S, edgeSum g e) =
      2 • (∑ x ∈ K,x)+(3*K.card) • (2 : ZMod n) := by
    change G.edgeFinset \ denseUsedEdges G S = _ at hEdges
    rw [hEdges,sum_image hEdgeInj.injOn,Fintype.sum_prod_type]
    have hEach (i : I) : (∑ j : Fin 6,edgeSum g (densePathNewEdge path (i,j))) =
        2 • (start i).val + 3 • (2 : ZMod n) := by
      simp [Fin.sum_univ_succ,densePathNewEdge,edgeSum_mk,g,S,densePathInterior_iff,
        hUpper,hLower,add_assoc]
      ring
    have hStart : (∑ i, (start i).val)=∑ x ∈ K,x :=
      (Fintype.sum_equiv start _ (fun x => x.val) (fun _ => rfl)).trans (sum_attach K id)
    simp_rw [hEach]
    rw [sum_add_distrib,← Finset.smul_sum,hStart,sum_const,card_univ,hI,← mul_smul,Nat.mul_comm]
  have hDeg : (∑ e ∈ G.edgeFinset,edgeSum g e)=∑ v ∈ S,(G.degree v : ZMod n)*f v := by
    rw [sum_edgeSums_eq_sum_degree_mul]
    have hs : (univ : Finset V).filter (fun v => v ∈ S) = S := by ext v; simp
    conv_rhs => rw [← hs,sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [g,hv]
  have hAll := sum_sdiff (f := edgeSum g) hSub
  rw [hNew,hOld,hDeg] at hAll
  have hFree := sum_sdiff (f := id) (subset_univ (S.image f))
  rw [sum_image hLabel.1] at hFree
  have hFreeCols := sum_sdiff (f := id) hCols
  rw [sum_image hLabel.2] at hFreeCols
  have hErase := sum_erase_add (univ : Finset (ZMod n)) id (mem_univ c)
  have hc : c = -(∑ x : ZMod n,x)-(∑ v ∈ S,(G.degree v : ZMod n)*f v)+2*(∑ v ∈ S,f v) := by
    simp only [c,reservedColour,Nat.cast_ofNat,sub_mul,sum_sub_distrib,← mul_sum]
    ring
  change (∑ y ∈ L,y)+(∑ v ∈ S,f v)=∑ x : ZMod n,x at hFree
  change (∑ z ∈ C,z)+(∑ e ∈ denseUsedEdges G S,edgeSum f e)=∑ a ∈ univ.erase c,a at hFreeCols
  change (∑ a ∈ univ.erase c,a)+c=∑ x : ZMod n,x at hErase
  rw [two_nsmul] at hAll ⊢
  linear_combination -hAll-2*hFree+hFreeCols+hErase-hc

end
end Lax902677Proofs.CompactDense

end
