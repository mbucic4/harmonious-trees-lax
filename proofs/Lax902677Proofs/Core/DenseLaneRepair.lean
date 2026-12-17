import Lax902677Proofs.Core.DenseLeafStages
import Lax902677Proofs.Core.DensePathGeometry
import Lax902677Proofs.Core.DenseVertexStep
import Lax902677Proofs.Core.DenseWideRepair

/-! ## Dense Path Lanes -/

section

/-! The vertices and labels assigned together at a path stage. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool}

def laneSteps (c : Bool) : Finset (ZMod n) := if c then densePathLabelSteps else {0}

def laneLabels (c : Bool) (x : ZMod n) := (laneSteps c).image (x+·)

def laneSupport (c : Bool) (X : Finset (ZMod n)) := X.biUnion (laneLabels c)

def laneIncoming (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → ZMod n)
    (v : V) (x : ZMod n) := (S ∩ T.neighborFinset v).image (fun w => x + f w)

theorem laneSteps_sub (c : Bool) : laneSteps (n := n) c ⊆ densePathLabelSteps := by
  cases c
  · simpa [laneSteps] using (show (0:ZMod n) ∈ densePathLabelSteps from mem_insert_self _ _)
  · exact Subset.rfl

theorem laneLabels_mem (c : Bool) (x : ZMod n) : x ∈ laneLabels c x := by
  refine mem_image.mpr ⟨0,?_,add_zero _⟩
  cases c <;> simp [laneSteps,densePathLabelSteps]

theorem laneLabels_card (hn : 6 < n) (c : Bool) (x : ZMod n) : (laneLabels c x).card ≤ 4 :=
  card_image_le.trans ((card_le_card (laneSteps_sub c)).trans_eq (densePathStep_cards hn).1)

structure PathBatch (T : SimpleGraph V) [DecidableRel T.Adj] (S R A : Finset V) (c : Bool) (n : ℕ)
    [NeZero n] where
  group : V → Finset V
  offset : V → ZMod n
  member : ∀ v ∈ R, v ∈ group v
  origin : ∀ v ∈ R, offset v = 0
  steps : ∀ v ∈ R, (group v).image offset = laneSteps c
  injective : ∀ v ∈ R, Set.InjOn offset (group v)
  fresh : ∀ v ∈ R, Disjoint (group v) S
  separate : ∀ v ∈ R, ∀ u ∈ R, v ≠ u → Disjoint (group v) (group u)
  cover : A = S ∪ R.biUnion group
  edges : ∀ v ∈ R, ∀ x ∈ group v, ∀ y ∈ A, T.Adj x y → x = v ∧ y ∈ S

namespace PathBatch

variable (B : PathBatch T S R A c n)

def filled (J : Finset V) := S ∪ J.biUnion B.group

def aligned (J : Finset V) (f : V → ZMod n) : Prop :=
  ∀ v ∈ J, ∀ w ∈ B.group v, f w = f v + B.offset w

theorem mono {J K : Finset V} (h : J ⊆ K) : B.filled J ⊆ B.filled K :=
  union_subset_union (Subset.refl _) (by
    intro w hw
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨v,h hv,hw⟩)

theorem finish : B.filled R = A := B.cover.symm

theorem initial : B.filled ∅ = S := by simp [filled]

theorem initial_sub (J) : S ⊆ B.filled J := subset_union_left

theorem within {J} (hJ : J ⊆ R) : B.filled J ⊆ A := (B.mono hJ).trans (by rw [B.finish])

theorem next (J : Finset V) (v : V) : B.filled (insert v J) = B.group v ∪ B.filled J := by
  rw [filled,biUnion_insert,filled,union_left_comm]

theorem available {J : Finset V} (hJ : J ⊆ R) {v : V} (hv : v ∈ R) (h : v ∉ J) :
    Disjoint (B.group v) (B.filled J) := by
  refine disjoint_union_right.mpr ⟨B.fresh v hv,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨u,hu,hx'⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (B.separate v hv u (hJ hu) (fun e => h (e.symm ▸ hu))) hx hx'

theorem part {J} {v : V} (hv : v ∈ J) : B.group v ⊆ B.filled J :=
  fun _ hw => mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hw⟩)

theorem sub {J} (hJ : J ⊆ R) : J ⊆ B.filled J := fun v hv => B.part hv (B.member _ (hJ hv))

theorem labels {v : V} (hv : v ∈ R) (x : ZMod n) :
    (B.group v).image (fun w => x+B.offset w) = laneLabels c x := by
  rw [laneLabels,← B.steps _ hv,image_image]
  rfl

theorem aligned_next {J : Finset V} (hJ : J ⊆ R) {v} (hv : v ∈ R) {f g : V → ZMod n}
    {x} (hKeep : ∀ w ∈ B.filled J, g w=f w)
    (hNew : ∀ w ∈ B.group v, g w=x+B.offset w) (h : B.aligned J f) :
    B.aligned (insert v J) g := by
  intro u hu w hw
  rcases mem_insert.mp hu with rfl | hu
  · rw [hNew _ hw,hNew _ (B.member _ hv),B.origin _ hv,add_zero]
  rw [hKeep _ (B.part hu hw),hKeep _ (B.sub hJ hu),h _ hu _ hw]

end PathBatch

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lane Step -/

section

/-! Insert one representative and its isolated translates, preserving the colours at all earlier vertices. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool}

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxHeartbeats 700000 in
theorem place (J : Finset V) (hJ : J ⊆ R) (v) (hv : v ∈ R) (hn : v ∉ J)
    (f : V → ZMod n) (hF : DensePartial T (B.filled J) f) (x : ZMod n)
    (hL : Disjoint (laneLabels c x) ((B.filled J).image f))
    (hC : Disjoint (laneIncoming T S f v x) (denseUsedColours T (B.filled J) f)) :
    ∃ g : V → ZMod n, DensePartial T (B.filled (insert v J)) g ∧
      (∀ w ∈ B.filled J, g w = f w) ∧ (∀ w ∈ B.group v, g w = x+B.offset w) ∧
      (B.filled (insert v J)).image g ⊆ (B.filled J).image f ∪ laneLabels c x ∧
      denseUsedColours T (B.filled (insert v J)) g ⊆ denseUsedColours T (B.filled J) f ∪ laneIncoming T S f v x := by
  let U := B.filled J
  let W := B.filled (insert v J)
  let a := Function.update f v x
  let g (w) := if w ∈ B.group v then x+B.offset w else f w
  have hD := B.available hJ hv hn
  have hV := B.member v hv
  have hv' : v ∉ U := disjoint_left.mp hD hV
  have hSub : W ⊆ A := B.within (insert_subset hv hJ)
  have hMem (w) (hw : w ∈ W) : w ∈ B.group v ∨ w ∈ U :=
    mem_union.mp (show w ∈ B.group v ∪ U by rw [← B.next]; exact hw)
  have hNew (w) (hw : w ∈ B.group v) : g w=x+B.offset w := if_pos hw
  have hOld (w) (hw : w ∈ U) : g w=f w := if_neg (fun he => disjoint_left.mp hD he hw)
  have hRow (w) (hw : w ∈ B.group v) : g w ∈ laneLabels c x :=
    mem_image.mpr ⟨B.offset w,(B.steps v hv) ▸ mem_image_of_mem _ hw,(hNew _ hw).symm⟩
  have hSep (w) (hw : w ∈ B.group v) (y) (hy : y ∈ U) : g w ≠ g y := fun he =>
    disjoint_left.mp hL (hRow w hw) (mem_image.mpr ⟨y,hy,(hOld _ hy).symm.trans he.symm⟩)
  have hInj : Set.InjOn g (W : Set V) := by
    intro w hw y hy he
    rcases hMem w hw with hw|hw <;> rcases hMem y hy with hy|hy
    · rw [hNew _ hw,hNew _ hy] at he
      exact B.injective _ hv hw hy (add_left_cancel he)
    · exact (hSep _ hw _ hy he).elim
    · exact (hSep _ hy _ hw he.symm).elim
    · rw [hOld _ hw,hOld _ hy] at he
      exact hF.1 hw hy he
  have hEarly (w) (hw : w ∈ U) (ha : T.Adj v w) : w ∈ S :=
    (B.edges _ hv _ hV w (B.within hJ hw) ha).2
  have hCol (w) (hw : w ∈ U) (ha : T.Adj v w) : x+f w ∈ laneIncoming T S f v x :=
    mem_image_of_mem _ (mem_inter.mpr ⟨hEarly w hw ha,(T.mem_neighborFinset _ _).mpr ha⟩)
  obtain ⟨hPart,_,hUsed⟩ := dense_vertex_extension T U f hF v hv' x
    (disjoint_left.mp hL (laneLabels_mem _ _)) (fun w hw ha => disjoint_left.mp hC (hCol w hw ha))
  have hAt (w) (hw : w ∈ W) (y) (hy : y ∈ W) (ha : T.Adj w y) :
      w ∈ insert v U ∧ g w = a w := by
    rcases hMem _ hw with hw|hw
    · obtain ⟨rfl,_⟩ := B.edges _ hv _ hw _ (hSub hy) ha
      exact ⟨mem_insert_self _ _,by rw [hNew _ hw,B.origin _ hv,add_zero]; simp [a]⟩
    · refine ⟨mem_insert_of_mem hw,(hOld _ hw).trans ?_⟩
      have he : w ≠ v := fun he => hv' (he ▸ hw)
      simp [a,he]
  have hEdge (e) (he : e ∈ denseUsedEdges T W) :
      e ∈ denseUsedEdges T (insert v U) ∧ edgeSum g e = edgeSum a e := by
    induction e using Sym2.inductionOn with
    | _ w y =>
      obtain ⟨ha,hw,hy⟩ := (denseUsedEdges_mk T W w y).mp he
      obtain ⟨hw',he⟩ := hAt w hw y hy ha
      obtain ⟨hy',he'⟩ := hAt y hy w hw ha.symm
      exact ⟨(denseUsedEdges_mk _ _ _ _).mpr ⟨ha,hw',hy'⟩,by rw [edgeSum_mk,he,he',edgeSum_mk]⟩
  refine ⟨g,⟨hInj,?_⟩,hOld,hNew,?_,?_⟩
  · intro e he e' he' h
    exact hPart.2 (hEdge _ he).1 (hEdge _ he').1 ((hEdge _ he).2.symm.trans (h.trans (hEdge _ he').2))
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rcases hMem w hw with hw|hw
    · exact mem_union_right _ (hRow w hw)
    · exact mem_union_left _ (mem_image.mpr ⟨w,hw,(hOld _ hw).symm⟩)
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    have hm : edgeSum g e ∈ denseUsedColours T (insert v U) a :=
      mem_image.mpr ⟨e,(hEdge _ he).1,(hEdge _ he).2.symm⟩
    rw [show a = Function.update f v x from rfl,hUsed] at hm
    rcases mem_union.mp hm with hm|hm
    · exact mem_union_left _ hm
    obtain ⟨w,hw,he'⟩ := mem_image.mp hm
    rw [← he']
    exact mem_union_right _ (hCol w (mem_inter.mp hw).1 ((T.mem_neighborFinset _ _).mp (mem_inter.mp hw).2))

end PathBatch

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lane Plan -/

section

/-! Realise compatible block assignments simultaneously over the old partial labelling. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A D : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}

theorem laneIncoming_congr {f g : V → ZMod n} (T : SimpleGraph V) [DecidableRel T.Adj]
    (h : ∀ w ∈ S, g w=f w) (v) (x : ZMod n) :
    laneIncoming T S g v x = laneIncoming T S f v x :=
  image_congr (fun w hw => congrArg (x+·) (h w (mem_inter.mp hw).1))

structure LanePlan (T : SimpleGraph V) [DecidableRel T.Adj] (S D : Finset V) (c : Bool)
    (f val : V → ZMod n) : Prop where
  rows : ∀ v ∈ D, Disjoint (laneLabels c (val v)) (S.image f)
  cols : ∀ v ∈ D, Disjoint (laneIncoming T S f v (val v)) (denseUsedColours T S f)
  rowSep : ∀ v ∈ D, ∀ w ∈ D, v ≠ w → Disjoint (laneLabels c (val v)) (laneLabels c (val w))
  colSep : ∀ v ∈ D, ∀ w ∈ D, v ≠ w →
    Disjoint (laneIncoming T S f v (val v)) (laneIncoming T S f w (val w))

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxHeartbeats 700000 in
theorem planned (hF : DensePartial T S f) (hD : D ⊆ R)
    (val : V → ZMod n) (P : LanePlan T S D c f val) (J : Finset V) (hJ : J ⊆ D) :
    ∃ g, DensePartial T (B.filled J) g ∧ (∀ w ∈ S, g w=f w) ∧
      B.aligned J g ∧ (∀ v ∈ J, g v = val v) ∧
      (B.filled J).image g ⊆ S.image f ∪ J.biUnion (fun v => laneLabels c (val v)) ∧
      denseUsedColours T (B.filled J) g ⊆ denseUsedColours T S f ∪
        J.biUnion (fun v => laneIncoming T S f v (val v)) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [B.initial]
    exact ⟨f,hF,fun _ _ => rfl,by simp [aligned],by simp,subset_union_left,subset_union_left⟩
  | @insert v J hn ih =>
    obtain ⟨hv,hSub⟩ := insert_subset_iff.mp hJ
    have hJR := hSub.trans hD
    obtain ⟨g,hPart,hKeep,hAl,hAt,hRows,hCols⟩ := ih hSub
    have hL : Disjoint (laneLabels c (val v)) ((B.filled J).image g) := by
      apply Disjoint.mono_right hRows
      refine disjoint_union_right.mpr ⟨P.rows v hv,disjoint_left.mpr ?_⟩
      intro z hz hz'
      obtain ⟨w,hw,hz'⟩ := mem_biUnion.mp hz'
      exact disjoint_left.mp (P.rowSep v hv w (hSub hw) (fun e => hn (e.symm ▸ hw))) hz hz'
    have hC : Disjoint (laneIncoming T S g v (val v)) (denseUsedColours T (B.filled J) g) := by
      rw [laneIncoming_congr T hKeep]
      apply Disjoint.mono_right hCols
      refine disjoint_union_right.mpr ⟨P.cols v hv,disjoint_left.mpr ?_⟩
      intro z hz hz'
      obtain ⟨w,hw,hz'⟩ := mem_biUnion.mp hz'
      exact disjoint_left.mp (P.colSep v hv w (hSub hw) (fun e => hn (e.symm ▸ hw))) hz hz'
    obtain ⟨u,hU,hOld,hNew,hX,hY⟩ := B.place J hJR v (hD hv) hn g hPart (val v) hL hC
    rw [laneIncoming_congr T hKeep] at hY
    refine ⟨u,hU,fun w hw => (hOld w (B.initial_sub _ hw)).trans (hKeep w hw),
      B.aligned_next hJR (hD hv) hOld hNew hAl,?_,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · rw [hNew _ (B.member _ (hD hv)),B.origin _ (hD hv),add_zero]
      exact (hOld w (B.sub hJR hw)).trans (hAt w hw)
    · rw [biUnion_insert,← union_assoc,union_right_comm]
      exact hX.trans (union_subset_union hRows (Subset.refl _))
    · rw [biUnion_insert,← union_assoc,union_right_comm]
      exact hY.trans (union_subset_union hCols (Subset.refl _))

end PathBatch

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lane Match -/

section

/-! Discard overlapping assignments by charging a distinct occupied label or colour to each discarded pair. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}
  {X Y : Finset (ZMod n)} {q : ℕ}

def laneBlocked (c : Bool) (X U : Finset (ZMod n)) :=
  X.filter (fun x => ¬Disjoint (laneLabels c x) U)

theorem laneBlocked_card (U : Finset (ZMod n))
    (hSep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (laneLabels c x) (laneLabels c y)) :
    (laneBlocked c X U ∩ X).card ≤ (U ∩ laneSupport c X).card := by
  let K := laneBlocked c X U ∩ X
  have pick (x : K) : ∃ z, z ∈ laneLabels c x.val ∧ z ∈ U :=
    not_disjoint_iff.mp (mem_filter.mp (mem_inter.mp x.property).1).2
  choose g hg hg' using pick
  have hi : Function.Injective g := by
    intro x y he
    by_contra h
    exact disjoint_left.mp (hSep _ (mem_inter.mp x.property).2 _ (mem_inter.mp y.property).2
      (fun e => h (Subtype.ext e))) (hg x) (he.symm ▸ hg y)
  have hSub : univ.image g ⊆ U ∩ laneSupport c X := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_inter.mpr ⟨hg' x,mem_biUnion.mpr ⟨x.val,(mem_inter.mp x.property).2,hg x⟩⟩
  have h := card_le_card hSub
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at h
  exact h

set_option maxHeartbeats 1050000 in
theorem DenseLeafStage.lane_plan (H : DenseLeafStage T S R X Y q) (hF : DensePartial T S f)
    (hSep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (laneLabels c x) (laneLabels c y)) :
    ∃ (D : Finset V) (val : V → ZMod n), D ⊆ R ∧ LanePlan T S D c f val ∧
      (∀ v ∈ D, val v ∈ X) ∧ (∀ v ∈ D, laneIncoming T S f v (val v) ⊆ Y) ∧
      R.card ≤ D.card + (q + (S.image f ∩ laneSupport c X).card + (denseUsedColours T S f ∩ Y).card) := by
  obtain ⟨s,batch,parent,P,hR,_,hOnly,hM,ht⟩ := H.supply f hF
  let w (i) := f (parent i)
  let U := S.image f
  let Q := denseUsedColours T S f
  let good := cleanDenseMatching w P (laneBlocked c X U) Q
  let site (p : good) := batch p.val.1
  let D := univ.image site
  have hP (p : good) : p.val ∈ P := (mem_filter.mp p.property).1
  have hX (p : good) := (mem_goodPairs.mp (hM.edges (hP p))).1
  have hY (p : good) := (mem_goodPairs.mp (hM.edges (hP p))).2
  have hInj : Function.Injective site := fun p t h => Subtype.ext
    (hM.occurrences (hP p) (hP t) (batch.injective h))
  let val := Function.extend site (fun p : good => p.val.2) (fun _ => 0)
  have hAt (p : good) : val (site p)=p.val.2 := hInj.extend_apply _ _ _
  have hCol (p : good) (z) (hz : z ∈ laneIncoming T S f (site p) (val (site p))) :
      z=w p.val.1+p.val.2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,ha⟩ := mem_inter.mp hu
    have he := hOnly p.val.1 u hs ((T.mem_neighborFinset _ _).mp ha)
    change val (site p)+f u = _
    rw [hAt,he,add_comm]
  refine ⟨D,val,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    exact hR _
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    rw [hAt]
    by_contra hn
    exact (mem_filter.mp p.property).2.1 (mem_filter.mpr ⟨hX p,hn⟩)
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    apply disjoint_left.mpr
    intro z hz
    rw [hCol p z hz]
    exact (mem_filter.mp p.property).2.2
  · intro v hv u hu h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    rw [hAt,hAt]
    exact hSep _ (hX p) _ (hX t) (fun he =>
      h (congrArg site (Subtype.ext (hM.rows (hP p) (hP t) he))))
  · intro v hv u hu h
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro z hz hz'
    exact h (congrArg site (Subtype.ext (hM.colours (hP p) (hP t)
      ((hCol p z hz).symm.trans (hCol t z hz')))))
  · intro v hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    rw [hAt]
    exact hX p
  · intro v hv z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hv
    rw [hCol p z hz]
    exact hY p
  · have h := clean_dense_matching_intersect_card w X Y P hM (laneBlocked c X U) Q
    change P.card ≤ good.card + _ + _ at h
    have hd : D.card = good.card := by
      unfold D
      rw [card_image_of_injective _ hInj,card_univ,Fintype.card_coe]
    have he := laneBlocked_card U hSep
    change R.card ≤ D.card + (q + (U ∩ laneSupport c X).card + (Q ∩ Y).card)
    omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lane Repair -/

section

/-! Charge each individual repair to at most four labels and two colours in the reserved sets. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n} {p : ℝ}
  {d : ZMod n → PathCoin}

namespace PathDraw

def expense (d : ZMod n → PathCoin) (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f : V → ZMod n) :=
  (S.image f ∩ Y d).card + (denseUsedColours T S f ∩ colours d).card

def forbidden (d : ZMod n → PathCoin) (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f : V → ZMod n) :=
  (S.image f ∩ Y d) ∪ (denseUsedColours T S f ∩ colours d)

theorem forbidden_card : (forbidden d T S f).card ≤ expense d T S f := card_union_le _ _

theorem charge {A U X : Finset (ZMod n)} (W : Finset (ZMod n)) (h : A ⊆ U ∪ X) :
    (A ∩ W).card ≤ (U ∩ W).card + X.card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hx,hw⟩ := mem_inter.mp hx
  exact mem_union.mpr ((mem_union.mp (h hx)).imp (fun hu => mem_inter.mpr ⟨hu,hw⟩) id)

theorem expense_mono {g : V → ZMod n} {X Z' : Finset (ZMod n)}
    (hX : A.image g ⊆ S.image f ∪ X)
    (hC : denseUsedColours T A g ⊆ denseUsedColours T S f ∪ Z')
    (hY : Disjoint X (Y d)) (hZ : Disjoint Z' (colours d)) :
    expense d T A g ≤ expense d T S f := by
  have h {B U W Q : Finset (ZMod n)} (h : B ⊆ U ∪ Q) (hQ : Disjoint Q W) :
      (B ∩ W).card ≤ (U ∩ W).card := by
    apply card_le_card
    intro z hz
    obtain ⟨hz,hw⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨(mem_union.mp (h hz)).resolve_right (fun h => disjoint_left.mp hQ h hw),hw⟩
  exact Nat.add_le_add (h hX hY) (h hC hZ)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem pick_lane (hn : 6 < n) (hd : repairs p d) (T : SimpleGraph V) [DecidableRel T.Adj]
    (S U : Finset V) (g : V → ZMod n) (c : Bool) (v : V)
    (hEarly : (S ∩ T.neighborFinset v).card ≤ 2)
    (hRoom : ((6*expense d T U g : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ x, laneLabels c x ⊆ Y d ∧ laneIncoming T S g v x ⊆ colours d ∧
      Disjoint (laneLabels c x) (U.image g) ∧
      Disjoint (laneIncoming T S g v x) (denseUsedColours T U g) := by
  let F := forbidden d T U g
  obtain ⟨a,b,hCover⟩ := two_values_cover ((S ∩ T.neighborFinset v).image g) (card_image_le.trans hEarly)
  have hCount : ((6*F.card:ℕ):ℝ) ≤ ((6*expense d T U g:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 6 (forbidden_card (d := d) (T := T) (S := U) (f := g))
  obtain ⟨x,hx,ha,hb⟩ := repair hn hd a b F (hCount.trans hRoom)
  have hL : laneLabels c x ⊆ Y d \ F := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    exact hx t (laneSteps_sub c ht)
  have hC : laneIncoming T S g v x ⊆ colours d \ F := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rcases hCover _ (mem_image_of_mem g hw) with he|he
    · rw [he]; exact ha
    · rw [he]; exact hb
  exact ⟨x,hL.trans sdiff_subset,hC.trans sdiff_subset,disjoint_left.mpr (fun y hy hh =>
    (mem_sdiff.mp (hL hy)).2 (mem_union_left _ (mem_inter.mpr ⟨hh,(mem_sdiff.mp (hL hy)).1⟩))),
    disjoint_left.mpr (fun z hz hh => (mem_sdiff.mp (hC hz)).2
      (mem_union_right _ (mem_inter.mpr ⟨hh,(mem_sdiff.mp (hC hz)).1⟩)))⟩

end PathDraw

end

end Lax902677Proofs.CompactDense

end
