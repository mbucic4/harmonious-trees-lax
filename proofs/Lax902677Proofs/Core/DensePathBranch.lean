import Lax902677Proofs.Core.DensePathBounds
import Lax902677Proofs.Core.DensePathCounts
import Lax902677Proofs.Core.DensePathDistance
import Lax902677Proofs.Core.DensePathElimination
import Lax902677Proofs.Core.DensePathFill
import Lax902677Proofs.Core.DensePathGeometry
import Lax902677Proofs.Core.DensePathState
import Lax902677Proofs.Core.DenseRunBatch
import Lax902677Proofs.Core.DenseStarOutcome
import Lax902677Proofs.Core.ExactFromMenus

/-! ## Dense Path Sample Bridge -/

section

/-! The marks, translated slots, and pairs used by the closing argument
are the ones sampled in the joint probability space. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

def densePathSample (draw : ZMod n → PathCoin) : CyclicParts n :=
  pathRequestedParts densePathLabelSteps densePathUsedSteps densePathColorSteps draw

theorem expanded_densePathSample (draw : ZMod n → PathCoin) :
    expandedPathSample (densePathSample draw) =
      pathModel densePathLabelSteps densePathUsedSteps densePathColorSteps draw := by
  let X := pathStarts densePathLabelSteps draw
  funext i
  fin_cases i
  · change univ.image (densePathSlot X) = translates X densePathUsedSteps
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x,j⟩,_,rfl⟩ := mem_image.mp hz
      refine mem_biUnion.mpr ⟨x.val,x.property,mem_image.mpr ⟨j.val • (2 : ZMod n),?_,rfl⟩⟩
      fin_cases j <;> norm_num [densePathUsedSteps,nsmul_eq_mul]
    · intro hz
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      simp only [densePathUsedSteps,mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact mem_image.mpr ⟨(⟨x,hx⟩,0),mem_univ _,by simp [densePathSlot]⟩
      · exact mem_image.mpr ⟨(⟨x,hx⟩,1),mem_univ _,by simp [densePathSlot]⟩
      · exact mem_image.mpr ⟨(⟨x,hx⟩,2),mem_univ _,by norm_num [densePathSlot,nsmul_eq_mul]⟩
  · rfl
  · rfl

theorem densePathSample_colours (draw : ZMod n → PathCoin) :
    pathColourPairSet (densePathSample draw 2) 2 =
      pathReservedColours densePathLabelSteps densePathUsedSteps densePathColorSteps draw := by
  let Z := densePathSample draw 2
  change pathColourPairSet Z 2 = translates Z densePathColorSteps
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x,s⟩,hx,rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨x,(mem_product.mp hx).1,mem_image.mpr ⟨if s then 2 else 0,?_,rfl⟩⟩
    cases s <;> simp [densePathColorSteps]
  · intro hz
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    simp only [densePathColorSteps,mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact mem_image.mpr ⟨(x,false),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
    · exact mem_image.mpr ⟨(x,true),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩

theorem densePathSample_pair_inj (draw : ZMod n → PathCoin) (hn : 2<n) :
    PathPairInj (densePathSample draw 2) := by
  let d (s : Bool) : ZMod n := if s then 2 else 0
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have hv := ZMod.val_natCast_of_lt hn
    norm_num at hv
    rw [h,ZMod.val_zero] at hv
    contradiction
  have hd (s : Bool) : d s ∈ densePathColorSteps := by cases s <;> simp [d,densePathColorSteps]
  rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
  have hX : retainedMark densePathColorSteps (fun z => (draw z).2.2) x :=
    (mem_filter.mp (mem_product.mp hx).1).2
  have hY : retainedMark densePathColorSteps (fun z => (draw z).2.2) y :=
    (mem_filter.mp (mem_product.mp hy).1).2
  obtain ⟨a,b⟩ := retained_translate_injective hX hY (hd s) (hd t) he
  exact Prod.ext a (by cases s <;> cases t <;> simp_all [d,Ne.symm h2])

set_option maxRecDepth 6000 in
theorem densePathSample_supply (draw : ZMod n → PathCoin) (hn : 6800 ≤ n)
    {p : ℝ} (hp : 0 ≤ p)
    (hMenu : PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps p draw)
    (E : ℕ) (hRoom : 120*((E : ℝ)+1)+2176 ≤ (n : ℝ)*pathMenuProbability p/4) :
    let shifts := pathMenuShifts (densePathLabelSteps (n := n)) densePathColorSteps
    ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*(12*(E+1))+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ densePathSample draw (signedMenuPart M i) := by
  intro shifts M hM
  obtain ⟨hS,_,hC⟩ := densePathStep_cards (n := n) (by omega)
  have hShift : ∀ i j, (shifts i j).card ≤ 17 := path_menu_shifts_card _ _ hS.le hC.le
  let event := pathMenuEvent (n := n) densePathLabelSteps densePathUsedSteps densePathColorSteps
  let good := successfulTrials (signedMenuTrials M shifts) (event M) draw
  have hGood : (n : ℝ)*pathMenuProbability p/4 < good.card :=
    signed_menu_success_has_supply shifts 17 hShift (by omega) event
      (p := pathMenuProbability p) (by unfold pathMenuProbability; positivity) draw hMenu M hM
  have hCount : 120*(E+1)+2176 < good.card := by exact_mod_cast hRoom.trans_lt hGood
  have hConf := request_conflicts_card_le (univ : Finset (Fin 8)) exceptionalPart shifts 17 hShift
  rw [card_univ,Fintype.card_fin] at hConf
  exact ⟨good,by omega,fun z hz => (mem_successfulTrials _ _ _ _).mp hz |>.2⟩

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Damage -/

section

/-! Old occupied sites bound the losses in all three parts of the closing path matching. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

open scoped symmDiff

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {path : I × Fin 7 ↪ V} {A : Finset V}
  {n e : ℕ} [NeZero n] {f : V → ZMod n} {d : ZMod n → PathCoin}

namespace PathState

variable (H : PathState T path A d f)

include H

theorem heads_lost (hSize : Sizes d (Fintype.card I) e) :
    (starts d \ pathHeads path f).card ≤ expense d T A f + e := by
  have hBad : pathHeads path f \ starts d ⊆ A.image f ∩ Y d := by
    intro x hx
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact mem_inter.mpr ⟨mem_image_of_mem f (show path (i,0) ∈ A from H.even i 0),
      (mem_union.mp (H.good i)).resolve_left hn⟩
  have h₁ := card_sdiff_add_card_inter (pathHeads path f) (starts d)
  have h₂ := card_sdiff_add_card_inter (starts d) (pathHeads path f)
  rw [inter_comm] at h₂
  have := card_le_card hBad
  have := H.head_count
  have := hSize.few
  unfold expense
  omega

theorem labels_lost :
    (Y d \ (pathUnusedLabels path f \ univ.image (densePathEven (pathHeads path f)))).card ≤
      expense d T A f := by
  unfold expense
  apply le_trans _ (Nat.le_add_right _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hy,hx⟩ := mem_sdiff.mp hx
  refine mem_inter.mpr ⟨?_,hy⟩
  by_cases he : x ∈ univ.image (densePathEven (pathHeads path f))
  · obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact (H.even_image u).1
  by_contra hn
  exact hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h => hn (image_mono f H.base h)⟩,he⟩)

theorem colours_lost (hSize : Sizes d (Fintype.card I) e)
    (hC : (pathUnusedColours T path f).card = 6*(pathHeads path f).card) :
    (colours d ∆ pathUnusedColours T path f).card ≤ 2*(expense d T A f + 1) + 2*e := by
  let C := pathUnusedColours T path f
  let z := reservedColour T (pathBase path) 2 f
  let U := denseUsedColours T A f ∩ colours d
  have hSub : colours d \ C ⊆ insert z U := by
    intro x hx
    obtain ⟨hx,hNot⟩ := mem_sdiff.mp hx
    by_cases he : x=z
    · exact mem_insert.mpr (.inl he)
    refine mem_insert_of_mem (mem_inter.mpr ⟨?_,hx⟩)
    apply H.used_sub
    by_contra hn
    exact hNot (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,hn⟩)
  have hLoss : (colours d \ C).card ≤ U.card + 1 := (card_le_card hSub).trans (card_insert_le _ _)
  have h₁ := card_sdiff_add_card_inter (colours d) C
  have h₂ := card_sdiff_add_card_inter C (colours d)
  rw [inter_comm] at h₂
  rw [H.head_count] at hC
  change C.card = _ at hC
  have := hSize.plentiful
  have hu : U.card ≤ expense d T A f := Nat.le_add_left _ _
  rw [symmDiff_def]
  apply (card_union_le _ _).trans
  change (colours d \ C).card + (C \ colours d).card ≤ _
  omega

end PathState

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path End -/

section

/-! Apply the robust closing theorem to an aligned partial labelling, with the actual loss estimates. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw DenseExact

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {path : I × Fin 7 ↪ V} {A : Finset V}
  {n : ℕ} [NeZero n] {f : V → ZMod n} {d : ZMod n → PathCoin} {a b : ℝ}

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 6000 in
theorem PathState.close (H : PathState T path A d f) (hT : T.IsTree) (hN : Fintype.card V=n)
    (hPath : ∀ i (j : Fin 6), T.Adj (path (i,j.castSucc)) (path (i,j.succ)))
    (hI : ∀ i j, 0<j.val → j.val<6 → T.degree (path (i,j)) = 2)
    (hB : PathBounds n a b) (hM : 3*Fintype.card I = denseFinalSize n b)
    (hMenu : PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps
      ((denseFinalSize n b:ℝ)/n) d)
    (hExact : DenseExactSampleGood (pathZeroSumModel densePathLabelSteps densePathUsedSteps densePathColorSteps d) b)
    (hSize : ∀ i, |((sample d i).card:ℝ) - denseFinalSize n b| ≤ (n:ℝ)^(3/5:ℝ))
    (hCost : expense d T A f ≤ 204*denseSlack n b) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  let K := pathHeads path f
  let E := 500*denseSlack n b
  have hn := hB.long
  have hUp (i) : f (path (i,0)) = (H.start i).val := rfl
  have hLo (i) : f (path (i,6)) = (H.start i).val + 3 • (2 : ZMod n) := H.shift i 3
  obtain ⟨hLabel,hReserve⟩ := H.restrict hI
  obtain ⟨D⟩ := split_dense_paths T path hPath hI
  have hCard := (D.inventory hT hN K H.start f hUp hLo hLabel hReserve).2.1
  have hSizes : Sizes d (Fintype.card I) (denseSlack n b) :=
    sizes hB.large (by rw [hM]; exact hSize) hB.window
  have hOne : (1:ℝ) ≤ (denseSlack n b:ℝ) := by exact_mod_cast hB.positive
  have hRoom : 120*((E:ℝ)+1)+2176 ≤ (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/4 := by
    dsimp only [E]
    push_cast
    linarith only [hOne,hB.menu]
  have hClose : 78*((E:ℝ)+1)+(n:ℝ)^(3/5:ℝ) ≤ (n:ℝ)^(1-50*b) := by
    dsimp only [E]
    push_cast
    linarith only [hOne,hB.smallCost,hB.window]
  have hp : 0 ≤ (denseFinalSize n b:ℝ)/n := by positivity
  refine rainbow_of_dense_path_residual T hT (by omega) hN path hPath hI K H.start f hUp hLo
    H.slots H.nonzero (densePathSample d) (densePathSample_pair_inj d (by omega)) _
    (zero_mem_path_menu_shifts _ _) densePath_menu_shifts_in_block_window E
    (densePathSample_supply d hn hp hMenu E hRoom)
    b _ ?_ ?_ hClose hLabel hReserve ?_ (fun x => (H.even_image x).2) ?_ ?_ ?_
  · rw [expanded_densePathSample]; exact hExact
  · rw [expanded_densePathSample,show K.card = Fintype.card I from H.head_count,hM]
    exact hSize
  · obtain ⟨r,hr,h0,_⟩ := H.zero
    exact ⟨r,hr,h0⟩
  · exact (H.heads_lost hSizes).trans (by unfold E; omega)
  · exact H.labels_lost.trans (by unfold E; omega)
  · rw [densePathSample_colours]
    exact (H.colours_lost hSizes hCard).trans (by have := hB.positive; unfold E; omega)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Preliminary -/

section

/-! Cost and alignment of the preliminary path labelling after all matching stages. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R : ℕ → Finset V} {n N q : ℕ} [NeZero n] {b p : ℝ} {d : ZMod n → PathCoin}
  {P : StagePools n b} {U W : Finset (ZMod n)} {tag : Fin N → Bool}

namespace PathPools

variable (D : PathPools P d U W)

include D

theorem initial_expense (hT : T.IsAcyclic) {small A : Finset V} {old f : V → ZMod n}
    (h : DenseStarFootprint T small A old f U W) :
    expense d T A f ≤ 2*small.card := by
  have hY : Disjoint U (Y d) := D.rows.mono_right subset_union_right
  have hCost := expense_mono h.labels h.colours hY D.cols
  refine hCost.trans ?_
  rw [expense,two_mul]
  exact Nat.add_le_add ((card_le_card inter_subset_left).trans card_image_le)
    ((card_le_card inter_subset_left).trans (denseUsedColours_card T hT small old))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
theorem execute (hn : 6 < n) (hd : repairs p d) (hT : T.IsAcyclic)
    (f : V → ZMod n) (hF : DensePartial T (S 0) f)
    (B : ∀ i < N, PathBatch T (S i) (R i) (S (i+1)) (slot tag i) n)
    (A : StageSupply T P S R tag q) (small : Finset V) (old : V → ZMod n)
    (hStar : DenseStarFootprint T small (S 0) old f U W)
    (hRoom : ((6*(14*small.card+6*q):ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ g, DensePartial T (S N) g ∧ (∀ w ∈ S 0, g w=f w) ∧
      (∀ i (hi : i < N), (B i hi).aligned (R i) g ∧
        (slot tag i = true → ∀ v ∈ R i, g v ∈ starts d ∪ Y d)) ∧
      expense d T (S N) g ≤ 14*small.card+6*q := by
  let X := fun i => laneSupport (slot tag i) (A.X i)
  have hX (i) (hi : i < N) : A.X i ⊆ P.labels (slot tag i) := by
    rw [slot,dif_pos hi]
    exact A.labels i hi
  have hSep (i j) (h : i < j) (hj : j < N) : Disjoint (X i) (X j) :=
    D.expanded_disjoint (hX _ (h.trans hj)) (hX j hj) (A.separateX _ _ h hj)
  let L : LaneSequence T S R N d A.X A.Y (slot tag) A.short :=
    ⟨B,A.stage,fun i hi x hx y hy => D.apart (hX i hi hx) (hX i hi hy),
      fun i hi => (D.reserve (hX i hi)).1,
      fun i hi => (D.incoming_free (A.colours i hi)).1,hSep,A.separateY⟩
  let loss := denseStageLoss T (S 0) f X A.Y A.short
  have hTotal : (∑ i ∈ range N, loss i) ≤ (∑ i ∈ range N, A.short i) + 2*small.card :=
    hStar.loss hT X A.Y A.short N (fun i hi => (D.reserve (hX i hi)).2)
      (fun i hi => (D.incoming_free (A.colours i hi)).2) hSep A.separateY
  have hSpend : expense d T (S 0) f + 6*(∑ i ∈ range N, loss i) ≤ 14*small.card+6*q := by
    have := D.initial_expense hT hStar
    have := A.missed
    omega
  obtain ⟨g,hG,hOld,hDone,hCost⟩ := L.run hn hd f hF
    ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 hSpend)).trans hRoom)
  refine ⟨g,hG,hOld,fun i hi => ⟨(hDone i hi).1,?_⟩,hCost.trans hSpend⟩
  intro he v hv
  rcases mem_union.mp ((hDone i hi).2 v hv) with h|h
  · have h' := hX i hi h
    rw [he] at h'
    exact mem_union_left _ (D.hit h')
  · exact mem_union_right _ h

end PathPools

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Start -/

section

/-! The star assignment leaves a feasible stage schedule up to a bounded number of individual repairs. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V}
  {n : ℕ} [NeZero n] {b : ℝ} {d : ZMod n → PathCoin} {old : V → ZMod n}
  {P : StagePools n b} {U W : Finset (ZMod n)}

set_option maxHeartbeats 850000 in
theorem path_front_cost (F : Front L region marks false) (D : PathPools P d U W)
    (hm : marks ⊆ region) (hN : region.card + 6*marks.card ≤ n)
    (hC : L.core.card ≤ denseSlack n b) (hSize : Sizes d marks.card (denseSlack n b))
    (hCost : (L.stars region marks).card ≤ F.stars.card + 5*denseSlack n b)
    (hDemand : U.card ≤ F.stars.card + 6*denseSlack n b) (hEq : W.card=U.card) :
    F.losses P ≤ 30*denseSlack n b := by
  let e := denseSlack n b
  have hM : (∑ i, taggedDemand markTag F.demand true i) - P.marked.card ≤ e := by
    have h : (∑ i, taggedDemand markTag F.demand true i) ≤ marks.card := F.marked_demand
    rw [D.marked]
    have := hSize.many
    omega
  have hR : (∑ i, taggedDemand markTag F.demand false i) - P.ordinary.card ≤ 11*e := by
    rw [D.ordinary]
    have := F.ordinary_demand
    have := F.waiting_unmarked hm
    have := space_bound (labels d) U
    have := hSize.rows
    omega
  have hZ : (∑ i, F.demand i) - P.incoming.card ≤ 8*e := by
    rw [D.incoming,F.demand_sum]
    have hg : F.eligible.card ≤ F.waiting.card := card_le_card sdiff_subset
    have hh := F.waiting_card
    rw [F.start_card] at hh
    have := space_bound (colours d) W
    have := hSize.cols
    omega
  have hU : F.waiting.card - F.eligible.card ≤ 6*e := by
    have h := F.missed
    simp only [Bool.false_eq_true,↓reduceIte] at h
    omega
  unfold Front.losses StagePools.deficit
  omega

set_option maxRecDepth 3000 in
theorem start_paths (hC : L.core.card ≤ denseSlack n b)
    (hm : marks ⊆ region) (hN : region.card + 6*marks.card ≤ n)
    (hSize : Sizes d marks.card (denseSlack n b))
    (hF : FourierBound (starts d) (2*(n:ℝ)^(1/2+b)))
    (out : StarOutcome T (L.small region) (L.stars region marks) old (labels d) (colours d) b) :
    ∃ (F : Front L region marks false) (P : StagePools n b), PathPools P d out.R out.Z ∧
      DensePartial T F.start out.label ∧
      DenseStarFootprint T (L.small region) F.start old out.label out.R out.Z ∧
      F.losses P ≤ 30*denseSlack n b := by
  obtain ⟨P,D⟩ := PathPools.make out.rows out.cols hF out.rowBound out.colBound
  let F : Front L region marks false :=
    ⟨out.filled,∅,out.sub,empty_subset _,fun _ => rfl,by simp⟩
  have hs : F.start = L.small region ∪ out.filled := union_empty _
  have hSmall : (L.small region).card ≤ denseSlack n b := (card_le_card inter_subset_right).trans hC
  have hStar : (L.stars region marks).card ≤ F.stars.card + 5*denseSlack n b := by
    change _ ≤ out.filled.card + _
    have := out.cost
    omega
  have hDem : out.R.card ≤ F.stars.card + 6*denseSlack n b := by have := out.demand; omega
  exact ⟨F,P,D,hs.symm ▸ out.partialRows,hs.symm ▸ out.footprint,
    path_front_cost F D hm hN hC hSize hStar hDem out.equal⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Execute -/

section

/-! All expanded stages run on the original tree and leave just the two held leaves and the three gaps per path. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable [NeZero n] {d : ZMod n → PathCoin} {a b : ℝ}

structure Ready (P : CleanRuns L I) (H : HeldPair T) (d : ZMod n → PathCoin) (b : ℝ)
    (g : V → ZMod n) : Prop where
  labelled : DensePartial T (P.expand (P.region H)) g
  zero : g r = 0
  shift : ∀ i j, g (P.even i j) = g (P.head i) + j.val • (2:ZMod n)
  good : ∀ i, g (P.head i) ∈ starts d ∪ Y d
  cost : expense d T (P.expand (P.region H)) g ≤ 200*denseSlack n b

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4700 in
theorem execute (hT : T.IsTree) (hr : r ∈ skeletonVertices T) (hB : PathBounds n a b)
    (he : M = denseM n b) (hC : L.core.card ≤ denseSlack n b)
    (hd : repairs ((denseFinalSize n b:ℝ)/n) d)
    (F : Front L (P.region H) P.marks false) (pools : StagePools n b)
    {U W : Finset (ZMod n)} (D : PathPools pools d U W)
    (old f : V → ZMod n) (hF : DensePartial T F.start f) (hZero : f r=0)
    (hStar : DenseStarFootprint T (L.small (P.region H)) F.start old f U W)
    (hLoss : F.losses pools ≤ 30*denseSlack n b) :
    ∃ g, P.Ready H d b g := by
  have hM : 2 ≤ M := by rw [he]; exact hB.minDegree
  have hLow : (M:ℝ) ≤ (n:ℝ)^(1-50*(100*b)) := by rw [he]; exact hB.stage.low
  obtain ⟨A⟩ := (P.timeline H F hM hr).supply pools hB.stage he le_rfl hLow (fun _ => P.mark_bound hM)
  have hPart : DensePartial T (P.schedule H F 0) f := by rw [P.schedule_zero H F hM]; exact hF
  have hFoot : DenseStarFootprint T (L.small (P.region H)) (P.schedule H F 0) old f U W := by
    rw [P.schedule_zero H F hM]; exact hStar
  have hs : (L.small (P.region H)).card ≤ denseSlack n b := (card_le_card inter_subset_right).trans hC
  have hc : 14*(L.small (P.region H)).card+6*F.losses pools ≤ 200*denseSlack n b := by omega
  have hRoom : ((6*(14*(L.small (P.region H)).card+6*F.losses pools):ℕ):ℝ) ≤
      (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/2 := by
    have h₀ := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left 6 hc)
    push_cast at h₀ ⊢
    linarith only [h₀,hB.menu,Nat.cast_nonneg (α := ℝ) (denseSlack n b)]
  obtain ⟨g,hG,hOld,hDone,hCost⟩ := D.execute hB.large hd hT.isAcyclic f hPart
    (P.make_batch H F hB.large hM) A _ old hFoot hRoom
  have hAssign := P.assigned H F hB.large hM g d hDone
  rw [P.schedule_last H F] at hG hCost
  have hr' : r ∈ P.schedule H F 0 := by
    rw [P.schedule_zero H F hM]
    exact F.root_mem (P.root_mem H hr)
  exact ⟨g,hG,(hOld _ hr').trans hZero,fun i => (hAssign i).1,fun i => (hAssign i).2,hCost.trans hc⟩

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Close -/

section

/-! Extend the path labelling at the held leaves and invoke the complete residual construction. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw DenseExact

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable [NeZero n] {d : ZMod n → PathCoin} {a b : ℝ} {g : V → ZMod n}

set_option maxRecDepth 4500 in
theorem restore (hr : r ∈ skeletonVertices T) (hForce : H.forced ⊆ L.core)
    (hB : PathBounds n a b) (hd : repairs ((denseFinalSize n b:ℝ)/n) d)
    (Q : P.Ready H d b g) :
    let A := insert H.w (insert H.v (P.expand (P.region H)))
    ∃ f, PathState T P.path A d f ∧ expense d T A f ≤ 204*denseSlack n b := by
  intro A
  let S := P.expand (P.region H)
  have hV : H.v ∉ S := fun h => P.expand_free H (Subset.refl _) h (mem_insert_self _ _)
  have hW : H.w ∉ S := fun h => P.expand_free H (Subset.refl _) h (mem_insert_of_mem (mem_singleton_self _))
  have hParents := P.parent_inside H hForce
  have hFee : expense d T S g ≤ 200*denseSlack n b := Q.cost
  have hRoom : ((3*(expense d T S g + 3):ℕ):ℝ) ≤
      (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/2 := by
    have hOne : (1:ℝ) ≤ (denseSlack n b:ℝ) := by exact_mod_cast hB.positive
    have hc : (expense d T S g:ℝ) ≤ 200*(denseSlack n b:ℝ) := by exact_mod_cast hFee
    push_cast
    linarith only [hc,hB.menu,hOne]
  obtain ⟨f,hF,hOld,hReserve,hCost⟩ := finish_held hd Q.labelled H.first H.second hV hW H.different
    (P.expand_self _ hParents.1) (P.expand_self _ hParents.2) hRoom
  have hHead (i) : f (P.path (i,0)) = g (P.head i) := hOld _ (P.even_inside H i 0)
  have hZero : f r = 0 := (hOld _ (P.expand_self _ (P.root_mem H hr))).trans Q.zero
  refine ⟨f,⟨hF,hReserve,P.base_inside H,fun i j =>
    mem_insert_of_mem (mem_insert_of_mem (P.even_inside H i j)),?_,?_,⟨r,P.root_base,hZero,fun i => P.path_ne_root i 0⟩⟩,?_⟩
  · intro i j
    rw [hHead]
    exact (hOld _ (P.even_inside H i j)).trans (Q.shift i j)
  · intro i
    rw [hHead]
    exact Q.good i
  · exact hCost.trans (by have := hB.positive; exact (Nat.add_le_add_right hFee _).trans (by omega))

set_option maxRecDepth 5200 in
theorem finish [Nonempty I] (hT : T.IsTree) (hN : Fintype.card V=n)
    (hr : r ∈ skeletonVertices T) (hForce : H.forced ⊆ L.core)
    (hB : PathBounds n a b) (hM : 3*Fintype.card I = denseFinalSize n b)
    (hd : repairs ((denseFinalSize n b:ℝ)/n) d)
    (hMenu : PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps
      ((denseFinalSize n b:ℝ)/n) d)
    (hExact : DenseExactSampleGood (pathZeroSumModel densePathLabelSteps densePathUsedSteps densePathColorSteps d) b)
    (hSize : ∀ i, |((sample d i).card:ℝ) - denseFinalSize n b| ≤ (n:ℝ)^(3/5:ℝ))
    (Q : P.Ready H d b g) : ∃ label : V → ZMod n, IsRainbowBijection T label := by
  obtain ⟨f,hF,hCost⟩ := P.restore H hr hForce hB hd Q
  exact hF.close hT hN P.path_adj (fun i j _ _ => P.path_degree i j) hB hM hMenu hExact hSize hCost

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Branch -/

section

/-! Completion for every sufficiently large dense tree having few distinct leaf parents. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw DenseExact

noncomputable section

open Filter

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6500 in
theorem eventually_dense_path_branch {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree →
      (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      ((denseLeafParents T).card:ℝ) ≤ (n:ℝ)^(1-2*a) →
      ∃ label : Fin n → ZMod n, IsRainbowBijection T label := by
  filter_upwards [eventually_pathBounds ha hab hb',eventually_dense_path_joint_sample (ha.trans hab) hb']
    with n hBounds hSample
  intro inst T dT fT hT hI hP
  have B : PathBounds n a b := hBounds
  have hN := Fintype.card_fin n
  have hN₁ : 1 < Fintype.card (Fin n) := by rw [hN]; exact lt_trans (by decide) B.large
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hN₁
  have hpos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hI' : 0 < Fintype.card (skeletonVertices T) := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos _).trans_le hI
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp hI'
  obtain ⟨H⟩ := choose_held_pair hT root
  obtain ⟨L,hForce,hC⟩ := B.toDenseBounds.layers hT hN root.val H.forced
    (H.forced_size.trans (Nat.le_add_left _ _))
  let k := denseFinalSize n b/3
  have hM : 3*k = denseFinalSize n b := by unfold k denseFinalSize; omega
  have hk : 0 < k := by
    have := B.final
    have := B.positive
    omega
  letI : NeZero k := ⟨hk.ne'⟩
  have hCard : 3*Fintype.card (Fin k) = denseFinalSize n b := by rw [Fintype.card_fin]; exact hM
  obtain ⟨P⟩ := choose_clean_runs hT root L k _ hC (B.pack _ _ hI hP)
  let R := P.region H
  have hr : root.val ∈ R := P.root_mem H root.property
  obtain ⟨old,hPart,h0,hLow⟩ := L.label_start (n := n) R hr
    ((Nat.mul_le_mul_left 2 hC).trans B.tiny)
  obtain ⟨F⟩ := L.field R P.marks hr
  obtain ⟨plan⟩ := F.exists_schedule ⟨root.val,mem_insert_self _ _⟩ hN old hLow
  have hSpace := B.toDenseBounds.quota_space hT hN hI L R P.marks F
  let p := (denseFinalSize n b:ℝ)/n
  let rate := ((∑ j, F.quota j : ℕ):ℝ)/n
  have hProb : 0 ≤ p := by dsimp only [p]; positivity
  have hRoom : rate+7*p/3+2*p ≤ 1 := by
    change rate+5*p ≤ 1 at hSpace
    linarith
  obtain ⟨d,coins,hMenu,hExact,hSize,hRepair,hStars,hFourier⟩ :=
    hSample plan.π univ plan.blocks F.quota rate (by dsimp only [rate]; positivity)
      hRoom (B.toDenseBounds.active_count hT hN L R) plan.total.le (fun i _ => plan.quota i)
  obtain ⟨out⟩ := F.sampled (b := b) hT.isAcyclic old hPart plan _ _ d coins hStars
  have hSizes : Sizes d P.marks.card (denseSlack n b) :=
    sizes B.large (by rw [P.mark_card,hCard]; exact hSize) B.window
  obtain ⟨front,pools,D,hFirst,hStar,hLoss⟩ := start_paths (d := d) hC (P.marks_sub H)
    ((P.region_card H).trans_eq hN) hSizes (fun x hx => (hFourier x hx).le) out
  have hFirstZero := (out.old _ (L.small_mem R hr)).trans h0
  obtain ⟨g,Q⟩ := P.execute H hT root.property B rfl hC hRepair front pools D old out.label
    hFirst hFirstZero hStar hLoss
  exact P.finish H hT hN root.property hForce B hCard hRepair hMenu hExact hSize Q

end

end Lax902677Proofs.CompactDense

end
