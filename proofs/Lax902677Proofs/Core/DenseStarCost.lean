import Lax902677Proofs.Core.DenseLeafStages
import Lax902677Proofs.Core.DenseStarEmbedding
import Lax902677Proofs.Core.PaletteExposure

/-! ## Dense Leaf Supply -/

section

/-! Turn Fourier blocks and the degree bound on the actual parents into
matching supplies, including undersized and partially funded batches. -/

open Finset Filter
open scoped Classical BigOperators ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

def denseStageShortfall (n demand s : ℕ) (δ : ℝ) : ℕ :=
  demand - s + if (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s then
    ⌊(s : ℝ)*(n : ℝ)^(-δ)⌋₊ else s

variable {V : Type*} [Fintype V] [DecidableEq V] {n s r : ℕ} [NeZero n]

theorem dense_parent_multiplicity (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V) (parent : Fin s → S)
    (hAdj : ∀ i, T.Adj (batch i) (parent i).val)
    (hDegree : ∀ i, T.degree (parent i).val ≤ r) (x : ZMod n) :
    multiplicity (fun i => f (parent i)) x ≤ r := by
  let A := univ.filter (fun i => f (parent i) = x)
  change A.card ≤ r
  rcases A.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  have hSub : A.image batch ⊆ T.neighborFinset (parent i).val := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have he : (parent j).val = (parent i).val := hPart.1 (parent j).property (parent i).property
      ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
    rw [← he]
    exact (T.mem_neighborFinset _ _).mpr (hAdj j).symm
  rw [← card_image_of_injective _ batch.injective]
  exact (card_le_card hSub).trans ((T.card_neighborFinset_eq_degree _).le.trans (hDegree i))

set_option maxHeartbeats 550000 in
theorem eventually_dense_leaf_stage {δ : ℝ} (hδ : 0 < δ) (hδUpper : δ ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (T : SimpleGraph V) [_adj : DecidableRel T.Adj]
      (S R eligible : Finset V) (labels colours : Finset (ZMod n)) (r s : ℕ),
    Disjoint R S → (∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w) →
    (∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2) →
    eligible ⊆ R → (∀ v ∈ eligible, ∃ u : S, T.Adj v u.val ∧
      (∀ w ∈ S, T.Adj v w → w = u.val) ∧ T.degree u.val ≤ r) →
    s ≤ eligible.card → labels.card = s → colours.card = s →
    1 ≤ r → (r : ℝ) ≤ (n : ℝ)^(1-50*δ) →
    (∀ k ≠ 0, ‖𝓕 (fun x => (indicator labels x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
    (∀ k ≠ 0, ‖𝓕 (fun x => (indicator colours x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
    DenseLeafStage T S R labels colours (denseStageShortfall n R.card s δ) := by
  filter_upwards [eventually_denseApprox hδ hδUpper] with n hApprox
  intro inst T adj S R eligible labels colours r s hFresh hInd hEarlier hSub hEligible hs hL hC hr hR hFL hFC
  refine ⟨hFresh,hInd,hEarlier,fun f hPart => ?_⟩
  obtain ⟨A,hA,hCard⟩ := exists_subset_card_eq hs
  let e : Fin s ≃ A := Fintype.equivOfCardEq (by simp [hCard])
  let batch : Fin s ↪ V := e.toEmbedding.trans (Function.Embedding.subtype fun v => v ∈ A)
  have hIn (i) : batch i ∈ eligible := hA (e i).property
  choose parent hParent hOnly hDegree using (fun i => hEligible _ (hIn i))
  let shifts (i) := f (parent i)
  have hMult := dense_parent_multiplicity T S f hPart batch parent hParent hDegree
  by_cases hSize : (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s
  · obtain ⟨P,hMatch,hMiss⟩ := hApprox shifts labels colours hL hC hSize hr hR hMult hFL hFC
    refine ⟨s,batch,parent,P,fun i => hSub (hIn i),hParent,hOnly,hMatch,?_⟩
    rw [denseStageShortfall,if_pos hSize]
    have hFloor := Nat.le_floor hMiss
    omega
  · have hEmpty : PairMatching shifts labels colours ∅ :=
      ⟨empty_subset _,by simp [Set.InjOn],by simp [Set.InjOn],by simp [Set.InjOn]⟩
    refine ⟨s,batch,parent,∅,fun i => hSub (hIn i),hParent,hOnly,hEmpty,?_⟩
    rw [denseStageShortfall,if_neg hSize]
    omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Stage Loss -/

section

/-! Initial conflicts are charged only once over the disjoint blocks. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

private theorem dense_block_conflicts {A : Type*} [DecidableEq A] (used : Finset A)
    (pool : ℕ → Finset A) (N : ℕ) (h : ∀ i j, i < j → j < N → Disjoint (pool i) (pool j)) :
    (∑ i ∈ range N, (used ∩ pool i).card) ≤ used.card := by
  let hit (i : ℕ) := used ∩ pool i
  have hDisj : ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint hit := by
    intro i hi j hj hne
    have hd : Disjoint (pool i) (pool j) := by
      rcases lt_or_gt_of_ne hne with ht | ht
      · exact h i j ht (mem_range.mp hj)
      · exact (h j i ht (mem_range.mp hi)).symm
    exact hd.mono inter_subset_right inter_subset_right
  change (∑ i ∈ range N, (hit i).card) ≤ _
  rw [← card_biUnion hDisj]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

theorem dense_total_stage_loss (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsAcyclic)
    (start : Finset V) (f : V → ZMod n) (labels colours : ℕ → Finset (ZMod n))
    (short : ℕ → ℕ) (N : ℕ)
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j)) :
    (∑ i ∈ range N, denseStageLoss T start f labels colours short i) ≤
      (∑ i ∈ range N, short i) + 2 * start.card := by
  have hRows := (dense_block_conflicts (start.image f) labels N hL).trans card_image_le
  have hSub : denseUsedColours T start f ⊆ Compact.batchOldColours T start f := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨ha,hv,hw⟩ := (denseUsedEdges_mk T start v w).mp he
      exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,ha⟩,rfl⟩
  have hCols := (dense_block_conflicts (denseUsedColours T start f) colours N hC).trans
    ((card_le_card hSub).trans (Compact.card_batchOldColours_le T hTree start f))
  simp only [denseStageLoss,sum_add_distrib]
  omega

theorem dense_total_shortfall (n N : ℕ) (demand plan : ℕ → ℕ) (δ : ℝ)
    (hSize : ∑ i ∈ range N, plan i ≤ n) :
    (∑ i ∈ range N, (denseStageShortfall n (demand i) (plan i) δ : ℝ)) ≤
      (∑ i ∈ range N, ((demand i - plan i : ℕ) : ℝ)) +
      N*((n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2) + (n : ℝ)*(n : ℝ)^(-δ) := by
  let cut := (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2
  let ε := (n : ℝ)^(-δ)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hCut : 0 ≤ cut := by unfold cut; positivity
  have hPoint (i : ℕ) :
      (denseStageShortfall n (demand i) (plan i) δ : ℝ) ≤
        ((demand i-plan i : ℕ) : ℝ)+cut+(plan i : ℝ)*ε := by
    rw [denseStageShortfall,Nat.cast_add,add_assoc]
    apply add_le_add le_rfl
    split_ifs with h
    · exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hε)).trans (le_add_of_nonneg_left hCut)
    · exact le_trans (not_le.mp h).le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hε))
  refine (sum_le_sum (fun i _ => hPoint i)).trans ?_
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hSize) hε)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Cost -/

section

/-! Conflict costs after the star positions have been assigned.
Only the small initial forest can consume sites in the subsequent blocks. -/

open Finset
open scoped Classical BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype I] [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

structure DenseStarFootprint (T : SimpleGraph V) [DecidableRel T.Adj] (S A : Finset V)
    (f g : V → ZMod n) (X Z : Finset (ZMod n)) : Prop where
  labels : A.image g ⊆ S.image f ∪ X
  colours : denseUsedColours T A g ⊆ denseUsedColours T S f ∪ Z

theorem dense_star_footprint (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) (f g : V → ZMod n) (hOld : ∀ v ∈ S, g v=f v)
    (parent : I → S) (filled : I → Finset V) (X Z : Finset (ZMod n))
    (hOnly : ∀ i v, v ∈ filled i → ∀ w, (w ∈ S ∨ ∃ j, w ∈ filled j) → T.Adj v w → w=(parent i).val)
    (hSites : ∀ i v, v ∈ filled i → g v ∈ X ∧ g v+f (parent i).val ∈ Z) :
    DenseStarFootprint T S (S ∪ univ.biUnion filled) f g X Z := by
  let A := S ∪ univ.biUnion filled
  have hA (v) (hv : v ∈ A) : v ∈ S ∨ ∃ i, v ∈ filled i := by simpa [A] using hv
  have hCol (v w) (hv : v ∈ A) (hn : v ∉ S) (hw : w ∈ A) (he : T.Adj v w) :
      g v+g w ∈ Z := by
    obtain ⟨i,hi⟩ := (hA v hv).resolve_left hn
    rw [hOnly i v hi w (hA w hw) he,hOld _ (parent i).property]
    exact (hSites i v hi).2
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rcases hA v hv with h | ⟨i,hi⟩
    · exact mem_union_left _ (mem_image.mpr ⟨v,h,(hOld v h).symm⟩)
    · exact mem_union_right _ (hSites i v hi).1
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨ha,hv,hw⟩ := (denseUsedEdges_mk T A v w).mp he
      rw [edgeSum_mk]
      by_cases h : v ∈ S
      · by_cases h' : w ∈ S
        · rw [hOld v h,hOld w h']
          exact mem_union_left _ (mem_image.mpr ⟨s(v,w),(denseUsedEdges_mk T S v w).mpr ⟨ha,h,h'⟩,rfl⟩)
        · rw [add_comm]
          exact mem_union_right _ (hCol w v hw h' hv ha.symm)
      · exact mem_union_right _ (hCol v w hv h hw ha)

variable {T : SimpleGraph V} [DecidableRel T.Adj] {S A : Finset V} {f g : V → ZMod n}
  {X Z : Finset (ZMod n)}

theorem denseUsedColours_card (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (S : Finset V) (f : V → ZMod n) : (denseUsedColours T S f).card ≤ S.card := by
  have hSub : denseUsedColours T S f ⊆ Compact.batchOldColours T S f := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨ha,hv,hw⟩ := (denseUsedEdges_mk T S v w).mp he
      exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,ha⟩,rfl⟩
  exact (card_le_card hSub).trans (Compact.card_batchOldColours_le T hT S f)

theorem DenseStarFootprint.loss (h : DenseStarFootprint T S A f g X Z) (hTree : T.IsAcyclic)
    (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ) (N : ℕ)
    (hX : ∀ i < N, Disjoint X (labels i)) (hZ : ∀ i < N, Disjoint Z (colours i))
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j)) :
    (∑ i ∈ range N, denseStageLoss T A g labels colours short i) ≤
      (∑ i ∈ range N, short i) + 2*S.card := by
  refine le_trans ?_ (dense_total_stage_loss T hTree S f labels colours short N hL hC)
  apply sum_le_sum
  intro i hi
  have hInter {U R M Y : Finset (ZMod n)} (hU : U ⊆ R ∪ M) (hd : Disjoint M Y) :
      (U ∩ Y).card ≤ (R ∩ Y).card := by
    apply card_le_card
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_union.mp (hU a)).resolve_right (fun he => disjoint_left.mp hd he b),b⟩
  exact Nat.add_le_add (Nat.add_le_add_left (hInter h.labels (hX i (mem_range.mp hi))) _)
    (hInter h.colours (hZ i (mem_range.mp hi)))

theorem DenseStarFootprint.held (h : DenseStarFootprint T S A f g X Z) (hTree : T.IsAcyclic)
    (draw : ZMod n → Fin 3) (c : ZMod n)
    (hX : ∀ x ∈ X, draw x ≠ 2) (hZ : ∀ x ∈ Z, draw x ≠ 2) :
    (denseHeldBan T A g draw c).card ≤ 2*S.card+1 := by
  have hSub : ((A.image g ∪ denseUsedColours T A g).filter (fun w => draw w=2)) ⊆
      S.image f ∪ denseUsedColours T S f := by
    intro w hw
    obtain ⟨hMem,hDraw⟩ := mem_filter.mp hw
    rcases mem_union.mp hMem with hL | hC
    · exact mem_union_left _ ((mem_union.mp (h.labels hL)).resolve_right (fun he => hX w he hDraw))
    · exact mem_union_right _ ((mem_union.mp (h.colours hC)).resolve_right (fun he => hZ w he hDraw))
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_le_card hSub).trans ?_) _)
  refine (card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add card_image_le (denseUsedColours_card T hTree S f)

end
end Lax902677Proofs.CompactDense

end
