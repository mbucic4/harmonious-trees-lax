import Lax902677Proofs.NeighborCount
import Lax902677Proofs.Core.DenseCorePaths
import Lax902677Proofs.Core.DensePathBounds
import Lax902677Proofs.Core.DensePathCounts
import Lax902677Proofs.Core.MissingVertex

/-! ## Dense Leaf Marks -/

section

/-! Choose exactly one pending leaf at each designated leaf parent. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
  [Fintype (skeletonVertices T)]

def neighbouringDenseParents (r : V) : Finset (skeletonVertices T) :=
  (denseLeafParents T).filter (fun v => T.Adj r v.val)

theorem choose_common_leaf_marks (held : skeletonVertices T) (m : ℕ) (hm : 1 < m)
    (hHeld : (T.induce (skeletonVertices T)).degree held ≤ 2)
    (hHub : ∃ r, 2*m ≤ (neighbouringDenseParents T r).card) :
    ∃ (r : skeletonVertices T) (marks : Finset (skeletonVertices T)), marks.card=m ∧
      marks ⊆ denseLeafParents T ∧ held ∉ marks ∧ r ∉ marks ∧ r ≠ held ∧ ∀ v ∈ marks, T.Adj r.val v.val := by
  obtain ⟨r,hr⟩ := hHub
  let available := neighbouringDenseParents T r
  have hSub : available.image Subtype.val ⊆ T.neighborFinset r := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (T.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2
  have hDegree := card_le_card hSub
  rw [card_image_of_injective _ Subtype.val_injective,T.card_neighborFinset_eq_degree] at hDegree
  have hCore : r ∈ skeletonVertices T := by
    intro h
    have hSmall := Set.ncard_le_one_iff_subsingleton.mpr h
    rw [neighbor_count T] at hSmall
    change 2*m ≤ available.card at hr
    omega
  have hEnough : m ≤ (available.erase held).card := by
    have h := pred_card_le_card_erase (s := available) (a := held)
    change 2*m ≤ available.card at hr
    omega
  have hNe : (⟨r,hCore⟩ : skeletonVertices T) ≠ held := by
    intro h
    let U := T.induce (skeletonVertices T)
    have hCover : available ⊆ U.neighborFinset held := by
      intro v hv
      apply (U.mem_neighborFinset _ _).mpr
      rw [← h]
      exact (mem_filter.mp hv).2
    have hCount := card_le_card hCover
    rw [U.card_neighborFinset_eq_degree] at hCount
    change 2*m ≤ available.card at hr
    change U.degree held ≤ 2 at hHeld
    omega
  obtain ⟨marks,hMarks,hSize⟩ := exists_subset_card_eq hEnough
  refine ⟨⟨r,hCore⟩,marks,hSize,fun v hv => (mem_filter.mp (mem_erase.mp (hMarks hv)).2).1,
    fun h => (mem_erase.mp (hMarks h)).1 rfl,?_,hNe,fun v hv => (mem_filter.mp (mem_erase.mp (hMarks hv)).2).2⟩
  intro h
  exact T.irrefl (mem_filter.mp (mem_erase.mp (hMarks h)).2).2

theorem choose_dispersed_leaf_marks (held : skeletonVertices T) (m common : ℕ)
    (hSize : m+2 ≤ (denseLeafParents T).card)
    (hNoHub : ∀ r, (neighbouringDenseParents T r).card < 2*common) :
    ∃ (r : skeletonVertices T) (marks : Finset (skeletonVertices T)), marks.card=m ∧
      marks ⊆ denseLeafParents T ∧ held ∉ marks ∧ r ∉ marks ∧ r ≠ held ∧
      ∀ u, (marks.filter (fun v => T.Adj u v.val)).card < 2*common := by
  let available := (denseLeafParents T).erase held
  have hEnough : m+1 ≤ available.card := by
    have h := pred_card_le_card_erase (s := denseLeafParents T) (a := held)
    change (denseLeafParents T).card-1 ≤ available.card at h
    omega
  obtain ⟨marks,hMarks,hM⟩ := exists_subset_card_eq (show m ≤ available.card by omega)
  obtain ⟨r,hr,hNot⟩ := exists_mem_notMem_of_card_lt_card (show marks.card<available.card by omega)
  have hSub : marks ⊆ denseLeafParents T := fun v hv => (mem_erase.mp (hMarks hv)).2
  refine ⟨r,marks,hM,hSub,fun h => (mem_erase.mp (hMarks h)).1 rfl,hNot,(mem_erase.mp hr).1,fun u => ?_⟩
  exact (card_le_card (filter_subset_filter _ hSub)).trans_lt (hNoHub u)

theorem choose_distinct_pending_leaves (marks : Finset (skeletonVertices T)) (hMarks : marks ⊆ denseLeafParents T) :
    ∃ (pending : Finset V) (leaf : marks ≃ pending) (parent : pending → ↑(pendingᶜ : Finset V)),
      pending.card=marks.card ∧ Function.Injective parent ∧
      (∀ w : pending, IsLeafAt T w.val (parent w).val) ∧
      ∀ v : marks, (parent (leaf v)).val=v.val.val := by
  have hChoose (v : marks) : ∃ w, IsLeafAt T w v.val.val := (mem_filter.mp (hMarks v.property)).2
  let w (v : marks) := (hChoose v).choose
  have hW (v : marks) : IsLeafAt T (w v) v.val.val := (hChoose v).choose_spec
  have hInj : Function.Injective w := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    exact ((hW a).2 b.val.val (he.symm ▸ (hW b).1)).symm
  let pending := univ.image w
  let leaf : marks ≃ pending := Equiv.ofBijective
    (fun v => ⟨w v,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h => hInj (congrArg Subtype.val h),fun ⟨_,hv⟩ => by
      obtain ⟨v,_,e⟩ := mem_image.mp hv
      exact ⟨v,Subtype.ext e⟩⟩
  have hCore (v : skeletonVertices T) : v.val ∉ pending := by
    intro h
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    exact leaf_outside_skeleton (hW u) (hu.symm ▸ v.property)
  let parent (x : pending) : ↑(pendingᶜ : Finset V) :=
    ⟨(leaf.symm x).val.val,mem_compl.mpr (hCore (leaf.symm x).val)⟩
  refine ⟨pending,leaf,parent,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hInj,card_univ,Fintype.card_coe]
  · intro x y h
    have he : (leaf.symm x).val.val=(leaf.symm y).val.val := congrArg (fun v : ↑(pendingᶜ : Finset V) => v.val) h
    exact leaf.symm.injective (Subtype.ext (Subtype.ext he))
  · intro x
    have h := hW (leaf.symm x)
    have he : w (leaf.symm x)=x.val := congrArg Subtype.val (leaf.apply_symm_apply x)
    rw [he] at h
    exact h
  · intro v
    change (leaf.symm (leaf v)).val.val=v.val.val
    rw [leaf.symm_apply_apply]

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Dispatch -/

section

/-! Pass the initial placement and the stage supply to the held-vertex and leaf completion lemmas. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r v : V} {m n k K : ℕ} [NeZero n] {b p : ℝ} {c : Bool} {draw : ZMod n → Fin 3} {old : V → ZMod n}

structure LeafFrame (T : SimpleGraph V) [DecidableRel T.Adj] (r v : V) (m : ℕ) where
  pending : Finset V
  parent : pending → ↑(pendingᶜ : Finset V)
  inj : Function.Injective parent
  leaf : ∀ w : pending, IsLeafAt T w.val (parent w).val
  size : pending.card = m
  leaves : Finset V
  region : Finset V
  root : r ∈ region
  held : v ∉ region
  pendant : ∀ w ∈ leaves, IsLeafAt T w v
  apart : Disjoint leaves (insert v region)
  cover : leaves ∪ insert v region = pendingᶜ
  earlier : (region ∩ T.neighborFinset v).card ≤ 2
  degree : 2 ≤ T.degree v
  neighbours : leaves.card ≤ T.degree v
  contains : ∀ w : pending, (parent w).val ∈ region ∧ (parent w).val ≠ r
  closed : ∀ {M} (L : TreeLayers T r M), T.neighborFinset v ⊆ L.core →
    ∀ x ∈ region, x ∉ L.core → ∀ u, L.parent x = some u → u ∈ region

namespace LeafFrame

variable (G : LeafFrame T r v m)

def marks := denseLeafMarks G.pending G.parent

theorem mark_size : G.marks.card = m := by
  unfold marks denseLeafMarks
  have hi : Function.Injective (fun x : G.pending => (G.parent x).val) := Subtype.val_injective.comp G.inj
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,G.size]

theorem mark_sub : G.marks ⊆ G.region := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  exact (G.contains w).1

omit [NeZero n] in
theorem space (hN : Fintype.card V = n) : G.region.card + G.marks.card ≤ n := by
  have hs : G.region ⊆ (G.pendingᶜ : Finset V) := by rw [← G.cover]; exact (subset_insert _ _).trans subset_union_right
  have h := card_le_card hs
  rw [card_compl,hN,G.size] at h
  have h' := card_le_univ G.pending
  rw [G.size,hN] at h'
  rw [G.mark_size]
  omega

set_option maxHeartbeats 850000 in
theorem dispatch (hT : T.IsTree) (hN : Fintype.card V = n) (L : TreeLayers T r (denseM n b))
    (hForce : T.neighborFinset v ⊆ L.core) (hC : L.core.card ≤ denseSlack n b)
    (W : LeafStart L G.region G.marks b c draw old)
    (hb : StageBounds n b) (hk : denseM n b ≤ k) (hk' : (k:ℝ) ≤ (n:ℝ)^(1-50*(100*b)))
    (hMarks : c = false → ∀ u, (G.marks.filter (T.Adj u)).card ≤ k)
    (hDeg : T.degree v ≤ K) (hK : K ≤ denseSlack n b) (hPos : 0 < denseSlack n b)
    (hDraw : HeldLeafSuccess (K := K) p draw)
    (hRoom : (((150*denseSlack n b)*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-m| ≤ (n : ℝ)^(3/5 : ℝ))
    (hE : (n : ℝ)^(3/5 : ℝ) ≤ denseSlack n b)
    (hSmall : 2*((150*denseSlack n b : ℕ) : ℝ)+(n : ℝ)^(3/5 : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  obtain ⟨A⟩ := (W.F.timeline (G.closed L hForce)).supply W.P.pools hb rfl hk hk' hMarks
  have hA (i) := abs_le.mp ((hSize i).trans hE)
  have hLow : G.marks.card ≤ (leafModel draw 0).card + denseSlack n b := by
    rw [G.mark_size]
    exact_mod_cast (show (m:ℝ) ≤ ((leafModel draw 0).card:ℝ) + denseSlack n b by linarith [(hA 0).1])
  have hHigh (i) : (leafModel draw i).card ≤ G.marks.card + denseSlack n b := by
    rw [G.mark_size]
    exact_mod_cast (show ((leafModel draw i).card:ℝ) ≤ (m:ℝ) + denseSlack n b by linarith [(hA i).2])
  have hCost := A.missed.trans (W.cost_bound G.mark_sub (G.space hN) hC hLow hHigh)
  have hBudget := W.budget _ _ hCost hC (G.neighbours.trans (hDeg.trans hK)) hPos
  refine rainbow_of_dense_leaf_stages T hT hN G.pending G.parent G.inj G.leaf v G.leaves
    W.F.before W.F.batch (2*denseM n b) ?_ G.pendant ?_ ?_ ?_ G.degree (by omega)
    W.label ?_ r ?_ W.zero ?_ draw hDraw _ hRoom b _ hExact ?_ hSmall A.X A.Y A.short
    (fun i _ => W.F.before_next i) A.stage (fun i hi x hx => W.P.rows _ x (A.labels i hi hx))
    (fun i hi x hx => W.P.cols x (A.colours i hi hx)) A.separateX A.separateY ?_
    (L.small G.region) old (W.R ∪ leafExtra c draw) (W.Z ∪ leafExtra c draw) ?_
    (fun i hi => (W.P.avoidRows _).mono_right (A.labels i hi))
    (fun i hi => W.P.avoidCols.mono_right (A.colours i hi)) W.P.oldRows W.P.oldCols ?_
  · rw [W.F.before_last]; exact G.held
  · rw [W.F.before_last]; exact G.apart
  · rw [W.F.before_last]; exact G.cover
  · rw [W.F.before_last]; exact G.earlier
  · rw [W.F.before_zero]; exact W.partialRows
  · rw [W.F.before_zero]; exact W.F.root_mem G.root
  · rw [W.F.before_last]; exact G.contains
  · rw [G.size]; exact hSize
  · intro i hi w hw hm x hx
    have ht := (W.F.batch_tag (i := ⟨i,hi⟩) hw).mpr hm
    have hx' := A.labels i hi hx
    rw [ht] at hx'
    exact W.P.hit x hx'
  · rw [W.F.before_zero]; exact W.footprint
  · rw [W.F.before_zero]; exact hBudget

end LeafFrame

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Geometry -/

section

/-! Realise a prescribed set of leaf parents, keeping the held vertex for the final correction. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  [Fintype (skeletonVertices T)] {m : ℕ}

set_option maxHeartbeats 900000 in
theorem choose_leaf_frame (hTree : T.IsTree) (r v : skeletonVertices T)
    (hDegree : (T.induce (skeletonVertices T)).degree v ≤ 2)
    (marks : Finset (skeletonVertices T)) (hSub : marks ⊆ denseLeafParents T) (hSize : marks.card = m)
    (hv : v ∉ marks) (hr : r ∉ marks) (hne : r ≠ v) :
    ∃ G : LeafFrame T r.val v.val m, G.marks = marks.image Subtype.val := by
  obtain ⟨pending,leaf,parent,hCount,hInj,hPend,hMap⟩ := choose_distinct_pending_leaves T marks hSub
  let leaves := directLeavesFinset T v.val
  let region := pendingᶜ \ insert v.val leaves
  have hHeld (w) (hw : w ∈ leaves) : IsLeafAt T w v.val := mem_directLeavesFinset.mp hw
  have hParent (w : pending) : (parent w).val = (leaf.symm w).val.val := by
    simpa using hMap (leaf.symm w)
  have hFree (x : skeletonVertices T) : x.val ∈ (pendingᶜ : Finset V) :=
    mem_compl.mpr (fun h => leaf_outside_skeleton (hPend ⟨x.val,h⟩) x.property)
  have hAvailable (x : skeletonVertices T) (hx : x ≠ v) : x.val ∈ region := by
    refine mem_sdiff.mpr ⟨hFree x,fun h => ?_⟩
    rcases mem_insert.mp h with h|h
    · exact hx (Subtype.ext h)
    · exact leaf_outside_skeleton (hHeld _ h) x.property
  have hApart : leaves ⊆ (pendingᶜ : Finset V) := by
    intro x hx
    apply mem_compl.mpr
    intro h
    let w : pending := ⟨x,h⟩
    have he := (hPend w).2 v.val (hHeld x hx).1
    rw [hParent] at he
    exact hv ((show v = (leaf.symm w).val from Subtype.ext he).symm ▸ (leaf.symm w).property)
  have hearlier : (region ∩ T.neighborFinset v.val).card ≤ 2 := by
    let U := T.induce (skeletonVertices T)
    have hIncl : region ∩ T.neighborFinset v.val ⊆ (U.neighborFinset v).image Subtype.val := by
      intro x hx
      obtain ⟨hReg,hAdj⟩ := mem_inter.mp hx
      have ha := (T.mem_neighborFinset _ _).mp hAdj
      have hc : x ∈ skeletonVertices T := by
        by_contra hn
        have hh : (T.neighborSet x).Subsingleton := Classical.byContradiction hn
        apply (mem_sdiff.mp hReg).2
        exact mem_insert_of_mem (mem_directLeavesFinset.mpr ⟨ha.symm,fun y hy => hh hy ha.symm⟩)
      exact mem_image.mpr ⟨⟨x,hc⟩,(U.mem_neighborFinset _ _).mpr ha,rfl⟩
    refine (card_le_card hIncl).trans (card_image_le.trans ?_)
    rw [U.card_neighborFinset_eq_degree]
    exact hDegree
  have hFrame : ∃ G : LeafFrame T r.val v.val m, G.marks = denseLeafMarks pending parent := by
    refine ⟨⟨pending,parent,hInj,hPend,hCount.trans hSize,leaves,region,hAvailable _ hne,
      fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _),hHeld,?_,?_,hearlier,?_,?_,?_,?_⟩,rfl⟩
    · apply disjoint_left.mpr
      intro x hx h
      rcases mem_insert.mp h with h|h
      · exact (hHeld x hx).1.ne h
      · exact (mem_sdiff.mp h).2 (mem_insert_of_mem hx)
    · apply Subset.antisymm
      · exact union_subset hApart (insert_subset (hFree v) sdiff_subset)
      intro x hx
      by_cases h : x ∈ insert v.val leaves
      · rcases mem_insert.mp h with h|h
        · exact mem_union_right _ (mem_insert.mpr (.inl h))
        · exact mem_union_left _ h
      exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hx,h⟩))
    · by_contra! h
      apply v.property
      rw [← Set.ncard_le_one_iff_subsingleton,neighbor_count T]
      omega
    · rw [← T.card_neighborFinset_eq_degree]
      exact card_le_card (fun x hx => (T.mem_neighborFinset _ _).mpr (hHeld x hx).1.symm)
    · intro w
      rw [hParent]
      exact ⟨hAvailable _ (fun e => hv (e ▸ (leaf.symm w).property)),
        fun e => hr ((show (leaf.symm w).val = r from Subtype.ext e) ▸ (leaf.symm w).property)⟩
    · intro M L hCore x _ hx u hu
      have hu' := L.parent_not_leaf r.property hu
      refine hAvailable ⟨u,hu'⟩ ?_
      intro he
      have he' : u = v.val := congrArg Subtype.val he
      exact hx (hCore ((T.mem_neighborFinset _ _).mpr (he' ▸ (L.adjacent _ _ hu).symm)))
  obtain ⟨G,hG⟩ := hFrame
  refine ⟨G, hG.trans ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,(leaf.symm w).property,(hParent w).symm⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨leaf ⟨w,hw⟩,mem_univ _,hMap ⟨w,hw⟩⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Scenario -/

section

/-! A single sample and one sequence of matchings complete the dense leaf case for either choice of exponent. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

open Filter

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem eventually_leaf_frame_rainbow {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree → (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      ∀ (r v : Fin n) (G : LeafFrame T r v (denseFinalSize n b)) (c : Bool) (k : ℕ),
        T.degree v ≤ heldLeafSlopeLimit n b → (k:ℝ) ≤ (n:ℝ)^(1-50*(100*b)) →
        (c = true → ∀ x ∈ G.marks, T.Adj r x) →
        (c = false → ∀ u, (G.marks.filter (T.Adj u)).card ≤ k) →
        ∃ label : Fin n → ZMod n, IsRainbowBijection T label := by
  have hb := ha.trans hab
  filter_upwards [eventually_denseBounds ha hab hb',eventually_dense_leaf_joint_sample hb hb',
    eventually_dense_held_leaf_scale hb hb'] with n hBounds hSample hHeld
  intro inst T dT fT hT hI r v G c k hv hk hCommon hMarks
  have H : DenseBounds n a b := hBounds
  have hN := Fintype.card_fin n
  obtain ⟨L,hForce,hC⟩ := H.layers hT hN r (T.neighborFinset v)
    (by rw [T.card_neighborFinset_eq_degree]; omega)
  obtain ⟨f,hPart,h0,hLow⟩ := L.label_start (n := n) G.region G.root
    ((Nat.mul_le_mul_left 2 hC).trans H.tiny)
  obtain ⟨F⟩ := L.field G.region G.marks G.root
  obtain ⟨P⟩ := F.exists_schedule ⟨r,mem_insert_self _ _⟩ hN f hLow
  have hSpace := H.quota_space hT hN hI L G.region G.marks F
  let p := (denseFinalSize n b:ℝ)/n
  let rate := ((∑ j, F.quota j : ℕ):ℝ)/n
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hR : rate + 2*p + (if c then 2*p else p) ≤ 1 := by
    change rate + 5*p ≤ 1 at hSpace
    split <;> linarith
  obtain ⟨draw,coins,_,hExact,hSize,hDraw,hStar,hFourier⟩ :=
    hSample c P.π univ P.blocks F.quota rate (by dsimp only [rate]; positivity)
      hR (H.active_count hT hN L G.region) P.total.le (fun i _ => P.quota i)
  obtain ⟨U⟩ := F.sampled (b := b) hT.isAcyclic f hPart P _ _ draw coins hStar
  have hSize' : G.marks.card ≤ (leafModel draw 0).card + denseSlack n b := by
    rw [G.mark_size]
    have h := (abs_le.mp ((hSize 0).trans H.window)).1
    exact_mod_cast (show (denseFinalSize n b:ℝ) ≤ ((leafModel draw 0).card:ℝ) + denseSlack n b by linarith)
  obtain ⟨W⟩ := make_leaf_start (draw := draw) (c := c) hT.isAcyclic G.root G.mark_sub
    hC h0 hCommon hSize' (fun x hx => (hFourier x hx).le) U
  have hK : ((max (denseM n b) k:ℕ):ℝ) ≤ (n:ℝ)^(1-50*(100*b)) := by
    rw [Nat.cast_max]
    exact max_le H.stage.low hk
  have hBudget : ((150*denseSlack n b:ℕ):ℝ) ≤ (n:ℝ)^(1-20*b) := by
    push_cast
    linarith [H.repairs,Nat.cast_nonneg (α := ℝ) (denseSlack n b)]
  have hRoom := (hHeld p H.prob.1 H.prob.2).2 _ hBudget
  exact G.dispatch hT hN L hForce hC W H.stage (le_max_left _ _) hK
    (fun hc u => (hMarks hc u).trans (le_max_right _ _)) hv H.slope H.positive
    hDraw hRoom hExact hSize H.window (by
      push_cast
      linarith [H.close,H.window,Nat.cast_nonneg (α := ℝ) (denseSlack n b)])

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Branch -/

section

/-! Every sufficiently large dense tree with many distinct leaf parents has a rainbow bijection. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

open Filter

set_option maxHeartbeats 350000 in
theorem eventually_dense_leaf_combine {a b₀ b₁ : ℝ}
    (ha : 0 < a) (hb₀ : a < b₀) (hb₁ : 2*a < b₁)
    (hb₄ : b₀ ≤ 1/10000) (hb₃ : b₁ ≤ 1/10000)
    (hBetween : ∀ᶠ n : ℕ in atTop, 2*(denseFinalSize n b₀:ℝ) ≤ (n:ℝ)^(1-50*(100*b₁))) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree →
      (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      (n:ℝ)^(1-2*a) ≤ ((denseLeafParents T).card:ℝ) →
      ∃ label : Fin n → ZMod n, IsRainbowBijection T label := by
  have hb₂ : a < b₁ := by linarith
  filter_upwards [eventually_denseBounds ha hb₀ hb₄,eventually_denseBounds ha hb₂ hb₃,
    eventually_leaf_frame_rainbow ha hb₀ hb₄,eventually_leaf_frame_rainbow ha hb₂ hb₃,
    eventually_leaf_reserve_room ha hb₁ hb₃,hBetween]
    with n hBounds₀ hBounds₁ hCommon hDispersed hRoom hMark
  intro inst T dT fT hT hI hP
  have H₀ : DenseBounds n a b₀ := hBounds₀
  have H₁ : DenseBounds n a b₁ := hBounds₁
  by_cases hh : ∃ u, 2*denseFinalSize n b₀ ≤ (neighbouringDenseParents T u).card
  · obtain ⟨v,hv,hDeg⟩ := H₀.held_vertex hT (Fintype.card_fin n) hI
    have hm : 1 < denseFinalSize n b₀ := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 1 < 100)
      (Nat.le_mul_of_pos_right 100 H₀.positive)) H₀.final
    obtain ⟨r,marks,hSize,hSub,hv',hr,hne,hAdj⟩ := choose_common_leaf_marks T v _ hm hv hh
    obtain ⟨G,hG⟩ := choose_leaf_frame hT r v hv marks hSub hSize hv' hr hne
    refine hCommon T hT hI r.val v.val G true 0 hDeg (by rw [Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _) ?_ (fun he => Bool.noConfusion he)
    intro _ x hx
    rw [hG] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hAdj _ hy
  · obtain ⟨v,hv,hDeg⟩ := H₁.held_vertex hT (Fintype.card_fin n) hI
    obtain ⟨r,marks,hSize,hSub,hv',hr,hne,hAdj⟩ :=
      choose_dispersed_leaf_marks T v (denseFinalSize n b₁) (denseFinalSize n b₀)
        (hRoom _ hP) (fun u => lt_of_not_ge (fun h => hh ⟨u,h⟩))
    obtain ⟨G,hG⟩ := choose_leaf_frame hT r v hv marks hSub hSize hv' hr hne
    refine hDispersed T hT hI r.val v.val G false (2*denseFinalSize n b₀) hDeg
      (by push_cast; exact hMark) (fun he => Bool.noConfusion he) ?_
    intro _ u
    rw [hG]
    have hSub' : ((marks.image Subtype.val).filter (T.Adj u)) ⊆
        (marks.filter (fun v => T.Adj u v.val)).image Subtype.val := by
      intro x hx
      obtain ⟨hx,hA⟩ := mem_filter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hy,hA⟩,rfl⟩
    exact (card_le_card hSub').trans (card_image_le.trans (hAdj u).le)

end

end Lax902677Proofs.CompactDense

end
