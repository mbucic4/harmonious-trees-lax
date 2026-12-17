import Lax902677Proofs.Core.DensePathBounds
import Lax902677Proofs.Core.DenseStagePlan

/-! ## Dense Eligible Stage -/

section

/-! It suffices to bound the number of eligible children of one parent, even at a high-degree vertex. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n s r : ℕ} [NeZero n] {b : ℝ}

theorem eligible_multiplicity (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V) (parent : Fin s → S)
    (hAdj : ∀ i, T.Adj (batch i) (parent i).val)
    (eligible : Finset V) (hIn : ∀ i, batch i ∈ eligible)
    (hDegree : ∀ i, (eligible.filter (T.Adj (parent i).val)).card ≤ r) (x : ZMod n) :
    multiplicity (fun i => f (parent i)) x ≤ r := by
  let A := univ.filter (fun i => f (parent i) = x)
  change A.card ≤ r
  rcases A.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  have hSub : A.image batch ⊆ eligible.filter (T.Adj (parent i).val) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have he : (parent j).val = (parent i).val := hPart.1 (parent j).property (parent i).property
      ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)
    rw [← he]
    exact mem_filter.mpr ⟨hIn _,(hAdj j).symm⟩
  rw [← card_image_of_injective _ batch.injective]
  exact (card_le_card hSub).trans (hDegree i)

structure BatchGeometry (T : SimpleGraph V) [DecidableRel T.Adj]
    (S R eligible : Finset V) (r : ℕ) : Prop where
  fresh : Disjoint R S
  independent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w
  earlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2
  subset : eligible ⊆ R
  single : ∀ v ∈ eligible, ∃ u : S, T.Adj v u.val ∧
    (∀ w ∈ S, T.Adj v w → w = u.val) ∧ (eligible.filter (T.Adj u.val)).card ≤ r

set_option maxHeartbeats 500000 in
theorem BatchGeometry.stage {T : SimpleGraph V} [DecidableRel T.Adj]
    {S R eligible : Finset V} (g : BatchGeometry T S R eligible r)
    (h : StageBounds n b) (labels colours : Finset (ZMod n))
    (hs : s ≤ eligible.card) (hL : labels.card = s) (hC : colours.card = s)
    (hr : 1 ≤ r) (hR : (r : ℝ) ≤ (n : ℝ)^(1-50*(100*b)))
    (hFL : FourierBound labels ((n:ℝ)^(1/2+100*b))) (hFC : FourierBound colours ((n:ℝ)^(1/2+100*b))) :
    DenseLeafStage T S R labels colours (denseStageShortfall n R.card s (100*b)) := by
  obtain ⟨hFresh,hInd,hEarlier,hSub,hEligible⟩ := g
  refine ⟨hFresh,hInd,hEarlier,fun f hPart => ?_⟩
  obtain ⟨A,hA,hCard⟩ := exists_subset_card_eq hs
  let e : Fin s ≃ A := Fintype.equivOfCardEq (by simp [hCard])
  let batch : Fin s ↪ V := e.toEmbedding.trans (Function.Embedding.subtype fun v => v ∈ A)
  have hIn (i) : batch i ∈ eligible := hA (e i).property
  choose parent hParent hOnly hDegree using (fun i => hEligible _ (hIn i))
  let shifts (i) := f (parent i)
  have hMult := eligible_multiplicity T S f hPart batch parent hParent eligible hIn hDegree
  by_cases hSize : (n : ℝ)/(denseDegreeCutoff n (100*b) : ℝ)^2 ≤ s
  · obtain ⟨P,hMatch,hMiss⟩ := h.matchPairs shifts labels colours hL hC hSize hr hR hMult hFL hFC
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

/-! ## Dense Stage Supply -/

section

/-! A simultaneous choice of all blocks for an ordered list of batches. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n N r : ℕ} [NeZero n] {b : ℝ}
  {T : SimpleGraph V} [DecidableRel T.Adj]

structure StageSupply (T : SimpleGraph V) [DecidableRel T.Adj] (P : StagePools n b)
    (S R : ℕ → Finset V) (tag : Fin N → Bool) (cost : ℕ) where
  X : ℕ → Finset (ZMod n)
  Y : ℕ → Finset (ZMod n)
  short : ℕ → ℕ
  stage : ∀ i < N, DenseLeafStage T (S i) (R i) (X i) (Y i) (short i)
  labels : ∀ i (hi : i < N), X i ⊆ P.labels (tag ⟨i,hi⟩)
  colours : ∀ i < N, Y i ⊆ P.incoming
  separateX : ∀ i j, i < j → j < N → Disjoint (X i) (X j)
  separateY : ∀ i j, i < j → j < N → Disjoint (Y i) (Y j)
  missed : (∑ i ∈ range N, short i) ≤ cost

set_option maxHeartbeats 700000 in
theorem StageBounds.supply (h : StageBounds n b) (P : StagePools n b)
    (S R : ℕ → Finset V) (tag : Fin N → Bool) (eligible : Fin N → Finset V)
    (hN : N ≤ 2*denseM n b) (hr : 1 ≤ r) (hR : (r : ℝ) ≤ (n : ℝ)^(1-50*(100*b)))
    (hGeom : ∀ i : Fin N, BatchGeometry T (S i) (R i) (eligible i) r) :
    let d := fun i => (eligible i).card
    Nonempty (StageSupply T P S R tag (((∑ i : Fin N, (R i).card) - (∑ i, d i)) +
      P.deficit tag d + 2*denseSlack n b)) := by
  intro d
  let count (i : Fin N) := (R i).card
  obtain ⟨A⟩ := P.blocks tag d h.parts (by rw [Fintype.card_fin]; exact hN.trans (Nat.mul_le_mul_left 2 h.small))
  have hStage (i : Fin N) : DenseLeafStage T (S i) (R i) (A.X i) (A.Y i) (A.loss count i) :=
    (hGeom i).stage h _ _ (A.le i) (A.labelCard i) (A.colourCard i) hr hR (A.labelFreq i) (A.colourFreq i)
  refine ⟨⟨slot A.X,slot A.Y,slot (A.loss count),?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi
    simpa only [slot,dif_pos hi] using hStage ⟨i,hi⟩
  · intro i hi
    simpa only [slot,dif_pos hi] using A.labelSub ⟨i,hi⟩
  · intro i hi
    simpa only [slot,dif_pos hi] using A.colourSub ⟨i,hi⟩
  · intro i j hij hj
    have hi := hij.trans hj
    simp only [slot,dif_pos hi,dif_pos hj]
    exact A.labelDisjoint _ _ (fun he => hij.ne (congrArg Fin.val he))
  · intro i j hij hj
    have hi := hij.trans hj
    simp only [slot,dif_pos hi,dif_pos hj]
    exact A.colourDisjoint _ _ (fun he => hij.ne (congrArg Fin.val he))
  · rw [sum_slot]
    exact A.total h hN count (fun i => card_le_card (hGeom i).subset)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Front -/

section

/-! The vertices left after the star assignments and the subset eligible for matching. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}

structure Front (L : TreeLayers T r M) (region marks : Finset V) (common : Bool) where
  stars : Finset V
  placed : Finset V
  stars_sub : stars ⊆ L.stars region marks
  placed_sub : placed ⊆ L.common region marks
  only : common = false → placed = ∅
  adjacent : common = true → ∀ v ∈ marks, T.Adj r v

namespace Front

variable (F : Front L region marks common)

def start := L.small region ∪ F.stars ∪ F.placed
def waiting := region \ F.start
def eligible := F.waiting \ (L.exceptional ∪ L.stars region marks ∪ (if common then marks else ∅))

theorem base : L.small region ⊆ F.start := subset_union_left.trans subset_union_left

theorem start_sub : F.start ⊆ region :=
  union_subset (union_subset inter_subset_left (F.stars_sub.trans (L.stars_sub region marks)))
    (fun _ h => (mem_filter.mp (F.placed_sub h)).2.1)

theorem root_mem (hr : r ∈ region) : r ∈ F.start := F.base (L.small_mem _ hr)

theorem placed_marks : F.placed ⊆ marks := fun _ h => (mem_filter.mp (F.placed_sub h)).1

theorem placed_outside : Disjoint F.placed L.core :=
  disjoint_left.mpr fun _ h => (mem_filter.mp (F.placed_sub h)).2.2.1

theorem stars_unmarked : Disjoint F.stars marks :=
  Disjoint.mono_left F.stars_sub (L.stars_unmarked region marks)

theorem stars_outside : Disjoint F.stars L.core :=
  Disjoint.mono_left F.stars_sub (L.stars_outside region marks)

theorem level {v} (hv : v ∈ F.start) : L.level v ≤ 1 := by
  rcases mem_union.mp hv with h|h
  · rcases mem_union.mp h with h|h
    · exact ((L.zero v).mpr (mem_inter.mp h).2).le.trans (by decide)
    · exact (L.stars_level region marks (F.stars_sub h)).le
  · by_cases he : common = false
    · simp [F.only he] at h
    · have he : common = true := Bool.eq_true_of_not_eq_false he
      exact (L.common_parent region marks (F.adjacent he) (F.placed_sub h)).2.le

theorem waiting_outside {v} (hv : v ∈ F.waiting) : v ∉ L.core := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
  exact fun h => hb (F.base (mem_inter.mpr ⟨ha,h⟩))

theorem waiting_pos {v} (hv : v ∈ F.waiting) : 1 ≤ L.level v :=
  Nat.pos_of_ne_zero (fun h => F.waiting_outside hv ((L.zero v).mp h))

theorem waiting_card : F.waiting.card + F.start.card = region.card :=
  card_sdiff_add_card_eq_card F.start_sub

theorem start_card :
    F.start.card = (L.small region).card + F.stars.card + F.placed.card := by
  have hD : Disjoint (L.small region) F.stars :=
    Disjoint.mono_left inter_subset_right F.stars_outside.symm
  have hE : Disjoint (L.small region ∪ F.stars) F.placed := disjoint_union_left.mpr
    ⟨Disjoint.mono_left inter_subset_right F.placed_outside.symm,Disjoint.mono_right F.placed_marks F.stars_unmarked⟩
  rw [start,card_union_of_disjoint hE,card_union_of_disjoint hD]

theorem waiting_unmarked (hm : marks ⊆ region) :
    (F.waiting \ marks).card + marks.card + F.stars.card ≤ region.card := by
  have hSub : (F.waiting \ marks) ∪ marks ∪ F.stars ⊆ region :=
    union_subset (union_subset (sdiff_subset.trans sdiff_subset) hm) (F.stars_sub.trans (L.stars_sub _ _))
  have hD : Disjoint (F.waiting \ marks) F.stars := by
    apply disjoint_left.mpr
    intro v hv hs
    exact (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_union_left _ (mem_union_right _ hs))
  have h := card_le_card hSub
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨hD,F.stars_unmarked.symm⟩),
    card_union_of_disjoint sdiff_disjoint] at h

theorem missed :
    F.waiting.card - F.eligible.card ≤ L.core.card +
      ((L.stars region marks).card - F.stars.card) +
      (if common then marks.card - F.placed.card else 0) := by
  let bad := L.exceptional ∪ (L.stars region marks \ F.stars) ∪
    (if common then marks \ F.placed else ∅)
  have hs : F.waiting ⊆ F.eligible ∪ bad := by
    intro v hv
    have hn := (mem_sdiff.mp hv).2
    have h₁ : v ∉ F.stars := fun h => hn (mem_union_left _ (mem_union_right _ h))
    have h₂ : v ∉ F.placed := fun h => hn (mem_union_right _ h)
    unfold eligible bad
    rcases Bool.eq_false_or_eq_true common with he|he <;> simp only [he,↓reduceIte,mem_union,mem_sdiff,notMem_empty,
      Bool.false_eq_true,h₁,h₂,hv] <;> tauto
  have hBad : bad.card ≤ L.core.card + ((L.stars region marks).card - F.stars.card) +
      (if common then marks.card - F.placed.card else 0) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · apply (card_union_le _ _).trans
      rw [card_sdiff_of_subset F.stars_sub]
      exact Nat.add_le_add_right L.exceptional_card _
    · split <;> simp [card_sdiff_of_subset F.placed_marks]
  have := (card_le_card hs).trans (card_union_le _ _)
  omega

end Front

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Time -/

section

/-! Each level has one slot for ordinary vertices and one for marks. The grouping counts are exact. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}

def markTag (i : Fin (2*M)) := decide (i.val%2=1)

namespace TreeLayers

variable (L : TreeLayers T r M) (marks : Finset V)

def time (v : V) := 2*L.level v + if v ∈ marks then 1 else 0

theorem time_lt (v) : L.time marks v < 2*M := by
  have := L.bound v
  unfold time
  split <;> omega

def index (v : V) : Fin (2*M) := ⟨L.time marks v,L.time_lt marks v⟩

theorem tag (v) : markTag (L.index marks v) = true ↔ v ∈ marks := by
  rw [markTag,decide_eq_true_iff]
  by_cases hv : v ∈ marks <;> simp [index,time,hv] <;> omega

theorem time_strict {u v} (h : L.level u < L.level v) : L.time marks u < L.time marks v := by
  unfold time
  split_ifs <;> omega

theorem time_same {u v} (h : L.time marks u = L.time marks v) : L.level u = L.level v := by
  rcases lt_trichotomy (L.level u) (L.level v) with h'|h'|h'
  · exact ((L.time_strict marks h').ne h).elim
  · exact h'
  · exact ((L.time_strict marks h').ne h.symm).elim

end TreeLayers

namespace Front

variable (F : Front L region marks common)

def batch (i : ℕ) := F.waiting.filter (fun v => L.time marks v = i)
def group (i : Fin (2*M)) := F.eligible.filter (fun v => L.index marks v = i)
def demand (i : Fin (2*M)) := (F.group i).card

theorem group_sub (i) : F.group i ⊆ F.batch i := by
  intro v hv
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,congrArg Fin.val hb⟩

theorem demand_sum : ∑ i, F.demand i = F.eligible.card := by
  simpa [demand,group] using sum_card_fiberwise_eq_card_filter F.eligible univ (L.index marks)

theorem batch_sum : ∑ i : Fin (2*M), (F.batch i).card = F.waiting.card := by
  have he (i : Fin (2*M)) :
      F.batch i = F.waiting.filter (fun v => L.index marks v = i) := by
    ext v
    simp only [batch,mem_filter,Fin.ext_iff,TreeLayers.index]
  simp_rw [he]
  simpa using sum_card_fiberwise_eq_card_filter F.waiting univ (L.index marks)

theorem tag_sum (a : Bool) : (∑ i, taggedDemand markTag F.demand a i) =
    (F.eligible.filter (fun v => markTag (L.index marks v) = a)).card := by
  let S := univ.filter (fun i : Fin (2*M) => markTag i = a)
  rw [show (∑ i, taggedDemand markTag F.demand a i) = ∑ i ∈ S, F.demand i by
    simp only [S,sum_filter,taggedDemand]]
  unfold demand group
  rw [sum_card_fiberwise_eq_card_filter]
  simp [S]

theorem marked_demand : (∑ i, taggedDemand markTag F.demand true i) ≤
    if common then 0 else marks.card := by
  rw [F.tag_sum]
  split
  · rename_i h
    rw [Nat.le_zero,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨he,ht⟩ := mem_filter.mp hv
    have hn := (mem_sdiff.mp he).2
    exact hn (mem_union_right _ (by rw [if_pos h]; exact (L.tag _ _).mp ht))
  · exact card_le_card (fun v hv => (L.tag _ _).mp (mem_filter.mp hv).2)

theorem ordinary_demand : (∑ i, taggedDemand markTag F.demand false i) ≤
    (F.waiting \ marks).card := by
  rw [F.tag_sum]
  apply card_le_card
  intro v hv
  obtain ⟨he,ht⟩ := mem_filter.mp hv
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,?_⟩
  intro hm
  rw [(L.tag _ _).mpr hm] at ht
  contradiction

theorem batch_tag {i : Fin (2*M)} {v} (hv : v ∈ F.batch i) :
    markTag i = true ↔ v ∈ marks := by
  have he : L.index marks v = i := Fin.ext (mem_filter.mp hv).2
  rw [← he,L.tag]

end Front

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Timeline -/

section

/-! Verify the geometry needed by every matching stage using the original tree distances. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

namespace Front

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}
  (F : Front L region marks common)

structure Timeline (S : ℕ → Finset V) : Prop where
  fresh : ∀ v ∈ F.waiting, v ∉ S (L.time marks v)
  parent : ∀ v ∈ F.waiting, ∀ u, L.parent v = some u → u ∈ S (L.time marks v)
  earlier : ∀ v ∈ F.waiting, ∀ w ∈ S (L.time marks v), T.Adj v w → L.level w ≤ L.level v
  high : ∀ v ∈ F.waiting, ∀ u, L.parent v = some u → M < T.degree u → u ∈ region

variable {F} {S : ℕ → Finset V} {k : ℕ}

theorem Timeline.geometry (H : F.Timeline S) (hk : M ≤ k)
    (hMarks : common = false → ∀ u, (marks.filter (T.Adj u)).card ≤ k)
    (i : Fin (2*M)) : BatchGeometry T (S i) (F.batch i) (F.group i) k := by
  constructor
  · apply disjoint_left.mpr
    intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp hv
    rw [← he]
    exact H.fresh v h
  · intro v hv w hw
    obtain ⟨h,he⟩ := mem_filter.mp hv
    obtain ⟨h',he'⟩ := mem_filter.mp hw
    exact L.levels_distinct (F.waiting_outside h) (F.waiting_outside h')
      (L.time_same marks (he.trans he'.symm))
  · intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp hv
    rw [← he]
    exact L.two_earlier (F.waiting_outside h) (H.earlier v h)
  · exact F.group_sub i
  · intro v hv
    obtain ⟨h,he⟩ := mem_filter.mp (F.group_sub i hv)
    have hn := F.waiting_outside h
    obtain ⟨u,hu⟩ := L.parent_of_outside hn
    have hb : v ∉ L.exceptional ∪ L.stars region marks ∪ (if common then marks else ∅) :=
      (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hx : v ∉ L.exceptional := fun hx => hb (mem_union_left _ (mem_union_left _ hx))
    have hs : u ∈ S i := by rw [← he]; exact H.parent v h u hu
    refine ⟨⟨u,hs⟩,L.adjacent _ _ hu,?_,?_⟩
    · intro w hw ha
      rw [← he] at hw
      exact L.single_earlier hn hu hx _ ha (H.earlier v h w hw ha)
    change ((F.group i).filter (T.Adj u)).card ≤ k
    by_cases hm : v ∈ marks
    · have htag := (F.batch_tag (F.group_sub _ hv)).mpr hm
      have hd : common = false := by
        by_contra! hf
        exact hb (mem_union_right _ (by simpa [Bool.eq_true_of_not_eq_false hf] using hm))
      have hSub : F.group i ⊆ marks :=
        fun w hw => (F.batch_tag (F.group_sub _ hw)).mp htag
      exact (card_le_card (filter_subset_filter _ hSub)).trans (hMarks hd u)
    · have hLow : T.degree u ≤ M := by
        by_contra! hh
        have hg : u ∈ highDegree T M ∩ region :=
          mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh⟩,H.high v h u hu hh⟩
        exact hb (mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨(mem_sdiff.mp h).1,hn,hm,hx,u,hg,hu⟩)))
      have hSub : (F.group i).filter (T.Adj u) ⊆ T.neighborFinset u :=
        fun w hw => (T.mem_neighborFinset _ _).mpr (mem_filter.mp hw).2
      exact (card_le_card hSub).trans ((T.card_neighborFinset_eq_degree u).le.trans (hLow.trans hk))

variable {n : ℕ} [NeZero n] {b : ℝ}

def losses (F : Front L region marks common) (P : StagePools n b) :=
  F.waiting.card - F.eligible.card + P.deficit markTag F.demand + 2*denseSlack n b

theorem Timeline.supply (H : F.Timeline S) (P : StagePools n b) (hb : StageBounds n b)
    (he : M = denseM n b) (hk : M ≤ k) (hk' : (k : ℝ) ≤ (n : ℝ)^(1-50*(100*b)))
    (hMarks : common = false → ∀ u, (marks.filter (T.Adj u)).card ≤ k) :
    Nonempty (StageSupply T P S F.batch (markTag (M := M)) (F.losses P)) := by
  have hp : 1 ≤ k := (show 0 < M from he.symm ▸ hb.positive).trans_le hk
  have h := hb.supply P S F.batch (markTag (M := M)) F.group
    (by rw [he]) hp hk' (H.geometry hk hMarks)
  unfold losses
  rw [← F.batch_sum,← F.demand_sum]
  exact h

end Front

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Before -/

section

/-! The ordinary sequence of batches starts at the already placed stars and reaches every retained vertex. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

namespace Front

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V} {common : Bool}
  (F : Front L region marks common)

def before (i : ℕ) := F.start ∪ F.waiting.filter (fun v => L.time marks v < i)

theorem before_zero : F.before 0 = F.start := by simp [before]

theorem before_last : F.before (2*M) = region := by
  ext v
  simp only [before,mem_union,mem_filter,L.time_lt marks v, and_true,waiting,mem_sdiff]
  exact ⟨fun h => h.elim (fun hv => F.start_sub hv) And.left,
    fun hv => or_iff_not_imp_left.mpr (fun h => ⟨hv,h⟩)⟩

theorem before_next (i) : F.before (i+1) = F.batch i ∪ F.before i := by
  ext v
  simp only [before,batch,mem_union,mem_filter,Nat.lt_succ_iff,le_iff_eq_or_lt]
  tauto

theorem before_subset (i) : F.before i ⊆ region :=
  union_subset F.start_sub ((filter_subset _ _).trans sdiff_subset)

theorem before_fresh (v) (hv : v ∈ F.waiting) : v ∉ F.before (L.time marks v) := by
  intro h
  rcases mem_union.mp h with h|h
  · exact (mem_sdiff.mp hv).2 h
  · exact (lt_irrefl _) (mem_filter.mp h).2

theorem before_earlier (v) (hv : v ∈ F.waiting) (w) (hw : w ∈ F.before (L.time marks v)) :
    L.level w ≤ L.level v := by
  rcases mem_union.mp hw with h|h
  · exact (F.level h).trans (F.waiting_pos hv)
  · exact le_of_not_gt (fun hn => (L.time_strict marks hn).not_ge (mem_filter.mp h).2.le)

theorem before_parent (v) (hv : v ∈ F.waiting) (u) (hp : L.parent v = some u) (hu : u ∈ region) :
    u ∈ F.before (L.time marks v) := by
  by_cases h : u ∈ F.start
  · exact mem_union_left _ h
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,h⟩,L.time_strict marks
    (by rw [L.succ _ _ (F.waiting_outside hv) hp]; omega)⟩)

theorem timeline (hParent : ∀ v ∈ region, v ∉ L.core → ∀ u, L.parent v = some u → u ∈ region) :
    F.Timeline F.before where
  fresh := F.before_fresh
  parent := fun v hv u hp => F.before_parent v hv u hp
    (hParent v (mem_sdiff.mp hv).1 (F.waiting_outside hv) u hp)
  earlier := fun v hv w hw _ => F.before_earlier v hv w hw
  high := fun v hv u hp _ => hParent v (mem_sdiff.mp hv).1 (F.waiting_outside hv) u hp

end Front

end

end Lax902677Proofs.CompactDense

end
