import Lax902677Proofs.Core.DenseStagePlan
import Lax902677Proofs.Core.DenseStarCost
import Lax902677Proofs.Core.DenseStarEmbedding
import Lax902677Proofs.Core.DenseStarLayout
import Lax902677Proofs.Core.DenseTreeParents

/-! ## Dense Star Field -/

section

/-! Groups of children whose unique earlier neighbours lie in the initial core. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {r : V} {M : ℕ} {S stars H : Finset V} {n : ℕ} [NeZero n]

structure StarField (T : SimpleGraph V) (S stars H : Finset V) where
  sub : H ⊆ S
  owner : V → H
  fresh : Disjoint stars S
  parent : ∀ v ∈ stars, T.Adj v (owner v).val
  single : ∀ v ∈ stars, ∀ w ∈ S ∪ stars, T.Adj v w → w = (owner v).val

namespace StarField

variable (F : StarField T S stars H)

def centre (i : H) : S := ⟨i.val,F.sub i.property⟩

def children (i : H) := positionsFor stars F.owner i

def quota (i : H) := (F.children i).card

theorem total : (∑ i, F.quota i) = stars.card := by
  simpa [quota,children,positionsFor] using sum_card_fiberwise_eq_card_filter stars univ F.owner

theorem apart (i j : H) (h : i ≠ j) : Disjoint (F.children i) (F.children j) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem within (i : H) : F.children i ⊆ stars := filter_subset _ _

theorem edge (i : H) (v) (hv : v ∈ F.children i) : T.Adj v (F.centre i).val := by
  obtain ⟨hs,he⟩ := mem_filter.mp hv
  subst i
  exact F.parent v hs

theorem only (i : H) (v) (hv : v ∈ F.children i) (w)
    (hw : w ∈ S ∨ ∃ j, w ∈ F.children j) (ha : T.Adj v w) : w = (F.centre i).val := by
  obtain ⟨hs,he⟩ := mem_filter.mp hv
  subst i
  apply F.single v hs w _ ha
  rcases hw with h|⟨j,h⟩
  · exact mem_union_left _ h
  · exact mem_union_right _ (F.within j h)

theorem assign (f : V → ZMod n) (hPart : DensePartial T S f)
    (positions : H → Finset (ZMod n)) (π : ZMod n ≃ ZMod n)
    (hPositions : ∀ i j, i ≠ j → Disjoint (positions i) (positions j))
    (hPlan : ∀ i, (positions i).card ≤ F.quota i)
    (R : Finset (ZMod n))
    (hLayout : ∀ i x, x ∈ positions i → x ∈ R ∧ π x = x+f (F.centre i))
    (hLabel : ∀ i x, x ∈ positions i → x ∉ S.image f)
    (hColour : ∀ i x, x ∈ positions i → π x ∉ denseUsedColours T S f) :
    ∃ (filled : Finset V) (g : V → ZMod n), filled ⊆ stars ∧ filled.card = ∑ i, (positions i).card ∧
      DensePartial T (S ∪ filled) g ∧ (∀ v ∈ S, g v = f v) ∧
      DenseStarFootprint T S (S ∪ filled) f g R (R.map π.toEmbedding) ∧
      ∀ v ∈ filled, g v ∈ R := by
  obtain ⟨B,row,g,hSub,hG,hOld,hRow⟩ := embed_dense_star_positions T S f hPart F.centre F.children
    positions F.apart hPositions (fun i _ hv => disjoint_left.mp F.fresh (F.within i hv))
    F.edge F.only hPlan π (fun i x hx => (hLayout i x hx).2) hLabel hColour
  have hHere (i) (v) (hv : v ∈ B i) : g v ∈ R ∧ g v+f (F.centre i) ∈ R.map π.toEmbedding := by
    let t := row i ⟨v,hv⟩
    have he : g v = t.val := hRow i ⟨v,hv⟩
    rw [he]
    obtain ⟨hr,hπ⟩ := hLayout i _ t.property
    exact ⟨hr,mem_map.mpr ⟨_,hr,hπ⟩⟩
  refine ⟨univ.biUnion B,g,?_,?_,hG,hOld,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact F.within i (hSub i hi)
  · rw [card_biUnion (fun i _ j _ hij => Disjoint.mono (hSub i) (hSub j) (F.apart _ _ hij))]
    exact sum_congr rfl (fun i _ => by simpa using Fintype.card_congr (row i))
  · apply dense_star_footprint T S f g hOld F.centre B _ _ _ hHere
    intro i v hv w hw
    exact F.only i v (hSub i hv) w (hw.imp id fun ⟨j,hj⟩ => ⟨j,hSub j hj⟩)
  · intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (hHere i v hi).1

end StarField

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Retention -/

section

/-! Bound both the total number of star sites and the shortfall after trimming each block. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]
    {q : I → ℕ} {shift : I → ZMod n} {U : ℕ}

theorem positions_total {A : Type*} [DecidableEq A] (R : Finset A) (f : A → I) :
    ∑ i, (positionsFor R f i).card = R.card := by
  simpa [positionsFor] using sum_card_fiberwise_eq_card_filter R univ f

namespace StarLayout

variable (P : StarLayout q shift U)

def blocks (i : I) := positionsFor univ P.owner i

theorem total : (∑ i, (P.blocks i).card) = n :=
  (positions_total univ P.owner).trans (by rw [card_univ,ZMod.card])

theorem count (R : Finset (ZMod n)) {b : ℝ}
    (h : starQuotaError univ P.blocks q R < (n:ℝ)^(1-100*b)) :
    R.card ≤ (∑ i, q i) + denseSlack n b ∧
    (∑ i, (q i - (positionsFor R P.owner i).card)) ≤ denseSlack n b := by
  let f (i : I) := (positionsFor R P.owner i).card
  have hp (i : I) : (P.blocks i ∩ R).card = f i := by
    unfold f blocks
    congr 1
    ext x
    simp [positionsFor,and_comm]
  unfold starQuotaError at h
  simp_rw [hp] at h
  have hE : (∑ i, |(f i:ℝ)-q i|) ≤ (denseSlack n b:ℝ) := h.le.trans (Nat.le_ceil _)
  constructor
  · have hS : (∑ i, (f i:ℝ)) - (∑ i, (q i:ℝ)) ≤ (denseSlack n b:ℝ) := by
      rw [← sum_sub_distrib]
      exact (sum_le_sum (fun i _ => le_abs_self _)).trans hE
    rw [← positions_total R P.owner]
    exact_mod_cast sub_le_iff_le_add'.mp hS
  · have hS : (∑ i, ((q i - f i : ℕ):ℝ)) ≤ (denseSlack n b:ℝ) := by
      refine le_trans ?_ hE
      apply sum_le_sum
      intro i _
      rcases le_total (f i) (q i) with hi|hi
      · rw [Nat.cast_sub hi,abs_sub_comm]
        exact le_abs_self _
      · rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero]
        exact abs_nonneg _
    exact_mod_cast hS

theorem trim (R forbidden : Finset (ZMod n)) {b : ℝ}
    (h : starQuotaError univ P.blocks q R < (n:ℝ)^(1-100*b)) :
    ∃ part : I → Finset (ZMod n),
      (∀ i, (part i).card ≤ q i) ∧
      (∀ i x, x ∈ part i → x ∈ R ∧ x ∉ forbidden ∧ P.π x = x+shift i) ∧
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      (∑ i, q i) ≤ (∑ i, (part i).card) + denseSlack n b + U + forbidden.card := by
  obtain ⟨part,hP,hDis,hCost⟩ := allocate_retained_star_positions R (P.bad ∪ forbidden) P.owner q
  refine ⟨part,fun i => (hP i).2,?_,hDis,?_⟩
  · intro i x hx
    obtain ⟨hR,hi⟩ := mem_filter.mp ((hP i).1 hx)
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hR
    refine ⟨hr,fun h => hn (mem_union_right _ h),?_⟩
    rw [P.move x (fun h => hn (mem_union_left _ h)),hi]
  · have he : (∑ i, (q i - (part i).card)) + (∑ i, (part i).card) = ∑ i, q i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (hP i).2)
    have hc := hCost.trans (Nat.add_le_add (P.count R h).2
      ((card_union_le _ _).trans (Nat.add_le_add_right P.small _)))
    omega

end StarLayout

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Realise -/

section

/-! Discard the sites conflicting with the core only once, then realise the retained stars on the actual graph. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {S stars H : Finset V} {n : ℕ} [NeZero n] {b : ℝ}

def blocked (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (π : ZMod n ≃ ZMod n) :=
  S.image f ∪ (denseUsedColours T S f).map π.symm.toEmbedding

theorem blocked_card (hT : T.IsAcyclic) (S : Finset V) (f : V → ZMod n) (π : ZMod n ≃ ZMod n) :
    (blocked T S f π).card ≤ 2*S.card := by
  unfold blocked
  apply (card_union_le _ _).trans
  rw [card_map,two_mul]
  exact Nat.add_le_add card_image_le (denseUsedColours_card T hT _ _)

theorem not_blocked {f : V → ZMod n} {π : ZMod n ≃ ZMod n} {x}
    (h : x ∉ blocked T S f π) : x ∉ S.image f ∧ π x ∉ denseUsedColours T S f :=
  ⟨fun hx => h (mem_union_left _ hx),fun hx => h (mem_union_right _
    (Finset.mem_map.mpr ⟨_,hx,π.symm_apply_apply x⟩))⟩

namespace StarField

variable (F : StarField T S stars H)

abbrev schedule (F : StarField T S stars H) (f : V → ZMod n) :=
  StarLayout F.quota (fun i => f (F.centre i)) (2*S.card)

theorem exists_schedule (i₀ : H) (hn : Fintype.card V = n) (f : V → ZMod n)
    (hf : ∀ v ∈ S, (f v).val < 2*S.card) : Nonempty (F.schedule f) :=
  exists_star_layout i₀ _ _ _ (by rw [F.total]; exact (card_le_univ _).trans_eq hn)
    (fun i => (hf _ (F.centre i).property).le)

theorem realise (hT : T.IsAcyclic) (f : V → ZMod n) (hPart : DensePartial T S f)
    (P : StarLayout F.quota (fun i => f (F.centre i)) (2*S.card))
    (R : Finset (ZMod n))
    (h : starQuotaError univ P.blocks F.quota R < (n:ℝ)^(1-100*b)) :
    ∃ (filled : Finset V) (g : V → ZMod n), filled ⊆ stars ∧
      stars.card ≤ filled.card + denseSlack n b + 4*S.card ∧ R.card ≤ stars.card + denseSlack n b ∧
      DensePartial T (S ∪ filled) g ∧ (∀ v ∈ S, g v = f v) ∧
      DenseStarFootprint T S (S ∪ filled) f g R (R.map P.π.toEmbedding) ∧
      ∀ v ∈ filled, g v ∈ R := by
  obtain ⟨pos,hPlan,hSites,hDis,hLoss⟩ := P.trim R (blocked T S f P.π) h
  obtain ⟨U,g,hU,hCard,hG,hOld,hFoot,hLabels⟩ :=
    F.assign f hPart pos P.π hDis hPlan R
      (fun i x hx => ⟨(hSites i x hx).1,(hSites i x hx).2.2⟩)
      (fun i x hx => (not_blocked (hSites i x hx).2.1).1)
      (fun i x hx => (not_blocked (hSites i x hx).2.1).2)
  have hc := (P.count R h).1
  rw [F.total] at hLoss hc
  have hB := blocked_card hT S f P.π
  exact ⟨U,g,hU,by omega,hc,hG,hOld,hFoot,hLabels⟩

end StarField

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Outcome -/

section

/-! One joint sample supplies the star placement and both remaining Fourier estimates. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S stars H : Finset V} {n : ℕ} [NeZero n] {b : ℝ}

structure StarOutcome (T : SimpleGraph V) [DecidableRel T.Adj] (S stars : Finset V)
    (f : V → ZMod n) (A D : Finset (ZMod n)) (b : ℝ) where
  filled : Finset V
  label : V → ZMod n
  R : Finset (ZMod n)
  Z : Finset (ZMod n)
  sub : filled ⊆ stars
  cost : stars.card ≤ filled.card + denseSlack n b + 4*S.card
  demand : R.card ≤ stars.card + denseSlack n b
  equal : Z.card = R.card
  partialRows : DensePartial T (S ∪ filled) label
  old : ∀ v ∈ S, label v = f v
  footprint : DenseStarFootprint T S (S ∪ filled) f label R Z
  rows : Disjoint R A
  cols : Disjoint Z D
  rowBound : FourierBound (univ \ (A ∪ R)) (2*(n : ℝ)^(1/2+b))
  colBound : FourierBound (univ \ (D ∪ Z)) (2*(n : ℝ)^(1/2+b))

theorem StarField.sampled (F : StarField T S stars H)
    (hT : T.IsAcyclic) (f : V → ZMod n) (hPart : DensePartial T S f)
    (P : F.schedule f) {C : Type*} [Fintype C] [Nonempty C]
    (A D : (ZMod n → C) → Finset (ZMod n)) (draw : ZMod n → C) (coins : ZMod n → Bool)
    (hSample : StarSampleGood A D P.π univ P.blocks F.quota
      ((n:ℝ)^(1/2+b)) ((n:ℝ)^(1-100*b)) draw coins) :
    Nonempty (StarOutcome T S stars f (A draw) (D draw) b) := by
  let R := starPositions A D P.π (draw,coins)
  obtain ⟨U,g,hU,hCost,hR,hG,hOld,hFoot,_⟩ := F.realise hT f hPart P R hSample.1
  refine ⟨⟨U,g,R,R.map P.π.toEmbedding,hU,hCost,hR,card_map _,hG,hOld,hFoot,?_,?_,
    fun k hk => (hSample.2 k hk).1.le,fun k hk => (hSample.2 k hk).2.le⟩⟩
  · exact disjoint_left.mpr fun x hx => (mem_filter.mp hx).2.1.1
  · apply disjoint_left.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp hx).2.1.2

end

end Lax902677Proofs.CompactDense

end
