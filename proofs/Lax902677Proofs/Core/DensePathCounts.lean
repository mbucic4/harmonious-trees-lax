import Lax902677Proofs.Core.DenseBefore
import Lax902677Proofs.Core.DenseLaneRepair
import Lax902677Proofs.Core.DenseLeafJointSample
import Lax902677Proofs.Core.DenseLeafRepairBatch
import Lax902677Proofs.Core.DensePathDistance
import Lax902677Proofs.Core.DenseStarCost
import Lax902677Proofs.Core.DenseStarOutcome

/-! ## Dense Leaf Held Close -/

section

/-! Expose the last nonleaf and its leaves, then finish the pending leaf matching. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem expose_dense_held_nonleaf (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (v : V) (hv : v ∉ S)
    (hEarlier : (S ∩ T.neighborFinset v).card ≤ 2)
    (hDegree : 2 ≤ T.degree v) (hDegree' : T.degree v < K+2)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (c₀ : ZMod n) (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (hCost : (denseHeldBan T S f draw c₀).card ≤ B) :
    ∃ g : V → ZMod n, let c := reservedColour T (insert v S) 1 g
      DensePartial T (insert v S) g ∧ (∀ u ∈ S, g u=f u) ∧
      c ∉ denseUsedColours T (insert v S) g ∧
      (denseHeldBan T (insert v S) g draw c).card ≤ (denseHeldBan T S f draw c₀).card+4 := by
  let W := S ∩ T.neighborFinset v
  let F := denseHeldBan T S f draw c₀
  obtain ⟨a,b,hCover⟩ := two_values_cover (W.image f) (card_image_le.trans hEarlier)
  let d : Fin K := ⟨T.degree v - 2,by omega⟩
  have hD : T.degree v=d.val+2 := by dsimp only [d]; omega
  have hAdj (w) (hw : w ∈ S) (h : T.Adj v w) : f w=a ∨ f w=b :=
    hCover _ (mem_image_of_mem f (mem_inter.mpr ⟨hw,(T.mem_neighborFinset _ _).mpr h⟩))
  have hAllowance : ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 :=
    (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hCost) _)).trans hRoom
  obtain ⟨x,_,hNext,hFresh,_,_,hRows,hCols⟩ := insert_dense_held_nonleaf T S f hPart v hv d hD a b hAdj
    draw hDraw F (fun _ hw he => mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ hw,he⟩))
      (fun _ hw he => mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hw,he⟩)) hAllowance
  let g := Function.update f v x
  let c := reservedColour T (insert v S) 1 g
  let new := W.image (fun w => x+f w)
  refine ⟨g,hNext,fun u hu => Function.update_of_ne (fun e : u=v => hv (e ▸ hu)) _ _,hFresh,?_⟩
  have hSub : denseHeldBan T (insert v S) g draw c ⊆ insert c (insert x (F ∪ new)) := by
    intro z hz
    change (insert v S).image g=insert x (S.image f) at hRows
    change denseUsedColours T (insert v S) g=denseUsedColours T S f ∪ new at hCols
    rw [denseHeldBan,hRows,hCols] at hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    obtain ⟨hm,hz⟩ := mem_filter.mp hz
    rcases mem_union.mp hm with hm | hm
    · rcases mem_insert.mp hm with rfl | hm
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ hm,hz⟩)))
    · rcases mem_union.mp hm with hm | hm
      · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hm,hz⟩)))
      · exact mem_insert_of_mem (mem_union_right _ hm)
  have hn : new.card ≤ 2 := card_image_le.trans hEarlier
  refine (card_le_card hSub).trans ((card_insert_le _ _).trans ?_)
  have hx := card_insert_le x (F ∪ new)
  have hu := card_union_le F new
  change (insert x (F ∪ new)).card+1 ≤ F.card+4
  omega

set_option maxHeartbeats 500000 in
theorem finish_dense_leaf_residual (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (v : V) (leaves S : Finset V) (hv : v ∉ S) (hHeld : ∀ w ∈ leaves, IsLeafAt T w v)
    (hApart : Disjoint leaves (insert v S)) (hAll : leaves ∪ insert v S=pendingᶜ)
    (hEarlier : (S ∩ T.neighborFinset v).card ≤ 2)
    (hDegree : 2 ≤ T.degree v) (hDegree' : T.degree v < K+2)
    (f : V → ZMod n) (hPart : DensePartial T S f) (hRoot : ∃ u ∈ S, f u=0)
    (hMarks : ∀ w : pending, (parent w).val ∈ S ∧ f (parent w) ≠ 0)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (c₀ : ZMod n) (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (hCost : (denseHeldBan T S f draw c₀).card+4+2*leaves.card ≤ B)
    (b e : ℝ) (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-pending.card| ≤ e)
    (hSmall : 2*(B : ℝ)+e ≤ (n : ℝ)^(1-50*b))
    (hMiss : (missedLeafMarks (denseLeafMarks pending parent) f draw).card ≤ B) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  obtain ⟨g,hG,hAgree,hFresh,hBan⟩ := expose_dense_held_nonleaf T S f hPart v hv hEarlier hDegree
    hDegree' draw hDraw c₀ B hRoom (by omega)
  let c := reservedColour T (insert v S) 1 g
  have hCap : (denseHeldBan T (insert v S) g draw c).card+2*leaves.card ≤ B :=
    (Nat.add_le_add_right hBan _).trans hCost
  obtain ⟨u,hU,hRes,hSpare,hOld,hBound⟩ := attach_dense_held_leaves T draw hDraw (by omega) B hRoom
    leaves hHeld (insert v S) g (mem_insert_self _ _) hApart hG c rfl hFresh hCap
  rw [hAll] at hU hRes hSpare hBound
  have hKeep (x) (hx : x ∈ S) : u x=f x := (hOld x (mem_insert_of_mem hx)).trans (hAgree x hx)
  have hNewRoot : ∃ r ∈ (pendingᶜ : Finset V), u r=0 := by
    obtain ⟨r,hr,he⟩ := hRoot
    exact ⟨r,by rw [← hAll]; exact mem_union_right _ (mem_insert_of_mem hr),(hKeep _ hr).trans he⟩
  have hMark (w : pending) : u (parent w) ≠ 0 := by
    rw [hKeep _ (hMarks w).1]
    exact (hMarks w).2
  have hSame : missedLeafMarks (denseLeafMarks pending parent) u draw =
      missedLeafMarks (denseLeafMarks pending parent) f draw := by
    apply filter_congr
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    rw [hKeep _ (hMarks w).1]
  rw [← hSame] at hMiss
  have hPay := hBound.trans hCap
  rw [hRes] at hSpare hPay
  obtain ⟨label,hRain,_⟩ := close_dense_leaf_residual T hTree hN pending parent hParent hLeaf u hU
    hSpare hNewRoot hMark draw b e B hExact hSize hSmall hMiss hPay
  exact ⟨label,hRain⟩

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Stages Finish -/

section

/-! From a schedule with bounded losses to the finished rainbow labelling. -/

open Finset
open scoped Classical BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem missedLeafMarks_stages (marks : Finset V) (S R : ℕ → Finset V)
    (draw : ZMod n → Fin 3) (f g : V → ZMod n) (labels : ℕ → Finset (ZMod n))
    (loss : ℕ → ℕ) (N : ℕ) (hS : ∀ i < N, S (i+1) = R i ∪ S i)
    (hOld : ∀ v ∈ S 0, g v=f v)
    (hTargets : ∀ i < N, ∀ v ∈ R i, v ∈ marks → ∀ x ∈ labels i, draw x=1)
    (hDone : ∀ i < N, ∃ selected ⊆ R i, (R i).card ≤ selected.card + loss i ∧
      (∀ v ∈ selected, g v ∈ labels i) ∧ (∀ v ∈ R i \ selected, draw (g v)=2)) :
    (missedLeafMarks marks g draw ∩ S N).card ≤
      (missedLeafMarks marks f draw ∩ S 0).card + ∑ i ∈ range N, loss i := by
  let M := missedLeafMarks marks g draw
  have hBase : M ∩ S 0 ⊆ missedLeafMarks marks f draw ∩ S 0 := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    obtain ⟨hm,hd⟩ := mem_filter.mp h₁
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm,by rwa [← hOld _ h₂]⟩,h₂⟩
  have h (k : ℕ) (hk : k ≤ N) : (M ∩ S k).card ≤ (M ∩ S 0).card + ∑ i ∈ range k, loss i := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨A,hA,hCount,hHit,_⟩ := hDone k hk
      have hSub : M ∩ S (k+1) ⊆ (M ∩ S k) ∪ (R k \ A) := by
        rw [hS k hk]
        intro v hv
        obtain ⟨hm,hs⟩ := mem_inter.mp hv
        rcases mem_union.mp hs with hr | hs
        · obtain ⟨hm',hd⟩ := mem_filter.mp hm
          exact mem_union_right _ (mem_sdiff.mpr ⟨hr,fun ha =>
            hd (hTargets k hk v hr hm' _ (hHit v ha))⟩)
        · exact mem_union_left _ (mem_inter.mpr ⟨hm,hs⟩)
      refine ((card_le_card hSub).trans (card_union_le _ _)).trans ?_
      rw [sum_range_succ,card_sdiff_of_subset hA]
      have := ih (by omega)
      omega
  exact (h N le_rfl).trans (Nat.add_le_add_right (card_le_card hBase) _)

set_option maxHeartbeats 750000 in
theorem rainbow_of_dense_leaf_stages (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (v : V) (leaves : Finset V) (S R : ℕ → Finset V) (N : ℕ)
    (hv : v ∉ S N) (hHeld : ∀ w ∈ leaves, IsLeafAt T w v)
    (hApart : Disjoint leaves (insert v (S N))) (hAll : leaves ∪ insert v (S N)=pendingᶜ)
    (hEarlier : (S N ∩ T.neighborFinset v).card ≤ 2)
    (hDegree : 2 ≤ T.degree v) (hDegree' : T.degree v < K+2)
    (f : V → ZMod n) (hPart : DensePartial T (S 0) f)
    (r : V) (hr : r ∈ S 0) (hRoot : f r=0)
    (hMarks : ∀ w : pending, (parent w).val ∈ S N ∧ (parent w).val ≠ r)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (b e : ℝ) (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-pending.card| ≤ e)
    (hSmall : 2*(B : ℝ)+e ≤ (n : ℝ)^(1-50*b))
    (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ)
    (hS : ∀ i < N, S (i+1) = R i ∪ S i)
    (hStages : ∀ i < N, DenseLeafStage T (S i) (R i) (labels i) (colours i) (short i))
    (hLabels : ∀ i < N, ∀ x ∈ labels i, draw x ≠ 2)
    (hColours : ∀ i < N, ∀ x ∈ colours i, draw x ≠ 2)
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j))
    (hTargets : ∀ i < N, ∀ w ∈ R i, w ∈ denseLeafMarks pending parent → ∀ x ∈ labels i, draw x=1)
    (small : Finset V) (old : V → ZMod n) (X Z : Finset (ZMod n))
    (hStar : DenseStarFootprint T small (S 0) old f X Z)
    (hX : ∀ i < N, Disjoint X (labels i)) (hZ : ∀ i < N, Disjoint Z (colours i))
    (hBX : ∀ x ∈ X, draw x ≠ 2) (hBZ : ∀ x ∈ Z, draw x ≠ 2)
    (hBudget : (missedLeafMarks (denseLeafMarks pending parent) f draw ∩ S 0).card +
      8*small.card+5+3*(∑ i ∈ range N, short i)+2*leaves.card ≤ B) :
    ∃ label : V → ZMod n, IsRainbowBijection T label := by
  let loss := denseStageLoss T (S 0) f labels colours short
  have hSum : (∑ i ∈ range N, loss i) ≤ (∑ i ∈ range N, short i)+2*small.card :=
    hStar.loss hTree.isAcyclic labels colours short N hX hZ hL hC
  have hBan := hStar.held hTree.isAcyclic draw 0 hBX hBZ
  have hFit : (denseHeldBan T (S 0) f draw 0).card+3*(∑ i ∈ range N, loss i)+4+2*leaves.card ≤ B := by
    omega
  obtain ⟨g,hPart',hOld,hDone,hCost⟩ := execute_dense_leaf_stages T S R labels colours short
    draw hDraw (by omega) B hRoom 0 f hPart N hS hStages hLabels hColours hL hC
    (by change (denseHeldBan T (S 0) f draw 0).card+3*(∑ i ∈ range N, loss i) ≤ B; omega)
  have hMembership (k) (hk : k ≤ N) : r ∈ S k := by
    induction k with
    | zero => exact hr
    | succ k ih => rw [hS k hk]; exact mem_union_right _ (ih (by omega))
  have hRoot' := (hOld r hr).trans hRoot
  have hMark' (w : pending) : (parent w).val ∈ S N ∧ g (parent w) ≠ 0 :=
    ⟨(hMarks w).1,fun he => (hMarks w).2
      (hPart'.1 (hMarks w).1 (hMembership N le_rfl) (he.trans hRoot'.symm))⟩
  have hAllMarks : denseLeafMarks pending parent ⊆ S N := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    exact (hMarks w).1
  have hMiss := missedLeafMarks_stages _ S R draw f g labels loss N hS hOld hTargets hDone
  have hIncl : missedLeafMarks (denseLeafMarks pending parent) g draw ⊆ S N :=
    (filter_subset _ _).trans hAllMarks
  rw [inter_eq_left.mpr hIncl] at hMiss
  have hCost' : (denseHeldBan T (S N) g draw 0).card ≤
      (denseHeldBan T (S 0) f draw 0).card+3*(∑ i ∈ range N, loss i) := hCost
  exact finish_dense_leaf_residual T hTree hN pending parent hParent hLeaf v leaves (S N) hv hHeld hApart hAll
    hEarlier hDegree hDegree' g hPart' ⟨r,hMembership N le_rfl,hRoot'⟩ hMark' draw hDraw 0 B hRoom
    (by omega) b e hExact hSize hSmall (by omega)

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Pools -/

section

/-! Separate star labels from the two kinds of label blocks and the available incoming colours. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {b : ℝ} {draw : ZMod n → Fin 3} {c : Bool}

def leafExtra (c : Bool) (draw : ZMod n → Fin 3) : Finset (ZMod n) :=
  if c then leafModel draw 0 else ∅

structure LeafPools (b : ℝ) (c : Bool) (draw : ZMod n → Fin 3) (R Z : Finset (ZMod n)) where
  pools : StagePools n b
  mark : ¬ c = true → pools.marked = leafModel draw 0
  rowSpace : n ≤ pools.ordinary.card + (leafReservedLabels draw).card + R.card
  colSpace : n ≤ pools.incoming.card + (leafReservedColours c draw).card + Z.card
  rows : ∀ a x, x ∈ pools.labels a → draw x ≠ 2
  cols : ∀ x ∈ pools.incoming, draw x ≠ 2
  hit : ∀ x ∈ pools.labels true, draw x = 1
  avoidRows : ∀ a, Disjoint (R ∪ leafExtra c draw) (pools.labels a)
  avoidCols : Disjoint (Z ∪ leafExtra c draw) pools.incoming
  oldRows : ∀ x ∈ R ∪ leafExtra c draw, draw x ≠ 2
  oldCols : ∀ x ∈ Z ∪ leafExtra c draw, draw x ≠ 2

theorem space_bound (A B : Finset (ZMod n)) :
    n ≤ (univ \ (A ∪ B)).card + A.card + B.card := by
  have h := card_le_card_sdiff_add_card (s := univ) (t := A ∪ B)
  rw [card_univ,ZMod.card] at h
  have := card_union_le A B
  omega

set_option maxHeartbeats 900000 in
theorem leaf_pools (R Z : Finset (ZMod n))
    (hR : Disjoint R (leafReservedLabels draw)) (hZ : Disjoint Z (leafReservedColours c draw))
    (hF : FourierBound (leafModel draw 0) (2*(n : ℝ)^(1/2+b)))
    (hV : FourierBound (univ \ (leafReservedLabels draw ∪ R)) (2*(n : ℝ)^(1/2+b)))
    (hU : FourierBound (univ \ (leafReservedColours c draw ∪ Z)) (2*(n : ℝ)^(1/2+b))) :
    Nonempty (LeafPools b c draw R Z) := by
  let V := univ \ (leafReservedLabels draw ∪ R)
  let U := univ \ (leafReservedColours c draw ∪ Z)
  let X := if c then ∅ else leafModel draw 0
  have hX : FourierBound X (2*(n : ℝ)^(1/2+b)) := by
    unfold X
    split
    · intro k _
      simp [setFourier,ZMod.dft_apply,indicator]
      <;> positivity
    · exact hF
  have hSub : X ⊆ leafModel draw 0 := by unfold X; split <;> simp
  have h1 {x} (hx : x ∈ leafModel draw 0) : draw x = 1 := by
    simpa [leafModel,sampledSet] using hx
  have ht {x} (hx : draw x = 2) : x ∈ leafReservedLabels draw :=
    mem_union_right _ (by simp [leafModel,sampledSet,hx])
  have hu {x} (hx : draw x = 2) : x ∈ leafReservedColours c draw := by
    cases c <;> simp [leafReservedColours,leafModel,sampledSet,hx]
  have hx {x} (h : x ∈ leafExtra c draw) : x ∈ leafModel draw 0 := by
    unfold leafExtra at h
    split at h <;> simp_all only [notMem_empty]
  have hXZ : leafExtra c draw ⊆ leafReservedColours c draw := by
    cases c <;> simp [leafExtra,leafReservedColours]
  have hn {x} (h : x ∈ leafExtra c draw) : draw x ≠ 2 :=
    fun he => (by decide : (1:Fin 3) ≠ 2) ((h1 (hx h)).symm.trans he)
  have hv {x} (h : x ∈ V) : x ∉ leafReservedLabels draw ∪ R := (mem_sdiff.mp h).2
  have hw {x} (h : x ∈ U) : x ∉ leafReservedColours c draw ∪ Z := (mem_sdiff.mp h).2
  have hDis : Disjoint X V := disjoint_left.mpr fun _ x y =>
    hv y (mem_union_left _ (mem_union_left _ (hSub x)))
  let P : StagePools n b := ⟨X,V,U,hDis,hX,hV,hU⟩
  refine ⟨⟨P,fun hc => if_neg hc,space_bound _ _,space_bound _ _,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro a x h he
    cases a
    · exact hv h (mem_union_left _ (ht he))
    · exact (by decide : (1:Fin 3) ≠ 2) ((h1 (hSub h)).symm.trans he)
  · exact fun _ h he => hw h (mem_union_left _ (hu he))
  · exact fun _ h => h1 (hSub h)
  · intro a
    apply disjoint_left.mpr
    intro x h ha
    cases a
    · exact hv ha ((mem_union.mp h).elim (mem_union_right _)
        (fun h => mem_union_left _ (mem_union_left _ (hx h))))
    · rcases mem_union.mp h with h|h
      · exact disjoint_left.mp hR h (mem_union_left _ (hSub ha))
      · change x ∈ X at ha
        cases c <;> simp [X,leafExtra] at h ha
  · exact disjoint_left.mpr fun _ h ha => hw ha ((mem_union.mp h).elim (mem_union_right _)
      (fun h => mem_union_left _ (hXZ h)))
  · intro x h he
    exact (mem_union.mp h).elim (fun h => disjoint_left.mp hR h (ht he)) (fun h => hn h he)
  · intro x h he
    exact (mem_union.mp h).elim (fun h => disjoint_left.mp hZ h (hu he)) (fun h => hn h he)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Start -/

section

/-! Initial leaf placement for either common or dispersed marks. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V}
  {n : ℕ} [NeZero n] {b : ℝ} {c : Bool} {draw : ZMod n → Fin 3} {old : V → ZMod n}

structure LeafStart (L : TreeLayers T r M) (region marks : Finset V)
    (b : ℝ) (c : Bool) (draw : ZMod n → Fin 3) (old : V → ZMod n) where
  F : Front L region marks c
  label : V → ZMod n
  R : Finset (ZMod n)
  Z : Finset (ZMod n)
  P : LeafPools b c draw R Z
  cost : (L.stars region marks).card ≤ F.stars.card + 5*denseSlack n b
  demand : R.card ≤ F.stars.card + 6*denseSlack n b
  equal : Z.card = R.card
  marked : c = true → marks.card ≤ F.placed.card + 5*denseSlack n b
  partialRows : DensePartial T F.start label
  zero : label r = 0
  footprint : DenseStarFootprint T (L.small region) F.start old label
    (R ∪ leafExtra c draw) (Z ∪ leafExtra c draw)
  good : ∀ v ∈ F.placed, draw (label v) = 1

theorem LeafStart.missed (W : LeafStart L region marks b c draw old) :
    (missedLeafMarks marks W.label draw ∩ W.F.start).card ≤ L.core.card := by
  apply card_le_card
  intro v hv
  obtain ⟨hm,hv⟩ := mem_inter.mp hv
  obtain ⟨h,hb⟩ := mem_filter.mp hm
  rcases mem_union.mp hv with h'|h'
  · rcases mem_union.mp h' with hc|hs
    · exact (mem_inter.mp hc).2
    · exact (disjoint_left.mp W.F.stars_unmarked hs h).elim
  · exact (hb (W.good _ h')).elim

set_option maxHeartbeats 950000 in
theorem make_leaf_start (hTree : T.IsAcyclic) (hr : r ∈ region) (hm : marks ⊆ region)
    (hC : L.core.card ≤ denseSlack n b) (h0 : old r = 0)
    (hA : c = true → ∀ v ∈ marks, T.Adj r v)
    (hSize : marks.card ≤ (leafModel draw 0).card + denseSlack n b)
    (hF : FourierBound (leafModel draw 0) (2*(n:ℝ)^(1/2+b)))
    (W : StarOutcome T (L.small region) (L.stars region marks) old
      (leafReservedLabels draw) (leafReservedColours c draw) b) :
    Nonempty (LeafStart L region marks b c draw old) := by
  obtain ⟨P⟩ := leaf_pools W.R W.Z W.rows W.cols hF W.rowBound W.colBound
  have hSmall : (L.small region).card ≤ denseSlack n b := (card_le_card inter_subset_right).trans hC
  have hc : (L.stars region marks).card ≤ W.filled.card + 5*denseSlack n b := by
    have := W.cost
    omega
  have hd : W.R.card ≤ W.filled.card + 6*denseSlack n b := by have := W.demand; omega
  have hRoot : W.label r = 0 := (W.old _ (L.small_mem _ hr)).trans h0
  by_cases hf : c = false
  · let F : Front L region marks c := ⟨W.filled,∅,W.sub,empty_subset _,fun _ => rfl,hA⟩
    have hs : F.start = L.small region ∪ W.filled := union_empty _
    refine ⟨⟨F,W.label,W.R,W.Z,P,hc,hd,W.equal,fun h => (by simp [hf] at h),
      ?_,hRoot,?_,by simp [F]⟩⟩
    · rw [hs]
      exact W.partialRows
    · rw [hs,show leafExtra c draw = ∅ by simp [leafExtra,hf],union_empty,union_empty]
      exact W.footprint
  · have ht : c = true := Bool.eq_true_of_not_eq_false hf
    let Y := leafModel draw 0
    have hY : leafExtra c draw = Y := by simp [leafExtra,ht,Y]
    have hYR : Disjoint Y W.R := Disjoint.mono_left subset_union_left W.rows.symm
    have hYZ : Disjoint Y W.Z := by
      apply Disjoint.mono_left _ W.cols.symm
      simp [leafReservedColours,ht,Y]
    obtain ⟨A⟩ := L.common_field region marks hr (hA ht) W.filled W.sub
    obtain ⟨B,g,hB,hCount,hG,hKeep,hFoot,hLab⟩ := A.realise_common hTree old W.label W.R W.Z Y
      W.partialRows W.footprint hRoot hYR hYZ
    let F : Front L region marks c := ⟨W.filled,B,W.sub,hB,fun h => (by simp [ht] at h),hA⟩
    refine ⟨⟨F,g,W.R,W.Z,P,hc,hd,W.equal,?_,hG,?_,?_,?_⟩⟩
    · intro _
      have hu : (L.common region marks).card ≤ marks.card := card_le_card (filter_subset _ _)
      have ha := L.common_count region marks hm
      change marks.card ≤ B.card + _
      change marks.card ≤ Y.card + _ at hSize
      omega
    · exact (hKeep _ (mem_union_left _ (L.small_mem _ hr))).trans hRoot
    · rw [hY]
      exact hFoot
    · intro v hv
      simpa [Y,leafModel,sampledSet] using hLab v hv

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Loss -/

section

/-! Total cost in the leaf construction, with the extra reserved colours charged only for common marks. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} {L : TreeLayers T r M} {region marks : Finset V}
  {n : ℕ} [NeZero n] {b : ℝ} {c : Bool} {draw : ZMod n → Fin 3} {old : V → ZMod n}

set_option maxHeartbeats 850000 in
theorem LeafStart.cost_bound (W : LeafStart L region marks b c draw old)
    (hm : marks ⊆ region) (hN : region.card + marks.card ≤ n)
    (hC : L.core.card ≤ denseSlack n b)
    (hSize : marks.card ≤ (leafModel draw 0).card + denseSlack n b)
    (hBig : ∀ i, (leafModel draw i).card ≤ marks.card + denseSlack n b) :
    W.F.losses W.P.pools ≤ 40*denseSlack n b := by
  let e := denseSlack n b
  let X := ∑ i, taggedDemand markTag W.F.demand true i
  let V₀ := ∑ i, taggedDemand markTag W.F.demand false i
  have hMark : X - W.P.pools.marked.card ≤ e := by
    have h : X ≤ if c then 0 else marks.card := W.F.marked_demand
    by_cases hc : c = true
    · rw [if_pos hc] at h
      omega
    · rw [if_neg hc] at h
      rw [W.P.mark hc]
      omega
  have hRows : V₀ - W.P.pools.ordinary.card ≤ 8*e := by
    have hV : V₀ ≤ (W.F.waiting \ marks).card := W.F.ordinary_demand
    have := W.F.waiting_unmarked hm
    have := W.P.rowSpace
    have hR : (leafReservedLabels draw).card ≤ 2*(marks.card+e) :=
      (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (hBig _) (hBig _))
    have := W.demand
    omega
  have hCols : (∑ i, W.F.demand i) - W.P.pools.incoming.card ≤ 13*e := by
    rw [W.F.demand_sum]
    have hg : W.F.eligible.card ≤ W.F.waiting.card := card_le_card sdiff_subset
    have hh := W.F.waiting_card
    rw [W.F.start_card] at hh
    have := W.demand
    have := W.equal
    have hZ := W.P.colSpace
    by_cases hc : c = true
    · have hu : (leafReservedColours c draw).card ≤ 2*(marks.card+e) := by
        rw [leafReservedColours,if_pos hc,two_mul]
        exact (card_union_le _ _).trans (Nat.add_le_add (hBig _) (hBig _))
      have := W.marked hc
      omega
    · rw [leafReservedColours,if_neg hc] at hZ
      have := hBig 2
      omega
  have hMissing : W.F.waiting.card - W.F.eligible.card ≤ 11*e := by
    have h := W.F.missed
    have := W.cost
    split at h
    · rename_i hc
      have := W.marked hc
      omega
    · omega
  unfold Front.losses StagePools.deficit
  change _ + (X - _ + (V₀ - _) + _) + _ ≤ _
  omega

theorem LeafStart.budget (W : LeafStart L region marks b c draw old)
    (q leaves : ℕ) (hq : q ≤ 40*denseSlack n b) (hC : L.core.card ≤ denseSlack n b)
    (hL : leaves ≤ denseSlack n b) (hPos : 0 < denseSlack n b) :
    (missedLeafMarks marks W.label draw ∩ W.F.start).card +
      8*(L.small region).card+5+3*q+2*leaves ≤ 150*denseSlack n b := by
  have := W.missed
  have hs : (L.small region).card ≤ L.core.card := card_le_card inter_subset_right
  omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lane Fill -/

section

/-! Insert all remaining groups from the reserved labels and colours. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A J : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}
  {p : ℝ} {d : ZMod n → PathCoin} {X : Finset (ZMod n)}

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1100000 in
theorem repair_many (hn : 6 < n) (hd : repairs p d) (hEarly : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2)
    (hJ : J ⊆ R) (hF : DensePartial T (B.filled J) f)
    (hAl : B.aligned J f) (hGood : ∀ v ∈ J, f v ∈ X)
    (K : Finset V) (hK : K ⊆ R) (hApart : Disjoint K J)
    (hRoom : ((6*(expense d T (B.filled J) f + 6*K.card) : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ g, DensePartial T (B.filled (K ∪ J)) g ∧ (∀ w ∈ B.filled J, g w=f w) ∧
      B.aligned (K ∪ J) g ∧ (∀ v ∈ K ∪ J, g v ∈ X ∪ Y d) ∧
      (B.filled (K ∪ J)).image g ⊆ (B.filled J).image f ∪ Y d ∧
      denseUsedColours T (B.filled (K ∪ J)) g ⊆ denseUsedColours T (B.filled J) f ∪ colours d ∧
      expense d T (B.filled (K ∪ J)) g ≤ expense d T (B.filled J) f + 6*K.card := by
  induction K using Finset.induction_on with
  | empty =>
    rw [empty_union,card_empty,mul_zero,add_zero]
    exact ⟨f,hF,fun _ _ => rfl,hAl,fun v hv => mem_union_left _ (hGood _ hv),
      subset_union_left,subset_union_left,le_rfl⟩
  | @insert v K hNot ih =>
    obtain ⟨hv,hSub⟩ := insert_subset_iff.mp hK
    have hdj : Disjoint K J := hApart.mono_left (subset_insert _ _)
    have hUnion := union_subset hSub hJ
    have hn' : v ∉ K ∪ J := fun h => (mem_union.mp h).elim hNot
      (disjoint_left.mp hApart (mem_insert_self _ _))
    rw [card_insert_of_notMem hNot] at hRoom
    have hPre : ((6*(expense d T (B.filled J) f + 6*K.card) : ℕ):ℝ) ≤
        (n:ℝ)*pathMenuProbability p/2 :=
      (Nat.cast_le.mpr (by omega : 6*(expense d T (B.filled J) f + 6*K.card) ≤
        6*(expense d T (B.filled J) f + 6*(K.card+1)))).trans hRoom
    obtain ⟨g,hG,hKeep,hAl',hGood',hRows,hCols,hFee⟩ := ih hSub hdj hPre
    obtain ⟨x,hL,hC,hLD,hCD⟩ := pick_lane hn hd T S (B.filled (K ∪ J)) g c v (hEarly v hv)
      ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 hFee)).trans hPre)
    obtain ⟨u,hU,hOld,hNew,hX,hY⟩ := B.place _ hUnion v hv hn' g hG x hLD hCD
    rw [insert_union,card_insert_of_notMem hNot]
    refine ⟨u,hU,fun w hw => (hOld w (B.mono subset_union_right hw)).trans (hKeep _ hw),
      B.aligned_next hUnion hv hOld hNew hAl',?_,?_,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · rw [hNew _ (B.member _ hv),B.origin _ hv,add_zero]
        exact mem_union_right _ (hL (laneLabels_mem _ _))
      rw [hOld _ (B.sub hUnion hw)]
      exact hGood' _ hw
    · exact hX.trans (union_subset hRows (hL.trans subset_union_right))
    · exact hY.trans (union_subset hCols (hC.trans subset_union_right))
    · have hFee' := Nat.add_le_add (charge (Y d) hX) (charge (colours d) hY)
      have hl := laneLabels_card hn c x
      have hc : (laneIncoming T S g v x).card ≤ 2 := card_image_le.trans (hEarly _ hv)
      unfold expense at hFee ⊢
      omega

end PathBatch

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lane Run -/

section

/-! Execute one batch, using its matching first and the individual repair catalogue for the leftover vertices. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R A : Finset V} {n : ℕ} [NeZero n] {c : Bool} {f : V → ZMod n}
  {p : ℝ} {d : ZMod n → PathCoin} {X C : Finset (ZMod n)} {q loss : ℕ}

namespace PathBatch

variable (B : PathBatch T S R A c n)

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1000000 in
theorem run (hn : 6 < n) (hd : repairs p d) (hF : DensePartial T S f)
    (H : DenseLeafStage T S R X C q)
    (hSep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (laneLabels c x) (laneLabels c y))
    (hRow : Disjoint (laneSupport c X) (Y d)) (hCol : Disjoint C (colours d))
    (hLoss : q + (S.image f ∩ laneSupport c X).card + (denseUsedColours T S f ∩ C).card ≤ loss)
    (hRoom : ((6*(expense d T S f + 6*loss) : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ g, DensePartial T A g ∧ (∀ w ∈ S, g w=f w) ∧
      B.aligned R g ∧ (∀ v ∈ R, g v ∈ X ∪ Y d) ∧
      A.image g ⊆ S.image f ∪ laneSupport c X ∪ Y d ∧
      denseUsedColours T A g ⊆ denseUsedColours T S f ∪ C ∪ colours d ∧
      expense d T A g ≤ expense d T S f + 6*loss := by
  obtain ⟨D,val,hSub,P,hX,hC,hGap⟩ := H.lane_plan hF hSep
  obtain ⟨g,hG,hOld,hAl,hAt,hU,hW⟩ := B.planned hF hSub val P D (Subset.refl _)
  have hRows : (B.filled D).image g ⊆ S.image f ∪ laneSupport c X := by
    refine hU.trans (union_subset_union (Subset.refl _) ?_)
    intro z hz
    obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨_,hX v hv,hz⟩
  have hCols : denseUsedColours T (B.filled D) g ⊆ denseUsedColours T S f ∪ C := by
    refine hW.trans (union_subset_union (Subset.refl _) ?_)
    intro z hz
    obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hz
    exact hC v hv hz
  have hCost := expense_mono hRows hCols hRow hCol
  have hFee : expense d T (B.filled D) g + 6*(R \ D).card ≤ expense d T S f + 6*loss := by
    rw [card_sdiff_of_subset hSub]
    omega
  obtain ⟨u,hPart,hKeep,hAl',hGood,hRows',hCols',hCost'⟩ :=
    B.repair_many hn hd H.earlier hSub hG hAl (X := X) (fun v hv => by rw [hAt v hv]; exact hX v hv)
      (R \ D) sdiff_subset sdiff_disjoint
      ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 hFee)).trans hRoom)
  rw [sdiff_union_of_subset hSub] at hPart hAl' hGood hRows' hCols' hCost'
  rw [B.finish] at hPart hRows' hCols' hCost'
  exact ⟨u,hPart,fun w hw => (hKeep w (B.initial_sub _ hw)).trans (hOld w hw),hAl',hGood,
    hRows'.trans (union_subset_union hRows (Subset.refl _)),
    hCols'.trans (union_subset_union hCols (Subset.refl _)),hCost'.trans hFee⟩

end PathBatch

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lane Stages -/

section

/-! Compose the path batches. Future blocks are disjoint even after expanding the earlier marked rows. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S R : ℕ → Finset V} {n N : ℕ} [NeZero n] {p : ℝ} {d : ZMod n → PathCoin}
  {X C : ℕ → Finset (ZMod n)} {tag : ℕ → Bool} {short : ℕ → ℕ}

structure LaneSequence (T : SimpleGraph V) [DecidableRel T.Adj] (S R : ℕ → Finset V) (N : ℕ)
    (d : ZMod n → PathCoin) (X C : ℕ → Finset (ZMod n)) (tag : ℕ → Bool) (short : ℕ → ℕ) where
  batch : ∀ i < N, PathBatch T (S i) (R i) (S (i+1)) (tag i) n
  stage : ∀ i < N, DenseLeafStage T (S i) (R i) (X i) (C i) (short i)
  inside : ∀ i < N, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (laneLabels (tag i) x) (laneLabels (tag i) y)
  rows : ∀ i < N, Disjoint (laneSupport (tag i) (X i)) (Y d)
  cols : ∀ i < N, Disjoint (C i) (colours d)
  rowSep : ∀ i j, i < j → j < N → Disjoint (laneSupport (tag i) (X i)) (laneSupport (tag j) (X j))
  colSep : ∀ i j, i < j → j < N → Disjoint (C i) (C j)

namespace LaneSequence

variable (L : LaneSequence T S R N d X C tag short)

include L in
theorem grows {i j} (h : i ≤ j) (hj : j ≤ N) : S i ⊆ S j := by
  induction j, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j _ ih =>
    have B := L.batch j hj
    exact (ih (by omega)).trans (by rw [← B.finish]; exact B.initial_sub _)

theorem earlier {i k} (h : i < k) (hk : k ≤ N) {v} (hv : v ∈ R i) :
    v ∈ S k ∧ (L.batch i (h.trans_le hk)).group v ⊆ S k := by
  let B := L.batch i (h.trans_le hk)
  have hSub : B.group v ⊆ S k :=
    (B.part hv).trans (by rw [B.finish]; exact L.grows h hk)
  exact ⟨hSub (B.member v hv),hSub⟩

theorem keep_fresh {U W D P Q : Finset (ZMod n)} (h : W ⊆ U ∪ D ∪ P)
    (hD : Disjoint D Q) (hP : Disjoint Q P) : W ∩ Q ⊆ U ∩ Q := by
  intro z hz
  obtain ⟨hw,hq⟩ := mem_inter.mp hz
  have hh := (mem_union.mp (h hw)).resolve_right (disjoint_left.mp hP hq)
  exact mem_inter.mpr ⟨(mem_union.mp hh).resolve_right (fun h => disjoint_left.mp hD h hq),hq⟩

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 3500 in
theorem run (hn : 6 < n) (hd : repairs p d) (f : V → ZMod n) (hF : DensePartial T (S 0) f) :
    let loss := denseStageLoss T (S 0) f (fun i => laneSupport (tag i) (X i)) C short
    let spent := fun k => expense d T (S 0) f + 6*(∑ i ∈ range k, loss i)
    ((6*spent N : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2 →
    ∃ g, DensePartial T (S N) g ∧ (∀ w ∈ S 0, g w=f w) ∧
      (∀ i (hi : i < N), (L.batch i hi).aligned (R i) g ∧ (∀ v ∈ R i, g v ∈ X i ∪ Y d)) ∧
      expense d T (S N) g ≤ spent N := by
  intro loss spent hCap
  let rows := fun i => laneSupport (tag i) (X i)
  have hBound (k) (hk : k ≤ N) : spent k ≤ spent N :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 6 (sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun _ _ _ => Nat.zero_le _))) _
  have hRun (k) (hk : k ≤ N) :
      ∃ g, DensePartial T (S k) g ∧ (∀ w ∈ S 0, g w=f w) ∧
        (∀ i (hi : i < k), (L.batch i (hi.trans_le hk)).aligned (R i) g ∧
          (∀ v ∈ R i, g v ∈ X i ∪ Y d)) ∧
        expense d T (S k) g ≤ spent k ∧
        ∀ i, k ≤ i → i < N →
          ((S k).image g ∩ rows i) ⊆ ((S 0).image f ∩ rows i) ∧
          (denseUsedColours T (S k) g ∩ C i) ⊆ (denseUsedColours T (S 0) f ∩ C i) := by
    induction k with
    | zero => exact ⟨f,hF,fun _ _ => rfl,by simp,by simp [spent],fun _ _ _ => ⟨Subset.refl _,Subset.refl _⟩⟩
    | succ k ih =>
      have hk' : k ≤ N := by omega
      obtain ⟨g,hG,hOld,hPrev,hFee,hFuture⟩ := ih hk'
      have hNext : expense d T (S k) g + 6*loss k ≤ spent (k+1) := by
        have he : spent (k+1) = spent k + 6*loss k := by
          simp only [spent,sum_range_succ,Nat.mul_add,Nat.add_assoc]
        rw [he]
        exact Nat.add_le_add_right hFee _
      have hLoss : short k + ((S k).image g ∩ rows k).card +
          (denseUsedColours T (S k) g ∩ C k).card ≤ loss k :=
        Nat.add_le_add (Nat.add_le_add_left (card_le_card (hFuture k le_rfl hk).1) _)
          (card_le_card (hFuture k le_rfl hk).2)
      obtain ⟨u,hU,hKeep,hAl,hGood,hRows,hCols,hCost⟩ :=
        (L.batch k hk).run hn hd hG (L.stage k hk) (L.inside k hk) (L.rows k hk) (L.cols k hk)
          hLoss ((Nat.cast_le.mpr (Nat.mul_le_mul_left 6 (hNext.trans (hBound _ hk)))).trans hCap)
      refine ⟨u,hU,fun w hw => (hKeep _ (L.grows (Nat.zero_le k) hk' hw)).trans (hOld w hw),
        ?_,hCost.trans hNext,?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|ht
        · subst i
          exact ⟨hAl,hGood⟩
        constructor
        · intro v hv w hw
          obtain ⟨hv',hs⟩ := L.earlier ht hk' hv
          rw [hKeep _ (hs hw),hKeep _ hv']
          exact (hPrev i ht).1 _ hv _ hw
        · intro v hv
          rw [hKeep _ (L.earlier ht hk' hv).1]
          exact (hPrev i ht).2 _ hv
      · intro i hi hiN
        have hf := hFuture i (by omega) hiN
        exact ⟨(keep_fresh hRows (L.rowSep _ _ hi hiN) (L.rows _ hiN)).trans hf.1,
          (keep_fresh hCols (L.colSep _ _ hi hiN) (L.cols _ hiN)).trans hf.2⟩
  obtain ⟨g,hG,hKeep,hDone,hCost,_⟩ := hRun N le_rfl
  exact ⟨g,hG,hKeep,hDone,hCost⟩

end LaneSequence

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Pools -/

section

/-! Keep all translates of a marked label apart from ordinary, repaired and previously allocated labels. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {b : ℝ} {d : ZMod n → PathCoin} {U W X : Finset (ZMod n)}
  {P : StagePools n b}

structure PathPools (P : StagePools n b) (d : ZMod n → PathCoin) (U W : Finset (ZMod n)) : Prop where
  marked : P.marked = starts d
  ordinary : P.ordinary = univ \ (labels d ∪ U)
  incoming : P.incoming = univ \ (colours d ∪ W)
  rows : Disjoint U (labels d)
  cols : Disjoint W (colours d)

namespace PathPools

theorem start_support {x : ZMod n} (hx : x ∈ starts d) :
    laneLabels true x ⊆ labels d ∧ Disjoint (laneLabels true x) (Y d) := by
  have h (z) (hz : z ∈ laneLabels true x) :
      z ∈ translates (starts d) densePathLabelSteps := mem_biUnion.mpr ⟨x,hx,hz⟩
  exact ⟨fun z hz => mem_union_left _ (h z hz),
    disjoint_left.mpr fun z hz hy => (mem_filter.mp hy).2.2 (h z hz)⟩

theorem starts_disjoint {x y : ZMod n} (hx : x ∈ starts d) (hy : y ∈ starts d) (hne : x ≠ y) :
    Disjoint (laneLabels true x) (laneLabels true y) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,he⟩ := mem_image.mp hz'
  exact hne (retained_translate_injective (mem_filter.mp hx).2 (mem_filter.mp hy).2 ha hb he.symm).1

theorem make (hR : Disjoint U (labels d)) (hZ : Disjoint W (colours d))
    (hF : FourierBound (starts d) (2*(n:ℝ)^(1/2+b)))
    (hV : FourierBound (univ \ (labels d ∪ U)) (2*(n:ℝ)^(1/2+b)))
    (hC : FourierBound (univ \ (colours d ∪ W)) (2*(n:ℝ)^(1/2+b))) :
    ∃ P : StagePools n b, PathPools P d U W := by
  have h : Disjoint (starts d) (univ \ (labels d ∪ U)) := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp hy).2 (mem_union_left _ ((start_support hx).1 (laneLabels_mem true x)))
  exact ⟨⟨_,_,_,h,hF,hV,hC⟩,rfl,rfl,rfl,hR,hZ⟩

variable (D : PathPools P d U W)

include D

theorem ordinary_free {x} (hx : x ∈ P.labels false) : x ∉ labels d ∪ U := by
  change x ∈ P.ordinary at hx
  rw [D.ordinary] at hx
  exact (mem_sdiff.mp hx).2

theorem hit {x} (hx : x ∈ P.labels true) : x ∈ starts d := by
  change x ∈ P.marked at hx
  rwa [← D.marked]

theorem apart {c e} {x y} (hx : x ∈ P.labels c) (hy : y ∈ P.labels e) (hne : x ≠ y) :
    Disjoint (laneLabels c x) (laneLabels e y) := by
  have hFalse (u : ZMod n) : laneLabels false u = {u} := by simp [laneLabels,laneSteps]
  cases c <;> cases e
  · simp [hFalse,hne]
  · rw [hFalse,disjoint_singleton_left]
    exact fun h => D.ordinary_free hx (mem_union_left _ ((start_support (D.hit hy)).1 h))
  · rw [hFalse,disjoint_singleton_right]
    exact fun h => D.ordinary_free hy (mem_union_left _ ((start_support (D.hit hx)).1 h))
  · exact starts_disjoint (D.hit hx) (D.hit hy) hne

theorem reserve {c} (hX : X ⊆ P.labels c) :
    Disjoint (laneSupport c X) (Y d) ∧ Disjoint U (laneSupport c X) := by
  have h (z) (hz : z ∈ laneSupport c X) : z ∉ Y d ∧ z ∉ U := by
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
    cases c
    · have he : z = x := by simpa [laneLabels,laneSteps] using hz
      subst z
      have hv := D.ordinary_free (hX hx)
      exact ⟨fun h => hv (mem_union_left _ (mem_union_right _ h)),fun h => hv (mem_union_right _ h)⟩
    · have hf := start_support (D.hit (hX hx))
      exact ⟨disjoint_left.mp hf.2 hz,disjoint_right.mp D.rows (hf.1 hz)⟩
  exact ⟨disjoint_left.mpr (fun z hz => (h _ hz).1),disjoint_right.mpr (fun z hz => (h _ hz).2)⟩

theorem incoming_free (hX : X ⊆ P.incoming) : Disjoint X (colours d) ∧ Disjoint W X := by
  rw [D.incoming] at hX
  exact ⟨disjoint_left.mpr fun _ h hh => (mem_sdiff.mp (hX h)).2 (mem_union_left _ hh),
    disjoint_right.mpr fun _ h hh => (mem_sdiff.mp (hX h)).2 (mem_union_right _ hh)⟩

theorem expanded_disjoint {c e} {X' : Finset (ZMod n)}
    (hX : X ⊆ P.labels c) (hX' : X' ⊆ P.labels e) (hh : Disjoint X X') :
    Disjoint (laneSupport c X) (laneSupport e X') := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp hz'
  exact disjoint_left.mp (D.apart (hX hx) (hX' hy)
    (fun he => disjoint_left.mp hh hx (he.symm ▸ hy))) hz hz'

end PathPools

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Counts -/

section

/-! The four- and three-term expansions have the same starting set. Each colour start supplies two distinct sites. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n m e : ℕ} [NeZero n] {d : ZMod n → PathCoin}

namespace PathDraw

theorem count_translates {s t U : Finset (ZMod n)} {mark : ZMod n → Bool}
    (h : ∀ x ∈ s, retainedMark U mark x) (ht : t ⊆ U) :
    (translates s t).card = s.card*t.card := by
  have hA (x : ZMod n) : (t.image (x+·)).card = t.card := card_image_of_injective _ (add_right_injective _)
  unfold translates
  rw [card_biUnion]
  · simp only [hA,sum_const,smul_eq_mul]
  intro x hx y hy he
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hz'
  exact he (retained_translate_injective (h _ hx) (h _ hy) (ht ha) (ht hb) hb'.symm).1

theorem label_count (d : ZMod n → PathCoin) (hn : 6 < n) :
    (sample d 0).card = 3*(starts d).card ∧
    (labels d).card ≤ 4*(starts d).card + (Y d).card := by
  have h (x) (hx : x ∈ starts d) : retainedMark densePathLabelSteps (fun u => (d u).1) x :=
    (mem_filter.mp hx).2
  obtain ⟨hl,hu,_⟩ := densePathStep_cards hn
  constructor
  · change (translates (starts d) densePathUsedSteps).card = _
    rw [count_translates h densePathUsedSteps_subset,hu,mul_comm]
  · change (translates (starts d) densePathLabelSteps ∪ Y d).card ≤ _
    apply (card_union_le _ _).trans
    rw [count_translates h (Subset.refl _),hl,mul_comm]

theorem colour_count (d : ZMod n → PathCoin) (hn : 6 < n) :
    (colours d).card = 2*(Z d).card := by
  have h (x) (hx : x ∈ Z d) : retainedMark densePathColorSteps (fun u => (d u).2.2) x :=
    (mem_filter.mp hx).2
  change (translates (Z d) densePathColorSteps).card = _
  rw [count_translates h (Subset.refl _),(densePathStep_cards hn).2.2,mul_comm]

structure Sizes (d : ZMod n → PathCoin) (m e : ℕ) : Prop where
  few : (starts d).card ≤ m+e
  many : m ≤ (starts d).card+e
  rows : (labels d).card ≤ 7*m+5*e
  cols : (colours d).card ≤ 6*m+2*e
  plentiful : 6*m ≤ (colours d).card+2*e

theorem sizes (hn : 6 < n) (hSize : ∀ i, |((sample d i).card:ℝ) - ((3*m:ℕ):ℝ)| ≤ (n:ℝ)^(3/5:ℝ))
    (hE : (n:ℝ)^(3/5:ℝ) ≤ e) : Sizes d m e := by
  have hu (i) : (sample d i).card ≤ 3*m + e := by
    have hh := (abs_le.mp ((hSize i).trans hE)).2
    exact_mod_cast (show ((sample d i).card:ℝ) ≤ ((3*m:ℕ):ℝ) + e by linarith)
  have hl (i) : 3*m ≤ (sample d i).card+e := by
    have hh := (abs_le.mp ((hSize i).trans hE)).1
    exact_mod_cast (show ((3*m:ℕ):ℝ) ≤ ((sample d i).card:ℝ)+e by linarith)
  obtain ⟨h0,hr⟩ := label_count d hn
  have h2 := colour_count d hn
  have hy : (Y d).card ≤ 3*m+e := hu 1
  have hz : (Z d).card ≤ 3*m+e := hu 2
  have hz' : 3*m ≤ (Z d).card+e := hl 2
  have := hu 0
  have := hl 0
  constructor <;> omega

end PathDraw

end

end Lax902677Proofs.CompactDense

end
