import Lax902677Proofs.Core.RankPartition
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Zip
import Mathlib.Tactic

/-! ## Child Matching -/

section

/-! Match children across opposite parents, using leaves for all provider
core children and keeping exact counts of the unmatched shifts. -/

namespace Lax902677Proofs.Compact

structure ChildPacking {A : Type*} (left right : List A) where
  pairs : List (A × A)
  leftRest : List A
  rightRest : List A
  left_perm : ((pairs.map Prod.fst) ++ leftRest).Perm left
  right_perm : ((pairs.map Prod.snd) ++ rightRest).Perm right
  left_or_right_empty : leftRest = [] ∨ rightRest = []

def maximalChildPacking {A : Type*} (left right : List A) : ChildPacking left right := by
  let n := min left.length right.length
  let first := left.take n
  let second := right.take n
  let pairs := first.zip second
  have hFirst : first.length = n := by simp [first, n]
  have hSecond : second.length = n := by simp [second, n]
  have hRow : pairs.map Prod.fst = first := List.map_fst_zip (hFirst.trans hSecond.symm).le
  have hCol : pairs.map Prod.snd = second := List.map_snd_zip (hSecond.trans hFirst.symm).le
  refine ⟨pairs, left.drop n, right.drop n, ?_, ?_, ?_⟩
  · rw [hRow]
    exact List.Perm.of_eq (List.take_append_drop _ _)
  · rw [hCol]
    exact List.Perm.of_eq (List.take_append_drop _ _)
  · unfold n
    by_cases h : left.length ≤ right.length
    · exact Or.inl (by simp [Nat.min_eq_left h])
    · exact Or.inr (by simp [Nat.min_eq_right (Nat.le_of_not_ge h)])

namespace ChildPacking

variable {A : Type*} {left right : List A} (packing : ChildPacking left right)

theorem remainder_difference :
    (packing.leftRest.length : ℤ) - packing.rightRest.length = (left.length : ℤ) - right.length := by
  have hL := packing.left_perm.length_eq
  have hR := packing.right_perm.length_eq
  simp only [List.length_append, List.length_map] at hL hR
  omega

theorem nonnegative_side_only (hOrder : right.length ≤ left.length) : packing.rightRest = [] := by
  rcases packing.left_or_right_empty with h | h
  · have hDiff := packing.remainder_difference
    rw [h] at hDiff
    have hEmpty : packing.rightRest.length = 0 := by simp at hDiff; omega
    exact List.length_eq_zero_iff.mp hEmpty
  · exact h

private theorem sum_constant (xs : List A) (a : ℤ) : (xs.map (fun _ => a)).sum = xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.cast_add]; ring

/-- The unmatched arrows carry exactly the weighted difference, including
when the two parents first reserve equal numbers of leaves. -/
theorem remainder_shift (a : ℤ) :
    (packing.leftRest.map (fun _ => a)).sum + (packing.rightRest.map (fun _ => -a)).sum =
      a * ((left.length : ℤ) - right.length) := by
  rw [sum_constant, sum_constant, ← packing.remainder_difference]
  ring

end ChildPacking

structure ProviderChildPacking {A : Type*} (leftCore leftLeaf rightCore rightLeaf : List A) where
  packing : ChildPacking (leftCore ++ leftLeaf) (rightCore ++ rightLeaf)
  leftCore_paired : ∀ x ∈ leftCore, ∃ y ∈ rightLeaf, (x, y) ∈ packing.pairs
  rightCore_paired : ∀ y ∈ rightCore, ∃ x ∈ leftLeaf, (x, y) ∈ packing.pairs
  leftRest_leaf : ∀ x ∈ packing.leftRest, x ∈ leftLeaf
  rightRest_leaf : ∀ x ∈ packing.rightRest, x ∈ rightLeaf

/-- Match all core children to distinct leaves on the opposite side first,
then pair as many of the remaining leaves as possible. -/
def providerChildPacking {A : Type*} (leftCore leftLeaf rightCore rightLeaf : List A)
    (hLeft : leftCore.length ≤ rightLeaf.length) (hRight : rightCore.length ≤ leftLeaf.length) :
    ProviderChildPacking leftCore leftLeaf rightCore rightLeaf := by
  let leftChosen := leftLeaf.take rightCore.length
  let rightChosen := rightLeaf.take leftCore.length
  let leftRemaining := leftLeaf.drop rightCore.length
  let rightRemaining := rightLeaf.drop leftCore.length
  let fromLeft := leftCore.zip rightChosen
  let fromRight := leftChosen.zip rightCore
  let remainingPacking := maximalChildPacking leftRemaining rightRemaining
  have hL : leftChosen.length = rightCore.length := by simp [leftChosen, Nat.min_eq_left hRight]
  have hR : rightChosen.length = leftCore.length := by simp [rightChosen, Nat.min_eq_left hLeft]
  have hLL : fromLeft.map Prod.fst = leftCore := List.map_fst_zip hR.ge
  have hLR : fromLeft.map Prod.snd = rightChosen := List.map_snd_zip hR.le
  have hRL : fromRight.map Prod.fst = leftChosen := List.map_fst_zip hL.le
  have hRR : fromRight.map Prod.snd = rightCore := List.map_snd_zip hL.ge
  let packing : ChildPacking (leftCore ++ leftLeaf) (rightCore ++ rightLeaf) :=
    { pairs := fromLeft ++ fromRight ++ remainingPacking.pairs
      leftRest := remainingPacking.leftRest
      rightRest := remainingPacking.rightRest
      left_perm := by
        simp only [List.map_append, hLL, hRL, List.append_assoc]
        simpa only [List.append_assoc, leftChosen, leftRemaining, List.take_append_drop] using
          List.Perm.append_left (leftCore ++ leftChosen) remainingPacking.left_perm
      right_perm := by
        simp only [List.map_append, hLR, hRR, List.append_assoc]
        refine ((List.perm_append_comm_assoc _ _ _).trans ?_)
        simpa only [List.append_assoc, rightChosen, rightRemaining, List.take_append_drop] using
          List.Perm.append_left (rightCore ++ rightChosen) remainingPacking.right_perm
      left_or_right_empty := remainingPacking.left_or_right_empty }
  refine ⟨packing, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hLL] at hx
    obtain ⟨⟨u, y⟩, h, rfl⟩ := List.mem_map.mp hx
    refine ⟨y, List.mem_of_mem_take (List.of_mem_zip h).2, ?_⟩
    exact List.mem_append_left _ (List.mem_append_left _ h)
  · intro y hy
    rw [← hRR] at hy
    obtain ⟨⟨x, v⟩, h, rfl⟩ := List.mem_map.mp hy
    refine ⟨x, List.mem_of_mem_take (List.of_mem_zip h).1, ?_⟩
    exact List.mem_append_left _ (List.mem_append_right _ h)
  · intro x hx
    exact List.mem_of_mem_drop (remainingPacking.left_perm.mem_iff.mp (List.mem_append_right _ hx))
  · intro x hx
    exact List.mem_of_mem_drop (remainingPacking.right_perm.mem_iff.mp (List.mem_append_right _ hx))

end Lax902677Proofs.Compact

end

/-! ## Ranked Child Packing -/

section

/-! Charge the remaining children after opposite matching to their original
rank weights. Removing equal reserves leaves the weighted difference unchanged. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

structure ReservedChildPacking (T : Type*) (weight : ℕ → ℕ) (pair : ℕ × ℕ) where
  reserve : ℕ
  left : List T
  right : List T
  leftWeight : left.length + reserve = weight pair.1
  rightWeight : right.length + reserve = weight pair.2
  packing : ChildPacking left right

namespace ReservedChildPacking

variable {T : Type*} {weight : ℕ → ℕ} {pair : ℕ × ℕ} (P : ReservedChildPacking T weight pair)

def unmatchedShifts (magnitude : ℤ) : List ℤ :=
  (P.packing.leftRest.map (fun _ => magnitude)) ++ (P.packing.rightRest.map (fun _ => -magnitude))

theorem unmatchedShifts_pos (hOrder : weight pair.2 ≤ weight pair.1) {magnitude : ℤ} (hm : 0 < magnitude) :
    ∀ a ∈ P.unmatchedShifts magnitude, 0 < a := by
  have hl : P.right.length ≤ P.left.length := by have := P.leftWeight; have := P.rightWeight; omega
  have h := P.packing.nonnegative_side_only hl
  simp only [unmatchedShifts, h, List.map_nil, List.append_nil]
  rintro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact hm

theorem unmatchedShifts_sum (magnitude : ℤ) : (P.unmatchedShifts magnitude).sum =
    magnitude * ((weight pair.1 : ℤ) - (weight pair.2 : ℤ)) := by
  have hL := Int.ofNat_inj.mpr P.leftWeight
  have hR := Int.ofNat_inj.mpr P.rightWeight
  push_cast at hL hR
  rw [unmatchedShifts, List.sum_append, P.packing.remainder_shift,
    show (P.left.length : ℤ) - P.right.length = (weight pair.1 : ℤ) - weight pair.2 by omega]

end ReservedChildPacking

namespace GroupedRankPairs

variable {Index T : Type*} [Fintype Index] {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}
variable (P : GroupedRankPairs classes exceptions L) (weight : ℕ → ℕ)
variable (plan : ∀ pair : P.pairs, ReservedChildPacking T weight pair.val) (magnitude : ℕ → ℤ)

noncomputable def unmatchedChildrenShifts : List ℤ :=
  P.pairs.attach.toList.flatMap (fun p => (plan p).unmatchedShifts (magnitude p.val.1))

theorem unmatchedChildrenShifts_pos (hOrder : Antitone weight) (hMag : ∀ p ∈ P.pairs, 0 < magnitude p.1) :
    ∀ a ∈ P.unmatchedChildrenShifts weight plan magnitude, 0 < a := by
  intro a ha
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp ha
  exact (plan p).unmatchedShifts_pos (hOrder (P.rankBounds p.val p.property).2.1.le) (hMag p.val p.property) a hp

private theorem sum_flatMap_int {A : Type*} (xs : List A) (f : A → List ℤ) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem unmatchedChildrenShifts_sum :
    (P.unmatchedChildrenShifts weight plan magnitude).sum =
      ∑ p ∈ P.pairs, magnitude p.1 * ((weight p.1 : ℤ) - weight p.2) := by
  rw [unmatchedChildrenShifts, sum_flatMap_int, Finset.sum_map_toList]
  simp only [ReservedChildPacking.unmatchedShifts_sum]
  exact P.pairs.sum_attach (fun p => magnitude p.1 * ((weight p.1 : ℤ) - weight p.2))

theorem unmatchedChildrenShifts_bound (hOrder : Antitone weight) (hLast : weight (L + 1) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hMag : ∀ p ∈ P.pairs, (magnitude p.1 : ℝ) ≤ C * p.1) :
    ((P.unmatchedChildrenShifts weight plan magnitude).sum : ℝ) ≤
      ((Fintype.card Index + exceptions.card : ℕ) : ℝ) * C * ∑ r ∈ Finset.Ico 1 (L + 1), (weight r : ℝ) := by
  rw [P.unmatchedChildrenShifts_sum weight plan magnitude]
  push_cast
  simpa only [Nat.cast_add] using P.weighted_surplus (fun r => (weight r : ℝ)) (fun r => (magnitude r : ℝ))
    (fun a b hab => by change (weight b : ℝ) ≤ (weight a : ℝ); exact_mod_cast hOrder hab)
    (by simp [hLast]) hC hMag

end GroupedRankPairs

end Lax902677Proofs.Compact

end

/-! ## Light Surplus -/

section

/-! Only the two heavy bipartition classes contribute to the unmatched
leaf shift budget. The forced singleton vertices have weight zero. -/

namespace Lax902677Proofs.Compact.GroupedRankPairs

open Lax902677Proofs.Opposite
open scoped BigOperators

variable {Index : Type*} [Fintype Index] {classes : Index → Finset ℕ}
  {exceptions : Finset ℕ} {L : ℕ} (P : GroupedRankPairs classes exceptions L)

theorem weighted_surplus_zero_exceptions
    (w a : ℕ → ℝ) (hW : Antitone w) (hLast : w (L+1) = 0)
    (hExceptions : ∀ r ∈ exceptions, w r = 0)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ p ∈ P.pairs, a p.1 ≤ C*p.1) :
    ∑ p ∈ P.pairs, a p.1*(w p.1-w p.2) ≤
      (Fintype.card Index : ℝ)*C* ∑ r ∈ Finset.Ico 1 (L+1), w r := by
  classical
  let genuine := P.pairs.filter (fun p => p.1 ∉ exceptions)
  have hSubset : genuine ⊆ P.pairs := Finset.filter_subset _ _
  have hSmall (r : ℕ) : (crossingAt genuine r).card ≤ Fintype.card Index := by
    have hSub : crossingAt genuine r ⊆
        Finset.univ.biUnion (fun i => crossingAt (P.classPairs i).pairs r) := by
      intro p hp
      obtain ⟨hp',hb⟩ := Finset.mem_filter.mp hp
      obtain ⟨hPair,hNo⟩ := Finset.mem_filter.mp hp'
      rcases (P.source p).mp hPair with ⟨i,hi⟩|⟨he,_⟩
      · exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,hb⟩⟩
      · exact (hNo he).elim
    apply (Finset.card_le_card hSub).trans
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Index, 1 := Finset.sum_le_sum (fun i _ => (P.classPairs i).at_most_one_crossing r)
      _ = _ := by simp
  have hSum : ∑ p ∈ genuine, a p.1*(w p.1-w p.2) =
      ∑ p ∈ P.pairs, a p.1*(w p.1-w p.2) := by
    apply Finset.sum_subset hSubset
    intro p hp hn
    have ht : p.1 ∈ exceptions := by
      by_contra ht
      exact hn (Finset.mem_filter.mpr ⟨hp,ht⟩)
    have h₂ := P.rankBounds p hp
    have hh₁ := hW h₂.2.1.le
    have hh₂ := hW h₂.2.2
    rw [hExceptions _ ht] at hh₁
    rw [hLast] at hh₂
    have hZero : w p.2 = 0 := le_antisymm hh₁ hh₂
    simp [hExceptions _ ht,hZero]
  rw [← hSum]
  apply weighted_pair_surplus L (Fintype.card Index) genuine _ _ w a hW hLast hC
    (fun p hp => hA p (hSubset hp))
  · intro p hp
    obtain ⟨h1,h2,h3⟩ := P.rankBounds p (hSubset hp)
    exact ⟨h1,h2.le,h3⟩
  · exact fun r _ => hSmall r

theorem unmatched_leaf_shifts_bound_zero_exceptions {Leaf : Type*} (weight : ℕ → ℕ)
    (plan : ∀ pair : P.pairs, ReservedChildPacking Leaf weight pair.val)
    (magnitude : ℕ → ℤ) (hOrder : Antitone weight) (hLast : weight (L+1) = 0)
    (hNone : ∀ r ∈ exceptions, weight r = 0) {C : ℝ} (hC : 0 ≤ C)
    (hMag : ∀ p ∈ P.pairs, (magnitude p.1:ℝ) ≤ C*p.1) :
    ((P.unmatchedChildrenShifts weight plan magnitude).sum:ℝ) ≤
      (Fintype.card Index : ℝ)*C* ∑ r ∈ Finset.Ico 1 (L+1), (weight r:ℝ) := by
  rw [P.unmatchedChildrenShifts_sum weight plan magnitude]
  push_cast
  exact P.weighted_surplus_zero_exceptions (fun r => (weight r:ℝ)) (fun r => (magnitude r:ℝ))
    (fun a b hab => by change (weight b:ℝ) ≤ (weight a:ℝ); exact_mod_cast hOrder hab)
    (by simp [hLast])
    (fun r hr => by simp [hNone r hr]) hC hMag

end Lax902677Proofs.Compact.GroupedRankPairs

end

/-! ## Ordinary Leaf Packing -/

section

/-! Pack the actual leaves of each heavy opposite pair and retain their
graph shifts and complete vertex inventory. -/

namespace Lax902677Proofs.Compact.ReservedChildPacking

variable {V : Type*} {weight : ℕ → ℕ} {pair : ℕ × ℕ}
  (P : ReservedChildPacking V weight pair)

def matched : List V := P.packing.pairs.flatMap (fun (u,v) => [u,v])

def unmatched : List V := P.packing.leftRest ++ P.packing.rightRest

theorem complete_inventory : (P.unmatched ++ P.matched).Perm (P.left ++ P.right) := by
  classical
  have hCount (a : V) (pairs : List (V × V)) :
      (pairs.flatMap (fun (u,v) => [u,v])).count a =
        (pairs.map Prod.fst).count a+(pairs.map Prod.snd).count a := by
    induction pairs with
    | nil => simp
    | cons q rest ih =>
      rcases q with ⟨u,v⟩
      simp only [List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,List.count_nil,ih]
      omega
  apply List.perm_iff_count.mpr
  intro a
  have hL := List.perm_iff_count.mp P.packing.left_perm a
  have hR := List.perm_iff_count.mp P.packing.right_perm a
  simp only [unmatched,matched,List.count_append,hCount] at hL hR ⊢
  omega

theorem unmatched_actual_shifts (shift : V → ℤ) (magnitude : ℤ)
    (hLeft : ∀ v ∈ P.left, shift v = magnitude)
    (hRight : ∀ v ∈ P.right, shift v = -magnitude) :
    P.unmatched.map shift = P.unmatchedShifts magnitude := by
  unfold unmatched unmatchedShifts
  rw [List.map_append]
  congr 1
  · exact List.map_congr_left (fun v hv =>
      hLeft v (P.packing.left_perm.mem_iff.mp (List.mem_append_right _ hv)))
  · exact List.map_congr_left (fun v hv =>
      hRight v (P.packing.right_perm.mem_iff.mp (List.mem_append_right _ hv)))

theorem matched_actual_shifts (shift : V → ℤ) (magnitude : ℤ)
    (hLeft : ∀ v ∈ P.left, shift v = magnitude)
    (hRight : ∀ v ∈ P.right, shift v = -magnitude) :
    P.matched.map shift = (List.replicate P.packing.pairs.length [magnitude,-magnitude]).flatten := by
  have hPair (r : V × V) (hr : r ∈ P.packing.pairs) : [shift r.1,shift r.2] = [magnitude,-magnitude] := by
    rw [hLeft r.1 (P.packing.left_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem hr))),
      hRight r.2 (P.packing.right_perm.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem hr)))]
  rw [matched,List.map_flatMap]
  have hEq : P.packing.pairs.map (fun r => [shift r.1,shift r.2]) =
      List.replicate P.packing.pairs.length [magnitude,-magnitude] := by
    rw [← List.map_const]
    exact List.map_congr_left hPair
  rw [List.flatMap_def,← hEq]
  congr 1

end Lax902677Proofs.Compact.ReservedChildPacking

namespace Lax902677Proofs.Compact.GroupedRankPairs

variable {Index V : Type*} [Fintype Index] [DecidableEq V] {classes : Index → Finset ℕ}
  {exceptions : Finset ℕ} {L : ℕ} (P : GroupedRankPairs classes exceptions L)

noncomputable def leafPack (pool : ℕ → Finset V) (p : P.pairs) :
    ReservedChildPacking V (fun r => (pool r).card) p.val where
  reserve := 0
  left := (pool p.val.1).toList
  right := (pool p.val.2).toList
  leftWeight := by simp
  rightWeight := by simp
  packing := maximalChildPacking _ _

noncomputable def unmatchedLeaves (pool : ℕ → Finset V) : List V :=
  P.pairs.attach.toList.flatMap (fun p => (P.leafPack pool p).unmatched)

noncomputable def matchedLeaves (pool : ℕ → Finset V) : List V :=
  P.pairs.attach.toList.flatMap (fun p => (P.leafPack pool p).matched)

noncomputable def matchedMagnitudes (pool : ℕ → Finset V) (magnitude : ℕ → ℤ) : List ℤ :=
  P.pairs.attach.toList.flatMap (fun p =>
    List.replicate (P.leafPack pool p).packing.pairs.length (magnitude p.val.1))

theorem packed_leaf_graph_shifts (pool : ℕ → Finset V) (magnitude : ℕ → ℤ) (shift : V → ℤ)
    (hLeft : ∀ p : P.pairs, ∀ v ∈ pool p.val.1, shift v = magnitude p.val.1)
    (hRight : ∀ p : P.pairs, ∀ v ∈ pool p.val.2, shift v = -magnitude p.val.1) :
    (P.unmatchedLeaves pool).map shift =
      P.unmatchedChildrenShifts (fun r => (pool r).card) (P.leafPack pool) magnitude ∧
      (P.matchedLeaves pool).map shift =
        ((P.matchedMagnitudes pool magnitude).map (fun a => [a,-a])).flatten := by
  constructor
  · rw [unmatchedLeaves,List.map_flatMap,unmatchedChildrenShifts]
    apply List.flatMap_congr
    intro p hp
    exact (P.leafPack pool p).unmatched_actual_shifts shift _ (fun v h => hLeft _ v (Finset.mem_toList.mp h))
      (fun v h => hRight _ v (Finset.mem_toList.mp h))
  · simp only [matchedLeaves,matchedMagnitudes,List.map_flatMap,List.flatten_eq_flatMap]
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro p hp
    rw [(P.leafPack pool p).matched_actual_shifts shift _ (fun v h => hLeft _ v (Finset.mem_toList.mp h))
      (fun v h => hRight _ v (Finset.mem_toList.mp h)),List.map_replicate,List.flatMap_id]

theorem packed_leaf_inventory (pool : ℕ → Finset V)
    (hEmpty : ∀ r, r ∉ Finset.Icc 1 L → pool r = ∅)
    (hDisjoint : ∀ r s, r ≠ s → Disjoint (pool r) (pool s)) :
    ((P.unmatchedLeaves pool) ++ (P.matchedLeaves pool)).Perm
      ((Finset.Icc 1 L).toList.flatMap (fun r => (pool r).toList)) ∧
    ((P.unmatchedLeaves pool) ++ (P.matchedLeaves pool)).Nodup := by
  classical
  let rankPools (p : P.pairs) := (pool p.val.1).toList ++ (pool p.val.2).toList
  let all := P.pairs.attach.toList
  let target := (Finset.Icc 1 L).toList.flatMap (fun r => (pool r).toList)
  have hPair : (P.unmatchedLeaves pool ++ P.matchedLeaves pool).Perm (all.flatMap rankPools) := by
    have h := List.flatMap_append_perm all
      (fun p => (P.leafPack pool p).unmatched) (fun p => (P.leafPack pool p).matched)
    exact h.trans (List.Perm.flatMap_left _ (fun p _ => (P.leafPack pool p).complete_inventory))
  have hNodup : (all.flatMap rankPools).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => ?_,P.pairs.attach.nodup_toList.imp (fun {a b} h => ?_)⟩
    · have hNe := (P.rankBounds p.val p.property).2.1.ne
      apply List.nodup_append.mpr
      exact ⟨(pool p.val.1).nodup_toList,(pool p.val.2).nodup_toList,
        fun x hx y hy he => Finset.disjoint_left.mp (hDisjoint _ _ hNe)
          (Finset.mem_toList.mp hx) (he ▸ Finset.mem_toList.mp hy)⟩
    · intro x hx hy
      change x ∈ (pool a.val.1).toList ++ (pool a.val.2).toList at hx
      change x ∈ (pool b.val.1).toList ++ (pool b.val.2).toList at hy
      have getRank (p : P.pairs) (hx : x ∈ rankPools p) :
          ∃ r ∈ Finset.Icc 1 L, x ∈ pool r ∧ (p.val.1 = r ∨ p.val.2 = r) := by
        rcases List.mem_append.mp hx with ha|hb
        · have ha' := Finset.mem_toList.mp ha
          have hR : p.val.1 ∈ Finset.Icc 1 L := by
            by_contra hn
            simpa [hEmpty _ hn] using ha'
          exact ⟨p.val.1,hR,ha',Or.inl rfl⟩
        · have hb' := Finset.mem_toList.mp hb
          have hR : p.val.2 ∈ Finset.Icc 1 L := by
            by_contra hn
            simpa [hEmpty _ hn] using hb'
          exact ⟨p.val.2,hR,hb',Or.inr rfl⟩
      obtain ⟨r,hr,hxr,hA⟩ := getRank a hx
      obtain ⟨s,_,hxs,hB⟩ := getRank b hy
      have he : r = s := by
        by_contra hn
        exact Finset.disjoint_left.mp (hDisjoint r s hn) hxr hxs
      subst s
      obtain ⟨p,_,hUnique⟩ := P.cover r hr
      exact h (Subtype.ext ((hUnique _ ⟨a.property,hA⟩).trans (hUnique _ ⟨b.property,hB⟩).symm))
  have hTarget : target.Nodup := by
    apply List.nodup_flatMap.mpr
    exact ⟨fun r _ => (pool r).nodup_toList, (Finset.Icc 1 L).nodup_toList.imp
      (fun {a b} h x hx hy => Finset.disjoint_left.mp (hDisjoint a b h)
        (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy))⟩
  refine ⟨hPair.trans ((List.perm_ext_iff_of_nodup hNodup hTarget).mpr ?_),hPair.nodup_iff.mpr hNodup⟩
  intro x
  simp only [target,List.mem_flatMap,Finset.mem_toList]
  constructor
  · rintro ⟨p,_,hp⟩
    change x ∈ (pool p.val.1).toList ++ (pool p.val.2).toList at hp
    rcases List.mem_append.mp hp with ha|hb
    · have ha' := Finset.mem_toList.mp ha
      exact ⟨p.val.1,by by_contra hn; simpa [hEmpty _ hn] using ha',ha'⟩
    · have hb' := Finset.mem_toList.mp hb
      exact ⟨p.val.2,by by_contra hn; simpa [hEmpty _ hn] using hb',hb'⟩
  · rintro ⟨r,hr,hx⟩
    obtain ⟨p,⟨hp,hContains⟩,_⟩ := P.cover r hr
    refine ⟨⟨p,hp⟩,by simp [all],?_⟩
    change x ∈ (pool p.1).toList ++ (pool p.2).toList
    rw [List.mem_append]
    exact hContains.elim (fun h => Or.inl (Finset.mem_toList.mpr (h.symm ▸ hx)))
      (fun h => Or.inr (Finset.mem_toList.mpr (h.symm ▸ hx)))

end Lax902677Proofs.Compact.GroupedRankPairs

end

/-! ## Matched Children -/

section

/-! Separate the matched children by role. Core-core matches request two
returns, core-leaf matches use an immediate return, and leaf-leaf matches
remain available as opposite cycles. -/

namespace Lax902677Proofs.Compact

inductive MatchedChildren (Core Leaf : Type*) where
  | coreCore (left right : Core)
  | coreLeaf (left : Core) (right : Leaf)
  | leafCore (left : Leaf) (right : Core)
  | leafLeaf (left right : Leaf)

namespace MatchedChildren

variable {Core Leaf : Type*}

def classify : (Core ⊕ Leaf) × (Core ⊕ Leaf) → MatchedChildren Core Leaf
  | (.inl l, .inl r) => .coreCore l r
  | (.inl l, .inr r) => .coreLeaf l r
  | (.inr l, .inl r) => .leafCore l r
  | (.inr l, .inr r) => .leafLeaf l r

def left : MatchedChildren Core Leaf → Core ⊕ Leaf
  | .coreCore l _ => .inl l
  | .coreLeaf l _ => .inl l
  | .leafCore l _ => .inr l
  | .leafLeaf l _ => .inr l

def right : MatchedChildren Core Leaf → Core ⊕ Leaf
  | .coreCore _ r => .inl r
  | .coreLeaf _ r => .inr r
  | .leafCore _ r => .inl r
  | .leafLeaf _ r => .inr r

@[simp] theorem left_classify (p : (Core ⊕ Leaf) × (Core ⊕ Leaf)) : left (classify p) = p.1 := by
  rcases p with ⟨a | a, b | b⟩ <;> rfl

@[simp] theorem right_classify (p : (Core ⊕ Leaf) × (Core ⊕ Leaf)) : right (classify p) = p.2 := by
  rcases p with ⟨a | a, b | b⟩ <;> rfl

def coreVertices : MatchedChildren Core Leaf → List Core
  | .coreCore l r => [l, r]
  | .coreLeaf l _ => [l]
  | .leafCore _ r => [r]
  | .leafLeaf _ _ => []

def directLeaves : MatchedChildren Core Leaf → List Leaf
  | .coreCore _ _ => []
  | .coreLeaf _ r => [r]
  | .leafCore l _ => [l]
  | .leafLeaf _ _ => []

def cycleLeaves : MatchedChildren Core Leaf → List Leaf
  | .leafLeaf l r => [l, r]
  | _ => []

def coreVertex : Core ⊕ Leaf → Option Core := Sum.elim some (fun _ => none)

def leafVertex : Core ⊕ Leaf → Option Leaf := Sum.elim (fun _ => none) some

private theorem with_coreVertices (p : MatchedChildren Core Leaf) :
    p.coreVertices = [p.left, p.right].filterMap coreVertex := by
  cases p <;> rfl

private theorem with_leafVertices (p : MatchedChildren Core Leaf) :
    p.directLeaves ++ p.cycleLeaves = [p.left, p.right].filterMap leafVertex := by
  cases p <;> rfl

private theorem flatMap_left_right {A : Type*} (pairs : List A) (left right : A → Core ⊕ Leaf) :
    (pairs.flatMap (fun p => [left p, right p])).Perm (pairs.map left ++ pairs.map right) := by
  induction pairs with
  | nil => exact .nil
  | cons a rest ih =>
    change (left a :: right a :: rest.flatMap (fun p => [left p, right p])).Perm
      (left a :: (rest.map left ++ right a :: rest.map right))
    exact (ih.cons (right a) |>.trans List.perm_middle.symm).cons (left a)

private theorem filtered_inventory {A : Type*} {left right : List (Core ⊕ Leaf)} (packing : ChildPacking left right)
    (select : Core ⊕ Leaf → Option A) (role : MatchedChildren Core Leaf → List A)
    (hRole : ∀ p, role p = [p.left, p.right].filterMap select) :
    ((packing.pairs.map classify).flatMap role ++ packing.leftRest.filterMap select ++
      packing.rightRest.filterMap select).Perm ((left ++ right).filterMap select) := by
  let pairs := packing.pairs.map classify
  have hFiltered : (pairs.flatMap role).Perm
      ((packing.pairs.map Prod.fst ++ packing.pairs.map Prod.snd).filterMap select) := by
    conv_lhs => rw [show role = fun p => [p.left, p.right].filterMap select from funext hRole, ← List.filterMap_flatMap]
    have hp := (flatMap_left_right pairs MatchedChildren.left MatchedChildren.right).filterMap select
    simpa only [pairs, List.map_map, Function.comp_def, left_classify, right_classify] using hp
  have hSwap : ((packing.pairs.map Prod.fst ++ packing.pairs.map Prod.snd) ++
      (packing.leftRest ++ packing.rightRest)).Perm
      ((packing.pairs.map Prod.fst ++ packing.leftRest) ++ (packing.pairs.map Prod.snd ++ packing.rightRest)) := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm_assoc (packing.pairs.map Prod.snd) packing.leftRest packing.rightRest).append_left
        (packing.pairs.map Prod.fst)
  have hInventory := (hSwap.trans (packing.left_perm.append packing.right_perm)).filterMap select
  simp only [List.filterMap_append] at hFiltered hInventory
  simpa only [List.filterMap_append, List.append_assoc] using
    (hFiltered.append_right (packing.leftRest.filterMap select ++ packing.rightRest.filterMap select)).trans hInventory

theorem core_inventory {left right : List (Core ⊕ Leaf)} (packing : ChildPacking left right) :
    ((packing.pairs.map classify).flatMap coreVertices ++ packing.leftRest.filterMap coreVertex ++
      packing.rightRest.filterMap coreVertex).Perm ((left ++ right).filterMap coreVertex) :=
  filtered_inventory packing coreVertex coreVertices with_coreVertices

theorem leaf_inventory {left right : List (Core ⊕ Leaf)} (packing : ChildPacking left right) :
    (((packing.pairs.map classify).flatMap (fun p => p.directLeaves ++ p.cycleLeaves)) ++
      packing.leftRest.filterMap leafVertex ++ packing.rightRest.filterMap leafVertex).Perm
      ((left ++ right).filterMap leafVertex) :=
  filtered_inventory packing leafVertex (fun p => p.directLeaves ++ p.cycleLeaves) with_leafVertices

end MatchedChildren

end Lax902677Proofs.Compact

end

/-! ## Return Requests -/

section

/-! A digit request owns either two matched core arrows or one core arrow and
an auxiliary partner. Its core endpoints, together with immediate leaf
returns, account for the original core arrows exactly. -/

namespace Lax902677Proofs.Compact

structure CoreReturnRequest (Core : Type*) where
  first : Core
  second : Option Core

namespace CoreReturnRequest

variable {Core Leaf : Type*}

def coreChildren (r : CoreReturnRequest Core) : List Core := r.first :: r.second.toList

def childAt (r : CoreReturnRequest Core) (first : Bool) : Option Core :=
  if first then some r.first else r.second

theorem childAt_mem {r : CoreReturnRequest Core} {first : Bool} {v : Core}
    (h : r.childAt first = some v) : v ∈ r.coreChildren := by
  cases first <;> simp_all [childAt, coreChildren]

theorem childAt_injective (rs : List (CoreReturnRequest Core))
    (hNodup : (rs.flatMap coreChildren).Nodup) (a b : Fin rs.length × Bool) {v : Core}
    (ha : rs[a.1.val].childAt a.2 = some v) (hb : rs[b.1.val].childAt b.2 = some v) : a = b := by
  obtain ⟨hWithin, hAcross⟩ := List.nodup_flatMap.mp hNodup
  have hA := childAt_mem ha
  have hB := childAt_mem hb
  have hIndex : a.1 = b.1 := by
    apply Fin.ext
    rcases lt_trichotomy a.1.val b.1.val with h | h | h
    · exact (List.pairwise_iff_getElem.mp hAcross a.1.val b.1.val a.1.isLt b.1.isLt h hA hB).elim
    · exact h
    · exact (List.pairwise_iff_getElem.mp hAcross b.1.val a.1.val b.1.isLt a.1.isLt h hB hA).elim
  refine Prod.ext hIndex ?_
  let r := rs[a.1.val]
  have hOne : r.coreChildren.Nodup := hWithin r (List.getElem_mem _)
  have ha' : r.childAt a.2 = some v := ha
  have hb' : r.childAt b.2 = some v := by simpa only [r, hIndex] using hb
  cases hSideA : a.2 <;> cases hSideB : b.2 <;> simp [childAt, hSideA, hSideB] at ha' hb' ⊢
  · subst v
    simp [coreChildren, ha'] at hOne
  · subst v
    simp [coreChildren, hb'] at hOne

theorem childAt_covers (rs : List (CoreReturnRequest Core)) {v : Core} (hv : v ∈ rs.flatMap coreChildren) :
    ∃ slot : Fin rs.length × Bool, rs[slot.1.val].childAt slot.2 = some v := by
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨i, hi, hGet⟩ := List.mem_iff_getElem.mp hr
  change v ∈ r.first :: r.second.toList at hm
  rcases List.mem_cons.mp hm with he | hm
  · exact ⟨(⟨i, hi⟩, true), by simpa [childAt, hGet] using he.symm⟩
  · exact ⟨(⟨i, hi⟩, false), by simpa [childAt, hGet] using hm⟩

theorem coreChildren_length_le (r : CoreReturnRequest Core) : r.coreChildren.length ≤ 2 := by
  rcases r with ⟨_, _ | _⟩ <;> simp [coreChildren]

def startVertices {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) : Finset V :=
  (r.coreChildren.map vertex).toFinset \ exceptional

theorem startVertices_card {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) : (r.startVertices vertex exceptional).card ≤ 2 :=
  Finset.card_le_card Finset.sdiff_subset |>.trans
    ((List.toFinset_card_le _).trans (by simpa only [List.length_map] using r.coreChildren_length_le))

theorem startVertices_mem {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) {c : Core} (h : c ∈ r.coreChildren) (hc : vertex c ∉ exceptional) :
    vertex c ∈ r.startVertices vertex exceptional :=
  Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem h), hc⟩

theorem startVertices_ordinary {V : Type*} [DecidableEq V] (r : CoreReturnRequest Core) (vertex : Core → V)
    (exceptional : Finset V) {v : V} (h : v ∈ r.startVertices vertex exceptional) : v ∉ exceptional :=
  (Finset.mem_sdiff.mp h).2

def paired : MatchedChildren Core Leaf → Option (CoreReturnRequest Core)
  | .coreCore l r => some ⟨l, some r⟩
  | _ => none

def immediate : MatchedChildren Core Leaf → List Core
  | .coreLeaf l _ => [l]
  | .leafCore _ r => [r]
  | _ => []

def gather (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) : List (CoreReturnRequest Core) :=
  matched.filterMap paired ++ unmatched.map (fun c => ⟨c, none⟩)

theorem paired_of_second (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core)
    {r : CoreReturnRequest Core} (hr : r ∈ gather matched unmatched) {v : Core} (hv : r.second = some v) :
    MatchedChildren.coreCore r.first v ∈ matched := by
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨p, hp, hEq⟩ := List.mem_filterMap.mp h
    cases p with
    | coreCore x y =>
      have he : (⟨x, some y⟩ : CoreReturnRequest Core) = r := Option.some.inj hEq
      subst r
      cases Option.some.inj hv
      exact hp
    | coreLeaf _ _ => cases hEq
    | leafCore _ _ => cases hEq
    | leafLeaf _ _ => cases hEq
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    cases hv

theorem auxiliary_index (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core)
    (i : Fin (gather matched unmatched).length) (hNone : (gather matched unmatched)[i.val].second = none) :
    (matched.filterMap paired).length ≤ i.val ∧ ∃ h : i.val - (matched.filterMap paired).length < unmatched.length,
      (gather matched unmatched)[i.val].first = unmatched[i.val - (matched.filterMap paired).length]'h := by
  let pairs := matched.filterMap paired
  let unpaired := unmatched.map (fun c => (⟨c, none⟩ : CoreReturnRequest Core))
  have hGe : pairs.length ≤ i.val := by
    by_contra h
    have hLt : i.val < pairs.length := by omega
    have hGet : (gather matched unmatched)[i.val] = pairs[i.val] :=
      List.getElem_append_left (as := pairs) (bs := unpaired) hLt
    rw [hGet] at hNone
    have hMem : pairs[i.val] ∈ pairs := List.getElem_mem hLt
    obtain ⟨p, _, hPair⟩ := List.mem_filterMap.mp hMem
    cases p <;> simp [paired] at hPair
    exact (Option.some_ne_none _ ((congrArg CoreReturnRequest.second hPair).trans hNone))
  have hLt : i.val - pairs.length < unmatched.length := by
    have h := i.isLt
    change i.val < (pairs ++ unpaired).length at h
    simp only [List.length_append, unpaired, List.length_map] at h
    omega
  refine ⟨hGe, hLt, ?_⟩
  change ((pairs ++ unpaired)[i.val]).first = unmatched[i.val - pairs.length]
  rw [List.getElem_append_right hGe]
  simp only [unpaired, List.getElem_map]

def auxiliaryRequestEquiv (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) :
    Fin unmatched.length ≃ {i : Fin (gather matched unmatched).length // (gather matched unmatched)[i.val].second = none} where
  toFun j :=
    let n := (matched.filterMap paired).length
    let i : Fin (gather matched unmatched).length := ⟨n + j.val, by
      simp only [gather, List.length_append, List.length_map, n]
      exact Nat.add_lt_add_left j.isLt _⟩
    ⟨i, by
      change ((gather matched unmatched)[n + j.val]'(i.isLt)).second = none
      simp only [gather, List.getElem_append_right (show (matched.filterMap paired).length ≤ n + j.val by omega),
        List.getElem_map]⟩
  invFun i := ⟨i.val.val - (matched.filterMap paired).length, by
    obtain ⟨h, _⟩ := (auxiliary_index matched unmatched i.val i.property).2
    exact h⟩
  left_inv j := by
    apply Fin.ext
    change (matched.filterMap paired).length + j.val - (matched.filterMap paired).length = j.val
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change (matched.filterMap paired).length + (i.val.val - (matched.filterMap paired).length) = i.val.val
    have h := (auxiliary_index matched unmatched i.val i.property).1
    omega

theorem auxiliaryRequestEquiv_child (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core)
    (i : Fin unmatched.length) :
    (gather matched unmatched)[(auxiliaryRequestEquiv matched unmatched i).val.val].first = unmatched[i.val] := by
  let n := (matched.filterMap paired).length
  have hFull : n + i.val < (gather matched unmatched).length := by
    simp only [gather, List.length_append, List.length_map, n]
    omega
  change ((gather matched unmatched)[n + i.val]'hFull).first = unmatched[i.val]
  simp only [gather, List.getElem_append_right (show (matched.filterMap paired).length ≤ n + i.val by omega),
    List.getElem_map, show n + i.val - (matched.filterMap paired).length = i.val by omega]

private theorem matched_inventory (matched : List (MatchedChildren Core Leaf)) :
    ((matched.filterMap paired).flatMap coreChildren ++ matched.flatMap immediate).Perm
      (matched.flatMap MatchedChildren.coreVertices) := by
  induction matched with
  | nil => exact .nil
  | cons p ps ih =>
    cases p with
    | coreCore l r => exact ih.cons r |>.cons l
    | coreLeaf l r => exact List.perm_middle.trans (ih.cons l)
    | leafCore l r => exact List.perm_middle.trans (ih.cons r)
    | leafLeaf l r => exact ih

theorem gather_inventory (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) :
    ((gather matched unmatched).flatMap coreChildren ++ matched.flatMap immediate).Perm
      (matched.flatMap MatchedChildren.coreVertices ++ unmatched) := by
  have hUnmatched : (unmatched.map (fun c => (⟨c, none⟩ : CoreReturnRequest Core))).flatMap coreChildren = unmatched := by
    simp [List.flatMap_map, coreChildren, Function.comp_def]
  simp only [gather, List.flatMap_append, hUnmatched, List.append_assoc]
  have hMove := (List.perm_append_comm_assoc unmatched (matched.flatMap immediate) []).append_left
    ((matched.filterMap paired).flatMap coreChildren)
  simp only [List.append_nil, ← List.append_assoc] at hMove
  have hClose := (matched_inventory matched).append_right unmatched
  simp only [List.append_assoc] at hMove hClose
  exact hMove.trans hClose

theorem count_le_coreChildren (requests : List (CoreReturnRequest Core)) :
    requests.length ≤ (requests.flatMap coreChildren).length := by
  induction requests with
  | nil => simp
  | cons x xs ih => simp [coreChildren]; omega

theorem gather_count (matched : List (MatchedChildren Core Leaf)) (unmatched : List Core) :
    (gather matched unmatched).length ≤ (matched.flatMap MatchedChildren.coreVertices).length + unmatched.length := by
  have h := (gather_inventory matched unmatched).length_eq
  simp only [List.length_append] at h
  have hLength := count_le_coreChildren (gather matched unmatched)
  omega

theorem gather_covers (matched : List (MatchedChildren Core Leaf)) (unmatched away : List Core)
    (hAway : (matched.flatMap MatchedChildren.coreVertices ++ unmatched).Perm away) (hNo : away.Nodup) :
    ((gather matched unmatched).flatMap coreChildren ++ matched.flatMap immediate).Nodup ∧
      ((gather matched unmatched).flatMap coreChildren ++ matched.flatMap immediate).Perm away ∧
      (gather matched unmatched).length ≤ away.length := by
  have hInventory := (gather_inventory matched unmatched).trans hAway
  have hCount := gather_count matched unmatched
  have hLength := hAway.length_eq
  rw [List.length_append] at hLength
  exact ⟨hInventory.nodup_iff.mpr hNo, hInventory, hCount.trans_eq hLength⟩

end CoreReturnRequest

end Lax902677Proofs.Compact

end
