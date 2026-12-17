import Lax902677Proofs.BoundedSkeletonGraph
import Lax902677Proofs.Caterpillar
import Lax902677Proofs.LeafMatching
import Lax902677Proofs.ResidualLeafRoutes
import Lax902677Proofs.TwoHubSeedSelection
import Lax902677Proofs.TwoHubSeeds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas

/-! ## Two Hub Pruning -/

section

/-! Removing the two reserved direct-leaf sets preserves the hub path.
Its order remains bounded by the number of original nonleaves. -/

namespace Lax902677Proofs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {g b : V}

def twoHubCore (G : SimpleGraph V) (g b : V) : Set V :=
  (leafNeighbours G g ∪ leafNeighbours G b)ᶜ

theorem leafNeighbours_disjoint_of_ne (hgb : g ≠ b) :
    Disjoint (leafNeighbours G g) (leafNeighbours G b) :=
  Set.disjoint_left.mpr (fun _ hg hb => hgb (hg.2 _ hb.1).symm)

theorem skeleton_subset_twoHubCore :
    skeletonVertices G ⊆ twoHubCore G g b := by
  rintro w hw (h | h)
  · exact leaf_outside_skeleton h hw
  · exact leaf_outside_skeleton h hw

theorem twoHubCore_isTree (hTree : G.IsTree) (hg : g ∈ skeletonVertices G) :
    (G.induce (twoHubCore G g b)).IsTree := by
  apply induce_compl_leaves_isTree hTree (leafNeighbours G g ∪ leafNeighbours G b)
  · exact ⟨g, skeleton_subset_twoHubCore hg⟩
  · rintro w (h | h)
    · exact h.subsingleton_neighborSet
    · exact h.subsingleton_neighborSet

theorem card_twoHubCore [Finite V] (hgb : g ≠ b) :
    Nat.card (twoHubCore G g b) + (leafNeighbours G g).ncard + (leafNeighbours G b).ncard =
      Nat.card V := by
  change (twoHubCore G g b).ncard + (leafNeighbours G g).ncard + (leafNeighbours G b).ncard = _
  rw [add_assoc, ← Set.ncard_union_eq (leafNeighbours_disjoint_of_ne hgb)]
  exact Set.ncard_compl_add_ncard _

/-- The original nonleaves, regarded as vertices of the graph after pruning
the reserved leaves. -/
def retainedSkeleton (G : SimpleGraph V) (g b : V) : Set (twoHubCore G g b) :=
  {w | w.val ∈ skeletonVertices G}

/-- The retained skeleton carries exactly the original skeleton graph. -/
def retainedSkeletonIso (G : SimpleGraph V) (g b : V) :
    (G.induce (twoHubCore G g b)).induce (retainedSkeleton G g b) ≃g G.induce (skeletonVertices G) where
  toFun w := ⟨w.val.val, w.property⟩
  invFun w := ⟨⟨w.val, skeleton_subset_twoHubCore w.property⟩, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem card_retainedSkeleton :
    Nat.card (retainedSkeleton G g b) = Nat.card (skeletonVertices G) :=
  Nat.card_congr (retainedSkeletonIso G g b).toEquiv

theorem retainedSkeleton_isTree (hTree : G.IsTree) (hg : g ∈ skeletonVertices G) :
    ((G.induce (twoHubCore G g b)).induce (retainedSkeleton G g b)).IsTree :=
  (retainedSkeletonIso G g b).isTree_iff.mpr (skeleton_isTree hTree hg)

/-- Each retained vertex outside the original skeleton is a direct leaf
whose owner also survives pruning. -/
theorem outside_retainedSkeleton_leaf_at_retainedSkeleton (hTree : G.IsTree) (hg : g ∈ skeletonVertices G)
    {w : twoHubCore G g b} (hw : w ∉ retainedSkeleton G g b) :
    ∃ owner : retainedSkeleton G g b, IsLeafAt (G.induce (twoHubCore G g b)) w owner.val ∧
      IsLeafAt G w.val owner.val.val := by
  obtain ⟨u, hu, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hTree.connected hg hw
  let owner : retainedSkeleton G g b := ⟨⟨u, skeleton_subset_twoHubCore hu⟩, hu⟩
  exact ⟨owner, ⟨hLeaf.1, fun _ ha => Subtype.ext (hLeaf.2 _ ha)⟩, hLeaf⟩

theorem path_getVert_mem_skeleton (p : G.Walk g b) (hp : p.IsPath)
    (hg : g ∈ skeletonVertices G) (hb : b ∈ skeletonVertices G)
    {i : ℕ} (hi : i ≤ p.length) : p.getVert i ∈ skeletonVertices G := by
  by_cases hzero : i = 0
  · subst i
    simpa only [p.getVert_zero] using hg
  by_cases hend : i = p.length
  · subst i
    simpa only [p.getVert_length] using hb
  have hPrev : G.Adj (p.getVert (i - 1)) (p.getVert i) := by
    simpa only [show i - 1 + 1 = i by omega] using p.adj_getVert_succ (i := i - 1) (by omega)
  have hNext : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
  intro hSingle
  have hEq := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
    (show i + 1 ≤ p.length by omega) (hSingle hPrev.symm hNext)
  omega

theorem path_order_le_skeleton [Finite V] (p : G.Walk g b) (hp : p.IsPath)
    (hg : g ∈ skeletonVertices G) (hb : b ∈ skeletonVertices G) :
    p.length + 1 ≤ Nat.card (skeletonVertices G) := by
  let embed (i : Fin (p.length + 1)) : skeletonVertices G :=
    ⟨p.getVert i.val, path_getVert_mem_skeleton p hp hg hb (by omega)⟩
  have hInj : Function.Injective embed := by
    intro i j h
    exact Fin.ext (hp.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) (congrArg Subtype.val h))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective embed hInj

theorem induced_path_order_le_original_skeleton [Finite V] {used : Set V} {u v : used}
    (p : (G.induce used).Walk u v) (hp : p.IsPath)
    (hu : u.val ∈ skeletonVertices G) (hv : v.val ∈ skeletonVertices G) :
    p.length + 1 ≤ Nat.card (skeletonVertices G) := by
  let lift := (SimpleGraph.Embedding.induce (G := G) used).toHom
  have hPath : (p.map lift).IsPath := hp.map Subtype.val_injective
  simpa only [Walk.length_map] using path_order_le_skeleton (p.map lift) hPath hu hv

/-- Without the reserved leaves, every retained vertex other than the hubs
still has all its original neighbours. -/
theorem subsingleton_neighbours_of_twoHubCore {w : twoHubCore G g b}
    (hwg : w.val ≠ g) (hwb : w.val ≠ b)
    (hSmall : ((G.induce (twoHubCore G g b)).neighborSet w).Subsingleton) :
    (G.neighborSet w.val).Subsingleton := by
  have hMem (x : V) (ha : G.Adj w.val x) : x ∈ twoHubCore G g b := by
    rintro (hx | hx)
    · exact hwg (hx.2 _ ha.symm)
    · exact hwb (hx.2 _ ha.symm)
  intro u hu v hv
  have he : (⟨u, hMem u hu⟩ : twoHubCore G g b) = ⟨v, hMem v hv⟩ := hSmall hu hv
  exact congrArg Subtype.val he

/-- If the pruned tree is a caterpillar along the hub path, the original tree
is also a caterpillar along the lifted path. -/
theorem off_path_subsingleton_of_twoHubCore
    {g' b' : twoHubCore G g b} (hg : g'.val = g) (hb : b'.val = b)
    (p : (G.induce (twoHubCore G g b)).Walk g' b')
    (hOff : ∀ w ∉ p.support, ((G.induce (twoHubCore G g b)).neighborSet w).Subsingleton) :
    let original := p.map (SimpleGraph.Embedding.induce (G := G) (twoHubCore G g b)).toHom
    ∀ w ∉ original.support, (G.neighborSet w).Subsingleton := by
  intro original w hOutside
  by_cases hw : w ∈ twoHubCore G g b
  · let w' : twoHubCore G g b := ⟨w, hw⟩
    have hOutside' : w' ∉ p.support := by
      intro he
      apply hOutside
      change w ∈ (p.map _).support
      rw [Walk.support_map]
      exact List.mem_map_of_mem he
    have hFirst : w ≠ g := by
      intro he
      exact hOutside' ((Subtype.ext (he.trans hg.symm) : w' = g') ▸ p.start_mem_support)
    have hSecond : w ≠ b := by
      intro he
      exact hOutside' ((Subtype.ext (he.trans hb.symm) : w' = b') ▸ p.end_mem_support)
    exact subsingleton_neighbours_of_twoHubCore hFirst hSecond (hOff w' hOutside')
  · have hLeaf : w ∈ leafNeighbours G g ∪ leafNeighbours G b := not_not.mp hw
    exact hLeaf.elim IsLeafAt.subsingleton_neighborSet IsLeafAt.subsingleton_neighborSet

end Lax902677Proofs

end

/-! ## Two Hub Quota -/

section

/-! Pick the cyclic cut to realize the exact number of leaves at the second hub. -/

namespace Lax902677Proofs.TwoShift

theorem abs_integerCorrection_le (radius : ℤ) (hRadius : 0 ≤ radius) (right : ℤ → Bool) :
    |integerCorrection radius right| ≤ 2 * radius + 1 := by
  classical
  unfold integerCorrection
  calc
    _ ≤ ∑ x ∈ Finset.Icc (-radius) radius, |rightWeight right x - if x < 0 then 1 else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc (-radius) radius, (1 : ℤ) := Finset.sum_le_sum (fun x _ => by
      cases h : right x <;> by_cases hx : x < 0 <;> simp [rightWeight, h, hx])
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc_of_le (-radius) radius (by omega)]
      omega

theorem rightRows_card {n : ℕ} [NeZero n] {step : ZMod n} {R C : Set (ZMod n)}
    {right : ZMod n → Bool} (flow : BinaryFlow step R C right) :
    (Nat.card {x : (Rᶜ : Set (ZMod n)) // right x.val = true} : ℤ) = ∑ x, rightWeight right x := by
  classical
  let Q : Set (ZMod n) := {x | right x = true}
  let : Fintype Q := Fintype.ofFinite _
  let e : Q ≃ {x : (Rᶜ : Set (ZMod n)) // right x.val = true} :=
    { toFun := fun x => ⟨⟨x.val, fun hx => by
        have h := flow.row x.val hx
        have he : right x.val = true := x.property
        rw [he] at h
        cases h⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  have hOne (x : ZMod n) : rightWeight right x = if x ∈ Q then 1 else 0 := by
    change ((right x).toNat : ℤ) = if right x = true then 1 else 0
    cases right x <;> rfl
  simp only [hOne]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun x : ZMod n => x ∈ Q)
    (F := (inferInstance : Fintype Q)) _ (by intro x; simp)]
  simp [Nat.card_eq_fintype_card]

/-- When each side has room beyond the integer interval of the existing allocation, choose a
cut whose cyclic flow has precisely the required count of leaves at the second hub. -/
theorem BoundedIntegerFlow.choose_cut {n : ℕ} [NeZero n] {radius : ℤ} (hRadius : 0 ≤ radius)
    {usedRows usedCols : Set ℤ} {right : ℤ → Bool} (h : BoundedIntegerFlow radius usedRows usedCols right)
    (quota : ℕ) (hRight : 3 * radius + 3 ≤ (quota : ℤ))
    (hLeft : 3 * radius + 3 ≤ (n : ℤ) - quota) :
    ∃ cut : ℤ, ∃ direction : ZMod n → Bool,
      BinaryFlow 1 ((fun a : ℤ => (a : ZMod n)) '' usedRows)
        (insert (cut : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' usedCols)) direction ∧
      Nat.card {x : (((fun a : ℤ => (a : ZMod n)) '' usedRows)ᶜ : Set (ZMod n)) //
        direction x.val = true} = quota := by
  let correction := integerCorrection radius right
  let cut := (n : ℤ) - quota + correction
  let direction := right ∘ representative (n := n) cut
  obtain ⟨hMin, hMax⟩ := abs_le.mp (abs_integerCorrection_le radius hRadius right)
  change -(2 * radius + 1) ≤ correction at hMin
  change correction ≤ 2 * radius + 1 at hMax
  have hCutLeft : cut - n < -radius := by dsimp [cut]; omega
  have hCutRight : radius < cut - 1 := by dsimp [cut]; omega
  have hCutUpper : radius < cut := by omega
  have hFlow := reduce_integer_flow cut usedRows usedCols right h.flow
    (fun x hx => ⟨hCutLeft.trans_le (h.rows hx).1, (h.rows hx).2.trans_lt hCutUpper⟩)
    (fun x hx => ⟨hCutLeft.trans_le (h.cols hx).1, (h.cols hx).2.trans_lt hCutUpper⟩)
    (h.left _ hCutLeft) (h.rightmost _ hCutRight)
  refine ⟨cut, direction, hFlow, ?_⟩
  have hSum := cyclic_count_of_integer_tail (n := n) cut radius right hRadius hCutLeft.le
    (by omega) h.left h.rightmost
  have hc := rightRows_card hFlow
  rw [hSum] at hc
  change (Nat.card {x : (((fun a : ℤ => (a : ZMod n)) '' usedRows)ᶜ : Set (ZMod n)) //
    direction x.val = true} : ℤ) = (n : ℤ) - cut + correction at hc
  have hQuota : (n : ℤ) - cut + correction = quota := by dsimp [cut]; ring
  exact_mod_cast hc.trans hQuota

end Lax902677Proofs.TwoShift

end

/-! ## Two Hub Finish -/

section

/-! Complete the two-hub rainbow labelling from its integer flow and the actual leaf quotas. -/

namespace Lax902677Proofs

open TwoShift

variable {V : Type*} {G : SimpleGraph V}

private theorem int_cast_edge_sum (n : ℕ) (label : V → ℤ) (e : Sym2 V) :
    edgeSum (fun v => (label v : ZMod n)) e = (edgeSum label e : ℤ) := by
  refine e.inductionOn ?_
  intro u v
  simp

/-- Complete an integer allocation near zero by choosing a cyclic cut and assigning the
free rows at the two hubs. -/
theorem rainbow_of_two_hub_integer_flow [Finite V] {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (left right : Set V) (hDisj : Disjoint left right)
    (first second : ((left ∪ right)ᶜ : Set V))
    (hLeft : ∀ v : left, IsLeafAt G v.val first.val) (hRight : ∀ v : right, IsLeafAt G v.val second.val)
    (old : ((left ∪ right)ᶜ : Set V) → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce ((left ∪ right)ᶜ)) old)
    (hZero : old first = 0) (hOne : old second = 1) (radius : ℤ) (hRadius : 0 ≤ radius)
    (direction : ℤ → Bool)
    (flow : BoundedIntegerFlow radius (Set.range old)
      (Set.range (fun e : (G.induce ((left ∪ right)ᶜ)).edgeSet => edgeSum old e.val)) direction)
    (hQLeft : 3 * radius + 3 ≤ (left.ncard : ℤ)) (hQRight : 3 * radius + 3 ≤ (right.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let R := Set.range old
  let C := Set.range (fun e : (G.induce ((left ∪ right)ᶜ)).edgeSet => edgeSum old e.val)
  have hBoth : left.ncard + right.ncard ≤ n := by
    rw [← Set.ncard_union_eq hDisj, ← hCard, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hBoth' : (left.ncard : ℤ) + (right.ncard : ℤ) ≤ n := by exact_mod_cast hBoth
  have hQOther : 3 * radius + 3 ≤ (n : ℤ) - right.ncard := by omega
  obtain ⟨cut, cyclic, hCyclic, hCount⟩ := flow.choose_cut hRadius right.ncard hQRight hQOther
  let reduce (v : ((left ∪ right)ᶜ : Set V)) : ZMod n := old v
  let R' := Set.range reduce
  let C' := insert (cut : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' C)
  have hRange : (fun a : ℤ => (a : ZMod n)) '' R = R' := by
    exact (Set.range_comp (fun a : ℤ => (a : ZMod n)) old).symm
  have hFlow' : BinaryFlow (1 : ZMod n) R' C' cyclic := by
    rw [← hRange]
    exact hCyclic
  have hCountRight : Nat.card {x : (R'ᶜ : Set (ZMod n)) // cyclic x.val = true} = right.ncard := by
    rw [← hRange]
    exact hCount
  have hCastInj : Set.InjOn (fun a : ℤ => (a : ZMod n)) (Set.Icc (-radius) radius) := by
    intro a ha b hb he
    have hWidth : radius + 1 - (-radius) ≤ (n : ℤ) := by omega
    have hSpan : (b - a).natAbs < (n : ℤ).natAbs := by
      simpa using int_span_of_Ico (lo := -radius) (hi := radius + 1)
        ⟨hb.1, hb.2.trans_lt (by omega)⟩ ⟨ha.1, ha.2.trans_lt (by omega)⟩ hWidth
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp he
    exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hSpan)).symm
  have hInj' : Function.Injective reduce := fun u v h =>
    hInj (hCastInj (flow.rows ⟨u, rfl⟩) (flow.rows ⟨v, rfl⟩) h)
  have hDistinct' : HasDistinctEdgeSums (G.induce ((left ∪ right)ᶜ)) reduce := by
    intro e he f hf h
    apply hOld he hf
    apply hCastInj (flow.cols ⟨⟨e, he⟩, rfl⟩) (flow.cols ⟨⟨f, hf⟩, rfl⟩)
    simpa only [reduce, int_cast_edge_sum] using h
  have hUsed (e : (G.induce ((left ∪ right)ᶜ)).edgeSet) : edgeSum reduce e.val ∈ C' := by
    apply Set.mem_insert_of_mem
    exact ⟨edgeSum old e.val, ⟨e, rfl⟩, (int_cast_edge_sum n old e.val).symm⟩
  have hUnused : (R'ᶜ : Set (ZMod n)).ncard = left.ncard + right.ncard := by
    have h₁ := Set.ncard_compl_add_ncard R'
    have h₂ := Set.ncard_compl_add_ncard (left ∪ right)
    have hR : ((left ∪ right)ᶜ : Set V).ncard = R'.ncard := Nat.card_congr (Equiv.ofInjective reduce hInj')
    rw [Nat.card_eq_fintype_card, ZMod.card] at h₁
    rw [hCard, Set.ncard_union_eq hDisj] at h₂
    omega
  let GoesRight : Set (R'ᶜ : Set (ZMod n)) := {x | cyclic x.val = true}
  have hSplit := Set.ncard_compl_add_ncard GoesRight
  have hComplement : GoesRightᶜ = {x | cyclic x.val = false} := by
    ext x
    cases hx : cyclic x.val <;> simp [GoesRight, hx]
  have hCountLeft : Nat.card {x : (R'ᶜ : Set (ZMod n)) // cyclic x.val = false} = left.ncard := by
    rw [hComplement, show GoesRight.ncard = right.ncard from hCountRight] at hSplit
    change _ + _ = (R'ᶜ : Set (ZMod n)).ncard at hSplit
    rw [hUnused] at hSplit
    exact Nat.add_right_cancel hSplit
  obtain ⟨label, hLabel, _⟩ := rainbow_of_two_hub_flow left right hDisj first second hLeft hRight
    reduce hInj' hDistinct' 1 (by simp [reduce, hZero]) (by simp [reduce, hOne]) C' hUsed cyclic hFlow'
    hCountLeft.symm hCountRight.symm
  exact ⟨label, hLabel⟩

end Lax902677Proofs

end

/-! ## Integer Graph Flow -/

section

/-! Extend an integer two-hub flow along connected induced subgraphs of a tree. -/

namespace Lax902677Proofs

open TwoShift

variable {V : Type*} {G : SimpleGraph V}

private theorem exists_arc_crossing (S : Set V) {a b : V} (path : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ v ∈ S, ∃ w ∉ S, G.Adj v w := by
  classical
  induction path with
  | nil => exact (hb ha).elim
  | @cons x y z h p ih =>
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, h⟩

/-- There is a crossing edge from a connected induced subgraph to any larger connected induced
subgraph. The outside endpoint has a unique neighbour in the smaller one. -/
theorem connected_step (hAcyclic : G.IsAcyclic) {base target : Set V}
    (hBase : (G.induce base).Connected) (hTarget : (G.induce target).Connected)
    (hSub : base ⊆ target) (hNot : base ≠ target) :
    ∃ x ∈ target \ base, ∃ y ∈ base, G.Adj x y ∧
      (∀ w ∈ base, G.Adj x w → w = y) ∧ (G.induce (insert x base)).Connected := by
  classical
  have hSome : ∃ p ∈ target, p ∉ base := by
    by_contra! h
    exact hNot (Set.Subset.antisymm hSub h)
  obtain ⟨b, hbTarget, hbBase⟩ := hSome
  let a : base := hBase.nonempty.some
  let start : target := ⟨a.val, hSub a.property⟩
  obtain ⟨p⟩ := hTarget.preconnected start ⟨b, hbTarget⟩
  let liftedBase : Set target := {v | v.val ∈ base}
  obtain ⟨v, hv, w, hw, hvw⟩ := exists_arc_crossing liftedBase p a.property hbBase
  have hAdj : G.Adj w.val v.val := hvw.symm
  have hUnique (a' : V) (ha' : a' ∈ base) (h' : G.Adj w.val a') : a' = v.val := by
    obtain ⟨q, hq⟩ := hBase.exists_isPath ⟨v.val, hv⟩ ⟨a', ha'⟩
    let inclusion := (SimpleGraph.Embedding.induce (G := G) base).toHom
    let q' := q.map inclusion
    have hq' : q'.IsPath := hq.map Subtype.val_injective
    have hAway : w.val ∉ q'.support := by
      intro h
      rw [show q' = q.map inclusion from rfl, SimpleGraph.Walk.support_map] at h
      obtain ⟨s, _, hs⟩ := List.mem_map.mp h
      exact hw (show w.val ∈ base from hs ▸ s.property)
    let p' := SimpleGraph.Walk.cons hAdj q'
    have hp' : p'.IsPath := hq'.cons hAway
    have hEnd : a' ∈ p'.support := p'.end_mem_support
    exact (hAcyclic.eq_snd_of_adj_start hp' h' hEnd).trans (SimpleGraph.Walk.snd_cons q' hAdj)
  have hSingleton : (G.induce ({w.val} : Set V)).Preconnected :=
    (SimpleGraph.IsTree.of_subsingleton : (G.induce ({w.val} : Set V)).IsTree).connected.preconnected
  have hConn := SimpleGraph.connected_induce_union hSingleton hBase.preconnected
    (Set.mem_singleton w.val) hv hAdj
  exact ⟨w.val, ⟨w.property, hw⟩, v.val, hv, hAdj, hUnique, by simpa [Set.singleton_union] using hConn⟩

structure IntegerGraphFlow (G : SimpleGraph V) (used : Set V) (radius : ℤ) where
  label : used → ℤ
  labels_injective : Function.Injective label
  colours_injective : HasDistinctEdgeSums (G.induce used) label
  direction : ℤ → Bool
  flow : BoundedIntegerFlow radius (Set.range label)
    (Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val)) direction

private def insertVertex (x : V) (used : Set V) : (insert x used : Set V) := ⟨x, Set.mem_insert _ _⟩

private def insertComplementIso (G : SimpleGraph V) {x : V} {used : Set V} (hx : x ∉ used) :
    (G.induce (insert x used)).induce ({insertVertex x used}ᶜ : Set (insert x used : Set V)) ≃g
      G.induce used := by
  let f : {v : (insert x used : Set V) // v ∈ ({insertVertex x used}ᶜ : Set (insert x used : Set V))} → used :=
    fun v => ⟨v.val.val, (Set.mem_insert_iff.mp v.val.property).resolve_left (fun h => v.property (Subtype.ext h))⟩
  let r (v : used) : {w : (insert x used : Set V) // w ∈ ({insertVertex x used}ᶜ : Set (insert x used : Set V))} :=
    ⟨⟨v.val, Set.mem_insert_of_mem _ v.property⟩, fun h => by
      have hv : v.val = x := congrArg Subtype.val h
      exact hx (hv ▸ v.property)⟩
  exact ⟨⟨f, r, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩

/-- Insert a new vertex that has just one earlier neighbour, preserving the old assigned labels. -/
theorem IntegerGraphFlow.attach {used : Set V} {radius P : ℤ} (allocation : IntegerGraphFlow G used radius)
    (hRadius : 0 ≤ radius) {x : V} (hx : x ∉ used) (y : used)
    (hAdj : G.Adj x y.val) (hOnly : ∀ w ∈ used, G.Adj x w → w = y.val)
    (hShift : |allocation.label y| ≤ P) :
    ∃ next : IntegerGraphFlow G (insert x used) (radius + P + 2),
      ∀ w : used, next.label ⟨w.val, Set.mem_insert_of_mem _ w.property⟩ = allocation.label w := by
  classical
  let graph := G.induce (insert x used)
  let node := insertVertex x used
  let pending : Set (insert x used : Set V) := {node}
  let e := insertComplementIso G hx
  let previous := allocation.label ∘ e
  let center : (pendingᶜ : Set (insert x used : Set V)) := e.symm y
  have hCenter : previous center = allocation.label y := congrArg allocation.label (e.apply_symm_apply y)
  have hLeaf (v : pending) : IsLeafAt graph v.val center.val := by
    have he : v.val = node := v.property
    rw [he]
    refine ⟨hAdj, fun w hw => ?_⟩
    apply Subtype.ext
    rcases Set.mem_insert_iff.mp w.property with h | h
    · have hn : w.val ≠ x := (show G.Adj x w.val from hw).ne.symm
      exact (hn h).elim
    · exact hOnly _ h hw
  obtain ⟨row, direction, hRow, hColumn, hFlow⟩ := allocation.flow.insert_shift hRadius hShift
  have hRange : Set.range previous = Set.range allocation.label := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hPrevColour (f : (graph.induce pendingᶜ).edgeSet) :
      edgeSum previous f.val = edgeSum allocation.label (e.mapEdgeSet f).val :=
    edgeSum_comp e allocation.label f.val
  have hColourRange : Set.range (fun f : (graph.induce pendingᶜ).edgeSet => edgeSum previous f.val) =
      Set.range (fun f : (G.induce used).edgeSet => edgeSum allocation.label f.val) := by
    simp_rw [hPrevColour]
    change Set.range ((fun f : (G.induce used).edgeSet => edgeSum allocation.label f.val) ∘ e.mapEdgeSet) = _
    exact e.mapEdgeSet.surjective.range_comp _
  have hSubsingleton : Subsingleton pending := ⟨fun u v => Subtype.ext (u.property.trans v.property.symm)⟩
  obtain ⟨label, hInj, hColourInj, hOldValue, hNewValue, hColours⟩ :=
    extend_injective_leaf_labelling pending (fun _ => center) hLeaf previous
      (allocation.labels_injective.comp e.injective) (allocation.colours_injective.comp_iso e) (fun _ => row)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hRange.symm ▸ hRow)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ f he => by
        change row + previous center = edgeSum previous f.val at he
        rw [hCenter] at he
        exact hColumn (hColourRange ▸ ⟨f, he.symm⟩))
  have hNewRows : Set.range label = insert row (Set.range allocation.label) := by
    ext a
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ pending
      · exact Set.mem_insert_iff.mpr (Or.inl (hNewValue ⟨v, hv⟩))
      · exact Set.mem_insert_of_mem _ ⟨e ⟨v,hv⟩, (hOldValue ⟨v,hv⟩).symm⟩
    · intro h
      rcases Set.mem_insert_iff.mp h with rfl | ⟨v,hv⟩
      · exact ⟨node, hNewValue ⟨node, rfl⟩⟩
      · exact ⟨(e.symm v).val, (hOldValue (e.symm v)).trans
          ((congrArg allocation.label (e.apply_symm_apply v)).trans hv)⟩
  have hNewColours : Set.range (fun f : graph.edgeSet => edgeSum label f.val) =
      insert (row + allocation.label y) (Set.range (fun f : (G.induce used).edgeSet => edgeSum allocation.label f.val)) := by
    rw [hColours, hColourRange, hCenter]
    ext a
    simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro (h | ⟨_, rfl⟩)
      · exact Or.inr h
      · exact Or.inl rfl
    · rintro (rfl | h)
      · exact Or.inr ⟨⟨node, rfl⟩, rfl⟩
      · exact Or.inl h
  refine ⟨⟨label, hInj, hColourInj, direction, ?_⟩, ?_⟩
  · rwa [hNewRows, hNewColours]
  · intro w
    exact (hOldValue (e.symm w)).trans (congrArg allocation.label (e.apply_symm_apply w))

def IntegerGraphFlow.enlarge {used : Set V} {radius cap : ℤ}
    (allocation : IntegerGraphFlow G used radius) (h : radius ≤ cap) : IntegerGraphFlow G used cap :=
  ⟨allocation.label, allocation.labels_injective, allocation.colours_injective, allocation.direction,
    allocation.flow.enlarge h⟩

@[simp] theorem IntegerGraphFlow.enlarge_label {used : Set V} {radius cap : ℤ}
    (allocation : IntegerGraphFlow G used radius) (h : radius ≤ cap) :
    (allocation.enlarge h).label = allocation.label := rfl

private theorem remaining_after_insert [Finite V] {base target : Set V} (hSub : base ⊆ target)
    {x : V} (hx : x ∈ target \ base) :
    target.ncard - (insert x base).ncard + 1 = target.ncard - base.ncard := by
  have hCard : (insert x base).ncard ≤ target.ncard :=
    Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hx.1, hSub⟩)
  rw [Set.ncard_insert_of_notMem hx.2] at hCard ⊢
  omega

/-- Place the remaining vertices of a connected induced subgraph in a parent-before-child
order. The radius may grow by a factor of four at each step. -/
theorem IntegerGraphFlow.extend_connected [Finite V] (hAcyclic : G.IsAcyclic)
    {base target : Set V} (hBase : (G.induce base).Connected) (hTarget : (G.induce target).Connected)
    (hSub : base ⊆ target) {radius : ℤ} (hRadius : 1 ≤ radius) (allocation : IntegerGraphFlow G base radius) :
    ∃ result : IntegerGraphFlow G target (4 ^ (target.ncard - base.ncard) * radius),
      ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
  classical
  have go (m : ℕ) : ∀ {base : Set V} (hBase : (G.induce base).Connected) (hSub : base ⊆ target)
      {radius : ℤ}, 1 ≤ radius → ∀ allocation : IntegerGraphFlow G base radius,
      target.ncard - base.ncard = m → ∃ result : IntegerGraphFlow G target (4 ^ m * radius),
        ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro base hBase hSub radius hRadius allocation hm
      by_cases he : base = target
      · subst base
        have hn : m = 0 := by simpa using hm.symm
        let result := allocation.enlarge (show radius ≤ 4 ^ m * radius by simp [hn])
        exact ⟨result, fun _ => rfl⟩
      · obtain ⟨x, hx, y, hy, hxy, hOnly, hConn⟩ := connected_step hAcyclic hBase hTarget hSub he
        let larger := insert x base
        have hLarger : larger ⊆ target := Set.insert_subset_iff.mpr ⟨hx.1, hSub⟩
        have hCount : target.ncard - larger.ncard + 1 = m := (remaining_after_insert hSub hx).trans hm
        let y' : base := ⟨y, hy⟩
        have hY : |allocation.label y'| ≤ radius := abs_le.mpr (allocation.flow.rows ⟨y', rfl⟩)
        obtain ⟨attached, hAttached⟩ := allocation.attach (by omega) hx.2 y' hxy hOnly hY
        let bigger := attached.enlarge (show radius + radius + 2 ≤ 4 * radius by omega)
        obtain ⟨built, hBuilt⟩ := ih (target.ncard - larger.ncard) (by omega : target.ncard - larger.ncard < m)
          hConn hLarger (by omega : 1 ≤ 4 * radius) bigger rfl
        have hExponent : 4 ^ (target.ncard - larger.ncard) * (4 * radius) = 4 ^ m * radius := by
          rw [← hCount, pow_succ, mul_assoc]
        let result := built.enlarge hExponent.le
        refine ⟨result, fun v => ?_⟩
        exact (hBuilt ⟨v.val, Set.mem_insert_of_mem _ v.property⟩).trans (hAttached v)
  exact go _ hBase hSub hRadius allocation rfl

/-- Place any number of leaves at earlier vertices with bounded labels, increasing the radius
linearly in the number of leaves. -/
theorem IntegerGraphFlow.extend_leaf_set [Finite V] {base target : Set V} (hSub : base ⊆ target)
    {radius P : ℤ} (hRadius : 0 ≤ radius) (hP : 0 ≤ P) (allocation : IntegerGraphFlow G base radius)
    (hParents : ∀ x ∈ target \ base, ∃ y : base, IsLeafAt G x y.val ∧ |allocation.label y| ≤ P) :
    ∃ result : IntegerGraphFlow G target (radius + (P + 2) * (target.ncard - base.ncard : ℕ)),
      ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
  classical
  have go (m : ℕ) : ∀ {base : Set V} (hSub : base ⊆ target) {radius : ℤ}, 0 ≤ radius →
      ∀ allocation : IntegerGraphFlow G base radius,
      (∀ x ∈ target \ base, ∃ y : base, IsLeafAt G x y.val ∧ |allocation.label y| ≤ P) →
      target.ncard - base.ncard = m → ∃ result : IntegerGraphFlow G target (radius + (P + 2) * m),
        ∀ v : base, result.label ⟨v.val, hSub v.property⟩ = allocation.label v := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro base hSub radius hRadius allocation hParents hm
      by_cases hEq : base = target
      · subst base
        have hm0 : m = 0 := by simpa using hm.symm
        let result := allocation.enlarge (show radius ≤ radius + (P + 2) * m by simp [hm0])
        exact ⟨result, fun _ => rfl⟩
      · have hDiff : (target \ base).Nonempty := by
          by_contra! h
          apply hEq
          exact Set.Subset.antisymm hSub fun w hw => by
            by_contra hn
            have : w ∈ target \ base := ⟨hw, hn⟩
            rwa [h] at this
        obtain ⟨x, hx⟩ := hDiff
        obtain ⟨y, hy, hY⟩ := hParents x hx
        let larger := insert x base
        have hLarger : larger ⊆ target := Set.insert_subset_iff.mpr ⟨hx.1, hSub⟩
        have hCount : target.ncard - larger.ncard + 1 = m := (remaining_after_insert hSub hx).trans hm
        obtain ⟨attached, hAttached⟩ := allocation.attach hRadius hx.2 y hy.1 (fun w _ hw => hy.2 w hw) hY
        have hNewParents (w) (hw : w ∈ target \ larger) :
            ∃ y : larger, IsLeafAt G w y.val ∧ |attached.label y| ≤ P := by
          have hBefore : w ∈ target \ base := ⟨hw.1, fun h => hw.2 (Set.mem_insert_of_mem _ h)⟩
          obtain ⟨z, hz, hZ⟩ := hParents w hBefore
          exact ⟨⟨z.val, Set.mem_insert_of_mem _ z.property⟩, hz, (hAttached z).symm ▸ hZ⟩
        obtain ⟨built, hBuilt⟩ := ih (target.ncard - larger.ncard) (by omega : target.ncard - larger.ncard < m)
          hLarger (by omega : 0 ≤ radius + P + 2) attached hNewParents rfl
        have hRad : radius + P + 2 + (P + 2) * (target.ncard - larger.ncard : ℕ) = radius + (P + 2) * m := by
          rw [← hCount, Nat.cast_add, Nat.cast_one]
          ring
        let result := built.enlarge hRad.le
        refine ⟨result, fun v => ?_⟩
        exact (hBuilt ⟨v.val, Set.mem_insert_of_mem _ v.property⟩).trans (hAttached v)
  exact go _ hSub hRadius allocation hParents rfl

end Lax902677Proofs

end

/-! ## Bounded Two -/

section

/-! The finite construction for the bounded two-hub case. -/

namespace Lax902677Proofs

open TwoShift

variable {V : Type*} [Finite V] {G : SimpleGraph V} {g b : V}

def boundedTwoRadius (K h : ℕ) : ℤ :=
  let M := (4 : ℤ) ^ (K + 1) * 4 ^ K
  M + (M + 2) * h

private noncomputable def inducedImageIso (G : SimpleGraph V) {core : Set V} (used : Set core) :
    (G.induce core).induce used ≃g G.induce (Subtype.val '' used) where
  toEquiv := Equiv.ofBijective
    (fun v : used => (⟨v.val.val, ⟨v.val, v.property, rfl⟩⟩ : (Subtype.val '' used : Set V)))
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : (Subtype.val '' used : Set V) → V) h)), by
      rintro ⟨_, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩⟩
  map_rel_iff' := Iff.rfl

private def castHubSeedCore {s t : Set V} (h : s = t) {u v : V} {cap : ℤ}
    (hus : u ∈ s) (hvs : v ∈ s) (hut : u ∈ t) (hvt : v ∈ t)
    (seed : HubSeedSubtree (G.induce s) ⟨u, hus⟩ ⟨v, hvs⟩ cap) :
    HubSeedSubtree (G.induce t) ⟨u, hut⟩ ⟨v, hvt⟩ cap := by
  cases h
  exact seed

private theorem rainbow_of_graph_seed {K : ℕ} (hTree : G.IsTree) (hgb : g ≠ b)
    (hg : g ∈ skeletonVertices G) (hb : b ∈ skeletonVertices G)
    (hK : Nat.card (skeletonVertices G) ≤ K)
    (seed : HubSeedSubtree (G.induce (twoHubCore G g b))
      ⟨g, skeleton_subset_twoHubCore hg⟩ ⟨b, skeleton_subset_twoHubCore hb⟩ (4 ^ (K + 1)))
    (hGQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G g).ncard)
    (hBQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G b).ncard) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  let target := twoHubCore G g b
  let start : Set V := Subtype.val '' seed.used
  let first : target := ⟨g, skeleton_subset_twoHubCore hg⟩
  let second : target := ⟨b, skeleton_subset_twoHubCore hb⟩
  let e := (inducedImageIso G seed.used).symm
  let f : start → ℤ := seed.seed.label ∘ e
  have hStart : start ⊆ target := by
    rintro v ⟨w, _, rfl⟩
    exact w.property
  have hStartG : g ∈ start := ⟨first, seed.seed.first_mem, rfl⟩
  have hStartB : b ∈ start := ⟨second, seed.seed.second_mem, rfl⟩
  have hRows : Set.range f = Set.range seed.seed.label := by
    rw [show f = seed.seed.label ∘ e from rfl, Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hCols : Set.range (fun a : (G.induce start).edgeSet => edgeSum f a.val) =
      Set.range (fun a : ((G.induce target).induce seed.used).edgeSet => edgeSum seed.seed.label a.val) := by
    have hEdge (a : (G.induce start).edgeSet) :
        edgeSum f a.val = edgeSum seed.seed.label (e.mapEdgeSet a).val := edgeSum_comp e seed.seed.label a.val
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact ⟨e.mapEdgeSet a, (hEdge a).symm⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨a', rfl⟩ := e.mapEdgeSet.surjective a
      exact ⟨a', hEdge a'⟩
  let initial : IntegerGraphFlow G start seed.radius :=
    ⟨f, seed.seed.label_injective.comp e.injective, seed.seed.colour_injective.comp_iso e, seed.seed.direction,
      by rw [hRows, hCols]; exact seed.seed.flow⟩
  have hInitialG : initial.label ⟨g, hStartG⟩ = 0 := by
    change seed.seed.label (e ⟨g, hStartG⟩) = 0
    rw [show e ⟨g, hStartG⟩ = (⟨first, seed.seed.first_mem⟩ : seed.used) by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      rfl]
    exact seed.seed.first_zero
  have hInitialB : initial.label ⟨b, hStartB⟩ = 1 := by
    change seed.seed.label (e ⟨b, hStartB⟩) = 1
    rw [show e ⟨b, hStartB⟩ = (⟨second, seed.seed.second_mem⟩ : seed.used) by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      rfl]
    exact seed.seed.second_one
  let middle := start ∪ skeletonVertices G
  have hMiddle : middle ⊆ target := Set.union_subset hStart skeleton_subset_twoHubCore
  have hStartConn : (G.induce start).Connected := e.connected_iff.mpr seed.tree.connected
  have hMiddleConn : (G.induce middle).Connected := SimpleGraph.induce_union_connected hStartConn.preconnected
    (skeleton_isTree hTree hg).connected.preconnected ⟨g, hStartG, hg⟩
  have hMore : middle.ncard - start.ncard ≤ K := by
    have hUnion := Set.ncard_union_le start (skeletonVertices G)
    change middle.ncard ≤ start.ncard + Nat.card (skeletonVertices G) at hUnion
    omega
  have hSeedRadius : 1 ≤ seed.radius := seed.seed.radius_pos
  obtain ⟨expanded, hExpanded⟩ := initial.extend_connected hTree.isAcyclic hStartConn hMiddleConn
    Set.subset_union_left hSeedRadius
  let M : ℤ := (4 : ℤ) ^ (K + 1) * 4 ^ K
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hExpandRadius : (4 : ℤ) ^ (middle.ncard - start.ncard) * seed.radius ≤ M := by
    unfold M
    rw [mul_comm ((4 : ℤ) ^ (K + 1))]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hMore) seed.radius_le (by omega) (by positivity)
  let capped := expanded.enlarge hExpandRadius
  have hParent (x : V) (hx : x ∈ target \ middle) :
      ∃ y : middle, IsLeafAt G x y.val ∧ |capped.label y| ≤ M := by
    have hOutside : x ∉ skeletonVertices G := fun h => hx.2 (Or.inr h)
    obtain ⟨y, hy, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hTree.connected hg hOutside
    let y' : middle := ⟨y, Or.inr hy⟩
    exact ⟨y', hLeaf, abs_le.mpr (capped.flow.rows ⟨y', rfl⟩)⟩
  obtain ⟨done, hDone⟩ := capped.extend_leaf_set hMiddle hM hM hParent
  let radius := boundedTwoRadius K (Nat.card target)
  have hDoneRadius : M + (M + 2) * (target.ncard - middle.ncard : ℕ) ≤ radius := by
    change M + (M + 2) * (target.ncard - middle.ncard : ℕ) ≤ M + (M + 2) * target.ncard
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le target.ncard middle.ncard) (by omega)
  let result := done.enlarge hDoneRadius
  have hZero : result.label first = 0 :=
    (hDone ⟨g, Or.inl hStartG⟩).trans ((hExpanded ⟨g, hStartG⟩).trans hInitialG)
  have hOne : result.label second = 1 :=
    (hDone ⟨b, Or.inl hStartB⟩).trans ((hExpanded ⟨b, hStartB⟩).trans hInitialB)
  let : Nonempty V := ⟨g⟩
  let : NeZero (Nat.card V) := ⟨Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩⟩
  have hRadius : 0 ≤ radius := by
    change 0 ≤ M + (M + 2) * Nat.card target
    positivity
  exact rainbow_of_two_hub_integer_flow rfl _ _ (leafNeighbours_disjoint_of_ne hgb) first second
    (fun v => v.property) (fun v => v.property) result.label result.labels_injective
    result.colours_injective hZero hOne radius hRadius result.direction result.flow hGQuota hBQuota

theorem rainbow_of_bounded_two_hubs {K : ℕ} (hTree : G.IsTree) (hgb : g ≠ b)
    (hK : Nat.card (skeletonVertices G) ≤ K)
    (hGQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G g).ncard)
    (hBQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 3 ≤ (leafNeighbours G b).ncard) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  have hR : 0 ≤ boundedTwoRadius K (Nat.card (twoHubCore G g b)) := by unfold boundedTwoRadius; positivity
  have hg : g ∈ skeletonVertices G := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; omega)
  have hb : b ∈ skeletonVertices G := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; omega)
  let target := twoHubCore G g b
  let first : target := ⟨g, skeleton_subset_twoHubCore hg⟩
  let second : target := ⟨b, skeleton_subset_twoHubCore hb⟩
  have hPruned : (G.induce target).IsTree := twoHubCore_isTree hTree hg
  obtain ⟨p, hp⟩ := hPruned.connected.exists_isPath first second
  have hpK : p.length + 1 ≤ K := (induced_path_order_le_original_skeleton p hp hg hb).trans hK
  by_cases hOff : ∀ w ∉ p.support, ((G.induce target).neighborSet w).Subsingleton
  · let lift := (SimpleGraph.Embedding.induce (G := G) target).toHom
    exact rainbow_of_caterpillar_path hTree (p.map lift) (hp.map Subtype.val_injective)
      (off_path_subsingleton_of_twoHubCore rfl rfl p hOff)
  · have hNonleaf : ∃ w ∉ p.support, ¬ ((G.induce target).neighborSet w).Subsingleton := by
      by_contra hn
      exact hOff (fun w hw => not_not.mp (fun h => hn ⟨w, hw, h⟩))
    have hDistinct : first ≠ second := fun h => hgb (congrArg Subtype.val h)
    obtain hSeed | hSeed := exists_hub_seed_subtree hPruned p hp hDistinct hNonleaf
    · obtain ⟨s⟩ := hSeed
      let s' : HubSeedSubtree (G.induce target) first second (4 ^ (K + 1)) :=
        ⟨s.used, s.radius, s.radius_le.trans (pow_le_pow_right₀ (by norm_num) (by omega)), s.tree, s.seed⟩
      exact rainbow_of_graph_seed hTree hgb hg hb hK s' hGQuota hBQuota
    · obtain ⟨s⟩ := hSeed
      have hSwap : twoHubCore G b g = target := by simp only [target, twoHubCore, Set.union_comm]
      have hSwap' : Nat.card (twoHubCore G b g) = Nat.card target := by rw [hSwap]
      let s' : HubSeedSubtree (G.induce target) second first (4 ^ (K + 1)) :=
        ⟨s.used, s.radius, s.radius_le.trans (pow_le_pow_right₀ (by norm_num) (by omega)), s.tree, s.seed⟩
      let reversed : HubSeedSubtree (G.induce (twoHubCore G b g))
          ⟨b, skeleton_subset_twoHubCore hb⟩ ⟨g, skeleton_subset_twoHubCore hg⟩ (4 ^ (K + 1)) := by
        exact castHubSeedCore hSwap.symm second.property first.property
          (skeleton_subset_twoHubCore hb) (skeleton_subset_twoHubCore hg) s'
      exact rainbow_of_graph_seed hTree hgb.symm hb hg hK reversed (by rwa [hSwap']) (by rwa [hSwap'])

/-- One unit of quota slack lets us delete and restore a direct hub leaf. -/
theorem both_of_bounded_two_hubs {K : ℕ} (hTree : G.IsTree) (hgb : g ≠ b)
    (hK : Nat.card (skeletonVertices G) ≤ K)
    (hGQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 4 ≤ (leafNeighbours G g).ncard)
    (hBQuota : 3 * boundedTwoRadius K (Nat.card (twoHubCore G g b)) + 4 ≤ (leafNeighbours G b).ncard) :
    (∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label) ∧
    (∃ label : V → ZMod (Nat.card V - 1), IsHarmoniousLabelling G label) := by
  classical
  refine ⟨rainbow_of_bounded_two_hubs hTree hgb hK (by omega) (by omega), ?_⟩
  have hRadius : 0 ≤ boundedTwoRadius K (Nat.card (twoHubCore G g b)) := by unfold boundedTwoRadius; positivity
  have hHub : 3 ≤ (leafNeighbours G g).ncard := by omega
  have hTotal : 2 ≤ Nat.card V := by
    have := Set.ncard_compl_add_ncard (leafNeighbours G g)
    omega
  obtain ⟨leaf, hLeaf⟩ := (Set.ncard_pos (s := leafNeighbours G g)).mp (by omega)
  have hKeep := hub_in_skeleton_delete_direct_leaf hLeaf hHub
  have hOther : b ≠ leaf := by
    intro h
    have hB : 2 ≤ (leafNeighbours G b).ncard := by omega
    have hb : b ∈ skeletonVertices G := hub_in_skeleton_of_two_direct_leaves (by
      rw [directLeavesFinset_card]; exact hB)
    exact leaf_outside_skeleton hLeaf (h ▸ hb)
  let W := {w : V // w ≠ leaf}
  let H := G.induce {w | w ≠ leaf}
  let g' : W := ⟨g, hLeaf.ne.symm⟩
  let b' : W := ⟨b, hOther⟩
  have hgb' : g' ≠ b' := fun h => hgb (congrArg Subtype.val h)
  have hK' : Nat.card (skeletonVertices H) ≤ K :=
    (Nat.card_congr (skeletonDeleteDirectLeafEquiv hLeaf hKeep)).le.trans hK
  have hG' : (leafNeighbours H g').ncard + 1 = (leafNeighbours G g).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, image_leafNeighbours_delete_direct_leaf hLeaf hKeep]
    exact Set.ncard_sdiff_singleton_add_one (s := leafNeighbours G g) (a := leaf) hLeaf
  have hB' : (leafNeighbours H b').ncard = (leafNeighbours G b).ncard :=
    leaf_count_delete_at_other_hub hLeaf hKeep b' hgb.symm
  have hSize' : Nat.card W = Nat.card V - 1 := card_delete_vertex leaf
  have hCore' : Nat.card (twoHubCore H g' b') = Nat.card (twoHubCore G g b) := by
    have hBefore := card_twoHubCore (G := G) hgb
    have hAfter := card_twoHubCore (G := H) hgb'
    change _ + _ + _ = Nat.card W at hAfter
    omega
  have hTree' : H.IsTree := isTree_delete_direct_leaf hTree hLeaf
  have after := rainbow_of_bounded_two_hubs (G := H) hTree' hgb' hK'
    (by rw [hCore']; omega) (by rw [hCore', hB']; omega)
  change ∃ label : W → ZMod (Nat.card W), IsRainbowBijection H label at after
  rw [hSize'] at after
  exact harmonious_of_direct_leaf_rainbow hTree hLeaf hTotal after

end Lax902677Proofs

end

/-! ## Two Hub Limits -/

section

/-! Uniformly bounded skeletons and a sublinear retained core give the
explicit two-hub leaf-quota cutoff. -/

open Filter Set
open scoped Topology

namespace Lax902677Proofs.TwoShift

def twoHubSkeletonRadius (K : ℕ) : ℤ := 4 ^ (K + 1) * 4 ^ K

def twoHubRadiusBound (K h : ℕ) : ℤ :=
  twoHubSkeletonRadius K + (twoHubSkeletonRadius K + 2) * h

theorem twoHubSkeletonRadius_pos (K : ℕ) : 0 < twoHubSkeletonRadius K := by
  unfold twoHubSkeletonRadius
  positivity

theorem twoHubSkeletonRadius_mono : Monotone twoHubSkeletonRadius := by
  intro K L hKL
  have h₁ : (4 : ℤ) ^ (K + 1) ≤ 4 ^ (L + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have h₂ : (4 : ℤ) ^ K ≤ 4 ^ L := pow_le_pow_right₀ (by decide) hKL
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem twoHubRadiusBound_mono {K L h : ℕ} (hKL : K ≤ L) :
    twoHubRadiusBound K h ≤ twoHubRadiusBound L h := by
  have hRadius := twoHubSkeletonRadius_mono hKL
  have hPlus : twoHubSkeletonRadius K + 2 ≤ twoHubSkeletonRadius L + 2 := by omega
  have hTerm := mul_le_mul_of_nonneg_right hPlus (Int.natCast_nonneg h)
  unfold twoHubRadiusBound
  omega

/-- The minimum leaf quota eventually exceeds the required radius even
after reserving one additional hub leaf for harmonious restoration. -/
theorem eventually_two_hub_quota {ι : Type*} {f : Filter ι}
    {skeletonSize deficit minQuota : ι → ℕ} {K : ℕ}
    (hBound : ∀ᶠ i in f, skeletonSize i ≤ K)
    (hSmall : Tendsto (fun i => (deficit i : ℝ) / (minQuota i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto minQuota f atTop) :
    ∀ᶠ i in f, 3 * twoHubRadiusBound (skeletonSize i) (deficit i) + 4 ≤ (minQuota i : ℤ) := by
  let D := twoHubSkeletonRadius K
  let constant : ℝ := ((3 * D + 4 : ℤ) : ℝ)
  let slope : ℝ := ((3 * (D + 2) : ℤ) : ℝ)
  have hQuotaReal : Tendsto (fun i => (minQuota i : ℝ)) f atTop :=
    tendsto_natCast_atTop_atTop.comp hQuota
  have hInv : Tendsto (fun i => (minQuota i : ℝ)⁻¹) f (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hQuotaReal
  have hSum : Tendsto (fun i => constant * (minQuota i : ℝ)⁻¹ +
      slope * ((deficit i : ℝ) / (minQuota i : ℝ))) f (𝓝 0) := by
    simpa only [mul_zero, zero_add] using (hInv.const_mul constant).add (hSmall.const_mul slope)
  have hNear : ∀ᶠ i in f, constant * (minQuota i : ℝ)⁻¹ +
      slope * ((deficit i : ℝ) / (minQuota i : ℝ)) < 1 :=
    hSum.eventually (Iio_mem_nhds (by norm_num))
  have hPos : ∀ᶠ i in f, (1 : ℝ) ≤ (minQuota i : ℝ) := hQuotaReal.eventually_ge_atTop 1
  filter_upwards [hBound, hNear, hPos] with i hiBound hiNear hiPos
  have hNumerator :
      (((3 * twoHubRadiusBound K (deficit i) + 4 : ℤ) : ℝ) / (minQuota i : ℝ)) =
        constant * (minQuota i : ℝ)⁻¹ + slope * ((deficit i : ℝ) / (minQuota i : ℝ)) := by
    dsimp [constant, slope, D, twoHubRadiusBound]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hStrict := (div_lt_iff₀ (by linarith : 0 < (minQuota i : ℝ))).mp
    (hNumerator.symm ▸ hiNear)
  rw [one_mul] at hStrict
  have hInt : 3 * twoHubRadiusBound K (deficit i) + 4 ≤ (minQuota i : ℤ) := by
    exact_mod_cast hStrict.le
  have hMono := twoHubRadiusBound_mono (h := deficit i) hiBound
  omega

end Lax902677Proofs.TwoShift

end

/-! ## Two Hub Quota Divergence -/

section

/-! A positive integer deficit that is negligible relative to a positive
leaf quota forces the quota to tend to infinity. -/

namespace Lax902677Proofs.TwoShift

open Filter
open scoped Topology

theorem tendsto_quota_atTop_of_positive_ratio {ι : Type*} {f : Filter ι}
    {deficit quota : ι → ℕ}
    (hDeficit : ∀ᶠ i in f, 1 ≤ deficit i)
    (hQuota : ∀ᶠ i in f, 1 ≤ quota i)
    (hRatio : Tendsto (fun i => (deficit i : ℝ) / (quota i : ℝ)) f (𝓝 0)) :
    Tendsto quota f atTop := by
  refine tendsto_atTop.2 fun k => ?_
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hSmall := hRatio.eventually_lt_const (one_div_pos.mpr hk)
  filter_upwards [hDeficit, hQuota, hSmall] with i hd hq hr
  have hdReal : 1 ≤ (deficit i : ℝ) := by exact_mod_cast hd
  have hqReal : 0 < (quota i : ℝ) := by exact_mod_cast hq
  have hr' := (div_lt_div_iff₀ hqReal hk).mp hr
  have hScale := mul_le_mul_of_nonneg_right hdReal hk.le
  have hGoal : (k : ℝ) ≤ (quota i : ℝ) := by linarith
  exact_mod_cast hGoal

end Lax902677Proofs.TwoShift

namespace Lax902677Proofs

theorem hub_in_skeleton_of_one_direct_leaf {V : Type*} [Finite V] {G : SimpleGraph V} {hub : V}
    (hConnected : G.Connected) (hSize : 3 ≤ Nat.card V)
    (hLeaves : 1 ≤ (directLeavesFinset G hub).card) :
    hub ∈ skeletonVertices G := by
  classical
  obtain ⟨leaf, hMem⟩ := Finset.card_pos.mp hLeaves
  have hLeaf := mem_directLeavesFinset.mp hMem
  by_contra hOutside
  have hSub : (G.neighborSet hub).Subsingleton := by
    simpa [skeletonVertices] using hOutside
  have hPair : (Set.univ : Set V) ⊆ {leaf, hub} := by
    intro v _
    change v = leaf ∨ v = hub
    by_contra! hExtra
    obtain ⟨p, hp⟩ := hConnected.exists_isPath leaf v
    have hpNonempty := SimpleGraph.Walk.not_nil_of_ne hExtra.1.symm (p := p)
    have hSnd := hLeaf.2 _ (p.adj_snd hpNonempty)
    have hHub : hub ∈ p.support :=
      hSnd ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hpNonempty)
    exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet hLeaf.1.ne.symm
      hExtra.2.symm hSub hHub
  have hCard := Set.ncard_le_ncard hPair
  rw [Set.ncard_univ, Set.ncard_pair hLeaf.1.ne] at hCard
  omega

end Lax902677Proofs

end

/-! ## Bounded Two Eventually -/

section

/-! The bounded two-hub lemma along a sequence of finite trees. -/

open Filter
open scoped Topology

namespace Lax902677Proofs

open TwoShift

/-- The bounded two-hub lemma. The deficit is the number of vertices outside
the two direct-leaf sets. Positivity of the quotas gives their usual
interpretation as the denominator of the asymptotic hypothesis. -/
theorem eventually_both_of_bounded_two_hubs {ι : Type*} {f : Filter ι}
    (n h : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (g b : ∀ i, Fin (n i))
    (hTree : ∀ᶠ i in f, (G i).IsTree) (hDistinct : ∀ᶠ i in f, g i ≠ b i)
    {K : ℕ} (hBound : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) ≤ K)
    (hSize : Tendsto n f atTop)
    (hQuotaPos : ∀ᶠ i in f, 1 ≤ min (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard)
    (hCount : ∀ᶠ i in f, h i + (leafNeighbours (G i) (g i)).ncard +
      (leafNeighbours (G i) (b i)).ncard = n i)
    (hSmall : Tendsto (fun i => (h i : ℝ) /
      (min (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard : ℕ)) f (𝓝 0)) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  let quota (i : ι) := min (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard
  have hEqCore : ∀ᶠ i in f, Nat.card (twoHubCore (G i) (g i) (b i)) = h i := by
    filter_upwards [hDistinct, hCount] with i hiNe hiCount
    have he := card_twoHubCore (G := G i) hiNe
    rw [Nat.card_fin] at he
    omega
  have hDeficitPos : ∀ᶠ i in f, 1 ≤ h i := by
    filter_upwards [hSize.eventually_ge_atTop 3, hTree, hQuotaPos, hEqCore]
      with i hiSize hiTree hiQuota hiCore
    have hGCount : 1 ≤ (leafNeighbours (G i) (g i)).ncard := hiQuota.trans (Nat.min_le_left _ _)
    have hg : g i ∈ skeletonVertices (G i) := hub_in_skeleton_of_one_direct_leaf hiTree.connected
      (by simpa only [Nat.card_fin] using hiSize) (by rw [directLeavesFinset_card]; exact hGCount)
    have hPositive : 0 < (twoHubCore (G i) (g i) (b i)).ncard :=
      (Set.ncard_pos (s := twoHubCore (G i) (g i) (b i))).mpr ⟨g i, skeleton_subset_twoHubCore hg⟩
    change 0 < Nat.card (twoHubCore (G i) (g i) (b i)) at hPositive
    omega
  have hSmall' : Tendsto (fun i => (h i : ℝ) / (quota i : ℝ)) f (𝓝 0) := hSmall
  have hQuota : Tendsto quota f atTop := tendsto_quota_atTop_of_positive_ratio hDeficitPos hQuotaPos hSmall'
  have hScale := eventually_two_hub_quota hBound hSmall' hQuota
  filter_upwards [hTree, hDistinct, hEqCore, hScale] with i hiTree hiNe hiCore hiScale
  let k := Nat.card (skeletonVertices (G i))
  have hLimit : 3 * boundedTwoRadius k (Nat.card (twoHubCore (G i) (g i) (b i))) + 4 ≤ (quota i : ℤ) := by
    rw [hiCore]
    exact hiScale
  have hG := hLimit.trans (show (quota i : ℤ) ≤ ((leafNeighbours (G i) (g i)).ncard : ℤ) by
    exact_mod_cast (Nat.min_le_left (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard))
  have hB := hLimit.trans (show (quota i : ℤ) ≤ ((leafNeighbours (G i) (b i)).ncard : ℤ) by
    exact_mod_cast (Nat.min_le_right (leafNeighbours (G i) (g i)).ncard (leafNeighbours (G i) (b i)).ncard))
  have hBoth := both_of_bounded_two_hubs (K := k) hiTree hiNe le_rfl hG hB
  rw [Nat.card_fin] at hBoth
  exact hBoth

end Lax902677Proofs

end
