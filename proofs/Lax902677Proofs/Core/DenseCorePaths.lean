import Lax902677Proofs.NeighborCount
import Lax902677Proofs.BoundedSkeletonGraph
import Lax902677Proofs.Core.ForestCut
import Lax902677Proofs.TreeCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! ## Dense Segment Packing -/

section

/-! Pack bounded paths inside the degree-two runs of a rooted tree. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

private theorem eq_of_good_ancestor (good : Finset V)
    (hChild : ∀ u ∈ good, ∀ v ∈ good, ∀ w ∈ good,
      P.parent v=u → P.parent w=u → v=w) :
    ∀ k v w, (∀ j ≤ k, P.ancestor j v ∈ good) → (∀ j ≤ k, P.ancestor j w ∈ good) →
      P.ancestor k v=P.ancestor k w → v=w := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro v w hv hw he
    have hParents : P.parent v=P.parent w := by
      apply ih (P.parent v) (P.parent w)
      · intro j hj
        rw [P.ancestor_parent]
        exact hv (j+1) (by omega)
      · intro j hj
        rw [P.ancestor_parent]
        exact hw (j+1) (by omega)
      · rw [P.ancestor_parent,P.ancestor_parent]
        exact he
    apply hChild (P.parent v) _ v _ w _ rfl hParents.symm
    · change P.ancestor 1 v ∈ good
      exact hv 1 (by omega)
    · exact hv 0 (by omega)
    · exact hw 0 (by omega)

private theorem maximal_good_segments (good : Finset V) (B : ℕ) :
    ∃ ends : Finset V, P.admissibleEnds B ends ∧
      (∀ v ∈ ends, P.segment B v ⊆ good) ∧
      ∀ v, B ≤ P.depth v → P.segment B v ⊆ good →
        ∃ u ∈ ends, ∃ w ∈ P.segment B v, w ∈ P.segment B u := by
  let families := (univ : Finset (Finset V)).filter fun E =>
    P.admissibleEnds B E ∧ ∀ u ∈ E, P.segment B u ⊆ good
  have hEmpty : ∅ ∈ families := by
    refine mem_filter.mpr ⟨mem_univ _,⟨fun _ h => (notMem_empty _ h).elim,?_⟩,?_⟩
    · exact fun _ h => (notMem_empty _ h).elim
    · exact fun _ h => (notMem_empty _ h).elim
  obtain ⟨ends,hEnds,hMax⟩ := exists_mem_eq_sup families ⟨∅,hEmpty⟩ card
  obtain ⟨hAd,hGood⟩ := (mem_filter.mp hEnds).2
  refine ⟨ends,hAd,hGood,?_⟩
  intro v hv hV
  by_cases hMem : v ∈ ends
  · exact ⟨v,hMem,v,P.mem_segment.mpr ⟨0,by omega,rfl⟩,P.mem_segment.mpr ⟨0,by omega,rfl⟩⟩
  by_contra! hMiss
  have hDis (u : V) (hu : u ∈ ends) : Disjoint (P.segment B v) (P.segment B u) :=
    disjoint_left.mpr fun w hw => hMiss u hu w hw
  have hPlus : insert v ends ∈ families := by
    refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hv
      · exact hAd.1 u hu
    · intro u hu w hw hNe
      rcases mem_insert.mp hu with he | hu'
      · rcases mem_insert.mp hw with he' | hw'
        · exact (hNe (he.trans he'.symm)).elim
        · rw [he]
          exact hDis _ hw'
      · rcases mem_insert.mp hw with he | hw'
        · rw [he]
          exact (hDis _ hu').symm
        · exact hAd.2 _ hu' _ hw' hNe
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hV
      · exact hGood _ hu
  have hLe := le_sup (f := card) hPlus
  rw [hMax,card_insert_of_notMem hMem] at hLe
  omega

theorem pack_good_segments (good : Finset V) (B : ℕ) (hRoot : P.root ∉ good)
    (hChild : ∀ u ∈ good, ∀ v ∈ good, ∀ w ∈ good,
      P.parent v=u → P.parent w=u → v=w) :
    let boundary := good.filter fun v => P.parent v ∉ good
    ∃ ends : Finset V, P.admissibleEnds B ends ∧ (∀ v ∈ ends, P.segment B v ⊆ good) ∧
      good.card ≤ (boundary.card+ends.card*(B+1))*(B+1) := by
  intro boundary
  obtain ⟨ends,hAd,hGood,hMax⟩ := P.maximal_good_segments good B
  let hit := boundary ∪ ends.biUnion (P.segment B)
  have hCert (v : V) (hv : v ∈ good) :
      ∃ k ≤ B, (∀ j ≤ k, P.ancestor j v ∈ good) ∧ P.ancestor k v ∈ hit := by
    by_cases hAll : ∀ j ≤ B, P.ancestor j v ∈ good
    · have hDepth : B ≤ P.depth v := by
        by_contra! hLt
        exact hRoot (P.ancestor_root v ▸ hAll (P.depth v) hLt.le)
      have hSub : P.segment B v ⊆ good := by
        intro u hu
        obtain ⟨k,hk,rfl⟩ := P.mem_segment.mp hu
        exact hAll k hk
      obtain ⟨u,hu,w,hw,hw'⟩ := hMax v hDepth hSub
      obtain ⟨k,hk,rfl⟩ := P.mem_segment.mp hw
      exact ⟨k,hk,fun j hj => hAll j (hj.trans hk),mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hw'⟩)⟩
    · push Not at hAll
      obtain ⟨j,hj,hBad⟩ := hAll
      have hSome : ∃ j, P.ancestor j v ∉ good := ⟨j,hBad⟩
      let i := Nat.find hSome
      have hI : i ≤ B := (Nat.find_min' hSome hBad).trans hj
      have hBadI : P.ancestor i v ∉ good := Nat.find_spec hSome
      have hPos : 0 < i := by
        by_contra! h
        have hi : i=0 := by omega
        exact hBadI (by rw [hi,P.ancestor_zero]; exact hv)
      let k := i-1
      have hStep : k+1=i := by dsimp only [k]; omega
      have hK : k < i := by omega
      have hBefore (j : ℕ) (hj : j ≤ k) : P.ancestor j v ∈ good := by
        by_contra h
        exact Nat.find_min hSome (hj.trans_lt hK) h
      have hPar : P.parent (P.ancestor k v) ∉ good := by
        rw [← P.ancestor_succ,hStep]
        exact hBadI
      exact ⟨k,by omega,hBefore,mem_union_left _ (mem_filter.mpr ⟨hBefore k le_rfl,hPar⟩)⟩
  let code : good → hit × Fin (B+1) := fun v =>
    (⟨P.ancestor (hCert v v.property).choose v,(hCert v v.property).choose_spec.2.2⟩,
      ⟨(hCert v v.property).choose,Nat.lt_succ_of_le (hCert v v.property).choose_spec.1⟩)
  have hCode : Function.Injective code := by
    intro v w he
    have hk : (hCert v v.property).choose=(hCert w w.property).choose :=
      congrArg (fun q : hit × Fin (B+1) => q.2.val) he
    have hAnc : P.ancestor (hCert v v.property).choose v=P.ancestor (hCert v v.property).choose w := by
      rw [hk]
      have h := congrArg (fun q : hit × Fin (B+1) => q.1.val) he
      change P.ancestor (hCert v v.property).choose ↑v = P.ancestor (hCert w w.property).choose ↑w at h
      rw [hk] at h
      exact h
    apply Subtype.ext
    apply P.eq_of_good_ancestor good hChild _ _ _ (hCert v v.property).choose_spec.2.1 _ hAnc
    rw [hk]
    exact (hCert w w.property).choose_spec.2.1
  have hCount := Fintype.card_le_of_injective code hCode
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hCount
  have hHit : hit.card ≤ boundary.card+ends.card*(B+1) := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    calc
      _ ≤ ∑ u ∈ ends, (P.segment B u).card := card_biUnion_le
      _ = _ := by
        rw [sum_congr rfl (fun u hu => P.segment_card (hAd.1 u hu)),sum_const,nsmul_eq_mul]
        rfl
  exact ⟨ends,hAd,hGood,hCount.trans (Nat.mul_le_mul_right _ hHit)⟩

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Dense Degree Counts -/

section

/-! Degree accounting for the nonleaf core and its many vertices of degree at most two. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem one_degree_controls_branching (d : V → ℕ) (hPos : ∀ v, 1 ≤ d v)
    (hSum : (∑ v, d v)+2 = 2*Fintype.card V) :
    let leaves := (univ : Finset V).filter (fun v => d v=1)
    let branch := (univ : Finset V).filter (fun v => 3 ≤ d v)
    branch.card+2 ≤ leaves.card ∧
    ∀ S : Finset V, (∑ v ∈ S, d v)+2 ≤ 2*S.card+leaves.card := by
  intro leaves branch
  have hDegree (v : V) : d v+(if d v=1 then 1 else 0) = 2+(d v-2) := by
    have := hPos v
    split_ifs <;> omega
  have hExcess : (∑ v, (d v-2))+2 = leaves.card := by
    have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hDegree v)
    rw [sum_add_distrib,sum_add_distrib] at h
    have hLeaf : ∑ v : V, (if d v=1 then (1:ℕ) else 0) = leaves.card := by
      rw [← sum_filter,sum_const]
      change leaves.card*1 = leaves.card
      simp
    rw [hLeaf,sum_const,card_univ] at h
    change (∑ v, d v)+leaves.card = Fintype.card V*2+∑ v, (d v-2) at h
    omega
  constructor
  · have hBranch : branch.card ≤ ∑ v, (d v-2) := by
      calc
        _ = ∑ _v ∈ branch, (1 : ℕ) := by simp
        _ ≤ ∑ v ∈ branch, (d v-2) := sum_le_sum (fun v hv => by have := (mem_filter.mp hv).2; omega)
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    omega
  · intro S
    have h := sum_le_sum (s := S) (fun v _ => show d v ≤ 2+(d v-2) by omega)
    rw [sum_add_distrib,sum_const] at h
    change (∑ v ∈ S, d v) ≤ S.card*2+∑ v ∈ S, (d v-2) at h
    have hSub : (∑ v ∈ S, (d v-2)) ≤ ∑ v, (d v-2) := sum_le_sum_of_subset (subset_univ _)
    omega

theorem exists_light_vertex_of_small_core_degree (degree coreDegree : V → ℕ) (maxSum : ℕ)
    (hPos : ∀ v, 1 ≤ coreDegree v) (hCore : (∑ v, coreDegree v)+2 = 2*Fintype.card V)
    (hDegree : ∑ v, degree v ≤ maxSum) :
    ∃ v, coreDegree v ≤ 2 ∧ degree v*Fintype.card V ≤ 2*maxSum := by
  let low := (univ : Finset V).filter (fun v => coreDegree v ≤ 2)
  let high := (univ : Finset V).filter (fun v => ¬coreDegree v ≤ 2)
  have hPartition : low.card+high.card=Fintype.card V := by
    simpa only [card_univ] using card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => coreDegree v ≤ 2)
  have hHigh : high.card+high.card ≤ Fintype.card V-2 := by
    have h := sum_le_sum (s := (univ : Finset V)) (fun v _ =>
      show 1+(if v ∈ high then 2 else 0) ≤ coreDegree v by
        by_cases hv : v ∈ high
        · have := (mem_filter.mp hv).2
          simp [hv]
          omega
        · simp [hv,hPos v])
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ] at h
    have hSet : (univ : Finset V).filter (fun v => v∈high) = high := by ext v; simp
    rw [hSet] at h
    change Fintype.card V*1+high.card*2 ≤ ∑ v, coreDegree v at h
    omega
  have hLow : Fintype.card V ≤ 2*low.card := by omega
  have hNE : low.Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,hMin⟩ := low.exists_min_image degree hNE
  have hAvg : low.card*degree v ≤ maxSum := calc
    _ = ∑ _w ∈ low, degree v := by simp
    _ ≤ ∑ w ∈ low, degree w := sum_le_sum (fun w hw => hMin w hw)
    _ ≤ ∑ w, degree w := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := hDegree
  refine ⟨v,(mem_filter.mp hv).2,?_⟩
  calc
    _ ≤ degree v*(2*low.card) := Nat.mul_le_mul_left _ hLow
    _ = 2*(low.card*degree v) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hAvg

end Lax902677Proofs.CompactDense

end

/-! ## Dense Core Paths -/

section

/-! The nonleaf core has enough disjoint nine-vertex intervals when there are few leaf parents. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open Compact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
  [Fintype (skeletonVertices T)]

def denseLeafParents : Finset (skeletonVertices T) :=
  univ.filter fun v => ∃ w, IsLeafAt T w v.val

theorem core_degree_eq_of_not_leaf_parent (hT : T.IsTree) (v : skeletonVertices T)
    (hv : v ∉ denseLeafParents T) : (T.induce (skeletonVertices T)).degree v = T.degree v.val := by
  have hInside : T.neighborSet v.val ⊆ skeletonVertices T := by
    intro w hw
    by_contra h
    obtain ⟨p,_,hp⟩ := outside_skeleton_leaf_at_skeleton hT.connected v.property h
    have hEq := hp.2 _ (show T.Adj v.val w from hw).symm
    exact hv (mem_filter.mpr ⟨mem_univ _,⟨w,hEq.symm ▸ hp⟩⟩)
  let e : (T.induce (skeletonVertices T)).neighborSet v ≃ T.neighborSet v.val :=
    ⟨fun w => ⟨w.val.val,w.property⟩,fun w => ⟨⟨w.val,hInside w.property⟩,w.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← neighbor_count,← neighbor_count]
  exact Nat.card_congr e

private theorem skeleton_degree_ge_two (v : skeletonVertices T) : 2 ≤ T.degree v.val := by
  by_contra! h
  apply v.property
  rw [← Set.ncard_le_one_iff_subsingleton,neighbor_count T]
  omega

theorem pack_dense_core_paths (hT : T.IsTree) (root : skeletonVertices T) (k : ℕ)
    (hRoom : 81*k+50*((denseLeafParents T).card+1) ≤ Fintype.card (skeletonVertices T)) :
    let U := T.induce (skeletonVertices T)
    let P := ParentDepth.ofTree (skeleton_isTree hT root.property) root
    ∃ ends : Finset (skeletonVertices T), ends.card=k ∧ P.admissibleEnds 8 ends ∧
      ∀ v ∈ ends, ∀ w ∈ P.segment 8 v, U.degree w=2 ∧ T.degree w.val=2 ∧ w ≠ root := by
  intro U P
  let S := skeletonVertices T
  let L := denseLeafParents T
  have hTree : U.IsTree := skeleton_isTree hT root.property
  have hSCard : 1 < Fintype.card S := by change _ ≤ Fintype.card S at hRoom; omega
  letI : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp hSCard
  have hPositive (v : S) : 1 ≤ U.degree v :=
    (U.degree_pos_iff_exists_adj v).mpr (hTree.connected.preconnected.exists_adj_of_nontrivial v)
  have hTreeCard : U.edgeFinset.card+1=Fintype.card S := by
    simpa only [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset,Nat.card_eq_fintype_card]
      using (tree_edge_count hTree)
  have hSum : (∑ v : S, U.degree v)+2=2*Fintype.card S := by
    rw [U.sum_degrees_eq_twice_card_edges]
    omega
  let leaf := (univ : Finset S).filter (fun v => U.degree v=1)
  let branch := (univ : Finset S).filter (fun v => 3 ≤ U.degree v)
  have hLeaf : leaf.card ≤ L.card := by
    apply card_le_card
    intro v hv
    by_contra hn
    have hCore := (mem_filter.mp hv).2
    rw [core_degree_eq_of_not_leaf_parent T hT v hn] at hCore
    have := skeleton_degree_ge_two T v
    omega
  obtain ⟨hBranch,hDegSum⟩ := one_degree_controls_branching (V := S) (fun v : S => U.degree v) hPositive hSum
  let good := (univ : Finset S).filter fun v => v ≠ root ∧ U.degree v=2 ∧ v ∉ L
  let bad : Finset S := goodᶜ
  have hPart : bad.card+good.card=Fintype.card S := card_compl_add_card good
  have hBad : bad.card ≤ 2*L.card+1 := by
    have hCover : bad ⊆ insert root (L ∪ branch) := by
      intro v hv
      by_contra! hh
      simp only [mem_insert,mem_union,not_or] at hh
      have hvL : v ∉ L := hh.2.1
      have hLow : U.degree v ≤ 2 := by
        by_contra! h
        exact hh.2.2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hHigh := skeleton_degree_ge_two T v
      rw [← core_degree_eq_of_not_leaf_parent T hT v hvL] at hHigh
      exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,hh.1,le_antisymm hLow hHigh,hvL⟩)
    have hUnion := (card_insert_le root (L ∪ branch)).trans (Nat.add_le_add_right (card_union_le L branch) 1)
    have hCount := (card_le_card hCover).trans hUnion
    change branch.card+2 ≤ leaf.card at hBranch
    omega
  have hRoot : root ∉ good := fun h => (mem_filter.mp h).2.1 rfl
  let O := RootedOrientation.ofTree (skeleton_isTree hT root.property) root
  have hParent (v : S) (hv : v ≠ root) : P.parent v = O.parent ⟨v,hv⟩ := by
    simp only [P,ParentDepth.ofTree,dif_pos hv,O]
  have hAdj (v : S) (hv : v ≠ root) : U.Adj v (P.parent v) := by
    rw [hParent v hv]
    exact O.adjacent ⟨v,hv⟩
  have hChild (u : S) (hu : u ∈ good) (v : S) (hv : v ∈ good) (w : S) (hw : w ∈ good)
      (hvu : P.parent v=u) (hwu : P.parent w=u) : v=w := by
    by_contra hNe
    have hU := (mem_filter.mp hu).2
    have hV := (mem_filter.mp hv).2.1
    have hW := (mem_filter.mp hw).2.1
    have hStep (x : S) (hx : x ≠ root) : P.depth (P.parent x)+1=P.depth x :=
      P.parent_depth x (by by_contra! h; exact hx (P.eq_root x (by omega)))
    have hVdepth := hStep v hV
    have hWdepth := hStep w hW
    have hUdepth := hStep u hU.1
    have hVne : v ≠ P.parent u := by
      intro he
      rw [hvu,he] at hVdepth
      omega
    have hWne : w ≠ P.parent u := by
      intro he
      rw [hwu,he] at hWdepth
      omega
    have hN : ({v,w,P.parent u} : Finset S) ⊆ U.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with he | hx
      · rw [he]
        have h := hAdj v hV
        rw [hvu] at h
        exact (U.mem_neighborFinset u v).mpr h.symm
      rcases mem_insert.mp hx with he | hx
      · rw [he]
        have h := hAdj w hW
        rw [hwu] at h
        exact (U.mem_neighborFinset u w).mpr h.symm
      · obtain rfl := mem_singleton.mp hx
        exact (U.mem_neighborFinset u _).mpr (hAdj u hU.1)
    have hCount := card_le_card hN
    rw [U.card_neighborFinset_eq_degree,hU.2.1,card_insert_of_notMem (by simp [hNe,hVne]),card_pair hWne] at hCount
    omega
  let boundary := good.filter fun v => P.parent v ∉ good
  have hBoundary : boundary.card ≤ 5*L.card+2 := by
    have hCover : boundary ⊆ bad.biUnion (fun v => U.neighborFinset v) := by
      intro v hv
      obtain ⟨hv,hno⟩ := mem_filter.mp hv
      exact mem_biUnion.mpr ⟨P.parent v,mem_compl.mpr hno,(U.mem_neighborFinset _ _).mpr (hAdj v (mem_filter.mp hv).2.1).symm⟩
    have hBd := (card_le_card hCover).trans card_biUnion_le
    simp_rw [U.card_neighborFinset_eq_degree] at hBd
    have hDeg := hDegSum bad
    change (∑ v ∈ bad, U.degree v)+2 ≤ 2*bad.card+leaf.card at hDeg
    omega
  obtain ⟨allEnds,hAd,hGood,hAll⟩ := P.pack_good_segments good 8 hRoot hChild
  change good.card ≤ (boundary.card+allEnds.card*9)*9 at hAll
  have hLarge : k ≤ allEnds.card := by change 81*k+50*(L.card+1) ≤ Fintype.card S at hRoom; omega
  obtain ⟨ends,hEnds,hCard⟩ := exists_subset_card_eq hLarge
  refine ⟨ends,hCard,⟨fun v hv => hAd.1 v (hEnds hv),fun v hv w hw h => hAd.2 v (hEnds hv) w (hEnds hw) h⟩,?_⟩
  intro v hv w hw
  have hw' := hGood v (hEnds hv) hw
  obtain ⟨hNe,hTwo,hL⟩ := (mem_filter.mp hw').2
  exact ⟨hTwo,(core_degree_eq_of_not_leaf_parent T hT w hL).symm.trans hTwo,hNe⟩

end

end Lax902677Proofs.CompactDense

end
