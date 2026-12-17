import Lax902677Proofs.NeighborCount
import Lax902677Proofs.Core.DenseBefore
import Lax902677Proofs.Core.DenseCorePaths
import Lax902677Proofs.Core.DenseLaneRepair
import Lax902677Proofs.Core.DenseLeafRepairBatch
import Lax902677Proofs.Core.DensePathState
import Lax902677Proofs.Core.DenseTreeParents
import Lax902677Proofs.TreeCounts

/-! ## Dense Path Held Step -/

section

/-! Set the missing colour by choosing both held leaves at once, with distinct new edge sums. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {S : Finset V} {n : ℕ} [NeZero n] {f : V → ZMod n} {v w a b : V}
  {p : ℝ} {d : ZMod n → PathCoin}

namespace PathDraw

theorem pendant_degree (h : IsLeafAt T v a) : T.degree v = 1 := by
  have hSet : T.neighborFinset v = {a} := by
    ext x
    rw [T.mem_neighborFinset,mem_singleton]
    exact ⟨h.2 x,fun e => e.symm ▸ h.1⟩
  rw [← T.card_neighborFinset_eq_degree,hSet,card_singleton]

theorem put_pendant (hF : DensePartial T S f) (h : IsLeafAt T v a) (hv : v ∉ S) (ha : a ∈ S)
    (x : ZMod n) (hx : x ∉ S.image f) (hc : x+f a ∉ denseUsedColours T S f) :
    let g := Function.update f v x
    DensePartial T (insert v S) g ∧ (insert v S).image g = insert x (S.image f) ∧
      denseUsedColours T (insert v S) g = insert (x+f a) (denseUsedColours T S f) := by
  have hSet : S ∩ T.neighborFinset v = {a} := by
    ext y
    rw [mem_inter,T.mem_neighborFinset,mem_singleton]
    exact ⟨fun hh => h.2 _ hh.2,by rintro rfl; exact ⟨ha,h.1⟩⟩
  obtain ⟨hu,hL,hC⟩ := dense_vertex_extension T S f hF v hv x hx (fun y _ he => by rw [h.2 _ he]; exact hc)
  refine ⟨hu,hL,?_⟩
  rw [hC,hSet,image_singleton,union_comm,singleton_union]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 3200 in
theorem finish_held (hd : repairs p d) (hF : DensePartial T S f)
    (hV : IsLeafAt T v a) (hW : IsLeafAt T w b) (hv : v ∉ S) (hw : w ∉ S)
    (hne : w ≠ v) (ha : a ∈ S) (hb : b ∈ S)
    (hRoom : ((3*(expense d T S f + 3) : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    let A := insert w (insert v S)
    ∃ g : V → ZMod n, DensePartial T A g ∧ (∀ u ∈ S, g u=f u) ∧
      reservedColour T A 2 g ∉ denseUsedColours T A g ∧ expense d T A g ≤ expense d T S f + 4 := by
  intro A
  let c := reservedColour T S 2 f
  let F := forbidden d T S f
  have hBound : F.card ≤ expense d T S f := forbidden_card
  obtain ⟨x,y,hX,hY,hXY,hXA,hYB,hC,hDiff,hXc,hYc⟩ := choose_dense_held_path_leaves d hd
    (f a) (f b) c F ((Nat.cast_le.mpr (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hBound 3))).trans hRoom)
  have hLabel {z : ZMod n} (hz : z ∈ Y d \ F) : z ∉ S.image f :=
    fun h => (mem_sdiff.mp hz).2 (mem_union_left _ (mem_inter.mpr ⟨h,(mem_sdiff.mp hz).1⟩))
  have hCol {z : ZMod n} (hz : z ∈ Z d \ F) : z ∉ denseUsedColours T S f :=
    fun h => (mem_sdiff.mp hz).2 (mem_union_right _ (mem_inter.mpr ⟨h,colour_start (mem_sdiff.mp hz).1⟩))
  let g := Function.update f v x
  let u := Function.update g w y
  obtain ⟨hG,hL,hK⟩ := put_pendant hF hV hv ha x (hLabel hX) (hCol hXA)
  have hKeep (z) (hz : z ∈ S) : g z = f z := Function.update_of_ne (fun h : z=v => hv (h ▸ hz)) _ _
  have hNew : y ∉ (insert v S).image g := by
    rw [show g = Function.update f v x from rfl,hL]
    exact fun h => (mem_insert.mp h).elim (Ne.symm hXY) (hLabel hY)
  have hNew' : y+g b ∉ denseUsedColours T (insert v S) g := by
    rw [hKeep b hb,show g = Function.update f v x from rfl,hK]
    exact fun h => (mem_insert.mp h).elim (Ne.symm hDiff) (hCol hYB)
  obtain ⟨hU,hL',hK'⟩ := put_pendant hG hW (fun h => (mem_insert.mp h).elim hne hw)
    (mem_insert_of_mem hb) y hNew hNew'
  have hLab : A.image u = insert y (insert x (S.image f)) := hL'.trans (congrArg (insert y) hL)
  have hUsed : denseUsedColours T A u =
      insert (y+f b) (insert (x+f a) (denseUsedColours T S f)) := by
    change denseUsedColours T _ (Function.update (Function.update f v x) w y) = _
    rw [hK',hK,show Function.update f v x b = f b from hKeep _ hb]
  refine ⟨u,hU,fun z hz => (Function.update_of_ne (fun he : z=w => hw (he ▸ hz)) _ _).trans
    (hKeep z hz),?_,?_⟩
  · have hc : reservedColour T A 2 u = c+x+y :=
      reservedColour_insert_two_leaves T S v w hv hw hne (pendant_degree hV) (pendant_degree hW) f x y
    rw [hc,hUsed]
    intro h
    rcases mem_insert.mp h with he | h
    · exact hYc he.symm
    exact (mem_insert.mp h).elim (Ne.symm hXc) (hCol hC)
  · have hGrow (z t : ZMod n) (U Q : Finset (ZMod n)) :
        (insert t (insert z U) ∩ Q).card ≤ (U ∩ Q).card+2 := by
      have hSub : insert t (insert z U) ∩ Q ⊆ insert t (insert z (U ∩ Q)) := by
        intro x hx
        simp only [mem_insert,mem_inter] at hx ⊢
        tauto
      have := card_le_card hSub
      have := card_insert_le t (insert z (U ∩ Q))
      have := card_insert_le z (U ∩ Q)
      omega
    unfold expense
    rw [hLab,hUsed]
    have := hGrow x y (S.image f) (Y d)
    have := hGrow (x+f a) (y+f b) (denseUsedColours T S f) (colours d)
    omega

end PathDraw

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Held Pair -/

section

/-! Choose the two held leaves before constructing the levels, so that their parents can be included in the core. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

structure HeldPair (T : SimpleGraph V) where
  v : V
  w : V
  a : V
  b : V
  first : IsLeafAt T v a
  second : IsLeafAt T w b
  different : w ≠ v
  left : a ∈ skeletonVertices T
  right : b ∈ skeletonVertices T

theorem choose_held_pair (hT : T.IsTree) [Nontrivial V] (root : skeletonVertices T) :
    Nonempty (HeldPair T) := by
  let leaves := univ.filter (fun v => T.degree v = 1)
  have hEdges : T.edgeFinset.card+1=Fintype.card V := by
    rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset]
    simpa only [Nat.card_eq_fintype_card] using (tree_edge_count hT)
  have hDegree (v) : 0 < T.degree v :=
    (T.degree_pos_iff_exists_adj v).mpr (hT.connected.preconnected.exists_adj_of_nontrivial v)
  have hSum : 2*Fintype.card V ≤ 2*T.edgeFinset.card + leaves.card := by
    calc
      2*Fintype.card V = ∑ _ : V, (2:ℕ) := by simp [mul_comm]
      _ ≤ ∑ v, (T.degree v + if T.degree v = 1 then 1 else 0) := by
        apply sum_le_sum
        intro v _
        have := hDegree v
        split <;> omega
      _ = _ := by rw [sum_add_distrib,T.sum_degrees_eq_twice_card_edges,← sum_filter]; simp [leaves]
  have hLeaf (v) (hv : v ∈ leaves) : ∃ a ∈ skeletonVertices T, IsLeafAt T v a := by
    apply outside_skeleton_leaf_at_skeleton hT.connected root.property
    rw [skeletonVertices,Set.mem_setOf_eq,not_not,← Set.ncard_le_one_iff_subsingleton,neighbor_count T]
    exact (mem_filter.mp hv).2.le
  obtain ⟨v,hv,w,hw,he⟩ := one_lt_card.mp (show 1 < leaves.card by omega)
  obtain ⟨a,ha,hv'⟩ := hLeaf _ hv
  obtain ⟨b,hb,hw'⟩ := hLeaf _ hw
  exact ⟨⟨v,w,a,b,hv',hw',he.symm,ha,hb⟩⟩

namespace HeldPair

variable (H : HeldPair T)

def keep := ({H.v,H.w} : Finset V)

def forced := ({H.a,H.b} : Finset V)

theorem forced_size : H.forced.card ≤ 2 := (card_insert_le _ _).trans_eq (by simp)

theorem not_held {u} (hu : u ∈ skeletonVertices T) : u ∉ H.keep := by
  intro h
  rcases mem_insert.mp h with he|he
  · exact leaf_outside_skeleton H.first (he ▸ hu)
  · exact leaf_outside_skeleton H.second (mem_singleton.mp he ▸ hu)

theorem not_two {u} (hu : T.degree u=2) : u ∉ H.keep := by
  intro h
  rcases mem_insert.mp h with rfl|h
  · rw [PathDraw.pendant_degree H.first] at hu; contradiction
  · rw [mem_singleton.mp h,PathDraw.pendant_degree H.second] at hu; contradiction

end HeldPair

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Clean Runs -/

section

/-! Extract disjoint directed nine-vertex runs avoiding the entire marked core. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open Compact

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ}

structure CleanRuns (L : TreeLayers T r M) (I : Type*) where
  run : I × Fin 9 ↪ V
  clean : ∀ i j, run (i,j) ∉ L.core
  degree : ∀ i j, T.degree (run (i,j)) = 2
  parent : ∀ i (j : Fin 8), L.parent (run (i,j.succ)) = some (run (i,j.castSucc))

theorem skeleton_direction (hT : T.IsTree) (root : skeletonVertices T) (L : TreeLayers T root.val M) :
    let P := ParentDepth.ofTree (skeleton_isTree hT root.property) root
    ∀ v : skeletonVertices T, v ≠ root → L.parent v.val = some (P.parent v).val := by
  intro P
  have hAdj (v : skeletonVertices T) (h : v ≠ root) : T.Adj v.val (P.parent v).val := by
    let O := RootedOrientation.ofTree (skeleton_isTree hT root.property) root
    have he : P.parent v = O.parent ⟨v,h⟩ := by simp only [P,ParentDepth.ofTree,dif_pos h,O]
    rw [he]
    exact O.adjacent ⟨v,h⟩
  have hDepth (v : skeletonVertices T) (h : v ≠ root) : P.depth (P.parent v)+1 = P.depth v :=
    P.parent_depth _ (Nat.pos_of_ne_zero (fun he => h (P.eq_root v he)))
  have hMain (k) (v : skeletonVertices T) (hk : P.depth v < k) (hv : v ≠ root) :
      L.parent v.val = some (P.parent v).val := by
    induction k generalizing v with
    | zero => omega
    | succ k ih =>
      refine (L.edges _ _ (hAdj v hv)).resolve_right ?_
      intro h
      by_cases he : P.parent v = root
      · rw [he,L.root] at h
        contradiction
      have hd := hDepth v hv
      have hi := ih (P.parent v) (by omega) he
      have hx : P.parent (P.parent v) = v := Subtype.ext (Option.some.inj (hi.symm.trans h))
      have hd' := hDepth _ he
      rw [hx] at hd'
      omega
  exact fun v => hMain (P.depth v+1) v (Nat.lt_succ_self _)

theorem avoid_runs {J : Type*} [Fintype J] [DecidableEq J] (run : J × Fin 9 ↪ V)
    (core : Finset V) (k : ℕ) (h : k + core.card ≤ Fintype.card J) :
    ∃ pick : Fin k ↪ J, ∀ i j, run (pick i,j) ∉ core := by
  let bad := univ.filter (fun i : J => ∃ j, run (i,j) ∈ core)
  have hPick (i : bad) : ∃ j, run (i.val,j) ∈ core := (mem_filter.mp i.property).2
  choose j hj using hPick
  let f (i : bad) : core := ⟨run (i.val,j i),hj i⟩
  have hi : Function.Injective f := by
    intro i l he
    exact Subtype.ext (congrArg Prod.fst (run.injective (congrArg Subtype.val he)))
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  have hEnough : Fintype.card (Fin k) ≤ Fintype.card ↥(badᶜ : Finset J) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl]
    omega
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hEnough
  exact ⟨⟨fun i => (p i).val,fun _ _ he => p.injective (Subtype.ext he)⟩,fun i t ht =>
    mem_compl.mp (p i).property (mem_filter.mpr ⟨mem_univ _,t,ht⟩)⟩

set_option maxHeartbeats 850000 in
theorem choose_clean_runs [Fintype (skeletonVertices T)] (hT : T.IsTree)
    (root : skeletonVertices T) (L : TreeLayers T root.val M) (k e : ℕ) (hC : L.core.card ≤ e)
    (hRoom : 81*(k+e)+50*((denseLeafParents T).card+1) ≤ Fintype.card (skeletonVertices T)) :
    Nonempty (CleanRuns L (Fin k)) := by
  let P := ParentDepth.ofTree (skeleton_isTree hT root.property) root
  obtain ⟨ends,hCount,hAd,hGood⟩ := pack_dense_core_paths T hT root (k+e) hRoom
  have hIn (x : ends) (j : ℕ) (hj : j ≤ 8) : P.ancestor j x.val ∈ P.segment 8 x.val :=
    P.mem_segment.mpr ⟨j,hj,rfl⟩
  let v (x : ends × Fin 9) := (P.ancestor (8-x.2.val) x.1.val).val
  have hi : Function.Injective v := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have ha : P.ancestor (8-i.val) x.val = P.ancestor (8-j.val) y.val := Subtype.ext he
    have he' : x=y := by
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (hAd.2 x.val x.property y.val y.property hne)
        (hIn x (8-i.val) (by omega)) (ha.symm ▸ hIn y (8-j.val) (by omega))
    subst y
    have h := congrArg P.depth ha
    have hx : 8 ≤ P.depth x.val := hAd.1 _ x.property
    rw [P.depth_ancestor (by omega),P.depth_ancestor (by omega)] at h
    have heq : i=j := Fin.ext (by omega)
    rw [heq]
  let all : ends × Fin 9 ↪ V := ⟨v,hi⟩
  obtain ⟨pick,hFree⟩ := avoid_runs all L.core k (by rw [Fintype.card_coe,hCount]; omega)
  let run : Fin k × Fin 9 ↪ V := ⟨fun x => v (pick x.1,x.2),fun x y he =>
    Prod.ext (pick.injective (congrArg Prod.fst (hi he))) (congrArg (fun p : ends × Fin 9 => p.2) (hi he))⟩
  refine ⟨⟨run,hFree,fun i j => (hGood _ (pick i).property _ (hIn _ (8-j.val) (by omega))).2.1,?_⟩⟩
  intro i j
  change L.parent (P.ancestor (8-(j.val+1)) (pick i).val).val =
    some (P.ancestor (8-j.val) (pick i).val).val
  rw [show 8-j.val = 8-(j.val+1)+1 by omega,P.ancestor_succ]
  exact skeleton_direction hT root L _ (hGood _ (pick i).property _
    (hIn _ (8-(j.val+1)) (by omega))).2.2

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Sites -/

section

/-! Order each run from its upper stub to its lower stub, with all levels increasing. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

def path : I × Fin 7 ↪ V :=
  ⟨fun x => P.run (x.1,x.2.succ.castSucc),fun x y he => by
    have h := P.run.injective he
    have e : x.2.val+1 = y.2.val+1 := congrArg (fun t : I × Fin 9 => t.2.val) h
    exact Prod.ext (congrArg (fun p : I × Fin 9 => p.1) h) (Fin.ext (show x.2.val=y.2.val by omega))⟩

def head (i : I) := P.run (i,1)
def tail (i : I) := P.run (i,8)
def even (i : I) (j : Fin 4) := P.path (i,pathEvenIndex j)

def marks := univ.image P.head

theorem head_injective : Function.Injective P.head := fun _ _ h => congrArg Prod.fst (P.run.injective h)

theorem mark_card : P.marks.card = Fintype.card I := by
  rw [marks,card_image_of_injective _ P.head_injective,card_univ]

theorem mem_marks (i) : P.head i ∈ P.marks := mem_image_of_mem _ (mem_univ _)

theorem even_zero (i) : P.even i 0 = P.head i := rfl

theorem path_adj (i) (j : Fin 6) : T.Adj (P.path (i,j.castSucc)) (P.path (i,j.succ)) :=
  (L.adjacent _ _ (P.parent i j.succ.castSucc)).symm

theorem path_degree (i) (j : Fin 7) : T.degree (P.path (i,j)) = 2 := P.degree _ _

theorem path_free (i) (j : Fin 7) : P.path (i,j) ∉ L.core := P.clean _ _

theorem path_ne_root (i) (j : Fin 7) : P.path (i,j) ≠ r := fun he => P.path_free i j (he.symm ▸ L.root_mem)

theorem level_step (i) (j : Fin 8) :
    L.level (P.run (i,j.succ)) = L.level (P.run (i,j.castSucc)) + 1 :=
  L.succ _ _ (P.clean i _) (P.parent i j)

theorem increasing (i) : StrictMono (fun j : Fin 9 => L.level (P.run (i,j))) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  exact (P.level_step i j).symm.le

theorem head_before_tail (i) : L.time P.marks (P.head i) < L.time P.marks (P.tail i) :=
  L.time_strict _ (P.increasing i (by decide : (1:Fin 9)<8))

theorem neighbours (i) (j : Fin 7) {x} (h : T.Adj (P.path (i,j)) x) :
    x = P.run (i,j.castSucc.castSucc) ∨ x = P.run (i,j.succ.succ) := by
  let u := P.run (i,j.castSucc.castSucc)
  let v := P.run (i,j.succ.succ)
  let B := T.neighborFinset (P.path (i,j))
  have ha : u ∈ B := (T.mem_neighborFinset _ _).mpr (L.adjacent _ _ (P.parent i j.castSucc))
  have hb : v ∈ B := (T.mem_neighborFinset _ _).mpr (L.adjacent _ _ (P.parent i j.succ)).symm
  have he : u ≠ v := by
    intro e
    have h' : j.val = j.val+1+1 := congrArg (fun z : I × Fin 9 => z.2.val) (P.run.injective e)
    omega
  have hEq : ({u,v} : Finset V) = B := by
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [show B = T.neighborFinset (P.path (i,j)) from rfl,T.card_neighborFinset_eq_degree,
      P.path_degree,card_insert_of_notMem (by simpa using he),card_singleton]
  have hx : x ∈ B := (T.mem_neighborFinset _ _).mpr h
  rw [← hEq,mem_insert,mem_singleton] at hx
  exact hx

theorem mark_bound (hM : 2 ≤ M) (x) : (P.marks.filter (T.Adj x)).card ≤ M := by
  by_cases hh : (P.marks.filter (T.Adj x)).Nonempty
  · obtain ⟨v,hv⟩ := hh
    obtain ⟨hm,ha⟩ := mem_filter.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    have hx : T.degree x=2 := by
      rcases P.neighbours i 0 ha.symm with he|he <;> rw [he,P.degree]
    have hs : P.marks.filter (T.Adj x) ⊆ T.neighborFinset x :=
      fun _ h => (T.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
    exact (card_le_card hs).trans (by rw [T.card_neighborFinset_eq_degree,hx]; exact hM)
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty]
  exact Nat.zero_le _

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Region -/

section

/-! The ordinary representatives exclude the two held leaves and six vertices per path. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

def removed := univ.image (fun u : I × Fin 6 => P.path (u.1,u.2.succ))

def region := P.removedᶜ \ H.keep

theorem removed_card : P.removed.card = 6*Fintype.card I := by
  have h : Function.Injective (fun u : I × Fin 6 => P.path (u.1,u.2.succ)) := by
    intro x y he
    have he' := P.path.injective he
    exact Prod.ext (congrArg (fun z : I × Fin 7 => z.1) he')
      (Fin.succ_injective _ (congrArg (fun z : I × Fin 7 => z.2) he'))
  rw [removed,card_image_of_injective _ h,card_univ,Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem region_card : (P.region H).card + 6*P.marks.card ≤ Fintype.card V := by
  have h : (P.region H).card ≤ P.removedᶜ.card := card_le_card sdiff_subset
  rw [P.mark_card,← P.removed_card]
  exact (Nat.add_le_add_right h _).trans_eq (card_compl_add_card _)

theorem removed_iff (i) (j : Fin 9) :
    P.run (i,j) ∈ P.removed ↔ 2 ≤ j.val ∧ j.val ≤ 7 := by
  constructor
  · intro h
    obtain ⟨⟨k,l⟩,_,he⟩ := mem_image.mp h
    have eq : l.val+1+1=j.val := congrArg (fun z : I × Fin 9 => z.2.val) (P.run.injective he)
    omega
  · intro h
    let l : Fin 6 := ⟨j.val-2,by omega⟩
    have he : l.succ.succ.castSucc = j := Fin.ext (by simp only [l,Fin.val_castSucc,Fin.val_succ]; omega)
    exact mem_image.mpr ⟨(i,l),mem_univ _,congrArg (fun k => P.run (i,k)) he⟩

theorem region_iff (i) (j : Fin 9) :
    P.run (i,j) ∈ P.region H ↔ j.val ≤ 1 ∨ j.val = 8 := by
  rw [region,mem_sdiff,mem_compl,P.removed_iff]
  rw [and_iff_left (H.not_two (P.degree i j))]
  omega

theorem head_mem (i) : P.head i ∈ P.region H := (P.region_iff H i 1).mpr (by decide)

theorem tail_mem (i) : P.tail i ∈ P.region H := (P.region_iff H i 8).mpr (by decide)

theorem marks_sub : P.marks ⊆ P.region H := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact P.head_mem H i

theorem core_mem {v} (hv : v ∈ L.core) (h : v ∈ skeletonVertices T) : v ∈ P.region H := by
  refine mem_sdiff.mpr ⟨mem_compl.mpr ?_,H.not_held h⟩
  intro he
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
  exact P.path_free i j.succ hv

theorem root_mem (hr : r ∈ skeletonVertices T) : r ∈ P.region H := P.core_mem H L.root_mem hr

theorem parent_inside (hForce : H.forced ⊆ L.core) : H.a ∈ P.region H ∧ H.b ∈ P.region H :=
  ⟨P.core_mem H (hForce (mem_insert_self _ _)) H.left,
    P.core_mem H (hForce (mem_insert_of_mem (mem_singleton_self _))) H.right⟩

theorem waiting_ends (hM : 2 ≤ M) (F : Front L (P.region H) P.marks false) (i) :
    P.head i ∈ F.waiting ∧ P.tail i ∈ F.waiting := by
  have hFree (j : Fin 8) (hj : P.run (i,j.succ) ∈ P.region H) :
      P.run (i,j.succ) ∈ F.waiting := by
    apply mem_sdiff.mpr
    refine ⟨hj,?_⟩
    rw [Front.start,F.only rfl,union_empty]
    intro hh
    rcases mem_union.mp hh with hc|hs
    · exact P.clean i j.succ (mem_inter.mp hc).2
    obtain ⟨u,hu,hp⟩ := (mem_filter.mp (F.stars_sub hs)).2.2.2.2
    have eq := Option.some.inj (hp.symm.trans (P.parent i j))
    have hHigh := (mem_filter.mp (mem_inter.mp hu).1).2
    rw [eq,P.degree] at hHigh
    omega
  exact ⟨hFree 0 (P.head_mem H i),hFree 7 (P.tail_mem H i)⟩

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Bundles -/

section

/-! Group the three other even positions of each reserved path with its upper representative. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

def bundle (v : V) :=
  if h : ∃ i, P.head i = v then univ.image (P.even h.choose) else {v}

def expand (U : Finset V) := U.biUnion P.bundle

theorem bundle_head (i) : P.bundle (P.head i) = univ.image (P.even i) := by
  have h : ∃ k, P.head k = P.head i := ⟨i,rfl⟩
  rw [bundle,dif_pos h,P.head_injective h.choose_spec]

theorem bundle_plain {v} (hv : v ∉ P.marks) : P.bundle v = {v} := by
  rw [bundle,dif_neg]
  exact fun ⟨i,hi⟩ => hv (hi ▸ P.mem_marks i)

theorem even_inj : Function.Injective (fun z : I × Fin 4 => P.even z.1 z.2) := by
  intro x y he
  have he' : (x.1,pathEvenIndex x.2) = (y.1,pathEvenIndex y.2) := P.path.injective he
  have eq : 2*x.2.val = 2*y.2.val := congrArg (fun p : I × Fin 7 => p.2.val) he'
  exact Prod.ext (congrArg (fun p : I × Fin 7 => p.1) he') (Fin.ext (by omega))

theorem bundle_self (v) : v ∈ P.bundle v := by
  by_cases h : v ∈ P.marks
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [P.bundle_head]
    exact mem_image.mpr ⟨0,mem_univ _,P.even_zero i⟩
  rw [P.bundle_plain h]
  exact mem_singleton_self _

theorem bundle_even (i j) : P.even i j ∈ P.bundle (P.head i) := by
  rw [P.bundle_head]
  exact mem_image_of_mem _ (mem_univ _)

theorem bundle_cases {v w} (hw : w ∈ P.bundle v) :
    w = v ∨ ∃ (i : I) (j : Fin 3), v = P.head i ∧ w = P.even i j.succ := by
  by_cases h : v ∈ P.marks
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [P.bundle_head] at hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    induction j using Fin.cases with
    | zero => exact .inl (P.even_zero _)
    | succ j => exact .inr ⟨i,j,rfl,rfl⟩
  rw [P.bundle_plain h] at hw
  exact .inl (mem_singleton.mp hw)

theorem extra_out (i) (j : Fin 3) : P.even i j.succ ∉ P.region H := by
  change P.run (i,(pathEvenIndex j.succ).succ.castSucc) ∉ P.region H
  rw [P.region_iff]
  simp only [pathEvenIndex,Fin.val_castSucc,Fin.val_succ]
  omega

theorem owner {v w} (hv : v ∈ P.region H) (hw : w ∈ P.bundle v) (hw' : w ∈ P.region H) : w = v := by
  rcases P.bundle_cases hw with h|⟨i,j,_,rfl⟩
  · exact h
  exact (P.extra_out H i j hw').elim

theorem separate {u v} (hu : u ∈ P.region H) (hv : v ∈ P.region H) (hne : u ≠ v) :
    Disjoint (P.bundle u) (P.bundle v) := by
  apply disjoint_left.mpr
  intro w hw hw'
  rcases P.bundle_cases hw with rfl|⟨i,j,rfl,rfl⟩
  · exact hne (P.owner H hv hw' hu)
  rcases P.bundle_cases hw' with h|⟨k,l,rfl,h⟩
  · exact hne (P.owner H hu (h ▸ hw) hv).symm
  have he := P.even_inj (a₁ := (i,j.succ)) (a₂ := (k,l.succ)) h
  exact hne (congrArg P.head (congrArg Prod.fst he))

theorem expand_self (U) : U ⊆ P.expand U := fun v hv => mem_biUnion.mpr ⟨v,hv,P.bundle_self _⟩

theorem expand_mono {U W} (h : U ⊆ W) : P.expand U ⊆ P.expand W := by
  intro x hx
  obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨_,h hv,hx⟩

theorem expand_restrict {U} (h : U ⊆ P.region H) {v} (hv : v ∈ P.region H) :
    v ∈ P.expand U ↔ v ∈ U := by
  refine ⟨fun hx => ?_,fun hx => P.expand_self _ hx⟩
  obtain ⟨w,hw,hv'⟩ := mem_biUnion.mp hx
  exact (P.owner H (h hw) hv' hv).symm ▸ hw

theorem expand_free {U} (h : U ⊆ P.region H) {v} (hv : v ∈ P.expand U) : v ∉ H.keep := by
  obtain ⟨w,hw,hv⟩ := mem_biUnion.mp hv
  rcases P.bundle_cases hv with rfl|⟨i,j,_,rfl⟩
  · exact (mem_sdiff.mp (h hw)).2
  exact H.not_two (P.path_degree _ _)

theorem expand_clean {U} (h : Disjoint U P.marks) : P.expand U = U := by
  apply Subset.antisymm _ (P.expand_self _)
  intro v hv
  obtain ⟨w,hw,hv⟩ := mem_biUnion.mp hv
  rw [P.bundle_plain (disjoint_left.mp h hw),mem_singleton] at hv
  exact hv.symm ▸ hw

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Reach -/

section

/-! At the boundary of a selected path only the lower stub can see an extra labelled position. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

theorem in_expansion {i : I} {j : Fin 9} (hv : P.run (i,j) ∈ P.expand (P.region H)) :
    j.val ≤ 1 ∨ j.val = 8 ∨ j.val%2 = 1 := by
  obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hv
  rcases P.bundle_cases hx with he|⟨k,l,_,he⟩
  · have h := (P.region_iff H i j).mp (he.symm ▸ hv)
    tauto
  have h : j.val = 2*(l.val+1)+1 := congrArg (fun z : I × Fin 9 => z.2.val) (P.run.injective he)
  omega

theorem extra_adj (i) (j : Fin 3) {v} (hv : v ∈ P.expand (P.region H))
    (he : T.Adj (P.even i j.succ) v) : v = P.tail i ∧ j.val = 2 := by
  rcases P.neighbours i (pathEvenIndex j.succ) he with h|h
  · have h' := P.in_expansion H (h ▸ hv : P.run (i,(pathEvenIndex j.succ).castSucc.castSucc) ∈ _)
    simp only [pathEvenIndex,Fin.val_castSucc,Fin.val_succ] at h'
    omega
  · have h' := P.in_expansion H (h ▸ hv : P.run (i,(pathEvenIndex j.succ).succ.succ) ∈ _)
    simp only [pathEvenIndex,Fin.val_succ] at h'
    have hj : j = 2 := Fin.ext (by change j.val=2; omega)
    subst j
    exact ⟨h,rfl⟩

theorem parent_case (hr : r ∈ skeletonVertices T)
    {v u} (hv : v ∈ P.region H) (hp : L.parent v=some u) :
    u ∈ P.region H ∨ ∃ i, v=P.tail i ∧ u=P.even i 3 := by
  by_cases hu : u ∈ P.removed
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hu
    right
    rcases P.neighbours i j.succ (L.adjacent _ _ hp).symm with he|he
    · have ha : L.parent (P.path (i,j.succ)) = some v := by
        rw [he]
        exact P.parent i j.succ.castSucc
      have hd := L.distance _ _ ha
      exfalso
      exact (Nat.lt_of_succ_le hd.le).asymm (Nat.lt_of_succ_le (L.distance _ _ hp).le)
    · have h := (P.region_iff H i j.succ.succ.succ).mp (he ▸ hv)
      simp only [Fin.val_succ] at h
      have hj : j = 5 := Fin.ext (by change j.val=5; omega)
      subst j
      exact ⟨i,he,rfl⟩
  exact .inl (mem_sdiff.mpr ⟨mem_compl.mpr hu,H.not_held (L.parent_not_leaf hr hp)⟩)

theorem base_inside : pathBase P.path ⊆ insert H.w (insert H.v (P.expand (P.region H))) := by
  intro x hx
  by_cases h : x ∈ H.keep
  · rcases mem_insert.mp h with h|h
    · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
    · exact mem_insert.mpr (.inl (mem_singleton.mp h))
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  by_cases he : x ∈ P.removed
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    have hh := mem_compl.mp hx
    rw [densePathInterior_iff] at hh
    have hj : j = 5 := Fin.ext (by simp only [Fin.val_succ] at hh; change j.val=5; omega)
    subst j
    exact mem_biUnion.mpr ⟨_,P.head_mem H i,P.bundle_even i 3⟩
  exact P.expand_self _ (mem_sdiff.mpr ⟨mem_compl.mpr he,h⟩)

theorem root_base : r ∈ pathBase P.path := by
  apply mem_compl.mpr
  intro h
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h
  exact P.path_ne_root i j.succ.castSucc he

theorem even_inside (i j) : P.even i j ∈ P.expand (P.region H) :=
  mem_biUnion.mpr ⟨_,P.head_mem H i,P.bundle_even i j⟩

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Timeline -/

section

/-! The expanded domain includes the lower neighbour before it is needed by the next ordinary vertex. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable (F : Front L (P.region H) P.marks false)

def schedule (i : ℕ) := P.expand (F.before i)

theorem start_apart (hM : 2 ≤ M) : Disjoint F.start P.marks := by
  apply disjoint_left.mpr
  intro x hx hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  exact (mem_sdiff.mp (P.waiting_ends H hM F i).1).2 hx

theorem schedule_zero (hM : 2 ≤ M) : P.schedule H F 0 = F.start := by
  rw [schedule,F.before_zero,P.expand_clean (P.start_apart H F hM)]

theorem schedule_last : P.schedule H F (2*M) = P.expand (P.region H) := by
  rw [schedule,F.before_last]

theorem earlier_head (hM : 2 ≤ M) (i : I) :
    P.head i ∈ F.before (L.time P.marks (P.tail i)) :=
  mem_union_right _ (mem_filter.mpr ⟨(P.waiting_ends H hM F i).1,P.head_before_tail i⟩)

theorem timeline (hM : 2 ≤ M) (hr : r ∈ skeletonVertices T) : F.Timeline (P.schedule H F) := by
  constructor
  · intro v hv hh
    exact F.before_fresh v hv ((P.expand_restrict H (F.before_subset _) (mem_sdiff.mp hv).1).mp hh)
  · intro v hv u hp
    rcases P.parent_case H hr (mem_sdiff.mp hv).1 hp with hu|⟨i,rfl,rfl⟩
    · exact P.expand_self _ (F.before_parent _ hv _ hp hu)
    exact mem_biUnion.mpr ⟨_,P.earlier_head H F hM i,P.bundle_even _ _⟩
  · intro v hv w hw ha
    obtain ⟨x,hx,hw'⟩ := mem_biUnion.mp hw
    rcases P.bundle_cases hw' with rfl|⟨i,j,_,rfl⟩
    · exact F.before_earlier v hv _ hx
    obtain ⟨he,hj⟩ := P.extra_adj H i j (P.expand_self _ (mem_sdiff.mp hv).1) ha.symm
    have hj' : j=2 := Fin.ext hj
    subst j
    rw [he]
    exact (P.increasing i (by decide : (7:Fin 9)<8)).le
  · intro v hv u hp hHigh
    rcases P.parent_case H hr (mem_sdiff.mp hv).1 hp with hu|⟨i,rfl,rfl⟩
    · exact hu
    have hDeg : T.degree (P.even i 3)=2 := P.path_degree _ _
    omega

theorem extra_isolated (hM : 2 ≤ M) {i v x} (hv : v ∈ F.batch i)
    (hx : x ∈ P.bundle v) (hne : x ≠ v) {y} (hy : y ∈ P.schedule H F (i+1)) :
    ¬ T.Adj x y := by
  intro ha
  obtain ⟨k,j,rfl,rfl⟩ := (P.bundle_cases hx).resolve_left hne
  have hy' := P.expand_mono (F.before_subset _) hy
  obtain ⟨rfl,_⟩ := P.extra_adj H k j hy' ha
  have ht := (P.waiting_ends H hM F k).2
  have hh := (P.expand_restrict H (F.before_subset _) (P.tail_mem H k)).mp hy
  have hPrev := (mem_union.mp hh).resolve_left (mem_sdiff.mp ht).2
  have he := (mem_filter.mp hPrev).2
  have he' := (mem_filter.mp hv).2
  have := P.head_before_tail k
  omega

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Offsets -/

section

/-! Offsets for the four even positions, with zero offset on ordinary representatives. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

variable [NeZero n]

def rel (j : Fin 4) : ZMod n := j.val • (2:ZMod n)

def offset (P : CleanRuns L I) (n : ℕ) [NeZero n] : V → ZMod n :=
  Function.extend (fun z : I × Fin 4 => P.even z.1 z.2)
    (fun z => rel z.2) (fun _ => 0)

theorem rel_steps : univ.image (rel (n := n)) = densePathLabelSteps := by
  ext z
  simp only [mem_image,mem_univ,true_and,densePathLabelSteps,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j <;> norm_num [rel,nsmul_eq_mul]
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by simp [rel]⟩
    · exact ⟨1,by norm_num [rel]⟩
    · exact ⟨2,by norm_num [rel,nsmul_eq_mul]⟩
    · exact ⟨3,by norm_num [rel,nsmul_eq_mul]⟩

theorem rel_inj (hn : 6 < n) : Function.Injective (rel (n := n)) := by
  have he (j : Fin 4) : (rel (n := n) j).val = j.val*2 := by
    rw [rel,nsmul_eq_mul,← Nat.cast_ofNat (n := 2),← Nat.cast_mul,ZMod.val_natCast_of_lt (show j.val*2 < n by omega)]
  intro j k h
  have hh := congrArg ZMod.val h
  rw [he,he] at hh
  exact Fin.ext (by omega)

theorem offset_even (i j) : P.offset n (P.even i j) = rel j :=
  P.even_inj.extend_apply (fun z : I × Fin 4 => rel (n := n) z.2) (fun _ => 0) (i,j)

theorem offset_rep {v} (hv : v ∈ P.region H) : P.offset n v = 0 := by
  by_cases h : ∃ z : I × Fin 4, P.even z.1 z.2 = v
  · obtain ⟨⟨i,j⟩,rfl⟩ := h
    change P.offset n (P.even i j) = 0
    rw [P.offset_even]
    induction j using Fin.cases with
    | zero => simp [rel]
    | succ j => exact (P.extra_out H i j hv).elim
  exact Function.extend_apply' _ _ _ h

theorem bundle_steps {v} (hv : v ∈ P.region H) {c : Bool} (hc : c=true ↔ v ∈ P.marks) :
    (P.bundle v).image (P.offset n) = laneSteps c := by
  cases c
  · rw [P.bundle_plain (fun h => Bool.noConfusion (hc.mpr h)),image_singleton,P.offset_rep H hv]
    rfl
  · obtain ⟨i,_,rfl⟩ := mem_image.mp (hc.mp rfl)
    rw [P.bundle_head,image_image]
    have he : (P.offset n) ∘ (P.even i) = rel := funext (P.offset_even i)
    rw [he,rel_steps]
    rfl

theorem bundle_offset_inj (hn : 6 < n) (v : V) :
    Set.InjOn (P.offset n) (P.bundle v) := by
  by_cases h : v ∈ P.marks
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [P.bundle_head]
    intro x hx y hy he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    rw [P.offset_even,P.offset_even] at he
    rw [rel_inj hn he]
  rw [P.bundle_plain h]
  simp

end CleanRuns

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Run Batch -/

section

/-! Turn the directed intervals into actual path batches and read their four assigned values. -/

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

variable (F : Front L (P.region H) P.marks false)

theorem batch_region {i} {v} (hv : v ∈ F.batch i) : v ∈ P.region H :=
  (mem_sdiff.mp (mem_filter.mp hv).1).1

theorem batch_mark {i} (hi : i < 2*M) {v} (hv : v ∈ F.batch i) :
    slot (markTag (M := M)) i = true ↔ v ∈ P.marks := by
  rw [slot,dif_pos hi]
  exact F.batch_tag (i := ⟨i,hi⟩) hv

theorem schedule_next (i) :
    P.schedule H F (i+1) = P.schedule H F i ∪ (F.batch i).biUnion P.bundle := by
  rw [schedule,F.before_next,expand,union_biUnion,union_comm]
  rfl

theorem bundle_fresh {i} {v} (hv : v ∈ F.batch i) :
    Disjoint (P.bundle v) (P.schedule H F i) := by
  apply disjoint_left.mpr
  intro x hx hw
  obtain ⟨u,hu,hx'⟩ := mem_biUnion.mp hw
  have hne : v ≠ u := by
    rintro rfl
    have hh := F.before_fresh v (mem_filter.mp hv).1
    rw [(mem_filter.mp hv).2] at hh
    exact hh hu
  exact disjoint_left.mp (P.separate H (P.batch_region H F hv) (F.before_subset _ hu) hne) hx hx'

theorem bundle_edges (hM : 2 ≤ M) {i v x y} (hv : v ∈ F.batch i) (hx : x ∈ P.bundle v)
    (hy : y ∈ P.schedule H F (i+1)) (ha : T.Adj x y) : x = v ∧ y ∈ P.schedule H F i := by
  have he : x = v := Classical.byContradiction fun h => P.extra_isolated H F hM hv hx h hy ha
  refine ⟨he,?_⟩
  subst x
  have hNew : v ∈ P.schedule H F (i+1) := by
    rw [P.schedule_next]
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,hv,P.bundle_self _⟩)
  rw [P.schedule_next] at hy
  apply (mem_union.mp hy).resolve_right
  intro hh
  obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hh
  have he' : y = u := Classical.byContradiction fun h => P.extra_isolated H F hM hu hy h hNew ha.symm
  subst y
  obtain ⟨hw,ht⟩ := mem_filter.mp hv
  obtain ⟨hw',ht'⟩ := mem_filter.mp hu
  exact L.levels_distinct (F.waiting_outside hw) (F.waiting_outside hw')
    (L.time_same P.marks (ht.trans ht'.symm)) ha

variable [NeZero n]

def make_batch (hn : 6 < n) (hM : 2 ≤ M) (i) (hi : i < 2*M) :
    PathBatch T (P.schedule H F i) (F.batch i) (P.schedule H F (i+1))
      (slot (markTag (M := M)) i) n where
  group := P.bundle
  offset := P.offset n
  member := fun v _ => P.bundle_self v
  origin := fun _ hv => P.offset_rep H (P.batch_region H F hv)
  steps := fun _ hv => P.bundle_steps H (P.batch_region H F hv) (P.batch_mark H F hi hv)
  injective := fun v _ => P.bundle_offset_inj hn v
  fresh := fun _ hv => P.bundle_fresh H F hv
  separate := fun _ hv _ hu => P.separate H (P.batch_region H F hv) (P.batch_region H F hu)
  cover := P.schedule_next H F i
  edges := fun _ hv _ hx _ hy => P.bundle_edges H F hM hv hx hy

theorem assigned (hn : 6 < n) (hM : 2 ≤ M) (g : V → ZMod n) (d : ZMod n → PathCoin)
    (hRun : ∀ i (hi : i < 2*M), (P.make_batch H F hn hM i hi).aligned (F.batch i) g ∧
      (slot (markTag (M := M)) i = true → ∀ v ∈ F.batch i, g v ∈ starts d ∪ Y d)) (k : I) :
    (∀ j, g (P.even k j) = g (P.head k) + j.val • (2:ZMod n)) ∧
      g (P.head k) ∈ starts d ∪ Y d := by
  let i := L.time P.marks (P.head k)
  have hi : i < 2*M := L.time_lt _ _
  have hv : P.head k ∈ F.batch i := mem_filter.mpr ⟨(P.waiting_ends H hM F k).1,rfl⟩
  obtain ⟨ha,hh⟩ := hRun i hi
  refine ⟨fun j => ?_,hh ((P.batch_mark H F hi hv).mpr (P.mem_marks k)) _ hv⟩
  exact (ha _ hv _ (P.bundle_even k j)).trans (congrArg (g (P.head k) + ·) (P.offset_even k j))

end CleanRuns

end

end Lax902677Proofs.CompactDense

end
