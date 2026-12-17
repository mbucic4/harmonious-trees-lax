import Lax902677Proofs.BoundedRoutingDelete
import Lax902677Proofs.Main
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-! ## Caterpillar Order -/

section

/-! An order that adds the leaves of each spine vertex before continuing to
the next spine vertex. Each step adds one vertex and one oriented edge. -/

namespace Lax902677Proofs

inductive CaterpillarOrder (V : Type*) : Set V → Set (V × V) → V → Prop
  | start (x : V) : CaterpillarOrder V {x} ∅ x
  | leaf {used : Set V} {edges : Set (V × V)} {x y : V}
      (fresh : y ∉ used) (prior : CaterpillarOrder V used edges x) :
      CaterpillarOrder V (insert y used) (insert (x, y) edges) x
  | advance {used : Set V} {edges : Set (V × V)} {x y : V}
      (fresh : y ∉ used) (prior : CaterpillarOrder V used edges x) :
      CaterpillarOrder V (insert y used) (insert (x, y) edges) y

end Lax902677Proofs

end

/-! ## Caterpillar Graph -/

section

/-! A path containing every nonleaf gives a chronological caterpillar order. -/

namespace Lax902677Proofs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem add_caterpillar_leaves_finset [DecidableEq V] {x : V}
    {used : Set V} {edges : Set (V × V)} (prior : CaterpillarOrder V used edges x)
    (leaves : Finset V) (fresh : ∀ y ∈ leaves, y ∉ used) :
    ∃ nextEdges, CaterpillarOrder V (used ∪ ↑leaves) nextEdges x ∧
      edges ⊆ nextEdges ∧ ∀ y ∈ leaves, (x, y) ∈ nextEdges := by
  induction leaves using Finset.induction_on with
  | empty =>
      simpa using (show ∃ nextEdges, CaterpillarOrder V used nextEdges x ∧
        edges ⊆ nextEdges from ⟨edges, prior, Set.Subset.rfl⟩)
  | @insert y leaves hy ih =>
      obtain ⟨nextEdges, nextOrder, hEdges, hLeaves⟩ :=
        ih fun z hz => fresh z (Finset.mem_insert_of_mem hz)
      have hyFresh : y ∉ used ∪ (↑leaves : Set V) :=
        fun hyUsed => hyUsed.elim (fresh y (Finset.mem_insert_self y leaves)) hy
      have hUsed : insert y (used ∪ (↑leaves : Set V)) =
          used ∪ (↑(insert y leaves) : Set V) := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_union, Finset.mem_coe, Finset.mem_insert]
        tauto
      refine ⟨insert (x, y) nextEdges, hUsed ▸ .leaf hyFresh nextOrder,
        fun e he => Set.mem_insert_of_mem _ (hEdges he), ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hLeaves z hz)

private theorem add_caterpillar_leaves [Fintype V] {x : V}
    {used leaves : Set V} {edges : Set (V × V)} (prior : CaterpillarOrder V used edges x)
    (fresh : ∀ y ∈ leaves, y ∉ used) :
    ∃ nextEdges, CaterpillarOrder V (used ∪ leaves) nextEdges x ∧
      edges ⊆ nextEdges ∧ ∀ y ∈ leaves, (x, y) ∈ nextEdges := by
  classical
  simpa using add_caterpillar_leaves_finset prior leaves.toFinset (by simpa using fresh)

private theorem advance_caterpillar_spine [Fintype V] {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (L : V → Set V)
    (hOutside : ∀ x y, y ∈ L x → y ∉ p.support)
    (hSeparate : ∀ x z, x ≠ z → Disjoint (L x) (L z))
    {used : Set V} {edges : Set (V × V)} (prior : CaterpillarOrder V used edges a)
    (hCurrent : a ∈ used) (hFuture : ∀ y ∈ used, y ∈ p.support → y = a)
    (hFutureLeaves : ∀ y ∈ used, ∀ x ∈ p.support, y ∉ L x) :
    ∃ done finished, CaterpillarOrder V done finished b ∧
      used ⊆ done ∧ edges ⊆ finished ∧
      (∀ x ∈ p.support, x ∈ done) ∧
      (∀ e ∈ p.edges, ∃ uv ∈ finished, s(uv.1, uv.2) = e) ∧
      (∀ x ∈ p.support, ∀ y ∈ L x, y ∈ done ∧ (x, y) ∈ finished) := by
  classical
  induction p generalizing used edges with
  | @nil a =>
      obtain ⟨mid, hMid, hOldEdges, hLeafEdges⟩ := add_caterpillar_leaves prior
        fun y hy hyOld => hFutureLeaves y hyOld a (by simp) hy
      refine ⟨used ∪ L a, mid, hMid, Set.subset_union_left, hOldEdges, ?_, ?_, ?_⟩
      · intro x hx
        have hxa : x = a := by simpa using hx
        subst x
        exact Or.inl hCurrent
      · simp
      · intro x hx y hy
        have hxa : x = a := by simpa using hx
        subst x
        exact ⟨Or.inr hy, hLeafEdges y hy⟩
  | @cons x z b adj tail ih =>
      have hPath := (Walk.cons_isPath_iff adj tail).mp hp
      obtain ⟨mid, hMid, hOldEdges, hLeafEdges⟩ := add_caterpillar_leaves prior
        fun y hy hyOld => hFutureLeaves y hyOld x (by simp) hy
      have hzSpine : z ∈ (tail.cons adj).support :=
        tail.support_subset_support_cons adj tail.start_mem_support
      have hzFresh : z ∉ used ∪ L x := by
        intro hz
        rcases hz with hzUsed | hzLeaf
        · exact adj.ne' (hFuture z hzUsed hzSpine)
        · exact hOutside x z hzLeaf hzSpine
      have hTailOrder : CaterpillarOrder V (insert z (used ∪ L x))
          (insert (x, z) mid) z := .advance hzFresh hMid
      have hTailFuture : ∀ y ∈ insert z (used ∪ L x),
          y ∈ tail.support → y = z := by
        intro y hy hyTail
        rcases Set.mem_insert_iff.mp hy with rfl | hyOld
        · rfl
        rcases hyOld with hyUsed | hyLeaf
        · have hyx := hFuture y hyUsed (tail.support_subset_support_cons adj hyTail)
          subst y
          exact (hPath.2 hyTail).elim
        · exact (hOutside x y hyLeaf
            (tail.support_subset_support_cons adj hyTail)).elim
      have hTailFutureLeaves : ∀ y ∈ insert z (used ∪ L x),
          ∀ w ∈ tail.support, y ∉ L w := by
        intro y hy w hw hyLeaf
        rcases Set.mem_insert_iff.mp hy with rfl | hyOld
        · exact hOutside w y hyLeaf hzSpine
        rcases hyOld with hyUsed | hyMid
        · exact hFutureLeaves y hyUsed w (tail.support_subset_support_cons adj hw) hyLeaf
        · have hxw : x ≠ w := by
            rintro rfl
            exact hPath.2 hw
          exact Set.disjoint_left.mp (hSeparate x w hxw) hyMid hyLeaf
      obtain ⟨done, finished, hOrder, hUsed, hEdges, hTail, hTailEdges, hTailLeaves⟩ :=
        ih hPath.1 (fun w y hy hyTail =>
          hOutside w y hy (tail.support_subset_support_cons adj hyTail))
          hTailOrder (Set.mem_insert _ _) hTailFuture hTailFutureLeaves
      have hOldUsed : used ⊆ done := fun y hy => hUsed (Set.mem_insert_of_mem _ (Or.inl hy))
      have hMidEdges : mid ⊆ finished := fun _ he => hEdges (Set.mem_insert_of_mem _ he)
      refine ⟨done, finished, hOrder, hOldUsed, hOldEdges.trans hMidEdges, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hOldUsed hCurrent
        · exact hTail w hw
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨(x, z), hEdges (Set.mem_insert _ _), rfl⟩
        · exact hTailEdges e he
      · intro w hw y hy
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨hUsed (Set.mem_insert_of_mem _ (Or.inr hy)), hMidEdges (hLeafEdges y hy)⟩
        · exact hTailLeaves w hw y hy

private theorem tree_walk_chordless (hG : G.IsAcyclic) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) : p.IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  induction p with
  | @nil a =>
      intro u v hu hv hadj
      have hu' : u = a := by simpa using hu
      have hv' : v = a := by simpa using hv
      exact (hadj.ne (hu'.trans hv'.symm)).elim
  | @cons x z b head tail ih =>
      intro u v hu hv hadj
      by_cases hu' : u = x
      · subst u
        have hv' : v = z := by
          simpa only [Walk.snd_cons] using hG.eq_snd_of_adj_start hp hadj hv
        subst v
        exact List.mem_cons_self
      by_cases hv' : v = x
      · subst v
        have hu'' : u = z := by
          simpa only [Walk.snd_cons] using hG.eq_snd_of_adj_start hp hadj.symm hu
        subst u
        rw [Sym2.eq_swap]
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih ((Walk.cons_isPath_iff head tail).mp hp).1
        ((List.mem_cons.mp hu).resolve_left hu') ((List.mem_cons.mp hv).resolve_left hv') hadj)

private theorem outside_spine_adjacent_to_spine (hG : G.Connected) {a b u v : V}
    (p : G.Walk a b) (hleaf : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton)
    (hu : u ∉ p.support) (hadj : G.Adj u v) : v ∈ p.support := by
  have hua : u ≠ a := by
    rintro rfl
    exact hu p.start_mem_support
  obtain ⟨q, hq⟩ := hG.preconnected.exists_isPath u a
  have hqNonempty : ¬q.Nil := Walk.not_nil_of_ne hua
  have huSnd := q.adj_snd hqNonempty
  have hvSnd : q.snd = v := hleaf u hu huSnd hadj
  by_contra hv
  have hva : v ≠ a := by
    rintro rfl
    exact hv p.start_mem_support
  have hvSupport : v ∈ q.support := hvSnd ▸ List.mem_of_mem_tail (q.snd_mem_tail_support hqNonempty)
  exact hq.isTrail.not_mem_support_of_subsingleton_neighborSet hadj.ne' hva (hleaf v hv) hvSupport

theorem caterpillar_order_of_hub_path [Fintype V] {g b : V}
    (hG : G.IsTree) (p : G.Walk g b) (hp : p.IsPath)
    (hleaf : ∀ v ∉ p.support, (G.neighborSet v).Subsingleton) :
    ∃ edges : Set (V × V), CaterpillarOrder V Set.univ edges b ∧
      ∀ e ∈ G.edgeSet, ∃ uv ∈ edges, s(uv.1, uv.2) = e := by
  let L := fun x : V => {y : V | y ∉ p.support ∧ G.Adj x y}
  have hSeparate : ∀ x z, x ≠ z → Disjoint (L x) (L z) := by
    intro x z hne
    exact Set.disjoint_left.mpr fun y (hx : y ∉ p.support ∧ G.Adj x y)
      (hz : y ∉ p.support ∧ G.Adj z y) => hne (hleaf y hx.1 hx.2.symm hz.2.symm)
  obtain ⟨done, edges, hOrder, -, -, hSpine, hSpineEdges, hLeafEdges⟩ :=
    advance_caterpillar_spine p hp L (fun _ _ hy => hy.1) hSeparate (.start g)
      (Set.mem_singleton _) (fun _ hy _ => hy)
      (fun y hy _ _ hya => hya.1 (show y ∈ p.support from hy ▸ p.start_mem_support))
  have hDone : done = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ p.support
    · exact hSpine y hy
    have hyg : y ≠ g := by
      rintro rfl
      exact hy p.start_mem_support
    obtain ⟨q⟩ := hG.connected y g
    have hadj := q.adj_snd (Walk.not_nil_of_ne hyg)
    have hx := outside_spine_adjacent_to_spine hG.connected p hleaf hy hadj
    exact (hLeafEdges _ hx y ⟨hy, hadj.symm⟩).1
  refine ⟨edges, hDone ▸ hOrder, ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
      have hadj : G.Adj x y := he
      by_cases hx : x ∈ p.support
      · by_cases hy : y ∈ p.support
        · exact hSpineEdges _ ((tree_walk_chordless hG.isAcyclic p hp).mem_edges hx hy hadj)
        · exact ⟨(x, y), (hLeafEdges x hx y ⟨hy, hadj⟩).2, rfl⟩
      · have hy := outside_spine_adjacent_to_spine hG.connected p hleaf hx hadj
        exact ⟨(y, x), (hLeafEdges y hy x ⟨hx, hadj.symm⟩).2, Sym2.eq_swap⟩

end Lax902677Proofs

end

/-! ## Caterpillar Labels -/

section

/-! Number each bipartition class in order of first appearance along the
spine and its leaf batches. The sums of the two ranks increase by one. -/

namespace Lax902677Proofs.CaterpillarOrder

variable {V : Type*}

private def total (quota : Bool → ℕ) : ℕ := quota false + quota true

private def rankSum (tag : V → Bool × ℕ) (e : V × V) : ℕ :=
  (tag e.1).2 + (tag e.2).2

private structure Ranked (used : Set V) (edges : Set (V × V)) (cursor : V) where
  quota : Bool → ℕ
  tag : V → Bool × ℕ
  cursor_mem : cursor ∈ used
  cursor_last : (tag cursor).2 + 1 = quota (tag cursor).1
  tag_injective : Set.InjOn tag used
  tag_bound : ∀ w ∈ used, (tag w).2 < quota (tag w).1
  tag_cover : ∀ b i, i < quota b → ∃ w ∈ used, tag w = (b, i)
  edge_ends : ∀ e ∈ edges, e.1 ∈ used ∧ e.2 ∈ used
  edge_opposite : ∀ e ∈ edges, (tag e.1).1 ≠ (tag e.2).1
  edge_bound : ∀ e ∈ edges, rankSum tag e + 1 < total quota
  edge_injective : Set.InjOn (rankSum tag) edges

private def Ranked.start (x : V) : Ranked {x} ∅ x where
  quota := fun b => if b then 0 else 1
  tag := fun _ => (false, 0)
  cursor_mem := rfl
  cursor_last := rfl
  tag_injective := by
    intro a ha b hb _
    exact ha.trans hb.symm
  tag_bound := fun _ _ => by decide
  tag_cover := by
    intro b i hi
    cases b
    · have hz : i = 0 := by simpa using hi
      exact ⟨x, rfl, by simp [hz]⟩
    · simp at hi
  edge_ends := fun _ h => h.elim
  edge_opposite := fun _ h => h.elim
  edge_bound := fun _ h => h.elim
  edge_injective := fun _ h => h.elim

private theorem Ranked.extend {used : Set V} {edges : Set (V × V)} {x y : V}
    (old : Ranked used edges x) (hy : y ∉ used) (advance : Bool) :
    Nonempty (Ranked (insert y used) (insert (x, y) edges) (if advance then y else x)) := by
  classical
  let b := !(old.tag x).1
  let quota (c : Bool) := old.quota c + if c = b then 1 else 0
  let tag := Function.update old.tag y (b, old.quota b)
  have hx : x ∈ used := old.cursor_mem
  have hTag (w : V) (hw : w ∈ used) : tag w = old.tag w := by
    have hne : w ≠ y := fun he => hy (he ▸ hw)
    exact Function.update_of_ne hne _ _
  have hNew : tag y = (b, old.quota b) := Function.update_self _ _ _
  have hOpp : (old.tag x).1 ≠ b := by simp [b]
  have hQuota (c : Bool) : old.quota c ≤ quota c := by
    change old.quota c ≤ old.quota c + _
    omega
  have hTotal : total quota = total old.quota + 1 := by
    cases hb : b <;> simp [total, quota, hb] <;> omega
  have hNewSum : rankSum tag (x, y) + 1 = total old.quota := by
    unfold rankSum
    rw [hTag x hx, hNew]
    have hCursor := old.cursor_last
    cases hb : (old.tag x).1 <;> simp [total, b, hb] at hCursor ⊢ <;> omega
  have hOldSum (e : V × V) (he : e ∈ edges) : rankSum tag e = rankSum old.tag e := by
    rw [rankSum, hTag _ (old.edge_ends e he).1, hTag _ (old.edge_ends e he).2]
    rfl
  have hFreshRank (w : V) (hw : w ∈ used) : tag y ≠ tag w := by
    rw [hNew, hTag w hw]
    intro he
    have hc := congrArg Prod.fst he
    have hi := congrArg Prod.snd he
    have hBound := old.tag_bound w hw
    change b = (old.tag w).1 at hc
    change old.quota b = (old.tag w).2 at hi
    rw [← hc, ← hi] at hBound
    exact (lt_irrefl _ hBound)
  refine ⟨{
    quota := quota
    tag := tag
    cursor_mem := ?_
    cursor_last := ?_
    tag_injective := ?_
    tag_bound := ?_
    tag_cover := ?_
    edge_ends := ?_
    edge_opposite := ?_
    edge_bound := ?_
    edge_injective := ?_ }⟩
  · cases advance
    · exact Or.inr hx
    · exact Or.inl rfl
  · cases advance
    · change (tag x).2 + 1 = quota (tag x).1
      rw [hTag x hx, old.cursor_last]
      simp [quota, hOpp]
    · change (tag y).2 + 1 = quota (tag y).1
      rw [hNew]
      simp [quota]
  · rintro a (rfl | ha) c (rfl | hc) h
    · rfl
    · exact (hFreshRank c hc h).elim
    · exact (hFreshRank a ha h.symm).elim
    · exact old.tag_injective ha hc (by simpa [hTag _ ha, hTag _ hc] using h)
  · rintro w (rfl | hw)
    · rw [hNew]
      simp [quota]
    · rw [hTag w hw]
      exact (old.tag_bound w hw).trans_le (hQuota _)
  · intro c i hi
    by_cases hSmall : i < old.quota c
    · obtain ⟨w, hw, he⟩ := old.tag_cover c i hSmall
      exact ⟨w, Or.inr hw, (hTag _ hw).trans he⟩
    · by_cases hcb : c = b
      · subst c
        have he : i = old.quota b := by
          simp [quota] at hi
          omega
        exact ⟨y, Or.inl rfl, hNew.trans (by rw [he])⟩
      · exact (hSmall (by simpa [quota, hcb] using hi)).elim
  · rintro e (rfl | he)
    · exact ⟨Or.inr hx, Or.inl rfl⟩
    · exact ⟨Or.inr (old.edge_ends e he).1, Or.inr (old.edge_ends e he).2⟩
  · rintro e (rfl | he)
    · change (tag x).1 ≠ (tag y).1
      rw [hTag x hx, hNew]
      exact hOpp
    · rw [hTag _ (old.edge_ends e he).1, hTag _ (old.edge_ends e he).2]
      exact old.edge_opposite e he
  · rintro e (rfl | he)
    · rw [hNewSum, hTotal]
      exact Nat.lt_succ_self _
    · rw [hOldSum _ he, hTotal]
      exact (old.edge_bound _ he).trans (Nat.lt_succ_self _)
  · rintro e (rfl | he) f (rfl | hf) h
    · rfl
    · have hOld := old.edge_bound f hf
      rw [hOldSum _ hf] at h
      omega
    · have hOld := old.edge_bound e he
      rw [hOldSum _ he] at h
      omega
    · exact old.edge_injective he hf (by simpa [hOldSum _ he, hOldSum _ hf] using h)

private theorem existsRanked {used : Set V} {edges : Set (V × V)} {x : V}
    (order : CaterpillarOrder V used edges x) : Nonempty (Ranked used edges x) := by
  induction order with
  | start w => exact ⟨Ranked.start w⟩
  | leaf fresh _ ih =>
    obtain ⟨r⟩ := ih
    exact r.extend fresh false
  | advance fresh _ ih =>
    obtain ⟨r⟩ := ih
    exact r.extend fresh true

private def flatten (quota : Bool → ℕ) (row : Bool × ℕ) : ℕ :=
  if row.1 then quota false + row.2 else row.2

private theorem flatten_lt {quota : Bool → ℕ} {row : Bool × ℕ} (h : row.2 < quota row.1) :
    flatten quota row < total quota := by
  obtain ⟨b, i⟩ := row
  cases b <;> simp [flatten, total] at h ⊢ <;> omega

private theorem flatten_inj {quota : Bool → ℕ} {row col : Bool × ℕ}
    (hr : row.2 < quota row.1) (hc : col.2 < quota col.1)
    (he : flatten quota row = flatten quota col) : row = col := by
  obtain ⟨b, i⟩ := row
  obtain ⟨c, j⟩ := col
  cases b <;> cases c <;> simp [flatten] at hr hc he ⊢ <;> omega

private theorem finEquiv_eq_natCast (n : ℕ) [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt i.isLt).symm

/-- Every caterpillar order covering the graph yields a rainbow bijection. -/
theorem rainbow_of_order [Finite V] {G : SimpleGraph V} {edges : Set (V × V)} {x : V}
    (order : CaterpillarOrder V Set.univ edges x)
    (hGraph : ∀ e ∈ G.edgeSet, ∃ uv ∈ edges, s(uv.1, uv.2) = e) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  obtain ⟨r⟩ := existsRanked order
  let n := total r.quota
  let index (w : V) : Fin n := ⟨flatten r.quota (r.tag w), flatten_lt (r.tag_bound w trivial)⟩
  have hIndex : Function.Bijective index := by
    constructor
    · intro a b hab
      apply r.tag_injective (Set.mem_univ a) (Set.mem_univ b)
      exact flatten_inj (r.tag_bound a trivial) (r.tag_bound b trivial) (congrArg Fin.val hab)
    · intro i
      by_cases hi : i.val < r.quota false
      · obtain ⟨w, _, hw⟩ := r.tag_cover false i.val hi
        exact ⟨w, Fin.ext (by change flatten r.quota (r.tag w) = _; simp [flatten, hw])⟩
      · have hUpper := i.isLt
        unfold n total at hUpper
        obtain ⟨w, _, hw⟩ := r.tag_cover true (i.val - r.quota false) (by omega)
        refine ⟨w, Fin.ext ?_⟩
        change flatten r.quota (r.tag w) = _
        simp [flatten, hw, Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
  have hCard : Nat.card V = n := (Nat.card_congr (Equiv.ofBijective index hIndex)).trans (Nat.card_fin n)
  have hn : 0 < n := (index x).isLt |> (Nat.zero_le _).trans_lt
  have hNz : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let values : V → ZMod n := ZMod.finEquiv n ∘ index
  have hVal (w : V) : values w = (flatten r.quota (r.tag w) : ZMod n) :=
    finEquiv_eq_natCast n (index w)
  have hSum (e : V × V) (he : e ∈ edges) :
      edgeSum values s(e.1, e.2) = (r.quota false : ZMod n) + (rankSum r.tag e : ZMod n) := by
    rw [edgeSum_mk, hVal, hVal]
    have hOpp := r.edge_opposite e he
    have hNat : flatten r.quota (r.tag e.1) + flatten r.quota (r.tag e.2) =
        r.quota false + rankSum r.tag e := by
      cases h₁ : (r.tag e.1).1 <;> cases h₂ : (r.tag e.2).1 <;>
        simp [h₁, h₂, flatten, rankSum] at hOpp ⊢ <;> omega
    simpa only [Nat.cast_add] using congrArg (fun a : ℕ => (a : ZMod n)) hNat
  have hDistinct : HasDistinctEdgeSums G values := by
    intro e he f hf h
    obtain ⟨a, ha, rfl⟩ := hGraph e he
    obtain ⟨b, hb, rfl⟩ := hGraph f hf
    rw [hSum a ha, hSum b hb] at h
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ n).mp (add_left_cancel h)
    have hA : rankSum r.tag a < n := by have := r.edge_bound a ha; omega
    have hB : rankSum r.tag b < n := by have := r.edge_bound b hb; omega
    rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at hm
    exact congrArg (fun e : V × V => s(e.1, e.2)) (r.edge_injective ha hb hm)
  rw [hCard]
  exact ⟨values, (ZMod.finEquiv n).bijective.comp hIndex, hDistinct⟩

end Lax902677Proofs.CaterpillarOrder

end

/-! ## Caterpillar Delete -/

section

/-! A caterpillar spine and the off-spine condition survive deletion of an
off-spine leaf. -/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V} {g b leaf : V}

theorem exists_direct_leaf_outside_path [Finite V] (hTree : G.IsTree)
    (p : G.Walk g b) (hp : p.IsPath) (hLeaves : 2 ≤ (leafNeighbours G g).ncard) :
    ∃ leaf, IsLeafAt G leaf g ∧ leaf ∉ p.support := by
  classical
  have hCard : 1 < (directLeavesFinset G g).card := by
    rw [directLeavesFinset_card]
    omega
  obtain ⟨a, ha, c, hc, hne⟩ := Finset.one_lt_card.mp hCard
  have ha' := mem_directLeavesFinset.mp ha
  have hc' := mem_directLeavesFinset.mp hc
  by_cases hap : a ∈ p.support
  · refine ⟨c, hc', fun hcp => hne ?_⟩
    exact (hTree.isAcyclic.eq_snd_of_adj_start hp ha'.1.symm hap).trans
      (hTree.isAcyclic.eq_snd_of_adj_start hp hc'.1.symm hcp).symm
  · exact ⟨a, ha', hap⟩

theorem caterpillar_path_after_delete (p : G.Walk g b) (hp : p.IsPath)
    (hOff : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton) (hl : leaf ∉ p.support) :
    let H := G.induce {w | w ≠ leaf}
    ∃ (g' b' : {w : V // w ≠ leaf}) (p' : H.Walk g' b'), p'.IsPath ∧
      ∀ w ∉ p'.support, (H.neighborSet w).Subsingleton := by
  have hRetain (w : V) (hw : w ∈ p.support) : w ∈ ({v | v ≠ leaf} : Set V) :=
    fun he => hl (he ▸ hw)
  let lifted := p.induce {w | w ≠ leaf} hRetain
  have liftedPath : lifted.IsPath := by
    apply lifted.isPath_def.mpr
    apply List.Nodup.of_map Subtype.val
    rw [SimpleGraph.Walk.support_induce, List.attachWith_map_subtype_val]
    exact hp.support_nodup
  refine ⟨_, _, lifted, liftedPath, ?_⟩
  intro w hw a ha c hc
  have hOutside : w.val ∉ p.support := by
    intro hIn
    apply hw
    rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
    exact hIn
  exact Subtype.ext (hOff w.val hOutside ha hc)

end Lax902677Proofs

end

/-! ## Caterpillar -/

section

/-! The caterpillar case of the bounded two-hub construction. -/

namespace Lax902677Proofs

variable {V : Type*} [Finite V] {G : SimpleGraph V} {g b : V}

theorem rainbow_of_caterpillar_path (hTree : G.IsTree) (p : G.Walk g b) (hp : p.IsPath)
    (hOff : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨edges, order, cover⟩ := caterpillar_order_of_hub_path hTree p hp hOff
  exact order.rainbow_of_order cover

/-- A direct leaf off the spine can be deleted before constructing the
rainbow bijection and restored at the harmonious modulus. -/
theorem both_of_caterpillar_hub_path (hTree : G.IsTree) (p : G.Walk g b) (hp : p.IsPath)
    (hOff : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton)
    (hLeaves : 2 ≤ (leafNeighbours G g).ncard) :
    (∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label) ∧
    (∃ label : V → ZMod (Nat.card V - 1), IsHarmoniousLabelling G label) := by
  refine ⟨rainbow_of_caterpillar_path hTree p hp hOff, ?_⟩
  obtain ⟨leaf, hLeaf, hOutside⟩ := exists_direct_leaf_outside_path hTree p hp hLeaves
  obtain ⟨_, _, shorter, hShort, hOff'⟩ := caterpillar_path_after_delete p hp hOff hOutside
  have hTree' := isTree_delete_direct_leaf hTree hLeaf
  have hRainbow := rainbow_of_caterpillar_path hTree' shorter hShort hOff'
  let W := {w : V // w ≠ leaf}
  change ∃ label : W → ZMod (Nat.card W), IsRainbowBijection (G.induce {w | w ≠ leaf}) label at hRainbow
  rw [show Nat.card W = Nat.card V - 1 from card_delete_vertex leaf] at hRainbow
  have hN : 2 ≤ Nat.card V :=
    hLeaves.trans (by simpa only [Set.ncard_univ] using
      Set.ncard_le_ncard (Set.subset_univ (leafNeighbours G g)))
  exact harmonious_of_direct_leaf_rainbow hTree hLeaf hN hRainbow

end Lax902677Proofs

end
