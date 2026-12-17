import Lax902677Proofs.Main
import Lax902677Proofs.RankedGraphSchedule
import Lax902677Proofs.TreeCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! ## Ranked Order -/

section

/-! A ranked elimination order for a sparse multigraph. Edges have their
own type, so parallel edges contribute individually to each degree. -/

namespace Lax902677Proofs.RankedOrder

open scoped BigOperators

variable {W E : Type*} [DecidableEq W] [Fintype E]

def internalEdges (left right : E → W) (s : Finset W) : Finset E :=
  Finset.univ.filter (fun e => left e ∈ s ∧ right e ∈ s)

def degree (left right : E → W) (s : Finset W) (w : W) : ℕ :=
  ((internalEdges left right s).filter (fun e => left e = w ∨ right e = w)).card

private theorem degree_sum (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e) (s : Finset W) :
    ∑ w ∈ s, degree left right s w = 2 * (internalEdges left right s).card := by
  classical
  let edges := internalEdges left right s
  have hDeg (w : W) : degree left right s w =
      ∑ e ∈ edges, ((if left e = w then 1 else 0) + if right e = w then 1 else 0) := by
    change (edges.filter (fun e => left e = w ∨ right e = w)).card = _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hl : left e = w <;> by_cases hr : right e = w
    · exact (hNoLoop e (hl.trans hr.symm)).elim
    · simp [hl, hr]
    · simp [hl, hr]
    · simp [hl, hr]
  simp_rw [hDeg]
  rw [Finset.sum_comm]
  have hEach (e : E) (he : e ∈ edges) :
      (∑ w ∈ s, ((if left e = w then 1 else 0) + if right e = w then 1 else 0)) = 2 := by
    have hp : left e ∈ s ∧ right e ∈ s := (Finset.mem_filter.mp he).2
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [hp.1, hp.2]
  rw [Finset.sum_congr rfl hEach]
  simp [edges, mul_comm]

private theorem eligible_majority (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e)
    (s : Finset W) (hDense : (internalEdges left right s).card < 2 * s.card) :
    s.card < 2 * (s.filter (fun w => degree left right s w ≤ 8)).card := by
  classical
  let ineligible := s.filter (fun w => ¬ degree left right s w ≤ 8)
  have hSub : ineligible ⊆ s := Finset.filter_subset _ _
  have hDegSum := degree_sum left right hNoLoop s
  have hIneligible : 9 * ineligible.card ≤ ∑ w ∈ s, degree left right s w := by
    calc
      _ = ∑ _w ∈ ineligible, 9 := by simp [mul_comm]
      _ ≤ ∑ w ∈ ineligible, degree left right s w := by
        apply Finset.sum_le_sum
        intro w hw
        exact Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hCount := Finset.card_filter_add_card_filter_not (s := s)
    (fun w => degree left right s w ≤ 8)
  change (s.filter (fun w => degree left right s w ≤ 8)).card + ineligible.card = s.card at hCount
  omega

private theorem eligible_with_small_position (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e)
    (rank : W → ℕ) (hRankInj : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (s : Finset W) (hDense : (internalEdges left right s).card < 2 * s.card) :
    ∃ w ∈ s, degree left right s w ≤ 8 ∧ s.card ≤ 2 * rank w := by
  classical
  let eligible := s.filter (fun w => degree left right s w ≤ 8)
  have hMany : s.card < 2 * eligible.card := eligible_majority left right hNoLoop s hDense
  have hEligible : eligible.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hMax⟩ := Finset.exists_max_image eligible rank hEligible
  have hR : eligible.image rank ⊆ Finset.Icc 1 (rank w) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨hRankPos a, hMax a ha⟩
  have hCard := Finset.card_le_card hR
  rw [Finset.card_image_of_injective _ hRankInj, Nat.card_Icc] at hCard
  exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, by omega⟩

/-- A sparse multigraph admits an order in which a group of rank `i`
occurs by position `2*i` and has at most eight edges to earlier groups.
The prefix includes the group being counted. The no-loop hypothesis makes
every edge counted there lead to an earlier group. -/
theorem exists_ranked_order (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e)
    (rank : W → ℕ) (hRankInj : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (dense : ∀ s : Finset W, s.Nonempty → (internalEdges left right s).card < 2 * s.card)
    (s : Finset W) :
    ∃ order : List W, order.Nodup ∧ (∀ w, w ∈ order ↔ w ∈ s) ∧
      ∀ w ∈ order, order.idxOf w + 1 ≤ 2 * rank w ∧
        degree left right ((order.take (order.idxOf w + 1)).toFinset) w ≤ 8 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v, hv, hDeg, hPos⟩ := eligible_with_small_position left right hNoLoop rank
        hRankInj hRankPos s (dense s hs)
      obtain ⟨prior, hPriorNodup, hPriorMem, hPrior⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
      have hvNot : v ∉ prior := by simp [hPriorMem]
      have hMem (w : W) : w ∈ prior ++ [v] ↔ w ∈ s := by
        simp only [List.mem_append, List.mem_singleton, hPriorMem, Finset.mem_erase]
        constructor
        · rintro (h | rfl)
          · exact h.2
          · exact hv
        · intro hw
          by_cases he : w = v
          · exact Or.inr he
          · exact Or.inl ⟨he, hw⟩
      have hSites : (prior ++ [v]).toFinset = s :=
        Finset.ext (fun w => (List.mem_toFinset).trans (hMem w))
      have hLength : prior.length + 1 = s.card := by
        have hPriorSites : prior.toFinset = s.erase v :=
          Finset.ext (fun w => List.mem_toFinset.trans (hPriorMem w))
        rw [← List.toFinset_card_of_nodup hPriorNodup, hPriorSites]
        exact Finset.card_erase_add_one hv
      refine ⟨prior ++ [v], List.nodup_append.mpr ⟨hPriorNodup, by simp, ?_⟩, hMem, ?_⟩
      · intro u hu w hw
        have he : w = v := List.mem_singleton.mp hw
        subst w
        exact fun he => hvNot (he ▸ hu)
      · intro w hw
        rcases List.mem_append.mp hw with hBefore | hLast
        · have hIdx : prior.idxOf w + 1 ≤ prior.length := List.idxOf_lt_length_of_mem hBefore
          rw [List.idxOf_append_of_mem hBefore, List.take_append_of_le_length hIdx]
          exact hPrior w hBefore
        · have he : w = v := List.mem_singleton.mp hLast
          subst w
          have hIdx : (prior ++ [v]).idxOf v = prior.length := by
            simp [List.idxOf_append_of_notMem hvNot]
          rw [hIdx, List.take_of_length_le (by simp), hSites, hLength]
          exact ⟨hPos, hDeg⟩
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨[], by simp, by simp, by simp⟩

end Lax902677Proofs.RankedOrder

end

/-! ## Ranked Forest -/

section

/-! The contraction of groups of size at most two in an acyclic graph.
Each edge keeps its original identity, so parallel edges are counted. -/

namespace Lax902677Proofs.RankedForest

open scoped BigOperators

variable {V W : Type*} {G : SimpleGraph V}

noncomputable def leftGroup (group : V → W) (e : G.edgeSet) : W :=
  group e.val.out.1

noncomputable def rightGroup (group : V → W) (e : G.edgeSet) : W :=
  group e.val.out.2

private theorem adj_out (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 := by
  change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet
  simpa only [pair_of_out] using e.property

theorem left_ne_right {group : V → W}
    (hIndependent : ∀ ⦃v w⦄, G.Adj v w → group v ≠ group w) (e : G.edgeSet) :
    leftGroup group e ≠ rightGroup group e :=
  hIndependent (adj_out e)

private theorem card_vertices_over_le [Finite V] (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2) (groups : Finset W) :
    Nat.card {v : V // group v ∈ groups} ≤ 2 * groups.card := by
  classical
  let (w : groups) : Fintype {v // group v = w.val} := Fintype.ofFinite _
  let pack (v : {v : V // group v ∈ groups}) :
      Σ w : groups, {u // group u = w.val} :=
    ⟨⟨group v.val, v.property⟩, ⟨v.val, rfl⟩⟩
  have hPack : Function.Injective pack := by
    intro v u h
    exact Subtype.ext (congrArg (fun z => z.2.val) h)
  calc
    _ ≤ Nat.card (Σ w : groups, {u // group u = w.val}) :=
      Nat.card_le_card_of_injective pack hPack
    _ = ∑ w : groups, Fintype.card {u // group u = w.val} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ ∑ _w : groups, 2 := Finset.sum_le_sum fun w _ => by
      rw [← Nat.card_eq_fintype_card]
      exact hFiber w.val
    _ = 2 * groups.card := by simp [Nat.mul_comm]

theorem card_groupEdges_lt [Finite V] (hG : G.IsAcyclic) (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2) (groups : Finset W)
    (hGroups : groups.Nonempty) :
    Nat.card {e : G.edgeSet // leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups} <
      2 * groups.card := by
  classical
  let vertices : Set V := {v | group v ∈ groups}
  let selected := {e : G.edgeSet // leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups}
  change Nat.card selected < 2 * groups.card
  have hVert : Nat.card vertices ≤ 2 * groups.card :=
    card_vertices_over_le group hFiber groups
  by_cases hSelected : Nonempty selected
  · let first := Classical.choice hSelected
    let : Nonempty vertices := ⟨⟨first.val.val.out.1, first.property.1⟩⟩
    let into (e : selected) : (G.induce vertices).edgeSet :=
      ⟨s((⟨e.val.val.out.1, e.property.1⟩ : vertices), ⟨e.val.val.out.2, e.property.2⟩),
        adj_out e.val⟩
    have hInto : Function.Injective into := by
      intro e f h
      apply Subtype.ext
      apply Subtype.ext
      have hOriginal := congrArg
        (fun a : (G.induce vertices).edgeSet => a.val.map Subtype.val) h
      simpa only [into, Sym2.map_mk, pair_of_out] using hOriginal
    have hEdge := Nat.card_le_card_of_injective into hInto
    have hForest := forest_edge_bound (hG.induce vertices)
    change Nat.card (G.induce vertices).edgeSet + 1 ≤ Nat.card vertices at hForest
    omega
  · let : IsEmpty selected := not_nonempty_iff.mp hSelected
    simpa only [Nat.card_of_isEmpty] using Nat.mul_pos (by decide : 0 < 2) hGroups.card_pos

noncomputable def groupEdges [Finite V] (G : SimpleGraph V) (group : V → W) (groups : Finset W) :
    Finset G.edgeSet := by
  classical
  exact ({e : G.edgeSet | leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups}).toFinite.toFinset

@[simp] theorem mem_groupEdges [Finite V] {group : V → W} {groups : Finset W} {e : G.edgeSet} :
    e ∈ groupEdges G group groups ↔ leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups :=
  Set.Finite.mem_toFinset _

theorem groupEdges_card_lt [Finite V] (hG : G.IsAcyclic) (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2) (groups : Finset W)
    (hGroups : groups.Nonempty) :
    (groupEdges G group groups).card < 2 * groups.card := by
  rw [groupEdges, ← Set.ncard_eq_toFinset_card]
  exact card_groupEdges_lt hG group hFiber groups hGroups

theorem groupEdges_filter_card_lt [Finite V] [Fintype G.edgeSet] [DecidableEq W]
    (hG : G.IsAcyclic) (group : V → W) (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2)
    (groups : Finset W) (hGroups : groups.Nonempty) :
    (Finset.univ.filter (fun e : G.edgeSet =>
      leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups)).card < 2 * groups.card := by
  have hEq : Finset.univ.filter (fun e : G.edgeSet =>
      leftGroup group e ∈ groups ∧ rightGroup group e ∈ groups) = groupEdges G group groups := by
    ext e
    simp
  rw [hEq]
  exact groupEdges_card_lt hG group hFiber groups hGroups

end Lax902677Proofs.RankedForest

end

/-! ## Ranked Forest Order -/

section

/-! A ranked order of the groups of a forest. -/

namespace Lax902677Proofs.RankedForest

variable {V W : Type*} [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq W]

theorem exists_group_order (hG : G.IsAcyclic) (group : V → W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2)
    (hIndependent : ∀ ⦃v w⦄, G.Adj v w → group v ≠ group w)
    (rank : W → ℕ) (hRankInj : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (groups : Finset W) :
    ∃ order : List W, order.Nodup ∧ (∀ w, w ∈ order ↔ w ∈ groups) ∧
      ∀ w ∈ order, order.idxOf w + 1 ≤ 2 * rank w ∧
        RankedOrder.degree (leftGroup (G := G) group) (rightGroup (G := G) group)
          ((order.take (order.idxOf w + 1)).toFinset) w ≤ 8 :=
  RankedOrder.exists_ranked_order (leftGroup (G := G) group) (rightGroup (G := G) group)
    (left_ne_right hIndependent) rank hRankInj hRankPos
    (groupEdges_filter_card_lt hG group hFiber) groups

end Lax902677Proofs.RankedForest

end

/-! ## Ranked Graph Counts -/

section

/-! Bound the old and new edge costs in a ranked forest labelling. -/

namespace Lax902677Proofs.RankedAffine

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} [Fintype G.edgeSet]

theorem card_rankedEdges_le (hG : G.IsAcyclic) (g : V) (used : Finset V) :
    (rankedEdges G g used).card ≤ used.card := by
  classical
  by_cases hUsed : used.Nonempty
  · let vertices : Set V := used
    let _ : Nonempty vertices := ⟨⟨hUsed.choose, hUsed.choose_spec⟩⟩
    let asEdge (e : rankedEdges G g used) : (G.induce vertices).edgeSet :=
      let ends := mem_rankedEdges.mp e.property
      ⟨s((⟨e.val.val.out.1, ends.1⟩ : vertices), (⟨e.val.val.out.2, ends.2.1⟩ : vertices)),
        show s(e.val.val.out.1, e.val.val.out.2) ∈ G.edgeSet by rw [pair_eq_out]; exact e.val.property⟩
    have hInj : Function.Injective asEdge := by
      intro e f he
      apply Subtype.ext
      apply Subtype.ext
      have hm := congrArg (fun z : (G.induce vertices).edgeSet => z.val.map Subtype.val) he
      simpa only [asEdge, Sym2.map_mk, pair_eq_out] using hm
    have hBound := Nat.card_le_card_of_injective asEdge hInj
    have hForest := forest_edge_bound (hG.induce vertices)
    change Nat.card (G.induce vertices).edgeSet + 1 ≤ Nat.card vertices at hForest
    have hSites : Nat.card vertices = used.card := Set.ncard_coe_finset used
    have hEdges : Nat.card (rankedEdges G g used) = (rankedEdges G g used).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    omega
  · have he : used = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUsed
    have hEmpty : rankedEdges G g used = ∅ := by
      ext e
      simp [he]
    simp [hEmpty]

theorem stageVertices_card_le (prescribed : Finset V) (group : ℕ → Finset V) {k : ℕ}
    (hGroup : ∀ j < k, (group j).card ≤ 2) :
    ∀ j ≤ k, (stageVertices prescribed group j).card ≤ prescribed.card + 2 * j := by
  intro j
  induction j with
  | zero => simp [stageVertices]
  | succ j ih =>
    intro hj
    have hCard := Finset.card_union_le (stageVertices prescribed group j) (group j)
    have hPrev := ih (by omega : j ≤ k)
    have hNew := hGroup j (by omega : j < k)
    change (stageVertices prescribed group (j + 1)).card ≤ _ at hCard
    omega

open RankedForest in
/-- Every newly visible edge either joins the group to a prescribed vertex
or is counted in the backward degree of the current group. -/
theorem card_new_rankedEdges_le (g : V) (old new prescribed : Finset V) (group : V → W)
    (eligible : Finset W) (w : W) (hPres : prescribed ⊆ old) (hDisj : Disjoint old new)
    (hFresh : ∀ v ∈ new, group v = w)
    (hLoc : ∀ v ∈ old ∪ new, v ∉ prescribed → group v ∈ eligible)
    (hDegree : RankedOrder.degree (leftGroup (G := G) group) (rightGroup (G := G) group) eligible w ≤ 8) :
    (rankedEdges G g (old ∪ new) \ rankedEdges G g old).card ≤ 8 + new.card * prescribed.card := by
  classical
  let delta := rankedEdges G g (old ∪ new) \ rankedEdges G g old
  let l (e : G.edgeSet) := e.val.out.1
  let r (e : G.edgeSet) := e.val.out.2
  let atPrescribed (e : G.edgeSet) := l e ∈ prescribed ∨ r e ∈ prescribed
  let toPrescribed := delta.filter atPrescribed
  let toFree := delta.filter (fun e => ¬atPrescribed e)
  have hNew (e : G.edgeSet) (he : e ∈ delta) : l e ∈ new ∨ r e ∈ new := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hl, hr, hlg, hrg⟩ := mem_rankedEdges.mp h₁
    by_contra! h
    exact h₂ (mem_rankedEdges.mpr
      ⟨(Finset.mem_union.mp hl).resolve_right h.1, (Finset.mem_union.mp hr).resolve_right h.2, hlg, hrg⟩)
  let endpoints (e : G.edgeSet) : V × V :=
    if l e ∈ prescribed then (r e, l e) else (l e, r e)
  have hPresBound : toPrescribed.card ≤ new.card * prescribed.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn endpoints
    · intro e he
      obtain ⟨heDelta, hePres⟩ := Finset.mem_filter.mp he
      by_cases hl : l e ∈ prescribed
      · have hn : r e ∈ new := (hNew e heDelta).resolve_left
          (fun h => Finset.disjoint_left.mp hDisj (hPres hl) h)
        exact Finset.mem_product.mpr (by simpa only [endpoints, if_pos hl] using ⟨hn, hl⟩)
      · have hr := hePres.resolve_left hl
        have hn : l e ∈ new := (hNew e heDelta).resolve_right
          (fun h => Finset.disjoint_left.mp hDisj (hPres hr) h)
        exact Finset.mem_product.mpr (by simpa only [endpoints, if_neg hl] using ⟨hn, hr⟩)
    · intro e he f hf heq
      have hp (u : G.edgeSet) : s((endpoints u).1, (endpoints u).2) = u.val := by
        by_cases hu : l u ∈ prescribed
        · simpa only [endpoints, if_pos hu] using Sym2.eq_swap.trans (pair_eq_out u)
        · simpa only [endpoints, if_neg hu] using pair_eq_out u
      exact Subtype.ext ((hp e).symm.trans (heq ▸ hp f))
  have hFreeBound : toFree.card ≤ 8 := by
    apply LE.le.trans _ hDegree
    unfold RankedOrder.degree
    apply Finset.card_le_card
    intro e he
    obtain ⟨heDelta, hNoPres⟩ := Finset.mem_filter.mp he
    obtain ⟨hl, hr, _, _⟩ := mem_rankedEdges.mp (Finset.mem_sdiff.mp heDelta).1
    have hL : leftGroup group e ∈ eligible := hLoc _ hl (fun h => hNoPres (Or.inl h))
    have hR : rightGroup group e ∈ eligible := hLoc _ hr (fun h => hNoPres (Or.inr h))
    have hAt : leftGroup group e = w ∨ rightGroup group e = w :=
      (hNew e heDelta).imp (hFresh _) (hFresh _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hR⟩, hAt⟩
  have he : toPrescribed.card + toFree.card = delta.card :=
    Finset.card_filter_add_card_filter_not atPrescribed
  change delta.card ≤ _
  omega

end Lax902677Proofs.RankedAffine

end

/-! ## Ranked Labelling -/

section

/-! The ranked labelling of a forest by singleton and nonadjacent pair batches. -/

namespace Lax902677Proofs.RankedAffine

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V]
  {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem mem_stageVertices {V : Type*} [DecidableEq V]
    (P : Finset V) (batch : ℕ → Finset V) (j : ℕ) (v : V) :
    v ∈ stageVertices P batch j ↔ v ∈ P ∨ ∃ i < j, v ∈ batch i := by
  induction j with
  | zero => simp [stageVertices]
  | succ j ih =>
    rw [stageVertices, Finset.mem_union, ih]
    constructor
    · rintro ((h | ⟨i, hi, hv⟩) | hv)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, hv⟩
      · exact Or.inr ⟨j, by omega, hv⟩
    · rintro (h | ⟨i, hi, hv⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : i = j
        · exact Or.inr (he ▸ hv)
        · exact Or.inl (Or.inr ⟨i, by omega, hv⟩)

private theorem card_group {V W : Type*} [Fintype V] [DecidableEq W]
    (group : V → W) (w : W) : (Finset.univ.filter fun v => group v = w).card =
      Nat.card {v // group v = w} := by
  rw [← Set.ncard_coe_finset]
  have hSet : (↑(Finset.univ.filter fun v => group v = w) : Set V) = {v | group v = w} := by
    ext v
    simp
  rw [hSet]
  rfl

omit [Fintype V] in
private theorem cast_labelling_label {g : V} {child : G.edgeSet → V}
    {prescribed used used' : Finset V} {forbidden : Finset ℤ}
    (h : used = used') (result : RankedPartial g child prescribed used forbidden) :
    (h ▸ result : RankedPartial g child prescribed used' forbidden).label = result.label := by
  cases h
  rfl

def vertexBatches (group : V → W) (active : Finset W) (prescribed : Finset V) : Finset V :=
  prescribed ∪ Finset.univ.filter (fun v => group v ∈ active)

/-- Lemma `ranked`: earlier neighbours of each new group stay bounded in
number, and there are at most twice as many earlier groups as its rank. The
labels retain the initial prescribed values, and the bound depends only on
the numbers of prescribed and forbidden values. -/
theorem exists_ranked_forest_labelling {g : V} {child : G.edgeSet → V}
    {prescribed : Finset V} {forbidden : Finset ℤ}
    (initial : RankedPartial g child prescribed prescribed forbidden)
    (hG : G.IsAcyclic) (hg : g ∈ prescribed) (hChild : ∀ e, child e ∈ e.val)
    (group : V → W) (active : Finset W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2)
    (hIndependent : ∀ ⦃v w⦄, G.Adj v w → group v ≠ group w)
    (hPrescribed : ∀ v ∈ prescribed, group v ∉ active)
    (rank : W → ℕ) (hRank : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (sign : V → ℤ) (hSign : ∀ v, group v ∈ active → sign v = 1 ∨ sign v = -1)
    (hSignInj : ∀ w ∈ active, Set.InjOn sign {v | group v = w}) (A : ℤ) :
    let edgeBound := 8 + 2 * prescribed.card
    let B := 8
    let D := 2 * prescribed.card + forbidden.card
    let N := 2 + edgeBound
    let C := N * N + N * (B + D) + 2 * edgeBound
    ∃ (result : RankedPartial g child prescribed (vertexBatches group active prescribed) forbidden)
      (magnitude : W → ℤ), (∀ v ∈ prescribed, result.label v = initial.label v) ∧
      (∀ w ∈ active, magnitude w ∈ Set.Icc A (A + ((C * rank w : ℕ) : ℤ))) ∧
      ∀ v, group v ∈ active → result.label v = sign v * magnitude (group v) := by
  classical
  obtain ⟨order, hNodup, hOrderMem, hOrder⟩ :=
    RankedForest.exists_group_order hG group hFiber hIndependent rank hRank hRankPos active
  let batch (j : ℕ) : Finset V :=
    if hj : j < order.length then Finset.univ.filter (fun v => group v = order[j]) else ∅
  let batchRank (j : ℕ) : ℕ := if hj : j < order.length then rank order[j] else 0
  have hMem (j : ℕ) (hj : j < order.length) (v : V) : v ∈ batch j ↔ group v = order[j] := by
    simp [batch, hj]
  have hRk (j : ℕ) (hj : j < order.length) : batchRank j = rank order[j] := by
    simp [batchRank, hj]
  have hActive (j : ℕ) (hj : j < order.length) : order[j] ∈ active :=
    (hOrderMem _).mp (List.getElem_mem hj)
  have hPos (j : ℕ) (hj : j < order.length) : j + 1 ≤ 2 * batchRank j := by
    rw [hRk j hj]
    have h := (hOrder order[j] (List.getElem_mem hj)).1
    simpa only [hNodup.idxOf_getElem j hj] using h
  have hPrevious {j : ℕ} (hj : j ≤ order.length) {v : V}
      (hv : v ∈ stageVertices prescribed batch j) (hp : v ∉ prescribed) :
      group v ∈ (order.take j).toFinset := by
    obtain ⟨i, hi, hvi⟩ := ((mem_stageVertices prescribed batch j v).mp hv).resolve_left hp
    have hi' : i < order.length := lt_of_lt_of_le hi hj
    have he := (hMem i hi' v).mp hvi
    rw [he]
    apply List.mem_toFinset.mpr
    refine (List.mem_take_iff_idxOf_lt (List.getElem_mem hi')).mpr ?_
    rwa [hNodup.idxOf_getElem i hi']
  have hCard (j : ℕ) (hj : j < order.length) : (batch j).card ≤ 2 := by
    simpa [batch, hj, card_group] using hFiber order[j]
  have hDisj (j : ℕ) (hj : j < order.length) : Disjoint (stageVertices prescribed batch j) (batch j) := by
    apply Finset.disjoint_left.mpr
    intro v hv hbatch
    have hvw := (hMem j hj v).mp hbatch
    have hPres : v ∉ prescribed := fun hp => hPrescribed v hp (hvw ▸ hActive j hj)
    have hh := List.mem_toFinset.mp (hPrevious (Nat.le_of_lt hj) hv hPres)
    rw [hvw] at hh
    have hh' := (List.mem_take_iff_idxOf_lt (List.getElem_mem hj)).mp hh
    rw [hNodup.idxOf_getElem j hj] at hh'
    exact (Nat.lt_irrefl _ hh')
  have hDegree (j : ℕ) (hj : j < order.length) :
      RankedOrder.degree (RankedForest.leftGroup (G := G) group) (RankedForest.rightGroup (G := G) group)
        (order.take (j + 1)).toFinset order[j] ≤ 8 := by
    have hh := (hOrder order[j] (List.getElem_mem hj)).2
    simpa only [hNodup.idxOf_getElem j hj] using hh
  let edgeBound := 8 + 2 * prescribed.card
  have hNewEdge (j : ℕ) (hj : j < order.length) :
      (rankedEdges G g (stageVertices prescribed batch (j + 1)) \
        rankedEdges G g (stageVertices prescribed batch j)).card ≤ edgeBound := by
    have hBound := card_new_rankedEdges_le (G := G) g (stageVertices prescribed batch j) (batch j)
      prescribed group ((order.take (j + 1)).toFinset) order[j]
      (prescribed_subset_stageVertices _ _ _) (hDisj j hj) (fun v h => (hMem j hj v).mp h)
      (fun v h hv => hPrevious (j := j + 1) hj h hv) (hDegree j hj)
    apply hBound.trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hCard j hj)) _
  have hBlocked (j : ℕ) (hj : j < order.length) :
      (stageVertices prescribed batch j).card + (rankedEdges G g (stageVertices prescribed batch j)).card +
        forbidden.card ≤ 8 * batchRank j + (2 * prescribed.card + forbidden.card) := by
    have hSeen := stageVertices_card_le prescribed batch hCard j (by omega)
    have hEdges := card_rankedEdges_le hG g (stageVertices prescribed batch j)
    have hIdx := hPos j hj
    omega
  obtain ⟨result, mag, hFixed, hLabels⟩ := exists_ranked_labelling_of_schedule initial hg hChild
    batch batchRank sign order.length A (2 + edgeBound) 8 (2 * prescribed.card + forbidden.card) (2 * edgeBound)
    (fun j hj => (hRk j hj).symm ▸ hRankPos _) hDisj
    (fun j hj v hv u hu ha => hIndependent ha (((hMem j hj v).mp hv).trans ((hMem j hj u).mp hu).symm))
    (fun j hj v hv => hSign v (((hMem j hj v).mp hv).symm ▸ hActive j hj))
    (fun j hj v hv u hu he => hSignInj order[j] (hActive j hj)
      ((hMem j hj v).mp hv) ((hMem j hj u).mp hu) he)
    (fun j hj => Nat.add_le_add (hCard j hj) (hNewEdge j hj)) hBlocked
    (fun j hj => Nat.mul_le_mul_left 2 (hNewEdge j hj))
  have hTarget : stageVertices prescribed batch order.length = vertexBatches group active prescribed := by
    ext v
    simp only [mem_stageVertices, vertexBatches, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    apply or_congr_right
    constructor
    · rintro ⟨j, hj, hv⟩
      rw [(hMem j hj v).mp hv]
      exact hActive j hj
    · intro hv
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((hOrderMem _).mpr hv)
      exact ⟨j, hj, (hMem j hj v).mpr he.symm⟩
  let output : RankedPartial g child prescribed (vertexBatches group active prescribed) forbidden :=
    hTarget ▸ result
  have hOutput : output.label = result.label := cast_labelling_label hTarget result
  refine ⟨output, fun w => mag (order.idxOf w), ?_, ?_, ?_⟩
  · simpa only [hOutput] using hFixed
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hOrderMem _).mpr hw)
    change mag (order.idxOf order[j]) ∈ Set.Icc _ _
    rw [hNodup.idxOf_getElem j hj]
    simpa only [hRk j hj] using (hLabels j hj).1
  · intro v hv
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((hOrderMem _).mpr hv)
    rw [hOutput]
    change result.label v = sign v * mag (order.idxOf (group v))
    rw [← he, hNodup.idxOf_getElem j hj]
    exact (hLabels j hj).2 v ((hMem j hj v).mpr he.symm)

end Lax902677Proofs.RankedAffine

end
