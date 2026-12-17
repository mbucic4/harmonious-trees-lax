import Lax902677Proofs.BranchSchedule
import Lax902677Proofs.Main

/-! ## Integer Leaf Restore -/

section

namespace Lax902677Proofs

variable {V : Type*}

/-- Restore deleted leaves using positive labels greater than every core label. -/
theorem restoreIntegerLeavesAtRoot [Finite V] {G : SimpleGraph V} (S : Set V)
    (root : (Sᶜ : Set V)) (hLeaves : ∀ v ∈ S, IsLeafAt G v root.val)
    (old : (Sᶜ : Set V) → ℤ)
    (hOldLabel : IsRootedIntegerLabelling (G.induce Sᶜ) root old) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G root.val label ∧
      (∀ v : (Sᶜ : Set V), label v.val = old v) ∧
      (∀ v : S, 0 < label v.val) ∧
      ∀ (v : (Sᶜ : Set V)) (w : S), old v < label w.val := by
  classical
  obtain ⟨hOldRoot, hOldCollision, hOldZeros, hOldDistinct, hOldCovered⟩ := hOldLabel
  let : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  let : Fintype S := Fintype.ofFinite _
  let bound := (Finset.univ : Finset (Sᶜ : Set V)).sup (fun v => (old v).natAbs)
  let rank := Fintype.equivFin S
  let fresh (v : S) : ℤ := (bound : ℤ) + 1 + ((rank v).val : ℤ)
  have hFreshPositive (v : S) : 0 < fresh v := by
    dsimp [fresh]
    positivity
  have hFreshAbove (u : (Sᶜ : Set V)) (v : S) : old u < fresh v := by
    have hNat : (old u).natAbs ≤ bound :=
      Finset.le_sup (f := fun w => (old w).natAbs) (Finset.mem_univ u)
    have hBound : old u ≤ (bound : ℤ) := by omega
    dsimp [fresh]
    omega
  have hFreshInj : Function.Injective fresh := by
    intro u v h
    apply rank.injective
    apply Fin.ext
    dsimp [fresh] at h
    omega
  let label (v : V) : ℤ := if h : v ∈ S then fresh ⟨v, h⟩ else old ⟨v, h⟩
  have hOld (v : (Sᶜ : Set V)) : label v.val = old v := by
    have hv : v.val ∉ S := v.property
    simp [label, hv]
  have hNew (v : S) : label v.val = fresh v := by simp [label, v.property]
  have hSeparated (u : (Sᶜ : Set V)) (v : S) : label u.val < label v.val := by
    rw [hOld, hNew]
    exact hFreshAbove u v
  have hRoot : label root.val = 0 := (hOld root).trans hOldRoot
  have incident {a b : V} (hab : G.Adj a b) (h : a ∈ S ∨ b ∈ S) :
      ∃ v : S, s(a, b) = s(v.val, root.val) ∧ label a + label b = fresh v := by
    rcases h with ha | hb
    · obtain rfl := (hLeaves a ha).2 b hab
      refine ⟨⟨a, ha⟩, rfl, ?_⟩
      rw [hRoot, add_zero, hNew ⟨a, ha⟩]
    · obtain rfl := (hLeaves b hb).2 a hab.symm
      refine ⟨⟨b, hb⟩, Sym2.eq_swap, ?_⟩
      rw [hRoot, zero_add, hNew ⟨b, hb⟩]
  have oldColour {a b : V} (hab : G.Adj a b) (ha : a ∉ S) (hb : b ∉ S) :
      ∃ v : (Sᶜ : Set V), old v = label a + label b := by
    have he : s(⟨a, ha⟩, ⟨b, hb⟩) ∈ (G.induce Sᶜ).edgeSet := hab
    obtain ⟨v, hv⟩ := hOldCovered he
    exact ⟨v, by simpa only [edgeSum_mk, hOld ⟨a, ha⟩, hOld ⟨b, hb⟩] using hv⟩
  have avoids {a b : V} (hab : G.Adj a b) (ha : a ∉ S) (hb : b ∉ S) (v : S) :
      label a + label b ≠ fresh v := by
    obtain ⟨u, hu⟩ := oldColour hab ha hb
    rw [← hu]
    exact (hFreshAbove u v).ne
  refine ⟨label, ⟨hRoot, ?_, ?_, ?_, ?_⟩, hOld, ?_, ?_⟩
  · intro u v he
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · left
      exact congrArg Subtype.val (hFreshInj (by simpa only [hNew ⟨u, hu⟩, hNew ⟨v, hv⟩] using he))
    · exact ((hSeparated ⟨v, hv⟩ ⟨u, hu⟩).ne he.symm).elim
    · exact ((hSeparated ⟨u, hu⟩ ⟨v, hv⟩).ne he).elim
    · have heOld : old ⟨u, hu⟩ = old ⟨v, hv⟩ := by
        simpa only [hOld ⟨u, hu⟩, hOld ⟨v, hv⟩] using he
      rcases hOldCollision ⟨u, hu⟩ ⟨v, hv⟩ heOld with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr ((hOld ⟨u, hu⟩).trans h)
  · intro u v hur hvr huZero hvZero
    have hu : u ∉ S := by
      intro hu
      exact (hFreshPositive ⟨u, hu⟩).ne' ((hNew ⟨u, hu⟩).symm.trans huZero)
    have hv : v ∉ S := by
      intro hv
      exact (hFreshPositive ⟨v, hv⟩).ne' ((hNew ⟨v, hv⟩).symm.trans hvZero)
    exact congrArg Subtype.val (hOldZeros ⟨u, hu⟩ ⟨v, hv⟩
      (fun h => hur (congrArg Subtype.val h)) (fun h => hvr (congrArg Subtype.val h))
      ((hOld ⟨u, hu⟩).symm.trans huZero) ((hOld ⟨v, hv⟩).symm.trans hvZero))
  · apply (hasDistinctEdgeSums_iff G label).2
    intro a b c d hab hcd hEq
    by_cases hAB : a ∈ S ∨ b ∈ S
    · obtain ⟨u, hu, hcu⟩ := incident hab hAB
      by_cases hCD : c ∈ S ∨ d ∈ S
      · obtain ⟨v, hv, hcv⟩ := incident hcd hCD
        obtain rfl : u = v := hFreshInj (hcu.symm.trans (hEq.trans hcv))
        exact hu.trans hv.symm
      · push Not at hCD
        exact (avoids hcd hCD.1 hCD.2 u (hEq.symm.trans hcu)).elim
    · push Not at hAB
      by_cases hCD : c ∈ S ∨ d ∈ S
      · obtain ⟨v, _, hcv⟩ := incident hcd hCD
        exact (avoids hab hAB.1 hAB.2 v (hEq.trans hcv)).elim
      · push Not at hCD
        have hab' : (G.induce Sᶜ).Adj ⟨a, hAB.1⟩ ⟨b, hAB.2⟩ := hab
        have hcd' : (G.induce Sᶜ).Adj ⟨c, hCD.1⟩ ⟨d, hCD.2⟩ := hcd
        simp only [hOld ⟨a, hAB.1⟩, hOld ⟨b, hAB.2⟩, hOld ⟨c, hCD.1⟩,
          hOld ⟨d, hCD.2⟩] at hEq
        exact congrArg (Sym2.map Subtype.val)
          ((hasDistinctEdgeSums_iff _ _).mp hOldDistinct hab' hcd' hEq)
  · intro edge hEdge
    induction edge using Sym2.inductionOn with
    | _ a b =>
      have hab : G.Adj a b := hEdge
      by_cases hAB : a ∈ S ∨ b ∈ S
      · obtain ⟨v, _, hc⟩ := incident hab hAB
        exact ⟨v.val, (hNew v).trans hc.symm⟩
      · push Not at hAB
        obtain ⟨v, hv⟩ := oldColour hab hAB.1 hAB.2
        exact ⟨v.val, (hOld v).trans hv⟩
  · intro v
    rw [hNew]
    exact hFreshPositive v
  · intro v w
    rw [hNew]
    exact hFreshAbove v w

/-- For a star, the retained core is the singleton root labelled zero. -/
theorem rootedIntegerLabelling_star [Finite V] (G : SimpleGraph V) (root : V)
    (hStar : ∀ v ≠ root, IsLeafAt G v root) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G root label := by
  classical
  let S : Set V := {v | v ≠ root}
  let r : (Sᶜ : Set V) := ⟨root, by simp [S]⟩
  have hRoot (v : (Sᶜ : Set V)) : v = r := Subtype.ext (by simpa [S, r] using v.property)
  have hNoAdj (u v : (Sᶜ : Set V)) : ¬ (G.induce Sᶜ).Adj u v := by
    rw [hRoot u, hRoot v]
    exact (G.induce Sᶜ).irrefl
  have hCore : IsRootedIntegerLabelling (G.induce Sᶜ) r (fun _ => 0) := by
    refine ⟨rfl, fun _ _ _ => Or.inr rfl, ?_, ?_, ?_⟩
    · intro u _ hu _ _ _
      exact (hu (hRoot u)).elim
    · apply (hasDistinctEdgeSums_iff _ _).2
      intro u v _ _ huv _ _
      exact (hNoAdj u v huv).elim
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v => exact (hNoAdj u v he).elim
  obtain ⟨label, hLabel, _⟩ := restoreIntegerLeavesAtRoot S r
    (fun v hv => hStar v (show v ≠ root from hv)) (fun _ => 0) hCore
  exact ⟨label, hLabel⟩

end Lax902677Proofs

end

/-! ## Many Branches -/

section

/-!
The graph-level construction of `lem:three-branches` for the integer labelling
of a rooted tree. Chains are assembled using the actual incidence of the tree.
-/

namespace Lax902677Proofs

open RootedChains RootedOrientation

private def flattenIndexed {A : Type*} {k : ℕ} {size : Fin k → ℕ}
    (value : (Σ i, Fin (size i)) → A) : List A :=
  (List.ofFn fun i => List.ofFn fun j => value ⟨i, j⟩).flatten

private theorem mem_flattenIndexed {A : Type*} {k : ℕ} {size : Fin k → ℕ}
    {value : (Σ i, Fin (size i)) → A} {x : A} :
    x ∈ flattenIndexed value ↔ ∃ p, value p = x := by
  rw [flattenIndexed, List.mem_flatten]
  constructor
  · rintro ⟨block, hBlock, hx⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hBlock
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx
    exact ⟨⟨i, j⟩, hj⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩

private theorem injective_of_nodup_flattenIndexed {A : Type*} {k : ℕ} {size : Fin k → ℕ}
    {value : (Σ i, Fin (size i)) → A} (h : (flattenIndexed value).Nodup) : Function.Injective value := by
  let blocks (i : Fin k) := List.ofFn fun j => value ⟨i, j⟩
  obtain ⟨hBlock, hDisj⟩ := List.nodup_flatten.mp h
  have cross {i j : Fin k} (hij : i < j) : (blocks i).Disjoint (blocks j) := by
    have hAt := List.pairwise_iff_getElem.mp hDisj i.val j.val
      (by simp) (by simp) hij
    simpa [blocks, List.getElem_ofFn] using hAt
  rintro ⟨i, x⟩ ⟨j, y⟩ hEq
  by_cases hij : i = j
  · subst j
    have hN := hBlock (blocks i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hx : x.val < (blocks i).length := by simp [blocks]
    have hy : y.val < (blocks i).length := by simp [blocks]
    have hGet : (blocks i)[x.val] = (blocks i)[y.val] := by simpa [blocks, List.getElem_ofFn] using hEq
    have hxy : x = y := Fin.ext (hN.getElem_inj_iff.mp hGet)
    subst y
    rfl
  · have hx : value ⟨i, x⟩ ∈ blocks i := List.mem_ofFn.mpr ⟨x, rfl⟩
    have hy : value ⟨j, y⟩ ∈ blocks j := List.mem_ofFn.mpr ⟨y, rfl⟩
    rcases lt_or_gt_of_ne hij with hLt | hGt
    · exact (List.disjoint_left.mp (cross hLt) hx (hEq.symm ▸ hy)).elim
    · exact (List.disjoint_left.mp (cross hGt) hy (hEq ▸ hx)).elim

/-- A rooted tree with at least three indexed nontrivial branches has injective labels. -/
theorem rootedInteger_of_indexed_many_branches {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g : V} (O : RootedOrientation G g) {k : ℕ} (hk : 3 ≤ k + 1)
    (branch : Fin (k + 1) ≃ O.Branch) (n : Fin (k + 1) → ℕ) (hn : ∀ i, 0 < n i)
    (C : ∀ i, O.IndexedBranch (branch i) (n i)) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∀ e ∈ G.edgeSet, edgeSum label e ≠ 0 := by
  classical
  let first (i : Fin (k + 1)) := (C i).shifts.headD RootedChains.root
  let rest (i : Fin (k + 1)) := (C i).shifts.tail
  have hShifts (i) : first i :: rest i = (C i).shifts := by
    have hne : (C i).shifts ≠ [] := by
      intro he
      have hLen := (C i).shifts_length
      rw [he] at hLen
      exact (Nat.ne_of_gt (hn i)) hLen.symm
    cases hs : (C i).shifts with
    | nil => exact (hne hs).elim
    | cons x xs => simp [first, rest, hs]
  have hEarlier (i) : EarlierParents [RootedChains.root] start (first i :: rest i) := by
    rw [hShifts]
    exact (C i).shifts_earlier
  obtain ⟨lab, hAdd, hRows, hNonzero, hPerm⟩ := many_rooted_branches hk first rest hEarlier
  let position := (Σ i : Fin (k + 1), Fin (n i + 1))
  let vertex : position ≃ {v : V // v ≠ g} :=
    (Equiv.sigmaCongr branch (fun i => (C i).vertex)).trans (Equiv.sigmaFiberEquiv O.branchOf)
  let value (p : position) := lab p.1 ((C p.1).coeffAt p.2)
  let label (v : V) : ℤ := if hv : v ≠ g then value (vertex.symm ⟨v, hv⟩) else 0
  have hLabelRoot : label g = 0 := by simp [label]
  have hLabel (p : position) : label (vertex p).val = value p := by
    unfold label
    rw [dif_pos (vertex p).property]
    change value (vertex.symm (vertex p)) = _
    rw [Equiv.symm_apply_apply]
  have hRowBlocks (i : Fin (k + 1)) :
      List.ofFn (fun j => value ⟨i, j⟩) =
        (RootedChains.root :: labels plus start (first i :: rest i)).map (lab i) := by
    rw [hShifts]
    change List.ofFn (lab i ∘ (C i).coeffAt) = (C i).coefficientRows.map (lab i)
    rw [← List.map_ofFn, (C i).coefficients_in_order]
  have hRowsEq : flattenIndexed value =
      (List.ofFn fun i => (RootedChains.root :: labels plus start (first i :: rest i)).map (lab i)).flatten :=
    congrArg List.flatten (congrArg List.ofFn (funext hRowBlocks))
  have hValueInj := injective_of_nodup_flattenIndexed (hRowsEq ▸ hRows)
  have hValueNZ (p : position) : value p ≠ 0 :=
    hNonzero _ (hRowsEq ▸ mem_flattenIndexed.mpr ⟨p, rfl⟩)
  have hLabelNZ (v : {v : V // v ≠ g}) : label v.val ≠ 0 := by
    obtain ⟨p, rfl⟩ := vertex.surjective v
    rw [hLabel]
    exact hValueNZ p
  have hInj : Function.Injective label := by
    intro u v hEq
    by_cases hu : u = g
    · by_contra hnuv
      have hv : v ≠ g := by intro hv; exact hnuv (hu.trans hv.symm)
      exact hLabelNZ ⟨v, hv⟩ (hEq.symm.trans (by simpa [hu] using hLabelRoot))
    · by_cases hv : v = g
      · exact (hLabelNZ ⟨u, hu⟩ (hEq.trans (by simpa [hv] using hLabelRoot))).elim
      · simp only [label, dif_pos hu, dif_pos hv] at hEq
        exact congrArg Subtype.val (vertex.symm.injective (hValueInj hEq))
  let edge : position ≃ G.edgeSet := vertex.trans (O.edgeEquiv hG)
  let colour (p : position) := edgeSum label (edge p).val
  have hColourRoot (i : Fin (k + 1)) : colour ⟨i, 0⟩ = lab i RootedChains.root := by
    have hp : O.parent (vertex ⟨i, 0⟩) = g := by
      change O.parent ((C i).vertex 0).val = g
      rw [(C i).first]
      exact (branch i).property
    change label (vertex ⟨i, 0⟩).val + label (O.parent (vertex ⟨i, 0⟩)) = _
    rw [hLabel, hp, hLabelRoot, add_zero]
    exact congrArg (lab i) ((C i).coeffAt_root)
  have hColourProper (i : Fin (k + 1)) (j : Fin (n i)) : colour ⟨i, j.succ⟩ =
      lab i (plus ((C i).coeffAt j.succ) ((C i).coeffAt ((C i).parentIndex j))) := by
    have hp : (vertex ⟨i, (C i).parentIndex j⟩).val = O.parent (vertex ⟨i, j.succ⟩) :=
      (C i).parentVertex j
    change label (vertex ⟨i, j.succ⟩).val + label (O.parent (vertex ⟨i, j.succ⟩)) = _
    rw [← hp, hLabel, hLabel]
    exact (hAdd i _ _).symm
  have hColourBlocks (i : Fin (k + 1)) : List.ofFn (fun j => colour ⟨i, j⟩) =
      lab i RootedChains.root :: colours Int.add (lab i start) ((first i :: rest i).map (lab i)) := by
    rw [List.ofFn_succ, hColourRoot, hShifts, map_chain_colours plus Int.add _ (hAdd i),
      (C i).properColours_in_order, List.map_ofFn]
    exact congrArg (List.cons (lab i RootedChains.root)) (congrArg List.ofFn (funext (hColourProper i)))
  have hColoursEq : flattenIndexed colour = (List.ofFn fun i =>
      lab i RootedChains.root :: colours Int.add (lab i start) ((first i :: rest i).map (lab i))).flatten :=
    congrArg List.flatten (congrArg List.ofFn (funext hColourBlocks))
  have hColourPerm : (flattenIndexed colour).Perm (flattenIndexed value) := by
    rw [hColoursEq, hRowsEq]
    exact hPerm
  have hColourInj := injective_of_nodup_flattenIndexed (hColourPerm.nodup_iff.mpr (hRowsEq ▸ hRows))
  have hColourNZ (e : Sym2 V) (he : e ∈ G.edgeSet) : edgeSum label e ≠ 0 := by
    obtain ⟨p, hp⟩ := edge.surjective ⟨e, he⟩
    obtain ⟨q, hq⟩ := mem_flattenIndexed.mp (hColourPerm.mem_iff.mp (mem_flattenIndexed.mpr ⟨p, rfl⟩))
    have heq : value q = edgeSum label e := by simpa [colour, hp] using hq
    exact fun h => hValueNZ q (heq.trans h)
  refine ⟨label, hInj, ⟨hLabelRoot, fun _ _ h => Or.inl (hInj h),
    fun u v _ _ hu hv => hInj (hu.trans hv.symm), ?_, ?_⟩, hColourNZ⟩
  · intro e he d hd hEq
    obtain ⟨p, hp⟩ := edge.surjective ⟨e, he⟩
    obtain ⟨q, hq⟩ := edge.surjective ⟨d, hd⟩
    have hpq : colour p = colour q := by simpa [colour, hp, hq] using hEq
    exact congrArg Subtype.val (hp.symm.trans ((congrArg edge (hColourInj hpq)).trans hq))
  · intro e he
    obtain ⟨p, hp⟩ := edge.surjective ⟨e, he⟩
    obtain ⟨q, hq⟩ := mem_flattenIndexed.mp (hColourPerm.mem_iff.mp (mem_flattenIndexed.mpr ⟨p, rfl⟩))
    exact ⟨(vertex q).val, (hLabel q).trans (by simpa [colour, hp] using hq)⟩

/-- A branch with a nonleaf root contains a proper descendant. -/
theorem branch_nontrivial_of_nonleaf {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    {g : V} (O : RootedOrientation G g) (b : O.Branch) (hb : ¬ IsLeafAt G b.val.val g) :
    Nontrivial (O.BranchVertex b) := by
  classical
  have hRootEdge := O.adjacent b.val
  rw [b.property] at hRootEdge
  have hAnother : ∃ a, G.Adj b.val.val a ∧ a ≠ g := by
    by_contra! h
    exact hb ⟨hRootEdge, h⟩
  obtain ⟨a, ha, haRoot⟩ := hAnother
  obtain ⟨w, hw, _⟩ := O.edge_is_parent_edge hG ⟨s(b.val.val, a), ha⟩
  have hw' : s(w.val, O.parent w) = s(b.val.val, a) := congrArg Subtype.val hw
  rcases (Sym2.mk_eq_mk_iff (p := (w.val, O.parent w)) (q := (b.val.val, a))).mp hw' with hw | hw
  · have hwRoot : w = b.val := Subtype.ext (congrArg Prod.fst hw)
    have hP : O.parent w = a := congrArg Prod.snd hw
    rw [hwRoot, b.property] at hP
    exact (haRoot hP.symm).elim
  · have hwA : w.val = a := congrArg Prod.fst hw
    have hwB : O.parent w = b.val.val := congrArg Prod.snd hw
    have hParent : O.parent w ≠ g := by rw [hwB]; exact b.val.property
    have hBranch : O.branchOf w = b := by
      rw [← O.branchOf_parent w hParent]
      have heq : (⟨O.parent w, hParent⟩ : {v : V // v ≠ g}) = b.val := Subtype.ext hwB
      rw [heq, O.branchOf_child]
    refine ⟨⟨O.branchRoot b, ⟨w, hBranch⟩, ?_⟩⟩
    intro hEq
    have heq : b.val.val = w.val := congrArg (fun v : O.BranchVertex b => v.val.val) hEq
    exact ha.ne (heq.trans hwA)

/-- The three-branch construction on a finite tree whose root has no leaf neighbours. -/
theorem rootedInteger_of_many_nontrivial_branches {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g : V} (O : RootedOrientation G g) (hCount : 3 ≤ Nat.card O.Branch)
    (hNonleaf : ∀ v, G.Adj v g → ¬ IsLeafAt G v g) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∀ e ∈ G.edgeSet, edgeSum label e ≠ 0 := by
  classical
  let : Fintype O.Branch := Fintype.ofFinite _
  let k := Nat.card O.Branch - 1
  have hk : 3 ≤ k + 1 := by dsimp [k]; omega
  have hCard : Fintype.card O.Branch = k + 1 := by rw [← Nat.card_eq_fintype_card]; dsimp [k]; omega
  let branch : Fin (k + 1) ≃ O.Branch := (Fintype.equivFinOfCardEq hCard).symm
  have hSize (i : Fin (k + 1)) : 1 < Nat.card (O.BranchVertex (branch i)) := by
    let : Fintype (O.BranchVertex (branch i)) := Fintype.ofFinite _
    have ha : G.Adj (branch i).val.val g := by
      simpa [(branch i).property] using O.adjacent (branch i).val
    have hnt := branch_nontrivial_of_nonleaf hG O (branch i) (hNonleaf _ ha)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr hnt
  let n (i : Fin (k + 1)) := Nat.card (O.BranchVertex (branch i)) - 1
  have hn (i) : 0 < n i := by have hi := hSize i; dsimp [n]; omega
  have C (i) : O.IndexedBranch (branch i) (n i) := by
    let : Fintype (O.BranchVertex (branch i)) := Fintype.ofFinite _
    apply O.indexedBranch
    rw [← Nat.card_eq_fintype_card]
    have hi := hSize i
    dsimp [n]
    omega
  exact rootedInteger_of_indexed_many_branches hG O hk branch n hn C

/-- Three nontrivial branches suffice even when trivial branches are present. -/
theorem rootedInteger_of_many_nonleaf_neighbours {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (g : V)
    (hThree : 3 ≤ ({v | G.Adj v g ∧ ¬ IsLeafAt G v g} : Set V).ncard) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label ∧
      ∀ e ∈ G.edgeSet, edgeSum label e ≠ 0 := by
  classical
  let S := leafNeighbours G g
  have hg : g ∉ S := fun h => h.ne rfl
  let kept : Set V := Sᶜ
  let gOld : kept := ⟨g, hg⟩
  let oldGraph := G.induce kept
  have hOldTree : oldGraph.IsTree :=
    induce_compl_leaves_isTree hG S ⟨g, hg⟩ (fun v hv => hv.subsingleton_neighborSet)
  let O := RootedOrientation.ofTree hOldTree gOld
  have hNoOldLeaves (v : kept) (hAdj : oldGraph.Adj v gOld) : ¬ IsLeafAt oldGraph v gOld := by
    intro hLeafOld
    have hAdj' : G.Adj v.val g := hAdj
    have hLeaf : IsLeafAt G v.val g := by
      refine ⟨hAdj', ?_⟩
      intro w hw
      have hw' : w ∉ S := by
        intro hws
        exact hAdj'.ne (hws.2 _ hw.symm)
      exact congrArg Subtype.val (hLeafOld.2 ⟨w, hw'⟩ hw)
    exact v.property hLeaf
  let neighbours := {v : V // G.Adj v g ∧ v ∉ S}
  let asBranch (v : neighbours) : O.Branch := by
    have hv : (⟨v.val, v.property.2⟩ : kept) ≠ gOld := fun he => v.property.1.ne (congrArg Subtype.val he)
    let w : {x : kept // x ≠ gOld} := ⟨⟨v.val, v.property.2⟩, hv⟩
    exact ⟨w, O.parent_eq_root_of_adj w v.property.1⟩
  let fromBranch (b : O.Branch) : neighbours := by
    have ha := O.adjacent b.val
    rw [b.property] at ha
    exact ⟨b.val.val.val, ha, b.val.val.property⟩
  let equiv : neighbours ≃ O.Branch :=
    ⟨asBranch, fromBranch, fun _ => Subtype.ext rfl, fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩
  have hBranchCount : 3 ≤ Nat.card O.Branch := (Nat.card_congr equiv) ▸ hThree
  obtain ⟨old, hOldInj, hOldLabel, hOldNZ⟩ :=
    rootedInteger_of_many_nontrivial_branches hOldTree O hBranchCount hNoOldLeaves
  obtain ⟨label, hLabel, hAgree, hPos, _⟩ :=
    restoreIntegerLeavesAtRoot S gOld (fun _ hv => hv) old hOldLabel
  have hUniqueZero (v : V) (hv : label v = 0) : v = g := by
    by_cases hvS : v ∈ S
    · exact ((hPos ⟨v, hvS⟩).ne' hv).elim
    · have he : old ⟨v, hvS⟩ = old gOld := (hAgree ⟨v, hvS⟩).symm.trans (hv.trans hOldLabel.1.symm)
      exact congrArg Subtype.val (hOldInj he)
  refine ⟨label, ?_, hLabel, ?_⟩
  · intro u v he
    rcases hLabel.2.1 u v he with heq | hZero
    · exact heq
    · exact (hUniqueZero u hZero).trans (hUniqueZero v (he.symm.trans hZero)).symm
  · intro e
    refine e.inductionOn ?_
    intro u v hAdj
    have hAdj' : G.Adj u v := hAdj
    by_cases hu : u ∈ S
    · obtain rfl := hu.2 v hAdj'
      rw [edgeSum_mk, hLabel.1, add_zero]
      exact (hPos ⟨u, hu⟩).ne'
    · by_cases hv : v ∈ S
      · obtain rfl := hv.2 u hAdj'.symm
        rw [edgeSum_mk, hLabel.1, zero_add]
        exact (hPos ⟨v, hv⟩).ne'
      · rw [edgeSum_mk, hAgree ⟨u, hu⟩, hAgree ⟨v, hv⟩]
        exact hOldNZ s(⟨u, hu⟩, ⟨v, hv⟩) hAdj'

end Lax902677Proofs

end

/-! ## Rooted Reduction -/

section

/-!
Reduction of the rooted integer theorem to cores with exactly one or two
branches. Trivial branches are removed and restored using the checked
integer leaf extension.
-/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V}

def nontrivialBranchRoots (G : SimpleGraph V) (g : V) : Set V :=
  {v | G.Adj v g ∧ ¬ IsLeafAt G v g}

private theorem reachable_mem_of_closed {S : Set V}
    (hClosed : ∀ ⦃a b⦄, a ∈ S → G.Adj a b → b ∈ S) {a b : V}
    (h : G.Reachable a b) (ha : a ∈ S) : b ∈ S := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => exact ha
  | cons hAdj _ ih => exact ih (hClosed ha hAdj)

/-- A connected graph with no nontrivial branch at `g` consists of that star. -/
theorem all_leafAt_of_no_nontrivial_branch (hG : G.Connected) (g : V)
    (hNone : nontrivialBranchRoots G g = ∅) : ∀ v, v ≠ g → IsLeafAt G v g := by
  classical
  have hLeaf (v : V) (ha : G.Adj v g) : IsLeafAt G v g := by
    by_contra hNot
    have hv : v ∈ nontrivialBranchRoots G g := ⟨ha, hNot⟩
    rw [hNone] at hv
    exact hv
  let S : Set V := insert g (G.neighborSet g)
  have hClosed ⦃a b⦄ (ha : a ∈ S) (hAdj : G.Adj a b) : b ∈ S := by
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact Or.inr hAdj
    · have ha' : G.Adj g a := ha
      exact Or.inl ((hLeaf a ha'.symm).2 b hAdj)
  intro v hvg
  have hv : v ∈ S := reachable_mem_of_closed hClosed (hG g v) (Or.inl rfl)
  have hv' : G.Adj g v := (Set.mem_insert_iff.mp hv).resolve_left hvg
  exact hLeaf v hv'.symm

abbrev RootCoreVertices (G : SimpleGraph V) (g : V) : Type _ :=
  ↑((leafNeighbours G g)ᶜ : Set V)

def rootCore (G : SimpleGraph V) (g : V) : SimpleGraph (RootCoreVertices G g) :=
  G.induce (leafNeighbours G g)ᶜ

def coreRoot (G : SimpleGraph V) (g : V) : RootCoreVertices G g := ⟨g, fun hv => hv.ne rfl⟩

theorem rootCore_isTree (hG : G.IsTree) (g : V) : (rootCore G g).IsTree :=
  induce_compl_leaves_isTree hG (leafNeighbours G g) ⟨g, (coreRoot G g).property⟩
    (fun _ hv => hv.subsingleton_neighborSet)

theorem rootCore_has_no_trivial_branches (g : V) (v : RootCoreVertices G g)
    (hAdj : (rootCore G g).Adj v (coreRoot G g)) : ¬ IsLeafAt (rootCore G g) v (coreRoot G g) := by
  intro hv
  have hAdj' : G.Adj v.val g := hAdj
  apply v.property
  refine ⟨hAdj', ?_⟩
  intro w hw
  have hRemain : w ∉ leafNeighbours G g := by
    intro hLeaf
    exact hAdj'.ne (hLeaf.2 _ hw.symm)
  exact congrArg Subtype.val (hv.2 ⟨w, hRemain⟩ hw)

theorem rootCore_neighbour_count (g : V) :
    ((rootCore G g).neighborSet (coreRoot G g)).ncard = (nontrivialBranchRoots G g).ncard := by
  apply Nat.card_congr
  refine ⟨fun v => ⟨v.val.val, (show G.Adj g v.val.val from v.property).symm, v.val.property⟩,
    fun v => ⟨⟨v.val, v.property.2⟩, (show G.Adj v.val g from v.property.1).symm⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The rooted theorem with trivial branches already removed and a specified core degree. -/
def RootedCoreCompletion (degree : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ g,
    (∀ v, G.Adj v g → ¬ IsLeafAt G v g) → (G.neighborSet g).ncard = degree →
      ∃ label, IsRootedIntegerLabelling G g label

theorem rootedInteger_of_single_and_two_branch_cores (hOne : RootedCoreCompletion 1)
    (hTwo : RootedCoreCompletion 2) : RootedIntegerTheorem := by
  intro n G hG g
  classical
  let k := (nontrivialBranchRoots G g).ncard
  by_cases hMany : 3 ≤ k
  · obtain ⟨f, _, hf, _⟩ := rootedInteger_of_many_nonleaf_neighbours hG g hMany
    exact ⟨f, hf⟩
  · by_cases hZero : k = 0
    · have hNone : nontrivialBranchRoots G g = ∅ := (Set.ncard_eq_zero (s := nontrivialBranchRoots G g)).mp hZero
      exact rootedIntegerLabelling_star G g (all_leafAt_of_no_nontrivial_branch hG.connected g hNone)
    · have hCount := rootCore_neighbour_count (G := G) g
      have hCoreTree := rootCore_isTree hG g
      have hCoreNoLeaf := rootCore_has_no_trivial_branches (G := G) g
      have hCore : ∃ oldLabel, IsRootedIntegerLabelling (rootCore G g) (coreRoot G g) oldLabel := by
        by_cases h : k = 1
        · exact hOne _ _ hCoreTree _ hCoreNoLeaf (hCount.trans h)
        · have hk : k = 2 := by omega
          exact hTwo _ _ hCoreTree _ hCoreNoLeaf (hCount.trans hk)
      obtain ⟨oldLabel, hOld⟩ := hCore
      obtain ⟨label, hLabel, _⟩ := restoreIntegerLeavesAtRoot (leafNeighbours G g) (coreRoot G g)
        (fun _ hv => hv) oldLabel hOld
      exact ⟨label, hLabel⟩

end Lax902677Proofs

end
