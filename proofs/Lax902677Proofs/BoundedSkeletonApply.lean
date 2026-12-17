import Lax902677Proofs.BoundedSkeletonResidues
import Lax902677Proofs.IntegerRayRouting
import Lax902677Proofs.Main
import Lax902677Proofs.TreeCounts

/-! ## Integer Routing Graph -/

section

/-!
Assign the ray arrows to distinct leaves of the two chosen hubs, and account
for the labels and colours of the resulting induced graph.
-/

namespace Lax902677Proofs.IntegerRayRouting

variable {A B lo cap : ℤ} {S T : Finset ℤ} {excluded : Set ℤ}

def Routing.rowSet (R : Routing A B S T lo cap excluded) : Set ℤ :=
  {r | r ∈ R.arrows.map Prod.fst}

def Routing.colourSet (R : Routing A B S T lo cap excluded) : Set ℤ :=
  {r | r ∈ R.arrows.map Prod.snd}

theorem account (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B)
    (rows colours : Set ℤ) (z : ℤ)
    (hS : (S : Set ℤ) = colours \ rows) (hT : (T : Set ℤ) = (rows \ colours) \ {z})
    (hExc : rows ∪ colours ⊆ excluded) (hZ : z ∈ rows \ colours) :
    Disjoint rows R.rowSet ∧ Disjoint colours R.colourSet ∧
      ∀ x, x ∈ rows ∪ R.rowSet ↔ x = z ∨ x ∈ colours ∪ R.colourSet := by
  classical
  have hRow (x : ℤ) (hx : x ∈ R.rowSet) (h : x ∈ rows) : False := by
    have hs : x ∈ (S : Set ℤ) :=
      R.forbidden_row_is_start hA hB hx (hExc (Or.inl h))
    rw [hS] at hs
    exact hs.2 h
  have hColour (x : ℤ) (hx : x ∈ R.colourSet) (h : x ∈ colours) : False := by
    have ht : x ∈ (T : Set ℤ) :=
      R.forbidden_column_is_finish hA hB hx (hExc (Or.inr h))
    rw [hT] at ht
    exact ht.1.2 h
  have hBalance (x : ℤ) :
      (x ∈ (T : Set ℤ) ∨ x ∈ R.rowSet) ↔ (x ∈ (S : Set ℤ) ∨ x ∈ R.colourSet) := by
    simpa only [Routing.rowSet, Routing.colourSet, Set.mem_ofPred_eq, List.mem_append, Finset.mem_toList,
      Finset.mem_coe] using
      (R.arrows_balance.mem_iff (a := x))
  refine ⟨Set.disjoint_left.mpr (fun x hx hy => hRow x hy hx),
    Set.disjoint_left.mpr (fun x hx hy => hColour x hy hx), ?_⟩
  intro x
  constructor
  · rintro (hx | hx)
    · by_cases he : x = z
      · exact Or.inl he
      · by_cases hc : x ∈ colours
        · exact Or.inr (Or.inl hc)
        · have ht : x ∈ (T : Set ℤ) := by rw [hT]; exact ⟨⟨hx, hc⟩, he⟩
          rcases (hBalance x).mp (Or.inl ht) with hs | hc
          · exact Or.inr (Or.inl ((hS ▸ hs).1))
          · exact Or.inr (Or.inr hc)
    · rcases (hBalance x).mp (Or.inr hx) with hs | hc
      · exact Or.inr (Or.inl ((hS ▸ hs).1))
      · exact Or.inr (Or.inr hc)
  · rintro (rfl | hc | hc)
    · exact Or.inl hZ.1
    · by_cases hr : x ∈ rows
      · exact Or.inl hr
      · have hs : x ∈ (S : Set ℤ) := by rw [hS]; exact ⟨hc, hr⟩
        rcases (hBalance x).mpr (Or.inl hs) with ht | hr'
        · exact Or.inl ((hT ▸ ht).1.1)
        · exact Or.inr hr'
    · rcases (hBalance x).mpr (Or.inr hc) with ht | hr'
      · exact Or.inl ((hT ▸ ht).1.1)
      · exact Or.inr hr'

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Select a different leaf for every arrow, using the appropriate hub. -/
theorem exists_routing_leaf_assignment [Finite V] (R : Routing A B S T lo cap excluded)
    (hA : 0 < A) (hB : 0 < B) (hHubNe : u ≠ v)
    (leavesU leavesV : Finset V)
    (hU : ∀ w ∈ leavesU, IsLeafAt G w u) (hV : ∀ w ∈ leavesV, IsLeafAt G w v)
    (hCountU : (cap + 1 - lo).toNat ≤ leavesU.card)
    (hCountV : (cap + 1 - lo).toNat ≤ leavesV.card) :
    ∃ chosen : Fin R.arrows.length ↪ V,
      ∀ i, (IsLeafAt G (chosen i) u ∧ (R.arrows.get i).2 = (R.arrows.get i).1 - A ∧ chosen i ∈ leavesU) ∨
        (IsLeafAt G (chosen i) v ∧ (R.arrows.get i).2 = (R.arrows.get i).1 + B ∧ chosen i ∈ leavesV) := by
  classical
  let Positive := {i : Fin R.arrows.length // (R.arrows.get i).2 = (R.arrows.get i).1 + B}
  let Negative := {i : Fin R.arrows.length // (R.arrows.get i).2 ≠ (R.arrows.get i).1 + B}
  have hP : Fintype.card Positive ≤ leavesV.card := by
    have h := Fintype.card_le_of_embedding (Function.Embedding.subtype
      (fun i : Fin R.arrows.length => (R.arrows.get i).2 = (R.arrows.get i).1 + B))
    rw [Fintype.card_fin] at h
    exact h.trans ((R.arrows_length_le hA hB).trans hCountV)
  have hN : Fintype.card Negative ≤ leavesU.card := by
    have h := Fintype.card_le_of_embedding (Function.Embedding.subtype
      (fun i : Fin R.arrows.length => (R.arrows.get i).2 ≠ (R.arrows.get i).1 + B))
    rw [Fintype.card_fin] at h
    exact h.trans ((R.arrows_length_le hA hB).trans hCountU)
  obtain ⟨positive⟩ := Function.Embedding.nonempty_of_card_le
    (α := Positive) (β := {w : V // w ∈ leavesV}) (by simpa using hP)
  obtain ⟨negative⟩ := Function.Embedding.nonempty_of_card_le
    (α := Negative) (β := {w : V // w ∈ leavesU}) (by simpa using hN)
  let plusStep (i : Fin R.arrows.length) := (R.arrows.get i).2 = (R.arrows.get i).1 + B
  let choose (i : Fin R.arrows.length) : V :=
    if h : plusStep i then (positive ⟨i, h⟩).val else (negative ⟨i, h⟩).val
  have hDisjoint {w : V} (hu : w ∈ leavesU) (hv : w ∈ leavesV) : False :=
    hHubNe ((hU w hu).2 v (hV w hv).1).symm
  have hInj : Function.Injective choose := by
    intro i j h
    by_cases hi : plusStep i <;> by_cases hj : plusStep j
    · simp only [choose, dif_pos hi, dif_pos hj] at h
      exact congrArg Subtype.val (positive.injective (Subtype.ext h))
    · simp only [choose, dif_pos hi, dif_neg hj] at h
      exact (hDisjoint (negative ⟨j, hj⟩).property (h ▸ (positive ⟨i, hi⟩).property)).elim
    · simp only [choose, dif_neg hi, dif_pos hj] at h
      exact (hDisjoint (h ▸ (negative ⟨i, hi⟩).property) (positive ⟨j, hj⟩).property).elim
    · simp only [choose, dif_neg hi, dif_neg hj] at h
      exact congrArg Subtype.val (negative.injective (Subtype.ext h))
  refine ⟨⟨choose, hInj⟩, ?_⟩
  intro i
  by_cases hi : plusStep i
  · exact Or.inr (by simpa only [Function.Embedding.coeFn_mk, choose, dif_pos hi] using
      ⟨hV _ (positive ⟨i, hi⟩).property, hi, (positive ⟨i, hi⟩).property⟩)
  · have hShift := (R.arrows_moves (R.arrows.get i) (List.get_mem _ i)).resolve_left hi
    exact Or.inl (by simpa only [Function.Embedding.coeFn_mk, choose, dif_neg hi] using
      ⟨hU _ (negative ⟨i, hi⟩).property, hShift, (negative ⟨i, hi⟩).property⟩)

structure RoutedLabels (G : SimpleGraph V) (core : Set V) (old : core → ℤ) (missing : ℤ)
    (R : Routing A B S T lo cap excluded) (chosen : Fin R.arrows.length ↪ V) where
  label : (core ∪ Set.range chosen : Set V) → ℤ
  labels_injective : Function.Injective label
  colours_injective : HasDistinctEdgeSums (G.induce (core ∪ Set.range chosen)) label
  extends_core : ∀ w : core, label ⟨w.val, Or.inl w.property⟩ = old w
  selected_rows : ∀ i, label ⟨chosen i, Or.inr ⟨i, rfl⟩⟩ = (R.arrows.get i).1
  missing_colour : ∀ e : (G.induce (core ∪ Set.range chosen)).edgeSet, edgeSum label e.val ≠ missing
  labels_eq_colours_or_missing : ∀ x : ℤ, x ∈ Set.range label ↔
    x = missing ∨ ∃ e : (G.induce (core ∪ Set.range chosen)).edgeSet, edgeSum label e.val = x

set_option maxHeartbeats 800000 in
theorem routedLabels_of_selected_leaves (R : Routing A B S T lo cap excluded)
    (hA : 0 < A) (hB : 0 < B) (core : Set V) (u v : core)
    (old : core → ℤ) (z : ℤ)
    (hUValue : old u = -A) (hVValue : old v = B)
    (hOld : Function.Injective old) (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (hS : (S : Set ℤ) = (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) \ Set.range old)
    (hT : (T : Set ℤ) = (Set.range old \ (Set.range fun e : (G.induce core).edgeSet =>
      edgeSum old e.val)) \ {z})
    (hz : z ∈ Set.range old \ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val))
    (hExcluded : Set.range old ∪ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) ⊆ excluded)
    (chosen : Fin R.arrows.length ↪ V)
    (hChosen : ∀ i, chosen i ∉ core)
    (hChosenLeaf : ∀ i,
      (IsLeafAt G (chosen i) u.val ∧ (R.arrows.get i).2 = (R.arrows.get i).1 - A) ∨
      (IsLeafAt G (chosen i) v.val ∧ (R.arrows.get i).2 = (R.arrows.get i).1 + B)) :
    Nonempty (RoutedLabels G core old z R chosen) := by
  classical
  let X := Set.range old
  let E := Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val)
  obtain ⟨hRowsDisjoint, hColoursDisjoint, hAccount⟩ := account R hA hB X E z hS hT hExcluded hz
  let used : Set V := core ∪ Set.range chosen
  let get (i : Fin R.arrows.length) := R.arrows.get i
  let parent (i : Fin R.arrows.length) : core := if (get i).2 = (get i).1 + B then v else u
  have hLeaf (i : Fin R.arrows.length) :
      IsLeafAt G (chosen i) (parent i).val ∧ (get i).1 + old (parent i) = (get i).2 := by
    rcases hChosenLeaf i with ⟨hl, hShift⟩ | ⟨hl, hShift⟩
    · have hn : ¬ (get i).2 = (get i).1 + B := by
        change (get i).2 = (get i).1 - A at hShift
        omega
      have hPar : parent i = u := if_neg hn
      exact ⟨hPar.symm ▸ hl, by
        rw [hPar, hUValue]; change (get i).2 = (get i).1 - A at hShift; omega⟩
    · have h : (get i).2 = (get i).1 + B := hShift
      have hPar : parent i = v := if_pos h
      exact ⟨hPar.symm ▸ hl, by rw [hPar, hVValue, h]⟩
  let val (w : V) : ℤ := if hc : w ∈ core then old ⟨w, hc⟩
    else if hi : w ∈ Set.range chosen then (get hi.choose).1 else 0
  let label (w : used) := val w.val
  let incl (w : core) : used := ⟨w.val, Or.inl w.property⟩
  let newVertex (i : Fin R.arrows.length) : used := ⟨chosen i, Or.inr ⟨i, rfl⟩⟩
  have hOldValue (w : core) : label (incl w) = old w := by simp [label, incl, val, w.property]
  have hNewValue (i : Fin R.arrows.length) : label (newVertex i) = (get i).1 := by
    have hr : chosen i ∈ Set.range chosen := ⟨i, rfl⟩
    have he : hr.choose = i := chosen.injective hr.choose_spec
    change val (chosen i) = _
    unfold val
    rw [dif_neg (hChosen i), dif_pos hr, he]
  have hRows (i : Fin R.arrows.length) : (get i).1 ∈ R.rowSet :=
    List.mem_map.mpr ⟨get i, List.get_mem _ i, rfl⟩
  have hCols (i : Fin R.arrows.length) : (get i).2 ∈ R.colourSet :=
    List.mem_map.mpr ⟨get i, List.get_mem _ i, rfl⟩
  have hRowInj : Function.Injective (fun i : Fin R.arrows.length => (get i).1) := by
    intro i j he
    apply Fin.ext
    have hi : i.val < (R.arrows.map Prod.fst).length := by simp
    have hj : j.val < (R.arrows.map Prod.fst).length := by simp
    have hEq : (R.arrows.map Prod.fst)[i.val]'hi = (R.arrows.map Prod.fst)[j.val]'hj := by
      simpa only [List.getElem_map, get, List.get_eq_getElem] using he
    exact (R.arrows_rows_nodup hA hB).getElem_inj_iff.mp hEq
  have hColInj : Function.Injective (fun i : Fin R.arrows.length => (get i).2) := by
    intro i j he
    apply Fin.ext
    have hi : i.val < (R.arrows.map Prod.snd).length := by simp
    have hj : j.val < (R.arrows.map Prod.snd).length := by simp
    have hEq : (R.arrows.map Prod.snd)[i.val]'hi = (R.arrows.map Prod.snd)[j.val]'hj := by
      simpa only [List.getElem_map, get, List.get_eq_getElem] using he
    exact (R.arrows_columns_nodup hA hB).getElem_inj_iff.mp hEq
  have every_vertex (w : used) : (∃ a : core, incl a = w) ∨ ∃ i, newVertex i = w := by
    rcases w.property with h | ⟨i, h⟩
    · exact Or.inl ⟨⟨w.val, h⟩, rfl⟩
    · exact Or.inr ⟨i, Subtype.ext h⟩
  have hInj : Function.Injective label := by
    intro a b h
    rcases every_vertex a with ⟨u, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases every_vertex b with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · rw [hOldValue, hOldValue] at h
      exact congrArg incl (hOld h)
    · rw [hOldValue, hNewValue] at h
      exact (Set.disjoint_left.mp hRowsDisjoint ⟨u, h⟩ (hRows j)).elim
    · rw [hNewValue, hOldValue] at h
      exact (Set.disjoint_left.mp hRowsDisjoint ⟨v, h.symm⟩ (hRows i)).elim
    · rw [hNewValue, hNewValue] at h
      exact congrArg newVertex (hRowInj h)
  let leafEdge (i : Fin R.arrows.length) : (G.induce used).edgeSet :=
    ⟨s(newVertex i, incl (parent i)), (hLeaf i).1.1⟩
  have leafEdge_colour (i : Fin R.arrows.length) : edgeSum label (leafEdge i).val = (get i).2 := by
    change label (newVertex i) + label (incl (parent i)) = (get i).2
    rw [hNewValue, hOldValue]
    exact (hLeaf i).2
  let coreEdge (e : (G.induce core).edgeSet) : (G.induce used).edgeSet :=
    ⟨e.val.map incl, by
      rcases e with ⟨e, he⟩
      revert he
      exact e.inductionOn (fun _ _ he => he)⟩
  have coreEdge_colour (e : (G.induce core).edgeSet) :
      edgeSum label (coreEdge e).val = edgeSum old e.val := by
    change edgeSum label (e.val.map incl) = _
    rw [← edgeSum_comp]
    have he : label ∘ incl = old := funext hOldValue
    rw [he]
  have all_edges (e : (G.induce used).edgeSet) :
      (∃ e' : (G.induce core).edgeSet, coreEdge e' = e) ∨ ∃ i, leafEdge i = e := by
    have hStep (a b : used) (h : G.Adj a.val b.val) :
        (∃ e' : (G.induce core).edgeSet, coreEdge e' = ⟨s(a, b), h⟩) ∨
          ∃ i, leafEdge i = ⟨s(a, b), h⟩ := by
      rcases every_vertex a with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · rcases every_vertex b with ⟨y, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inl ⟨⟨s(x, y), h⟩, rfl⟩
        · have hEq : incl x = incl (parent i) := Subtype.ext ((hLeaf i).1.2 x.val h.symm)
          refine Or.inr ⟨i, Subtype.ext ?_⟩
          change s(newVertex i, incl (parent i)) = s(incl x, newVertex i)
          rw [hEq, Sym2.eq_swap]
      · have hEq : b = incl (parent i) := Subtype.ext ((hLeaf i).1.2 b.val h)
        refine Or.inr ⟨i, Subtype.ext ?_⟩
        change s(newVertex i, incl (parent i)) = s(newVertex i, b)
        rw [hEq]
    rcases e with ⟨e, he⟩
    revert he
    exact e.inductionOn hStep
  have hEdgeInj : HasDistinctEdgeSums (G.induce used) label := by
    intro e he d hd hSame
    rcases all_edges ⟨e, he⟩ with ⟨e', he'⟩ | ⟨i, hi⟩ <;>
      rcases all_edges ⟨d, hd⟩ with ⟨d', hd'⟩ | ⟨j, hj⟩
    · have heEq : (coreEdge e').val = e := congrArg Subtype.val he'
      have hdEq : (coreEdge d').val = d := congrArg Subtype.val hd'
      rw [← heEq, ← hdEq, coreEdge_colour, coreEdge_colour] at hSame
      exact heEq.symm.trans ((congrArg (Sym2.map incl) (hOldColours e'.property d'.property hSame)).trans hdEq)
    · have heEq : (coreEdge e').val = e := congrArg Subtype.val he'
      have hdEq : (leafEdge j).val = d := congrArg Subtype.val hj
      rw [← heEq, ← hdEq, coreEdge_colour, leafEdge_colour] at hSame
      exact (Set.disjoint_left.mp hColoursDisjoint ⟨e', hSame⟩ (hCols j)).elim
    · have heEq : (leafEdge i).val = e := congrArg Subtype.val hi
      have hdEq : (coreEdge d').val = d := congrArg Subtype.val hd'
      rw [← heEq, ← hdEq, leafEdge_colour, coreEdge_colour] at hSame
      exact (Set.disjoint_left.mp hColoursDisjoint ⟨d', hSame.symm⟩ (hCols i)).elim
    · have heEq : (leafEdge i).val = e := congrArg Subtype.val hi
      have hdEq : (leafEdge j).val = d := congrArg Subtype.val hj
      rw [← heEq, ← hdEq, leafEdge_colour, leafEdge_colour] at hSame
      exact heEq.symm.trans ((congrArg (fun k => (leafEdge k).val) (hColInj hSame)).trans hdEq)
  have hLabelRange (x : ℤ) : x ∈ Set.range label ↔ x ∈ X ∪ R.rowSet := by
    constructor
    · rintro ⟨w, hw⟩
      rcases every_vertex w with ⟨u, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨u, (hOldValue u).symm.trans hw⟩
      · exact Or.inr ((hNewValue i).symm.trans hw ▸ hRows i)
    · rintro (⟨w, hw⟩ | h)
      · exact ⟨incl w, (hOldValue w).trans hw⟩
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp h
        obtain ⟨i, hi, hr'⟩ := List.getElem_of_mem hr
        exact ⟨newVertex ⟨i, hi⟩, (hNewValue _).trans (congrArg Prod.fst hr' |>.trans he)⟩
  have hColourRange (x : ℤ) :
      (∃ e : (G.induce used).edgeSet, edgeSum label e.val = x) ↔ x ∈ E ∪ R.colourSet := by
    constructor
    · rintro ⟨e, he⟩
      rcases all_edges e with ⟨e', rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨e', (coreEdge_colour e').symm.trans he⟩
      · exact Or.inr ((leafEdge_colour i).symm.trans he ▸ hCols i)
    · rintro (⟨e, he⟩ | h)
      · exact ⟨coreEdge e, (coreEdge_colour e).trans he⟩
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp h
        obtain ⟨i, hi, hr'⟩ := List.getElem_of_mem hr
        exact ⟨leafEdge ⟨i, hi⟩, (leafEdge_colour _).trans (congrArg Prod.snd hr' |>.trans he)⟩
  have hZMissing (e : (G.induce used).edgeSet) : edgeSum label e.val ≠ z := by
    intro h
    have he := (hColourRange z).mp ⟨e, h⟩
    rcases he with hE | hC
    · exact hz.2 hE
    · have ht : z ∈ (T : Set ℤ) := R.forbidden_column_is_finish hA hB hC (hExcluded (Or.inl hz.1))
      rw [hT] at ht
      exact ht.2 rfl
  refine ⟨⟨label, hInj, hEdgeInj, hOldValue, hNewValue, hZMissing, ?_⟩⟩
  intro x
  rw [hLabelRange, hAccount, ← hColourRange]

theorem exists_routed_labels [Finite V] (R : Routing A B S T lo cap excluded)
    (hA : 0 < A) (hB : 0 < B) (core : Set V) (u v : core) (hHubNe : u.val ≠ v.val)
    (old : core → ℤ) (z : ℤ)
    (hUValue : old u = -A) (hVValue : old v = B)
    (hOld : Function.Injective old) (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (hS : (S : Set ℤ) = (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) \ Set.range old)
    (hT : (T : Set ℤ) = (Set.range old \ (Set.range fun e : (G.induce core).edgeSet =>
      edgeSum old e.val)) \ {z})
    (hz : z ∈ Set.range old \ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val))
    (hExcluded : Set.range old ∪ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) ⊆ excluded)
    (leavesU leavesV : Finset V)
    (hU : ∀ w ∈ leavesU, IsLeafAt G w u.val ∧ w ∉ core)
    (hV : ∀ w ∈ leavesV, IsLeafAt G w v.val ∧ w ∉ core)
    (hCountU : (cap + 1 - lo).toNat ≤ leavesU.card)
    (hCountV : (cap + 1 - lo).toNat ≤ leavesV.card) :
    ∃ chosen : Fin R.arrows.length ↪ V, (∀ i, chosen i ∈ leavesU ∨ chosen i ∈ leavesV) ∧
      Nonempty (RoutedLabels G core old z R chosen) := by
  classical
  obtain ⟨chosen, hAssign⟩ := exists_routing_leaf_assignment R hA hB hHubNe leavesU leavesV
    (fun w hw => (hU w hw).1) (fun w hw => (hV w hw).1) hCountU hCountV
  have hMem (i) : chosen i ∈ leavesU ∨ chosen i ∈ leavesV :=
    (hAssign i).elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  refine ⟨chosen, hMem, routedLabels_of_selected_leaves R hA hB core u v old z hUValue hVValue
    hOld hOldColours hS hT hz hExcluded chosen ?_ ?_⟩
  · intro i
    exact (hAssign i).elim (fun h => (hU _ h.2.2).2) (fun h => (hV _ h.2.2).2)
  · intro i
    exact (hAssign i).elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩)

namespace RoutedLabels

variable {core : Set V} {old : core → ℤ} {z : ℤ}
  {R : Routing A B S T lo cap excluded} {chosen : Fin R.arrows.length ↪ V}

theorem label_bounds (result : RoutedLabels G core old z R chosen)
    (hA : 0 < A) (hB : 0 < B) (lower upper : ℤ)
    (hLower : lower ≤ lo) (hUpper : cap ≤ upper) (hOld : ∀ w, old w ∈ Set.Icc lower upper)
    (w : (core ∪ Set.range chosen : Set V)) :
    result.label w ∈ Set.Icc lower upper := by
  rcases w.property with hw | ⟨i, hi⟩
  · have he : result.label w = old ⟨w.val, hw⟩ := result.extends_core ⟨w.val, hw⟩
    exact he.symm ▸ hOld _
  · have he : w = ⟨chosen i, Or.inr ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
    rw [he, result.selected_rows]
    have h := R.arrows_rows_bounds hA hB (List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ i))
    exact ⟨hLower.trans h.1, h.2.trans hUpper⟩

theorem selected_count {R : Routing A B S T lo cap excluded} (chosen : Fin R.arrows.length ↪ V) :
    Nat.card (Set.range chosen) = R.arrows.length := by
  rw [← Nat.card_congr (Equiv.ofInjective chosen chosen.injective), Nat.card_fin]

end RoutedLabels

end Lax902677Proofs.IntegerRayRouting

end

/-! ## Bounded Skeleton Routing -/

section

/-!
Extract the missing rows and columns of the bounded-routing skeleton tree,
and apply the disjoint integer ray construction.
-/

namespace Lax902677Proofs.BoundedSkeletonResidues

open Finset

def vertexEquiv (n : ℕ) : Vertex n ≃ Fin 3 ⊕ Fin n where
  toFun
    | .hub => .inl 0
    | .u => .inl 1
    | .v => .inl 2
    | .ordinary i => .inr i
  invFun
    | .inl i => if i = 0 then .hub else if i = 1 then .u else .v
    | .inr i => .ordinary i
  left_inv := by intro w; cases w <;> rfl
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · rfl

instance (n : ℕ) : Fintype (Vertex n) := Fintype.ofEquiv _ (vertexEquiv n).symm

variable {n : ℕ}

def rows (n : ℕ) : Finset ℤ := univ.image (Vertex.label n)

def edgeColour (G : SimpleGraph (Vertex n)) (e : G.edgeSet) : ℤ :=
  Lax902677Proofs.edgeSum (Vertex.label n) e.val

noncomputable def columns (G : SimpleGraph (Vertex n)) : Finset ℤ := by
  classical
  let : Fintype G.edgeSet := G.fintypeEdgeSet
  exact univ.image (edgeColour G)

theorem mem_rows (z : ℤ) : z ∈ rows n ↔ ∃ w : Vertex n, Vertex.label n w = z := by
  simp [rows]

theorem mem_columns (G : SimpleGraph (Vertex n)) (z : ℤ) :
    z ∈ columns G ↔ ∃ x y, G.Adj x y ∧ Vertex.label n x + Vertex.label n y = z := by
  classical
  unfold columns
  constructor
  · intro h
    obtain ⟨⟨e, hEdge⟩, hMem, he⟩ := Finset.mem_image.mp h
    clear hMem
    change Lax902677Proofs.edgeSum (Vertex.label n) e = z at he
    revert hEdge he
    refine e.inductionOn ?_
    intro x y hEdge he
    exact ⟨x, y, hEdge, he⟩
  · rintro ⟨x, y, hAdj, he⟩
    exact Finset.mem_image.mpr ⟨⟨s(x, y), hAdj⟩, Finset.mem_univ _, he⟩

private theorem hub_edge_unique {G : SimpleGraph (Vertex n)} {w x y : Vertex n} (hxy : G.Adj x y)
    (he : Vertex.label n w = Vertex.label n x + Vertex.label n y) :
    s(Vertex.hub, w) = s(x, y) := by
  by_cases hx : x = .hub
  · subst x
    have hw : w = y := labels_injective n (by simpa [Vertex.label] using he)
    subst w
    rfl
  · by_cases hy : y = .hub
    · subst y
      have hw : w = x := labels_injective n (by simpa [Vertex.label] using he)
      subst w
      exact Sym2.eq_swap
    · exact (off_hub_column_ne_row hx hy hxy.ne he.symm).elim

private theorem endpoint_colours_injective {G : SimpleGraph (Vertex n)} {x y a b : Vertex n}
    (hxy : G.Adj x y) (hab : G.Adj a b)
    (he : Vertex.label n x + Vertex.label n y = Vertex.label n a + Vertex.label n b) :
    s(x, y) = s(a, b) := by
  by_cases hx : x = .hub
  · subst x
    apply hub_edge_unique hab
    simpa only [Vertex.label, zero_add] using he
  · by_cases hy : y = .hub
    · subst y
      calc
        s(x, Vertex.hub) = s(Vertex.hub, x) := Sym2.eq_swap
        _ = s(a, b) := hub_edge_unique hab (by simpa only [Vertex.label, add_zero] using he)
    · by_cases ha : a = .hub
      · subst a
        exact (off_hub_column_ne_row hx hy hxy.ne (by simpa only [Vertex.label, zero_add] using he)).elim
      · by_cases hb : b = .hub
        · subst b
          exact (off_hub_column_ne_row hx hy hxy.ne (by simpa only [Vertex.label, add_zero] using he)).elim
        · have hp := off_hub_modB_distinguishes_edges hx hy hxy.ne ha hb hab.ne
            (congrArg (· % modB n) he)
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap

theorem edgeColour_injective (G : SimpleGraph (Vertex n)) : Function.Injective (edgeColour G) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ he
  apply Subtype.ext
  change Lax902677Proofs.edgeSum (Vertex.label n) a = Lax902677Proofs.edgeSum (Vertex.label n) b at he
  revert ha hb he
  refine a.inductionOn ?_
  intro x y hxy hb he
  revert hb he
  refine b.inductionOn ?_
  intro x' y' huv he
  exact endpoint_colours_injective hxy huv he

theorem row_mem_columns_iff (G : SimpleGraph (Vertex n)) (w : Vertex n) :
    Vertex.label n w ∈ columns G ↔ G.Adj .hub w := by
  rw [mem_columns]
  constructor
  · rintro ⟨x, y, hAdj, he⟩
    have he' := hub_edge_unique hAdj he.symm
    change s(Vertex.hub, w) ∈ G.edgeSet
    rw [he']
    exact hAdj
  · intro hAdj
    exact ⟨.hub, w, hAdj, zero_add _⟩

noncomputable def gap (G : SimpleGraph (Vertex n)) : ℤ := by
  classical
  exact if G.Adj .hub .u then 0 else -modA n

noncomputable def starts (G : SimpleGraph (Vertex n)) : Finset ℤ :=
  columns G \ rows n

noncomputable def targets (G : SimpleGraph (Vertex n)) : Finset ℤ :=
  (rows n \ columns G).erase (gap G)

noncomputable def occupied (G : SimpleGraph (Vertex n)) : Finset ℤ :=
  rows n ∪ columns G

theorem gap_mem (G : SimpleGraph (Vertex n)) : gap G ∈ rows n \ columns G := by
  classical
  by_cases hAdj : G.Adj .hub .u
  · rw [gap, if_pos hAdj]
    exact Finset.mem_sdiff.mpr ⟨(mem_rows _).mpr ⟨.hub, rfl⟩,
      fun he => ((row_mem_columns_iff G .hub).mp he).ne rfl⟩
  · rw [gap, if_neg hAdj]
    exact Finset.mem_sdiff.mpr ⟨(mem_rows _).mpr ⟨.u, rfl⟩,
      fun he => hAdj ((row_mem_columns_iff G .u).mp he)⟩

theorem u_label_not_target (G : SimpleGraph (Vertex n)) : Vertex.label n .u ∉ targets G := by
  classical
  intro h
  obtain ⟨hNe, hMem⟩ := Finset.mem_erase.mp h
  by_cases hAdj : G.Adj .hub .u
  · exact (Finset.mem_sdiff.mp hMem).2 ((row_mem_columns_iff G .u).mpr hAdj)
  · exact hNe (by simp [gap, hAdj, Vertex.label])

theorem rows_card (n : ℕ) : (rows n).card = Nat.card (Vertex n) := by
  rw [rows, Finset.card_image_of_injective _ (labels_injective n), Finset.card_univ,
    Nat.card_eq_fintype_card]

theorem columns_card (G : SimpleGraph (Vertex n)) : (columns G).card = Nat.card G.edgeSet := by
  classical
  let : Fintype G.edgeSet := G.fintypeEdgeSet
  change (Finset.univ.image (edgeColour G)).card = Nat.card G.edgeSet
  rw [Finset.card_image_of_injective _ (edgeColour_injective G), Finset.card_univ,
    Nat.card_eq_fintype_card]

theorem starts_targets_card {G : SimpleGraph (Vertex n)} (hTree : G.IsTree) :
    (starts G).card = (targets G).card := by
  classical
  have hRows := rows_card n
  have hCols := columns_card G
  have hTreeCount := (tree_edge_count hTree)
  change Nat.card G.edgeSet + 1 = Nat.card (Vertex n) at hTreeCount
  have h₁ := Finset.card_sdiff_add_card_inter (columns G) (rows n)
  have h₂ := Finset.card_sdiff_add_card_inter (rows n) (columns G)
  rw [Finset.inter_comm] at h₁
  have hTarget := Finset.card_erase_add_one (gap_mem G)
  change (columns G \ rows n).card = ((rows n \ columns G).erase (gap G)).card
  omega

theorem start_column {G : SimpleGraph (Vertex n)} {s : ℤ} (hs : s ∈ starts G) :
    ∃ x y, G.Adj x y ∧ x ≠ .hub ∧ y ≠ .hub ∧ Vertex.label n x + Vertex.label n y = s := by
  obtain ⟨hColumn, hNotRow⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨x, y, hAdj, he⟩ := (mem_columns G s).mp hColumn
  refine ⟨x, y, hAdj, ?_, ?_, he⟩
  · intro hx
    subst x
    exact hNotRow ((mem_rows s).mpr ⟨y, by simpa only [Vertex.label, zero_add] using he⟩)
  · intro hy
    subst y
    exact hNotRow ((mem_rows s).mpr ⟨x, by simpa only [Vertex.label, add_zero] using he⟩)

theorem target_row {G : SimpleGraph (Vertex n)} {t : ℤ} (ht : t ∈ targets G) :
    ∃ x, x ≠ .u ∧ Vertex.label n x = t := by
  have hRow := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ht)).1
  obtain ⟨x, hx⟩ := (mem_rows t).mp hRow
  refine ⟨x, ?_, hx⟩
  intro he
  subst x
  exact u_label_not_target G (hx.symm ▸ ht)

theorem starts_bounds (G : SimpleGraph (Vertex n)) :
    ∀ s ∈ starts G, 0 ≤ s ∧ s ≤ 8 * modA n := by
  intro s hs
  obtain ⟨x, y, hAdj, hx, hy, rfl⟩ := start_column hs
  exact off_hub_column_bounds hx hy hAdj.ne

theorem targets_bounds (G : SimpleGraph (Vertex n)) :
    ∀ t ∈ targets G, 0 ≤ t ∧ t ≤ 8 * modA n := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := target_row ht
  exact endpoint_row_bounds hx

theorem starts_modB_inj (G : SimpleGraph (Vertex n)) : Set.InjOn (· % modB n) (↑(starts G) : Set ℤ) := by
  intro s hs t ht h
  obtain ⟨x, y, hAdj, hx, hy, rfl⟩ := start_column hs
  obtain ⟨a, b, hAdj', ha, hb, rfl⟩ := start_column ht
  exact (off_hub_modB_distinguishes_edges hx hy hAdj.ne ha hb hAdj'.ne h).sum_eq (Vertex.label n)

theorem targets_modA_inj (G : SimpleGraph (Vertex n)) : Set.InjOn (· % modA n) (↑(targets G) : Set ℤ) := by
  intro s hs t ht h
  obtain ⟨x, hx, rfl⟩ := target_row hs
  obtain ⟨y, hy, rfl⟩ := target_row ht
  exact congrArg (Vertex.label n) (modA_rows_distinct_away_u hx hy h)

theorem occupied_below_start (G : SimpleGraph (Vertex n)) :
    ∀ s ∈ starts G, ∀ z ∈ occupied G, z % modB n = s % modB n → z ≤ s := by
  intro s hs z hz hResid
  obtain ⟨x, y, hAdj, hx, hy, hSum⟩ := start_column hs
  have hRow (w : Vertex n) (hw : Vertex.label n w = z) : z ≤ s := by
    have h := off_hub_modB_row_offset (row := w) hx hy hAdj.ne (by
      rw [hSum, hw]
      exact hResid.symm)
    rw [hSum, hw] at h
    have hPos := modB_pos n
    omega
  rcases Finset.mem_union.mp hz with hzRow | hzCol
  · obtain ⟨w, hw⟩ := (mem_rows z).mp hzRow
    exact hRow w hw
  · obtain ⟨a, b, hAdj', he⟩ := (mem_columns G z).mp hzCol
    by_cases ha : a = .hub
    · subst a
      exact hRow b (by simpa only [Vertex.label, zero_add] using he)
    · by_cases hb : b = .hub
      · subst b
        exact hRow a (by simpa only [Vertex.label, add_zero] using he)
      · have hp := off_hub_modB_distinguishes_edges ha hb hAdj'.ne hx hy hAdj.ne
          (by rwa [he, hSum])
        have hEq := hp.sum_eq (Vertex.label n)
        change Vertex.label n a + Vertex.label n b = Vertex.label n x + Vertex.label n y at hEq
        rw [he, hSum] at hEq
        exact hEq.le

theorem occupied_below_target (G : SimpleGraph (Vertex n)) :
    ∀ t ∈ targets G, ∀ z ∈ occupied G, z % modA n = t % modA n → z ≤ t := by
  intro t ht z hz hResid
  obtain ⟨x, hx, hTarget⟩ := target_row ht
  have hRow (w : Vertex n) (hw : Vertex.label n w = z) : z ≤ t := by
    by_cases hU : w = .u
    · subst w
      have hPos := modA_gt_one n
      have htNonneg := (endpoint_row_bounds hx).1
      change -modA n = z at hw
      omega
    · have he : w = x := modA_rows_distinct_away_u hU hx (by rwa [hw, hTarget])
      subst w
      exact (hw.symm.trans hTarget).le
  rcases Finset.mem_union.mp hz with hzRow | hzCol
  · obtain ⟨w, hw⟩ := (mem_rows z).mp hzRow
    exact hRow w hw
  · obtain ⟨a, b, hAdj, he⟩ := (mem_columns G z).mp hzCol
    by_cases ha : a = .hub
    · subst a
      exact hRow b (by simpa only [Vertex.label, zero_add] using he)
    · by_cases hb : b = .hub
      · subst b
        exact hRow a (by simpa only [Vertex.label, add_zero] using he)
      · have h := off_hub_modA_row_offset (row := x) ha hb hAdj.ne (by rwa [he, hTarget])
        rw [he, hTarget] at h
        have hPos := modA_gt_one n
        omega

/-- Route the imbalance of the skeleton inside the interval stated in the manuscript. -/
theorem routing_of_tree {G : SimpleGraph (Vertex n)} (hTree : G.IsTree) :
    Nonempty (IntegerRayRouting.Routing (modA n) (modB n) (starts G) (targets G) 0
      (8 * modA n + modA n * modB n) (occupied G)) :=
  IntegerRayRouting.bounded_disjoint_ray_pairing (lt_trans (by decide) (modA_gt_one n))
    (starts G) (targets G) (occupied G) (starts_targets_card hTree) (starts_bounds G) (targets_bounds G)
    (starts_modB_inj G) (targets_modA_inj G) (occupied_below_start G) (occupied_below_target G)

end Lax902677Proofs.BoundedSkeletonResidues

end

/-! ## Bounded Skeleton Apply -/

section

/-!
Transport the bounded skeleton labels and the routing sets to a relabelled graph.
-/

namespace Lax902677Proofs.BoundedSkeletonResidues

variable {W : Type*} {n : ℕ}

theorem rows_eq_range (e : W ≃ Vertex n) :
    (rows n : Set ℤ) = Set.range (Vertex.label n ∘ e) := by
  ext z
  rw [Finset.mem_coe, mem_rows, Set.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e.symm w, by simp⟩
  · rintro ⟨w, rfl⟩
    exact ⟨e w, rfl⟩

theorem columns_eq_edge_range (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (columns (G.map e) : Set ℤ) = Set.range (fun edge : G.edgeSet =>
      Lax902677Proofs.edgeSum (Vertex.label n ∘ e) edge.val) := by
  ext z
  rw [Finset.mem_coe, mem_columns, Set.mem_range]
  constructor
  · rintro ⟨x, y, hAdj, he⟩
    have hOldAdj : G.Adj (e.symm x) (e.symm y) :=
      (SimpleGraph.Iso.map e G).symm.map_adj_iff.mpr hAdj
    refine ⟨⟨s(e.symm x, e.symm y), hOldAdj⟩, ?_⟩
    simpa only [Lax902677Proofs.edgeSum_mk, Function.comp_def, Equiv.apply_symm_apply] using he
  · rintro ⟨⟨edge, hEdge⟩, he⟩
    change Lax902677Proofs.edgeSum (Vertex.label n ∘ e) edge = z at he
    revert hEdge he
    refine edge.inductionOn ?_
    intro x y hAdj hSum
    exact ⟨e x, e y, (SimpleGraph.Iso.map e G).map_adj_iff.mpr hAdj, hSum⟩

theorem coded_distinct_edge_sums (G : SimpleGraph W) (e : W ≃ Vertex n) :
    Lax902677Proofs.HasDistinctEdgeSums G (Vertex.label n ∘ e) := by
  apply (Lax902677Proofs.hasDistinctEdgeSums_iff G _).mpr
  intro x y u v hxy huv h
  let E₁ : (G.map e).edgeSet := ⟨s(e x, e y), (SimpleGraph.Iso.map e G).map_adj_iff.mpr hxy⟩
  let E₂ : (G.map e).edgeSet := ⟨s(e u, e v), (SimpleGraph.Iso.map e G).map_adj_iff.mpr huv⟩
  have he : E₁ = E₂ := edgeColour_injective _ h
  have hm := congrArg (fun a : (G.map e).edgeSet => Sym2.map e.symm a.val) he
  simpa only [E₁, E₂, Sym2.map_mk, Equiv.symm_apply_apply] using hm

theorem starts_eq_coded_diff (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (starts (G.map e) : Set ℤ) =
      (Set.range fun edge : G.edgeSet => Lax902677Proofs.edgeSum (Vertex.label n ∘ e) edge.val) \
        Set.range (Vertex.label n ∘ e) := by
  rw [starts, Finset.coe_sdiff, rows_eq_range e, columns_eq_edge_range G e]

theorem targets_eq_coded_diff (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (targets (G.map e) : Set ℤ) =
      (Set.range (Vertex.label n ∘ e) \
        (Set.range fun edge : G.edgeSet => Lax902677Proofs.edgeSum (Vertex.label n ∘ e) edge.val)) \
        {gap (G.map e)} := by
  rw [targets, Finset.coe_erase, Finset.coe_sdiff, rows_eq_range e, columns_eq_edge_range G e]

theorem occupied_eq_coded (G : SimpleGraph W) (e : W ≃ Vertex n) :
    (occupied (G.map e) : Set ℤ) =
      Set.range (Vertex.label n ∘ e) ∪
        (Set.range fun edge : G.edgeSet => Lax902677Proofs.edgeSum (Vertex.label n ∘ e) edge.val) := by
  rw [occupied, Finset.coe_union, rows_eq_range e, columns_eq_edge_range G e]

theorem gap_in_coded_diff (G : SimpleGraph W) (e : W ≃ Vertex n) :
    gap (G.map e) ∈ Set.range (Vertex.label n ∘ e) \
      (Set.range fun edge : G.edgeSet => Lax902677Proofs.edgeSum (Vertex.label n ∘ e) edge.val) := by
  rw [← rows_eq_range e, ← columns_eq_edge_range G e, ← Finset.coe_sdiff, Finset.mem_coe]
  exact gap_mem _

theorem routing_of_equiv {G : SimpleGraph W} (hTree : G.IsTree) (e : W ≃ Vertex n) :
    Nonempty (IntegerRayRouting.Routing (modA n) (modB n) (starts (G.map e)) (targets (G.map e)) 0
      (8 * modA n + modA n * modB n) (occupied (G.map e))) :=
  routing_of_tree ((SimpleGraph.Iso.map e G).isTree_iff.mp hTree)

theorem card_vertex (n : ℕ) : Nat.card (Vertex n) = n + 3 := by
  rw [Nat.card_eq_fintype_card]
  change ((Finset.univ : Finset (Fin 3 ⊕ Fin n)).map _).card = n + 3
  rw [Finset.card_map, Finset.card_univ]
  simp [Nat.add_comm]

/-- A finite skeleton can be coded so its three distinguished vertices
occupy their named positions. -/
theorem exists_vertex_coding [Finite W] (g u v : W)
    (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v) (hCard : Nat.card W = n + 3) :
    ∃ e : W ≃ Vertex n, e g = .hub ∧ e u = .u ∧ e v = .v := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have hCard' : Fintype.card W = Fintype.card (Vertex n) := by
    simpa only [Nat.card_eq_fintype_card] using hCard.trans (card_vertex n).symm
  let e := Fintype.equivOfCardEq hCard'
  let choice : Fin 3 → W := Fin.cases g (Fin.cases u (fun _ => v))
  let marked : Fin 3 → Vertex n := Fin.cases .hub (Fin.cases .u (fun _ => .v))
  have hChoice : Function.Injective choice := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; exact hgu he) | (exfalso; exact hgv he) |
        (exfalso; exact huv he) | (exfalso; exact hgu he.symm) |
        (exfalso; exact hgv he.symm) | (exfalso; exact huv he.symm)
  have hMarked : Function.Injective marked := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | cases he
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ choice) marked
    (e.injective.comp hChoice) hMarked
  exact ⟨e.trans σ, hσ 0, hσ 1, hσ 2⟩

/-- Realize the skeleton routes on actual leaves of the two auxiliary hubs. -/
theorem exists_routed_labels_of_equiv {V : Type*} [Finite V] (G : SimpleGraph V)
    (core : Set V) (hTree : (G.induce core).IsTree) (e : core ≃ Vertex n) (u v : core)
    (hu : e u = .u) (hv : e v = .v) (leavesU leavesV : Finset V)
    (hU : ∀ w ∈ leavesU, IsLeafAt G w u.val ∧ w ∉ core)
    (hV : ∀ w ∈ leavesV, IsLeafAt G w v.val ∧ w ∉ core)
    (hCountU : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesU.card)
    (hCountV : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesV.card) :
    let H := (G.induce core).map e
    let old := Vertex.label n ∘ e
    ∃ R : IntegerRayRouting.Routing (modA n) (modB n) (starts H) (targets H) 0
      (8 * modA n + modA n * modB n) (occupied H),
      ∃ chosen : Fin R.arrows.length ↪ V, (∀ i, chosen i ∈ leavesU ∨ chosen i ∈ leavesV) ∧
        Nonempty (IntegerRayRouting.RoutedLabels G core old (gap H) R chosen) := by
  have hPosA : 0 < modA n := lt_trans (by decide) (modA_gt_one n)
  have hPosB := modB_pos n
  have hNe : u.val ≠ v.val := by
    intro he
    have he' : e u = e v := congrArg e (Subtype.ext he)
    rw [hu, hv] at he'
    cases he'
  obtain ⟨R⟩ := routing_of_equiv hTree e
  have hUValue : (Vertex.label n ∘ e) u = -modA n := congrArg (Vertex.label n) hu
  have hVValue : (Vertex.label n ∘ e) v = modB n := congrArg (Vertex.label n) hv
  refine ⟨R, IntegerRayRouting.exists_routed_labels R hPosA hPosB core u v hNe
    (Vertex.label n ∘ e) _ hUValue hVValue ((labels_injective n).comp e.injective)
    (coded_distinct_edge_sums _ e) (starts_eq_coded_diff _ e) (targets_eq_coded_diff _ e)
    (gap_in_coded_diff _ e) ?_ leavesU leavesV hU hV ?_ ?_⟩
  · rw [← occupied_eq_coded (G.induce core) e]
  · simpa only [sub_zero] using hCountU
  · simpa only [sub_zero] using hCountV

end Lax902677Proofs.BoundedSkeletonResidues

end
