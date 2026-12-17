import Lax902677Proofs.ParentSchedule
import Lax902677Proofs.RootedRowAssignment
import Lax902677Proofs.ShallowBranches

/-! ## Extreme Schedule -/

section

/-!
The alternating-extreme procedure with chronological parent indices, so that
its recovered colours can be matched to actual rooted-tree incidences.
-/

namespace Lax902677Proofs.ShallowBranches

open RootedChains

/-- Translate chronological parent indices into slots in the newest-first list. -/
def relativeSlots (seen : Nat) : List Nat → List Nat
  | [] => []
  | p :: rest => (seen - 1 - p) :: relativeSlots (seen + 1) rest

theorem relativeSlots_valid {parents : List Nat} {seen : Nat} (h : ValidParents seen parents) :
    ValidSlots seen (relativeSlots seen parents) := by
  induction parents generalizing seen with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨hp, hRest⟩ := h
    exact ⟨by omega, ih hRest⟩

@[simp] theorem relativeSlots_length (seen : Nat) (parents : List Nat) :
    (relativeSlots seen parents).length = parents.length := by
  induction parents generalizing seen with
  | nil => rfl
  | cons _ _ ih => simp [relativeSlots, ih]

@[simp] theorem extremeRun_rows_length (x y : Int) (seen : List Int) (slots : List Nat) :
    (extremeRun x y seen slots).rows.length = slots.length := by
  induction slots generalizing x y seen with
  | nil => rfl
  | cons _ _ ih => simp [extremeRun, ih]

@[simp] theorem extremeRun_colours_length (x y : Int) (seen : List Int) (slots : List Nat) :
    (extremeRun x y seen slots).colours.length = slots.length := by
  induction slots generalizing x y seen with
  | nil => rfl
  | cons _ _ ih => simp [extremeRun, ih]

/-- Colours of an extreme run equal the endpoint sums in chronological order. -/
theorem extremeRun_chronological_edges (x y : Int) (seen : List Int) {parents : List Nat}
    (h : ValidParents seen.length parents) :
    let run := extremeRun x y seen (relativeSlots seen.length parents)
    let final := seen.reverse ++ run.rows
    run.colours = run.rows.zipWith (· + ·) (parents.map fun i => final[i]?.getD 0) := by
  induction parents generalizing x y seen with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hp, hRest⟩ := h
    let parent := seen[seen.length - 1 - p]?.getD 0
    let s := extremeStep x y parent
    let tail := extremeRun s.high s.depth (s.row :: seen) (relativeSlots (seen.length + 1) rest)
    let final := seen.reverse ++ s.row :: tail.rows
    have hParent : final[p]?.getD 0 = parent := by
      unfold final parent
      rw [List.getElem?_append_left (by simpa using hp), List.getElem?_reverse hp]
    have hTail := ih s.high s.depth (s.row :: seen) (by simpa using hRest)
    change tail.colours = tail.rows.zipWith (· + ·)
      (rest.map fun i => ((s.row :: seen).reverse ++ tail.rows)[i]?.getD 0) at hTail
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hTail
    change s.colour :: tail.colours =
      (s.row :: tail.rows).zipWith (· + ·) ((p :: rest).map fun i => final[i]?.getD 0)
    simp only [List.map_cons, List.zipWith_cons_cons, hParent]
    have hStep : s.colour = s.row + parent := extreme_step_colour _ _ _
    rw [hStep, hTail]

@[simp] theorem negativeLeaves_length (parent depth : Int) (n : Nat) :
    (negativeLeaves parent depth n).length = n := by
  induction n generalizing depth with
  | zero => rfl
  | succ _ ih => simp [negativeLeaves, ih]

end Lax902677Proofs.ShallowBranches

end

/-! ## Remaining Graph Certificates -/

section

/-!
Graph certificates for the two exceptional constructions, both of which
assign zero to the leaf root and its neighbour.
-/

namespace Lax902677Proofs

open RootedOrientation RootedChains ShallowBranches

variable {V : Type*} {G : SimpleGraph V}

theorem IsRootedIntegerLabelling.changeRoot_of_zero {g p : V} {label : V → ℤ}
    (h : IsRootedIntegerLabelling G g label) (hNe : g ≠ p) (hp : label p = 0) :
    IsRootedIntegerLabelling G p label := by
  obtain ⟨_, hCollision, hZeros, hDistinct, hValues⟩ := h
  have hOnly (v : V) (hv : label v = 0) : v = g ∨ v = p := by
    by_cases he : v = g
    · exact Or.inl he
    · exact Or.inr (hZeros v p he (Ne.symm hNe) hv hp)
  refine ⟨hp, hCollision, ?_, hDistinct, hValues⟩
  intro u v hu hv hU hV
  exact ((hOnly u hU).resolve_right hu).trans ((hOnly v hV).resolve_right hv).symm

/-- Restore omitted leaves at the second zero in a rooted integer labelling. -/
theorem restoreIntegerLeavesAtSecondZero [Finite V] (S : Set V)
    (g p : (Sᶜ : Set V)) (hNe : g ≠ p) (hLeaves : ∀ v ∈ S, IsLeafAt G v p.val)
    (old : (Sᶜ : Set V) → ℤ) (hOld : IsRootedIntegerLabelling (G.induce Sᶜ) g old)
    (hZero : old p = 0) : ∃ label : V → ℤ, IsRootedIntegerLabelling G g.val label ∧ label p.val = 0 := by
  obtain ⟨label, hLabel, hAgree, _, _⟩ :=
    restoreIntegerLeavesAtRoot S p hLeaves old (hOld.changeRoot_of_zero hNe hZero)
  have hg : label g.val = 0 := (hAgree g).trans hOld.1
  have hNe' : p.val ≠ g.val := fun he => hNe (Subtype.ext he.symm)
  exact ⟨label, hLabel.changeRoot_of_zero hNe' hg, hLabel.1⟩

/-- If the colours permute the labels on vertices other than the leaf root,
zero may be used again at any vertex of the remaining graph. -/
theorem rootedInteger_of_belowLeaf_repeated_zero [Finite V] (hG : G.IsTree)
    {g p : V} (hLeaf : IsLeafAt G g p) (label : V → ℤ) (hRoot : label g = 0)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (vertices : List {x : V // x ≠ g}) (hVertices : ∀ v, v ∈ vertices)
    (order : List {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf})
    (hOrder : ∀ v, v ∈ order) (hNodup : (vertices.map (fun v => label v.val)).Nodup)
    (hPerm : (label p :: order.map (fun v => label v.val.val + label (O.parent v).val)).Perm
      (vertices.map (fun v => label v.val))) : IsRootedIntegerLabelling G g label := by
  let embed := (SimpleGraph.Embedding.induce (G := G) {v | v ≠ g}).toHom.mapEdgeSet
  let first : G.edgeSet := ⟨s(g, p), hLeaf.1⟩
  let edges := first :: order.map (fun v => embed (O.edgeFromChild v))
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    have hGo {a c : V} (he : G.Adj a c) : (⟨s(a, c), he⟩ : G.edgeSet) ∈ edges := by
      by_cases ha : a = g
      · subst a
        obtain rfl := hLeaf.2 _ he
        exact List.mem_cons_self
      by_cases hc : c = g
      · subst c
        obtain rfl := hLeaf.2 _ he.symm
        exact List.mem_cons.mpr (Or.inl (Subtype.ext Sym2.eq_swap))
      let oldEdge : (belowLeaf G g).edgeSet := ⟨s(⟨a, ha⟩, ⟨c, hc⟩), he⟩
      obtain ⟨v, hv, _⟩ := O.edge_is_parent_edge (belowLeaf_isTree hG hLeaf) oldEdge
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hOrder v, by rw [hv]; rfl⟩)
    rcases e with ⟨e, he⟩
    revert he
    exact e.inductionOn (fun a c he => hGo he)
  have hColours : edges.map (fun e => edgeSum label e.val) =
      label p :: order.map (fun v => label v.val.val + label (O.parent v).val) := by
    have hFirst : edgeSum label first.val = label p := by
      change label g + label p = label p
      rw [hRoot, zero_add]
    simp only [edges, List.map_cons, hFirst, List.map_map]
    rfl
  have hEdgesPerm : (edges.map (fun e => edgeSum label e.val)).Perm (vertices.map (fun v => label v.val)) :=
    hColours.symm ▸ hPerm
  have hEdgeNodup := hEdgesPerm.nodup_iff.mpr hNodup
  have hLabelInj : Function.Injective (fun v : {x : V // x ≠ g} => label v.val) := by
    intro u v he
    exact List.inj_on_of_nodup_map hNodup (hVertices u) (hVertices v) he
  refine ⟨hRoot, ?_, ?_, ?_, ?_⟩
  · intro u v h
    by_cases hu : u = g
    · exact Or.inr (hu ▸ hRoot)
    · by_cases hv : v = g
      · exact Or.inr (h.trans (hv ▸ hRoot))
      · exact Or.inl (congrArg Subtype.val (hLabelInj (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) h))
  · intro u v hu hv h₁ h₂
    exact congrArg Subtype.val (hLabelInj (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (h₁.trans h₂.symm))
  · intro e he f hf h
    exact congrArg Subtype.val (List.inj_on_of_nodup_map hEdgeNodup (hEdges ⟨e, he⟩) (hEdges ⟨f, hf⟩) h)
  · intro e he
    have hm := hEdgesPerm.mem_iff.mp (List.mem_map_of_mem (f := fun e : G.edgeSet => edgeSum label e.val)
      (hEdges ⟨e, he⟩))
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hm
    exact ⟨v.val, hv⟩

theorem rootedInteger_of_belowLeaf_double_zero [Finite V] (hG : G.IsTree)
    {g p : V} (hLeaf : IsLeafAt G g p) (label : V → ℤ) (hRoot : label g = 0) (hp : label p = 0)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (vertices : List {x : V // x ≠ g}) (hVertices : ∀ v, v ∈ vertices)
    (order : List {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf})
    (hOrder : ∀ v, v ∈ order) (hNodup : (vertices.map (fun v => label v.val)).Nodup)
    (hPerm : (0 :: order.map (fun v => label v.val.val + label (O.parent v).val)).Perm
      (vertices.map (fun v => label v.val))) : IsRootedIntegerLabelling G g label :=
  rootedInteger_of_belowLeaf_repeated_zero hG hLeaf label hRoot O vertices hVertices order hOrder hNodup
    (by simpa only [hp] using hPerm)

namespace RootedOrientation

variable {W : Type*} {H : SimpleGraph W} {root : W}

/-- A graph list with some initially labelled vertices and an actual earlier
parent for every vertex in its remaining list. -/
structure OrderedForest (O : RootedOrientation H root)
    (seeds order : List {v : W // v ≠ root}) where
  parentIndex : Fin order.length → ℕ
  earlier : ∀ i, parentIndex i < seeds.length + i.val
  parentActual : ∀ i,
    O.parent order[i.val] = ((seeds ++ order)[parentIndex i]'(by
      have h := earlier i
      rw [List.length_append]
      exact Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.le_of_lt i.isLt) _))).val

namespace OrderedForest

variable {O : RootedOrientation H root} {seeds order : List {v : W // v ≠ root}}

def parents (F : O.OrderedForest seeds order) : List ℕ :=
  List.ofFn F.parentIndex

theorem parents_valid (F : O.OrderedForest seeds order) : ValidParents seeds.length F.parents :=
  validParents_ofFn _ _ F.earlier

def slots (F : O.OrderedForest seeds order) : List ℕ :=
  relativeSlots seeds.length F.parents

theorem slots_valid (F : O.OrderedForest seeds order) : ValidSlots seeds.length F.slots :=
  relativeSlots_valid F.parents_valid

@[simp] theorem slots_length (F : O.OrderedForest seeds order) : F.slots.length = order.length := by
  simp [slots, parents]

theorem edge_colours (F : O.OrderedForest seeds order) (label : W → ℤ) (x y : ℤ) (seen : List ℤ)
    (hSeeds : seeds.map (label ∘ Subtype.val) = seen.reverse)
    (hRows : order.map (label ∘ Subtype.val) = (extremeRun x y seen F.slots).rows) :
    order.map (fun v => label v.val + label (O.parent v)) =
      (extremeRun x y seen F.slots).colours := by
  have hN : seen.length = seeds.length := by
    simpa only [List.length_map, List.length_reverse] using congrArg List.length hSeeds.symm
  have h := extremeRun_chronological_edges x y seen (hN.symm ▸ F.parents_valid)
  change _ = (extremeRun x y seen F.slots).colours
  rw [show (extremeRun x y seen F.slots).colours =
    (extremeRun x y seen F.slots).rows.zipWith (· + ·)
      (F.parents.map (fun j => (seen.reverse ++ (extremeRun x y seen F.slots).rows)[j]?.getD 0)) by
    simpa only [slots, hN] using h]
  rw [← hRows, ← hSeeds, ← List.map_append]
  apply List.ext_getElem
  · simp [parents]
  · intro i hLeft hRight
    have hi : i < order.length := by simpa using hLeft
    let j : Fin order.length := ⟨i, hi⟩
    have hp : F.parentIndex j < (seeds ++ order).length := by
      have hh := F.earlier j
      simp only [List.length_append]
      omega
    have hParent := F.parentActual j
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
      List.getElem?_zipWith]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, parents,
      List.getElem?_ofFn, hi, dif_pos, Option.some.injEq, Function.comp_def]
    rw [List.getElem?_eq_getElem (show F.parentIndex ⟨i, hi⟩ < (seeds ++ order).length from hp)]
    exact congrArg (fun p => label order[i].val + label p) hParent

end OrderedForest

end RootedOrientation

theorem rowLabel_map_of_rows [BEq V] [LawfulBEq V] {rows localRows : List (V × ℤ)}
    (hKeys : (rows.map Prod.fst).Nodup) (hRows : ∀ r ∈ localRows, r ∈ rows) :
    (localRows.map Prod.fst).map (rowLabel rows) = localRows.map Prod.snd := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  exact rowLabel_of_mem hKeys (hRows r hr)

theorem colours_eq_zip_labels {A : Type} (add : A → A → A) (x : A) (shifts : List A) :
    colours add x shifts = (labels add x shifts).zipWith add shifts := by
  induction shifts generalizing x with
  | nil => rfl
  | cons a as ih => simp only [colours, labels, List.zipWith_cons_cons, ih]

theorem map_endpoint_sums {X : Type*} {A : Type*} (xs : List X)
    (add : A → A → A) (value parent : X → A) :
    xs.map (fun w => add (value w) (parent w)) = (xs.map value).zipWith add (xs.map parent) := by
  induction xs with
  | nil => rfl
  | cons u us ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

namespace RootedOrientation.OrderedForest

variable {W : Type*} {H : SimpleGraph W} {root : W}
  {O : RootedOrientation H root} {seeds order : List {v : W // v ≠ root}}

theorem parent_values {A : Type*} (F : O.OrderedForest seeds order) (value : W → A) (fallback : A) :
    order.map (value ∘ O.parent) =
      F.parents.map (fun i => ((seeds ++ order).map (value ∘ Subtype.val))[i]?.getD fallback) := by
  apply List.ext_getElem
  · simp [parents]
  · intro i hLeft hRight
    have hi : i < order.length := by simpa using hLeft
    let j : Fin order.length := ⟨i, hi⟩
    have hp : F.parentIndex j < (seeds ++ order).length := by
      have hh := F.earlier j
      have hj := j.isLt
      rw [List.length_append]
      omega
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, parents,
      List.getElem?_ofFn, hi, dif_pos, Option.some.injEq, Function.comp_def]
    rw [List.getElem?_eq_getElem (show F.parentIndex ⟨i, hi⟩ < (seeds ++ order).length from hp)]
    exact congrArg value (F.parentActual j)

theorem mapped_edge_colours {A : Type*} (F : O.OrderedForest seeds order)
    (value : W → A) (add : A → A → A) (evaluate : ℤ → A)
    (hAdd : ∀ u v, evaluate (u + v) = add (evaluate u) (evaluate v)) (x y : ℤ) (seen : List ℤ)
    (hSeeds : seeds.map (value ∘ Subtype.val) = seen.reverse.map evaluate)
    (hRows : order.map (value ∘ Subtype.val) = (extremeRun x y seen F.slots).rows.map evaluate) :
    order.map (fun v => add (value v.val) (value (O.parent v))) =
      (extremeRun x y seen F.slots).colours.map evaluate := by
  have hN : seen.length = seeds.length := by
    simpa only [List.length_map, List.length_reverse] using congrArg List.length hSeeds.symm
  have h := extremeRun_chronological_edges x y seen (hN.symm ▸ F.parents_valid)
  let run := extremeRun x y seen F.slots
  have hRun : run.colours = run.rows.zipWith (· + ·)
      (F.parents.map (fun j => (seen.reverse ++ run.rows)[j]?.getD 0)) := by
    simpa only [run, slots, hN] using h
  change _ = run.colours.map evaluate
  rw [map_endpoint_sums]
  change List.zipWith add (order.map (value ∘ Subtype.val)) (order.map (value ∘ O.parent)) = _
  rw [F.parent_values value (evaluate 0), hRows, hRun, List.map_append, hSeeds, hRows,
    ← List.map_append, List.map_zipWith, List.zipWith_map]
  simp only [List.getElem?_map, Option.getD_map, hAdd]
  rw [List.zipWith_map_right]

theorem two_seed_slots {d c x y : {v : W // v ≠ root}} {rest : List {v : W // v ≠ root}}
    (F : O.OrderedForest [d, c] (x :: y :: rest))
    (hdc : d ≠ c) (hdx : d ≠ x) (hx : O.parent x = c.val) (hy : O.parent y = d.val) :
    ∃ tail : List ℕ, F.slots = 0 :: 2 :: tail := by
  let i : Fin (x :: y :: rest).length := ⟨0, by simp⟩
  let j : Fin (x :: y :: rest).length := ⟨1, by simp⟩
  have hI : F.parentIndex i = 1 := by
    have hLt := F.earlier i
    change F.parentIndex i < 2 at hLt
    have hEdge := F.parentActual i
    have h : F.parentIndex i = 0 ∨ F.parentIndex i = 1 := by
      omega
    rcases h with h | h
    · have hi0 : F.parentIndex 0 = 0 := by simpa [i] using h
      have he : O.parent x = d.val := by simpa [i, hi0] using hEdge
      exact (hdc (Subtype.ext (he.symm.trans hx))).elim
    · exact h
  have hJ : F.parentIndex j = 0 := by
    have hLt := F.earlier j
    change F.parentIndex j < 3 at hLt
    have hEdge := F.parentActual j
    have h : F.parentIndex j = 0 ∨ F.parentIndex j = 1 ∨ F.parentIndex j = 2 := by
      omega
    rcases h with h | h | h
    · exact h
    · have hj1 : F.parentIndex 1 = 1 := by simpa [j] using h
      have he : O.parent y = c.val := by simpa [j, hj1] using hEdge
      exact (hdc (Subtype.ext (hy.symm.trans he))).elim
    · have hj2 : F.parentIndex 1 = 2 := by simpa [j] using h
      have he : O.parent y = x.val := by simpa [j, hj2] using hEdge
      exact (hdx (Subtype.ext (hy.symm.trans he))).elim
  have hParents : ∃ tail : List ℕ, F.parents = 1 :: 0 :: tail := by
    refine ⟨List.ofFn (fun k : Fin rest.length => F.parentIndex k.succ.succ), ?_⟩
    rw [parents, List.ofFn_succ, List.ofFn_succ]
    change F.parentIndex i :: F.parentIndex j :: _ = _
    rw [hI, hJ]
  obtain ⟨tail, hTail⟩ := hParents
  refine ⟨relativeSlots 4 tail, ?_⟩
  simp [slots, hTail, relativeSlots]

end RootedOrientation.OrderedForest

end Lax902677Proofs

end
