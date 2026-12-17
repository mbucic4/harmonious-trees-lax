import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel

/-! ## Walk Cycles -/

section

namespace Lax902677Proofs.WalkCycles

variable {E V : Type*}

/-- An edge list traces a walk from its initial vertex to its final vertex. -/
def Traces (source target : E → V) : List E → V → V → Prop
  | [], start, finish => start = finish
  | edge :: rest, start, finish => start = source edge ∧ Traces source target rest (target edge) finish

theorem tracesAppend (source target : E → V) (left right : List E) (start finish : V) :
    Traces source target (left ++ right) start finish ↔
      ∃ middle, Traces source target left start middle ∧ Traces source target right middle finish := by
  induction left generalizing start with
  | nil =>
    constructor
    · exact fun h => ⟨start, rfl, h⟩
    · rintro ⟨middle, h, ht⟩
      exact h ▸ ht
  | cons edge left ih =>
    change (start = source edge ∧ Traces source target (left ++ right) (target edge) finish) ↔
      ∃ middle, (start = source edge ∧ Traces source target left (target edge) middle) ∧
        Traces source target right middle finish
    rw [ih]
    constructor
    · rintro ⟨hs, middle, hl, hr⟩
      exact ⟨middle, ⟨hs, hl⟩, hr⟩
    · rintro ⟨middle, ⟨hs, hl⟩, hr⟩
      exact ⟨hs, middle, hl, hr⟩

private theorem repeatedSource (source : E → V) (walk : List E)
    (h : ¬(walk.map source).Nodup) :
    ∃ (front middle back : List E) (first second : E),
      walk = front ++ first :: middle ++ second :: back ∧ source first = source second := by
  classical
  induction walk with
  | nil => simp at h
  | cons edge rest ih =>
    by_cases hm : source edge ∈ rest.map source
    · obtain ⟨second, hs, hSource⟩ := List.mem_map.1 hm
      obtain ⟨middle, back, hr⟩ := List.append_of_mem hs
      exact ⟨[], middle, back, edge, second, by simp [hr], hSource.symm⟩
    · have hrest : ¬(rest.map source).Nodup := by simpa [hm] using h
      obtain ⟨front, middle, back, first, second, hr, hSource⟩ := ih hrest
      exact ⟨edge :: front, middle, back, first, second, by simp [hr], hSource⟩

/-- A closed directed walk partitions into simple closed walks, counting
each original edge occurrence once. The vertices of each cycle are the
sources of its edges, with no duplicated closing vertex in that list. -/
theorem decomposeClosedWalk (source target : E → V) (walk : List E) (start : V)
    (hClosed : Traces source target walk start start) :
    ∃ cycles : List (List E), cycles.flatten.Perm walk ∧
      ∀ cycle ∈ cycles, cycle ≠ [] ∧ (cycle.map source).Nodup ∧
        ∃ root, Traces source target cycle root root := by
  classical
  by_cases hEmpty : walk = []
  · subst walk
    exact ⟨[], .nil, by simp⟩
  by_cases hSimple : (walk.map source).Nodup
  · refine ⟨[walk], by simp, ?_⟩
    intro cycle hc
    obtain rfl : cycle = walk := by simpa using hc
    exact ⟨hEmpty, hSimple, start, hClosed⟩
  obtain ⟨front, middle, back, first, second, hWalk, hSource⟩ := repeatedSource source walk hSimple
  let inner := first :: middle
  let outer := front ++ second :: back
  have hWhole : walk = front ++ (inner ++ second :: back) := by
    simpa [inner] using hWalk
  have hSplit := (tracesAppend source target front (inner ++ second :: back) start start).1
    (hWhole ▸ hClosed)
  obtain ⟨entry, hFront, hRest⟩ := hSplit
  obtain ⟨exit, hInner, hBack⟩ :=
    (tracesAppend source target inner (second :: back) entry start).1 hRest
  have he : entry = exit := hInner.1.trans (hSource.trans hBack.1.symm)
  subst exit
  have hOuter : Traces source target outer start start :=
    (tracesAppend source target front (second :: back) start start).2 ⟨entry, hFront, hBack⟩
  have hInnerShort : inner.length < walk.length := by
    simp [hWhole, inner]
    omega
  have hOuterShort : outer.length < walk.length := by
    simp [hWhole, inner, outer]
    omega
  obtain ⟨innerCycles, hInnerPerm, hInnerCycles⟩ := decomposeClosedWalk source target inner entry hInner
  obtain ⟨outerCycles, hOuterPerm, hOuterCycles⟩ := decomposeClosedWalk source target outer start hOuter
  refine ⟨innerCycles ++ outerCycles, ?_, ?_⟩
  · rw [List.flatten_append]
    refine (hInnerPerm.append hOuterPerm).trans ?_
    have hPerm : (inner ++ front).Perm (front ++ inner) := List.perm_append_comm
    simpa only [hWhole, outer, List.append_assoc] using hPerm.append_right (second :: back)
  · intro cycle hc
    rcases List.mem_append.1 hc with hi | ho
    · exact hInnerCycles cycle hi
    · exact hOuterCycles cycle ho
termination_by walk.length

end Lax902677Proofs.WalkCycles

end

/-! ## Trade Walk -/

section

open scoped BigOperators
open Finset

namespace Lax902677Proofs.TradeWalk

variable {ι : Type*} {G : Type*}

/-- One left–right–left step with a positive and a negative edge. -/
structure Step (ι G : Type*) where
  row : G
  column : G
  nextRow : G
  positive : ι
  negative : ι

/-- The signs alternate, with adjacency certified at each intermediate row
and column. A closed path has equal initial and final rows. -/
inductive LegalPath [AddGroup G] (a : ι → G) : G → List (Step ι G) → G → Prop
  | nil (row : G) : LegalPath a row [] row
  | cons {row column nextRow finish : G} {positive negative : ι} {rest : List (Step ι G)}
      (hPositive : row + a positive = column)
      (hNegative : nextRow + a negative = column)
      (tail : LegalPath a nextRow rest finish) :
      LegalPath a row (⟨row, column, nextRow, positive, negative⟩ :: rest) finish

def steps [AddGroup G] (a : ι → G) (row : G) : List (ι × ι) → List (Step ι G)
  | [] => []
  | (positive, negative) :: rest =>
    let column := row + a positive
    let nextRow := column - a negative
    ⟨row, column, nextRow, positive, negative⟩ :: steps a nextRow rest

def shiftSum [AddGroup G] (a : ι → G) (pairs : List (ι × ι)) : G :=
  (pairs.map (fun (positive, negative) => a positive - a negative)).sum

theorem stepsLegal [AddCommGroup G] (a : ι → G) (row : G) (pairs : List (ι × ι)) :
    LegalPath a row (steps a row pairs) (row + shiftSum a pairs) := by
  induction pairs generalizing row with
  | nil => simpa [steps, shiftSum] using LegalPath.nil (a := a) row
  | cons pair rest ih =>
    obtain ⟨positive, negative⟩ := pair
    have hEnd : row + a positive - a negative + shiftSum a rest =
        row + shiftSum a ((positive, negative) :: rest) := by
      simp only [shiftSum, List.map_cons, List.sum_cons]
      abel
    simp only [steps]
    rw [← hEnd]
    exact LegalPath.cons rfl (sub_add_cancel _ _) (ih _)

@[simp] theorem stepsMapTypes [AddGroup G] (a : ι → G) (row : G)
    (pairs : List (ι × ι)) :
    (steps a row pairs).map (fun step => (step.positive, step.negative)) = pairs := by
  induction pairs generalizing row with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨positive, negative⟩ := pair
    simp [steps, ih]

/-- Counts one copy of a positive type and subtracts one copy of the negative type. -/
def change [DecidableEq ι] (pairs : List (ι × ι)) (i : ι) : ℤ :=
  ((pairs.map Prod.fst).count i : ℤ) - ((pairs.map Prod.snd).count i : ℤ)

private noncomputable def indicesWithCounts [Fintype ι] (multiplicity : ι → ℕ) : List ι :=
  (univ : Finset ι).toList.flatMap (fun i => List.replicate (multiplicity i) i)

private theorem countIndicesWithCounts [Fintype ι] [DecidableEq ι] (multiplicity : ι → ℕ)
    (i : ι) : (indicesWithCounts multiplicity).count i = multiplicity i := by
  simp [indicesWithCounts, List.count_flatMap, Function.comp_def, List.count_replicate,
    Finset.sum_map_toList]

private theorem lengthIndicesWithCounts [Fintype ι] (multiplicity : ι → ℕ) :
    (indicesWithCounts multiplicity).length = ∑ i, multiplicity i := by
  simp [indicesWithCounts, List.length_flatMap, Finset.sum_map_toList]

/-- Pair a balanced integer vector's positive and negative copies while
using precisely the absolute value of each coordinate as its total load. -/
theorem pairsOfZeroTotal [Fintype ι] [DecidableEq ι] (d : ι → ℤ) (h : ∑ i, d i = 0) :
    ∃ pairs : List (ι × ι), (∀ i, change pairs i = d i) ∧
      ∀ i, (pairs.map Prod.fst).count i + (pairs.map Prod.snd).count i = (d i).natAbs := by
  let pos := indicesWithCounts (fun i => (d i).toNat)
  let neg := indicesWithCounts (fun i => (-d i).toNat)
  have hCounts : (∑ i, ((d i).toNat : ℤ)) - (∑ i, ((-d i).toNat : ℤ)) = 0 := by
    rw [← sum_sub_distrib]
    simpa only [Int.toNat_sub_toNat_neg] using h
  have hLen : pos.length = neg.length := by
    simp only [pos, neg, lengthIndicesWithCounts]
    exact_mod_cast (sub_eq_zero.1 hCounts)
  refine ⟨pos.zip neg, ?_, ?_⟩
  · intro i
    simp only [change, List.map_fst_zip hLen.le, List.map_snd_zip hLen.ge, pos, neg,
      countIndicesWithCounts, Int.toNat_sub_toNat_neg]
  · intro i
    simp only [List.map_fst_zip hLen.le, List.map_snd_zip hLen.ge, pos, neg,
      countIndicesWithCounts, Int.toNat_add_toNat_neg_eq_natAbs]

theorem shiftSum_eq_displacement [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ZMod n)
    (pairs : List (ι × ι)) :
    shiftSum a pairs = ∑ i, (change pairs i : ZMod n) * a i := by
  induction pairs with
  | nil => simp [shiftSum, change]
  | cons pair rest ih =>
    obtain ⟨positive, negative⟩ := pair
    have hchange (i : ι) : change ((positive, negative) :: rest) i =
        (if positive = i then 1 else 0) - (if negative = i then 1 else 0) + change rest i := by
      simp only [change, List.map_cons, List.count_cons, beq_iff_eq, Int.natCast_add]
      split <;> split <;> simp <;> omega
    simp only [shiftSum, List.map_cons, List.sum_cons, hchange, Int.cast_add, Int.cast_sub,
      Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [← ih]
    rfl

/-- A paired signed expression with zero displacement yields the closed
alternating walk used before the splitting step in the manuscript. -/
theorem closedWalkOfZeroDisplacement [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → ZMod n) (start : ZMod n) (pairs : List (ι × ι))
    (h : ∑ i, (change pairs i : ZMod n) * a i = 0) :
    ∃ walk : List (Step ι (ZMod n)),
      LegalPath a start walk start ∧
        walk.map (fun step => (step.positive, step.negative)) = pairs := by
  have hShift := shiftSum_eq_displacement a pairs
  rw [h] at hShift
  refine ⟨steps a start pairs, ?_, stepsMapTypes a start pairs⟩
  simpa only [hShift, add_zero] using stepsLegal a start pairs

end Lax902677Proofs.TradeWalk

end

/-! ## Cycle Trades -/

section

namespace Lax902677Proofs.CycleTrades

open TradeWalk WalkCycles

variable {ι G : Type*}

/-- An alternating edge retains the direction and the original shift type. -/
inductive Edge (ι G : Type*)
  | positive (type : ι) (row column : G)
  | negative (type : ι) (row column : G)

def Edge.source : Edge ι G → Sum G G
  | .positive _ row _ => .inl row
  | .negative _ _ column => .inr column

def Edge.target : Edge ι G → Sum G G
  | .positive _ _ column => .inr column
  | .negative _ row _ => .inl row

def Edge.valid [AddGroup G] (a : ι → G) : Edge ι G → Prop
  | .positive i row column | .negative i row column => row + a i = column

def Edge.positiveType : Edge ι G → Option ι
  | .positive i _ _ => some i
  | .negative .. => none

def Edge.negativeType : Edge ι G → Option ι
  | .positive .. => none
  | .negative i _ _ => some i

def arcs (step : Step ι G) : List (Edge ι G) :=
  [.positive step.positive step.row step.column, .negative step.negative step.nextRow step.column]

theorem legalPathTraces [AddGroup G] {a : ι → G} {walk : List (Step ι G)} {start finish : G}
    (h : LegalPath a start walk finish) :
    Traces Edge.source Edge.target (walk.flatMap arcs) (.inl start) (.inl finish) := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact ⟨rfl, rfl, ih⟩

theorem legalPathArcsValid [AddGroup G] {a : ι → G} {walk : List (Step ι G)} {start finish : G}
    (h : LegalPath a start walk finish) : ∀ edge ∈ walk.flatMap arcs, edge.valid a := by
  induction h with
  | nil => simp
  | cons hPositive hNegative _ ih =>
    intro edge he
    simp only [List.flatMap_cons, List.mem_append, arcs, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with (rfl | rfl) | he
    · exact hPositive
    · exact hNegative
    · exact ih edge he

private theorem traceEndpoints {E V : Type*} (source target : E → V)
    {path : List E} {start finish : V} (h : Traces source target path start finish) :
    path.map source ++ [finish] = start :: path.map target := by
  induction path generalizing start with
  | nil =>
    change start = finish at h
    simp [h]
  | cons first rest ih =>
    change start = source first ∧ Traces source target rest (target first) finish at h
    simp only [List.map_cons, List.cons_append, h.1]
    rw [ih h.2]

private theorem traceClosedEndpoints {E V : Type*} (source target : E → V)
    {path : List E} {root : V} (h : Traces source target path root root) :
    (path.map source).Perm (path.map target) := by
  apply List.Perm.cons_inv (a := root)
  have hp : ([root] ++ path.map source).Perm (path.map source ++ [root]) :=
    List.perm_append_comm
  simpa only [List.singleton_append, traceEndpoints source target h] using hp

def positiveRows (l : List (Edge ι G)) : List G := (l.map Edge.source).filterMap Sum.getLeft?
def negativeRows (l : List (Edge ι G)) : List G := (l.map Edge.target).filterMap Sum.getLeft?
def positiveColumns (l : List (Edge ι G)) : List G := (l.map Edge.target).filterMap Sum.getRight?
def negativeColumns (l : List (Edge ι G)) : List G := (l.map Edge.source).filterMap Sum.getRight?

/-- Both signs of the cycle give matchings, and their vertex sets agree.
The four lists enumerate the row or column endpoints of the indicated sign. -/
structure MatchingTrade (l : List (Edge ι G)) : Prop where
  positiveRows_nodup : (positiveRows l).Nodup
  positiveColumns_nodup : (positiveColumns l).Nodup
  negativeRows_nodup : (negativeRows l).Nodup
  negativeColumns_nodup : (negativeColumns l).Nodup
  sameRows : (positiveRows l).Perm (negativeRows l)
  sameColumns : (positiveColumns l).Perm (negativeColumns l)

theorem simpleClosedCycleIsTrade {cycle : List (Edge ι G)} {root : Sum G G}
    (h : Traces Edge.source Edge.target cycle root root) (hs : (cycle.map Edge.source).Nodup) :
    MatchingTrade cycle := by
  have hp := traceClosedEndpoints Edge.source Edge.target h
  have ht := hp.nodup_iff.1 hs
  have hLeft {u v : Sum G G} {x : G} :
      x ∈ u.getLeft? → x ∈ v.getLeft? → u = v := by
    cases u <;> cases v <;> simp_all
  have hRight {u v : Sum G G} {x : G} :
      x ∈ u.getRight? → x ∈ v.getRight? → u = v := by
    cases u <;> cases v <;> simp_all
  exact ⟨hs.filterMap (fun _ _ _ => hLeft), ht.filterMap (fun _ _ _ => hRight),
    ht.filterMap (fun _ _ _ => hLeft), hs.filterMap (fun _ _ _ => hRight),
    hp.filterMap Sum.getLeft?, hp.symm.filterMap Sum.getRight?⟩

/-- Split the initial closed alternating walk into trades, preserving all
signed edge occurrences, including their shift types. -/
theorem tradesOfLegalClosedWalk [AddGroup G] {a : ι → G} {walk : List (Step ι G)} {start : G}
    (h : LegalPath a start walk start) :
    ∃ trades : List (List (Edge ι G)), trades.flatten.Perm (walk.flatMap arcs) ∧
      ∀ trade ∈ trades, trade ≠ [] ∧ (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a := by
  obtain ⟨trades, hPerm, hTrades⟩ :=
    decomposeClosedWalk Edge.source Edge.target (walk.flatMap arcs) (.inl start) (legalPathTraces h)
  refine ⟨trades, hPerm, ?_⟩
  intro trade ht
  obtain ⟨hNonempty, hNodup, root, hTrace⟩ := hTrades trade ht
  refine ⟨hNonempty, hNodup, ⟨root, hTrace⟩, simpleClosedCycleIsTrade hTrace hNodup, ?_⟩
  intro edge he
  exact legalPathArcsValid h edge (hPerm.mem_iff.1 (List.mem_flatten.2 ⟨trade, ht, he⟩))

private theorem positiveArcTypes (walk : List (Step ι G)) :
    (walk.flatMap arcs).filterMap Edge.positiveType = walk.map Step.positive := by
  induction walk with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.flatMap_cons, arcs, List.cons_append, List.nil_append, List.filterMap_cons,
      Edge.positiveType, List.map_cons, ih]

private theorem negativeArcTypes (walk : List (Step ι G)) :
    (walk.flatMap arcs).filterMap Edge.negativeType = walk.map Step.negative := by
  induction walk with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.flatMap_cons, arcs, List.cons_append, List.nil_append, List.filterMap_cons,
      Edge.negativeType, List.map_cons, ih]

/-- Realize a vector of zero total and displacement as cycle switches, with
the smallest possible total number of occurrences of each shift type. -/
theorem tradesRealizeBalancedVector [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ZMod n)
    (d : ι → ℤ) (hTotal : ∑ i, d i = 0) (hDisplacement : ∑ i, (d i : ZMod n) * a i = 0) :
    ∃ trades : List (List (Edge ι (ZMod n))),
      (∀ trade ∈ trades, trade ≠ [] ∧ (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a) ∧
      let pos := trades.flatten.filterMap Edge.positiveType
      let neg := trades.flatten.filterMap Edge.negativeType
      ∀ i, (pos.count i : ℤ) - (neg.count i : ℤ) = d i ∧
        pos.count i + neg.count i = (d i).natAbs := by
  obtain ⟨pairs, hChange, hLoad⟩ := pairsOfZeroTotal d hTotal
  have hPairs : ∑ i, (change pairs i : ZMod n) * a i = 0 := by
    simpa only [hChange] using hDisplacement
  obtain ⟨walk, hWalk, hTypes⟩ := closedWalkOfZeroDisplacement a 0 pairs hPairs
  obtain ⟨trades, hPerm, hTrade⟩ := tradesOfLegalClosedWalk hWalk
  refine ⟨trades, hTrade, ?_⟩
  dsimp only
  intro i
  have hPosWalk : walk.map Step.positive = pairs.map Prod.fst := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hTypes
  have hNegWalk : walk.map Step.negative = pairs.map Prod.snd := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hTypes
  have hPos := (hPerm.filterMap Edge.positiveType).count_eq i
  have hNeg := (hPerm.filterMap Edge.negativeType).count_eq i
  rw [positiveArcTypes, hPosWalk] at hPos
  rw [negativeArcTypes, hNegWalk] at hNeg
  rw [hPos, hNeg]
  exact ⟨hChange i, hLoad i⟩

theorem minLoad (positive negative : ℕ) (d : ℤ)
    (h : (positive : ℤ) - (negative : ℤ) = d) :
    d.natAbs ≤ positive + negative := by omega

private theorem partitionRows (edges : List (Edge ι G)) :
    (positiveRows edges).length + (negativeRows edges).length = edges.length := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    cases edge <;>
      simp only [positiveRows, negativeRows, List.map_cons, List.filterMap_cons, Edge.source,
        Edge.target, Sum.getLeft?, List.length_cons] at ih ⊢ <;> omega

private theorem returnUsesBothSigns [AddGroup G] {a : ι → G} (ha : Function.Injective a)
    (e f : Edge ι G) (root : Sum G G) (h : Traces Edge.source Edge.target [e, f] root root)
    (he : e.valid a) (hf : f.valid a) :
    ∃ i, i ∈ ([e, f].filterMap Edge.positiveType) ∧
      i ∈ ([e, f].filterMap Edge.negativeType) := by
  change root = e.source ∧ e.target = f.source ∧ f.target = root at h
  have hMid := h.2.1
  have hEnd := h.2.2.trans h.1
  cases e with
  | positive i row column =>
    cases f with
    | positive => cases hMid
    | negative j row' column' =>
      have hRow : row' = row := Sum.inl.inj hEnd
      have hColumn : column = column' := Sum.inr.inj hMid
      subst row'
      subst column'
      have hType : i = j := ha (add_left_cancel (Eq.trans he (Eq.symm hf)))
      subst j
      exact ⟨i, by simp [Edge.positiveType], by simp [Edge.negativeType]⟩
  | negative i row column =>
    cases f with
    | negative => cases hMid
    | positive j row' column' =>
      have hRow : row = row' := Sum.inl.inj hMid
      have hColumn : column' = column := Sum.inr.inj hEnd
      subst row'
      subst column'
      have hType : i = j := ha (add_left_cancel (Eq.trans he (Eq.symm hf)))
      subst j
      exact ⟨i, by simp [Edge.positiveType], by simp [Edge.negativeType]⟩

/-- For distinct shifts, the minimal-load decomposition has no two-edge
returns. Each trade is a simple bipartite cycle of length at least four. -/
theorem tradesRealizeDistinctShifts [Fintype ι] [DecidableEq ι] {n : ℕ} (a : ι → ZMod n)
    (ha : Function.Injective a) (d : ι → ℤ) (hTotal : ∑ i, d i = 0)
    (hDisplacement : ∑ i, (d i : ZMod n) * a i = 0) :
    ∃ trades : List (List (Edge ι (ZMod n))),
      (∀ trade ∈ trades, 4 ≤ trade.length ∧ (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a) ∧
      let pos := trades.flatten.filterMap Edge.positiveType
      let neg := trades.flatten.filterMap Edge.negativeType
      ∀ i, (pos.count i : ℤ) - (neg.count i : ℤ) = d i ∧
        pos.count i + neg.count i = (d i).natAbs := by
  obtain ⟨trades, hTrades, hCounts⟩ := tradesRealizeBalancedVector a d hTotal hDisplacement
  refine ⟨trades, ?_, hCounts⟩
  intro trade ht
  obtain ⟨hNonempty, hNodup, ⟨root, hTrace⟩, hMatch, hValid⟩ := hTrades trade ht
  have hPositiveLength : 0 < trade.length := List.length_pos_iff.2 hNonempty
  have hRows := partitionRows trade
  have hRowsAgree := hMatch.sameRows.length_eq
  refine ⟨?_, hNodup, ⟨root, hTrace⟩, hMatch, hValid⟩
  by_contra! hShort
  have hTwo : trade.length = 2 := by omega
  obtain ⟨e, f, rfl⟩ := List.length_eq_two.1 hTwo
  obtain ⟨i, hPos, hNeg⟩ :=
    returnUsesBothSigns ha e f root hTrace (hValid _ (by simp)) (hValid _ (by simp))
  have hsub (type : Edge ι (ZMod n) → Option ι) (hi : i ∈ [e, f].filterMap type) :
      i ∈ trades.flatten.filterMap type := by
    obtain ⟨edge, he, hEdge⟩ := List.mem_filterMap.1 hi
    exact List.mem_filterMap.2 ⟨edge, List.mem_flatten.2 ⟨[e, f], ht, he⟩, hEdge⟩
  have hPosCount := List.count_pos_iff.2 (hsub Edge.positiveType hPos)
  have hNegCount := List.count_pos_iff.2 (hsub Edge.negativeType hNeg)
  have ⟨hDifference, hLoad⟩ := hCounts i
  omega

private theorem length_eq_sum_counts [Fintype ι] [DecidableEq ι] (types : List ι) :
    types.length = ∑ i, types.count i := by
  classical
  induction types with
  | nil => simp
  | cons t ts ih =>
    simp only [List.length_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    rw [← ih]
    simp

private theorem signed_type_lengths (edges : List (Edge ι G)) :
    (edges.filterMap Edge.positiveType).length + (edges.filterMap Edge.negativeType).length =
      edges.length := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    cases e <;> simp only [List.filterMap_cons, Edge.positiveType, Edge.negativeType, List.length_cons]
    all_goals omega

/-- A balanced vector admits a collection of simple trades whose total
length is exactly its integer one-norm. In particular every individual
trade has length at most that norm. -/
theorem trades_realize_with_length [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → ZMod n) (ha : Function.Injective a) (d : ι → ℤ)
    (hTotal : ∑ i, d i = 0) (hDisplacement : ∑ i, (d i : ZMod n) * a i = 0) :
    ∃ trades : List (List (Edge ι (ZMod n))),
      (∀ trade ∈ trades, 4 ≤ trade.length ∧ trade.length ≤ ∑ i, (d i).natAbs ∧
        (trade.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target trade root root) ∧
        MatchingTrade trade ∧ ∀ edge ∈ trade, edge.valid a) ∧
      trades.flatten.length = (∑ i, (d i).natAbs) ∧
      ∀ i, (((trades.flatten.filterMap Edge.positiveType).count i : ℕ) : ℤ) -
        (((trades.flatten.filterMap Edge.negativeType).count i : ℕ) : ℤ) = d i ∧
        (trades.flatten.filterMap Edge.positiveType).count i +
          (trades.flatten.filterMap Edge.negativeType).count i = (d i).natAbs := by
  obtain ⟨trades, hTrades, hCounts⟩ := tradesRealizeDistinctShifts a ha d hTotal hDisplacement
  have hLength : trades.flatten.length = (∑ i, (d i).natAbs) := calc
    _ = (trades.flatten.filterMap Edge.positiveType).length +
        (trades.flatten.filterMap Edge.negativeType).length := (signed_type_lengths _).symm
    _ = _ := by
      rw [length_eq_sum_counts, length_eq_sum_counts, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => (hCounts i).2)
  refine ⟨trades, fun trade ht => ?_, hLength, hCounts⟩
  obtain ⟨h₄, hCycle⟩ := hTrades trade ht
  exact ⟨h₄, hLength ▸ (List.sublist_flatten_of_mem ht).length_le, hCycle⟩

end Lax902677Proofs.CycleTrades

end

/-! ## Trade Placement -/

section

open Finset
open scoped BigOperators

namespace Lax902677Proofs.TradePlacement

noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J]

def translated (s : Finset G) (z : G) : Finset G := s.image (fun x => x + z)

omit [Fintype G] in
@[simp] theorem card_translated (s : Finset G) (z : G) : (translated s z).card = s.card :=
  card_image_of_injective s (add_left_injective z)

def thickened (s band : Finset G) : Finset G :=
  (s ×ˢ band).image (fun xy => xy.1 + xy.2)

omit [Fintype G] in
theorem card_thickened_le (s band : Finset G) : (thickened s band).card ≤ s.card * band.card :=
  card_image_le.trans_eq (card_product s band)

def badShifts (shape blocked : Finset G) : Finset G :=
  (blocked ×ˢ shape).image (fun xy => xy.1 - xy.2)

omit [Fintype G] in
theorem card_badShifts_le (shape blocked : Finset G) :
    (badShifts shape blocked).card ≤ shape.card * blocked.card := by
  exact card_image_le.trans_eq ((card_product blocked shape).trans (Nat.mul_comm _ _))

omit [Fintype G] in
theorem disjoint_of_not_bad (shape blocked : Finset G) {z : G}
    (h : z ∉ badShifts shape blocked) : Disjoint (translated shape z) blocked := by
  rw [Finset.disjoint_left]
  intro x hx hb
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact h (mem_image.2 ⟨(y + z, y), mem_product.2 ⟨hb, hy⟩, by
    change y + z - y = z
    abel⟩)

def goodShifts (shape blocked : J → Finset G) : Finset G :=
  univ \ univ.biUnion (fun j => badShifts (shape j) (blocked j))

theorem goodShifts_disjoint (shape blocked : J → Finset G) {z : G}
    (hz : z ∈ goodShifts shape blocked) (j : J) :
    Disjoint (translated (shape j) z) (blocked j) :=
  disjoint_of_not_bad _ _ (fun h => (mem_sdiff.1 hz).2 (mem_biUnion.2 ⟨j, mem_univ j, h⟩))

theorem goodShifts_card_add_bound (shape blocked : J → Finset G) :
    Fintype.card G ≤ (goodShifts shape blocked).card + ∑ j, (shape j).card * (blocked j).card := by
  let bad := univ.biUnion (fun j => badShifts (shape j) (blocked j))
  have hBad : bad.card ≤ ∑ j, (shape j).card * (blocked j).card :=
    card_biUnion_le.trans (sum_le_sum fun j _ => card_badShifts_le _ _)
  change Fintype.card G ≤ (univ \ bad).card + _
  rw [card_sdiff, inter_univ, card_univ]
  have hUniv : bad.card ≤ Fintype.card G := card_le_univ bad
  omega

/-- If the simultaneous exclusions use at most half the ambient cardinality,
the uniform choice of a good shift has point probability at most twice the
uniform probability on the entire group. -/
theorem goodShifts_half (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    Fintype.card G ≤ 2 * (goodShifts shape blocked).card := by
  have h := goodShifts_card_add_bound shape blocked
  omega

/-- The uniform law on allowed shifts has the point bound used in the
manuscript's reserve exposure and visit estimates. -/
theorem exists_good_shift_law [Nonempty G] (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    ∃ law : G → ℝ, (∑ z, law z) = 1 ∧
      (∀ z, 0 ≤ law z ∧ law z ≤ 2 / (Fintype.card G : ℝ)) ∧
      ∀ z, 0 < law z → ∀ j, Disjoint (translated (shape j) z) (blocked j) := by
  classical
  let good := goodShifts shape blocked
  have hGood : Fintype.card G ≤ 2 * good.card := goodShifts_half shape blocked hHalf
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hPos : 0 < (good.card : ℝ) := Nat.cast_pos.2 (by omega)
  have hBound : (Fintype.card G : ℝ) ≤ 2 * (good.card : ℝ) := by exact_mod_cast hGood
  let law (z : G) : ℝ := if z ∈ good then (good.card : ℝ)⁻¹ else 0
  refine ⟨law, ?_, fun z => ?_, fun z hz j => ?_⟩
  · unfold law
    rw [← sum_filter]
    have hf : univ.filter (fun z => z ∈ good) = good := by ext; simp
    rw [hf, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hPos.ne']
  · by_cases hz : z ∈ good
    · rw [show law z = (good.card : ℝ)⁻¹ by simp [law, hz]]
      refine ⟨inv_nonneg.2 hPos.le, ?_⟩
      rw [← one_div, div_le_div_iff₀ hPos (Nat.cast_pos.2 hG)]
      simpa only [one_mul] using hBound
    · simp [law, hz]
      positivity
  · apply goodShifts_disjoint shape blocked _ j
    change z ∈ good
    by_contra h
    simp [law, h] at hz

def blockedSites (forbidden band used : J → Finset G) (j : J) : Finset G :=
  forbidden j ∪ thickened (used j) (band j)

def updatedSites (used shape : J → Finset G) (z : G) (j : J) : Finset G :=
  used j ∪ translated (shape j) z

def legalPlacement (forbidden band : J → Finset G) :
    (J → Finset G) → List (J → Finset G) → List G → Prop
  | _, [], [] => True
  | used, shape :: shapes, z :: shifts =>
      z ∈ goodShifts shape (blockedSites forbidden band used) ∧
        legalPlacement forbidden band (updatedSites used shape z) shapes shifts
  | _, _, _ => False

def remainingSize (shapes : List (J → Finset G)) (j : J) : ℕ :=
  (shapes.map (fun shape => (shape j).card)).sum

def packingBudget (forbidden band used : J → Finset G) (maxSize : J → ℕ)
    (shapes : List (J → Finset G)) : ℕ :=
  ∑ j, maxSize j * ((forbidden j).card + (band j).card * ((used j).card + remainingSize shapes j))

/-- All tracks of every reserve shape can be simultaneously translated. Bands
can enforce extra separation between translates, and extra tracks can enforce
separation between large-score sets. -/
theorem greedy_placement (shapes : List (J → Finset G)) (forbidden band used : J → Finset G)
    (maxSize : J → ℕ) (hMax : ∀ shape ∈ shapes, ∀ j, (shape j).card ≤ maxSize j)
    (hBudget : packingBudget forbidden band used maxSize shapes < Fintype.card G) :
    ∃ shifts, legalPlacement forbidden band used shapes shifts := by
  classical
  induction shapes generalizing used with
  | nil => exact ⟨[], trivial⟩
  | cons shape shapes ih =>
    have hBlocked (j : J) : (blockedSites forbidden band used j).card ≤
        (forbidden j).card + (band j).card * ((used j).card + remainingSize (shape :: shapes) j) := by
      calc
        _ ≤ (forbidden j).card + (thickened (used j) (band j)).card := card_union_le _ _
        _ ≤ (forbidden j).card + (band j).card * ((used j).card + remainingSize (shape :: shapes) j) := by
          grw [card_thickened_le, Nat.mul_comm (used j).card]
          gcongr
          exact Nat.le_add_right _ _
    have hCost : (∑ j, (shape j).card * (blockedSites forbidden band used j).card) ≤
        packingBudget forbidden band used maxSize (shape :: shapes) := by
      exact sum_le_sum (fun j _ => Nat.mul_le_mul (hMax shape (by simp) j) (hBlocked j))
    have hNonempty : (goodShifts shape (blockedSites forbidden band used)).Nonempty := by
      rw [← card_pos]
      have h := goodShifts_card_add_bound shape (blockedSites forbidden band used)
      omega
    obtain ⟨z, hz⟩ := hNonempty
    have hBudget' : packingBudget forbidden band (updatedSites used shape z) maxSize shapes <
        Fintype.card G := by
      apply lt_of_le_of_lt _ hBudget
      apply sum_le_sum
      intro j _
      have hCard : (updatedSites used shape z j).card ≤ (used j).card + (shape j).card := by
        simpa [updatedSites] using (card_union_le (used j) (translated (shape j) z))
      have hRemaining : (updatedSites used shape z j).card + remainingSize shapes j ≤
          (used j).card + remainingSize (shape :: shapes) j := by
        simp only [remainingSize, List.map_cons, List.sum_cons]
        omega
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hRemaining) _)
    obtain ⟨shifts, hs⟩ := ih (updatedSites used shape z) (fun s hs => hMax s (by simp [hs])) hBudget'
    exact ⟨z :: shifts, hz, hs⟩

omit [DecidableEq G] in
/-- The pointwise bound on a shift distribution controls every nonnegative
translated score by its total mass. -/
theorem translated_score_expectation (score weight : G → ℝ) (hScore : ∀ x, 0 ≤ score x)
    (hWeight : ∀ z, weight z ≤ 2 / (Fintype.card G : ℝ)) (x : G) :
    (∑ z, weight z * score (x - z)) ≤ (2 / (Fintype.card G : ℝ)) * ∑ y, score y := by
  have hSum : (∑ z, score (x - z)) = ∑ y, score y := by
    have hInv : Function.Involutive (fun z : G => x - z) := by
      intro z
      dsimp
      abel
    exact Fintype.sum_bijective _ hInv.bijective _ _ (fun _ => rfl)
  rw [← hSum, mul_sum]
  exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hWeight z) (hScore (x - z)))

section ActualEdges

open CycleTrades WalkCycles

variable {ι : Type*}

def vertexTranslation (z : G) : Sum G G ≃ Sum G G :=
  Equiv.sumCongr (Equiv.addRight z) (Equiv.addRight z)

def edgeTranslation (z : G) : Edge ι G → Edge ι G
  | .positive i x y => .positive i (x + z) (y + z)
  | .negative i x y => .negative i (x + z) (y + z)

omit [Fintype G] [DecidableEq G] in
@[simp] theorem source_edgeTranslation (z : G) (e : Edge ι G) :
    (edgeTranslation z e).source = vertexTranslation z e.source := by cases e <;> rfl

omit [Fintype G] [DecidableEq G] in
@[simp] theorem target_edgeTranslation (z : G) (e : Edge ι G) :
    (edgeTranslation z e).target = vertexTranslation z e.target := by cases e <;> rfl

omit [Fintype G] [DecidableEq G] in
theorem edgeTranslation_valid (z : G) (a : ι → G) (e : Edge ι G) (hE : e.valid a) :
    (edgeTranslation z e).valid a := by
  cases e <;> simp only [Edge.valid, edgeTranslation] at *
  all_goals rw [← hE]; ac_rfl

omit [Fintype G] [DecidableEq G] in
theorem traces_edgeTranslation (z : G) (walk : List (Edge ι G)) (u v : Sum G G)
    (hTrace : Traces Edge.source Edge.target walk u v) :
    Traces Edge.source Edge.target (walk.map (edgeTranslation z))
      (vertexTranslation z u) (vertexTranslation z v) := by
  induction walk generalizing u with
  | nil =>
    exact congrArg (vertexTranslation z) hTrace
  | cons e rest ih =>
    simp only [Traces, List.map_cons, source_edgeTranslation, target_edgeTranslation] at *
    exact ⟨congrArg (vertexTranslation z) hTrace.1, ih _ hTrace.2⟩

omit [Fintype G] [DecidableEq G] in
theorem translated_cycle_trade (z : G) (a : ι → G) (walk : List (Edge ι G))
    (root : Sum G G) (hTrace : Traces Edge.source Edge.target walk root root)
    (hNodup : (walk.map Edge.source).Nodup) (hValid : ∀ e ∈ walk, e.valid a) :
    MatchingTrade (walk.map (edgeTranslation z)) ∧
      (∀ e ∈ walk.map (edgeTranslation z), e.valid a) ∧
      ((walk.map (edgeTranslation z)).filterMap Edge.positiveType = walk.filterMap Edge.positiveType) ∧
      ((walk.map (edgeTranslation z)).filterMap Edge.negativeType = walk.filterMap Edge.negativeType) := by
  have hTrace' := traces_edgeTranslation z walk root root hTrace
  have hNodup' : ((walk.map (edgeTranslation z)).map Edge.source).Nodup := by
    rw [List.map_map, show Edge.source ∘ edgeTranslation z =
      (vertexTranslation z) ∘ Edge.source from funext (source_edgeTranslation z), ← List.map_map]
    exact hNodup.map (vertexTranslation z).injective
  refine ⟨simpleClosedCycleIsTrade hTrace' hNodup', ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.1 he
    exact edgeTranslation_valid z a old (hValid old hOld)
  · have hTypes (e : Edge ι G) : (edgeTranslation z e).positiveType = e.positiveType := by
      cases e <;> rfl
    simp only [List.filterMap_map, Function.comp_def, hTypes]
  · have hTypes (e : Edge ι G) : (edgeTranslation z e).negativeType = e.negativeType := by
      cases e <;> rfl
    simp only [List.filterMap_map, Function.comp_def, hTypes]

end ActualEdges

end

end Lax902677Proofs.TradePlacement

end
