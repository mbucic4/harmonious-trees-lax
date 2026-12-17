import Lax902677Proofs.FiniteExpectations
import Lax902677Proofs.TradePlacement
import Mathlib.Algebra.Order.Chebyshev

/-! ## Path Flow -/

section

/-! A signed traversal changes the margins only at the two endpoints. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles DenseExact
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]

def edgeContribution (i : I) (x : G) : Edge I G → ℝ
  | .positive j y _ => if j = i ∧ y = x then 1 else 0
  | .negative j y _ => if j = i ∧ y = x then -1 else 0

def pathContribution (path : List (Edge I G)) (i : I) (x : G) : ℝ :=
  (path.map (edgeContribution i x)).sum

def pathLoad (path : List (Edge I G)) (i : I) (x : G) : ℝ :=
  (path.map (fun e => |edgeContribution i x e|)).sum

omit [AddCommGroup G] [Fintype I] in
theorem abs_pathContribution_le (path : List (Edge I G)) (i : I) (x : G) :
    |pathContribution path i x| ≤ pathLoad path i x := by
  induction path with
  | nil => simp [pathContribution, pathLoad]
  | cons e tail ih =>
    change |edgeContribution i x e + pathContribution tail i x| ≤
      |edgeContribution i x e| + pathLoad tail i x
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

def endpointIndicator (x y : Sum G G) : ℝ := if x = y then 1 else 0

omit [AddCommGroup G] in
private theorem row_edge_sum (e : Edge I G) (x : G) :
    ∑ i, edgeContribution i x e = endpointIndicator e.source (.inl x) - endpointIndicator e.target (.inl x) := by
  cases e with
  | positive j y z =>
    by_cases h : y = x <;> simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, h, sum_ite_eq]
  | negative j y z =>
    by_cases h : y = x <;> simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, h, sum_ite_eq]

private theorem column_edge_sum (a : I → G) (e : Edge I G) (he : e.valid a) (y : G) :
    ∑ i, edgeContribution i (y - a i) e = endpointIndicator e.target (.inr y) - endpointIndicator e.source (.inr y) := by
  have hTest (j : I) (x z : G) (hz : x + a j = z) (i : I) :
      (j = i ∧ x = y - a i) ↔ (j = i ∧ z = y) := by
    by_cases hji : j = i
    · subst i
      simp only [true_and]
      exact ⟨fun h => hz.symm.trans (by rw [h, sub_add_cancel]), fun h => eq_sub_of_add_eq (hz.trans h)⟩
    · simp [hji]
  cases e with
  | positive j x z =>
    have hz : x + a j = z := he
    by_cases h : z = y <;>
      simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, hTest j x z hz, h]
  | negative j x z =>
    have hz : x + a j = z := he
    by_cases h : z = y <;>
      simp [edgeContribution, Edge.source, Edge.target, endpointIndicator, hTest j x z hz, h]

omit [AddCommGroup G] in
/-- Repeated traversals of the same cell are counted with multiplicity. -/
theorem path_row_contribution (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) (x : G) :
    ∑ i, pathContribution path i x =
      endpointIndicator start (.inl x) - endpointIndicator finish (.inl x) := by
  induction path generalizing start with
  | nil =>
    change start = finish at hTrace
    simp [pathContribution, hTrace]
  | cons e tail ih =>
    change start = e.source ∧ Traces Edge.source Edge.target tail e.target finish at hTrace
    change (∑ i, (edgeContribution i x e + pathContribution tail i x)) = _
    rw [sum_add_distrib, row_edge_sum, ih hTrace.2, hTrace.1]
    ring

theorem path_column_contribution (a : I → G) (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) (hLegal : ∀ e ∈ path, e.valid a) (y : G) :
    ∑ i, pathContribution path i (y - a i) =
      endpointIndicator finish (.inr y) - endpointIndicator start (.inr y) := by
  induction path generalizing start with
  | nil =>
    change start = finish at hTrace
    simp [pathContribution, hTrace]
  | cons e tail ih =>
    change start = e.source ∧ Traces Edge.source Edge.target tail e.target finish at hTrace
    change (∑ i, (edgeContribution i (y - a i) e + pathContribution tail i (y - a i))) = _
    rw [sum_add_distrib, column_edge_sum a e (hLegal e (List.mem_cons_self ..)),
      ih hTrace.2 (fun f hf => hLegal f (List.mem_cons_of_mem _ hf)), hTrace.1]
    ring

end Lax902677Proofs.Compact

end

/-! ## Margin Flow -/

section

/-! Correcting row and column excesses by expected signed live-path traversals. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles DenseExact
open scoped BigOperators

variable {G I R C : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable [Fintype R] [Fintype C]

def pathStart (row : R → G) (col : C → G) : Sum R C → Sum G G
  | .inl x => .inl (row x)
  | .inr y => .inr (col y)

/-- Rows and columns can have different sets of live vertices. Only paths
from live starts are required. -/
structure MarginPathFamily (shift : I → G) (row : R → G) (col : C → G)
    (Sample : Sum R C → Type*) [∀ z, Fintype (Sample z)] where
  law : ∀ z, FiniteLaw (Sample z)
  path : ∀ z, Sample z → List (Edge I G)
  finish : ∀ z, Sample z → Sum G G
  traces : ∀ z p, Traces Edge.source Edge.target (path z p) (pathStart row col z) (finish z p)
  valid : ∀ z p e, e ∈ path z p → e.valid shift
  rowMass : G → ℝ
  columnMass : G → ℝ
  row_probability : ∀ z x, (law z).probability (fun p => finish z p = .inl x) =
    match z with
    | .inl _ => rowMass x
    | .inr _ => 0
  column_probability : ∀ z y, (law z).probability (fun p => finish z p = .inr y) =
    match z with
    | .inl _ => 0
    | .inr _ => columnMass y

namespace MarginPathFamily

variable {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

noncomputable def meanContribution (P : MarginPathFamily shift row col Sample) (z : Sum R C) (i : I) (x : G) : ℝ :=
  (P.law z).expect (fun p => pathContribution (P.path z p) i x)

noncomputable def meanLoad (P : MarginPathFamily shift row col Sample) (z : Sum R C) (i : I) (x : G) : ℝ :=
  (P.law z).expect (fun p => pathLoad (P.path z p) i x)

noncomputable def correction (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (i : I) (x : G) : ℝ :=
  -(∑ u, f u * P.meanContribution (.inl u) i x) + ∑ v, g v * P.meanContribution (.inr v) i x

omit [DecidableEq I] in
private theorem sum_expected {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω) (F : I → Ω → ℝ) :
    (∑ i, law.expect (F i)) = law.expect (fun p => ∑ i, F i p) := by
  simp only [FiniteLaw.expect, mul_sum]
  exact sum_comm

omit [AddCommGroup G] in
private theorem expect_endpoint {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω) (finish : Ω → Sum G G)
    (z : Sum G G) :
    law.expect (fun p => endpointIndicator (finish p) z) = law.probability (fun p => finish p = z) := by
  unfold FiniteLaw.expect FiniteLaw.probability endpointIndicator
  apply sum_congr rfl
  intro p _
  by_cases h : finish p = z <;> simp [h]

omit [Fintype R] [Fintype C] in
theorem row_meanContribution (P : MarginPathFamily shift row col Sample) (z : Sum R C) (x : G) :
    (∑ i, P.meanContribution z i x) =
      endpointIndicator (pathStart row col z) (.inl x) -
        (match z with | .inl _ => P.rowMass x | .inr _ => 0) := by
  unfold meanContribution
  rw [sum_expected]
  have h p := path_row_contribution (P.path z p) (P.traces z p) x
  simp_rw [h, FiniteLaw.expect_sub, FiniteLaw.expect_const, expect_endpoint, P.row_probability]

omit [Fintype R] [Fintype C] in
theorem column_meanContribution (P : MarginPathFamily shift row col Sample) (z : Sum R C) (y : G) :
    (∑ i, P.meanContribution z i (y - shift i)) =
      (match z with | .inl _ => 0 | .inr _ => P.columnMass y) -
        endpointIndicator (pathStart row col z) (.inr y) := by
  unfold meanContribution
  rw [sum_expected]
  have h p := path_column_contribution shift (P.path z p) (P.traces z p) (P.valid z p) y
  simp_rw [h, FiniteLaw.expect_sub, FiniteLaw.expect_const, expect_endpoint, P.column_probability]

theorem correction_row_sum (P : MarginPathFamily shift row col Sample) {f : R → ℝ}
    (g : C → ℝ) (hf : ∑ u, f u = 0) (hRow : Function.Injective row) (x : R) :
    ∑ i, P.correction f g i (row x) = - f x := by
  classical
  simp only [correction, sum_add_distrib, sum_neg_distrib]
  rw [sum_comm (f := fun i u => f u * P.meanContribution (.inl u) i (row x)),
    sum_comm (f := fun i v => g v * P.meanContribution (.inr v) i (row x))]
  simp only [← mul_sum, P.row_meanContribution, pathStart, endpointIndicator, Sum.inl.injEq,
    reduceCtorEq, ite_false, sub_self, mul_zero, sum_const_zero, add_zero, mul_sub, sum_sub_distrib]
  have hd : ∑ u, f u * (if row u = row x then 1 else 0) = f x := by
    simp [hRow.eq_iff, mul_ite]
  rw [hd, ← sum_mul, hf, zero_mul, sub_zero]

theorem correction_column_sum (P : MarginPathFamily shift row col Sample) (f : R → ℝ) {g : C → ℝ}
    (hg : ∑ v, g v = 0) (hCol : Function.Injective col) (y : C) :
    ∑ i, P.correction f g i (col y - shift i) = - g y := by
  classical
  simp only [correction, sum_add_distrib, sum_neg_distrib]
  rw [sum_comm (f := fun i u => f u * P.meanContribution (.inl u) i (col y - shift i)),
    sum_comm (f := fun i v => g v * P.meanContribution (.inr v) i (col y - shift i))]
  simp only [← mul_sum, P.column_meanContribution, pathStart, endpointIndicator, Sum.inr.injEq,
    reduceCtorEq, ite_false, sub_self, mul_zero, sum_const_zero, neg_zero, zero_add, mul_sub, sum_sub_distrib]
  have hd : ∑ v, g v * (if col v = col y then 1 else 0) = g y := by
    simp [hCol.eq_iff, mul_ite]
  rw [hd, ← sum_mul, hg, zero_mul, zero_sub]

omit [Fintype I] [Fintype R] [Fintype C] in
theorem abs_meanContribution_le (P : MarginPathFamily shift row col Sample) (z : Sum R C) (i : I) (x : G) :
    |P.meanContribution z i x| ≤ P.meanLoad z i x := by
  unfold meanContribution meanLoad FiniteLaw.expect
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  rw [abs_mul, abs_of_nonneg ((P.law z).nonnegative p)]
  exact mul_le_mul_of_nonneg_left (abs_pathContribution_le (P.path z p) i x) ((P.law z).nonnegative p)

omit [Fintype I] in
theorem abs_correction_le (P : MarginPathFamily shift row col Sample) (f : R → ℝ) (g : C → ℝ)
    (i : I) (x : G) :
    |P.correction f g i x| ≤ (∑ u, |f u| * P.meanLoad (.inl u) i x) + ∑ v, |g v| * P.meanLoad (.inr v) i x := by
  unfold correction
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro u _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.abs_meanContribution_le (.inl u) i x) (abs_nonneg _)
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (P.abs_meanContribution_le (.inr v) i x) (abs_nonneg _)

theorem correction_sub (P : MarginPathFamily shift row col Sample)
    (f f' : R → ℝ) (g g' : C → ℝ) (i : I) (x : G) :
    P.correction f g i x - P.correction f' g' i x =
      P.correction (fun u => f u - f' u) (fun v => g v - g' v) i x := by
  simp only [correction, sub_mul, sum_sub_distrib]
  ring

theorem correction_bound_with_reserve (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (u : R → ℝ) (v : C → ℝ) {err : ℝ} (i : I) (x : G)
    (hf : ∀ r, |f r| ≤ u r + err) (hg : ∀ c, |g c| ≤ v c + err) :
    |P.correction f g i x| ≤
      ((∑ r, u r * P.meanLoad (.inl r) i x) + ∑ c, v c * P.meanLoad (.inr c) i x) +
        err * ((∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x) := by
  have hNonneg (z : Sum R C) : 0 ≤ P.meanLoad z i x :=
    (abs_nonneg _).trans (P.abs_meanContribution_le z i x)
  refine (P.abs_correction_le f g i x).trans ?_
  have h₁ : (∑ r : R, |f r| * P.meanLoad (.inl r) i x) ≤
      ∑ r : R, (u r + err) * P.meanLoad (.inl r) i x :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hf r) (hNonneg (.inl r))
  have h₂ : (∑ c : C, |g c| * P.meanLoad (.inr c) i x) ≤
      ∑ c : C, (v c + err) * P.meanLoad (.inr c) i x :=
    sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hg c) (hNonneg (.inr c))
  apply (add_le_add h₁ h₂).trans_eq
  simp only [add_mul, sum_add_distrib, mul_add, mul_sum]
  ring

noncomputable def weightedLoad (P : MarginPathFamily shift row col Sample)
    (u : R → ℝ) (v : C → ℝ) (i : I) (x : G) : ℝ :=
  (∑ r, u r * P.meanLoad (.inl r) i x) + ∑ c, v c * P.meanLoad (.inr c) i x

theorem correction_le_weightedLoad (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (u : R → ℝ) (v : C → ℝ) {err : ℝ} (hErr : 0 ≤ err)
    (H : ℝ) (μ : I → ℝ) (i : I) (x : G)
    (hf : ∀ r, |f r| ≤ u r + err) (hg : ∀ c, |g c| ≤ v c + err)
    (hCapacity : (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i) :
    |P.correction f g i x| ≤ P.weightedLoad u v i x + (err * H) * μ i := by
  refine (P.correction_bound_with_reserve f g u v i x hf hg).trans ?_
  rw [weightedLoad, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hCapacity hErr)

theorem sum_abs_correction_le_weightedLoad [Fintype G] (P : MarginPathFamily shift row col Sample)
    (f : R → ℝ) (g : C → ℝ) (u : R → ℝ) (v : C → ℝ) {err : ℝ} (hErr : 0 ≤ err)
    (H : ℝ) (μ : I → ℝ) (i : I)
    (hf : ∀ r, |f r| ≤ u r + err) (hg : ∀ c, |g c| ≤ v c + err)
    (hCapacity : ∀ x, (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i) :
    (∑ x, |P.correction f g i x|) ≤ (∑ x, P.weightedLoad u v i x) +
      (Fintype.card G : ℝ) * (err * H) * μ i := by
  refine (sum_le_sum (fun x (_ : x ∈ univ) =>
    P.correction_le_weightedLoad f g u v hErr H μ i x hf hg (hCapacity x))).trans_eq ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end MarginPathFamily

end Lax902677Proofs.Compact

end

/-! ## Path Energy -/

section

/-! Bounding the discrepancy between path endpoints by its edge energy. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles
open scoped BigOperators

variable {G I : Type*}

def edgeDifference (value : Sum G G → ℝ) (e : Edge I G) : ℝ :=
  value e.source - value e.target

theorem trace_telescope (value : Sum G G → ℝ) (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) :
    (path.map (edgeDifference value)).sum = value start - value finish := by
  induction path generalizing start with
  | nil =>
    change start = finish at hTrace
    simp [hTrace]
  | cons e tail ih =>
    change start = e.source ∧ Traces Edge.source Edge.target tail e.target finish at hTrace
    simp only [List.map_cons, List.sum_cons, edgeDifference]
    rw [ih hTrace.2, hTrace.1]
    ring

def pathEnergy (value : Sum G G → ℝ) (path : List (Edge I G)) : ℝ :=
  (path.map (fun e => (edgeDifference value e) ^ 2)).sum

theorem pathEnergy_nonneg (value : Sum G G → ℝ) (path : List (Edge I G)) : 0 ≤ pathEnergy value path := by
  induction path with
  | nil => exact le_rfl
  | cons e tail ih => exact add_nonneg (sq_nonneg _) ih

theorem trace_energy_bound (value : Sum G G → ℝ) (path : List (Edge I G)) {start finish : Sum G G}
    (hTrace : Traces Edge.source Edge.target path start finish) {L : ℕ} (hLength : path.length ≤ L) :
    (value start - value finish) ^ 2 ≤ (L : ℝ) * pathEnergy value path := by
  rw [← trace_telescope value path hTrace]
  -- Index the list by position so that repeated edges are counted separately.
  have h : ∀ xs : List ℝ, xs.sum ^ 2 ≤ (xs.length : ℝ) * (xs.map (· ^ 2)).sum := by
    intro xs
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := xs.get)
    rw [← Fin.sum_ofFn, List.ofFn_get, Finset.card_univ, Fintype.card_fin,
      ← Fin.sum_ofFn] at hcs
    have hm := List.map_ofFn (f := xs.get) (g := fun z : ℝ => z ^ 2)
    rw [List.ofFn_get] at hm
    rw [hm]
    exact hcs
  have h' : (path.map (edgeDifference value)).sum ^ 2 ≤ (path.length : ℝ) * pathEnergy value path := by
    simpa only [List.length_map, List.map_map, Function.comp_def, pathEnergy] using
      h (path.map (edgeDifference value))
  exact h'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLength) (pathEnergy_nonneg _ _))

section ShiftEnergy

variable [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

def cellEnergy (shift : I → G) (value : Sum G G → ℝ) (i : I) (x : G) : ℝ :=
  (value (.inl x) - value (.inr (x + shift i))) ^ 2

private def cellOf : Edge I G → I × G
  | .positive i x _ | .negative i x _ => (i, x)

omit [AddCommGroup G] [Fintype G] [Fintype I] in
private theorem abs_edgeContribution (e : Edge I G) (i : I) (x : G) :
    |edgeContribution i x e| = if cellOf e = (i, x) then 1 else 0 := by
  cases e <;> simp only [edgeContribution, cellOf, Prod.mk.injEq, abs_ite, abs_neg, abs_one, abs_zero]

private theorem edgeEnergy_sum_load (shift : I → G) (value : Sum G G → ℝ)
    (e : Edge I G) (he : e.valid shift) :
    (edgeDifference value e) ^ 2 = ∑ i, ∑ x, |edgeContribution i x e| * cellEnergy shift value i x := by
  let c := cellOf e
  let F (i : I) (x : G) := |edgeContribution i x e| * cellEnergy shift value i x
  have hOff (i : I) (x : G) (hn : c ≠ (i, x)) : F i x = 0 := by
    unfold F
    rw [abs_edgeContribution, if_neg hn, zero_mul]
  have hRows : (∑ i, ∑ x, F i x) = ∑ x, F c.1 x := by
    apply sum_eq_single c.1
    · intro i _ hi
      exact sum_eq_zero (fun x _ => hOff i x (fun h => hi (congrArg Prod.fst h).symm))
    · simp
  have hRow : (∑ x, F c.1 x) = F c.1 c.2 := by
    apply sum_eq_single c.2
    · intro x _ hx
      exact hOff c.1 x (fun h => hx (congrArg Prod.snd h).symm)
    · simp
  change (edgeDifference value e) ^ 2 = ∑ i, ∑ x, F i x
  rw [hRows, hRow]
  unfold F
  rw [abs_edgeContribution, if_pos (show cellOf e = (c.1, c.2) from rfl), one_mul]
  cases e with
  | positive j x y =>
    have h : x + shift j = y := he
    simp [edgeDifference, Edge.source, Edge.target, cellEnergy, c, cellOf, h]
  | negative j x y =>
    have h : x + shift j = y := he
    simp only [edgeDifference, Edge.source, Edge.target, cellEnergy, c, cellOf, h]
    ring

/-- Expected load counts every traversal, so the energy can be summed by
cells even on paths that revisit vertices or edges. -/
theorem pathEnergy_sum_load (shift : I → G) (value : Sum G G → ℝ) (path : List (Edge I G))
    (hLegal : ∀ e ∈ path, e.valid shift) :
    pathEnergy value path = ∑ i, ∑ x, pathLoad path i x * cellEnergy shift value i x := by
  induction path with
  | nil => simp [pathEnergy, pathLoad]
  | cons e tail ih =>
    change (edgeDifference value e) ^ 2 + pathEnergy value tail =
      ∑ i, ∑ x, (|edgeContribution i x e| + pathLoad tail i x) * cellEnergy shift value i x
    rw [edgeEnergy_sum_load shift value e (hLegal e (List.mem_cons_self ..)),
      ih (fun f hf => hLegal f (List.mem_cons_of_mem _ hf))]
    simp only [add_mul, sum_add_distrib]

end ShiftEnergy

section ExpectedEnergy

open DenseExact

variable [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable {R C : Type*} [Fintype R] {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

private theorem expected_value_by_atoms {Ω V : Type*} [Fintype Ω] [Fintype V]
    (law : FiniteLaw Ω) (finish : Ω → V) (value : V → ℝ) :
    law.expect (fun p => value (finish p)) = ∑ x, law.probability (fun p => finish p = x) * value x := by
  change law.expect (value ∘ finish) = _
  rw [← law.expect_map finish value]
  unfold FiniteLaw.expect
  simp only [← FiniteLaw.probability_atom (law.map finish), FiniteLaw.probability_map]

omit [Fintype R] in
theorem MarginPathFamily.expected_path_energy (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (z : Sum R C) :
    (P.law z).expect (fun p => pathEnergy value (P.path z p)) =
      ∑ i, ∑ x, P.meanLoad z i x * cellEnergy shift value i x := by
  have hPath (p : Sample z) := pathEnergy_sum_load shift value (P.path z p) (P.valid z p)
  simp_rw [hPath, FiniteLaw.expect, mul_sum]
  rw [sum_comm (f := fun p i => ∑ x, (P.law z).weight p * (pathLoad (P.path z p) i x * cellEnergy shift value i x))]
  apply sum_congr rfl
  intro i _
  simp only [← mul_assoc, MarginPathFamily.meanLoad, FiniteLaw.expect, sum_mul]
  exact sum_comm

omit [Fintype I] [DecidableEq I] in
theorem MarginPathFamily.expected_row_gap (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (r : R)
    (hUniform : ∀ x, P.rowMass x = (∑ s : R, if row s = x then 1 else 0) / (Fintype.card R : ℝ)) :
    (P.law (.inl r)).expect (fun p => (value (.inl (row r)) - value (P.finish (.inl r) p)) ^ 2) =
      (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ) := by
  classical
  rw [expected_value_by_atoms (P.law (.inl r)) (P.finish (.inl r))
    (fun z => (value (.inl (row r)) - value z) ^ 2)]
  simp only [Fintype.sum_sum_type, P.row_probability, P.column_probability, zero_mul, sum_const_zero, add_zero]
  simp_rw [hUniform, div_mul_eq_mul_div, ← sum_div, sum_mul]
  apply congrArg (fun z : ℝ => z / (Fintype.card R : ℝ))
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp [ite_mul]

/-- Averaging the energies of all row paths charges congestion only to the
cells that the paths traverse. -/
theorem MarginPathFamily.row_pair_energy_bound_of_capacity (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (capacity : I → G → ℝ) {L : ℕ}
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hLoad : ∀ i x, (∑ r : R, P.meanLoad (.inl r) i x) ≤ capacity i x)
    (hUniform : ∀ x, P.rowMass x = (∑ s : R, if row s = x then 1 else 0) / (Fintype.card R : ℝ)) :
    (∑ r : R, (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ)) ≤
      (L : ℝ) * ∑ i, ∑ x, capacity i x * cellEnergy shift value i x := by
  have hPoint (r : R) :
      (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ) ≤
        (L : ℝ) * ∑ i, ∑ x, P.meanLoad (.inl r) i x * cellEnergy shift value i x := by
    rw [← P.expected_row_gap value r hUniform, ← P.expected_path_energy value (.inl r),
      ← FiniteLaw.expect_mul_left]
    exact (P.law (.inl r)).expect_le (fun p => trace_energy_bound value _ (P.traces (.inl r) p) (hLength r p))
  calc
    _ ≤ ∑ r : R, (L : ℝ) * ∑ i, ∑ x, P.meanLoad (.inl r) i x * cellEnergy shift value i x :=
      sum_le_sum (fun r _ => hPoint r)
    _ = (L : ℝ) * ∑ i, ∑ x, (∑ r : R, P.meanLoad (.inl r) i x) * cellEnergy shift value i x := by
      rw [← mul_sum]
      congr 1
      simp only [sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_comm)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun i _ => sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hLoad i x) (sq_nonneg _)))

theorem MarginPathFamily.row_pair_energy_bound (P : MarginPathFamily shift row col Sample)
    (value : Sum G G → ℝ) (μ : I → ℝ) {L : ℕ} {H : ℝ}
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hLoad : ∀ i x, (∑ r : R, P.meanLoad (.inl r) i x) ≤ H * μ i)
    (hUniform : ∀ x, P.rowMass x = (∑ s : R, if row s = x then 1 else 0) / (Fintype.card R : ℝ)) :
    (∑ r : R, (∑ s : R, (value (.inl (row r)) - value (.inl (row s))) ^ 2) / (Fintype.card R : ℝ)) ≤
      (L : ℝ) * H * ∑ i, ∑ x, μ i * cellEnergy shift value i x := by
  simpa only [mul_sum, mul_assoc] using
    P.row_pair_energy_bound_of_capacity value (fun i _ => H * μ i) hLength hLoad hUniform

end ExpectedEnergy

end Lax902677Proofs.Compact

end
