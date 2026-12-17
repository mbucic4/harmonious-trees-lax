import Lax902677Proofs.FiniteExpectations
import Mathlib.Analysis.MeanInequalities

/-! ## Weighted Greedy Hypergraph -/

section

/-! Weighted tripartite hypergraphs for the manuscript's greedy matching proof. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.WeightedGreedy

abbrev Vertex (V : Type*) := Fin 3 × V
abbrev Edge (V : Type*) := Fin 3 → V

structure State (V : Type*) where
  parts : Fin 3 → Finset V
  weight : Edge V → ℝ
  weight_nonneg : ∀ e, 0 ≤ weight e
  support : ∀ e, 0 < weight e → ∀ i, e i ∈ parts i

def endpoint {V : Type*} (e : Edge V) (i : Fin 3) : Vertex V := (i, e i)

section

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def State.vertices (A : State V) : Finset (Vertex V) := univ.filter (fun x => x.2 ∈ A.parts x.1)

@[simp] theorem State.mem_vertices (A : State V) (x : Vertex V) :
    x ∈ A.vertices ↔ x.2 ∈ A.parts x.1 := by simp [State.vertices]

def State.total (A : State V) : ℝ := ∑ e, A.weight e

def State.degree (A : State V) (x : Vertex V) : ℝ := ∑ e, if e x.1 = x.2 then A.weight e else 0

def State.codegree (A : State V) (x y : Vertex V) : ℝ :=
  ∑ e, if e x.1 = x.2 ∧ e y.1 = y.2 then A.weight e else 0

def State.error (A : State V) (d : ℝ) : ℝ := ∑ x ∈ A.vertices, (A.degree x - d)^2

theorem State.degree_nonneg (A : State V) (x : Vertex V) : 0 ≤ A.degree x :=
  sum_nonneg (fun e _ => by split_ifs <;> simp [A.weight_nonneg e])

theorem State.codegree_nonneg (A : State V) (x y : Vertex V) : 0 ≤ A.codegree x y :=
  sum_nonneg (fun e _ => by split_ifs <;> simp [A.weight_nonneg e])

theorem State.weight_le_degree (A : State V) (e : Edge V) (i : Fin 3) :
    A.weight e ≤ A.degree (endpoint e i) := by
  change A.weight e ≤ ∑ f : Edge V, if f i = e i then A.weight f else 0
  have h := single_le_sum
    (f := fun f : Edge V => if f i = e i then A.weight f else 0)
    (fun f _ => by split_ifs <;> simp [A.weight_nonneg]) (mem_univ e)
  rw [if_pos rfl] at h
  exact h

theorem State.vertices_card (A : State V) : A.vertices.card = ∑ i, (A.parts i).card := by
  rw [Finset.card_eq_sum_ones, State.vertices, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp

theorem State.sum_over_endpoints (A : State V) (e : Edge V) (he : ∀ i, e i ∈ A.parts i)
    (f : Vertex V → ℝ) :
    (∑ x ∈ A.vertices, if e x.1 = x.2 then f x else 0) = ∑ i, f (endpoint e i) := by
  rw [State.vertices, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  change (∑ y : V, if y ∈ A.parts i then (if e i = y then f (i,y) else 0) else 0) = f (i,e i)
  have h (y : V) : (if y ∈ A.parts i then (if e i = y then f (i,y) else 0) else 0) =
      (if e i = y then f (i,y) else 0) := by
    by_cases hy : e i = y
    · simp [← hy, he i]
    · simp [hy]
  simp_rw [h]
  simp only [sum_ite_eq, mem_univ, ite_true]

/-- The degree-biased law of one endpoint of a weighted random edge. -/
theorem State.sum_degree_mul (A : State V) (f : Vertex V → ℝ) :
    (∑ x ∈ A.vertices, A.degree x * f x) = ∑ e, A.weight e * ∑ i, f (endpoint e i) := by
  simp_rw [State.degree, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : 0 < A.weight e
  · rw [mul_sum]
    calc
      _ = A.weight e * ∑ x ∈ A.vertices, if e x.1 = x.2 then f x else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        split_ifs <;> simp
      _ = _ := by rw [A.sum_over_endpoints e (A.support e h), mul_sum]
  · have hZero := le_antisymm (le_of_not_gt h) (A.weight_nonneg e)
    simp [hZero]

theorem State.sum_degree (A : State V) :
    (∑ x ∈ A.vertices, A.degree x) = 3 * A.total := by
  have h := A.sum_degree_mul (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [State.total, mul_sum]
  simpa [mul_comm] using h

def State.erase (A : State V) (e : Edge V) : State V where
  parts i := (A.parts i).erase (e i)
  weight f := if ∀ i, f i ≠ e i then A.weight f else 0
  weight_nonneg f := by split_ifs <;> simp [A.weight_nonneg]
  support f hf i := by
    split_ifs at hf with h
    · exact mem_erase.2 ⟨h i, A.support f hf i⟩
    · exact (lt_irrefl 0 hf).elim

theorem State.erase_vertices_subset (A : State V) (e : Edge V) : (A.erase e).vertices ⊆ A.vertices :=
  fun x hx => (A.mem_vertices x).2 (mem_of_mem_erase (((A.erase e).mem_vertices x).1 hx))

omit [Fintype V] in
theorem State.erase_weight_le (A : State V) (e f : Edge V) : (A.erase e).weight f ≤ A.weight f := by
  change (if ∀ i, f i ≠ e i then A.weight f else 0) ≤ A.weight f
  split_ifs <;> simp [A.weight_nonneg]

theorem State.erase_codegree_le (A : State V) (e : Edge V) (x y : Vertex V) :
    (A.erase e).codegree x y ≤ A.codegree x y :=
  sum_le_sum (fun f _ => by split_ifs <;> simp [A.erase_weight_le])

private theorem other_positions (i j : Fin 3) : j ≠ i ↔ j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Edges through `x` lost after erasing `e`, counted only when hit away from `x`. -/
def State.loss (A : State V) (e : Edge V) (x : Vertex V) : ℝ :=
  ∑ f, if f x.1 = x.2 ∧ (f (x.1+1) = e (x.1+1) ∨ f (x.1+2) = e (x.1+2)) then A.weight f else 0

def State.doubleHit (A : State V) (e : Edge V) (x : Vertex V) : ℝ :=
  ∑ f, if f x.1 = x.2 ∧ f (x.1+1) = e (x.1+1) ∧ f (x.1+2) = e (x.1+2) then A.weight f else 0

theorem State.loss_formula (A : State V) (e : Edge V) (x : Vertex V) :
    A.loss e x = A.codegree x (endpoint e (x.1+1)) + A.codegree x (endpoint e (x.1+2)) - A.doubleHit e x := by
  simp only [State.loss, State.codegree, State.doubleHit, ← sum_add_distrib, ← sum_sub_distrib, endpoint]
  apply sum_congr rfl
  intro f _
  by_cases h0 : f x.1 = x.2 <;> by_cases h1 : f (x.1+1) = e (x.1+1) <;>
    by_cases h2 : f (x.1+2) = e (x.1+2) <;> simp [h0,h1,h2]

theorem State.loss_nonneg (A : State V) (e : Edge V) (x : Vertex V) : 0 ≤ A.loss e x :=
  sum_nonneg (fun f _ => by split_ifs <;> simp [A.weight_nonneg])

theorem State.loss_le (A : State V) (e : Edge V) (x : Vertex V) {r : ℝ}
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) : A.loss e x ≤ 2*r := by
  have hDouble : 0 ≤ A.doubleHit e x := sum_nonneg (fun f _ => by split_ifs <;> simp [A.weight_nonneg])
  have hNext := hCodegree x (endpoint e (x.1+1)) (by have := (other_positions x.1 (x.1+1)).2 (Or.inl rfl); exact this.symm)
  have hPrev := hCodegree x (endpoint e (x.1+2)) (by have := (other_positions x.1 (x.1+2)).2 (Or.inr rfl); exact this.symm)
  rw [A.loss_formula]
  linarith

theorem State.erase_degree (A : State V) (e : Edge V) {x : Vertex V}
    (hx : x ∈ (A.erase e).vertices) : (A.erase e).degree x = A.degree x - A.loss e x := by
  have hNe : x.2 ≠ e x.1 := (mem_erase.1 (((A.erase e).mem_vertices x).1 hx)).1
  simp only [State.degree, State.loss, ← sum_sub_distrib]
  apply sum_congr rfl
  intro f _
  by_cases hAt : f x.1 = x.2
  · have hNoHit : (∀ j, f j ≠ e j) ↔ f (x.1+1) ≠ e (x.1+1) ∧ f (x.1+2) ≠ e (x.1+2) := by
      refine ⟨fun h => ⟨h _, h _⟩, fun h j => ?_⟩
      by_cases hj : j = x.1
      · rw [hj, hAt]
        exact hNe
      · rcases (other_positions _ _).1 hj with hj | hj
        · simpa only [hj] using h.1
        · simpa only [hj] using h.2
    by_cases h1 : f (x.1+1) = e (x.1+1) <;> by_cases h2 : f (x.1+2) = e (x.1+2) <;>
      simp [State.erase, hAt, hNoHit, h1, h2]
  · simp [hAt]

omit [Fintype V] in
theorem State.erase_parts_card (A : State V) (e : Edge V) (he : 0 < A.weight e)
    (i : Fin 3) : ((A.erase e).parts i).card = (A.parts i).card - 1 :=
  card_erase_of_mem (A.support e he i)

end

end

end Lax902677Proofs.WeightedGreedy

end

/-! ## Weighted Greedy Moments -/

section

/-! Sampling moments of the degree-biased law of the compact greedy argument. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.WeightedGreedy

variable {V : Type*} [Fintype V]

noncomputable section

def State.average (A : State V) (f : Edge V → ℝ) : ℝ :=
  (∑ e, A.weight e * f e) / A.total

theorem State.total_nonneg (A : State V) : 0 ≤ A.total := sum_nonneg (fun e _ => A.weight_nonneg e)

theorem State.average_mono_support (A : State V) {f g : Edge V → ℝ}
    (h : ∀ e, 0 < A.weight e → f e ≤ g e) : A.average f ≤ A.average g := by
  apply div_le_div_of_nonneg_right _ A.total_nonneg
  apply sum_le_sum
  intro e _
  by_cases he : 0 < A.weight e
  · exact mul_le_mul_of_nonneg_left (h e he) he.le
  · have hZero := le_antisymm (le_of_not_gt he) (A.weight_nonneg e)
    simp [hZero]

theorem State.average_add (A : State V) (f g : Edge V → ℝ) :
    A.average (fun e => f e + g e) = A.average f + A.average g := by
  simp [State.average, mul_add, sum_add_distrib, add_div]

theorem State.average_sub (A : State V) (f g : Edge V → ℝ) :
    A.average (fun e => f e - g e) = A.average f - A.average g := by
  simp [State.average, mul_sub, sum_sub_distrib, sub_div]

theorem State.average_smul (A : State V) (c : ℝ) (f : Edge V → ℝ) :
    A.average (fun e => c * f e) = c * A.average f := by
  rw [State.average, State.average, ← mul_div_assoc, mul_sum]
  exact congrArg (· / A.total) (sum_congr rfl (fun _ _ => by ring))

theorem State.average_const (A : State V) (hTotal : A.total ≠ 0) (c : ℝ) :
    A.average (fun _ => c) = c := by
  rw [State.average, ← sum_mul, ← State.total, mul_comm, mul_div_cancel_right₀ _ hTotal]

theorem State.average_sum (A : State V) {I : Type*} (s : Finset I) (f : I → Edge V → ℝ) :
    A.average (fun e => ∑ i ∈ s, f i e) = ∑ i ∈ s, A.average (f i) := by
  simp only [State.average, mul_sum, sum_div]
  exact sum_comm

def State.vertexMean (A : State V) (f : Vertex V → ℝ) : ℝ :=
  A.average (fun e => (∑ i, f (endpoint e i)) / 3)

def State.pairMean (A : State V) (f : Vertex V → Vertex V → ℝ) : ℝ :=
  A.average (fun e => (∑ i : Fin 3, (f (endpoint e i) (endpoint e (i+1)) +
    f (endpoint e i) (endpoint e (i+2)))) / 6)

theorem State.pairMean_fst (A : State V) (f : Vertex V → ℝ) :
    A.pairMean (fun x _ => f x) = A.vertexMean f := by
  unfold State.pairMean State.vertexMean
  congr 1
  funext e
  rw [sum_add_distrib]
  ring

theorem State.pairMean_snd (A : State V) (f : Vertex V → ℝ) :
    A.pairMean (fun _ y => f y) = A.vertexMean f := by
  unfold State.pairMean State.vertexMean
  congr 1
  funext e
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change (f (endpoint e 1) + f (endpoint e 2) + (f (endpoint e 2) + f (endpoint e 0)) +
    (f (endpoint e 0) + f (endpoint e 1))) / 6 = _
  ring

theorem State.vertexMean_eq [DecidableEq V] (A : State V) (f : Vertex V → ℝ) :
    A.vertexMean f = (∑ x ∈ A.vertices, A.degree x * f x) / (3 * A.total) := by
  unfold State.vertexMean State.average
  simp only [← mul_div_assoc, ← sum_div, ← A.sum_degree_mul, div_div]

theorem State.vertexMean_const (A : State V) (hTotal : A.total ≠ 0) (c : ℝ) :
    A.vertexMean (fun _ => c) = c := by
  have h : (fun _ : Edge V => (∑ _i : Fin 3, c) / 3) = (fun _ => c) := by
    funext e
    rw [Fin.sum_univ_three]
    ring
  exact (congrArg A.average h).trans (A.average_const hTotal c)

theorem State.pairMean_add (A : State V) (f g : Vertex V → Vertex V → ℝ) :
    A.pairMean (fun x y => f x y + g x y) = A.pairMean f + A.pairMean g := by
  unfold State.pairMean
  rw [← A.average_add]
  congr 1
  funext e
  simp only [Fin.sum_univ_three]
  ring

theorem State.pairMean_smul (A : State V) (c : ℝ) (f : Vertex V → Vertex V → ℝ) :
    A.pairMean (fun x y => c * f x y) = c * A.pairMean f := by
  unfold State.pairMean
  rw [← A.average_smul]
  congr 1
  funext e
  simp only [Fin.sum_univ_three]
  ring

theorem State.vertexMean_inv_le [DecidableEq V] (A : State V) (hTotal : 0 < A.total) :
    A.vertexMean (fun x => (A.degree x)⁻¹) ≤ (A.vertices.card : ℝ) / (3 * A.total) := by
  rw [A.vertexMean_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (A.vertices.card : ℝ) = ∑ _x ∈ A.vertices, (1 : ℝ) by simp]
  exact sum_le_sum (fun x _ => by
    by_cases hx : A.degree x = 0
    · simp [hx]
    · rw [mul_inv_cancel₀ hx])

private theorem degree_amgm {x y m : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) :
    3 * m^2 ≤ x*y + m^3*x⁻¹ + m^3*y⁻¹ := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3) (p₁ := x*y) (p₂ := m^3*x⁻¹) (p₃ := m^3*y⁻¹)
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity) (by positivity) (by norm_num)
  rw [← Real.mul_rpow (by positivity : 0 ≤ x*y) (by positivity : 0 ≤ m^3*x⁻¹),
      ← Real.mul_rpow (by positivity : 0 ≤ x*y*(m^3*x⁻¹)) (by positivity : 0 ≤ m^3*y⁻¹)] at h
  rw [show x*y*(m^3*x⁻¹)*(m^3*y⁻¹) = m^6 by field_simp] at h
  have hRoot : (m ^ (6 : ℕ)) ^ (1/3 : ℝ) = m^2 := by
    calc
      _ = (m ^ (6 : ℝ)) ^ (1/3 : ℝ) := by norm_num
      _ = m ^ ((6 : ℝ)*(1/3)) := (Real.rpow_mul hm.le _ _).symm
      _ = m ^ (2 : ℝ) := by norm_num
      _ = _ := by norm_num
  rw [hRoot] at h
  linarith

/-- The product of the degrees of two randomly ordered endpoints is at least the
square of the mean degree. Zero-weight samples do not contribute to the law. -/
theorem State.pair_degree_product_ge [DecidableEq V] (A : State V) (hTotal : 0 < A.total)
    {m : ℝ} (hm : 0 < m) (hmass : (A.vertices.card : ℝ) * m = 3 * A.total) :
    m^2 ≤ A.pairMean (fun x y => A.degree x * A.degree y) := by
  have hInv : A.vertexMean (fun x => (A.degree x)⁻¹) ≤ m⁻¹ := by
    have h := A.vertexMean_inv_le hTotal
    rw [← hmass, div_mul_eq_div_div, div_self, one_div] at h
    · exact h
    · intro h0
      simp [h0] at hmass
      linarith
  have hInvScaled := mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ m^3)
  rw [show m^3*m⁻¹ = m^2 by field_simp] at hInvScaled
  have hPair : A.pairMean (fun _ _ => 3*m^2) ≤ A.pairMean (fun x y =>
      A.degree x*A.degree y + m^3*(A.degree x)⁻¹ + m^3*(A.degree y)⁻¹) := by
    unfold State.pairMean
    apply A.average_mono_support
    intro e he
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro i _
    have h (j : Fin 3) : 0 < A.degree (endpoint e j) := he.trans_le (A.weight_le_degree e j)
    exact add_le_add (degree_amgm (h i) (h (i+1)) hm) (degree_amgm (h i) (h (i+2)) hm)
  rw [A.pairMean_fst (fun _ => 3*m^2), A.vertexMean_const hTotal.ne', A.pairMean_add, A.pairMean_add,
    A.pairMean_smul, A.pairMean_smul, A.pairMean_fst, A.pairMean_snd] at hPair
  linarith

end

end Lax902677Proofs.WeightedGreedy

end

/-! ## Weighted Greedy Loss -/

section

/-! Expected degree losses when a weighted random edge is erased. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.WeightedGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

private theorem State.average_edge_hits (A : State V) (x : Vertex V) (P : Edge V → Edge V → Prop)
    [DecidableRel P] :
    A.average (fun e => ∑ f, if f x.1 = x.2 ∧ P e f then A.weight f else 0) =
      (∑ f, if f x.1 = x.2 then A.weight f * (∑ e, if P e f then A.weight e else 0) else 0) / A.total := by
  unfold State.average
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  by_cases hf : f x.1 = x.2
  · simp only [hf, true_and, ite_true]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  · simp [hf]

private theorem State.average_codegree (A : State V) (x : Vertex V) (j : Fin 3) :
    A.average (fun e => A.codegree x (endpoint e j)) =
      (∑ f, if f x.1 = x.2 then A.weight f * A.degree (endpoint f j) else 0) / A.total := by
  have h : A.average (fun e => A.codegree x (endpoint e j)) =
      (∑ f, if f x.1 = x.2 then A.weight f * (∑ e, if f j = e j then A.weight e else 0) else 0) / A.total :=
    A.average_edge_hits x (fun e f => f j = e j)
  apply h.trans
  congr 1
  apply sum_congr rfl
  intro f _
  split_ifs
  · congr 1
    apply sum_congr rfl
    intro e _
    simp [eq_comm, endpoint]
  · rfl

private theorem State.average_doubleHit (A : State V) (x : Vertex V) :
    A.average (fun e => A.doubleHit e x) =
      (∑ f, if f x.1 = x.2 then A.weight f * A.codegree (endpoint f (x.1+1)) (endpoint f (x.1+2)) else 0) /
        A.total := by
  simp only [State.doubleHit, State.codegree, endpoint]
  have h := A.average_edge_hits x (fun e f => f (x.1+1) = e (x.1+1) ∧ f (x.1+2) = e (x.1+2))
  rw [h]
  congr 1
  apply sum_congr rfl
  intro f _
  split_ifs
  · congr 1
    apply sum_congr rfl
    intro e _
    simp [eq_comm]
  · rfl

private theorem State.aggregate_incidence (A : State V) (c : Vertex V → ℝ) (g : Vertex V → Edge V → ℝ) :
    (∑ x ∈ A.vertices, c x * ((∑ f, if f x.1 = x.2 then A.weight f * g x f else 0) / A.total)) =
      A.average (fun f => ∑ i, c (endpoint f i) * g (endpoint f i) f) := by
  simp_rw [← mul_div_assoc]
  rw [← sum_div, State.average]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  by_cases hf : 0 < A.weight f
  · let H (x : Vertex V) := c x * g x f
    have h := congrArg (fun z : ℝ => A.weight f * z) (A.sum_over_endpoints f (A.support f hf) H)
    rw [mul_sum, mul_sum] at h
    apply Eq.trans _ h
    apply sum_congr rfl
    intro x _
    simp only [H]
    split_ifs <;> ring
  · have hZero := le_antisymm (le_of_not_gt hf) (A.weight_nonneg f)
    simp [hZero]

def State.hitCorrection (A : State V) (c : Vertex V → ℝ) : ℝ :=
  A.average (fun e => ∑ i : Fin 3, c (endpoint e i) * A.codegree (endpoint e (i+1)) (endpoint e (i+2)))

/-- The expected single hits count the six ordered pairs of endpoints. The
overlap term corrects edges hit at both neighbours of the marked vertex. -/
theorem State.loss_balance (A : State V) (c : Vertex V → ℝ) :
    (∑ x ∈ A.vertices, c x * A.average (fun e => A.loss e x)) =
      6 * A.pairMean (fun x y => c x * A.degree y) - A.hitCorrection c := by
  have hLoss (x : Vertex V) : A.average (fun e => A.loss e x) =
      A.average (fun e => A.codegree x (endpoint e (x.1+1))) +
      A.average (fun e => A.codegree x (endpoint e (x.1+2))) - A.average (fun e => A.doubleHit e x) := by
    rw [show (fun e => A.loss e x) = (fun e => A.codegree x (endpoint e (x.1+1)) +
        A.codegree x (endpoint e (x.1+2)) - A.doubleHit e x) from funext (fun e => A.loss_formula e x),
      A.average_sub, A.average_add]
  simp_rw [hLoss, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, A.average_codegree, A.average_doubleHit]
  rw [A.aggregate_incidence c (fun x f => A.degree (endpoint f (x.1+1))),
    A.aggregate_incidence c (fun x f => A.degree (endpoint f (x.1+2))),
    A.aggregate_incidence c (fun x f => A.codegree (endpoint f (x.1+1)) (endpoint f (x.1+2)))]
  unfold State.hitCorrection State.pairMean
  rw [← A.average_add, ← A.average_smul]
  congr 2
  funext e
  simp only [← sum_add_distrib, endpoint]
  ring

theorem State.hitCorrection_nonneg (A : State V) (c : Vertex V → ℝ) (hc : ∀ x, 0 ≤ c x) :
    0 ≤ A.hitCorrection c := by
  unfold State.hitCorrection State.average
  exact div_nonneg (sum_nonneg (fun e _ => mul_nonneg (A.weight_nonneg e)
    (sum_nonneg (fun i _ => mul_nonneg (hc _) (A.codegree_nonneg _ _))))) A.total_nonneg

theorem State.hitCorrection_upper (A : State V) (c : Vertex V → ℝ) {r : ℝ}
    (hc : ∀ x, c x ≤ A.degree x)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) :
    A.hitCorrection c ≤ 3 * r * A.vertexMean A.degree := by
  unfold State.hitCorrection State.vertexMean
  rw [← A.average_smul]
  apply A.average_mono_support
  intro e _
  calc
    _ ≤ ∑ i : Fin 3, A.degree (endpoint e i) * r := by
      apply sum_le_sum
      intro i _
      have hNe : i+1 ≠ i+2 := by fin_cases i <;> decide
      exact mul_le_mul (hc _) (hCodegree _ _ hNe) (A.codegree_nonneg _ _) (A.degree_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

theorem State.total_expected_loss_le (A : State V) :
    (∑ x ∈ A.vertices, A.average (fun e => A.loss e x)) ≤ 6 * A.vertexMean A.degree := by
  have h := A.loss_balance (fun _ => 1)
  simp only [one_mul, A.pairMean_snd] at h
  linarith [A.hitCorrection_nonneg (fun _ => 1) (fun _ => zero_le_one)]

end

end Lax902677Proofs.WeightedGreedy

end

/-! ## Weighted Greedy Potential -/

section

/-! One step of the weighted greedy potential bound in the manuscript. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.WeightedGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def targetDegree (n t : ℕ) : ℝ := (t : ℝ)^2 / n

def State.mean (A : State V) (t : ℕ) : ℝ := A.total / t

theorem State.error_nonneg (A : State V) (d : ℝ) : 0 ≤ A.error d :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem State.vertices_card_eq (A : State V) {t : ℕ} (hParts : ∀ i, (A.parts i).card = t) :
    A.vertices.card = 3*t := by simp [A.vertices_card, hParts]

omit [DecidableEq V] in
theorem State.mean_mass (A : State V) {t : ℕ} (ht : 0 < t) : (t : ℝ) * A.mean t = A.total := by
  rw [State.mean, mul_comm (t : ℝ), div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]

theorem State.sum_degree_sub (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    (d : ℝ) : (∑ x ∈ A.vertices, (A.degree x - d)) = 3*(t : ℝ)*(A.mean t - d) := by
  rw [sum_sub_distrib, A.sum_degree, sum_const, nsmul_eq_mul, A.vertices_card_eq hParts,
    Nat.cast_mul, Nat.cast_ofNat, ← A.mean_mass ht]
  ring

theorem State.error_decompose (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    (d : ℝ) : A.error d = A.error (A.mean t) + 3*(t : ℝ)*(A.mean t - d)^2 := by
  have hPoint (x : Vertex V) : (A.degree x - d)^2 = (A.degree x - A.mean t)^2 +
      (2*(A.mean t - d)) * (A.degree x - A.mean t) + (A.mean t - d)^2 := by ring
  simp_rw [State.error, hPoint, sum_add_distrib, ← mul_sum]
  rw [A.sum_degree_sub ht hParts, sub_self, mul_zero, mul_zero, add_zero,
    sum_const, nsmul_eq_mul, A.vertices_card_eq hParts, Nat.cast_mul, Nat.cast_ofNat]

theorem State.mean_bounds (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    {d : ℝ} (hd : 0 < d) (hError : A.error d ≤ (t : ℝ)*d^2/2) :
    d/2 ≤ A.mean t ∧ A.mean t ≤ 2*d ∧ A.error (A.mean t) ≤ A.error d := by
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  have hD := A.error_decompose ht hParts d
  have hSq : 3*(t : ℝ)*(A.mean t-d)^2 ≤ (t : ℝ)*(d^2/2) := by
    linarith [A.error_nonneg (A.mean t)]
  have hCancel : 3*(A.mean t-d)^2 ≤ d^2/2 :=
    le_of_mul_le_mul_left (by simpa only [mul_assoc, mul_left_comm] using hSq) htReal
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (A.mean t-d/2)]
  · nlinarith [sq_nonneg (A.mean t-2*d)]
  · rw [hD]
    exact le_add_of_nonneg_right (by positivity)

theorem State.vertexMean_degree (A : State V) {t : ℕ} (ht : 0 < t) (hParts : ∀ i, (A.parts i).card = t)
    (hm : 0 < A.mean t) :
    A.vertexMean A.degree = A.mean t + A.error (A.mean t) / (3*(t : ℝ)*A.mean t) := by
  rw [A.vertexMean_eq]
  simp_rw [← pow_two]
  rw [show (∑ x ∈ A.vertices, A.degree x ^ 2) = A.error 0 by simp [State.error]]
  rw [A.error_decompose ht hParts, sub_zero, add_div, ← A.mean_mass ht]
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [ht', hm.ne']; ring

omit [DecidableEq V] in
private theorem State.average_square_shift (A : State V) (hTotal : 0 < A.total)
    (c l : ℝ) (f : Edge V → ℝ) :
    A.average (fun e => (c + l - f e)^2) =
      c^2 + (2*l)*c - 2*c*A.average f + A.average (fun e => (l - f e)^2) := by
  rw [show (fun e => (c + l - f e)^2) = (fun e => (c^2 + (2*l)*c) - (2*c)*f e + (l-f e)^2)
    from funext (fun e => by ring), A.average_add, A.average_sub, A.average_const hTotal.ne', A.average_smul]

theorem State.average_erase_error_le (A : State V) (hTotal : 0 < A.total) (d l : ℝ) :
    A.average (fun e => (A.erase e).error (d - l)) ≤ A.error d +
      (2*l)*(∑ x ∈ A.vertices, (A.degree x-d)) -
      2*(∑ x ∈ A.vertices, (A.degree x-d) * A.average (fun e => A.loss e x)) +
      (∑ x ∈ A.vertices, A.average (fun e => (l - A.loss e x)^2)) := by
  have hPoint (e : Edge V) : (A.erase e).error (d-l) ≤ ∑ x ∈ A.vertices, (A.degree x-d + l - A.loss e x)^2 := by
    calc
      _ = ∑ x ∈ (A.erase e).vertices, (A.degree x-d + l - A.loss e x)^2 := by
        apply sum_congr rfl
        intro x hx
        rw [A.erase_degree e hx]
        ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (A.erase_vertices_subset e) (fun x _ _ => sq_nonneg _)
  apply (A.average_mono_support (fun e _ => hPoint e)).trans_eq
  rw [A.average_sum]
  simp_rw [A.average_square_shift hTotal]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have hLinear : (∑ x ∈ A.vertices, 2 * (A.degree x-d) * A.average (fun e => A.loss e x)) =
      2*(∑ x ∈ A.vertices, (A.degree x-d) * A.average (fun e => A.loss e x)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hLinear]
  rfl

theorem State.average_loss_square_le (A : State V) (hTotal : 0 < A.total) {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) :
    (∑ x ∈ A.vertices, A.average (fun e => (l - A.loss e x)^2)) ≤
      (A.vertices.card : ℝ)*l^2 + 12*r*A.vertexMean A.degree := by
  have hPoint (x : Vertex V) :
      A.average (fun e => (l-A.loss e x)^2) ≤ l^2+(2*r)*A.average (fun e => A.loss e x) := by
    rw [← A.average_const hTotal.ne' (l^2), ← A.average_smul, ← A.average_add]
    apply A.average_mono_support
    intro e _
    have hL := A.loss_nonneg e x
    have hMax := A.loss_le e x hCodegree
    nlinarith [mul_nonneg hl hL, mul_nonneg hL (sub_nonneg.2 hMax)]
  calc
    _ ≤ ∑ x ∈ A.vertices, (l^2+(2*r)*A.average (fun e => A.loss e x)) := sum_le_sum (fun x _ => hPoint x)
    _ = (A.vertices.card : ℝ)*l^2 + (2*r)*(∑ x ∈ A.vertices, A.average (fun e => A.loss e x)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left A.total_expected_loss_le (by positivity : 0 ≤ 2*r)
      linarith

theorem State.average_pair_centered (A : State V) (d : ℝ) :
    A.pairMean (fun x y => (A.degree x-d)*A.degree y) =
      A.pairMean (fun x y => A.degree x*A.degree y) - d*A.vertexMean A.degree := by
  apply eq_sub_iff_add_eq.2
  rw [← A.pairMean_snd A.degree, ← A.pairMean_smul, ← A.pairMean_add]
  exact congrArg A.pairMean (funext (fun _ => funext (fun _ => by ring)))

omit [DecidableEq V] in
theorem State.exists_supported_le_average (A : State V) (hTotal : 0 < A.total) (f : Edge V → ℝ) :
    ∃ e, 0 < A.weight e ∧ f e ≤ A.average f := by
  classical
  let E := univ.filter (fun e => 0 < A.weight e)
  have hNonempty : E.Nonempty := by
    by_contra hn
    have hZero (e : Edge V) : A.weight e = 0 := by
      refine le_antisymm (le_of_not_gt (fun he => hn ⟨e, mem_filter.2 ⟨mem_univ _, he⟩⟩)) (A.weight_nonneg e)
    simp [State.total, hZero] at hTotal
  obtain ⟨e, he, hMin⟩ := exists_min_image E f hNonempty
  refine ⟨e, (mem_filter.1 he).2, ?_⟩
  rw [← A.average_const hTotal.ne' (f e)]
  exact A.average_mono_support (fun e' he' => hMin e' (mem_filter.2 ⟨mem_univ _, he'⟩))

theorem targetDegree_drop {n t : ℕ} (ht : 0 < t) :
    targetDegree n t - targetDegree n (t-1) = (2*(t : ℝ)-1)/n := by
  unfold targetDegree
  rw [Nat.cast_sub ht, Nat.cast_one]
  ring

/-- The quantitative weighted greedy step. The term from the exact drop
`(2t-1)/n` is included in the absolute constant. -/
theorem State.greedy_step (A : State V) {n t : ℕ} (ht : 0 < t) (hTN : t ≤ n)
    (hParts : ∀ i, (A.parts i).card = t) {r : ℝ} (hr : 1 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r)
    (hError : A.error (targetDegree n t) ≤ (t : ℝ)*(targetDegree n t)^2/2) :
    ∃ e, 0 < A.weight e ∧ (A.erase e).error (targetDegree n (t-1)) ≤
      (1+8/(t : ℝ))*A.error (targetDegree n t) + 100*r*targetDegree n t := by
  let d := targetDegree n t
  let l := d-targetDegree n (t-1)
  let m := A.mean t
  let variance := A.error m
  let c (x : Vertex V) := A.degree x-d
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hnR : 0 < (n : ℝ) := by exact_mod_cast ht.trans_le hTN
  have hRatio : (t : ℝ)/(n : ℝ) ≤ 1 := (div_le_one hnR).2 (by exact_mod_cast hTN)
  have hT1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hd : 0 < d := by dsimp [d, targetDegree]; positivity
  obtain ⟨hmL, hmU, hVariance⟩ := A.mean_bounds ht hParts hd hError
  have hm : 0 < m := by dsimp [m]; linarith
  have hMass : (t : ℝ)*m = A.total := A.mean_mass ht
  have hTotal : 0 < A.total := hMass ▸ mul_pos htR hm
  have hlEq : l = (2*(t : ℝ)-1)/n := targetDegree_drop ht
  have hl : 0 ≤ l := by rw [hlEq]; exact div_nonneg (by linarith) hnR.le
  have hlU : l ≤ 2*(t : ℝ)/n := by rw [hlEq]; exact div_le_div_of_nonneg_right (by linarith) hnR.le
  have hLd : (3*(t : ℝ))*l^2 ≤ 12*d := by
    calc
      _ ≤ (3*(t : ℝ))*(2*(t : ℝ)/n)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlU 2) (by positivity)
      _ = 12*d*((t : ℝ)/n) := by dsimp only [d, targetDegree]; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatio (show 0 ≤ 12*d by positivity)
  have hDExpectation : A.vertexMean A.degree = m + variance / (3*(t : ℝ)*m) := A.vertexMean_degree ht hParts hm
  have hDegAvg : A.vertexMean A.degree ≤ 7*d/3 := by
    have hErr : variance ≤ (t : ℝ)*d^2/2 := hVariance.trans hError
    have hML : d/2 ≤ m := hmL
    have hMU : m ≤ 2*d := hmU
    have hVScale : variance / (3*(t : ℝ)*m) ≤ d/3 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_left hML (show 0 ≤ (t : ℝ)*d by positivity)
      linarith
    linarith
  have hMass3 : (A.vertices.card : ℝ)*m = 3*A.total := by
    rw [A.vertices_card_eq hParts, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, hMass]
  have hProduct := A.pair_degree_product_ge hTotal hm hMass3
  have hPair : m^2 - d*A.vertexMean A.degree ≤ A.pairMean (fun x y => c x*A.degree y) := by
    rw [show (fun x y => c x*A.degree y) = (fun x y => (A.degree x-d)*A.degree y) from rfl,
      A.average_pair_centered]
    exact sub_le_sub_right hProduct _
  have hCorr := A.hitCorrection_upper c (fun x => sub_le_self _ hd.le) hCodegree
  have hSquare := A.average_loss_square_le hTotal hl (by linarith : 0 ≤ r) hCodegree
  rw [A.vertices_card_eq hParts, Nat.cast_mul, Nat.cast_ofNat] at hSquare
  have hA := A.average_erase_error_le hTotal d l
  rw [A.sum_degree_sub ht hParts, A.loss_balance c, show d-l = targetDegree n (t-1) by dsimp [l]; ring] at hA
  have hLoss : A.average (fun e => (A.erase e).error (targetDegree n (t-1))) ≤
      A.error d + 6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree) + 12*d + 18*r*A.vertexMean A.degree := by
    change A.average (fun e => (A.erase e).error (targetDegree n (t-1))) ≤ _ at hA
    linarith
  have hCancel : 6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree) =
      -12*(m-d)^2 + (4*d/((t : ℝ)*m))*variance + (6*(t : ℝ)/n)*(d-m) := by
    rw [hlEq, hDExpectation]
    dsimp only [d, targetDegree]
    field_simp [hnR.ne', htR.ne', hm.ne']; ring
  have hVScale : (4*d/((t : ℝ)*m))*variance ≤ (8/(t : ℝ))*A.error d := by
    have hCoeff : (4*d/((t : ℝ)*m)) ≤ 8/(t : ℝ) := by
      rw [mul_comm (t : ℝ) m, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ hm).2 (by change d/2 ≤ m at hmL; linarith)) htR.le
    exact mul_le_mul hCoeff hVariance (A.error_nonneg m) (by positivity)
  have hRemainder : (6*(t : ℝ)/n)*(d-m) ≤ 6*d := by
    have hCoeff : 6*(t : ℝ)/n ≤ 6 := by rw [mul_div_assoc]; linarith
    exact (mul_le_mul_of_nonneg_left (sub_le_self d hm.le) (by positivity)).trans
      (by simpa only [mul_comm d] using mul_le_mul_of_nonneg_right hCoeff hd.le)
  have hLoss' : A.average (fun e => (A.erase e).error (targetDegree n (t-1))) ≤
      (1+8/(t : ℝ))*A.error d + 100*r*d := by
    have hFull := hLoss
    rw [show A.error d + 6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree) =
      A.error d + (6*(t : ℝ)*l*(m-d) - 12*(m^2-d*A.vertexMean A.degree)) by ring, hCancel] at hFull
    have hDeg := mul_le_mul_of_nonneg_left hDegAvg (show 0 ≤ 18*r by positivity)
    nlinarith [sq_nonneg (m-d), mul_le_mul_of_nonneg_right hr hd.le]
  obtain ⟨e, he, heAvg⟩ := A.exists_supported_le_average hTotal (fun e => (A.erase e).error (targetDegree n (t-1)))
  exact ⟨e, he, heAvg.trans hLoss'⟩

end

end Lax902677Proofs.WeightedGreedy

end

/-! ## Weighted Greedy Iteration -/

section

/-! Iterate the weighted greedy estimate down to the prescribed remainder size. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.WeightedGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

structure State.SupportedMatching (A : State V) (M : Finset (Edge V)) : Prop where
  positive : ∀ e ∈ M, 0 < A.weight e
  distinct : ∀ i, Set.InjOn (fun e : Edge V => e i) (M : Set (Edge V))

theorem State.SupportedMatching.insert_of_erase {A : State V} {e : Edge V} {M : Finset (Edge V)}
    (hM : (A.erase e).SupportedMatching M) (he : 0 < A.weight e) :
    A.SupportedMatching (insert e M) ∧ (insert e M).card = M.card+1 := by
  have hAvoid (f : Edge V) (hf : f ∈ M) (i : Fin 3) : f i ≠ e i :=
    (mem_erase.1 ((A.erase e).support f (hM.positive f hf) i)).1
  have hFresh : e ∉ M := fun h => hAvoid e h 0 rfl
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem hFresh⟩
  · intro f hf
    rcases mem_insert.1 hf with rfl | hf
    · exact he
    · exact (hM.positive f hf).trans_le (A.erase_weight_le e f)
  · intro i f hf g hg hfg
    change f ∈ insert e M at hf
    change g ∈ insert e M at hg
    rcases mem_insert.1 hf with hfe | hf
    · subst f
      rcases mem_insert.1 hg with hge | hg
      · exact hge.symm
      · exact (hAvoid g hg i hfg.symm).elim
    · rcases mem_insert.1 hg with hge | hg
      · subst g
        exact (hAvoid f hf i hfg).elim
      · exact hM.distinct i hf hg hfg

private theorem step_scale {u : ℝ} (hu : 1 < u) : (u-1)^8*(1+8/u) ≤ u^8 := by
  let a := u-1
  have ha : 0 < a := sub_pos.2 hu
  have huPos : 0 < u := by linarith
  have hDiv : 8/u ≤ (8 : ℝ)*a⁻¹ := by
    rw [div_eq_mul_inv (8 : ℝ) u]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (by dsimp [a]; linarith)) (by norm_num)
  have hPower : 1 + 8*a⁻¹ ≤ (1+a⁻¹)^8 := by
    have hInv : (-2 : ℝ) ≤ a⁻¹ := (by norm_num : (-2 : ℝ) ≤ 0).trans (inv_nonneg.mpr ha.le)
    simpa only [Nat.cast_ofNat] using one_add_mul_le_pow hInv 8
  change a^8*(1+8/u) ≤ u^8
  calc
    _ ≤ a^8*(1+8*a⁻¹) := mul_le_mul_of_nonneg_left (add_le_add_right hDiv 1) (by positivity)
    _ ≤ a^8*(1+a⁻¹)^8 := mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = u^8 := by
      rw [← mul_pow, mul_add, mul_one, mul_inv_cancel₀ ha.ne']
      simp [a]

private theorem scale_error_normalization (n u : ℕ) (hn : 0 < n) :
    (u : ℝ)^8 * ((u : ℝ)*(targetDegree n u)^2/2) = (u : ℝ)^13/(2*(n : ℝ)^2) := by
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold targetDegree
  field_simp [hnReal]

set_option maxHeartbeats 700000 in
/-- A sufficient initial potential bound for a supported matching which misses
exactly `cutoff` vertices of each part. -/
theorem State.greedy_to_cutoff (initial : State V) {n s cutoff : ℕ}
    (hCut : 0 < cutoff) (hCS : cutoff ≤ s) (hSN : s ≤ n)
    (hParts : ∀ i, (initial.parts i).card = s) {r : ℝ} (hr : 1 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → initial.codegree x y ≤ r)
    (hInit : (s : ℝ)^8 * (initial.error (targetDegree n s) + 100*r*targetDegree n s*(s : ℝ)) ≤
      (cutoff : ℝ)^13/(2*(n : ℝ)^2)) :
    ∃ M : Finset (Edge V), initial.SupportedMatching M ∧ M.card = s-cutoff := by
  let D := targetDegree n s
  let budget (u : ℕ) : ℝ := (s : ℝ)^8 * (initial.error D + 100*r*D*((s-u : ℕ) : ℝ))
  have hn : 0 < n := (hCut.trans_le hCS).trans_le hSN
  have hDR : 0 ≤ D := by unfold D targetDegree; positivity
  have hrR : 0 ≤ r := by linarith
  have hBudget (u : ℕ) (hu : cutoff ≤ u) : budget u ≤ (u : ℝ)^8 * ((u : ℝ)*(targetDegree n u)^2/2) := by
    rw [scale_error_normalization n u hn]
    apply le_trans _ (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg cutoff) (by exact_mod_cast hu) 13) (by positivity))
    apply le_trans _ hInit
    unfold budget
    gcongr
    exact_mod_cast Nat.sub_le s u
  have finish : ∀ u : ℕ, cutoff ≤ u → u ≤ s → ∀ A : State V,
      (∀ i, (A.parts i).card = u) →
      (∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) →
      (u : ℝ)^8 * A.error (targetDegree n u) ≤ budget u →
      ∃ M : Finset (Edge V), A.SupportedMatching M ∧ M.card = u-cutoff := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hCutU hUS A hPartU hCodeU hEnergy
      by_cases heq : u = cutoff
      · exact ⟨∅, ⟨by simp, fun i => by simp [Set.InjOn]⟩, by simp [heq]⟩
      have hu : 0 < u := hCut.trans_le hCutU
      have huTwo : 1 < u := by omega
      have hUReal : 0 < (u : ℝ) := by exact_mod_cast hu
      have hUN : u ≤ n := hUS.trans hSN
      let d := targetDegree n u
      have hD : d ≤ D := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg u) (by exact_mod_cast hUS) 2) (by positivity)
      have hdR : 0 ≤ d := by unfold d targetDegree; positivity
      have hErr : A.error d ≤ (u : ℝ)*d^2/2 :=
        le_of_mul_le_mul_left (hEnergy.trans (hBudget u hCutU)) (by positivity)
      obtain ⟨e, he, hStep⟩ := A.greedy_step hu hUN hPartU hr hCodeU hErr
      have hNewParts (i : Fin 3) : ((A.erase e).parts i).card = u-1 := by
        rw [A.erase_parts_card e he, hPartU]
      have hNewCodes (x y : Vertex V) (hxy : x.1 ≠ y.1) : (A.erase e).codegree x y ≤ r :=
        (A.erase_codegree_le e x y).trans (hCodeU x y hxy)
      have hScale : ((u-1 : ℕ) : ℝ)^8*(1+8/(u : ℝ)) ≤ (u : ℝ)^8 := by
        rw [Nat.cast_sub hu, Nat.cast_one]
        exact step_scale (by exact_mod_cast huTwo)
      have hTerm : ((u-1 : ℕ) : ℝ)^8*(100*r*d) ≤ (s : ℝ)^8*(100*r*D) := by
        gcongr
        exact_mod_cast (Nat.sub_le u 1).trans hUS
      have hNewEnergy : ((u-1 : ℕ) : ℝ)^8 * (A.erase e).error (targetDegree n (u-1)) ≤ budget (u-1) := by
        calc
          _ ≤ ((u-1 : ℕ) : ℝ)^8*((1+8/(u : ℝ))*A.error d + 100*r*d) :=
            mul_le_mul_of_nonneg_left hStep (by positivity)
          _ ≤ (u : ℝ)^8*A.error d + (s : ℝ)^8*(100*r*D) := by
            rw [mul_add, ← mul_assoc]
            exact add_le_add (mul_le_mul_of_nonneg_right hScale (A.error_nonneg d)) hTerm
          _ ≤ budget u + (s : ℝ)^8*(100*r*D) := add_le_add hEnergy le_rfl
          _ = _ := by
            unfold budget
            rw [show s-(u-1) = (s-u)+1 by omega, Nat.cast_add, Nat.cast_one]
            ring
      obtain ⟨M, hM, hCard⟩ := ih (u-1) (by omega) (by omega) (by omega) (A.erase e) hNewParts hNewCodes hNewEnergy
      obtain ⟨hMatch, hMatchCard⟩ := hM.insert_of_erase he
      exact ⟨insert e M, hMatch, by omega⟩
  exact finish s hCS le_rfl initial hParts hCodegree (by simp [budget, D])

/-- The normalised initial error condition in the manuscript. -/
theorem State.greedy_to_cutoff_normalized (A : State V) {n s cutoff : ℕ}
    (hCut : 0 < cutoff) (hCS : cutoff ≤ s) (hSN : s ≤ n)
    (hParts : ∀ i, (A.parts i).card = s) {r : ℝ} (hr : 1 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r)
    (hInit : ((s : ℝ)/(cutoff : ℝ))^13 *
      (A.error (targetDegree n s)/((s : ℝ)*(targetDegree n s)^2) + 100*r/targetDegree n s) ≤ 1/2) :
    ∃ M : Finset (Edge V), A.SupportedMatching M ∧ M.card = s-cutoff := by
  have hPosS : 0 < (s : ℝ) := by exact_mod_cast hCut.trans_le hCS
  have hPosN : 0 < (n : ℝ) := by exact_mod_cast (hCut.trans_le hCS).trans_le hSN
  have hPosC : 0 < (cutoff : ℝ) := by exact_mod_cast hCut
  apply A.greedy_to_cutoff hCut hCS hSN hParts hr hCodegree
  have hMul := mul_le_mul_of_nonneg_left hInit (show 0 ≤ (cutoff : ℝ)^13/(n : ℝ)^2 by positivity)
  refine le_trans (le_of_eq ?_) (hMul.trans (le_of_eq ?_))
  · unfold targetDegree
    field_simp [hPosS.ne', hPosN.ne', hPosC.ne'] <;> ring
  · ring

end

end Lax902677Proofs.WeightedGreedy

end
