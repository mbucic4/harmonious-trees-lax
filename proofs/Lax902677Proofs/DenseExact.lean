import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset Filter
open scoped BigOperators symmDiff Topology

namespace Lax902677Proofs.DenseExact

noncomputable section

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ x, 0 ≤ weight x
  total : (∑ x, weight x) = 1

def FiniteLaw.probability {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then μ.weight x else 0

def FiniteLaw.product {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ i, Fintype (β i)] (μ : ∀ i, FiniteLaw (β i)) : FiniteLaw (∀ i, β i) where
  weight x := ∏ i, (μ i).weight (x i)
  nonnegative x := prod_nonneg (fun i _ => (μ i).nonnegative (x i))
  total := by rw [← Fintype.prod_sum]; simp only [(μ _).total, prod_const_one]

def FiniteLaw.map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : FiniteLaw Ω)
    (f : Ω → Ω') : FiniteLaw Ω' := by
  classical
  refine ⟨fun y => ∑ x, if f x = y then μ.weight x else 0, ?_, ?_⟩
  · intro y
    exact sum_nonneg (fun x _ => by split; exact μ.nonnegative _; exact le_refl 0)
  · rw [sum_comm]
    simpa using μ.total

@[simp] theorem FiniteLaw.probability_map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (μ : FiniteLaw Ω) (f : Ω → Ω') (E : Ω' → Prop) :
    (μ.map f).probability E = μ.probability (fun x => E (f x)) := by
  classical
  unfold FiniteLaw.probability FiniteLaw.map
  have hTerm (y : Ω') :
      (if E y then ∑ x, if f x = y then μ.weight x else 0 else 0) =
        ∑ x, if f x = y then (if E y then μ.weight x else 0) else 0 := by
    by_cases hy : E y
    · simp [hy]
    · simp [hy]
  simp_rw [hTerm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y, if y = f x then (if E (f x) then μ.weight x else 0) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases h : f x = y
      · subst y; simp
      · simp [h, Ne.symm h]
    _ = _ := by simp

abbrev Triple (G : Type*) := Fin 3 → Finset G

def differenceSize {G : Type*} [DecidableEq G] (A B : Triple G) : ℕ :=
  ∑ i, (A i ∆ B i).card

def PerfectZeroSumMatching {G : Type*} [AddCommGroup G] (A : Triple G) : Prop :=
  ∃ (m₁ : A 0 ≃ A 1) (m₂ : A 0 ≃ A 2), ∀ x : A 0,
    (x : G) + (m₁ x : G) + (m₂ x : G) = 0

def Robust {G : Type*} [DecidableEq G] [AddCommGroup G] (R : Triple G) (r : ℝ) : Prop :=
  ∀ A : Triple G, (A 0).card = (A 1).card → (A 0).card = (A 2).card →
    (differenceSize R A : ℝ) ≤ r →
    (∑ i, ∑ x ∈ A i, x) = 0 → (∀ i, 0 ∉ A i) →
    PerfectZeroSumMatching A

def independentSet {G Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Ω]
    (μ : FiniteLaw Ω) (S : Ω → Finset G) (p : ℝ) : Prop :=
  ∀ A : Finset G, μ.probability (fun ω => S ω = A) =
    p ^ A.card * (1 - p) ^ (Fintype.card G - A.card)

abbrev InversionOrbit (G : Type*) [Neg G] [DecidableEq G] :=
  { s : Finset G // ∃ x : G, s = {x, -x} }

noncomputable instance {G : Type*} [Neg G] [DecidableEq G] [Fintype G] : Fintype (InversionOrbit G) :=
  Fintype.ofFinite _

def inversionOrbit {G : Type*} [Neg G] [DecidableEq G] (x : G) : InversionOrbit G :=
  ⟨{x, -x}, ⟨x, rfl⟩⟩

def orbitSet {G : Type*} [Neg G] [DecidableEq G] [Fintype G]
    (labels : InversionOrbit G → Option (Fin 3)) (i : Fin 3) : Finset G :=
  univ.filter fun x => labels (inversionOrbit x) = some i

def slightlyIndependent {G Ω : Type*} [Neg G] [Fintype G] [DecidableEq G] [Fintype Ω]
    (μ : FiniteLaw Ω) (sets : Ω → Triple G) (q : ℝ) : Prop :=
  ∃ joint : FiniteLaw (Ω × (InversionOrbit G → Option (Fin 3))),
    (∀ x, joint.probability (fun y => y.1 = x) = μ.weight x) ∧
    (∀ lab : InversionOrbit G → Option (Fin 3), joint.probability (fun y => y.2 = lab) =
      ∏ o, if lab o = none then 1 - 3 * q else q) ∧
    (∀ y, 0 < joint.weight y → ∀ i, orbitSet y.2 i ⊆ sets y.1 i)

def hpRadius (n : ℕ) (q : ℝ) : ℝ :=
  (n : ℝ) * (q / Real.log (n : ℝ)) ^ (10 ^ 17 : ℕ)

/-- Cyclic specialization of Theorem 4.3 in arXiv:2204.09666v3. Used as an
explicit dependency of the dense-exact reduction. -/
def CyclicRandomHallPaige43 : Prop :=
  ∀ (p q : ℕ → ℝ) (law : ∀ n, FiniteLaw (Triple (ZMod (n + 1)))),
    (∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ q n) →
    (∀ᶠ n : ℕ in atTop, (∀ i, independentSet (law n) (fun R => R i) (p n)) ∧
      slightlyIndependent (law n) id (q n)) →
    Tendsto (fun n => (law n).probability (fun R => Robust R (hpRadius (n + 1) (q n)))) atTop (𝓝 1)

def exteriorWeight (p : ℝ) (i : Fin 3) : ℝ :=
  if i = 0 then 1 - 2 * p else p

def bernoulliWeight (p : ℝ) (z : Bool) : ℝ := if z then p else 1 - p

def firstWeight (p : ℝ) (a : Fin 3 × Bool) : ℝ :=
  exteriorWeight p a.1 * bernoulliWeight p a.2

def secondWeight (p : ℝ) (a : Fin 5) : ℝ :=
  if a = 0 then 1 - 5 * p / 2 else if a = 1 then p else p / 2

def firstContains (i : Fin 3) (a : Fin 3 × Bool) : Prop :=
  if i = 0 then a.1 = 1 else if i = 1 then a.1 = 2 else a.2 = true

def secondContains (i : Fin 3) (a : Fin 5) : Prop :=
  if i = 0 then a = 1 else if i = 1 then a = 2 ∨ a = 4 else a = 3 ∨ a = 4

def firstLaw (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) : FiniteLaw (Fin 3 × Bool) where
  weight := firstWeight p
  nonnegative x := by
    unfold firstWeight exteriorWeight bernoulliWeight
    split <;> split <;> exact mul_nonneg (by linarith) (by linarith)
  total := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, firstWeight, exteriorWeight, bernoulliWeight]
    ring

def secondLaw (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) : FiniteLaw (Fin 5) where
  weight := secondWeight p
  nonnegative x := by
    unfold secondWeight
    split
    · linarith
    · split <;> linarith
  total := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three]
    simp +decide [secondWeight] <;> ring

theorem first_marginal (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (i : Fin 3) :
    (firstLaw p hp hp').probability (firstContains i) = p := by
  classical
  rw [FiniteLaw.probability, Fintype.sum_prod_type]
  fin_cases i <;>
    simp [firstLaw, Fin.sum_univ_three, firstWeight, exteriorWeight,
      bernoulliWeight, firstContains] <;> ring

theorem second_marginal (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (i : Fin 3) :
    (secondLaw p hp hp').probability (secondContains i) = p := by
  classical
  rw [FiniteLaw.probability, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three]
  fin_cases i <;> simp +decide [secondLaw, secondWeight, secondContains] <;> ring

theorem FiniteLaw.probability_not {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (E : Ω → Prop) :
    μ.probability (fun x => ¬ E x) = 1 - μ.probability E := by
  classical
  have h : μ.probability E + μ.probability (fun x => ¬ E x) = 1 := calc
    _ = ∑ x, μ.weight x := by
      rw [FiniteLaw.probability, FiniteLaw.probability, ← sum_add_distrib]
      exact sum_congr rfl (fun x _ => by by_cases hx : E x <;> simp [hx])
    _ = 1 := μ.total
  linarith

theorem FiniteLaw.product_probability_all {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ i, Fintype (β i)] (μ : ∀ i, FiniteLaw (β i)) (E : ∀ i, β i → Prop) :
    (FiniteLaw.product μ).probability (fun x => ∀ i, E i (x i)) =
      ∏ i, (μ i).probability (E i) := by
  classical
  unfold FiniteLaw.probability
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ i, E i (x i)
  · simp [FiniteLaw.product, hx]
  · rw [if_neg hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

def sampledSet {G Ω : Type*} [Fintype G] [DecidableEq G]
    (E : Ω → Prop) (x : G → Ω) : Finset G := by
  classical
  exact univ.filter (fun g => E (x g))

theorem product_independent_set {G Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Ω]
    (μ : FiniteLaw Ω) (E : Ω → Prop) {p : ℝ} (hE : μ.probability E = p) :
    independentSet (FiniteLaw.product (fun _ : G => μ)) (sampledSet E) p := by
  classical
  intro A
  let test (g : G) (a : Ω) := if g ∈ A then E a else ¬ E a
  have hEvent (x : G → Ω) : sampledSet E x = A ↔ ∀ g, test g (x g) := by
    rw [Finset.ext_iff]
    simp only [sampledSet, mem_filter, mem_univ, true_and]
    exact forall_congr' (fun g => by by_cases hg : g ∈ A <;> simp [test, hg])
  change (FiniteLaw.product (fun _ : G => μ)).probability (fun x => sampledSet E x = A) = _
  simp_rw [hEvent]
  rw [FiniteLaw.product_probability_all]
  have h₁ (g : G) : μ.probability (test g) = if g ∈ A then p else 1 - p := by
    by_cases hg : g ∈ A
    · simp [test, hg, hE]
    · simp only [test, hg, ite_false, μ.probability_not, hE]
  simp_rw [h₁]
  rw [← prod_mul_prod_compl A]
  have hIn : ∏ g ∈ A, (if g ∈ A then p else 1 - p) = p ^ A.card := by
    rw [← prod_const]
    exact prod_congr rfl (fun g hg => if_pos hg)
  have hOut : ∏ g ∈ Aᶜ, (if g ∈ A then p else 1 - p) = (1 - p) ^ (Fintype.card G - A.card) := by
    rw [← card_compl, ← prod_const]
    exact prod_congr rfl (fun g hg => if_neg (mem_compl.1 hg))
  rw [hIn, hOut]

theorem first_product_law {G : Type*} [Fintype G] [DecidableEq G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (i : Fin 3) :
    independentSet (FiniteLaw.product (fun _ : G => firstLaw p hp hp'))
      (sampledSet (firstContains i)) p :=
  product_independent_set _ _ (first_marginal p hp hp' i)

theorem second_product_law {G : Type*} [Fintype G] [DecidableEq G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (i : Fin 3) :
    independentSet (FiniteLaw.product (fun _ : G => secondLaw p hp hp'))
      (sampledSet (secondContains i)) p :=
  product_independent_set _ _ (second_marginal p hp hp' i)

theorem differenceSize_triangle {G : Type*} [DecidableEq G] (A B C : Triple G) :
    differenceSize A C ≤ differenceSize A B + differenceSize B C := by
  unfold differenceSize
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact (card_le_card (symmDiff_triangle (A i) (B i) (C i))).trans (card_union_le _ _)

/-- A matching property transfers through a coupled perturbation by subtracting
the perturbation cost from the allowed radius. -/
theorem robust_of_coupling {G : Type*} [DecidableEq G] [AddCommGroup G] (R S : Triple G)
    {radius radius' : ℝ} (h : Robust R radius)
    (hBudget : (differenceSize R S : ℝ) + radius' ≤ radius) : Robust S radius' := by
  intro A h₁ h₂ hClose hSum hZero
  apply h A h₁ h₂ _ hSum hZero
  have hTriangle : (differenceSize R A : ℝ) ≤ (differenceSize R S : ℝ) + (differenceSize S A : ℝ) :=
    by exact_mod_cast differenceSize_triangle R S A
  linarith

def permutationPrefix {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (cut : ℕ) : Finset G :=
  univ.filter fun x => (π.symm x).val < cut

def block {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (lo hi : ℕ) : Finset G :=
  permutationPrefix π hi \ permutationPrefix π lo

theorem prefix_difference_bound {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (a b : ℕ) :
    (permutationPrefix π a ∆ permutationPrefix π b).card ≤ max a b - min a b := by
  have hInjective : Function.Injective (fun x => (π.symm x).val) :=
    fun x y h => π.symm.injective (Fin.ext h)
  rw [← card_image_of_injective _ hInjective, ← Nat.card_Ico]
  apply card_le_card
  intro i hi
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  simp only [mem_symmDiff, permutationPrefix, mem_filter, mem_univ, true_and] at hx
  rw [mem_Ico]
  omega

theorem block_difference_bound {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (lo hi lo' hi' : ℕ) :
    (block π lo hi ∆ block π lo' hi').card ≤
      (max lo lo' - min lo lo') + (max hi hi' - min hi hi') := by
  have hSub : block π lo hi ∆ block π lo' hi' ⊆
      (permutationPrefix π lo ∆ permutationPrefix π lo') ∪
        (permutationPrefix π hi ∆ permutationPrefix π hi') := by
    intro x hx
    obtain ⟨ha, hb⟩ | ⟨hb, ha⟩ := mem_symmDiff.1 hx
    · obtain ⟨haHi, haLo⟩ := mem_sdiff.1 ha
      by_cases hbHi : x ∈ permutationPrefix π hi'
      · have hbLo : x ∈ permutationPrefix π lo' := by
          by_contra hlo
          exact hb (mem_sdiff.2 ⟨hbHi, hlo⟩)
        exact mem_union.2 (Or.inl (mem_symmDiff.2 (Or.inr ⟨hbLo, haLo⟩)))
      · exact mem_union.2 (Or.inr (mem_symmDiff.2 (Or.inl ⟨haHi, hbHi⟩)))
    · obtain ⟨hbHi, hbLo⟩ := mem_sdiff.1 hb
      by_cases haHi : x ∈ permutationPrefix π hi
      · have haLo : x ∈ permutationPrefix π lo := by
          by_contra hlo
          exact ha (mem_sdiff.2 ⟨haHi, hlo⟩)
        exact mem_union.2 (Or.inl (mem_symmDiff.2 (Or.inl ⟨haLo, hbLo⟩)))
      · exact mem_union.2 (Or.inr (mem_symmDiff.2 (Or.inr ⟨hbHi, haHi⟩)))
  exact ((card_le_card hSub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (prefix_difference_bound π lo lo') (prefix_difference_bound π hi hi'))

theorem union_difference_bound {G : Type*} [DecidableEq G] (A B A' B' : Finset G) :
    ((A ∪ B) ∆ (A' ∪ B')).card ≤ (A ∆ A').card + (B ∆ B').card := by
  have hSub : (A ∪ B) ∆ (A' ∪ B') ⊆ (A ∆ A') ∪ (B ∆ B') := by
    intro x hx
    simp only [mem_symmDiff, mem_union] at hx ⊢
    tauto
  exact (card_le_card hSub).trans (card_union_le _ _)

theorem weighted_centered_exp {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (f : Ω → ℝ) (hMean : (∑ x, μ.weight x * f x) = 0) (hSize : ∀ x, |f x| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ x, μ.weight x * Real.exp (t * f x)) ≤ Real.exp (t ^ 2) := by
  have hPoint (x : Ω) : Real.exp (t * f x) ≤ 1 + t * f x + t ^ 2 := by
    have hAbs : |t * f x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht]
      simpa only [one_mul] using mul_le_mul ht' (hSize x) (abs_nonneg _) (by norm_num)
    have hQuad := Real.norm_exp_sub_one_sub_id_le (by simpa only [Real.norm_eq_abs] using hAbs)
    rw [Real.norm_eq_abs] at hQuad
    have hF : f x ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hSize x) 2
    have hSq : |t * f x| ^ 2 ≤ t ^ 2 := by
      rw [sq_abs, mul_pow]
      exact (mul_le_mul_of_nonneg_left hF (sq_nonneg _)).trans_eq (mul_one _)
    linarith [(le_abs_self _).trans (hQuad.trans hSq)]
  calc
    _ ≤ ∑ x, μ.weight x * (1 + t * f x + t ^ 2) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hPoint x) (μ.nonnegative x))
    _ = 1 + t ^ 2 := by
      simp only [mul_add, mul_one, sum_add_distrib, μ.total, ← sum_mul]
      have hWeighted : (∑ x, μ.weight x * (t * f x)) = t * ∑ x, μ.weight x * f x := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      rw [hWeighted, hMean, mul_zero, add_zero, one_mul]
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _

theorem FiniteLaw.product_centered_tail {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ i, Fintype (β i)] (μ : ∀ i, FiniteLaw (β i))
    (f : ∀ i, β i → ℝ) (hMean : ∀ i, (∑ x, (μ i).weight x * f i x) = 0)
    (hSize : ∀ i x, |f i x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    (FiniteLaw.product μ).probability (fun ω => d ≤ ∑ i, f i (ω i)) ≤
      Real.exp (-(t * d) + (Fintype.card α : ℝ) * t ^ 2) := by
  classical
  let weight := (FiniteLaw.product μ).weight
  have hExp : (∑ ω, weight ω * Real.exp (t * ∑ i, f i (ω i))) ≤
      Real.exp ((Fintype.card α : ℝ) * t ^ 2) := by
    calc
      _ = ∏ i, ∑ x, (μ i).weight x * Real.exp (t * f i x) := by
        rw [Fintype.prod_sum]
        apply sum_congr rfl
        intro ω _
        change (∏ i, (μ i).weight (ω i)) * Real.exp (t * ∑ i, f i (ω i)) = _
        rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
      _ ≤ ∏ _i : α, Real.exp (t ^ 2) := by
        refine prod_le_prod (fun i _ => sum_nonneg (fun x _ => mul_nonneg
          ((μ i).nonnegative x) (Real.exp_nonneg _))) (fun i _ => ?_)
        exact weighted_centered_exp (μ i) (f i) (hMean i) (hSize i) ht ht'
      _ = _ := by rw [← Real.exp_sum, sum_const, card_univ, nsmul_eq_mul]
  calc
    _ ≤ ∑ ω, Real.exp (-(t * d)) * (weight ω * Real.exp (t * ∑ i, f i (ω i))) := by
      apply sum_le_sum
      intro ω _
      have hw := (FiniteLaw.product μ).nonnegative ω
      change (if d ≤ ∑ i, f i (ω i) then weight ω else 0) ≤ _
      by_cases hω : d ≤ ∑ i, f i (ω i)
      · rw [if_pos hω, ← mul_left_comm, ← Real.exp_add]
        have h : 1 ≤ Real.exp (-(t * d) + t * ∑ i, f i (ω i)) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hω ht])
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h hw
      · rw [if_neg hω]
        positivity
    _ ≤ _ := by
      rw [← mul_sum, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)

theorem FiniteLaw.probability_mono {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    {E F : Ω → Prop} (h : ∀ x, E x → F x) : μ.probability E ≤ μ.probability F := by
  classical
  unfold FiniteLaw.probability
  refine sum_le_sum (fun x _ => ?_)
  by_cases hx : E x
  · rw [if_pos hx, if_pos (h x hx)]
  · rw [if_neg hx]
    split
    · exact μ.nonnegative x
    · exact le_refl _

theorem FiniteLaw.probability_or_le {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (E F : Ω → Prop) : μ.probability (fun x => E x ∨ F x) ≤ μ.probability E + μ.probability F := by
  classical
  unfold FiniteLaw.probability
  rw [← sum_add_distrib]
  refine sum_le_sum (fun x _ => ?_)
  have hw := μ.nonnegative x
  by_cases he : E x <;> by_cases hf : F x <;> simp [he, hf, hw]

/-- Every block cardinality in the product constructions concentrates around
its mean, including after taking the union that specifies a marginal set. -/
theorem sampledSet_card_tail {G Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Ω]
    (μ : FiniteLaw Ω) (E : Ω → Prop) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hE : μ.probability E = p) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : G => μ)).probability
        (fun x => d ≤ |((sampledSet E x).card : ℝ) - (Fintype.card G : ℝ) * p|) ≤
      2 * Real.exp (-(t * d) + (Fintype.card G : ℝ) * t ^ 2) := by
  classical
  let ind (x : Ω) : ℝ := if E x then 1 else 0
  let f (x : Ω) := ind x - p
  let law := FiniteLaw.product (fun _ : G => μ)
  have hSumInd : (∑ x, μ.weight x * ind x) = p := by
    unfold FiniteLaw.probability at hE
    simpa only [ind, mul_ite, mul_one, mul_zero] using hE
  have hMean : (∑ x, μ.weight x * f x) = 0 := by
    simp only [f, mul_sub, sum_sub_distrib, hSumInd, ← sum_mul, μ.total, one_mul, sub_self]
  have hAbs (x : Ω) : |f x| ≤ 1 := by
    have h₀ : 0 ≤ ind x := by dsimp [ind]; split <;> norm_num
    have h₁ : ind x ≤ 1 := by dsimp [ind]; split <;> norm_num
    exact abs_le.2 ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hCard (x : G → Ω) :
      ((sampledSet E x).card : ℝ) - (Fintype.card G : ℝ) * p = ∑ g, f (x g) := by
    have hCount : ((sampledSet E x).card : ℝ) = ∑ g, ind (x g) := by
      rw [show (∑ g, ind (x g)) = ∑ g ∈ sampledSet E x, (1 : ℝ) by
        simp only [ind, sampledSet, sum_filter]]
      rw [sum_const, nsmul_eq_mul, mul_one]
    rw [hCount]
    simp only [f, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hUpper := FiniteLaw.product_centered_tail (fun _ : G => μ) (fun _ => f)
    (fun _ => hMean) (fun _ => hAbs) ht ht' d
  have hLower := FiniteLaw.product_centered_tail (fun _ : G => μ) (fun _ x => -f x)
    (fun _ => by simp only [mul_neg, sum_neg_distrib, hMean, neg_zero])
    (fun _ x => by simpa only [abs_neg] using hAbs x) ht ht' d
  calc
    _ ≤ law.probability (fun x => (d ≤ ∑ g, f (x g)) ∨ (d ≤ ∑ g, -f (x g))) := by
      refine law.probability_mono (fun x h => ?_)
      rw [hCard] at h
      rw [sum_neg_distrib]
      exact le_abs.1 h
    _ ≤ _ := by
      refine (law.probability_or_le _ _).trans ?_
      exact (add_le_add hUpper hLower).trans_eq (by ring)

theorem sampledSet_logarithmic_tail {G Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Ω]
    [Nonempty G] (μ : FiniteLaw Ω) (E : Ω → Prop) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hE : μ.probability E = p) :
    let N : ℝ := Fintype.card G
    (FiniteLaw.product (fun _ : G => μ)).probability
      (fun x => Real.sqrt N * Real.log N ≤ |((sampledSet E x).card : ℝ) - N * p|) ≤
      2 * Real.exp (-(Real.log N) ^ 2 / 4) := by
  dsimp only
  let N : ℝ := Fintype.card G
  let t := Real.log N / (2 * Real.sqrt N)
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have hNpos : 0 < N := by linarith
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hN) (by positivity)
  have ht₁ : t ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * Real.sqrt N)).2
    linarith [Real.log_sqrt hNpos.le, Real.log_le_sub_one_of_pos hs]
  have hEq : -(t * (Real.sqrt N * Real.log N)) + N * t ^ 2 = -(Real.log N) ^ 2 / 4 := by
    unfold t
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hNpos.le]
  convert sampledSet_card_tail (G := G) μ E hp hp' hE ht ht₁ (Real.sqrt N * Real.log N) using 1
  rw [hEq]

def firstBlocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π σ : Fin N ≃ G) (x y z : ℕ) : Triple G :=
  ![block π 0 x, block π x (x + y), block σ 0 z]

def secondBlocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y z w : ℕ) : Triple G :=
  let both := block π (x + y + z) (x + y + z + w)
  ![block π 0 x, block π x (x + y) ∪ both, block π (x + y) (x + y + z) ∪ both]

private theorem resize_add {a b c d u v : ℕ} (h₁ : max a b - min a b ≤ u)
    (h₂ : max c d - min c d ≤ v) : max (a + c) (b + d) - min (a + c) (b + d) ≤ u + v := by
  omega

theorem first_blocks_resize {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π σ : Fin N ≃ G) {x y z m e : ℕ}
    (hx : max x m - min x m ≤ e) (hy : max y m - min y m ≤ e)
    (hz : max z m - min z m ≤ e) :
    differenceSize (firstBlocks π σ x y z) (firstBlocks π σ m m m) ≤ 5 * e := by
  have h₁ := block_difference_bound π 0 x 0 m
  have h₂ := block_difference_bound π x (x + y) m (m + m)
  have h₃ := block_difference_bound σ 0 z 0 m
  have h₁' := h₁.trans (by simpa using hx)
  have h₂' := h₂.trans (Nat.add_le_add hx (resize_add hx hy))
  have h₃' := h₃.trans (by simpa using hz)
  unfold differenceSize
  rw [Fin.sum_univ_three]
  change (block π 0 x ∆ block π 0 m).card + (block π x (x + y) ∆ block π m (m + m)).card +
    (block σ 0 z ∆ block σ 0 m).card ≤ _
  exact (Nat.add_le_add (Nat.add_le_add h₁' h₂') h₃').trans_eq (by ring)

set_option maxHeartbeats 900000 in
theorem second_blocks_resize {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) {x y z w m half e : ℕ}
    (hx : max x m - min x m ≤ e) (hy : max y half - min y half ≤ e)
    (hz : max z half - min z half ≤ e) (hw : max w half - min w half ≤ e) :
    differenceSize (secondBlocks π x y z w) (secondBlocks π m half half half) ≤ 23 * e := by
  let both := block π (x + y + z) (x + y + z + w)
  let both' := block π (m + half + half) (m + half + half + half)
  have h₁ := block_difference_bound π 0 x 0 m
  have h₂ := block_difference_bound π x (x + y) m (m + half)
  have h₃ := block_difference_bound π (x + y) (x + y + z) (m + half) (m + half + half)
  have h₄ := block_difference_bound π (x + y + z) (x + y + z + w)
    (m + half + half) (m + half + half + half)
  have hxy := resize_add hx hy
  have hxyz := resize_add hxy hz
  have hxyzw := resize_add hxyz hw
  have h₁' := h₁.trans (by simpa using hx)
  have h₂' := h₂.trans (Nat.add_le_add hx hxy)
  have h₃' := h₃.trans (Nat.add_le_add hxy hxyz)
  have h₄' : (both ∆ both').card ≤ (e + e + e) + (e + e + e + e) :=
    h₄.trans (Nat.add_le_add hxyz hxyzw)
  have hY := union_difference_bound (block π x (x + y)) both (block π m (m + half)) both'
  have hZ := union_difference_bound (block π (x + y) (x + y + z)) both
    (block π (m + half) (m + half + half)) both'
  unfold differenceSize
  rw [Fin.sum_univ_three]
  change (block π 0 x ∆ block π 0 m).card +
    ((block π x (x + y) ∪ both) ∆ (block π m (m + half) ∪ both')).card +
    ((block π (x + y) (x + y + z) ∪ both) ∆
      (block π (m + half) (m + half + half) ∪ both')).card ≤ _
  exact (Nat.add_le_add (Nat.add_le_add h₁' (hY.trans (Nat.add_le_add h₂' h₄')))
    (hZ.trans (Nat.add_le_add h₃' h₄'))).trans_eq (by ring)

def exclusive {Ω : Type*} (contains : Fin 3 → Ω → Prop) (i : Fin 3) (x : Ω) : Prop :=
  contains i x ∧ ∀ j, j ≠ i → ¬ contains j x

private def firstExclusiveAtom (i : Fin 3) : Fin 3 × Bool :=
  ![((1 : Fin 3), false), (2, false), (0, true)] i

private theorem first_exclusive_iff (i : Fin 3) (x : Fin 3 × Bool) :
    exclusive firstContains i x ↔ x = firstExclusiveAtom i := by
  rcases x with ⟨a, b⟩
  fin_cases i <;> fin_cases a <;> cases b <;>
    simp [exclusive, firstContains, firstExclusiveAtom, Fin.forall_fin_succ]

theorem first_exclusive_lower_bound (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (i : Fin 3) :
    p / 2 ≤ (firstLaw p hp hp').probability (exclusive firstContains i) := by
  classical
  rw [FiniteLaw.probability]
  simp_rw [first_exclusive_iff]
  rw [sum_ite_eq', if_pos (mem_univ _)]
  fin_cases i <;> simp [firstLaw, firstWeight, exteriorWeight, bernoulliWeight, firstExclusiveAtom] <;>
    nlinarith [mul_nonneg hp (show 0 ≤ 1 / 4 - p by linarith)]

private theorem second_exclusive_iff (i : Fin 3) (x : Fin 5) :
    exclusive secondContains i x ↔ x = i.succ.castSucc := by
  fin_cases i <;> fin_cases x <;> simp [exclusive, secondContains, Fin.forall_fin_succ]

theorem second_exclusive_lower_bound (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (i : Fin 3) :
    p / 2 ≤ (secondLaw p hp hp').probability (exclusive secondContains i) := by
  classical
  rw [FiniteLaw.probability]
  simp_rw [second_exclusive_iff]
  rw [sum_ite_eq', if_pos (mem_univ _)]
  fin_cases i <;> simp [secondLaw, secondWeight] <;> linarith

theorem exclusive_orbit_lower_bound {O Ω : Type*} [Fintype O] [DecidableEq O] [Fintype Ω]
    (μ : FiniteLaw Ω) (E : Ω → Prop) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 4)
    (hChance : p / 2 ≤ μ.probability E) (hSize : Fintype.card O ≤ 2) :
    p ^ 2 / 4 ≤ (FiniteLaw.product (fun _ : O => μ)).probability (fun x => ∀ o, E (x o)) := by
  rw [FiniteLaw.product_probability_all, prod_const, card_univ]
  calc
    _ = (p / 2) ^ 2 := by ring
    _ ≤ (p / 2) ^ Fintype.card O :=
      pow_right_anti₀ (by positivity) (by linarith) hSize
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hChance _

/-- Three disjoint events of probability at least q can each be thinned to q,
while preserving the original sample law. -/
theorem FiniteLaw.thinning {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (E : Fin 3 → Ω → Prop) {q : ℝ} (hq : 0 < q)
    (hChance : ∀ i, q ≤ μ.probability (E i))
    (hExclusive : ∀ x i j, E i x → E j x → i = j) :
    ∃ joint : FiniteLaw (Ω × Option (Fin 3)),
      (∀ x, (∑ c, joint.weight (x, c)) = μ.weight x) ∧
      (∀ i, (∑ x, joint.weight (x, some i)) = q) ∧
      (∑ x, joint.weight (x, none)) = 1 - 3 * q ∧
      ∀ x i, 0 < joint.weight (x, some i) → E i x := by
  classical
  let p (i : Fin 3) := μ.probability (E i)
  let selected (x : Ω) (i : Fin 3) := if E i x then μ.weight x * (q / p i) else 0
  let weight (a : Ω × Option (Fin 3)) :=
    a.2.elim (μ.weight a.1 - ∑ i, selected a.1 i) (selected a.1)
  have hSelected (x : Ω) (i : Fin 3) : 0 ≤ selected x i := by
    unfold selected
    split
    · exact mul_nonneg (μ.nonnegative x) (div_nonneg hq.le (hq.trans_le (hChance i)).le)
    · exact le_refl _
  have hTotalSelected (x : Ω) : (∑ i, selected x i) ≤ μ.weight x := by
    by_cases h : ∃ i, E i x
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single i]
      · rw [show selected x i = μ.weight x * (q / p i) by simp [selected, hi]]
        exact mul_le_of_le_one_right (μ.nonnegative _) ((div_le_one (hq.trans_le (hChance i))).2 (hChance i))
      · intro j _ hj
        have hj' : ¬ E j x := fun h => hj (hExclusive x j i h hi)
        exact if_neg hj'
      · simp
    · have hNone (i : Fin 3) : ¬ E i x := fun hi => h ⟨i, hi⟩
      simpa [selected, hNone] using μ.nonnegative x
  have hRows (x : Ω) : (∑ c, weight (x, c)) = μ.weight x := by
    rw [Fintype.sum_option]
    change μ.weight x - (∑ i, selected x i) + (∑ c, selected x c) = μ.weight x
    ring
  have hCols (i : Fin 3) : (∑ x, selected x i) = q := by
    have hP : 0 < p i := hq.trans_le (hChance i)
    have hTerm (x : Ω) : selected x i = (if E i x then μ.weight x else 0) * (q / p i) := by
      by_cases h : E i x <;> simp [selected, h]
    simp_rw [hTerm]
    rw [← sum_mul]
    change p i * (q / p i) = q
    field_simp [hP.ne']
  let joint : FiniteLaw (Ω × Option (Fin 3)) :=
    ⟨weight, fun a => by
      rcases a with ⟨x, c⟩
      cases c with
      | none => exact sub_nonneg.2 (hTotalSelected x)
      | some i => exact hSelected x i,
      by rw [Fintype.sum_prod_type]; simp only [hRows, μ.total]⟩
  refine ⟨joint, hRows, hCols, ?_, ?_⟩
  · change (∑ x, (μ.weight x - ∑ i, selected x i)) = _
    rw [sum_sub_distrib, μ.total, sum_comm]
    simp only [hCols, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  · intro x i h
    by_contra hEi
    change 0 < selected x i at h
    simp [selected, hEi] at h

/-- Under a shared sample, a failure for the resized triple requires either
failure for the product triple or a resize cost exceeding the slack. -/
theorem coupled_robustness_failure {G Ω : Type*} [DecidableEq G] [AddCommGroup G] [Fintype Ω]
    (μ : FiniteLaw Ω) (product fixed : Ω → Triple G) (r r' : ℝ) :
    μ.probability (fun x => ¬ Robust (fixed x) r') ≤
      μ.probability (fun x => ¬ Robust (product x) r) +
        μ.probability (fun x => r < (differenceSize (product x) (fixed x) : ℝ) + r') := by
  classical
  apply le_trans (μ.probability_mono (fun x hx => ?_)) (μ.probability_or_le _ _)
  by_cases hR : Robust (product x) r
  · right
    by_contra hNot
    exact hx (robust_of_coupling _ _ hR (le_of_not_gt hNot))
  · exact Or.inl hR

theorem first_blocks_failure_bound {G Ω : Type*} [DecidableEq G] [Fintype G] [Fintype Ω]
    [AddCommGroup G] {N : ℕ} (μ : FiniteLaw Ω) (π σ : Ω → Fin N ≃ G)
    (x y z : Ω → ℕ) (m e : ℕ) {r r' : ℝ} (hSlack : (5 * e : ℝ) + r' ≤ r) :
    μ.probability (fun ω => ¬ Robust (firstBlocks (π ω) (σ ω) m m m) r') ≤
      μ.probability (fun ω => ¬ Robust (firstBlocks (π ω) (σ ω) (x ω) (y ω) (z ω)) r) +
        μ.probability (fun ω => e < max (x ω) m - min (x ω) m) +
        μ.probability (fun ω => e < max (y ω) m - min (y ω) m) +
        μ.probability (fun ω => e < max (z ω) m - min (z ω) m) := by
  apply (coupled_robustness_failure μ _ _ r r').trans
  have hBound := μ.probability_mono
    (E := fun ω => r < (differenceSize (firstBlocks (π ω) (σ ω) (x ω) (y ω) (z ω))
        (firstBlocks (π ω) (σ ω) m m m) : ℝ) + r')
    (F := fun ω => (e < max (x ω) m - min (x ω) m ∨ e < max (y ω) m - min (y ω) m) ∨
      e < max (z ω) m - min (z ω) m)
    (fun ω h => by
      by_cases hx : max (x ω) m - min (x ω) m ≤ e
      · by_cases hy : max (y ω) m - min (y ω) m ≤ e
        · right
          by_contra hNot
          have hz := le_of_not_gt hNot
          have hCost : (differenceSize (firstBlocks (π ω) (σ ω) (x ω) (y ω) (z ω))
              (firstBlocks (π ω) (σ ω) m m m) : ℝ) ≤ 5 * e := by
            exact_mod_cast first_blocks_resize (π ω) (σ ω) hx hy hz
          linarith
        · exact Or.inl (Or.inr (lt_of_not_ge hy))
      · exact Or.inl (Or.inl (lt_of_not_ge hx)))
  have hThree := hBound.trans ((μ.probability_or_le _ _).trans
    (add_le_add_left (μ.probability_or_le _ _) _))
  exact (add_le_add_right hThree _).trans_eq (by ring)

theorem FiniteLaw.exists_of_map_positive {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (μ : FiniteLaw Ω) (f : Ω → Ω') (y : Ω') (h : 0 < (μ.map f).weight y) :
    ∃ x, f x = y ∧ 0 < μ.weight x := by
  classical
  change 0 < ∑ x, if f x = y then μ.weight x else 0 at h
  by_contra! hNone
  have hz : (∑ x, if f x = y then μ.weight x else 0) = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : f x = y
    · rw [if_pos hx]
      exact le_antisymm (hNone x hx) (μ.nonnegative x)
    · rw [if_neg hx]
  rw [hz] at h
  exact (lt_irrefl 0) h

set_option maxHeartbeats 1000000 in
theorem FiniteLaw.independent_thinning {A : Type*} [Fintype A] [DecidableEq A]
    {β : A → Type*} [∀ a, Fintype (β a)]
    (μ : ∀ a, FiniteLaw (β a)) (E : ∀ a, Fin 3 → β a → Prop) {q : ℝ} (hq : 0 < q)
    (hChance : ∀ a i, q ≤ (μ a).probability (E a i))
    (hExclusive : ∀ a x i j, E a i x → E a j x → i = j) :
    ∃ joint : FiniteLaw ((∀ a, β a) × (A → Option (Fin 3))),
      (∀ x, joint.probability (fun y => y.1 = x) = (FiniteLaw.product μ).weight x) ∧
      (∀ labels, joint.probability (fun y => y.2 = labels) =
        ∏ a, if labels a = none then 1 - 3 * q else q) ∧
      (∀ y, 0 < joint.weight y → ∀ a i, y.2 a = some i → E a i (y.1 a)) := by
  classical
  choose ν hRows hCols hZero hSupport using fun a =>
    (μ a).thinning (E a) hq (hChance a) (hExclusive a)
  let gather (x : ∀ a, β a × Option (Fin 3)) : (∀ a, β a) × (A → Option (Fin 3)) :=
    (fun a => (x a).1, fun a => (x a).2)
  let law := FiniteLaw.product ν
  refine ⟨law.map gather, ?_, ?_, ?_⟩
  · intro x
    rw [FiniteLaw.probability_map]
    have hEvent (y) : (gather y).1 = x ↔ ∀ a, (y a).1 = x a := by
      constructor
      · intro h a
        exact congrFun h a
      · exact funext
    simp_rw [hEvent]
    change ((FiniteLaw.product ν).probability fun y => ∀ a, (y a).1 = x a) = _
    rw [FiniteLaw.product_probability_all ν (fun a y => y.1 = x a)]
    apply prod_congr rfl
    intro a _
    rw [FiniteLaw.probability, Fintype.sum_prod_type]
    have hTerm (s : β a) :
        (∑ c, if s = x a then (ν a).weight (s, c) else 0) =
          if s = x a then (μ a).weight s else 0 := by
      by_cases h : s = x a <;> simp [h, hRows]
    simp [hTerm]
  · intro labels
    rw [FiniteLaw.probability_map]
    have hEvent (y) : (gather y).2 = labels ↔ ∀ a, (y a).2 = labels a := by
      constructor
      · intro h a
        exact congrFun h a
      · exact funext
    simp_rw [hEvent]
    change ((FiniteLaw.product ν).probability fun y => ∀ a, (y a).2 = labels a) = _
    rw [FiniteLaw.product_probability_all ν (fun a y => y.2 = labels a)]
    apply prod_congr rfl
    intro a _
    rw [FiniteLaw.probability, Fintype.sum_prod_type]
    have hTerm (s : β a) :
        (∑ c, if c = labels a then (ν a).weight (s, c) else 0) = (ν a).weight (s, labels a) := by
      rw [sum_ite_eq', if_pos (mem_univ _)]
    calc
      _ = ∑ s, (ν a).weight (s, labels a) := by
        apply sum_congr rfl
        intro s _
        refine Eq.trans ?_ (hTerm s)
        apply sum_congr rfl
        intro c _
        by_cases hc : c = labels a <;> simp [hc]
      _ = _ := by
        cases h : labels a
        · simpa only [h, ite_true] using hZero a
        · simpa only [h, Option.some_ne_none, ite_false] using hCols a _
  · intro y hy a i hi
    obtain ⟨x, rfl, hx⟩ := law.exists_of_map_positive gather y hy
    have hAt : 0 < (ν a).weight (x a) := by
      by_contra! hn
      have hZeroWeight : (ν a).weight (x a) = 0 := le_antisymm hn ((ν a).nonnegative _)
      have hp : law.weight x = 0 := prod_eq_zero (mem_univ a) hZeroWeight
      rw [hp] at hx
      exact (lt_irrefl 0) hx
    have hi' : (x a).2 = some i := hi
    exact hSupport a (x a).1 i (by rw [← hi']; exact hAt)

abbrev OrbitMembers {G : Type*} [Neg G] [DecidableEq G] (orbit : InversionOrbit G) :=
  { x : G // inversionOrbit x = orbit }

def splitOrbits {G Ω : Type*} [Neg G] [DecidableEq G] :
    (G → Ω) ≃ (∀ orbit : InversionOrbit G, OrbitMembers orbit → Ω) where
  toFun val _ x := val x
  invFun val x := val (inversionOrbit x) ⟨x, rfl⟩
  right_inv val := by
    funext o x
    rcases x with ⟨x, hx⟩
    subst o
    rfl
  left_inv _ := rfl

theorem orbitMembers_nonempty {G : Type*} [Neg G] [DecidableEq G] (o : InversionOrbit G) :
    Nonempty (OrbitMembers o) := by
  obtain ⟨x, hx⟩ := o.property
  exact ⟨⟨x, Subtype.ext hx.symm⟩⟩

theorem orbitMembers_card_le {G : Type*} [Neg G] [DecidableEq G] [Fintype G] (o : InversionOrbit G) :
    Fintype.card (OrbitMembers o) ≤ 2 := by
  let f : OrbitMembers o ↪ { x // x ∈ o.1 } :=
    ⟨fun x => ⟨x, by
        have hMem : x.1 ∈ (inversionOrbit x.1).1 := by simp [inversionOrbit]
        exact (congrArg (fun o : InversionOrbit G => o.1) x.property) ▸ hMem⟩,
      fun x y h => Subtype.ext (congrArg (fun z : {g // g ∈ o.1} => z.1) h)⟩
  refine (Fintype.card_le_of_embedding f).trans ?_
  obtain ⟨x, hx⟩ := o.property
  rw [Fintype.card_coe, hx]
  exact (card_insert_le _ _).trans (by simp)

private theorem product_weight_splitOrbits {G Ω : Type*}
    [Neg G] [DecidableEq G] [Fintype G] [Fintype Ω] (μ : FiniteLaw Ω) (x : G → Ω) :
    (FiniteLaw.product (fun _ : G => μ)).weight x =
      (FiniteLaw.product (fun o : InversionOrbit G =>
        FiniteLaw.product (fun _ : OrbitMembers o => μ))).weight (splitOrbits x) := by
  change (∏ g, μ.weight (x g)) = ∏ o : InversionOrbit G, ∏ g : OrbitMembers o, μ.weight (x g)
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv (inversionOrbit (G := G))).symm _ _ (fun _ => rfl)

/-- The orbitwise thinning used to obtain slight independence. Both point
models supply its exclusive-event lower bounds. -/
theorem product_slightly_independent {G Ω : Type*} [Neg G] [DecidableEq G] [Fintype G] [Fintype Ω]
    (μ : FiniteLaw Ω) (E : Fin 3 → Ω → Prop) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 4)
    (hE : ∀ i, p / 2 ≤ μ.probability (exclusive E i)) :
    slightlyIndependent (FiniteLaw.product (fun _ : G => μ))
      (fun x i => sampledSet (E i) x) (p ^ 2 / 4) := by
  classical
  let byOrbit (o : InversionOrbit G) := FiniteLaw.product (fun _ : OrbitMembers o => μ)
  let eligible (o : InversionOrbit G) (i : Fin 3) (y : OrbitMembers o → Ω) :=
    ∀ x, exclusive E i (y x)
  have hChance (o : InversionOrbit G) (i : Fin 3) :
      p ^ 2 / 4 ≤ (byOrbit o).probability (eligible o i) :=
    exclusive_orbit_lower_bound μ _ hp.le hp' (hE i) (orbitMembers_card_le o)
  have hExclusive (o : InversionOrbit G) (y : OrbitMembers o → Ω) (i j : Fin 3)
      (hi : eligible o i y) (hj : eligible o j y) : i = j := by
    let x := Classical.choice (orbitMembers_nonempty o)
    by_contra hn
    exact (hi x).2 j (Ne.symm hn) (hj x).1
  obtain ⟨joint, hSamples, hLabels, hSupport⟩ :=
    FiniteLaw.independent_thinning byOrbit eligible (show 0 < p ^ 2 / 4 by positivity) hChance hExclusive
  let combine (y : (∀ o : InversionOrbit G, OrbitMembers o → Ω) ×
      (InversionOrbit G → Option (Fin 3))) : (G → Ω) × (InversionOrbit G → Option (Fin 3)) :=
    (splitOrbits.symm y.1, y.2)
  refine ⟨joint.map combine, ?_, ?_, ?_⟩
  · intro x
    rw [FiniteLaw.probability_map]
    change joint.probability (fun y => splitOrbits.symm y.1 = x) = _
    simp_rw [Equiv.symm_apply_eq]
    rw [hSamples, product_weight_splitOrbits μ]
  · intro labels
    rw [FiniteLaw.probability_map]
    exact hLabels labels
  · intro y hy i x hx
    obtain ⟨sample, rfl, hSample⟩ := joint.exists_of_map_positive combine y hy
    have hLabel : sample.2 (inversionOrbit x) = some i := (mem_filter.1 hx).2
    have hEligible := hSupport sample hSample (inversionOrbit x) i hLabel
    exact mem_filter.2 ⟨mem_univ _, (hEligible ⟨x, rfl⟩).1⟩

theorem first_slightly_independent {G : Type*} [Neg G] [DecidableEq G] [Fintype G]
    (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 4) :
    slightlyIndependent (FiniteLaw.product (fun _ : G => firstLaw p hp.le hp'))
      (fun x i => sampledSet (firstContains i) x) (p ^ 2 / 4) :=
  product_slightly_independent _ _ hp hp' (first_exclusive_lower_bound p hp.le hp')

theorem second_slightly_independent {G : Type*} [Neg G] [DecidableEq G] [Fintype G]
    (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1 / 4) :
    slightlyIndependent (FiniteLaw.product (fun _ : G => secondLaw p hp.le hp'))
      (fun x i => sampledSet (secondContains i) x) (p ^ 2 / 4) :=
  product_slightly_independent _ _ hp hp' (second_exclusive_lower_bound p hp.le hp')

def negateSet {G : Type*} [Neg G] [DecidableEq G] (s : Finset G) : Finset G := s.image Neg.neg

@[simp] theorem mem_negateSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (x : G) : x ∈ negateSet s ↔ -x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    simpa only [neg_neg] using hy
  · intro hx
    exact mem_image.2 ⟨-x, hx, neg_neg x⟩

@[simp] theorem negateSet_negateSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) : negateSet (negateSet s) = s := by
  ext x
  simp

@[simp] theorem card_negateSet {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G) :
    (negateSet s).card = s.card := card_image_of_injective _ neg_injective

theorem independentSet_negate {G Ω : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Fintype Ω] (μ : FiniteLaw Ω) (S : Ω → Finset G) {p : ℝ}
    (h : independentSet μ S p) :
    independentSet μ (fun ω => negateSet (S ω)) p := by
  intro A
  have hEvent (ω) : negateSet (S ω) = A ↔ S ω = negateSet A := by
    constructor <;> intro he
    · simpa only [negateSet_negateSet] using congrArg negateSet he
    · rw [he, negateSet_negateSet]
  simp_rw [hEvent]
  simpa only [card_negateSet] using h (negateSet A)

def flipThird {G : Type*} [Neg G] [DecidableEq G] (R : Triple G) : Triple G :=
  fun i => if i = 2 then negateSet (R i) else R i

theorem slightlyIndependent_flipThird {G Ω : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype G] [Fintype Ω] (μ : FiniteLaw Ω) (R : Ω → Triple G) {q : ℝ}
    (h : slightlyIndependent μ R q) : slightlyIndependent μ (fun ω => flipThird (R ω)) q := by
  obtain ⟨joint, h₁, h₂, hSupport⟩ := h
  refine ⟨joint, h₁, h₂, ?_⟩
  intro y hy i x hx
  by_cases hi : i = 2
  · simp only [flipThird, hi, ite_true, mem_negateSet]
    have he : inversionOrbit (-x) = inversionOrbit x := by
      apply Subtype.ext
      change ({-x, -(-x)} : Finset G) = {x, -x}
      ext g
      simp only [neg_neg, mem_insert, mem_singleton, or_comm]
    refine hSupport y hy 2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    simpa only [he, hi] using (mem_filter.1 hx).2
  · simpa only [flipThird, hi, ite_false] using hSupport y hy i hx

theorem FiniteLaw.first_marginal_probability {Ω C : Type*} [Fintype Ω] [Fintype C]
    (joint : FiniteLaw (Ω × C)) (μ : FiniteLaw Ω)
    (h : ∀ x, joint.probability (fun y => y.1 = x) = μ.weight x) (P : Ω → Prop) :
    joint.probability (fun y => P y.1) = μ.probability P := by
  classical
  have hRow (x : Ω) : (∑ c, joint.weight (x, c)) = μ.weight x := by
    have hx := h x
    rw [FiniteLaw.probability, Fintype.sum_prod_type] at hx
    have hTerm (y : Ω) :
        (∑ c, if y = x then joint.weight (y, c) else 0) =
          if y = x then ∑ c, joint.weight (y, c) else 0 := by
      by_cases hEq : y = x <;> simp [hEq]
    simpa only [hTerm, sum_ite_eq', mem_univ, ite_true] using hx
  rw [FiniteLaw.probability, FiniteLaw.probability, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x
  · simp [hx, hRow]
  · simp [hx]

theorem slightlyIndependent_pushforward {G Ω : Type*} [Neg G] [DecidableEq G] [Fintype G] [Fintype Ω]
    (μ : FiniteLaw Ω) (R : Ω → Triple G) {q : ℝ} (h : slightlyIndependent μ R q) :
    slightlyIndependent (μ.map R) id q := by
  classical
  obtain ⟨joint, h₁, h₂, hSupport⟩ := h
  let changeFirst (a : Ω × (InversionOrbit G → Option (Fin 3))) := (R a.1, a.2)
  refine ⟨joint.map changeFirst, ?_, ?_, ?_⟩
  · intro R'
    rw [FiniteLaw.probability_map]
    change joint.probability (fun y => R y.1 = R') = _
    exact joint.first_marginal_probability μ h₁ (fun x => R x = R')
  · intro labels
    rw [FiniteLaw.probability_map]
    exact h₂ labels
  · intro y hy i
    obtain ⟨old, rfl, hOld⟩ := joint.exists_of_map_positive changeFirst y hy
    exact hSupport old hOld i

/-- The product-sample part of dense exact, using the cited random matching
theorem only after deriving its marginal and orbit-thinning hypotheses. -/
theorem robust_product_of_cyclic43 {Ω : Type*} [Fintype Ω]
    (hHP : CyclicRandomHallPaige43) (E : Fin 3 → Ω → Prop) (p : ℕ → ℝ)
    (μ : ℕ → FiniteLaw Ω) (hPos : ∀ n, 0 < p n) (hSmall : ∀ n, p n ≤ 1 / 4)
    (hMarginal : ∀ n i, (μ n).probability (E i) = p n)
    (hExclusive : ∀ n i, p n / 2 ≤ (μ n).probability (exclusive E i))
    (hThreshold : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ (p n) ^ 2 / 4) :
    Tendsto (fun n =>
      (FiniteLaw.product (fun _ : ZMod (n + 1) => μ n)).probability
        (fun x => Robust (flipThird (fun i => sampledSet (E i) x)) (hpRadius (n + 1) ((p n) ^ 2 / 4))))
      atTop (𝓝 1) := by
  let prodLaw (n : ℕ) := FiniteLaw.product (fun _ : ZMod (n + 1) => μ n)
  let sample (n : ℕ) (x : ZMod (n + 1) → Ω) := flipThird (fun i => sampledSet (E i) x)
  let law (n : ℕ) := (prodLaw n).map (sample n)
  have hHyp (n : ℕ) : (∀ i, independentSet (law n) (fun R => R i) (p n)) ∧
      slightlyIndependent (law n) id ((p n) ^ 2 / 4) := by
    have hInd (i : Fin 3) : independentSet (prodLaw n) (sampledSet (G := ZMod (n + 1)) (E i)) (p n) :=
      product_independent_set (μ n) _ (hMarginal n i)
    constructor
    · intro i A
      change ((prodLaw n).map (sample n)).probability (fun R => R i = A) = _
      rw [FiniteLaw.probability_map]
      by_cases hi : i = 2
      · simp only [sample, flipThird, hi, ite_true]
        exact independentSet_negate (prodLaw n) _ (hInd 2) A
      · simp only [sample, flipThird, hi, ite_false]
        exact hInd i A
    · exact slightlyIndependent_pushforward (prodLaw n) (sample n)
        (slightlyIndependent_flipThird (prodLaw n) _ (product_slightly_independent
          (μ n) E (hPos n) (hSmall n) (hExclusive n)))
  simpa only [law, prodLaw, sample, FiniteLaw.probability_map] using
    hHP p (fun n => (p n) ^ 2 / 4) law hThreshold (Eventually.of_forall hHyp)

theorem first_product_robust_of_cyclic43 (hHP : CyclicRandomHallPaige43)
    (p : ℕ → ℝ) (hPos : ∀ n, 0 < p n) (hSmall : ∀ n, p n ≤ 1 / 4)
    (hThreshold : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ (p n) ^ 2 / 4) :
    Tendsto (fun n =>
      (FiniteLaw.product (fun _ : ZMod (n + 1) => firstLaw (p n) (hPos n).le (hSmall n))).probability
        (fun x => Robust (flipThird (fun i => sampledSet (firstContains i) x))
          (hpRadius (n + 1) ((p n) ^ 2 / 4)))) atTop (𝓝 1) :=
  robust_product_of_cyclic43 hHP firstContains p (fun n => firstLaw (p n) (hPos n).le (hSmall n))
    hPos hSmall (fun n => first_marginal (p n) (hPos n).le (hSmall n))
    (fun n => first_exclusive_lower_bound (p n) (hPos n).le (hSmall n)) hThreshold

theorem second_product_robust_of_cyclic43 (hHP : CyclicRandomHallPaige43)
    (p : ℕ → ℝ) (hPos : ∀ n, 0 < p n) (hSmall : ∀ n, p n ≤ 1 / 4)
    (hThreshold : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ (p n) ^ 2 / 4) :
    Tendsto (fun n =>
      (FiniteLaw.product (fun _ : ZMod (n + 1) => secondLaw (p n) (hPos n).le (hSmall n))).probability
        (fun x => Robust (flipThird (fun i => sampledSet (secondContains i) x))
          (hpRadius (n + 1) ((p n) ^ 2 / 4)))) atTop (𝓝 1) :=
  robust_product_of_cyclic43 hHP secondContains p (fun n => secondLaw (p n) (hPos n).le (hSmall n))
    hPos hSmall (fun n => second_marginal (p n) (hPos n).le (hSmall n))
    (fun n => second_exclusive_lower_bound (p n) (hPos n).le (hSmall n)) hThreshold

def histogram {G C : Type*} [Fintype G] [DecidableEq C] (f : G → C) (c : C) : ℕ :=
  (univ.filter fun x => f x = c).card

theorem product_weight_eq_of_histogram {G C : Type*} [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] (μ : FiniteLaw C) (f g : G → C)
    (h : ∀ c, histogram f c = histogram g c) :
    (FiniteLaw.product (fun _ : G => μ)).weight f = (FiniteLaw.product (fun _ : G => μ)).weight g := by
  change (∏ x, μ.weight (f x)) = ∏ x, μ.weight (g x)
  rw [← Fintype.prod_fiberwise' f, ← Fintype.prod_fiberwise' g]
  apply prod_congr rfl
  intro c _
  rw [prod_const, prod_const, card_univ, card_univ]
  have hF : Fintype.card { x // f x = c } = histogram f c :=
    Fintype.card_of_subtype _ (fun _ => by simp)
  have hG : Fintype.card { x // g x = c } = histogram g c :=
    Fintype.card_of_subtype _ (fun _ => by simp)
  rw [hF, hG, h c]

theorem permutation_of_histogram {G C : Type*} [Fintype G] [DecidableEq C]
    (f g : G → C) (h : ∀ c, histogram f c = histogram g c) :
    ∃ π : Equiv.Perm G, ∀ x, g (π x) = f x := by
  classical
  have hF (c : C) : Fintype.card { x // f x = c } = histogram f c :=
    Fintype.card_of_subtype _ (fun _ => by simp)
  have hG (c : C) : Fintype.card { x // g x = c } = histogram g c :=
    Fintype.card_of_subtype _ (fun _ => by simp)
  let fibers (c : C) := Fintype.equivOfCardEq ((hF c).trans ((h c).trans (hG c).symm))
  let π : Equiv.Perm G :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨π, fun x => ?_⟩
  exact (fibers (f x) ⟨x, rfl⟩).property

def FiniteLaw.uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteLaw Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonnegative _ := by positivity
  total := by
    have h : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

/-- Uniform permutations place a coloring uniformly within its histogram
class. This is the symmetry used when making consecutive blocks. -/
theorem shuffled_atoms_eq {G C : Type*} [Fintype G] [DecidableEq G] [DecidableEq C]
    (base f g : G → C) (h : ∀ c, histogram f c = histogram g c) :
    (FiniteLaw.uniform (Equiv.Perm G)).probability (fun π => base ∘ π = f) =
      (FiniteLaw.uniform (Equiv.Perm G)).probability (fun π => base ∘ π = g) := by
  classical
  obtain ⟨σ, hσ⟩ := permutation_of_histogram f g h
  let reindex : Equiv.Perm G ≃ Equiv.Perm G :=
    { toFun := fun π => σ.symm.trans π
      invFun := fun π => σ.trans π
      left_inv := fun π => by ext; simp
      right_inv := fun π => by ext; simp }
  unfold FiniteLaw.probability
  apply Fintype.sum_equiv reindex
  intro π
  have hEvent : base ∘ π = f ↔ base ∘ reindex π = g := by
    constructor
    · intro hf
      funext x
      change base (π (σ.symm x)) = g x
      rw [show base (π (σ.symm x)) = f (σ.symm x) from congrFun hf (σ.symm x), ← hσ,
        σ.apply_symm_apply]
    · intro hg
      funext x
      change base (π x) = f x
      have h := congrFun hg (σ x)
      change base (π (σ.symm (σ x))) = g (σ x) at h
      simpa only [σ.symm_apply_apply, hσ] using h
  by_cases h' : base ∘ π = f
  · rw [if_pos h', if_pos (hEvent.1 h')]
    rfl
  · rw [if_neg h', if_neg (fun hg => h' (hEvent.2 hg))]

theorem FiniteLaw.probability_nonnegative {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (E : Ω → Prop) : 0 ≤ μ.probability E := by
  classical
  unfold FiniteLaw.probability
  apply sum_nonneg
  intro x _
  split
  · exact μ.nonnegative _
  · exact le_refl _

/-- Once the fixed-size and product laws are coupled, a vanishing resize error
and a robust product law imply a robust fixed-size law. -/
theorem coupled_robustness_tendsto {G Ω : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)] [∀ n, Fintype (Ω n)]
    (μ : ∀ n, FiniteLaw (Ω n)) (product fixed : ∀ n, Ω n → Triple (G n)) (r r' : ℕ → ℝ)
    (hProduct : Tendsto (fun n => (μ n).probability (fun x => Robust (product n x) (r n)))
      atTop (𝓝 1))
    (hResize : Tendsto (fun n => (μ n).probability
      (fun x => r n < (differenceSize (product n x) (fixed n x) : ℝ) + r' n)) atTop (𝓝 0)) :
    Tendsto (fun n => (μ n).probability (fun x => Robust (fixed n x) (r' n))) atTop (𝓝 1) := by
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hFailure : Tendsto (fun n => (μ n).probability (fun x => ¬ Robust (product n x) (r n)))
      atTop (𝓝 0) := by
    simpa only [FiniteLaw.probability_not, sub_self] using hOne.sub hProduct
  have hUpper := hFailure.add hResize
  have hFixedFailure : Tendsto (fun n => (μ n).probability (fun x => ¬ Robust (fixed n x) (r' n)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hUpper)
      (fun n => (μ n).probability_nonnegative _)
      (fun n => coupled_robustness_failure (μ n) (product n) (fixed n) (r n) (r' n))
  simpa only [FiniteLaw.probability_not, sub_sub_cancel, sub_zero] using hOne.sub hFixedFailure

theorem FiniteLaw.probability_atom {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (x : Ω) :
    μ.probability (fun y => y = x) = μ.weight x := by
  classical
  unfold FiniteLaw.probability
  rw [sum_ite_eq', if_pos (mem_univ _)]

theorem FiniteLaw.ext_weight {Ω : Type*} [Fintype Ω] {μ ν : FiniteLaw Ω}
    (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ with
  | mk f hf hfTotal =>
    cases ν with
    | mk g hg hgTotal =>
      have hh : f = g := funext h
      cases hh
      rfl

theorem FiniteLaw.uniform_of_constant {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (μ : FiniteLaw Ω) (h : ∀ x y, μ.weight x = μ.weight y) : μ = FiniteLaw.uniform Ω := by
  apply FiniteLaw.ext_weight
  intro x
  have hEq : (∑ y, μ.weight y) = ∑ _y : Ω, μ.weight x :=
    sum_congr rfl (fun y _ => h y x)
  rw [μ.total, sum_const, card_univ, nsmul_eq_mul] at hEq
  have hN : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  change μ.weight x = (Fintype.card Ω : ℝ)⁻¹
  calc
    μ.weight x = (Fintype.card Ω : ℝ)⁻¹ * ((Fintype.card Ω : ℝ) * μ.weight x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    _ = _ := by rw [← hEq, mul_one]

theorem histogram_permute {G C : Type*} [Fintype G] [DecidableEq C] (f : G → C)
    (π : Equiv.Perm G) (c : C) : histogram (f ∘ π) c = histogram f c := by
  classical
  unfold histogram
  apply card_bij (fun x _ => π x)
  · intro x hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  · intro x _ y _ h
    exact π.injective h
  · intro x hx
    refine ⟨π.symm x, mem_filter.2 ⟨mem_univ _, ?_⟩, π.apply_symm_apply _⟩
    change f (π (π.symm x)) = c
    rw [π.apply_symm_apply]
    exact (mem_filter.1 hx).2

abbrev HistogramClass {G C : Type*} [Fintype G] [DecidableEq C] (base : G → C) :=
  { f : G → C // ∀ c, histogram f c = histogram base c }

noncomputable instance {G C : Type*} [Fintype G] [DecidableEq C] [Fintype C] (base : G → C) :
    Fintype (HistogramClass base) := Fintype.ofFinite _

instance {G C : Type*} [Fintype G] [DecidableEq C] (base : G → C) :
    Nonempty (HistogramClass base) := ⟨⟨base, fun _ => rfl⟩⟩

def shuffledColoring {G C : Type*} [Fintype G] [DecidableEq C] (base : G → C)
    (π : Equiv.Perm G) : HistogramClass base :=
  ⟨base ∘ π, histogram_permute base π⟩

/-- Choosing a uniform permutation of a fixed interval coloring gives the
uniform coloring of the prescribed block sizes. -/
theorem shuffledColoring_uniform {G C : Type*} [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] (base : G → C) :
    (FiniteLaw.uniform (Equiv.Perm G)).map (shuffledColoring base) =
      FiniteLaw.uniform (HistogramClass base) := by
  classical
  apply FiniteLaw.uniform_of_constant
  intro x y
  rw [← FiniteLaw.probability_atom _ x, ← FiniteLaw.probability_atom _ y,
    FiniteLaw.probability_map, FiniteLaw.probability_map]
  simp only [Subtype.ext_iff, shuffledColoring]
  exact shuffled_atoms_eq base x y (fun c => (x.property c).trans (y.property c).symm)

def FiniteLaw.restrict {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (E : Ω → Prop)
    [Fintype { x // E x }] (hPos : 0 < μ.probability E) : FiniteLaw { x // E x } := by
  classical
  refine ⟨fun x => μ.weight x / μ.probability E,
    fun x => div_nonneg (μ.nonnegative _) hPos.le, ?_⟩
  rw [← sum_div]
  have h : (∑ x : {x // E x}, μ.weight x) = μ.probability E := by
    unfold FiniteLaw.probability
    rw [← sum_filter]
    exact (sum_subtype _ (fun x => by simp) _).symm
  rw [h, div_self hPos.ne']

/-- Conditioned on its block sizes, the finite product coloring agrees with
the coloring produced by a uniform permutation of a prescribed template. -/
theorem product_given_histogram_is_shuffle {G C : Type*} [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] (μ : FiniteLaw C) (base : G → C)
    (hPos : 0 < (FiniteLaw.product (fun _ : G => μ)).probability
      (fun x => ∀ c, histogram x c = histogram base c)) :
    (FiniteLaw.product (fun _ : G => μ)).restrict (fun x => ∀ c, histogram x c = histogram base c)
        hPos = (FiniteLaw.uniform (Equiv.Perm G)).map (shuffledColoring base) := by
  rw [shuffledColoring_uniform]
  apply FiniteLaw.uniform_of_constant
  intro x y
  have hSame := product_weight_eq_of_histogram (G := G) μ (x : G → C) (y : G → C)
    (fun c => (x.property c).trans (y.property c).symm)
  exact congrArg (fun val : ℝ => val /
    (FiniteLaw.product (fun _ : G => μ)).probability (fun z => ∀ c, histogram z c = histogram base c)) hSame

theorem permutationPrefix_card {G : Type*} [Fintype G] [DecidableEq G] {N k : ℕ}
    (π : Fin N ≃ G) (hk : k ≤ N) : (permutationPrefix π k).card = k := by
  let f : Fin k ↪ G := (Fin.castLEEmb hk).trans π.toEmbedding
  have hSet : permutationPrefix π k = (univ : Finset (Fin k)).image f := by
    ext x
    simp only [permutationPrefix, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      exact ⟨⟨(π.symm x).val, hx⟩, π.apply_symm_apply x⟩
    · rintro ⟨i, rfl⟩
      simpa [f] using i.isLt
  rw [hSet, card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]

theorem block_card {G : Type*} [Fintype G] [DecidableEq G] {N lo hi : ℕ}
    (π : Fin N ≃ G) (hLo : lo ≤ hi) (hHi : hi ≤ N) : (block π lo hi).card = hi - lo := by
  unfold block
  have hSub : permutationPrefix π lo ⊆ permutationPrefix π hi := by
    intro x hx
    simp only [permutationPrefix, mem_filter, mem_univ, true_and] at hx ⊢
    omega
  rw [card_sdiff, inter_eq_left.2 hSub, permutationPrefix_card π hHi,
    permutationPrefix_card π (hLo.trans hHi)]

theorem blocks_disjoint {G : Type*} [Fintype G] [DecidableEq G] {N lo hi lo' hi' : ℕ}
    (π : Fin N ≃ G) (h : hi ≤ lo') : Disjoint (block π lo hi) (block π lo' hi') := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hX := (mem_sdiff.1 hx).1
  have hY := (mem_sdiff.1 hy).2
  simp only [permutationPrefix, mem_filter, mem_univ, true_and] at hX hY
  omega

theorem second_fixed_blocks_cards {G : Type*} [Fintype G] [DecidableEq G] {N h : ℕ}
    (π : Fin N ≃ G) (hSize : 5 * h ≤ N) :
    ∀ i, (secondBlocks π (2 * h) h h h i).card = 2 * h := by
  intro i
  let both := block π (2 * h + h + h) (2 * h + h + h + h)
  have hBoth : both.card = h := by
    rw [block_card π (by omega) (by omega)]
    omega
  fin_cases i
  · change (block π 0 (2 * h)).card = 2 * h
    rw [block_card π (by omega) (by omega), Nat.sub_zero]
  · change (block π (2 * h) (2 * h + h) ∪ both).card = _
    rw [card_union_of_disjoint (blocks_disjoint π (by omega)), block_card π (by omega) (by omega), hBoth]
    omega
  · change (block π (2 * h + h) (2 * h + h + h) ∪ both).card = _
    rw [card_union_of_disjoint (blocks_disjoint π (by omega)), block_card π (by omega) (by omega), hBoth]
    omega

def FiniteLaw.pair {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : FiniteLaw Ω)
    (ν : FiniteLaw Ω') : FiniteLaw (Ω × Ω') where
  weight x := μ.weight x.1 * ν.weight x.2
  nonnegative x := mul_nonneg (μ.nonnegative _) (ν.nonnegative _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ν.total, mul_one, μ.total]

theorem FiniteLaw.pair_probability {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (P : Ω × Ω' → Prop) :
    (μ.pair ν).probability P = ∑ x, μ.weight x * ν.probability (fun y => P (x, y)) := by
  classical
  rw [FiniteLaw.probability, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [FiniteLaw.probability, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases h : P (x, y) <;> simp [h, FiniteLaw.pair]

theorem FiniteLaw.pair_swap_probability {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (P : Ω × Ω' → Prop) :
    (μ.pair ν).probability P = (ν.pair μ).probability (fun x => P x.swap) := by
  classical
  rw [FiniteLaw.probability, FiniteLaw.probability, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases h : P (x, y) <;> simp [h, FiniteLaw.pair, mul_comm]

theorem product_law_permute {G C : Type*} [Fintype G] [DecidableEq G] [Fintype C]
    (μ : FiniteLaw C) (π : Equiv.Perm G) :
    (FiniteLaw.product (fun _ : G => μ)).map (fun x => x ∘ π) = FiniteLaw.product (fun _ : G => μ) := by
  classical
  apply FiniteLaw.ext_weight
  intro c
  rw [← FiniteLaw.probability_atom _ c, FiniteLaw.probability_map, FiniteLaw.probability]
  have hEvent (x : G → C) : x ∘ π = c ↔ x = c ∘ π.symm := by
    constructor <;> intro h <;> funext y
    · simpa using congrFun h (π.symm y)
    · simpa using congrFun h (π y)
  simp_rw [hEvent]
  rw [sum_ite_eq', if_pos (mem_univ _)]
  change (∏ x, μ.weight (c (π.symm x))) = ∏ x, μ.weight (c x)
  exact Fintype.prod_equiv π.symm _ _ (fun _ => rfl)

theorem shuffled_same_histogram {G C : Type*} [Fintype G] [DecidableEq G] [DecidableEq C]
    (base₁ base₂ : G → C) (h : ∀ c, histogram base₁ c = histogram base₂ c) (P : (G → C) → Prop) :
    (FiniteLaw.uniform (Equiv.Perm G)).probability (fun π => P (base₁ ∘ π)) =
      (FiniteLaw.uniform (Equiv.Perm G)).probability (fun π => P (base₂ ∘ π)) := by
  classical
  obtain ⟨σ, hσ⟩ := permutation_of_histogram base₁ base₂ h
  let reindex : Equiv.Perm G ≃ Equiv.Perm G :=
    { toFun := fun π => π.trans σ
      invFun := fun π => π.trans σ.symm
      left_inv := fun π => by ext; simp
      right_inv := fun π => by ext; simp }
  unfold FiniteLaw.probability
  apply Fintype.sum_equiv reindex
  intro π
  have hEq : base₁ ∘ π = base₂ ∘ reindex π := by
    funext x
    exact (hσ (π x)).symm
  simp only [hEq, FiniteLaw.uniform]

/-- Randomizing the original coloring and its resized version by the same
permutation preserves the product law on the first side. On the second
side it gives the uniform law of the prescribed histogram. -/
theorem resize_coloring_coupling {G C : Type*} [Fintype G] [DecidableEq G]
    [Fintype C] [DecidableEq C] (μ : FiniteLaw C) (base : G → C) (resize : (G → C) → (G → C))
    (hSize : ∀ x c, histogram (resize x) c = histogram base c) :
    ∃ joint : FiniteLaw ((G → C) × (G → C)),
      (∀ P : (G → C) → Prop, joint.probability (fun y => P y.1) =
        (FiniteLaw.product (fun _ : G => μ)).probability P) ∧
      (∀ P : (G → C) → Prop, joint.probability (fun y => P y.2) =
        (FiniteLaw.uniform (Equiv.Perm G)).probability (fun π => P (base ∘ π))) ∧
      (∀ y, 0 < joint.weight y → ∃ x : G → C, ∃ π : Equiv.Perm G,
        y.1 = x ∘ π ∧ y.2 = resize x ∘ π) := by
  classical
  let product := FiniteLaw.product (fun _ : G => μ)
  let uniform := FiniteLaw.uniform (Equiv.Perm G)
  let gather (ω : (G → C) × Equiv.Perm G) := (ω.1 ∘ ω.2, resize ω.1 ∘ ω.2)
  let law := product.pair uniform
  refine ⟨law.map gather, ?_, ?_, ?_⟩
  · intro P
    rw [FiniteLaw.probability_map]
    change (product.pair uniform).probability (fun ω => P (ω.1 ∘ ω.2)) = _
    rw [FiniteLaw.pair_swap_probability, FiniteLaw.pair_probability]
    have hTerm (π : Equiv.Perm G) :
        product.probability (fun x => P (x ∘ π)) = product.probability P := by
      rw [← FiniteLaw.probability_map]
      exact congrArg (fun m : FiniteLaw (G → C) => m.probability P) (product_law_permute μ π)
    change (∑ π, uniform.weight π * product.probability (fun x => P (x ∘ π))) = _
    simp only [hTerm, ← sum_mul, uniform.total, one_mul]
    rfl
  · intro P
    rw [FiniteLaw.probability_map]
    change (product.pair uniform).probability (fun ω => P (resize ω.1 ∘ ω.2)) = _
    rw [FiniteLaw.pair_probability]
    have hTerm (x : G → C) :
        uniform.probability (fun π => P (resize x ∘ π)) =
          uniform.probability (fun π => P (base ∘ π)) :=
      shuffled_same_histogram (resize x) base (hSize x) P
    simp only [hTerm, ← sum_mul, product.total, one_mul]
    rfl
  · intro y hy
    obtain ⟨ω, rfl, _⟩ := law.exists_of_map_positive gather y hy
    exact ⟨ω.1, ω.2, rfl, rfl⟩

end

end Lax902677Proofs.DenseExact
