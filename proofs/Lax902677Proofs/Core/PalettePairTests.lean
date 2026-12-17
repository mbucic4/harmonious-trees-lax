import Lax902677Proofs.Core.CyclicFibres
import Lax902677Proofs.FiniteExpectations
import Mathlib.Data.Fin.VecNotation

/-! ## Quartet -/

section

/-! The four labels in a palette group, and their two-coordinate laws. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {G : Type*} [AddCommGroup G]

def quartet (d : G) (p : G × G × G) : Fin 4 → G :=
  ![p.1, p.2.1, p.2.2, d + p.1 + p.2.2 - p.2.1]

theorem quartet_displacement (d : G) (p : G × G × G) :
    (quartet d p 1 - quartet d p 0) + (quartet d p 3 - quartet d p 2) = d := by
  simp [quartet]
  abel

private theorem quartet_pair_equiv_lt (d : G) {i j : Fin 4} (hij : i < j) :
    ∃ e : (G × G × G) ≃ (G × G × G), ∀ p, (e p).1 = quartet d p i ∧ (e p).2.1 = quartet d p j := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
  · exact ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨Equiv.prodCongr (Equiv.refl G) (Equiv.prodComm G G), ?_⟩
    exact fun _ => ⟨rfl, rfl⟩
  · refine ⟨{
      toFun := fun p => (p.1, d + p.1 + p.2.2 - p.2.1, p.2.2)
      invFun := fun p => (p.1, d + p.1 + p.2.2 - p.2.1, p.2.2)
      left_inv := ?_
      right_inv := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
    all_goals
      rintro ⟨x, y, z⟩
      simp
  · refine ⟨{
      toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩
  · refine ⟨{
      toFun := fun p => (p.2.1, d + p.1 + p.2.2 - p.2.1, p.2.2)
      invFun := fun p => (p.2.1 + p.1 - d - p.2.2, p.1, p.2.2)
      left_inv := ?_
      right_inv := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
    all_goals
      rintro ⟨x, y, z⟩
      simp only [Prod.mk.injEq, and_true, true_and]
      abel
  · refine ⟨{
      toFun := fun p => (p.2.2, d + p.1 + p.2.2 - p.2.1, p.2.1)
      invFun := fun p => (p.2.1 + p.2.2 - d - p.1, p.2.2, p.1)
      left_inv := ?_
      right_inv := ?_ }, fun _ => ⟨rfl, rfl⟩⟩
    all_goals
      rintro ⟨x, y, z⟩
      simp only [Prod.mk.injEq, and_true, true_and]
      abel

/-- Any two positions are the first two coordinates of an invertible change of variables. -/
theorem quartet_pair_equiv (d : G) {i j : Fin 4} (hij : i ≠ j) :
    ∃ e : (G × G × G) ≃ (G × G × G), ∀ p, (e p).1 = quartet d p i ∧ (e p).2.1 = quartet d p j := by
  rcases lt_or_gt_of_ne hij with hLt | hGt
  · exact quartet_pair_equiv_lt d hLt
  · obtain ⟨e, he⟩ := quartet_pair_equiv_lt d hGt
    let swap : (G × G × G) ≃ (G × G × G) :=
      { toFun := fun p => (p.2.1, p.1, p.2.2)
        invFun := fun p => (p.2.1, p.1, p.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨e.trans swap, fun p => ⟨(he p).2, (he p).1⟩⟩

variable [Fintype G]

theorem probability_uniform_permute {A : Type*} [Fintype A] [Nonempty A]
    (e : Equiv.Perm A) (P : A → Prop) :
    (FiniteLaw.uniform A).probability (fun x => P (e x)) =
      (FiniteLaw.uniform A).probability P := by
  classical
  unfold FiniteLaw.probability
  apply Fintype.sum_equiv e
  intro x
  rfl

private theorem uniform_pair {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (FiniteLaw.uniform A).pair (FiniteLaw.uniform B) = FiniteLaw.uniform (A × B) := by
  exact FiniteLaw.uniform_of_constant _ (fun _ _ => rfl)

/-- Every ordered pair of distinct positions has the independent uniform law. -/
theorem quartet_probability_pair (d : G) {i j : Fin 4} (hij : i ≠ j) (P : G × G → Prop) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => P (quartet d p i, quartet d p j)) =
      (FiniteLaw.uniform (G × G)).probability P := by
  obtain ⟨e, he⟩ := quartet_pair_equiv d hij
  have hEvent : (fun p => P (quartet d p i, quartet d p j)) =
      (fun p => P ((e p).1, (e p).2.1)) := by
    funext p
    rw [(he p).1, (he p).2]
  rw [hEvent, probability_uniform_permute e (fun p => P (p.1, p.2.1))]
  rw [← uniform_pair, ← uniform_pair (A := G) (B := G), FiniteLaw.pair_probability,
    FiniteLaw.pair_probability]
  apply sum_congr rfl
  intro x _
  congr 1
  rw [FiniteLaw.pair_probability]
  unfold FiniteLaw.probability
  apply sum_congr rfl
  intro y _
  by_cases hy : P (x, y) <;> simp [hy, FiniteLaw.total]

omit [Fintype G] in
private theorem neq_add_one (i : Fin 4) : i ≠ i + 1 := by
  fin_cases i <;> decide

/-- A single colour or label coordinate in a group is uniform. -/
theorem quartet_probability_one (d : G) (i : Fin 4) (P : G → Prop) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => P (quartet d p i)) =
      (FiniteLaw.uniform G).probability P := by
  rw [quartet_probability_pair d (neq_add_one i) (fun q => P q.1)]
  rw [← uniform_pair, FiniteLaw.pair_probability, FiniteLaw.probability]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx, FiniteLaw.probability, FiniteLaw.total]

theorem probability_uniform_mem {A : Type*} [Fintype A] [Nonempty A] (S : Finset A) :
    (FiniteLaw.uniform A).probability (fun x => x ∈ S) = (S.card : ℝ) / Fintype.card A := by
  classical
  unfold FiniteLaw.probability
  calc
    _ = ∑ x, @ite ℝ (x ∈ S) (Finset.decidableMem x S) ((FiniteLaw.uniform A).weight x) 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> simp [hx]
    _ = ∑ x ∈ S, (FiniteLaw.uniform A).weight x := by
      calc
        _ = ∑ x ∈ (univ : Finset A).filter (fun x => x ∈ S), (FiniteLaw.uniform A).weight x :=
          (sum_filter ..).symm
        _ = _ := by rw [filter_mem_eq_inter, univ_inter]
    _ = _ := by simp [FiniteLaw.uniform, div_eq_mul_inv]

/-- In particular either proposed increment meets any set with its uniform probability. -/
theorem quartet_probability_increment [DecidableEq G] (d : G) {i j : Fin 4} (hij : i ≠ j)
    (S : Finset G) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => quartet d p j - quartet d p i ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
  rw [quartet_probability_pair d hij (fun q => q.2 - q.1 ∈ S), ← uniform_pair,
    FiniteLaw.pair_probability]
  have hTrans (x : G) : (FiniteLaw.uniform G).probability (fun y => y - x ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
    calc
      _ = (FiniteLaw.uniform G).probability (fun y => (Equiv.subRight x) y ∈ S) := by
        simp only [Equiv.subRight_apply]
      _ = _ := (probability_uniform_permute (Equiv.subRight x) (fun y => y ∈ S)).trans
        (probability_uniform_mem S)
  simp only [hTrans, ← sum_mul, FiniteLaw.total, one_mul]

theorem quartet_probability_offset_mem (d : G) (i : Fin 4) (offset : G) (S : Finset G) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => quartet d p i + offset ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
  rw [quartet_probability_one d i (fun x => x + offset ∈ S)]
  calc
    _ = (FiniteLaw.uniform G).probability (fun x => (Equiv.addRight offset) x ∈ S) := rfl
    _ = _ := (probability_uniform_permute (Equiv.addRight offset) (fun x => x ∈ S)).trans
      (probability_uniform_mem S)

/-- An affine test involving two different proposal positions has the same
hit probability after fixing the first position. -/
theorem quartet_probability_pair_offset (d : G) {i j : Fin 4} (hij : i ≠ j)
    (offset : G → G) (perm : Equiv.Perm G) (S : Finset G) :
    (FiniteLaw.uniform (G × G × G)).probability
      (fun p => offset (quartet d p i) + perm (quartet d p j) ∈ S) = (S.card : ℝ) / Fintype.card G := by
  rw [quartet_probability_pair d hij (fun p => offset p.1 + perm p.2 ∈ S), ← uniform_pair,
    FiniteLaw.pair_probability]
  have hInner (x : G) : (FiniteLaw.uniform G).probability (fun y => offset x + perm y ∈ S) =
      (S.card : ℝ) / Fintype.card G := by
    let e := perm.trans (Equiv.addLeft (offset x))
    exact (probability_uniform_permute e (fun g => g ∈ S)).trans (probability_uniform_mem S)
  simp only [hInner, ← sum_mul, FiniteLaw.total, one_mul]

end Lax902677Proofs.Compact

end

/-! ## Palette Pair Tests -/

section

/-! Covariate tests for simultaneous observations in one palette batch. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {n : ℕ} [NeZero n]

/-- A repeated label has a bounded fibre even when the modulus is even. -/
theorem quartet_probability_linear_mem_le (d offset : ZMod n) (i : Fin 4) {k : ℕ} (hk : 0 < k)
    (S : Finset (ZMod n)) : (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability
      (fun p => (k : ZMod n) * quartet d p i + offset ∈ S) ≤ (S.card : ℝ) * k / n := by
  classical
  let preimage := (univ : Finset (ZMod n)).filter fun x => (k : ZMod n) * x + offset ∈ S
  have hEvent : (fun x => (k : ZMod n) * x + offset ∈ S) = (fun x => x ∈ preimage) := by
    funext x
    simp [preimage]
  rw [quartet_probability_one d i (fun x => (k : ZMod n) * x + offset ∈ S), hEvent,
    probability_uniform_mem, ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  have hNat : preimage.card ≤ S.card * k := by
    have hSets : preimage = S.biUnion (fun y => univ.filter (fun x => (k : ZMod n) * x + offset = y)) := by
      ext x
      simp only [preimage, mem_filter, mem_univ, true_and, mem_biUnion]
      exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨_, hy, rfl⟩; exact hy⟩
    rw [hSets]
    apply card_biUnion_le.trans
    simpa only [sum_const, smul_eq_mul] using sum_le_sum (fun y (_ : y ∈ S) =>
      CompactDense.nat_affine_fibre_card_le hk offset y)
  exact_mod_cast hNat

theorem probability_le_of_expect_domination {A : Type*} [Fintype A] (law base : FiniteLaw A) (K : ℝ)
    (hDom : ∀ f : A → ℝ, (∀ x, 0 ≤ f x) → law.expect f ≤ K * base.expect f) (E : A → Prop) :
    law.probability E ≤ K * base.probability E := by
  classical
  let f (x : A) : ℝ := if E x then 1 else 0
  have hExpect (μ : FiniteLaw A) : μ.expect f = μ.probability E := by
    unfold FiniteLaw.expect FiniteLaw.probability
    apply sum_congr rfl
    intro x _
    by_cases hx : E x <;> simp [f, hx]
  rw [← hExpect law, ← hExpect base]
  exact hDom f (fun x => by unfold f; split_ifs <;> norm_num)

/-- With two different slots the tested sum is uniform. With a single
slot the doubling map can have fibres of size two. -/
theorem quartet_probability_sum_mem_le (d offset : ZMod n) (i j : Fin 4) (S : Finset (ZMod n)) :
    (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability
      (fun p => quartet d p i + quartet d p j + offset ∈ S) ≤ 2 * S.card / n := by
  by_cases h : i = j
  · subst j
    simpa only [Nat.cast_ofNat, mul_comm (2 : ℝ), two_mul] using
      quartet_probability_linear_mem_le d offset i (show 0 < (2 : ℕ) by decide) S
  · have he := quartet_probability_pair_offset d h (fun x => x + offset) (Equiv.refl _) S
    have hAssoc (p : ZMod n × ZMod n × ZMod n) :
        quartet d p i + quartet d p j + offset =
          (quartet d p i + offset) + (Equiv.refl (ZMod n)) (quartet d p j) := by
      simp only [Equiv.refl_apply]
      abel
    simp_rw [hAssoc, he, ZMod.card]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) S.card]) (Nat.cast_nonneg _)

/-- A difference test on the same slot is constant. In the graph
application this corresponds exactly to the incident edge that is omitted. -/
theorem quartet_probability_sub_mem (d offset : ZMod n) {i j : Fin 4} (h : i ≠ j)
    (S : Finset (ZMod n)) :
    (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability
      (fun p => quartet d p i - quartet d p j + offset ∈ S) = (S.card : ℝ) / n := by
  have he := quartet_probability_pair_offset d h (fun x => x + offset) (Equiv.neg _) S
  have hAssoc (p : ZMod n × ZMod n × ZMod n) :
      quartet d p i - quartet d p j + offset =
        (quartet d p i + offset) + (Equiv.neg (ZMod n)) (quartet d p j) := by
    simp only [Equiv.neg_apply]
    abel
  simpa only [← hAssoc, ZMod.card] using he

theorem quartet_probability_sub_from_mem (d offset : ZMod n) (i : Fin 4) (S : Finset (ZMod n)) :
    (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability
      (fun p => offset - quartet d p i ∈ S) = (S.card : ℝ) / n := by
  rw [quartet_probability_one d i (fun a => offset - a ∈ S)]
  let e : Equiv.Perm (ZMod n) := (Equiv.neg (ZMod n)).trans (Equiv.addLeft offset)
  have he := (probability_uniform_permute e (fun a => a ∈ S)).trans (by
    rw [probability_uniform_mem, ZMod.card])
  have hApply (x : ZMod n) : e x = offset + -x := rfl
  simpa only [hApply, sub_eq_add_neg] using he

inductive PalettePairProbe (n : ℕ)
  | translated (slot : Fin 4) (offset : ZMod n)
  | reflected (slot : Fin 4) (offset : ZMod n)
  | sum (left right : Fin 4) (offset : ZMod n)
  | difference (left right : Fin 4) (distinct : left ≠ right) (offset : ZMod n)

def PalettePairProbe.value (d : ZMod n) (p : ZMod n × ZMod n × ZMod n) : PalettePairProbe n → ZMod n
  | .translated s a => quartet d p s + a
  | .reflected s a => a - quartet d p s
  | .sum s t a => quartet d p s + quartet d p t + a
  | .difference s t _ a => quartet d p s - quartet d p t + a

theorem PalettePairProbe.uniform_hit_le (test : PalettePairProbe n) (d : ZMod n) (S : Finset (ZMod n)) :
    (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).probability (fun p => test.value d p ∈ S) ≤
      2 * S.card / n := by
  have hDouble : (S.card : ℝ) / n ≤ 2 * S.card / n :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) S.card]) (Nat.cast_nonneg n)
  cases test with
  | translated s a =>
    simp only [PalettePairProbe.value, quartet_probability_offset_mem, ZMod.card]
    exact hDouble
  | reflected s a =>
    simp only [PalettePairProbe.value, quartet_probability_sub_from_mem]
    exact hDouble
  | sum s t a => exact quartet_probability_sum_mem_le d a s t S
  | difference s t h a => exact (quartet_probability_sub_mem d a h S).le.trans hDouble

theorem PalettePairProbe.probability_hit_factor_le (test : PalettePairProbe n) (d : ZMod n) (S : Finset (ZMod n))
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.probability (fun p => test.value d p ∈ S) ≤ K * (2 * S.card / n) :=
  (probability_le_of_expect_domination law _ K hDom _).trans
    (mul_le_mul_of_nonneg_left (test.uniform_hit_le d S) hK)

theorem PalettePairProbe.probability_hit_le (test : PalettePairProbe n) (d : ZMod n) (S : Finset (ZMod n))
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ 2 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.probability (fun p => test.value d p ∈ S) ≤ 4 * S.card / n :=
  (test.probability_hit_factor_le d S law 2 (by norm_num) hDom).trans_eq (by ring)

noncomputable def weightedIncidences {A J : Type*} [Fintype J] (weight : J → ℝ)
    (test : J → A → Prop) (x : A) : ℝ := by
  classical
  exact ∑ j, if test j x then weight j else 0

theorem expect_weightedIncidences {A J : Type*} [Fintype A] [Fintype J] (law : FiniteLaw A)
    (weight : J → ℝ) (test : J → A → Prop) :
    law.expect (weightedIncidences weight test) = ∑ j, weight j * law.probability (test j) := by
  classical
  unfold FiniteLaw.expect weightedIncidences
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold FiniteLaw.probability
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : test j x <;> simp [h, mul_comm]

theorem expect_weightedIncidences_le {A J : Type*} [Fintype A] [Fintype J] (law : FiniteLaw A)
    (weight : J → ℝ) (test : J → A → Prop) (limit : J → ℝ)
    (hWeight : ∀ j, 0 ≤ weight j) (hTest : ∀ j, law.probability (test j) ≤ limit j) :
    law.expect (weightedIncidences weight test) ≤ ∑ j, weight j * limit j := by
  rw [expect_weightedIncidences]
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hTest j) (hWeight j))

theorem weightedIncidences_le_card {A J : Type*} [Fintype J] (weight : J → ℝ) (test : J → A → Prop)
    (x : A) (M : ℝ) (hWeight : ∀ j, weight j ≤ M) :
    let _ := Classical.propDecidable
    weightedIncidences weight test x ≤ (((univ : Finset J).filter (fun j => test j x)).card : ℝ) * M := by
  classical
  dsimp only
  calc
    _ = ∑ j ∈ (univ : Finset J).filter (fun j => test j x), weight j := by
      unfold weightedIncidences
      rw [sum_filter]
    _ ≤ ∑ _j ∈ (univ : Finset J).filter (fun j => test j x), M := sum_le_sum fun j _ => hWeight j
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

end Lax902677Proofs.Compact

end
