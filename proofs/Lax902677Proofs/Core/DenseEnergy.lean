import Lax902677Proofs.CyclicConvolution
import Lax902677Proofs.WeightedGreedyIteration

/-! ## Multiset Geometry -/

section

/-! A labelled multiset is represented by its distinct occurrence indices. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open WeightedGreedy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] {s : ℕ}

noncomputable section

abbrev Occurrence (s : ℕ) (G : Type*) := Fin s ⊕ G

def multiplicity (w : Fin s → G) (x : G) : ℕ := (univ.filter (fun i => w i = x)).card

omit [AddCommGroup G] in
theorem sum_multiplicity_weighted (w : Fin s → G) (f : G → ℝ) :
    (∑ x, (multiplicity w x : ℝ)*f x) = ∑ i, f (w i) := by
  calc
    _ = ∑ x : G, ∑ i : Fin s, if w i = x then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    _ = ∑ i : Fin s, ∑ x : G, if w i = x then f x else 0 := sum_comm
    _ = _ := by simp

omit [AddCommGroup G] in
theorem sum_multiplicity (w : Fin s → G) : (∑ x, (multiplicity w x : ℝ)) = s := by
  simpa using sum_multiplicity_weighted w (fun _ => 1)

def indicator (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

omit [AddCommGroup G] in
theorem sum_indicator (S : Finset G) : (∑ x, indicator S x) = S.card := by
  unfold indicator
  rw [← sum_filter]
  simp

omit [AddCommGroup G] in
theorem sum_indicator_sq (S : Finset G) : (∑ x, (indicator S x)^2) = S.card := by
  have h (x : G) : (indicator S x)^2 = indicator S x := by unfold indicator; split_ifs <;> norm_num
  simp_rw [h]
  exact sum_indicator S

def goodPairs (w : Fin s → G) (V C : Finset G) : Finset (Fin s × G) :=
  ((univ : Finset (Fin s)).product V).filter (fun p => w p.1 + p.2 ∈ C)

omit [Fintype G] in
@[simp] theorem mem_goodPairs {w : Fin s → G} {V C : Finset G} {p : Fin s × G} :
    p ∈ goodPairs w V C ↔ p.2 ∈ V ∧ w p.1 + p.2 ∈ C := by
  rcases p with ⟨i,y⟩
  simp [goodPairs]

def candidate (w : Fin s → G) (p : Fin s × G) : Edge (Occurrence s G) :=
  ![Sum.inl p.1, Sum.inr p.2, Sum.inr (w p.1 + p.2)]

omit [Fintype G] [DecidableEq G] in
theorem candidate_injective (w : Fin s → G) : Function.Injective (candidate w) := by
  intro a b h
  have h₀ : (Sum.inl a.1 : Occurrence s G) = Sum.inl b.1 := congrFun h 0
  have h₁ : (Sum.inr a.2 : Occurrence s G) = Sum.inr b.2 := congrFun h 1
  exact Prod.ext (Sum.inl.inj h₀) (Sum.inr.inj h₁)

def matchingParts (V C : Finset G) : Fin 3 → Finset (Occurrence s G) :=
  ![(univ : Finset (Fin s)).image Sum.inl, V.image Sum.inr, C.image Sum.inr]

def weightedState (w : Fin s → G) (V C : Finset G) : State (Occurrence s G) where
  parts := matchingParts V C
  weight e := if e ∈ (goodPairs w V C).image (candidate w) then 1 else 0
  weight_nonneg e := by split_ifs <;> norm_num
  support e he i := by
    split_ifs at he with h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      obtain ⟨hpV, hpC⟩ := mem_goodPairs.1 hp
      fin_cases i
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ hpV
      · exact mem_image_of_mem _ hpC
    · exact (lt_irrefl 0 he).elim

omit [Fintype G] in
theorem weightedState_parts_card (w : Fin s → G) {V C : Finset G} (hV : V.card = s) (hC : C.card = s)
    (i : Fin 3) : ((weightedState w V C).parts i).card = s := by
  fin_cases i
  · change ((univ : Finset (Fin s)).image (Sum.inl : Fin s → Occurrence s G)).card = s
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  · change (V.image (Sum.inr : G → Occurrence s G)).card = s
    rw [card_image_of_injective _ Sum.inr_injective, hV]
  · change (C.image (Sum.inr : G → Occurrence s G)).card = s
    rw [card_image_of_injective _ Sum.inr_injective, hC]

omit [Fintype G] in
theorem positive_weight_iff {w : Fin s → G} {V C : Finset G} {e : Edge (Occurrence s G)} :
    0 < (weightedState w V C).weight e ↔ ∃ p ∈ goodPairs w V C, candidate w p = e := by
  change 0 < (if e ∈ (goodPairs w V C).image (candidate w) then (1 : ℝ) else 0) ↔ _
  split_ifs with he
  · exact ⟨fun _ => mem_image.1 he, fun _ => zero_lt_one⟩
  · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (he (mem_image.2 h)).elim⟩

private theorem sum_supported_weights (w : Fin s → G) (V C : Finset G) (P : Edge (Occurrence s G) → Prop)
    [DecidablePred P] :
    (∑ e, if P e then (weightedState w V C).weight e else 0) =
      ((goodPairs w V C).filter (fun p => P (candidate w p))).card := by
  let F := (goodPairs w V C).image (candidate w)
  calc
    _ = ∑ e ∈ F, if P e then (1 : ℝ) else 0 := by
      have hF : (univ : Finset (Edge (Occurrence s G))).filter (· ∈ F) = F := by ext; simp
      rw [← hF, sum_filter]
      apply sum_congr rfl
      intro e _
      change (if P e then (if e ∈ F then (1 : ℝ) else 0) else 0) = _
      by_cases he : e ∈ F <;> by_cases hp : P e <;> simp [he,hp]
    _ = _ := by rw [sum_image (candidate_injective w).injOn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weightedState_degree_card (w : Fin s → G) (V C : Finset G) (x : Vertex (Occurrence s G)) :
    (weightedState w V C).degree x =
      ((goodPairs w V C).filter (fun p => candidate w p x.1 = x.2)).card :=
  sum_supported_weights w V C _

theorem weightedState_codegree_card (w : Fin s → G) (V C : Finset G) (x y : Vertex (Occurrence s G)) :
    (weightedState w V C).codegree x y =
      ((goodPairs w V C).filter (fun p => candidate w p x.1 = x.2 ∧ candidate w p y.1 = y.2)).card :=
  sum_supported_weights w V C _

theorem weightedState_degree_first (w : Fin s → G) (V C : Finset G) (i : Fin s) :
    (weightedState w V C).degree (0, Sum.inl i) = ∑ y ∈ V, indicator C (w i+y) := by
  rw [weightedState_degree_card]
  have hF : (goodPairs w V C).filter (fun p => candidate w p 0 = Sum.inl i) =
      (V.filter (fun y => w i+y ∈ C)).image (fun y => (i,y)) := by
    ext ⟨j,y⟩
    constructor
    · intro h
      obtain ⟨hp, hij⟩ := mem_filter.1 h
      have hji : j = i := Sum.inl.inj hij
      subst j
      exact mem_image.2 ⟨y, mem_filter.2 (mem_goodPairs.1 hp), rfl⟩
    · rintro h
      obtain ⟨z,hz,he⟩ := mem_image.1 h
      have hji : i = j := congrArg Prod.fst he
      have hzy : z = y := congrArg Prod.snd he
      subst j
      subst z
      exact mem_filter.2 ⟨mem_goodPairs.2 (mem_filter.1 hz), rfl⟩
  change (((goodPairs w V C).filter (fun p => candidate w p 0 = Sum.inl i)).card : ℝ) = _
  rw [hF, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp only [indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weightedState_degree_second (w : Fin s → G) {V C : Finset G} {y : G} (hy : y ∈ V) :
    (weightedState w V C).degree (1, Sum.inr y) = ∑ i, indicator C (w i+y) := by
  rw [weightedState_degree_card]
  have hF : (goodPairs w V C).filter (fun p => candidate w p 1 = Sum.inr y) =
      (univ.filter (fun i => w i+y ∈ C)).image (fun i => (i,y)) := by
    ext ⟨i,z⟩
    constructor
    · intro h
      obtain ⟨hp, hzy⟩ := mem_filter.1 h
      have hzy' : z = y := Sum.inr.inj hzy
      subst z
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, (mem_goodPairs.1 hp).2⟩, rfl⟩
    · rintro h
      obtain ⟨j,hj,he⟩ := mem_image.1 h
      have hij : j = i := congrArg Prod.fst he
      have hzy : y = z := congrArg Prod.snd he
      subst j
      subst z
      exact mem_filter.2 ⟨mem_goodPairs.2 ⟨hy, (mem_filter.1 hj).2⟩, rfl⟩
  change (((goodPairs w V C).filter (fun p => candidate w p 1 = Sum.inr y)).card : ℝ) = _
  rw [hF, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp only [indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weightedState_degree_third (w : Fin s → G) {V C : Finset G} {z : G} (hz : z ∈ C) :
    (weightedState w V C).degree (2, Sum.inr z) = ∑ i, indicator V (z-w i) := by
  rw [weightedState_degree_card]
  have hF : (goodPairs w V C).filter (fun p => candidate w p 2 = Sum.inr z) =
      (univ.filter (fun i => z-w i ∈ V)).image (fun i => (i,z-w i)) := by
    ext ⟨i,y⟩
    constructor
    · intro h
      obtain ⟨hp, hc⟩ := mem_filter.1 h
      have hEq : w i+y = z := Sum.inr.inj hc
      have hy : z-w i = y := by rw [← hEq]; abel
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hy ▸ (mem_goodPairs.1 hp).1⟩, Prod.ext rfl hy⟩
    · rintro h
      obtain ⟨j,hj,he⟩ := mem_image.1 h
      have hij : j = i := congrArg Prod.fst he
      subst j
      have hy : z-w i = y := congrArg Prod.snd he
      have hEq : w i+y = z := by rw [← hy]; abel
      refine mem_filter.2 ⟨mem_goodPairs.2 ⟨hy ▸ (mem_filter.1 hj).2, hEq ▸ hz⟩, ?_⟩
      change Sum.inr (w i+y) = Sum.inr z
      rw [hEq]
  change (((goodPairs w V C).filter (fun p => candidate w p 2 = Sum.inr z)).card : ℝ) = _
  rw [hF, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp only [indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem weightedState_codegree_first (w : Fin s → G) (V C : Finset G)
    (x y : Occurrence s G) (j : Fin 3) (hj : j ≠ 0) :
    (weightedState w V C).codegree (0,x) (j,y) ≤ 1 := by
  rw [weightedState_codegree_card]
  apply Nat.cast_le_one.2
  apply card_le_one.2
  intro p hp q hq
  obtain ⟨_, hp0, hpj⟩ := mem_filter.1 hp
  obtain ⟨_, hq0, hqj⟩ := mem_filter.1 hq
  have heq : p.1 = q.1 := Sum.inl.inj (hp0.trans hq0.symm)
  have hEqj := hpj.trans hqj.symm
  refine Prod.ext heq ?_
  fin_cases j
  · exact (hj rfl).elim
  · exact Sum.inr.inj hEqj
  · have hSum : w p.1+p.2 = w q.1+q.2 := Sum.inr.inj hEqj
    rw [heq] at hSum
    exact add_left_cancel hSum

private theorem weightedState_codegree_second_third (w : Fin s → G) (V C : Finset G)
    (x y : Occurrence s G) {r : ℕ} (hMultiplicity : ∀ z, multiplicity w z ≤ r) :
    (weightedState w V C).codegree (1,x) (2,y) ≤ r := by
  rw [weightedState_codegree_card]
  apply Nat.cast_le.2
  let F := (goodPairs w V C).filter (fun p => candidate w p 1 = x ∧ candidate w p 2 = y)
  change F.card ≤ r
  by_cases hF : F.Nonempty
  · obtain ⟨p₀,hp₀⟩ := hF
    obtain ⟨_,hp₀₁,hp₀₂⟩ := mem_filter.1 hp₀
    have hCol (p : Fin s × G) (hp : p ∈ F) : p.2 = p₀.2 :=
      Sum.inr.inj ((mem_filter.1 hp).2.1.trans hp₀₁.symm)
    have hMap : Set.MapsTo Prod.fst (F : Set (Fin s × G))
        (↑(univ.filter (fun i => w i = w p₀.1)) : Set (Fin s)) := by
      intro p hp
      apply mem_filter.2
      refine ⟨mem_univ _, ?_⟩
      have h := Sum.inr.inj ((mem_filter.1 hp).2.2.trans hp₀₂.symm)
      have hEq : w p.1+p.2 = w p₀.1+p₀.2 := h
      rw [hCol p hp] at hEq
      exact add_right_cancel hEq
    have hInj : Set.InjOn Prod.fst (F : Set (Fin s × G)) :=
      fun p hp q hq he => Prod.ext he ((hCol p hp).trans (hCol q hq).symm)
    exact (card_le_card_of_injOn Prod.fst hMap hInj).trans (hMultiplicity _)
  · have hEmpty : F = ∅ := not_nonempty_iff_eq_empty.1 hF
    simp [hEmpty]

theorem weightedState_codegree_bound (w : Fin s → G) (V C : Finset G) {r : ℕ}
    (hr : 1 ≤ r) (hMultiplicity : ∀ z, multiplicity w z ≤ r)
    (x y : Vertex (Occurrence s G)) (hxy : x.1 ≠ y.1) : (weightedState w V C).codegree x y ≤ r := by
  have hSymm (a b : Vertex (Occurrence s G)) : (weightedState w V C).codegree a b =
      (weightedState w V C).codegree b a := by simp [State.codegree, and_comm]
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i ≠ j at hxy
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  fin_cases i <;> fin_cases j
  · exact (hxy rfl).elim
  · exact (weightedState_codegree_first w V C x y 1 (by decide)).trans hr'
  · exact (weightedState_codegree_first w V C x y 2 (by decide)).trans hr'
  · rw [hSymm]
    exact (weightedState_codegree_first w V C y x 1 (by decide)).trans hr'
  · exact (hxy rfl).elim
  · exact weightedState_codegree_second_third w V C x y hMultiplicity
  · rw [hSymm]
    exact (weightedState_codegree_first w V C y x 2 (by decide)).trans hr'
  · rw [hSymm]
    exact weightedState_codegree_second_third w V C y x hMultiplicity
  · exact (hxy rfl).elim

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Energy -/

section

/-! The Fourier bound on the initial potential of the multiset matching instance. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open WeightedGreedy CyclicConvolution

variable {n s : ℕ} [NeZero n]

noncomputable section

private theorem sum_neg (f : ZMod n → ℝ) : (∑ x, f (-x)) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun _ => rfl)

private theorem sum_multiplicity_sq_le (w : Fin s → ZMod n) {r : ℕ} (hMultiplicity : ∀ x, multiplicity w x ≤ r) :
    (∑ x, (multiplicity w x : ℝ)^2) ≤ (r : ℝ)*s := by
  calc
    _ ≤ ∑ x, (r : ℝ) * multiplicity w x := by
      apply sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMultiplicity x) (by positivity)
    _ = _ := by rw [← mul_sum, sum_multiplicity]

private theorem State.error_parts {A : State (Occurrence s (ZMod n))} (d : ℝ) :
    A.error d = ∑ i, ∑ x ∈ A.parts i, (A.degree (i,x)-d)^2 := by
  rw [State.error, State.vertices, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext x
  simp

private theorem convolution_third (w : Fin s → ZMod n) (V : Finset (ZMod n)) (z : ZMod n) :
    (∑ i, indicator V (z-w i)) = convolution (fun x => (multiplicity w x : ℝ)) (indicator V) z :=
  (sum_multiplicity_weighted w (fun x => indicator V (z-x))).symm

private theorem convolution_second (w : Fin s → ZMod n) (C : Finset (ZMod n)) (y : ZMod n) :
    (∑ i, indicator C (w i+y)) = convolution (fun x => (multiplicity w (-x) : ℝ)) (indicator C) y := by
  rw [convolution, ← sum_multiplicity_weighted w (fun x => indicator C (x+y))]
  apply Fintype.sum_equiv (Equiv.neg (ZMod n))
  intro x
  change (multiplicity w x : ℝ)*indicator C (x+y) = (multiplicity w (- -x) : ℝ)*indicator C (y- -x)
  rw [neg_neg, sub_neg_eq_add, add_comm y]

private theorem convolution_first (V C : Finset (ZMod n)) (u : ZMod n) :
    (∑ y ∈ V, indicator C (u+y)) = convolution (indicator C) (fun x => indicator V (-x)) u := by
  rw [convolution]
  calc
    (∑ y ∈ V, indicator C (u+y)) = ∑ y : ZMod n, indicator C (u+y)*indicator V y := by
      change _ = ∑ y : ZMod n, indicator C (u+y) * (if y ∈ V then 1 else 0)
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      simp
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.addLeft u)
      intro y
      change indicator C (u+y)*indicator V y = indicator C (u+y)*indicator V (-(u-(u+y)))
      congr 2
      abel

/-- The total squared degree error is bounded by the Fourier energy of the
two set parts, times the maximum multiplicity in the occurrence part. -/
theorem weightedState_error_le (w : Fin s → ZMod n) {V C : Finset (ZMod n)}
    (hV : V.card = s) (hC : C.card = s) {r : ℕ} (hMultiplicity : ∀ x, multiplicity w x ≤ r)
    {B : ℝ} (hFourV : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ ≤ B)
    (hFourC : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator C x : ℂ)) k‖ ≤ B) :
    (weightedState w V C).error (targetDegree n s) ≤ 3*B^2*(r : ℝ)*(s : ℝ) := by
  let μ (x : ZMod n) := (multiplicity w x : ℝ)
  let f (x : ZMod n) := indicator V x
  let g (x : ZMod n) := indicator C x
  let D := targetDegree n s
  let E₀ := centeredConvolution g (fun x => f (-x))
  let E₁ := centeredConvolution (fun x => μ (-x)) g
  let E₂ := centeredConvolution μ f
  have hSumV : (∑ x, f x) = s := (sum_indicator V).trans (by rw [hV])
  have hSumC : (∑ x, g x) = s := (sum_indicator C).trans (by rw [hC])
  have hSumW : (∑ x, μ x) = s := sum_multiplicity w
  have hFor₀ (i : Fin s) : (weightedState w V C).degree (0, Sum.inl i)-D = E₀ (w i) := by
    rw [weightedState_degree_first, convolution_first]
    dsimp only [E₀, centeredConvolution]
    rw [hSumC, sum_neg f, hSumV]
    unfold D targetDegree
    ring
  have hFor₁ (y : ZMod n) (hy : y ∈ V) : (weightedState w V C).degree (1, Sum.inr y)-D = E₁ y := by
    rw [weightedState_degree_second w hy, convolution_second]
    dsimp only [E₁, centeredConvolution]
    rw [sum_neg μ, hSumW, hSumC]
    unfold D targetDegree
    ring
  have hFor₂ (z : ZMod n) (hz : z ∈ C) : (weightedState w V C).degree (2, Sum.inr z)-D = E₂ z := by
    rw [weightedState_degree_third w hz, convolution_third]
    dsimp only [E₂, centeredConvolution]
    rw [hSumW, hSumV]
    unfold D targetDegree
    ring
  have hEnergy₀ : (∑ x, (E₀ x)^2) ≤ B^2*s := by
    have hNeg : ∀ k ≠ 0, ‖𝓕 (fun x => (f (-x) : ℂ)) k‖ ≤ B := by
      intro k hk
      rw [show 𝓕 (fun x => (f (-x) : ℂ)) k = 𝓕 (fun x => (f x : ℂ)) (-k) from
        congrFun (ZMod.dft_comp_neg (fun x => (f x : ℂ))) k]
      exact hFourV _ (neg_ne_zero.mpr hk)
    have h := centered_convolution_energy_real g (fun x => f (-x)) hNeg
    rw [show (∑ x, (g x)^2) = s from (sum_indicator_sq C).trans (by rw [hC])] at h
    exact h
  have hEnergy₁ : (∑ x, (E₁ x)^2) ≤ B^2*((r : ℝ)*s) := by
    have h := centered_convolution_energy_real (fun x => μ (-x)) g hFourC
    rw [sum_neg (fun x => (μ x)^2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sum_multiplicity_sq_le w hMultiplicity) (sq_nonneg B))
  have hEnergy₂ : (∑ x, (E₂ x)^2) ≤ B^2*((r : ℝ)*s) :=
    (centered_convolution_energy_real μ f hFourV).trans
      (mul_le_mul_of_nonneg_left (sum_multiplicity_sq_le w hMultiplicity) (sq_nonneg B))
  have hOcc : (∑ i, (E₀ (w i))^2) ≤ B^2*((r : ℝ)*s) := by
    have hScale : (∑ x, (μ x)*(E₀ x)^2) ≤ (r : ℝ)*∑ x, (E₀ x)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      have hμ : μ x ≤ (r : ℝ) := by dsimp only [μ]; exact_mod_cast hMultiplicity x
      exact mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
    rw [← sum_multiplicity_weighted w (fun x => (E₀ x)^2)]
    exact hScale.trans ((mul_le_mul_of_nonneg_left hEnergy₀ (Nat.cast_nonneg r)).trans_eq (by ring))
  have hSet₁ := (sum_le_sum_of_subset_of_nonneg (f := fun x => (E₁ x)^2) (subset_univ V)
    (fun x _ _ => sq_nonneg _)).trans hEnergy₁
  have hSet₂ := (sum_le_sum_of_subset_of_nonneg (f := fun x => (E₂ x)^2) (subset_univ C)
    (fun x _ _ => sq_nonneg _)).trans hEnergy₂
  change (weightedState w V C).error D ≤ _
  rw [State.error_parts, Fin.sum_univ_three]
  change (∑ x ∈ (univ : Finset (Fin s)).image (Sum.inl : Fin s → Occurrence s (ZMod n)),
      ((weightedState w V C).degree (0,x)-D)^2) +
    (∑ x ∈ V.image (Sum.inr : ZMod n → Occurrence s (ZMod n)), ((weightedState w V C).degree (1,x)-D)^2) +
    (∑ x ∈ C.image (Sum.inr : ZMod n → Occurrence s (ZMod n)), ((weightedState w V C).degree (2,x)-D)^2) ≤ _
  rw [sum_image Sum.inl_injective.injOn, sum_image Sum.inr_injective.injOn, sum_image Sum.inr_injective.injOn]
  simp_rw [hFor₀]
  have hEq₁ : (∑ y ∈ V, ((weightedState w V C).degree (1,Sum.inr y)-D)^2) = ∑ y ∈ V, (E₁ y)^2 :=
    sum_congr rfl (fun y hy => by rw [hFor₁ y hy])
  have hEq₂ : (∑ z ∈ C, ((weightedState w V C).degree (2,Sum.inr z)-D)^2) = ∑ z ∈ C, (E₂ z)^2 :=
    sum_congr rfl (fun z hz => by rw [hFor₂ z hz])
  rw [hEq₁, hEq₂]
  calc
    _ ≤ B^2*((r : ℝ)*s) + B^2*((r : ℝ)*s) + B^2*((r : ℝ)*s) := add_le_add (add_le_add hOcc hSet₁) hSet₂
    _ = _ := by ring

end

end Lax902677Proofs.CompactDense

end
