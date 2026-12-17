import Lax902677Proofs.DistributedTrades
import Lax902677Proofs.ReserveMarking
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! ## Exact Digits -/

section

/-! Bounded local binary relations for a balanced subset of a reserve. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DigitTrades DistributedTrades CubeTransfers

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n b : ℕ} [NeZero n]

private theorem binary_digit_bound (x j : ℕ) : |(digit 2 x j : ℤ)| ≤ 1 := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h : digit 2 x j < 2 := Nat.mod_lt _ (by omega)
  exact_mod_cast (show digit 2 x j ≤ 1 by omega)

def localBinaryResidual (a : V → ZMod n) (r f : V → ℤ) (t : ℕ → V → ℤ) (j : ℕ) (x : V) : ℤ :=
  -(r x * (digit 2 (a x).val j : ℤ)) + f x * (digit 2 n j : ℤ) + 2*t (j+1) x-t j x

/-- One input relation per selected vertex is enough. Modulus and carry relations
are spread over all vertices with uniformly bounded coefficients. -/
theorem binary_relation_residuals (hb : n < 2^b) (a : V → ZMod n) (r : V → ℤ)
    (hR : ∀ v, |r v| ≤ 1) (hZero : ∑ v, (r v : ZMod n)*a v = 0) :
    ∃ (f : V → ℤ) (t : ℕ → V → ℤ),
      (∀ x, |f x| ≤ 1) ∧ (∀ j x, |t j x| ≤ 2) ∧
      (∀ x, t 0 x = 0 ∧ t b x = 0) ∧
      ∀ j < b, (∀ x, |localBinaryResidual a r f t j x| ≤ 8) ∧
        (∑ x, localBinaryResidual a r f t j x) = 0 := by
  let H : ℤ := Fintype.card V
  let total : ℤ := ∑ x, r x*((a x).val : ℤ)
  have hTotal : (total : ZMod n) = 0 := by
    simpa only [total, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hZero
  obtain ⟨u,hU⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd total n).mp hTotal
  have hUbound : |u| ≤ H := by
    have hAbs : |total| ≤ H*n := by
      calc
        _ ≤ ∑ x, |r x*((a x).val : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : V, (n : ℤ) := by
          apply sum_le_sum
          intro x _
          have hv : ((a x).val : ℤ) ≤ n := by exact_mod_cast (a x).val_lt.le
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          simpa only [one_mul] using mul_le_mul (hR x) hv (Int.natCast_nonneg _) (by norm_num)
        _ = _ := by simp [H,nsmul_eq_mul]
    rw [hU,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hAbs
    exact le_of_mul_le_mul_left (by simpa only [mul_comm] using hAbs)
      (by exact_mod_cast NeZero.pos n : (0 : ℤ) < n)
  let W (j : ℕ) := (∑ x, r x*(digit 2 (a x).val j : ℤ)) - u*(digit 2 n j : ℤ)
  have hW (j : ℕ) : |W j| ≤ 2*H := by
    have hA (x : V) : |r x * (digit 2 (a x).val j : ℤ)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul (hR x) (binary_digit_bound (a x).val j) (abs_nonneg _) (by norm_num)
    have hS : |∑ x, r x*(digit 2 (a x).val j : ℤ)| ≤ H :=
      (abs_sum_le_sum_abs _ _).trans (by simpa [H] using sum_le_sum (fun x (_ : x ∈ univ) => hA x))
    have hu : |u*(digit 2 n j : ℤ)| ≤ H := by
      rw [abs_mul]
      simpa only [mul_one] using
        mul_le_mul hUbound (binary_digit_bound n j) (abs_nonneg _) (by positivity : 0 ≤ H)
    dsimp only [W]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hWZero : (∑ j ∈ range b, W j*(2 : ℤ)^j) = 0 := by
    have hDigit {x : ℕ} (hx : x < 2^b) :
        (∑ j ∈ range b, (digit 2 x j : ℤ)*(2 : ℤ)^j) = (x : ℤ) := by
      simpa only [Nat.cast_ofNat] using (digitSum hx)
    simp only [W, sub_mul, sum_sub_distrib, sum_mul, mul_assoc, ← mul_sum]
    rw [hDigit hb, sum_comm]
    have hReorder (x : V) : r x*(∑ j ∈ range b, (digit 2 (a x).val j : ℤ)*2^j) =
        r x*((a x).val : ℤ) := by
      rw [hDigit (lt_trans (a x).val_lt hb)]
    simp_rw [← mul_sum,hReorder]
    change total - u*n = 0
    rw [hU]
    ring
  obtain ⟨T,hT₀,hTb,hStep,hT⟩ := boundedSignedCarry (show (2 : ℤ) ≤ 2 by norm_num) b
    (H := 2*H) (by positivity) W (fun j _ => by simpa using hW j) hWZero
  obtain ⟨f,hF,hFsum⟩ := signed_bounded_sum_exists (univ : Finset V)
    (A := 1) (target := u) (by norm_num) (by simpa [H] using hUbound)
  have hDistrib (j : ℕ) (hj : j ≤ b) :=
    signed_bounded_sum_exists (univ : Finset V) (A := 2) (target := T j) (by norm_num)
      (by simpa [H,mul_comm] using hT j hj)
  choose carry hCarry hCarrySum using hDistrib
  let t (j : ℕ) : V → ℤ := if hj : 0 < j ∧ j < b then carry j (by omega) else 0
  have hTsum (j : ℕ) (hj : j ≤ b) : (∑ x, t j x) = T j := by
    by_cases h : 0 < j ∧ j < b
    · simpa only [t,dif_pos h] using hCarrySum j hj
    · have hEnd : j=0 ∨ j=b := by omega
      rcases hEnd with rfl | rfl
      · simp [t,hT₀]
      · simp [t,hTb]
  have hBound (j : ℕ) (x : V) : |t j x| ≤ 2 := by
    by_cases h : 0 < j ∧ j < b
    · simpa only [t,dif_pos h] using hCarry j (by omega) x (mem_univ x)
    · simp [t,h]
  refine ⟨f,t,fun x => hF x (mem_univ _),hBound,fun x => by simp [t],?_⟩
  intro j hj
  constructor
  · intro x
    have hA : |r x*(digit 2 (a x).val j : ℤ)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hR x) (binary_digit_bound (a x).val j)
        (abs_nonneg _) (by norm_num)
    have hB : |f x*(digit 2 n j : ℤ)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hF x (mem_univ _)) (binary_digit_bound n j)
        (abs_nonneg _) (by norm_num)
    have hC := abs_le.mp (hBound (j+1) x)
    have hD := abs_le.mp (hBound j x)
    have hA' := abs_le.mp hA
    have hB' := abs_le.mp hB
    apply abs_le.mpr
    unfold localBinaryResidual
    omega
  · simp only [localBinaryResidual, sum_sub_distrib, sum_add_distrib, sum_neg_distrib,
      ← sum_mul, ← mul_sum, hFsum, hTsum j hj.le, hTsum (j+1) hj]
    have hEq := hStep j hj
    dsimp only [W] at hEq
    linarith

variable {K : Type*} [Fintype K] {dim : ℕ}

def localRelationSum (a : Cube dim → ZMod n) (w : Cube dim → K → ℤ)
    (r f : Cube dim → ℤ) (t : ℕ → Cube dim → ℤ)
    (input : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ) (coordinates : K → Cube dim → ℤ)
    (x : Cube dim) : ℤ :=
  r x * (input x - (∑ j ∈ range b, (digit 2 (a x).val j : ℤ)*digits j x) -
    (∑ k, w x k*coordinates k x)) +
  f x * (∑ j ∈ range b, (digit 2 n j : ℤ)*digits j x) +
  ∑ j ∈ range b, t (j+1) x * (2*digits j x-digits (j+1) x)

private theorem localRelationSum_expand (a : Cube dim → ZMod n) (w : Cube dim → K → ℤ)
    (r f : Cube dim → ℤ) (t : ℕ → Cube dim → ℤ)
    (input : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ) (coordinates : K → Cube dim → ℤ)
    (x : Cube dim) (h₀ : t 0 x = 0) (hb : t b x = 0) :
    localRelationSum (b := b) a w r f t input digits coordinates x =
      r x * input x + ∑ k, -(r x*w x k)*coordinates k x +
        ∑ j ∈ range b, localBinaryResidual a r f t j x*digits j x := by
  have hCarry := carryWeight 2 b (fun j => t j x) (fun j => digits j x)
  simp only [h₀,hb,zero_mul,add_zero,sub_zero] at hCarry
  unfold localRelationSum
  rw [← hCarry]
  simp only [localBinaryResidual, sub_mul, add_mul, neg_mul, sum_sub_distrib,
    sum_add_distrib, sum_neg_distrib, mul_assoc, ← mul_sum]
  ring

/-- Bounded selections of input, modulus, carry and exchange relations realise
the prescribed balanced signed selection of the input charges formally.
Taking the input coefficients in `{0,1}` specialises this to subsets. -/
theorem compact_exact_relation_selection (hb : n < 2^b)
    (a : Cube dim → ZMod n) (w : Cube dim → K → ℤ)
    (r : Cube dim → ℤ) (hr : ∀ x, |r x| ≤ 1) (hw : ∀ x k, |w x k| ≤ 1)
    (hCyclic : ∑ x, (r x : ZMod n)*a x = 0) (hInt : ∀ k, ∑ x, r x*w x k = 0) :
    ∃ (f : Cube dim → ℤ) (t : ℕ → Cube dim → ℤ)
      (digitEx : ℕ → Cube dim → Cube dim → ℤ) (coordEx : K → Cube dim → Cube dim → ℤ),
      (∀ x, |f x| ≤ 1) ∧ (∀ j x, |t j x| ≤ 2) ∧ (∀ x, t b x = 0) ∧
      (∀ j < b, ExchangeBounds 8 (digitEx j)) ∧ (∀ k, ExchangeBounds 1 (coordEx k)) ∧
      ∀ (input : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ) (coords : K → Cube dim → ℤ),
        (∑ x, localRelationSum (b := b) a w r f t input digits coords x) =
        (∑ x, r x*input x) +
          (∑ k, ∑ x, ∑ y, coordEx k x y * (coords k x-coords k y)) +
          ∑ j ∈ range b, ∑ x, ∑ y, digitEx j x y * (digits j x-digits j y) := by
  classical
  obtain ⟨f,t,hF,hT,hEnds,hRes⟩ := binary_relation_residuals hb a r hr hCyclic
  have hDigits (j : ℕ) (hj : j < b) :=
    cube_exchange dim (localBinaryResidual a r f t j) (by norm_num : (0 : ℤ) ≤ 8) (hRes j hj).1 (hRes j hj).2
  have hCoords (k : K) := cube_exchange dim (fun x => -(r x*w x k)) (by norm_num : (0 : ℤ) ≤ 1)
    (fun x => by
      rw [abs_neg,abs_mul]
      simpa only [one_mul] using mul_le_mul (hr x) (hw x k) (abs_nonneg _) (by norm_num))
    (by simp only [sum_neg_distrib,hInt,neg_zero])
  choose d hD₁ hD₂ hD₃ hDsum using hDigits
  choose c hC₁ hC₂ hC₃ hCsum using hCoords
  let d' (j : ℕ) := if hj : j < b then d j hj else 0
  refine ⟨f,t,d',c,hF,hT,fun x => (hEnds x).2,
    fun j hj => by simpa only [d',dif_pos hj] using
      (show ExchangeBounds 8 (d j hj) from ⟨hD₁ j hj,hD₂ j hj,hD₃ j hj⟩),
    fun k => ⟨hC₁ k,hC₂ k,hC₃ k⟩,?_⟩
  intro input digits coords
  have hD : (∑ x : Cube dim, ∑ j ∈ range b, localBinaryResidual a r f t j x*digits j x) =
      ∑ j ∈ range b, ∑ x, ∑ y, d' j x y*(digits j x-digits j y) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simpa only [d',dif_pos hj'] using (hDsum j hj' (digits j)).symm
  have hC : (∑ x : Cube dim, ∑ k, -(r x*w x k)*coords k x) =
      ∑ k, ∑ x, ∑ y, c k x y*(coords k x-coords k y) := by
    rw [sum_comm]
    exact sum_congr rfl (fun k _ => (hCsum k (coords k)).symm)
  simp_rw [fun x => localRelationSum_expand a w r f t input digits coords x (hEnds x).1 (hEnds x).2]
  simp only [sum_add_distrib,hD,hC]

end

end Lax902677Proofs.CompactDense

end

/-! ## Signed Sublist -/

section

/-! Turn bounded integer coefficients into a sublist of distinct signed copies. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {R : Type*} [Fintype R] [DecidableEq R]

def signedValue (b : Bool) (v : ℤ) : ℤ := if b then v else -v

/-- Each row is given exactly the prescribed number of copies in each sign.
All selected copies of a row have the sign of the row's coefficient. -/
theorem bounded_coefficients_have_signed_sublist (capacity : R → ℕ) (coefficient : R → ℤ)
    (hCap : ∀ r, (coefficient r).natAbs ≤ capacity r) :
    ∃ chosen : Finset (Σ r, Fin (capacity r) × Bool),
      (∀ token ∈ chosen, token.2.2 = decide (0 ≤ coefficient token.1)) ∧
      (∀ r, (chosen.filter (fun token => token.1=r)).card = (coefficient r).natAbs) ∧
      ∀ v : R → ℤ,
        (∑ token ∈ chosen, signedValue token.2.2 (v token.1)) = ∑ r, coefficient r * v r := by
  classical
  have hLarge (r : R) : (coefficient r).natAbs ≤ (univ : Finset (Fin (capacity r))).card := by
    simpa only [card_univ,Fintype.card_fin] using hCap r
  choose copies hSub hCount using fun r => exists_subset_card_eq (hLarge r)
  let chooseSign (r : R) (i : Fin (capacity r)) := (i,decide (0 ≤ coefficient r))
  let chosen := univ.sigma (fun r => (copies r).image (chooseSign r))
  have hSign (t : Σ r, Fin (capacity r) × Bool) (ht : t ∈ chosen) :
      t.2.2 = decide (0 ≤ coefficient t.1) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sigma.mp ht).2
    exact (congrArg Prod.snd hi).symm
  have hCopies (r : R) : (chosen.filter (fun token => token.1=r)).card =
      ((copies r).image (chooseSign r)).card := by
    let f : (Fin (capacity r) × Bool) ↪ (Σ r, Fin (capacity r) × Bool) :=
      ⟨fun t => ⟨r,t⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    have hSet : chosen.filter (fun token => token.1=r) = ((copies r).image (chooseSign r)).map f := by
      ext ⟨s,t⟩
      by_cases he : s=r
      · subst s
        simp only [chosen,mem_filter,mem_sigma,mem_univ,true_and,and_true]
        constructor
        · intro ht
          exact mem_map.mpr ⟨t,ht,rfl⟩
        · rintro ht
          obtain ⟨u,hu,hEq⟩ := mem_map.mp ht
          exact f.injective hEq ▸ hu
      · exact iff_of_false (fun h => he (mem_filter.mp h).2)
          (fun h => he (congrArg Sigma.fst (mem_map.mp h).choose_spec.2).symm)
    rw [hSet,card_map]
  have hInj (r : R) : Function.Injective (chooseSign r) := fun _ _ h => congrArg Prod.fst h
  refine ⟨chosen,hSign,fun r => ?_,?_⟩
  · rw [hCopies,card_image_of_injective _ (hInj r),hCount]
  · intro v
    change (∑ token ∈ univ.sigma (fun r => (copies r).image (chooseSign r)), _) = _
    rw [sum_sigma]
    apply sum_congr rfl
    intro r _
    rw [sum_image (hInj r).injOn]
    change (∑ _i ∈ copies r, signedValue (decide (0 ≤ coefficient r)) (v r)) = _
    rw [sum_const,nsmul_eq_mul,hCount]
    by_cases h : 0 ≤ coefficient r
    · simp [signedValue,h,Int.natAbs_of_nonneg h]
    · have hn : 0 ≤ -coefficient r := by omega
      have hCast : ((coefficient r).natAbs : ℤ) = -coefficient r := by
        rw [← Int.natAbs_neg,Int.natAbs_of_nonneg hn]
      simp [signedValue,h,hCast]

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Relation Table -/

section

/-! The reserve relation library and its signed rows. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open CubeTransfers DigitTrades

noncomputable section

abbrev CubeEdge (d : ℕ) := {p : Cube d × Cube d // Adj d p.1 p.2}

noncomputable instance {d : ℕ} : Fintype (CubeEdge d) := Fintype.ofFinite _

abbrev ExactRelationRow (d b : ℕ) (K : Type*) :=
  Cube d ⊕ Cube d ⊕ (Fin b × Cube d) ⊕ (K × CubeEdge d) ⊕ (Fin b × CubeEdge d)

def exactRowCapacity {d b : ℕ} {K : Type*} : ExactRelationRow d b K → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 8

variable {d b n : ℕ} {K : Type*} [Fintype K]

theorem card_cubeEdge (d : ℕ) : Fintype.card (CubeEdge d) = 2^d*d := by
  let e : CubeEdge d ≃ (Σ x : Cube d, neighbours d x) :=
    ⟨fun p => ⟨p.val.1,⟨p.val.2,(mem_neighbours d p.val.1 p.val.2).mpr p.property⟩⟩,
      fun p => ⟨(p.1,p.2.val),(mem_neighbours d p.1 p.2.val).mp p.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [ReserveMarking.card_cube,nsmul_eq_mul]

theorem card_exactRelationRow (d b : ℕ) (K : Type*) [Fintype K] :
    Fintype.card (ExactRelationRow d b K) = 2^d*(2+b+d*(Fintype.card K+b)) := by
  simp only [ExactRelationRow,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    ReserveMarking.card_cube,card_cubeEdge]
  ring

def exactRowValue (a : Cube d → ZMod n) (w : Cube d → K → ℤ) (input : Cube d → ℤ)
    (digits : ℕ → Cube d → ℤ) (coords : K → Cube d → ℤ) : ExactRelationRow d b K → ℤ
  | .inl x => input x - (∑ j : Fin b, (digit 2 (a x).val j.val : ℤ)*digits j x) - ∑ k, w x k*coords k x
  | .inr (.inl x) => ∑ j : Fin b, (digit 2 n j.val : ℤ)*digits j x
  | .inr (.inr (.inl (j,x))) => 2*digits j x-digits (j.val+1) x
  | .inr (.inr (.inr (.inl (k,e)))) => coords k e.val.2-coords k e.val.1
  | .inr (.inr (.inr (.inr (j,e)))) => digits j e.val.2-digits j e.val.1

def exactRowCoefficient (r f : Cube d → ℤ) (t : ℕ → Cube d → ℤ)
    (digitEx : ℕ → Cube d → Cube d → ℤ) (coordEx : K → Cube d → Cube d → ℤ) :
    ExactRelationRow d b K → ℤ
  | .inl x => r x
  | .inr (.inl x) => f x
  | .inr (.inr (.inl (j,x))) => t (j.val+1) x
  | .inr (.inr (.inr (.inl (k,e)))) => coordEx k e.val.1 e.val.2
  | .inr (.inr (.inr (.inr (j,e)))) => digitEx j e.val.1 e.val.2

theorem sum_cubeEdge (a : Cube d → Cube d → ℤ) (r : Cube d → ℤ)
    (h : ∀ x y, ¬ Adj d x y → a x y = 0) :
    (∑ e : CubeEdge d, a e.val.1 e.val.2 * (r e.val.1-r e.val.2)) =
      ∑ x, ∑ y, a x y * (r x-r y) := by
  classical
  let S := (univ : Finset (Cube d × Cube d)).filter (fun p => Adj d p.1 p.2)
  let eq : CubeEdge d ≃ S :=
    ⟨fun p => ⟨p.val,mem_filter.mpr ⟨mem_univ _,p.property⟩⟩,
      fun p => ⟨p.val,(mem_filter.mp p.property).2⟩,fun _ => rfl,fun _ => rfl⟩
  let f (p : Cube d × Cube d) := a p.1 p.2 * (r p.1-r p.2)
  calc
    _ = ∑ e : S, f (e : Cube d × Cube d) := Fintype.sum_equiv eq _ _ (fun _ => rfl)
    _ = ∑ p ∈ S, f p := by rw [← attach_eq_univ,sum_attach]
    _ = ∑ p : Cube d × Cube d, f p := sum_subset (subset_univ _) (fun p _ hp => by
      have hp' : ¬ Adj d p.1 p.2 := fun ha => hp (mem_filter.mpr ⟨mem_univ _,ha⟩)
      simp [f,h _ _ hp'])
    _ = _ := by rw [Fintype.sum_prod_type]

theorem sum_cubeEdge_reverse (a : Cube d → Cube d → ℤ) (r : Cube d → ℤ)
    (h : ∀ x y, ¬ Adj d x y → a x y = 0) :
    (∑ e : CubeEdge d, a e.val.1 e.val.2 * (r e.val.2-r e.val.1)) =
      -(∑ x, ∑ y, a x y * (r x-r y)) := by
  calc
    _ = ∑ e : CubeEdge d, -(a e.val.1 e.val.2 * (r e.val.1-r e.val.2)) :=
      sum_congr rfl (fun e _ => by ring)
    _ = _ := by rw [sum_neg_distrib,sum_cubeEdge a r h]

theorem exact_relation_table_for_selection [NeZero n] (hb : n < 2^b)
    (a : Cube d → ZMod n) (w : Cube d → K → ℤ) (r : Cube d → ℤ)
    (hr : ∀ x, r x = 0 ∨ r x = 1) (hw : ∀ x k, |w x k| ≤ 1)
    (hCyclic : ∑ x, (r x : ZMod n)*a x = 0) (hInt : ∀ k, ∑ x, r x*w x k = 0) :
    ∃ chosen : Finset (Σ row : ExactRelationRow d b K, Fin (exactRowCapacity row) × Bool),
      (∀ token ∈ chosen, ∀ x, token.1 = Sum.inl x → r x = 1 ∧ token.2.2 = true) ∧
      (∀ x, r x = 1 → ∃ token ∈ chosen, token.1 = Sum.inl x) ∧
      ∀ input digits coords,
        (∑ token ∈ chosen, signedValue token.2.2 (exactRowValue a w input digits coords token.1)) =
          ∑ x, r x*input x := by
  classical
  have hrAbs (x : Cube d) : |r x| ≤ 1 := by rcases hr x with h | h <;> simp [h]
  obtain ⟨f,t,D,P,hF,hT,hEnd,hD,hP,hFormal⟩ :=
    compact_exact_relation_selection hb a w r hrAbs hw hCyclic hInt
  let c := exactRowCoefficient (b := b) r f t D P
  have hCap (row : ExactRelationRow d b K) : (c row).natAbs ≤ exactRowCapacity row := by
    have hAbs : |c row| ≤ (exactRowCapacity row : ℤ) := by
      rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
      · exact hrAbs x
      · exact hF x
      · exact hT _ x
      · have hp := (hP k).1 e.val.1 e.val.2
        simpa only [c,exactRowCoefficient,exactRowCapacity,Nat.cast_one,abs_of_nonneg hp.1] using hp.2
      · have hd := (hD j j.isLt).1 e.val.1 e.val.2
        simpa only [c,exactRowCoefficient,exactRowCapacity,Nat.cast_ofNat,abs_of_nonneg hd.1] using hd.2
    exact_mod_cast (show ((c row).natAbs : ℤ) ≤ exactRowCapacity row by simpa using hAbs)
  obtain ⟨chosen,hSign,hCount,hEvaluation⟩ := bounded_coefficients_have_signed_sublist exactRowCapacity c hCap
  refine ⟨chosen,?_ ,?_,?_⟩
  · intro token ht x he
    have hCard : 0 < (chosen.filter (fun tok => tok.1 = Sum.inl x)).card :=
      card_pos.mpr ⟨token,mem_filter.mpr ⟨ht,he⟩⟩
    have hC : c (Sum.inl x) = r x := rfl
    rw [hCount,hC] at hCard
    have hR : r x = 1 := (hr x).resolve_left (by intro hh; simp [hh] at hCard)
    refine ⟨hR,?_⟩
    exact (hSign token ht).trans (by rw [he,hC,hR]; decide)
  · intro x hx
    have hCard : 0 < (chosen.filter (fun tok => tok.1 = Sum.inl x)).card := by
      rw [hCount,show c (Sum.inl x) = r x from rfl,hx]
      decide
    obtain ⟨token,ht⟩ := card_pos.mp hCard
    exact ⟨token,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  · intro input digits coords
    rw [hEvaluation]
    have hD₀ (j : Fin b) (x y : Cube d) (h : ¬ Adj d x y) : D j x y = 0 :=
      (hD j j.isLt).2.1 x y h
    have hP₀ (k : K) (x y : Cube d) (h : ¬ Adj d x y) : P k x y = 0 :=
      (hP k).2.1 x y h
    have hRows := hFormal input digits coords
    have hLoc : (∑ x, localRelationSum (b := b) a w r f t input digits coords x) =
        (∑ x, r x*(input x-(∑ j : Fin b, (digit 2 (a x).val j.val : ℤ)*digits j x)-∑ k, w x k*coords k x)) +
        (∑ x, f x*(∑ j : Fin b, (digit 2 n j.val : ℤ)*digits j x)) +
        ∑ j : Fin b, ∑ x, t (j.val+1) x*(2*digits j x-digits (j.val+1) x) := by
      simp only [localRelationSum,sum_add_distrib,← Fin.sum_univ_eq_sum_range]
      rw [sum_comm (s := (univ : Finset (Cube d))) (t := (univ : Finset (Fin b)))]
    rw [hLoc,← Fin.sum_univ_eq_sum_range] at hRows
    simp only [ExactRelationRow,Fintype.sum_sum_type,Fintype.sum_prod_type,c,exactRowCoefficient,exactRowValue]
    simp_rw [sum_cubeEdge_reverse _ _ (hP₀ _),sum_cubeEdge_reverse _ _ (hD₀ _),sum_neg_distrib]
    linarith

end

end Lax902677Proofs.CompactDense

end
