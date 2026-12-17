import Lax902677Proofs.DigitTrades
import Lax902677Proofs.ReserveMarking

open Finset
open scoped BigOperators

namespace Lax902677Proofs.DistributedTrades

open CubeTransfers DigitTrades

noncomputable section

theorem signed_bounded_sum_exists {α : Type*} [DecidableEq α]
    (s : Finset α) {A target : ℤ} (hA : 0 ≤ A) (hTotal : |target| ≤ (s.card : ℤ) * A) :
    ∃ coefficient : α → ℤ,
      (∀ x ∈ s, |coefficient x| ≤ A) ∧ (∑ x ∈ s, coefficient x) = target := by
  have hTotal' : |target| ≤ ∑ _x ∈ s, A := by simpa only [sum_const, nsmul_eq_mul] using hTotal
  obtain ⟨amount, hBound, hSum⟩ := bounded_sum_exists s (fun _ => A)
    (fun _ _ => hA) _ (abs_nonneg target) hTotal'
  by_cases h : 0 ≤ target
  · exact ⟨amount, fun x hx => by rw [abs_of_nonneg (hBound x hx).1]; exact (hBound x hx).2,
      hSum.trans (abs_of_nonneg h)⟩
  · refine ⟨fun x => -amount x, fun x hx => ?_, ?_⟩
    · rw [abs_neg, abs_of_nonneg (hBound x hx).1]
      exact (hBound x hx).2
    · rw [sum_neg_distrib, hSum, abs_of_nonpos (by omega), neg_neg]

theorem marked_coefficients {V ι : Type*} [Fintype V] [DecidableEq ι]
    (mark : V → Option ι) (d : ι → ℤ)
    (hCapacity : ∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ)) :
    ∃ coefficient : V → ℤ,
      (∀ x, |coefficient x| ≤ 1) ∧ (∀ x, mark x = none → coefficient x = 0) ∧
      ∀ i, (∑ x ∈ univ.filter fun x => mark x = some i, coefficient x) = d i := by
  classical
  have hEach (i : ι) := signed_bounded_sum_exists (univ.filter fun x => mark x = some i)
    (A := 1) (target := d i) (by omega) (by simpa using hCapacity i)
  choose coeff hCoeff hSum using hEach
  let selected (x : V) := (mark x).elim 0 (fun i => coeff i x)
  refine ⟨selected, ?_, ?_, ?_⟩
  · intro x
    cases hx : mark x with
    | none => simp [selected, hx]
    | some i => simpa [selected, hx] using hCoeff i x (by simp [hx])
  · intro x hx
    simp [selected, hx]
  · intro i
    refine Eq.trans (sum_congr rfl (fun x hx => ?_)) (hSum i)
    simp only [selected, (mem_filter.1 hx).2, Option.elim_some]

private theorem marked_sum_mul {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (mark : V → Option ι) (selected : V → ℤ) (d f : ι → ℤ)
    (hSum : ∀ i, (∑ x ∈ univ.filter fun x => mark x = some i, selected x) = d i) :
    (∑ x, selected x * (mark x).elim 0 f) = ∑ i, d i * f i := by
  classical
  calc
    _ = ∑ x, ∑ i, (if mark x = some i then selected x else 0) * f i := by
      apply sum_congr rfl
      intro x _
      cases mark x with
      | none => simp
      | some i => simp [ite_mul]
    _ = ∑ i, ∑ x, (if mark x = some i then selected x else 0) * f i := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [← sum_mul, ← sum_filter, hSum]

def digitWeight {V ι : Type*} (mark : V → Option ι) (ξ : ι → ℕ) (n : ℕ)
    (digitCoeff modulusCoeff : V → ℤ) (carryCoeff : ℕ → V → ℤ) (j : ℕ) (x : V) : ℤ :=
  -(digitCoeff x * (mark x).elim 0 (fun i => (digit 2 (ξ i) j : ℤ))) +
    modulusCoeff x * (digit 2 n j : ℤ) + 2 * carryCoeff (j + 1) x - carryCoeff j x

private theorem binary_digit_le (x j : ℕ) : |(digit 2 x j : ℤ)| ≤ 1 := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  have h : digit 2 x j < 2 := Nat.mod_lt _ (by omega)
  exact_mod_cast (show digit 2 x j ≤ 1 by omega)

/-- Selections on marked vertices and bounded representatives for the common
base prevent any one vertex from accumulating more than eight copies of each
digit representative. For each digit their coefficients sum to zero. -/
theorem distributed_coefficients {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {n b : ℕ} [NeZero n] (hb : n < 2 ^ b) (a : ι → ZMod n) (i₀ : ι)
    (d : ι → ℤ) (hs : total d = 0) (hc : displacement a d = 0)
    (mark : V → Option ι)
    (hCapacity : ∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ))
    (hMass : (∑ i, |d i|) ≤ (Fintype.card V : ℤ)) :
    let ξ (i : ι) := (a i - a i₀).val
    ∃ (digitCoeff modulusCoeff : V → ℤ) (carryCoeff : ℕ → V → ℤ),
      (∀ x, |digitCoeff x| ≤ 1) ∧ (∀ x, mark x = none → digitCoeff x = 0) ∧
      (∀ i, (∑ x ∈ univ.filter fun x => mark x = some i, digitCoeff x) = d i) ∧
      (∑ x, digitCoeff x) = 0 ∧ (∀ x, |modulusCoeff x| ≤ 1) ∧
      (∀ j x, |carryCoeff j x| ≤ 2) ∧ (∀ x, carryCoeff 0 x = 0 ∧ carryCoeff b x = 0) ∧
      ∀ j < b, (∀ x, |digitWeight mark ξ n digitCoeff modulusCoeff carryCoeff j x| ≤ 8) ∧
        (∑ x, digitWeight mark ξ n digitCoeff modulusCoeff carryCoeff j x) = 0 := by
  classical
  dsimp only
  let ξ (i : ι) := (a i - a i₀).val
  obtain ⟨η, T, hη, hT0, hTb, hTbound, hTstep, _⟩ :=
    digitRelationsDecomposeWithCarry (by omega) hb a i₀ 0 0 d hs hc
  obtain ⟨r, hR, hRnone, hRsum⟩ := marked_coefficients mark d hCapacity
  obtain ⟨f, hF, hFsum⟩ := signed_bounded_sum_exists (univ : Finset V)
    (A := 1) (target := η) (by omega) (by simpa using hη.trans hMass)
  have hExist (j : ℕ) (hj : j ≤ b) :=
    signed_bounded_sum_exists (univ : Finset V) (A := 2) (target := T j) (by omega)
      (by simpa [mul_comm] using (hTbound j hj).trans (mul_le_mul_of_nonneg_left hMass (by omega)))
  choose selected hSelected hSelectedSum using hExist
  let carry (j : ℕ) (x : V) := if hj : 0 < j ∧ j < b then selected j (by omega) x else 0
  have hCarry (j : ℕ) (x : V) : |carry j x| ≤ 2 := by
    by_cases h : 0 < j ∧ j < b
    · exact (by simpa only [carry, dif_pos h] using hSelected j (by omega) x (mem_univ x))
    · simp [carry, h]
  have hCarrySum (j : ℕ) (hj : j ≤ b) : (∑ x, carry j x) = T j := by
    by_cases h : 0 < j ∧ j < b
    · simpa only [carry, dif_pos h] using hSelectedSum j hj
    · have he : j = 0 ∨ j = b := by omega
      rcases he with rfl | rfl
      · simp [carry, hT0]
      · simp [carry, hTb]
  have hRtotal : (∑ x, r x) = 0 := by
    have hOne (x : V) : r x * (mark x).elim 0 (fun _ => 1) = r x := by
      cases hx : mark x <;> simp [hx, hRnone x]
    simpa only [hOne, mul_one, show ∑ i, d i = 0 from hs] using
      marked_sum_mul mark r d (fun _ => 1) hRsum
  refine ⟨r, f, carry, hR, hRnone, hRsum, hRtotal, fun x => hF x (mem_univ x), hCarry,
    fun x => by simp [carry], fun j hj => ⟨?_, ?_⟩⟩
  · intro x
    have hBits : |(mark x).elim 0 (fun i => (digit 2 (ξ i) j : ℤ))| ≤ 1 := by
      cases mark x with
      | none => simp
      | some i => exact binary_digit_le (ξ i) j
    have hMarked : |r x * (mark x).elim 0 (fun i => (digit 2 (ξ i) j : ℤ))| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hR x) hBits (abs_nonneg _) (by omega)
    have hModulus : |f x * (digit 2 n j : ℤ)| ≤ 1 := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hF x (mem_univ x)) (binary_digit_le n j)
        (abs_nonneg _) (by omega)
    have hPrev := abs_le.1 (hCarry j x)
    have hNext := abs_le.1 (hCarry (j + 1) x)
    have hMark := abs_le.1 hMarked
    have hMod := abs_le.1 hModulus
    change |digitWeight mark ξ n r f carry j x| ≤ 8
    apply abs_le.2
    unfold digitWeight
    omega
  · simp only [digitWeight, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← sum_mul,
      ← mul_sum, hFsum, hCarrySum j (by omega), hCarrySum (j + 1) (by omega)]
    rw [marked_sum_mul mark r d _ hRsum]
    have h := hTstep j hj
    dsimp only [ξ] at h
    push_cast at h
    omega

def selectedVertex {V ι : Type*} [DecidableEq ι] (b n : ℕ)
    (mark : V → Option ι) (ξ : ι → ℕ) (P : V → ι → ℤ) (B : V → ℕ → ι → ℤ)
    (r f : V → ℤ) (t : ℕ → V → ℤ) (x : V) (k : ι) : ℤ :=
  r x * (mark x).elim 0 (fun i => digitRelation 2 b ξ (P x) (B x) i k) +
    f x * modulusRelation 2 b n (B x) k +
    ∑ j ∈ range b, t (j + 1) x * carryRelation 2 (B x) j k

private theorem selectedVertex_expand {V ι : Type*} [DecidableEq ι] (b n : ℕ)
    (mark : V → Option ι) (ξ : ι → ℕ) (P : V → ι → ℤ) (B : V → ℕ → ι → ℤ)
    (r f : V → ℤ) (t : ℕ → V → ℤ) (x : V) (k : ι)
    (hNone : mark x = none → r x = 0) (h₀ : t 0 x = 0) (hb : t b x = 0) :
    selectedVertex b n mark ξ P B r f t x k =
      r x * (mark x).elim 0 (fun i => unitVector i k) - r x * P x k +
        ∑ j ∈ range b, digitWeight mark ξ n r f t j x * B x j k := by
  have hCarry : (∑ j ∈ range b, t (j + 1) x * carryRelation 2 (B x) j k) =
      ∑ j ∈ range b, (2 * t (j + 1) x - t j x) * B x j k := by
    simpa only [carryRelation, Nat.cast_ofNat, h₀, hb, zero_mul, add_zero, sub_zero] using
      (carryWeight 2 b (fun j => t j x) (fun j => B x j k)).symm
  have hTerm (j : ℕ) : digitWeight mark ξ n r f t j x * B x j k =
      -(r x * ((mark x).elim 0 (fun i => (digit 2 (ξ i) j : ℤ)) * B x j k)) +
        f x * ((digit 2 n j : ℤ) * B x j k) + (2 * t (j + 1) x - t j x) * B x j k := by
    unfold digitWeight
    ring
  unfold selectedVertex modulusRelation
  rw [hCarry]
  simp_rw [hTerm]
  simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum]
  by_cases hn : mark x = none
  · simp [hn, hNone hn]
  · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hn
    simp only [hi, Option.elim_some, digitRelation, mul_sub]
    ring

def ExchangeBounds {dim : ℕ} (A : ℤ) (q : Cube dim → Cube dim → ℤ) : Prop :=
  (∀ x y, 0 ≤ q x y ∧ q x y ≤ A) ∧ (∀ x y, ¬ Adj dim x y → q x y = 0) ∧
    ∀ x y, q x y = 0 ∨ q y x = 0

/-- Given the cube markings and arbitrary local representatives, signed
selections of digit, modulus, and carry relations, together with bounded
representative exchanges, yield the requested vector. The carry coefficient
at the final digit vanishes so that its relation makes no contribution. -/
theorem distributed_selection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dim : ℕ) {n b : ℕ} [NeZero n] (hb : n < 2 ^ b) (a : ι → ZMod n) (i₀ : ι)
    (d : ι → ℤ) (hs : total d = 0) (hc : displacement a d = 0)
    (mark : Cube dim → Option ι)
    (hCapacity : ∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ))
    (hMass : (∑ i, |d i|) ≤ (Fintype.card (Cube dim) : ℤ)) :
    let ξ (i : ι) := (a i - a i₀).val
    ∃ (r f : Cube dim → ℤ) (t : ℕ → Cube dim → ℤ)
      (p : Cube dim → Cube dim → ℤ) (q : ℕ → Cube dim → Cube dim → ℤ),
      (∀ x, |r x| ≤ 1) ∧ (∀ x, mark x = none → r x = 0) ∧ (∀ x, |f x| ≤ 1) ∧
      (∀ j x, |t j x| ≤ 2) ∧ (∀ x, t b x = 0) ∧ ExchangeBounds 1 p ∧
      (∀ j < b, ExchangeBounds 8 (q j)) ∧
      ∀ (P : Cube dim → ι → ℤ) (B : Cube dim → ℕ → ι → ℤ) (k : ι),
        (∑ x, selectedVertex b n mark ξ P B r f t x k) =
          d k + (∑ x, ∑ y, p x y * (P x k - P y k)) +
            ∑ j ∈ range b, ∑ x, ∑ y, q j x y * (B x j k - B y j k) := by
  classical
  dsimp only
  let ξ (i : ι) := (a i - a i₀).val
  obtain ⟨r, f, t, hR, hNone, hRsum, hRzero, hF, hT, hTend, hDigit⟩ :=
    distributed_coefficients hb a i₀ d hs hc mark hCapacity hMass
  obtain ⟨p, hPcap, hPedge, hPdir, hP⟩ := cube_exchange dim (fun x => -r x) (A := 1) (by omega)
    (fun x => by simpa only [abs_neg] using hR x) (by simp [hRzero])
  have hExists (j : ℕ) (hj : j < b) :=
    cube_exchange dim (digitWeight mark ξ n r f t j) (A := 8) (by omega) (hDigit j hj).1 (hDigit j hj).2
  choose q hQcap hQedge hQdir hQ using hExists
  let amount (j : ℕ) (x y : Cube dim) := if hj : j < b then q j hj x y else 0
  refine ⟨r, f, t, p, amount, hR, hNone, hF, hT, fun x => (hTend x).2, ⟨hPcap, hPedge, hPdir⟩,
    ?_, ?_⟩
  · intro j hj
    simpa only [ExchangeBounds, amount, dif_pos hj] using
      And.intro (hQcap j hj) (And.intro (hQedge j hj) (hQdir j hj))
  · intro P B k
    change (∑ x, selectedVertex b n mark ξ P B r f t x k) = _
    have hExpand (x : Cube dim) :=
      selectedVertex_expand b n mark ξ P B r f t x k (hNone x) (hTend x).1 (hTend x).2
    simp_rw [hExpand]
    rw [sum_add_distrib, sum_sub_distrib, marked_sum_mul mark r d _ hRsum]
    have hUnits : (∑ i, d i * unitVector i k) = d k := by simp [unitVector, mul_ite]
    rw [hUnits]
    have hPsum := hP (fun x => P x k)
    simp only [neg_mul, sum_neg_distrib] at hPsum
    have hBsum : (∑ x, ∑ j ∈ range b, digitWeight mark ξ n r f t j x * B x j k) =
        ∑ j ∈ range b, ∑ x, ∑ y, amount j x y * (B x j k - B y j k) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have hlt := mem_range.1 hj
      simpa only [amount, dif_pos hlt] using (hQ j hlt (fun x => B x j k)).symm
    rw [hPsum, ← hBsum]
    ring

private theorem binary_combination_l1_bound {ι : Type*} [Fintype ι]
    (b x : ℕ) (B : ℕ → ι → ℤ) {K : ℤ}
    (hB : ∀ j < b, (∑ i, |B j i|) ≤ K) :
    (∑ i, |∑ j ∈ range b, (digit 2 x j : ℤ) * B j i|) ≤ (b : ℤ) * K := by
  calc
    _ ≤ ∑ i, ∑ j ∈ range b, |(digit 2 x j : ℤ) * B j i| :=
      sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)
    _ = ∑ j ∈ range b, |(digit 2 x j : ℤ)| * ∑ i, |B j i| := by
      rw [sum_comm]
      simp only [abs_mul, mul_sum]
    _ ≤ ∑ _j ∈ range b, K := by
      apply sum_le_sum
      intro j hj
      simpa only [one_mul] using mul_le_mul (binary_digit_le x j) (hB j (mem_range.1 hj))
        (sum_nonneg fun _ _ => abs_nonneg _) (by omega)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Binary digit and modulus relations have length per representative bounded
by the number of digits, before any cancellation or conversion to cycles. -/
theorem binary_relation_l1_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b n : ℕ) (ξ : ι → ℕ) (P : ι → ℤ) (B : ℕ → ι → ℤ) {K P₀ : ℤ}
    (hP : (∑ i, |P i|) ≤ P₀) (hB : ∀ j < b, (∑ i, |B j i|) ≤ K) :
    (∀ i, (∑ k, |digitRelation 2 b ξ P B i k|) ≤ 1 + P₀ + (b : ℤ) * K) ∧
      (∑ k, |modulusRelation 2 b n B k|) ≤ (b : ℤ) * K := by
  refine ⟨fun i => ?_, binary_combination_l1_bound b n B hB⟩
  calc
    _ ≤ ∑ k, ((|unitVector i k| + |P k|) + |∑ j ∈ range b, (digit 2 (ξ i) j : ℤ) * B j k|) := by
      apply sum_le_sum
      intro k _
      unfold digitRelation
      exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      have hUnit : (∑ k, |unitVector i k|) = 1 := by simp [unitVector, apply_ite, eq_comm (a := i)]
      rw [hUnit]
      exact add_le_add (add_le_add_right hP _) (binary_combination_l1_bound b (ξ i) B hB)

end

end Lax902677Proofs.DistributedTrades
