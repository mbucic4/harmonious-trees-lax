import Lax902677Proofs.BoundedSkeletonApply
import Lax902677Proofs.BoundedSkeletonResidues
import Lax902677Proofs.TreeCounts
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.RingTheory.Coprime.Lemmas

/-! ## Hub Parameters -/

section

/-! The floor and square-root choice of the two large hub labels. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

noncomputable section

structure HubParameters (H : ℕ) (u v C : ℝ) where
  A : ℤ
  B : ℤ
  t : ℤ
  A_pos : 0 < A
  B_gt : A < B
  t_pos : 0 < t
  small : (H : ℤ) * t < A
  coprime : IsCoprime A B
  displacement_pos : 0 < (B : ℝ) * v - (A : ℝ) * u - C * t
  displacement_le : (B : ℝ) * v - (A : ℝ) * u - C * t ≤ v
  avoids : ∀ k d : ℤ, |d| ≤ (H : ℤ) → B ≠ k * A + d * t

/-- A linear combination of a large integer and its square-root scale
does not lie in a fixed strictly positive bounded interval. -/
private theorem coefficient_avoid (a b L : ℝ) (hL : 0 < L) :
    ∃ N : ℕ, ∀ p t : ℕ, N ≤ t → t ^ 2 ≤ p →
      ¬ (0 < a * p + b * t ∧ a * p + b * t ≤ L) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      exact ⟨0, by simp⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (L / |b|)
    refine ⟨N, fun p t ht _ hIn => ?_⟩
    have ht' : (N : ℝ) ≤ t := by exact_mod_cast ht
    have hAbs : L < |b * (t : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ)), mul_comm]
      exact (div_lt_iff₀ (abs_pos.mpr hb)).mp (hN.trans_le ht')
    have hPos : 0 < b * (t : ℝ) := by simpa using hIn.1
    rw [abs_of_pos hPos] at hAbs
    exact (not_le_of_gt hAbs) (by simpa using hIn.2)
  · have hAbsA : 0 < |a| := abs_pos.mpr ha
    obtain ⟨N, hN⟩ := exists_nat_gt ((|b| + L + 1) / |a|)
    refine ⟨N + 1, fun p t ht hpt hIn => ?_⟩
    have ht' : (N : ℝ) ≤ t := by exact_mod_cast (by omega : N ≤ t)
    have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have hpt' : (t : ℝ)^2 ≤ p := by exact_mod_cast hpt
    have hSlope := (div_lt_iff₀ hAbsA).mp (hN.trans_le ht')
    have hBig : |b| * (t : ℝ) + L < |a| * (p : ℝ) := by
      have hStrict := mul_lt_mul_of_pos_right hSlope (show 0 < (t : ℝ) by linarith)
      have hEnd := mul_le_mul_of_nonneg_left hpt' hAbsA.le
      have hConstant : L ≤ (L + 1) * (t : ℝ) := by
        nlinarith [mul_nonneg hL.le (show 0 ≤ (t : ℝ) - 1 by linarith)]
      nlinarith
    have hTriangle : |a * (p : ℝ)| ≤ |a * (p : ℝ) + b * (t : ℝ)| + |b * (t : ℝ)| := by
      calc
        _ = |(a * (p : ℝ) + b * (t : ℝ)) + -(b * (t : ℝ))| := by congr 1; ring
        _ ≤ _ := by simpa only [abs_neg] using abs_add_le (a * (p : ℝ) + b * (t : ℝ)) (-(b * (t : ℝ)))
    rw [abs_mul a, abs_mul b, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (t : ℝ)), abs_of_pos hIn.1] at hTriangle
    linarith [hIn.2]

/-- The manuscript's choice A prime, t = floor(sqrt A), and
B = 1 + floor((A*u+C*t)/v), with a uniform forbidden-collision margin. -/
theorem exists_hub_parameters (H : ℕ) {u v C : ℝ} (hv : 0 < v) (hu : v ≤ u)
    (hC : 0 ≤ C) : Nonempty (HubParameters H u v C) := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt ((u + C) / v + 1)
  have hK' : u + C + v < (K : ℝ) * v := by
    have h := (div_lt_iff₀ hv).mp (show (u + C) / v < (K : ℝ) - 1 by linarith)
    linarith
  let candidates : Finset (ℤ × ℤ) :=
    (Finset.Icc 0 (K : ℤ)).product (Finset.Icc (-(H : ℤ)) (H : ℤ))
  choose threshold hThreshold using
    (fun q : ℤ × ℤ => coefficient_avoid ((q.1 : ℝ) * v - u) ((q.2 : ℝ) * v - C) v hv)
  let big := max (candidates.sup threshold) (H + 1)
  obtain ⟨p, hp, hPrime⟩ := Nat.exists_infinite_primes (big ^ 2)
  let t := p.sqrt
  let A : ℤ := p
  let B : ℤ := 1 + ⌊((A : ℝ) * u + C * (t : ℝ)) / v⌋
  have ht : big ≤ t := Nat.le_sqrt'.mpr hp
  have htp : t ^ 2 ≤ p := Nat.sqrt_le' _
  have htPos : 0 < t := by have h : H + 1 ≤ big := le_max_right _ _; omega
  have htA : t ≤ p := Nat.sqrt_le_self _
  have hA : 0 < A := by dsimp [A]; exact_mod_cast hPrime.pos
  have hSmall : (H : ℤ) * (t : ℤ) < A := by
    have ht' : H < t := by have h : H + 1 ≤ big := le_max_right _ _; omega
    have hOne : (H : ℤ) < t := by exact_mod_cast ht'
    have hTwo : (t : ℤ)^2 ≤ A := by dsimp [A]; exact_mod_cast htp
    have hPos : (0 : ℤ) < t := by exact_mod_cast htPos
    nlinarith [mul_lt_mul_of_pos_right hOne hPos]
  have hFloor := Int.floor_le (((A : ℝ) * u + C * (t : ℝ)) / v)
  have hCeil := Int.lt_floor_add_one (((A : ℝ) * u + C * (t : ℝ)) / v)
  have hLo : (A : ℝ) * u + C * (t : ℝ) < (B : ℝ) * v := by
    apply (div_lt_iff₀ hv).mp
    push_cast [B]
    linarith
  have hHi : (B : ℝ) * v ≤ (A : ℝ) * u + C * (t : ℝ) + v := by
    have hh := (le_div_iff₀ hv).mp hFloor
    push_cast [B]
    nlinarith
  have hBgt : A < B := by
    have ha' : (0 : ℝ) ≤ A := by exact_mod_cast hA.le
    have hd := mul_le_mul_of_nonneg_left hu ha'
    have hCt : 0 ≤ C * (t : ℝ) := by positivity
    have hh : (A : ℝ) * v < (B : ℝ) * v := by linarith
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hv).mp hh
  have hBupper : B < (K : ℤ) * A := by
    have htn : (t : ℝ) ≤ (A : ℝ) := by dsimp [A]; exact_mod_cast htA
    have hAn : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
    have hLeft : C * (t : ℝ) ≤ C * (A : ℝ) := mul_le_mul_of_nonneg_left htn hC
    have hCst : v ≤ (A : ℝ) * v := by nlinarith [mul_nonneg (show 0 ≤ (A : ℝ) - 1 by linarith) hv.le]
    have hScaled := mul_lt_mul_of_pos_left hK' (show 0 < (A : ℝ) by linarith)
    have hComp : (B : ℝ) * v < ((K : ℝ) * (A : ℝ)) * v := by nlinarith
    exact_mod_cast (mul_lt_mul_iff_of_pos_right hv).mp hComp
  have hAvoid (k d : ℤ) (hd : |d| ≤ (H : ℤ)) : B ≠ k * A + d * (t : ℤ) := by
    intro hEq
    have hAbs : |d * (t : ℤ)| < A := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t : ℤ))]
      exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_lt hSmall
    obtain ⟨hdLo,hdHi⟩ := abs_lt.mp hAbs
    have hk₀ : 0 ≤ k := by
      by_contra! h
      have hkA := mul_nonpos_of_nonpos_of_nonneg h.le hA.le
      linarith
    have hk₁ : k ≤ (K : ℤ) := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right (show (K : ℤ) + 1 ≤ k by omega) hA.le
      nlinarith
    have hq : (k,d) ∈ candidates :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀,hk₁⟩, Finset.mem_Icc.mpr (abs_le.mp hd)⟩
    have hThresh : threshold (k,d) ≤ t :=
      ((Finset.le_sup hq).trans (le_max_left _ _)).trans ht
    have heCast : (B : ℝ) = (k : ℝ) * A + (d : ℝ) * (t : ℝ) := by exact_mod_cast hEq
    apply hThreshold (k,d) p t hThresh htp
    change 0 < ((k : ℝ) * v - u) * (A : ℝ) + ((d : ℝ) * v - C) * (t : ℝ) ∧
      ((k : ℝ) * v - u) * (A : ℝ) + ((d : ℝ) * v - C) * (t : ℝ) ≤ v
    constructor <;> rw [heCast] at hLo hHi <;> nlinarith
  have hNot : ¬ A ∣ B := by
    rintro ⟨k,hk⟩
    exact hAvoid k 0 (by simp) (by simpa [mul_comm] using hk)
  have hBpos : 0 < B := hA.trans hBgt
  have hCoprime : IsCoprime A B := by
    have hcast := Int.toNat_of_nonneg hBpos.le
    rw [← hcast]
    apply Nat.isCoprime_iff_coprime.mpr
    apply hPrime.coprime_iff_not_dvd.mpr
    intro h
    apply hNot
    rw [← hcast]
    dsimp [A]
    exact_mod_cast h
  exact ⟨⟨A,B,t,hA,hBgt,by exact_mod_cast htPos,hSmall,hCoprime,
    by push_cast; linarith,by push_cast; linarith,hAvoid⟩⟩

end

end Lax902677Proofs.Compact

end

/-! ## Hub Labels -/

section

/-! Distinct vertex and pair-sum labels in the compact hub palette. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues
open scoped BigOperators

structure HubExpression (s : ℕ) where
  negativeHub : Bool
  positiveHub : Bool
  ordinary : Option (BinaryCode s)

namespace HubExpression

def dyadic {s : ℕ} : Option (BinaryCode s) → ℕ
  | none => 0
  | some c => c.value

theorem dyadic_lt {s : ℕ} (c : Option (BinaryCode s)) : dyadic c < 2 ^ s := by
  cases c with
  | none => exact Nat.two_pow_pos _
  | some c => exact c.bounds.2

theorem dyadic_injective (s : ℕ) : Function.Injective (dyadic (s := s)) := by
  rintro (_ | x) (_ | y) h
  · rfl
  · exact (y.bounds.1.ne' h.symm).elim
  · exact (x.bounds.1.ne' h).elim
  · exact congrArg Option.some (BinaryCode.value_injective s h)

def flag (b : Bool) : ℤ := if b then 1 else 0

def eval {s : ℕ} (A B t : ℤ) (x : HubExpression s) : ℤ :=
  flag x.positiveHub * B - flag x.negativeHub * A - (dyadic x.ordinary : ℤ) * t

private theorem difference_bound {s : ℕ} (x y : HubExpression s) :
    |(dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)| ≤ ((2 ^ s : ℕ) : ℤ) := by
  have hx : (dyadic x.ordinary : ℤ) < ((2 ^ s : ℕ) : ℤ) := by exact_mod_cast dyadic_lt x.ordinary
  have hy : (dyadic y.ordinary : ℤ) < ((2 ^ s : ℕ) : ℤ) := by exact_mod_cast dyadic_lt y.ordinary
  exact abs_le.mpr ⟨by omega,by omega⟩

private theorem small_dyadic_difference {s : ℕ} {u v C : ℝ}
    (p : HubParameters (2^s) u v C) (x y : HubExpression s) :
    |((dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)) * p.t| < p.A := by
  rw [abs_mul,abs_of_pos p.t_pos]
  exact (mul_le_mul_of_nonneg_right (difference_bound x y) p.t_pos.le).trans_lt p.small

private theorem multiple_eq_zero_of_small {A z k : ℤ} (hA : 0 < A)
    (hz : |z| < A) (hEq : z = A * k) : z = 0 := by
  by_cases hk : k = 0
  · simp [hk] at hEq
    exact hEq
  · rw [hEq,abs_mul,abs_of_pos hA] at hz
    have hk' : 1 ≤ |k| := by have h := abs_pos.mpr hk; omega
    have h := mul_le_mul_of_nonneg_left hk' hA.le
    rw [mul_one] at h
    exact (not_lt_of_ge h hz).elim

private theorem unique_multiple_between {B z k : ℤ} (hB : 0 < B)
    (h₁ : 0 < z) (h₂ : z < 2 * B) (he : z = B * k) : z = B := by
  have hk₁ : 0 < k := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hB.le h
    linarith
  have hk₂ : k < 2 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hB.le
    nlinarith
  have hk : k = 1 := by omega
  simpa [hk] using he

theorem mod_A_class {s : ℕ} {u v C : ℝ} (p : HubParameters (2^s) u v C)
    {x y : HubExpression s} (h : eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.A]) :
    x.positiveHub = y.positiveHub ∧ x.ordinary = y.ordinary := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  let d : ℤ := (dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)
  let k' : ℤ := k + flag y.negativeHub - flag x.negativeHub
  have hD : |d| ≤ ((2 ^ s : ℕ) : ℤ) := difference_bound x y
  have hSmall : |d * p.t| < p.A := small_dyadic_difference p x y
  have hLinear : (flag y.positiveHub - flag x.positiveHub) * p.B - d * p.t = p.A * k' := by
    unfold eval at hk
    dsimp [d,k']
    linear_combination hk
  have hFlag : x.positiveHub = y.positiveHub := by
    cases hx : x.positiveHub <;> cases hy : y.positiveHub
    · rfl
    · simp [hx,hy,flag] at hLinear
      exact (p.avoids k' d hD (by linarith)).elim
    · simp [hx,hy,flag] at hLinear
      exact (p.avoids (-k') (-d) (by simpa using hD) (by nlinarith)).elim
    · rfl
  rw [hFlag,sub_self,zero_mul,zero_sub] at hLinear
  have hZero : -(d * p.t) = 0 :=
    multiple_eq_zero_of_small p.A_pos (by simpa using hSmall) hLinear
  have hd₀ : d = 0 := by
    simpa [p.t_pos.ne'] using hZero
  refine ⟨hFlag,dyadic_injective _ ?_⟩
  exact_mod_cast (show (dyadic x.ordinary : ℤ) = (dyadic y.ordinary : ℤ) by dsimp [d] at hd₀; omega)

theorem mod_B_class {s : ℕ} {u v C : ℝ} (p : HubParameters (2^s) u v C)
    {x y : HubExpression s} (h : eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.B]) :
    x.negativeHub = y.negativeHub ∧ x.ordinary = y.ordinary := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  let d : ℤ := (dyadic y.ordinary : ℤ) - (dyadic x.ordinary : ℤ)
  let k' : ℤ := k - flag y.positiveHub + flag x.positiveHub
  have hD : |d| ≤ ((2 ^ s : ℕ) : ℤ) := difference_bound x y
  have hSmall : |d * p.t| < p.A := small_dyadic_difference p x y
  obtain ⟨hLo,hHi⟩ := abs_lt.mp hSmall
  have hB := p.A_pos.trans p.B_gt
  have hAB := p.B_gt
  have hLinear : (flag x.negativeHub - flag y.negativeHub) * p.A - d * p.t = p.B * k' := by
    unfold eval at hk
    dsimp [d,k']
    linear_combination hk
  have hFlag : x.negativeHub = y.negativeHub := by
    cases hx : x.negativeHub <;> cases hy : y.negativeHub
    · rfl
    · simp [hx,hy,flag] at hLinear
      have he : p.A + d * p.t = p.B * (-k') := by nlinarith
      have hDiv := unique_multiple_between hB (by linarith : 0 < p.A + d * p.t)
        (by linarith) he
      exact (p.avoids 1 d hD (by simpa using hDiv.symm)).elim
    · simp [hx,hy,flag] at hLinear
      have hDiv := unique_multiple_between hB (by linarith : 0 < p.A - d * p.t) (by linarith) hLinear
      exact (p.avoids 1 (-d) (by simpa using hD) (by simpa [sub_eq_add_neg] using hDiv.symm)).elim
    · rfl
  rw [hFlag,sub_self,zero_mul,zero_sub] at hLinear
  have hZero : -(d * p.t) = 0 :=
    multiple_eq_zero_of_small hB (by simpa using hSmall.trans p.B_gt) hLinear
  have hd₀ : d = 0 := by
    simpa [p.t_pos.ne'] using hZero
  refine ⟨hFlag,dyadic_injective _ ?_⟩
  exact_mod_cast (show (dyadic x.ordinary : ℤ) = (dyadic y.ordinary : ℤ) by dsimp [d] at hd₀; omega)

theorem eval_injective {s : ℕ} {u v C : ℝ} (p : HubParameters (2^s) u v C) :
    Function.Injective (eval (s := s) p.A p.B p.t) := by
  intro x y h
  have hA := mod_A_class p (show eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.A] by rw [h])
  have hB := mod_B_class p (show eval p.A p.B p.t x ≡ eval p.A p.B p.t y [ZMOD p.B] by rw [h])
  cases x
  cases y
  congr
  · exact hB.1
  · exact hA.1
  · exact hA.2

end HubExpression

noncomputable def dyadicWeight {s : ℕ} (weights : Fin s → ℝ) : ℝ :=
  ∑ i, ((2 : ℝ)^i.val) * weights i

structure HubPalette (s : ℕ) (g u v : ℝ) (weights : Fin s → ℝ) where
  parameters : HubParameters (2^s) u v (dyadicWeight weights)
  largest : v ≤ g

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g u v weights)

def ordinaryLabel (i : Fin s) : ℤ := -((2 : ℤ)^i.val) * P.parameters.t

theorem ordinary_range (i : Fin s) :
    -P.parameters.A < P.ordinaryLabel i ∧ P.ordinaryLabel i < 0 := by
  have hPow : (2 : ℤ)^i.val ≤ ((2 ^ s : ℕ) : ℤ) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le
    exact_mod_cast h
  have h₁ := (mul_le_mul_of_nonneg_right hPow P.parameters.t_pos.le).trans_lt P.parameters.small
  have h₂ : 0 < (2 : ℤ)^i.val * P.parameters.t := mul_pos (by positivity) P.parameters.t_pos
  unfold ordinaryLabel
  rw [neg_mul]
  omega

theorem displacement :
    let W := (P.parameters.B : ℝ) * v - (P.parameters.A : ℝ) * u +
      ∑ i, (P.ordinaryLabel i : ℝ) * weights i
    0 < W ∧ W ≤ v ∧ v ≤ g := by
  have hSum : (∑ i, (P.ordinaryLabel i : ℝ) * weights i) =
      -dyadicWeight weights * (P.parameters.t : ℝ) := by
    let scale : ℝ := P.parameters.t
    change _ = -dyadicWeight weights * scale
    unfold dyadicWeight
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [ordinaryLabel, scale]
    push_cast
    ring
  dsimp
  rw [hSum]
  exact ⟨by linarith [P.parameters.displacement_pos],by linarith [P.parameters.displacement_le],P.largest⟩

end HubPalette

theorem exists_hub_palette {s : ℕ} {g u v : ℝ} (weights : Fin s → ℝ)
    (hv : 0 < v) (hu : v ≤ u) (hg : u ≤ g) (hWeights : ∀ i, 0 ≤ weights i) :
    Nonempty (HubPalette s g u v weights) := by
  obtain ⟨p⟩ := exists_hub_parameters (2^s) hv hu
    (C := dyadicWeight weights) (Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hWeights i)))
  exact ⟨⟨p,hu.trans hg⟩⟩

end Lax902677Proofs.Compact

end

/-! ## Hub Pairs -/

section

/-! Distinguish the actual unordered pairs of vertices in the compact palette. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues

namespace HubExpression

def ordinarySupport {s : ℕ} : Option (BinaryCode s) → Finset (Vertex s)
  | none => ∅
  | some (.single i) => {.ordinary i}
  | some (.pair i) => {.ordinary i.lower, .ordinary i.upper}

def support {s : ℕ} (x : HubExpression s) : Finset (Vertex s) :=
  (if x.negativeHub then {Vertex.u} else ∅) ∪
    ((if x.positiveHub then {Vertex.v} else ∅) ∪ ordinarySupport x.ordinary)

def ofVertex {s : ℕ} : Vertex s → HubExpression s
  | .hub => ⟨false,false,none⟩
  | .u => ⟨true,false,none⟩
  | .v => ⟨false,true,none⟩
  | .ordinary i => ⟨false,false,some (.single i)⟩

theorem support_ofVertex {s : ℕ} (w : Vertex s) :
    (ofVertex w).support = ({w} : Finset (Vertex s)).erase .hub := by
  cases w <;> simp [ofVertex,support,ordinarySupport,Finset.erase_eq_of_notMem]

theorem support_ofVertex_card {s : ℕ} (w : Vertex s) :
    (ofVertex w).support.card ≤ 1 := by
  rw [support_ofVertex]
  exact (Finset.card_erase_le).trans (by simp)

end HubExpression

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
variable (P : HubPalette s g u v weights)

def label (x : Vertex s) : ℤ :=
  (HubExpression.ofVertex x).eval P.parameters.A P.parameters.B P.parameters.t

@[simp] theorem label_zero : P.label .hub = 0 := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic]

@[simp] theorem label_u : P.label .u = -P.parameters.A := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic]

@[simp] theorem label_v : P.label .v = P.parameters.B := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic]

@[simp] theorem label_ordinary (i : Fin s) : P.label (.ordinary i) = P.ordinaryLabel i := by
  simp [label,HubExpression.ofVertex,HubExpression.eval,HubExpression.flag,HubExpression.dyadic,
    BinaryCode.value,ordinaryLabel]

theorem label_injective : Function.Injective P.label := by
  intro a b hab
  have h := congrArg HubExpression.support (HubExpression.eval_injective P.parameters hab)
  rw [HubExpression.support_ofVertex,HubExpression.support_ofVertex] at h
  by_cases ha : a = .hub
  · subst a
    by_contra hb
    have hb' : b ∈ (({b} : Finset (Vertex s)).erase .hub) :=
      Finset.mem_erase.mpr ⟨Ne.symm hb,Finset.mem_singleton_self _⟩
    simp [← h] at hb'
  · have ha' : a ∈ (({a} : Finset (Vertex s)).erase .hub) := Finset.mem_erase.mpr ⟨ha,Finset.mem_singleton_self _⟩
    rw [h] at ha'
    exact Finset.mem_singleton.mp (Finset.mem_of_mem_erase ha')

theorem pair_expression {a b : Vertex s} (hne : a ≠ b) :
    ∃ e : HubExpression s, e.support = ({a,b} : Finset (Vertex s)).erase .hub ∧
      e.eval P.parameters.A P.parameters.B P.parameters.t = P.label a + P.label b := by
  have hSwap (x y : Vertex s) (e : HubExpression s)
      (he₁ : e.support = ({x,y} : Finset (Vertex s)).erase .hub)
      (he₂ : e.eval P.parameters.A P.parameters.B P.parameters.t = P.label x + P.label y) :
      e.support = ({y,x} : Finset (Vertex s)).erase .hub ∧
        e.eval P.parameters.A P.parameters.B P.parameters.t = P.label y + P.label x := by
    rw [Finset.pair_comm,add_comm (P.label y) (P.label x)]
    exact ⟨he₁,he₂⟩
  have hHub (x : Vertex s) (hx : x ≠ .hub) :
      (HubExpression.ofVertex x).support = ({.hub,x} : Finset (Vertex s)).erase .hub ∧
        (HubExpression.ofVertex x).eval P.parameters.A P.parameters.B P.parameters.t =
          P.label .hub + P.label x := by
    constructor
    · rw [HubExpression.support_ofVertex,Finset.erase_insert (by simp [Ne.symm hx]),
        Finset.erase_eq_of_notMem (by simp [Ne.symm hx])]
    · change P.label x = P.label .hub + P.label x
      simp
  cases a <;> cases b
  · exact (hne rfl).elim
  · exact ⟨.ofVertex .u, hHub .u (Ne.symm hne)⟩
  · exact ⟨.ofVertex .v, hHub .v (Ne.symm hne)⟩
  · rename_i i
    exact ⟨.ofVertex (.ordinary i), hHub (.ordinary i) (Ne.symm hne)⟩
  · exact ⟨.ofVertex .u, hSwap .hub .u _ (hHub .u hne).1 (hHub .u hne).2⟩
  · exact (hne rfl).elim
  · refine ⟨⟨true,true,none⟩,?_,?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic]; ring
  · rename_i i
    refine ⟨⟨true,false,some (.single i)⟩,?_,?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · exact ⟨.ofVertex .v, hSwap .hub .v _ (hHub .v hne).1 (hHub .v hne).2⟩
  · refine ⟨⟨true,true,none⟩,hSwap .u .v _ ?_ ?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic]; ring
  · exact (hne rfl).elim
  · rename_i i
    refine ⟨⟨false,true,some (.single i)⟩,?_,?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · rename_i i
    exact ⟨.ofVertex (.ordinary i),
      hSwap .hub (.ordinary i) _ (hHub (.ordinary i) hne).1 (hHub (.ordinary i) hne).2⟩
  · rename_i i
    refine ⟨⟨true,false,some (.single i)⟩,hSwap .u (.ordinary i) _ ?_ ?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · rename_i i
    refine ⟨⟨false,true,some (.single i)⟩,hSwap .v (.ordinary i) _ ?_ ?_⟩
    · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
    · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,ordinaryLabel]; ring
  · rename_i i j
    have hij : i ≠ j := fun h => hne (congrArg Vertex.ordinary h)
    have hPair (x y : Fin s) (hxy : x < y) :
        let e : HubExpression s := ⟨false,false,some (.pair ⟨x,y,hxy⟩)⟩
        e.support = ({.ordinary x,.ordinary y} : Finset (Vertex s)).erase .hub ∧
          e.eval P.parameters.A P.parameters.B P.parameters.t =
            P.label (.ordinary x) + P.label (.ordinary y) := by
      dsimp only
      constructor
      · simp [HubExpression.support,HubExpression.ordinarySupport,Finset.erase_eq_of_notMem]
      · simp [HubExpression.eval,HubExpression.flag,HubExpression.dyadic,BinaryCode.value,PairIndex.value,ordinaryLabel]
        push_cast
        ring
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨_,hPair i j h⟩
    · exact ⟨_, hSwap (.ordinary j) (.ordinary i) _ (hPair j i h).1 (hPair j i h).2⟩

theorem off_hub_sum_avoids_labels {a b : Vertex s} (ha : a ≠ .hub) (hb : b ≠ .hub)
    (hne : a ≠ b) (c : Vertex s) : P.label a + P.label b ≠ P.label c := by
  intro h
  obtain ⟨e,he₁,he₂⟩ := P.pair_expression hne
  have he : e = .ofVertex c := HubExpression.eval_injective P.parameters (he₂.trans h)
  have hCard := HubExpression.support_ofVertex_card c
  rw [← he,he₁,Finset.erase_eq_of_notMem (by simp [Ne.symm ha,Ne.symm hb]),Finset.card_pair hne] at hCard
  omega

private theorem erase_hub_preserves_pair_equality {x y a b : Vertex s}
    (hxy : x ≠ y) (hab : a ≠ b)
    (h : ({x,y} : Finset (Vertex s)).erase .hub = ({a,b} : Finset (Vertex s)).erase .hub) :
    ({x,y} : Finset (Vertex s)) = {a,b} := by
  have hm : Vertex.hub ∈ ({x,y} : Finset (Vertex s)) ↔ Vertex.hub ∈ ({a,b} : Finset (Vertex s)) := by
    have hc := congrArg Finset.card h
    constructor <;> intro hin
    · by_contra hn
      rw [Finset.card_erase_of_mem hin,Finset.erase_eq_of_notMem hn,Finset.card_pair hxy,Finset.card_pair hab] at hc
      omega
    · by_contra hn
      rw [Finset.card_erase_of_mem hin,Finset.erase_eq_of_notMem hn,Finset.card_pair hxy,Finset.card_pair hab] at hc
      omega
  ext w
  by_cases hw : w = .hub
  · subst w
    exact hm
  · have he := Finset.ext_iff.mp h w
    exact ⟨fun h => (Finset.mem_erase.mp (he.mp (Finset.mem_erase.mpr ⟨hw,h⟩))).2,
      fun h => (Finset.mem_erase.mp (he.mpr (Finset.mem_erase.mpr ⟨hw,h⟩))).2⟩

theorem pair_sums_distinct {x y a b : Vertex s} (hxy : x ≠ y) (hab : a ≠ b)
    (h : P.label x + P.label y = P.label a + P.label b) : SameEndpoints (x,y) (a,b) := by
  obtain ⟨e,he₁,he₂⟩ := P.pair_expression hxy
  obtain ⟨f,hf₁,hf₂⟩ := P.pair_expression hab
  have hf : e = f := HubExpression.eval_injective P.parameters (he₂.trans (h.trans hf₂.symm))
  have hSupport : ({x,y} : Finset (Vertex s)).erase .hub = ({a,b} : Finset (Vertex s)).erase .hub :=
    he₁.symm.trans (hf ▸ hf₁)
  have hPairs := erase_hub_preserves_pair_equality hxy hab hSupport
  have hx : x ∈ ({a,b} : Finset (Vertex s)) := hPairs ▸ Finset.mem_insert_self x {y}
  have hy : y ∈ ({a,b} : Finset (Vertex s)) := hPairs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hxy (hx.trans hy.symm)).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  · exact (hxy (hx.trans hy.symm)).elim

end HubPalette

end Lax902677Proofs.Compact

end

/-! ## Ray Palette -/

section

/-! Residue maximality for ray endpoints in the compact hub palette. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues

namespace HubExpression

theorem support_no_v {s : ℕ} (x : HubExpression s) (hx : x.positiveHub = false) :
    Vertex.v ∉ x.support := by
  unfold support
  rw [hx]
  cases x.negativeHub <;> cases h : x.ordinary with
  | none => simp [h,ordinarySupport]
  | some c => cases c <;> simp [h,ordinarySupport]

theorem support_insert_v {s : ℕ} {x y : HubExpression s}
    (hx : x.positiveHub = false) (hy : y.positiveHub = true)
    (hu : x.negativeHub = y.negativeHub) (ho : x.ordinary = y.ordinary) :
    y.support = insert Vertex.v x.support := by
  ext q
  simp only [support,hx,hy,← hu,← ho,Bool.false_eq_true,if_false,if_true,Finset.empty_union,
    Finset.mem_union,Finset.mem_singleton,Finset.mem_insert]
  tauto

end HubExpression

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g u v weights)

theorem label_bounds (w : Vertex s) : P.label w ∈ Set.Icc (-P.parameters.A) P.parameters.B := by
  have hA := P.parameters.A_pos
  have hB := hA.trans P.parameters.B_gt
  cases w with
  | hub => rw [P.label_zero]; exact ⟨by omega, hB.le⟩
  | u => rw [P.label_u]; exact ⟨le_rfl,by omega⟩
  | v => rw [P.label_v]; exact ⟨by omega,le_rfl⟩
  | ordinary i =>
    rw [P.label_ordinary]
    exact ⟨(P.ordinary_range i).1.le,(P.ordinary_range i).2.le.trans hB.le⟩

theorem residue_B_below_pair {e f : HubExpression s}
    (he : e.support.card = 2) (hf : f.support.card ≤ 2)
    (h : e.eval P.parameters.A P.parameters.B P.parameters.t ≡
      f.eval P.parameters.A P.parameters.B P.parameters.t [ZMOD P.parameters.B]) :
    f.eval P.parameters.A P.parameters.B P.parameters.t ≤ e.eval P.parameters.A P.parameters.B P.parameters.t := by
  obtain ⟨hu,ho⟩ := HubExpression.mod_B_class P.parameters h
  have hB := P.parameters.A_pos.trans P.parameters.B_gt
  by_contra! hBad
  have hFlag :
      HubExpression.flag e.positiveHub * P.parameters.B <
        HubExpression.flag f.positiveHub * P.parameters.B := by
    unfold HubExpression.eval at hBad
    rw [hu,ho] at hBad
    linarith
  have hCases : e.positiveHub = false ∧ f.positiveHub = true := by
    cases hE : e.positiveHub <;> cases hF : f.positiveHub <;>
      simp [hE,hF,HubExpression.flag] at hFlag ⊢
    omega
  rw [HubExpression.support_insert_v hCases.1 hCases.2 hu ho,
    Finset.card_insert_of_notMem (HubExpression.support_no_v e hCases.1),he] at hf
  omega

theorem residue_A_below_row {c : Vertex s} (hc : c ≠ .u) {f : HubExpression s}
    (h : P.label c ≡ f.eval P.parameters.A P.parameters.B P.parameters.t [ZMOD P.parameters.A]) :
    f.eval P.parameters.A P.parameters.B P.parameters.t ≤ P.label c := by
  change (HubExpression.ofVertex c).eval P.parameters.A P.parameters.B P.parameters.t ≡ _ [ZMOD _] at h
  obtain ⟨hv,ho⟩ := HubExpression.mod_A_class P.parameters h
  have hNeg : (HubExpression.ofVertex c).negativeHub = false := by
    cases c <;> simp_all [HubExpression.ofVertex]
  unfold label HubExpression.eval
  rw [hv,ho,hNeg]
  have hA := P.parameters.A_pos
  cases h : f.negativeHub <;> simp [HubExpression.flag,h] <;> omega

end HubPalette

end Lax902677Proofs.Compact

end

/-! ## Palette Routing -/

section

/-! The bounded core has disjoint rays with the compact palette's residues. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues IntegerRayRouting

noncomputable section

namespace HubPalette

variable {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g u v weights)

def paletteRows : Finset ℤ := Finset.univ.image P.label

def paletteColours (H : SimpleGraph (Vertex s)) : Finset ℤ := by
  classical
  let : Fintype H.edgeSet := H.fintypeEdgeSet
  exact Finset.univ.image (fun e : H.edgeSet => edgeSum P.label e.val)

def paletteGap (H : SimpleGraph (Vertex s)) : ℤ := by
  classical
  exact if H.Adj .hub .u then 0 else -P.parameters.A

def paletteStarts (H : SimpleGraph (Vertex s)) : Finset ℤ := P.paletteColours H \ P.paletteRows
def paletteTargets (H : SimpleGraph (Vertex s)) : Finset ℤ :=
  (P.paletteRows \ P.paletteColours H).erase (P.paletteGap H)
def paletteOccupied (H : SimpleGraph (Vertex s)) : Finset ℤ := P.paletteRows ∪ P.paletteColours H

def forbiddenBelow (z : ℤ) : Set ℤ := { x | ∃ j : ℕ, 0 < j ∧ x = z - (j : ℤ) * P.parameters.B }

def paletteForbidden (H : SimpleGraph (Vertex s)) : Set ℤ :=
  (P.paletteOccupied H : Set ℤ) ∪ P.forbiddenBelow (P.paletteGap H)

theorem mem_paletteRows {t : ℤ} : t ∈ P.paletteRows ↔ ∃ x, P.label x = t := by
  simp [paletteRows]

theorem mem_paletteColours {H : SimpleGraph (Vertex s)} {t : ℤ} :
    t ∈ P.paletteColours H ↔ ∃ a b, H.Adj a b ∧ P.label a + P.label b = t := by
  classical
  change t ∈ (Finset.univ.image (fun e : H.edgeSet => edgeSum P.label e.val)) ↔ _
  constructor
  · intro h
    obtain ⟨⟨e,he⟩,-,ht⟩ := Finset.mem_image.mp h
    revert he ht
    refine e.inductionOn ?_
    intro a b hab ht
    exact ⟨a,b,hab,ht⟩
  · rintro ⟨a,b,hab,ht⟩
    exact Finset.mem_image.mpr ⟨⟨s(a,b),hab⟩,Finset.mem_univ _,ht⟩

theorem palette_distinct_colours (H : SimpleGraph (Vertex s)) : HasDistinctEdgeSums H P.label := by
  apply (hasDistinctEdgeSums_iff _ _).mpr
  intro a b x y hab hxy h
  rcases P.pair_sums_distinct hab.ne hxy.ne h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · change a = x at h₁
    change b = y at h₂
    rw [h₁,h₂]
  · change a = y at h₁
    change b = x at h₂
    rw [h₁,h₂,Sym2.eq_swap]

theorem row_mem_paletteColours_iff (H : SimpleGraph (Vertex s)) (x : Vertex s) :
    P.label x ∈ P.paletteColours H ↔ H.Adj .hub x := by
  rw [P.mem_paletteColours]
  constructor
  · rintro ⟨a,b,hab,he⟩
    by_cases ha : a = .hub
    · subst a
      have hb : b = x := P.label_injective (by simpa using he)
      simpa [hb] using hab
    by_cases hb : b = .hub
    · subst b
      have hx : a = x := P.label_injective (by simpa using he)
      simpa [hx] using hab.symm
    exact (P.off_hub_sum_avoids_labels ha hb hab.ne x he).elim
  · intro h
    exact ⟨.hub,x,h,by simp⟩

theorem paletteGap_mem (H : SimpleGraph (Vertex s)) :
    P.paletteGap H ∈ P.paletteRows \ P.paletteColours H := by
  classical
  by_cases hAdj : H.Adj .hub .u
  · rw [paletteGap,if_pos hAdj,← P.label_zero]
    exact Finset.mem_sdiff.mpr ⟨P.mem_paletteRows.mpr ⟨.hub,rfl⟩,
      fun h => ((P.row_mem_paletteColours_iff H _).mp h).ne rfl⟩
  · rw [paletteGap,if_neg hAdj,← P.label_u]
    exact Finset.mem_sdiff.mpr ⟨P.mem_paletteRows.mpr ⟨.u,rfl⟩,
      fun h => hAdj ((P.row_mem_paletteColours_iff H _).mp h)⟩

theorem paletteGap_bounds (H : SimpleGraph (Vertex s)) :
    P.paletteGap H ∈ Set.Icc (-P.parameters.A) 0 := by
  classical
  have hA := P.parameters.A_pos
  unfold paletteGap
  split <;> exact ⟨by omega,by omega⟩

theorem u_not_paletteTarget (H : SimpleGraph (Vertex s)) : P.label .u ∉ P.paletteTargets H := by
  classical
  intro h
  obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp h
  by_cases hAdj : H.Adj .hub .u
  · exact (Finset.mem_sdiff.mp hMem).2 ((P.row_mem_paletteColours_iff H .u).mpr hAdj)
  · exact hNe (by simp [paletteGap,hAdj])

theorem palette_card_balance {H : SimpleGraph (Vertex s)} (hTree : H.IsTree) :
    (P.paletteStarts H).card = (P.paletteTargets H).card := by
  classical
  have hRows : P.paletteRows.card = Nat.card (Vertex s) := by
    rw [paletteRows,Finset.card_image_of_injective _ P.label_injective,
      Finset.card_univ,Nat.card_eq_fintype_card]
  have hCols : (P.paletteColours H).card = Nat.card H.edgeSet := by
    let : Fintype H.edgeSet := H.fintypeEdgeSet
    change (Finset.univ.image (fun e : H.edgeSet => edgeSum P.label e.val)).card = _
    rw [Finset.card_image_of_injective _ (fun a b h =>
      Subtype.ext (P.palette_distinct_colours H a.property b.property h)),
      Finset.card_univ,Nat.card_eq_fintype_card]
  have hTree' := (tree_edge_count hTree)
  change Nat.card H.edgeSet + 1 = Nat.card (Vertex s) at hTree'
  have h₁ := Finset.card_sdiff_add_card_inter (P.paletteColours H) P.paletteRows
  have h₂ := Finset.card_sdiff_add_card_inter P.paletteRows (P.paletteColours H)
  rw [Finset.inter_comm] at h₁
  have hGap := Finset.card_erase_add_one (P.paletteGap_mem H)
  change (P.paletteColours H \ P.paletteRows).card =
    ((P.paletteRows \ P.paletteColours H).erase (P.paletteGap H)).card
  omega

theorem occupied_expression {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteOccupied H) :
    ∃ e : HubExpression s, e.support.card ≤ 2 ∧
      e.eval P.parameters.A P.parameters.B P.parameters.t = x := by
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨a,ha⟩ := P.mem_paletteRows.mp h
    exact ⟨.ofVertex a,(HubExpression.support_ofVertex_card a).trans (by decide),ha⟩
  · obtain ⟨a,b,hab,he⟩ := P.mem_paletteColours.mp h
    obtain ⟨e,hs,hv⟩ := P.pair_expression hab.ne
    refine ⟨e,?_,hv.trans he⟩
    rw [hs]
    exact Finset.card_erase_le.trans (by simp [hab.ne])

theorem start_expression {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteStarts H) :
    ∃ e : HubExpression s, e.support.card = 2 ∧
      e.eval P.parameters.A P.parameters.B P.parameters.t = x := by
  obtain ⟨hc,hr⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨a,b,hab,he⟩ := P.mem_paletteColours.mp hc
  have ha : a ≠ .hub := by
    intro h
    subst a
    exact hr (P.mem_paletteRows.mpr ⟨b,by simpa using he⟩)
  have hb : b ≠ .hub := by
    intro h
    subst b
    exact hr (P.mem_paletteRows.mpr ⟨a,by simpa using he⟩)
  obtain ⟨e,hs,hv⟩ := P.pair_expression hab.ne
  refine ⟨e,?_,hv.trans he⟩
  rw [hs,Finset.erase_eq_of_notMem (by simp [Ne.symm ha,Ne.symm hb]),Finset.card_pair hab.ne]

theorem target_vertex {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteTargets H) :
    ∃ a : Vertex s, a ≠ .u ∧ P.label a = x := by
  obtain ⟨a,ha⟩ := P.mem_paletteRows.mp ((Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1)
  exact ⟨a,fun h => P.u_not_paletteTarget H (by simpa [← ha,h] using hx),ha⟩

theorem occupied_bounds {H : SimpleGraph (Vertex s)} {x : ℤ} (hx : x ∈ P.paletteOccupied H) :
    x ∈ Set.Icc (-2 * P.parameters.A) (2 * P.parameters.B) := by
  have hA := P.parameters.A_pos
  have hB := hA.trans P.parameters.B_gt
  rcases Finset.mem_union.mp hx with hr | hc
  · obtain ⟨a,rfl⟩ := P.mem_paletteRows.mp hr
    obtain ⟨h₁,h₂⟩ := P.label_bounds a
    change -P.parameters.A ≤ _ at h₁
    change _ ≤ P.parameters.B at h₂
    exact ⟨by omega,by omega⟩
  · obtain ⟨a,b,ha,rfl⟩ := P.mem_paletteColours.mp hc
    obtain ⟨h₁,h₂⟩ := P.label_bounds a
    obtain ⟨h₃,h₄⟩ := P.label_bounds b
    change -P.parameters.A ≤ _ at h₁ h₃
    change _ ≤ P.parameters.B at h₂ h₄
    exact ⟨by omega,by omega⟩

theorem occupied_below_start {H : SimpleGraph (Vertex s)} {x y : ℤ}
    (hx : x ∈ P.paletteStarts H) (hy : y ∈ P.paletteOccupied H)
    (hMod : y % P.parameters.B = x % P.parameters.B) : y ≤ x := by
  obtain ⟨e,he,hEval⟩ := P.start_expression hx
  obtain ⟨f,hf,hEval'⟩ := P.occupied_expression hy
  exact hEval ▸ hEval' ▸ P.residue_B_below_pair he hf
    (show e.eval P.parameters.A P.parameters.B P.parameters.t ≡ _ [ZMOD P.parameters.B] by
      change _ % P.parameters.B = _ % P.parameters.B
      rw [hEval,hEval']
      exact hMod.symm)

theorem occupied_below_target {H : SimpleGraph (Vertex s)} {x y : ℤ}
    (hx : x ∈ P.paletteTargets H) (hy : y ∈ P.paletteOccupied H)
    (hMod : y % P.parameters.A = x % P.parameters.A) : y ≤ x := by
  obtain ⟨c,hc,hEval⟩ := P.target_vertex hx
  obtain ⟨f,hf,hEval'⟩ := P.occupied_expression hy
  exact hEval ▸ hEval' ▸ P.residue_A_below_row hc
    (show P.label c ≡ _ [ZMOD P.parameters.A] by
      change _ % P.parameters.A = _ % P.parameters.A
      rw [hEval,hEval']
      exact hMod.symm)

theorem forbiddenBelow_lt_label (H : SimpleGraph (Vertex s)) {x : ℤ}
    (hx : x ∈ P.forbiddenBelow (P.paletteGap H)) (c : Vertex s) : x < P.label c := by
  obtain ⟨j,hj,rfl⟩ := hx
  have hA := P.parameters.A_pos
  have hAB := P.parameters.B_gt
  have hB := hA.trans hAB
  have hBound := (P.label_bounds c).1
  change -P.parameters.A ≤ P.label c at hBound
  have hGap := (P.paletteGap_bounds H).2
  change P.paletteGap H ≤ 0 at hGap
  have hStep := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by exact_mod_cast hj) hB.le
  rw [one_mul] at hStep
  omega

theorem start_not_forbiddenBelow {H : SimpleGraph (Vertex s)} {x : ℤ}
    (hx : x ∈ P.paletteStarts H) : x ∉ P.forbiddenBelow (P.paletteGap H) := by
  rintro ⟨j,hj,hxj⟩
  have hGap : P.paletteGap H ∈ P.paletteOccupied H :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mp (P.paletteGap_mem H)).1
  have hMod : x % P.parameters.B = P.paletteGap H % P.parameters.B := by
    rw [hxj,sub_eq_add_neg,← neg_mul]
    exact Int.add_mul_emod_self_right _ _ _
  have hBelow := P.occupied_below_start hx hGap hMod.symm
  have hPos := mul_pos (show (0 : ℤ) < j by exact_mod_cast hj) (P.parameters.A_pos.trans P.parameters.B_gt)
  omega

theorem palette_routing {H : SimpleGraph (Vertex s)} (hTree : H.IsTree) :
    Nonempty (Routing P.parameters.A P.parameters.B (P.paletteStarts H) (P.paletteTargets H)
      (-2 * P.parameters.A) (2 * P.parameters.B + P.parameters.A * P.parameters.B)
      (P.paletteForbidden H)) := by
  have hA := P.parameters.A_pos
  have hAB := P.parameters.B_gt
  have hB := hA.trans hAB
  have hS {x} (hx : x ∈ P.paletteStarts H) : x ∈ P.paletteOccupied H :=
    Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1
  have hT {x} (hx : x ∈ P.paletteTargets H) : x ∈ P.paletteOccupied H :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1
  have hGap : P.paletteGap H ∈ P.paletteOccupied H :=
    Finset.mem_union_left _ (Finset.mem_sdiff.mp (P.paletteGap_mem H)).1
  have hGapNonPos := (P.paletteGap_bounds H).2
  change P.paletteGap H ≤ 0 at hGapNonPos
  apply coprime_disjoint_ray_pairing hA hB P.parameters.coprime _ _ _ (P.palette_card_balance hTree)
    (fun x hx => P.occupied_bounds (hS hx)) (fun x hx => P.occupied_bounds (hT hx))
  · intro x hx y hy hne
    apply ray_disjoint_of_mod_ne
    intro he
    exact hne (le_antisymm (P.occupied_below_start hy (hS hx) he)
      (P.occupied_below_start hx (hS hy) he.symm))
  · intro x hx y hy hne
    apply ray_disjoint_of_mod_ne
    intro he
    exact hne (le_antisymm (P.occupied_below_target hy (hT hx) he)
      (P.occupied_below_target hx (hT hy) he.symm))
  · intro x hx y hy hForbidden
    rcases hForbidden with h | h
    · exact le_antisymm (P.occupied_below_start hx h (mod_eq_of_ray hy)) (start_le_of_mem hB.le hy)
    · obtain ⟨j,hj,hyj⟩ := h
      have hMod : y % P.parameters.B = P.paletteGap H % P.parameters.B := by
        rw [hyj,sub_eq_add_neg,← neg_mul]
        exact Int.add_mul_emod_self_right _ _ _
      have hBelow := P.occupied_below_start hx hGap (hMod.symm.trans (mod_eq_of_ray hy))
      have hxy := start_le_of_mem hB.le hy
      have hPos := mul_pos (show (0 : ℤ) < j by exact_mod_cast hj) hB
      omega
  · intro x hx y hy hForbidden
    rcases hForbidden with h | h
    · exact le_antisymm (P.occupied_below_target hx h (mod_eq_of_ray hy)) (start_le_of_mem hA.le hy)
    · obtain ⟨a,-,ha⟩ := P.target_vertex hx
      obtain ⟨j,hj,hyj⟩ := h
      have hBelow := (P.label_bounds a).1
      change -P.parameters.A ≤ P.label a at hBelow
      have hxy := start_le_of_mem hA.le hy
      have hPos := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by exact_mod_cast hj) hB.le
      rw [one_mul] at hPos
      omega

end HubPalette

end

end Lax902677Proofs.Compact

end
