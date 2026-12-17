import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Bounds on one-variable affine fibres for the compact dense repair lemma. -/

namespace Lax902677Proofs.CompactDense

variable {n : ℕ} [NeZero n]

theorem nat_affine_fibre_card_le {k : ℕ} (hk : 0 < k) (c a : ZMod n) :
    ((Finset.univ : Finset (ZMod n)).filter (fun x => (k : ZMod n) * x + c = a)).card ≤ k := by
  classical
  let S := (Finset.univ : Finset (ZMod n)).filter (fun x => (k : ZMod n) * x + c = a)
  let f (x : S) : Fin k :=
    ⟨k * x.val.val / n, (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
      (by simpa only [Nat.mul_comm n k] using Nat.mul_lt_mul_of_pos_left x.val.val_lt hk)⟩
  have hMod (x : S) : (k * x.val.val) % n = (a - c).val := by
    have h := (Finset.mem_filter.mp x.property).2
    have h' : (k : ZMod n) * x.val = a - c := eq_sub_of_add_eq h
    have hVal := congrArg ZMod.val h'
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod] at hVal
    exact hVal
  have hInj : Function.Injective f := by
    intro x y h
    have hd : k * x.val.val / n = k * y.val.val / n := congrArg Fin.val h
    have hm := (hMod x).trans (hMod y).symm
    have hp : k * x.val.val = k * y.val.val := by
      calc
        _ = (k*x.val.val) % n + n * ((k*x.val.val)/n) := (Nat.mod_add_div _ _).symm
        _ = (k*y.val.val) % n + n * ((k*y.val.val)/n) := by rw [hd,hm]
        _ = _ := Nat.mod_add_div _ _
    exact Subtype.ext (ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left hk hp))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hInj

theorem int_affine_fibre_card_le {k : ℤ} (hk : k ≠ 0) (c a : ZMod n) :
    ((Finset.univ : Finset (ZMod n)).filter (fun x => (k : ZMod n) * x + c = a)).card ≤ k.natAbs := by
  have hPos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  rcases le_or_gt 0 k with h | h
  · have hCast : (k : ZMod n) = (k.natAbs : ZMod n) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
    rw [hCast]
    exact nat_affine_fibre_card_le hPos c a
  · have hCast : (k : ZMod n) = -(k.natAbs : ZMod n) := by
      have hAbs : (k.natAbs : ℤ) = -k := by
        rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -k)]
      rw [← Int.cast_natCast, hAbs, Int.cast_neg, neg_neg]
    have hSet : (Finset.univ.filter (fun x : ZMod n => (k : ZMod n) * x + c = a)) =
        Finset.univ.filter (fun x : ZMod n => (k.natAbs : ZMod n) * x + (-c) = -a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hCast, neg_mul]
      constructor <;> intro hx <;> linear_combination -hx
    rw [hSet]
    exact nat_affine_fibre_card_le hPos (-c) (-a)

/-- Avoiding several target sites costs at most the sum of their individual affine fibres. -/
theorem int_affine_preimage_card_le {k : ℤ} (hk : k ≠ 0) (c : ZMod n)
    (forbidden : Finset (ZMod n)) :
    ((Finset.univ : Finset (ZMod n)).filter
      (fun x => (k : ZMod n) * x + c ∈ forbidden)).card ≤ forbidden.card * k.natAbs := by
  classical
  let fibre (y : ZMod n) := (Finset.univ : Finset (ZMod n)).filter
    (fun x => (k : ZMod n) * x + c = y)
  have hUnion : ((Finset.univ : Finset (ZMod n)).filter
      (fun x => (k : ZMod n) * x + c ∈ forbidden)) = forbidden.biUnion fibre := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_biUnion, fibre]
    constructor
    · intro hx
      exact ⟨_, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hUnion]
  apply Finset.card_biUnion_le.trans
  simpa only [Finset.sum_const, smul_eq_mul] using
    Finset.sum_le_sum (fun y (_ : y ∈ forbidden) => int_affine_fibre_card_le hk c y)

end Lax902677Proofs.CompactDense
