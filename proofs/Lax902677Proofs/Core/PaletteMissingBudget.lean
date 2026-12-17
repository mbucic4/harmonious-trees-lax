import Lax902677Proofs.Core.CyclicFibres
import Lax902677Proofs.TradePlacement

/-! ## Missing Fibre -/

section

/-! Possible values of the reserved missing colour when the last nonleaf is labelled. -/

namespace Lax902677Proofs.Compact

open Finset

variable {n : ℕ} [NeZero n]

noncomputable def affineValues (a c : ZMod n) : Finset (ZMod n) :=
  (range (addOrderOf a)).image (fun j => c + j • a)

omit [NeZero n] in
theorem card_affineValues_le (a c : ZMod n) : (affineValues a c).card ≤ addOrderOf a :=
  card_image_le.trans_eq (card_range _)

theorem mem_affineValues (a c x : ZMod n) : c + a * x ∈ affineValues a c := by
  apply mem_image.mpr
  refine ⟨x.val % addOrderOf a, mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos a)), ?_⟩
  rw [mod_addOrderOf_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

private theorem affineVal_diff_dvd (a c x y : ZMod n) (he : c + a * x = c + a * y)
    (hLe : x.val ≤ y.val) : addOrderOf a ∣ y.val - x.val := by
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [nsmul_eq_mul, Nat.cast_sub hLe, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_mul]
  rw [mul_comm y, mul_comm x, add_left_cancel he, sub_self]

private theorem eq_of_affine_and_quotient (a c x y : ZMod n) (he : c + a * x = c + a * y)
    (hQ : x.val / addOrderOf a = y.val / addOrderOf a) (hLe : x.val ≤ y.val) : x = y := by
  let s := addOrderOf a
  have hs : 0 < s := addOrderOf_pos a
  have hx := Nat.mod_add_div x.val s
  have hy := Nat.mod_add_div y.val s
  have hEq : x.val / s = y.val / s := hQ
  rw [← hEq] at hy
  have hLt : y.val - x.val < s := by
    have hm := Nat.mod_lt y.val hs
    omega
  have hDvd : s ∣ y.val - x.val := affineVal_diff_dvd a c x y he hLe
  apply ZMod.val_injective n
  by_contra hne
  have hPos : 0 < y.val - x.val := by omega
  exact (not_le_of_gt hLt) (Nat.le_of_dvd hPos hDvd)

theorem affine_colour_fibre_card_le (a c b : ZMod n) :
    ((univ : Finset (ZMod n)).filter (fun x => c + a * x = b)).card ≤ n / addOrderOf a := by
  classical
  let s := addOrderOf a
  have hs : 0 < s := addOrderOf_pos a
  have hDvd : s ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  let F := (univ : Finset (ZMod n)).filter (fun x => c + a * x = b)
  let code (x : F) : Fin (n / s) :=
    ⟨x.val.val / s, (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.div_mul_cancel hDvd]; exact x.val.val_lt)⟩
  have hInj : Function.Injective code := by
    intro x y h
    have hX := (mem_filter.mp x.property).2
    have hY := (mem_filter.mp y.property).2
    have hQ : x.val.val / s = y.val.val / s := congrArg Fin.val h
    apply Subtype.ext
    rcases le_total x.val.val y.val.val with hLe | hLe
    · exact eq_of_affine_and_quotient a c _ _ (hX.trans hY.symm) hQ hLe
    · exact (eq_of_affine_and_quotient a c _ _ (hY.trans hX.symm) hQ.symm hLe).symm
  simpa only [F, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective code hInj

/-- Only old colours in the attainable class can collide with the reserved colour. -/
theorem affine_colour_preimage_card_le (a c : ZMod n) (B : Finset (ZMod n)) :
    ((univ : Finset (ZMod n)).filter (fun x => c + a * x ∈ B)).card ≤
      (B ∩ affineValues a c).card * (n / addOrderOf a) := by
  classical
  have hSet : (univ : Finset (ZMod n)).filter (fun x => c + a * x ∈ B) =
      (B ∩ affineValues a c).biUnion (fun b => univ.filter (fun x => c + a * x = b)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter]
    constructor
    · exact fun h => ⟨_, ⟨h, mem_affineValues a c x⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact hb.1
  rw [hSet]
  apply card_biUnion_le.trans
  simpa only [sum_const, smul_eq_mul] using
    sum_le_sum (fun b (_ : b ∈ B ∩ affineValues a c) => affine_colour_fibre_card_le a c b)

/-- After the colour counts on the attainable class are controlled, the final
nonleaf label can be chosen by counting the excluded residues. -/
theorem exists_palette_missing_label (oldRows oldColours neighbours : Finset (ZMod n)) (c : ZMod n) (w : ℕ)
    (hCount : oldRows.card + neighbours.card * oldColours.card +
      (oldColours ∩ affineValues (-(w : ZMod n)) c).card * (n / addOrderOf (-(w : ZMod n))) +
      neighbours.card * (w + 1) < n) :
    ∃ z : ZMod n, z ∉ oldRows ∧ c - (w : ZMod n) * z ∉ oldColours ∧
      ∀ a ∈ neighbours, z + a ∉ oldColours ∧ z + a ≠ c - (w : ZMod n) * z := by
  classical
  let badOld := TradePlacement.badShifts neighbours oldColours
  let badReserved := univ.filter (fun z : ZMod n => c + (-(w : ZMod n)) * z ∈ oldColours)
  let badNew := neighbours.biUnion (fun a => univ.filter (fun z : ZMod n =>
    ((w + 1 : ℕ) : ZMod n) * z + 0 = c - a))
  have hOld : badOld.card ≤ neighbours.card * oldColours.card := TradePlacement.card_badShifts_le _ _
  have hReserved := affine_colour_preimage_card_le (-(w : ZMod n)) c oldColours
  have hNew : badNew.card ≤ neighbours.card * (w + 1) := by
    apply card_biUnion_le.trans
    simpa only [sum_const, smul_eq_mul] using sum_le_sum (fun a (_ : a ∈ neighbours) =>
      CompactDense.nat_affine_fibre_card_le (Nat.zero_lt_succ w) 0 (c - a))
  let bad := ((oldRows ∪ badOld) ∪ badReserved) ∪ badNew
  have hBad : bad.card < n := by
    apply (card_union_le _ _).trans_lt
    have hTwo := card_union_le (oldRows ∪ badOld) badReserved
    have hOne := card_union_le oldRows badOld
    change badReserved.card ≤ _ at hReserved
    omega
  have hBad' : bad.card < (univ : Finset (ZMod n)).card := by
    simpa only [card_univ, ZMod.card] using hBad
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card hBad'
  refine ⟨z, fun h => hz (by simp [bad, h]), ?_, ?_⟩
  · intro h
    have h' : z ∈ badReserved := by
      simpa only [badReserved, mem_filter, mem_univ, true_and, neg_mul, ← sub_eq_add_neg] using h
    exact hz (by simp [bad, h'])
  · intro a ha
    constructor
    · intro h
      have h' : z ∈ badOld := mem_image.mpr ⟨(z + a, a), mem_product.mpr ⟨h, ha⟩, by
        simp only [Prod.fst, Prod.snd, add_sub_cancel_right]⟩
      exact hz (by simp [bad, h'])
    · intro h
      have he : ((w + 1 : ℕ) : ZMod n) * z + 0 = c - a := by
        push_cast
        linear_combination h
      have h' : z ∈ badNew := mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, he⟩⟩
      exact hz (by simp [bad, h'])

theorem missing_colour_order_lower {w I C : ℕ} (hw : 0 < w) (hDeg : w * I ≤ C * n) :
    I ≤ C * addOrderOf (-(w : ZMod n)) := by
  let g := n.gcd w
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hw
  rw [addOrderOf_neg, ZMod.addOrderOf_coe w (NeZero.ne n)]
  change I ≤ C * (n / g)
  apply Nat.le_of_mul_le_mul_left _ hg
  calc
    _ ≤ w * I := Nat.mul_le_mul_right _ (Nat.gcd_le_right _ hw)
    _ ≤ C * n := hDeg
    _ = C * ((n / g) * g) := congrArg (C * ·)
      (Nat.div_mul_cancel (show g ∣ n from Nat.gcd_dvd_left n w)).symm
    _ = _ := by ac_rfl

end Lax902677Proofs.Compact

end

/-! ## Palette Missing Budget -/

section

/-! The affine collision count leaves room for the last nonleaf label. -/

namespace Lax902677Proofs.Compact

set_option maxRecDepth 3500 in
theorem palette_missing_budget_of_bounds {n I D rows cols neighbors attain s deg : ℕ} {w : ℝ}
    (hn : 0 < n) (hw : 64 ≤ w) (hI : 4 * (1152 * D + 16) ≤ I)
    (hSparse : (I : ℝ) ≤ (n : ℝ) / w ^ 100)
    (hRows : rows ≤ I) (hCols : cols ≤ I) (hNeighbors : neighbors ≤ 2)
    (hDegree : deg * I ≤ 8 * n) (hClass : I ≤ 8 * s)
    (hOccupancy : (attain : ℝ) ≤ 36 * w * I * s / n + 144 * D) :
    rows + neighbors * cols + attain * (n / s) + neighbors * deg < n := by
  have hIpos : 0 < I := by omega
  have hs : 0 < s := by omega
  have hIposR : 0 < (I : ℝ) := Nat.cast_pos.mpr hIpos
  have hsR : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hwR : 0 < w := by linarith
  have hwOne : 1 ≤ w := by linarith
  have hDiv : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / s := by
    apply (le_div_iff₀ hsR).mpr
    exact_mod_cast Nat.div_mul_le_self n s
  have hInv : (n : ℝ) / s ≤ 8 * n / I := by
    have hmul : (I : ℝ) ≤ 8 * s := by exact_mod_cast hClass
    apply (div_le_div_iff₀ hsR hIposR).mpr
    linarith only [mul_le_mul_of_nonneg_left hmul hnR.le]
  have hDegree' : (deg : ℝ) ≤ 8 * n / I := by
    apply (le_div_iff₀ hIposR).mpr
    exact_mod_cast hDegree
  have hAttain : (attain : ℝ) * ((n / s : ℕ) : ℝ) ≤ 36 * w * I + (1152 * D) * n / I := by
    calc
      _ ≤ (attain : ℝ) * ((n : ℝ) / s) := mul_le_mul_of_nonneg_left hDiv (Nat.cast_nonneg _)
      _ ≤ (36 * w * I * s / n + 144 * D) * ((n : ℝ) / s) :=
        mul_le_mul_of_nonneg_right hOccupancy (by positivity)
      _ = 36 * w * I + (144 * D) * ((n : ℝ) / s) := by field_simp [hnR.ne', hsR.ne']
      _ ≤ 36 * w * I + (144 * D) * (8 * n / I) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))
      _ = _ := by ring
  have hDirect : (3 + 36 * w) * (I : ℝ) ≤ n / 2 := by
    have hPow : (78 : ℝ) ≤ w ^ 99 := by
      calc
        _ ≤ w ^ (2 : ℕ) := by nlinarith only [hw]
        _ ≤ _ := pow_le_pow_right₀ hwOne (by decide : 2 ≤ 99)
    have hRatio : ((39 : ℝ) / w ^ 99) ≤ 1 / 2 :=
      (div_le_iff₀ (pow_pos hwR _)).mpr (by linarith)
    calc
      _ ≤ (39 * w) * I := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ (39 * w) * ((n : ℝ) / w ^ 100) := mul_le_mul_of_nonneg_left hSparse (by positivity)
      _ = (39 / w ^ 99) * n := by
        rw [show w ^ 100 = w ^ 99 * w by rw [show 100 = 99 + 1 by decide, pow_add, pow_one]]
        field_simp [hwR.ne']
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hRatio hnR.le]
  have hIndirect : ((1152 * D + 16 : ℝ) * n) / I ≤ n / 4 := by
    have hlarge : 4 * (1152 * (D : ℝ) + 16) ≤ I := by exact_mod_cast hI
    apply (div_le_div_iff₀ hIposR (by norm_num : (0 : ℝ) < 4)).mpr
    linarith only [mul_le_mul_of_nonneg_right hlarge hnR.le]
  have hRows' : (rows : ℝ) ≤ I := by exact_mod_cast hRows
  have hCols' : (cols : ℝ) ≤ I := by exact_mod_cast hCols
  have hNeigh' : (neighbors : ℝ) ≤ 2 := by exact_mod_cast hNeighbors
  have hOld : (rows : ℝ) + (neighbors : ℝ) * cols ≤ 3 * I := by
    linarith only [hRows', mul_le_mul hNeigh' hCols' (Nat.cast_nonneg cols) (by norm_num : (0 : ℝ) ≤ 2)]
  have hNew : (neighbors : ℝ) * deg ≤ 16 * n / I := by
    have he := mul_le_mul hNeigh' hDegree' (Nat.cast_nonneg deg) (by norm_num : (0 : ℝ) ≤ 2)
    exact he.trans_eq (by ring)
  exact_mod_cast (show (rows : ℝ) + (neighbors : ℝ) * cols + (attain : ℝ) * ((n / s : ℕ) : ℝ) +
      (neighbors : ℝ) * deg < n by
    calc
      _ ≤ (3 + 36 * w) * (I : ℝ) + ((1152 * D + 16 : ℝ) * n) / I := by
        rw [add_mul, add_mul (1152 * (D : ℝ)) 16 (n : ℝ), add_div]
        linarith only [hOld, hAttain, hNew]
      _ < _ := by linarith only [hDirect, hIndirect, hnR])

end Lax902677Proofs.Compact

end
