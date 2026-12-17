import Lax902677Proofs.Core.PaletteBudgets
import Lax902677Proofs.Core.PaletteCycleShapes
import Lax902677Proofs.Core.PaletteGroupModel
import Lax902677Proofs.Core.PaletteMatchAssembly
import Lax902677Proofs.Core.PaletteRelationWords
import Lax902677Proofs.Core.PaletteScales
import Lax902677Proofs.Core.PaletteTradeLoad
import Lax902677Proofs.Core.PaletteWeightsFromPaths
import Lax902677Proofs.Core.Segments

/-! ## Palette Catalogue Load -/

section

/-! Bound the total number of occurrences of each type in the signed catalogue. -/

namespace Lax902677Proofs.Compact

open Finset CubeTransfers CompactDense TradeWalk

variable {I : Type*} [DecidableEq I] {n r D dim : ℕ} [NeZero n]

private theorem cubeEdge_first_load (f : Cube dim → ℕ) :
    (∑ e : CubeEdge dim, f e.val.1) = dim * ∑ x, f x := by
  classical
  let e : CubeEdge dim ≃ (Σ x : Cube dim, neighbours dim x) :=
    ⟨fun p => ⟨p.val.1, ⟨p.val.2, (mem_neighbours dim p.val.1 p.val.2).mpr p.property⟩⟩,
      fun p => ⟨(p.1, p.2.val), (mem_neighbours dim p.1 p.2.val).mp p.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑ p : (Σ x : Cube dim, neighbours dim x), f p.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma, mul_sum]
      apply sum_congr rfl
      intro x _
      simp

private theorem cubeEdge_incident_load (f : Cube dim → ℕ) :
    (∑ e : CubeEdge dim, (f e.val.1 + f e.val.2)) = 2 * dim * ∑ x, f x := by
  classical
  let swap : CubeEdge dim ≃ CubeEdge dim :=
    ⟨fun e => ⟨e.val.swap, (adj_symmetric dim e.val.1 e.val.2).mp e.property⟩,
      fun e => ⟨e.val.swap, (adj_symmetric dim e.val.1 e.val.2).mp e.property⟩,
      fun e => by cases e; rfl, fun e => by cases e; rfl⟩
  have h := Fintype.sum_equiv swap (fun e => f e.val.2) (fun e => f e.val.1) (fun _ => rfl)
  rw [sum_add_distrib, h, cubeEdge_first_load]
  ring

theorem palette_catalogue_load_le (shift : I → ZMod n) (hr : 0 < r)
    (mark : Cube dim → Option I) (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (i : I) :
    let digitLoad (x : Cube dim) := ∑ j : Fin D, wordOccurrences (group x j).word i
    let baseLoad (x : Cube dim) := (if representative x = i then 1 else 0) + digitLoad x
    (∑ tok : PaletteTradeToken r D mark,
      wordOccurrences (paletteTokenWord shift mark fallback representative group tok) i) ≤
      2 * ((univ.filter fun x => mark x = some i).card) +
        ((6 + 8 * D + (4 + 16 * D) * dim) * r) * ∑ x, baseLoad x := by
  classical
  intro digitLoad baseLoad
  let active (x : Cube dim) := (mark x).isSome
  let input (x : Cube dim) := (mark x).getD fallback
  let occ (row : PaletteRelationRow dim D) :=
    wordOccurrences (paletteRelationWord shift input representative group row) i
  have hSign (row : PaletteRelationRow dim D) (sign : Bool) :
      wordOccurrences (signedPaletteRelationWord shift input representative group row sign) i = occ row := by
    cases sign <;> simp [signedPaletteRelationWord, occ, wordOccurrences_negate]
  have hSum : (∑ t : PaletteTradeToken r D mark,
      wordOccurrences (paletteTokenWord shift mark fallback representative group t) i) =
      ∑ row : PaletteRelationRow dim D, 2 * paletteRelationCapacity r active row * occ row := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro row _
    calc
      _ = ∑ _ : Fin (paletteRelationCapacity r active row) × Bool, occ row := by
        exact sum_congr rfl (fun t _ => hSign row t.2)
      _ = _ := by simp [Nat.mul_comm 2]
  have hBase (x : Cube dim) : digitLoad x ≤ baseLoad x := Nat.le_add_left _ _
  have hPart (x : Cube dim) (j : Fin D) : wordOccurrences (group x j).word i ≤ baseLoad x :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hBase x)
  have hInput (x : Cube dim) :
      2 * paletteRelationCapacity (D := D) r active (.inl x) * occ (.inl x) ≤
        2 * (if mark x = some i then 1 else 0) + 4 * r * baseLoad x := by
    cases he : mark x with
    | none => simp [paletteRelationCapacity, active, he]
    | some a =>
      have h := paletteUnitTrade_occurrences_le shift hr (group x) (group x) a (representative x) i
      have hRep : (if representative x = i then 1 else 0) ≤
          r * (if representative x = i then 1 else 0) := by
        exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hr)
      simp only [paletteRelationCapacity, active, he, Option.isSome_some, ite_true,
        occ, paletteRelationWord, input, Option.getD_some, Option.some.injEq, mul_one]
      change wordOccurrences (paletteUnitTrade shift r D (group x) (group x) a (representative x)) i ≤
        _ + _ + r * (digitLoad x + digitLoad x) at h
      dsimp only [baseLoad]
      refine (Nat.mul_le_mul_left 2 h).trans ?_
      have hDouble : (if representative x = i then 1 else 0) ≤
          2 * (r * (if representative x = i then 1 else 0)) :=
        hRep.trans (Nat.le_mul_of_pos_left _ (by decide))
      nlinarith only [hDouble]
  have hModulus (x : Cube dim) :
      2 * paletteRelationCapacity (D := D) r active (.inr (.inl x)) * occ (.inr (.inl x)) ≤ 2 * r * baseLoad x := by
    simp only [paletteRelationCapacity, occ, paletteRelationWord, mul_one]
    exact Nat.mul_le_mul_left 2 ((batchedDigitWord_occurrences_le shift 1 hr n (group x) i).trans
      (Nat.mul_le_mul_left _ (hBase x))) |>.trans_eq (mul_assoc ..).symm
  have hCarry (j : Fin D) (x : Cube dim) :
      2 * paletteRelationCapacity r active (.inr (.inr (.inl (j, x)))) *
        occ (.inr (.inr (.inl (j, x)))) ≤ 8 * r * baseLoad x := by
    by_cases hj : j.val + 1 < D
    · simp only [paletteRelationCapacity, occ, paletteRelationWord, if_pos hj, dif_pos hj,
        wordOccurrences_append, DigitPathGroup.occurrences_batchedWord, wordOccurrences_negate]
      have h₁ := Nat.mul_le_mul_left r (hPart x j)
      have h₂ := (hPart x ⟨j.val + 1, hj⟩).trans (Nat.le_mul_of_pos_left _ hr)
      nlinarith
    · simp [paletteRelationCapacity, hj]
  have hUnitEdge (u : Unit) (e : CubeEdge dim) :
      2 * paletteRelationCapacity (D := D) r active (.inr (.inr (.inr (.inl (u, e))))) *
        occ (.inr (.inr (.inr (.inl (u, e))))) ≤ 2 * r * (baseLoad e.val.1 + baseLoad e.val.2) := by
    have h := paletteUnitTrade_occurrences_le shift hr (group e.val.2) (group e.val.1)
      (representative e.val.2) (representative e.val.1) i
    let f (x : Cube dim) : ℕ := if representative x = i then 1 else 0
    have hf (x : Cube dim) : f x ≤ r * f x := (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hr)
    change wordOccurrences (paletteUnitTrade shift r D (group e.val.2) (group e.val.1)
      (representative e.val.2) (representative e.val.1)) i ≤
      f e.val.2 + f e.val.1 + r * (digitLoad e.val.2 + digitLoad e.val.1) at h
    simp only [paletteRelationCapacity, occ, paletteRelationWord, mul_one]
    change _ ≤ 2 * r * ((f e.val.1 + digitLoad e.val.1) + (f e.val.2 + digitLoad e.val.2))
    nlinarith [hf e.val.1, hf e.val.2]
  have hDigitEdge (j : Fin D) (e : CubeEdge dim) :
      2 * paletteRelationCapacity r active (.inr (.inr (.inr (.inr (j, e))))) *
        occ (.inr (.inr (.inr (.inr (j, e))))) ≤ 8 * r * (baseLoad e.val.1 + baseLoad e.val.2) := by
    simp only [paletteRelationCapacity, occ, paletteRelationWord, wordOccurrences_append, wordOccurrences_negate]
    calc
      _ = 8 * r * (wordOccurrences (group e.val.2 j).word i + wordOccurrences (group e.val.1 j).word i) := by ring
      _ ≤ _ := by rw [add_comm (baseLoad e.val.1)]; exact Nat.mul_le_mul_left _ (Nat.add_le_add (hPart _ _) (hPart _ _))
  rw [hSum]
  simp only [PaletteRelationRow, ExactRelationRow, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine (Nat.add_le_add (sum_le_sum (fun x _ => hInput x)) (Nat.add_le_add
    (sum_le_sum (fun x _ => hModulus x)) (Nat.add_le_add
    (sum_le_sum (fun j _ => sum_le_sum (fun x _ => hCarry j x))) (Nat.add_le_add
    (sum_le_sum (fun u _ => sum_le_sum (fun e _ => hUnitEdge u e)))
    (sum_le_sum (fun j _ => sum_le_sum (fun e _ => hDigitEdge j e))))))).trans_eq ?_
  simp only [← mul_sum, cubeEdge_incident_load]
  simp only [sum_add_distrib, ← mul_sum, sum_ite, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, Fintype.card_unit, Nat.cast_id, one_mul, mul_one]
  ring

end Lax902677Proofs.Compact

end

/-! ## Palette Reserve Groups -/

section

/-! Cycle through the physical four-parent groups when supplying the reserve catalogue. -/

namespace Lax902677Proofs.Compact

open Finset CubeTransfers TradeWalk

variable {I : Type*} [Fintype I] [DecidableEq I] {n r D M dim : ℕ}
variable [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]

def paletteReserveDigitGroups (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (choose : Cube dim → Fin M) (x : Cube dim) (j : Fin D) :
    DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)) where
  x := slot (j, choose x, 0)
  y := slot (j, choose x, 1)
  z := slot (j, choose x, 2)
  w := slot (j, choose x, 3)
  represents := by simpa only [nsmul_eq_mul, mul_one] using hStep j (choose x)

theorem palette_reserve_group_load_le (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (j₀ : Fin D) (choose : Cube dim → Fin M) {H : ℕ}
    (hCube : Fintype.card (Cube dim) ≤ 2 * H)
    (hChoose : ∀ k, Nat.card {x // choose x = k} ≤ Fintype.card (Cube dim) / M + 1)
    (i : I) :
    let group := paletteReserveDigitGroups shift slot hStep choose
    let representative x := slot (j₀, choose x, 0)
    (∑ x : Cube dim, (((if representative x = i then 1 else 0) +
      ∑ j : Fin D, wordOccurrences (group x j).word i : ℕ) : ℝ)) ≤
      (4 * (D : ℝ) + 1) * (8 * (D : ℝ) + 1) * ((H : ℝ) * (palettePathTypeLaw slot).weight i + 1) := by
  classical
  intro group representative
  let count (x : Cube dim) : ℕ :=
    (if representative x = i then 1 else 0) + ∑ j : Fin D, wordOccurrences (group x j).word i
  have hEach (x : Cube dim) : count x ≤ 4 * D + 1 := by
    have hSum : (∑ j : Fin D, wordOccurrences (group x j).word i) ≤ 4 * D := by
      exact (sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin D))) =>
        digitPathGroup_occurrences_le (group x j) i)).trans_eq (by simp [nsmul_eq_mul, Nat.mul_comm])
    have hRep : (if representative x = i then 1 else 0) ≤ 1 := by split_ifs <;> omega
    dsimp only [count]
    omega
  have hNone (x : Cube dim) (h : ∀ j s, slot (j, choose x, s) ≠ i) : count x = 0 := by
    have hGroup (j : Fin D) : wordOccurrences (group x j).word i = 0 :=
      digitPathGroup_occurrences_eq_zero (group x j) i (h j 0) (h j 1) (h j 2) (h j 3)
    simp only [count, representative, h j₀ 0, ite_false, hGroup, sum_const_zero, add_zero]
  change (∑ x : Cube dim, (count x : ℝ)) ≤ _
  rw [palettePathTypeLaw_weight]
  by_cases hi : i ∈ Set.range slot
  · rw [if_pos hi]
    obtain ⟨t, ht⟩ := hi
    let S := (univ : Finset (Cube dim)).filter fun x => choose x = t.2.1
    have hCount (x : Cube dim) (hx : x ∉ S) : count x = 0 := by
      apply hNone x
      intro j s he
      have hKey : choose x = t.2.1 := congrArg (fun y : Fin D × Fin M × Fin 4 => y.2.1)
        (slot.injective (he.trans ht.symm))
      exact hx (mem_filter.mpr ⟨mem_univ _, hKey⟩)
    have hCard : S.card ≤ Fintype.card (Cube dim) / M + 1 := by
      let e : S ≃ {x // choose x = t.2.1} := Equiv.subtypeEquivRight (fun x => by simp [S])
      have hEq := Nat.card_congr e
      rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hEq
      rw [hEq]
      exact hChoose t.2.1
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin M))
    have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin D))
    have hDiv : ((Fintype.card (Cube dim) / M : ℕ) : ℝ) ≤ 2 * H / M := by
      apply (le_div_iff₀ hM).mpr
      exact_mod_cast (Nat.div_mul_le_self (Fintype.card (Cube dim)) M).trans hCube
    have hRealCard : (S.card : ℝ) ≤ 2 * H / M + 1 := by
      have h := (show (S.card : ℝ) ≤ ((Fintype.card (Cube dim) / M : ℕ) : ℝ) + 1 by exact_mod_cast hCard)
      linarith
    calc
      _ = ∑ x ∈ S, (count x : ℝ) := (sum_subset (subset_univ S) (fun x _ hx => by simp [hCount x hx])).symm
      _ ≤ ∑ _x ∈ S, (4 * (D : ℝ) + 1) := sum_le_sum (fun x _ => by exact_mod_cast hEach x)
      _ = (S.card : ℝ) * (4 * (D : ℝ) + 1) := by simp [nsmul_eq_mul]; ring
      _ ≤ (2 * H / M + 1) * (4 * (D : ℝ) + 1) := mul_le_mul_of_nonneg_right hRealCard (by positivity)
      _ ≤ _ := by
        have he : 2 * (H : ℝ) / M + 1 =
            8 * (D : ℝ) * ((H : ℝ) * (1 / (4 * (D : ℝ) * M))) + 1 := by
          field_simp <;> ring
        have hCost : 2 * (H : ℝ) / M + 1 ≤
            (8 * (D : ℝ) + 1) * ((H : ℝ) * (1 / (4 * (D : ℝ) * M)) + 1) := by
          rw [he]
          nlinarith [show 0 ≤ (H : ℝ) * (1 / (4 * (D : ℝ) * M)) by positivity]
        refine (mul_le_mul_of_nonneg_right hCost (show 0 ≤ 4 * (D : ℝ) + 1 by positivity)).trans_eq ?_
        ring
  · simp only [hi, ite_false, mul_zero, zero_add]
    have hZero (x : Cube dim) : count x = 0 :=
      hNone x (fun j s hs => hi ⟨(j, choose x, s), hs⟩)
    simp only [hZero, Nat.cast_zero, sum_const_zero]
    positivity

end Lax902677Proofs.Compact

end

/-! ## Palette Catalogue Quota -/

section

/-! Cycle the representatives and digit groups across a cube sized to the actual rounding bounds. -/

namespace Lax902677Proofs.Compact

open Finset CubeTransfers TradeWalk Filter

noncomputable def paletteCatalogueFactor (D : ℕ) : ℝ :=
  (10 + 24 * (D : ℝ)) * ((4 * (D : ℝ) + 1) * (8 * (D : ℝ) + 1))

theorem paletteCatalogueFactor_nonneg (D : ℕ) : 0 ≤ paletteCatalogueFactor D := by
  unfold paletteCatalogueFactor
  positivity

theorem eventually_palette_catalogue_factor :
    ∀ᶠ n : ℕ in atTop, ∀ H ≤ n, paletteCatalogueFactor paletteDimension *
      (paletteRadix n : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ scale n ^ 2 / 64 :=
  eventually_palette_catalogue_cost _ (paletteCatalogueFactor_nonneg _)

private theorem catalogue_coefficient_le (r D H : ℕ) :
    (((6 + 8 * D + (4 + 16 * D) * (Nat.log 2 H + 1)) * r : ℕ) : ℝ) *
      ((4 * (D : ℝ) + 1) * (8 * (D : ℝ) + 1)) ≤
    paletteCatalogueFactor D * r * ((Nat.log 2 H : ℝ) + 2) := by
  let L : ℝ := Nat.log 2 H
  let d : ℝ := D
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h : 6 + 8 * d + (4 + 16 * d) * (L + 1) ≤ (10 + 24 * d) * (L + 2) := by
    nlinarith [mul_nonneg hd hL]
  unfold paletteCatalogueFactor
  push_cast
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r))
    (by positivity : 0 ≤ (4 * d + 1) * (8 * d + 1))).trans_eq (by dsimp only [d,L]; ring)

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n r D M : ℕ}
variable [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]

theorem exists_budgeted_palette_words (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hr : 0 < r)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j,k,1)) - shift (slot (j,k,0))) + (shift (slot (j,k,3)) - shift (slot (j,k,2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    {w : ℝ} (hw : 2 ≤ w) (q : I → ℕ) (hQ : ∀ i, w ^ 64 ≤ (q i : ℝ))
    (hSum : ∑ i, q i ≤ n)
    (hPath : ∀ i, (n : ℝ) * (palettePathTypeLaw slot).weight i / (16 * w) ≤ q i)
    (hCost : ∀ H ≤ n, paletteCatalogueFactor D * (r : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ w ^ 2 / 64) :
    ∃ (dim : ℕ) (mark : Cube dim → Option I) (fallback : I)
      (representative : Cube dim → I) (choose : Cube dim → Fin M),
      (∀ i, (univ.filter fun x => mark x = some i).card = ⌊(q i : ℝ) / w ^ 24⌋₊) ∧
      ∀ i, ((∑ tok : PaletteTradeToken r D mark, wordOccurrences
        (paletteTokenWord shift mark fallback representative (paletteReserveDigitGroups shift slot hStep choose) tok)
          i : ℕ) : ℝ) ≤ (q i : ℝ) / w ^ 21 := by
  classical
  have hw₀ : 0 < w := by linarith
  have hw₁ : 1 ≤ w := by linarith
  let demand (i : I) := ⌊(q i : ℝ) / w ^ 24⌋₊
  let H := ∑ i, demand i
  let dim : ℕ := Nat.log 2 H + 1
  obtain ⟨fallback⟩ := (inferInstance : Nonempty I)
  have hH : 0 < ∑ i, demand i := by
    refine lt_of_lt_of_le (show 0 < demand fallback from ?_)
      (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ fallback))
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (pow_pos hw₀ _), one_mul]
    exact (pow_le_pow_right₀ hw₁ (by decide : 24 ≤ 64)).trans (hQ _)
  have hMass : (H : ℝ) ≤ (n : ℝ) / w ^ 24 := by
    rw [show H = ∑ i, demand i from rfl, Nat.cast_sum]
    exact total_reserved_discrepancies_le q hw₀ (by exact_mod_cast hSum)
  have hHn : H ≤ n := by
    exact_mod_cast hMass.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hw₁))
  obtain ⟨mark, hCube, hMark⟩ := exists_palette_marking demand hH
  have hM : 0 < M := by simpa using Fintype.card_pos (α := Fin M)
  obtain ⟨choose,hChoose⟩ := @exists_cyclic_group_assignment (Cube dim) (cubeFintype dim) M hM
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin D))
  let representative (x : Cube dim) := slot (j₀, choose x, 0)
  let group := paletteReserveDigitGroups shift slot hStep choose
  refine ⟨dim, mark, fallback, representative, choose, hMark, fun i => ?_⟩
  have hμ := (palettePathTypeLaw slot).nonnegative i
  have hCost₀ := paletteCatalogueFactor_nonneg D
  refine palette_catalogue_within_quota hw hμ (Nat.cast_nonneg H) hMass (hPath i) (hQ i)
    (by positivity) (hCost H hHn) ?_
  let a := (6 + 8 * D + (4 + 16 * D) * dim) * r
  have hRaw := palette_catalogue_load_le shift hr mark fallback representative group i
  dsimp only at hRaw
  rw [hMark] at hRaw
  refine (Nat.cast_le.mpr hRaw : (_ : ℝ) ≤ _).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (q i : ℝ) / w ^ 24)) (by norm_num)) ?_
  have hGroup := palette_reserve_group_load_le shift slot hStep j₀ choose (H := H) hCube hChoose i
  refine (mul_le_mul_of_nonneg_left hGroup (Nat.cast_nonneg a)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (catalogue_coefficient_le r D H) (by positivity)

end Lax902677Proofs.Compact

end

/-! ## Palette Token Cycles -/

section

/-! Factor each signed catalogue word into cycles, with one switch decision per token. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades TradeWalk WalkCycles CubeTransfers

variable {I : Type*} [Fintype I] [DecidableEq I] {n r D dim : ℕ} [NeZero n]

theorem exists_palette_token_cycles (hr : 2 ≤ r) (hBase : n < r ^ D)
    (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n))) :
    let Token := PaletteTradeToken r D mark
    ∃ cycle : Token → List (List (Edge I (ZMod n))),
      (∀ t, (cycle t).flatten.Perm (realisedWord shift (paletteTokenWord shift mark fallback representative group t) (.inl 0))) ∧
      (∀ t c, c ∈ cycle t → c ≠ [] ∧ (c.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target c root root) ∧ MatchingTrade c ∧ ∀ e ∈ c, e.valid shift) ∧
      ∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, (d i : ZMod n) * shift i) = 0 →
        (∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ)) →
        ∃ selected : Finset Token, ∀ i,
          (∑ t ∈ selected, ((cycle t).map fun c =>
            (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i).sum) = d i := by
  classical
  intro Token
  let word := paletteTokenWord shift mark fallback representative group
  have hCycle (t : Token) := closed_palette_word_cycles shift (word t) 0
    (paletteTokenWord_closed shift hBase mark fallback representative group t)
  choose cycle hPerm hValid hCount using hCycle
  refine ⟨cycle, hPerm, hValid, fun d hTotal hDisp hCap => ?_⟩
  obtain ⟨selected, hSelected⟩ :=
    exists_palette_token_selection hr hBase shift mark fallback representative group d hTotal hDisp hCap
  refine ⟨selected, fun i => ?_⟩
  simp_rw [hCount]
  exact hSelected i

theorem selected_token_cycle_sum {Token : Type*} [Fintype Token] [DecidableEq Token]
    (cycles : Token → List (List (Edge I (ZMod n)))) (chosen : Finset Token) (i : I) :
    let C := Σ t, Fin (cycles t).length
    (∑ p : C, if p.1 ∈ chosen then
      (entryCount (tradeEntries true ((cycles p.1).get p.2)) i : ℤ) -
        entryCount (tradeEntries false ((cycles p.1).get p.2)) i else 0) =
      ∑ t ∈ chosen, ((cycles t).map fun c =>
        (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i).sum := by
  classical
  intro C
  let eval (c : List (Edge I (ZMod n))) : ℤ :=
    (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i
  rw [Fintype.sum_sigma]
  have hList (l : List (List (Edge I (ZMod n)))) : (∑ j : Fin l.length, eval (l.get j)) = (l.map eval).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (eval ∘ l.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  change (∑ t, ∑ j : Fin (cycles t).length, if t ∈ chosen then eval ((cycles t).get j) else 0) =
    ∑ t ∈ chosen, ((cycles t).map eval).sum
  have hEach (t : Token) : (∑ j : Fin (cycles t).length, if t ∈ chosen then eval ((cycles t).get j) else 0) =
      if t ∈ chosen then ((cycles t).map eval).sum else 0 := by
    by_cases ht : t ∈ chosen
    · simpa only [ht, ite_true] using hList (cycles t)
    · simp [ht]
  simp_rw [hEach, ← sum_filter, filter_mem_eq_inter, univ_inter]

end Lax902677Proofs.Compact

end

/-! ## Palette Cycle Load -/

section

/-! Splitting and independently translating a word preserves its total load. -/

namespace Lax902677Proofs.Compact

open CycleTrades TradePlacement

variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

private theorem cycleListLoad (cycles : List (List (Edge I G))) (i : I) :
    (cycles.map (fun c => entryCount (tradeEntries true c) i + entryCount (tradeEntries false c) i)).sum =
      (cycles.flatten.filterMap Edge.positiveType).count i + (cycles.flatten.filterMap Edge.negativeType).count i := by
  induction cycles with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, entryCount_tradeEntries_true, entryCount_tradeEntries_false,
      List.flatten_cons, List.filterMap_append, List.count_append] at ih ⊢
    rw [ih]
    omega

theorem closed_word_cycle_load (shift : I → G) (word : List (I × I)) (x : G)
    (cycles : List (List (Edge I G))) (hPerm : cycles.flatten.Perm (realisedWord shift word (.inl x)))
    (i : I) :
    (cycles.map (fun c => entryCount (tradeEntries true c) i + entryCount (tradeEntries false c) i)).sum =
      wordOccurrences word i := by
  rw [cycleListLoad, (hPerm.filterMap _).count_eq, (hPerm.filterMap _).count_eq,
    (realisedWord_signed_types shift word x).1, (realisedWord_signed_types shift word x).2]
  rfl

theorem closed_word_first_matching_load_le (shift : I → G) (word : List (I × I)) (x : G)
    (cycles : List (List (Edge I G))) (hPerm : cycles.flatten.Perm (realisedWord shift word (.inl x))) (i : I) :
    (cycles.map (fun c => entryCount (tradeEntries false c) i)).sum ≤ wordOccurrences word i := by
  rw [← closed_word_cycle_load shift word x cycles hPerm i]
  clear hPerm
  induction cycles with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.le_add_left _ _) ih

end Lax902677Proofs.Compact

end

/-! ## Palette Catalogue Inventory -/

section

/-! Enumerate the reserve cycles, keeping the common switch decision of each token. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles TradePlacement

variable {I Token G : Type*} [DecidableEq I] [Fintype Token] [DecidableEq Token]
variable [AddCommGroup G] [DecidableEq G] {N : ℕ}

private theorem finRange_map_sum {B : Type*} [AddCommMonoid B] (f : Fin N → B) :
    ((List.finRange N).map f).sum = ∑ j, f j := by
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  rfl

private theorem list_get_sum {A B : Type*} [AddCommMonoid B] (xs : List A) (f : A → B) :
    (∑ j : Fin xs.length, f (xs.get j)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ xs.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem catalogue_translated_switch (shift : I → G)
    (cycles : Token → List (List (Edge I G)))
    (index : Fin N ≃ (Σ t : Token, Fin (cycles t).length))
    (hCycle : ∀ t c, c ∈ cycles t → (c.map Edge.source).Nodup ∧
      (∃ root, Traces Edge.source Edge.target c root root) ∧ ∀ e ∈ c, e.valid shift)
    (history : Fin N → G) (selected : Finset Token) (i : I) :
    let placed (j : Fin N) := ((cycles (index j).1).get (index j).2).map (edgeTranslation (history j))
    ((List.finRange N).map (fun j => if (index j).1 ∈ selected then
      (entryCount (tradeEntries true (placed j)) i : ℤ) - entryCount (tradeEntries false (placed j)) i
      else 0)).sum =
    ∑ t ∈ selected, ((cycles t).map (fun c =>
      (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i)).sum := by
  classical
  intro placed
  rw [finRange_map_sum]
  have hCounts (j : Fin N) :=
    hCycle (index j).1 ((cycles (index j).1).get (index j).2) (List.get_mem _ _)
  have hCongr (j : Fin N) :
      (if (index j).1 ∈ selected then
        (entryCount (tradeEntries true (placed j)) i : ℤ) - entryCount (tradeEntries false (placed j)) i
        else 0) =
      if (index j).1 ∈ selected then
        (entryCount (tradeEntries true ((cycles (index j).1).get (index j).2)) i : ℤ) -
          entryCount (tradeEntries false ((cycles (index j).1).get (index j).2)) i else 0 := by
    obtain ⟨hDistinct, ⟨root, hTrace⟩, hValid⟩ := hCounts j
    have hp := (translated_cycle_keeps_type_counts (history j) shift _ i root hTrace hDistinct hValid).2.2
    simp only [placed, hp.1, hp.2]
  simp_rw [hCongr]
  let changeOn (c : List (Edge I G)) : ℤ :=
    (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i
  let evaluate (c : Σ t : Token, Fin (cycles t).length) : ℤ :=
    if c.1 ∈ selected then changeOn ((cycles c.1).get c.2) else 0
  change (∑ j, evaluate (index j)) = ∑ t ∈ selected, ((cycles t).map changeOn).sum
  rw [Fintype.sum_equiv index _ evaluate (fun _ => rfl), Fintype.sum_sigma]
  have hEvery (t : Token) :
      (∑ j : Fin (cycles t).length, evaluate ⟨t, j⟩) =
        if t ∈ selected then ((cycles t).map changeOn).sum else 0 := by
    by_cases ht : t ∈ selected
    · simpa only [evaluate, ht, ite_true] using list_get_sum (cycles t) changeOn
    · simp [evaluate, ht]
  simp_rw [hEvery, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem catalogue_translated_type_load_le (shift : I → G)
    (word : Token → List (I × I)) (cycles : Token → List (List (Edge I G)))
    (index : Fin N ≃ (Σ t : Token, Fin (cycles t).length))
    (hPerm : ∀ t, (cycles t).flatten.Perm (realisedWord shift (word t) (.inl 0)))
    (hCycle : ∀ t c, c ∈ cycles t → (c.map Edge.source).Nodup ∧
      (∃ root, Traces Edge.source Edge.target c root root) ∧ ∀ e ∈ c, e.valid shift)
    (history : Fin N → G) (i : I) :
    let placed (j : Fin N) := ((cycles (index j).1).get (index j).2).map (edgeTranslation (history j))
    entryCount (paletteSwitch [] (List.finRange N) placed (fun _ => false)) i ≤
      ∑ t, wordOccurrences (word t) i := by
  classical
  intro placed
  have hAppend (a b : List (PaletteEntry I G)) : entryCount (a ++ b) i = entryCount a i + entryCount b i := by
    simp only [entryCount, List.map_append, List.count_append]
  have hList (l : List (Fin N)) :
      entryCount (l.flatMap (fun j => tradeEntries false (placed j))) i =
        (l.map fun j => entryCount (tradeEntries false (placed j)) i).sum := by
    induction l with
    | nil => rfl
    | cons j js ih => simp only [List.flatMap_cons, hAppend, ih, List.map_cons, List.sum_cons]
  change entryCount ((List.finRange N).flatMap (fun j => tradeEntries false (placed j))) i ≤ _
  rw [hList, finRange_map_sum]
  have hKeep (j : Fin N) :
      entryCount (tradeEntries false (placed j)) i =
        entryCount (tradeEntries false ((cycles (index j).1).get (index j).2)) i := by
    obtain ⟨hDistinct, ⟨root, hTrace⟩, hValid⟩ :=
      hCycle (index j).1 ((cycles (index j).1).get (index j).2) (List.get_mem _ _)
    exact (translated_cycle_keeps_type_counts (history j) shift _ i root hTrace hDistinct hValid).2.2.2
  simp_rw [hKeep]
  let load (c : List (Edge I G)) := entryCount (tradeEntries false c) i
  let evaluate (c : Σ t : Token, Fin (cycles t).length) := load ((cycles c.1).get c.2)
  change (∑ j, evaluate (index j)) ≤ _
  rw [Fintype.sum_equiv index _ evaluate (fun _ => rfl), Fintype.sum_sigma]
  apply sum_le_sum
  intro t _
  change (∑ j : Fin (cycles t).length, load ((cycles t).get j)) ≤ _
  rw [list_get_sum]
  exact closed_word_first_matching_load_le shift (word t) 0 (cycles t) (hPerm t) i

end Lax902677Proofs.Compact

end

/-! ## Palette Reserve Accounting -/

section

/-! Translate the reserve on both sides, accounting for the exact number of deleted sites. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades TradePlacement

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] {N : ℕ}

def reserveCycleShapes (cycles : Fin N → List (Edge I G)) (k : ℕ) (side : Bool) : Finset G :=
  if h : k < N then cycleReserveShape (cycles ⟨k,h⟩) side else ∅

def placedPaletteCycles (cycles : Fin N → List (Edge I G)) (history : Fin N → G)
    (j : Fin N) : List (Edge I G) :=
  (cycles j).map (edgeTranslation (history j))

def placedPaletteEntries (cycles : Fin N → List (Edge I G)) (history : Fin N → G) :
    List (PaletteEntry I G) :=
  paletteSwitch [] (List.finRange N) (placedPaletteCycles cycles history) (fun _ => false)

theorem reserveCycleShapes_at (cycles : Fin N → List (Edge I G)) (j : Fin N) :
    reserveCycleShapes cycles j.val = cycleReserveShape (cycles j) := by
  funext side
  simp only [reserveCycleShapes, dif_pos j.isLt]

theorem reserveCycleShapes_card (cycles : Fin N → List (Edge I G)) (history : Fin N → G)
    (hTrade : ∀ j, MatchingTrade (placedPaletteCycles cycles history j)) (side : Bool) :
    (∑ i ∈ range N, (reserveCycleShapes cycles i side).card) =
      (placedPaletteEntries cycles history).length := by
  classical
  let placed := placedPaletteCycles cycles history
  have hCount (j : Fin N) : (reserveCycleShapes cycles j.val side).card =
      (tradeEntries false (placed j)).length := by
    rw [reserveCycleShapes_at, ← card_translated _ (history j), ← cycleReserveShape_translate]
    have hN : ((tradeEntries false (placed j)).map (paletteEntrySite side)).Nodup := by
      cases side
      · change ((tradeEntries false (placed j)).map PaletteEntry.row).Nodup
        simpa only [rows_tradeEntries, Bool.false_eq_true, ite_false] using (hTrade j).negativeRows_nodup
      · change ((tradeEntries false (placed j)).map PaletteEntry.colour).Nodup
        simpa only [colours_tradeEntries, Bool.false_eq_true, ite_false] using (hTrade j).negativeColumns_nodup
    exact (List.toFinset_card_of_nodup hN).trans (List.length_map _)
  change _ = ((List.finRange N).flatMap (fun j => tradeEntries false (placed j))).length
  rw [List.length_flatMap, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun j _ => hCount j)

theorem reserveCycleShapes_sites (cycles : Fin N → List (Edge I G)) (history : Fin N → G)
    (initial : Bool → Finset G) (side : Bool) :
    ((placedPaletteEntries cycles history).map (paletteEntrySite side)).toFinset ⊆
      reserveSites initial (reserveCycleShapes cycles) N history side := by
  intro x hx
  change x ∈ (((List.finRange N).flatMap (fun j => tradeEntries false
    (placedPaletteCycles cycles history j))).map (paletteEntrySite side)).toFinset at hx
  rw [List.map_flatMap, List.mem_toFinset, List.mem_flatMap] at hx
  obtain ⟨j,_,hj⟩ := hx
  apply translated_subset_reserveSites initial (reserveCycleShapes cycles) history side j
  rw [reserveCycleShapes_at, ← cycleReserveShape_translate]
  exact List.mem_toFinset.mpr hj

theorem reserveCycleShapes_size_le (cycles : Fin N → List (Edge I G)) {L : ℕ}
    (hL : ∀ j, (cycles j).length ≤ L) (k : ℕ) (side : Bool) :
    (reserveCycleShapes cycles k side).card ≤ L := by
  by_cases h : k < N
  · let j : Fin N := ⟨k,h⟩
    rw [show k = j.val from rfl, reserveCycleShapes_at, cycleReserveShape]
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact (List.length_filterMap_le negativeEntry (cycles j)).trans (hL j)
  · simp [reserveCycleShapes,h]

theorem palette_reserve_length_le [Fintype I] [DecidableEq I] (entries : List (PaletteEntry I G))
    (q : I → ℕ) {n : ℕ} {w : ℝ} (hw : 0 < w) (hSum : ∑ i, q i ≤ n)
    (ht : ∀ i, (entryCount entries i : ℝ) ≤ (q i : ℝ) / w ^ 21) :
    (entries.length : ℝ) ≤ (n : ℝ) / w ^ 21 := by
  rw [← sum_palette_entry_counts, Nat.cast_sum]
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hSum) (by positivity)

theorem palette_reserve_space {n b t r L : ℕ} {w : ℝ} (hw : 3 ≤ w)
    (hB : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36)
    (hT : (t : ℝ) ≤ (n : ℝ) / w ^ 21) (hR : (r : ℝ) ≤ 2 * w) (hLarge : 8 * (L : ℝ) ≤ w) :
    ((b + t : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 20 ∧ 2 * (Fintype.card Bool * (L * r * (b + t))) ≤ n := by
  have hM : ((b + t : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 20 := by
    rw [Nat.cast_add]
    exact palette_total_deleted_le hw (Nat.cast_nonneg n) hB hT
  have hSpace := palette_trade_translation_budget (by linarith : 1 ≤ w) (Nat.cast_nonneg n)
    (Nat.cast_nonneg (b+t)) (Nat.cast_nonneg L) (Nat.cast_nonneg (L*r)) hR
    (Nat.cast_mul L r).le hM hLarge
  have h : 4 * (L * r) * (b + t) ≤ n := by exact_mod_cast hSpace
  refine ⟨hM, ?_⟩
  rw [Fintype.card_bool]
  exact le_trans (le_of_eq (by ring)) h

end Lax902677Proofs.Compact

end

/-! ## Palette Reserve List -/

section

/-! A catalogue before random translation. Each component has a bounded segment cover,
and each legal placement can implement every allowed correction. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles TradePlacement

variable {I : Type*} [Fintype I] [DecidableEq I] {n r D : ℕ} [NeZero n]

def PaletteSafeIncrement (n D r : ℕ) (h : ZMod n) : Prop :=
  ∀ j : Fin D, ∀ a b : ZMod n,
    (shiftSegment r a h ∩ shiftSegment r b ((r ^ j.val : ℕ) : ZMod n)).card ≤ 1

theorem PaletteSafeIncrement.neg {h : ZMod n} (hh : PaletteSafeIncrement n D r h) :
    PaletteSafeIncrement n D r (-h) := by
  intro j a b
  rw [shiftSegment_neg]
  exact hh j _ b

theorem palette_safe_zero : PaletteSafeIncrement n D r 0 := by
  intro j a b
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨k,_,hk⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨l,_,hl⟩ := mem_image.mp (mem_inter.mp hy).1
  rw [← hk, ← hl, smul_zero, smul_zero]

structure PaletteReserveList (shift : I → ZMod n) (q : I → ℕ) (D r : ℕ) (w : ℝ) where
  size : ℕ
  cycles : Fin size → List (Edge I (ZMod n))
  simple : ∀ j, ((cycles j).map Edge.source).Nodup
  closed : ∀ j, ∃ root, Traces Edge.source Edge.target (cycles j) root root
  valid : ∀ j e, e ∈ cycles j → e.valid shift
  length : ∀ j, (cycles j).length ≤ (8 * D + 12) * r
  cover : ∀ j side, ∃ parts : List (ZMod n × ZMod n), parts.length ≤ 8 * D + 8 ∧
    (∀ p ∈ parts, PaletteSafeIncrement n D r p.2) ∧
    ∀ s ∈ cycleReserveShape (cycles j) side, ∃ p ∈ parts, s ∈ shiftSegment r p.1 p.2
  quota : ∀ history i, (entryCount (placedPaletteEntries cycles history) i : ℝ) ≤ (q i : ℝ) / w ^ 21
  correct : ∀ history : Fin size → ZMod n, ∀ d : I → ℤ, (∑ i, d i) = 0 →
    (∑ i, d i • shift i) = 0 → (∀ i, |d i| ≤ (⌊(q i : ℝ) / w ^ 24⌋₊ : ℤ)) →
    ∃ select : Fin size → Bool, ∀ i, d i = ((List.finRange size).map fun j => if select j then
        (entryCount (tradeEntries true (placedPaletteCycles cycles history j)) i : ℤ) -
          entryCount (tradeEntries false (placedPaletteCycles cycles history j)) i
        else 0).sum

namespace PaletteReserveList

variable {shift : I → ZMod n} {q : I → ℕ} {w : ℝ} (R : PaletteReserveList shift q D r w)

theorem placed_trade (history : Fin R.size → ZMod n) (j : Fin R.size) :
    MatchingTrade (placedPaletteCycles R.cycles history j) ∧
      ∀ e ∈ placedPaletteCycles R.cycles history j, e.valid shift := by
  obtain ⟨root,hTr⟩ := R.closed j
  have h := translated_cycle_trade (history j) shift _ root hTr (R.simple j) (R.valid j)
  exact ⟨h.1,h.2.1⟩

theorem placed_inventory (initial : Bool → Finset (ZMod n)) (history : Fin R.size → ZMod n)
    (hLegal : legalReserveHistory initial (reserveCycleShapes R.cycles) R.size history) (side : Bool) :
    let entries := placedPaletteEntries R.cycles history
    (entries.map (paletteEntrySite side)).Nodup ∧
      Disjoint (initial side) (entries.map (paletteEntrySite side)).toFinset := by
  have h := placed_cycle_inventory_nodup R.cycles initial side (reserveCycleShapes R.cycles)
    (reserveCycleShapes_at R.cycles) history hLegal shift R.simple R.closed R.valid
  exact ⟨h.1,h.2.symm⟩

theorem shapes_cover (k : ℕ) (side : Bool) :
    ∃ parts : List (ZMod n × ZMod n), parts.length ≤ 8 * D + 8 ∧
      (∀ p ∈ parts, PaletteSafeIncrement n D r p.2) ∧
      ∀ s ∈ reserveCycleShapes R.cycles k side, ∃ p ∈ parts, s ∈ shiftSegment r p.1 p.2 := by
  by_cases hk : k < R.size
  · simpa only [reserveCycleShapes, dif_pos hk] using R.cover ⟨k,hk⟩ side
  · exact ⟨[],by simp,by simp,by simp [reserveCycleShapes,hk]⟩

theorem placement_budget (initial : Bool → Finset (ZMod n)) {b : ℕ}
    (hInitial : ∀ j, (initial j).card ≤ b) (hw : 3 ≤ w)
    (hB : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36) (hR : (r : ℝ) ≤ 2 * w)
    (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w) (hSum : ∑ i, q i ≤ n) :
    let shape := reserveCycleShapes R.cycles
    ∀ k < R.size, 2 * (∑ j, (shape k j).card *
      ((initial j).card + ∑ i ∈ range k, (shape i j).card)) ≤ Fintype.card (ZMod n) := by
  intro shape
  let t := (placedPaletteEntries R.cycles 0).length
  have hT : (t : ℝ) ≤ (n : ℝ) / w ^ 21 :=
    palette_reserve_length_le _ q (by linarith) hSum (R.quota 0)
  have hSpace := (palette_reserve_space hw hB hT hR (L := 8*D+12) (by push_cast; exact hLarge)).2
  apply uniform_reserve_budget initial shape hInitial
    (fun k _ side => reserveCycleShapes_size_le R.cycles R.length k side) (m := t)
  · exact fun side => (reserveCycleShapes_card R.cycles 0 (fun j => (R.placed_trade 0 j).1) side).le
  · rw [ZMod.card]
    exact hSpace

end PaletteReserveList

end Lax902677Proofs.Compact

end

/-! ## Palette Build Catalogue -/

section

/-! Build the finite reserve of simple cycles for all bounded discrepancies at once. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles CubeTransfers TradePlacement

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n r D M : ℕ}
variable [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]

set_option maxHeartbeats 1200000 in
theorem exists_palette_reserve_list (shift : I → ZMod n) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hr : 2 ≤ r) (hBase : n < r ^ D)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j,k,1)) - shift (slot (j,k,0))) + (shift (slot (j,k,3)) - shift (slot (j,k,2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (hSafe : ∀ (j : Fin D) (k : Fin M),
      PaletteSafeIncrement n D r (shift (slot (j,k,1)) - shift (slot (j,k,0))) ∧
      PaletteSafeIncrement n D r (shift (slot (j,k,3)) - shift (slot (j,k,2))))
    {w : ℝ} (hw : 2 ≤ w) (q : I → ℕ) (hQ : ∀ i, w ^ 64 ≤ (q i : ℝ))
    (hSum : ∑ i, q i ≤ n)
    (hPath : ∀ i, (n : ℝ) * (palettePathTypeLaw slot).weight i / (16 * w) ≤ q i)
    (hCost : ∀ H ≤ n, paletteCatalogueFactor D * (r : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ w ^ 2 / 64) :
    Nonempty (PaletteReserveList shift q D r w) := by
  classical
  have hr₀ : 0 < r := by omega
  obtain ⟨dim,mark,fallback,rep,choose,hMark,hLoad⟩ :=
    exists_budgeted_palette_words shift slot hr₀ hStep hw q hQ hSum hPath hCost
  let groups := paletteReserveDigitGroups shift slot hStep choose
  let Token := PaletteTradeToken r D mark
  let word := paletteTokenWord shift mark fallback rep groups
  obtain ⟨cycles,hPerm,hCycle,hCorrect⟩ :=
    exists_palette_token_cycles hr hBase shift mark fallback rep groups
  let Index := Σ t : Token, Fin (cycles t).length
  let N := Fintype.card Index
  let index : Fin N ≃ Index := (Fintype.equivFin Index).symm
  let raw (j : Fin N) := (cycles (index j).1).get (index j).2
  have hMember (j : Fin N) : raw j ∈ cycles (index j).1 := List.get_mem _ _
  have hAll (t : Token) (c) (hc : c ∈ cycles t) :
      (c.map Edge.source).Nodup ∧ (∃ root, Traces Edge.source Edge.target c root root) ∧
      ∀ e ∈ c, e.valid shift := by
    obtain ⟨_,hs,ht,_,hv⟩ := hCycle t c hc
    exact ⟨hs,ht,hv⟩
  have hRaw (j : Fin N) := hAll (index j).1 _ (hMember j)
  refine ⟨⟨N,raw,fun j => (hRaw j).1,fun j => (hRaw j).2.1,fun j => (hRaw j).2.2,
    ?_,?_,?_,?_⟩⟩
  · intro j
    let tok := (index j).1
    have hWord : (word tok).length ≤ (4 * D + 6) * r :=
      signedPaletteRelationWord_length_le shift hr₀ (fun x => (mark x).getD fallback) rep groups tok.1 tok.2.2
    calc
      _ ≤ (cycles tok).flatten.length := (List.sublist_flatten_of_mem (hMember j)).length_le
      _ = (realisedWord shift (word tok) (.inl 0)).length := (hPerm tok).length_eq
      _ = 2 * (word tok).length := realisedWord_length ..
      _ ≤ 2 * ((4 * D + 6) * r) := Nat.mul_le_mul_left 2 hWord
      _ = _ := by ring
  · intro j side
    let tok := (index j).1
    have hSub (e) (he : e ∈ raw j) : e ∈ realisedWord shift (word tok) (.inl 0) :=
      (hPerm tok).mem_iff.mp (List.mem_flatten.mpr ⟨raw j,hMember j,he⟩)
    obtain ⟨parts,hLen,hGood,hCover⟩ := cycleReserveShape_segments shift hr₀
      (fun x => (mark x).getD fallback) rep groups (PaletteSafeIncrement n D r)
      (fun _ hh => hh.neg) (fun x k => hSafe k (choose x)) tok.1 tok.2.2 side (raw j) hSub
    refine ⟨parts,hLen,fun p hp => ?_,hCover⟩
    rcases hGood p hp with hz | h
    · rw [hz]
      exact palette_safe_zero
    · exact h
  · intro history i
    have h := catalogue_translated_type_load_le shift word cycles index hPerm hAll history i
    exact (Nat.cast_le.mpr h).trans (hLoad i)
  · intro history d hTotal hDisp hCap
    have hD : (∑ i, (d i : ZMod n) * shift i) = 0 := by
      simpa only [zsmul_eq_mul] using hDisp
    obtain ⟨selected,hSel⟩ := hCorrect d hTotal hD (fun i => by rw [hMark]; exact hCap i)
    refine ⟨fun j => decide ((index j).1 ∈ selected),fun i => ?_⟩
    have h := catalogue_translated_switch shift cycles index hAll history selected i
    simpa only [decide_eq_true_eq, placedPaletteCycles, raw] using ((h.trans (hSel i)).symm)

end Lax902677Proofs.Compact

end
