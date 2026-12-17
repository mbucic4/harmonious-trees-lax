import Lax902677Proofs.Core.PaletteColourBalance
import Lax902677Proofs.Core.PaletteGroupModel
import Lax902677Proofs.Core.PaletteLeafTail
import Lax902677Proofs.Core.PaletteMatchAssembly
import Lax902677Proofs.Core.PaletteRawLoad
import Lax902677Proofs.Core.PaletteRepeatSurvival
import Lax902677Proofs.Core.PaletteRoundAndSwitch
import Lax902677Proofs.Core.PaletteScales
import Lax902677Proofs.Core.PaletteTradeLoad
import Lax902677Proofs.Core.PaletteWeightsFromPaths

/-! ## Palette Total Load -/

section

/-! Sum matching-cell loads over all cells of one type. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades TradeWalk

variable {I G : Type*} [DecidableEq I] [DecidableEq G] [Fintype G]

theorem sum_pathLoad_by_type (word : List (Edge I G)) (i : I) :
    (∑ x : G, pathLoad word i x) = ((word.map traversalType).count i : ℝ) := by
  classical
  induction word with
  | nil => simp [pathLoad]
  | cons e rest ih =>
    have hOne : (∑ x : G, |edgeContribution i x e|) = if traversalType e = i then 1 else 0 := by
      cases e with
      | positive j y z | negative j y z =>
        by_cases h : j = i <;> simp [edgeContribution, traversalType, h, apply_ite (abs : ℝ → ℝ)]
    simp only [List.map_cons, List.count_cons, beq_iff_eq, pathLoad, List.sum_cons, sum_add_distrib] at ih ⊢
    rw [hOne, ih]
    by_cases he : traversalType e = i <;> simp [he, add_comm]

variable [AddCommGroup G]

private theorem typeCount_append (left right : List (Edge I G)) (i : I) :
    ((left ++ right).map traversalType).count i =
      (left.map traversalType).count i + (right.map traversalType).count i := by
  rw [List.map_append, List.count_append]

theorem realisedWord_type_count (shift : I → G) (word : List (I × I)) (start : Sum G G) (i : I) :
    ((realisedWord shift word start).map traversalType).count i = wordOccurrences word i := by
  induction word generalizing start with
  | nil => cases start <;> rfl
  | cons p rest ih =>
    have hPair : (realisedWord shift [p] start).map traversalType = [p.1, p.2] := by
      cases start <;> rfl
    have hWord : p :: rest = [p] ++ rest := rfl
    rw [hWord, realisedWord_append, typeCount_append, hPair, ih, wordOccurrences_append]
    simp [wordOccurrences, List.count_cons, add_comm]

theorem total_realisedWord_load (shift : I → G) (word : List (I × I)) (start : Sum G G) (i : I) :
    (∑ x : G, pathLoad (realisedWord shift word start) i x) = (wordOccurrences word i : ℝ) := by
  rw [sum_pathLoad_by_type, realisedWord_type_count]

end Lax902677Proofs.Compact

end

/-! ## Palette Draw Count -/

section

/-! The total traversal count for one type is independent of the start site. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades DenseExact TradeWalk

variable {n : ℕ} [NeZero n] {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem paletteDraw_total_load_le (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start : ZMod n) (i : I) :
    let count (a : A) := ∑ j : Fin D,
      (((realisedWord shift (choose a j).word (sideVertex forward 0)).map traversalType).count i : ℝ)
    (∑ x, (paletteDrawLaw initial groups).expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)) ≤
      2 * initial.weight i + r * groups.expect count := by
  classical
  intro count
  let draw := paletteDrawLaw (n := n) initial groups
  let occurrence (p : (A × ZMod n) × (I × I)) := (wordOccurrences (paletteDrawWord shift r D choose p) i : ℝ)
  have hTotal : (∑ x, draw.expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)) =
      draw.expect occurrence := by
    unfold FiniteLaw.expect
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← mul_sum, total_realisedWord_load]
  have hEach (p : (A × ZMod n) × (I × I)) : occurrence p ≤
      (if p.2.1 = i then 1 else 0) + (if p.2.2 = i then 1 else 0) + r * count p.1.1 := by
    let gr (j : Fin D) : DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)) := by
      simpa [nsmul_eq_mul] using choose p.1.1 j
    have hWord (j : Fin D) : (gr j).word = (choose p.1.1 j).word := by
      have hCast {d e : ZMod n} {g : DigitPathGroup shift d} {g' : DigitPathGroup shift e}
          (hde : d = e) (h : HEq g g') : g.word = g'.word := by
        subst e
        exact congrArg DigitPathGroup.word (eq_of_heq h)
      apply hCast (by simp [nsmul_eq_mul])
      dsimp only [gr]
      exact (cast_heq _ _).trans (cast_heq _ _)
    have hDigits := digitWord_occurrences_le shift 1 hr p.1.2.val gr i
    have hDigits' : (wordOccurrences (digitWord shift 1 r D p.1.2.val gr) i : ℝ) ≤ r * count p.1.1 := by
      simp_rw [count, realisedWord_type_count, ← hWord]
      exact_mod_cast hDigits
    change (wordOccurrences (p.2 :: digitWord shift 1 r D p.1.2.val gr) i : ℝ) ≤ _
    rw [wordOccurrences_cons]
    push_cast
    split_ifs <;> nlinarith
  have hAtom : initial.expect (fun j => if j = i then 1 else 0) = initial.weight i := by
    simp only [FiniteLaw.expect, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hTotal]
  refine (draw.expect_le hEach).trans_eq ?_
  dsimp only [draw, paletteDrawLaw]
  rw [FiniteLaw.expect_pair]
  have hInitial (q : A × ZMod n) :
      (initial.pair initial).expect (fun p => (if p.1 = i then 1 else 0) +
        (if p.2 = i then 1 else 0) + r * count q.1) = 2 * initial.weight i + r * count q.1 := by
    rw [FiniteLaw.expect_pair]
    have hConst (j : I) :
        initial.expect (fun _ => if j = i then 1 else 0) = (if j = i then 1 else 0) :=
      initial.expect_const (if j = i then 1 else 0)
    simp only [FiniteLaw.expect_add, hConst, FiniteLaw.expect_const, hAtom]
    ring
  simp_rw [hInitial]
  rw [FiniteLaw.expect_pair]
  simp only [FiniteLaw.expect_const, FiniteLaw.expect_add, FiniteLaw.expect_mul_left]

end Lax902677Proofs.Compact

end

/-! ## Palette Deficit Mass -/

section

/-! Deficits supported on the live sites have total mass at most the number of deletions. -/

namespace Lax902677Proofs.Compact

open Finset

variable {n : ℕ} [NeZero n] {I U : Type*} [Fintype I] [Fintype U]

theorem palette_deficit_nonneg (shift : I → ZMod n) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (target : Finset (ZMod n)) (x : ZMod n) :
    0 ≤ shiftAverage shift μ (deletedSiteIndicator target) x := by
  classical
  unfold shiftAverage deletedSiteIndicator
  exact sum_nonneg (fun i _ => mul_nonneg (hμ i) (by split_ifs <;> norm_num))

theorem sum_palette_deficit (shift : I → ZMod n) (μ : I → ℝ)
    (hμ : ∑ i, μ i = 1) (target : Finset (ZMod n)) :
    (∑ x, shiftAverage shift μ (deletedSiteIndicator target) x) =
      ((univ \ target).card : ℝ) := by
  classical
  have hSum (i : I) : (∑ x, deletedSiteIndicator target (x + shift i)) =
      ((univ \ target).card : ℝ) := by
    refine (Fintype.sum_equiv (Equiv.addRight (shift i))
      (fun x => deletedSiteIndicator target (x + shift i)) (deletedSiteIndicator target)
      (fun _ => rfl)).trans ?_
    have h (x : ZMod n) : deletedSiteIndicator target x = if x ∈ univ \ target then 1 else 0 := by
      by_cases hx : x ∈ target <;> simp [deletedSiteIndicator, hx]
    simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  unfold shiftAverage
  rw [sum_comm]
  simp_rw [← mul_sum, hSum]
  rw [← sum_mul, hμ, one_mul]

theorem supported_palette_deficit_mass_le (shift : I → ZMod n) (μ : I → ℝ)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (site : U → ZMod n) (hSite : Function.Injective site) (target : Finset (ZMod n)) :
    (∑ r, shiftAverage shift μ (deletedSiteIndicator target) (site r)) ≤
      ((univ \ target).card : ℝ) := by
  rw [← sum_palette_deficit shift μ hμ target]
  calc
    _ = ∑ x ∈ (univ : Finset U).image site, shiftAverage shift μ (deletedSiteIndicator target) x := by
      rw [sum_image hSite.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => palette_deficit_nonneg shift μ hμ₀ target x)

theorem sum_live_source_weights (site : U → ZMod n) (hSite : Function.Injective site)
    (mass cost : ZMod n → ℝ) :
    (∑ x, (if x ∈ (univ : Finset U).image site then mass x else 0) * cost x) =
      ∑ r, mass (site r) * cost (site r) := by
  classical
  have h (x : ZMod n) : (if x ∈ (univ : Finset U).image site then mass x else 0) * cost x =
      if x ∈ (univ : Finset U).image site then mass x * cost x else 0 := by
    split_ifs <;> simp
  simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_image hSite.injOn]

end Lax902677Proofs.Compact

end

/-! ## Palette Source Load -/

section

/-! Apply the raw path estimates to mass carried by the actual live source sites. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact CycleTrades

variable {n D M : ℕ} [NeZero n] {I U : Type*}
variable [Fintype I] [DecidableEq I] [Fintype U] [Nonempty (Fin D)] [Nonempty (Fin M)]

theorem paletteRaw_live_source_load_le (shift : I → ZMod n) {r : ℕ} (hr : 0 < r)
    (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (place : U → ZMod n) (hPlace : Function.Injective place)
    (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) {H : ℝ} (hH : 0 ≤ H)
    (hSegment : ∀ j : Fin D, ∀ b, ∑ x ∈ shiftSegment r b ((r ^ j.val : ℕ) : ZMod n),
      (if x ∈ (univ : Finset U).image place then mass x else 0) ≤ H) (i : I) (x : ZMod n) :
    let initial := palettePathTypeLaw slot
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    let choose := paletteDigitGroups shift r slot hStep
    let law := paletteDrawLaw initial groups
    (∑ s, mass (place s) * law.expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward (place s))) i x)) ≤
      (2 + 16 * (D : ℝ) ^ 2) * H * initial.weight i := by
  classical
  intro initial groups choose law
  let full (y : ZMod n) := if y ∈ (univ : Finset U).image place then mass y else 0
  let load y p := pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward y)) i x
  have hFull (y : ZMod n) : 0 ≤ full y := by
    dsimp only [full]
    split_ifs <;> first | exact hMass y | rfl
  have he : (∑ s, mass (place s) * law.expect (load (place s))) =
      law.expect (fun p => ∑ y, full y * load y p) := by
    rw [← sum_live_source_weights place hPlace mass (fun y => law.expect (load y))]
    change (∑ y, full y * law.expect (load y)) = _
    simp only [FiniteLaw.expect, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  change (∑ s, mass (place s) * law.expect (load (place s))) ≤ _
  rw [he]
  exact weighted_palette_draw_load_of_groups shift hr slot hStep forward i x full hFull hH hSegment

theorem paletteRaw_unit_segment (r : ℕ) (place : U → ZMod n) (step centre : ZMod n) :
    (∑ x ∈ shiftSegment r centre step, if x ∈ (univ : Finset U).image place then (1 : ℝ) else 0) ≤
      r + 1 := by
  classical
  have h : (∑ x ∈ shiftSegment r centre step, if x ∈ (univ : Finset U).image place then (1 : ℝ) else 0) ≤
      ∑ _x ∈ shiftSegment r centre step, (1 : ℝ) :=
    sum_le_sum (fun x _ => by split_ifs <;> norm_num)
  refine h.trans ?_
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_image_le.trans_eq (card_range (r + 1)) :
    (shiftSegment r centre step).card ≤ r + 1)

end Lax902677Proofs.Compact

end

/-! ## Palette Paths From Incidences -/

section

/-! The actual digit model supplies all three load estimates from the segment incidence bounds. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact CycleTrades

universe u v

variable {n D M : ℕ} [NeZero n] {I : Type u} {U : Type v}
variable [Fintype I] [DecidableEq I] [Fintype U] [Nonempty U] [Nonempty (Fin D)] [Nonempty (Fin M)]

theorem paletteRaw_group_total_load_le (shift : I → ZMod n) {r : ℕ} (hr : 0 < r)
    (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (s : ZMod n) (i : I) :
    let initial := palettePathTypeLaw slot
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    let pick := paletteDigitGroups shift r slot hStep
    (∑ x, (paletteDrawLaw initial groups).expect (fun p =>
      pathLoad (realisedWord shift (paletteDrawWord shift r D pick p) (sideVertex forward s)) i x)) ≤
      (2 + 16 * (D : ℝ) ^ 2) * (r + 1) * initial.weight i := by
  intro initial groups pick
  have h := paletteDraw_total_load_le shift hr initial groups pick forward s i
  dsimp only at h
  refine h.trans ?_
  have hCount := paletteDigitGroups_expected_count_le shift r slot hStep forward i
  dsimp only at hCount
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCount (Nat.cast_nonneg r))).trans ?_
  have hμ := initial.nonnegative i
  have he :
      (2 + 16 * (D : ℝ) ^ 2) * (r + 1) * initial.weight i -
        (2 * initial.weight i + r * (16 * (D : ℝ) ^ 2 * initial.weight i)) =
        2 * r * initial.weight i + 16 * (D : ℝ) ^ 2 * initial.weight i := by ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem exists_palette_paths_of_segment_bounds (shift : I → ZMod n) {r : ℕ}
    (hr : 0 < r) (hBase : n ≤ r ^ D)
    (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (row col : U → ZMod n) (hRow : Function.Injective row) (hCol : Function.Injective col)
    {m : ℕ} (hM : Fintype.card U + m = n)
    {δ w : ℝ} (hδ : 0 ≤ δ)
    (hSmall : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4)
    (hPoint : 4 * (2 + 16 * (D : ℝ) ^ 2) * (δ + ((m : ℝ) / Fintype.card U) * (r + 1)) ≤ 1 / 4)
    (hScale : 8 * (2 + 16 * (D : ℝ) ^ 2) * (r + 1) ≤ w ^ 2) :
    let μ := (palettePathTypeLaw slot).weight
    let rows := (univ : Finset U).image row
    let cols := (univ : Finset U).image col
    let u (s : U) := ∑ i, if row s + shift i ∈ cols then 0 else μ i
    let v (s : U) := ∑ i, if col s - shift i ∈ rows then 0 else μ i
    let L := (2 + 4 * D * (r - 1)) + (2 + 4 * D * (r - 1))
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift μ (deletedSiteIndicator cols) y else 0) ≤ δ) →
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) μ (deletedSiteIndicator rows) y ≤ δ) →
    ∃ (Sample : Sum U U → Type (max u v)) (finite : ∀ z, Fintype (Sample z)),
      let _ := finite
      ∃ P : MarginPathFamily shift row col Sample,
        (∀ z p, (P.path z p).length ≤ L) ∧
        (∀ z p e, e ∈ P.path z p → isLiveEdge rows cols e) ∧
        (∀ x, P.rowMass x = (∑ s, if row s = x then 1 else 0) / (Fintype.card U : ℝ)) ∧
        (∀ i x, (∑ s, P.meanLoad (.inl s) i x) + (∑ s, P.meanLoad (.inr s) i x) ≤ w ^ 2 * μ i) ∧
        (∀ i x, P.weightedLoad u v i x ≤ μ i / 4) ∧
        ∀ i, (∑ x, P.weightedLoad u v i x) ≤ (m : ℝ) * w ^ 2 * μ i := by
  classical
  intro μ rows cols u v L hRows hCols
  let initial := palettePathTypeLaw slot
  let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
  let pick := paletteDigitGroups shift r slot hStep
  let K : ℝ := 2 + 16 * (D : ℝ) ^ 2
  let B (i : I) := K * (r + 1) * μ i
  let C (i : I) := K * δ * μ i
  let fullRow := shiftAverage shift μ (deletedSiteIndicator cols)
  let fullCol := shiftAverage (fun i => -shift i) μ (deletedSiteIndicator rows)
  have hU (s : U) : u s = fullRow (row s) := by
    simp only [u, fullRow, shiftAverage, deletedSiteIndicator, mul_ite, mul_zero, mul_one]
  have hV (s : U) : v s = fullCol (col s) := by
    simp only [v, fullCol, shiftAverage, deletedSiteIndicator, mul_ite, mul_zero, mul_one, sub_eq_add_neg]
  have hDeleted (place : U → ZMod n) (hPlace : Function.Injective place) :
      (univ \ (univ : Finset U).image place).card = m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, card_image_of_injective _ hPlace, card_univ]
    omega
  have hu : (∑ s, u s) ≤ (m : ℝ) := by
    simp_rw [hU]
    rw [← hDeleted col hCol]
    exact supported_palette_deficit_mass_le shift μ initial.nonnegative initial.total row hRow cols
  have hv : (∑ s, v s) ≤ (m : ℝ) := by
    simp_rw [hV]
    rw [← hDeleted row hRow]
    exact supported_palette_deficit_mass_le (fun i => -shift i) μ initial.nonnegative initial.total col hCol rows
  have hu₀ (s : U) : 0 ≤ u s := by rw [hU]; exact palette_deficit_nonneg shift μ initial.nonnegative cols _
  have hv₀ (s : U) : 0 ≤ v s := by rw [hV]; exact palette_deficit_nonneg _ μ initial.nonnegative rows _
  have hHcol (j : Fin D) (x : ZMod n) :
      (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), if y ∈ cols then fullCol y else 0) ≤ δ := by
    refine (sum_le_sum (g := fun y => fullCol y) (fun y _ => ?_)).trans (hCols j x)
    split_ifs
    · exact le_rfl
    · exact palette_deficit_nonneg _ μ initial.nonnegative rows _
  have hUnit (forward : Bool) (place : U → ZMod n) (hPlace : Function.Injective place) (i : I) (x : ZMod n) :=
    paletteRaw_live_source_load_le shift hr slot hStep forward place hPlace (fun _ => 1)
      (fun _ => zero_le_one) (by positivity : 0 ≤ (r : ℝ) + 1)
      (fun j y => paletteRaw_unit_segment r place ((r ^ j.val : ℕ) : ZMod n) y) i x
  have hd : 0 < D := by simpa only [Fintype.card_fin] using Fintype.card_pos (α := Fin D)
  obtain ⟨Sample, finite, P, hLen, hLive, hMass, hUnit', hWeighted, hTotal⟩ :=
    exists_palette_margin_paths shift hr hd hBase initial groups pick rows cols row col
      (fun s => mem_image_of_mem _ (mem_univ s)) (fun s => mem_image_of_mem _ (mem_univ s))
      hδ hSmall hRows hCols u v hu₀ hv₀ hu hv B C B (fun i => by
        have h := initial.nonnegative i
        dsimp only [B, K, μ]
        positivity)
      (fun i x => by simpa only [one_mul] using hUnit true row hRow i x)
      (fun i x => by simpa only [one_mul] using hUnit false col hCol i x)
      (fun i x => by
        simpa only [hU] using paletteRaw_live_source_load_le shift hr slot hStep
          true row hRow fullRow (palette_deficit_nonneg shift μ initial.nonnegative cols) hδ hRows i x)
      (fun i x => by
        simpa only [hV] using paletteRaw_live_source_load_le shift hr slot hStep
          false col hCol fullCol (palette_deficit_nonneg _ μ initial.nonnegative rows) hδ hHcol i x)
      (fun s i => paletteRaw_group_total_load_le shift hr slot hStep true (row s) i)
      (fun s i => paletteRaw_group_total_load_le shift hr slot hStep false (col s) i)
  refine ⟨Sample, finite, P, hLen, hLive, hMass, ?_, ?_, ?_⟩
  · intro i x
    refine (hUnit' i x).trans ?_
    calc
      8 * B i = (8 * K * (r + 1)) * μ i := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale (initial.nonnegative i)
  · intro i x
    refine (hWeighted i x).trans ?_
    calc
      _ = (4 * K * (δ + ((m : ℝ) / Fintype.card U) * (r + 1))) * μ i := by dsimp only [C, B]; ring
      _ ≤ (1 / 4 : ℝ) * μ i := mul_le_mul_of_nonneg_right hPoint (initial.nonnegative i)
      _ = _ := by ring
  · intro i
    refine (hTotal i).trans ?_
    calc
      _ = (8 * K * (r + 1)) * ((m : ℝ) * μ i) := by dsimp only [B]; ring
      _ ≤ w ^ 2 * ((m : ℝ) * μ i) :=
        mul_le_mul_of_nonneg_right hScale (mul_nonneg (Nat.cast_nonneg m) (initial.nonnegative i))
      _ = _ := by ring

end Lax902677Proofs.Compact

end

/-! ## Palette Path Scales -/

section

/-! Absorb the fixed path constants into the palette's load budgets. -/

namespace Lax902677Proofs.Compact

theorem palette_raw_survival_budget {C p w D : ℝ} (hp : 1 ≤ p) (hw : 1 ≤ w)
    (hLargeP : 16 * (2 + 4 * D) * C ≤ p) (hLargeW : 16 * (2 + 4 * D) * C ≤ w) :
    (2 + 4 * D) * (2 * (C * (1 / p + 1 / w ^ 16))) ≤ 1 / 4 := by
  have hP : (2 + 4 * D) * C / p ≤ 1 / 16 := by
    apply (div_le_iff₀ (by linarith : 0 < p)).mpr
    linarith
  have hW : (2 + 4 * D) * C / w ^ 16 ≤ 1 / 16 := by
    apply (div_le_iff₀ (pow_pos (by linarith : 0 < w) 16)).mpr
    have hwP : w ≤ w ^ (16 : ℕ) := (pow_one w).symm.le.trans
      (pow_le_pow_right₀ hw (show 1 ≤ 16 by decide))
    linarith
  calc
    _ = 2 * ((2 + 4 * D) * C / p + (2 + 4 * D) * C / w ^ 16) := by ring
    _ ≤ _ := by linarith

theorem palette_reverse_source_ratio {n m w : ℝ} (hn : 0 < n) (hw : 2 ≤ w)
    (hSparse : m ≤ n / w ^ 20) : m / (n - m) ≤ 2 / w ^ 20 := by
  have hW : 0 < w ^ 20 := pow_pos (by linarith : 0 < w) _
  have hPow : 2 ≤ w ^ 20 := calc
    _ ≤ w := hw
    _ = w ^ (1 : ℕ) := (pow_one w).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ w) (by decide : 1 ≤ 20)
  have hHalf : m ≤ n / 2 := hSparse.trans (div_le_div_of_nonneg_left hn.le (by norm_num) hPow)
  have hDiff : 0 < n - m := by linarith
  calc
    _ ≤ (n / w ^ 20) / (n - m) := div_le_div_of_nonneg_right hSparse hDiff.le
    _ ≤ (n / w ^ 20) / (n / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by field_simp [hn.ne', hW.ne']

theorem palette_weighted_join_budget {n m w r C C' p : ℝ} (hn : 0 < n) (hw : 2 ≤ w)
    (hr : 0 ≤ r) (hR : r + 1 ≤ 3 * w) (hSparse : m ≤ n / w ^ 20)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hp : 1 ≤ p)
    (hLargeP : 48 * C * C' ≤ p) (hLargeW : 48 * C * (C' + 6) ≤ w) :
    4 * C * (C' * (1 / p + 1 / w ^ 16) + m / (n - m) * (r + 1)) ≤ 1 / 4 := by
  have hw₀ : 0 < w := by linarith
  have hw₁ : 1 ≤ w := by linarith
  have h₁ : (C * C') / p ≤ 1 / 48 := by
    apply (div_le_iff₀ (by linarith : 0 < p)).mpr
    linarith
  have h₂ : (C * C') / w ^ 16 ≤ 1 / 48 := by
    apply (div_le_iff₀ (pow_pos hw₀ _)).mpr
    have hW : w ≤ w ^ 16 := (pow_one w).symm.le.trans (pow_le_pow_right₀ hw₁ (by decide))
    nlinarith
  have h₃ : C * (m / (n - m) * (r + 1)) ≤ 1 / 48 := by
    have h := palette_reverse_source_ratio hn hw hSparse
    have hReverse : m / (n - m) * (r + 1) ≤ 6 / w ^ 19 := calc
      _ ≤ (2 / w ^ 20) * (r + 1) := mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ (2 / w ^ 20) * (3 * w) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by
        rw [show w ^ 20 = w ^ 19 * w by rw [show 20 = 19 + 1 by decide, pow_add, pow_one]]
        field_simp [hw₀.ne']
        norm_num
    refine (mul_le_mul_of_nonneg_left hReverse hC).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hw₀ _)).mpr
    have hW : w ≤ w ^ 19 := (pow_one w).symm.le.trans (pow_le_pow_right₀ hw₁ (by decide))
    nlinarith [mul_nonneg hC hC']
  calc
    _ = 4 * ((C * C') / p + (C * C') / w ^ 16 + C * (m / (n - m) * (r + 1))) := by ring
    _ ≤ _ := by linarith

end Lax902677Proofs.Compact

end

/-! ## Palette Path Threshold -/

section

/-! Simultaneous thresholds for the two halves of a live walk and its three load estimates. -/

namespace Lax902677Proofs.Compact

open Filter

def paletteJoinedLength (D r : ℕ) : ℕ :=
  (2 + 4 * D * (r - 1)) + (2 + 4 * D * (r - 1))

theorem palette_joined_length_le {D r : ℕ} {w : ℝ} (hw : 4 + 8 * (D : ℝ) ≤ w)
    (hr : ((r - 1 : ℕ) : ℝ) ≤ w) :
    (paletteJoinedLength D r : ℝ) ≤ w ^ 2 := by
  have hw₀ : 1 ≤ w := by linarith [Nat.cast_nonneg (α := ℝ) D]
  unfold paletteJoinedLength
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) D)
  have h₂ := mul_le_mul_of_nonneg_right hw (zero_le_one.trans hw₀)
  nlinarith

structure PalettePathBudget (n D r : ℕ) (w δ : ℝ) : Prop where
  n_large : 4 ≤ n
  w_large : 64 ≤ w
  log_bound : Real.log (8 * (n : ℝ)) ≤ w
  length : (paletteJoinedLength D r : ℝ) ≤ w ^ 2
  nonneg : 0 ≤ δ
  survival : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4
  load : 8 * (2 + 16 * (D : ℝ) ^ 2) * (r + 1) ≤ w ^ 2
  deficit : ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) / w ^ 20 →
    4 * (2 + 16 * (D : ℝ) ^ 2) * (δ + (m : ℝ) / ((n : ℝ) - m) * (r + 1)) ≤ 1 / 4

theorem eventually_palette_path_budget (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, K ≤ p →
      PalettePathBudget n paletteDimension (paletteRadix n) (scale n)
        (C * (1 / (p : ℝ) + 1 / scale n ^ 16)) := by
  let D : ℝ := paletteDimension
  let A := 2 + 16 * D ^ 2
  let S := 16 * (2 + 4 * D) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (max S (48 * A * C)))
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_palette_log_bound,
    (tendsto_atTop.mp tendsto_palette_scale) 64,
    (tendsto_atTop.mp tendsto_palette_scale) S,
    (tendsto_atTop.mp tendsto_palette_scale) (48 * A * (C + 6)),
    (tendsto_atTop.mp tendsto_palette_scale) (4 + 8 * D),
    (tendsto_atTop.mp tendsto_palette_scale) (24 * A)] with n hn hl hw hs ha hd hload p hp
  have hp' : max 1 (max S (48 * A * C)) ≤ (p : ℝ) := hK.le.trans (by exact_mod_cast hp)
  obtain ⟨hp₁,hp₂,hp₃⟩ := (show 1 ≤ (p : ℝ) ∧ S ≤ p ∧ 48 * A * C ≤ p by
    simpa only [max_le_iff] using hp')
  have hw₀ : 0 < scale n := by linarith
  have hr : (paletteRadix n : ℝ) + 1 ≤ 3 * scale n := by linarith [palette_radix_bound n]
  have hsub : ((paletteRadix n - 1 : ℕ) : ℝ) ≤ scale n := by
    rw [paletteRadix, Nat.add_sub_cancel]
    exact Nat.floor_le hw₀.le
  refine ⟨hn,hw,hl,palette_joined_length_le hd hsub,by positivity,
    palette_raw_survival_budget hp₁ (by linarith) hp₂ hs,?_,?_⟩
  · calc
      _ ≤ 8 * A * (3 * scale n) := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8 * A)
      _ = 24 * A * scale n := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hload hw₀.le
  · intro m hm
    exact palette_weighted_join_budget (Nat.cast_pos.mpr (by omega : 0 < n)) (by linarith)
      (Nat.cast_nonneg _) hr hm hA hC hp₁ hp₃ ha

end Lax902677Proofs.Compact

end

/-! ## Palette Live Inventory -/

section

/-! Actual prelabelled and reserved sites leave the same number of live rows and columns. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem palette_live_inventories (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hN : Fintype.card V = n) (sites : Finset V) (hSites : sites.Nonempty)
    (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (type : {v : V // v ∉ sites} → I) (reserve : List (PaletteEntry I (ZMod n))) :
    let usedRows := sites.image label
    let usedColumns := insert (reservedColour T sites 1 label) (batchOldColours T sites label)
    let resRows := (reserve.map PaletteEntry.row).toFinset
    let resCols := (reserve.map PaletteEntry.colour).toFinset
    let rows := univ \ (usedRows ∪ resRows)
    let cols := univ \ (usedColumns ∪ resCols)
    let m := sites.card + reserve.length
    (reserve.map PaletteEntry.row).Nodup → (reserve.map PaletteEntry.colour).Nodup →
    Disjoint usedRows resRows → Disjoint usedColumns resCols →
    rows.card + m = n ∧ cols.card + m = n ∧
    (∑ i, Nat.card {v // type v = i}) = (∑ i, entryCount reserve i) + rows.card ∧
    Disjoint rows resRows ∧ Disjoint cols resCols ∧
    rows ∪ resRows = univ \ usedRows ∧
    cols ∪ resCols = univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label := by
  classical
  intro usedRows usedColumns resRows resCols rows cols m hR hC hDisjR hDisjC
  have hUsedR : usedRows.card = sites.card := card_image_of_injOn hRainbow.1
  have hUsedC : usedColumns.card = sites.card := by
    change (insert (reservedColour T sites 1 label) (batchOldColours T sites label)).card = sites.card
    rw [card_insert_of_notMem hAvoid]
    exact card_batchOldColours_add_one T hT sites hSites label hRainbow parent hLeaf
  have hResR : resRows.card = reserve.length := by
    change ((reserve.map PaletteEntry.row).toFinset).card = reserve.length
    rw [List.toFinset_card_of_nodup hR, List.length_map]
  have hResC : resCols.card = reserve.length := by
    change ((reserve.map PaletteEntry.colour).toFinset).card = reserve.length
    rw [List.toFinset_card_of_nodup hC, List.length_map]
  have hRow : rows.card + m = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ (usedRows ∪ resRows))
    rw [card_union_of_disjoint hDisjR, hUsedR, hResR, card_univ, ZMod.card] at h
    exact h
  have hCol : cols.card + m = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ (usedColumns ∪ resCols))
    rw [card_union_of_disjoint hDisjC, hUsedC, hResC, card_univ, ZMod.card] at h
    exact h
  have hMass : (∑ i, Nat.card {v // type v = i}) = n - sites.card := by
    let pending : Set V := {v | v ∉ sites}
    let equiv : pending ≃ ↥((univ : Finset V) \ sites) :=
      Equiv.subtypeEquivRight (fun x => by simp [pending])
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv type)]
    change Fintype.card pending = _
    rw [Fintype.card_congr equiv, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, hN]
  refine ⟨hRow, hCol, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMass, sum_palette_entry_counts]
    dsimp only [m] at hRow
    omega
  · exact disjoint_left.mpr (fun x hx hr => (mem_sdiff.mp hx).2 (mem_union_right _ hr))
  · exact disjoint_left.mpr (fun x hx hc => (mem_sdiff.mp hx).2 (mem_union_right _ hc))
  · ext x
    have hh : x ∈ resRows → x ∉ usedRows := fun hr hu => disjoint_left.mp hDisjR hu hr
    by_cases hr : x ∈ resRows <;> simp [rows, hr, hh]
  · ext x
    have hh : x ∈ resCols → x ∉ usedColumns := fun hr hu => disjoint_left.mp hDisjC hu hr
    have he : (x ∉ usedColumns) ↔
        (x ≠ reservedColour T sites 1 label ∧ x ∉ batchOldColours T sites label) := by
      simp [usedColumns]
    by_cases hr : x ∈ resCols
    · have hp := he.mp (hh hr)
      simp [hr, hp.1, hp.2]
    · simp [cols, hr, he]

end Lax902677Proofs.Compact

end

/-! ## Palette Finish From Incidences -/

section

/-! Finish the actual tree from the two segment inequalities and a disjoint reserve. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades

variable {n D M r : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]
variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]

private theorem live_set_equivalence (rows cols : Finset (ZMod n)) (hc : rows.card = cols.card) :
    ∃ col : rows → ZMod n, Function.Injective col ∧
      (univ : Finset rows).image Subtype.val = rows ∧ (univ : Finset rows).image col = cols := by
  classical
  let e : rows ≃ cols := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
  refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · ext x
    simp
  · ext x
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨v,rfl⟩
      exact (e v).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩

set_option maxHeartbeats 900000 in
theorem rainbow_of_palette_incidences (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hCard : Fintype.card V = n) (sites : Finset V) (hSites : sites.Nonempty)
    (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (shift : I → ZMod n) (leafType : {v : V // v ∉ sites} → I)
    (hLeafType : ∀ v, label (parent v).val = shift (leafType v))
    (hShift : Function.Injective shift)
    (slot : Fin D × Fin M × Fin 4 ↪ I) (hr : 0 < r) (hBase : n ≤ r ^ D)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j,k,1)) - shift (slot (j,k,0))) + (shift (slot (j,k,3)) - shift (slot (j,k,2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    {w δ : ℝ} (budget : PalettePathBudget n D r w δ)
    (catalogue : List J) (cycle : J → List (Edge I (ZMod n)))
    (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j) ∧ ∀ e ∈ cycle j, e.valid shift) :
    let μ := (palettePathTypeLaw slot).weight
    let q (i : I) := Nat.card {v // leafType v = i}
    let reserve := paletteSwitch [] catalogue cycle (fun _ => false)
    let t (i : I) := entryCount reserve i
    let usedRows := sites.image label
    let usedCols := insert (reservedColour T sites 1 label) (batchOldColours T sites label)
    let resRows := (reserve.map PaletteEntry.row).toFinset
    let resCols := (reserve.map PaletteEntry.colour).toFinset
    let rows := univ \ (usedRows ∪ resRows)
    let cols := univ \ (usedCols ∪ resCols)
    (∀ i, w ^ 64 ≤ (q i : ℝ)) → (∀ i, (n : ℝ) * μ i / (16 * w) ≤ q i) →
    (∀ i, (t i : ℝ) ≤ (q i : ℝ) / w ^ 21) →
    ((sites.card + reserve.length : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 20 →
    (reserve.map PaletteEntry.row).Nodup → (reserve.map PaletteEntry.colour).Nodup →
    Disjoint usedRows resRows → Disjoint usedCols resCols →
    (∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, d i • shift i) = 0 →
      (∀ i, |d i| ≤ (⌊(q i : ℝ) / w ^ 24⌋₊ : ℤ)) →
      ∃ select : J → Bool, ∀ i, d i = (catalogue.map fun j => if select j then
        (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
        else 0).sum) →
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift μ (deletedSiteIndicator cols) y else 0) ≤ δ) →
    (∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) μ (deletedSiteIndicator rows) y ≤ δ) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro μ q reserve t usedRows usedCols resRows resCols rows cols
    hQ hQuota hTrade hSparse hR hC hDR hDC hLibrary hU hV
  let m := sites.card + reserve.length
  have hw := budget.w_large
  have hn := budget.n_large
  obtain ⟨hRows,hCols,hSlots,hDisjR,hDisjC,hUnionR,hUnionC⟩ :=
    palette_live_inventories T hT hCard sites hSites label hRainbow hAvoid parent hLeaf
      leafType reserve hR hC hDR hDC
  change rows.card + m = n at hRows
  change cols.card + m = n at hCols
  have hSize : Fintype.card ↥rows + m = n := by rwa [Fintype.card_coe]
  have hN : 2 ≤ Fintype.card ↥rows := by
    have hPow : 2 ≤ w ^ 20 := calc
      _ ≤ w := by linarith
      _ = w ^ (1 : ℕ) := (pow_one w).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ w) (by decide : 1 ≤ 20)
    have hHalf : (m : ℝ) ≤ (n : ℝ) / 2 :=
      hSparse.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hPow)
    have hTwice : m * 2 ≤ n := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hHalf
    omega
  letI : Nonempty ↥rows := Fintype.card_pos_iff.mp (by omega)
  let row : rows → ZMod n := Subtype.val
  have hRow : Function.Injective row := Subtype.val_injective
  obtain ⟨col,hCol,hImgR,hImgC⟩ := live_set_equivalence rows cols (by omega)
  change univ.image row = rows at hImgR
  have hPoint := budget.deficit m hSparse
  have hReal : (n : ℝ) - m = Fintype.card ↥rows := by
    have h : (Fintype.card ↥rows : ℝ) + m = n := by exact_mod_cast hSize
    linarith
  rw [hReal] at hPoint
  obtain ⟨Sample,finite,P,hLen,hPath,hMass,hUnit,hCap,hTotal⟩ :=
    exists_palette_paths_of_segment_bounds shift hr hBase slot hStep row col hRow hCol
      hSize budget.nonneg budget.survival hPoint budget.load
      (by rw [hImgR,hImgC]; exact hU) (by rw [hImgR]; exact hV)
  have hμ := (palettePathTypeLaw slot).nonnegative
  obtain ⟨W,hWR,hWC,hWT,hWS,hReserve⟩ := P.exists_compact_weights_of_path_bounds hRow hCol hPath μ hμ
    (palettePathTypeLaw slot).total hw (m := m) (by rw [ZMod.card]; exact hSize)
    (by rw [ZMod.card]; exact hSparse) q t (by rw [Fintype.card_coe]; exact hSlots)
    (by rw [ZMod.card]; exact hQuota) hTrade hUnit hCap hTotal
  have ht (i : I) : t i ≤ q i := by
    have h := (hTrade i).trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ w)))
    exact_mod_cast h
  have hLogN : Real.log (Fintype.card ↥rows) ≤ w := by
    refine (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < Fintype.card ↥rows)) ?_).trans budget.log_bound
    exact_mod_cast (show Fintype.card ↥rows ≤ 8 * n by omega)
  have hLogI : Real.log (8 * (Fintype.card I : ℝ)) ≤ w := by
    have hI := Fintype.card_le_of_injective shift hShift
    rw [ZMod.card] at hI
    have hI₀ := Fintype.card_pos (α := I)
    refine (Real.log_le_log (by positivity) ?_).trans budget.log_bound
    gcongr
  have hLoad (i : I) (x : ZMod n) :
      ∑ s, P.meanLoad (.inl s) i x ≤ w ^ 2 * μ i := by
    refine le_trans (le_add_of_nonneg_right ?_) (hUnit i x)
    exact sum_nonneg (fun s _ => (abs_nonneg _).trans (P.abs_meanContribution_le (.inr s) i x))
  exact P.rainbow_of_rounded_and_reserved T hCard sites label hRainbow hAvoid parent hLeaf
    leafType hLeafType hShift hRow hCol catalogue cycle hCycle W μ hμ hWR hWC hN hw hLogN hLogI
    (by unfold paletteJoinedLength; omega) budget.length (fun s => hLen (.inl s)) hMass
    hPath hWS hReserve hLoad hQ ht hWT hR hC (by rw [hImgR]; exact hDisjR)
    (by rw [hImgC]; exact hDisjC) (by rw [hImgR]; exact hUnionR)
    (by rw [hImgC]; exact hUnionC) hLibrary

end Lax902677Proofs.Compact

end

/-! ## Palette Finish Preliminary -/

section

/-! A preliminary labelling, a catalogue and bounds on the preliminary deletions suffice. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades

variable {n D M r : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin M)]
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Nonempty I]

set_option maxHeartbeats 900000 in
theorem rainbow_of_palette_preliminary (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hCard : Fintype.card V = n) (sites : Finset V) (hSites : sites.Nonempty)
    (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (shift : I → ZMod n) (leafType : {v : V // v ∉ sites} → I)
    (hLeafType : ∀ v, label (parent v).val = shift (leafType v))
    (hShift : Function.Injective shift)
    (slot : Fin D × Fin M × Fin 4 ↪ I) (hr : 0 < r) (hBase : n ≤ r ^ D)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j,k,1)) - shift (slot (j,k,0))) + (shift (slot (j,k,3)) - shift (slot (j,k,2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    {w δ : ℝ} (budget : PalettePathBudget n D r w δ)
    (R : PaletteReserveList shift (fun i => Nat.card {v // leafType v = i}) D r w)
    (hw : 3 ≤ w) (hLog : 1 ≤ Real.log w) (hn : 2 * D < n ^ 2)
    (hb : (sites.card : ℝ) ≤ 2 * (n : ℝ) / w ^ 36)
    (hR : (r : ℝ) ≤ 2 * w) (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w)
    {H B ε : ℝ} (hH : 0 < H) (hB : 0 < B)
    (hBound : ε + paletteReserveBound n D r w B H ≤ δ) :
    let μ := (palettePathTypeLaw slot).weight
    let q (i : I) := Nat.card {v // leafType v = i}
    let usedRows := sites.image label
    let usedCols := insert (reservedColour T sites 1 label) (batchOldColours T sites label)
    (∀ i, w ^ 64 ≤ (q i : ℝ)) → (∀ i, (n : ℝ) * μ i / (16 * w) ≤ q i) →
    (∀ i, μ i ≤ H) →
    (∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B) →
    (∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x, if y ∈ usedRows then 0 else
      shiftAverage shift μ (fun z => if z ∈ usedCols then 1 else 0) y) ≤ ε) →
    (∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x,
      shiftAverage (fun i => -shift i) μ (fun z => if z ∈ usedRows then 1 else 0) y) ≤ ε) →
    ∃ final : V → ZMod n, IsRainbowBijection T final := by
  classical
  intro μ q usedRows usedCols hQ hQuota hWeight hOcc hRow hCol
  let initial (side : Bool) := if side then usedCols else usedRows
  have hInitial (side : Bool) : (initial side).card ≤ sites.card := by
    cases side
    · exact card_image_le
    · change (insert (reservedColour T sites 1 label) (batchOldColours T sites label)).card ≤ sites.card
      rw [card_insert_of_notMem hAvoid]
      exact (card_batchOldColours_add_one T hT sites hSites label hRainbow parent hLeaf).le
  have hSum : ∑ i, q i ≤ n := by
    let pending : Set V := {v | v ∉ sites}
    let equiv : pending ≃ ↥((univ : Finset V) \ sites) :=
      Equiv.subtypeEquivRight (fun x => by simp [pending])
    unfold q
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv leafType)]
    change Fintype.card pending ≤ _
    rw [Fintype.card_congr equiv, Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, hCard]
    exact Nat.sub_le _ _
  have hμ := (palettePathTypeLaw slot).nonnegative
  obtain ⟨history,hLegal,hScore⟩ := R.exists_good_translation initial hInitial hw hb hR hLarge hSum
    hLog hn hShift μ hμ (palettePathTypeLaw slot).total hH hB hWeight hOcc
  let reserve := placedPaletteEntries R.cycles history
  let rows := (reserve.map PaletteEntry.row).toFinset
  let cols := (reserve.map PaletteEntry.colour).toFinset
  have hLength : (reserve.length : ℝ) ≤ (n : ℝ) / w ^ 21 :=
    palette_reserve_length_le reserve q (by linarith) hSum (R.quota history)
  have hSpace := (palette_reserve_space hw hb hLength hR (L := 8 * D + 12) (by push_cast; exact hLarge)).1
  have hInvR := R.placed_inventory initial history hLegal false
  have hInvC := R.placed_inventory initial history hLegal true
  refine rainbow_of_palette_incidences T hT hCard sites hSites label hRainbow hAvoid parent hLeaf shift
    leafType hLeafType hShift slot hr hBase hStep budget (List.finRange R.size)
    (placedPaletteCycles R.cycles history) (fun j _ => R.placed_trade history j) hQ hQuota
    (R.quota history) hSpace hInvR.1 hInvC.1 hInvR.2 hInvC.2 (R.correct history) ?_ ?_
  · intro j x
    exact (palette_row_union_le shift μ hμ (paletteSegmentAt n r j x) usedRows usedCols rows cols).trans
      ((add_le_add (hRow j x) (hScore true j x)).trans hBound)
  · intro j x
    exact (palette_column_union_le shift μ hμ (paletteSegmentAt n r j x) usedRows rows).trans
      ((add_le_add (hCol j x) (hScore false j x)).trans hBound)

end Lax902677Proofs.Compact

end
