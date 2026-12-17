import Lax902677Proofs.Core.PathEnergy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

/-! ## Taper -/

section

/-! The directional taper used for transferring weights between shift types. -/

namespace Lax902677Proofs.Compact

open Finset
open scoped BigOperators

noncomputable def window (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

theorem zero_in_window (R : ℕ) : 0 ∈ window R := by
  simp [window]

noncomputable def taperWeight (R : ℕ) (j : ℤ) : ℝ := 1 - |(j : ℝ)| / R

private theorem weight_mem_bounds {R : ℕ} (hR : 0 < R) {j : ℤ} (hj : j ∈ window R) :
    0 ≤ taperWeight R j ∧ taperWeight R j ≤ 1 := by
  have hPos : (0 : ℝ) < R := by exact_mod_cast hR
  have hMem := Finset.mem_Icc.mp hj
  have hAbs : |(j : ℝ)| ≤ R := by
    exact abs_le.mpr ⟨by exact_mod_cast hMem.1, by exact_mod_cast hMem.2⟩
  unfold taperWeight
  exact ⟨sub_nonneg.mpr ((div_le_one hPos).mpr hAbs), sub_le_self _ (by positivity)⟩

private theorem weight_diff_le {R : ℕ} (hR : 0 < R) (j s : ℤ) (hs : |s| = 1) :
    taperWeight R j - taperWeight R (j + s) ≤ 1 / (R : ℝ) := by
  have hPos : (0 : ℝ) < R := by exact_mod_cast hR
  have hs' : |(s : ℝ)| = 1 := by exact_mod_cast hs
  have hAbs := abs_add_le (j : ℝ) (s : ℝ)
  rw [hs'] at hAbs
  simp only [taperWeight, Int.cast_add, sub_sub_sub_cancel_left, ← sub_div]
  exact (div_le_div_iff_of_pos_right hPos).mpr (by linarith)

variable {G : Type*} [AddCommGroup G]

noncomputable def taper (R : ℕ) (h : G → ℝ) (d x : G) : ℝ :=
  (window R).sup' ⟨0, zero_in_window R⟩ (fun j => taperWeight R j * h (x + j • d))

theorem taper_ge_local (R : ℕ) (h : G → ℝ) (d x : G) : h x ≤ taper R h d x := by
  have hTerm := le_sup' (s := window R) (fun j => taperWeight R j * h (x + j • d)) (zero_in_window R)
  simpa [taper, taperWeight] using hTerm

theorem taper_bounds {R : ℕ} (hR : 0 < R) {h : G → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (d x : G) : taper R h d x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(hh x).1.trans (taper_ge_local R h d x), ?_⟩
  unfold taper
  apply sup'_le
  intro j hj
  have hw := weight_mem_bounds hR hj
  exact (mul_le_mul hw.2 (hh _).2 (hh _).1 zero_le_one).trans_eq (one_mul _)

private theorem boundary_weight {R : ℕ} {j s : ℤ} (hj : j ∈ window R) (hs : |s| = 1)
    (hOutside : j + s ∉ window R) (hR : 0 < R) : taperWeight R j = 0 := by
  have hMem := mem_Icc.mp hj
  have hNot : ¬ (-(R : ℤ) ≤ j + s ∧ j + s ≤ (R : ℤ)) := fun h => hOutside (mem_Icc.mpr h)
  have hj' : |j| = (R : ℤ) := by
    have hS := abs_eq (show (0 : ℤ) ≤ 1 by norm_num) |>.mp hs
    rcases hS with hS | hS
    · have he : j = (R : ℤ) := by omega
      rw [he, abs_of_nonneg (Int.natCast_nonneg R)]
    · have he : j = -(R : ℤ) := by omega
      rw [he, abs_neg, abs_of_nonneg (Int.natCast_nonneg R)]
  have hAbs : |(j : ℝ)| = R := by exact_mod_cast hj'
  have hPos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [taperWeight, hAbs, div_self hPos.ne', sub_self]

private theorem taper_step_le {R : ℕ} (hR : 0 < R) {h : G → ℝ} (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (d x : G) (s : ℤ) (hs : |s| = 1) :
    taper R h d (x + s • d) ≤ taper R h d x + 1 / R := by
  conv_lhs => unfold taper
  apply sup'_le
  intro j hj
  by_cases hjs : j + s ∈ window R
  · have hSite : x + s • d + j • d = x + (j + s) • d := by rw [add_zsmul, add_comm (j • d), add_assoc]
    rw [hSite]
    have hDiff := weight_diff_le hR j s hs
    have hTop : taperWeight R (j + s) * h (x + (j + s) • d) ≤ taper R h d x :=
      le_sup' (s := window R) (fun k => taperWeight R k * h (x + k • d)) hjs
    have hDiffMul := mul_le_mul_of_nonneg_right hDiff (hh (x + (j + s) • d)).1
    have hSmall := mul_le_mul_of_nonneg_left (hh (x + (j + s) • d)).2
      (by positivity : 0 ≤ 1 / (R : ℝ))
    rw [sub_mul] at hDiffMul
    linarith
  · rw [boundary_weight hj hs hjs hR, zero_mul]
    exact add_nonneg (taper_bounds hR hh d x).1 (by positivity)

theorem taper_step_lipschitz {R : ℕ} (hR : 0 < R) {h : G → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (d x : G) :
    |taper R h d (x + d) - taper R h d x| ≤ 1 / (R : ℝ) := by
  have hForward := taper_step_le hR hh d x 1 (by norm_num)
  have hBack := taper_step_le hR hh d (x + d) (-1) (by norm_num)
  simp only [one_zsmul, neg_zsmul, add_neg_cancel_right] at hForward hBack
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem card_window (R : ℕ) : (window R).card = 2 * R + 1 := by
  have h := Int.card_Icc_of_le (a := -(R : ℤ)) (b := R) (by omega)
  change ((window R).card : ℤ) = _ at h
  omega

theorem taper_sum_le [Fintype G] {R : ℕ} (hR : 0 < R) {h : G → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (d : G) :
    (∑ x, taper R h d x) ≤ (2 * (R : ℝ) + 1) * (∑ x, h x) := by
  have hPoint (x : G) : taper R h d x ≤ ∑ j ∈ window R, h (x + j • d) := by
    unfold taper
    apply sup'_le
    intro j hj
    calc
      _ ≤ h (x + j • d) := mul_le_of_le_one_left (hh _).1 (weight_mem_bounds hR hj).2
      _ ≤ _ := single_le_sum (fun k _ => (hh (x + k • d)).1) hj
  calc
    _ ≤ ∑ x : G, ∑ j ∈ window R, h (x + j • d) := sum_le_sum (fun x _ => hPoint x)
    _ = ∑ j ∈ window R, ∑ x : G, h (x + j • d) := sum_comm
    _ = ∑ _j ∈ window R, ∑ x : G, h x := sum_congr rfl (fun j _ => Equiv.sum_comp (Equiv.addRight (j • d)) h)
    _ = _ := by simp [card_window]

noncomputable def taperMean [Fintype G] (R : ℕ) (h : G → ℝ) (d : G) : ℝ :=
  (∑ x, taper R h d x) / (Fintype.card G : ℝ)

noncomputable def taperMultiplier [Fintype G] (R : ℕ) (h : G → ℝ) (d x : G) : ℝ :=
  (1 - taper R h d x) / (1 - taperMean R h d)

theorem taperMultiplier_sum [Fintype G] {R : ℕ} {h : G → ℝ} {d : G} (hMean : taperMean R h d < 1) :
    ∑ x, taperMultiplier R h d x = (Fintype.card G : ℝ) := by
  have hCard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hm : (1 - taperMean R h d) ≠ 0 := sub_ne_zero.mpr hMean.ne'
  simp only [taperMultiplier, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  apply (div_eq_iff hm).mpr
  unfold taperMean
  field_simp

/-- A masked move has mean one, vanishes on the full mask, and keeps its
directional oscillation bounded by the taper width. -/
theorem taperMultiplier_bounds [Fintype G] {R : ℕ} (hR : 0 < R) {h : G → ℝ}
    (hh : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) (d x : G) (hMean : taperMean R h d < 1) :
    0 ≤ taperMultiplier R h d x ∧
      (h x = 1 → taperMultiplier R h d x = 0) ∧
      taperMultiplier R h d x ≤ 1 - h x + taperMean R h d / (1 - taperMean R h d) ∧
      |taperMultiplier R h d (x + d) - taperMultiplier R h d x| ≤
        (1 / (R : ℝ)) / (1 - taperMean R h d) := by
  let F := taper R h d x
  let m := taperMean R h d
  have hm : 0 ≤ m := div_nonneg (sum_nonneg fun y _ => (taper_bounds hR hh d y).1) (by positivity)
  have hm' : 0 < 1 - m := sub_pos.mpr hMean
  have hF := (taper_bounds hR hh d x).2
  have hLocal := taper_ge_local R h d x
  refine ⟨div_nonneg (sub_nonneg.mpr hF) hm'.le, ?_, ?_, ?_⟩
  · intro hOne
    have he : taper R h d x = 1 := le_antisymm hF (hOne ▸ hLocal)
    simp [taperMultiplier, he]
  · change (1 - F) / (1 - m) ≤ 1 - h x + m / (1 - m)
    apply (div_le_iff₀ hm').mpr
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    have := mul_nonneg hm (hh x).1
    change h x ≤ F at hLocal
    nlinarith
  · change |(1 - taper R h d (x + d)) / (1 - m) - (1 - F) / (1 - m)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hm']
    apply div_le_div_of_nonneg_right _ hm'.le
    have he : (1 - taper R h d (x + d)) - (1 - F) = -(taper R h d (x + d) - F) := by ring
    rw [he, abs_neg]
    exact taper_step_lipschitz hR hh d x

end Lax902677Proofs.Compact

end

/-! ## Weight Transfer -/

section

/-! Exact row and type effects of redistributing weights between shift types. -/

namespace Lax902677Proofs.Compact

open Finset
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

noncomputable def transferredWeights (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (i : I) (x : G) : ℝ :=
  base i x + (∑ j, μ j * s i * move j i x) - (∑ j, μ i * s j * move i j x)

omit [AddCommGroup G] [Fintype G] in
theorem transferred_row_sum (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (x : G) :
    ∑ i, transferredWeights base μ s move i x = ∑ i, base i x := by
  simp only [transferredWeights, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i j => μ j * s i * move j i x)]
  ring

omit [AddCommGroup G] in
theorem transferred_type_total (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (hMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (i : I) :
    ∑ x, transferredWeights base μ s move i x =
      (∑ x, base i x) + (Fintype.card G : ℝ) * (s i * (∑ j, μ j) - μ i * (∑ j, s j)) := by
  simp only [transferredWeights, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun x j => μ j * s i * move j i x),
    sum_comm (f := fun x j => μ i * s j * move i j x)]
  simp only [← mul_sum, hMean]
  have hFirst : ∑ j, μ j * s i * (Fintype.card G : ℝ) = (∑ j, μ j) * (s i * (Fintype.card G : ℝ)) := by
    simp only [sum_mul, mul_assoc]
  have hSecond : ∑ j, μ i * s j * (Fintype.card G : ℝ) = μ i * (∑ j, s j) * (Fintype.card G : ℝ) := by
    simp only [sum_mul, mul_sum]
  rw [hFirst, hSecond]
  ring

/-- The transfer sets the total to the prescribed type weight exactly. -/
theorem transferred_type_exact (base : I → G → ℝ) (μ s β : I → ℝ)
    (move : I → I → G → ℝ) {N τ : ℝ}
    (hMean : ∀ i j, ∑ x, move i j x = (Fintype.card G : ℝ))
    (hBase : ∀ i, ∑ x, base i x = N * μ i) (hμ : ∑ i, μ i = 1)
    (hs : ∑ i, s i = N / (Fintype.card G : ℝ) - τ) (hβ : ∀ i, β i = τ * μ i + s i) (i : I) :
    ∑ x, transferredWeights base μ s move i x = (Fintype.card G : ℝ) * β i := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  rw [transferred_type_total _ _ _ _ hMean, hBase, hμ, hs, hβ]
  field_simp
  ring

omit [Fintype G] in
/-- A column sees only differences between positions separated by the
difference of the two shifts. -/
theorem transferred_column_change (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (a : I → G) (y : G) :
    (∑ i, transferredWeights base μ s move i (y - a i)) - (∑ i, base i (y - a i)) =
      ∑ i, ∑ j, μ i * s j * (move i j (y - a j) - move i j (y - a i)) := by
  simp only [transferredWeights, sum_add_distrib, sum_sub_distrib, mul_sub]
  rw [sum_comm (f := fun i j => μ j * s i * move j i (y - a i))]
  ring

omit [Fintype G] in
theorem transferred_column_bound (base : I → G → ℝ) (μ s : I → ℝ)
    (move : I → I → G → ℝ) (a : I → G) (y : G) {C : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (hMove : ∀ i j, |move i j (y - a j) - move i j (y - a i)| ≤ C) :
    |(∑ i, transferredWeights base μ s move i (y - a i)) - (∑ i, base i (y - a i))| ≤
      C * ∑ j, |s j| := by
  rw [transferred_column_change]
  let f (i j : I) := μ i * s j * (move i j (y - a j) - move i j (y - a i))
  change |∑ i, ∑ j, f i j| ≤ _
  have hTerm (i j : I) : |f i j| ≤ μ i * |s j| * C := by
    simp only [f, abs_mul, abs_of_nonneg (hμ i)]
    exact mul_le_mul_of_nonneg_left (hMove i j) (mul_nonneg (hμ i) (abs_nonneg _))
  calc
    _ ≤ ∑ i, |∑ j, f i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : I, ∑ j : I, μ i * |s j| * C := sum_le_sum (fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => hTerm i j)))
    _ = ((∑ i, μ i) * (∑ j, |s j|)) * C := by
      simp only [sum_mul, mul_sum]
      exact sum_comm
    _ = _ := by rw [hTotal, one_mul, mul_comm]

omit [AddCommGroup G] [Fintype G] in
theorem transferred_sub (base : I → G → ℝ) (μ s t : I → ℝ)
    (move : I → I → G → ℝ) (i : I) (x : G) :
    transferredWeights base μ s move i x - transferredWeights base μ t move i x =
      transferredWeights (fun _ _ => 0) μ (fun j => s j - t j) move i x := by
  simp only [transferredWeights, mul_sub, sub_mul, sum_sub_distrib]
  ring

omit [Fintype G] in
theorem transferred_column_lipschitz (base : I → G → ℝ) (μ s t : I → ℝ)
    (move : I → I → G → ℝ) (a : I → G) (y : G) {C : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (hMove : ∀ i j, |move i j (y - a j) - move i j (y - a i)| ≤ C) :
    |(∑ i, transferredWeights base μ s move i (y - a i)) -
      (∑ i, transferredWeights base μ t move i (y - a i))| ≤ C * ∑ j, |s j - t j| := by
  rw [← sum_sub_distrib]
  simp_rw [transferred_sub]
  simpa only [sum_const_zero, sub_zero] using
    transferred_column_bound (fun _ _ => 0) μ (fun j => s j - t j) move a y hμ hTotal hMove

omit [AddCommGroup G] [Fintype G] in
theorem transferred_zero (base : I → G → ℝ) (μ s : I → ℝ) (move : I → I → G → ℝ) (i : I) (x : G)
    (hBase : base i x = 0) (hMask : ∀ j, move i j x = 0 ∧ move j i x = 0) :
    transferredWeights base μ s move i x = 0 := by
  simp [transferredWeights, hBase, fun j => (hMask j).1, fun j => (hMask j).2]

omit [AddCommGroup G] [Fintype G] in
/-- The outgoing transfer leaves a prescribed reserve on each path edge. -/
theorem transferred_entry_lower (base : I → G → ℝ) (μ s : I → ℝ) (move : I → I → G → ℝ)
    (i : I) (x : G) {L ε margin : ℝ} (hL : 0 ≤ L) (hμ : ∀ j, 0 ≤ μ j) (hs : ∀ j, 0 ≤ s j)
    (hMass : 1 / 2 ≤ ∑ j, s j) (hMargin : margin ≤ 1 - (1 + ε) * (∑ j, s j))
    (hBase : μ i ≤ base i x) (hGain : ∀ j, 0 ≤ move j i x)
    (hCap : ∀ j, μ i * move i j x ≤ μ i * (1 + ε) - 2 * L) :
    margin * μ i + L ≤ transferredWeights base μ s move i x := by
  have hOutgoing : (∑ j, μ i * s j * move i j x) ≤ (μ i * (1 + ε) - 2 * L) * ∑ j, s j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right (hCap j) (hs j)
    simpa only [mul_right_comm (μ i)] using h
  have hIncoming : (0 : ℝ) ≤ ∑ j, μ j * s i * move j i x :=
    sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hμ j) (hs i)) (hGain j))
  have hRoom := mul_le_mul_of_nonneg_right hMargin (hμ i)
  have hLoad := mul_le_mul_of_nonneg_left hMass (show 0 ≤ 2 * L by positivity)
  unfold transferredWeights
  nlinarith only [hOutgoing, hIncoming, hRoom, hLoad, hBase]

end Lax902677Proofs.Compact

end

/-! ## Live Weights -/

section

/-! The initial live-edge weights and the mask used in the compact matching proof. -/

namespace Lax902677Proofs.Compact

open Finset
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def translateBack (columns : Finset G) (a : G) : Finset G := columns.image (· - a)

omit [Fintype G] in
@[simp] theorem translateBack_card (columns : Finset G) (a : G) :
    (translateBack columns a).card = columns.card :=
  Finset.card_image_of_injective _ sub_left_injective

omit [Fintype G] in
@[simp] theorem mem_translateBack {columns : Finset G} {a x : G} :
    x ∈ translateBack columns a ↔ x + a ∈ columns := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa using hy
  · intro hx
    exact mem_image.mpr ⟨x + a, hx, add_sub_cancel_right _ _⟩

def liveShiftRows (rows columns : Finset G) (a : G) : Finset G :=
  rows ∩ translateBack columns a

omit [Fintype G] in
@[simp] theorem mem_liveShiftRows {rows columns : Finset G} {a x : G} :
    x ∈ liveShiftRows rows columns a ↔ x ∈ rows ∧ x + a ∈ columns := by
  simp [liveShiftRows]

theorem liveShiftRows_bounds (rows columns : Finset G) (a : G) :
    rows.card + columns.card ≤ Fintype.card G + (liveShiftRows rows columns a).card ∧
      (liveShiftRows rows columns a).card ≤ rows.card := by
  have hUnion := card_le_univ (rows ∪ translateBack columns a)
  have hCount := card_union_add_card_inter rows (translateBack columns a)
  rw [translateBack_card, ← liveShiftRows] at hCount
  exact ⟨by omega, card_le_card inter_subset_left⟩

theorem common_liveShiftRows_deletions (rows columns : Finset G) (a b : G) {m : ℕ}
    (hRows : Fintype.card G - rows.card ≤ m) (hCols : Fintype.card G - columns.card ≤ m) :
    (univ \ (liveShiftRows rows columns a ∩ liveShiftRows rows columns b)).card ≤ 3 * m := by
  let deadRows := univ \ rows
  let deadA := univ \ translateBack columns a
  let deadB := univ \ translateBack columns b
  have h₀ : deadRows.card ≤ m := by simpa [deadRows, card_sdiff] using hRows
  have h₁ : deadA.card ≤ m := by simpa [deadA, card_sdiff] using hCols
  have h₂ : deadB.card ≤ m := by simpa [deadB, card_sdiff] using hCols
  have hSet : univ \ (liveShiftRows rows columns a ∩ liveShiftRows rows columns b) =
      deadRows ∪ (deadA ∪ deadB) := by
    ext x
    simp only [deadRows, deadA, deadB, liveShiftRows, mem_sdiff, mem_union, mem_inter, mem_univ, true_and]
    tauto
  rw [hSet]
  have hAB : (deadA ∪ deadB).card ≤ 2 * m := (card_union_le deadA deadB).trans (by omega)
  exact (card_union_le _ _).trans ((add_le_add h₀ hAB).trans (by omega))

noncomputable def initialLiveWeights (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (i : I) (x : G) : ℝ :=
  if x ∈ liveShiftRows rows columns (a i) then
    ((rows.card : ℝ) / (liveShiftRows rows columns (a i)).card) * μ i
  else 0

theorem initialLiveWeights_type_sum (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (i : I) (hLive : 0 < (liveShiftRows rows columns (a i)).card) :
    ∑ x, initialLiveWeights rows columns a μ i x = rows.card * μ i := by
  unfold initialLiveWeights
  rw [← sum_filter]
  have hEq : univ.filter (fun x => x ∈ liveShiftRows rows columns (a i)) =
      liveShiftRows rows columns (a i) := by ext; simp
  rw [hEq, sum_const, nsmul_eq_mul]
  have hPos : 0 < ((liveShiftRows rows columns (a i)).card : ℝ) := by exact_mod_cast hLive
  field_simp [hPos.ne']

theorem initialLiveWeights_entry_ge (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (i : I) (x : G) (hx : x ∈ liveShiftRows rows columns (a i)) (hμ : 0 ≤ μ i) :
    μ i ≤ initialLiveWeights rows columns a μ i x := by
  have hCard : 0 < ((liveShiftRows rows columns (a i)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)
  have hLe : ((liveShiftRows rows columns (a i)).card : ℝ) ≤ (rows.card : ℝ) := by
    exact_mod_cast (liveShiftRows_bounds rows columns (a i)).2
  rw [initialLiveWeights, if_pos hx]
  exact (one_mul (μ i)).symm.le.trans (mul_le_mul_of_nonneg_right ((one_le_div hCard).mpr hLe) hμ)

noncomputable def liveMoveMask (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (load : I → G → ℝ) (i j : I) (x : G) : ℝ :=
  if x ∈ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j) then
    2 * load i x / μ i
  else 1

omit [Fintype G] in
theorem liveMoveMask_bounds (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    (i j : I) (x : G) (hμ : 0 ≤ μ i) (hLoad : 0 ≤ load i x) (hCap : load i x ≤ μ i / 4) :
    liveMoveMask rows columns a μ load i j x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold liveMoveMask
  split_ifs
  · by_cases he : μ i = 0
    · simp [he]
    · have hp : 0 < μ i := lt_of_le_of_ne hμ (Ne.symm he)
      exact ⟨div_nonneg (mul_nonneg zero_le_two hLoad) hμ, (div_le_one hp).mpr (by linarith)⟩
  · norm_num

omit [Fintype G] in
theorem liveMoveMask_load (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    (i j : I) (x : G)
    (hx : x ∈ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j))
    (hLoad : 0 ≤ load i x) (hCap : load i x ≤ μ i / 4) :
    μ i * liveMoveMask rows columns a μ load i j x = 2 * load i x := by
  rw [liveMoveMask, if_pos hx]
  by_cases he : μ i = 0
  · have hZero : load i x = 0 := by rw [he] at hCap; linarith
    simp [he, hZero]
  · field_simp

theorem liveMoveMask_sum (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    (i j : I) {m : ℕ} {W : ℝ} (hW : 0 ≤ W) (hμ : 0 ≤ μ i) (hLoad : ∀ x, 0 ≤ load i x)
    (hTotal : ∑ x, load i x ≤ m * W * μ i)
    (hRows : Fintype.card G - rows.card ≤ m) (hCols : Fintype.card G - columns.card ≤ m) :
    ∑ x, liveMoveMask rows columns a μ load i j x ≤ 3 * (m : ℝ) + 2 * m * W := by
  let allowed := liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j)
  let bad := univ \ allowed
  have hBad : bad.card ≤ 3 * m := common_liveShiftRows_deletions rows columns (a i) (a j) hRows hCols
  have hPoint (x : G) : liveMoveMask rows columns a μ load i j x ≤
      (if x ∈ bad then (1 : ℝ) else 0) + (2 * load i x / μ i) := by
    by_cases hx : x ∈ allowed
    · have hn : x ∉ bad := fun hm => (mem_sdiff.mp hm).2 hx
      simp [liveMoveMask, allowed, hx, hn]
    · have hb : x ∈ bad := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      have hp : 0 ≤ 2 * load i x / μ i := div_nonneg (mul_nonneg zero_le_two (hLoad x)) hμ
      change (if x ∈ allowed then _ else _) ≤ _
      simp [hx, hb, hp]
  have hScore : 2 * (∑ x, load i x) / μ i ≤ 2 * (m : ℝ) * W := by
    by_cases he : μ i = 0
    · rw [he, div_zero]
      positivity
    · have hp : 0 < μ i := lt_of_le_of_ne hμ (Ne.symm he)
      exact (div_le_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_left hTotal zero_le_two])
  have hCount : (∑ x : G, if x ∈ bad then (1 : ℝ) else 0) = bad.card := by
    rw [← sum_filter, show univ.filter (fun x => x ∈ bad) = bad by ext; simp]
    simp
  refine (sum_le_sum (fun x _ => hPoint x)).trans ?_
  simp only [sum_add_distrib, hCount, ← sum_div, ← mul_sum]
  have hBad' : (bad.card : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hBad
  exact add_le_add hBad' hScore

noncomputable def liveMove (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (load : I → G → ℝ) (R : ℕ) (i j : I) (x : G) : ℝ :=
  taperMultiplier R (liveMoveMask rows columns a μ load i j) (a i - a j) x

theorem liveMove_taper_mean_le (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    {R m : ℕ} {W : ℝ} (hR : 0 < R) (hW : 0 ≤ W)
    (hμ : ∀ i, 0 ≤ μ i) (hLoad : ∀ i x, 0 ≤ load i x) (hCap : ∀ i x, load i x ≤ μ i / 4)
    (hTotal : ∀ i, ∑ x, load i x ≤ m * W * μ i)
    (hRows : Fintype.card G - rows.card ≤ m) (hCols : Fintype.card G - columns.card ≤ m) (i j : I) :
    taperMean R (liveMoveMask rows columns a μ load i j) (a i - a j) ≤
      (2 * (R : ℝ) + 1) * (3 * (m : ℝ) + 2 * m * W) / (Fintype.card G : ℝ) := by
  unfold taperMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hMask (y : G) := liveMoveMask_bounds rows columns a μ load i j y (hμ i) (hLoad i y) (hCap i y)
  exact (taper_sum_le hR hMask (a i - a j)).trans
    (mul_le_mul_of_nonneg_left (liveMoveMask_sum rows columns a μ load i j hW (hμ i)
      (hLoad i) (hTotal i) hRows hCols) (by positivity))

theorem liveMove_spec (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    {R : ℕ} {η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hHalf : η ≤ 1 / 2)
    (i j : I) (x : G) (hμ : 0 ≤ μ i) (hLoad : ∀ y, 0 ≤ load i y) (hCap : ∀ y, load i y ≤ μ i / 4)
    (hMean : taperMean R (liveMoveMask rows columns a μ load i j) (a i - a j) ≤ η) :
    (∑ y, liveMove rows columns a μ load R i j y) = (Fintype.card G : ℝ) ∧
      0 ≤ liveMove rows columns a μ load R i j x ∧
      (x ∉ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j) →
        liveMove rows columns a μ load R i j x = 0) ∧
      (x ∈ liveShiftRows rows columns (a i) →
        μ i * liveMove rows columns a μ load R i j x ≤ μ i * (1 + 2 * η) - 2 * load i x) ∧
      |liveMove rows columns a μ load R i j (x + (a i - a j)) - liveMove rows columns a μ load R i j x| ≤
        2 / (R : ℝ) := by
  let h := liveMoveMask rows columns a μ load i j
  let d := a i - a j
  let q := taperMean R h d
  let g := liveMove rows columns a μ load R i j
  have hMask (y : G) := liveMoveMask_bounds rows columns a μ load i j y hμ (hLoad y) (hCap y)
  have hq : q ≤ η := hMean
  have hqHalf : q ≤ 1 / 2 := hq.trans hHalf
  have hqOne : q < 1 := by linarith
  obtain ⟨hg, hZero, hUpper, hDiff⟩ := taperMultiplier_bounds hR hMask d x hqOne
  have hZero' (hx : x ∉ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j)) :
      g x = 0 := hZero (by simp [liveMoveMask, hx])
  refine ⟨taperMultiplier_sum hqOne, hg, hZero', ?_, ?_⟩
  · intro hx
    by_cases hj : x ∈ liveShiftRows rows columns (a j)
    · have hReserve := liveMoveMask_load rows columns a μ load i j x (mem_inter.mpr ⟨hx, hj⟩)
        (hLoad x) (hCap x)
      have hAux : q / (1 - q) ≤ 2 * η := by
        apply (div_le_iff₀ (sub_pos.mpr hqOne)).mpr
        have hb := mul_le_mul_of_nonneg_left hqHalf (show 0 ≤ 2 * η by positivity)
        linarith
      have hG : g x ≤ 1 - h x + 2 * η := hUpper.trans (add_le_add le_rfl hAux)
      have hProd := mul_le_mul_of_nonneg_left hG hμ
      change μ i * h x = _ at hReserve
      change μ i * g x ≤ _
      linarith
    · have hn : x ∉ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j) :=
        fun hm => hj (mem_inter.mp hm).2
      change μ i * g x ≤ _
      rw [hZero' hn, mul_zero]
      nlinarith [hCap x, hμ, mul_nonneg hμ hη]
  · apply hDiff.trans
    apply (div_le_iff₀ (sub_pos.mpr hqOne)).mpr
    have hb := mul_le_mul_of_nonneg_left hqHalf (by positivity : 0 ≤ 2 / (R : ℝ))
    have he : (2 : ℝ) / R = 2 * (1 / (R : ℝ)) := by ring
    rw [he] at hb ⊢
    linarith

end Lax902677Proofs.Compact

end

/-! ## Flow Support -/

section

/-! Live-edge support of both the initial weights and the path corrections. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades DenseExact
open scoped BigOperators

variable {G I R C : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]

def isLiveEdge (rows columns : Finset G) : Edge I G → Prop
  | .positive _ x y | .negative _ x y => x ∈ rows ∧ y ∈ columns

omit [Fintype I] in
theorem edgeContribution_zero_off_live
    (rows columns : Finset G) (shift : I → G) (e : Edge I G)
    (he : e.valid shift) (hLive : isLiveEdge rows columns e) {i : I} {x : G}
    (hx : x ∉ liveShiftRows rows columns (shift i)) : edgeContribution i x e = 0 := by
  have hNot (j : I) (r c : G) (hEdge : r + shift j = c) (hBoth : r ∈ rows ∧ c ∈ columns) :
      ¬ (j = i ∧ r = x) := by
    rintro ⟨rfl, rfl⟩
    apply hx
    exact mem_inter.mpr ⟨hBoth.1, mem_image.mpr ⟨c, hBoth.2, by rw [← hEdge, add_sub_cancel_right]⟩⟩
  cases e with
  | positive j r c => exact if_neg (hNot j r c he hLive)
  | negative j r c => exact if_neg (hNot j r c he hLive)

omit [Fintype I] in
theorem pathLoad_zero_off_live (rows columns : Finset G) (shift : I → G)
    (path : List (Edge I G)) (hLegal : ∀ e ∈ path, e.valid shift)
    (hLive : ∀ e ∈ path, isLiveEdge rows columns e) {i : I} {x : G}
    (hx : x ∉ liveShiftRows rows columns (shift i)) : pathLoad path i x = 0 := by
  induction path with
  | nil => rfl
  | cons e rest ih =>
    have hEdge := edgeContribution_zero_off_live rows columns shift e (hLegal e (List.mem_cons_self ..))
      (hLive e (List.mem_cons_self ..)) hx
    change |edgeContribution i x e| + pathLoad rest i x = 0
    rw [hEdge, abs_zero, zero_add]
    exact ih (fun e he => hLegal e (List.mem_cons_of_mem _ he)) (fun e he => hLive e (List.mem_cons_of_mem _ he))

variable [Fintype R] [Fintype C] {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

omit [Fintype I] in
theorem MarginPathFamily.meanLoad_zero_off_live (P : MarginPathFamily shift row col Sample)
    (rows columns : Finset G) (hLive : ∀ z s e, e ∈ P.path z s → isLiveEdge rows columns e)
    (z : Sum R C) {i : I} {x : G} (hx : x ∉ liveShiftRows rows columns (shift i)) :
    P.meanLoad z i x = 0 := by
  unfold MarginPathFamily.meanLoad
  have hPath (p : Sample z) :=
    pathLoad_zero_off_live rows columns shift (P.path z p) (P.valid z p) (hLive z p) hx
  simp_rw [hPath, FiniteLaw.expect_const]

omit [Fintype I] in
theorem MarginPathFamily.correction_zero_off_live (P : MarginPathFamily shift row col Sample)
    (rows columns : Finset G) (hLive : ∀ z s e, e ∈ P.path z s → isLiveEdge rows columns e)
    (f : R → ℝ) (g : C → ℝ) {i : I} {x : G} (hx : x ∉ liveShiftRows rows columns (shift i)) :
    P.correction f g i x = 0 := by
  have hLoad (z : Sum R C) : P.meanLoad z i x = 0 := P.meanLoad_zero_off_live rows columns hLive z hx
  have h := P.abs_correction_le f g i x
  simp only [hLoad, mul_zero, sum_const_zero, add_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end Lax902677Proofs.Compact

end

/-! ## Type Fixed Point -/

section

/-! The contraction which makes the corrected type counts exact. -/

namespace Lax902677Proofs.Compact

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I]

def typeBox (θ ε : I → ℝ) : Set (PiLp 1 (fun _ : I => ℝ)) :=
  {β | (∑ i, β i) = ∑ i, θ i ∧ ∀ i, |β i - θ i| ≤ ε i}

private theorem typeBox_closed (θ ε : I → ℝ) : IsClosed (typeBox θ ε) := by
  let total (β : PiLp 1 (fun _ : I => ℝ)) := ∑ i, β i
  let strip (i : I) := {β : PiLp 1 (fun _ : I => ℝ) | |β i - θ i| ≤ ε i}
  have ht : Continuous total := continuous_finsetSum _ (fun i _ => PiLp.continuous_apply 1 (fun _ : I => ℝ) i)
  have hs (i : I) : IsClosed (strip i) :=
    isClosed_le (((PiLp.continuous_apply 1 (fun _ : I => ℝ) i).sub continuous_const).abs) continuous_const
  have hEq : typeBox θ ε = {β | total β = total (WithLp.toLp 1 θ)} ∩ ⋂ i, strip i := by
    ext β
    simp [typeBox, total, strip]
  rw [hEq]
  exact (isClosed_eq ht continuous_const).inter (isClosed_iInter hs)

private theorem l1_dist (β γ : PiLp 1 (fun _ : I => ℝ)) :
    dist β γ = ∑ i, |β i - γ i| := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp [Real.dist_eq]

/-- If the matrix construction returns mass close to the requested type
vector, with a contracting correction term, one request has exactly the
desired output type vector. -/
theorem exists_exact_type_vector (θ ε : I → ℝ) (y : (I → ℝ) → (I → ℝ))
    (hRadius : ∀ i, 0 ≤ ε i) {K : NNReal} (hK : K < 1)
    (hSum : ∀ β ∈ typeBox θ ε, (∑ i, y (fun j => β j) i) = ∑ i, θ i)
    (hError : ∀ β ∈ typeBox θ ε, ∀ i, |β i - y (fun j => β j) i| ≤ ε i)
    (hContract : ∀ β ∈ typeBox θ ε, ∀ γ ∈ typeBox θ ε,
      (∑ i, |(β i - y (fun j => β j) i) - (γ i - y (fun j => γ j) i)|) ≤
        (K : ℝ) * ∑ i, |β i - γ i|) :
    ∃ β ∈ typeBox θ ε, ∀ i, y (fun j => β j) i = θ i := by
  let T (β : PiLp 1 (fun _ : I => ℝ)) := WithLp.toLp 1 (fun i => β i + θ i - y (fun j => β j) i)
  have hMap : Set.MapsTo T (typeBox θ ε) (typeBox θ ε) := by
    intro β hβ
    have hTotal : (∑ i, β i) = ∑ i, θ i := hβ.1
    constructor
    · change (∑ i, (β i + θ i - y (fun j => β j) i)) = ∑ i, θ i
      rw [sum_sub_distrib, sum_add_distrib, hTotal, hSum β hβ, add_sub_cancel_right]
    · intro i
      have hEq : β i + θ i - y (fun j => β j) i - θ i = β i - y (fun j => β j) i := by ring
      change |β i + θ i - y (fun j => β j) i - θ i| ≤ ε i
      rw [hEq]
      exact hError β hβ i
  have hBanach : ContractingWith K (hMap.restrict T (typeBox θ ε) (typeBox θ ε)) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul (fun β γ => ?_)⟩
    change dist (T β.val) (T γ.val) ≤ (K : ℝ) * dist β.val γ.val
    rw [l1_dist, l1_dist]
    refine le_trans ?_ (hContract β.val β.property γ.val γ.property)
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    change |(β.val i + θ i - y (fun j => β.val j) i) - (γ.val i + θ i - y (fun j => γ.val j) i)| = _
    congr 1
    ring
  let initial := WithLp.toLp 1 θ
  have hInitial : initial ∈ typeBox θ ε := by
    exact ⟨rfl, fun i => by simpa [initial] using hRadius i⟩
  obtain ⟨β, hβ, hFixed, _, _⟩ := ContractingWith.exists_fixedPoint' (typeBox_closed θ ε).isComplete
    hMap hBanach hInitial (edist_ne_top _ _)
  refine ⟨β, hβ, fun i => ?_⟩
  have hEq := congrArg (fun b : PiLp 1 (fun _ : I => ℝ) => b i) hFixed.eq
  change β i + θ i - y (fun j => β j) i = β i at hEq
  linarith

end Lax902677Proofs.Compact

end

/-! ## Balanced Weights -/

section

/-! Passing from tapered weights to weights with exact row and column margins. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades
open scoped BigOperators

variable {G I R C : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I]
variable [Fintype R] [Fintype C] {shift : I → G} {row : R → G} {col : C → G}
variable {Sample : Sum R C → Type*} [∀ z, Fintype (Sample z)]

noncomputable def rowMargin (M : I → G → ℝ) (x : G) : ℝ := ∑ i, M i x

noncomputable def columnMargin (shift : I → G) (M : I → G → ℝ) (y : G) : ℝ :=
  ∑ i, M i (y - shift i)

noncomputable def MarginPathFamily.balancedWeights (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (i : I) (x : G) : ℝ :=
  M i x + P.correction (fun r => rowMargin M (row r) - 1) (fun c => columnMargin shift M (col c) - 1) i x

theorem MarginPathFamily.balancedWeights_row (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (hRow : Function.Injective row)
    (hTotal : ∑ r : R, rowMargin M (row r) = (Fintype.card R : ℝ)) (r : R) :
    rowMargin (P.balancedWeights M) (row r) = 1 := by
  have hZero : ∑ r : R, (rowMargin M (row r) - 1) = 0 := by
    simp [sum_sub_distrib, hTotal]
  unfold rowMargin MarginPathFamily.balancedWeights
  rw [sum_add_distrib, P.correction_row_sum _ hZero hRow]
  simp [rowMargin]

theorem MarginPathFamily.balancedWeights_column (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (hCol : Function.Injective col)
    (hTotal : ∑ c : C, columnMargin shift M (col c) = (Fintype.card C : ℝ)) (c : C) :
    columnMargin shift (P.balancedWeights M) (col c) = 1 := by
  have hZero : ∑ c : C, (columnMargin shift M (col c) - 1) = 0 := by
    simp [sum_sub_distrib, hTotal]
  unfold columnMargin MarginPathFamily.balancedWeights
  rw [sum_add_distrib, P.correction_column_sum _ hZero hCol]
  simp [columnMargin]

theorem MarginPathFamily.balancedWeights_off_live (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (rows columns : Finset G)
    (hPath : ∀ z p e, e ∈ P.path z p → isLiveEdge rows columns e)
    (hSupports : ∀ i x, x ∉ liveShiftRows rows columns (shift i) → M i x = 0)
    {i : I} {x : G} (hx : x ∉ liveShiftRows rows columns (shift i)) :
    P.balancedWeights M i x = 0 := by
  simp only [MarginPathFamily.balancedWeights, hSupports i x hx, P.correction_zero_off_live rows columns hPath _ _ hx,
    add_zero]

section TypeTotals

variable [Fintype G]

noncomputable def MarginPathFamily.normalizedTypeMass (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (i : I) : ℝ :=
  (∑ x, P.balancedWeights M i x) / (Fintype.card G : ℝ)

omit [DecidableEq G] in
private theorem group_card_pos : 0 < (Fintype.card G : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem MarginPathFamily.type_mass_change (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (β : I → ℝ) (i : I)
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i) :
    P.normalizedTypeMass M i - β i =
      (∑ x, P.correction (fun r => rowMargin M (row r) - 1)
        (fun c => columnMargin shift M (col c) - 1) i x) / (Fintype.card G : ℝ) := by
  unfold MarginPathFamily.normalizedTypeMass MarginPathFamily.balancedWeights
  rw [sum_add_distrib, hMass, add_div]
  have hn : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (group_card_pos (G := G))
  rw [mul_comm ((Fintype.card G : ℝ)) (β i), mul_div_cancel_right₀ _ hn]
  ring

theorem MarginPathFamily.type_mass_error (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (β : I → ℝ) (i : I) {E : ℝ}
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i)
    (hError : (∑ x, |P.correction (fun r => rowMargin M (row r) - 1)
      (fun c => columnMargin shift M (col c) - 1) i x|) ≤ (Fintype.card G : ℝ) * E) :
    |β i - P.normalizedTypeMass M i| ≤ E := by
  rw [abs_sub_comm, P.type_mass_change M β i hMass, abs_div, abs_of_pos (group_card_pos (G := G))]
  apply (div_le_iff₀ (group_card_pos (G := G))).mpr
  exact (abs_sum_le_sum_abs _ _).trans (by simpa only [mul_comm] using hError)

omit [AddCommGroup G] in
theorem sum_supported_rows (row : R → G) (hRow : Function.Injective row) (f : G → ℝ)
    (hOutside : ∀ x ∉ (univ : Finset R).image row, f x = 0) :
    ∑ x, f x = ∑ r, f (row r) := by
  calc
    _ = ∑ x ∈ (univ : Finset R).image row, f x :=
      (sum_subset (subset_univ _) (fun x _ h => hOutside x h)).symm
    _ = _ := sum_image hRow.injOn

theorem MarginPathFamily.normalizedTypeMass_total (P : MarginPathFamily shift row col Sample)
    (M : I → G → ℝ) (hRow : Function.Injective row)
    (hTotal : ∑ r : R, rowMargin M (row r) = (Fintype.card R : ℝ))
    (hSupport : ∀ i x, x ∉ (univ : Finset R).image row → P.balancedWeights M i x = 0) :
    (∑ i, P.normalizedTypeMass M i) = (Fintype.card R : ℝ) / Fintype.card G := by
  unfold MarginPathFamily.normalizedTypeMass
  rw [← sum_div]
  apply congrArg (fun z : ℝ => z / (Fintype.card G : ℝ))
  have hRows (i : I) := sum_supported_rows row hRow (P.balancedWeights M i) (hSupport i)
  simp_rw [hRows]
  rw [sum_comm]
  change (∑ r : R, rowMargin (P.balancedWeights M) (row r)) = _
  simp only [P.balancedWeights_row M hRow hTotal, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem MarginPathFamily.normalized_change_difference (P : MarginPathFamily shift row col Sample)
    (M M' : I → G → ℝ) (β γ : I → ℝ) (i : I)
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i)
    (hMass' : ∑ x, M' i x = (Fintype.card G : ℝ) * γ i) :
    (β i - P.normalizedTypeMass M i) - (γ i - P.normalizedTypeMass M' i) =
      -(∑ x, P.correction (fun r => rowMargin M (row r) - rowMargin M' (row r))
        (fun c => columnMargin shift M (col c) - columnMargin shift M' (col c)) i x) / (Fintype.card G : ℝ) := by
  rw [show (β i - P.normalizedTypeMass M i) - (γ i - P.normalizedTypeMass M' i) =
    -((P.normalizedTypeMass M i - β i) - (P.normalizedTypeMass M' i - γ i)) by ring]
  rw [P.type_mass_change M β i hMass, P.type_mass_change M' γ i hMass', ← sub_div, neg_div, ← sum_sub_distrib]
  apply congrArg (fun z : ℝ => -(z / (Fintype.card G : ℝ)))
  apply sum_congr rfl
  intro x _
  rw [P.correction_sub]
  simp only [sub_sub_sub_cancel_right]

theorem MarginPathFamily.normalized_type_response_bound (P : MarginPathFamily shift row col Sample)
    (M M' : I → G → ℝ) (β γ μ : I → ℝ) (i : I) {err H : ℝ} (hErr : 0 ≤ err)
    (hMass : ∑ x, M i x = (Fintype.card G : ℝ) * β i)
    (hMass' : ∑ x, M' i x = (Fintype.card G : ℝ) * γ i)
    (hRow : ∀ r, rowMargin M (row r) = rowMargin M' (row r))
    (hColumn : ∀ c, |columnMargin shift M (col c) - columnMargin shift M' (col c)| ≤ err)
    (hLoad : ∀ x, (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i) :
    |(β i - P.normalizedTypeMass M i) - (γ i - P.normalizedTypeMass M' i)| ≤ err * H * μ i := by
  let f (r : R) := rowMargin M (row r) - rowMargin M' (row r)
  let g (c : C) := columnMargin shift M (col c) - columnMargin shift M' (col c)
  have hf (r : R) : |f r| ≤ 0 + err := by simp [f, hRow, hErr]
  have hg (c : C) : |g c| ≤ 0 + err := by exact (zero_add err).symm ▸ hColumn c
  rw [P.normalized_change_difference M M' β γ i hMass hMass', abs_div, abs_neg,
    abs_of_pos (group_card_pos (G := G))]
  change |∑ x, P.correction f g i x| / (Fintype.card G : ℝ) ≤ _
  apply (div_le_iff₀ (group_card_pos (G := G))).mpr
  apply (abs_sum_le_sum_abs _ _).trans
  have hPoint (x : G) : |P.correction f g i x| ≤ err * H * μ i := by
    have h := P.correction_bound_with_reserve f g (fun _ => 0) (fun _ => 0) i x hf hg
    simp only [zero_mul, sum_const_zero, add_zero, zero_add] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hLoad x) hErr).trans_eq (by ring))
  exact (sum_le_sum (fun x _ => hPoint x)).trans_eq (by simp [mul_comm])

/-- The compact fixed-point step applied to the corrected edge weights.
The hypotheses are the type totals before correction, the absolute correction
budget, and the sensitivity of the column excesses. -/
theorem MarginPathFamily.exists_balanced_exact_types (P : MarginPathFamily shift row col Sample)
    (base : (I → ℝ) → I → G → ℝ) (θ ε μ : I → ℝ) {H J : ℝ} {K : NNReal}
    (hRadius : ∀ i, 0 ≤ ε i) (hJ : 0 ≤ J) (hK : K < 1) (hKH : (K : ℝ) = J * H)
    (hμ : ∑ i, μ i = 1)
    (hCenter : ∑ i, θ i = (Fintype.card R : ℝ) / Fintype.card G)
    (hRow : Function.Injective row)
    (hLoad : ∀ i x, (∑ r : R, P.meanLoad (.inl r) i x) + ∑ c : C, P.meanLoad (.inr c) i x ≤ H * μ i)
    (hMass : ∀ β ∈ typeBox θ ε, ∀ i, ∑ x, base (fun j => β j) i x = (Fintype.card G : ℝ) * β i)
    (hTotal : ∀ β ∈ typeBox θ ε, ∑ r : R, rowMargin (base (fun j => β j)) (row r) = (Fintype.card R : ℝ))
    (hSupport : ∀ β ∈ typeBox θ ε, ∀ i x, x ∉ (univ : Finset R).image row →
      P.balancedWeights (base (fun j => β j)) i x = 0)
    (hError : ∀ β ∈ typeBox θ ε, ∀ i, (∑ x,
      |P.correction (fun r => rowMargin (base (fun j => β j)) (row r) - 1)
        (fun c => columnMargin shift (base (fun j => β j)) (col c) - 1) i x|) ≤ (Fintype.card G : ℝ) * ε i)
    (hRowSame : ∀ β ∈ typeBox θ ε, ∀ γ ∈ typeBox θ ε, ∀ r,
      rowMargin (base (fun j => β j)) (row r) = rowMargin (base (fun j => γ j)) (row r))
    (hColumn : ∀ β ∈ typeBox θ ε, ∀ γ ∈ typeBox θ ε, ∀ c,
      |columnMargin shift (base (fun j => β j)) (col c) - columnMargin shift (base (fun j => γ j)) (col c)| ≤
        J * ∑ i, |β i - γ i|) :
    ∃ β ∈ typeBox θ ε, ∀ i, P.normalizedTypeMass (base (fun j => β j)) i = θ i := by
  apply exists_exact_type_vector θ ε (fun β => P.normalizedTypeMass (base β)) hRadius hK
  · intro β hβ
    exact (P.normalizedTypeMass_total _ hRow (hTotal β hβ) (hSupport β hβ)).trans hCenter.symm
  · intro β hβ i
    exact P.type_mass_error _ _ i (hMass β hβ i) (hError β hβ i)
  · intro β hβ γ hγ
    let e := J * ∑ j, |β j - γ j|
    have he : 0 ≤ e := mul_nonneg hJ (sum_nonneg (fun _ _ => abs_nonneg _))
    have hPoint (i : I) := P.normalized_type_response_bound _ _ _ _ μ i he
      (hMass β hβ i) (hMass γ hγ i) (hRowSame β hβ γ hγ) (hColumn β hβ γ hγ) (hLoad i)
    refine (sum_le_sum (fun i _ => hPoint i)).trans_eq ?_
    rw [← mul_sum, hμ, mul_one, hKH]
    dsimp [e]
    ring

end TypeTotals

end Lax902677Proofs.Compact

end
