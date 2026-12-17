import Lax902677Proofs.QuotaReduction
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds

/-! ## Quota Bound -/

section

/-! The quantitative bounded-prefix reduction for the compact manuscript. -/

namespace Lax902677Proofs.Compact

open Filter Finset SortedQuotas ActiveMass
open scoped BigOperators Topology

noncomputable def denseExponent : ℝ := 1 / 10 ^ (9 : ℕ)

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ) ^ (denseExponent / 100)

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

theorem dense_cutoff {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / scale n ^ (100 : ℕ) = (n : ℝ) ^ (1 - denseExponent) := by
  have hPos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hExp : (denseExponent / 100) * ((100 : ℕ) : ℝ) = denseExponent := by ring
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul hPos.le, hExp, Real.rpow_sub hPos, Real.rpow_one]

/-- A tree can use either dense completion or completion from a large suffix quota. -/
def DenseCompletion : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
  (n : ℝ) ^ (1 - denseExponent) ≤ (nonleaves G).card →
  ∃ label : Fin n → ZMod n, IsRainbowBijection G label

def FlatQuotaCompletion : Prop := ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
  (nonleaves G).card ≤ (n : ℝ) / scale n ^ (100 : ℕ) →
  (∃ j ≥ K, (n : ℝ) / scale n ≤ ((j + 1 : ℕ) : ℝ) * raw G j) →
  ∃ label : Fin n → ZMod n, IsRainbowBijection G label

theorem harmonic_tail_quota {n K : ℕ} (G : SimpleGraph (Fin n)) {w : ℝ} (hw : 0 < w)
    (hTail : ∀ j ≥ K, ((j + 1 : ℕ) : ℝ) * raw G j ≤ (n : ℝ) / w) :
    (∑ j ∈ (range n).filter (K ≤ ·), (raw G j : ℝ)) ≤ ((n : ℝ) / w) * (1 + Real.log n) := by
  calc
    _ ≤ ∑ j ∈ (range n).filter (K ≤ ·), ((n : ℝ) / w) * ((j + 1 : ℕ) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hPos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hPos, mul_comm]
      exact hTail j (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ range n, ((n : ℝ) / w) * ((j + 1 : ℕ) : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = ((n : ℝ) / w) * (harmonic n : ℝ) := by
      simp only [mul_sum, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)

/-- For counterexamples to both sufficient patterns the exceptional vertices
are bounded by the harmonic sum term plus the number of nonleaves. -/
theorem normalized_prefix_deficiency {n K : ℕ} (hn : 0 < n) (hK : K ≤ n)
    (G : SimpleGraph (Fin n))
    (hSparse : (nonleaves G).card ≤ (n : ℝ) / scale n ^ (100 : ℕ))
    (hTail : ∀ j ≥ K, ((j + 1 : ℕ) : ℝ) * raw G j ≤ (n : ℝ) / scale n) :
    1 - ∑ j ∈ range K, normalized G j ≤
      1 / scale n ^ (100 : ℕ) + (1 + Real.log n) / scale n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let tail := (range n).filter (K ≤ ·)
  have hHead : (range n).filter (· < K) = range K := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hSplit := sum_filter_add_sum_filter_not (range n) (· < K) (fun j => (raw G j : ℝ))
  rw [hHead] at hSplit
  simp only [not_lt] at hSplit
  change (∑ j ∈ range K, (raw G j : ℝ)) + (∑ j ∈ tail, (raw G j : ℝ)) = _ at hSplit
  have hTot : (∑ j ∈ range n, (raw G j : ℝ)) + (nonleaves G).card = (n : ℝ) := by
    exact_mod_cast raw_sum_add_nonleaves G
  have hBound := harmonic_tail_quota G (scale_pos hn) hTail
  change (∑ j ∈ tail, (raw G j : ℝ)) ≤ _ at hBound
  have hTailTotal : (n : ℝ) - (∑ j ∈ range K, (raw G j : ℝ)) ≤
      (n : ℝ) / scale n ^ (100 : ℕ) + ((n : ℝ) / scale n) * (1 + Real.log n) := by
    linarith [hSplit, hTot, hBound, hSparse]
  simp only [normalized, ← sum_div]
  calc
    _ = ((n : ℝ) - ∑ j ∈ range K, (raw G j : ℝ)) / (n : ℝ) := by
      rw [sub_div, div_self hn'.ne']
    _ ≤ ((n : ℝ) / scale n ^ (100 : ℕ) + ((n : ℝ) / scale n) * (1 + Real.log n)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hTailTotal hn'.le
    _ = _ := by field_simp [hn'.ne', (scale_pos hn).ne']

theorem prefix_mass_converges (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion) :
    ∃ K : ℕ, ∀ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) →
      Tendsto (fun i => ∑ j ∈ range K, normalized (T i).graph j) atTop (𝓝 1) := by
  obtain ⟨N₁, hd⟩ := hDense
  obtain ⟨K, N₂, hf⟩ := hFlat
  refine ⟨K, ?_⟩
  intro T hStrict
  have hSize := hStrict.tendsto_atTop
  have hCast : Tendsto (fun i => ((T i).order : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hSize
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  have hScale : Tendsto (fun i => scale (T i).order) atTop atTop :=
    (tendsto_rpow_atTop hExponent).comp hCast
  have hLog : Tendsto (fun i => Real.log (T i).order / scale (T i).order) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hExponent).tendsto_div_nhds_zero.comp hCast
  have hInv : Tendsto (fun i => 1 / scale (T i).order) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hScale
  have hSmall₁ : Tendsto (fun i => 1 / scale (T i).order ^ (100 : ℕ)) atTop (𝓝 0) := by
    convert hInv.pow 100 using 1
    · funext i
      rw [one_div, one_div, inv_pow]
    · rw [zero_pow (by norm_num : (100 : ℕ) ≠ 0)]
  have hSmall₂ : Tendsto (fun i => (1 + Real.log (T i).order) / scale (T i).order) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hInv.add hLog
  have hBounds : ∀ᶠ i in atTop,
      1 - ∑ j ∈ range K, normalized (T i).graph j ≤
        1 / scale (T i).order ^ (100 : ℕ) + (1 + Real.log (T i).order) / scale (T i).order := by
    filter_upwards [hSize.eventually_ge_atTop N₁, hSize.eventually_ge_atTop N₂,
      hSize.eventually_ge_atTop K] with i hi₁ hi₂ hiK
    have hi : 0 < (T i).order := by have := (T i).atLeastTwo; omega
    have hSparse : (nonleaves (T i).graph).card ≤ (T i).order / scale (T i).order ^ (100 : ℕ) := by
      rw [dense_cutoff hi]
      exact le_of_not_ge (fun h => (T i).noRainbow (hd _ hi₁ _ (T i).tree h))
    apply normalized_prefix_deficiency hi hiK _ hSparse
    intro j hj
    exact le_of_not_ge (fun h => (T i).noRainbow (hf _ hi₂ _ (T i).tree hSparse ⟨j, hj, h⟩))
  have hDiff : Tendsto (fun i => 1 - ∑ j ∈ range K, normalized (T i).graph j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hSmall₁.add hSmall₂) _ hBounds
    exact Eventually.of_forall (fun i => sub_nonneg.mpr (normalized_mass_le_one _ _))
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hDiff
  simpa only [sub_zero, sub_sub_cancel] using this

end Lax902677Proofs.Compact

end

/-! ## Palette Scales -/

section

/-! The compact manuscript's actual radix and asymptotic palette scales. -/

namespace Lax902677Proofs.Compact

open Filter Asymptotics
open scoped Topology

set_option maxRecDepth 8192

@[irreducible] def paletteDimension : ℕ := 100000000000

noncomputable def paletteRadix (n : ℕ) : ℕ := ⌊scale n⌋₊ + 1

theorem palette_scale_pow (n : ℕ) : scale n ^ paletteDimension = n := by
  have hExponent : (denseExponent / 100) * (paletteDimension : ℝ) = 1 := by
    norm_num [denseExponent, paletteDimension]
  rw [scale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hExponent, Real.rpow_one]

theorem palette_radix_bound (n : ℕ) : (paletteRadix n : ℝ) ≤ scale n + 1 := by
  unfold paletteRadix
  push_cast
  exact add_le_add (Nat.floor_le (show 0 ≤ scale n by unfold scale; positivity)) le_rfl

theorem palette_radix_power (n : ℕ) : n < paletteRadix n ^ paletteDimension := by
  have hRadix : scale n < (paletteRadix n : ℝ) := by
    simpa only [paletteRadix, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (scale n)
  have hNe : paletteDimension ≠ 0 := by norm_num [paletteDimension]
  have hScale : 0 ≤ scale n := by unfold scale; positivity
  have hCompare (k : ℕ) (hk : k ≠ 0) : (scale n) ^ k < (paletteRadix n : ℝ) ^ k :=
    pow_lt_pow_left₀ hRadix hScale hk
  have h := hCompare paletteDimension hNe
  rw [palette_scale_pow] at h
  exact_mod_cast h

theorem tendsto_palette_scale : Tendsto scale atTop atTop := by
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  exact (tendsto_rpow_atTop hExponent).comp tendsto_natCast_atTop_atTop

theorem eventually_palette_log_bound : ∀ᶠ n : ℕ in atTop, Real.log (8 * (n : ℝ)) ≤ scale n := by
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / scale n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hExponent).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hHalf : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / scale n ≤ 1 / 2 :=
    (hLog.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hLarge : ∀ᶠ n : ℕ in atTop, 2 * Real.log 8 ≤ scale n :=
    (tendsto_atTop.mp tendsto_palette_scale) _
  filter_upwards [hHalf, hLarge, eventually_ge_atTop (1 : ℕ)] with n h₁ h₂ hn
  have hPos := scale_pos (zero_lt_one.trans_le hn)
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by exact_mod_cast (show n ≠ 0 by omega))]
  have hLn := (div_le_iff₀ hPos).mp h₁
  linarith

theorem eventually_palette_walk_length : ∀ᶠ n : ℕ in atTop,
    ((2 + 4 * paletteDimension * (paletteRadix n - 1) : ℕ) : ℝ) ≤ scale n ^ 2 := by
  have hLarge : ∀ᶠ n : ℕ in atTop, (4 * (paletteDimension : ℝ) + 2) ≤ scale n :=
    (tendsto_atTop.mp tendsto_palette_scale) _
  filter_upwards [hLarge] with n hn
  have hRadix : ((paletteRadix n - 1 : ℕ) : ℝ) ≤ scale n := by
    rw [paletteRadix, Nat.add_sub_cancel]
    exact Nat.floor_le (by unfold scale; positivity)
  have hDim : 0 ≤ (paletteDimension : ℝ) := Nat.cast_nonneg _
  push_cast
  calc
    _ ≤ 2 + 4 * (paletteDimension : ℝ) * scale n := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ scale n by linarith)]

theorem palette_log_ratio {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / Real.log (scale n) = paletteDimension := by
  have h := congrArg Real.log (palette_scale_pow n)
  rw [Real.log_pow] at h
  have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hne : Real.log (scale n) ≠ 0 := by
    intro he
    rw [he, mul_zero] at h
    exact hpos.ne' h.symm
  exact (div_eq_iff hne).mpr h.symm

theorem palette_probe_failure_bound {Q : Type*} [Fintype Q] {n D : ℕ}
    (hn : 0 < n) (hCount : Fintype.card Q ≤ D * n ^ 2) :
    (∑ _p : Q, Real.exp (-(4 * Real.log (n : ℝ)))) ≤ (D : ℝ) / (n : ℝ) ^ 2 := by
  have hPos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLog : Real.log ((n : ℝ) ^ 4) = 4 * Real.log (n : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have hExp : Real.exp (-(4 * Real.log (n : ℝ))) = 1 / (n : ℝ) ^ 4 := by
    rw [Real.exp_neg, ← hLog, Real.exp_log (pow_pos hPos _), one_div]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hExp, mul_one_div]
  apply (div_le_iff₀ (pow_pos hPos 4)).mpr
  calc
    _ ≤ (D : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hCount
    _ = _ := by field_simp [hPos.ne']

theorem eventually_palette_increment_budget : ∀ᶠ n : ℕ in atTop,
    8 * (paletteDimension * (paletteRadix n * (2 * paletteRadix n + 1) * paletteRadix n)) ≤ n := by
  filter_upwards [(tendsto_atTop.mp tendsto_palette_scale) (160 * (paletteDimension : ℝ))] with n hW
  let w := scale n
  let r : ℝ := paletteRadix n
  have hD : 4 ≤ paletteDimension := by norm_num [paletteDimension]
  have hD' : (4 : ℝ) ≤ paletteDimension := by exact_mod_cast hD
  have hw : 1 ≤ w := by dsimp only [w]; linarith
  have hr : r ≤ 2 * w := (palette_radix_bound n).trans (by dsimp only [w]; linarith)
  have hr₀ : 0 ≤ r := Nat.cast_nonneg _
  have hPower : (160 * (paletteDimension : ℝ)) ≤ w ^ (paletteDimension - 3) :=
    hW.trans ((pow_one w).symm.le.trans (pow_le_pow_right₀ hw (show 1 ≤ paletteDimension - 3 by omega)))
  have hTarget : 8 * ((paletteDimension : ℝ) * (r * (2 * r + 1) * r)) ≤ n := calc
    _ ≤ 8 * ((paletteDimension : ℝ) * ((2 * w) * (5 * w) * (2 * w))) := by
      have h : 2 * r + 1 ≤ 5 * w := by linarith
      gcongr
    _ = (160 * (paletteDimension : ℝ)) * w ^ 3 := by ring
    _ ≤ w ^ (paletteDimension - 3) * w ^ 3 := mul_le_mul_of_nonneg_right hPower (by positivity)
    _ = n := by rw [← pow_add, Nat.sub_add_cancel (by omega), palette_scale_pow]
  dsimp only [r] at hTarget
  exact_mod_cast hTarget

theorem eventually_palette_catalogue_cost (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ H ≤ n,
      K * (paletteRadix n : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ scale n ^ 2 / 64 := by
  let A := 256 * (K + 1)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hExponent : 0 < denseExponent / 100 := by unfold denseExponent; positivity
  have hLog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / scale n) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hExponent).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hSmall := hLog.eventually (eventually_le_nhds (div_pos hlog2 hA))
  have hLarge : ∀ᶠ n : ℕ in atTop, max 1 (2 * A) ≤ scale n :=
    (tendsto_atTop.mp tendsto_palette_scale) _
  filter_upwards [hSmall, hLarge, eventually_ge_atTop (1 : ℕ)] with n hSmall hw hn H hH
  let w := scale n
  have hw₁ : 1 ≤ w := (le_max_left _ _).trans hw
  have hw₀ : 0 < w := zero_lt_one.trans_le hw₁
  have hWlarge : 2 * A ≤ w := (le_max_right _ _).trans hw
  have hRadix : (paletteRadix n : ℝ) ≤ 2 * w := (palette_radix_bound n).trans (by linarith)
  have hLog2 : (Nat.log 2 H : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2 ^ Nat.log 2 H ≤ n from by
      by_cases h : H = 0
      · simpa [h] using hn
      · exact (Nat.pow_log_le_self 2 h).trans hH)
  have hLogN : Real.log (n : ℝ) ≤ Real.log 2 / A * w := (div_le_iff₀ hw₀).mp hSmall
  have hDim : (Nat.log 2 H : ℝ) ≤ w / A := by
    apply (le_div_iff₀ hA).mpr
    have he : Real.log 2 / A * w = w / A * Real.log 2 := by ring
    rw [he] at hLogN
    have h := (mul_le_mul_iff_left₀ hlog2).mp (by
      simpa only [mul_comm (Real.log 2)] using hLog2.trans hLogN)
    exact (le_div_iff₀ hA).mp h
  have hTwo : (2 : ℝ) ≤ w / A := (le_div_iff₀ hA).mpr hWlarge
  have hConst : 4 * K / A ≤ 1 / 64 := by
    apply (div_le_iff₀ hA).mpr
    dsimp only [A]
    linarith
  calc
    _ ≤ K * (2 * w) * (2 * (w / A)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hRadix hK) _ (by positivity) (by positivity)
      linarith
    _ = (4 * K / A) * w ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hConst (sq_nonneg w)).trans_eq (by ring)

end Lax902677Proofs.Compact

end
