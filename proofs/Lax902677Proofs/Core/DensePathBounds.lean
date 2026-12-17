import Lax902677Proofs.Core.DenseLeafJointSample
import Lax902677Proofs.Core.DensePathGeometry
import Lax902677Proofs.Core.DenseStagePlan
import Lax902677Proofs.Core.DenseStarOutcome
import Lax902677Proofs.Core.DenseTreeParents
import Lax902677Proofs.Core.DenseWideRepair
import Lax902677Proofs.Core.MissingVertex
import Lax902677Proofs.Core.RobustLeafSample

/-! ## Robust Path Sample -/

section

/-! The same path sample supports the dense exact matching and the local repair catalogue. -/

open Finset Filter
open scoped BigOperators Topology symmDiff ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

theorem path_requested_parts_subset {n : ℕ} [NeZero n]
    (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ used) (draw : ZMod n → PathCoin) :
    ∀ i, pathRequestedParts steps used colorSteps draw i ⊆ pathModel steps used colorSteps draw i := by
  intro i
  fin_cases i
  · intro x hx
    change x ∈ translates (pathStarts steps draw) used
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨0,hZero,add_zero x⟩⟩
  · exact subset_rfl
  · exact subset_rfl

theorem path_menu_probability_eq (p : ℝ) :
    pathMenuProbability p = (((3/4 : ℝ)^160)/(3^10))*p^10 := by
  unfold pathMenuProbability
  rw [div_pow]
  ring

set_option maxHeartbeats 750000 in
set_option maxRecDepth 3000 in
theorem eventually_robust_path_sample_and {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (steps used colorSteps : Finset (ZMod n)),
    0 ∈ used → used ⊆ steps → steps.card=4 → used.card=3 → colorSteps.card=2 →
    (∀ i j, pathMenuShifts steps colorSteps i j ⊆ blockPartShifts n i j) →
    let p := (denseFinalSize n b : ℝ)/n
    ∀ extra : (ZMod n → PathCoin) → Prop,
    (∀ (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
        (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx → p ≤ qy → p ≤ qz →
      (∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colorSteps draw i) = p) →
      (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => ¬extra draw) ≤ 1/2) →
    ∃ draw : ZMod n → PathCoin,
      PathMenuSuccess steps used colorSteps p draw ∧
      DenseExactSampleGood (pathZeroSumModel steps used colorSteps draw) b ∧
        (∀ i, |((pathModel steps used colorSteps draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧ extra draw := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hSmallP : ∀ᶠ n : ℕ in atTop, 64 ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb).comp hN).eventually (eventually_ge_atTop 64)
  filter_upwards [eventually_dense_final_size hb hb',eventually_dense_statistics_parameters hb hb'
    (K := 146) (C := 12) (E := 10659) (ε := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_signed_menu_scale hb hb' (a := ((3/4 : ℝ)^160)/(3^10)) (K := 730) (ε := 1/4)
      (by positivity) (by norm_num) (by norm_num),
    eventually_exact_from_signed_menus hb hb' 17, hSmallP, eventually_ge_atTop (6800 : ℕ)] with
    n hm hRaw hMenu hExact hSmallP hLarge
  intro inst steps used colorSteps hZ hSub hSteps hUsed hColor hShift p extra hExtra
  let N : ℝ := n
  let m := denseFinalSize n b
  let d := N^(3/5 : ℝ)
  let t := d/(2*N*146^2)
  let B := N^(1-25*b)
  have hn : 0 < n := by omega
  have hN₀ : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hML,hMU,hmN,hRoom,hTarget⟩ := hm
  obtain ⟨hpLow,hpUpper⟩ := dense_final_probability_bounds hn hML hMU
  have hp₁ : 0 ≤ p := by dsimp only [p]; positivity
  have hp₂ : p ≤ 1/64 := by
    refine hpUpper.trans ?_
    rw [Real.rpow_neg hN₀.le,one_div]
    exact (inv_le_inv₀ (by positivity : 0 < N^b) (by norm_num : (0 : ℝ) < 64)).mpr hSmallP
  obtain ⟨ht,htK,hTail,hScale⟩ := hRaw
  obtain ⟨hCount,hUniform⟩ := hMenu p hpLow
  rw [← path_menu_probability_eq] at hCount hUniform
  have hLess := add_lt_add_of_lt_of_le (add_lt_add hTail hUniform) (le_refl (1/2 : ℝ))
  rw [show (1/4:ℝ)+1/4+1/2=1 by norm_num] at hLess
  obtain ⟨draw,hGood,hCatalogue,hPass⟩ := exists_path_statistics_menus_and steps used colorSteps
    (hSub hZ) hSub hSteps hUsed hColor hp₁ hp₂ ht htK hLarge extra (1/2) hExtra hLess
  let raw := pathZeroSumModel steps used colorSteps draw
  have hCenter : N*p = m := by change N*((m : ℝ)/N)=m; field_simp
  have hSizes (i : Fin 3) : |((pathModel steps used colorSteps draw i).card : ℝ)-m| ≤ d := by
    have h := hGood.1 i
    change |((pathZeroSumModel steps used colorSteps draw i).card : ℝ)-N*p| < d at h
    rw [hCenter,pathZeroSumModel,flipThird_card] at h
    exact h.le
  refine ⟨draw,hCatalogue,(fun A hA hZero₀ hZero₁ hClose => ?_),hSizes,hPass⟩
  have hDegree : N*p^2 = targetDegree n m := by
    change N*((m : ℝ)/N)^2=(m : ℝ)^2/N
    field_simp
  have hd : 1 ≤ d := Real.one_le_rpow hN₁ (by norm_num)
  have hCardGood (i : Fin 3) : |((raw i).card : ℝ)-m| ≤ B := by
    have h := hGood.1 i
    change |((raw i).card : ℝ)-N*p| < d at h
    rw [hCenter] at h
    exact h.le.trans (by linarith)
  have hPairGood (i j : Fin 3) (hij : i ≠ j) (a : ZMod n) :
      |((pairsFor raw i j a).card : ℝ)-targetDegree n m| ≤ B := by
    have h := hGood.2.2 i j hij a
    change |((pairsFor raw i j a).card : ℝ)-N*p^2| < d+2*(73:ℝ)^2 at h
    rw [hDegree] at h
    norm_num at h
    exact h.le.trans (by linarith)
  have hFourierGood (i : Fin 3) (a : ZMod n) (ha : a ≠ 0) :
      ‖𝓕 (fun x => (indicator (raw i) x : ℂ)) a‖ ≤ B :=
    (hGood.2.1 i a ha).le.trans (by linarith)
  obtain ⟨hLower,hUpper⟩ := exact_sample_size_bounds hb.le A raw hRoom hMU (hCardGood 0) (hClose 0)
  apply hExact A raw (A 0).card m hA hZero₀ hZero₁ rfl hmN hLower hUpper hClose hCardGood
    (fun _ j k _ _ hjk a _ => hPairGood j k hjk a) hFourierGood hTarget (pathMenuShifts steps colorSteps)
    (zero_mem_path_menu_shifts steps colorSteps) hShift (path_menu_shifts_card steps colorSteps hSteps.le hColor.le)
  intro M hM
  let C := successfulTrials (signedMenuTrials M (pathMenuShifts steps colorSteps))
    (pathMenuEvent steps used colorSteps M) draw
  have hChance : 0 ≤ pathMenuProbability p := by unfold pathMenuProbability; positivity
  have hC := signed_menu_success_has_supply _ 17
    (path_menu_shifts_card steps colorSteps hSteps.le hColor.le) hLarge
    (pathMenuEvent steps used colorSteps) hChance draw hCatalogue M hM
  refine ⟨C,hCount.trans hC,?_⟩
  intro z hz i hi
  have hAt := (mem_successfulTrials _ _ _ _).mp hz
  change signedMenuValue M i z ∈ flipThird (flipThird (pathModel steps used colorSteps draw)) (signedMenuPart M i)
  rw [flipThird_involutive]
  exact path_requested_parts_subset steps used colorSteps hZ draw _ (hAt.2 i hi)

set_option maxRecDepth 3000 in
theorem eventually_robust_path_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (steps used colorSteps : Finset (ZMod n)),
    0 ∈ used → used ⊆ steps → steps.card=4 → used.card=3 → colorSteps.card=2 →
    (∀ i j, pathMenuShifts steps colorSteps i j ⊆ blockPartShifts n i j) →
    ∃ draw : ZMod n → PathCoin,
      PathMenuSuccess steps used colorSteps ((denseFinalSize n b : ℝ)/n) draw ∧
      DenseExactSampleGood (pathZeroSumModel steps used colorSteps draw) b := by
  filter_upwards [eventually_robust_path_sample_and hb hb'] with n h
  intro inst steps used colorSteps hZ hSub hSteps hUsed hColor hShift
  obtain ⟨draw,hMenu,hExact,_⟩ := h steps used colorSteps hZ hSub hSteps hUsed hColor hShift (fun _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [FiniteLaw.probability])
  exact ⟨draw,hMenu,hExact⟩

theorem eventually_robust_dense_path_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n],
    ∃ draw : ZMod n → PathCoin,
      PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps
        ((denseFinalSize n b : ℝ)/n) draw ∧
      DenseExactSampleGood
        (pathZeroSumModel densePathLabelSteps densePathUsedSteps densePathColorSteps draw) b := by
  filter_upwards [eventually_robust_path_sample hb hb',eventually_gt_atTop (6 : ℕ)] with n h hn
  intro inst
  obtain ⟨hL,hU,hC⟩ := densePathStep_cards hn
  exact h _ _ _ zero_mem_densePathUsedSteps densePathUsedSteps_subset hL hU hC
    densePath_menu_shifts_in_block_window

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Joint Sample -/

section

/-! Use one path sample for the preliminary quotas, local fixes, and robust closing matching. -/

open Finset Filter
open scoped BigOperators Classical ZMod Topology

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy

noncomputable section

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem eventually_dense_path_joint_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] {J : Type} [_dJ : DecidableEq J],
    let N : ℝ := n
    let p := (denseFinalSize n b : ℝ)/N
    let d := N^(1/2+b)
    let E := N^(1-100*b)
    let steps := densePathLabelSteps (n := n)
    let used := densePathUsedSteps (n := n)
    let colors := densePathColorSteps (n := n)
    ∀ (π : ZMod n ≃ ZMod n) (active : Finset J) (blocks : J → Finset (ZMod n)) (quota : J → ℕ) (r : ℝ),
      0 ≤ r → r+7*p/3+2*p ≤ 1 →
      (active.card : ℝ) ≤ 4*N^(1-300*b) → (∑ j ∈ active, (blocks j).card) ≤ n →
      (∀ j ∈ active, |((blocks j).card : ℝ)*r-quota j| ≤ 1) →
      ∃ (draw : ZMod n → PathCoin) (coins : ZMod n → Bool),
        PathMenuSuccess steps used colors p draw ∧ DenseExactSampleGood (pathZeroSumModel steps used colors draw) b ∧
          (∀ i, |((pathModel steps used colors draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧
          VertexPathRepairSuccess steps used colors p draw ∧
          StarSampleGood (pathReservedLabels steps used colors) (pathReservedColours steps used colors) π active blocks quota d E draw coins ∧
          ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d := by
  filter_upwards [eventually_robust_path_sample_and hb hb',eventually_dense_final_size hb hb',
    eventually_dense_star_tail hb hb' (K := 167) (D := 27889) (by norm_num) (by norm_num),
    eventually_signed_menu_scale hb hb' (a := ((3/4 : ℝ)^160)/(3^10)) (K := 730) (ε := 1/8)
      (by positivity) (by norm_num) (by norm_num),eventually_gt_atTop (6 : ℕ)] with n hRobust hFinal hStarScales hRepairScales hn
  intro inst J dJ N p d E steps used colors π active blocks quota r hr hRoom hActive hTotal hRound
  have hZ : 0 ∈ used := zero_mem_densePathUsedSteps
  have hSub : used ⊆ steps := densePathUsedSteps_subset
  obtain ⟨hSteps,hUsed,hColors⟩ : steps.card=4 ∧ used.card=3 ∧ colors.card=2 := densePathStep_cards hn
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast (show 0 < n by omega)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hpLow := (dense_final_probability_bounds (show 0<n by omega) hFinal.1 hFinal.2.1).1
  have hRepair := (hRepairScales p hpLow).2
  rw [← path_menu_probability_eq] at hRepair
  let t := d/(2*N*167^2)
  let T := Real.exp (-(t*d)+N*(t*167)^2)
  obtain ⟨ht,htK,hE,hScale⟩ := hStarScales
  have hBound : 8*N*T+(Real.sqrt (27889*(active.card : ℝ)*N)+active.card)/E ≤ 1/8 :=
    hScale active.card (by positivity) hActive
  have hExp : 8*N*T ≤ 1/8 := by
    have h := hScale 0 le_rfl (by positivity)
    simpa only [mul_zero,zero_mul,Real.sqrt_zero,add_zero,zero_div] using h
  let A := pathReservedLabels steps used colors
  let D := pathReservedColours steps used colors
  let H (draw : ZMod n → PathCoin) := VertexPathRepairSuccess steps used colors p draw ∧
    (∃ coins, StarSampleGood A D π active blocks quota d E draw coins) ∧
    ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d
  have hExtra (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
      (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) (hqx : p/3 ≤ qx) (hqy : p ≤ qy) (hqz : p ≤ qz)
      (hDensity : ∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colors draw i)=p) :
      (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability (fun draw => ¬H draw) ≤ 1/2 := by
    let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
    let law := FiniteLaw.product (fun _ : ZMod n => μ)
    let O := pathReserveOffsets steps colors
    let sites := shiftedSites O
    have hCard : O.card ≤ 83 := path_reserve_offsets_card steps colors hSteps.le hColors.le
    have hSite (x : ZMod n) : (sites x).card ≤ 83 := card_image_le.trans hCard
    have hUse (x : ZMod n) : ((univ : Finset (ZMod n)).filter (fun y => x ∈ sites y)).card ≤ 83 :=
      (count_shifted_site_uses O univ x).trans hCard
    have hAt (u : ZMod n) (x y : ZMod n → PathCoin) (h : ∀ s ∈ sites u, x s=y s) :=
      path_reserve_local steps used colors hSub u x y (fun s hs => h _ (mem_image_of_mem _ hs))
    have hMarg := path_reserved_marginals steps used colors hSub hSteps hUsed hColors hx hy hz hx' hy' hz' hDensity
    have hD := star_certificate_failure (ε := d) μ A D π sites sites 83 83 83 83
      (fun u x y h => (hAt u x y h).1) (fun u x y h => (hAt u x y h).2) hUse hUse hSite hSite
      hr (by linarith) (fun x => (hMarg x).1) (fun x => (hMarg x).2)
      hRoom active blocks hTotal quota hRound ht (by norm_num at htK ⊢; exact htK) hE
    have hDSmall : law.probability (fun draw => ¬∃ coins, StarSampleGood A D π active blocks quota d E draw coins) ≤ 1/8 :=
      hD.trans (by norm_num [N,t,T] at hBound ⊢; exact hBound)
    have hp' : p ≤ 1/4 := hqy.trans hy'
    have hLocal := path_vertex_repair_catalogue_failure steps used colors hSub hSteps.le hColors.le
      hp₀ hp' hx hy hz hx' hy' hz' hqx (by linarith) (by linarith)
    have hLocalSmall : law.probability (fun draw => ¬VertexPathRepairSuccess steps used colors p draw) ≤ 1/8 := by
      refine hLocal.trans (le_of_lt (lt_of_le_of_lt (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hRepair))
      · exact (pow_le_pow_left₀ (by positivity) (show N ≤ 1+6*N by linarith) 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide))
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have hStartLocal (u : ZMod n) (x y : ZMod n → PathCoin) (h : ∀ s ∈ sites u, x s=y s) :
        u ∈ pathStarts steps x ↔ u ∈ pathStarts steps y :=
      path_requested_membership_local steps used colors (hSub hZ) hSub 0 u x y
        (fun s hs => h _ (mem_image_of_mem _ (mem_union_left _ hs)))
    have hStartP (u : ZMod n) : law.probability (fun draw => u ∈ pathStarts steps draw) =
        qx*(1-qx)^(blockingOffsets steps).card := by
      change (FiniteLaw.product (fun _ : ZMod n => (bernoulliLaw qx hx hx').pair
        ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz')))).probability
        (fun draw => u ∈ univ.filter (retainedMark steps (fun y => (draw y).1))) = _
      simp only [mem_filter,mem_univ,true_and]
      rw [product_left_channel_probability (bernoulliLaw qx hx hx') _ (fun draw => retainedMark steps draw u)]
      exact retainedMark_density steps u qx hx hx'
    have htSmall : t*(83 : ℕ) ≤ 1 := by change t*167 ≤ 1 at htK; push_cast; linarith
    have hFour := fourier_uniform_failure law (pathStarts steps) d
      (4*Real.exp (-(t*d)+N*(t*83)^2)) (by positivity) (fun k hk => by
        simpa only [Nat.cast_ofNat,N] using local_part_fourier_tail μ (pathStarts steps) sites 83 (by decide)
          hStartLocal hUse hStartP k hk ht htSmall d)
    have hFourSmall : law.probability (fun draw => ¬∀ k : ZMod n, k ≠ 0 →
        ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d) ≤ 1/8 := by
      refine hFour.trans (le_trans ?_ hExp)
      have hE' : Real.exp (-(t*d)+N*(t*83)^2) ≤ T := Real.exp_le_exp.mpr (by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hN.le))
      change N*(4*Real.exp (-(t*d)+N*(t*83)^2)) ≤ 8*N*T
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' (by norm_num)) hN.le).trans
        (by nlinarith [mul_nonneg hN.le (show 0 ≤ T from Real.exp_nonneg _)])
    rw [show (fun draw => ¬H draw) = (fun draw => ¬VertexPathRepairSuccess steps used colors p draw ∨
      (¬∃ coins, StarSampleGood A D π active blocks quota d E draw coins) ∨
      ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (pathStarts steps draw) u : ℂ)) k‖ < 2*d) from
        funext (fun _ => propext (by unfold H; tauto))]
    exact (law.probability_or_le _ _).trans
      ((add_le_add hLocalSmall ((law.probability_or_le _ _).trans (add_le_add hDSmall hFourSmall))).trans (by norm_num))
  obtain ⟨draw,hMenu,hExact,hSizes,hSites,⟨coins,hStar⟩,hFour⟩ :=
    hRobust steps used colors hZ hSub hSteps hUsed hColors densePath_menu_shifts_in_block_window H hExtra
  exact ⟨draw,coins,hMenu,hExact,hSizes,hSites,hStar,hFour⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Geometry -/

section

/-! Two families of first-level vertices. The ordinary stars avoid the marks. The optional common family has a single parent labelled zero. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

namespace TreeLayers

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {r : V} {M : ℕ} (L : TreeLayers T r M) (region marks : Finset V)

def small := region ∩ L.core

def centres (_L : TreeLayers T r M) (region : Finset V) := insert r (highDegree T M ∩ region)

def stars := region.filter fun v => v ∉ L.core ∧ v ∉ marks ∧ v ∉ L.exceptional ∧
  ∃ a ∈ highDegree T M ∩ region, L.parent v = some a

def common := marks.filter fun v => v ∈ region ∧ v ∉ L.core ∧ v ∉ L.exceptional

theorem small_mem (hr : r ∈ region) : r ∈ L.small region := mem_inter.mpr ⟨hr,L.root_mem⟩

theorem centres_sub (hr : r ∈ region) : L.centres region ⊆ L.small region := by
  intro v hv
  rcases mem_insert.mp hv with h|h
  · subst v
    exact L.small_mem region hr
  obtain ⟨ha,hb⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨hb,L.marked ha⟩

theorem centres_card : (L.centres region).card ≤ (highDegree T M).card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card inter_subset_left) _)

theorem stars_sub : L.stars region marks ⊆ region := filter_subset _ _

theorem stars_outside : Disjoint (L.stars region marks) L.core :=
  disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1

theorem stars_unmarked : Disjoint (L.stars region marks) marks :=
  disjoint_left.mpr fun _ h => (mem_filter.mp h).2.2.1

theorem stars_room [Fintype (skeletonVertices T)] :
    (L.stars region marks).card + Fintype.card (skeletonVertices T) ≤
      Fintype.card V + 2*(highDegree T M).card := by
  apply L.room
  intro v hv
  obtain ⟨a,ha,he⟩ := (mem_filter.mp hv).2.2.2.2
  exact ⟨a,(mem_inter.mp ha).1,he⟩

theorem stars_level {v} (hv : v ∈ L.stars region marks) : L.level v = 1 := by
  obtain ⟨_,hc,_,_,u,hu,hp⟩ := mem_filter.mp hv
  rw [L.succ v u hc hp,(L.zero _).mpr (L.marked (mem_inter.mp hu).1)]

theorem field (hr : r ∈ region) :
    Nonempty (StarField T (L.small region) (L.stars region marks) (L.centres region)) := by
  have hOwner (v : V) : ∃ a : L.centres region, v ∈ L.stars region marks → L.parent v = some a.val := by
    by_cases h : v ∈ L.stars region marks
    · obtain ⟨a,ha,he⟩ := (mem_filter.mp h).2.2.2.2
      exact ⟨⟨a,mem_insert_of_mem ha⟩,fun _ => he⟩
    · exact ⟨⟨r,mem_insert_self _ _⟩,fun hv => (h hv).elim⟩
  choose g hg using hOwner
  refine ⟨⟨L.centres_sub region hr,g,Disjoint.mono_right inter_subset_right (L.stars_outside region marks),
    fun v hv => L.adjacent _ _ (hg v hv),?_⟩⟩
  intro v hv w hw hAdj
  obtain ⟨_,hc,_,he,_⟩ := mem_filter.mp hv
  apply L.single_earlier hc (hg v hv) he _ hAdj
  rw [L.stars_level region marks hv]
  rcases mem_union.mp hw with h|h
  · exact ((L.zero _).mpr (mem_inter.mp h).2).le.trans (Nat.zero_le _)
  · exact (L.stars_level region marks h).le

theorem common_count (hm : marks ⊆ region) :
    marks.card ≤ (L.common region marks).card + 2*L.core.card := by
  have hs : marks ⊆ L.common region marks ∪ (L.core ∪ L.exceptional) := by
    intro v hv
    by_cases h : v ∈ L.core
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases he : v ∈ L.exceptional
    · exact mem_union_right _ (mem_union_right _ he)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,hm hv,h,he⟩)
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le L.core L.exceptional
  have := L.exceptional_card
  omega

theorem common_parent (ha : ∀ v ∈ marks, T.Adj r v) {v} (hv : v ∈ L.common region marks) :
    L.parent v = some r ∧ L.level v = 1 := by
  have hp := (L.edges _ _ (ha v (mem_filter.mp hv).1)).resolve_left (by rw [L.root]; simp)
  exact ⟨hp,by rw [L.succ v r (mem_filter.mp hv).2.2.1 hp,(L.zero _).mpr L.root_mem]⟩

theorem common_field (hr : r ∈ region) (ha : ∀ v ∈ marks, T.Adj r v)
    (U : Finset V) (hu : U ⊆ L.stars region marks) :
    Nonempty (StarField T (L.small region ∪ U) (L.common region marks) {r}) := by
  refine ⟨⟨singleton_subset_iff.mpr (mem_union_left _ (L.small_mem region hr)),
    fun _ => ⟨r,mem_singleton_self _⟩,?_,fun v hv => (ha _ (mem_filter.mp hv).1).symm,?_⟩⟩
  · apply disjoint_left.mpr
    intro v hv he
    obtain ⟨h,_,hc,_⟩ := mem_filter.mp hv
    rcases mem_union.mp he with h'|h'
    · exact hc (mem_inter.mp h').2
    · exact disjoint_left.mp (L.stars_unmarked region marks) (hu h') h
  · intro v hv w hw he
    obtain ⟨hp,hv'⟩ := L.common_parent region marks ha hv
    obtain ⟨_,_,hc,hn⟩ := mem_filter.mp hv
    apply L.single_earlier hc hp hn _ he
    rw [hv']
    rcases mem_union.mp hw with h|h
    · rcases mem_union.mp h with h|h
      · exact ((L.zero _).mpr (mem_inter.mp h).2).le.trans (Nat.zero_le _)
      · exact (L.stars_level region marks (hu h)).le
    · exact (L.common_parent region marks ha h).2.le

end TreeLayers

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Common Marks -/

section

/-! Common marks use the root of label zero, so their labels are also their incoming colours. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {S A common : Finset V} {n : ℕ} [NeZero n]

theorem DenseStarFootprint.compose {B : Finset V} {f g h : V → ZMod n}
    {X Z Y W : Finset (ZMod n)}
    (h₁ : DenseStarFootprint T S A f g X Z) (h₂ : DenseStarFootprint T A B g h Y W) :
    DenseStarFootprint T S B f h (X ∪ Y) (Z ∪ W) := by
  constructor
  · rw [← union_assoc]
    exact h₂.labels.trans (union_subset_union h₁.labels (Subset.refl _))
  · rw [← union_assoc]
    exact h₂.colours.trans (union_subset_union h₁.colours (Subset.refl _))

set_option maxHeartbeats 600000 in
theorem StarField.realise_common (F : StarField T A common {r}) (hT : T.IsAcyclic)
    (f g : V → ZMod n) (X Z Y : Finset (ZMod n)) (hg : DensePartial T A g)
    (hOld : DenseStarFootprint T S A f g X Z)
    (hRoot : g r = 0) (hX : Disjoint Y X) (hZ : Disjoint Y Z) :
    ∃ (filled : Finset V) (h : V → ZMod n), filled ⊆ common ∧
      common.card ≤ filled.card + (common.card-Y.card) + 2*S.card ∧
      DensePartial T (A ∪ filled) h ∧ (∀ v ∈ A, h v = g v) ∧
      DenseStarFootprint T S (A ∪ filled) f h (X ∪ Y) (Z ∪ Y) ∧
      ∀ v ∈ filled, h v ∈ Y := by
  let π := Equiv.refl (ZMod n)
  let pool := Y \ blocked T S f π
  obtain ⟨B,hB,hN⟩ := exists_subset_card_eq (show min common.card pool.card ≤ pool.card from min_le_right _ _)
  have hB₀ (v) (hv : v ∈ B) : v ∈ Y ∧ v ∉ A.image g ∧ v ∉ denseUsedColours T A g := by
    obtain ⟨hy,he⟩ := mem_sdiff.mp (hB hv)
    obtain ⟨hr,hc⟩ := not_blocked he
    exact ⟨hy,fun hu => (mem_union.mp (hOld.labels hu)).elim hr (disjoint_left.mp hX hy),
      fun hu => (mem_union.mp (hOld.colours hu)).elim hc (disjoint_left.mp hZ hy)⟩
  have eq (i : ({r} : Finset V)) : i.val = r := mem_singleton.mp i.property
  have hi (i j : ({r} : Finset V)) : i = j := Subtype.ext ((eq i).trans (eq j).symm)
  have hPlan (i) : B.card ≤ F.quota i := by
    have hc : F.children i = common := by
      ext v
      exact mem_filter.trans (and_iff_left (hi (F.owner v) i))
    rw [hN,StarField.quota,hc]
    exact min_le_left _ _
  obtain ⟨W,h,hSub,hSize,hPart,hKeep,hFoot,hLab⟩ := F.assign g hg (fun _ => B) π
    (fun i j hn => (hn (hi i j)).elim) hPlan Y (by
      intro i x hx
      refine ⟨(hB₀ _ hx).1,?_⟩
      change x = x + g i.val
      rw [eq,hRoot,add_zero]) (fun _ x hx => (hB₀ x hx).2.1) (fun _ x hx => (hB₀ x hx).2.2)
  have hMap : Y.map π.toEmbedding = Y := by
    ext x
    simp [π,Finset.mem_map]
  rw [hMap] at hFoot
  refine ⟨W,h,hSub,?_,hPart,hKeep,hOld.compose hFoot,hLab⟩
  have hb := card_le_card_sdiff_add_card (s := Y) (t := blocked T S f π)
  change Y.card ≤ pool.card + _ at hb
  have hCost := blocked_card hT S f π
  simp only [sum_const,card_univ,Fintype.card_coe,card_singleton,one_smul] at hSize
  omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Bounds -/

section

/-! Common numerical estimates for both dense constructions, including the integer roundings. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

open Filter

structure DenseBounds (n : ℕ) [NeZero n] (a b : ℝ) : Prop where
  stage : StageBounds n b
  large : 6 < n
  positive : 0 < denseSlack n b
  tiny : 2*denseSlack n b ≤ n
  window : (n:ℝ)^(3/5:ℝ) ≤ denseSlack n b
  final : 100*denseSlack n b ≤ denseFinalSize n b
  hub : 8*(n:ℝ)^a ≤ heldLeafSlopeLimit n b
  slope : heldLeafSlopeLimit n b ≤ denseSlack n b
  count : ∀ H : ℕ, H*denseM n b ≤ 2*n → (H:ℝ) ≤ 2*(n:ℝ)^(1-300*b)
  core : ∀ H F : ℕ, H*denseM n b ≤ 2*n → F ≤ heldLeafSlopeLimit n b + 2 →
    2*(H+F+1+n/denseM n b) ≤ denseSlack n b
  active : 1 ≤ (n:ℝ)^(1-300*b)
  room : 4*(n:ℝ)^(1-300*b) + 5*(denseFinalSize n b:ℝ) ≤ (n:ℝ)^(1-a)
  close : 1000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-50*b)
  repairs : 1000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-20*b)
  prob : (n:ℝ)^(-b)/2 ≤ (denseFinalSize n b : ℝ)/n ∧ (denseFinalSize n b : ℝ)/n ≤ 1/4

set_option maxHeartbeats 1400000 in
theorem eventually_denseBounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], DenseBounds n a b := by
  have hb := ha.trans hab
  filter_upwards [eventually_stageBounds hb hb',eventually_dense_final_size hb hb',
    eventually_dense_power_gap 20 (show 1-300*b < 1-100*b by linarith),
    eventually_dense_power_gap 12 (show 1-b < 1-a by linarith),
    eventually_dense_power_gap 8 hab,
    eventually_dense_power_gap 300 (show 1-100*b < 1-b by linarith),
    eventually_dense_power_gap 2000 (show 1-100*b < 1-50*b by linarith),
    eventually_ge_atTop (7:ℕ)] with n hStage hM hCore hMass hHub hGap hCost hn
  intro inst
  let N : ℝ := n
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast (show 1 ≤ n by omega)
  have hN : 0 < N := by linarith
  let E := N^(1-100*b)
  let D := N^(1-300*b)
  have hD : 1 ≤ D := Real.one_le_rpow hN₁ (by linarith)
  have hDE : 20*D ≤ E := hCore
  have hDM : D ≤ N^(1-b) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hNK : N^b ≤ D := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hK : (heldLeafSlopeLimit n b:ℝ) ≤ 2*D :=
    (Nat.ceil_lt_add_one (show 0 ≤ N^b by positivity)).le.trans (by linarith)
  have he : E ≤ (denseSlack n b:ℝ) := Nat.le_ceil E
  have he' : (denseSlack n b:ℝ) ≤ 2*E := (Nat.ceil_lt_add_one (show 0 ≤ E by
    dsimp [E]; positivity)).le.trans (by linarith)
  have hY : N^(1-a) ≤ N := by
    nth_rw 2 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hEU : 1000*(denseSlack n b:ℝ) ≤ N^(1-50*b) :=
    (show 1000*(denseSlack n b:ℝ) ≤ 2000*E by linarith).trans hCost
  have hMain : 100*(denseSlack n b:ℝ) ≤ (denseFinalSize n b:ℝ) := by
    change 300*E ≤ N^(1-b) at hGap
    have hl : 3/4*N^(1-b) ≤ (denseFinalSize n b:ℝ) := hM.1
    linarith
  have hh : 12*N^(1-b) ≤ N^(1-a) := hMass
  have hm : (denseFinalSize n b:ℝ) ≤ N^(1-b) := hM.2.1
  have hCount (H : ℕ) (hH : H*denseM n b ≤ 2*n) : (H:ℝ) ≤ 2*D := by
    have hM₀ : N^(300*b) ≤ (denseM n b:ℝ) := by
      rw [show 300*b = 3*(100*b) by ring]
      exact Nat.le_ceil _
    have hCast : (H:ℝ)*(denseM n b:ℝ) ≤ 2*N := by dsimp only [N]; exact_mod_cast hH
    have hD' : D = N/N^(300*b) := by rw [show D = N^(1-300*b) from rfl,Real.rpow_sub hN,Real.rpow_one]
    rw [hD',← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left hM₀ (Nat.cast_nonneg H)).trans hCast)
  refine ⟨hStage,hn,?_,?_,?_,by exact_mod_cast hMain,hHub.trans (Nat.le_ceil _),?_,hCount,?_,hD,
    ?_,hEU,hEU.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)),
    (dense_final_probability_bounds (by omega) hM.1 hM.2.1).1,?_⟩
  · exact_mod_cast (show (0:ℝ)<denseSlack n b by linarith)
  · exact_mod_cast (show 2*(denseSlack n b:ℝ) ≤ (n:ℝ) by change _ ≤ N; linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hN₁ (show 3/5 ≤ 1-100*b by linarith)).trans he
  · exact_mod_cast (show (heldLeafSlopeLimit n b:ℝ) ≤ (denseSlack n b:ℝ) by linarith)
  · intro H F hH hF
    have hDiv := hCount (n/denseM n b) ((Nat.div_mul_le_self _ _).trans (by omega))
    have hf : (F:ℝ) ≤ (heldLeafSlopeLimit n b:ℝ)+2 := by exact_mod_cast hF
    have hA := hCount H hH
    exact_mod_cast (show 2*((H:ℝ)+F+1+((n/denseM n b:ℕ):ℝ)) ≤ (denseSlack n b:ℝ) by linarith)
  · change 4*D+5*(denseFinalSize n b:ℝ) ≤ N^(1-a)
    linarith
  · apply (div_le_iff₀ hN).mpr
    linarith

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Setup -/

section

/-! Obtain a small marked forest, room for the random star blocks, and a low-degree held vertex. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {a b : ℝ} {V : Type*} [Fintype V] [DecidableEq V]
  {T : SimpleGraph V} [DecidableRel T.Adj] [Fintype (skeletonVertices T)] {r : V}

namespace DenseBounds

variable (H : DenseBounds n a b)

omit [Fintype (skeletonVertices T)] in
include H in
theorem layers (hT : T.IsTree) (hN : Fintype.card V = n) (r : V) (forced : Finset V)
    (hF : forced.card ≤ heldLeafSlopeLimit n b + 2) :
    ∃ L : TreeLayers T r (denseM n b), forced ⊆ L.core ∧ L.core.card ≤ denseSlack n b := by
  obtain ⟨L,hF',hC⟩ := build_tree_layers hT r forced H.stage.positive
  have h := highDegree_bound hT (denseM n b)
  rw [hN] at hC h
  exact ⟨L,hF',hC.trans (H.core _ _ h hF)⟩

omit [Fintype (skeletonVertices T)] in
include H in
theorem active_count (hT : T.IsTree) (hN : Fintype.card V = n)
    (L : TreeLayers T r (denseM n b)) (region : Finset V) :
    ((univ : Finset (L.centres region)).card : ℝ) ≤ 4*(n:ℝ)^(1-300*b) := by
  rw [card_univ,Fintype.card_coe]
  have h := highDegree_bound hT (denseM n b)
  rw [hN] at h
  have hh : ((L.centres region).card:ℝ) ≤ ((highDegree T (denseM n b)).card:ℝ)+1 := by
    exact_mod_cast L.centres_card region
  linarith [H.count _ h,H.active]

include H in
theorem quota_space (hT : T.IsTree) (hN : Fintype.card V = n)
    (hI : (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ))
    (L : TreeLayers T r (denseM n b)) (region marks : Finset V)
    (F : StarField T (L.small region) (L.stars region marks) (L.centres region)) :
    ((∑ j, F.quota j : ℕ) : ℝ)/n + 5*((denseFinalSize n b:ℝ)/n) ≤ 1 := by
  have h := highDegree_bound hT (denseM n b)
  have hs := L.stars_room region marks
  rw [hN] at h hs
  have hs' : ((L.stars region marks).card:ℝ) + Fintype.card (skeletonVertices T) ≤
      (n:ℝ) + 2*((highDegree T (denseM n b)).card:ℝ) := by exact_mod_cast hs
  rw [F.total,← mul_div_assoc,← add_div]
  apply (div_le_iff₀ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)).mpr
  linarith [H.room,H.count _ h]

include H in
theorem held_vertex (hT : T.IsTree) (hN : Fintype.card V = n)
    (hI : (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ)) :
    ∃ v : skeletonVertices T, (T.induce (skeletonVertices T)).degree v ≤ 2 ∧
      T.degree v.val ≤ heldLeafSlopeLimit n b := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hI' : 0 < Fintype.card (skeletonVertices T) := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos _).trans_le hI
  obtain ⟨v,hv,h⟩ := Compact.exists_missing_colour_vertex hT hI'
  rw [hN] at h
  have h' : (T.degree v.val:ℝ) * (Fintype.card (skeletonVertices T):ℝ) ≤ 8*(n:ℝ) := by exact_mod_cast h
  refine ⟨v,hv,?_⟩
  suffices (T.degree v.val:ℝ) ≤ (heldLeafSlopeLimit n b:ℝ) by exact_mod_cast this
  refine le_trans ?_ H.hub
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (1-a))
  rw [mul_assoc,← Real.rpow_add hpos,show a + (1-a) = 1 by ring,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans h'

end DenseBounds

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Bounds -/

section

/-! Provide enough intervals to discard those meeting the small core, and enough catalogue choices for all repairs. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

open Filter

structure PathBounds (n : ℕ) [NeZero n] (a b : ℝ) : Prop extends DenseBounds n a b where
  long : 6800 ≤ n
  minDegree : 2 ≤ denseM n b
  pack : ∀ I P : ℕ, (n:ℝ)^(1-a) ≤ I → (P:ℝ) ≤ (n:ℝ)^(1-2*a) →
    81*(denseFinalSize n b/3+denseSlack n b)+50*(P+1) ≤ I
  smallCost : 100000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-50*b)
  menu : 100000*(denseSlack n b:ℝ) ≤ (n:ℝ)*pathMenuProbability ((denseFinalSize n b:ℝ)/n)/4

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1100000 in
theorem eventually_pathBounds {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], PathBounds n a b := by
  have hb := ha.trans hab
  filter_upwards [eventually_denseBounds ha hab hb',eventually_dense_final_size hb hb',
    eventually_dense_power_gap 200000 (show 1-100*b < 1-50*b by linarith),
    eventually_dense_power_gap 500 (show 1-b < 1-a by linarith),
    eventually_dense_power_gap 150 (show 1-2*a < 1-a by linarith),
    eventually_dense_power_gap 2 (show 0 < 3*(100*b) by positivity),
    eventually_signed_menu_scale hb hb' (a := ((3/4 : ℝ)^160)/(3^10)) (K := 730) (ε := 1/8)
      (by positivity) (by norm_num) (by norm_num),
    eventually_ge_atTop (6800:ℕ)] with n hBounds hM hCost hGap hSmall hMin hReq hn
  intro inst
  have H : DenseBounds n a b := hBounds
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Real.rpow_zero,mul_one] at hMin
  have hCut : 2 ≤ (denseM n b:ℝ) := hMin.trans (Nat.le_ceil _)
  have hCeil : (denseSlack n b:ℝ) ≤ 2*(n:ℝ)^(1-100*b) :=
    (Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(1-100*b) by positivity)).le.trans
      (by linarith [Real.one_le_rpow hN (show 0 ≤ 1-100*b by linarith)])
  have hClose : 100000*(denseSlack n b:ℝ) ≤ (n:ℝ)^(1-50*b) := by linarith
  refine ⟨H,hn,by exact_mod_cast hCut,?_,hClose,?_⟩
  · intro I P hI hP
    have hDiv : ((denseFinalSize n b/3+denseSlack n b:ℕ):ℝ) ≤ (denseFinalSize n b:ℝ) := by
      have := H.final
      exact_mod_cast (show denseFinalSize n b/3+denseSlack n b ≤ denseFinalSize n b by omega)
    have hOne := Real.one_le_rpow hN (show 0 ≤ 1-2*a by linarith)
    suffices 81*((denseFinalSize n b/3+denseSlack n b:ℕ):ℝ)+50*((P:ℝ)+1) ≤ (I:ℝ) by exact_mod_cast this
    linarith [hM.2.1]
  · rw [path_menu_probability_eq]
    exact (hClose.trans (Real.rpow_le_rpow_of_exponent_le hN
      (show 1-50*b ≤ 1-15*b by linarith))).trans (hReq ((denseFinalSize n b:ℝ)/n) H.prob.1).1.le

end

end Lax902677Proofs.CompactDense

end
