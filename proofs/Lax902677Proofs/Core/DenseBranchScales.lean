import Lax902677Proofs.Core.DenseCorePaths
import Lax902677Proofs.Core.DenseEnergy
import Lax902677Proofs.Core.MenuScales

/-! ## Joint Sampling Scales -/

section

/-! Common scales for the matching statistics and the one-variable repair catalogue. -/

open Filter
open scoped Topology

namespace Lax902677Proofs.CompactDense

open WeightedGreedy

noncomputable section

def denseFinalSize (n : ℕ) (b : ℝ) : ℕ := 3*⌊(n : ℝ)^(1-b)/3⌋₊

theorem eventually_dense_final_size {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop,
      let m := denseFinalSize n b
      let B := (n : ℝ)^(1-25*b)
      (3/4 : ℝ)*(n : ℝ)^(1-b) ≤ m ∧ (m : ℝ) ≤ (n : ℝ)^(1-b) ∧ m ≤ n ∧
      (n : ℝ)^(1-b)/2+4*B ≤ m ∧ (n : ℝ)^(1-2*b)/8+3*B ≤ targetDegree n m := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hLarge : ∀ᶠ n : ℕ in atTop, 12 ≤ (n : ℝ)^(1-b) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1-b)).comp hN).eventually (eventually_ge_atTop 12)
  have hRatio0 : ∀ᶠ n : ℕ in atTop, 16 ≤ (n : ℝ)^(24*b) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 24*b)).comp hN).eventually (eventually_ge_atTop 16)
  have hRatio1 : ∀ᶠ n : ℕ in atTop, 12 ≤ (n : ℝ)^(23*b) :=
    ((tendsto_rpow_atTop (by positivity : 0 < 23*b)).comp hN).eventually (eventually_ge_atTop 12)
  filter_upwards [hLarge,hRatio0,hRatio1,eventually_ge_atTop (1:ℕ)] with n hLarge hRatio0 hRatio1 hn
  intro m B
  let N : ℝ := n
  let S := N^(1-b)
  let Q := N^(1-2*b)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hMHi : (m : ℝ) ≤ S := by
    have h := Nat.floor_le (show 0 ≤ S/3 by positivity)
    change ((3*⌊S/3⌋₊ : ℕ) : ℝ) ≤ S
    push_cast
    linarith
  have hMLo : (3/4 : ℝ)*S ≤ m := by
    have h := Nat.lt_floor_add_one (S/3)
    change (3/4 : ℝ)*S ≤ ((3*⌊S/3⌋₊ : ℕ) : ℝ)
    push_cast
    change 12 ≤ S at hLarge
    linarith
  have hMn : m ≤ n := by
    have hTop : S ≤ (n : ℝ) := by
      simpa [S,N] using Real.rpow_le_rpow_of_exponent_le hN₁ (show 1-b ≤ 1 by linarith)
    exact_mod_cast hMHi.trans hTop
  have hSratio : 16*B ≤ S := by
    have h := mul_le_mul_of_nonneg_right hRatio0 (show 0 ≤ B by positivity)
    change 16*B ≤ N^(24*b)*N^(1-25*b) at h
    rwa [← Real.rpow_add hN₀,show 24*b+(1-25*b)=1-b by ring] at h
  have hQratio : 12*B ≤ Q := by
    have h := mul_le_mul_of_nonneg_right hRatio1 (show 0 ≤ B by positivity)
    change 12*B ≤ N^(23*b)*N^(1-25*b) at h
    rwa [← Real.rpow_add hN₀,show 23*b+(1-25*b)=1-2*b by ring] at h
  have hT : (9/16 : ℝ)*Q ≤ targetDegree n m := by
    have hSq := pow_le_pow_left₀ (show 0 ≤ (3/4 : ℝ)*S by positivity) hMLo 2
    have hEq : S^2=N*Q := by
      dsimp only [S,Q]
      rw [← Real.rpow_natCast (N^(1-b)) (2:ℕ),← Real.rpow_mul hN₀.le]
      nth_rw 2 [← Real.rpow_one N]
      rw [← Real.rpow_add hN₀]
      congr 1
      push_cast
      ring
    rw [mul_pow,hEq] at hSq
    change (9/16 : ℝ)*Q ≤ (m : ℝ)^2/N
    apply (le_div_iff₀ hN₀).mpr
    linear_combination hSq
  exact ⟨hMLo,hMHi,hMn,by linarith,by linarith [show 0 ≤ Q by positivity]⟩

theorem eventually_dense_statistics_parameters {b K C E ε : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000)
    (hK : 1 ≤ K) (hC : 0 < C) (hE : 1 ≤ E) (hTolerance : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let d := (n : ℝ)^(3/5 : ℝ)
      let t := d/(2*(n : ℝ)*K^2)
      0 ≤ t ∧ t*K ≤ 1 ∧
      (3+C*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2)) < ε ∧
      E*d ≤ (n : ℝ)^(1-25*b) := by
  let c := 1/(4*K^2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hε : 0 < ε/(4*(3+C)) := by positivity
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hGap : 0 < 2/5-25*b := by linarith
  have hB : ∀ᶠ n : ℕ in atTop, E ≤ (n : ℝ)^(2/5-25*b) :=
    ((tendsto_rpow_atTop hGap).comp hN).eventually (eventually_ge_atTop E)
  filter_upwards [hB,eventually_polynomial_exp_small 1 (show (0:ℝ)<1/5 by norm_num) hc hε,
    eventually_ge_atTop (1:ℕ)] with n hGrow hTail hn
  intro d t
  let N : ℝ := n
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hK₀ : 0 < K := by linarith
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdN : d ≤ N := by
    simpa [d,N] using Real.rpow_le_rpow_of_exponent_le hN₁ (show (3/5 : ℝ) ≤ 1 by norm_num)
  have hT₀ : 0 ≤ t := by dsimp only [t,d]; positivity
  have hTK : t*K ≤ 1 := by
    have h : t*K = d/(2*N*K) := by
      change d/(2*N*K^2)*K = _
      field_simp
    rw [h]
    apply (div_le_one (by positivity : 0 < 2*N*K)).mpr
    have hNK : N ≤ N*K := by nlinarith [mul_nonneg hN₀.le (sub_nonneg.mpr hK)]
    linarith
  have hSquare : d^2 = N^(6/5 : ℝ) := by
    change (N^(3/5 : ℝ))^2 = _
    rw [← Real.rpow_natCast (N^(3/5 : ℝ)) (2:ℕ),← Real.rpow_mul hN₀.le]
    norm_num
  have hExp : -(t*d)+N*(t*K)^2 = -c*N^(1/5 : ℝ) := by
    calc
      _ = -(d^2)/(4*N*K^2) := by change -(d/(2*N*K^2)*d)+N*(d/(2*N*K^2)*K)^2 = _; field_simp; ring
      _ = _ := by
        unfold c
        rw [hSquare,show (6/5 : ℝ) = 1+1/5 by norm_num,Real.rpow_add hN₀,Real.rpow_one]
        field_simp <;> norm_num
  refine ⟨hT₀,hTK,?_,?_⟩
  · change (3+C*N)*(4*Real.exp (-(t*d)+N*(t*K)^2)) < _
    rw [hExp]
    rw [pow_one] at hTail
    calc
      _ ≤ ((3+C)*N)*(4*Real.exp (-c*N^(1/5 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (4*(3+C))*(N*Real.exp (-c*N^(1/5 : ℝ))) := by ring
      _ < _ := by
        have ht := mul_lt_mul_of_pos_left hTail (show 0 < 4*(3+C) by positivity)
        refine ht.trans_eq ?_
        field_simp <;> norm_num
  · have h := mul_le_mul_of_nonneg_left hGrow hd
    change N^(3/5 : ℝ)*E ≤ N^(3/5 : ℝ)*N^(2/5-25*b) at h
    rwa [mul_comm _ E,← Real.rpow_add hN₀,show (3/5 : ℝ)+(2/5-25*b)=1-25*b by ring] at h

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Branch Scales -/

section

/-! Exact integer room for choosing the dense leaf and path reserves. -/

open Finset Filter
open scoped Topology

namespace Lax902677Proofs.CompactDense

open Compact

noncomputable section

theorem eventually_dense_power_gap (C : ℝ) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop, C*(n : ℝ)^x ≤ (n : ℝ)^y := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hxy)).comp hN).eventually (eventually_ge_atTop C),
    eventually_ge_atTop (1 : ℕ)] with n hn hLarge
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  change C ≤ (n : ℝ)^(y-x) at hn
  calc
    _ ≤ (n : ℝ)^(y-x)*(n : ℝ)^x := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hp.le x)
    _ = _ := by rw [← Real.rpow_add hp,show y-x+x=y by ring]

theorem eventually_leaf_reserve_room {a b : ℝ} (ha : 0 < a) (hb : 2*a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (n : ℝ)^(1-2*a) ≤ P → denseFinalSize n b+2 ≤ P := by
  have hb₀ : 0 < b := by linarith
  filter_upwards [eventually_dense_final_size hb₀ hb',
    eventually_dense_power_gap 2 (show 1-b < 1-2*a by linarith),
    eventually_dense_power_gap 4 (show 0 < 1-2*a by linarith),eventually_ge_atTop (1 : ℕ)] with n hM hGap hMin hn
  intro P hP
  have hPos : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_zero,mul_one] at hMin
  have h := hM.2.1
  suffices ((denseFinalSize n b : ℕ) : ℝ)+2 ≤ (P : ℝ) by exact_mod_cast this
  linarith

theorem eventually_path_reserve_room {a b : ℝ} (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ I P : ℕ, (n : ℝ)^(1-a) ≤ I → (P : ℝ) ≤ (n : ℝ)^(1-2*a) →
      81*(denseFinalSize n b/3)+50*(P+1) ≤ I := by
  have hb₀ : 0 < b := ha.trans hb
  filter_upwards [eventually_dense_final_size hb₀ hb',
    eventually_dense_power_gap 243 (show 1-b < 1-a by linarith),
    eventually_dense_power_gap 150 (show 1-2*a < 1-a by linarith),
    eventually_dense_power_gap 150 (show 0 < 1-a by linarith),eventually_ge_atTop (1 : ℕ)] with n hM hGap hParents hMin hn
  intro I P hI hP
  have hSmall : ((denseFinalSize n b/3 : ℕ) : ℝ) ≤ (denseFinalSize n b : ℝ) :=
    by exact_mod_cast Nat.div_le_self (denseFinalSize n b) 3
  have h := hM.2.1
  rw [Real.rpow_zero,mul_one] at hMin
  suffices 81*((denseFinalSize n b/3 : ℕ) : ℝ)+50*((P : ℝ)+1) ≤ (I : ℝ) by exact_mod_cast this
  linarith

theorem eventually_pack_dense_core_paths {a b : ℝ} (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] [Fintype (skeletonVertices T)],
      T.IsTree → (n : ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T) : ℝ) →
      ((denseLeafParents T).card : ℝ) ≤ (n : ℝ)^(1-2*a) →
      ∃ root : skeletonVertices T, ∃ (P : ParentDepth (skeletonVertices T))
        (ends : Finset (skeletonVertices T)), P.root=root ∧ ends.card=denseFinalSize n b/3 ∧
        P.admissibleEnds 8 ends ∧ ∀ v ∈ ends, ∀ w ∈ P.segment 8 v, T.degree w.val=2 ∧ w ≠ root := by
  filter_upwards [eventually_path_reserve_room ha hb hb',eventually_ge_atTop (1 : ℕ)] with n hRoom hn
  intro T _ _ hTree hI hP
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hPos : 0 < Fintype.card (skeletonVertices T) := by exact_mod_cast (Real.rpow_pos_of_pos hp _).trans_le hI
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp hPos
  let P := ParentDepth.ofTree (skeleton_isTree hTree root.property) root
  obtain ⟨ends,hCard,hAd,hInner⟩ := pack_dense_core_paths T hTree root (denseFinalSize n b/3) (hRoom _ _ hI hP)
  exact ⟨root,P,ends,rfl,hCard,hAd,fun v hv w hw => ⟨(hInner v hv w hw).2.1,(hInner v hv w hw).2.2⟩⟩

end

end Lax902677Proofs.CompactDense

end
