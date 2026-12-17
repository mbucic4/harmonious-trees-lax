import Lax902677Proofs.Core.AffineCatalogue
import Lax902677Proofs.Core.DenseBranchScales
import Lax902677Proofs.Core.DenseWideRepair
import Lax902677Proofs.Core.LeafStatistics
import Lax902677Proofs.Core.RobustLeafSample
import Lax902677Proofs.Core.SignedMenuProbability
import Lax902677Proofs.Core.StarCertificate

/-! ## Dense Held Leaf -/

section

/-! Sample the single steeper affine request used to set the missing color in the leaf case. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n K : ℕ} [NeZero n]

abbrev HeldLeafMenu (n K : ℕ) := ZMod n × ZMod n × ZMod n × Fin K

def heldLeafSlope (M : HeldLeafMenu n K) (j : Fin 4) : ℤ :=
  ![1,1,1,-((M.2.2.2.val : ℤ)+1)] j

def heldLeafOffset (M : HeldLeafMenu n K) (j : Fin 4) : ZMod n :=
  ![0,M.1,M.2.1,M.2.2.1] j

def heldLeafSites (M : HeldLeafMenu n K) (x : ZMod n) : Finset (ZMod n) :=
  affineSites (univ : Finset (Fin 4)) (heldLeafSlope M) (heldLeafOffset M) (fun _ => {0}) x

def heldLeafEvent (M : HeldLeafMenu n K) (x : ZMod n) (draw : ZMod n → Fin 3) : Prop :=
  ∀ a ∈ heldLeafSites M x, draw a=2

def HeldLeafSuccess (p : ℝ) (draw : ZMod n → Fin 3) : Prop :=
  CatalogueSuccess (univ : Finset (HeldLeafMenu n K)) (fun _ => (univ : Finset (ZMod n)))
    heldLeafEvent (p^4) draw

private theorem held_leaf_slope_ne (M : HeldLeafMenu n K) (j : Fin 4) : heldLeafSlope M j ≠ 0 := by
  fin_cases j <;> norm_num [heldLeafSlope] <;> omega

private theorem held_leaf_slope_budget (M : HeldLeafMenu n K) :
    (∑ j : Fin 4, (heldLeafSlope M j).natAbs) ≤ 3+K := by
  rw [Fin.sum_univ_four]
  have h := M.2.2.2.isLt
  change (1 : ℤ).natAbs+(1 : ℤ).natAbs+(1 : ℤ).natAbs+(-((M.2.2.2.val : ℤ)+1)).natAbs ≤ 3+K
  have hNat : (-((M.2.2.2.val : ℤ)+1)).natAbs = M.2.2.2.val+1 := by
    rw [Int.natAbs_neg]
    omega
  rw [hNat]
  norm_num

theorem held_leaf_event_probability (M : HeldLeafMenu n K) (x : ZMod n) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    p^4 ≤ (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (heldLeafEvent M x) := by
  let μ := exteriorLaw p hp hp'
  have hSites : (heldLeafSites M x).card ≤ 4 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j : Fin 4, (1 : ℕ) := sum_le_sum (fun j _ =>
        (card_image_le (s := ({0} : Finset (ZMod n)))).trans_eq (card_singleton _))
      _ = _ := by simp
  change p^4 ≤ (FiniteLaw.product (fun _ : ZMod n => μ)).probability
    (fun draw => ∀ a ∈ heldLeafSites M x, draw a=2)
  rw [product_probability_on_sites (fun _ : ZMod n => μ) (heldLeafSites M x) (fun _ c => c=2)]
  simp_rw [FiniteLaw.probability_atom]
  have hAtom : μ.weight 2 = p := by simp [μ,exteriorLaw,exteriorWeight]
  rw [hAtom,prod_const]
  exact pow_le_pow_of_le_one hp (by linarith) hSites

theorem held_leaf_catalogue_failure {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ¬HeldLeafSuccess (K := K) p draw) ≤
      ((n : ℝ)^3*K)*(2*Real.exp (-((n : ℝ)*(p^4)^2/(16*(3+K)^2)))) := by
  let μ := exteriorLaw p hp hp'
  have hN : 0 < Fintype.card (ZMod n) := by rw [ZMod.card]; exact NeZero.pos n
  have hTail := catalogue_failure_le_sum (G := ZMod n) (C := Fin 3)
    μ (univ : Finset (HeldLeafMenu n K)) (fun _ => univ) heldLeafSites heldLeafEvent (3+K)
    (by omega) (fun M _ x _ u v h => by
      constructor
      · exact fun hu a ha => (h a ha).symm.trans (hu a ha)
      · exact fun hv a ha => (h a ha).trans (hv a ha))
    (fun M _ a => (count_affine_site_uses (univ : Finset (Fin 4))
      (heldLeafSlope M) (heldLeafOffset M) (fun _ => {0}) (fun j _ => held_leaf_slope_ne M j) univ a).trans
      (by simpa only [card_singleton,one_mul] using held_leaf_slope_budget M))
    (show 0 ≤ p^4 by positivity) (pow_le_one₀ hp (by linarith))
    (fun M _ x _ => held_leaf_event_probability M x hp hp') hN
  refine hTail.trans_eq ?_
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hCard : (Fintype.card (HeldLeafMenu n K) : ℝ) = (n : ℝ)^3*K := by
    simp only [HeldLeafMenu,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul]
    ring
  simp only [card_univ,ZMod.card,sum_const,nsmul_eq_mul,hCard,Nat.cast_add,Nat.cast_ofNat]
  congr 4
  field_simp <;> ring

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Held Leaf Repair -/

section

/-! Pick the held label and spare colour while allowing a coinciding label and colour. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n K : ℕ} [NeZero n]

theorem held_leaf_repair {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (a b c₀ : ZMod n) (d : Fin K) (forbidden : Finset (ZMod n))
    (hRoom : ((forbidden.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) :
    ∃ x : ZMod n,
      let spare := c₀-((d.val : ZMod n)+1)*x
      (draw x=2 ∧ x ∉ forbidden) ∧ (draw (x+a)=2 ∧ x+a ∉ forbidden) ∧
        (draw (x+b)=2 ∧ x+b ∉ forbidden) ∧ (draw spare=2 ∧ spare ∉ forbidden) ∧
        spare ≠ x+a ∧ spare ≠ x+b := by
  let M : HeldLeafMenu n K := (a,b,c₀,d)
  let C := successfulTrials univ (heldLeafEvent M) draw
  let slope (_ : Fin 2) : ℤ := -((d.val : ℤ)+2)
  let shift : Fin 2 → ZMod n := ![c₀-a,c₀-b]
  have hC := hDraw M (mem_univ _)
  change (((univ : Finset (ZMod n)).card : ℝ)*p^4)/2 < (C.card : ℝ) at hC
  rw [card_univ,ZMod.card] at hC
  have hSlope : ∀ j ∈ (univ : Finset (Fin 2)), slope j ≠ 0 := by intro j _; dsimp [slope]; omega
  have hK (j : Fin 4) : heldLeafSlope M j ≠ 0 := by
    fin_cases j <;> norm_num [M,heldLeafSlope] <;> omega
  have hBudget : (∑ j : Fin 4, (heldLeafSlope M j).natAbs) ≤ 3+K := by
    rw [Fin.sum_univ_four]
    change (1 : ℤ).natAbs+(1 : ℤ).natAbs+(1 : ℤ).natAbs+(-((d.val : ℤ)+1)).natAbs ≤ 3+K
    rw [Int.natAbs_neg]
    have := d.isLt
    omega
  have hTests : (∑ j : Fin 2, (slope j).natAbs) ≤ 2*(1+K) := by
    rw [Fin.sum_univ_two]
    dsimp only [slope]
    simp only [Int.natAbs_neg]
    have := d.isLt
    omega
  have hCard : forbidden.card*(3+K)+2*(1+K) < C.card := by exact_mod_cast hRoom.trans_lt hC
  obtain ⟨x,hx,hFresh,hDifferent⟩ := choose_fresh_affine_trial (univ : Finset (Fin 4))
    (heldLeafSlope M) (heldLeafOffset M) (fun j _ => hK j) (univ : Finset (Fin 2)) slope shift hSlope C forbidden
    ((add_le_add (Nat.mul_le_mul_left _ hBudget) hTests).trans_lt hCard)
  have hEvent := ((mem_successfulTrials _ _ _ _).mp hx).2
  have hAt (j : Fin 4) : draw ((heldLeafSlope M j : ZMod n)*x+heldLeafOffset M j)=2 ∧
      (heldLeafSlope M j : ZMod n)*x+heldLeafOffset M j ∉ forbidden := by
    refine ⟨hEvent _ ?_,hFresh j (mem_univ _)⟩
    apply mem_biUnion.mpr
    exact ⟨j,mem_univ _,mem_image.mpr ⟨0,mem_singleton_self _,add_zero _⟩⟩
  let spare := c₀-((d.val : ZMod n)+1)*x
  have hSpare : (heldLeafSlope M 3 : ZMod n)*x+heldLeafOffset M 3=spare := by
    simp [heldLeafSlope,heldLeafOffset,M,spare]
    ring
  have hEq₀ : (slope 0 : ZMod n)*x+shift 0=spare-(x+a) := by simp [slope,shift,spare]; ring
  have hEq₁ : (slope 1 : ZMod n)*x+shift 1=spare-(x+b) := by simp [slope,shift,spare]; ring
  refine ⟨x,?_,?_,?_,?_,?_,?_⟩
  · simpa [M,heldLeafSlope,heldLeafOffset] using hAt 0
  · simpa [M,heldLeafSlope,heldLeafOffset] using hAt 1
  · simpa [M,heldLeafSlope,heldLeafOffset] using hAt 2
  · simpa only [hSpare] using hAt 3
  · exact sub_ne_zero.mp (hEq₀ ▸ hDifferent 0 (mem_univ _))
  · exact sub_ne_zero.mp (hEq₁ ▸ hDifferent 1 (mem_univ _))

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Repair Scales -/

section

/-! The held-leaf catalogue tolerates the forbidden set at the dense scales. -/

open Filter
open scoped Topology

namespace Lax902677Proofs.CompactDense

noncomputable section

def heldLeafSlopeLimit (n : ℕ) (b : ℝ) : ℕ := ⌈(n : ℝ)^b⌉₊

set_option maxHeartbeats 750000 in
theorem eventually_dense_held_leaf_scale {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, (n : ℝ)^(-b)/2 ≤ p → p ≤ 1/4 →
      let K := heldLeafSlopeLimit n b
      (((n : ℝ)^3*K)*(2*Real.exp (-((n : ℝ)*(p^4)^2/(16*(3+K)^2)))) ≤ 1/8) ∧
      ∀ F : ℕ, (F : ℝ) ≤ (n : ℝ)^(1-20*b) → ((F*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 := by
  let C : ℝ := 1/102400
  have hC : 0 < C := by norm_num [C]
  filter_upwards [eventually_polynomial_exp_small 4 (show 0 < 1-10*b by linarith) hC (show (0:ℝ) < 1/32 by norm_num),
    eventually_dense_power_gap 352 (show 1-19*b < 1-4*b by linarith),eventually_ge_atTop (1 : ℕ)] with n hTail hGap hn
  intro p hp hp' K
  let N : ℝ := n
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have hPower : 1 ≤ N^b := Real.one_le_rpow hN₁ hb.le
  have hK : (K : ℝ) ≤ 2*N^b := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ N^b by positivity)
    change (K : ℝ) < N^b+1 at h
    linarith
  have hK' : 3+(K : ℝ) ≤ 5*N^b := by linarith
  have hP : N^(-4*b)/16 ≤ p^4 := by
    refine (show N^(-4*b)/16=(N^(-b)/2)^4 by
      rw [div_pow,← Real.rpow_natCast (N^(-b)) (4 : ℕ),← Real.rpow_mul hN.le,
        show -b*(↑(4:ℕ) : ℝ) = -4*b by push_cast; ring]
      ring).trans_le (pow_le_pow_left₀ (by positivity) hp 4)
  have hPow (x : ℝ) : (N^x)^2=N^(2*x) := by
    rw [← Real.rpow_natCast (N^x) (2 : ℕ),← Real.rpow_mul hN.le]
    congr 1
    push_cast
    ring
  have hExp : C*N^(1-10*b) ≤ N*(p^4)^2/(16*(3+(K : ℝ))^2) := by
    have hPSq := pow_le_pow_left₀ (show 0 ≤ N^(-4*b)/16 by positivity) hP 2
    have hKSq := pow_le_pow_left₀ (show 0 ≤ 3+(K : ℝ) by positivity) hK' 2
    rw [div_pow,hPow,show 2*(-4*b) = -8*b by ring] at hPSq
    rw [mul_pow,hPow] at hKSq
    have hEq : N^(1-10*b)*N^(2*b)=N*N^(-8*b) := by
      rw [← Real.rpow_add hN,show 1-10*b+2*b=1+(-8*b) by ring,Real.rpow_add hN,Real.rpow_one]
    apply (le_div_iff₀ (show 0 < 16*(3+(K : ℝ))^2 by positivity)).mpr
    calc
      _ ≤ C*N^(1-10*b)*(16*(5^2*N^(2*b))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hKSq (by norm_num)) (by positivity)
      _ = (N^(1-10*b)*N^(2*b))/(16:ℝ)^2 := by dsimp only [C]; ring
      _ = N*(N^(-8*b)/(16:ℝ)^2) := by rw [hEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPSq hN.le
  constructor
  · have hPref : N^3*(K : ℝ) ≤ 2*N^4 := by
      have hB : N^b ≤ N := by
        nth_rw 2 [← Real.rpow_one N]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
      calc
        _ ≤ N^3*(2*N^b) := mul_le_mul_of_nonneg_left hK (by positivity)
        _ ≤ N^3*(2*N) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity)
        _ = _ := by ring
    have hExp' := Real.exp_le_exp.mpr (neg_le_neg hExp)
    calc
      _ ≤ (2*N^4)*(2*Real.exp (-(C*N^(1-10*b)))) :=
        mul_le_mul hPref (mul_le_mul_of_nonneg_left hExp' (by norm_num)) (by positivity) (by positivity)
      _ = 4*(N^4*Real.exp (-C*N^(1-10*b))) := by rw [neg_mul]; ring
      _ ≤ _ := by linarith [show N^4*Real.exp (-C*N^(1-10*b)) < 1/32 from hTail]
  · intro F hF
    have hPower' : N^b ≤ N^(1-19*b) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
    have hFirst : (F : ℝ)*(3+K) ≤ 5*N^(1-19*b) := by
      calc
        _ ≤ N^(1-20*b)*(5*N^b) := mul_le_mul hF hK' (by positivity) (by positivity)
        _ = _ := by rw [← mul_left_comm,← Real.rpow_add hN,show 1-20*b+b=1-19*b by ring]
    have hSecond : 2*(1+(K : ℝ)) ≤ 6*N^(1-19*b) := by linarith
    have hChance : N^(1-4*b)/32 ≤ N*p^4/2 := by
      have h := mul_le_mul_of_nonneg_left hP hN.le
      have hEq : N*N^(-4*b)=N^(1-4*b) := by
        calc
          _ = N^(1 : ℝ)*N^(-4*b) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
      rw [← mul_div_assoc,hEq] at h
      linarith
    push_cast
    change 352*N^(1-19*b) ≤ N^(1-4*b) at hGap
    linarith

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Scales -/

section

/-! The concentration and quota errors are smaller than the allowances at the dense scales. -/

open Filter
open scoped Topology

namespace Lax902677Proofs.CompactDense

noncomputable section

theorem eventually_dense_star_tail {b K D : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000)
    (hK : 1 ≤ K) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let N : ℝ := n
      let d := N^(1/2+b)
      let t := d/(2*N*K^2)
      let E := N^(1-100*b)
      0 ≤ t ∧ t*K ≤ 1 ∧ 0 < E ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 4*N^(1-300*b) →
        8*N*Real.exp (-(t*d)+N*(t*K)^2)+(Real.sqrt (D*s*N)+s)/E ≤ 1/8 := by
  let Q := Real.sqrt (4*D)
  let c := 1/(4*K^2)
  have hc : 0 < c := by dsimp only [c]; positivity
  filter_upwards [eventually_dense_power_gap (32*Q) (show 1-150*b < 1-100*b by linarith),
    eventually_dense_power_gap 128 (show 1-300*b < 1-100*b by linarith),
    eventually_polynomial_exp_small 1 (show 0 < 2*b by positivity) hc (show (0:ℝ) < 1/128 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hSmall hSmaller hTail hn
  intro N d t E
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have ht : 0 ≤ t := by dsimp only [t,d]; positivity
  have hK₀ : 0 < K := by linarith
  have hd : d ≤ N := by
    dsimp only [d]
    nth_rw 2 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have htK : t*K ≤ 1 := by
    have hEq : t*K=d/(2*N*K) := by dsimp only [t]; field_simp
    rw [hEq,div_le_one (by positivity)]
    have h := mul_le_mul_of_nonneg_left hK hN.le
    linarith
  have hE : 0 < E := Real.rpow_pos_of_pos hN _
  refine ⟨ht,htK,hE,fun s hs hS => ?_⟩
  have hExp : -(t*d)+N*(t*K)^2 = -c*N^(2*b) := by
    have hSq : d^2=N*N^(2*b) := by
      dsimp only [d]
      rw [← Real.rpow_natCast (N^(1/2+b)) (2 : ℕ),← Real.rpow_mul hN.le,
        show (1/2+b)*(↑(2:ℕ) : ℝ)=1+2*b by push_cast; ring,Real.rpow_add hN,Real.rpow_one]
    calc
      _ = -(d^2)/(4*N*K^2) := by dsimp only [t]; field_simp; ring
      _ = _ := by rw [hSq]; dsimp only [c]; field_simp <;> ring
  have hFour : 8*N*Real.exp (-(t*d)+N*(t*K)^2) ≤ 1/16 := by
    rw [hExp]
    rw [pow_one] at hTail
    have hx : N*Real.exp (-c*N^(2*b)) < 1/128 := hTail
    linarith
  have hVariance : Real.sqrt (D*s*N) ≤ Q*N^(1-150*b) := by
    have hProd : D*s*N ≤ (4*D)*(N^(1-150*b))^2 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hD) hN.le).trans_eq ?_
      rw [← Real.rpow_natCast (N^(1-150*b)) (2 : ℕ),← Real.rpow_mul hN.le,
        show (1-150*b)*(↑(2:ℕ) : ℝ)=(1-300*b)+1 by push_cast; ring,Real.rpow_add hN,Real.rpow_one]
      ring
    calc
      _ ≤ Real.sqrt ((4*D)*(N^(1-150*b))^2) := Real.sqrt_le_sqrt hProd
      _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have hErr : (Real.sqrt (D*s*N)+s)/E ≤ 1/16 := by
    apply (div_le_iff₀ hE).mpr
    change (32*Q)*N^(1-150*b) ≤ E at hSmall
    change 128*N^(1-300*b) ≤ E at hSmaller
    linarith
  linarith

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Joint Sample -/

section

/-! Use one leaf sample for the preliminary quotas, local fixes, and robust closing matching. -/

open Finset Filter
open scoped BigOperators Classical ZMod Topology

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy

noncomputable section

theorem fourier_uniform_failure {n : ℕ} [NeZero n] {Ω : Type*} [Fintype Ω] (law : FiniteLaw Ω)
    (X : Ω → Finset (ZMod n)) (d E : ℝ) (hE : 0 ≤ E)
    (hTail : ∀ k : ZMod n, k ≠ 0 → law.probability
      (fun x => 2*d ≤ ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖) ≤ E) :
    law.probability (fun x => ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖ < 2*d) ≤
      (n : ℝ)*E := by
  let event (k : ZMod n) (x : Ω) : Prop := k ≠ 0 ∧ 2*d ≤ ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖
  have hBound (k : ZMod n) : law.probability (event k) ≤ E := by
    by_cases hk : k=0
    · simp [event,hk,FiniteLaw.probability,hE]
    · exact (law.probability_mono (fun _ h => h.2)).trans (hTail k hk)
  have hEq : (fun x => ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (X x) u : ℂ)) k‖ < 2*d) =
      (fun x => ∃ k, event k x) := by funext x; simp [event,not_lt]
  rw [hEq]
  exact (law.probability_exists_le_sum event).trans ((sum_le_sum (fun k _ => hBound k)).trans_eq
    (by simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card]))

set_option maxHeartbeats 700000 in
theorem eventually_dense_leaf_joint_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] {J : Type} [_dJ : DecidableEq J],
    let N : ℝ := n
    let p := (denseFinalSize n b : ℝ)/N
    let d := N^(1/2+b)
    let E := N^(1-100*b)
    ∀ (common : Bool) (π : ZMod n ≃ ZMod n) (active : Finset J) (blocks : J → Finset (ZMod n))
      (quota : J → ℕ) (r : ℝ),
      0 ≤ r → r+2*p+(if common then 2*p else p) ≤ 1 →
      (active.card : ℝ) ≤ 4*N^(1-300*b) → (∑ j ∈ active, (blocks j).card) ≤ n →
      (∀ j ∈ active, |((blocks j).card : ℝ)*r-quota j| ≤ 1) →
      ∃ (draw : ZMod n → Fin 3) (coins : ZMod n → Bool),
        LeafMenuSuccess p draw ∧ DenseExactSampleGood (leafZeroSumModel draw) b ∧
          (∀ i, |((leafModel draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧
          HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw ∧
          StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins ∧
          ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d := by
  filter_upwards [eventually_robust_leaf_sample_and hb hb',eventually_dense_final_size hb hb',
    eventually_dense_star_tail hb hb' (K := 3) (D := 9) (by norm_num) (by norm_num),
    eventually_dense_held_leaf_scale hb hb',eventually_ge_atTop (1 : ℕ)] with n hRobust hFinal hStarScales hHeldScales hn
  intro inst J dJ N p d E common π active blocks quota r hr hRoom hActive hTotal hRound
  have hn₀ : 0 < n := by omega
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn₀
  have hpLow := (dense_final_probability_bounds hn₀ hFinal.1 hFinal.2.1).1
  let t := d/(2*N*3^2)
  let T := Real.exp (-(t*d)+N*(t*3)^2)
  obtain ⟨ht,htK,hE,hScale⟩ := hStarScales
  have hBound : 8*N*T+(Real.sqrt (9*(active.card : ℝ)*N)+active.card)/E ≤ 1/8 :=
    hScale active.card (by positivity) hActive
  have hExp : 8*N*T ≤ 1/8 := by
    have h := hScale 0 le_rfl (by positivity)
    simpa only [mul_zero,zero_mul,Real.sqrt_zero,add_zero,zero_div] using h
  let H (draw : ZMod n → Fin 3) :=
    HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw ∧
      (∃ coins, StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins) ∧
      ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d
  have hExtra (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
      (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (fun draw => ¬H draw) ≤ 1/2 := by
    let μ := exteriorLaw p hp hp'
    let law := FiniteLaw.product (fun _ : ZMod n => μ)
    let sites (x : ZMod n) : Finset (ZMod n) := {x}
    have hSite (x : ZMod n) : (sites x).card ≤ 1 := (card_singleton _).le
    have hUse (y : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => y ∈ sites x)).card ≤ 1 := by
      have hSet : ((univ : Finset (ZMod n)).filter (fun x => y ∈ sites x))={y} := by ext x; simp [sites,eq_comm]
      rw [hSet,card_singleton]
    have hD := star_certificate_failure (ε := d) μ leafReservedLabels (leafReservedColours common) π sites sites 1 1 1 1
      (fun u x y h => (leaf_reserved_local common u x y (h u (mem_singleton_self _))).1)
      (fun u x y h => (leaf_reserved_local common u x y (h u (mem_singleton_self _))).2)
      hUse hUse hSite hSite hr (by cases common <;> simp_all <;> linarith)
      (fun x => (leaf_reserved_marginals hp hp' common x).1) (fun x => (leaf_reserved_marginals hp hp' common x).2)
      hRoom active blocks hTotal quota hRound ht (by norm_num at htK ⊢; exact htK) hE
    have hDSmall : law.probability (fun draw => ¬∃ coins,
        StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins) ≤ 1/8 :=
      hD.trans (by norm_num [N,t,T] at hBound ⊢; exact hBound)
    have hHeld : law.probability (fun draw => ¬HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw) ≤ 1/8 :=
      (held_leaf_catalogue_failure hp hp').trans (hHeldScales p hpLow hp').1
    have htSmall : t ≤ 1 := by change t*3 ≤ 1 at htK; linarith
    have hFour := fourier_uniform_failure law (fun draw => leafModel draw 0) d
      (4*Real.exp (-(t*d)+N*t^2)) (by positivity) (leaf_card_and_fourier_tails hp hp' 0 ht htSmall d).2
    have hFourSmall : law.probability (fun draw => ¬∀ k : ZMod n, k ≠ 0 →
        ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d) ≤ 1/8 := by
      refine hFour.trans (le_trans ?_ hExp)
      have hE' : Real.exp (-(t*d)+N*t^2) ≤ T := Real.exp_le_exp.mpr (by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hN.le))
      change N*(4*Real.exp (-(t*d)+N*t^2)) ≤ 8*N*T
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE' (by norm_num)) hN.le).trans
        (by nlinarith [mul_nonneg hN.le (show 0 ≤ T from Real.exp_nonneg _)])
    rw [show (fun draw => ¬H draw) = (fun draw => ¬HeldLeafSuccess (K := heldLeafSlopeLimit n b) p draw ∨
      (¬∃ coins, StarSampleGood leafReservedLabels (leafReservedColours common) π active blocks quota d E draw coins) ∨
      ¬∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun u => (indicator (leafModel draw 0) u : ℂ)) k‖ < 2*d) from
        funext (fun _ => propext (by unfold H; tauto))]
    exact (law.probability_or_le _ _).trans
      ((add_le_add hHeld ((law.probability_or_le _ _).trans (add_le_add hDSmall hFourSmall))).trans (by norm_num))
  obtain ⟨draw,hMenu,hExact,hSizes,hHeld,⟨coins,hStar⟩,hFour⟩ := hRobust H hExtra
  exact ⟨draw,coins,hMenu,hExact,hSizes,hHeld,hStar,hFour⟩

end

end Lax902677Proofs.CompactDense

end
