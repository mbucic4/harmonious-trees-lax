import Lax902677Proofs.Core.LocalTrials
import Lax902677Proofs.Core.SignedMenuChoices
import Lax902677Proofs.HallPaigeFanProbability

/-! ## Catalogue Tail -/

section

/-! Simultaneous survival of half the expected trials in a finite catalogue. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {G C J : Type*} [Fintype G] [DecidableEq G] [Fintype C] [Fintype J]

theorem half_local_catalogue_tail (μ : FiniteLaw C) (trials : Finset G) (sites : G → Finset G)
    (event : G → (G → C) → Prop) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ j ∈ trials, ∀ x y, (∀ s ∈ sites j, x s = y s) → (event j x ↔ event j y))
    (hUse : ∀ s, (trials.filter (fun j => s ∈ sites j)).card ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hP : ∀ j ∈ trials, p ≤ (FiniteLaw.product (fun _ : G => μ)).probability (event j))
    (hSize : 0 < Fintype.card G) :
    (FiniteLaw.product (fun _ : G => μ)).probability
      (fun x => ((successfulTrials trials event x).card : ℝ) ≤ trials.card*p/2) ≤
      2*Real.exp (-(((trials.card : ℝ)*p)^2/(16*(Fintype.card G : ℝ)*K^2))) := by
  let N : ℝ := Fintype.card G
  let M : ℝ := trials.card*p
  let t := M/(4*N*(K : ℝ)^2)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hSize
  have hK₀ : 0 < (K : ℝ) := by exact_mod_cast hK
  have hK₁ : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hM₀ : 0 ≤ M := by dsimp only [M]; positivity
  have hM : M ≤ N := by
    have hCard : (trials.card : ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast ((card_le_card (subset_univ trials)).trans_eq card_univ)
    exact (mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ (trials.card : ℝ))).trans_eq (mul_one _)
      |>.trans hCard
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have htK : t*K ≤ 1 := by
    have hEq : t * K = M/(4*N*K) := by
      dsimp only [t]
      field_simp
    rw [hEq]
    apply (div_le_one (by positivity : 0 < 4*N*(K : ℝ))).mpr
    calc
      M ≤ N := hM
      _ ≤ N*K := by nth_rw 1 [← mul_one N]; exact mul_le_mul_of_nonneg_left hK₁ hN.le
      _ ≤ _ := by linarith [show 0 ≤ N*(K : ℝ) by positivity]
  have hExponent : -(t*(M/2))+N*(t*K)^2 = -(M^2/(16*N*K^2)) := by
    dsimp only [t]
    field_simp
    ring
  have hTail := local_trial_count_lower_tail μ trials sites event K hK hLocal hUse ht htK
    (q := p) (d := M/2) hP
  have hThreshold : (trials.card : ℝ)*p - M/2 = M/2 := by change M-M/2 = _; ring
  simpa only [hThreshold,hExponent,N,M] using hTail

def CatalogueSuccess (catalogue : Finset J) (trials : J → Finset G)
    (event : J → G → (G → C) → Prop) (p : ℝ) (draw : G → C) : Prop :=
  ∀ i ∈ catalogue, (((trials i).card : ℝ)*p)/2 < (successfulTrials (trials i) (event i) draw).card

theorem catalogue_failure_le_sum (μ : FiniteLaw C) (catalogue : Finset J)
    (trials : J → Finset G) (sites : J → G → Finset G) (event : J → G → (G → C) → Prop)
    (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ i ∈ catalogue, ∀ j ∈ trials i, ∀ x y, (∀ s ∈ sites i j, x s = y s) → (event i j x ↔ event i j y))
    (hUse : ∀ i ∈ catalogue, ∀ s, ((trials i).filter (fun j => s ∈ sites i j)).card ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hP : ∀ i ∈ catalogue, ∀ j ∈ trials i,
      p ≤ (FiniteLaw.product (fun _ : G => μ)).probability (event i j))
    (hSize : 0 < Fintype.card G) :
    (FiniteLaw.product (fun _ : G => μ)).probability
      (fun draw => ¬CatalogueSuccess catalogue trials event p draw) ≤
      ∑ i ∈ catalogue, 2*Real.exp (-((((trials i).card : ℝ)*p)^2/(16*(Fintype.card G : ℝ)*K^2))) := by
  let law := FiniteLaw.product (fun _ : G => μ)
  let bad (i : catalogue) (draw : G → C) :=
    ((successfulTrials (trials i.val) (event i.val) draw).card : ℝ) ≤ ((trials i.val).card : ℝ)*p/2
  have hB (i : catalogue) : law.probability (bad i) ≤
      2*Real.exp (-((((trials i.val).card : ℝ)*p)^2/(16*(Fintype.card G : ℝ)*K^2))) :=
    half_local_catalogue_tail μ _ _ _ K hK (hLocal _ i.property) (hUse _ i.property) hp hp' (hP _ i.property) hSize
  have hBad : (fun draw => ¬CatalogueSuccess catalogue trials event p draw) =
      (fun draw => ∃ i, bad i draw) := by
    funext draw
    apply propext
    unfold CatalogueSuccess
    push Not
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩⟩
  rw [hBad]
  refine (law.probability_exists_le_sum bad).trans ((sum_le_sum (fun i (_ : i ∈ univ) => hB i)).trans_eq ?_)
  rw [← Finset.attach_eq_univ]
  exact Finset.sum_attach catalogue (fun i =>
    2*Real.exp (-((((trials i).card : ℝ)*p)^2/(16*(Fintype.card G : ℝ)*K^2))))

theorem exists_successful_catalogue (μ : FiniteLaw C) (catalogue : Finset J)
    (trials : J → Finset G) (sites : J → G → Finset G) (event : J → G → (G → C) → Prop)
    (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ i ∈ catalogue, ∀ j ∈ trials i, ∀ x y, (∀ s ∈ sites i j, x s = y s) → (event i j x ↔ event i j y))
    (hUse : ∀ i ∈ catalogue, ∀ s, ((trials i).filter (fun j => s ∈ sites i j)).card ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hP : ∀ i ∈ catalogue, ∀ j ∈ trials i,
      p ≤ (FiniteLaw.product (fun _ : G => μ)).probability (event i j))
    (hSize : 0 < Fintype.card G)
    (hProbability : (∑ i ∈ catalogue,
      2*Real.exp (-((((trials i).card : ℝ)*p)^2/(16*(Fintype.card G : ℝ)*K^2)))) < 1) :
    ∃ draw : G → C, CatalogueSuccess catalogue trials event p draw := by
  let law := FiniteLaw.product (fun _ : G => μ)
  have hFail : law.probability (fun draw => ¬CatalogueSuccess catalogue trials event p draw) < 1 :=
    (catalogue_failure_le_sum μ catalogue trials sites event K hK hLocal hUse hp hp' hP hSize).trans_lt hProbability
  by_contra! h
  rw [show (fun draw => ¬CatalogueSuccess catalogue trials event p draw) = (fun _ => True) from
    funext (fun draw => propext ⟨fun _ => trivial,fun _ => h draw⟩),law.probability_true] at hFail
  exact (lt_irrefl 1) hFail

end

end Lax902677Proofs.CompactDense

end

/-! ## Signed Menu Probability -/

section

/-! Uniform probability for the signed menu catalogue. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {C : Type*} [Fintype C]

def signedMenuCatalogue (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) : Finset (SignedMenu n) :=
  univ.filter (fun M => signedMenuCompatible M shifts)

theorem mem_signedMenuCatalogue (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (M : SignedMenu n) :
    M ∈ signedMenuCatalogue shifts ↔ signedMenuCompatible M shifts := by
  simp [signedMenuCatalogue]

theorem signed_menu_success_has_supply (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) (hLarge : 400*B ≤ n)
    (event : SignedMenu n → ZMod n → (ZMod n → C) → Prop) {p : ℝ} (hp : 0 ≤ p)
    (draw : ZMod n → C)
    (hCatalogue : CatalogueSuccess (signedMenuCatalogue shifts) (fun M => signedMenuTrials M shifts) event p draw)
    (M : SignedMenu n) (hCompatible : signedMenuCompatible M shifts) :
    (n : ℝ)*p/4 < (successfulTrials (signedMenuTrials M shifts) (event M) draw).card := by
  have hDomain := signed_menu_trials_card M shifts B hShift hCompatible
  have hNat : n ≤ 2*(signedMenuTrials M shifts).card := by omega
  have hReal : (n : ℝ) ≤ 2*((signedMenuTrials M shifts).card : ℝ) := by exact_mod_cast hNat
  have hSize := hCatalogue M ((mem_signedMenuCatalogue shifts M).mpr hCompatible)
  have hMul := mul_le_mul_of_nonneg_right hReal hp
  linarith

theorem signed_menu_failure_bound (μ : FiniteLaw C) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) (hLarge : 400*B ≤ n)
    (sites : SignedMenu n → ZMod n → Finset (ZMod n))
    (event : SignedMenu n → ZMod n → (ZMod n → C) → Prop)
    (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ M ∈ signedMenuCatalogue shifts, ∀ x ∈ signedMenuTrials M shifts, ∀ u v,
      (∀ s ∈ sites M x, u s = v s) → (event M x u ↔ event M x v))
    (hUse : ∀ M ∈ signedMenuCatalogue shifts, ∀ s,
      ((signedMenuTrials M shifts).filter (fun x => s ∈ sites M x)).card ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hProb : ∀ M ∈ signedMenuCatalogue shifts, ∀ x ∈ signedMenuTrials M shifts,
      p ≤ (FiniteLaw.product (fun _ : ZMod n => μ)).probability (event M x)) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun draw => ¬CatalogueSuccess (signedMenuCatalogue shifts) (fun M => signedMenuTrials M shifts) event p draw)
      ≤ (1+6*(n : ℝ))^10 * (2*Real.exp (-((n : ℝ)*p^2/(64*K^2)))) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hK₀ : 0 < (K : ℝ) := by exact_mod_cast hK
  have hCount : ((signedMenuCatalogue shifts).card : ℝ) ≤ (1+6*(n : ℝ))^10 := by
    exact_mod_cast (card_le_card (subset_univ (signedMenuCatalogue shifts))).trans_eq
      (by rw [card_univ,card_signedMenu])
  have hSize : 0 < Fintype.card (ZMod n) := by rwa [ZMod.card]
  refine (catalogue_failure_le_sum μ _ _ sites event K hK hLocal hUse hp hp' hProb hSize).trans ?_
  calc
    _ ≤ ∑ _M ∈ signedMenuCatalogue shifts, 2*Real.exp (-((n : ℝ)*p^2/(64*K^2))) := by
      apply sum_le_sum
      intro M hM
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      rw [ZMod.card]
      let m : ℝ := (signedMenuTrials M shifts).card
      have hCard := signed_menu_trials_card M shifts B hShift ((mem_signedMenuCatalogue shifts M).mp hM)
      have hHalf : (n : ℝ)/2 ≤ m := by
        have hNat : n ≤ 2*(signedMenuTrials M shifts).card := by omega
        have hReal : (n : ℝ) ≤ 2*m := by dsimp only [m]; exact_mod_cast hNat
        linarith
      have hTerm := pow_le_pow_left₀ (show 0 ≤ ((n : ℝ)/2)*p by positivity)
        (mul_le_mul_of_nonneg_right hHalf hp) 2
      calc
        (n : ℝ)*p^2/(64*K^2) = (((n : ℝ)/2)*p)^2/(16*(n : ℝ)*K^2) := by field_simp; ring
        _ ≤ (m*p)^2/(16*(n : ℝ)*K^2) := div_le_div_of_nonneg_right hTerm (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCount (by positivity)

end

end Lax902677Proofs.CompactDense

end
