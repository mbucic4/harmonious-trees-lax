import Lax902677Proofs.Core.AffineCatalogue
import Lax902677Proofs.Core.DenseBranchScales
import Lax902677Proofs.Core.ExactFromMenus
import Lax902677Proofs.Core.LeafStatistics
import Lax902677Proofs.Core.SignedMenuProbability
import Lax902677Proofs.HallPaigeFanProbability

/-! ## Leaf Certificates -/

section

/-! Simultaneously select a leaf-model sample with the exact matching statistics. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

def LeafStatisticsGood (p d : ℝ) (draw : ZMod n → Fin 3) : Prop :=
    let raw := leafZeroSumModel draw
    (∀ i, |((raw i).card : ℝ)-n*p| < d) ∧
    (∀ i k, k ≠ 0 → ‖𝓕 (fun x => (indicator (raw i) x : ℂ)) k‖ < 2*d) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n, (a ≠ 0 ∨ i=2) →
      |((pairsFor raw j k a).card : ℝ)-n*p^2| < d+2)

theorem exists_leaf_raw_statistics_and {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1)
    (extra : (ZMod n → Fin 3) → Prop)
    (hFew : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) +
      (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (fun x => ¬extra x) < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw ∧ extra draw := by
  classical
  let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')
  let Fail := Fin 3 ⊕ ((Fin 3 × ZMod n) ⊕ (Fin 3 × Fin 3 × Fin 3 × ZMod n))
  let bad (u : Fail) (x : ZMod n → Fin 3) : Prop :=
    match u with
    | .inl i => d ≤ |((leafZeroSumModel x i).card : ℝ)-n*p|
    | .inr (.inl (i,k)) => k ≠ 0 ∧ 2*d ≤ ‖𝓕 (fun z => (indicator (leafZeroSumModel x i) z : ℂ)) k‖
    | .inr (.inr (i,j,k,a)) => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (a ≠ 0 ∨ i=2) ∧
        d+2 ≤ |((pairsFor (leafZeroSumModel x) j k a).card : ℝ)-n*p^2|
  let F := 4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)
  have hScale : Real.exp (-(t*d)+(n : ℝ)*t^2) ≤ Real.exp (-(t*d)+(n : ℝ)*(t*2)^2) := by
    apply Real.exp_le_exp.mpr
    have htSquare : t^2 ≤ (t*2)^2 := pow_le_pow_left₀ ht (by linarith) 2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htSquare (by positivity))
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  have hOne (u : Fail) : law.probability (bad u) ≤ F := by
    rcases u with i | ⟨i,k⟩ | ⟨i,j,k,a⟩
    · have htOne : t ≤ 1 := by linarith
      change law.probability _ ≤ _
      exact (leaf_card_and_fourier_tails hp hp' i ht htOne d).1.trans
        (by dsimp only [F]; linarith [Real.exp_nonneg (-(t*d)+(n : ℝ)*t^2)])
    · by_cases hk : k=0
      · simp [bad,hk,FiniteLaw.probability,hF₀]
      · have htOne : t ≤ 1 := by linarith
        have hTail := (leaf_card_and_fourier_tails hp hp' i ht htOne d).2 k hk
        exact (FiniteLaw.probability_mono law (fun x hx => hx.2)).trans
          (hTail.trans (mul_le_mul_of_nonneg_left hScale (by norm_num)))
    · by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (a ≠ 0 ∨ i=2)
      · obtain ⟨hij,hik,hjk,ha⟩ := h
        have hTail := leaf_pairs_tail hp hp' hij hik hjk a ha ht ht' d
        exact (FiniteLaw.probability_mono law (fun x hx => hx.2.2.2.2)).trans
          (hTail.trans (by dsimp only [F]; linarith [Real.exp_nonneg (-(t*d)+(n : ℝ)*(t*2)^2)]))
      · have hNo (x : ZMod n → Fin 3) : ¬bad (.inr (.inr (i,j,k,a))) x :=
          fun hx => h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩
        simp [FiniteLaw.probability,hNo,hF₀]
  have hProb : law.probability (fun x => ∃ u, bad u x) ≤
      (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) := by
    refine (law.probability_exists_le_sum bad).trans ?_
    apply (sum_le_sum (fun i (_ : i ∈ univ) => hOne i)).trans_eq
    have hCard : (Fintype.card Fail : ℝ) = 3+30*(n : ℝ) := by
      simp only [Fail,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_add,
        Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp only [sum_const,nsmul_eq_mul,card_univ,hCard,F]
  obtain ⟨draw,hNoBad,hExtra⟩ := law.exists_outside_two_events (fun x => ∃ u, bad u x)
    (fun x => ¬extra x) ((add_le_add hProb le_rfl).trans_lt hFew)
  have hDraw (i : Fail) : ¬bad i draw := fun h => hNoBad ⟨i,h⟩
  refine ⟨draw,?_,not_not.mp hExtra⟩
  exact ⟨fun i => not_le.mp (hDraw (.inl i)),
    fun i k hk => not_le.mp (fun h => hDraw (.inr (.inl (i,k))) ⟨hk,h⟩),
    fun i j k hij hik hjk a ha => not_le.mp (fun h => hDraw (.inr (.inr (i,j,k,a))) ⟨hij,hik,hjk,ha,h⟩)⟩

theorem exists_leaf_raw_statistics {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1)
    (hFew : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw := by
  obtain ⟨draw,h⟩ := exists_leaf_raw_statistics_and hp hp' ht ht' (fun _ => True)
    (by simpa [FiniteLaw.probability] using hFew)
  exact ⟨draw,h.1⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Leaf Catalogue -/

section

/-! One-variable affine membership lists in the compact leaf model. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {J : Type*} [DecidableEq J]

theorem leaf_joint_request_probability (requests : Finset J) (value : J → ZMod n)
    (wanted : J → Fin 3) (hInj : Set.InjOn value (requests : Set J))
    (hChannel : ∀ j ∈ requests, wanted j ≠ 0) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ∀ j ∈ requests, draw (value j) = wanted j) = p^requests.card := by
  classical
  let μ := exteriorLaw p hp hp'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let emb : requests ↪ ZMod n := ⟨fun j => value j.val,
    fun x y h => Subtype.ext (hInj x.property y.property h)⟩
  let test (f : requests → Fin 3) := ∀ i : requests, f i = wanted i.val
  have hEvt : (fun draw : ZMod n → Fin 3 => ∀ j ∈ requests, draw (value j) = wanted j) =
      (fun draw => test (draw ∘ emb)) := by
    funext draw
    apply propext
    exact ⟨fun h x => h x.val x.property,fun h j hj => h ⟨j,hj⟩⟩
  change law.probability _ = _
  rw [hEvt,← FiniteLaw.probability_map law (fun draw => draw ∘ emb) test]
  change ((FiniteLaw.product (fun _ : ZMod n => μ)).map (fun draw => draw ∘ emb)).probability test = _
  rw [FiniteLaw.restrict_product_sites μ emb,show test = (fun f => ∀ i : requests, f i = wanted i.val) from rfl,
    FiniteLaw.product_probability_all (fun _ : requests => μ) (fun i c => c = wanted i.val)]
  simp_rw [FiniteLaw.probability_atom]
  have hAtom (i : requests) : μ.weight (wanted i.val) = p := by
    simp [μ,exteriorLaw,exteriorWeight,hChannel _ i.property]
  simp only [hAtom,prod_const,card_univ,Fintype.card_coe]

theorem leaf_affine_catalogue_tail (requests : Finset J) (k : J → ℤ) (c : J → ZMod n)
    (wanted : J → Fin 3) (hk : ∀ j ∈ requests, k j ≠ 0) (hChannel : ∀ j ∈ requests, wanted j ≠ 0)
    (choices : Finset (ZMod n))
    (hInjective : ∀ x ∈ choices, Set.InjOn (fun j => (k j : ZMod n)*x+c j) (requests : Set J))
    (K : ℕ) (hK : 0 < K) (hBudget : (∑ j ∈ requests, (k j).natAbs) ≤ K)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) {t d : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ((successfulTrials choices (fun x f => ∀ j ∈ requests,
        f ((k j : ZMod n)*x+c j) = wanted j) draw).card : ℝ) ≤ choices.card*p^requests.card-d) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let offsets (_ : J) : Finset (ZMod n) := {0}
  have hLocal (x : ZMod n) (_ : x ∈ choices) (f g : ZMod n → Fin 3)
      (h : ∀ s ∈ affineSites requests k c offsets x, f s = g s) :
      (∀ j ∈ requests, f ((k j : ZMod n)*x+c j) = wanted j) ↔
      (∀ j ∈ requests, g ((k j : ZMod n)*x+c j) = wanted j) := by
    have hEq (j : J) (hj : j ∈ requests) : f ((k j : ZMod n)*x+c j) = g ((k j : ZMod n)*x+c j) := by
      apply h
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨0,mem_singleton_self _,by simp⟩⟩
    constructor
    · exact fun hf j hj => (hEq j hj).symm.trans (hf j hj)
    · exact fun hg j hj => (hEq j hj).trans (hg j hj)
  exact affine_catalogue_lower_tail (exteriorLaw p hp hp') requests k c offsets hk choices
    (fun x f => ∀ j ∈ requests, f ((k j : ZMod n)*x+c j) = wanted j) K hK
    (by simpa only [offsets,card_singleton,one_mul] using hBudget) hLocal ht htK
    (fun x hx => (leaf_joint_request_probability requests _ wanted (hInjective x hx) hChannel hp hp').ge)

end

end Lax902677Proofs.CompactDense

end

/-! ## Leaf Menu Sampling -/

section

/-! Choose a single leaf sample that satisfies the matching statistics and every signed menu. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

def leafMenuShifts (_ _ : Fin 3) : Finset (ZMod n) := {0}

def leafMenuEvent (M : SignedMenu n) (x : ZMod n) (draw : ZMod n → Fin 3) : Prop :=
  ∀ j ∈ signedMenuActive M, draw (signedMenuValue M j x) = leafChannel (signedMenuPart M j)

def LeafMenuSuccess (p : ℝ) (draw : ZMod n → Fin 3) : Prop :=
  CatalogueSuccess (signedMenuCatalogue leafMenuShifts) (fun M => signedMenuTrials M leafMenuShifts)
    leafMenuEvent (p^10) draw

theorem leaf_menu_failure_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hN : 400 ≤ n) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ¬LeafMenuSuccess p draw) ≤
        (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2)))) := by
  let sites (M : SignedMenu n) := affineSites (signedMenuActive M) (signedMenuSlope M)
    (signedMenuOffset M) (fun _ => {0})
  have hSize (M : SignedMenu n) : (signedMenuActive M).card ≤ 10 :=
    (card_le_card (subset_univ _)).trans_eq (by simp)
  have hSlope (M : SignedMenu n) (j : Fin 10) : signedMenuSlope M j ≠ 0 := by
    unfold signedMenuSlope
    split <;> decide
  apply signed_menu_failure_bound (exteriorLaw p hp hp') leafMenuShifts 1
      (fun _ _ => (card_singleton _).le) (by simpa using hN) sites leafMenuEvent 10 (by decide)
  · intro M _ x _ u v h
    have hEq (j : Fin 10) (hj : j ∈ signedMenuActive M) : u (signedMenuValue M j x) = v (signedMenuValue M j x) := by
      apply h
      exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨0,mem_singleton_self _,by simp [signedMenuValue]⟩⟩
    exact ⟨fun hu j hj => (hEq j hj).symm.trans (hu j hj),fun hv j hj => (hEq j hj).trans (hv j hj)⟩
  · intro M _ s
    refine (count_affine_site_uses (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M)
      (fun _ => {0}) (fun j _ => hSlope M j) _ s).trans ?_
    simp only [card_singleton,signedMenuSlope_natAbs,one_mul,sum_const]
    change (signedMenuActive M).card*1 ≤ 10
    rw [Nat.mul_one]
    exact hSize M
  · positivity
  · exact pow_le_one₀ hp (by linarith)
  · intro M _ x hx
    have hDistinct := signed_menu_trial_injective M leafMenuShifts (fun _ _ => mem_singleton_self _) hx
    have hOnce := leaf_joint_request_probability (signedMenuActive M) (fun j => signedMenuValue M j x)
      (fun j => leafChannel (signedMenuPart M j)) hDistinct (fun j _ => by unfold leafChannel; split <;> decide) hp hp'
    unfold leafMenuEvent
    rw [hOnce]
    exact pow_le_pow_of_le_one hp (by linarith) (hSize M)

theorem exists_leaf_statistics_and_signed_menus {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1) (hN : 400 ≤ n)
    (hBound : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2)))) < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw ∧ LeafMenuSuccess p draw :=
  exists_leaf_raw_statistics_and hp hp' ht ht' (LeafMenuSuccess p)
    ((add_le_add le_rfl (leaf_menu_failure_bound hp hp' hN)).trans_lt hBound)

theorem exists_leaf_statistics_menus_and {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1) (hN : 400 ≤ n)
    (extra : (ZMod n → Fin 3) → Prop) (e : ℝ)
    (hExtra : (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => ¬extra draw) ≤ e)
    (hBound : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2))))+e < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw ∧ LeafMenuSuccess p draw ∧ extra draw := by
  let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')
  have hUnion : law.probability (fun draw => ¬(LeafMenuSuccess p draw ∧ extra draw)) ≤
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(p^10)^2/(64*10^2))))+e := by
    rw [show (fun draw => ¬(LeafMenuSuccess p draw ∧ extra draw)) =
      (fun draw => ¬LeafMenuSuccess p draw ∨ ¬extra draw) from
        funext (fun _ => propext (by tauto))]
    exact (FiniteLaw.probability_or_le law _ _).trans (add_le_add (leaf_menu_failure_bound hp hp' hN) hExtra)
  exact exists_leaf_raw_statistics_and hp hp' ht ht' (fun draw => LeafMenuSuccess p draw ∧ extra draw)
    ((add_le_add le_rfl hUnion).trans_lt (by simpa only [add_assoc] using hBound))

end

end Lax902677Proofs.CompactDense

end

/-! ## Robust Leaf Sample -/

section

/-! The same leaf sample supports the dense exact matching and the local repair catalogue. -/

open Finset Filter
open scoped BigOperators Topology symmDiff ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

def DenseExactSampleGood {n : ℕ} [NeZero n] (raw : CyclicParts n) (b : ℝ) : Prop :=
  ∀ A : CyclicParts n, BalancedZero A → 0 ∉ A 0 → 0 ∉ A 1 →
    (∀ i, ((raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) → PerfectZeroSumMatching A

theorem exact_sample_size_bounds {n m : ℕ} [NeZero n] {b : ℝ} (hb : 0 ≤ b)
    (A raw : CyclicParts n)
    (hLow : (n : ℝ)^(1-b)/2+4*(n : ℝ)^(1-25*b) ≤ m)
    (hHigh : (m : ℝ) ≤ (n : ℝ)^(1-b))
    (hRaw : |((raw 0).card : ℝ)-m| ≤ (n : ℝ)^(1-25*b))
    (hClose : ((raw 0 ∆ A 0).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    (n : ℝ)^(1-b)/2+2*(n : ℝ)^(1-25*b) ≤ ((A 0).card : ℝ) ∧
    ((A 0).card : ℝ) ≤ 2*(n : ℝ)^(1-b) := by
  let B := (n : ℝ)^(1-25*b)
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hExp : (n : ℝ)^(1-50*b) ≤ B := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hBound := (abs_le.mp ((abs_card_sub_le_symmDiff (raw 0) (A 0)).trans (hClose.trans hExp)))
  have hBoundRaw := abs_le.mp hRaw
  have hBig : (n : ℝ)^(1-b)/2+4*B ≤ (n : ℝ)^(1-b) := hLow.trans hHigh
  have hNo : 0 ≤ (n : ℝ)^(1-b) := by positivity
  exact ⟨by linarith,by linarith⟩

theorem dense_final_probability_bounds {n m : ℕ} {b : ℝ} (hn : 0 < n)
    (hLower : (3/4 : ℝ)*(n : ℝ)^(1-b) ≤ m) (hUpper : (m : ℝ) ≤ (n : ℝ)^(1-b)) :
    (n : ℝ)^(-b)/2 ≤ (m : ℝ)/n ∧ (m : ℝ)/n ≤ (n : ℝ)^(-b) := by
  let N : ℝ := n
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hEq : N^(-b)*N = N^(1-b) := by
    nth_rw 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1
    ring
  constructor
  · apply (le_div_iff₀ hN).mpr
    change (N^(-b)/2)*N ≤ m
    rw [show (N^(-b)/2)*N = (N^(-b)*N)/2 by ring,hEq]
    linarith [show 0 ≤ N^(1-b) by positivity]
  · apply (div_le_iff₀ hN).mpr
    rwa [hEq]

private theorem leaf_shifts_in_block_shifts {n : ℕ} (i j : Fin 3) :
    leafMenuShifts i j ⊆ blockPartShifts n i j := by
  fin_cases i <;> fin_cases j <;> simp [leafMenuShifts,blockPartShifts,blockLabelWindow]

private theorem leaf_menu_part_membership {n : ℕ} [NeZero n] (draw : ZMod n → Fin 3)
    (i : Fin 3) (x : ZMod n) : draw x = leafChannel i → x ∈ leafModel draw i := by
  fin_cases i <;> simp [leafModel,leafChannel,sampledSet]

set_option maxHeartbeats 600000 in
theorem eventually_robust_leaf_sample_and {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n],
      let p := (denseFinalSize n b : ℝ)/n
      ∀ (extra : (ZMod n → Fin 3) → Prop),
      (∀ (hp : 0 ≤ p) (hp' : p ≤ 1/4),
        (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (fun draw => ¬extra draw) ≤ 1/2) →
      ∃ draw : ZMod n → Fin 3, LeafMenuSuccess p draw ∧ DenseExactSampleGood (leafZeroSumModel draw) b ∧
        (∀ i, |((leafModel draw i).card : ℝ)-denseFinalSize n b| ≤ (n : ℝ)^(3/5 : ℝ)) ∧ extra draw := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hSmallP : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb).comp hN).eventually (eventually_ge_atTop 4)
  filter_upwards [eventually_dense_final_size hb hb',eventually_dense_statistics_parameters hb hb'
    (K := 2) (C := 30) (E := 3) (ε := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_signed_menu_scale hb hb' (a := 1) (K := 10) (ε := 1/4) (by norm_num) (by norm_num) (by norm_num),
    eventually_exact_from_signed_menus hb hb' 1, hSmallP, eventually_ge_atTop (400 : ℕ)] with
    n hm hRaw hMenu hExact hSmallP hLarge
  intro inst p extra hExtra
  let N : ℝ := n
  let m := denseFinalSize n b
  let d := N^(3/5 : ℝ)
  let t := d/(2*N*2^2)
  let B := N^(1-25*b)
  have hn : 0 < n := by omega
  have hN₀ : 0 < N := by dsimp only [N]; exact_mod_cast hn
  have hN₁ : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hML,hMU,hmN,hRoom,hTarget⟩ := hm
  obtain ⟨hpLow,hpUpper⟩ := dense_final_probability_bounds hn hML hMU
  have hp₁ : 0 ≤ p := by dsimp only [p]; positivity
  have hp₂ : p ≤ 1/4 := by
    refine hpUpper.trans ?_
    rw [Real.rpow_neg hN₀.le,one_div]
    exact (inv_le_inv₀ (by positivity : 0 < N^b) (by norm_num : (0 : ℝ) < 4)).mpr hSmallP
  obtain ⟨ht,htK,hTail,hScale⟩ := hRaw
  obtain ⟨hCount,hUniform⟩ := hMenu p hpLow
  simp only [one_mul] at hCount hUniform
  have hLess := add_lt_add_of_lt_of_le (add_lt_add hTail hUniform) (le_refl (1/2 : ℝ))
  rw [show (1/4:ℝ)+1/4+1/2=1 by norm_num] at hLess
  obtain ⟨draw,hGood,hCatalogue,hPass⟩ := exists_leaf_statistics_menus_and hp₁ hp₂ ht htK hLarge
    extra (1/2) (hExtra hp₁ hp₂) hLess
  have hCenter : N*p = m := by change N*((m : ℝ)/N)=m; field_simp
  have hSizes (i : Fin 3) : |((leafModel draw i).card : ℝ)-m| ≤ d := by
    have h := hGood.1 i
    change |((leafZeroSumModel draw i).card : ℝ)-N*p| < d at h
    rw [hCenter,leafZeroSumModel,flipThird_card] at h
    exact h.le
  refine ⟨draw,hCatalogue,(fun A hA hZero₀ hZero₁ hClose => ?_),hSizes,hPass⟩
  have hDegree : N*p^2 = targetDegree n m := by
    change N*((m : ℝ)/N)^2=(m : ℝ)^2/N
    field_simp
  have hd : 1 ≤ d := Real.one_le_rpow hN₁ (by norm_num)
  have hCardGood (i : Fin 3) : |((leafZeroSumModel draw i).card : ℝ)-m| ≤ B := by
    have h := hGood.1 i
    change |((leafZeroSumModel draw i).card : ℝ)-N*p| < d at h
    rw [hCenter] at h
    exact h.le.trans (by linarith)
  have hPairGood (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : ZMod n)
      (ha : a ≠ 0 ∨ i=2) : |((pairsFor (leafZeroSumModel draw) j k a).card : ℝ)-targetDegree n m| ≤ B := by
    have h := hGood.2.2 i j k hij hik hjk a ha
    change |((pairsFor (leafZeroSumModel draw) j k a).card : ℝ)-N*p^2| < d+2 at h
    rw [hDegree] at h
    exact h.le.trans (by linarith)
  have hFourierGood (i : Fin 3) (a : ZMod n) (ha : a ≠ 0) :
      ‖𝓕 (fun x => (indicator (leafZeroSumModel draw i) x : ℂ)) a‖ ≤ B :=
    (hGood.2.1 i a ha).le.trans (by linarith)
  obtain ⟨hLower,hUpper⟩ := exact_sample_size_bounds hb.le A (leafZeroSumModel draw) hRoom hMU (hCardGood 0) (hClose 0)
  apply hExact A (leafZeroSumModel draw) (A 0).card m hA hZero₀ hZero₁ rfl hmN hLower hUpper hClose
    hCardGood hPairGood hFourierGood hTarget leafMenuShifts (fun _ _ => mem_singleton_self _)
    leaf_shifts_in_block_shifts (fun _ _ => (card_singleton _).le)
  intro M hM
  let C := successfulTrials (signedMenuTrials M leafMenuShifts) (leafMenuEvent M) draw
  have hC := signed_menu_success_has_supply leafMenuShifts 1 (fun _ _ => (card_singleton _).le) hLarge
    leafMenuEvent (show 0 ≤ p^10 by positivity) draw hCatalogue M hM
  refine ⟨C,hCount.trans hC,?_⟩
  intro z hz i hi
  have hGood := (mem_successfulTrials _ _ _ _).mp hz
  change signedMenuValue M i z ∈ flipThird (leafZeroSumModel draw) (signedMenuPart M i)
  rw [leafZeroSumModel,flipThird_involutive]
  exact leaf_menu_part_membership _ _ _ (hGood.2 i hi)

theorem eventually_robust_leaf_sample {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∃ draw : ZMod n → Fin 3,
      LeafMenuSuccess ((denseFinalSize n b : ℝ)/n) draw ∧
      DenseExactSampleGood (leafZeroSumModel draw) b := by
  filter_upwards [eventually_robust_leaf_sample_and hb hb'] with n h
  intro inst
  obtain ⟨draw,hMenu,hExact,_⟩ := h (fun _ => True) (fun _ _ => by simp [FiniteLaw.probability])
  exact ⟨draw,hMenu,hExact⟩

end

end Lax902677Proofs.CompactDense

end
