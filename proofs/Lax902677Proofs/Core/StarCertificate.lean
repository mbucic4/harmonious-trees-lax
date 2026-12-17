import Lax902677Proofs.Core.ExactRandomStats
import Lax902677Proofs.Core.LocalIndependence
import Lax902677Proofs.Core.ProductTail
import Lax902677Proofs.FiniteExpectations
import Lax902677Proofs.HallPaigeFanProbability
import Mathlib.Algebra.Order.Chebyshev

/-! ## Dense Product Statistics -/

section

/-! Count and Fourier concentration for local events with varying independent one-site laws. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n] {C : Type*} [Fintype C]

def productSiteDensity (μ : ZMod n → FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (z : ZMod n) : ℝ := (FiniteLaw.product μ).probability (fun x => z ∈ S x)

theorem local_product_card_tail (μ : ZMod n → FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (sites : ZMod n → Finset (ZMod n)) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ z, ∀ x y, (∀ s ∈ sites z, x s=y s) → (z ∈ S x ↔ z ∈ S y))
    (hUse : ∀ s, ((univ : Finset (ZMod n)).filter (fun z => s ∈ sites z)).card ≤ K)
    {t : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) (d : ℝ) :
    (FiniteLaw.product μ).probability
      (fun x => d ≤ |((S x).card : ℝ)-∑ z, productSiteDensity μ S z|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let count (x : ZMod n → C) := ((S x).card : ℝ)
  have hCount (x : ZMod n → C) : successfulTrials univ (fun z y => z ∈ S y) x = S x := by
    ext z
    simp
  have hLip : CoordinateLipschitz count K := by
    simpa only [count,hCount] using local_trial_count_lipschitz univ sites (fun z x => z ∈ S x)
      (fun z _ => hLocal z) hUse
  have hMean : (FiniteLaw.product μ).expect count = ∑ z, productSiteDensity μ S z := by
    simpa only [count,hCount,productSiteDensity] using
      expected_trial_count (FiniteLaw.product μ) univ (fun z x => z ∈ S x)
  have hh := product_bounded_difference_tail_variable μ count (show 0 < (K : ℝ) by exact_mod_cast hK)
    ht htK hLip d
  simpa only [hMean,count,ZMod.card] using hh

private theorem dft_weighted_membership (S : (ZMod n → C) → Finset (ZMod n))
    (x : ZMod n → C) (k : ZMod n) (L : ℂ →+ ℝ) :
    L (𝓕 (fun z => (indicator (S x) z : ℂ)) k) =
      weightedTrialCount univ (fun z y => z ∈ S y) (fun z => L (ZMod.stdAddChar (-(z*k)))) x := by
  classical
  rw [ZMod.dft_apply,map_sum,weightedTrialCount]
  apply sum_congr rfl
  intro z _
  by_cases h : z ∈ S x <;> simp [indicator,h]

theorem local_product_fourier_tail (μ : ZMod n → FiniteLaw C) (S : (ZMod n → C) → Finset (ZMod n))
    (sites : ZMod n → Finset (ZMod n)) (K : ℕ) (hK : 0 < K)
    (hLocal : ∀ z, ∀ x y, (∀ s ∈ sites z, x s=y s) → (z ∈ S x ↔ z ∈ S y))
    (hUse : ∀ s, ((univ : Finset (ZMod n)).filter (fun z => s ∈ sites z)).card ≤ K)
    (k : ZMod n) {t : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) (d : ℝ) :
    (FiniteLaw.product μ).probability
      (fun x => 2*d ≤ ‖𝓕 (fun z => (indicator (S x) z : ℂ)) k -
        𝓕 (fun z => (productSiteDensity μ S z : ℂ)) k‖) ≤
      4*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  let law := FiniteLaw.product μ
  let c (z : ZMod n) : ℂ := ZMod.stdAddChar (-(z*k))
  let mean := 𝓕 (fun z => (productSiteDensity μ S z : ℂ)) k
  let F (x : ZMod n → C) := 𝓕 (fun z => (indicator (S x) z : ℂ)) k - mean
  have hNorm (z : ZMod n) : ‖c z‖ = 1 := by simp only [c,ZMod.stdAddChar_apply,Circle.norm_coe]
  have hTail (L : ℂ →+ ℝ) (hL : ∀ z, |L z| ≤ ‖z‖)
      (hMul : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ)*z)=r*L z) :
      law.probability (fun x => d ≤ |L (F x)|) ≤ 2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
    let count := weightedTrialCount univ (fun z x => z ∈ S x) (fun z => L (c z))
    have hWeight (z : ZMod n) (_ : z ∈ univ) : |L (c z)| ≤ 1 := (hL _).trans_eq (hNorm z)
    have hLip : CoordinateLipschitz count K :=
      weighted_local_trial_count_lipschitz univ sites _ _ hWeight (fun z _ => hLocal z) hUse
    have hExpect : law.expect count=L mean := by
      dsimp only [count]
      rw [expected_weighted_trial_count]
      change _ = L (𝓕 (fun z => (productSiteDensity μ S z : ℂ)) k)
      rw [ZMod.dft_apply,map_sum]
      apply sum_congr rfl
      intro z _
      change L (c z)*productSiteDensity μ S z = L (c z*(productSiteDensity μ S z : ℂ))
      rw [mul_comm (c z),hMul,mul_comm]
    have hEq (x : ZMod n → C) : count x - law.expect count = L (F x) := by
      rw [hExpect,map_sub]
      exact congrArg (fun y => y-L mean) (dft_weighted_membership S x k L).symm
    have hh := product_bounded_difference_tail_variable μ count (show 0 < (K : ℝ) by exact_mod_cast hK)
      ht htK hLip d
    change law.probability (fun x => d ≤ |count x-law.expect count|) ≤ _ at hh
    simpa only [hEq,ZMod.card] using hh
  have hR := hTail Complex.reAddGroupHom Complex.abs_re_le_norm (fun r z => by simp)
  have hI := hTail Complex.imAddGroupHom Complex.abs_im_le_norm (fun r z => by simp)
  have hEvent (x : ZMod n → C) (hx : 2*d ≤ ‖F x‖) : d ≤ |(F x).re| ∨ d ≤ |(F x).im| := by
    by_contra! h
    linarith [Complex.norm_le_abs_re_add_abs_im (F x)]
  exact (FiniteLaw.probability_mono law hEvent).trans
    ((FiniteLaw.probability_or_le law _ _).trans ((add_le_add hR hI).trans_eq (by ring)))

end

end Lax902677Proofs.CompactDense

end

/-! ## Star Thinning -/

section

/-! Equalize the marginal retention probabilities of the star-child positions. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {G Ω : Type*} [Fintype G] [DecidableEq G] [Fintype Ω]

def unrestrictedCoin (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : FiniteLaw Bool where
  weight := bernoulliWeight p
  nonnegative c := by
    cases c
    · simpa [bernoulliWeight] using sub_nonneg.mpr hp'
    · simpa [bernoulliWeight] using hp
  total := by rw [Fintype.sum_bool]; simp [bernoulliWeight]

def starEligible (A D : Ω → Finset G) (π : G ≃ G) (g : G) (sample : Ω) : Prop :=
  g ∉ A sample ∧ π g ∉ D sample

def starPositions (A D : Ω → Finset G) (π : G ≃ G) (ω : Ω × (G → Bool)) : Finset G := by
  classical
  exact univ.filter (fun x => starEligible A D π x ω.1 ∧ ω.2 x = true)

theorem star_thinning_product_law (μ : FiniteLaw Ω) (A D : Ω → Finset G) (π : G ≃ G)
    {p : ℝ} (hp : 0 ≤ p) (hP : ∀ g, p ≤ μ.probability (starEligible A D π g)) :
    ∃ coins : G → FiniteLaw Bool,
      let draw := μ.pair (FiniteLaw.product coins)
      (∀ g, draw.probability (fun x => g ∈ starPositions A D π x) = p) ∧
      (∀ g, draw.probability (fun x => g ∈ univ \ (A x.1 ∪ starPositions A D π x)) =
        1-μ.probability (fun a => g ∈ A a)-p) ∧
      ∀ g, draw.probability (fun x => g ∈ univ \ (D x.1 ∪ (starPositions A D π x).map π.toEmbedding)) =
        1-μ.probability (fun a => g ∈ D a)-p := by
  classical
  let q (g : G) := μ.probability (starEligible A D π g)
  let chance (g : G) := p/q g
  have hq (g : G) : 0 ≤ q g := μ.probability_nonnegative _
  have hChance (g : G) : chance g ≤ 1 := by
    by_cases h : q g = 0
    · simp [chance,h]
    · exact (div_le_one ((hq g).lt_of_ne (Ne.symm h))).mpr (hP g)
  let ν (g : G) := unrestrictedCoin (chance g) (div_nonneg hp (hq g)) (hChance g)
  let law := μ.pair (FiniteLaw.product ν)
  have hJ (g : G) : law.probability (fun x => g ∈ starPositions A D π x) = p := by
    have hEq (x : Ω × (G → Bool)) : g ∈ starPositions A D π x ↔ starEligible A D π g x.1 ∧ x.2 g = true := by
      simp [starPositions]
    simp_rw [hEq]
    have hFactor : law.probability (fun x => starEligible A D π g x.1 ∧ x.2 g = true) =
        q g*(FiniteLaw.product ν).probability (fun coins => coins g = true) :=
      probability_pair_and μ (FiniteLaw.product ν) (starEligible A D π g) (fun coins => coins g = true)
    rw [hFactor,product_coordinate_atom ν g true]
    change q g * chance g = p
    by_cases h : q g = 0
    · have hLe := hP g
      change p ≤ q g at hLe
      rw [h] at hLe
      have hp' := le_antisymm hLe hp
      simp [h,hp']
    · dsimp only [chance]
      field_simp
  have hDisjointUnion (P Q : (Ω × (G → Bool)) → Prop) (h : ∀ x, ¬(P x ∧ Q x)) :
      law.probability (fun x => ¬(P x ∨ Q x)) = 1-law.probability P-law.probability Q := by
    rw [FiniteLaw.probability_not]
    have hSum : law.probability (fun x => P x ∨ Q x) = law.probability P+law.probability Q := by
      simp only [FiniteLaw.probability,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hP : P x <;> by_cases hQ : Q x
      · exact (h x ⟨hP,hQ⟩).elim
      · simp [hP,hQ]
      · simp [hP,hQ]
      · simp [hP,hQ]
    rw [hSum]
    ring
  have hOld (P : Ω → Prop) : law.probability (fun x => P x.1) = μ.probability P := by
    simpa only [and_true,FiniteLaw.probability_true,mul_one] using
      probability_pair_and μ (FiniteLaw.product ν) P (fun _ => True)
  refine ⟨ν,hJ,?_ ,?_⟩
  · intro g
    have hDisj (x : Ω × (G → Bool)) : ¬(g ∈ A x.1 ∧ g ∈ starPositions A D π x) := by
      rintro ⟨hA,hJ'⟩
      exact ((mem_filter.mp hJ').2.1.1) hA
    have hEq (x : Ω × (G → Bool)) :
        g ∈ univ \ (A x.1 ∪ starPositions A D π x) ↔ ¬(g ∈ A x.1 ∨ g ∈ starPositions A D π x) := by simp
    simp_rw [hEq]
    rw [hDisjointUnion _ _ hDisj,hOld (fun a => g ∈ A a),hJ]
  · intro g
    let y := π.symm g
    have hMap (x : Ω × (G → Bool)) :
        g ∈ (starPositions A D π x).map π.toEmbedding ↔ y ∈ starPositions A D π x := by
      simp [y,mem_map_equiv]
    have hDisj (x : Ω × (G → Bool)) : ¬(g ∈ D x.1 ∧ y ∈ starPositions A D π x) := by
      rintro ⟨hD,hJ'⟩
      apply ((mem_filter.mp hJ').2.1.2)
      simpa [y] using hD
    have hEq (x : Ω × (G → Bool)) :
        g ∈ univ \ (D x.1 ∪ (starPositions A D π x).map π.toEmbedding) ↔
          ¬(g ∈ D x.1 ∨ y ∈ starPositions A D π x) := by
      simp only [mem_sdiff,mem_univ,true_and,mem_union,hMap]
    simp_rw [hEq]
    rw [hDisjointUnion _ _ hDisj,hOld (fun a => g ∈ D a),hJ]

theorem star_thinning_law (μ : FiniteLaw Ω) (A D : Ω → Finset G) (π : G ≃ G)
    {p : ℝ} (hp : 0 ≤ p) (hP : ∀ g, p ≤ μ.probability (starEligible A D π g)) :
    ∃ draw : FiniteLaw (Ω × (G → Bool)),
      (∀ g, draw.probability (fun x => g ∈ starPositions A D π x) = p) ∧
      (∀ g, draw.probability (fun x => g ∈ univ \ (A x.1 ∪ starPositions A D π x)) =
        1-μ.probability (fun a => g ∈ A a)-p) ∧
      ∀ g, draw.probability (fun x => g ∈ univ \ (D x.1 ∪ (starPositions A D π x).map π.toEmbedding)) =
        1-μ.probability (fun a => g ∈ D a)-p := by
  obtain ⟨coins,h⟩ := star_thinning_product_law μ A D π hp hP
  exact ⟨μ.pair (FiniteLaw.product coins),h⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Paired Product Law -/

section

/-! Regard reservations and their independent thinning coins as one independent coin per site. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {I C D : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Fintype D]

def splitProductDraw (draw : I → C × D) : (I → C) × (I → D) :=
  (fun i => (draw i).1,fun i => (draw i).2)

theorem split_paired_product_law (μ : I → FiniteLaw C) (ν : I → FiniteLaw D) :
    (FiniteLaw.product (fun i => (μ i).pair (ν i))).map splitProductDraw =
      (FiniteLaw.product μ).pair (FiniteLaw.product ν) := by
  classical
  apply FiniteLaw.ext_weight
  rintro ⟨f,g⟩
  rw [← FiniteLaw.probability_atom,← FiniteLaw.probability_atom,FiniteLaw.probability_map]
  have hMap : (fun x : I → C × D => splitProductDraw x = (f,g)) =
      (fun x : I → C × D => x = fun i => (f i,g i)) := by
    funext x
    apply propext
    constructor
    · intro h
      funext i
      exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
    · rintro rfl
      rfl
  rw [hMap,FiniteLaw.probability_atom,FiniteLaw.probability_atom]
  change (∏ i, (μ i).weight (f i)*(ν i).weight (g i)) =
    (∏ i, (μ i).weight (f i))*(∏ i, (ν i).weight (g i))
  rw [prod_mul_distrib]

theorem pair_probability_first {C D : Type*} [Fintype C] [Fintype D] (μ : FiniteLaw C)
    (ν : FiniteLaw D) (event : C → Prop) :
    (μ.pair ν).probability (fun pair => event pair.1) = μ.probability event := by
  simpa only [and_true,FiniteLaw.probability_true,mul_one] using
    probability_pair_and μ ν event (fun _ => True)

theorem unavailable_second_probability_le {C D : Type*} [Fintype C] [Fintype D] (μ : FiniteLaw C)
    (ν : FiniteLaw D) (good : C → D → Prop) :
    μ.probability (fun x => ¬∃ y, good x y) ≤ (μ.pair ν).probability (fun p => ¬good p.1 p.2) := by
  rw [← pair_probability_first μ ν (fun x => ¬∃ y, good x y)]
  exact FiniteLaw.probability_mono _ (fun p h => fun hh => h ⟨p.2,hh⟩)

theorem independent_of_disjoint_product_sites [Nonempty C] (μ : I → FiniteLaw C)
    (S T : Finset I) (hDisj : Disjoint S T) (A B : (I → C) → Prop)
    (hA : ∀ x y, (∀ i ∈ S, x i=y i) → (A x ↔ A y))
    (hB : ∀ x y, (∀ i ∈ T, x i=y i) → (B x ↔ B y)) :
    (FiniteLaw.product μ).probability (fun x => A x ∧ B x) =
      (FiniteLaw.product μ).probability A*(FiniteLaw.product μ).probability B := by
  let law := FiniteLaw.product μ
  let copy := FiniteLaw.product (fun _ : I => law)
  let diag (x : I → I → C) (i : I) := x i i
  have hMap : copy.map diag = law := product_diagonal μ
  have ha (x y : I → I → C) (h : ∀ i ∈ S, x i=y i) : A (diag x) ↔ A (diag y) :=
    hA _ _ (fun i hi => congrFun (h i hi) i)
  have hb (x y : I → I → C) (h : ∀ i ∈ T, x i=y i) : B (diag x) ↔ B (diag y) :=
    hB _ _ (fun i hi => congrFun (h i hi) i)
  change law.probability _ = law.probability A*law.probability B
  rw [← hMap,FiniteLaw.probability_map,FiniteLaw.probability_map,FiniteLaw.probability_map]
  exact independent_of_disjoint_sites law S T hDisj (fun x => A (diag x)) (fun x => B (diag x)) ha hb

end

end Lax902677Proofs.CompactDense

end

/-! ## Star Locality -/

section

/-! Thinning and removing retained positions preserve local dependence. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {G C : Type*} [Fintype G] [DecidableEq G] [Fintype C]

def starInputSites (sitesA sitesD : G → Finset G) (π : G ≃ G) (x : G) : Finset G :=
  insert x (sitesA x ∪ sitesD (π x))

def starSample (A D : (G → C) → Finset G) (π : G ≃ G) (x : G → C × Bool) : Finset G :=
  starPositions A D π (splitProductDraw x)

def starFreeLabels (A D : (G → C) → Finset G) (π : G ≃ G) (x : G → C × Bool) : Finset G :=
  univ \ (A (splitProductDraw x).1 ∪ starSample A D π x)

def starFreeColours (A D : (G → C) → Finset G) (π : G ≃ G) (x : G → C × Bool) : Finset G :=
  univ \ (D (splitProductDraw x).1 ∪ (starSample A D π x).map π.toEmbedding)

theorem star_eligibility_lower {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (A D : Ω → Finset G) (π : G ≃ G) {p a d : ℝ}
    (hA : ∀ x, μ.probability (fun s => x ∈ A s) ≤ a)
    (hD : ∀ x, μ.probability (fun s => x ∈ D s) ≤ d)
    (hRoom : p+a+d ≤ 1) (x : G) : p ≤ μ.probability (starEligible A D π x) := by
  have hUnion := (FiniteLaw.probability_or_le μ (fun s => x ∈ A s) (fun s => π x ∈ D s)).trans
    (add_le_add (hA x) (hD (π x)))
  have hEq : starEligible A D π x = (fun s => ¬(x ∈ A s ∨ π x ∈ D s)) := by
    funext s
    exact propext (by unfold starEligible; tauto)
  rw [hEq,FiniteLaw.probability_not]
  linarith

theorem star_input_site_uses (sitesA sitesD : G → Finset G) (π : G ≃ G) {Ka Kd : ℕ}
    (hA : ∀ s, ((univ : Finset G).filter (fun x => s ∈ sitesA x)).card ≤ Ka)
    (hD : ∀ s, ((univ : Finset G).filter (fun x => s ∈ sitesD x)).card ≤ Kd)
    (s : G) : ((univ : Finset G).filter (fun x => s ∈ starInputSites sitesA sitesD π x)).card ≤ 1+Ka+Kd := by
  let SA := (univ : Finset G).filter (fun x => s ∈ sitesA x)
  let SD := ((univ : Finset G).filter (fun x => s ∈ sitesD x)).map π.symm.toEmbedding
  have hSub : (univ : Finset G).filter (fun x => s ∈ starInputSites sitesA sitesD π x) ⊆ {s} ∪ SA ∪ SD := by
    intro x hx
    rcases mem_insert.mp (mem_filter.mp hx).2 with rfl | h
    · exact mem_union_left _ (mem_union_left _ (mem_singleton_self _))
    · rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      · exact mem_union_right _ (mem_map.mpr ⟨π x,mem_filter.mpr ⟨mem_univ _,h⟩,π.symm_apply_apply x⟩)
  have hS : SD.card ≤ Kd := by simpa only [SD,card_map] using hD s
  have hA' : SA.card ≤ Ka := hA s
  exact (card_le_card hSub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (by simpa using Nat.add_le_add_left hA' 1)) hS))

theorem star_sample_local (A D : (G → C) → Finset G) (sitesA sitesD : G → Finset G) (π : G ≃ G)
    (hA : ∀ u x y, (∀ s ∈ sitesA u, x s=y s) → (u ∈ A x ↔ u ∈ A y))
    (hD : ∀ u x y, (∀ s ∈ sitesD u, x s=y s) → (u ∈ D x ↔ u ∈ D y))
    (u : G) (x y : G → C × Bool) (h : ∀ s ∈ starInputSites sitesA sitesD π u, x s=y s) :
    (u ∈ starSample A D π x ↔ u ∈ starSample A D π y) ∧
      (u ∈ starFreeLabels A D π x ↔ u ∈ starFreeLabels A D π y) ∧
      (π u ∈ starFreeColours A D π x ↔ π u ∈ starFreeColours A D π y) := by
  have hAx := hA u (splitProductDraw x).1 (splitProductDraw y).1
    (fun s hs => congrArg Prod.fst (h s (mem_insert_of_mem (mem_union_left _ hs))))
  have hDx := hD (π u) (splitProductDraw x).1 (splitProductDraw y).1
    (fun s hs => congrArg Prod.fst (h s (mem_insert_of_mem (mem_union_right _ hs))))
  have hCoin : (splitProductDraw x).2 u=(splitProductDraw y).2 u :=
    congrArg Prod.snd (h u (mem_insert_self _ _))
  have hTest (z : G → C × Bool) : u ∈ starSample A D π z ↔
      starEligible A D π u (splitProductDraw z).1 ∧ (splitProductDraw z).2 u=true :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hJ : u ∈ starSample A D π x ↔ u ∈ starSample A D π y := by
    simp only [hTest,starEligible,hCoin,hAx,hDx]
  refine ⟨hJ,?_,?_⟩
  · simp only [starFreeLabels,mem_sdiff,mem_univ,true_and,mem_union,hAx,hJ]
  · simp only [starFreeColours,mem_sdiff,mem_univ,true_and,mem_union,mem_map_equiv,Equiv.symm_apply_apply,hDx,hJ]

end

end Lax902677Proofs.CompactDense

end

/-! ## Star Variance -/

section

/-! Local dependence gives a square-root error for each star quota. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {Ω J : Type*} [Fintype Ω] [DecidableEq J]

def eventValue (E : Ω → Prop) (ω : Ω) : ℝ := if E ω then 1 else 0

private theorem expect_event_value (μ : FiniteLaw Ω) (E : Ω → Prop) :
    μ.expect (eventValue E) = μ.probability E := by
  unfold FiniteLaw.expect FiniteLaw.probability
  apply sum_congr rfl
  intro x _
  by_cases h : E x <;> simp [eventValue,h]

theorem expectation_le (μ : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expect f ≤ μ.expect g := by
  unfold FiniteLaw.expect
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonnegative x))

theorem expectation_sum (μ : FiniteLaw Ω) (S : Finset J) (f : J → Ω → ℝ) :
    μ.expect (fun x => ∑ j ∈ S, f j x) = ∑ j ∈ S, μ.expect (f j) := by
  unfold FiniteLaw.expect
  simp_rw [mul_sum]
  exact sum_comm

private theorem expect_abs_sq_le_expect_sq (μ : FiniteLaw Ω) (f : Ω → ℝ) :
    (μ.expect (fun x => |f x|))^2 ≤ μ.expect (fun x => (f x)^2) := by
  let t := μ.expect (fun x => |f x|)
  have h : 0 ≤ μ.expect (fun x => (|f x|-t)^2) := by
    have hh := expectation_le μ (f := fun _ => 0) (g := fun x => (|f x|-t)^2) (fun _ => sq_nonneg _)
    rwa [FiniteLaw.expect_const] at hh
  have hEq (x : Ω) : (|f x|-t)^2 = f x^2 - 2*t*|f x|+t^2 := by
    calc
      _ = |f x|^2 - 2*t*|f x|+t^2 := by ring
      _ = _ := by rw [sq_abs]
  simp_rw [hEq,FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_mul_left,FiniteLaw.expect_const] at h
  change 0 ≤ μ.expect (fun x => f x^2)-2*t*t+t^2 at h
  nlinarith

theorem expected_local_count_error (μ : FiniteLaw Ω) (events : J → Ω → Prop) (S : Finset J)
    (near : J → Finset J) (D : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hMean : ∀ i ∈ S, μ.probability (events i)=p)
    (hNear : ∀ i ∈ S, (S ∩ near i).card ≤ D)
    (hIndependent : ∀ i ∈ S, ∀ j ∈ S, j ∉ near i →
      μ.probability (fun x => events i x ∧ events j x)=p*p) :
    μ.expect (fun x => |(∑ i ∈ S, eventValue (events i) x)-(S.card : ℝ)*p|) ≤
      Real.sqrt ((D : ℝ)*S.card) := by
  let g (i : J) (x : Ω) := eventValue (events i) x-p
  have hCentered (x : Ω) : (∑ i ∈ S, eventValue (events i) x)-(S.card : ℝ)*p =
      ∑ i ∈ S, g i x := by
    simp [g,sum_sub_distrib,nsmul_eq_mul]
  have hCov (i : J) (hi : i ∈ S) (j : J) (hj : j ∈ S) (hSep : j ∉ near i) :
      μ.expect (fun x => g i x*g j x) = 0 := by
    have hProd (x : Ω) : g i x*g j x =
        eventValue (fun y => events i y ∧ events j y) x -
          p*eventValue (events i) x - p*eventValue (events j) x + p*p := by
      have hMul : eventValue (events i) x*eventValue (events j) x =
          eventValue (fun y => events i y ∧ events j y) x := by
        by_cases h1 : events i x <;> by_cases h2 : events j x <;> simp [eventValue,h1,h2]
      dsimp only [g]
      rw [← hMul]
      ring
    simp_rw [hProd,FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_mul_left,FiniteLaw.expect_const,
      expect_event_value,hMean _ hi,hMean _ hj,hIndependent _ hi _ hj hSep]
    ring
  have hCovBound (i j : J) : μ.expect (fun x => g i x*g j x) ≤ 1 := by
    have h := expectation_le μ (f := fun x => g i x*g j x) (g := fun _ => 1) (fun x => ?_)
    · rwa [FiniteLaw.expect_const] at h
    · have hG (i : J) : |g i x| ≤ 1 := by
        apply abs_le.mpr
        dsimp only [g,eventValue]
        split_ifs <;> constructor <;> linarith
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ (hG _) (abs_nonneg _) (hG _))
  have hVariance : μ.expect (fun x => (∑ i ∈ S, g i x)^2) ≤ (D : ℝ)*S.card := by
    simp_rw [pow_two,sum_mul,mul_sum,expectation_sum]
    calc
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (if j ∈ near i then (1 : ℝ) else 0) := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        by_cases h : j ∈ near i
        · simpa only [if_pos h] using hCovBound i j
        · simp only [if_neg h,hCov i hi j hj h,le_refl]
      _ ≤ ∑ _i ∈ S, (D : ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]
        exact_mod_cast hNear i hi
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  simp_rw [hCentered]
  have hSquare := (expect_abs_sq_le_expect_sq μ (fun x => ∑ i ∈ S, g i x)).trans hVariance
  have hRoot := Real.sq_sqrt (show 0 ≤ (D : ℝ)*S.card by positivity)
  have ht : 0 ≤ μ.expect (fun x => |∑ i ∈ S, g i x|) := by
    have h := expectation_le μ (f := fun _ => 0) (g := fun x => |∑ i ∈ S, g i x|) (fun _ => abs_nonneg _)
    rwa [FiniteLaw.expect_const] at h
  nlinarith [Real.sqrt_nonneg ((D : ℝ)*S.card)]

end

end Lax902677Proofs.CompactDense

end

/-! ## Star Quota Error -/

section

/-! The sum of star quota errors is bounded by the number of blocks and their local dependence. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {Ω J G : Type*} [Fintype Ω] [DecidableEq J] [DecidableEq G]

theorem expected_star_quota_errors (μ : FiniteLaw Ω) (active : Finset J) (blocks : J → Finset G)
    (capacity : ℕ) (hCapacity : ∑ j ∈ active, (blocks j).card ≤ capacity)
    (quota : J → ℕ) (event : G → Ω → Prop) (near : G → Finset G) (D : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hMean : ∀ x, μ.probability (event x)=p) (hNear : ∀ x, (near x).card ≤ D)
    (hInd : ∀ x y, y ∉ near x → μ.probability (fun ω => event x ω ∧ event y ω)=p*p)
    (hRound : ∀ j ∈ active, |((blocks j).card : ℝ)*p-quota j| ≤ 1) :
    μ.expect (fun ω => ∑ j ∈ active,
      |(((blocks j).filter (fun x => event x ω)).card : ℝ)-quota j|) ≤
      Real.sqrt ((D : ℝ)*active.card*capacity)+active.card := by
  let count (j : J) (ω : Ω) : ℝ := ((blocks j).filter (fun x => event x ω)).card
  let err (j : J) (ω : Ω) : ℝ := |count j ω-(quota j : ℝ)|
  let scale (j : J) := Real.sqrt ((D : ℝ)*(blocks j).card)
  have hCount (j : J) (ω : Ω) : count j ω=∑ x ∈ blocks j, eventValue (event x) ω := by
    dsimp only [count]
    rw [show (((blocks j).filter (fun x => event x ω)).card : ℝ) =
      ∑ _x ∈ (blocks j).filter (fun x => event x ω), (1 : ℝ) by simp, sum_filter]
    rfl
  have hLocal (j : J) (hj : j ∈ active) : μ.expect (err j) ≤ scale j+1 := by
    have hVariance := expected_local_count_error μ event (blocks j) near D hp hp'
      (fun x _ => hMean x)
      (fun x _ => (card_le_card inter_subset_right).trans (hNear x))
      (fun x _ y _ => hInd x y)
    have hDom (ω : Ω) : err j ω ≤ |count j ω-((blocks j).card : ℝ)*p|+1 := by
      dsimp only [err]
      calc
        _ = |(count j ω-((blocks j).card : ℝ)*p)+(((blocks j).card : ℝ)*p-quota j)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (hRound j hj))
    refine (expectation_le μ hDom).trans ?_
    rw [FiniteLaw.expect_add,FiniteLaw.expect_const]
    refine add_le_add ?_ le_rfl
    simpa only [scale,hCount] using hVariance
  have hSquare : (∑ j ∈ active, scale j)^2 ≤ (D : ℝ)*active.card*capacity := by
    have hCauchy := (active.val.map scale).sq_sum_le_card_mul_sum_sq
    have hCS : (∑ j ∈ active, scale j)^2 ≤ (active.card : ℝ)*∑ j ∈ active, (scale j)^2 := by
      simpa only [Finset.sum,Multiset.map_map,Function.comp_def,Multiset.card_map,Finset.card] using hCauchy
    have hSq (j : J) : (scale j)^2 = (D : ℝ)*(blocks j).card := Real.sq_sqrt (by positivity)
    simp_rw [hSq,← mul_sum] at hCS
    have hC : (∑ j ∈ active, ((blocks j).card : ℝ)) ≤ (capacity : ℝ) := by exact_mod_cast hCapacity
    refine hCS.trans ?_
    calc
      _ = ((D : ℝ)*active.card)*(∑ j ∈ active, ((blocks j).card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  have hScale : (∑ j ∈ active, scale j) ≤ Real.sqrt ((D : ℝ)*active.card*capacity) := by
    have hs := Real.sq_sqrt (show 0 ≤ (D : ℝ)*active.card*capacity by positivity)
    have hNonneg : 0 ≤ ∑ j ∈ active, scale j := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
    nlinarith [Real.sqrt_nonneg ((D : ℝ)*active.card*capacity)]
  change μ.expect (fun ω => ∑ j ∈ active, err j ω) ≤ _
  rw [expectation_sum]
  refine (sum_le_sum hLocal).trans ?_
  rw [sum_add_distrib]
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add hScale le_rfl

end

end Lax902677Proofs.CompactDense

end

/-! ## Star Fourier -/

section

/-! After thinning, the free label and color sets have Fourier concentration. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n] {C : Type*} [Fintype C]

theorem star_free_fourier_tails (μ : FiniteLaw C) (A D : (ZMod n → C) → Finset (ZMod n))
    (π : ZMod n ≃ ZMod n) (sitesA sitesD : ZMod n → Finset (ZMod n)) (Ka Kd : ℕ)
    (hLocalA : ∀ u x y, (∀ s ∈ sitesA u, x s=y s) → (u ∈ A x ↔ u ∈ A y))
    (hLocalD : ∀ u x y, (∀ s ∈ sitesD u, x s=y s) → (u ∈ D x ↔ u ∈ D y))
    (hUseA : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesA u)).card ≤ Ka)
    (hUseD : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesD u)).card ≤ Kd)
    {p a d : ℝ} (hp : 0 ≤ p)
    (hA : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ A draw)=a)
    (hD : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ D draw)=d)
    (hRoom : p+a+d ≤ 1) :
    ∃ coins : ZMod n → FiniteLaw Bool,
      let laws (x : ZMod n) := μ.pair (coins x)
      let law := FiniteLaw.product laws
      let K := 1+Ka+Kd
      (∀ x, law.probability (fun z => x ∈ starSample A D π z)=p) ∧
      ∀ (k : ZMod n), k ≠ 0 → ∀ (t ε : ℝ), 0 ≤ t → t*K ≤ 1 →
        (law.probability (fun z => 2*ε ≤ ‖𝓕 (fun x => (indicator (starFreeLabels A D π z) x : ℂ)) k‖) ≤
          4*Real.exp (-(t*ε)+(n : ℝ)*(t*K)^2)) ∧
        (law.probability (fun z => 2*ε ≤ ‖𝓕 (fun x => (indicator (starFreeColours A D π z) x : ℂ)) k‖) ≤
          4*Real.exp (-(t*ε)+(n : ℝ)*(t*K)^2)) := by
  let raw := FiniteLaw.product (fun _ : ZMod n => μ)
  obtain ⟨coins,hJ,hV,hC⟩ := star_thinning_product_law raw A D π hp
    (star_eligibility_lower raw A D π (fun x => (hA x).le) (fun x => (hD x).le) hRoom)
  let laws (x : ZMod n) := μ.pair (coins x)
  let law := FiniteLaw.product laws
  let K := 1+Ka+Kd
  have hMap : law.map splitProductDraw = raw.pair (FiniteLaw.product coins) :=
    split_paired_product_law _ _
  have hJ' (x : ZMod n) : law.probability (fun z => x ∈ starSample A D π z)=p := by
    change law.probability (fun z => x ∈ starPositions A D π (splitProductDraw z))=p
    rw [← FiniteLaw.probability_map law splitProductDraw (fun z => x ∈ starPositions A D π z),hMap]
    exact hJ x
  have hVC (x : ZMod n) : productSiteDensity laws (starFreeLabels A D π) x = 1-a-p := by
    unfold productSiteDensity
    simp only [starFreeLabels,starSample]
    rw [← FiniteLaw.probability_map law splitProductDraw
      (fun z => x ∈ univ \ (A z.1 ∪ starPositions A D π z)),hMap,hV x,hA x]
  have hCC (x : ZMod n) : productSiteDensity laws (starFreeColours A D π) x = 1-d-p := by
    unfold productSiteDensity
    simp only [starFreeColours,starSample]
    rw [← FiniteLaw.probability_map law splitProductDraw
      (fun z => x ∈ univ \ (D z.1 ∪ (starPositions A D π z).map π.toEmbedding)),hMap,hC x,hD x]
  let sites := starInputSites sitesA sitesD π
  have hUses (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites u)).card ≤ K :=
    star_input_site_uses sitesA sitesD π hUseA hUseD s
  have hReindex (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites (π.symm u))).card ≤ K := by
    have hSet : ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites (π.symm u))) =
        ((univ : Finset (ZMod n)).filter (fun u => s ∈ sites u)).map π.toEmbedding := by
      ext u
      simp only [mem_map_equiv,mem_filter,mem_univ,true_and]
    rw [hSet,card_map]
    exact hUses s
  have hVLocal (u : ZMod n) (x y : ZMod n → C × Bool) (h : ∀ s ∈ sites u, x s=y s) :
      u ∈ starFreeLabels A D π x ↔ u ∈ starFreeLabels A D π y :=
    (star_sample_local A D sitesA sitesD π hLocalA hLocalD u x y h).2.1
  have hCLocal (u : ZMod n) (x y : ZMod n → C × Bool) (h : ∀ s ∈ sites (π.symm u), x s=y s) :
      u ∈ starFreeColours A D π x ↔ u ∈ starFreeColours A D π y := by
    simpa only [Equiv.apply_symm_apply] using (star_sample_local A D sitesA sitesD π hLocalA hLocalD
      (π.symm u) x y h).2.2
  refine ⟨coins,hJ',fun k hk t ε ht htK => ⟨?_,?_⟩⟩
  · have hTail := local_product_fourier_tail laws (starFreeLabels A D π) sites K
      (by dsimp only [K]; omega) hVLocal hUses k ht htK ε
    simpa only [hVC,dft_constant,hk,ite_false,sub_zero] using hTail
  · have hTail := local_product_fourier_tail laws (starFreeColours A D π) (sites ∘ π.symm) K
      (by dsimp only [K]; omega) hCLocal hReindex k ht htK ε
    simpa only [hCC,dft_constant,hk,ite_false,sub_zero] using hTail

end

end Lax902677Proofs.CompactDense

end

/-! ## Star Certificate -/

section

/-! The two free sets and all star allocations obey their bounds for the same thinning. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n] {C J : Type*} [Fintype C] [Nonempty C] [DecidableEq J]

def starQuotaError (active : Finset J) (blocks : J → Finset (ZMod n)) (quota : J → ℕ)
    (retained : Finset (ZMod n)) : ℝ :=
  ∑ j ∈ active, |(((blocks j) ∩ retained).card : ℝ)-quota j|

def StarSampleGood (A D : (ZMod n → C) → Finset (ZMod n)) (π : ZMod n ≃ ZMod n)
    (active : Finset J) (blocks : J → Finset (ZMod n)) (quota : J → ℕ) (d E : ℝ)
    (draw : ZMod n → C) (coins : ZMod n → Bool) : Prop :=
  let R := starPositions A D π (draw,coins)
  let V := univ \ (A draw ∪ R)
  let U := univ \ (D draw ∪ R.map π.toEmbedding)
  starQuotaError active blocks quota R < E ∧
    ∀ k : ZMod n, k ≠ 0 → ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ < 2*d ∧
      ‖𝓕 (fun x => (indicator U x : ℂ)) k‖ < 2*d

private theorem probability_ge_bound {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (f : Ω → ℝ)
    (hNonneg : ∀ x, 0 ≤ f x) {E : ℝ} (hE : 0 < E) :
    μ.probability (fun x => E ≤ f x) ≤ μ.expect f/E := by
  apply (le_div_iff₀ hE).mpr
  rw [FiniteLaw.probability,FiniteLaw.expect,Finset.sum_mul]
  apply sum_le_sum
  intro x _
  by_cases h : E ≤ f x
  · rw [if_pos h]
    exact mul_le_mul_of_nonneg_left h (μ.nonnegative x)
  · rw [if_neg h,zero_mul]
    exact mul_nonneg (μ.nonnegative x) (hNonneg x)

theorem star_certificate_failure (μ : FiniteLaw C) (A D : (ZMod n → C) → Finset (ZMod n))
    (π : ZMod n ≃ ZMod n) (sitesA sitesD : ZMod n → Finset (ZMod n)) (Ka Kd La Ld : ℕ)
    (hLocalA : ∀ u x y, (∀ s ∈ sitesA u, x s=y s) → (u ∈ A x ↔ u ∈ A y))
    (hLocalD : ∀ u x y, (∀ s ∈ sitesD u, x s=y s) → (u ∈ D x ↔ u ∈ D y))
    (hUseA : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesA u)).card ≤ Ka)
    (hUseD : ∀ s, ((univ : Finset (ZMod n)).filter (fun u => s ∈ sitesD u)).card ≤ Kd)
    (hSitesA : ∀ u, (sitesA u).card ≤ La) (hSitesD : ∀ u, (sitesD u).card ≤ Ld)
    {p a d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hA : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ A draw)=a)
    (hD : ∀ x, (FiniteLaw.product (fun _ : ZMod n => μ)).probability (fun draw => x ∈ D draw)=d)
    (hRoom : p+a+d ≤ 1) (active : Finset J) (blocks : J → Finset (ZMod n))
    (hTotal : ∑ j ∈ active, (blocks j).card ≤ n) (quota : J → ℕ)
    (hRound : ∀ j ∈ active, |((blocks j).card : ℝ)*p-quota j| ≤ 1)
    {t ε E : ℝ} (ht : 0 ≤ t) (htK : t*(1+Ka+Kd) ≤ 1) (hE : 0 < E) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun draw => ¬∃ coins, StarSampleGood A D π active blocks quota ε E draw coins) ≤
      8*(n : ℝ)*Real.exp (-(t*ε)+(n : ℝ)*(t*(1+Ka+Kd))^2)+
        (Real.sqrt ((↑((1+La+Ld)*(1+Ka+Kd) : ℕ) : ℝ)*active.card*n)+active.card)/E := by
  let raw := FiniteLaw.product (fun _ : ZMod n => μ)
  obtain ⟨coins,hMean,hFourier⟩ := star_free_fourier_tails μ A D π sitesA sitesD Ka Kd hLocalA hLocalD hUseA hUseD
    hp hA hD hRoom
  let laws (x : ZMod n) := μ.pair (coins x)
  let law := FiniteLaw.product laws
  let K : ℕ := 1+Ka+Kd
  let L : ℕ := 1+La+Ld
  have htK' : t*(K : ℝ) ≤ 1 := by simpa only [K,Nat.cast_add,Nat.cast_one] using htK
  let sites := starInputSites sitesA sitesD π
  let footprint (u : ZMod n) := (univ : Finset (ZMod n)).filter (fun v => u ∈ sites v)
  let near (u : ZMod n) := (sites u).biUnion footprint
  have hFoot (u : ZMod n) : (footprint u).card ≤ K := star_input_site_uses sitesA sitesD π hUseA hUseD u
  have hSites (u : ZMod n) : (sites u).card ≤ L := by
    have hCount := (card_insert_le u (sitesA u ∪ sitesD (π u))).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add (hSitesA u) (hSitesD (π u)))) 1)
    change (sites u).card ≤ _ at hCount
    dsimp only [L]
    omega
  have hNear (u : ZMod n) : (near u).card ≤ L*K := by
    exact card_biUnion_le.trans ((sum_le_sum (fun v _ => hFoot v)).trans (by
      rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ (hSites u)))
  let event (u : ZMod n) (x : ZMod n → C × Bool) : Prop := u ∈ starSample A D π x
  have hIndependent (u v : ZMod n) (h : v ∉ near u) :
      law.probability (fun x => event u x ∧ event v x)=p*p := by
    have hDisj : Disjoint (sites u) (sites v) :=
      disjoint_left.mpr (fun s hs hs' => h (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,hs'⟩⟩))
    have hEq (w : ZMod n) (x y : ZMod n → C × Bool) (h : ∀ s ∈ sites w, x s=y s) :
        event w x ↔ event w y := (star_sample_local A D sitesA sitesD π hLocalA hLocalD w x y h).1
    have hProd := independent_of_disjoint_product_sites laws (sites u) (sites v) hDisj (event u) (event v) (hEq u) (hEq v)
    change law.probability (fun x => event u x ∧ event v x) = law.probability (event u)*law.probability (event v) at hProd
    rw [show law.probability (event u)=p from hMean u,show law.probability (event v)=p from hMean v] at hProd
    exact hProd
  have hExpected := expected_star_quota_errors law active blocks n hTotal quota event near (L*K) hp hp'
    hMean hNear hIndependent hRound
  let err (x : ZMod n → C × Bool) := starQuotaError active blocks quota (starSample A D π x)
  have hError (x : ZMod n → C × Bool) : err x =
      ∑ j ∈ active, |(((blocks j).filter (fun u => event u x)).card : ℝ)-quota j| := by
    unfold err starQuotaError
    apply sum_congr rfl
    intro j _
    rw [filter_mem_eq_inter]
  have hBadCount : law.probability (fun x => E ≤ err x) ≤
      (Real.sqrt ((↑(L*K : ℕ) : ℝ)*active.card*n)+active.card)/E :=
    (probability_ge_bound law err (fun x => sum_nonneg (fun _ _ => abs_nonneg _)) hE).trans
      (div_le_div_of_nonneg_right (by
        convert hExpected using 1
        congr 1
        funext ω
        rw [hError]
        apply sum_congr rfl
        intro j _
        apply congrArg (fun S : Finset (ZMod n) => |(S.card : ℝ)-quota j|)
        ext u
        simp only [mem_filter]) hE.le)
  let fail (k : ZMod n) (x : ZMod n → C × Bool) : Prop := k ≠ 0 ∧
    (2*ε ≤ ‖𝓕 (fun u => (indicator (starFreeLabels A D π x) u : ℂ)) k‖ ∨
      2*ε ≤ ‖𝓕 (fun u => (indicator (starFreeColours A D π x) u : ℂ)) k‖)
  let B := Real.exp (-(t*ε)+(n : ℝ)*(t*(K : ℝ))^2)
  have hFail (k : ZMod n) : law.probability (fail k) ≤ 8*B := by
    by_cases hk : k=0
    · simp [fail,hk,FiniteLaw.probability,B,Real.exp_nonneg]
    · obtain ⟨hV,hC⟩ := hFourier k hk t ε ht htK'
      refine (FiniteLaw.probability_mono law (fun x h => h.2)).trans
        ((FiniteLaw.probability_or_le law _ _).trans ((add_le_add hV hC).trans_eq ?_))
      change 4*B+4*B=8*B
      ring
  have hFreq : law.probability (fun x => ∃ k, fail k x) ≤ 8*(n : ℝ)*B := by
    refine (law.probability_exists_le_sum fail).trans ((sum_le_sum (fun k _ => hFail k)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    ring
  let good (draw : ZMod n → C) (noise : ZMod n → Bool) := StarSampleGood A D π active blocks quota ε E draw noise
  have hBad : law.probability (fun x => ¬good (splitProductDraw x).1 (splitProductDraw x).2) ≤
      8*(n : ℝ)*B+(Real.sqrt ((↑(L*K : ℕ) : ℝ)*active.card*n)+active.card)/E := by
    apply (FiniteLaw.probability_mono law (F := fun x => (∃ k, fail k x) ∨ E ≤ err x) ?_).trans
      ((FiniteLaw.probability_or_le law _ _).trans (add_le_add hFreq hBadCount))
    intro x h
    by_contra! hAll
    apply h
    exact ⟨hAll.2,fun k hk => ⟨not_le.mp (fun hh => hAll.1 k ⟨hk,Or.inl hh⟩),
      not_le.mp (fun hh => hAll.1 k ⟨hk,Or.inr hh⟩)⟩⟩
  have hMap : law.map splitProductDraw = raw.pair (FiniteLaw.product coins) := split_paired_product_law _ _
  have hPush : (raw.pair (FiniteLaw.product coins)).probability (fun x => ¬good x.1 x.2) ≤
      8*(n : ℝ)*B+(Real.sqrt ((↑(L*K : ℕ) : ℝ)*active.card*n)+active.card)/E := by
    rwa [← hMap,FiniteLaw.probability_map]
  exact (unavailable_second_probability_le raw (FiniteLaw.product coins) good).trans
    (by simpa only [B,L,K,Nat.cast_add,Nat.cast_one] using hPush)

end

end Lax902677Proofs.CompactDense

end
