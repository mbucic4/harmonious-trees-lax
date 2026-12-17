import Lax902677Proofs.Core.AffineCatalogue
import Lax902677Proofs.Core.CyclicFibres
import Lax902677Proofs.Core.DensePathGeometry
import Lax902677Proofs.Core.ExactRandomStats
import Lax902677Proofs.Core.LeafStatistics
import Lax902677Proofs.Core.ProductTail
import Lax902677Proofs.Core.SignedMenuProbability
import Lax902677Proofs.HallPaigeFanProbability

/-! ## Shifted Sites -/

section

/-! Fibre counts for locality neighborhoods translated to a pair of sites. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

variable {n : ℕ} [NeZero n]

noncomputable section

def shiftedSites (offsets : Finset (ZMod n)) (x : ZMod n) : Finset (ZMod n) :=
  offsets.image (x + ·)

theorem count_shifted_site_uses (offsets : Finset (ZMod n)) (sites : Finset (ZMod n))
    (y : ZMod n) :
    (sites.filter (fun x => y ∈ shiftedSites offsets x)).card ≤ offsets.card := by
  have hSub : sites.filter (fun x => y ∈ shiftedSites offsets x) ⊆ offsets.image (fun d => y-d) := by
    intro x hx
    obtain ⟨d,hd,hEq⟩ := mem_image.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨d,hd,by rw [← hEq, add_sub_cancel_right]⟩
  exact (card_le_card hSub).trans card_image_le

theorem count_reflected_shifted_site_uses (offsets : Finset (ZMod n)) (sites : Finset (ZMod n))
    (a y : ZMod n) :
    (sites.filter (fun x => y ∈ shiftedSites offsets (-a-x))).card ≤ offsets.card := by
  have hSub : sites.filter (fun x => y ∈ shiftedSites offsets (-a-x)) ⊆
      offsets.image (fun d => -a+d-y) := by
    intro x hx
    obtain ⟨d,hd,hEq⟩ := mem_image.mp (mem_filter.mp hx).2
    exact mem_image.mpr ⟨d,hd,by rw [← hEq]; abel⟩
  exact (card_le_card hSub).trans card_image_le

theorem count_pair_site_uses (L R : Finset (ZMod n)) (sites : Finset (ZMod n)) (a y : ZMod n) :
    (sites.filter (fun x => y ∈ shiftedSites L x ∪ shiftedSites R (-a-x))).card ≤ L.card+R.card := by
  rw [show (sites.filter (fun x => y ∈ shiftedSites L x ∪ shiftedSites R (-a-x))) =
      sites.filter (fun x => y ∈ shiftedSites L x) ∪ sites.filter (fun x => y ∈ shiftedSites R (-a-x)) by
    ext x
    simp only [mem_filter,mem_union]
    tauto]
  exact (card_union_le _ _).trans (Nat.add_le_add (count_shifted_site_uses L sites y)
    (count_reflected_shifted_site_uses R sites a y))

def overlappingPairSites (L R : Finset (ZMod n)) (a : ZMod n) : Finset (ZMod n) := by
  classical
  exact univ.filter (fun x => ¬Disjoint (shiftedSites L x) (shiftedSites R (-a-x)))

theorem count_overlapping_pair_sites (L R : Finset (ZMod n)) (a : ZMod n) :
    (overlappingPairSites L R a).card ≤ 2*L.card*R.card := by
  classical
  let fibres (p : ZMod n × ZMod n) := (univ : Finset (ZMod n)).filter (fun x =>
    (2 : ZMod n)*x+(a+p.1-p.2)=0)
  have hSub : overlappingPairSites L R a ⊆ (L ×ˢ R).biUnion fibres := by
    intro x hx
    have hh : ¬Disjoint (shiftedSites L x) (shiftedSites R (-a-x)) := (mem_filter.mp hx).2
    rw [disjoint_left] at hh
    push_neg at hh
    obtain ⟨y,hy,hy'⟩ := hh
    obtain ⟨d,hd,hXd⟩ := mem_image.mp hy
    obtain ⟨e,he,hXe⟩ := mem_image.mp hy'
    refine mem_biUnion.mpr ⟨(d,e),mem_product.mpr ⟨hd,he⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (2 : ZMod n)*x+(a+d-e)=0
    linear_combination hXd-hXe
  apply (card_le_card hSub).trans (card_biUnion_le.trans _)
  have hFibre (p : ZMod n × ZMod n) : (fibres p).card ≤ 2 :=
    nat_affine_fibre_card_le (by decide : 0 < (2 : ℕ)) (a+p.1-p.2) 0
  simpa [sum_const,nsmul_eq_mul,card_product,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    sum_le_sum (fun p (_ : p ∈ L ×ˢ R) => hFibre p)

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Statistics -/

section

/-! Probability of a pair trial in the path model. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy
open scoped ZMod

noncomputable section

variable {n : ℕ} [NeZero n]

def pathZeroSumModel (steps used colorSteps : Finset (ZMod n)) (draw : ZMod n → PathCoin) : CyclicParts n :=
  flipThird (pathModel steps used colorSteps draw)

def pathSite (i : Fin 3) (x : ZMod n) := if i=2 then -x else x

theorem mem_path_zero_sum (steps used colorSteps : Finset (ZMod n)) (draw : ZMod n → PathCoin)
    (i : Fin 3) (x : ZMod n) :
    x ∈ pathZeroSumModel steps used colorSteps draw i ↔ pathSite i x ∈ pathModel steps used colorSteps draw i := by
  fin_cases i <;> simp [pathZeroSumModel,pathSite,flipThird,mem_negateSet]

theorem path_membership_local_sites (steps used colorSteps : Finset (ZMod n))
    (hUsed : used ⊆ steps) (i : Fin 3) (x : ZMod n) (u v : ZMod n → PathCoin)
    (h : ∀ s ∈ shiftedSites (pathFootprintOffsets steps colorSteps) (pathSite i x), u s = v s) :
    x ∈ pathZeroSumModel steps used colorSteps u i ↔ x ∈ pathZeroSumModel steps used colorSteps v i := by
  rw [mem_path_zero_sum,mem_path_zero_sum]
  apply path_membership_local steps used colorSteps hUsed
  intro a ha
  exact h _ (mem_image_of_mem _ ha)

private theorem path_first_two_channels (steps used colorSteps : Finset (ZMod n))
    (i : Fin 3) (hi : i ≠ 2) (draw : ZMod n → PathCoin) (x : ZMod n) :
    x ∈ pathZeroSumModel steps used colorSteps draw i ↔
      x ∈ pathZeroSumModel steps used colorSteps (fun g => ((draw g).1,(draw g).2.1,false)) i := by
  fin_cases i
  · rfl
  · rfl
  · exact (hi rfl).elim

private theorem path_third_channel (steps used colorSteps : Finset (ZMod n))
    (draw : ZMod n → PathCoin) (x : ZMod n) :
    x ∈ pathZeroSumModel steps used colorSteps draw 2 ↔
      retainedMark colorSteps (fun g => (draw g).2.2) (-x) := by
  classical
  rw [mem_path_zero_sum]
  change -x ∈ univ.filter (retainedMark colorSteps (fun z => (draw z).2.2)) ↔ _
  simp

theorem path_pair_probability (steps used colorSteps : Finset (ZMod n))
    (hUsed : used ⊆ steps) {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (i j : Fin 3) (hij : i ≠ j) (x y : ZMod n) (p : ℝ)
    (hChance : ∀ i x, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p)
    (hSep : i=2 ∨ j=2 ∨ Disjoint (shiftedSites (pathFootprintOffsets steps colorSteps) (pathSite i x))
      (shiftedSites (pathFootprintOffsets steps colorSteps) (pathSite j y))) :
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i ∧
        y ∈ pathZeroSumModel steps used colorSteps draw j) = p^2 := by
  let μ := bernoulliLaw qx hx hx'
  let ν := bernoulliLaw qy hy hy'
  let ρ := bernoulliLaw qz hz hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ.pair (ν.pair ρ))
  let A (l : Fin 3) (z : ZMod n) (draw : ZMod n → PathCoin) : Prop :=
    z ∈ pathZeroSumModel steps used colorSteps draw l
  have hFirstPair (l : Fin 3) (hl : l ≠ 2) (z w : ZMod n) :
      law.probability (fun d => A l z d ∧ A 2 w d) = law.probability (A l z) * law.probability (A 2 w) := by
    let first (f : ZMod n → Bool × Bool) := A l z (fun g => ((f g).1,(f g).2,false))
    let last (f : ZMod n → Bool) := retainedMark colorSteps f (-w)
    have hA : A l z = (fun draw => first (fun g => ((draw g).1,(draw g).2.1))) :=
      funext (fun draw => propext (path_first_two_channels steps used colorSteps l hl draw z))
    have hB : A 2 w = (fun draw => last (fun g => (draw g).2.2)) :=
      funext (fun draw => propext (path_third_channel steps used colorSteps draw w))
    rw [hA,hB]
    have hPair := product_last_channel_probability μ ν ρ first last
    have hOne := product_last_channel_probability μ ν ρ first (fun _ => True)
    have hTwo := product_last_channel_probability μ ν ρ (fun _ => True) last
    simp only [true_and,and_true,FiniteLaw.probability_true,one_mul,mul_one] at hOne hTwo
    have hOne' : law.probability (fun draw => first (fun g => ((draw g).1,(draw g).2.1))) =
        (FiniteLaw.product (fun _ : ZMod n => μ.pair ν)).probability first := hOne
    have hTwo' : law.probability (fun draw => last (fun g => (draw g).2.2)) =
        (FiniteLaw.product (fun _ : ZMod n => ρ)).probability last := hTwo
    rw [hOne',hTwo']
    exact hPair
  have hProduct : law.probability (fun draw => A i x draw ∧ A j y draw) =
      law.probability (A i x) * law.probability (A j y) := by
    rcases hSep with rfl | rfl | hDisj
    · have hJ : j ≠ 2 := hij.symm
      rw [show (fun draw => A 2 x draw ∧ A j y draw) = (fun draw => A j y draw ∧ A 2 x draw) from
        funext (fun draw => propext and_comm)]
      rw [hFirstPair j hJ y x, mul_comm]
    · exact hFirstPair i hij x y
    · exact independent_of_disjoint_sites (μ.pair (ν.pair ρ)) _ _ hDisj _ _
        (path_membership_local_sites steps used colorSteps hUsed i x)
        (path_membership_local_sites steps used colorSteps hUsed j y)
  change law.probability (fun draw => A i x draw ∧ A j y draw) = _
  rw [hProduct,show law.probability (A i x) = p from hChance i x,
    show law.probability (A j y) = p from hChance j y, pow_two]

private theorem count_path_affine_reads (offsets : Finset (ZMod n))
    {k : ℤ} (hk : k ≠ 0) (c s : ZMod n) :
    ((univ : Finset (ZMod n)).filter (fun x => s ∈ shiftedSites offsets ((k : ZMod n)*x+c))).card ≤
      offsets.card*k.natAbs := by
  classical
  have hSet (x : ZMod n) : shiftedSites offsets ((k : ZMod n)*x+c) =
      affineSites ({()} : Finset Unit) (fun _ => k) (fun _ => c) (fun _ => offsets) x := by
    ext y
    simp [shiftedSites,affineSites]
  simp_rw [hSet]
  simpa only [sum_singleton] using count_affine_site_uses ({()} : Finset Unit) (fun _ => k)
    (fun _ => c) (fun _ => offsets) (fun _ _ => hk) univ s

theorem path_pair_tail (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (i j : Fin 3) (hij : i ≠ j) (a : ZMod n)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hChance : ∀ i x, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p)
    {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    let C := (pathFootprintOffsets steps colorSteps).card
    t*(2*(C : ℝ)) ≤ 1 →
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => d+2*(C : ℝ)^2 ≤
        |((pairsFor (pathZeroSumModel steps used colorSteps draw) i j a).card : ℝ)-n*p^2|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*(2*(C : ℝ)))^2) := by
  classical
  dsimp only
  intro ht'
  let offsets := pathFootprintOffsets steps colorSteps
  let C := offsets.card
  let F (x : ZMod n) := shiftedSites offsets (pathSite i x) ∪ shiftedSites offsets (pathSite j (-a-x))
  let E (x : ZMod n) (draw : ZMod n → PathCoin) :=
    x ∈ pathZeroSumModel steps used colorSteps draw i ∧ -a-x ∈ pathZeroSumModel steps used colorSteps draw j
  let exception := if i=2 ∨ j=2 then ∅ else overlappingPairSites offsets offsets a
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  have hK : 0 < 2*C := by
    have hC : 0 < C := card_pos.mpr ⟨0,mem_insert_self _ _⟩
    omega
  have hException : (exception.card : ℝ) ≤ 2*(C : ℝ)^2 := by
    have hNat : exception.card ≤ 2*C^2 := by
      by_cases h : i=2 ∨ j=2
      · simp [exception,h]
      · simpa only [exception,if_neg h,C,pow_two,mul_assoc] using
          count_overlapping_pair_sites offsets offsets a
    exact_mod_cast hNat
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ F x)).card ≤ 2*C := by
    have hLeft : ((univ : Finset (ZMod n)).filter (fun x => s ∈ shiftedSites offsets (pathSite i x))).card ≤ C := by
      by_cases hi : i=2
      · simpa [pathSite,hi,C] using count_path_affine_reads offsets (show (-1 : ℤ) ≠ 0 by decide) 0 s
      · simpa [pathSite,hi,C] using count_path_affine_reads offsets (show (1 : ℤ) ≠ 0 by decide) 0 s
    have hRight : ((univ : Finset (ZMod n)).filter (fun x => s ∈ shiftedSites offsets (pathSite j (-a-x)))).card ≤ C := by
      by_cases hj : j=2
      · simpa [pathSite,hj,C,add_comm] using count_path_affine_reads offsets (show (1 : ℤ) ≠ 0 by decide) a s
      · simpa [pathSite,hj,C,sub_eq_add_neg,add_comm] using count_path_affine_reads offsets (show (-1 : ℤ) ≠ 0 by decide) (-a) s
    have hSet : ((univ : Finset (ZMod n)).filter (fun x => s ∈ F x)) =
        (univ.filter (fun x => s ∈ shiftedSites offsets (pathSite i x))) ∪
        (univ.filter (fun x => s ∈ shiftedSites offsets (pathSite j (-a-x)))) := by
      ext z
      simp only [F,mem_filter,mem_univ,mem_union,true_and]
    rw [hSet]
    exact (card_union_le _ _).trans (by omega)
  have hLocal (x : ZMod n) (u v : ZMod n → PathCoin) (h : ∀ s ∈ F x, u s = v s) : E x u ↔ E x v :=
    and_congr (path_membership_local_sites steps used colorSteps hUsed i x u v
      (fun s hs => h s (mem_union_left _ hs)))
      (path_membership_local_sites steps used colorSteps hUsed j (-a-x) u v (fun s hs => h s (mem_union_right _ hs)))
  have hP (x : ZMod n) (h : x ∉ exception) : law.probability (E x) = p^2 := by
    apply path_pair_probability steps used colorSteps hUsed hx hy hz hx' hy' hz' i j hij x (-a-x) p hChance
    by_cases hij₂ : i=2 ∨ j=2
    · rcases hij₂ with hi | hj
      · exact Or.inl hi
      · exact Or.inr (Or.inl hj)
    · apply Or.inr
      apply Or.inr
      have hi : i ≠ 2 := fun h => hij₂ (Or.inl h)
      have hj : j ≠ 2 := fun h => hij₂ (Or.inr h)
      have hGood : Disjoint (shiftedSites offsets x) (shiftedSites offsets (-a-x)) := by
        by_contra! hBad
        exact h (by simpa [exception,hij₂,overlappingPairSites] using hBad)
      simpa only [pathSite,if_neg hi,if_neg hj] using hGood
  have hEq (draw : ZMod n → PathCoin) :
      successfulTrials univ E draw = pairsFor (pathZeroSumModel steps used colorSteps draw) i j a := by
    ext x
    simp [E,pairsFor]
  have ht'' : t*((2*C : ℕ) : ℝ) ≤ 1 := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ht'
  have hTail := pair_count_tail_with_exceptions μ E F exception (2*C) hK hLocal hUse
    (sq_nonneg p) (by nlinarith : p^2 ≤ 1) hP ht ht'' d
  simp only [hEq,Nat.cast_mul,Nat.cast_ofNat] at hTail
  exact (FiniteLaw.probability_mono law (fun _ h => (add_le_add le_rfl hException).trans h)).trans hTail

theorem path_part_card_and_fourier_tails (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (i : Fin 3) (p : ℝ)
    (hChance : ∀ x, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p)
    {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    let D := (pathFootprintOffsets steps colorSteps).card
    let law := FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
    t*D ≤ 1 →
    (law.probability (fun draw => d ≤ |((pathZeroSumModel steps used colorSteps draw i).card : ℝ)-n*p|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*D)^2)) ∧
    (∀ k : ZMod n, k ≠ 0 → law.probability
      (fun draw => 2*d ≤ ‖𝓕 (fun x => (indicator (pathZeroSumModel steps used colorSteps draw i) x : ℂ)) k‖) ≤
      4*Real.exp (-(t*d)+(n : ℝ)*(t*D)^2)) := by
  classical
  dsimp only
  intro htD
  let offsets := pathFootprintOffsets steps colorSteps
  let D := offsets.card
  let sites (x : ZMod n) := shiftedSites offsets (pathSite i x)
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  have hD : 0 < D := card_pos.mpr ⟨0,mem_insert_self _ _⟩
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ D := by
    by_cases hi : i=2
    · simpa [sites,pathSite,hi,D] using count_path_affine_reads offsets (show (-1 : ℤ) ≠ 0 by decide) 0 s
    · simpa [sites,pathSite,hi,D] using count_path_affine_reads offsets (show (1 : ℤ) ≠ 0 by decide) 0 s
  exact ⟨local_part_card_tail μ _ sites D hD
      (fun z u v => path_membership_local_sites steps used colorSteps hUsed i z u v) hUse hChance ht htD d,
    fun k hk => local_part_fourier_tail μ _ sites D hD
      (fun z u v => path_membership_local_sites steps used colorSteps hUsed i z u v) hUse hChance k hk ht htD d⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Certificates -/

section

/-! Simultaneous existence of a path-model sample with the required exact statistics. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

def PathStatisticsGood (steps used colorSteps : Finset (ZMod n)) (p d : ℝ)
    (draw : ZMod n → PathCoin) : Prop :=
    let raw := pathZeroSumModel steps used colorSteps draw
    (∀ i, |((raw i).card : ℝ)-n*p| < d) ∧
    (∀ i k, k ≠ 0 → ‖𝓕 (fun x => (indicator (raw i) x : ℂ)) k‖ < 2*d) ∧
    (∀ i j : Fin 3, i ≠ j → ∀ a : ZMod n,
      |((pairsFor raw i j a).card : ℝ)-n*p^2| < d+2*(73 : ℝ)^2)

theorem exists_path_raw_statistics_and (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t)
    (htK : t*146 ≤ 1) (extra : (ZMod n → PathCoin) → Prop)
    (hFail : ∀ (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
        (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx → p ≤ qy → p ≤ qz →
      (∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colorSteps draw i) = p) →
      (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) +
        (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
          (fun x => ¬extra x) < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw ∧ extra draw := by
  classical
  obtain ⟨qx,qy,qz,hx,hy,hz,hx',hy',hz',hQx,hQy,hQz,hDensity⟩ :=
    exists_equal_density_path_model steps used colorSteps hUsed hSteps hActual hColors hp hp'
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let raw := pathZeroSumModel steps used colorSteps
  have hChance (i : Fin 3) (x : ZMod n) : law.probability (fun draw => x ∈ raw draw i) = p := by
    change (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p
    simp_rw [mem_path_zero_sum]
    exact hDensity (pathSite i x) i
  let C := (pathFootprintOffsets steps colorSteps).card
  have hBlock : (blockingOffsets steps).card ≤ 16 := by simpa [hSteps] using card_blockingOffsets_le steps
  have hColor : (blockingOffsets colorSteps).card ≤ 4 := by simpa [hColors] using card_blockingOffsets_le colorSteps
  have hCount : C ≤ 73 := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    have hImage (d : ZMod n) :
        ((insert 0 (blockingOffsets steps)).image (fun u => u-d)).card ≤ 17 :=
      card_image_le.trans ((card_insert_le _ _).trans (by omega))
    have hUnion : (steps.biUnion (fun d => (insert 0 (blockingOffsets steps)).image (fun u => u-d))).card ≤ 68 := by
      apply card_biUnion_le.trans
      exact (sum_le_sum (fun x _ => hImage x)).trans_eq (by simp [hSteps])
    omega
  have hC₁ : (C : ℝ) ≤ 73 := by exact_mod_cast hCount
  have htC : t*(2*(C : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) ht).trans htK
  have hCDouble : (C : ℝ) ≤ 2*C := by linarith [show (0 : ℝ) ≤ (C : ℝ) by positivity]
  have htC' : t*C ≤ 1 := (mul_le_mul_of_nonneg_left hCDouble ht).trans htC
  let T (K : ℝ) := Real.exp (-(t*d)+(n : ℝ)*(t*K)^2)
  have hT (K : ℝ) (h0 : 0 ≤ K) (hK : K ≤ 146) : T K ≤ T 146 := by
    apply Real.exp_le_exp.mpr
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ht h0) (mul_le_mul_of_nonneg_left hK ht) 2) (by positivity))
  let Bad := Fin 3 ⊕ ((Fin 3 × ZMod n) ⊕ (Fin 3 × Fin 3 × ZMod n))
  let event (u : Bad) (x : ZMod n → PathCoin) : Prop :=
    match u with
    | .inl i => d ≤ |((raw x i).card : ℝ)-n*p|
    | .inr (.inl (i,k)) => k ≠ 0 ∧ 2*d ≤ ‖𝓕 (fun z => (indicator (raw x i) z : ℂ)) k‖
    | .inr (.inr (i,j,a)) => i ≠ j ∧ d+2*(73 : ℝ)^2 ≤ |((pairsFor (raw x) i j a).card : ℝ)-n*p^2|
  have hLocal (i : Fin 3) := path_part_card_and_fourier_tails steps used colorSteps hUsed hx hy hz hx' hy' hz'
    i p (hChance i) ht d htC'
  have hBound (u : Bad) : law.probability (event u) ≤ 4*T 146 := by
    rcases u with i | ⟨i,k⟩ | ⟨i,j,a⟩
    · exact (hLocal i).1.trans (show 2*T C ≤ 4*T 146 by
        linarith [hT C (by positivity) (by linarith),show 0 ≤ T C by exact Real.exp_nonneg _])
    · by_cases hk : k = 0
      · simp [event,hk,FiniteLaw.probability,T,Real.exp_nonneg]
      · exact (FiniteLaw.probability_mono law (fun x h => h.2)).trans ((hLocal i).2 k hk |>.trans
          (mul_le_mul_of_nonneg_left (hT C (by positivity) (by linarith)) (by norm_num)))
    · by_cases hij : i = j
      · simp [event,hij,FiniteLaw.probability,T,Real.exp_nonneg]
      · have hTail := path_pair_tail steps used colorSteps hUsed hx hy hz hx' hy' hz' i j hij a
          hp (by linarith) hChance ht d htC
        have hCard : d+2*(C : ℝ)^2 ≤ d+2*(73 : ℝ)^2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hC₁ 2) (by norm_num))
        apply (FiniteLaw.probability_mono law (fun x h => hCard.trans h.2)).trans (hTail.trans ?_)
        change 2*T (2*C) ≤ 4*T 146
        linarith [hT (2*C) (by positivity) (by linarith),show 0 ≤ T (2*C) by exact Real.exp_nonneg _]
  have hProb : law.probability (fun x => ∃ u, event u x) ≤
      (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) := by
    refine (law.probability_exists_le_sum event).trans ?_
    apply (sum_le_sum (fun u (_ : u ∈ univ) => hBound u)).trans_eq
    have hN : (Fintype.card Bad : ℝ) = 3+12*(n : ℝ) := by
      simp only [Bad,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp only [sum_const,nsmul_eq_mul,card_univ,hN,T]
  obtain ⟨draw,hNoBad,hExtra⟩ := law.exists_outside_two_events (fun x => ∃ u, event u x)
    (fun x => ¬extra x)
    ((add_le_add hProb le_rfl).trans_lt (hFail qx qy qz hx hy hz hx' hy' hz' hQx hQy hQz hDensity))
  have hDraw (i : Bad) : ¬event i draw := fun h => hNoBad ⟨i,h⟩
  refine ⟨draw,?_,not_not.mp hExtra⟩
  exact ⟨fun i => not_le.mp (hDraw (.inl i)),
    fun i k hk => not_le.mp (fun h => hDraw (.inr (.inl (i,k))) ⟨hk,h⟩),
    fun i j hij a => not_le.mp (fun h => hDraw (.inr (.inr (i,j,a))) ⟨hij,h⟩)⟩

theorem exists_path_raw_statistics (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t)
    (htK : t*146 ≤ 1) (hFail : (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw := by
  obtain ⟨draw,h⟩ := exists_path_raw_statistics_and steps used colorSteps hUsed hSteps hActual hColors
    hp hp' ht htK (fun _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      simpa [FiniteLaw.probability] using hFail)
  exact ⟨draw,h.1⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Menu Sampling -/

section

/-! Choose a single path sample with the matching statistics and every signed menu. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

def pathMenuProbability (p : ℝ) : ℝ := (3/4)^160*(p/3)^10

def pathMenuEvent (steps used colorSteps : Finset (ZMod n)) (M : SignedMenu n)
    (x : ZMod n) (draw : ZMod n → PathCoin) : Prop :=
  ∀ j ∈ signedMenuActive M, signedMenuValue M j x ∈
    pathRequestedParts steps used colorSteps draw (signedMenuPart M j)

def PathMenuSuccess (steps used colorSteps : Finset (ZMod n)) (p : ℝ) (draw : ZMod n → PathCoin) : Prop :=
  CatalogueSuccess (signedMenuCatalogue (pathMenuShifts steps colorSteps))
    (fun M => signedMenuTrials M (pathMenuShifts steps colorSteps))
    (pathMenuEvent steps used colorSteps) (pathMenuProbability p) draw

theorem path_menu_failure_bound (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ steps)
    (hUsed : used ⊆ steps) (hSteps : steps.card ≤ 4) (hColors : colorSteps.card ≤ 2) (hN : 6800 ≤ n)
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz) (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p ≤ qy) (hqz : p ≤ qz) :
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => ¬PathMenuSuccess steps used colorSteps p draw) ≤
        (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2)))) := by
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let shift := pathMenuShifts steps colorSteps
  let O := pathFootprintOffsets steps colorSteps
  let sites (M : SignedMenu n) := affineSites (signedMenuActive M) (signedMenuSlope M)
    (signedMenuOffset M) (fun _ => O)
  have hSize (M : SignedMenu n) : (signedMenuActive M).card ≤ 10 :=
    (card_le_card (subset_univ _)).trans_eq (by simp)
  have hSlope (M : SignedMenu n) (j : Fin 10) : signedMenuSlope M j ≠ 0 := by
    unfold signedMenuSlope
    split <;> decide
  apply signed_menu_failure_bound μ shift 17 (path_menu_shifts_card steps colorSteps hSteps hColors)
      hN sites (pathMenuEvent steps used colorSteps) 730 (by decide)
  · intro M _ x _ u v h
    have hEq (j : Fin 10) (hj : j ∈ signedMenuActive M) :
        signedMenuValue M j x ∈ pathRequestedParts steps used colorSteps u (signedMenuPart M j) ↔
        signedMenuValue M j x ∈ pathRequestedParts steps used colorSteps v (signedMenuPart M j) :=
      path_requested_membership_local steps used colorSteps hZero hUsed _ _ u v
        (fun a ha => h _ (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ ha⟩))
    exact ⟨fun hu j hj => (hEq j hj).mp (hu j hj),fun hv j hj => (hEq j hj).mpr (hv j hj)⟩
  · intro M _ s
    refine (count_affine_site_uses (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M)
      (fun _ => O) (fun j _ => hSlope M j) _ s).trans ?_
    simp only [signedMenuSlope_natAbs,mul_one,sum_const]
    change (signedMenuActive M).card*O.card ≤ 730
    exact (Nat.mul_le_mul (hSize M) (path_footprint_offsets_card_le steps colorSteps hSteps hColors)).trans_eq (by decide)
  · unfold pathMenuProbability
    positivity
  · exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num))
      (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  · intro M _ x hxT
    let S := pathAffineSites (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M) (signedMenuPart M) x
    obtain ⟨hCount,hX,hZ⟩ := path_menu_affine_sites_compatible steps colorSteps M x hxT
    refine (path_request_chance_lower steps used colorSteps (S 0) (S 1) (S 2) hSteps hColors hCount hX hZ
      hp hp' hx hy hz hx' hy' hz' hqx (by linarith) (by linarith)).trans (law.probability_mono ?_)
    intro draw ⟨h0,h1,h2⟩ j hj
    have hPart (l : Fin 3) (hl : signedMenuPart M j=l) : signedMenuValue M j x ∈ S l :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hj,hl⟩)
    have hAt (l : Fin 3) (hl : signedMenuPart M j=l) :
        signedMenuValue M j x ∈ pathRequestedParts steps used colorSteps draw l := by
      fin_cases l
      · exact h0 (hPart _ hl)
      · exact h1 (hPart _ hl)
      · exact h2 (hPart _ hl)
    exact hAt _ rfl

theorem exists_path_statistics_and_signed_menus (steps used colorSteps : Finset (ZMod n))
    (hZero : 0 ∈ steps) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t) (ht' : t*146 ≤ 1) (hN : 6800 ≤ n)
    (hBound : (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2)))) < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw ∧
      PathMenuSuccess steps used colorSteps p draw :=
  exists_path_raw_statistics_and steps used colorSteps hUsed hSteps hActual hColors hp hp' ht ht'
    (PathMenuSuccess steps used colorSteps p)
    (fun _ _ _ hx hy hz hx' hy' hz' hqx hqy hqz _ =>
      (add_le_add le_rfl (path_menu_failure_bound steps used colorSteps hZero hUsed hSteps.le hColors.le hN
        hp (by linarith) hx hy hz hx' hy' hz' hqx hqy hqz)).trans_lt hBound)

theorem exists_path_statistics_menus_and (steps used colorSteps : Finset (ZMod n))
    (hZero : 0 ∈ steps) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t) (ht' : t*146 ≤ 1) (hN : 6800 ≤ n)
    (extra : (ZMod n → PathCoin) → Prop) (e : ℝ)
    (hExtra : ∀ (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
        (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx → p ≤ qy → p ≤ qz →
      (∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colorSteps draw i) = p) →
      (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => ¬extra draw) ≤ e)
    (hBound : (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) +
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2))))+e < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw ∧
      PathMenuSuccess steps used colorSteps p draw ∧ extra draw := by
  apply exists_path_raw_statistics_and steps used colorSteps hUsed hSteps hActual hColors hp hp' ht ht'
    (fun draw => PathMenuSuccess steps used colorSteps p draw ∧ extra draw)
  intro qx qy qz hx hy hz hx' hy' hz' hqx hqy hqz hDensity
  let law := FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
  have hUnion : law.probability (fun draw => ¬(PathMenuSuccess steps used colorSteps p draw ∧ extra draw)) ≤
      (1+6*(n : ℝ))^10*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(64*730^2))))+e := by
    rw [show (fun draw => ¬(PathMenuSuccess steps used colorSteps p draw ∧ extra draw)) =
      (fun draw => ¬PathMenuSuccess steps used colorSteps p draw ∨ ¬extra draw) from funext (fun _ => propext (by tauto))]
    exact (FiniteLaw.probability_or_le law _ _).trans (add_le_add
      (path_menu_failure_bound steps used colorSteps hZero hUsed hSteps.le hColors.le hN hp (by linarith)
        hx hy hz hx' hy' hz' hqx hqy hqz) (hExtra qx qy qz hx hy hz hx' hy' hz' hqx hqy hqz hDensity))
  exact (add_le_add le_rfl hUnion).trans_lt (by simpa only [add_assoc] using hBound)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Repair Sites -/

section

/-! The repair catalogue supplies a whole translated block of labels and up to two colours. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

set_option maxRecDepth 3000

variable {n : ℕ} [NeZero n]

def vertexPathRepairMenus (colorSteps : Finset (ZMod n)) : Finset (ZMod n × ZMod n) :=
  univ.filter fun ab => ab.1-ab.2 ∉ blockingOffsets colorSteps ∧ ab.2-ab.1 ∉ blockingOffsets colorSteps

def vertexPathRepairEvent (steps used colorSteps : Finset (ZMod n)) (ab : ZMod n × ZMod n)
    (x : ZMod n) (draw : ZMod n → PathCoin) : Prop :=
  (∀ d ∈ insert 0 steps, x+d ∈ pathModel steps used colorSteps draw 1) ∧
  x+ab.1 ∈ pathModel steps used colorSteps draw 2 ∧
  x+ab.2 ∈ pathModel steps used colorSteps draw 2

def VertexPathRepairSuccess (steps used colorSteps : Finset (ZMod n)) (p : ℝ)
    (draw : ZMod n → PathCoin) : Prop :=
  CatalogueSuccess (vertexPathRepairMenus colorSteps) (fun _ => (univ : Finset (ZMod n)))
    (vertexPathRepairEvent steps used colorSteps) (pathMenuProbability p) draw

private theorem incompatible_pair_disjoint (offsets : Finset (ZMod n)) (a b x : ZMod n)
    (h : a-b ∉ blockingOffsets offsets ∧ b-a ∉ blockingOffsets offsets) :
    Disjoint ({x+a,x+b} : Finset (ZMod n)) (suppressColorMarks offsets {x+a,x+b}) := by
  apply disjoint_left.mpr
  intro z hz hSupp
  obtain ⟨y,hy,hImage⟩ := mem_biUnion.mp hSupp
  obtain ⟨t,ht,he⟩ := mem_image.mp hImage
  have hDiff : z-y ∈ blockingOffsets offsets := by rwa [← he,add_sub_cancel_left]
  simp only [mem_insert,mem_singleton] at hz hy
  rcases hz with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (mem_erase.mp hDiff).1 (sub_self _)
  · exact h.1 (by simpa only [add_sub_add_left_eq_sub] using hDiff)
  · exact h.2 (by simpa only [add_sub_add_left_eq_sub] using hDiff)
  · exact (mem_erase.mp hDiff).1 (sub_self _)

set_option maxHeartbeats 1800000 in
theorem path_vertex_repair_catalogue_failure (steps used colorSteps : Finset (ZMod n))
    (hUsed : used ⊆ steps) (hSteps : steps.card ≤ 4) (hColors : colorSteps.card ≤ 2)
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz) (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p/3 ≤ qy) (hqz : p/3 ≤ qz) :
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => ¬VertexPathRepairSuccess steps used colorSteps p draw) ≤
      (n : ℝ)^2*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(16*511^2)))) := by
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let O := pathFootprintOffsets steps colorSteps
  let offsets (m : ZMod n × ZMod n) := insert m.1 (insert m.2 (insert 0 steps))
  let sites (m : ZMod n × ZMod n) := affineSites (offsets m) (fun _ => 1) id (fun _ => O)
  let event := vertexPathRepairEvent steps used colorSteps
  have hP₀ : 0 ≤ pathMenuProbability p := by unfold pathMenuProbability; positivity
  have hP₁ : pathMenuProbability p ≤ 1 := by
    unfold pathMenuProbability
    exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hLocal (m : ZMod n × ZMod n) (x : ZMod n) (u v : ZMod n → PathCoin)
      (h : ∀ z ∈ sites m x, u z = v z) : event m x u ↔ event m x v := by
    have hAt (j) (hj : j ∈ offsets m) (i : Fin 3) : x+j ∈ pathModel steps used colorSteps u i ↔
        x+j ∈ pathModel steps used colorSteps v i := by
      apply path_membership_local steps used colorSteps hUsed
      intro s hs
      exact h _ (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨s,hs,by push_cast; simp⟩⟩)
    refine and_congr ?_ (and_congr (hAt _ (mem_insert_self _ _) 2)
      (hAt _ (mem_insert_of_mem (mem_insert_self _ _)) 2))
    exact forall_congr' fun j => forall_congr' fun hj =>
      hAt j (mem_insert_of_mem (mem_insert_of_mem hj)) 1
  have hCount (m : ZMod n × ZMod n) (x : ZMod n) :
      ((univ : Finset (ZMod n)).filter (fun y => x ∈ sites m y)).card ≤ 511 := by
    have hUse := count_affine_site_uses (offsets m) (fun _ => 1) id
      (fun _ => O) (fun _ _ => one_ne_zero) univ x
    refine hUse.trans ?_
    have hO : O.card ≤ 73 := path_footprint_offsets_card_le steps colorSteps hSteps hColors
    have hM : (offsets m).card ≤ 7 := by
      have := card_insert_le (0 : ZMod n) steps
      have := card_insert_le m.2 (insert 0 steps)
      have := card_insert_le m.1 (insert m.2 (insert 0 steps))
      unfold offsets
      omega
    calc
      _ ≤ ∑ _ ∈ offsets m, 73 := sum_le_sum (fun _ _ => by norm_num; exact hO)
      _ = (offsets m).card*73 := by simp
      _ ≤ 511 := by omega
  have hProb (m : ZMod n × ZMod n) (hm : m ∈ vertexPathRepairMenus colorSteps) (x : ZMod n) :
      pathMenuProbability p ≤ (FiniteLaw.product (fun _ : ZMod n => μ)).probability (event m x) := by
    have hCard : ({x+m.1,x+m.2} : Finset (ZMod n)).card ≤ 2 :=
      (card_insert_le _ _).trans_eq (by simp)
    have hSupp := incompatible_pair_disjoint colorSteps m.1 m.2 x (mem_filter.mp hm).2
    have hFive : ((insert 0 steps).image (x+·)).card ≤ 5 :=
      card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right hSteps 1))
    refine (path_request_chance_lower steps used colorSteps ∅ ((insert 0 steps).image (x+·)) {x+m.1,x+m.2} hSteps hColors
      (by simp only [card_empty,card_singleton,zero_add]; omega) (by simp) hSupp
      hp hp' hx hy hz hx' hy' hz' hqx hqy hqz).trans ?_
    exact FiniteLaw.probability_mono _ (fun draw h => ⟨fun d hd => h.2.1 (mem_image_of_mem _ hd),
      h.2.2 (mem_insert_self _ _),h.2.2 (mem_insert_of_mem (mem_singleton_self _))⟩)
  have hN : 0 < Fintype.card (ZMod n) := by rw [ZMod.card]; exact NeZero.pos n
  have hTail := catalogue_failure_le_sum (G := ZMod n) (C := PathCoin) (J := ZMod n × ZMod n)
    μ (vertexPathRepairMenus colorSteps) (fun _ => univ) sites event
    511 (by decide) (fun m _ x _ u v h => hLocal m x u v h) (fun m _ x => hCount m x) hP₀ hP₁
    (fun m hm x _ => hProb m hm x) hN
  refine hTail.trans ?_
  have hM : ((vertexPathRepairMenus colorSteps).card : ℝ) ≤ (n : ℝ)^2 := by
    have h := card_le_card (subset_univ (vertexPathRepairMenus colorSteps))
    rw [card_univ,Fintype.card_prod,ZMod.card] at h
    exact_mod_cast (by simpa only [pow_two] using h : (vertexPathRepairMenus colorSteps).card ≤ n^2)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  have hNReal : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hExp : ((n : ℝ)*pathMenuProbability p)^2/(16*(n : ℝ)*511^2) =
      (n : ℝ)*(pathMenuProbability p)^2/(16*511^2) := by field_simp <;> ring
  change ((vertexPathRepairMenus colorSteps).card : ℝ)*
      (2*Real.exp (-(((n : ℝ)*pathMenuProbability p)^2/(16*(n : ℝ)*511^2)))) ≤ _
  rw [hExp]
  exact mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(16*511^2))))

theorem fresh_path_vertex_repair (steps used colorSteps : Finset (ZMod n)) {p : ℝ}
    (draw : ZMod n → PathCoin) (hDraw : VertexPathRepairSuccess steps used colorSteps p draw)
    (a b : ZMod n) (hCompatible : (a,b) ∈ vertexPathRepairMenus colorSteps)
    (forbidden : Finset (ZMod n)) (hRoom : ((3*forbidden.card : ℕ) : ℝ) ≤ (n : ℝ)*pathMenuProbability p/2) :
    ∃ x : ZMod n, x ∈ pathModel steps used colorSteps draw 1 \ forbidden ∧
      x+a ∈ pathModel steps used colorSteps draw 2 \ forbidden ∧
      x+b ∈ pathModel steps used colorSteps draw 2 \ forbidden := by
  let C := successfulTrials univ (vertexPathRepairEvent steps used colorSteps (a,b)) draw
  have hC := hDraw (a,b) hCompatible
  change ((univ : Finset (ZMod n)).card : ℝ)*pathMenuProbability p/2 < (C.card : ℝ) at hC
  rw [card_univ,ZMod.card] at hC
  let bad := forbidden ∪ forbidden.image (fun q => q-a) ∪ forbidden.image (fun q => q-b)
  have hBad : bad.card ≤ 3*forbidden.card := by
    have h := card_union_le forbidden (forbidden.image (fun q => q-a))
    have h' := card_union_le (forbidden ∪ forbidden.image (fun q => q-a)) (forbidden.image (fun q => q-b))
    have hA : (forbidden.image (fun q => q-a)).card ≤ forbidden.card := card_image_le
    have hB : (forbidden.image (fun q => q-b)).card ≤ forbidden.card := card_image_le
    change (forbidden ∪ forbidden.image (fun q => q-a) ∪ forbidden.image (fun q => q-b)).card ≤ _
    omega
  have hStrict : bad.card < C.card := hBad.trans_lt (by exact_mod_cast hRoom.trans_lt hC)
  obtain ⟨x,hx,hFresh⟩ := exists_mem_notMem_of_card_lt_card hStrict
  obtain ⟨hY,hA,hB⟩ := ((mem_successfulTrials _ _ _ _).mp hx).2
  have hY' := hY 0 (mem_insert_self _ _)
  rw [add_zero] at hY'
  refine ⟨x,mem_sdiff.mpr ⟨hY',fun h => hFresh (mem_union_left _ (mem_union_left _ h))⟩,?_,?_⟩
  · exact mem_sdiff.mpr ⟨hA,fun h => hFresh (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨x+a,h,add_sub_cancel_right _ _⟩)))⟩
  · exact mem_sdiff.mpr ⟨hB,fun h => hFresh (mem_union_right _
        (mem_image.mpr ⟨x+b,h,add_sub_cancel_right _ _⟩))⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Models -/

section

/-! The reserved label and colour sets have constant marginals and bounded footprints. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem probability_disjoint_or {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (A B : Ω → Prop)
    (h : ∀ x, ¬(A x ∧ B x)) : μ.probability (fun x => A x ∨ B x)=μ.probability A+μ.probability B := by
  simp only [FiniteLaw.probability,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb]
  exact (h x ⟨ha,hb⟩).elim

def leafReservedLabels (draw : ZMod n → Fin 3) : Finset (ZMod n) := leafModel draw 0 ∪ leafModel draw 1

def leafReservedColours (common : Bool) (draw : ZMod n → Fin 3) : Finset (ZMod n) :=
  if common then leafModel draw 0 ∪ leafModel draw 2 else leafModel draw 2

theorem leaf_reserved_marginals {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1/4) (common : Bool) (x : ZMod n) :
    let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hP)
    law.probability (fun draw => x ∈ leafReservedLabels draw)=2*p ∧
      law.probability (fun draw => x ∈ leafReservedColours common draw)=(if common then 2*p else p) := by
  intro law
  have hOne (c : Fin 3) (hc : c ≠ 0) : law.probability (fun draw => draw x=c)=p := by
    rw [show law.probability (fun draw => draw x=c)=(exteriorLaw p hp hP).weight c from
      product_coordinate_atom _ x c]
    fin_cases c <;> simp_all [exteriorLaw,exteriorWeight]
  have hBoth : law.probability (fun draw => draw x=1 ∨ draw x=2)=2*p := by
    rw [probability_disjoint_or law _ _ (fun _ h => (show (1 : Fin 3) ≠ 2 by decide) (h.1.symm.trans h.2)),
      hOne 1 (by decide),hOne 2 (by decide)]
    ring
  constructor
  · simpa [leafReservedLabels,leafModel,sampledSet] using hBoth
  · cases common
    · simpa [leafReservedColours,leafModel,sampledSet] using hOne 2 (by decide)
    · simpa [leafReservedColours,leafModel,sampledSet] using hBoth

theorem leaf_reserved_local (common : Bool) (x : ZMod n) (u v : ZMod n → Fin 3) (h : u x=v x) :
    (x ∈ leafReservedLabels u ↔ x ∈ leafReservedLabels v) ∧
      (x ∈ leafReservedColours common u ↔ x ∈ leafReservedColours common v) := by
  cases common <;> simp [leafReservedLabels,leafReservedColours,leafModel,sampledSet,h]

def pathReservedLabels (steps used colors : Finset (ZMod n)) (draw : ZMod n → PathCoin) : Finset (ZMod n) :=
  pathModel steps steps colors draw 0 ∪ pathModel steps used colors draw 1

def pathReservedColours (steps used colors : Finset (ZMod n)) (draw : ZMod n → PathCoin) : Finset (ZMod n) :=
  translates (pathModel steps used colors draw 2) colors

private theorem pathReservedColours_membership (steps used colors : Finset (ZMod n)) (x : ZMod n)
    (draw : ZMod n → PathCoin) : x ∈ pathReservedColours steps used colors draw ↔
    ∃ d ∈ colors, retainedMark colors (fun y => (draw y).2.2) (x-d) :=
  mem_translated_starts colors colors (fun y => ((draw y).2.2,false,false)) x

def pathReserveOffsets (steps colors : Finset (ZMod n)) : Finset (ZMod n) :=
  pathFootprintOffsets steps colors ∪
    colors.biUnion fun d => (insert 0 (blockingOffsets colors)).image (fun u => u-d)

theorem path_reserve_offsets_card (steps colors : Finset (ZMod n))
    (hSteps : steps.card ≤ 4) (hColors : colors.card ≤ 2) : (pathReserveOffsets steps colors).card ≤ 83 := by
  have hC : (insert 0 (blockingOffsets colors)).card ≤ 5 :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right ((card_blockingOffsets_le colors).trans
      (Nat.pow_le_pow_left hColors 2)) 1).trans_eq (by decide))
  have hU : (colors.biUnion fun d => (insert 0 (blockingOffsets colors)).image (fun u => u-d)).card ≤ 10 :=
    card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le.trans hC)).trans (by
      rw [sum_const]
      change colors.card*5 ≤ 10
      omega))
  exact (card_union_le _ _).trans (add_le_add (path_footprint_offsets_card_le steps colors hSteps hColors) hU)

theorem path_reserve_local (steps used colors : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (x : ZMod n) (u v : ZMod n → PathCoin)
    (h : ∀ δ ∈ pathReserveOffsets steps colors, u (x+δ)=v (x+δ)) :
    (x ∈ pathReservedLabels steps used colors u ↔ x ∈ pathReservedLabels steps used colors v) ∧
      (x ∈ pathReservedColours steps used colors u ↔ x ∈ pathReservedColours steps used colors v) := by
  have hAgree (δ : ZMod n) (hδ : δ ∈ pathFootprintOffsets steps colors) := h δ (mem_union_left _ hδ)
  constructor
  · simp only [pathReservedLabels,mem_union,path_membership_local steps steps colors Subset.rfl x 0 u v hAgree,
      path_membership_local steps used colors hUsed x 1 u v hAgree]
  · rw [pathReservedColours_membership,pathReservedColours_membership]
    apply exists_congr
    intro d
    apply and_congr_right
    intro hd
    apply retainedMark_local
    intro y hy
    have hOffset (j : ZMod n) (hj : j ∈ insert 0 (blockingOffsets colors)) :
        j-d ∈ pathReserveOffsets steps colors := mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_image_of_mem _ hj⟩)
    rcases mem_insert.mp hy with rfl | hy
    · have he := congrArg (fun z : PathCoin => z.2.2) (h (0-d) (hOffset 0 (mem_insert_self _ _)))
      simpa only [zero_sub,← sub_eq_add_neg] using he
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have he := congrArg (fun z : PathCoin => z.2.2) (h (j-d) (hOffset j (mem_insert_of_mem hj)))
      simpa only [show x+(j-d)=x-d+j by abel] using he

theorem path_reserved_marginals (steps used colors : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (hSteps : steps.card=4) (hCount : used.card=3) (hColors : colors.card=2)
    {p qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hDensity : ∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathModel steps used colors draw i)=p) (x : ZMod n) :
    let law := FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
    law.probability (fun draw => x ∈ pathReservedLabels steps used colors draw)=7*p/3 ∧
      law.probability (fun draw => x ∈ pathReservedColours steps used colors draw)=2*p := by
  intro law
  obtain ⟨hStart,_,hCol⟩ := path_model_density steps used colors hUsed x hx hy hz hx' hy' hz'
  have hX : qx*(1-qx)^(blockingOffsets steps).card=p/3 := by
    rw [hDensity x 0,hCount,Nat.cast_ofNat] at hStart
    linarith
  have hZ : qz*(1-qz)^(blockingOffsets colors).card=p := by
    rw [hDensity x 2] at hCol
    exact hCol.symm
  constructor
  · simp only [pathReservedLabels,mem_union]
    rw [probability_disjoint_or law _ _ ?_,(path_model_density steps steps colors Subset.rfl x hx hy hz hx' hy' hz').1,
      hDensity x 1,hX,hSteps,Nat.cast_ofNat]
    · ring
    · intro draw h
      have h₂ := ((mem_filter.mp h.2).2).2
      exact h₂ h.1
  · let P (marks : ZMod n → Bool) := ∃ d ∈ colors, retainedMark colors marks (x-d)
    have hPu : (fun draw => x ∈ pathReservedColours steps used colors draw) =
      (fun draw : ZMod n → PathCoin => P (fun g => (draw g).2.2)) :=
      funext fun draw => propext (pathReservedColours_membership steps used colors x draw)
    rw [hPu]
    change (FiniteLaw.product (fun _ : ZMod n => (bernoulliLaw qx hx hx').pair
      ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz')))).probability (fun draw => P (fun g => (draw g).2.2)) = _
    rw [product_right_channel_probability (bernoulliLaw qx hx hx') _ (fun draw : ZMod n → Bool × Bool => P (fun g => (draw g).2)),
      product_right_channel_probability (bernoulliLaw qy hy hy') (bernoulliLaw qz hz hz') P]
    rw [show (FiniteLaw.product (fun _ : ZMod n => bernoulliLaw qz hz hz')).probability P = _ from
      translated_starts_density colors colors Subset.rfl x hz hz',hZ,hColors,Nat.cast_ofNat]

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Held Path Repair -/

section

/-! Choose the two held leaves and the spare colour from the path-model catalogue. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem path_color_blocking_offsets {d : ZMod n} (h : d ∈ blockingOffsets (densePathColorSteps (n := n))) :
    d=2 ∨ d= -2 := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp h).2
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  simp only [densePathColorSteps,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ((mem_erase.mp h).1 (sub_self _)).elim
  · exact Or.inr (zero_sub _)
  · exact Or.inl (sub_zero _)
  · exact ((mem_erase.mp h).1 (sub_self _)).elim

set_option maxRecDepth 3000 in
theorem choose_dense_held_path_leaves {p : ℝ} (draw : ZMod n → PathCoin)
    (hDraw : VertexPathRepairSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps p draw)
    (a₁ a₂ c₀ : ZMod n) (forbidden : Finset (ZMod n))
    (hRoom : ((3*(forbidden.card+3) : ℕ) : ℝ) ≤ (n : ℝ)*pathMenuProbability p/2) :
    let P := pathModel densePathLabelSteps densePathUsedSteps densePathColorSteps draw
    ∃ x y : ZMod n,
      x ∈ P 1 \ forbidden ∧ y ∈ P 1 \ forbidden ∧ x ≠ y ∧
      x+a₁ ∈ P 2 \ forbidden ∧ y+a₂ ∈ P 2 \ forbidden ∧ c₀+x+y ∈ P 2 \ forbidden ∧
      x+a₁ ≠ y+a₂ ∧ x+a₁ ≠ c₀+x+y ∧ y+a₂ ≠ c₀+x+y := by
  intro P
  let extra : Finset (ZMod n) := {a₂-c₀,a₂-c₀+2,a₂-c₀-2}
  let F := forbidden ∪ extra
  have hF : F.card ≤ forbidden.card+3 := by
    have h₁ := card_insert_le (a₂-c₀+2) ({a₂-c₀-2} : Finset (ZMod n))
    have h₂ := card_insert_le (a₂-c₀) ({a₂-c₀+2,a₂-c₀-2} : Finset (ZMod n))
    rw [card_singleton] at h₁
    exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (show extra.card ≤ 3 by dsimp only [extra]; omega))
  have hAA : (a₁,a₁) ∈ vertexPathRepairMenus (densePathColorSteps (n := n)) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [blockingOffsets]
  obtain ⟨x,hX,hXA,_⟩ := fresh_path_vertex_repair densePathLabelSteps densePathUsedSteps densePathColorSteps
    draw hDraw a₁ a₁ hAA F ((by exact_mod_cast Nat.mul_le_mul_left 3 hF : ((3*F.card : ℕ) : ℝ) ≤ _).trans hRoom)
  have hDiff : c₀+x-a₂ ≠ 0 ∧ c₀+x-a₂ ≠ 2 ∧ c₀+x-a₂ ≠ -2 := by
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · exact (mem_sdiff.mp hX).2 (mem_union_right _ (mem_insert.mpr (Or.inl (by linear_combination h))))
    · exact (mem_sdiff.mp hX).2 (mem_union_right _ (mem_insert_of_mem (mem_insert.mpr (Or.inl (by linear_combination h)))))
    · exact (mem_sdiff.mp hX).2 (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (by linear_combination h)))))
  have hPairs : (a₂,c₀+x) ∈ vertexPathRepairMenus (densePathColorSteps (n := n)) := by
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_,fun h => ?_⟩
    · rcases path_color_blocking_offsets h with he | he
      · exact hDiff.2.2 (by linear_combination -he)
      · exact hDiff.2.1 (by linear_combination -he)
    · exact (path_color_blocking_offsets h).elim hDiff.2.1 hDiff.2.2
  let F' := insert x (insert (x+a₁) forbidden)
  have hF' : F'.card ≤ forbidden.card+3 := by
    have h := (card_insert_le x (insert (x+a₁) forbidden)).trans
      (Nat.add_le_add_right (card_insert_le (x+a₁) forbidden) 1)
    dsimp only [F']
    omega
  obtain ⟨y,hY,hYA,hC⟩ := fresh_path_vertex_repair densePathLabelSteps densePathUsedSteps densePathColorSteps
    draw hDraw a₂ (c₀+x) hPairs F' ((by exact_mod_cast Nat.mul_le_mul_left 3 hF' : ((3*F'.card : ℕ) : ℝ) ≤ _).trans hRoom)
  have hR : y+(c₀+x)=c₀+x+y := add_comm _ _
  have hFs : forbidden ⊆ F := subset_union_left
  have hFs' : forbidden ⊆ F' := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  rw [hR] at hC
  refine ⟨x,y,sdiff_subset_sdiff Subset.rfl hFs hX,sdiff_subset_sdiff Subset.rfl hFs' hY,?_,
    sdiff_subset_sdiff Subset.rfl hFs hXA,sdiff_subset_sdiff Subset.rfl hFs' hYA,sdiff_subset_sdiff Subset.rfl hFs' hC,
    ?_,?_,?_⟩
  · exact fun h => (mem_sdiff.mp hY).2 (h ▸ mem_insert_self x _)
  · exact fun h => (mem_sdiff.mp hYA).2 (h ▸ mem_insert_of_mem (mem_insert_self (x+a₁) forbidden))
  · exact fun h => (mem_sdiff.mp hC).2 (h ▸ mem_insert_of_mem (mem_insert_self (x+a₁) forbidden))
  · exact fun h => hDiff.1 (by linear_combination -h)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Wide Repair -/

section

/-! A simultaneous repair for a full path block and its one or two incoming colours. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

namespace PathDraw

abbrev starts (d : ZMod n → PathCoin) := pathStarts densePathLabelSteps d
abbrev sample (d : ZMod n → PathCoin) := pathModel densePathLabelSteps densePathUsedSteps densePathColorSteps d
abbrev Y (d : ZMod n → PathCoin) := sample d 1
abbrev Z (d : ZMod n → PathCoin) := sample d 2
abbrev labels (d : ZMod n → PathCoin) := pathReservedLabels densePathLabelSteps densePathUsedSteps densePathColorSteps d
abbrev colours (d : ZMod n → PathCoin) := pathReservedColours densePathLabelSteps densePathUsedSteps densePathColorSteps d
abbrev repairs (p : ℝ) (d : ZMod n → PathCoin) :=
  VertexPathRepairSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps p d

theorem colour_start {d : ZMod n → PathCoin} {z : ZMod n} (hz : z ∈ Z d) : z ∈ colours d := by
  refine mem_biUnion.mpr ⟨_,hz,mem_image.mpr ⟨0,mem_insert_self _ _,add_zero _⟩⟩

theorem colour_next {d : ZMod n → PathCoin} {z : ZMod n} (hz : z ∈ Z d) : z+2 ∈ colours d :=
  mem_biUnion.mpr ⟨_,hz,mem_image.mpr ⟨2,mem_insert_of_mem (mem_singleton_self _),rfl⟩⟩

theorem repair_offsets (a b : ZMod n) :
    ∃ m ∈ vertexPathRepairMenus densePathColorSteps, ∀ (d : ZMod n → PathCoin) (x : ZMod n),
      x+m.1 ∈ Z d → x+m.2 ∈ Z d → x+a ∈ colours d ∧ x+b ∈ colours d := by
  have hSelf (q : ZMod n) : (q,q) ∈ vertexPathRepairMenus densePathColorSteps := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [blockingOffsets]
  by_cases ha : a = b+2
  · refine ⟨(b,b),hSelf _,fun d x h _ => ⟨?_,colour_start h⟩⟩
    rw [ha,← add_assoc]
    exact colour_next h
  by_cases hb : b = a+2
  · refine ⟨(a,a),hSelf _,fun d x h _ => ⟨colour_start h,?_⟩⟩
    rw [hb,← add_assoc]
    exact colour_next h
  have hOk (u v : ZMod n) (hu : u ≠ v+2) (hv : v ≠ u+2) :
      u-v ∉ blockingOffsets densePathColorSteps := by
    intro h
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp (mem_erase.mp h).2
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    change i-j=u-v at he
    simp only [densePathColorSteps,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (mem_erase.mp h).1 (he.symm.trans (sub_self _))
    · exact hv (by linear_combination he)
    · exact hu (by linear_combination -he)
    · exact (mem_erase.mp h).1 (he.symm.trans (sub_self _))
  exact ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hOk a b ha hb,hOk b a hb ha⟩,
    fun _ _ h h' => ⟨colour_start h,colour_start h'⟩⟩

set_option maxRecDepth 2500 in
theorem repair (hn : 6 < n) {p : ℝ} {d : ZMod n → PathCoin} (hd : repairs p d)
    (a b : ZMod n) (F : Finset (ZMod n))
    (hRoom : ((6*F.card : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ x, (∀ t ∈ densePathLabelSteps, x+t ∈ Y d \ F) ∧
      x+a ∈ colours d \ F ∧ x+b ∈ colours d \ F := by
  obtain ⟨m,hm,hUse⟩ := repair_offsets a b
  let C := successfulTrials univ
    (vertexPathRepairEvent densePathLabelSteps densePathUsedSteps densePathColorSteps m) d
  have hC := hd m hm
  change ((univ : Finset (ZMod n)).card:ℝ)*pathMenuProbability p/2 < (C.card:ℝ) at hC
  rw [card_univ,ZMod.card] at hC
  let shifts := insert a (insert b densePathLabelSteps)
  let bad := (shifts ×ˢ F).image (fun q => q.2-q.1)
  have hSh : shifts.card ≤ 6 := by
    have := card_insert_le a (insert b densePathLabelSteps)
    have := card_insert_le b densePathLabelSteps
    have := (densePathStep_cards hn).1
    unfold shifts
    omega
  have hBad : bad.card ≤ 6*F.card :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ hSh)
  obtain ⟨x,hx,hFresh⟩ := exists_mem_notMem_of_card_lt_card
    (hBad.trans_lt (show 6*F.card < C.card by exact_mod_cast hRoom.trans_lt hC))
  obtain ⟨hY,hA,hB⟩ := ((mem_successfulTrials _ _ _ _).mp hx).2
  have hFree (t) (ht : t ∈ shifts) : x+t ∉ F := fun h =>
    hFresh (mem_image.mpr ⟨(t,x+t),mem_product.mpr ⟨ht,h⟩,add_sub_cancel_right _ _⟩)
  obtain ⟨ha,hb⟩ := hUse d x hA hB
  exact ⟨x,fun t ht => mem_sdiff.mpr ⟨hY t (mem_insert_of_mem ht),
    hFree t (mem_insert_of_mem (mem_insert_of_mem ht))⟩,mem_sdiff.mpr ⟨ha,hFree a (mem_insert_self _ _)⟩,
    mem_sdiff.mpr ⟨hb,hFree b (mem_insert_of_mem (mem_insert_self _ _))⟩⟩

end PathDraw

end

end Lax902677Proofs.CompactDense

end
