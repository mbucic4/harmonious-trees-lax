import Lax902677Proofs.Core.AffineCatalogue
import Lax902677Proofs.Core.ExactPlacedBlocks
import Lax902677Proofs.Core.LeafStatistics
import Lax902677Proofs.Core.LocalIndependence
import Lax902677Proofs.Core.SignedMenuChoices
import Mathlib.Topology.Order.IntermediateValue

/-! ## Path Marginals -/

section

/-! Marginals and independence between the path model's coin channels. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {G C D E J : Type*} [DecidableEq G] [Fintype G] [Fintype C] [Fintype D] [Fintype E] [DecidableEq J]

theorem product_pair_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D)
    (p : (G → C) → Prop) (q : (G → D) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair ν)).probability
      (fun x => p (fun g => (x g).1) ∧ q (fun g => (x g).2)) =
      (FiniteLaw.product (fun _ : G => μ)).probability p *
      (FiniteLaw.product (fun _ : G => ν)).probability q := by
  rw [← pair_product_to_pointwise, FiniteLaw.probability_map]
  exact probability_pair_and _ _ p q

theorem product_left_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D)
    (p : (G → C) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair ν)).probability (fun x => p (fun g => (x g).1)) =
      (FiniteLaw.product (fun _ : G => μ)).probability p := by
  simpa only [and_true,FiniteLaw.probability_true,mul_one] using
    product_pair_channel_probability μ ν p (fun _ => True)

theorem product_right_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D)
    (q : (G → D) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair ν)).probability (fun x => q (fun g => (x g).2)) =
      (FiniteLaw.product (fun _ : G => ν)).probability q := by
  simpa only [true_and,FiniteLaw.probability_true,one_mul] using
    product_pair_channel_probability μ ν (fun _ => True) q

theorem product_last_channel_probability (μ : FiniteLaw C) (ν : FiniteLaw D) (ρ : FiniteLaw E)
    (p : (G → C × D) → Prop) (q : (G → E) → Prop) :
    (FiniteLaw.product (fun _ : G => μ.pair (ν.pair ρ))).probability
      (fun x => p (fun g => ((x g).1,(x g).2.1)) ∧ q (fun g => (x g).2.2)) =
      (FiniteLaw.product (fun _ : G => μ.pair ν)).probability p *
      (FiniteLaw.product (fun _ : G => ρ)).probability q := by
  classical
  let src := FiniteLaw.product (fun _ : G => μ.pair (ν.pair ρ))
  let dst := (FiniteLaw.product (fun _ : G => μ.pair ν)).pair (FiniteLaw.product (fun _ : G => ρ))
  let f (x : G → C × D × E) := ((fun g => ((x g).1,(x g).2.1)),(fun g => (x g).2.2))
  have hLaw : src.map f = dst := by
    apply FiniteLaw.ext_weight
    intro y
    let y' (g : G) := ((y.1 g).1,(y.1 g).2,y.2 g)
    have hEvent (x : G → C × D × E) : f x = y ↔ x = y' := by
      constructor
      · intro h
        funext g
        have h₁ := congrFun (congrArg Prod.fst h) g
        have h₂ := congrFun (congrArg Prod.snd h) g
        have e₁ : (x g).1 = (y.1 g).1 := congrArg (fun v : C × D => v.1) h₁
        have e₂ : (x g).2.1 = (y.1 g).2 := congrArg (fun v : C × D => v.2) h₁
        exact Prod.ext e₁ (Prod.ext e₂ h₂)
      · rintro rfl
        exact Prod.ext (funext (fun g => Prod.eta (y.1 g))) rfl
    rw [← FiniteLaw.probability_atom,FiniteLaw.probability_map]
    simp_rw [hEvent]
    rw [FiniteLaw.probability_atom]
    change (∏ g, μ.weight (y.1 g).1 * (ν.weight (y.1 g).2 * ρ.weight (y.2 g))) =
      (∏ g, μ.weight (y.1 g).1 * ν.weight (y.1 g).2)*(∏ g, ρ.weight (y.2 g))
    simp_rw [← mul_assoc _ _ (ρ.weight _),prod_mul_distrib]
  change src.probability (fun x => p (f x).1 ∧ q (f x).2) = _
  rw [← FiniteLaw.probability_map src f (fun y => p y.1 ∧ q y.2),hLaw]
  exact probability_pair_and _ _ p q

theorem probability_finite_disjoint_union (law : FiniteLaw C) (indices : Finset J) (E : J → C → Prop)
    (hDisj : ∀ i ∈ indices, ∀ j ∈ indices, ∀ x, E i x → E j x → i=j) :
    law.probability (fun x => ∃ j ∈ indices, E j x) = ∑ j ∈ indices, law.probability (E j) := by
  classical
  simp only [FiniteLaw.probability]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∃ j ∈ indices, E j x
  · rw [if_pos hx]
    obtain ⟨i,hi,hEi⟩ := hx
    rw [sum_eq_single i (fun j hj hne => ?_) (fun h => (h hi).elim), if_pos hEi]
    rw [if_neg (fun h => hne (hDisj j hj i hi x h hEi))]
  · rw [if_neg hx]
    symm
    exact sum_eq_zero fun j hj => if_neg (fun h => hx ⟨j,hj,h⟩)

variable [AddCommGroup G]

theorem translated_starts_density (steps used : Finset G) (hUsed : used ⊆ steps) (x : G)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (FiniteLaw.product (fun _ : G => bernoulliLaw q hq hq')).probability
      (fun marks => ∃ d ∈ used, retainedMark steps marks (x-d)) =
      used.card*(q*(1-q)^(blockingOffsets steps).card) := by
  let E (d : G) (marks : G → Bool) := retainedMark steps marks (x-d)
  have hDisj (d : G) (hd : d ∈ used) (e : G) (he : e ∈ used) (marks : G → Bool)
      (hx₁ : E d marks) (hx₂ : E e marks) : d=e :=
    (retained_translate_injective hx₁ hx₂ (hUsed hd) (hUsed he) (by simp)).2
  rw [probability_finite_disjoint_union _ used E hDisj]
  simp only [E,retainedMark_density,sum_const,nsmul_eq_mul]

private theorem coin_at_site_density (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/4) (x : G) :
    (FiniteLaw.product (fun _ : G => bernoulliLaw q hq hq')).probability
      (fun mark => mark x = true) = q := by
  let μ := bernoulliLaw q hq hq'
  have hSet : (fun mark : G → Bool => mark x = true) =
      (fun mark : G → Bool => ∀ y ∈ ({x} : Finset G), mark y = true) := by
    funext mark
    exact propext (by simp)
  rw [hSet,product_probability_on_sites (fun _ => μ) {x} (fun _ c => c = true),prod_singleton,
    FiniteLaw.probability_atom]
  simp [μ,bernoulliLaw,bernoulliWeight]

/-- The compact path model has the expected three part densities after retaining
isolated starts and excluding all their reserved translates from the second part. -/
theorem path_model_density (steps used colorSteps : Finset G) (hUsed : used ⊆ steps) (x : G)
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) :
    let law := FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
    (law.probability (fun draw => x ∈ pathModel steps used colorSteps draw 0) =
      used.card*(qx*(1-qx)^(blockingOffsets steps).card)) ∧
    (law.probability (fun draw => x ∈ pathModel steps used colorSteps draw 1) =
      qy*(1-steps.card*(qx*(1-qx)^(blockingOffsets steps).card))) ∧
    (law.probability (fun draw => x ∈ pathModel steps used colorSteps draw 2) =
      qz*(1-qz)^(blockingOffsets colorSteps).card) := by
  classical
  let μ := bernoulliLaw qx hx hx'
  let ν := bernoulliLaw qy hy hy'
  let ρ := bernoulliLaw qz hz hz'
  let law := FiniteLaw.product (fun _ : G => μ.pair (ν.pair ρ))
  change law.probability _ = _ ∧ law.probability _ = _ ∧ law.probability _ = _
  constructor
  · have hEvent (draw : G → PathCoin) : x ∈ pathModel steps used colorSteps draw 0 ↔
        ∃ d ∈ used, retainedMark steps (fun g => (draw g).1) (x-d) :=
      mem_translated_starts steps used draw x
    rw [show (fun draw => x ∈ pathModel steps used colorSteps draw 0) = _ from funext (fun d => propext (hEvent d))]
    rw [product_left_channel_probability μ (ν.pair ρ) (fun marks => ∃ d ∈ used, retainedMark steps marks (x-d))]
    exact translated_starts_density steps used hUsed x hx hx'
  · constructor
    · let p (marks : G → Bool) := ∃ d ∈ steps, retainedMark steps marks (x-d)
      let E (draw : G → Bool × Bool) := (draw x).1 = true
      have hEq (draw : G → PathCoin) : x ∈ pathModel steps used colorSteps draw 1 ↔
          ¬p (fun g => (draw g).1) ∧ E (fun g => (draw g).2) := by
        change x ∈ univ.filter (fun g => (draw g).2.1 = true ∧
          g ∉ translates (pathStarts steps draw) steps) ↔ _
        simp only [mem_filter,mem_univ,true_and,mem_translated_starts,p,E]
        exact and_comm
      rw [show (fun draw => x ∈ pathModel steps used colorSteps draw 1) = _ from funext (fun d => propext (hEq d))]
      rw [product_pair_channel_probability μ (ν.pair ρ) (fun marks => ¬p marks) E, FiniteLaw.probability_not]
      rw [show (FiniteLaw.product (fun _ : G => μ)).probability p = _ from
        translated_starts_density steps steps Subset.rfl x hx hx']
      rw [show (FiniteLaw.product (fun _ : G => ν.pair ρ)).probability E = qy from
        (product_left_channel_probability ν ρ (fun marks => marks x = true)).trans (coin_at_site_density qy hy hy' x)]
      ring
    · have hEq (draw : G → PathCoin) : x ∈ pathModel steps used colorSteps draw 2 ↔
          retainedMark colorSteps (fun g => (draw g).2.2) x := by
        change x ∈ univ.filter (retainedMark colorSteps (fun g => (draw g).2.2)) ↔ _
        simp
      rw [show (fun draw => x ∈ pathModel steps used colorSteps draw 2) = _ from funext (fun d => propext (hEq d))]
      rw [product_right_channel_probability μ (ν.pair ρ)
        (fun draw => retainedMark colorSteps (fun g => (draw g).2) x)]
      rw [product_right_channel_probability ν ρ (fun marks => retainedMark colorSteps marks x)]
      exact retainedMark_density colorSteps x qz hz hz'

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Parameters -/

section

/-! Choose the three coin probabilities to obtain the prescribed path density. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

theorem exists_isolated_mark_parameter (k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1/8) (hProduct : (k : ℝ)*p ≤ 1/4) :
    ∃ q : ℝ, p ≤ q ∧ q ≤ 2*p ∧ q*(1-q)^k = p := by
  let f (q : ℝ) := q*(1-q)^k
  have hLeft : f p ≤ p := by
    have hPower : (1-p)^k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simpa only [f,mul_one] using mul_le_mul_of_nonneg_left hPower hp
  have hRight : p ≤ f (2*p) := by
    have hBern : (1 : ℝ)+(k : ℝ)*(-(2*p)) ≤ (1+(-(2*p)))^k :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2*p)) k
    have hPower : (1/2 : ℝ) ≤ (1-2*p)^k := by
      rw [← sub_eq_add_neg] at hBern
      exact (show (1/2 : ℝ) ≤ 1+(k : ℝ)*(-(2*p)) by linarith [hProduct]).trans hBern
    have hMul := mul_le_mul_of_nonneg_left hPower (show 0 ≤ 2*p by positivity)
    change p ≤ 2*p*(1-2*p)^k
    linarith
  have hCont : Continuous f := by unfold f; fun_prop
  obtain ⟨q,hq,hEq⟩ := intermediate_value_Icc (show p ≤ 2*p by linarith) hCont.continuousOn ⟨hLeft,hRight⟩
  exact ⟨q,hq.1,hq.2,hEq⟩

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem card_blockingOffsets_le (S : Finset G) : (blockingOffsets S).card ≤ S.card^2 := by
  unfold blockingOffsets
  exact (card_le_card (erase_subset _ _)).trans (card_image_le.trans_eq (by rw [card_product,pow_two]))

theorem exists_equal_density_path_model (steps used colorSteps : Finset G) (hSub : used ⊆ steps)
    (hSteps : steps.card = 4) (hUsed : used.card = 3) (hColors : colorSteps.card = 2)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) :
    ∃ qx qy qz : ℝ, ∃ (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
      (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx ∧ p ≤ qy ∧ p ≤ qz ∧
        ∀ x : G, ∀ i : Fin 3,
          (FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
            (fun draw => x ∈ pathModel steps used colorSteps draw i) = p := by
  have hBlockX : (blockingOffsets steps).card ≤ 16 := by simpa [hSteps] using card_blockingOffsets_le steps
  have hBlockZ : (blockingOffsets colorSteps).card ≤ 4 := by simpa [hColors] using card_blockingOffsets_le colorSteps
  have hX : ((blockingOffsets steps).card : ℝ)*(p/3) ≤ 1/4 := by
    have hC : ((blockingOffsets steps).card : ℝ) ≤ 16 := by exact_mod_cast hBlockX
    exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans (by linarith)
  have hZ : ((blockingOffsets colorSteps).card : ℝ)*p ≤ 1/4 := by
    have hC : ((blockingOffsets colorSteps).card : ℝ) ≤ 4 := by exact_mod_cast hBlockZ
    exact (mul_le_mul_of_nonneg_right hC hp).trans (by linarith)
  obtain ⟨qx,hx,hx',hxNum⟩ := exists_isolated_mark_parameter (blockingOffsets steps).card
    (show 0 ≤ p/3 by positivity) (by linarith) hX
  obtain ⟨qz,hz,hz',hzNum⟩ := exists_isolated_mark_parameter (blockingOffsets colorSteps).card hp (by linarith) hZ
  let qy := p/(1-4*(p/3))
  have hDiv : 0 < 1-4*(p/3) := by linarith
  have hy : p ≤ qy := by
    apply (le_div_iff₀ hDiv).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1-4*(p/3) ≤ 1 by linarith) hp
  have hy' : qy ≤ 1/4 := (div_le_iff₀ hDiv).mpr (by linarith)
  have hQY : qy*(1-4*(p/3)) = p := div_mul_cancel₀ _ hDiv.ne'
  let hZeroX : 0 ≤ qx := by linarith
  let hZeroY : 0 ≤ qy := hp.trans hy
  let hZeroZ : 0 ≤ qz := hp.trans hz
  let hUpperX : qx ≤ 1/4 := by linarith
  let hUpperZ : qz ≤ 1/4 := by linarith
  refine ⟨qx,qy,qz,hZeroX,hZeroY,hZeroZ,hUpperX,hy',hUpperZ,hx,hy,hz,?_⟩
  intro x i
  have hDensity := path_model_density steps used colorSteps hSub x hZeroX hZeroY hZeroZ hUpperX hy' hUpperZ
  fin_cases i
  · refine hDensity.1.trans ?_
    rw [hUsed,hxNum]
    push_cast
    ring
  · refine hDensity.2.1.trans ?_
    simpa only [hSteps,Nat.cast_ofNat,hxNum] using hQY
  · exact hDensity.2.2.trans hzNum

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Catalogue -/

section

/-! Compatible path-model demands can be enforced by independent coin conditions. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def suppressLabelMarks (labelSteps X Y : Finset G) : Finset G :=
  X.biUnion (fun x => (blockingOffsets labelSteps).image (x + ·)) ∪
    Y.biUnion (fun y => labelSteps.image (y - ·))

def suppressColorMarks (colorSteps Z : Finset G) : Finset G :=
  Z.biUnion (fun z => (blockingOffsets colorSteps).image (z + ·))

def markRequirement (yes no : Finset G) (x : G) (coin : Bool) : Prop :=
  (x ∈ yes → coin = true) ∧ (x ∈ no → coin = false)

private theorem mark_requirement_probability (yes no : Finset G) (hDisj : Disjoint yes no) (x : G)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (bernoulliLaw q hq hq').probability (markRequirement yes no x) =
      (if x ∈ yes then q else 1)*(if x ∈ no then 1-q else 1) := by
  classical
  by_cases hY : x ∈ yes
  · have hN : x ∉ no := fun hn => disjoint_left.mp hDisj hY hn
    have hEq : markRequirement yes no x = (fun c => c = true) := by
      funext c
      exact propext (by simp [markRequirement,hY,hN])
    rw [hEq,FiniteLaw.probability_atom]
    simp [bernoulliLaw,bernoulliWeight,hY,hN]
  · by_cases hN : x ∈ no
    · have hEq : markRequirement yes no x = (fun c => c = false) := by
        funext c
        exact propext (by simp [markRequirement,hY,hN])
      rw [hEq,FiniteLaw.probability_atom]
      simp [bernoulliLaw,bernoulliWeight,hY,hN]
    · have hEq : markRequirement yes no x = (fun _ => True) := by
        funext c
        exact propext (by simp [markRequirement,hY,hN])
      simp [hEq,hY,hN,FiniteLaw.probability_true]

theorem compatible_path_demands_probability (labelSteps actualSteps colorSteps X Y Z : Finset G)
    (hX : Disjoint X (suppressLabelMarks labelSteps X Y))
    (hZ : Disjoint Z (suppressColorMarks colorSteps Z))
    {qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) :
    qx^X.card * qy^Y.card * qz^Z.card *
        (1-qx)^(suppressLabelMarks labelSteps X Y).card *
        (1-qz)^(suppressColorMarks colorSteps Z).card ≤
      (FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => X ⊆ pathStarts labelSteps draw ∧
          Y ⊆ pathModel labelSteps actualSteps colorSteps draw 1 ∧
          Z ⊆ pathModel labelSteps actualSteps colorSteps draw 2) := by
  classical
  let A := suppressLabelMarks labelSteps X Y
  let B := suppressColorMarks colorSteps Z
  let req (i : G) (coin : PathCoin) : Prop :=
    markRequirement X A i coin.1 ∧ (markRequirement Y ∅ i coin.2.1 ∧ markRequirement Z B i coin.2.2)
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : G => μ)
  apply LE.le.trans _ (FiniteLaw.probability_mono law (E := fun draw => ∀ i ∈ (univ : Finset G), req i (draw i)) ?_)
  · rw [product_probability_on_sites (fun _ => μ) univ req]
    have hAtom (i : G) : μ.probability (req i) =
        ((if i ∈ X then qx else 1)*(if i ∈ A then 1-qx else 1)) *
        ((if i ∈ Y then qy else 1) *
        ((if i ∈ Z then qz else 1)*(if i ∈ B then 1-qz else 1))) := by
      change ((bernoulliLaw qx hx hx').pair ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz'))).probability
        (fun coin => markRequirement X A i coin.1 ∧
          (markRequirement Y ∅ i coin.2.1 ∧ markRequirement Z B i coin.2.2)) = _
      rw [probability_pair_and (bernoulliLaw qx hx hx') ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz'))
          (markRequirement X A i) (fun d => markRequirement Y ∅ i d.1 ∧ markRequirement Z B i d.2),
        probability_pair_and (bernoulliLaw qy hy hy') (bernoulliLaw qz hz hz')
          (markRequirement Y ∅ i) (markRequirement Z B i),
        mark_requirement_probability X A hX i hx hx',
        mark_requirement_probability Y ∅ (disjoint_empty_right _) i hy hy',
        mark_requirement_probability Z B hZ i hz hz']
      simp
    simp_rw [hAtom,prod_mul_distrib,← prod_filter,prod_const]
    have hSelect (S : Finset G) : univ.filter (fun x => x ∈ S) = S := by ext x; simp
    simp only [hSelect]
    change _ ≤ qx^X.card * (1-qx)^A.card * (qy^Y.card * (qz^Z.card * (1-qz)^B.card))
    apply le_of_eq
    ring
  · intro draw h
    have hSite (i : G) := h i (mem_univ i)
    refine ⟨?_,?_,?_⟩
    · intro x hxMem
      apply mem_filter.mpr
      refine ⟨mem_univ _,(hSite x).1.1 hxMem,?_⟩
      intro d hd
      exact (hSite (x+d)).1.2 (mem_union_left _ (mem_biUnion.mpr ⟨x,hxMem,mem_image_of_mem _ hd⟩))
    · intro y hyMem
      change y ∈ univ.filter (fun z => (draw z).2.1 = true ∧ z ∉ translates (pathStarts labelSteps draw) labelSteps)
      apply mem_filter.mpr
      refine ⟨mem_univ _,(hSite y).2.1.1 hyMem,?_⟩
      intro hUsed
      obtain ⟨d,hd,hStart⟩ := (mem_translated_starts labelSteps labelSteps draw y).mp hUsed
      have hNo := (hSite (y-d)).1.2 (mem_union_right _ (mem_biUnion.mpr ⟨y,hyMem,mem_image_of_mem _ hd⟩))
      have hYes : (draw (y-d)).1 = true := hStart.1
      rw [hYes] at hNo
      contradiction
    · intro z hzMem
      change z ∈ univ.filter (retainedMark colorSteps (fun i => (draw i).2.2))
      refine mem_filter.mpr ⟨mem_univ _,(hSite z).2.2.1 hzMem,fun d hd => ?_⟩
      exact (hSite (z+d)).2.2.2 (mem_biUnion.mpr ⟨z,hzMem,mem_image_of_mem _ hd⟩)

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Catalogue Bounds -/

section

/-! Uniform lower bounds for compatible affine requests in the path model. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem card_suppressed_path_marks (steps colorSteps X Y Z : Finset G)
    (hL : steps.card ≤ 4) (hC : colorSteps.card ≤ 2)
    (hCount : X.card+Y.card+Z.card ≤ 10) :
    (suppressLabelMarks steps X Y).card+(suppressColorMarks colorSteps Z).card ≤ 160 := by
  have hLB : (blockingOffsets steps).card ≤ 16 :=
    (card_blockingOffsets_le steps).trans (by simpa only [pow_two] using Nat.mul_le_mul hL hL)
  have hCB : (blockingOffsets colorSteps).card ≤ 4 :=
    (card_blockingOffsets_le colorSteps).trans (by simpa only [pow_two] using Nat.mul_le_mul hC hC)
  have hX : (X.biUnion (fun x => (blockingOffsets steps).image (x+·))).card ≤ 16*X.card := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun x (_ : x ∈ X) => card_image_le.trans hLB)).trans_eq (by simp [Nat.mul_comm])
  have hY : (Y.biUnion (fun y => steps.image (y-·))).card ≤ 4*Y.card := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun y (_ : y ∈ Y) => card_image_le.trans hL)).trans_eq (by simp [Nat.mul_comm])
  have hZ : (suppressColorMarks colorSteps Z).card ≤ 4*Z.card := by
    unfold suppressColorMarks
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun z (_ : z ∈ Z) => card_image_le.trans hCB)).trans_eq (by simp [Nat.mul_comm])
  have hSupp : (suppressLabelMarks steps X Y).card ≤ 16*X.card+4*Y.card := by
    unfold suppressLabelMarks
    exact (card_union_le _ _).trans (Nat.add_le_add hX hY)
  omega

theorem path_request_chance_lower (steps used colorSteps X Y Z : Finset G)
    (hL : steps.card ≤ 4) (hC : colorSteps.card ≤ 2) (hCount : X.card+Y.card+Z.card ≤ 10)
    (hX : Disjoint X (suppressLabelMarks steps X Y)) (hZ : Disjoint Z (suppressColorMarks colorSteps Z))
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p/3 ≤ qy) (hqz : p/3 ≤ qz) :
    (3/4 : ℝ)^160*(p/3)^10 ≤
      (FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => X ⊆ pathStarts steps draw ∧ Y ⊆ pathModel steps used colorSteps draw 1 ∧
          Z ⊆ pathModel steps used colorSteps draw 2) := by
  let A := (suppressLabelMarks steps X Y).card
  let B := (suppressColorMarks colorSteps Z).card
  have hSupp : A+B ≤ 160 := card_suppressed_path_marks steps colorSteps X Y Z hL hC hCount
  apply LE.le.trans _ (compatible_path_demands_probability steps used colorSteps X Y Z hX hZ hx hy hz hx' hy' hz')
  calc
    _ ≤ (3/4 : ℝ)^(A+B)*(p/3)^(X.card+Y.card+Z.card) := by
      have hNeg : (3/4 : ℝ)^160 ≤ (3/4)^(A+B) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hSupp
      have hPos : (p/3)^10 ≤ (p/3)^(X.card+Y.card+Z.card) :=
        pow_le_pow_of_le_one (by positivity) (by linarith) hCount
      exact mul_le_mul hNeg hPos (by positivity) (by positivity)
    _ = (p/3)^X.card*(p/3)^Y.card*(p/3)^Z.card*(3/4)^A*(3/4)^B := by
      simp only [pow_add]
      ring
    _ ≤ qx^X.card*qy^Y.card*qz^Z.card*(1-qx)^A*(1-qz)^B := by
      have hNX : (3/4 : ℝ) ≤ 1-qx := by linarith
      have hNZ : (3/4 : ℝ) ≤ 1-qz := by linarith
      gcongr

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Affine Catalogue -/

section

/-! The one-variable affine catalogue in the path model. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {J : Type*} [DecidableEq J]

def pathRequestedParts (steps used colorSteps : Finset (ZMod n)) (draw : ZMod n → PathCoin) :
    Triple (ZMod n) :=
  ![pathStarts steps draw, pathModel steps used colorSteps draw 1, pathModel steps used colorSteps draw 2]

theorem path_requested_membership_local (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ steps)
    (hUsed : used ⊆ steps) (i : Fin 3) (x : ZMod n) (u v : ZMod n → PathCoin)
    (h : ∀ a ∈ pathFootprintOffsets steps colorSteps, u (x+a) = v (x+a)) :
    x ∈ pathRequestedParts steps used colorSteps u i ↔ x ∈ pathRequestedParts steps used colorSteps v i := by
  fin_cases i
  · change x ∈ univ.filter (retainedMark steps (fun a => (u a).1)) ↔
      x ∈ univ.filter (retainedMark steps (fun a => (v a).1))
    simp only [mem_filter,mem_univ,true_and]
    apply retainedMark_local
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simpa only [add_zero] using congrArg Prod.fst (h 0 (mem_insert_self _ _))
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have hp : a ∈ pathFootprintOffsets steps colorSteps := by
        apply mem_insert_of_mem
        apply mem_union_right
        exact mem_biUnion.mpr ⟨0,hZero,mem_image.mpr ⟨a,mem_insert_of_mem ha,sub_zero _⟩⟩
      exact congrArg Prod.fst (h a hp)
  · exact path_membership_local steps used colorSteps hUsed x 1 u v h
  · exact path_membership_local steps used colorSteps hUsed x 2 u v h

def pathAffineSites (requests : Finset J) (k : J → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (x : ZMod n) : Triple (ZMod n) :=
  fun l => (requests.filter (fun j => part j=l)).image (fun j => (k j : ZMod n)*x+c j)

theorem path_affine_catalogue_tail (steps used colorSteps : Finset (ZMod n)) (hZero : 0 ∈ steps)
    (hUsed : used ⊆ steps) (hL : steps.card ≤ 4) (hC : colorSteps.card ≤ 2)
    (requests : Finset J) (k : J → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (hk : ∀ j ∈ requests, k j ≠ 0) (choices : Finset (ZMod n))
    (hCompatible : ∀ x ∈ choices, let S := pathAffineSites requests k c part x
      (S 0).card + (S 1).card + (S 2).card ≤ 10 ∧
      Disjoint (S 0) (suppressLabelMarks steps (S 0) (S 1)) ∧
      Disjoint (S 2) (suppressColorMarks colorSteps (S 2)))
    (K : ℕ) (hK : 0 < K)
    (hBudget : (∑ j ∈ requests, (pathFootprintOffsets steps colorSteps).card*(k j).natAbs) ≤ K)
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p/3 ≤ qy) (hqz : p/3 ≤ qz)
    {t d : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1) :
    let event (x : ZMod n) (draw : ZMod n → PathCoin) :=
      ∀ j ∈ requests, (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps draw (part j)
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => ((successfulTrials choices event draw).card : ℝ) ≤ choices.card*((3/4 : ℝ)^160*(p/3)^10)-d) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  classical
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let O := pathFootprintOffsets steps colorSteps
  let event (x : ZMod n) (draw : ZMod n → PathCoin) :=
    ∀ j ∈ requests, (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps draw (part j)
  have hLocal (x : ZMod n) (_ : x ∈ choices) (u v : ZMod n → PathCoin)
      (h : ∀ z ∈ affineSites requests k c (fun _ => O) x, u z = v z) : event x u ↔ event x v := by
    have hEq (j : J) (hj : j ∈ requests) :
        (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps u (part j) ↔
          (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps v (part j) :=
      path_requested_membership_local steps used colorSteps hZero hUsed (part j) ((k j : ZMod n)*x+c j) u v
        (fun a ha => h _ (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ ha⟩))
    exact ⟨fun hu j hj => (hEq j hj).mp (hu j hj),fun hv j hj => (hEq j hj).mpr (hv j hj)⟩
  have hProb (x : ZMod n) (hxC : x ∈ choices) :
      (3/4 : ℝ)^160*(p/3)^10 ≤ law.probability (event x) := by
    let S := pathAffineSites requests k c part x
    obtain ⟨hCount,hX,hZ⟩ := hCompatible x hxC
    apply (path_request_chance_lower steps used colorSteps (S 0) (S 1) (S 2) hL hC hCount hX hZ
      hp hp' hx hy hz hx' hy' hz' hqx hqy hqz).trans
    apply FiniteLaw.probability_mono law
    intro draw ⟨h₀,h₁,h₂⟩ j hj
    have hPart (l : Fin 3) (hl : part j=l) : (k j : ZMod n)*x+c j ∈ S l :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hj,hl⟩)
    have hAt (l : Fin 3) (hl : part j=l) :
        (k j : ZMod n)*x+c j ∈ pathRequestedParts steps used colorSteps draw l := by
      fin_cases l
      · exact h₀ (hPart _ hl)
      · exact h₁ (hPart _ hl)
      · exact h₂ (hPart _ hl)
    exact hAt (part j) rfl
  exact affine_catalogue_lower_tail μ requests k c (fun _ => O) hk choices event K hK
    hBudget hLocal ht htK hProb

end

end Lax902677Proofs.CompactDense

end

/-! ## Path Menu Compatibility -/

section

/-! Convert a signed menu's pointwise comparisons into path-mark compatibility. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

theorem path_footprint_offsets_card_le (steps colorSteps : Finset (ZMod n))
    (hSteps : steps.card ≤ 4) (hColors : colorSteps.card ≤ 2) :
    (pathFootprintOffsets steps colorSteps).card ≤ 73 := by
  have hBlock : (blockingOffsets steps).card ≤ 16 :=
    (card_blockingOffsets_le steps).trans (Nat.pow_le_pow_left hSteps _)
  have hColor : (blockingOffsets colorSteps).card ≤ 4 :=
    (card_blockingOffsets_le colorSteps).trans (Nat.pow_le_pow_left hColors _)
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  have hImage (d : ZMod n) :
      ((insert 0 (blockingOffsets steps)).image (fun u => u-d)).card ≤ 17 :=
    card_image_le.trans ((card_insert_le _ _).trans (by omega))
  have hUnion : (steps.biUnion (fun d => (insert 0 (blockingOffsets steps)).image (fun u => u-d))).card ≤ 68 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun x _ => hImage x)).trans ?_)
    rw [sum_const]
    change steps.card*17 ≤ 68
    exact Nat.mul_le_mul_right 17 hSteps
  omega

def pathMenuShifts (steps colorSteps : Finset (ZMod n)) (i j : Fin 3) : Finset (ZMod n) :=
  if i=0 ∧ j=0 then insert 0 ((blockingOffsets steps).image Neg.neg)
  else if i=0 ∧ j=1 then insert 0 (steps.image Neg.neg)
  else if i=2 ∧ j=2 then insert 0 ((blockingOffsets colorSteps).image Neg.neg)
  else {0}

theorem path_menu_shifts_card (steps colorSteps : Finset (ZMod n)) (hSteps : steps.card ≤ 4)
    (hColors : colorSteps.card ≤ 2) (i j : Fin 3) : (pathMenuShifts steps colorSteps i j).card ≤ 17 := by
  have hBlock : (blockingOffsets steps).card ≤ 16 :=
    (card_blockingOffsets_le steps).trans (Nat.pow_le_pow_left hSteps _)
  have hColor : (blockingOffsets colorSteps).card ≤ 4 :=
    (card_blockingOffsets_le colorSteps).trans (Nat.pow_le_pow_left hColors _)
  unfold pathMenuShifts
  split_ifs
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hBlock) _)
  · exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_image_le.trans hSteps) _).trans (by decide))
  · exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_image_le.trans hColor) _).trans (by decide))
  · simp

theorem zero_mem_path_menu_shifts (steps colorSteps : Finset (ZMod n)) (i j : Fin 3) :
    0 ∈ pathMenuShifts steps colorSteps i j := by
  unfold pathMenuShifts
  split_ifs <;> simp

theorem path_menu_affine_sites_compatible (steps colorSteps : Finset (ZMod n)) (M : SignedMenu n)
    (x : ZMod n) (hX : x ∈ signedMenuTrials M (pathMenuShifts steps colorSteps)) :
    let S := pathAffineSites (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M) (signedMenuPart M) x
    (S 0).card+(S 1).card+(S 2).card ≤ 10 ∧
    Disjoint (S 0) (suppressLabelMarks steps (S 0) (S 1)) ∧
    Disjoint (S 2) (suppressColorMarks colorSteps (S 2)) := by
  let S := pathAffineSites (signedMenuActive M) (signedMenuSlope M) (signedMenuOffset M) (signedMenuPart M) x
  have hAt (i : Fin 3) {z : ZMod n} (hz : z ∈ S i) :
      ∃ j ∈ signedMenuActive M, signedMenuPart M j = i ∧ signedMenuValue M j x = z := by
    obtain ⟨j,hj,hv⟩ := mem_image.mp hz
    exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,hv⟩
  have hConflict {i j : Fin 10} (hi : i ∈ signedMenuActive M) (hj : j ∈ signedMenuActive M)
      (hne : i ≠ j) {δ : ZMod n}
      (hδ : δ ∈ pathMenuShifts steps colorSteps (signedMenuPart M i) (signedMenuPart M j)) :
      signedMenuValue M i x - signedMenuValue M j x ≠ δ :=
    signed_menu_trial_no_conflict _ _ hi hj hne hδ hX
  refine ⟨?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · rw [← Fin.sum_univ_three (fun i => (S i).card)]
    calc
      _ ≤ ∑ i : Fin 3, ((signedMenuActive M).filter (fun j => signedMenuPart M j=i)).card :=
        sum_le_sum (fun i _ => card_image_le)
      _ = (signedMenuActive M).card := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
        simp
      _ ≤ _ := (card_le_card (subset_univ _)).trans_eq (by simp)
  · intro z hz hz'
    obtain ⟨i,hi,hiPart,hiValue⟩ := hAt 0 hz
    rcases mem_union.mp hz' with h | h
    · obtain ⟨u,hu,hd⟩ := mem_biUnion.mp h
      obtain ⟨d,hd,he⟩ := mem_image.mp hd
      obtain ⟨j,hj,hjPart,hjValue⟩ := hAt 0 hu
      have hNe : i ≠ j := by
        rintro rfl
        have hD : d ≠ 0 := (mem_erase.mp hd).1
        apply hD
        linear_combination he+hjValue-hiValue
      have hShift : -d ∈ pathMenuShifts steps colorSteps (signedMenuPart M j) (signedMenuPart M i) := by
        simp only [hiPart,hjPart,pathMenuShifts,true_and,ite_true]
        exact mem_insert_of_mem (mem_image_of_mem _ hd)
      exact hConflict hj hi hNe.symm hShift (by linear_combination hjValue-hiValue+he)
    · obtain ⟨u,hu,hd⟩ := mem_biUnion.mp h
      obtain ⟨d,hd,he⟩ := mem_image.mp hd
      obtain ⟨j,hj,hjPart,hjValue⟩ := hAt 1 hu
      have hNe : i ≠ j := by rintro rfl; exact (by decide : (0 : Fin 3) ≠ 1) (hiPart.symm.trans hjPart)
      have hShift : -d ∈ pathMenuShifts steps colorSteps (signedMenuPart M i) (signedMenuPart M j) := by
        rw [hiPart,hjPart]
        change -d ∈ insert 0 (steps.image Neg.neg)
        exact mem_insert_of_mem (mem_image_of_mem _ hd)
      exact hConflict hi hj hNe hShift (by linear_combination hiValue-hjValue-he)
  · intro z hz hz'
    obtain ⟨i,hi,hiPart,hiValue⟩ := hAt 2 hz
    obtain ⟨u,hu,hd⟩ := mem_biUnion.mp hz'
    obtain ⟨d,hd,he⟩ := mem_image.mp hd
    obtain ⟨j,hj,hjPart,hjValue⟩ := hAt 2 hu
    have hNe : i ≠ j := by
      rintro rfl
      have hD : d ≠ 0 := (mem_erase.mp hd).1
      apply hD
      linear_combination he+hjValue-hiValue
    have hShift : -d ∈ pathMenuShifts steps colorSteps (signedMenuPart M j) (signedMenuPart M i) := by
      rw [hiPart,hjPart]
      change -d ∈ insert 0 ((blockingOffsets colorSteps).image Neg.neg)
      exact mem_insert_of_mem (mem_image_of_mem _ hd)
    exact hConflict hj hi hNe.symm hShift (by linear_combination hjValue-hiValue+he)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Geometry -/

section

/-! The offsets for six-edge paths fit the affine block separation conditions. -/

open Finset

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

def densePathLabelSteps : Finset (ZMod n) := {0,2,4,6}
def densePathUsedSteps : Finset (ZMod n) := {0,2,4}
def densePathColorSteps : Finset (ZMod n) := {0,2}

theorem zero_mem_densePathUsedSteps : 0 ∈ densePathUsedSteps (n := n) := mem_insert_self _ _

theorem densePathUsedSteps_subset : densePathUsedSteps (n := n) ⊆ densePathLabelSteps (n := n) := by
  intro x hx
  simp only [densePathLabelSteps,densePathUsedSteps,mem_insert,mem_singleton] at *
  tauto

private theorem small_natCast_card (s : Finset ℕ) (h : ∀ x ∈ s, x<n) :
    (s.image (fun x : ℕ => (x : ZMod n))).card = s.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  simpa only [ZMod.val_natCast_of_lt (h x hx),ZMod.val_natCast_of_lt (h y hy)] using congrArg ZMod.val he

theorem densePathStep_cards (hn : 6<n) :
    (densePathLabelSteps (n := n)).card = 4 ∧ (densePathUsedSteps (n := n)).card = 3 ∧
      (densePathColorSteps (n := n)).card = 2 := by
  have hL := small_natCast_card (n := n) ({0,2,4,6} : Finset ℕ) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega)
  have hU := small_natCast_card (n := n) ({0,2,4} : Finset ℕ) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega)
  have hC := small_natCast_card (n := n) ({0,2} : Finset ℕ) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> omega)
  have hL' : ({0,2,4,6} : Finset ℕ).card = 4 := by decide
  have hU' : ({0,2,4} : Finset ℕ).card = 3 := by decide
  have hC' : ({0,2} : Finset ℕ).card = 2 := by decide
  refine ⟨?_,?_,?_⟩
  · simpa only [densePathLabelSteps,image_insert,image_singleton,Nat.cast_ofNat,Nat.cast_zero,hL'] using hL
  · simpa only [densePathUsedSteps,image_insert,image_singleton,Nat.cast_ofNat,Nat.cast_zero,hU'] using hU
  · simpa only [densePathColorSteps,image_insert,image_singleton,Nat.cast_ofNat,Nat.cast_zero,hC'] using hC

private theorem label_blockers_in_window :
    ((blockingOffsets (densePathLabelSteps (n := n))).image Neg.neg) ⊆ blockLabelWindow n := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp he).2
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  simp only [densePathLabelSteps,mem_insert,mem_singleton] at hx hy
  simp only [blockLabelWindow,mem_insert,mem_singleton]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | (left; ring_nf <;> rfl)
    | (right; left; ring_nf <;> rfl)
    | (right; right; left; ring_nf <;> rfl)
    | (right; right; right; left; ring_nf <;> rfl)
    | (right; right; right; right; left; ring_nf <;> rfl)
    | (right; right; right; right; right; left; ring_nf <;> rfl)
    | (right; right; right; right; right; right; ring_nf <;> rfl)

private theorem negative_label_offsets_in_window : (densePathLabelSteps (n := n)).image Neg.neg ⊆ blockLabelWindow n := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  simp only [densePathLabelSteps,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> simp [blockLabelWindow]

private theorem color_blockers_in_window :
    ((blockingOffsets (densePathColorSteps (n := n))).image Neg.neg) ⊆ ({0,2,-2} : Finset (ZMod n)) := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp he).2
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  simp only [densePathColorSteps,mem_insert,mem_singleton] at hx hy
  simp only [mem_insert,mem_singleton]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  all_goals first | (left; ring_nf <;> rfl) | (right; left; ring_nf <;> rfl) | (right; right; ring_nf <;> rfl)

theorem densePath_menu_shifts_in_block_window (i j : Fin 3) :
    pathMenuShifts (densePathLabelSteps (n := n)) densePathColorSteps i j ⊆ blockPartShifts n i j := by
  fin_cases i <;> fin_cases j <;> simp [pathMenuShifts,blockPartShifts,blockLabelWindow]
  · exact insert_subset_iff.mpr ⟨mem_insert_self _ _,label_blockers_in_window (n := n)⟩
  · exact insert_subset_iff.mpr ⟨mem_insert_self _ _,negative_label_offsets_in_window (n := n)⟩
  · exact insert_subset_iff.mpr ⟨mem_insert_self _ _,color_blockers_in_window (n := n)⟩

end

end Lax902677Proofs.CompactDense

end
