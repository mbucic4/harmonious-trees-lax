import Lax902677Proofs.Core.ExactRandomStats
import Lax902677Proofs.Core.LocalTrials
import Lax902677Proofs.HallPaigeFanProbability
import Mathlib.Data.ZMod.Basic

/-! ## Dense Models -/

section

/-! The compact leaf and path sampling rules, with their translated starts. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def blockingOffsets (offsets : Finset G) : Finset G :=
  ((offsets ×ˢ offsets).image (fun ab => ab.1 - ab.2)).erase 0

def retainedMark (offsets : Finset G) (mark : G → Bool) (x : G) : Prop :=
  mark x = true ∧ ∀ d ∈ blockingOffsets offsets, mark (x+d) = false

def markSites (offsets : Finset G) (x : G) : Finset G :=
  insert x ((blockingOffsets offsets).image (x + ·))

theorem retainedMark_local (offsets : Finset G) (x : G) (u v : G → Bool)
    (h : ∀ y ∈ markSites offsets x, u y = v y) :
    retainedMark offsets u x ↔ retainedMark offsets v x := by
  have hx := h x (mem_insert_self _ _)
  have hd (d : G) (hd : d ∈ blockingOffsets offsets) : u (x+d) = v (x+d) :=
    h _ (mem_insert_of_mem (mem_image_of_mem _ hd))
  simp only [retainedMark, hx]
  constructor <;> rintro ⟨hu,hv⟩ <;> refine ⟨hu, ?_⟩ <;> intro d hOff
  · exact (hd d hOff).symm.trans (hv d hOff)
  · exact (hd d hOff).trans (hv d hOff)

theorem retained_translate_injective {offsets : Finset G} {mark : G → Bool} {x y d e : G}
    (hx : retainedMark offsets mark x) (hy : retainedMark offsets mark y)
    (hd : d ∈ offsets) (he : e ∈ offsets) (hSum : x+d = y+e) :
    x = y ∧ d = e := by
  have hMove : x+(d-e) = y := by rw [← add_sub_assoc, hSum, add_sub_cancel_right]
  by_cases hde : d=e
  · exact ⟨by simpa [hde] using hSum, hde⟩
  · have hm : d-e ∈ blockingOffsets offsets := mem_erase.mpr ⟨sub_ne_zero.mpr hde,
      mem_image.mpr ⟨(d,e), mem_product.mpr ⟨hd,he⟩, rfl⟩⟩
    have hFalse := hx.2 (d-e) hm
    rw [hMove, hy.1] at hFalse
    contradiction

theorem card_markSites (offsets : Finset G) (x : G) :
    (markSites offsets x).card = 1 + (blockingOffsets offsets).card := by
  have hx : x ∉ (blockingOffsets offsets).image (x + ·) := by
    rintro h
    obtain ⟨y, hy, he⟩ := mem_image.mp h
    have hZero : y = 0 := by simpa only [add_eq_left] using he
    exact (mem_erase.mp hy).1 hZero
  rw [markSites, card_insert_of_notMem hx, card_image_of_injective _ (add_right_injective x), Nat.add_comm]

/-- Density of an isolated start after the independent marking step. -/
theorem retainedMark_density [Fintype G] (offsets : Finset G) (x : G)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (FiniteLaw.product (fun _ : G => bernoulliLaw q hq hq')).probability
        (fun mark => retainedMark offsets mark x) =
      q * (1-q)^(blockingOffsets offsets).card := by
  let μ := bernoulliLaw q hq hq'
  let around := (blockingOffsets offsets).image (x + ·)
  have hx : x ∉ around := by
    rintro h
    obtain ⟨d, hd, he⟩ := mem_image.mp h
    exact (mem_erase.mp hd).1 (by simpa only [add_eq_left] using he)
  let test (y : G) (c : Bool) : Prop := c = decide (y=x)
  have hEvent : (fun mark => retainedMark offsets mark x) =
      (fun mark : G → Bool => ∀ y ∈ insert x around, test y (mark y)) := by
    funext mark
    apply propext
    constructor
    · rintro ⟨hMark,hOff⟩ y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (by simpa [test] using hMark)
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
        have hne : x+d ≠ x := by simpa only [ne_eq, add_eq_left] using (mem_erase.mp hd).1
        simpa [test, hne] using hOff d hd
    · intro h
      refine ⟨by simpa [test] using h x (mem_insert_self _ _), ?_⟩
      intro d hd
      have hne : x+d ≠ x := by simpa only [ne_eq,add_eq_left] using (mem_erase.mp hd).1
      simpa [test, hne] using h (x+d) (mem_insert_of_mem (mem_image_of_mem _ hd))
  change (FiniteLaw.product (fun _ : G => μ)).probability _ = _
  rw [hEvent, product_probability_on_sites, prod_insert hx]
  simp_rw [test, FiniteLaw.probability_atom]
  have hFactors : (∏ y ∈ around, μ.weight (decide (y=x))) = ∏ _y ∈ around, (1-q) := by
    apply prod_congr rfl
    intro y hy
    have hne : y ≠ x := fun he => hx (he ▸ hy)
    simp [hne, μ, bernoulliLaw, bernoulliWeight]
  rw [hFactors, prod_const]
  have hAround : around.card = (blockingOffsets offsets).card :=
    card_image_of_injective _ (add_right_injective x)
  rw [hAround]
  simp [μ, bernoulliLaw, bernoulliWeight]

variable [Fintype G]

def leafModel (draw : G → Fin 3) : Triple G :=
  ![sampledSet (· = 1) draw, sampledSet (· = 2) draw, sampledSet (· = 2) draw]

abbrev PathCoin := Bool × Bool × Bool

def pathCoinLaw (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) : FiniteLaw PathCoin :=
  (bernoulliLaw qx hx hx').pair ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz'))

def pathStarts (steps : Finset G) (draw : G → PathCoin) : Finset G :=
  univ.filter (retainedMark steps (fun x => (draw x).1))

def translates (starts steps : Finset G) : Finset G :=
  starts.biUnion (fun x => steps.image (x + ·))

def pathModel (labelSteps actualSteps colorSteps : Finset G) (draw : G → PathCoin) : Triple G :=
  let starts := pathStarts labelSteps draw
  ![translates starts actualSteps,
    univ.filter (fun y => (draw y).2.1 = true ∧ y ∉ translates starts labelSteps),
    univ.filter (retainedMark colorSteps (fun z => (draw z).2.2))]

theorem mem_translated_starts (steps offsets : Finset G) (draw : G → PathCoin) (x : G) :
    x ∈ translates (pathStarts steps draw) offsets ↔
      ∃ d ∈ offsets, retainedMark steps (fun y => (draw y).1) (x-d) := by
  simp only [translates, pathStarts, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨y,hy,d,hd,rfl⟩
    exact ⟨d,hd,by simpa only [add_sub_cancel_right] using hy⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨x-d,h,d,hd,sub_add_cancel x d⟩

def pathFootprintOffsets (labelSteps colorSteps : Finset G) : Finset G :=
  insert 0 (blockingOffsets colorSteps ∪ labelSteps.biUnion
    (fun d => (insert 0 (blockingOffsets labelSteps)).image (fun u => u-d)))

theorem path_membership_local (labelSteps actualSteps colorSteps : Finset G)
    (hActual : actualSteps ⊆ labelSteps) (x : G) (i : Fin 3) (a b : G → PathCoin)
    (hAgree : ∀ u ∈ pathFootprintOffsets labelSteps colorSteps, a (x+u) = b (x+u)) :
    x ∈ pathModel labelSteps actualSteps colorSteps a i ↔ x ∈ pathModel labelSteps actualSteps colorSteps b i := by
  have hX (d : G) (hd : d ∈ labelSteps) :
      retainedMark labelSteps (fun y => (a y).1) (x-d) ↔
      retainedMark labelSteps (fun y => (b y).1) (x-d) := by
    apply retainedMark_local
    intro y hy
    have hOffset : ∀ u ∈ insert 0 (blockingOffsets labelSteps),
        u-d ∈ pathFootprintOffsets labelSteps colorSteps := by
      intro u hu
      exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_image_of_mem _ hu⟩))
    rcases mem_insert.mp hy with h | hy
    · subst y
      have hA := congrArg Prod.fst (hAgree (0-d) (hOffset 0 (mem_insert_self _ _)))
      simpa only [zero_sub, ← sub_eq_add_neg] using hA
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      have hA := congrArg Prod.fst (hAgree (u-d) (hOffset u (mem_insert_of_mem hu)))
      simpa only [show x+(u-d) = x-d+u by abel] using hA
  have hZ : retainedMark colorSteps (fun y => (a y).2.2) x ↔
      retainedMark colorSteps (fun y => (b y).2.2) x := by
    apply retainedMark_local
    intro y hy
    rcases mem_insert.mp hy with h | hy
    · subst y
      have hA := congrArg (fun z : PathCoin => z.2.2) (hAgree 0 (mem_insert_self _ _))
      simpa only [add_zero] using hA
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      exact congrArg (fun z : PathCoin => z.2.2) (hAgree d (mem_insert_of_mem (mem_union_left _ hd)))
  have hT (D : Finset G) (hD : D ⊆ labelSteps) :
      x ∈ translates (pathStarts labelSteps a) D ↔ x ∈ translates (pathStarts labelSteps b) D := by
    simp only [mem_translated_starts]
    exact exists_congr (fun d => and_congr_right (fun hd => hX d (hD hd)))
  have hY : a x = b x := by simpa only [add_zero] using hAgree 0 (mem_insert_self _ _)
  fin_cases i
  · exact hT actualSteps hActual
  · change x ∈ univ.filter (fun y => (a y).2.1 = true ∧
      y ∉ translates (pathStarts labelSteps a) labelSteps) ↔ x ∈ univ.filter (fun y => (b y).2.1 = true ∧
      y ∉ translates (pathStarts labelSteps b) labelSteps)
    simp only [mem_filter,mem_univ,true_and]
    exact and_congr (congrArg (fun z : PathCoin => z.2.1 = true) hY).to_iff
      (not_congr (hT labelSteps Subset.rfl))
  · change x ∈ univ.filter (retainedMark colorSteps (fun z => (a z).2.2)) ↔
      x ∈ univ.filter (retainedMark colorSteps (fun z => (b z).2.2))
    simpa only [mem_filter,mem_univ,true_and] using hZ

end

end Lax902677Proofs.CompactDense

end

/-! ## Leaf Statistics -/

section

/-! Exact-model cardinality, Fourier and pair estimates in the leaf case. -/

open Finset
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

def leafZeroSumModel (draw : ZMod n → Fin 3) : CyclicParts n := flipThird (leafModel draw)

def leafSite (i : Fin 3) (x : ZMod n) := if i=2 then -x else x

def leafChannel (i : Fin 3) : Fin 3 := if i=0 then 1 else 2

theorem mem_leaf_zero_sum (draw : ZMod n → Fin 3) (i : Fin 3) (x : ZMod n) :
    x ∈ leafZeroSumModel draw i ↔ draw (leafSite i x) = leafChannel i := by
  fin_cases i <;>
    simp [leafZeroSumModel,leafModel,flipThird,leafSite,leafChannel,sampledSet,mem_negateSet]

theorem leaf_membership_probability {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) (i : Fin 3) (x : ZMod n) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => x ∈ leafZeroSumModel draw i) = p := by
  let μ := exteriorLaw p hp hp'
  let S : Finset (ZMod n) := {leafSite i x}
  have hEvent : (fun draw => x ∈ leafZeroSumModel draw i) =
      (fun draw : ZMod n → Fin 3 => ∀ z ∈ S, draw z = leafChannel i) := by
    funext draw
    exact propext (by simp [mem_leaf_zero_sum,S])
  rw [hEvent, product_probability_on_sites (fun _ => μ) S (fun _ c => c = leafChannel i)]
  change (∏ _z ∈ ({leafSite i x} : Finset (ZMod n)), μ.probability (fun c => c = leafChannel i)) = p
  rw [prod_singleton, FiniteLaw.probability_atom]
  have hi : leafChannel i ≠ 0 := by unfold leafChannel; split <;> decide
  simp [μ,exteriorLaw,exteriorWeight,hi]

private theorem leaf_site_is_injective (i : Fin 3) : Function.Injective (leafSite (n := n) i) := by
  intro a b h
  by_cases hi : i=2
  · exact neg_injective (by simpa only [leafSite,if_pos hi] using h)
  · simpa only [leafSite,if_neg hi] using h

theorem leaf_card_and_fourier_tails {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) (i : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')
    (law.probability (fun draw => d ≤ |((leafZeroSumModel draw i).card : ℝ)-n*p|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*t^2)) ∧
    (∀ k : ZMod n, k ≠ 0 → law.probability
      (fun draw => 2*d ≤ ‖𝓕 (fun x => (indicator (leafZeroSumModel draw i) x : ℂ)) k‖) ≤
      4*Real.exp (-(t*d)+(n : ℝ)*t^2)) := by
  let μ := exteriorLaw p hp hp'
  let sites (x : ZMod n) : Finset (ZMod n) := {leafSite i x}
  have hLocal (z : ZMod n) (x y : ZMod n → Fin 3) (h : ∀ s ∈ sites z, x s = y s) :
      z ∈ leafZeroSumModel x i ↔ z ∈ leafZeroSumModel y i := by
    rw [mem_leaf_zero_sum,mem_leaf_zero_sum,h (leafSite i z) (mem_singleton_self _)]
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact leaf_site_is_injective i ((mem_singleton.mp (mem_filter.mp hx).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hy).2))
  refine ⟨?_,?_⟩
  · simpa only [Nat.cast_one,mul_one] using (local_part_card_tail μ (fun draw => leafZeroSumModel draw i)
      sites 1 (by decide) hLocal hUse (leaf_membership_probability hp hp' i) ht (by simpa using ht') d)
  · intro k hk
    simpa only [Nat.cast_one,mul_one] using (local_part_fourier_tail μ (fun draw => leafZeroSumModel draw i)
      sites 1 (by decide) hLocal hUse (leaf_membership_probability hp hp' i) k hk ht (by simpa using ht') d)

theorem leaf_pair_exception_count {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : ZMod n) (ha : a ≠ 0 ∨ i = 2) :
    ((univ : Finset (ZMod n)).filter (fun x => leafSite j x=leafSite k (-a-x))).card ≤ 2 := by
  have hTwo : ((univ : Finset (ZMod n)).filter (fun x => x = -a-x)).card ≤ 2 := by
    have hEq : ((univ : Finset (ZMod n)).filter (fun x => x = -a-x)) =
        univ.filter (fun x => (2 : ZMod n)*x + 0 = -a) := by
      ext z
      simp only [mem_filter,mem_univ,true_and]
      constructor <;> intro h <;> linear_combination h
    rw [hEq]
    exact nat_affine_fibre_card_le (by decide : 0 < (2 : ℕ)) 0 (-a)
  by_cases hj : j=2
  · have hk : k ≠ 2 := fun he => hjk (hj.trans he.symm)
    have hi : i ≠ 2 := fun he => hij (he.trans hj.symm)
    have ha' := ha.resolve_right hi
    simp [leafSite,hj,hk,sub_eq_add_neg,ha']
  · by_cases hk : k=2
    · have hi : i ≠ 2 := fun he => hik (he.trans hk.symm)
      have ha' := ha.resolve_right hi
      simp [leafSite,hj,hk,sub_eq_add_neg,ha']
    · simpa only [leafSite,if_neg hj,if_neg hk] using hTwo

theorem leaf_pairs_tail {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : ZMod n) (ha : a ≠ 0 ∨ i = 2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t*2 ≤ 1) (d : ℝ) :
    (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability
      (fun draw => d+2 ≤ |((pairsFor (leafZeroSumModel draw) j k a).card : ℝ)-n*p^2|) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2) := by
  classical
  let μ := exteriorLaw p hp hp'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let exceptional := (univ : Finset (ZMod n)).filter (fun x => leafSite j x=leafSite k (-a-x))
  let event (x : ZMod n) (draw : ZMod n → Fin 3) : Prop :=
    x ∈ leafZeroSumModel draw j ∧ -a-x ∈ leafZeroSumModel draw k
  let sites (x : ZMod n) : Finset (ZMod n) := {leafSite j x,leafSite k (-a-x)}
  have hLocal (z : ZMod n) (x y : ZMod n → Fin 3) (h : ∀ s ∈ sites z, x s = y s) : event z x ↔ event z y := by
    change z ∈ leafZeroSumModel x j ∧ -a-z ∈ leafZeroSumModel x k ↔
      z ∈ leafZeroSumModel y j ∧ -a-z ∈ leafZeroSumModel y k
    simp only [mem_leaf_zero_sum,h _ (mem_insert_self _ _),h _ (mem_insert_of_mem (mem_singleton_self _))]
  have hUse (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ 2 := by
    let L := (univ : Finset (ZMod n)).filter (fun x => s = leafSite j x)
    let R := (univ : Finset (ZMod n)).filter (fun x => s = leafSite k (-a-x))
    have hL : L.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      leaf_site_is_injective j ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
    have hR : R.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      sub_right_inj.mp (leaf_site_is_injective k ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)))
    rw [show ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)) = L ∪ R by
      ext x; simp [sites,L,R]]
    exact (card_union_le _ _).trans (Nat.add_le_add hL hR)
  have hP (x : ZMod n) (hx : x ∉ exceptional) : law.probability (event x) = p^2 := by
    have hx' : leafSite j x ≠ leafSite k (-a-x) := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hDisj : Disjoint ({leafSite j x} : Finset (ZMod n)) {leafSite k (-a-x)} := by
      simpa using hx'
    have hLocalJ (u v : ZMod n → Fin 3) (h : ∀ s ∈ ({leafSite j x} : Finset (ZMod n)), u s = v s) :
        x ∈ leafZeroSumModel u j ↔ x ∈ leafZeroSumModel v j := by
      simp only [mem_leaf_zero_sum,h _ (mem_singleton_self _)]
    have hLocalK (u v : ZMod n → Fin 3) (h : ∀ s ∈ ({leafSite k (-a-x)} : Finset (ZMod n)), u s = v s) :
        -a-x ∈ leafZeroSumModel u k ↔ -a-x ∈ leafZeroSumModel v k := by
      simp only [mem_leaf_zero_sum,h _ (mem_singleton_self _)]
    rw [show law.probability (event x) = _ from independent_of_disjoint_sites μ _ _ hDisj _ _ hLocalJ hLocalK,
      leaf_membership_probability hp hp' j, leaf_membership_probability hp hp' k, pow_two]
  have hTail := pair_count_tail_with_exceptions μ event sites exceptional 2 (by decide) hLocal hUse
    (sq_nonneg p) (by nlinarith : p^2 ≤ 1) hP ht (by simpa using ht') d
  have hSuccess (draw : ZMod n → Fin 3) :
      successfulTrials univ event draw = pairsFor (leafZeroSumModel draw) j k a := by
    ext x
    simp [event,pairsFor]
  have hExc : (exceptional.card : ℝ) ≤ 2 := by exact_mod_cast leaf_pair_exception_count hij hik hjk a ha
  exact (FiniteLaw.probability_mono law (fun draw h => by
    rw [hSuccess]
    exact (add_le_add le_rfl hExc).trans h)).trans hTail

end

end Lax902677Proofs.CompactDense

end
