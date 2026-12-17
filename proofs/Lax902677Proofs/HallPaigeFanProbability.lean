import Lax902677Proofs.DenseMatching

/-! ## Dense Fixed Law -/

section

open Finset
open Filter
open scoped BigOperators symmDiff Topology

namespace Lax902677Proofs.DenseExact

noncomputable section

private def blockColor {G : Type*} {N : ℕ} (π : Fin N ≃ G)
    (x y z w : ℕ) (a : G) : Fin 5 :=
  let i := (π.symm a).val
  if i < x then 1 else if i < x + y then 2 else if i < x + y + z then 3
    else if i < x + y + z + w then 4 else 0

private theorem mem_block_iff {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (lo hi : ℕ) (a : G) :
    a ∈ block π lo hi ↔ lo ≤ (π.symm a).val ∧ (π.symm a).val < hi := by
  simp only [block, permutationPrefix, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem blockColor_fibers {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y z w : ℕ) (i : Fin 5) :
    univ.filter (fun a => blockColor π x y z w a = i) =
      ![block π (x + y + z + w) N, block π 0 x, block π x (x + y),
        block π (x + y) (x + y + z), block π (x + y + z) (x + y + z + w)] i := by
  ext a
  have hi := (π.symm a).isLt
  fin_cases i
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 0)) ↔ a ∈ block π (x+y+z+w) N
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all <;> omega
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 1)) ↔ a ∈ block π 0 x
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 2)) ↔ a ∈ block π x (x+y)
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 3)) ↔ a ∈ block π (x+y) (x+y+z)
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all <;> omega
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 4)) ↔ a ∈ block π (x+y+z) (x+y+z+w)
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all <;> omega

private theorem blockColor_histogram {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y z w : ℕ) (h : x + y + z + w ≤ N) (i : Fin 5) :
    histogram (blockColor π x y z w) i = ![N - (x + y + z + w), x, y, z, w] i := by
  rw [histogram, blockColor_fibers]
  fin_cases i
  · change (block π (x+y+z+w) N).card = N - (x+y+z+w)
    rw [block_card π h le_rfl]
  · change (block π 0 x).card = x
    rw [block_card π (by omega) (by omega), Nat.sub_zero]
  · change (block π x (x+y)).card = y
    rw [block_card π (by omega) (by omega)]
    omega
  · change (block π (x+y) (x+y+z)).card = z
    rw [block_card π (by omega) (by omega)]
    omega
  · change (block π (x+y+z) (x+y+z+w)).card = w
    rw [block_card π (by omega) (by omega)]
    omega

private theorem histogram_sum {G C : Type*} [Fintype G] [Fintype C] [DecidableEq C] (c : G → C) :
    (∑ i, histogram c i) = Fintype.card G := by
  classical
  unfold histogram
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem blockColor_trans {G : Type*} {N : ℕ} (π : Fin N ≃ G) (σ : Equiv.Perm G)
    (x y z w : ℕ) : blockColor π x y z w ∘ σ = blockColor (π.trans σ.symm) x y z w := rfl

private theorem every_coloring_has_blocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (c : G → Fin 5) : ∃ σ : Fin N ≃ G,
      c = blockColor σ (histogram c 1) (histogram c 2) (histogram c 3) (histogram c 4) := by
  have h := histogram_sum c
  rw [← Fintype.card_congr π, Fintype.card_fin] at h
  rw [Fin.sum_univ_succ, Fin.sum_univ_four] at h
  let x := histogram c 1
  let y := histogram c 2
  let z := histogram c 3
  let w := histogram c 4
  change histogram c 0 + (x + y + z + w) = N at h
  have hSize : x + y + z + w ≤ N := by omega
  have hEq (i : Fin 5) : histogram (blockColor π x y z w) i = histogram c i := by
    rw [blockColor_histogram π x y z w hSize]
    fin_cases i
    · change N - (x+y+z+w) = histogram c 0
      omega
    all_goals rfl
  obtain ⟨σ, hσ⟩ := permutation_of_histogram (blockColor π x y z w) c hEq
  refine ⟨π.trans σ, ?_⟩
  funext a
  change c a = blockColor π x y z w (σ.symm a)
  simpa only [Equiv.apply_symm_apply] using hσ (σ.symm a)

def secondTriple {G : Type*} [Fintype G] [DecidableEq G] (c : G → Fin 5) : Triple G :=
  fun i => sampledSet (secondContains i) c

private theorem secondTriple_blocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y z w : ℕ) :
    secondTriple (blockColor π x y z w) = secondBlocks π x y z w := by
  classical
  funext i
  ext a
  have h1 : a ∈ block π 0 x ↔ blockColor π x y z w a = 1 := by
    have hf := blockColor_fibers π x y z w 1
    change univ.filter (fun a => blockColor π x y z w a = 1) = block π 0 x at hf
    rw [← hf, Finset.mem_filter]
    simp
  have h2 : a ∈ block π x (x+y) ↔ blockColor π x y z w a = 2 := by
    have hf := blockColor_fibers π x y z w 2
    change univ.filter (fun a => blockColor π x y z w a = 2) = block π x (x+y) at hf
    rw [← hf, Finset.mem_filter]
    simp
  have h3 : a ∈ block π (x+y) (x+y+z) ↔ blockColor π x y z w a = 3 := by
    have hf := blockColor_fibers π x y z w 3
    change univ.filter (fun a => blockColor π x y z w a = 3) = block π (x+y) (x+y+z) at hf
    rw [← hf, Finset.mem_filter]
    simp
  have h4 : a ∈ block π (x+y+z) (x+y+z+w) ↔ blockColor π x y z w a = 4 := by
    have hf := blockColor_fibers π x y z w 4
    change univ.filter (fun a => blockColor π x y z w a = 4) = block π (x+y+z) (x+y+z+w) at hf
    rw [← hf, Finset.mem_filter]
    simp
  fin_cases i
  · change a ∈ sampledSet (secondContains 0) (blockColor π x y z w) ↔ a ∈ block π 0 x
    rw [h1, sampledSet, Finset.mem_filter]
    simp [secondContains]
  · change a ∈ sampledSet (secondContains 1) (blockColor π x y z w) ↔
      a ∈ block π x (x+y) ∪ block π (x+y+z) (x+y+z+w)
    rw [mem_union, h2, h4, sampledSet, Finset.mem_filter]
    simp [secondContains]
  · change a ∈ sampledSet (secondContains 2) (blockColor π x y z w) ↔
      a ∈ block π (x+y) (x+y+z) ∪ block π (x+y+z) (x+y+z+w)
    rw [mem_union, h3, h4, sampledSet, Finset.mem_filter]
    simp [secondContains]

/-- The joint law couples the four-block product sample to uniform prescribed
interval lengths and keeps the cost of every resize explicit. -/
def SecondResizeCoupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (μ : FiniteLaw (Fin 5)) (h : ℕ) : Prop :=
    ∃ joint : FiniteLaw ((G → Fin 5) × (G → Fin 5)),
      (∀ P : (G → Fin 5) → Prop, joint.probability (fun y => P y.1) =
        (FiniteLaw.product (fun _ : G => μ)).probability P) ∧
      (∀ P : Triple G → Prop, joint.probability (fun y => P (secondTriple y.2)) =
        (FiniteLaw.uniform (Equiv.Perm G)).probability
          (fun σ => P (secondBlocks (π.trans σ.symm) (2 * h) h h h))) ∧
      (∀ y, 0 < joint.weight y → ∀ e : ℕ,
        max (histogram y.1 1) (2 * h) - min (histogram y.1 1) (2 * h) ≤ e →
        max (histogram y.1 2) h - min (histogram y.1 2) h ≤ e →
        max (histogram y.1 3) h - min (histogram y.1 3) h ≤ e →
        max (histogram y.1 4) h - min (histogram y.1 4) h ≤ e →
        differenceSize (secondTriple y.1) (secondTriple y.2) ≤ 23 * e)

theorem second_fixed_size_coupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (μ : FiniteLaw (Fin 5)) {h : ℕ} (hSize : 5 * h ≤ N) :
    SecondResizeCoupling π μ h := by
  classical
  choose order hOrder using every_coloring_has_blocks π
  let resize (c : G → Fin 5) := blockColor (order c) (2 * h) h h h
  let fixed := blockColor π (2 * h) h h h
  have hCounts (c : G → Fin 5) (i : Fin 5) : histogram (resize c) i = histogram fixed i := by
    dsimp only [resize, fixed]
    rw [blockColor_histogram _ _ _ _ _ (by omega), blockColor_histogram _ _ _ _ _ (by omega)]
  obtain ⟨joint, hProduct, hFixed, hSupport⟩ := resize_coloring_coupling μ fixed resize hCounts
  refine ⟨joint, hProduct, ?_, ?_⟩
  · intro P
    rw [hFixed (fun c => P (secondTriple c))]
    simp only [fixed, blockColor_trans, secondTriple_blocks]
  · intro y hy e hx hy' hz hw
    obtain ⟨c, σ, hFirst, hSecond⟩ := hSupport y hy
    rw [hFirst, histogram_permute] at hx hy' hz hw
    have hComp := congrArg (fun f : G → Fin 5 => f ∘ σ) (hOrder c)
    rw [blockColor_trans] at hComp
    have hFirstBlocks : secondTriple y.1 =
        secondBlocks ((order c).trans σ.symm) (histogram c 1) (histogram c 2)
          (histogram c 3) (histogram c 4) := by
      rw [hFirst, hComp, secondTriple_blocks]
    rw [hFirstBlocks, hSecond]
    simp only [resize, blockColor_trans, secondTriple_blocks]
    exact second_blocks_resize _ hx hy' hz hw

theorem FiniteLaw.probability_mono_support {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) {A B : Ω → Prop} (h : ∀ x, 0 < μ.weight x → A x → B x) :
    μ.probability A ≤ μ.probability B := by
  classical
  unfold FiniteLaw.probability
  apply sum_le_sum
  intro x _
  by_cases hPos : 0 < μ.weight x
  · by_cases hA : A x
    · simp [hA, h x hPos hA]
    · by_cases hB : B x <;> simp [hA, hB, μ.nonnegative x]
  · have hZero := le_antisymm (le_of_not_gt hPos) (μ.nonnegative x)
    simp [hZero]

def LargeBlockError {G : Type*} [Fintype G] (c : G → Fin 5) (m h e : ℕ) : Prop :=
  (e < max (histogram c 1) m - min (histogram c 1) m ∨
    e < max (histogram c 2) h - min (histogram c 2) h) ∨
    (e < max (histogram c 3) h - min (histogram c 3) h ∨
      e < max (histogram c 4) h - min (histogram c 4) h)

theorem second_fixed_failure_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {N : ℕ} (π : Fin N ≃ G) (μ : FiniteLaw (Fin 5)) {h e : ℕ} (hSize : 5 * h ≤ N)
    {r r' : ℝ} (hSlack : (23 * e : ℝ) + r' ≤ r) :
    (FiniteLaw.uniform (Equiv.Perm G)).probability
        (fun σ => ¬ Robust (flipThird (secondBlocks (π.trans σ.symm) (2*h) h h h)) r') ≤
      (FiniteLaw.product (fun _ : G => μ)).probability (fun c => ¬ Robust (flipThird (secondTriple c)) r) +
      (FiniteLaw.product (fun _ : G => μ)).probability (fun c => LargeBlockError c (2*h) h e) := by
  classical
  obtain ⟨joint, hProduct, hFixed, hCost⟩ := second_fixed_size_coupling π μ hSize
  rw [← hFixed (fun R => ¬ Robust (flipThird R) r')]
  rw [← hProduct (fun c => ¬ Robust (flipThird (secondTriple c)) r)]
  rw [← hProduct (fun c => LargeBlockError c (2*h) h e)]
  refine (coupled_robustness_failure joint (fun y => flipThird (secondTriple y.1))
    (fun y => flipThird (secondTriple y.2)) r r').trans ?_
  apply add_le_add_right
  apply FiniteLaw.probability_mono_support joint
  intro y hPos hTooFar
  by_contra hBlock
  simp only [LargeBlockError, not_or, not_lt] at hBlock
  have hBound : (differenceSize (secondTriple y.1) (secondTriple y.2) : ℝ) ≤ 23 * e := by
    exact_mod_cast hCost y hPos e hBlock.1.1 hBlock.1.2 hBlock.2.1 hBlock.2.2
  have hContra := (add_le_add_left hBound r').trans hSlack
  exact (not_lt.mpr hContra) (by simpa only [differenceSize_flipThird] using hTooFar)

theorem nat_distance_cast (a b : ℕ) :
    ((max a b - min a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem histogram_log_tail {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G]
    [dC : DecidableEq C] [Nonempty G] (μ : FiniteLaw C) (i : C) (a e : ℕ)
    (hMean : (Fintype.card G : ℝ) * μ.weight i = a)
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1) :
    (FiniteLaw.product (fun _ : G => μ)).probability
        (fun c => e < max (histogram c i) a - min (histogram c i) a) ≤
      2 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  classical
  have hP : μ.weight i ≤ 1 := by
    rw [← μ.total]
    exact Finset.single_le_sum (fun x _ => μ.nonnegative x) (mem_univ i)
  have h := sampledSet_logarithmic_tail (G := G) μ (fun c => c = i) (μ.nonnegative i) hP
    (FiniteLaw.probability_atom μ i)
  apply le_trans _ h
  apply FiniteLaw.probability_mono
  intro c hc
  have hSet : (sampledSet (fun c => c = i) c).card = histogram c i := by
    unfold sampledSet histogram
    exact congrArg Finset.card (@Finset.filter_congr_decidable G univ
      (fun g => c g = i) (fun g => Classical.propDecidable (c g = i)) (fun g => dC (c g) i))
  rw [hMean, hSet, ← nat_distance_cast]
  have hNat : e + 1 ≤ max (histogram c i) a - min (histogram c i) a := hc
  exact hError.le.trans (by exact_mod_cast hNat)

theorem second_count_tail {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (h e : ℕ)
    (hMean : (Fintype.card G : ℝ) * p = (2 * h : ℕ))
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1) :
    (FiniteLaw.product (fun _ : G => secondLaw p hp hp')).probability
        (fun c => LargeBlockError c (2*h) h e) ≤
      8 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  let μ := secondLaw p hp hp'
  let law := FiniteLaw.product (fun _ : G => μ)
  let N : ℝ := Fintype.card G
  let E (i : Fin 5) (a : ℕ) (c : G → Fin 5) := e < max (histogram c i) a - min (histogram c i) a
  have hHalf : N * (p / 2) = h := by
    have hEq : N * p = 2 * (h : ℝ) := by exact_mod_cast hMean
    linarith [show N * p = (N * (p / 2)) * 2 by ring]
  have h1 := histogram_log_tail (G := G) μ 1 (2*h) e (by simpa [μ, secondLaw, secondWeight] using hMean) hError
  have h2 := histogram_log_tail (G := G) μ 2 h e (by simpa [μ, N, secondLaw, secondWeight] using hHalf) hError
  have h3 := histogram_log_tail (G := G) μ 3 h e (by simpa [μ, N, secondLaw, secondWeight] using hHalf) hError
  have h4 := histogram_log_tail (G := G) μ 4 h e (by simpa [μ, N, secondLaw, secondWeight] using hHalf) hError
  have hUnion := (law.probability_or_le (fun c => E 1 (2*h) c ∨ E 2 h c)
    (fun c => E 3 h c ∨ E 4 h c)).trans
      (add_le_add (law.probability_or_le (E 1 (2*h)) (E 2 h)) (law.probability_or_le (E 3 h) (E 4 h)))
  exact hUnion.trans ((add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq (by ring))

theorem second_fixed_size_concentration {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    [AddCommGroup G] {N : ℕ} (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4)
    {h e : ℕ} (hSize : 5 * h ≤ N) (hMean : (Fintype.card G : ℝ) * p = (2 * h : ℕ))
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1)
    {r r' : ℝ} (hSlack : (23 * e : ℝ) + r' ≤ r) :
    (FiniteLaw.uniform (Equiv.Perm G)).probability
        (fun σ => ¬ RobustSumMatching (secondBlocks (π.trans σ.symm) (2*h) h h h) r') ≤
      (FiniteLaw.product (fun _ : G => secondLaw p hp hp')).probability
        (fun c => ¬ Robust (flipThird (secondTriple c)) r) +
      8 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  simp_rw [← robust_sum_matching_flip]
  exact (second_fixed_failure_bound π (secondLaw p hp hp') hSize hSlack).trans
    (add_le_add_right (second_count_tail p hp hp' h e hMean hError) _)

theorem logarithmic_count_error_vanishes :
    Tendsto (fun n : ℕ => 8 * Real.exp (-(Real.log ((n : ℝ) + 1)) ^ 2 / 4)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hN
  have hPow := (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).comp hLog
  have hTail := Real.tendsto_exp_atBot.comp (hPow.atTop_mul_const_of_neg (show (-1/4 : ℝ) < 0 by norm_num))
  convert tendsto_const_nhds.mul hTail using 1
  · funext n
    simp only [Function.comp_apply]
    congr 2
    ring
  · simp

theorem second_fixed_size_of_cyclic43 (hHP : CyclicRandomHallPaige43)
    (p r : ℕ → ℝ) (h e : ℕ → ℕ) (hPos : ∀ n, 0 < p n) (hSmall : ∀ n, p n ≤ 1 / 4)
    (hThreshold : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ (p n)^2 / 4)
    (hSize : ∀ᶠ n : ℕ in atTop, 5 * h n ≤ n + 1)
    (hMean : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) * p n = (2 * h n : ℕ))
    (hError : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) < (e n : ℝ) + 1)
    (hSlack : ∀ᶠ n : ℕ in atTop, (23 * e n : ℝ) + r n ≤ hpRadius (n + 1) ((p n)^2 / 4)) :
    Tendsto (fun n => (FiniteLaw.uniform (Equiv.Perm (ZMod (n + 1)))).probability
      (fun σ => RobustSumMatching
        (secondBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.symm) (2 * h n) (h n) (h n) (h n)) (r n)))
      atTop (𝓝 1) := by
  let μ (n : ℕ) := FiniteLaw.product (fun _ : ZMod (n + 1) => secondLaw (p n) (hPos n).le (hSmall n))
  let fixed (n : ℕ) := (FiniteLaw.uniform (Equiv.Perm (ZMod (n + 1)))).probability
    (fun σ => ¬ RobustSumMatching
      (secondBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.symm) (2 * h n) (h n) (h n) (h n)) (r n))
  let failed (n : ℕ) := (μ n).probability
    (fun c => ¬ Robust (flipThird (secondTriple c)) (hpRadius (n + 1) ((p n)^2 / 4)))
  have hSuccess := second_product_robust_of_cyclic43 hHP p hPos hSmall hThreshold
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hFailed : Tendsto failed atTop (𝓝 0) := by
    convert hOne.sub hSuccess using 1
    · funext n
      dsimp only [failed]
      rw [FiniteLaw.probability_not]
      rfl
    · simp
  have hSum := hFailed.add logarithmic_count_error_vanishes
  have hUpper : ∀ᶠ n in atTop, fixed n ≤ failed n + 8 * Real.exp (-(Real.log ((n : ℝ) + 1)) ^ 2 / 4) := by
    filter_upwards [hSize, hMean, hError, hSlack] with n hN hM hE hR
    have hCard : Fintype.card (ZMod (n + 1)) = n + 1 := ZMod.card _
    have hBound := second_fixed_size_concentration (((ZMod.finEquiv (n+1)).toEquiv))
      (p n) (hPos n).le (hSmall n) hN (by rwa [hCard]) (by rwa [hCard]) hR
    simpa only [fixed, failed, μ, hCard, Nat.cast_add, Nat.cast_one] using hBound
  have hFixed : Tendsto fixed atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hSum)
      (Eventually.of_forall (fun _ => FiniteLaw.probability_nonnegative _ _)) hUpper
  simpa only [fixed, FiniteLaw.probability_not, sub_sub_cancel, sub_zero] using hOne.sub hFixed

end

end Lax902677Proofs.DenseExact

end

/-! ## Dense First Law -/

section

open Finset
open scoped BigOperators Topology

namespace Lax902677Proofs.DenseExact

noncomputable section

def exteriorLaw (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) : FiniteLaw (Fin 3) where
  weight := exteriorWeight p
  nonnegative i := by
    unfold exteriorWeight
    split
    · linarith
    · exact hp
  total := by rw [Fin.sum_univ_three]; simp [exteriorWeight]; ring

def bernoulliLaw (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) : FiniteLaw Bool where
  weight := bernoulliWeight p
  nonnegative b := by
    unfold bernoulliWeight
    split
    · exact hp
    · linarith
  total := by rw [Fintype.sum_bool]; simp [bernoulliWeight]

def mergeColoring {G C D : Type*} (x : (G → C) × (G → D)) (a : G) : C × D := (x.1 a, x.2 a)

theorem pair_product_to_pointwise {G C D : Type*} [Fintype G] [DecidableEq G]
    [Fintype C] [Fintype D] (μ : FiniteLaw C) (ν : FiniteLaw D) :
    ((FiniteLaw.product (fun _ : G => μ)).pair (FiniteLaw.product (fun _ : G => ν))).map mergeColoring =
      FiniteLaw.product (fun _ : G => μ.pair ν) := by
  classical
  apply FiniteLaw.ext_weight
  intro c
  let pair : (G → C) × (G → D) := (Prod.fst ∘ c, Prod.snd ∘ c)
  have hEvent (x : (G → C) × (G → D)) : mergeColoring x = c ↔ x = pair := by
    constructor
    · intro h
      apply Prod.ext
      · exact funext (fun a => congrArg Prod.fst (congrFun h a))
      · exact funext (fun a => congrArg Prod.snd (congrFun h a))
    · rintro rfl
      funext a
      exact Prod.eta (c a)
  rw [← FiniteLaw.probability_atom _ c, FiniteLaw.probability_map, FiniteLaw.probability]
  simp_rw [hEvent]
  rw [Finset.sum_ite_eq', if_pos (mem_univ _)]
  change (∏ a : G, μ.weight (c a).1) * (∏ a : G, ν.weight (c a).2) =
    ∏ a : G, μ.weight (c a).1 * ν.weight (c a).2
  rw [prod_mul_distrib]

theorem first_product_splits {G : Type*} [Fintype G] [DecidableEq G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) :
    ((FiniteLaw.product (fun _ : G => exteriorLaw p hp hp')).pair
      (FiniteLaw.product (fun _ : G => bernoulliLaw p hp hp'))).map mergeColoring =
    FiniteLaw.product (fun _ : G => firstLaw p hp hp') := by
  rw [pair_product_to_pointwise]
  have hEq : (exteriorLaw p hp hp').pair (bernoulliLaw p hp hp') = firstLaw p hp hp' := by
    apply FiniteLaw.ext_weight
    intro a
    rfl
  rw [hEq]

def exteriorBlock {G : Type*} {N : ℕ} (π : Fin N ≃ G) (x y : ℕ) (g : G) : Fin 3 :=
  if (π.symm g).val < x then 1 else if (π.symm g).val < x + y then 2 else 0

def bernoulliBlock {G : Type*} {N : ℕ} (π : Fin N ≃ G) (z : ℕ) (g : G) : Bool :=
  decide ((π.symm g).val < z)

private theorem mem_block_index {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (lo hi : ℕ) (g : G) :
    g ∈ block π lo hi ↔ lo ≤ (π.symm g).val ∧ (π.symm g).val < hi := by
  simp only [block, permutationPrefix, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem exterior1_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (g : G) : g ∈ block π 0 x ↔ exteriorBlock π x y g = 1 := by
  rw [mem_block_index]
  unfold exteriorBlock
  split_ifs <;> simp_all

private theorem exterior2_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (g : G) : g ∈ block π x (x+y) ↔ exteriorBlock π x y g = 2 := by
  rw [mem_block_index]
  unfold exteriorBlock
  split_ifs <;> simp_all

private theorem exterior0_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (g : G) : g ∈ block π (x+y) N ↔ exteriorBlock π x y g = 0 := by
  have hg := (π.symm g).isLt
  rw [mem_block_index]
  unfold exteriorBlock
  split_ifs <;> simp_all <;> omega

private theorem exteriorBlock_hist {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (hSize : x+y ≤ N) (i : Fin 3) :
    histogram (exteriorBlock π x y) i = ![N-(x+y), x, y] i := by
  unfold histogram
  fin_cases i
  · change (univ.filter fun g => exteriorBlock π x y g = 0).card = N-(x+y)
    rw [show univ.filter (fun g => exteriorBlock π x y g = 0) = block π (x+y) N by
      ext g; simp [← exterior0_mem], block_card π hSize le_rfl]
  · change (univ.filter fun g => exteriorBlock π x y g = 1).card = x
    rw [show univ.filter (fun g => exteriorBlock π x y g = 1) = block π 0 x by
      ext g; simp [← exterior1_mem], block_card π (by omega) (by omega), Nat.sub_zero]
  · change (univ.filter fun g => exteriorBlock π x y g = 2).card = y
    rw [show univ.filter (fun g => exteriorBlock π x y g = 2) = block π x (x+y) by
      ext g; simp [← exterior2_mem], block_card π (by omega) hSize]
    omega

private theorem bernoulliBlock_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (z : ℕ) (g : G) : g ∈ block π 0 z ↔ bernoulliBlock π z g = true := by
  rw [mem_block_index]
  simp [bernoulliBlock]

private theorem bernoulliBlock_hist {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (z : ℕ) (hSize : z ≤ N) (i : Bool) :
    histogram (bernoulliBlock π z) i = if i then z else N-z := by
  unfold histogram
  cases i
  · change (univ.filter fun g => bernoulliBlock π z g = false).card = N-z
    rw [show univ.filter (fun g => bernoulliBlock π z g = false) = block π z N by
      ext g
      rw [Finset.mem_filter, mem_block_index]
      simp [bernoulliBlock], block_card π hSize le_rfl]
  · change (univ.filter fun g => bernoulliBlock π z g = true).card = z
    rw [show univ.filter (fun g => bernoulliBlock π z g = true) = block π 0 z by
      ext g; simp [← bernoulliBlock_mem], block_card π (by omega) hSize, Nat.sub_zero]

private theorem sum_histogram {G C : Type*} [Fintype G] [Fintype C] [DecidableEq C] (c : G → C) :
    (∑ i, histogram c i) = Fintype.card G := by
  classical
  unfold histogram
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem exterior_order {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (c : G → Fin 3) : ∃ σ : Fin N ≃ G,
      c = exteriorBlock σ (histogram c 1) (histogram c 2) := by
  have h := sum_histogram c
  rw [Fin.sum_univ_three, ← Fintype.card_congr π, Fintype.card_fin] at h
  let x := histogram c 1
  let y := histogram c 2
  change histogram c 0 + x + y = N at h
  have hHist (i : Fin 3) : histogram (exteriorBlock π x y) i = histogram c i := by
    rw [exteriorBlock_hist π x y (by omega)]
    fin_cases i
    · change N - (x+y) = histogram c 0
      omega
    all_goals rfl
  obtain ⟨σ, hσ⟩ := permutation_of_histogram (exteriorBlock π x y) c hHist
  refine ⟨π.trans σ, ?_⟩
  funext g
  change c g = exteriorBlock π x y (σ.symm g)
  simpa only [Equiv.apply_symm_apply] using hσ (σ.symm g)

private theorem bernoulli_order {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (c : G → Bool) : ∃ σ : Fin N ≃ G,
      c = bernoulliBlock σ (histogram c true) := by
  have h := sum_histogram c
  rw [Fintype.sum_bool, ← Fintype.card_congr π, Fintype.card_fin] at h
  let z := histogram c true
  change z + histogram c false = N at h
  have hHist (i : Bool) : histogram (bernoulliBlock π z) i = histogram c i := by
    rw [bernoulliBlock_hist π z (by omega)]
    cases i
    · change N-z = histogram c false
      omega
    · rfl
  obtain ⟨σ, hσ⟩ := permutation_of_histogram (bernoulliBlock π z) c hHist
  refine ⟨π.trans σ, ?_⟩
  funext g
  change c g = bernoulliBlock π z (σ.symm g)
  simpa only [Equiv.apply_symm_apply] using hσ (σ.symm g)

def firstTriple {G : Type*} [Fintype G] [DecidableEq G] (c : G → Fin 3 × Bool) : Triple G :=
  fun i => sampledSet (firstContains i) c

private theorem firstTriple_blocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π σ : Fin N ≃ G) (x y z : ℕ) :
    firstTriple (mergeColoring (exteriorBlock π x y, bernoulliBlock σ z)) = firstBlocks π σ x y z := by
  classical
  funext i
  ext g
  fin_cases i
  · change g ∈ sampledSet (firstContains 0) _ ↔ g ∈ block π 0 x
    rw [exterior1_mem π x y g, sampledSet, Finset.mem_filter]
    simp [firstContains, mergeColoring]
  · change g ∈ sampledSet (firstContains 1) _ ↔ g ∈ block π x (x+y)
    rw [exterior2_mem, sampledSet, Finset.mem_filter]
    simp [firstContains, mergeColoring]
  · change g ∈ sampledSet (firstContains 2) _ ↔ g ∈ block σ 0 z
    rw [bernoulliBlock_mem, sampledSet, Finset.mem_filter]
    simp [firstContains, mergeColoring]

private theorem independent_marginals {A B C D : Type*} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (μ : FiniteLaw A) (ν : FiniteLaw B)
    (μ' : FiniteLaw C) (ν' : FiniteLaw D) (f : A → C) (g : B → D)
    (hf : ∀ P : C → Prop, μ.probability (fun a => P (f a)) = μ'.probability P)
    (hg : ∀ P : D → Prop, ν.probability (fun b => P (g b)) = ν'.probability P)
    (P : C × D → Prop) :
    (μ.pair ν).probability (fun x => P (f x.1, g x.2)) = (μ'.pair ν').probability P := by
  calc
    _ = (μ'.pair ν).probability (fun x => P (x.1, g x.2)) := by
      rw [FiniteLaw.pair_swap_probability μ ν, FiniteLaw.pair_swap_probability μ' ν]
      rw [FiniteLaw.pair_probability, FiniteLaw.pair_probability]
      apply Finset.sum_congr rfl
      intro b _
      change ν.weight b * μ.probability (fun a => P (f a, g b)) =
        ν.weight b * μ'.probability (fun c => P (c, g b))
      rw [hf (fun c => P (c, g b))]
    _ = _ := by
      rw [FiniteLaw.pair_probability, FiniteLaw.pair_probability]
      apply Finset.sum_congr rfl
      intro c _
      rw [hg (fun d => P (c, d))]

abbrev FirstLawJoint (G : Type*) := ((G → Fin 3) × (G → Fin 3)) × ((G → Bool) × (G → Bool))

def FirstResizeCoupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (m : ℕ) : Prop :=
  ∃ joint : FiniteLaw (FirstLawJoint G),
    (∀ P : (G → Fin 3 × Bool) → Prop, joint.probability (fun y => P (mergeColoring (y.1.1, y.2.1))) =
      (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability P) ∧
    (∀ P : Triple G → Prop, joint.probability (fun y => P (firstTriple (mergeColoring (y.1.2, y.2.2)))) =
      ((FiniteLaw.uniform (Equiv.Perm G)).pair (FiniteLaw.uniform (Equiv.Perm G))).probability
        (fun σ => P (firstBlocks (π.trans σ.1.symm) (π.trans σ.2.symm) m m m))) ∧
    (∀ y, 0 < joint.weight y → ∀ e : ℕ,
      max (histogram y.1.1 1) m - min (histogram y.1.1 1) m ≤ e →
      max (histogram y.1.1 2) m - min (histogram y.1.1 2) m ≤ e →
      max (histogram y.2.1 true) m - min (histogram y.2.1 true) m ≤ e →
      differenceSize (firstTriple (mergeColoring (y.1.1, y.2.1)))
        (firstTriple (mergeColoring (y.1.2, y.2.2))) ≤ 5 * e)

theorem first_fixed_size_coupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) {m : ℕ} (hSize : 2 * m ≤ N) :
    FirstResizeCoupling π p hp hp' m := by
  classical
  choose orderX hOrderX using exterior_order π
  choose orderZ hOrderZ using bernoulli_order π
  let xResize (c : G → Fin 3) := exteriorBlock (orderX c) m m
  let zResize (c : G → Bool) := bernoulliBlock (orderZ c) m
  obtain ⟨X, hXprod, hXfix, hXsupp⟩ := resize_coloring_coupling (exteriorLaw p hp hp')
    (exteriorBlock π m m) xResize (by
      intro c i
      dsimp only [xResize]
      rw [exteriorBlock_hist _ m m (by omega), exteriorBlock_hist _ m m (by omega)])
  obtain ⟨Z, hZprod, hZfix, hZsupp⟩ := resize_coloring_coupling (bernoulliLaw p hp hp')
    (bernoulliBlock π m) zResize (by
      intro c i
      dsimp only [zResize]
      rw [bernoulliBlock_hist _ m (by omega), bernoulliBlock_hist _ m (by omega)])
  refine ⟨X.pair Z, ?_, ?_, ?_⟩
  · intro P
    rw [independent_marginals X Z _ _ Prod.fst Prod.fst hXprod hZprod (fun y => P (mergeColoring y))]
    rw [← FiniteLaw.probability_map, first_product_splits]
  · intro P
    let U := FiniteLaw.uniform (Equiv.Perm G)
    let f (ρ : Equiv.Perm G) := exteriorBlock π m m ∘ ρ
    let g (ρ : Equiv.Perm G) := bernoulliBlock π m ∘ ρ
    have hX' (A : (G → Fin 3) → Prop) :
        X.probability (fun y => A y.2) = (U.map f).probability A := by
      rw [FiniteLaw.probability_map]
      exact hXfix A
    have hZ' (A : (G → Bool) → Prop) :
        Z.probability (fun y => A y.2) = (U.map g).probability A := by
      rw [FiniteLaw.probability_map]
      exact hZfix A
    rw [independent_marginals X Z _ _ Prod.snd Prod.snd hX' hZ' (fun y => P (firstTriple (mergeColoring y)))]
    rw [← independent_marginals U U _ _ f g (fun _ => (FiniteLaw.probability_map _ _ _).symm)
      (fun _ => (FiniteLaw.probability_map _ _ _).symm)]
    have hf (ρ : Equiv.Perm G) : f ρ = exteriorBlock (π.trans ρ.symm) m m := rfl
    have hg (ρ : Equiv.Perm G) : g ρ = bernoulliBlock (π.trans ρ.symm) m := rfl
    simp only [hf, hg, firstTriple_blocks]
    rfl
  · intro y hy e hx hy' hz
    have hXpos : 0 < X.weight y.1 := by
      by_contra hn
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (Z.nonnegative _))) hy
    have hZpos : 0 < Z.weight y.2 := by
      by_contra hn
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (X.nonnegative _) (le_of_not_gt hn))) hy
    obtain ⟨cx, σ, hX₁, hX₂⟩ := hXsupp y.1 hXpos
    obtain ⟨cz, τ, hZ₁, hZ₂⟩ := hZsupp y.2 hZpos
    rw [hX₁, histogram_permute] at hx hy'
    rw [hZ₁, histogram_permute] at hz
    have hXleft : y.1.1 = exteriorBlock ((orderX cx).trans σ.symm) (histogram cx 1) (histogram cx 2) :=
      hX₁.trans (congrArg (fun f : G → Fin 3 => f ∘ σ) (hOrderX cx))
    have hZleft : y.2.1 = bernoulliBlock ((orderZ cz).trans τ.symm) (histogram cz true) :=
      hZ₁.trans (congrArg (fun f : G → Bool => f ∘ τ) (hOrderZ cz))
    have hXright : y.1.2 = exteriorBlock ((orderX cx).trans σ.symm) m m := hX₂
    have hZright : y.2.2 = bernoulliBlock ((orderZ cz).trans τ.symm) m := hZ₂
    rw [hXleft, hZleft, hXright, hZright, firstTriple_blocks, firstTriple_blocks]
    exact first_blocks_resize _ _ hx hy' hz

def FirstCountError {G : Type*} [Fintype G] [DecidableEq G]
    (c : G → Fin 3 × Bool) (m e : ℕ) : Prop :=
  let err (i : Fin 3) := e < max (firstTriple c i).card m - min (firstTriple c i).card m
  (err 0 ∨ err 1) ∨ err 2

private theorem first_card_zero {G : Type*} [Fintype G] [DecidableEq G]
    (x : G → Fin 3) (z : G → Bool) : (firstTriple (mergeColoring (x,z)) 0).card = histogram x 1 := by
  classical
  unfold firstTriple sampledSet histogram
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [firstContains, mergeColoring]

private theorem first_card_one {G : Type*} [Fintype G] [DecidableEq G]
    (x : G → Fin 3) (z : G → Bool) : (firstTriple (mergeColoring (x,z)) 1).card = histogram x 2 := by
  classical
  unfold firstTriple sampledSet histogram
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [firstContains, mergeColoring]

private theorem first_card_two {G : Type*} [Fintype G] [DecidableEq G]
    (x : G → Fin 3) (z : G → Bool) : (firstTriple (mergeColoring (x,z)) 2).card = histogram z true := by
  classical
  unfold firstTriple sampledSet histogram
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [firstContains, mergeColoring]

theorem first_fixed_failure_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {N : ℕ} (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) {m e : ℕ} (hSize : 2 * m ≤ N)
    {r r' : ℝ} (hSlack : (5 * e : ℝ) + r' ≤ r) :
    ((FiniteLaw.uniform (Equiv.Perm G)).pair (FiniteLaw.uniform (Equiv.Perm G))).probability
        (fun σ => ¬ RobustSumMatching (firstBlocks (π.trans σ.1.symm) (π.trans σ.2.symm) m m m) r') ≤
      (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability (fun c => ¬ Robust (flipThird (firstTriple c)) r) +
      (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability (fun c => FirstCountError c m e) := by
  classical
  obtain ⟨joint, hProduct, hFixed, hCost⟩ := first_fixed_size_coupling π p hp hp' hSize
  simp_rw [← robust_sum_matching_flip]
  rw [← hFixed (fun R => ¬ Robust (flipThird R) r')]
  rw [← hProduct (fun c => ¬ Robust (flipThird (firstTriple c)) r)]
  rw [← hProduct (fun c => FirstCountError c m e)]
  refine (coupled_robustness_failure joint
    (fun y => flipThird (firstTriple (mergeColoring (y.1.1, y.2.1))))
    (fun y => flipThird (firstTriple (mergeColoring (y.1.2, y.2.2)))) r r').trans ?_
  apply add_le_add_right
  apply FiniteLaw.probability_mono_support joint
  intro y hPos hTooFar
  by_contra hBlock
  simp only [FirstCountError, not_or, not_lt, first_card_zero, first_card_one, first_card_two] at hBlock
  have hBound : (differenceSize (firstTriple (mergeColoring (y.1.1, y.2.1)))
      (firstTriple (mergeColoring (y.1.2, y.2.2))) : ℝ) ≤ 5 * e := by
    exact_mod_cast hCost y hPos e hBlock.1.1 hBlock.1.2 hBlock.2
  have hContra := (add_le_add_left hBound r').trans hSlack
  exact (not_lt.mpr hContra) (by simpa only [differenceSize_flipThird] using hTooFar)

theorem first_count_tail {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (m e : ℕ)
    (hMean : (Fintype.card G : ℝ) * p = m)
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1) :
    (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability
        (fun c => FirstCountError c m e) ≤
      8 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  let μ := firstLaw p hp hp'
  let law := FiniteLaw.product (fun _ : G => μ)
  let E (i : Fin 3) (c : G → Fin 3 × Bool) := e < max (firstTriple c i).card m - min (firstTriple c i).card m
  have hEach (i : Fin 3) : law.probability (E i) ≤ 2 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
    apply le_trans _ (sampledSet_logarithmic_tail (G := G) μ (firstContains i) hp (by linarith)
      (first_marginal p hp hp' i))
    apply FiniteLaw.probability_mono
    intro c hc
    rw [hMean, ← nat_distance_cast]
    have hNat : e + 1 ≤ max (firstTriple c i).card m - min (firstTriple c i).card m := hc
    exact hError.le.trans (by exact_mod_cast hNat)
  have hUnion := (law.probability_or_le (fun c => E 0 c ∨ E 1 c) (E 2)).trans
    (add_le_add_left (law.probability_or_le (E 0) (E 1)) _)
  refine hUnion.trans ((add_le_add (add_le_add (hEach 0) (hEach 1)) (hEach 2)).trans ?_)
  linarith [Real.exp_nonneg (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4)]

open Filter in
theorem first_fixed_size_of_cyclic43 (hHP : CyclicRandomHallPaige43)
    (p r : ℕ → ℝ) (m e : ℕ → ℕ) (hPos : ∀ n, 0 < p n) (hSmall : ∀ n, p n ≤ 1 / 4)
    (hThreshold : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ (p n)^2 / 4)
    (hSize : ∀ᶠ n : ℕ in atTop, 2 * m n ≤ n + 1)
    (hMean : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) * p n = m n)
    (hError : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) < (e n : ℝ) + 1)
    (hSlack : ∀ᶠ n : ℕ in atTop, (5 * e n : ℝ) + r n ≤ hpRadius (n + 1) ((p n)^2 / 4)) :
    Tendsto (fun n => ((FiniteLaw.uniform (Equiv.Perm (ZMod (n+1)))).pair
      (FiniteLaw.uniform (Equiv.Perm (ZMod (n+1))))).probability
      (fun σ => RobustSumMatching (firstBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.1.symm)
        (((ZMod.finEquiv (n+1)).toEquiv).trans σ.2.symm) (m n) (m n) (m n)) (r n))) atTop (𝓝 1) := by
  let law (n : ℕ) := FiniteLaw.product (fun _ : ZMod (n + 1) => firstLaw (p n) (hPos n).le (hSmall n))
  let fixLaw (n : ℕ) := (FiniteLaw.uniform (Equiv.Perm (ZMod (n+1)))).pair
    (FiniteLaw.uniform (Equiv.Perm (ZMod (n+1))))
  let fixed (n : ℕ) := (fixLaw n).probability (fun σ => ¬ RobustSumMatching
    (firstBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.1.symm)
      (((ZMod.finEquiv (n+1)).toEquiv).trans σ.2.symm) (m n) (m n) (m n)) (r n))
  let failed (n : ℕ) := (law n).probability
    (fun c => ¬ Robust (flipThird (firstTriple c)) (hpRadius (n + 1) ((p n)^2 / 4)))
  have hSuccess := first_product_robust_of_cyclic43 hHP p hPos hSmall hThreshold
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hFailed : Tendsto failed atTop (𝓝 0) := by
    convert hOne.sub hSuccess using 1
    · funext n
      dsimp only [failed]
      rw [FiniteLaw.probability_not]
      rfl
    · simp
  have hSum := hFailed.add logarithmic_count_error_vanishes
  have hUpper : ∀ᶠ n in atTop, fixed n ≤ failed n + 8 * Real.exp (-(Real.log ((n : ℝ) + 1)) ^ 2 / 4) := by
    filter_upwards [hSize, hMean, hError, hSlack] with n hN hM hE hR
    have hCard : Fintype.card (ZMod (n+1)) = n+1 := ZMod.card _
    have hBound := first_fixed_failure_bound (((ZMod.finEquiv (n+1)).toEquiv)) (p n) (hPos n).le (hSmall n) hN hR
    have hTail := first_count_tail (G := ZMod (n+1)) (p n) (hPos n).le (hSmall n) (m n) (e n)
      (by rwa [hCard]) (by rwa [hCard])
    simpa only [fixed, fixLaw, failed, law, hCard, Nat.cast_add, Nat.cast_one] using
      hBound.trans (add_le_add_right hTail _)
  have hFixed : Tendsto fixed atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [add_zero] using hSum)
      (Eventually.of_forall (fun _ => FiniteLaw.probability_nonnegative _ _)) hUpper
  simpa only [fixed, fixLaw, FiniteLaw.probability_not, sub_sub_cancel, sub_zero] using hOne.sub hFixed

end

end Lax902677Proofs.DenseExact

end

/-! ## Hall Paige Fan Probability -/

section

open Finset
open scoped BigOperators

namespace Lax902677Proofs.DenseExact

noncomputable section

theorem FiniteLaw.probability_true {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) :
    μ.probability (fun _ => True) = 1 := by
  unfold FiniteLaw.probability
  simpa using μ.total

/-- Restricting an independent product to an embedded set of sites
preserves the independent, equal one-site law. -/
theorem FiniteLaw.restrict_product_sites {I J C : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype C] (μ : FiniteLaw C) (f : I ↪ J) :
    (FiniteLaw.product (fun _ : J => μ)).map (fun x => x ∘ f) = FiniteLaw.product (fun _ : I => μ) := by
  classical
  apply FiniteLaw.ext_weight
  intro y
  rw [← FiniteLaw.probability_atom _ y, FiniteLaw.probability_map]
  let E (j : J) (c : C) := ∀ i, f i = j → c = y i
  have hEvent (x : J → C) : x ∘ f = y ↔ ∀ j, E j (x j) := by
    constructor
    · intro h j i hij
      subst j
      exact congrFun h i
    · intro h
      funext i
      exact h (f i) i rfl
  simp_rw [hEvent]
  rw [FiniteLaw.product_probability_all]
  have hOn (i : I) : μ.probability (E (f i)) = μ.weight (y i) := by
    have hEq (c : C) : E (f i) c ↔ c = y i := by
      constructor
      · intro h
        exact h i rfl
      · intro h k hk
        rwa [f.injective hk]
    rw [show E (f i) = (fun c => c = y i) from funext (fun c => propext (hEq c))]
    exact FiniteLaw.probability_atom μ _
  have hOff (j : J) (hj : j ∉ univ.map f) : μ.probability (E j) = 1 := by
    have hEmpty (c : C) : E j c ↔ True := by
      constructor
      · simp
      · intro _ i hi
        exact (hj (Finset.mem_map.2 ⟨i, mem_univ i, hi⟩)).elim
    rw [show E j = (fun _ => True) from funext (fun c => propext (hEmpty c))]
    exact FiniteLaw.probability_true μ
  rw [← Finset.prod_subset (Finset.subset_univ (univ.map f)) (fun j _ h => hOff j h),
    Finset.prod_map]
  change (∏ i, μ.probability (E (f i))) = ∏ i, μ.weight (y i)
  simp_rw [hOn]

private theorem FiniteLaw.map_comp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : FiniteLaw A) (f : A → B) (g : B → C) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply FiniteLaw.ext_weight
  intro c
  rw [← FiniteLaw.probability_atom, ← FiniteLaw.probability_atom (μ.map (g ∘ f))]
  simp only [FiniteLaw.probability_map, Function.comp_apply]

def pairSites {I J C : Type*} (f : I × Bool ↪ J) (x : J → C) (i : I) : C × C :=
  (x (f (i, false)), x (f (i, true)))

/-- Pairing disjoint sites into ordered pairs gives a product of the two-site
laws. -/
theorem FiniteLaw.product_pair_sites {I J C : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype C] (μ : FiniteLaw C) (f : I × Bool ↪ J) :
    (FiniteLaw.product (fun _ : J => μ)).map (pairSites f) = FiniteLaw.product (fun _ : I => μ.pair μ) := by
  classical
  let g (x : I × Bool → C) (i : I) : C × C := (x (i, false), x (i, true))
  have hComp : g ∘ (fun x => x ∘ f) = pairSites f := rfl
  rw [← hComp, ← FiniteLaw.map_comp, FiniteLaw.restrict_product_sites]
  apply FiniteLaw.ext_weight
  intro y
  let y' (i : I × Bool) := if i.2 then (y i.1).2 else (y i.1).1
  have hEvent (x : I × Bool → C) : g x = y ↔ x = y' := by
    constructor
    · intro h
      funext a
      obtain ⟨i, b⟩ := a
      cases b
      · exact congrArg Prod.fst (congrFun h i)
      · exact congrArg Prod.snd (congrFun h i)
    · rintro rfl
      funext i
      exact Prod.eta (y i)
  rw [← FiniteLaw.probability_atom _ y, FiniteLaw.probability_map]
  simp_rw [hEvent]
  rw [FiniteLaw.probability_atom]
  change (∏ a : I × Bool, μ.weight (y' a)) = ∏ i : I, μ.weight (y i).1 * μ.weight (y i).2
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => by simp [y', mul_comm])

def orbitLabelLaw (q : ℝ) (h₀ : 0 ≤ q) (h₁ : 3*q ≤ 1) : FiniteLaw (Option (Fin 3)) where
  weight a := if a = none then 1 - 3*q else q
  nonnegative a := by split <;> linarith
  total := by
    rw [Fintype.sum_option]
    simp

def goodPair (i j : Fin 3) (z : Option (Fin 3) × Option (Fin 3)) : Prop := z = (some i, some j)

theorem orbit_pair_tail {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : I × Bool ↪ J) (i j : Fin 3)
    (q : ℝ) (hq : 0 ≤ q) (h₁ : 3*q ≤ 1) :
    (FiniteLaw.product (fun _ : J => orbitLabelLaw q hq h₁)).probability
        (fun x => ((sampledSet (goodPair i j) (pairSites f x)).card : ℝ) ≤ (Fintype.card I : ℝ) * q^2 / 2) ≤
      2 * Real.exp (-((Fintype.card I : ℝ) * q^4 / 16)) := by
  classical
  let μ := orbitLabelLaw q hq h₁
  let n : ℝ := Fintype.card I
  have hP : (μ.pair μ).probability (goodPair i j) = q^2 := by
    unfold goodPair
    rw [FiniteLaw.probability_atom]
    change μ.weight (some i) * μ.weight (some j) = q^2
    simp [μ, orbitLabelLaw, pow_two]
  have hQ : q ≤ 1 := by linarith
  have hSq : q^2 ≤ 1 := by nlinarith
  have hT₁ : 0 ≤ q^2 / 4 := by positivity
  have hT₂ : q^2 / 4 ≤ 1 := by linarith
  have hTail := sampledSet_card_tail (G := I) (μ.pair μ) (goodPair i j) (sq_nonneg q) hSq hP hT₁ hT₂ (n*q^2/2)
  change (FiniteLaw.product (fun _ : J => μ)).probability _ ≤ _
  have hMap := FiniteLaw.probability_map (FiniteLaw.product (fun _ : J => μ)) (pairSites f)
    (fun x => ((sampledSet (goodPair i j) x).card : ℝ) ≤ (Fintype.card I : ℝ)*q^2/2)
  rw [← hMap, FiniteLaw.product_pair_sites]
  refine (FiniteLaw.probability_mono _ (fun x hx => ?_)).trans (hTail.trans_eq ?_)
  · have hn : 0 ≤ n := by positivity
    exact (by linarith : n*q^2/2 ≤ -(((sampledSet (goodPair i j) x).card : ℝ) - n*q^2)).trans
      (neg_le_abs _)
  · congr 2
    dsimp only [n]
    ring

theorem FiniteLaw.probability_exists_le_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ : FiniteLaw Ω) (E : I → Ω → Prop) :
    μ.probability (fun ω => ∃ i, E i ω) ≤ ∑ i, μ.probability (E i) := by
  classical
  unfold FiniteLaw.probability
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∃ i, E i x
  · rw [if_pos hx]
    obtain ⟨i, hi⟩ := hx
    have hOne := Finset.single_le_sum (f := fun j => if E j x then μ.weight x else 0)
      (fun j _ => by split <;> simp [μ.nonnegative x]) (mem_univ i)
    rwa [if_pos hi] at hOne
  · rw [if_neg hx]
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [μ.nonnegative x])

theorem FiniteLaw.exists_outside_two_events {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (E F : Ω → Prop)
    (h : μ.probability E + μ.probability F < 1) : ∃ x, ¬E x ∧ ¬F x := by
  classical
  let event (b : Bool) := if b then E else F
  have hBound := μ.probability_exists_le_sum event
  have hSum : ∑ b, μ.probability (event b) = μ.probability E + μ.probability F := by
    rw [Fintype.sum_bool]
    simp [event,add_comm]
  by_contra! hNo
  have hAll : (fun x => ∃ b, event b x) = fun _ => True := by
    funext x
    apply propext
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    by_cases hx : E x
    · exact ⟨true,by simpa [event] using hx⟩
    · exact ⟨false,by simpa [event] using hNo x hx⟩
  rw [hAll,μ.probability_true,hSum] at hBound
  exact (not_lt.mpr hBound) h

end

end Lax902677Proofs.DenseExact

end
