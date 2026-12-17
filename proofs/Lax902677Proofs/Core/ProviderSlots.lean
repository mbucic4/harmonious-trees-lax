import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic

/-! ## Provider Batches -/

section

/-! Partition occurrences of each digit into batches and choose fresh opposite
provider pairs while respecting the exclusions for each batch. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

variable {R D P : Type*} [DecidableEq R] [DecidableEq D] [DecidableEq P]

private structure Chunks (s : Finset R) (capacity : ℕ) where
  blocks : Finset (Finset R)
  nonempty : ∀ block ∈ blocks, block.Nonempty
  small : ∀ block ∈ blocks, block.card ≤ capacity
  cover : blocks.biUnion id = s
  disjoint : (↑blocks : Set (Finset R)).PairwiseDisjoint id
  count : capacity * blocks.card ≤ s.card + (capacity - 1)

private theorem Chunks.block_subset {s : Finset R} {capacity : ℕ} (chunks : Chunks s capacity)
    {block : Finset R} (h : block ∈ chunks.blocks) : block ⊆ s := by
  intro r hr
  rw [← chunks.cover]
  exact Finset.mem_biUnion.mpr ⟨block, h, hr⟩

private theorem exists_chunks {capacity : ℕ} (hCapacity : 0 < capacity) (s : Finset R) :
    Nonempty (Chunks s capacity) := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hEmpty : s = ∅
    · subst s
      exact ⟨⟨∅, by simp, by simp, by simp, by simp, by simp⟩⟩
    by_cases hSmall : s.card ≤ capacity
    · have hn := Finset.nonempty_iff_ne_empty.mpr hEmpty
      refine ⟨⟨{s}, ?_, ?_, by simp, ?_, ?_⟩⟩
      · simpa using hn
      · simpa using hSmall
      · intro a ha b hb hne
        have he₁ : a = s := Finset.mem_singleton.mp ha
        have he₂ : b = s := Finset.mem_singleton.mp hb
        exact (hne (he₁.trans he₂.symm)).elim
      · simp only [Finset.card_singleton, mul_one]
        have hp := hn.card_pos
        omega
    obtain ⟨first, hFirst, hCount⟩ := Finset.exists_subset_card_eq (show capacity ≤ s.card by omega)
    let rest := s \ first
    have hRestCount : rest.card + capacity = s.card := by
      rw [← hCount]
      exact Finset.card_sdiff_add_card_eq_card hFirst
    have hRest : rest ⊂ s :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h => by rw [h] at hRestCount; omega⟩
    obtain ⟨tail⟩ := ih rest hRest
    have hFirstNE : first.Nonempty := Finset.card_pos.mp (by omega)
    have hAvoid {block : Finset R} (h : block ∈ tail.blocks) : Disjoint first block := by
      apply Finset.disjoint_left.mpr
      intro r hr hBlock
      exact (Finset.mem_sdiff.mp (tail.block_subset h hBlock)).2 hr
    have hFresh : first ∉ tail.blocks := by
      intro h
      obtain ⟨r, hr⟩ := hFirstNE
      exact Finset.disjoint_left.mp (hAvoid h) hr hr
    refine ⟨⟨insert first tail.blocks, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro block hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hFirstNE
      · exact tail.nonempty block hb
    · intro block hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hCount.le
      · exact tail.small block hb
    · rw [Finset.biUnion_insert, tail.cover]
      ext r
      simp only [id_eq, rest, Finset.mem_union, Finset.mem_sdiff]
      have hSub : r ∈ first → r ∈ s := fun hr => hFirst hr
      tauto
    · intro a ha b hb hne
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · exact hAvoid hb
      · exact (hAvoid ha).symm
      · exact tail.disjoint ha hb hne
    · rw [Finset.card_insert_of_notMem hFresh, Nat.mul_succ]
      have ht := tail.count
      omega

structure DigitBatches (requests : Finset R) (digit : R → D) (capacity : ℕ) where
  batches : Finset (Σ _ : D, Finset R)
  nonempty : ∀ batch ∈ batches, batch.2.Nonempty
  small : ∀ batch ∈ batches, batch.2.card ≤ capacity
  labelled : ∀ batch ∈ batches, ∀ r ∈ batch.2, r ∈ requests ∧ digit r = batch.1
  unique : ∀ r ∈ requests, ∃! batch, batch ∈ batches ∧ r ∈ batch.2
  count : capacity * batches.card ≤ requests.card + (requests.image digit).card * (capacity - 1)

/-- Fill batches of one digit separately, losing at most one partially full
batch per digit. Every request is assigned exactly once. -/
theorem exists_digit_batches (requests : Finset R) (digit : R → D) {capacity : ℕ}
    (hCapacity : 0 < capacity) : Nonempty (DigitBatches requests digit capacity) := by
  classical
  let keys := requests.image digit
  let fibre (d : D) := requests.filter (fun r => digit r = d)
  let chunks (d : D) := Classical.choice (exists_chunks hCapacity (fibre d))
  let batches := keys.sigma (fun d => (chunks d).blocks)
  refine ⟨⟨batches, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro block hb
    exact (chunks block.1).nonempty _ (Finset.mem_sigma.mp hb).2
  · intro block hb
    exact (chunks block.1).small _ (Finset.mem_sigma.mp hb).2
  · intro block hb r hr
    exact Finset.mem_filter.mp ((chunks block.1).block_subset (Finset.mem_sigma.mp hb).2 hr)
  · intro r hr
    have hKey : digit r ∈ keys := Finset.mem_image_of_mem _ hr
    have hFibre : r ∈ fibre (digit r) := Finset.mem_filter.mpr ⟨hr, rfl⟩
    rw [← (chunks (digit r)).cover] at hFibre
    obtain ⟨block, hb, hIn⟩ := Finset.mem_biUnion.mp hFibre
    refine ⟨⟨digit r, block⟩, ⟨Finset.mem_sigma.mpr ⟨hKey, hb⟩, hIn⟩, ?_⟩
    rintro ⟨d, other⟩ ⟨hOther, hR⟩
    have hOtherMem := (Finset.mem_sigma.mp hOther).2
    have he : digit r = d := (Finset.mem_filter.mp ((chunks d).block_subset hOtherMem hR)).2
    subst d
    by_contra hn
    have hNe : other ≠ block := fun h => hn (by rw [h])
    exact Finset.disjoint_left.mp ((chunks (digit r)).disjoint hOtherMem hb hNe) hR hIn
  · change capacity * (keys.sigma _).card ≤ requests.card + keys.card * (capacity - 1)
    rw [Finset.card_sigma, Finset.mul_sum]
    calc
      _ ≤ ∑ d ∈ keys, ((fibre d).card + (capacity - 1)) :=
        Finset.sum_le_sum (fun d _ => (chunks d).count)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const_nat (m := capacity - 1) (fun _ _ => rfl)]
        congr 1
        change (∑ d ∈ keys, (requests.filter fun r => digit r = d).card) = requests.card
        rw [Finset.sum_card_fiberwise_eq_card_filter requests keys digit]
        have hEq : requests.filter (fun r => digit r ∈ keys) = requests := by
          ext r
          exact Finset.mem_filter.trans (and_iff_left_of_imp fun hr => Finset.mem_image_of_mem _ hr)
        rw [hEq]

/-- Select two unused provider pairs for each batch. All pairs chosen for a
batch avoid its forbidden set and all pairs chosen for other batches. -/
theorem exists_two_providers_per_batch (batches : Finset R) (providers : Finset P)
    (blocked : R → Finset P) {bound : ℕ} (hBlocked : ∀ a ∈ batches, (blocked a).card ≤ bound)
    (hBudget : 2 * batches.card + bound ≤ providers.card) :
    ∃ allocation : R → Finset P,
      (∀ a ∈ batches, allocation a ⊆ providers \ blocked a ∧ (allocation a).card = 2) ∧
      (↑batches : Set R).PairwiseDisjoint allocation := by
  induction batches using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert a batches hFresh ih =>
    have hOldBudget : 2 * batches.card + bound ≤ providers.card := by
      rw [Finset.card_insert_of_notMem hFresh] at hBudget
      omega
    obtain ⟨prior, hPrior, hDisjoint⟩ := ih
      (fun b hb => hBlocked b (Finset.mem_insert_of_mem hb)) hOldBudget
    let used := batches.biUnion prior
    let unavailable := used ∪ blocked a
    have hUsed : used.card ≤ 2 * batches.card := calc
      _ ≤ ∑ b ∈ batches, (prior b).card := Finset.card_biUnion_le
      _ = _ := by
        rw [Finset.sum_const_nat (fun b hb => (hPrior b hb).2), mul_comm]
    have hUnavailable : unavailable.card ≤ 2 * batches.card + bound :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add hUsed (hBlocked _ (Finset.mem_insert_self _ _)))
    have hEnough : 2 ≤ (providers \ unavailable).card := by
      have h := Finset.card_le_card_sdiff_add_card (s := providers) (t := unavailable)
      rw [Finset.card_insert_of_notMem hFresh] at hBudget
      omega
    obtain ⟨chosen, hChosen, hCard⟩ := Finset.exists_subset_card_eq hEnough
    let result := Function.update prior a chosen
    refine ⟨result, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with he | hb
      · rw [show result b = chosen by simp [result, he]]
        exact ⟨fun x hx => by
          obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp (hChosen hx)
          exact Finset.mem_sdiff.mpr ⟨hp, fun hc => hn (Finset.mem_union_right _ (he ▸ hc))⟩, hCard⟩
      · simpa only [result, Function.update_of_ne (show b ≠ a from fun h => hFresh (h ▸ hb))] using hPrior b hb
    · have hNew (b : R) (hb : b ∈ batches) : Disjoint chosen (prior b) := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        have hn := (Finset.mem_sdiff.mp (hChosen hx)).2
        exact hn (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨b, hb, hy⟩))
      intro b hb c hc hne
      change b ∈ insert a batches at hb
      change c ∈ insert a batches at hc
      change Disjoint (result b) (result c)
      rcases Finset.mem_insert.mp hb with eb | hb <;> rcases Finset.mem_insert.mp hc with ec | hc
      · exact (hne (eb.trans ec.symm)).elim
      · rw [show result b = chosen by simp [result, eb]]
        have hca : c ≠ a := fun h => hFresh (h ▸ hc)
        simpa only [result, Function.update_of_ne hca] using hNew c hc
      · rw [show result c = chosen by simp [result, ec]]
        have hba : b ≠ a := fun h => hFresh (h ▸ hb)
        simpa only [result, Function.update_of_ne hba] using (hNew b hb).symm
      · have hba : b ≠ a := fun h => hFresh (h ▸ hb)
        have hca : c ≠ a := fun h => hFresh (h ▸ hc)
        simpa only [result, Function.update_of_ne hba, Function.update_of_ne hca] using hDisjoint hb hc hne

/-- The unused provider pairs split into two-pair batches when the original
provider set has even size. These batches can be assigned the dummy digit. -/
theorem pair_unused_providers (batches : Finset R) (providers : Finset P) (allocation : R → Finset P)
    (hEven : providers.card % 2 = 0)
    (hAssigned : ∀ b ∈ batches, allocation b ⊆ providers ∧ (allocation b).card = 2)
    (hDisjoint : (↑batches : Set R).PairwiseDisjoint allocation) :
    ∃ unusedBatches : Finset (Finset P), (∀ b ∈ unusedBatches, b.card = 2) ∧
      (↑unusedBatches : Set (Finset P)).PairwiseDisjoint id ∧
      unusedBatches.biUnion id = providers \ batches.biUnion allocation := by
  let used := batches.biUnion allocation
  let unused := providers \ used
  have hUsed : used ⊆ providers := by
    intro p hp
    obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp hp
    exact (hAssigned b hb).1 h
  have hTwo : used.card = 2 * batches.card := by
    rw [show used = batches.biUnion allocation from rfl, Finset.card_biUnion hDisjoint]
    rw [Finset.sum_const_nat (fun b hb => (hAssigned b hb).2), Nat.mul_comm]
  have hSize : unused.card + used.card = providers.card := Finset.card_sdiff_add_card_eq_card hUsed
  have hUnused : unused.card % 2 = 0 := by omega
  obtain ⟨chunk⟩ := exists_chunks (show 0 < 2 by decide) unused
  have hMax : 2 * chunk.blocks.card ≤ unused.card := by
    have hCount := chunk.count
    omega
  have hTotal : ∑ b ∈ chunk.blocks, b.card = unused.card := by
    exact (Finset.card_biUnion chunk.disjoint).symm.trans (congrArg Finset.card chunk.cover)
  refine ⟨chunk.blocks, ?_, chunk.disjoint, chunk.cover⟩
  intro b hb
  have hSmall := chunk.small b hb
  by_contra hne
  have hSome := (chunk.nonempty b hb).card_pos
  have hOne : b.card = 1 := by omega
  have hRest : ∑ a ∈ chunk.blocks.erase b, a.card ≤ 2 * (chunk.blocks.erase b).card := calc
    _ ≤ ∑ _a ∈ chunk.blocks.erase b, 2 := Finset.sum_le_sum (fun a ha => chunk.small a (Finset.mem_of_mem_erase ha))
    _ = _ := by simp [Nat.mul_comm]
  have hCount := Finset.card_erase_add_one hb
  have hTotal' : (∑ a ∈ chunk.blocks.erase b, a.card) + 1 = unused.card := by
    rw [← hOne, Finset.sum_erase_add _ _ hb, hTotal]
  omega

omit [DecidableEq R] in
/-- A request has at most two relevant starting children. If each child
rules out at most `limit` provider pairs, each batch rules out at most twice
its capacity times that limit. -/
theorem batch_exclusions_count {V : Type*} [DecidableEq V] (batch : Finset R)
    (starts : R → Finset V) (exclude : V → Finset P) {capacity limit : ℕ}
    (hBatch : batch.card ≤ capacity) (hStarts : ∀ r ∈ batch, (starts r).card ≤ 2)
    (hExclude : ∀ r ∈ batch, ∀ x ∈ starts r, (exclude x).card ≤ limit) :
    (batch.biUnion (fun r => (starts r).biUnion exclude)).card ≤ 2 * capacity * limit := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ batch, 2 * limit := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _x ∈ starts r, limit := Finset.sum_le_sum (hExclude r hr)
        _ ≤ _ := by
          rw [Finset.sum_const_nat (m := limit) (fun _ _ => rfl)]
          exact Nat.mul_le_mul_right _ (hStarts r hr)
    _ ≤ _ := by
      rw [Finset.sum_const_nat (m := 2 * limit) (fun _ _ => rfl)]
      calc
        _ ≤ capacity * (2 * limit) := Nat.mul_le_mul_right _ hBatch
        _ = _ := by ring

end Lax902677Proofs.Compact

end

/-! ## Provider Budget -/

section

/-! The concrete two digits and provider counts in the compact reservoir. -/

namespace Lax902677Proofs.Compact

def positiveDigit (Q M d : ℕ) : ℤ := (4 * Q + M * (d / M) : ℕ)

def negativeDigit (Q M d : ℕ) : ℤ := (d : ℤ) - positiveDigit Q M d

theorem negativeDigit_eq (Q M d : ℕ) : negativeDigit Q M d = (d % M : ℕ) - (4 * Q : ℕ) := by
  have h := Int.mul_ediv_add_emod (d : ℤ) (M : ℤ)
  unfold negativeDigit positiveDigit
  push_cast
  omega

theorem digit_bounds {Q M d : ℕ} (hM : 0 < M) (hMQ : M ≤ Q) (hd : d ≤ 2 * Q) :
    4 * (Q : ℤ) ≤ positiveDigit Q M d ∧ positiveDigit Q M d ≤ 6 * (Q : ℤ) ∧
    -(4 * (Q : ℤ)) ≤ negativeDigit Q M d ∧ negativeDigit Q M d < -(3 * (Q : ℤ)) := by
  have hDiv := Nat.div_add_mod d M
  have hRem := Nat.mod_lt d hM
  have hPos : 4 * Q ≤ 4 * Q + M * (d / M) := by omega
  have hPosU : 4 * Q + M * (d / M) ≤ 6 * Q := by omega
  have hRemZ : ((d % M : ℕ) : ℤ) < M := by exact_mod_cast hRem
  have hMQZ : (M : ℤ) ≤ Q := by exact_mod_cast hMQ
  rw [negativeDigit_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold positiveDigit
    exact_mod_cast hPos
  · unfold positiveDigit
    exact_mod_cast hPosU
  · push_cast
    omega
  · push_cast
    omega

def digitSet (Q M maxShift : ℕ) : Finset ℤ :=
  ((Finset.range (maxShift / M + 1)).image (fun i : ℕ => ((4 * Q + M * i : ℕ) : ℤ))) ∪
    ((Finset.range M).image (fun i : ℕ => (i : ℤ) - (4 * Q : ℕ)))

theorem digitSet_card (Q M maxShift : ℕ) : (digitSet Q M maxShift).card ≤ maxShift / M + 1 + M := by
  unfold digitSet
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact Finset.card_image_le.trans_eq (Finset.card_range _)
  · exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem digitSet_mem {Q M d maxShift : ℕ} (hM : 0 < M) (hd : d ≤ maxShift) :
    positiveDigit Q M d ∈ digitSet Q M maxShift ∧ negativeDigit Q M d ∈ digitSet Q M maxShift := by
  refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d / M, ?_, rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d % M, Finset.mem_range.mpr (Nat.mod_lt _ hM), ?_⟩)⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hd))
  · exact (negativeDigit_eq Q M d).symm

def batchCapacity (B : ℕ) : ℕ := (B + 2) / 3

theorem batchCapacity_bounds {B : ℕ} (hB : 100 ≤ B) :
    B ≤ 3 * batchCapacity B ∧ 32 * batchCapacity B ≤ 11 * B ∧ batchCapacity B + 2 ≤ B := by
  unfold batchCapacity
  omega

private theorem exclusions_le {B m : ℕ} (hB : 100 ≤ B) :
    2 * batchCapacity B * (2 + 16 * m / B) ≤ 4 * batchCapacity B + 11 * m := by
  have hCap := (batchCapacity_bounds hB).2.1
  have hDiv : 16 * m / B * B ≤ 16 * m := Nat.div_mul_le_self _ _
  have hProd : (2 * batchCapacity B * (16 * m / B)) * B ≤ (11 * m) * B := calc
    _ = (2 * batchCapacity B) * (16 * m / B * B) := by ring
    _ ≤ (2 * batchCapacity B) * (16 * m) := Nat.mul_le_mul_left _ hDiv
    _ = (32 * batchCapacity B) * m := by ring
    _ ≤ (11 * B) * m := Nat.mul_le_mul_right _ hCap
    _ = _ := by ring
  have hFinal := Nat.le_of_mul_le_mul_right hProd (by omega : 0 < B)
  calc
    _ = 4 * batchCapacity B + 2 * batchCapacity B * (16 * m / B) := by ring
    _ ≤ _ := Nat.add_le_add_left hFinal _

private theorem per_batch_pairs {B I k digits batches : ℕ} (hB : 100 ≤ B)
    (hCount : batchCapacity B * batches ≤ 2 * (I + k) + digits * (batchCapacity B - 1)) :
    2 * batches ≤ 12 * (I / B) + 12 + 12 * k + 2 * digits := by
  have hCapacity := (batchCapacity_bounds hB).1
  have hSub : batchCapacity B * (batches - digits) ≤ 2 * (I + k) := by
    rw [Nat.mul_sub_left_distrib]
    have hTerm := Nat.mul_le_mul_left digits (Nat.sub_le (batchCapacity B) 1)
    rw [Nat.mul_comm digits (batchCapacity B)] at hTerm
    omega
  have hI : I ≤ B * (I / B + 1) := by
    have hDiv := Nat.div_add_mod I B
    have hRem := Nat.mod_lt I (by omega : 0 < B)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hK : k ≤ B * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ B by omega)
  have hMul : B * (2 * (batches - digits)) ≤ B * (12 * (I / B) + 12 + 12 * k) := calc
    _ ≤ (3 * batchCapacity B) * (2 * (batches - digits)) := Nat.mul_le_mul_right _ hCapacity
    _ = 6 * (batchCapacity B * (batches - digits)) := by ring
    _ ≤ 6 * (2 * (I + k)) := Nat.mul_le_mul_left _ hSub
    _ = 12 * (I + k) := by ring
    _ ≤ 12 * (B * (I / B + 1) + B * k) := Nat.mul_le_mul_left _ (Nat.add_le_add hI hK)
    _ = _ := by ring
  have hDifference := Nat.le_of_mul_le_mul_left hMul (show 0 < B by omega)
  omega

/-- The compact greedy budget. The slack comes from the sublinear number
of digit values and the fixed parameters. -/
theorem compact_provider_budget {B I k digits batches : ℕ} (hB : 100 ≤ B)
    (hCount : batchCapacity B * batches ≤ 2 * (I + k) + digits * (batchCapacity B - 1))
    (hMargin : 12 + 12 * k + 2 * digits + 4 * batchCapacity B ≤ I / B) :
    2 * batches + 2 * batchCapacity B * (2 + 16 * (I / B) / B) ≤ 24 * (I / B) := by
  have hBatches := per_batch_pairs hB hCount
  have hExclude := exclusions_le (m := I / B) hB
  omega

end Lax902677Proofs.Compact

end

/-! ## Provider Allocation -/

section

/-! The concrete greedy assignment of two opposite provider pairs per
two-digit batch, with enough reserved leaf copies for each pair. -/

namespace Lax902677Proofs.Compact

variable {R V P : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]

def digitOccurrence (Q M : ℕ) (shift : R → ℕ) (occurrence : R × Bool) : ℤ :=
  if occurrence.2 then positiveDigit Q M (shift occurrence.1) else negativeDigit Q M (shift occurrence.1)

def occurrences (requests : Finset R) : Finset (R × Bool) := requests ×ˢ Finset.univ

def batchBlockedPairs (starts : R → Finset V) (exclude : V → Finset P)
    (batch : Σ _ : ℤ, Finset (R × Bool)) : Finset P :=
  batch.2.biUnion (fun r => (starts r.1).biUnion exclude)

structure ProviderAllocation (requests : Finset R) (shift : R → ℕ) (B Q M : ℕ)
    (providers : Finset P) (starts : R → Finset V) (exclude : V → Finset P) where
  plan : DigitBatches (occurrences requests) (digitOccurrence Q M shift) (batchCapacity B)
  pairs : (Σ _ : ℤ, Finset (R × Bool)) → Finset P
  pairSpec : ∀ batch ∈ plan.batches, pairs batch ⊆ providers \ batchBlockedPairs starts exclude batch ∧
    (pairs batch).card = 2
  disjoint : (↑plan.batches : Set (Σ _ : ℤ, Finset (R × Bool))).PairwiseDisjoint pairs
  leaves_enough : ∀ batch ∈ plan.batches, batch.2.card + 2 ≤ B

omit [DecidableEq R] [DecidableEq V] in
/-- Each request uses both its digits. The total number of batches and the
local provider exclusions fit into the available `24m` opposite pairs. -/
theorem exists_provider_allocation (requests : Finset R) (shift : R → ℕ)
    (providers : Finset P) (starts : R → Finset V) (exclude : V → Finset P) {B I k Q M : ℕ}
    (hB : 100 ≤ B) (hM : 0 < M) (hRequestCount : requests.card ≤ I + k)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q)
    (hProviderCount : 24 * (I / B) ≤ providers.card)
    (hStarts : ∀ r ∈ requests, (starts r).card ≤ 2)
    (hExclude : ∀ r ∈ requests, ∀ x ∈ starts r, (exclude x).card ≤ 2 + 16 * (I / B) / B)
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (ProviderAllocation requests shift B Q M providers starts exclude) := by
  classical
  let key := digitOccurrence Q M shift
  let R₀ := occurrences requests
  let blocked := batchBlockedPairs starts exclude
  have hCapPos : 0 < batchCapacity B := by
    have h := (batchCapacity_bounds hB).1
    omega
  obtain ⟨plan⟩ := exists_digit_batches R₀ key hCapPos
  have hDigits : (R₀.image key).card ≤ 2 * Q / M + 1 + M := by
    apply LE.le.trans ?_ (digitSet_card Q M (2 * Q))
    apply Finset.card_le_card
    rintro d hd
    obtain ⟨⟨r, side⟩, hr, rfl⟩ := Finset.mem_image.mp hd
    have hr' := (Finset.mem_product.mp hr).1
    have hs := digitSet_mem (Q := Q) hM (hShift r hr')
    cases side
    · exact hs.2
    · exact hs.1
  have hOccurrences : R₀.card ≤ 2 * (I + k) := by
    simpa [R₀, occurrences, Finset.card_product, Nat.mul_comm] using Nat.mul_le_mul_left 2 hRequestCount
  have hCount : batchCapacity B * plan.batches.card ≤
      2 * (I + k) + (2 * Q / M + 1 + M) * (batchCapacity B - 1) :=
    plan.count.trans (Nat.add_le_add hOccurrences (Nat.mul_le_mul_right _ hDigits))
  have hBudget := (compact_provider_budget hB hCount hMargin).trans hProviderCount
  have hBlocked (batch : Σ _ : ℤ, Finset (R × Bool)) (hb : batch ∈ plan.batches) :
      (blocked batch).card ≤ 2 * batchCapacity B * (2 + 16 * (I / B) / B) := by
    have hOrig (r : R × Bool) (hr : r ∈ batch.2) : r.1 ∈ requests :=
      (Finset.mem_product.mp (plan.labelled batch hb r hr).1).1
    exact batch_exclusions_count batch.2 (fun r => starts r.1) exclude (plan.small batch hb)
      (fun r hr => hStarts r.1 (hOrig r hr)) (fun r hr => hExclude r.1 (hOrig r hr))
  obtain ⟨pairs, hPairs, hDisjoint⟩ := exists_two_providers_per_batch plan.batches providers blocked hBlocked hBudget
  refine ⟨⟨plan, pairs, hPairs, hDisjoint, fun b hb => ?_⟩⟩
  exact (Nat.add_le_add_right (plan.small b hb) 2).trans (batchCapacity_bounds hB).2.2

end Lax902677Proofs.Compact

end

/-! ## Provider Slots -/

section

/-! Each used digit batch receives exactly its two allocated pairs. The
remaining pairs fill empty batches without changing the active allocation. -/

namespace Lax902677Proofs.Compact

variable {R V P : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providers : Finset P} {starts : R → Finset V} {exclude : V → Finset P}

namespace ProviderAllocation

variable (allocation : ProviderAllocation requests shift B Q M providers starts exclude)

abbrev Batch (m : ℕ) := allocation.plan.batches ⊕ Fin (m - allocation.plan.batches.card)

def batchDigit {m : ℕ} : allocation.Batch m → ℤ
  | .inl b => b.val.1
  | .inr _ => 4 * (Q : ℤ)

structure CompleteSlots (m : ℕ) where
  pairAt : (allocation.Batch m × Bool) ≃ providers
  assigned : ∀ (batch : allocation.plan.batches) side,
    (pairAt (.inl batch, side)).val ∈ allocation.pairs batch.val

noncomputable def batchFor {m : ℕ} (r : requests) (side : Bool) : allocation.Batch m :=
  let h : (r.val, side) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique (r.val, side) h).exists
  .inl ⟨witness.choose, witness.choose_spec.1⟩

theorem batchFor_eq_digit {m : ℕ} (r : requests) (side : Bool) :
    allocation.batchDigit (allocation.batchFor (m := m) r side) = digitOccurrence Q M shift (r.val, side) := by
  let h : (r.val, side) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique (r.val, side) h).exists
  exact (allocation.plan.labelled witness.choose witness.choose_spec.1 _ witness.choose_spec.2).2.symm

theorem batchFor_eq_iff {m : ℕ} (r : requests) (side : Bool) (batch : allocation.plan.batches) :
    allocation.batchFor (m := m) r side = Sum.inl batch ↔ (r.val, side) ∈ batch.val.2 := by
  let h : (r.val, side) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique (r.val, side) h).exists
  let chosen : allocation.plan.batches := ⟨witness.choose, witness.choose_spec.1⟩
  change Sum.inl chosen = Sum.inl batch ↔ (r.val, side) ∈ batch.val.2
  constructor
  · intro he
    rw [← Sum.inl.inj he]
    exact witness.choose_spec.2
  · intro hb
    have he := (allocation.plan.unique (r.val, side) h).unique
      ⟨chosen.property, witness.choose_spec.2⟩ ⟨batch.property, hb⟩
    exact congrArg Sum.inl (Subtype.ext he)

theorem batchFor_load {m : ℕ} (batch : allocation.Batch m) (hB : 100 ≤ B) :
    ((Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor p.1 p.2 = batch)).card + 2 ≤ B := by
  classical
  cases batch with
  | inl b =>
    change ((Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor (m := m) p.1 p.2 = Sum.inl b)).card + 2 ≤ B
    have hCard : ((Finset.univ : Finset (requests × Bool)).filter
        (fun p => allocation.batchFor (m := m) p.1 p.2 = Sum.inl b)).card ≤ b.val.2.card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2))
      · intro p hp
        exact (allocation.batchFor_eq_iff (m := m) p.1 p.2 b).mp (Finset.mem_filter.mp hp).2
      · intro p hp q hq he
        exact Prod.ext (Subtype.ext (congrArg (fun z : R × Bool => z.1) he)) (congrArg (fun z : R × Bool => z.2) he)
    exact (Nat.add_le_add_right hCard 2).trans (allocation.leaves_enough b.val b.property)
  | inr b =>
    have hNone : ∀ p : requests × Bool, allocation.batchFor p.1 p.2 ≠ (Sum.inr b : allocation.Batch m) := by
      intro p h
      simp [batchFor] at h
    simp [hNone] <;> omega

theorem batchFor_return_load {m : ℕ} (batch : allocation.Batch m) (side : Bool) (hB : 100 ≤ B) :
    ((Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor p.1 side = batch)).card ≤ 2 * B := by
  classical
  let requestsAt := (Finset.univ : Finset requests).filter (fun r => allocation.batchFor r side = batch)
  let occurrencesAt := (Finset.univ : Finset (requests × Bool)).filter (fun p => allocation.batchFor p.1 p.2 = batch)
  have hSub : requestsAt.card ≤ occurrencesAt.card := by
    apply Finset.card_le_card_of_injOn (fun r => (r, side))
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro r hr s hs h
      exact congrArg Prod.fst h
  have hCap : occurrencesAt.card + 2 ≤ B := allocation.batchFor_load batch hB
  have hSet : (Finset.univ : Finset (requests × Bool)).filter
      (fun p => allocation.batchFor p.1 side = batch) = requestsAt ×ˢ (Finset.univ : Finset Bool) := by
    ext p
    simp [requestsAt]
  rw [hSet, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  omega

theorem CompleteSlots.avoids_start {m : ℕ} (slots : allocation.CompleteSlots m) (r : requests)
    (digitSide pairSide : Bool) {x : V} (hx : x ∈ starts r.val) :
    (slots.pairAt (allocation.batchFor r digitSide, pairSide)).val ∉ exclude x := by
  intro hc
  let h : (r.val, digitSide) ∈ occurrences requests := Finset.mem_product.mpr ⟨r.property, Finset.mem_univ _⟩
  let witness := (allocation.plan.unique _ h).exists
  let batch : allocation.plan.batches := ⟨witness.choose, witness.choose_spec.1⟩
  have hPair := slots.assigned batch pairSide
  have hAllowed := (allocation.pairSpec batch.val batch.property).1 hPair
  have hBlocked : (slots.pairAt (.inl batch, pairSide)).val ∈ batchBlockedPairs starts exclude batch.val :=
    Finset.mem_biUnion.mpr ⟨(r.val, digitSide), witness.choose_spec.2, Finset.mem_biUnion.mpr ⟨x, hx, hc⟩⟩
  exact (Finset.mem_sdiff.mp hAllowed).2 hBlocked

theorem CompleteSlots.batch_ne_of_excluded {m : ℕ} (slots : allocation.CompleteSlots m)
    (r : requests) (side : Bool) {x : V} (hx : x ∈ starts r.val) (p : providers)
    (hp : p.val ∈ exclude x) : (slots.pairAt.symm p).1 ≠ allocation.batchFor r side := by
  intro he
  have h := CompleteSlots.avoids_start allocation slots r side (slots.pairAt.symm p).2 hx
  have hPair : (allocation.batchFor r side, (slots.pairAt.symm p).2) = slots.pairAt.symm p :=
    Prod.ext he.symm rfl
  rw [hPair, Equiv.apply_symm_apply] at h
  exact h hp

theorem exists_complete_slots {m : ℕ} (hm : 0 < m) (hCount : providers.card = 2 * m) :
    Nonempty (allocation.CompleteSlots m) := by
  classical
  let pick (batch : allocation.plan.batches) : Bool ≃ allocation.pairs batch.val :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, (allocation.pairSpec batch.val batch.property).2])
  let used : allocation.plan.batches × Bool → providers := fun (batch, side) =>
    ⟨(pick batch side).val, (Finset.mem_sdiff.mp ((allocation.pairSpec batch.val batch.property).1
      (pick batch side).property)).1⟩
  have hUsed : Function.Injective used := by
    rintro ⟨b, s⟩ ⟨c, t⟩ h
    have hEq : (pick b s).val = (pick c t).val := congrArg Subtype.val h
    by_cases hbc : b = c
    · subst c
      have hst := (pick b).injective (Subtype.ext hEq)
      rw [hst]
    · have hDisj := allocation.disjoint b.property c.property (fun h => hbc (Subtype.ext h))
      change Disjoint (allocation.pairs b.val) (allocation.pairs c.val) at hDisj
      rw [Finset.disjoint_left] at hDisj
      exact (hDisj (pick b s).property (hEq.symm ▸ (pick c t).property)).elim
  have hLive := Fintype.card_le_of_injective used hUsed
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, hCount] at hLive
  have hCard : Fintype.card (allocation.Batch m × Bool) = providers.card := by
    simp only [Batch, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_bool, hCount]
    omega
  have hNonempty : providers.Nonempty := Finset.card_pos.mp (by omega)
  let fallback := hNonempty.choose
  let incl : allocation.plan.batches × Bool → allocation.Batch m × Bool := fun p => (.inl p.1, p.2)
  let f : allocation.Batch m × Bool → P := fun (b, side) => b.elim (fun live => (used (live, side)).val) (fun _ => fallback)
  have hMaps : (Set.range incl).MapsTo f providers := by
    rintro _ ⟨⟨b, s⟩, rfl⟩
    exact (used (b, s)).property
  have hInj : Set.InjOn f (Set.range incl) := by
    rintro _ ⟨⟨b, s⟩, rfl⟩ _ ⟨⟨c, t⟩, rfl⟩ he
    exact congrArg incl (hUsed (Subtype.ext he))
  obtain ⟨equiv, hExtend⟩ := hMaps.exists_equiv_extend_of_card_eq hCard hInj
  refine ⟨⟨equiv, fun b s => ?_⟩⟩
  rw [hExtend (.inl b, s) ⟨(b, s), rfl⟩]
  exact (pick b s).property

theorem batchDigit_bounds {m : ℕ} (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (batch : allocation.Batch m) :
    3 * (Q : ℤ) ≤ |allocation.batchDigit batch| ∧ |allocation.batchDigit batch| ≤ 6 * (Q : ℤ) := by
  have hQ : 0 < (Q : ℤ) := by omega
  cases batch with
  | inr b =>
    simp only [batchDigit, abs_of_nonneg (show 0 ≤ 4 * (Q : ℤ) from by omega)]
    omega
  | inl b =>
    obtain ⟨⟨r, side⟩, he⟩ := allocation.plan.nonempty b.val b.property
    obtain ⟨hOccurrence, hDigit⟩ := allocation.plan.labelled b.val b.property _ he
    have hRequest := (Finset.mem_product.mp hOccurrence).1
    obtain ⟨hPos, hPosUpper, hNeg, hNegUpper⟩ := digit_bounds hM hMQ (hShift r hRequest)
    change 3 * (Q : ℤ) ≤ |b.val.1| ∧ |b.val.1| ≤ 6 * (Q : ℤ)
    rw [← hDigit]
    cases side
    · simp only [digitOccurrence, Bool.false_eq_true, ite_false]
      rw [abs_of_neg (by omega : negativeDigit Q M (shift r) < 0)]
      omega
    · simp only [digitOccurrence, ite_true]
      rw [abs_of_nonneg (by omega : 0 ≤ positiveDigit Q M (shift r))]
      omega

theorem batchDigit_interval {m : ℕ} (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (batch : allocation.Batch m) :
    allocation.batchDigit batch ∈ Set.Icc (-4 * (Q : ℤ)) (6 * (Q : ℤ)) := by
  have hQ : 0 < (Q : ℤ) := by omega
  cases batch with
  | inr _ => exact ⟨by change -4 * (Q : ℤ) ≤ 4 * Q; omega,
      by change 4 * (Q : ℤ) ≤ 6 * Q; omega⟩
  | inl b =>
    obtain ⟨⟨r, side⟩, h⟩ := allocation.plan.nonempty b.val b.property
    obtain ⟨hReq, hDigit⟩ := allocation.plan.labelled b.val b.property _ h
    obtain ⟨hPL, hPU, hNL, hNU⟩ := digit_bounds hM hMQ (hShift r (Finset.mem_product.mp hReq).1)
    change b.val.1 ∈ Set.Icc _ _
    rw [← hDigit]
    cases side
    · exact ⟨hNL, by change negativeDigit Q M (shift r) ≤ 6 * (Q : ℤ); omega⟩
    · exact ⟨by change -4 * (Q : ℤ) ≤ positiveDigit Q M (shift r); omega, hPU⟩

end ProviderAllocation

end Lax902677Proofs.Compact

end
