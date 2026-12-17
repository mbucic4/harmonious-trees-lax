import Lax902677Proofs.OppositeCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sort

/-! ## Consecutive Pairs -/

section

/-! Consecutive opposite pairs have only one pair crossing any rank cut. -/

namespace Lax902677Proofs.Compact

open _root_.Lax902677Proofs.Opposite

structure ConsecutivePairs (ranks : Finset ℕ) (last : ℕ) where
  pairs : Finset (ℕ × ℕ)
  ascending : ∀ p ∈ pairs, p.1 < p.2
  first_mem : ∀ p ∈ pairs, p.1 ∈ ranks
  second_mem : ∀ p ∈ pairs, p.2 ∈ ranks ∨ p.2 = last + 1
  separated : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q → p.2 < q.1 ∨ q.2 < p.1
  cover : ∀ r ∈ ranks, ∃! p, p ∈ pairs ∧ (p.1 = r ∨ p.2 = r)
  count : pairs.card = (ranks.card + 1) / 2
  no_tail_when_even : ranks.card % 2 = 0 → ∀ p ∈ pairs, p.2 ∈ ranks

theorem ConsecutivePairs.at_most_one_crossing {ranks : Finset ℕ} {last : ℕ}
    (plan : ConsecutivePairs ranks last) (cut : ℕ) : (crossingAt plan.pairs cut).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra h
  obtain ⟨hp', hpStart, hpEnd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq', hqStart, hqEnd⟩ := Finset.mem_filter.mp hq
  have hpq := plan.separated p hp' q hq' h
  omega

/-- Pair consecutive ranks within any chosen class, using the final sentinel
only when the class has odd size. -/
theorem exists_consecutive_pairs (ranks : Finset ℕ) (last : ℕ) (hLast : ∀ r ∈ ranks, r ≤ last) :
    Nonempty (ConsecutivePairs ranks last) := by
  let count := ranks.card
  let m := (count + 1) / 2
  let order := ranks.orderEmbOfFin (k := count) rfl
  have hEven (i : Fin m) : 2 * i.val < count := by
    have hi := i.isLt
    unfold m at hi
    omega
  let pair (i : Fin m) : ℕ × ℕ :=
    (order ⟨2 * i.val, hEven i⟩,
      if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1)
  let pairs := Finset.univ.image pair
  have hFirst (i : Fin m) : (pair i).1 ∈ ranks := ranks.orderEmbOfFin_mem rfl _
  have hSecond (i : Fin m) : (pair i).2 ∈ ranks ∨ (pair i).2 = last + 1 := by
    change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) ∈ ranks ∨ _
    by_cases h : 2 * i.val + 1 < count
    · exact Or.inl (by simpa only [dif_pos h] using ranks.orderEmbOfFin_mem rfl (⟨2 * i.val + 1, h⟩ : Fin count))
    · exact Or.inr (by simp [pair, h])
  have hAscending (i : Fin m) : (pair i).1 < (pair i).2 := by
    change order ⟨2 * i.val, hEven i⟩ < (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1)
    by_cases h : 2 * i.val + 1 < count
    · rw [dif_pos h]
      exact order.strictMono (show (⟨2 * i.val, hEven i⟩ : Fin count) < ⟨2 * i.val + 1, h⟩ by
        exact Nat.lt_succ_self _)
    · rw [dif_neg h]
      exact Nat.lt_succ_of_le (hLast _ (hFirst i))
  have hSep (i j : Fin m) (hij : i < j) : (pair i).2 < (pair j).1 := by
    have hIJ : i.val < j.val := hij
    have h := hEven j
    have hOdd : 2 * i.val + 1 < count := by omega
    change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) < order ⟨2 * j.val, hEven j⟩
    rw [dif_pos hOdd]
    exact order.strictMono (show (⟨2 * i.val + 1, hOdd⟩ : Fin count) < ⟨2 * j.val, hEven j⟩ from
      show 2 * i.val + 1 < 2 * j.val by omega)
  have hPairInj : Function.Injective pair := by
    intro i j he
    have h := order.injective (congrArg Prod.fst he)
    have hh := congrArg Fin.val h
    exact Fin.ext (by dsimp at hh; omega)
  refine ⟨⟨pairs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hAscending i
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hFirst i
  · rintro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hSecond i
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inl (hSep i j h)
    · exact (hpq rfl).elim
    · exact Or.inr (hSep j i h)
  · intro r hr
    have hRange : r ∈ Set.range order := (ranks.range_orderEmbOfFin rfl).symm ▸ hr
    obtain ⟨j, rfl⟩ := hRange
    let i : Fin m := ⟨j.val / 2, by have h := j.isLt; unfold m; omega⟩
    have hOwn : (pair i).1 = order j ∨ (pair i).2 = order j := by
      have hj := j.isLt
      by_cases he : 2 * (j.val / 2) = j.val
      · left
        exact congrArg order (Fin.ext he)
      · have hJ : 2 * i.val + 1 = j.val := by dsimp [i]; omega
        have hOdd : 2 * i.val + 1 < count := hJ ▸ hj
        right
        change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) = order j
        rw [dif_pos hOdd]
        exact congrArg order (Fin.ext hJ)
    refine ⟨pair i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hOwn⟩, ?_⟩
    intro q hq
    obtain ⟨qMem, hQOwn⟩ := hq
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp qMem
    have hJPair : (pair i).1 ≤ order j ∧ order j ≤ (pair i).2 := by
      have hStrict := hAscending i
      omega
    have hKPair : (pair k).1 ≤ order j ∧ order j ≤ (pair k).2 := by
      have hStrict := hAscending k
      omega
    rcases lt_trichotomy i k with h | rfl | h
    · exact False.elim ((Nat.not_lt_of_ge (hKPair.1.trans hJPair.2)) (hSep i k h))
    · rfl
    · exact False.elim ((Nat.not_lt_of_ge (hJPair.1.trans hKPair.2)) (hSep k i h))
  · rw [Finset.card_image_of_injective _ hPairInj, Finset.card_univ, Fintype.card_fin]
  · intro h p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have hi := i.isLt
    unfold m at hi
    have hOdd : 2 * i.val + 1 < count := by
      change count % 2 = 0 at h
      omega
    change (if h : 2 * i.val + 1 < count then order ⟨2 * i.val + 1, h⟩ else last + 1) ∈ ranks
    rw [dif_pos hOdd]
    exact ranks.orderEmbOfFin_mem rfl _

end Lax902677Proofs.Compact

end

/-! ## Rank Groups -/

section

/-! Combine the consecutive classes and exceptional singletons into the
rank groups used for the displacement bound. -/

namespace Lax902677Proofs.Compact

open _root_.Lax902677Proofs.Opposite
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

structure GroupedRankPairs (classes : Index → Finset ℕ) (exceptions : Finset ℕ) (L : ℕ) where
  classPairs : ∀ i, ConsecutivePairs (classes i) L
  pairs : Finset (ℕ × ℕ)
  source : ∀ p, p ∈ pairs ↔ (∃ i, p ∈ (classPairs i).pairs) ∨ p.1 ∈ exceptions ∧ p.2 = L + 1
  rankBounds : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ L + 1
  cover : ∀ r ∈ Finset.Icc 1 L, ∃! p, p ∈ pairs ∧ (p.1 = r ∨ p.2 = r)
  crossings : ∀ r, (crossingAt pairs r).card ≤ Fintype.card Index + exceptions.card

/-- Pair consecutively in each class, keep the exceptional ranks single,
and charge at most one crossing per class and one per exception. -/
theorem exists_grouped_rank_pairs (classes : Index → Finset ℕ) (exceptions : Finset ℕ) (L : ℕ)
    (hClassRange : ∀ i, classes i ⊆ Finset.Icc 1 L)
    (hExRange : exceptions ⊆ Finset.Icc 1 L)
    (hClassDisj : ∀ {i j}, i ≠ j → Disjoint (classes i) (classes j))
    (hExDisj : ∀ i, Disjoint exceptions (classes i))
    (hCover : ∀ r ∈ Finset.Icc 1 L, r ∈ exceptions ∨ ∃ i, r ∈ classes i) :
    Nonempty (GroupedRankPairs classes exceptions L) := by
  classical
  let plan (i : Index) := Classical.choice (exists_consecutive_pairs (classes i) L
    (fun r hr => (Finset.mem_Icc.mp (hClassRange i hr)).2))
  let listPairs := Finset.univ.biUnion (fun i => (plan i).pairs)
  let singletons := exceptions.image (fun r => (r, L + 1))
  let all := listPairs ∪ singletons
  have hSource (p : ℕ × ℕ) : p ∈ all ↔ (∃ i, p ∈ (plan i).pairs) ∨ p.1 ∈ exceptions ∧ p.2 = L + 1 := by
    simp only [all, listPairs, singletons, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and]
    apply or_congr_right
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, rfl⟩
    · exact fun ⟨hr, hr'⟩ => ⟨p.1, hr, Prod.ext rfl hr'.symm⟩
  have hBounds (p : ℕ × ℕ) (hp : p ∈ all) : 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ L + 1 := by
    rcases (hSource p).mp hp with ⟨i, hi⟩ | ⟨hr, hr'⟩
    · have hFirst := Finset.mem_Icc.mp (hClassRange i ((plan i).first_mem p hi))
      have hSecond := (plan i).second_mem p hi
      refine ⟨hFirst.1, (plan i).ascending p hi, ?_⟩
      rcases hSecond with h | h
      · exact (Finset.mem_Icc.mp (hClassRange i h)).2.trans (Nat.le_succ _)
      · omega
    · have hFirst := Finset.mem_Icc.mp (hExRange hr)
      omega
  have hReach (r : ℕ) (hr : r ≤ L) (p : ℕ × ℕ) (hp : p ∈ all) (he : p.1 = r ∨ p.2 = r) :
      (∃ i, p ∈ (plan i).pairs ∧ r ∈ classes i) ∨ r ∈ exceptions ∧ p = (r, L + 1) := by
    rcases (hSource p).mp hp with ⟨i, hi⟩ | ⟨hFirst, hSecond⟩
    · refine Or.inl ⟨i, hi, ?_⟩
      rcases he with he | he
      · exact he ▸ (plan i).first_mem p hi
      · have hn : p.2 ≠ L + 1 := by omega
        exact he ▸ ((plan i).second_mem p hi).resolve_right hn
    · have h : p.1 = r := he.resolve_right (by omega)
      exact Or.inr ⟨h ▸ hFirst, Prod.ext h hSecond⟩
  have hCover' (r : ℕ) (hr : r ∈ Finset.Icc 1 L) : ∃! p, p ∈ all ∧ (p.1 = r ∨ p.2 = r) := by
    have hMax := (Finset.mem_Icc.mp hr).2
    rcases hCover r hr with hEx | ⟨i, hI⟩
    · refine ⟨(r, L + 1), ⟨(hSource _).mpr (Or.inr ⟨hEx, rfl⟩), Or.inl rfl⟩, ?_⟩
      rintro p ⟨hp, he⟩
      rcases hReach r hMax p hp he with ⟨j, _, hJ⟩ | ⟨_, hh⟩
      · exact (Finset.disjoint_left.mp (hExDisj j) hEx hJ).elim
      · exact hh
    · obtain ⟨p, ⟨hp, he⟩, hUnique⟩ := (plan i).cover r hI
      refine ⟨p, ⟨(hSource p).mpr (Or.inl ⟨i, hp⟩), he⟩, ?_⟩
      rintro q ⟨hq, hqR⟩
      rcases hReach r hMax q hq hqR with ⟨j, hJ, hJr⟩ | ⟨hEx, _⟩
      · have hij : i = j := by
          by_contra h
          exact Finset.disjoint_left.mp (hClassDisj h) hI hJr
        subst j
        exact hUnique q ⟨hJ, hqR⟩
      · exact (Finset.disjoint_left.mp (hExDisj i) hEx hI).elim
  have hCross (r : ℕ) : (crossingAt all r).card ≤ Fintype.card Index + exceptions.card := by
    have hSub : crossingAt all r ⊆
        (Finset.univ.biUnion (fun i => crossingAt (plan i).pairs r)) ∪ singletons := by
      intro p hp
      obtain ⟨hp', hb⟩ := Finset.mem_filter.mp hp
      rcases Finset.mem_union.mp hp' with h | h
      · obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hj, hb⟩⟩)
      · exact Finset.mem_union_right _ h
    apply (Finset.card_le_card hSub).trans
    apply (Finset.card_union_le _ _).trans
    refine Nat.add_le_add (Finset.card_biUnion_le.trans ?_) Finset.card_image_le
    calc
      _ ≤ ∑ _i : Index, 1 := Finset.sum_le_sum (fun i _ => (plan i).at_most_one_crossing r)
      _ = _ := by simp
  exact ⟨⟨plan, all, hSource, hBounds, hCover', hCross⟩⟩

theorem GroupedRankPairs.weighted_surplus {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}
    (P : GroupedRankPairs classes exceptions L) (w a : ℕ → ℝ) (hW : Antitone w) (hLast : w (L + 1) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ p ∈ P.pairs, a p.1 ≤ C * p.1) :
    ∑ p ∈ P.pairs, a p.1 * (w p.1 - w p.2) ≤
      ((Fintype.card Index + exceptions.card : ℕ) : ℝ) * C * ∑ r ∈ Finset.Ico 1 (L + 1), w r := by
  apply weighted_pair_surplus L (Fintype.card Index + exceptions.card) P.pairs _ _ w a hW hLast hC hA
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := P.rankBounds p hp
    exact ⟨h1, h2.le, h3⟩
  · exact fun r _ => P.crossings r

end Lax902677Proofs.Compact

end

/-! ## Group Ownership -/

section

/-! The finite partition of ranks supplies group ranks, signs, and the
nonadjacency property for the ranked forest labelling. -/

namespace Lax902677Proofs.Compact

variable {Index : Type*} [Fintype Index] {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}

namespace GroupedRankPairs

variable (P : GroupedRankPairs classes exceptions L)

abbrev Rank (L : ℕ) := (Finset.Icc 1 L : Finset ℕ)

noncomputable def owner (r : Rank L) : P.pairs :=
  let witness := (P.cover r.val r.property).exists.choose
  ⟨witness, (P.cover r.val r.property).exists.choose_spec.1⟩

theorem owner_contains (r : Rank L) : (P.owner r).val.1 = r.val ∨ (P.owner r).val.2 = r.val :=
  (P.cover r.val r.property).exists.choose_spec.2

theorem owner_eq_iff (r : Rank L) (pair : P.pairs) : P.owner r = pair ↔ pair.val.1 = r.val ∨ pair.val.2 = r.val := by
  constructor
  · intro h
    rw [← h]
    exact P.owner_contains r
  · intro h
    apply Subtype.ext
    exact (ExistsUnique.unique (P.cover r.val r.property)
      ⟨(P.owner r).property, P.owner_contains r⟩ ⟨pair.property, h⟩)

theorem first_rank_mem (pair : P.pairs) : pair.val.1 ∈ (Finset.Icc 1 L : Finset ℕ) := by
  have h := P.rankBounds pair.val pair.property
  exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩

theorem pair_rank_injective : Function.Injective (fun p : P.pairs => p.val.1) := by
  intro p q he
  let r : Rank L := ⟨p.val.1, P.first_rank_mem p⟩
  have hp : P.owner r = p := (P.owner_eq_iff r p).mpr (Or.inl rfl)
  have hq : P.owner r = q := (P.owner_eq_iff r q).mpr (Or.inl he.symm)
  exact hp.symm.trans hq

noncomputable def sign (r : Rank L) : ℤ :=
  if r.val = (P.owner r).val.1 then 1 else -1

theorem sign_unit (r : Rank L) : P.sign r = 1 ∨ P.sign r = -1 := by
  unfold sign
  split_ifs <;> simp

theorem sign_first (r : Rank L) (p : P.pairs) (h : p.val.1 = r.val) : P.sign r = 1 := by
  have hOwner := (P.owner_eq_iff r p).mpr (Or.inl h)
  simp [sign, hOwner, h]

theorem sign_second (r : Rank L) (p : P.pairs) (h : p.val.2 = r.val) : P.sign r = -1 := by
  have hOwner := (P.owner_eq_iff r p).mpr (Or.inr h)
  have hn : r.val ≠ p.val.1 := h ▸ (P.rankBounds p.val p.property).2.1.ne.symm
  simp [sign, hOwner, hn]

theorem sign_injective_within_owner {r s : Rank L} (hOwner : P.owner r = P.owner s)
    (hSign : P.sign r = P.sign s) : r = s := by
  have hr := P.owner_contains r
  have hs := P.owner_contains s
  rw [← hOwner] at hs
  unfold sign at hSign
  rw [← hOwner] at hSign
  apply Subtype.ext
  by_cases h1 : r.val = (P.owner r).val.1 <;> by_cases h2 : s.val = (P.owner r).val.1
  · exact h1.trans h2.symm
  · simp [h1, h2] at hSign
  · simp [h1, h2] at hSign
  · have hr' := hr.resolve_left (fun h => h1 h.symm)
    have hs' := hs.resolve_left (fun h => h2 h.symm)
    exact hr'.symm.trans hs'

/-- A real pair comes from an independent class. A singleton has only
one actual rank, so it cannot split an edge across its positions. -/
theorem owner_ne_of_adj {adj : ℕ → ℕ → Prop} (hLoop : ∀ r, ¬adj r r)
    (hIndependent : ∀ i, ∀ r ∈ classes i, ∀ s ∈ classes i, ¬adj r s)
    {r s : Rank L} (hAdj : adj r.val s.val) : P.owner r ≠ P.owner s := by
  intro he
  let pair := P.owner r
  have hr : pair.val.1 = r.val ∨ pair.val.2 = r.val := (P.owner_eq_iff r pair).mp rfl
  have hs : pair.val.1 = s.val ∨ pair.val.2 = s.val := (P.owner_eq_iff s pair).mp he.symm
  rcases (P.source pair.val).mp pair.property with ⟨i, hi⟩ | ⟨_, hTail⟩
  · have hFirst := (P.classPairs i).first_mem pair.val hi
    have hSecond := (P.classPairs i).second_mem pair.val hi
    have hBelongs (t : Rank L) (h : pair.val.1 = t.val ∨ pair.val.2 = t.val) : t.val ∈ classes i := by
      rcases h with h | h
      · exact h ▸ hFirst
      · have hMax := (Finset.mem_Icc.mp t.property).2
        have hn : pair.val.2 ≠ L + 1 := by omega
        exact h ▸ hSecond.resolve_right hn
    exact hIndependent i r.val (hBelongs r hr) s.val (hBelongs s hs) hAdj
  · have hR := (Finset.mem_Icc.mp r.property).2
    have hS := (Finset.mem_Icc.mp s.property).2
    have hr' := hr.resolve_right (by omega)
    have hs' := hs.resolve_right (by omega)
    rw [← hr', ← hs'] at hAdj
    exact hLoop _ hAdj

end GroupedRankPairs

end Lax902677Proofs.Compact

end

/-! ## Rank Partition -/

section

/-! Form the opposite groups from the actual core vertices. Providers form one
class, ordinary paired vertices are split by bipartition, and selected parents
of exceptional vertices remain single. -/

namespace Lax902677Proofs.Compact

open GroupedRankPairs

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {hubs providers forced : Finset V} {q : V} {I : ℕ}

structure CoreRankPartition (G : SimpleGraph V) (hubs providers forced : Finset V) (q : V) (I : ℕ)
    (rank : {v : V // v ∉ hubs} ≃ Rank I) where
  classes : Option (Fin 2) → Finset ℕ
  exceptions : Finset ℕ
  grouped : GroupedRankPairs classes exceptions I
  classRange : ∀ i, classes i ⊆ Finset.Icc 1 I
  classDisjoint : ∀ {i j}, i ≠ j → Disjoint (classes i) (classes j)
  exceptDisjoint : ∀ i, Disjoint exceptions (classes i)
  independent : ∀ i, ∀ v w : {v : V // v ∉ hubs},
    (rank v).val ∈ classes i → (rank w).val ∈ classes i → ¬G.Adj v.val w.val
  providerClass : ∀ v : {v : V // v ∉ hubs}, (rank v).val ∈ classes none ↔ v.val ∈ providers
  forcedSingles : ∀ v : {v : V // v ∉ hubs}, (rank v).val ∈ exceptions ↔
    v.val ∉ providers ∧ (v.val = q ∨ v.val ∈ forced)
  exceptionCount : exceptions.card ≤ forced.card + 1

theorem exists_core_rank_partition (hForest : G.IsAcyclic) (rank : {v : V // v ∉ hubs} ≃ Rank I)
    (hProviders : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v) :
    Nonempty (CoreRankPartition G hubs providers forced q I rank) := by
  classical
  let colour := hForest.coloringTwo
  let category (v : V) : Option (Option (Fin 2)) :=
    if v ∈ providers then some none
    else if v = q ∨ v ∈ forced then none else some (some (colour v))
  let rankCategory (r : Rank I) := category (rank.symm r).val
  let ranksOf (a : Option (Option (Fin 2))) :=
    ((Finset.univ : Finset (Rank I)).filter fun r => rankCategory r = a).image Subtype.val
  let classes (i : Option (Fin 2)) := ranksOf (some i)
  let exceptions := ranksOf none
  have hMember (a : Option (Option (Fin 2))) (r : Rank I) : r.val ∈ ranksOf a ↔ rankCategory r = a := by
    constructor
    · intro h
      obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h
      have hh : s = r := Subtype.ext he
      exact hh ▸ (Finset.mem_filter.mp hs).2
    · intro h
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hRange (a : Option (Option (Fin 2))) : ranksOf a ⊆ Finset.Icc 1 I := by
    rintro _ h
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
    exact r.property
  have hAtVertex (v : {v : V // v ∉ hubs}) (a : Option (Option (Fin 2))) :
      (rank v).val ∈ ranksOf a ↔ category v.val = a := by
    simpa [rankCategory] using hMember a (rank v)
  have hDisjoint {a b : Option (Option (Fin 2))} (hne : a ≠ b) : Disjoint (ranksOf a) (ranksOf b) := by
    apply Finset.disjoint_left.mpr
    intro r ha hb
    let i : Rank I := ⟨r, hRange _ ha⟩
    exact hne (((hMember a i).mp ha).symm.trans ((hMember b i).mp hb))
  have hPartition (r : ℕ) (hr : r ∈ Finset.Icc 1 I) : r ∈ exceptions ∨ ∃ i, r ∈ classes i := by
    let pos : Rank I := ⟨r, hr⟩
    cases he : rankCategory pos with
    | none => exact Or.inl ((hMember _ pos).mpr he)
    | some i => exact Or.inr ⟨i, (hMember _ pos).mpr he⟩
  obtain ⟨grouped⟩ := exists_grouped_rank_pairs classes exceptions I (fun i => hRange (some i)) (hRange none)
    (fun hne => hDisjoint (fun he => hne (Option.some.inj he)))
    (fun _ => hDisjoint (by simp)) hPartition
  have hProvidersClass (v : {v : V // v ∉ hubs}) : (rank v).val ∈ classes none ↔ v.val ∈ providers := by
    rw [show classes none = ranksOf (some none) from rfl, hAtVertex]
    by_cases hp : v.val ∈ providers <;> by_cases hf : v.val = q ∨ v.val ∈ forced <;> simp [category, hp, hf]
  have hSingles (v : {v : V // v ∉ hubs}) : (rank v).val ∈ exceptions ↔
      v.val ∉ providers ∧ (v.val = q ∨ v.val ∈ forced) := by
    rw [show exceptions = ranksOf none from rfl, hAtVertex]
    by_cases hp : v.val ∈ providers <;> by_cases hf : v.val = q ∨ v.val ∈ forced <;> simp [category, hp, hf]
  refine ⟨⟨classes, exceptions, grouped, (fun i => hRange (some i)),
    (fun hne => hDisjoint (fun he => hne (Option.some.inj he))),
    (fun _ => hDisjoint (by simp)), ?_, hProvidersClass, hSingles, ?_⟩⟩
  · intro i v w hv hw hadj
    cases i with
    | none => exact hProviders _ ((hProvidersClass _).mp hv) _ ((hProvidersClass _).mp hw) hadj
    | some c =>
      have hColour (u : {v : V // v ∉ hubs}) (hu : (rank u).val ∈ classes (some c)) : colour u.val = c := by
        have h : category u.val = some (some c) := (hAtVertex u _).mp hu
        by_cases hp : u.val ∈ providers <;> by_cases hf : u.val = q ∨ u.val ∈ forced <;> simp_all [category]
      exact colour.valid hadj ((hColour v hv).trans (hColour w hw).symm)
  · let into (r : exceptions) : ↥(insert q forced : Finset V) := by
      have hi : r.val ∈ Finset.Icc 1 I := hRange none r.property
      let v := rank.symm ⟨r.val, hi⟩
      have he : r.val = (rank v).val := by simp [v]
      have hv := (hSingles v).mp (he ▸ r.property)
      exact ⟨v.val, Finset.mem_insert.mpr hv.2⟩
    have hInto : Function.Injective into := by
      intro r s he
      let a : Rank I := ⟨r.val, hRange none r.property⟩
      let b : Rank I := ⟨s.val, hRange none s.property⟩
      have hVals : (rank.symm a).val = (rank.symm b).val :=
        congrArg (fun z : ↥(insert q forced : Finset V) => z.val) he
      have he' : a = b := rank.symm.injective (Subtype.ext hVals)
      exact Subtype.ext (congrArg (fun z : Rank I => z.val) he')
    exact (Finset.card_le_card_of_injective hInto).trans (Finset.card_insert_le _ _)

namespace CoreRankPartition

variable {rank : {v : V // v ∉ hubs} ≃ Rank I} (K : CoreRankPartition G hubs providers forced q I rank)

noncomputable def providerRankEquiv (hDisj : Disjoint hubs providers) : providers ≃ K.classes none where
  toFun v :=
    let h := fun h => Finset.disjoint_left.mp hDisj h v.property
    ⟨(rank ⟨v.val, h⟩).val, (K.providerClass ⟨v.val, h⟩).mpr v.property⟩
  invFun i :=
    let r : Rank I := ⟨i.val, K.classRange none i.property⟩
    let v := rank.symm r
    ⟨v.val, (K.providerClass v).mp (by simp [v, r])⟩
  left_inv v := by
    apply Subtype.ext
    let v' : {v : V // v ∉ hubs} := ⟨v.val, fun h => Finset.disjoint_left.mp hDisj h v.property⟩
    change (rank.symm (rank v')).val = v.val
    simp [v']
  right_inv i := by
    apply Subtype.ext
    let r : Rank I := ⟨i.val, K.classRange none i.property⟩
    change (rank (rank.symm r)).val = i.val
    simp [r]

theorem providerClass_card (hDisj : Disjoint hubs providers) : (K.classes none).card = providers.card :=
  (Finset.card_eq_of_equiv (K.providerRankEquiv hDisj)).symm

theorem providerPair_in_class (p : K.grouped.pairs) (hp : p.val.1 ∈ K.classes none) :
    p.val ∈ (K.grouped.classPairs none).pairs := by
  rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨he, _⟩
  · have hRank := (K.grouped.classPairs i).first_mem p.val hi
    cases i with
    | none => exact hi
    | some c => exact (Finset.disjoint_left.mp (K.classDisjoint (show some c ≠ none by simp)) hRank hp).elim
  · exact (Finset.disjoint_left.mp (K.exceptDisjoint none) he hp).elim

theorem providerPair_second (hDisj : Disjoint hubs providers) (hEven : providers.card % 2 = 0)
    (p : K.grouped.pairs) (hp : p.val.1 ∈ K.classes none) : p.val.2 ∈ K.classes none :=
  (K.grouped.classPairs none).no_tail_when_even (by rwa [K.providerClass_card hDisj]) _ (K.providerPair_in_class p hp)

theorem exception_pair_tail (p : K.grouped.pairs) (hp : p.val.1 ∈ K.exceptions) : p.val.2 = I + 1 := by
  rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, hTail⟩
  · exact (Finset.disjoint_left.mp (K.exceptDisjoint i) hp ((K.grouped.classPairs i).first_mem p.val hi)).elim
  · exact hTail

theorem owner_first_providerClass (r : Rank I) :
    (K.grouped.owner r).val.1 ∈ K.classes none ↔ r.val ∈ K.classes none := by
  let p := K.grouped.owner r
  have hOwner : p.val.1 = r.val ∨ p.val.2 = r.val := K.grouped.owner_contains r
  rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, hTail⟩
  · have hFirst := (K.grouped.classPairs i).first_mem p.val hi
    have hRank : r.val ∈ K.classes i := by
      rcases hOwner with h | h
      · exact h ▸ hFirst
      · have h2 := (K.grouped.classPairs i).second_mem p.val hi
        have hn : p.val.2 ≠ I + 1 := by have := (Finset.mem_Icc.mp r.property).2; omega
        exact h ▸ h2.resolve_right hn
    cases i with
    | none => exact iff_of_true hFirst hRank
    | some c =>
      have hDisj := Finset.disjoint_left.mp (K.classDisjoint (show some c ≠ none by simp))
      exact iff_of_false (fun h => hDisj hFirst h) (fun h => hDisj hRank h)
  · have hr : p.val.1 = r.val := hOwner.resolve_right (by
      have := (Finset.mem_Icc.mp r.property).2; omega)
    rw [show (K.grouped.owner r).val.1 = r.val from hr]

theorem owner_first_eq_exception (r exceptional : Rank I) (h : exceptional.val ∈ K.exceptions) :
    (K.grouped.owner r).val.1 = exceptional.val ↔ r = exceptional := by
  have hTail : ∀ p : K.grouped.pairs, p.val.1 = exceptional.val → p.val.2 = I + 1 := by
    intro p hp
    rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, he⟩
    · exact ((Finset.disjoint_left.mp (K.exceptDisjoint i)) (hp.symm ▸ h)
        ((K.grouped.classPairs i).first_mem p.val hi)).elim
    · exact he
  constructor
  · intro he
    have ht := hTail (K.grouped.owner r) he
    have hMax := (Finset.mem_Icc.mp r.property).2
    have hr := (K.grouped.owner_contains r).resolve_right (by omega)
    exact Subtype.ext (hr.symm.trans he)
  · intro he
    subst exceptional
    let p := K.grouped.owner r
    have hOwner : p.val.1 = r.val ∨ p.val.2 = r.val := K.grouped.owner_contains r
    rcases hOwner with he | he
    · exact he
    · rcases (K.grouped.source p.val).mp p.property with ⟨i, hi⟩ | ⟨_, hEnd⟩
      · have hSecond := (K.grouped.classPairs i).second_mem p.val hi
        have hMax := (Finset.mem_Icc.mp r.property).2
        have hn : p.val.2 ≠ I + 1 := by omega
        exact (Finset.disjoint_left.mp (K.exceptDisjoint i) h (he ▸ hSecond.resolve_right hn)).elim
      · have hMax := (Finset.mem_Icc.mp r.property).2
        omega

noncomputable def ordinaryPairs (qRank : Rank I) : Finset K.grouped.pairs :=
  K.grouped.pairs.attach.filter (fun p => p.val.1 ∉ K.classes none ∧ p.val.1 ≠ qRank.val)

theorem mem_ordinaryPairs (qRank : Rank I) (hQ : qRank.val ∈ K.exceptions) (r : Rank I) :
    K.grouped.owner r ∈ K.ordinaryPairs qRank ↔ r.val ∉ K.classes none ∧ r ≠ qRank := by
  simp only [ordinaryPairs, Finset.mem_filter, Finset.mem_attach, true_and, K.owner_first_providerClass r]
  exact and_congr_right (fun _ => not_congr (K.owner_first_eq_exception r qRank hQ))

end CoreRankPartition

end Lax902677Proofs.Compact

end
