import Lax902677Proofs.DenseExact

open Finset Set
open scoped BigOperators symmDiff

namespace Lax902677Proofs.HallPaige

open DenseExact

abbrev Edge (G : Type*) := Fin 3 → G

def covered {G : Type*} [DecidableEq G] (M : Finset (Edge G)) : Triple G :=
  fun i => M.image (fun e => e i)

def Matching {G : Type*} [AddCommGroup G] (M : Finset (Edge G)) : Prop :=
  (∀ e ∈ M, ∑ i, e i = 0) ∧ ∀ i, Set.InjOn (fun e : Edge G => e i) (M : Set (Edge G))

def BalancedZero {G : Type*} [AddCommGroup G] (A : Triple G) : Prop :=
  (∀ i, (A i).card = (A 0).card) ∧ (∑ i, ∑ x ∈ A i, x) = 0

theorem Matching.card_covered {G : Type*} [DecidableEq G] [AddCommGroup G]
    {M : Finset (Edge G)} (h : Matching M) (i : Fin 3) : (covered M i).card = M.card :=
  Finset.card_image_of_injOn (h.2 i)

theorem Matching.balanced {G : Type*} [DecidableEq G] [AddCommGroup G]
    {M : Finset (Edge G)} (h : Matching M) : BalancedZero (covered M) := by
  refine ⟨fun i => (h.card_covered i).trans (h.card_covered 0).symm, ?_⟩
  have hSum (i : Fin 3) : (∑ x ∈ covered M i, x) = ∑ e ∈ M, e i :=
    Finset.sum_image (fun _ ha _ hb he => h.2 i ha hb he)
  simp_rw [hSum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero h.1

theorem Matching.union {G : Type*} [DecidableEq G] [AddCommGroup G]
    {M N : Finset (Edge G)} (hM : Matching M) (hN : Matching N)
    (hDisj : ∀ i, Disjoint (covered M i) (covered N i)) : Matching (M ∪ N) := by
  refine ⟨fun e he => (mem_union.1 he).elim (hM.1 e) (hN.1 e), ?_⟩
  intro i a ha b hb hEq
  rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
  · exact hM.2 i ha hb hEq
  · exfalso
    apply Finset.disjoint_left.1 (hDisj i) (mem_image_of_mem _ ha)
    rw [show a i = b i from hEq]
    exact mem_image_of_mem _ hb
  · exfalso
    apply Finset.disjoint_left.1 (hDisj i) (mem_image_of_mem _ hb)
    rw [← show a i = b i from hEq]
    exact mem_image_of_mem _ ha
  · exact hN.2 i ha hb hEq

theorem covered_union {G : Type*} [DecidableEq G] {M N : Finset (Edge G)} (i : Fin 3) :
    covered (M ∪ N) i = covered M i ∪ covered N i := Finset.image_union _ _

theorem Matching.insert {G : Type*} [DecidableEq G] [AddCommGroup G]
    {M : Finset (Edge G)} (hM : Matching M) {e : Edge G} (hE : ∑ i, e i = 0)
    (hFresh : ∀ i, e i ∉ covered M i) : Matching (insert e M) := by
  rw [← Finset.singleton_union]
  refine Matching.union ?_ hM ?_
  · exact ⟨by simpa, fun _ _ ha _ hb _ => (mem_singleton.1 ha).trans (mem_singleton.1 hb).symm⟩
  · intro i
    apply Finset.disjoint_left.2
    intro x hx hxM
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    have ha' : a = e := Finset.mem_singleton.1 ha
    subst a
    exact hFresh i hxM

theorem balanced_difference {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A B : Triple G} (hA : BalancedZero A) (hB : BalancedZero B) (hAB : ∀ i, B i ⊆ A i) :
    BalancedZero (fun i => A i \ B i) := by
  constructor
  · intro i
    rw [Finset.card_sdiff_of_subset (hAB i), Finset.card_sdiff_of_subset (hAB 0), hA.1 i, hB.1 i]
  · have hDecomp (i : Fin 3) : (∑ x ∈ A i, x) = (∑ x ∈ (A i \ B i), x) + (∑ x ∈ B i, x) :=
      (Finset.sum_sdiff (hAB i)).symm
    have h := hA.2
    simp_rw [hDecomp] at h
    rwa [Finset.sum_add_distrib, hB.2, add_zero] at h

/-- A matching represented by a set of tripartite edges gives the two
coordinate bijections in the dense-exact statement. -/
theorem Matching.perfect_covered {G : Type*} [DecidableEq G] [AddCommGroup G]
    {M : Finset (Edge G)} (hM : Matching M) : PerfectZeroSumMatching (covered M) := by
  let f (i : Fin 3) (e : M) : covered M i := ⟨e.val i, mem_image_of_mem _ e.property⟩
  have hBij (i : Fin 3) : Function.Bijective (f i) := by
    constructor
    · intro a b hab
      exact Subtype.ext (hM.2 i a.property b.property (congrArg Subtype.val hab))
    · intro a
      obtain ⟨b, hb, he⟩ := mem_image.1 a.property
      exact ⟨⟨b, hb⟩, Subtype.ext he⟩
  let E (i : Fin 3) := Equiv.ofBijective (f i) (hBij i)
  refine ⟨(E 0).symm.trans (E 1), (E 0).symm.trans (E 2), ?_⟩
  intro a
  let e := (E 0).symm a
  have h₀ : e.val 0 = (a : G) := congrArg Subtype.val ((E 0).apply_symm_apply a)
  have he : ∑ i, e.val i = 0 := hM.1 e.val e.property
  rw [Fin.sum_univ_three, h₀] at he
  exact he

theorem exists_matching_of_perfect {G : Type*} [DecidableEq G] [AddCommGroup G] {A : Triple G}
    (h : PerfectZeroSumMatching A) : ∃ M : Finset (Edge G), Matching M ∧ covered M = A := by
  classical
  obtain ⟨m₁, m₂, hEq⟩ := h
  let e (a : A 0) : Edge G := ![(a : G), (m₁ a : G), (m₂ a : G)]
  let M : Finset (Edge G) := univ.image e
  have hInj (i : Fin 3) : Function.Injective (fun a => e a i) := by
    intro a b h₀
    fin_cases i
    · exact Subtype.ext h₀
    · exact m₁.injective (Subtype.ext h₀)
    · exact m₂.injective (Subtype.ext h₀)
  have hM : Matching M := by
    constructor
    · intro b hb
      obtain ⟨a, _, rfl⟩ := mem_image.1 hb
      rw [Fin.sum_univ_three]
      exact hEq a
    · intro i a ha b hb hab
      obtain ⟨x, _, rfl⟩ := mem_image.1 ha
      obtain ⟨y, _, rfl⟩ := mem_image.1 hb
      exact congrArg e (hInj i hab)
  refine ⟨M, hM, ?_⟩
  funext i
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    obtain ⟨a, _, rfl⟩ := mem_image.1 hb
    fin_cases i
    · exact a.property
    · exact (m₁ a).property
    · exact (m₂ a).property
  · intro hx
    let a : A i := ⟨x, hx⟩
    have hSurj : ∃ y : A 0, e y i = x := by
      fin_cases i
      · exact ⟨⟨x, hx⟩, rfl⟩
      · exact ⟨m₁.symm ⟨x, hx⟩, congrArg Subtype.val (m₁.apply_symm_apply _)⟩
      · exact ⟨m₂.symm ⟨x, hx⟩, congrArg Subtype.val (m₂.apply_symm_apply _)⟩
    obtain ⟨y, hy⟩ := hSurj
    exact mem_image.2 ⟨e y, mem_image_of_mem _ (mem_univ y), hy⟩

theorem perfect_union {G : Type*} [DecidableEq G] [AddCommGroup G] {A B : Triple G}
    (hA : PerfectZeroSumMatching A) (hB : PerfectZeroSumMatching B)
    (hDisj : ∀ i, Disjoint (A i) (B i)) : PerfectZeroSumMatching (fun i => A i ∪ B i) := by
  obtain ⟨M, hM, rfl⟩ := exists_matching_of_perfect hA
  obtain ⟨N, hN, rfl⟩ := exists_matching_of_perfect hB
  have h := (hM.union hN hDisj).perfect_covered
  have hSets : covered (M ∪ N) = fun i => covered M i ∪ covered N i := funext covered_union
  rwa [hSets] at h

def tripleSize {G : Type*} (A : Triple G) : ℕ := ∑ i, (A i).card

theorem absorb_residual {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A Abs : Triple G} {M : Finset (Edge G)} {bound : ℕ}
    (hA : BalancedZero A) (hAbs : BalancedZero Abs) (hAbsSub : ∀ i, Abs i ⊆ A i)
    (hM : Matching M) (hMSub : ∀ i, covered M i ⊆ A i \ Abs i)
    (hSmall : tripleSize (fun i => (A i \ Abs i) \ covered M i) ≤ bound)
    (hAbsorbs : ∀ S : Triple G, BalancedZero S → tripleSize S ≤ bound →
      (∀ i, S i ⊆ A i \ Abs i) → PerfectZeroSumMatching (fun i => Abs i ∪ S i)) :
    PerfectZeroSumMatching A := by
  let S : Triple G := fun i => (A i \ Abs i) \ covered M i
  have hS : BalancedZero S := balanced_difference (balanced_difference hA hAbs hAbsSub) hM.balanced hMSub
  have hSmallS : tripleSize S ≤ bound := hSmall
  have hDisj (i : Fin 3) : Disjoint (covered M i) (Abs i ∪ S i) := by
    apply Finset.disjoint_left.2
    intro g hg hg'
    rcases Finset.mem_union.1 hg' with hg' | hg'
    · exact (Finset.mem_sdiff.1 (hMSub i hg)).2 hg'
    · exact (Finset.mem_sdiff.1 hg').2 hg
  have hSet : (fun i => covered M i ∪ (Abs i ∪ S i)) = A := by
    funext i
    ext x
    simp only [Finset.mem_union, S, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx | hx)
      · exact (Finset.mem_sdiff.1 (hMSub i hx)).1
      · exact hAbsSub i hx
      · exact hx.1.1
    · intro hx
      by_cases hm : x ∈ covered M i
      · exact Or.inl hm
      by_cases ha : x ∈ Abs i
      · exact Or.inr (Or.inl ha)
      exact Or.inr (Or.inr ⟨⟨hx, ha⟩, hm⟩)
  rw [← hSet]
  exact perfect_union hM.perfect_covered (hAbsorbs S hS hSmallS (fun _ => Finset.sdiff_subset)) hDisj

def exceptional {G : Type*} [DecidableEq G] (R A bad : Triple G) : Triple G :=
  fun i => (A i \ R i) ∪ (A i ∩ bad i)

theorem finish_after_exceptional {G : Type*} [DecidableEq G] [AddCommGroup G]
    {R A bad : Triple G} {M : Finset (Edge G)} {limit : ℕ}
    (hA : BalancedZero A) (hM : Matching M) (hSub : ∀ i, covered M i ⊆ A i)
    (hExceptional : ∀ i, exceptional R A bad i ⊆ covered M i)
    (hCost : tripleSize (fun i => R i \ A i) + 3 * M.card ≤ limit)
    (hGeneric : ∀ B : Triple G, BalancedZero B → (∀ i, B i ⊆ R i) →
      (∀ i, Disjoint (B i) (bad i)) → tripleSize (fun i => R i \ B i) ≤ limit →
        PerfectZeroSumMatching B) : PerfectZeroSumMatching A := by
  let B : Triple G := fun i => A i \ covered M i
  have hB : BalancedZero B := balanced_difference hA hM.balanced hSub
  have hBSub (i : Fin 3) : B i ⊆ R i := by
    intro x hx
    by_contra hNot
    exact (mem_sdiff.1 hx).2 (hExceptional i (mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, hNot⟩)))
  have hBDisj (i : Fin 3) : Disjoint (B i) (bad i) := by
    apply Finset.disjoint_left.2
    intro x hx hb
    exact (mem_sdiff.1 hx).2 (hExceptional i (mem_union_right _ (mem_inter.2 ⟨(mem_sdiff.1 hx).1, hb⟩)))
  have hCost_i (i : Fin 3) : (R i \ B i).card ≤ (R i \ A i).card + M.card := by
    rw [← hM.card_covered i]
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_sdiff] at hx
    by_cases hxA : x ∈ A i
    · exact Finset.mem_union_right _ (by by_contra hn; exact hx.2 (Finset.mem_sdiff.2 ⟨hxA, hn⟩))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx.1, hxA⟩)
  have hTotal : tripleSize (fun i => R i \ B i) ≤ limit := by
    refine (Finset.sum_le_sum fun i _ => hCost_i i).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hCost
  have hDisj (i : Fin 3) : Disjoint (covered M i) (B i) := by
    exact Finset.disjoint_left.2 (fun _ hx hy => (Finset.mem_sdiff.1 hy).2 hx)
  have hSet : (fun i => covered M i ∪ B i) = A := by
    funext i
    rw [show B i = A i \ covered M i from rfl, Finset.union_sdiff_of_subset (hSub i)]
  rw [← hSet]
  exact perfect_union hM.perfect_covered (hGeneric B hB hBSub hBDisj hTotal) hDisj

theorem Matching.mono {G : Type*} [AddCommGroup G] {M N : Finset (Edge G)}
    (hM : Matching M) (hSub : N ⊆ M) : Matching N :=
  ⟨fun e he => hM.1 e (hSub he), fun i _ ha _ hb h => hM.2 i (hSub ha) (hSub hb) h⟩

def trimMatching {G : Type*} [DecidableEq G] (M : Finset (Edge G)) (A : Triple G) : Finset (Edge G) :=
  M.filter (fun e => ∀ i, e i ∈ A i)

theorem card_trimmed_edges_le {G : Type*} [DecidableEq G] [AddCommGroup G] {M : Finset (Edge G)}
    {R A : Triple G} (hM : Matching M) (hSub : ∀ i, covered M i ⊆ R i) :
    (M \ trimMatching M A).card ≤ tripleSize (fun i => R i \ A i) := by
  classical
  let fans (i : Fin 3) := M.filter (fun e => e i ∉ A i)
  have hCover : M \ trimMatching M A ⊆ univ.biUnion fans := by
    intro e he
    obtain ⟨hM', hn⟩ := Finset.mem_sdiff.1 he
    have hAll : ¬ ∀ i, e i ∈ A i := fun h => hn (mem_filter.2 ⟨hM', h⟩)
    obtain ⟨i, hi⟩ := not_forall.1 hAll
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hM', hi⟩⟩
  have hPart (i : Fin 3) : (fans i).card ≤ (R i \ A i).card := by
    have hInj : Set.InjOn (fun e : Edge G => e i) (fans i : Set (Edge G)) := by
      intro x hx y hy he
      exact hM.2 i (mem_filter.1 hx).1 (mem_filter.1 hy).1 he
    rw [← Finset.card_image_of_injOn hInj]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact mem_sdiff.2 ⟨hSub i (mem_image_of_mem _ (mem_filter.1 he).1), (mem_filter.1 he).2⟩
  exact (Finset.card_le_card hCover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => hPart i)))

private theorem trimmed_uncovered_subset {G : Type*} [DecidableEq G] {R A Abs : Triple G}
    (hAR : ∀ i, A i ⊆ R i) (M : Finset (Edge G)) (i : Fin 3) :
    (A i \ Abs i) \ covered (trimMatching M A) i ⊆
      ((R i \ Abs i) \ covered M i) ∪ covered (M \ trimMatching M A) i := by
  classical
  intro x hx
  obtain ⟨hxA, hxNot⟩ := mem_sdiff.1 hx
  by_cases hxM : x ∈ covered M i
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hxM
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨he, fun ht => hxNot (mem_image_of_mem _ ht)⟩))
  · exact mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hAR i (mem_sdiff.1 hxA).1, (mem_sdiff.1 hxA).2⟩, hxM⟩)

private theorem trimmed_uncovered_bound {G : Type*} [DecidableEq G] [AddCommGroup G]
    {R A Abs : Triple G} (hAR : ∀ i, A i ⊆ R i) {M : Finset (Edge G)}
    (hM : Matching M) (hMSub : ∀ i, covered M i ⊆ R i) :
    tripleSize (fun i => (A i \ Abs i) \ covered (trimMatching M A) i) ≤
      tripleSize (fun i => (R i \ Abs i) \ covered M i) + 3 * tripleSize (fun i => R i \ A i) := by
  let dropped := M \ trimMatching M A
  have hDrop : dropped ⊆ M := Finset.sdiff_subset
  have hCost := card_trimmed_edges_le (A := A) hM hMSub
  have hBound_i (i : Fin 3) : ((A i \ Abs i) \ covered (trimMatching M A) i).card ≤
      ((R i \ Abs i) \ covered M i).card + tripleSize (fun i => R i \ A i) := by
    refine (Finset.card_le_card (trimmed_uncovered_subset hAR M i)).trans ((Finset.card_union_le _ _).trans ?_)
    change ((R i \ Abs i) \ covered M i).card + (covered dropped i).card ≤ _
    rw [(hM.mono hDrop).card_covered i]
    exact Nat.add_le_add_left hCost _
  refine (Finset.sum_le_sum fun i _ => hBound_i i).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  rfl

theorem assemble_after_trimming {G : Type*} [DecidableEq G] [AddCommGroup G]
    {R A Abs : Triple G} {M : Finset (Edge G)} {bound : ℕ}
    (hA : BalancedZero A) (hAbs : BalancedZero Abs) (hAR : ∀ i, A i ⊆ R i)
    (hAbsSub : ∀ i, Abs i ⊆ A i) (hM : Matching M) (hMSub : ∀ i, covered M i ⊆ R i \ Abs i)
    (hSmall : tripleSize (fun i => (R i \ Abs i) \ covered M i) + 3 * tripleSize (fun i => R i \ A i) ≤ bound)
    (hAbsorbs : ∀ S : Triple G, BalancedZero S → tripleSize S ≤ bound →
      (∀ i, S i ⊆ A i \ Abs i) → PerfectZeroSumMatching (fun i => Abs i ∪ S i)) :
    PerfectZeroSumMatching A := by
  classical
  let M' := trimMatching M A
  have hTrim : M' ⊆ M := fun _ he => (mem_filter.1 he).1
  have hRemain (i : Fin 3) : covered M' i ⊆ A i \ Abs i := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact mem_sdiff.2 ⟨(mem_filter.1 he).2 i, (mem_sdiff.1 (hMSub i (mem_image_of_mem _ (hTrim he)))).2⟩
  have hCompare := trimmed_uncovered_bound (Abs := Abs) hAR hM
    (fun i x hx => (mem_sdiff.1 (hMSub i hx)).1)
  exact absorb_residual hA hAbs hAbsSub (hM.mono hTrim) hRemain (hCompare.trans hSmall) hAbsorbs

end Lax902677Proofs.HallPaige
