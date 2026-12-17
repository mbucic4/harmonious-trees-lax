import Lax902677Proofs.HallPaigeAssembly

open Finset
open scoped BigOperators symmDiff

namespace Lax902677Proofs.HallPaige

open DenseExact

def CompletionFan {G : Type*} [AddCommGroup G] (C : Finset (Edge G))
    (A : Triple G) (i : Fin 3) (a : G) : Prop :=
  (∀ e ∈ C, e i = a ∧ (∑ j, e j) = 0 ∧ ∀ j ≠ i, e j ∈ A j) ∧
  ∀ j ≠ i, Set.InjOn (fun e : Edge G => e j) (C : Set (Edge G))

theorem CompletionFan.fresh {G : Type*} [DecidableEq G] [AddCommGroup G]
    {C M : Finset (Edge G)} {A : Triple G} {i : Fin 3} {a : G}
    (hC : CompletionFan C A i a) (hM : Matching M) (ha : a ∉ covered M i)
    (hMany : 2 * M.card < C.card) : ∃ e ∈ C, ∀ j, e j ∉ covered M j := by
  classical
  by_contra! hNot
  let blocked (j : Fin 3) := C.filter (fun e => e j ∈ covered M j)
  have hSub : C ⊆ (univ.erase i).biUnion blocked := by
    intro e he
    obtain ⟨j, hj⟩ := hNot e he
    have hji : j ≠ i := by
      rintro rfl
      exact ha ((hC.1 e he).1 ▸ hj)
    exact mem_biUnion.2 ⟨j, mem_erase.2 ⟨hji, mem_univ _⟩, Finset.mem_filter.2 ⟨he, hj⟩⟩
  have hBlocked (j : Fin 3) (hj : j ∈ univ.erase i) : (blocked j).card ≤ M.card := by
    have hInj : Set.InjOn (fun e : Edge G => e j) (blocked j : Set (Edge G)) := by
      intro x hx y hy he
      exact hC.2 j (mem_erase.1 hj).1 (mem_filter.1 hx).1 (mem_filter.1 hy).1 he
    rw [← Finset.card_image_of_injOn hInj, ← hM.card_covered j]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 he).2
  have hSum : C.card ≤ ∑ j ∈ univ.erase i, (blocked j).card :=
    (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hMax := hSum.trans (Finset.sum_le_sum hBlocked)
  have hCard : (univ.erase i : Finset (Fin 3)).card = 2 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [sum_const, hCard, nsmul_eq_mul] at hMax
  omega

/-- Give each exceptional vertex a fan of more than twice the total
number of exceptions. A greedy matching then covers every exception and
uses at most one edge per exception. -/
theorem cover_finset {G : Type*} [DecidableEq G] [AddCommGroup G]
    (A : Triple G) (targets : Finset (Fin 3 × G))
    (hSub : ∀ v ∈ targets, v.2 ∈ A v.1)
    (hFan : ∀ v ∈ targets, ∃ C : Finset (Edge G), CompletionFan C A v.1 v.2 ∧ 2 * targets.card < C.card) :
    ∃ M : Finset (Edge G), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
      (∀ v ∈ targets, v.2 ∈ covered M v.1) ∧ M.card ≤ targets.card := by
  classical
  induction targets using Finset.induction_on with
  | empty => exact ⟨∅, ⟨by simp, by simp [Set.InjOn]⟩, by simp [covered], by simp, by simp⟩
  | insert v T hv ih =>
    have hCard : (insert v T).card = T.card + 1 := Finset.card_insert_of_notMem hv
    have hPrevSub (w : Fin 3 × G) (hw : w ∈ T) := hSub w (mem_insert_of_mem hw)
    have hPrevFan (w : Fin 3 × G) (hw : w ∈ T) :
        ∃ C : Finset (Edge G), CompletionFan C A w.1 w.2 ∧ 2 * T.card < C.card := by
      obtain ⟨C, hC, hMany⟩ := hFan w (mem_insert_of_mem hw)
      exact ⟨C, hC, by omega⟩
    obtain ⟨M, hM, hMSub, hSat, hSize⟩ := ih hPrevSub hPrevFan
    by_cases hCovered : v.2 ∈ covered M v.1
    · refine ⟨M, hM, hMSub, ?_, by omega⟩
      intro w hw
      rcases mem_insert.1 hw with rfl | hw'
      · exact hCovered
      · exact hSat w hw'
    · obtain ⟨C, hC, hMany⟩ := hFan v (mem_insert_self ..)
      obtain ⟨e, he, hFresh⟩ := hC.fresh hM hCovered (by omega)
      obtain ⟨hAnchor, hZero, hFree⟩ := hC.1 e he
      have hAllowed (j : Fin 3) : e j ∈ A j := by
        by_cases hj : j = v.1
        · subst j
          rw [hAnchor]
          exact hSub v (mem_insert_self ..)
        · exact hFree j hj
      have hNew : e ∉ M := by
        intro he'
        exact hFresh 0 (mem_image_of_mem _ he')
      refine ⟨insert e M, hM.insert hZero hFresh, ?_, ?_, by rw [Finset.card_insert_of_notMem hNew]; omega⟩
      · intro j x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
        rcases mem_insert.1 ha with rfl | ha'
        · exact hAllowed j
        · exact hMSub j (mem_image_of_mem _ ha')
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw'
        · exact mem_image.2 ⟨e, mem_insert_self .., hAnchor⟩
        · obtain ⟨a, ha, heq⟩ := mem_image.1 (hSat w hw')
          exact mem_image.2 ⟨a, mem_insert_of_mem ha, heq⟩

theorem CompletionFan.restrict {G : Type*} [DecidableEq G] [AddCommGroup G]
    {C : Finset (Edge G)} {Q A : Triple G} {i : Fin 3} {a : G}
    (hC : CompletionFan C Q i a) : ∃ D : Finset (Edge G), CompletionFan D A i a ∧
      C.card ≤ D.card + tripleSize (fun j => Q j \ A j) := by
  classical
  let D := C.filter (fun e => ∀ j ≠ i, e j ∈ A j)
  let blocked (j : Fin 3) := C.filter (fun e => e j ∈ Q j \ A j)
  have hD : CompletionFan D A i a := by
    refine ⟨?_, ?_⟩
    · intro e he
      exact ⟨(hC.1 e (mem_filter.1 he).1).1, (hC.1 e (mem_filter.1 he).1).2.1, (mem_filter.1 he).2⟩
    · intro j hj x hx y hy he
      exact hC.2 j hj (mem_filter.1 hx).1 (mem_filter.1 hy).1 he
  have hSub : C ⊆ D ∪ (univ.erase i).biUnion blocked := by
    intro e he
    by_cases hd : ∀ j ≠ i, e j ∈ A j
    · exact mem_union_left _ (mem_filter.2 ⟨he, hd⟩)
    · push Not at hd
      obtain ⟨j, hji, hj⟩ := hd
      exact mem_union_right _ (mem_biUnion.2 ⟨j, mem_erase.2 ⟨hji, mem_univ _⟩,
        mem_filter.2 ⟨he, mem_sdiff.2 ⟨(hC.1 e he).2.2 j hji, hj⟩⟩⟩)
  have hBlocked (j : Fin 3) (hj : j ∈ univ.erase i) : (blocked j).card ≤ (Q j \ A j).card := by
    have hInj : Set.InjOn (fun e : Edge G => e j) (blocked j : Set (Edge G)) := by
      intro x hx y hy he
      exact hC.2 j (mem_erase.1 hj).1 (mem_filter.1 hx).1 (mem_filter.1 hy).1 he
    rw [← Finset.card_image_of_injOn hInj]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 he).2
  have hUnion : ((univ.erase i).biUnion blocked).card ≤ tripleSize (fun j => Q j \ A j) :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum hBlocked)).trans
      (Finset.sum_le_sum_of_subset (erase_subset _ _))
  exact ⟨D, hD, (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hUnion _))⟩

def taggedVertices {G : Type*} [DecidableEq G] (S : Triple G) : Finset (Fin 3 × G) :=
  ((univ : Finset (Fin 3)).sigma S).map (Equiv.sigmaEquivProd (Fin 3) G).toEmbedding

@[simp] theorem mem_taggedVertices {G : Type*} [DecidableEq G] (S : Triple G) (i : Fin 3) (g : G) :
    (i,g) ∈ taggedVertices S ↔ g ∈ S i := by
  change (Equiv.sigmaEquivProd (Fin 3) G) ⟨i,g⟩ ∈ taggedVertices S ↔ _
  rw [taggedVertices, Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_sigma]
  simp

@[simp] theorem card_taggedVertices {G : Type*} [DecidableEq G] (S : Triple G) :
    (taggedVertices S).card = tripleSize S := by
  rw [taggedVertices, card_map, card_sigma, tripleSize]

def ReservoirFans {G : Type*} [AddCommGroup G] (Q : Triple G) (lower : ℕ) : Prop :=
  ∀ i a, a ≠ 0 → ∃ C : Finset (Edge G), CompletionFan C Q i a ∧ lower < C.card

def GenericRobust {G : Type*} [AddCommGroup G] [DecidableEq G] (R bad : Triple G) (limit : ℕ) : Prop :=
  ∀ B : Triple G, BalancedZero B → (∀ i, B i ⊆ R i) → (∀ i, Disjoint (B i) (bad i)) →
    tripleSize (fun i => R i \ B i) ≤ limit → PerfectZeroSumMatching B

private theorem exceptional_size_le {G : Type*} [DecidableEq G] (R A bad : Triple G) :
    tripleSize (exceptional R A bad) ≤ differenceSize R A + tripleSize bad := by
  have hExc_i (i : Fin 3) : (exceptional R A bad i).card ≤ (R i ∆ A i).card + (bad i).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_le_card Finset.symmDiff_subset_sdiff'
    · exact Finset.card_le_card Finset.inter_subset_right
  exact (Finset.sum_le_sum fun i _ => hExc_i i).trans_eq (Finset.sum_add_distrib)

/-- Quantitative removal of the exceptional vertices from every small
balanced perturbation of the original triple. -/
theorem robust_of_generic_and_fans {G : Type*} [DecidableEq G] [AddCommGroup G]
    {R Q bad : Triple G} {r lower limit b : ℕ} (hQR : ∀ i, Q i ⊆ R i)
    (hBad : tripleSize bad ≤ b) (hFan : ReservoirFans Q lower) (hGeneric : GenericRobust R bad limit)
    (hLower : 3 * r + 2 * b ≤ lower) (hLimit : 4 * r + 3 * b ≤ limit) : Robust R (r : ℝ) := by
  classical
  intro A hA₁ hA₂ hRadius hSum hZero
  have hBalanced : BalancedZero A := by
    refine ⟨?_, hSum⟩
    intro i
    fin_cases i
    · rfl
    · exact hA₁.symm
    · exact hA₂.symm
  have hRad : differenceSize R A ≤ r := by exact_mod_cast hRadius
  have hDel : tripleSize (fun i => R i \ A i) ≤ r :=
    (Finset.sum_le_sum (fun _ _ => Finset.card_le_card Finset.symmDiff_subset_sdiff)).trans hRad
  let T := taggedVertices (exceptional R A bad)
  have hT : T.card ≤ r+b := (card_taggedVertices _).trans_le
    ((exceptional_size_le R A bad).trans (Nat.add_le_add hRad hBad))
  have hTA (v : Fin 3 × G) (hv : v ∈ T) : v.2 ∈ A v.1 := by
    have ht := (mem_taggedVertices _ v.1 v.2).1 hv
    exact (mem_union.1 ht).elim (fun h => (mem_sdiff.1 h).1) (fun h => (mem_inter.1 h).1)
  have hDelQ : tripleSize (fun i => Q i \ A i) ≤ r :=
    (Finset.sum_le_sum fun i _ => Finset.card_le_card (fun _ hx =>
      mem_sdiff.2 ⟨hQR i (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩)).trans hDel
  have hTAFan (v : Fin 3 × G) (hv : v ∈ T) :
      ∃ C : Finset (Edge G), CompletionFan C A v.1 v.2 ∧ 2 * T.card < C.card := by
    have hNe : v.2 ≠ 0 := fun h => hZero v.1 (h ▸ hTA v hv)
    obtain ⟨C, hC, hCSize⟩ := hFan v.1 v.2 hNe
    obtain ⟨D, hD, hDSize⟩ := hC.restrict (A := A)
    exact ⟨D, hD, by omega⟩
  obtain ⟨M, hM, hMSub, hSat, hMSize⟩ := cover_finset A T hTA hTAFan
  apply finish_after_exceptional hBalanced hM hMSub _ _ hGeneric
  · intro i g hg
    exact hSat (i,g) ((mem_taggedVertices _ i g).2 hg)
  · omega

end Lax902677Proofs.HallPaige
