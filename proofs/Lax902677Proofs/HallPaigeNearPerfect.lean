import Lax902677Proofs.HallPaigeAssembly

/-! ## Hall Paige Approx -/

section

open Finset
open scoped BigOperators

namespace Lax902677Proofs.HallPaige

open DenseExact

def ApproximateMatching {G : Type*} [DecidableEq G] [AddCommGroup G] (A : Triple G) (err : ℕ) : Prop :=
  ∃ M : Finset (Edge G), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
    tripleSize (fun i => A i \ covered M i) ≤ err

theorem ApproximateMatching.union {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A B : Triple G} {a b : ℕ} (hA : ApproximateMatching A a) (hB : ApproximateMatching B b)
    (hDisj : ∀ i, Disjoint (A i) (B i)) : ApproximateMatching (fun i => A i ∪ B i) (a+b) := by
  obtain ⟨M, hM, hMS, hMC⟩ := hA
  obtain ⟨N, hN, hNS, hNC⟩ := hB
  refine ⟨M ∪ N, hM.union hN (fun i => (hDisj i).mono (hMS i) (hNS i)), ?_, ?_⟩
  · intro i
    rw [covered_union]
    exact Finset.union_subset_union (hMS i) (hNS i)
  · have hLeft (i : Fin 3) : ((A i ∪ B i) \ covered (M ∪ N) i).card ≤
        (A i \ covered M i).card + (B i \ covered N i).card := by
      apply (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro x hx
      rw [covered_union, mem_sdiff, mem_union, mem_union] at hx
      rcases hx.1 with ha | hb
      · exact mem_union_left _ (mem_sdiff.2 ⟨ha, fun h => hx.2 (Or.inl h)⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hb, fun h => hx.2 (Or.inr h)⟩)
    refine (Finset.sum_le_sum fun i _ => hLeft i).trans ?_
    rw [sum_add_distrib]
    exact Nat.add_le_add hMC hNC

theorem ApproximateMatching.extra_vertices {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A B : Triple G} {a b : ℕ} (hA : ApproximateMatching A a) (hB : tripleSize B ≤ b)
    (hDisj : ∀ i, Disjoint (A i) (B i)) : ApproximateMatching (fun i => A i ∪ B i) (a+b) := by
  apply hA.union _ hDisj
  exact ⟨∅, ⟨by simp, by simp [Set.InjOn]⟩, by simp [covered], by simpa [covered] using hB⟩

def approxLayout : Fin 3 → Fin 4 → Fin 4 :=
  ![![0,1,3,2], ![0,3,1,2], ![3,0,1,2]]

theorem approxLayout_injective (i : Fin 3) : Function.Injective (approxLayout i) := by
  fin_cases i <;> decide

def approxPieces {G : Type*} (blocks : Fin 4 → Triple G) (j : Fin 4) : Triple G :=
  fun i => blocks (approxLayout i j) i

private theorem approxPieces_cover {G : Type*} [DecidableEq G] (blocks : Fin 4 → Triple G) (i : Fin 3) :
    ((approxPieces blocks 0 i ∪ approxPieces blocks 1 i) ∪ approxPieces blocks 2 i) ∪ approxPieces blocks 3 i =
      ((blocks 0 i ∪ blocks 1 i) ∪ blocks 2 i) ∪ blocks 3 i := by
  fin_cases i
  · change ((blocks 0 _ ∪ blocks 1 _) ∪ blocks 3 _) ∪ blocks 2 _ = _
    ext x
    simp only [mem_union]
    tauto
  · change ((blocks 0 _ ∪ blocks 3 _) ∪ blocks 1 _) ∪ blocks 2 _ = _
    ext x
    simp only [mem_union]
    tauto
  · change ((blocks 3 _ ∪ blocks 0 _) ∪ blocks 1 _) ∪ blocks 2 _ = _
    ext x
    simp only [mem_union]
    tauto

/-- The three retained blocks and the external block are distributed into
the four tripartite instances in the proof of Lemma 3.9. -/
theorem four_way_approximate {G : Type*} [DecidableEq G] [AddCommGroup G]
    (blocks : Fin 4 → Triple G) (error : ℕ)
    (hDisj : ∀ i : Fin 3, Pairwise (fun a b : Fin 4 => Disjoint (blocks a i) (blocks b i)))
    (hPiece : ∀ j, ApproximateMatching (approxPieces blocks j) error) :
    ApproximateMatching (fun i => ((blocks 0 i ∪ blocks 1 i) ∪ blocks 2 i) ∪ blocks 3 i) (4*error) := by
  have hPair (i : Fin 3) : Pairwise (fun a b : Fin 4 => Disjoint (approxPieces blocks a i) (approxPieces blocks b i)) :=
    fun a b h => hDisj i (fun he => h ((approxLayout_injective i) he))
  have h01 := (hPiece 0).union (hPiece 1) (fun i => hPair i (by decide))
  have h012 := h01.union (hPiece 2) (fun i => Finset.disjoint_union_left.2
    ⟨hPair i (by decide), hPair i (by decide)⟩)
  have h0123 := h012.union (hPiece 3) (fun i => Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_left.2 ⟨hPair i (by decide), hPair i (by decide)⟩, hPair i (by decide)⟩)
  have hCover := funext (approxPieces_cover blocks)
  rw [hCover] at h0123
  convert h0123 using 1
  omega

end Lax902677Proofs.HallPaige

end

/-! ## Hall Paige Near Perfect -/

section

open Finset
open scoped BigOperators

namespace Lax902677Proofs.HallPaige

open DenseExact

def zeroSumEdges {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] (A : Triple G) : Finset (Edge G) :=
  univ.filter (fun e => (∑ i, e i) = 0 ∧ ∀ i, e i ∈ A i)

theorem zeroSum_linear {G : Type*} [AddCommGroup G]
    {e f : Edge G} (he : ∑ i, e i = 0) (hf : ∑ i, f i = 0)
    {i j : Fin 3} (hij : i ≠ j) (hi : e i = f i) (hj : e j = f j) : e = f := by
  rw [Fin.sum_univ_three] at he hf
  have hTotal := he.trans hf.symm
  have h01 (h0 : e 0 = f 0) (h1 : e 1 = f 1) : e 2 = f 2 := by
    rw [h0, h1] at hTotal
    exact add_left_cancel hTotal
  have h02 (h0 : e 0 = f 0) (h2 : e 2 = f 2) : e 1 = f 1 := by
    rw [h0, h2] at hTotal
    exact add_left_cancel (add_right_cancel hTotal)
  have h12 (h1 : e 1 = f 1) (h2 : e 2 = f 2) : e 0 = f 0 := by
    rw [h1, h2] at hTotal
    exact add_right_cancel (add_right_cancel hTotal)
  funext k
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | skip
  all_goals
    fin_cases k <;> (
      first
      | exact hi
      | exact hj
      | exact h01 hi hj
      | exact h01 hj hi
      | exact h02 hi hj
      | exact h02 hj hi
      | exact h12 hi hj
      | exact h12 hj hi)

def zeroSumDegree {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Triple G) (i : Fin 3) (x : G) : ℕ :=
  ((zeroSumEdges A).filter (fun e => e i = x)).card

theorem edge_count_from_degree {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Triple G) (i : Fin 3) : (∑ x ∈ A i, zeroSumDegree A i x) = (zeroSumEdges A).card := by
  unfold zeroSumDegree
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  exact Finset.filter_eq_self.2 (fun e he => (Finset.mem_filter.1 he).2.2 i)

def EdgeColoring {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Triple G) {K : ℕ} (color : Edge G → Fin K) : Prop :=
  ∀ e ∈ zeroSumEdges A, ∀ f ∈ zeroSumEdges A, ∀ i : Fin 3, e i = f i → color e = color f → e = f

theorem large_color_class {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {A : Triple G} {K : ℕ} [NeZero K] {color : Edge G → Fin K} (hColor : EdgeColoring A color) :
    ∃ M : Finset (Edge G), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
      (zeroSumEdges A).card ≤ K*M.card := by
  classical
  let F (c : Fin K) := (zeroSumEdges A).filter (fun e => color e = c)
  obtain ⟨c, -, hMax⟩ := Finset.exists_max_image (univ : Finset (Fin K)) (fun c => (F c).card) Finset.univ_nonempty
  refine ⟨F c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    exact (mem_filter.1 (mem_filter.1 he).1).2.1
  · intro i e he f hf hEq
    have hE := mem_filter.1 he
    have hF := mem_filter.1 hf
    exact hColor e hE.1 f hF.1 i hEq (hE.2.trans hF.2.symm)
  · intro i x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 (mem_filter.1 he).1).2.2 i
  · calc
      _ = ∑ c : Fin K, (F c).card := by
        dsimp only [F]
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        simp
      _ ≤ ∑ _ : Fin K, (F c).card := Finset.sum_le_sum hMax
      _ = _ := by simp

theorem uncovered_eq_of_matching {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A : Triple G} {M : Finset (Edge G)} (hM : Matching M) (hSub : ∀ i, covered M i ⊆ A i) :
    tripleSize (fun i => A i \ covered M i) + 3*M.card = tripleSize A := by
  have hCard (i : Fin 3) : (A i \ covered M i).card + M.card = (A i).card := by
    rw [← hM.card_covered i, Finset.card_sdiff_add_card_eq_card (hSub i)]
  calc
    _ = ∑ i, ((A i \ covered M i).card + M.card) := by
      rw [sum_add_distrib]
      simp [tripleSize]
    _ = _ := Finset.sum_congr rfl (fun i _ => hCard i)

/-- The coloring-route bound in Lemma 3.4, isolating the edge-coloring
theorem from the finite matching and coverage arithmetic. -/
theorem approximate_of_edge_coloring {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {A : Triple G} {K q error : ℕ} [NeZero K] {color : Edge G → Fin K}
    (hColor : EdgeColoring A color) (hDensity : K*q ≤ (zeroSumEdges A).card)
    (hNeed : tripleSize A ≤ 3*q+error) : ApproximateMatching A error := by
  obtain ⟨M, hM, hSub, hSize⟩ := large_color_class hColor
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hLower : q ≤ M.card := Nat.le_of_mul_le_mul_left (hDensity.trans hSize) hK
  have hCover := uncovered_eq_of_matching hM hSub
  exact ⟨M, hM, hSub, by omega⟩

end Lax902677Proofs.HallPaige

end
