import Lax902677Proofs.Core.ExactBalancedBlocks
import Lax902677Proofs.Core.ExactBlockAssembly
import Lax902677Proofs.Core.ExactPerturbation
import Lax902677Proofs.Core.ExactPlaceAuxiliary
import Lax902677Proofs.Core.ExactPlacedBlocks
import Lax902677Proofs.Core.MenuScales
import Lax902677Proofs.Core.ReserveScales
import Lax902677Proofs.DenseMatching
import Lax902677Proofs.HallPaigeAssembly

/-! ## Exact Signs -/

section

/-! Convert fresh sets and balanced blocks between positive-color and zero-sum coordinates. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem flipThird_card (P : Triple G) (i : Fin 3) : (flipThird P i).card = (P i).card := by
  fin_cases i <;> simp [flipThird]

theorem flipThird_size (P : Triple G) : tripleSize (flipThird P) = tripleSize P := by
  simp only [tripleSize,flipThird_card]

theorem flipThird_mono {P Q : Triple G} (h : ∀ i, P i ⊆ Q i) :
    ∀ i, flipThird P i ⊆ flipThird Q i := by
  intro i
  fin_cases i
  · exact h _
  · exact h _
  · intro x hx
    exact (mem_negateSet _ _).mpr (h _ ((mem_negateSet _ _).mp hx))

theorem flipThird_union (P Q : Triple G) :
    flipThird (fun i => P i ∪ Q i) = (fun i => flipThird P i ∪ flipThird Q i) := by
  funext i
  fin_cases i <;> first | rfl | ext x; simp [flipThird,mem_negateSet]

theorem flipThird_sdiff (P Q : Triple G) :
    flipThird (fun i => P i \ Q i) = (fun i => flipThird P i \ flipThird Q i) := by
  funext i
  fin_cases i <;> first | rfl | ext x; simp [flipThird,mem_negateSet]

theorem zero_sum_coordinateImages {I : Type*} [Fintype I] (P : Fin 3 → I → G)
    (hInj : ∀ i, Function.Injective (P i)) (h : BalancedZero (flipThird (fun i => univ.image (P i)))) :
    (∑ i, (P 0 i+P 1 i-P 2 i)) = 0 := by
  have hSum := h.2
  rw [Fin.sum_univ_three] at hSum
  change (∑ x ∈ univ.image (P 0), x)+(∑ x ∈ univ.image (P 1), x)+
    (∑ x ∈ negateSet (univ.image (P 2)), x) = 0 at hSum
  rw [show negateSet (univ.image (P 2)) = univ.image (fun x => -P 2 x) by rw [negateSet,image_image]; rfl] at hSum
  have hNeg : Function.Injective (fun x : I => -P 2 x) := neg_injective.comp (hInj 2)
  rw [sum_image (hInj 0).injOn,sum_image (hInj 1).injOn,
    sum_image hNeg.injOn] at hSum
  simpa only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,sub_eq_add_neg] using hSum

end Lax902677Proofs.CompactDense

end

/-! ## Exact Concrete Block -/

section

/-! Use the explicit two-matchings construction on an arbitrary balanced finite block. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

theorem request_conflicts_card_le {J : Type*} [DecidableEq J]
    (requests : Finset J) (part : J → Fin 3) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (B : ℕ) (hShift : ∀ i j, (shifts i j).card ≤ B) :
    (requestConflicts requests part shifts).card ≤ requests.card^2*B := by
  let P := (requests ×ˢ requests).filter (fun ij => ij.1 ≠ ij.2)
  have hP : P.card ≤ requests.card^2 :=
    (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,pow_two])
  apply card_biUnion_le.trans
  refine (sum_le_sum (fun ij (_ : ij ∈ P) => card_image_le.trans (hShift _ _))).trans ?_
  rw [sum_const]
  change P.card*B ≤ _
  exact Nat.mul_le_mul_right B hP

theorem place_balanced_block_from_menu (available forbidden block : Triple (ZMod n))
    (hBal : BalancedZero block) (hZero0 : 0 ∉ block 0) (hZero1 : 0 ∉ block 1)
    (hBlock : ∀ i, flipThird block i ⊆ forbidden i) (hSmall : 8*(block 0).card < n)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (D : ℕ)
    (hZero : ∀ i j, 0 ∈ shifts i j) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hShiftD : ∀ i j, (shifts i j).card ≤ D)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*tripleSize forbidden+2*((6*(block 0).card)^2*D) < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ P : Triple (ZMod n),
      (∀ i, P i ⊆ flipThird available i \ flipThird forbidden i) ∧ tripleSize P ≤ 6*(block 0).card ∧
      PerfectZeroSumMatching P ∧ PerfectZeroSumMatching (fun i => P i ∪ block i) := by
  let m := (block 0).card
  let F := flipThird block
  have hCard (i : Fin 3) : (F i).card = m := (flipThird_card block i).trans (hBal.1 i)
  let enum (i : Fin 3) : Fin m ≃ F i :=
    Fintype.equivOfCardEq (by simpa using (hCard i).symm)
  let values (i : Fin 3) (j : Fin m) := (enum i j : ZMod n)
  have hValues (i : Fin 3) : Function.Injective (values i) :=
    fun j l he => (enum i).injective (Subtype.ext he)
  have hImages : coordinateImages values = F := by
    funext i
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact (enum i j).property
    · intro hx
      exact mem_image.mpr ⟨(enum i).symm ⟨x,hx⟩,mem_univ _,
        congrArg Subtype.val ((enum i).apply_symm_apply ⟨x,hx⟩)⟩
  have hSum : ∑ j, (values 0 j+values 1 j-values 2 j) = 0 := by
    apply zero_sum_coordinateImages values hValues
    rw [show (fun i => univ.image (values i)) = coordinateImages values from rfl,hImages,
      show flipThird F = block from flipThird_involutive block]
    exact hBal
  by_cases hTiny : m ≤ 1
  · have hFMatch : PerfectSumMatching F := by
      rw [← hImages]
      refine perfectSumMatching_of_coordinateImages values hValues (fun j => ?_)
      have hAll : (univ : Finset (Fin m)) = {j} := by
        ext i
        simp only [mem_univ,mem_singleton,true_iff]
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega
      rw [hAll,sum_singleton] at hSum
      exact sub_eq_zero.mp hSum
    have hP : PerfectZeroSumMatching block := by
      rw [← show flipThird F = block from flipThird_involutive block]
      exact (sum_matching_flip F).mpr hFMatch
    have hEmpty : PerfectZeroSumMatching (fun _ : Fin 3 => (∅ : Finset (ZMod n))) := by
      convert perfect_tripleUnion (∅ : Finset Unit) (fun _ => block) (by simp)
        (by simp [Set.PairwiseDisjoint,Set.Pairwise]) using 1
      funext i
      simp [tripleUnion]
    refine ⟨fun _ => ∅,by simp,by simp [tripleSize],hEmpty,by simpa using hP⟩
  · let k := m-1
    have hK : 1 ≤ k := by dsimp only [k]; omega
    have hSize : k+1=m := by dsimp only [k]; omega
    let f (i : Fin 3) (j : Fin (k+1)) := values i (Fin.cast hSize j)
    have hf (i : Fin 3) : Function.Injective (f i) := (hValues i).comp (Fin.cast_injective hSize)
    have hfImages : coordinateImages f = coordinateImages values := by
      funext i
      ext x
      simp only [coordinateImages,mem_image,mem_univ,true_and]
      exact ⟨fun ⟨j,h⟩ => ⟨Fin.cast hSize j,h⟩,
        fun ⟨j,h⟩ => ⟨Fin.cast hSize.symm j,by simpa [f] using h⟩⟩
    have hfSum : ∑ j, (f 0 j+f 1 j-f 2 j) = 0 := by
      have hReindex := Fintype.sum_equiv (finCongr hSize)
        (fun j => f 0 j+f 1 j-f 2 j) (fun j => values 0 j+values 1 j-values 2 j) (fun _ => rfl)
      exact hReindex.trans hSum
    let banned := (univ : Finset (Fin 3)).biUnion forbidden
    have hBan : banned.card ≤ tripleSize forbidden := card_biUnion_le
    have hForbid (i : Fin 3) (j : Fin (k+1)) : f i j ∈ banned :=
      mem_biUnion.mpr ⟨i,mem_univ _,hBlock i (enum i (Fin.cast hSize j)).property⟩
    have hN0 (j : Fin (k+1)) : f 0 j ≠ 0 := fun h =>
      hZero0 (h ▸ (enum 0 (Fin.cast hSize j)).property)
    have hN1 (j : Fin (k+1)) : f 1 j ≠ 0 := fun h =>
      hZero1 (h ▸ (enum 1 (Fin.cast hSize j)).property)
    have hfSupply (M : SignedMenu n) (hM : signedMenuCompatible M shifts) :
        ∃ choices : Finset (ZMod n), 10*banned.card +
          2*(requestConflicts (univ : Finset (Fin 6 × Fin (k+1))) (fun q => blockSitePart q.1) shifts).card < choices.card ∧
          ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i) := by
      obtain ⟨C,hC,hGood⟩ := hSupply M hM
      have hCount := request_conflicts_card_le (univ : Finset (Fin 6 × Fin (k+1)))
        (fun q => blockSitePart q.1) shifts D hShiftD
      rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hCount
      have hNum := hCount.trans_eq (show (6*(k+1))^2*D = (6*m)^2*D by rw [hSize])
      refine ⟨C,?_,hGood⟩
      exact (Nat.add_le_add (Nat.mul_le_mul_left 10 hBan) (Nat.mul_le_mul_left 2 hNum)).trans_lt hC
    obtain ⟨E,hE,hECard,hStandalone,hCombined⟩ := exists_placed_two_matchings f hK (by rwa [hSize]) hf
      hN0 hN1 hfSum available banned hForbid shifts hZero hShift hfSupply
    have hSet : ∀ i, E i ⊆ available i \ forbidden i := by
      intro i x hx
      obtain ⟨hA,hF⟩ := mem_sdiff.mp (hE i hx)
      exact mem_sdiff.mpr ⟨hA,fun h => hF (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩
    refine ⟨flipThird E,fun i => ?_,?_ ,(sum_matching_flip E).mpr hStandalone,?_⟩
    · have h := flipThird_mono hSet i
      rwa [flipThird_sdiff] at h
    · rw [flipThird_size,tripleSize,Fin.sum_univ_three,hECard,hECard,hECard,hSize]
      omega
    · have h := (sum_matching_flip _).mpr hCombined
      rwa [hfImages,hImages,flipThird_union,flipThird_involutive] at h

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Packing -/

section

/-! Pack the local two-matching blocks while tracking the total reserve cost. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]

private theorem tripleSize_union_le (A B : Triple G) :
    tripleSize (fun i => A i ∪ B i) ≤ tripleSize A+tripleSize B := by
  rw [tripleSize,tripleSize,tripleSize,← sum_add_distrib]
  exact sum_le_sum (fun i _ => card_union_le _ _)

/-- Each block is placed in the ambient parts outside the prescribed
forbidden sets and the sites used by previously placed blocks. -/
theorem pack_block_matchings (all : Finset J) (ambient forbidden : Triple G)
    (block : J → Triple G) (cost : J → ℕ) (budget : ℕ)
    (hBudget : tripleSize forbidden + ∑ j ∈ all, cost j ≤ budget)
    (hPlace : ∀ j ∈ all, ∀ F : Triple G, (∀ i, forbidden i ⊆ F i) → tripleSize F ≤ budget →
      ∃ E : Triple G, (∀ i, E i ⊆ ambient i \ F i) ∧ tripleSize E ≤ cost j ∧
        PerfectZeroSumMatching E ∧ PerfectZeroSumMatching (fun i => E i ∪ block j i)) :
    ∃ new : J → Triple G,
      (∀ j ∈ all, ∀ i, new j i ⊆ ambient i \ forbidden i) ∧
      (∀ i, Set.PairwiseDisjoint (all : Set J) (fun j => new j i)) ∧
      (∀ j ∈ all, PerfectZeroSumMatching (new j)) ∧
      (∀ j ∈ all, PerfectZeroSumMatching (fun i => new j i ∪ block j i)) ∧
        tripleSize (tripleUnion all new) ≤ ∑ j ∈ all, cost j := by
  classical
  induction all using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => ∅, by simp, by simp [Set.PairwiseDisjoint,Set.Pairwise],
      by simp,by simp,?_⟩
    simp [tripleUnion,tripleSize]
  | @insert j prev hj ih =>
    have hPrevBudget : tripleSize forbidden + ∑ b ∈ prev, cost b ≤ budget := by
      rw [sum_insert hj] at hBudget
      omega
    obtain ⟨new,hAmbient,hSeparate,hAlone,hWith,hCost⟩ := ih hPrevBudget
      (fun b hb => hPlace b (mem_insert_of_mem hb))
    let F : Triple G := fun i => forbidden i ∪ tripleUnion prev new i
    have hF : tripleSize F ≤ budget := (tripleSize_union_le _ _).trans
      ((Nat.add_le_add_left hCost _).trans hPrevBudget)
    obtain ⟨E,hE,hECost,hEAlone,hEWith⟩ :=
      hPlace j (mem_insert_self _ _) F (fun _ _ hx => mem_union_left _ hx) hF
    let updated := Function.update new j E
    have hAt : updated j = E := Function.update_self j E new
    have hRest (b : J) (hb : b ∈ prev) : updated b = new b :=
      Function.update_of_ne (fun h : b = j => hj (h ▸ hb)) E new
    have hCombined (i : Fin 3) : tripleUnion (insert j prev) updated i = E i ∪ tripleUnion prev new i := by
      rw [tripleUnion,biUnion_insert,hAt]
      congr 1
      exact biUnion_congr rfl (fun b hb => congrFun (hRest b hb) i)
    have hDisj (i : Fin 3) (b : J) (hb : b ∈ prev) : Disjoint (E i) (new b i) := by
      apply disjoint_left.mpr
      intro x hx hMember
      exact (mem_sdiff.mp (hE i hx)).2 (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hMember⟩))
    refine ⟨updated,?_,?_,?_,?_,?_⟩
    · intro b hb i
      rcases mem_insert.mp hb with rfl | hb
      · rw [hAt]
        intro x hx
        obtain ⟨hA,hF⟩ := mem_sdiff.mp (hE i hx)
        exact mem_sdiff.mpr ⟨hA,fun hf => hF (mem_union_left _ hf)⟩
      · rw [hRest b hb]
        exact hAmbient b hb i
    · intro i a ha b hb hne
      change Disjoint (updated a i) (updated b i)
      rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
      · exact (hne (ha'.trans hb'.symm)).elim
      · rw [ha',hAt,hRest b hb']
        exact hDisj i b hb'
      · rw [hb',hAt,hRest a ha']
        exact (hDisj i a ha').symm
      · rw [hRest a ha',hRest b hb']
        exact hSeparate i ha' hb' hne
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · rwa [hAt]
      · rw [hRest b hb]
        exact hAlone b hb
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simpa only [hAt] using hEWith
      · simpa only [hRest b hb] using hWith b hb
    · have hSet : tripleUnion (insert j prev) updated = (fun i => E i ∪ tripleUnion prev new i) :=
        funext hCombined
      rw [hSet,sum_insert hj]
      exact (tripleSize_union_le _ _).trans (Nat.add_le_add hECost hCost)

/-- Place a family of blocks with controlled total cost and use its partitions
to absorb every balanced subset of the reserve. -/
theorem pack_universal_absorber (all : Finset J) (ambient forbidden Aux R : Triple G)
    (block : J → Triple G) (cost : J → ℕ) (budget : ℕ)
    (hBudget : tripleSize forbidden + ∑ j ∈ all, cost j ≤ budget)
    (hBlocks : ∀ j i, block j i ⊆ forbidden i)
    (hAux : ∀ i, Aux i ⊆ ambient i \ R i)
    (hR : ∀ i, R i ⊆ forbidden i)
    (hPlace : ∀ j ∈ all, ∀ F : Triple G, (∀ i, forbidden i ⊆ F i) → tripleSize F ≤ budget →
      ∃ E : Triple G, (∀ i, E i ⊆ ambient i \ F i) ∧ tripleSize E ≤ cost j ∧
        PerfectZeroSumMatching E ∧ PerfectZeroSumMatching (fun i => E i ∪ block j i))
    (hPartition : ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
      ∃ selected ⊆ all, (∀ i, Set.PairwiseDisjoint (selected : Set J) (fun j => block j i)) ∧
        tripleUnion selected block = (fun i => Aux i ∪ S i)) :
    ∃ Abs : Triple G, (∀ i, Abs i ⊆ ambient i \ R i) ∧
      tripleSize Abs ≤ (∑ j ∈ all, cost j) + tripleSize Aux ∧
      ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
        PerfectZeroSumMatching (fun i => Abs i ∪ S i) := by
  classical
  obtain ⟨new,hAmbient,hSeparate,hAlone,hWith,hCost⟩ :=
    pack_block_matchings all ambient forbidden block cost budget hBudget hPlace
  let placed (j : J) (i : Fin 3) := if j ∈ all then new j i else ∅
  have hSame (j : J) (hj : j ∈ all) : placed j = new j := by
    funext i
    exact if_pos hj
  have hUnion : tripleUnion all placed = tripleUnion all new := by
    funext i
    exact biUnion_congr rfl (fun j hj => congrFun (hSame j hj) i)
  have hFresh (i : Fin 3) (j k : J) : Disjoint (placed j i) (block k i) := by
    by_cases hj : j ∈ all
    · rw [hSame j hj]
      apply disjoint_left.mpr
      intro x hx hb
      exact (mem_sdiff.mp (hAmbient j hj i hx)).2 (hBlocks k i hb)
    · simp [placed,hj]
  have hAbsorb := absorber_from_block_partitions all Aux R block placed
    (fun j hj => by rw [hSame j hj]; exact hAlone j hj)
    (fun j hj => by simpa only [hSame j hj] using hWith j hj)
    (fun i j hj k hk hne => by
      change Disjoint (placed j i) (placed k i)
      rw [hSame j hj,hSame k hk]
      exact hSeparate i hj hk hne)
    hFresh hPartition
  rw [hUnion] at hAbsorb
  refine ⟨(fun i => tripleUnion all new i ∪ Aux i),?_,?_,hAbsorb⟩
  · intro i x hx
    rcases mem_union.mp hx with hNew | hAux'
    · obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hNew
      obtain ⟨hA,hF⟩ := mem_sdiff.mp (hAmbient j hj i hx)
      exact mem_sdiff.mpr ⟨hA,fun hr => hF (hR i hr)⟩
    · exact hAux i hAux'
  · exact (tripleSize_union_le _ _).trans (Nat.add_le_add_right hCost _)

end Lax902677Proofs.CompactDense

end

/-! ## Exact Absorber Assembly -/

section

/-! Build one small absorber for all balanced subsets of a prescribed reserve. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

private theorem auxiliary_copy_coordinate_bound (L : ReserveRelationLibrary R)
    (u : L.Occurrence b × Bool) (hu : u ∈ L.occurrences b ×ˢ (univ : Finset Bool)) :
    |(L.copyCharge u).2.1| ≤ 1 ∧ |(L.copyCharge u).2.2| ≤ 1 := by
  obtain ⟨o,s⟩ := u
  have hO := (mem_product.mp hu).1
  have hAux := (mem_filter.mp hO).2
  generalize hName : (occurrenceTerm L.label L.coordinate o).1 = name
  change (occurrenceTerm L.label L.coordinate o).1.IsAuxiliary at hAux
  rw [hName] at hAux
  unfold ReserveRelationLibrary.copyCharge
  change |(signedCharge s (L.symbolCharge (occurrenceTerm L.label L.coordinate o).1)).2.1| ≤ 1 ∧
    |(signedCharge s (L.symbolCharge (occurrenceTerm L.label L.coordinate o).1)).2.2| ≤ 1
  rw [hName]
  cases name with
  | input x => exact hAux.elim
  | digit j x => cases s <;> norm_num [signedCharge,ReserveRelationLibrary.symbolCharge,
      ExactSymbol.expandedCharge,expandedToCharge,digitSymbol]
  | coordinate k x =>
    cases s <;> fin_cases k <;> norm_num [signedCharge,ReserveRelationLibrary.symbolCharge,
      ExactSymbol.expandedCharge,expandedToCharge,integerSymbol]

def reserveInitialForbidden (A raw R : Triple (ZMod n)) : Triple (ZMod n) :=
  fun i => R i ∪ (raw i \ A i)

def reserveBlockSizeBound (b : ℕ) : ℕ := 16*(b+3)+3

def reserveLibraryCost (L : ReserveRelationLibrary R) (b : ℕ) : ℕ :=
  8*(L.occurrences b ×ˢ (univ : Finset Bool)).card + (L.allBlocks b).card*(6*reserveBlockSizeBound b)

theorem build_reserve_absorber (A raw R : Triple (ZMod n)) (hR : ∀ i, R i ⊆ A i)
    (hRNonempty : 0 < (taggedVertices R).card) (hb : n < 2^b)
    (hZero0 : 0 ∉ A 0) (hZero1 : 0 ∉ A 1)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (D budget : ℕ)
    (hZeroShift : ∀ i j, 0 ∈ shifts i j) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hShiftD : ∀ i j, (shifts i j).card ≤ D) (hLarge : 8*reserveBlockSizeBound b < n)
    (hBudget : ∀ L : ReserveRelationLibrary R,
      tripleSize (reserveInitialForbidden A raw R)+reserveLibraryCost L b ≤ budget)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*budget+2*((6*reserveBlockSizeBound b)^2*D) < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ (flipThird raw) (signedMenuPart M i)) :
    ∃ Abs : Triple (ZMod n), (∀ i, Abs i ⊆ A i \ R i) ∧ tripleSize Abs ≤ budget ∧
      ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
        PerfectZeroSumMatching (fun i => Abs i ∪ S i) := by
  classical
  obtain ⟨L,hL⟩ := partitioned_reserve_physical_blocks R hRNonempty hb
  let I := L.occurrences b ×ˢ (univ : Finset Bool)
  let F := reserveInitialForbidden A raw R
  let K := reserveBlockSizeBound b
  let all := L.allBlocks b
  let cost (_ : L.BlockIndex b) := 6*K
  have hCostSum : (∑ j ∈ all, cost j) = all.card*(6*K) := by simp only [cost,sum_const]; rfl
  have hBudget' : tripleSize F+8*I.card+all.card*(6*K) ≤ budget := by
    have hh := hBudget L
    change tripleSize F+(8*I.card+all.card*(6*K)) ≤ budget at hh
    omega
  have hPack (u : L.Occurrence b × Bool) (hu : u ∈ I) (forbidden : Triple (ZMod n))
      (hForbid : tripleSize forbidden ≤ budget) :
      ∃ P : Triple (ZMod n), (∀ i, P i ⊆ raw i \ forbidden i) ∧ tripleSize P ≤ 8 ∧ blockCharge P=L.copyCharge u := by
    let avoid := (univ : Finset (Fin 3)).biUnion (flipThird forbidden)
    have hAvoid : avoid.card ≤ budget := (card_biUnion_le.trans_eq (flipThird_size forbidden)).trans hForbid
    generalize he : L.copyCharge u = c
    obtain ⟨z,x,y⟩ := c
    obtain ⟨hX,hY⟩ := auxiliary_copy_coordinate_bound L u hu
    rw [he] at hX hY
    change |x| ≤ 1 at hX
    change |y| ≤ 1 at hY
    have hAuxSupply (M : SignedMenu n) (hM : signedMenuCompatible M shifts) :
        ∃ choices : Finset (ZMod n), 10*avoid.card+2*(requestConflicts
          (univ : Finset (AuxRequest (2+x).toNat (2+y).toNat)) auxPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ flipThird raw (signedMenuPart M i) := by
      obtain ⟨choices,hCount,hGood⟩ := hSupply M hM
      have hx := abs_le.mp hX
      have hy := abs_le.mp hY
      have hSmall : (univ : Finset (AuxRequest (2+x).toNat (2+y).toNat)).card ≤ 8 := by
        simp only [card_univ,AuxRequest,AuxFree,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
        omega
      have hPairs := request_conflicts_card_le (univ : Finset (AuxRequest (2+x).toNat (2+y).toNat)) auxPart shifts D hShiftD
      have hM : 8 ≤ 6*K := by dsimp only [K,reserveBlockSizeBound]; omega
      have hPairCount := hPairs.trans (Nat.mul_le_mul_right D (Nat.pow_le_pow_left (hSmall.trans hM) 2))
      exact ⟨choices,(Nat.add_le_add (Nat.mul_le_mul_left 10 hAvoid) (Nat.mul_le_mul_left 2 hPairCount)).trans_lt hCount,hGood⟩
    obtain ⟨P,hP,hSub,hCount⟩ := exists_auxiliary_charge_from_signed_catalogue (flipThird raw) avoid shifts
      hZeroShift z x y hX hY hAuxSupply
    have hSub' (i : Fin 3) : P i ⊆ flipThird raw i \ flipThird forbidden i := by
      intro g hg
      obtain ⟨hA,hF⟩ := mem_sdiff.mp (hSub i hg)
      exact mem_sdiff.mpr ⟨hA,fun h => hF (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩
    refine ⟨flipThird P,fun i => ?_,(flipThird_size P).trans_le hCount,hP⟩
    have hh := flipThird_mono hSub' i
    rwa [flipThird_sdiff,flipThird_involutive,flipThird_involutive] at hh
  obtain ⟨pieces,hPlaced,hDisjoint,hSmall,hSize⟩ := pack_charged_pieces I raw F L.copyCharge blockCharge 8 budget
    (by omega) hPack
  let Aux := tripleUnion I pieces
  let occupied : Triple (ZMod n) := fun i => F i ∪ Aux i
  let block := L.physicalBlock b pieces
  let ambient : Triple (ZMod n) := fun i => A i ∩ raw i
  have hNew (i : Fin 3) : Aux i ⊆ ambient i \ R i := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hRaw,hNo⟩ := mem_sdiff.mp (hPlaced u hu i hx)
    have hIn : x ∈ A i := by
      by_contra hn
      exact hNo (mem_union_right _ (mem_sdiff.mpr ⟨hRaw,hn⟩))
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hIn,hRaw⟩,fun h => hNo (mem_union_left _ h)⟩
  have hAway (i : Fin 3) : Disjoint (Aux i) (R i) :=
    disjoint_left.mpr (fun x hx hR => (mem_sdiff.mp (hNew i hx)).2 hR)
  have hPhysical (j : L.BlockIndex b) (i : Fin 3) : block j i ⊆ Aux i ∪ R i :=
    L.physicalBlock_subset b pieces j i
  have hBlockF (j : L.BlockIndex b) (i : Fin 3) : block j i ⊆ occupied i := by
    intro x hx
    rcases mem_union.mp (hPhysical j i hx) with h | h
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_union_left _ h)
  have hBal := physical_reserve_blocks_balanced L hb pieces hDisjoint hAway (fun u hu => (hSmall u hu).2)
  have hBound (j : L.BlockIndex b) : tripleSize (block j) ≤ K :=
    L.physicalBlock_size_le b pieces (fun u hu => (hSmall u hu).1) j
  have hP (j : L.BlockIndex b) (hj : j ∈ all) (G : Triple (ZMod n))
      (hGF : ∀ i, occupied i ⊆ G i) (hG : tripleSize G ≤ budget) :
      ∃ E : Triple (ZMod n), (∀ i, E i ⊆ ambient i \ G i) ∧ tripleSize E ≤ cost j ∧
        PerfectZeroSumMatching E ∧ PerfectZeroSumMatching (fun i => E i ∪ block j i) := by
    have hPart (i : Fin 3) : ((block j i).card) ≤ K := by
      exact (single_le_sum (f := fun i => (block j i).card) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hBound j)
    have hAllA (i : Fin 3) : block j i ⊆ A i := by
      intro x hx
      rcases mem_union.mp (hPhysical j i hx) with h | h
      · exact (mem_inter.mp (mem_sdiff.mp (hNew i h)).1).1
      · exact hR i h
    have hOld : ∀ i, flipThird (block j) i ⊆ flipThird G i := by
      exact flipThird_mono (fun i => (hBlockF j i).trans (hGF i))
    have hFresh (i : Fin 3) : F i ⊆ G i :=
      fun _ hx => hGF i (mem_union_left _ hx)
    obtain ⟨E,hE,hECost,hEO,hEB⟩ := place_balanced_block_from_menu (flipThird raw) (flipThird G)
      (block j) (hBal j hj) (fun h => hZero0 (hAllA 0 h)) (fun h => hZero1 (hAllA 1 h)) hOld
      ((Nat.mul_le_mul_left 8 (hPart 0)).trans_lt hLarge) shifts D hZeroShift hShift hShiftD (fun M hM => by
        obtain ⟨C,hC,hGood⟩ := hSupply M hM
        rw [flipThird_size]
        exact ⟨C,(Nat.add_le_add (Nat.mul_le_mul_left 10 hG) (Nat.mul_le_mul_left 2
          (Nat.mul_le_mul_right D (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (hPart 0)) 2)))).trans_lt hC,hGood⟩)
    refine ⟨E,fun i x hx => ?_,hECost.trans (Nat.mul_le_mul_left 6 (hPart 0)),hEO,hEB⟩
    have hEi := hE i hx
    rw [flipThird_involutive,flipThird_involutive] at hEi
    obtain ⟨hRaw,hNo⟩ := mem_sdiff.mp hEi
    have hA : x ∈ A i := by
      by_contra ha
      exact hNo (hFresh i (mem_union_right _ (mem_sdiff.mpr ⟨hRaw,ha⟩)))
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hA,hRaw⟩,hNo⟩
  have hOccupied : tripleSize occupied+∑ j ∈ all, cost j ≤ budget := by
    have hUnion : tripleSize occupied ≤ tripleSize F+tripleSize Aux := by
      rw [tripleSize,tripleSize,tripleSize,← sum_add_distrib]
      exact sum_le_sum (fun i _ => card_union_le _ _)
    rw [hCostSum]
    change tripleSize Aux ≤ I.card*8 at hSize
    omega
  obtain ⟨Abs,hAbs,hCard,hMatch⟩ := pack_universal_absorber all ambient occupied Aux R block cost budget
    hOccupied hBlockF hNew (fun i x hx => mem_union_left _ (mem_union_left _ hx))
    hP (hL pieces hDisjoint hAway)
  refine ⟨Abs,fun i => (hAbs i).trans (sdiff_subset_sdiff inter_subset_left subset_rfl),?_,hMatch⟩
  rw [hCostSum] at hCard
  change tripleSize Aux ≤ I.card*8 at hSize
  omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Cost Scale -/

section

/-! The library and all its fresh vertices fit inside the asymptotic reserve budget. -/

open Finset Filter
open scoped BigOperators Topology

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

theorem reserve_library_cost_polynomial {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (digits q : ℕ) (hq : 1 ≤ q) (hDigit : digits ≤ q) (hDepth : L.d ≤ q) :
    reserveLibraryCost L digits ≤ 10^12*(taggedVertices R).card*q^7 := by
  let r := (taggedVertices R).card
  let J := 2^L.d*(2+digits+L.d*(2+digits))
  let N := 2*(digits+3)
  let F := 16*((2+digits)*(1+2*L.d))
  have hN : N ≤ 8*q := by dsimp only [N]; omega
  have hD : 2+digits ≤ 3*q := by omega
  have hDF : 1+2*L.d ≤ 3*q := by omega
  have hF : F ≤ 144*q^2 := by
    calc
      _ ≤ 16*((3*q)*(3*q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hD hDF)
      _ = _ := by ring
  have hPow : 2^L.d ≤ 2*r := by
    simpa only [ReserveMarking.card_cube] using L.bounded_size
  have hJ : J ≤ 12*r*q^2 := by
    calc
      _ = 2^L.d*((2+digits)*(1+L.d)) := by unfold J; ring
      _ ≤ (2*r)*((3*q)*(2*q)) := Nat.mul_le_mul hPow (Nat.mul_le_mul hD (by omega))
      _ = _ := by ring
  have hK : reserveBlockSizeBound digits ≤ 67*q := by unfold reserveBlockSizeBound; omega
  let O := (L.occurrences digits).card
  let T := (L.tokens digits).card
  let A := (L.allBlocks digits).card
  have hT : T ≤ 192*r*q^2 := calc
    _ ≤ 16*J := L.tokens_card_le digits
    _ ≤ 16*(12*r*q^2) := Nat.mul_le_mul_left _ hJ
    _ = _ := by ring
  have hO : O ≤ 1536*r*q^3 := calc
    _ ≤ N*(16*J) := L.occurrences_card_le digits
    _ ≤ (8*q)*(16*(12*r*q^2)) := Nat.mul_le_mul hN (Nat.mul_le_mul_left _ hJ)
    _ = _ := by ring
  have h2to6 : r*q^2 ≤ r*q^6 := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hq (by decide))
  have h3to7 : r*q^3 ≤ r*q^7 := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hq (by decide))
  have hA : A ≤ 1770000*r*q^6 := calc
    _ ≤ T+O*(N*F) := L.allBlocks_card_le digits
    _ ≤ 192*(r*q^2)+(1536*r*q^3)*((8*q)*(144*q^2)) := by
      rw [← mul_assoc (192 : ℕ) r]
      exact Nat.add_le_add hT (Nat.mul_le_mul hO (Nat.mul_le_mul hN hF))
    _ ≤ 192*(r*q^6)+(1536*r*q^3)*((8*q)*(144*q^2)) := Nat.add_le_add_right (Nat.mul_le_mul_left 192 h2to6) _
    _ = (192+1536*8*144)*(r*q^6) := by ring
    _ ≤ _ := by rw [mul_assoc (1770000 : ℕ) r]; exact Nat.mul_le_mul_right _ (by decide)
  unfold reserveLibraryCost
  rw [card_product,card_univ,Fintype.card_bool]
  change 8*(O*2)+A*(6*reserveBlockSizeBound digits) ≤ _
  calc
    _ ≤ 8*((1536*r*q^3)*2)+(1770000*r*q^6)*(6*(67*q)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hO))
        (Nat.mul_le_mul hA (Nat.mul_le_mul_left _ hK))
    _ = 24576*(r*q^3)+(1770000*r*q^6)*(6*(67*q)) := by ring
    _ ≤ 24576*(r*q^7)+(1770000*r*q^6)*(6*(67*q)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h3to7) _
    _ = (24576+1770000*6*67)*(r*q^7) := by ring
    _ ≤ _ := by rw [mul_assoc (10^12 : ℕ) r]; exact Nat.mul_le_mul_right _ (by decide)

theorem eventually_binary_capacity {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 6*n < 2^⌈(n : ℝ)^a⌉₊ := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_polynomial_exp_small 1 ha hLog (show (0 : ℝ) < 1/6 by norm_num)] with n hTail
  rw [pow_one,show -Real.log 2*(n : ℝ)^a = -(Real.log 2*(n : ℝ)^a) by ring,
    Real.exp_neg] at hTail
  have hBound : 6*(n : ℝ) < Real.exp (Real.log 2*(n : ℝ)^a) := by
    have h := (mul_inv_lt_iff₀ (Real.exp_pos _)).mp hTail
    linarith
  have hRound : (n : ℝ)^a ≤ (⌈(n : ℝ)^a⌉₊ : ℝ) := Nat.le_ceil _
  have hExpo := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hRound hLog.le)
  have hCast : Real.exp (Real.log 2*(⌈(n : ℝ)^a⌉₊ : ℝ)) = (2 : ℝ)^⌈(n : ℝ)^a⌉₊ := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hCast] at hExpo
  exact_mod_cast hBound.trans_le hExpo

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Reserve Budget -/

section

/-! At the dense exponents a reserved family costs less than the permitted changes. -/

open Finset Filter
open scoped BigOperators Topology symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

theorem eventually_scaled_rpow_lt (C : ℝ) {u v : ℝ} (hUV : u < v) :
    ∀ᶠ n : ℕ in atTop, C*(n : ℝ)^u < (n : ℝ)^v := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hGap : 0 < v-u := sub_pos.mpr hUV
  have hDom : ∀ᶠ n : ℕ in atTop, C < (n : ℝ)^(v-u) :=
    ((tendsto_rpow_atTop hGap).comp hN).eventually (eventually_gt_atTop C)
  filter_upwards [hDom,eventually_ge_atTop (1:ℕ)] with n hDom hn
  have hP : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := mul_lt_mul_of_pos_right hDom (Real.rpow_pos_of_pos hP u)
  rwa [← Real.rpow_add hP,sub_add_cancel] at h

set_option maxHeartbeats 700000 in
theorem eventually_exact_reserve_budget {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A raw R : Triple (ZMod n)),
      (∀ i, (R i).card = denseExactReserveSize n b) →
      (∀ i, ((raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) →
      let digits := ⌈(n : ℝ)^b⌉₊
      let budget := ⌊(n : ℝ)^(1-25*b)⌋₊
      n < 2^digits ∧ 8*reserveBlockSizeBound digits < n ∧
      ((10*budget+2*((6*reserveBlockSizeBound digits)^2*D) : ℕ) : ℝ) < (n : ℝ)^(1-15*b) ∧
      ∀ L : ReserveRelationLibrary R,
        tripleSize (reserveInitialForbidden A raw R)+reserveLibraryCost L digits ≤ budget := by
  have hDom1 := eventually_scaled_rpow_lt 1100 (show b<1 by linarith)
  have hDom2 := eventually_scaled_rpow_lt (10+2000000*(D : ℝ)) (show 1-25*b < 1-15*b by linarith)
  have hDom3 := eventually_scaled_rpow_lt (4*10^14+6) (show 1-33*b < 1-25*b by linarith)
  filter_upwards [eventually_binary_capacity hb,hDom1,hDom2,hDom3,eventually_ge_atTop (1:ℕ)] with
    n hPow hSize hMenu hDom hn
  intro inst A raw R hR hClose digits budget
  let N : ℝ := n
  let Y := N^b
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN₀ : 0 < N := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hN hb.le
  have hQ : (digits : ℝ) ≤ 2*Y := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Y by positivity)
    change (digits : ℝ) < Y+1 at h
    linarith
  have hQ₁ : 1 ≤ digits := by
    have h := hY.trans (Nat.le_ceil Y)
    exact_mod_cast h
  have hK : (reserveBlockSizeBound digits : ℝ) ≤ 83*Y := by
    unfold reserveBlockSizeBound
    push_cast
    linarith
  have hBudget : (budget : ℝ) ≤ N^(1-25*b) := Nat.floor_le (by positivity)
  have hKF : (8*reserveBlockSizeBound digits : ℝ) < N := by
    calc
      _ ≤ 1100*Y := by linarith
      _ < _ := by simpa [Y,N,Real.rpow_one] using hSize
  change (8*reserveBlockSizeBound digits : ℝ) < (n : ℝ) at hKF
  refine ⟨(show n ≤ 6*n by omega).trans_lt hPow,by exact_mod_cast hKF,?_,?_⟩
  · have hSq := pow_le_pow_left₀ (show 0 ≤ 6*(reserveBlockSizeBound digits : ℝ) by positivity)
      (show 6*(reserveBlockSizeBound digits : ℝ) ≤ 498*Y by linarith) 2
    have hScale : Y^2 ≤ N^(1-25*b) := by
      dsimp only [Y]
      rw [← Real.rpow_natCast (N^b) (2:ℕ),← Real.rpow_mul hN₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
    have hS : (6*(reserveBlockSizeBound digits : ℝ))^2 ≤ 10^6*N^(1-25*b) := by
      refine hSq.trans ?_
      rw [mul_pow]
      exact mul_le_mul (by norm_num) hScale (by positivity) (by positivity)
    push_cast
    have hMul := mul_le_mul_of_nonneg_right hS (show 0 ≤ (D : ℝ) by positivity)
    calc
      _ ≤ 10*N^(1-25*b)+2*((10^6*N^(1-25*b))*(D : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hBudget (by norm_num))
          (mul_le_mul_of_nonneg_left hMul (by norm_num))
      _ = (10+2000000*(D : ℝ))*N^(1-25*b) := by ring
      _ < _ := hMenu
  · intro L
    have hRSize : (taggedVertices R).card = 3*denseExactReserveSize n b := by
      rw [card_taggedVertices,tripleSize,Fin.sum_univ_three,hR,hR,hR]
      omega
    have hRCard : ((taggedVertices R).card : ℝ) ≤ 3*N^(1-40*b) := by
      rw [hRSize,Nat.cast_mul,Nat.cast_ofNat,denseExactReserveSize]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num)
    have hCyclic : 2^L.d ≤ 6*n := by
      have h := L.bounded_size
      rw [ReserveMarking.card_cube] at h
      have hCard (i : Fin 3) : (R i).card ≤ n := by
        simpa only [card_univ,ZMod.card] using card_le_card (subset_univ (R i))
      rw [card_taggedVertices,tripleSize,Fin.sum_univ_three] at h
      linarith [hCard 0,hCard 1,hCard 2]
    have hDepth : L.d ≤ digits := by
      by_contra! h
      have hPow' : 6*n < 2^digits := hPow
      exact hCyclic.not_gt (hPow'.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) h))
    have hCost : (reserveLibraryCost L digits : ℝ) ≤ 4*10^14*N^(1-33*b) := by
      have hCost' := reserve_library_cost_polynomial L digits digits hQ₁ le_rfl hDepth
      have hCast : (reserveLibraryCost L digits : ℝ) ≤ 10^12*((taggedVertices R).card : ℝ)*(digits : ℝ)^7 := by
        exact_mod_cast hCost'
      calc
        _ ≤ 10^12*(3*N^(1-40*b))*(2*Y)^7 := hCast.trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hRCard (by positivity))
            (pow_le_pow_left₀ (by positivity) hQ 7) (by positivity) (by positivity))
        _ = (3*2^7*10^12)*N^(1-33*b) := by
          dsimp only [Y]
          rw [mul_pow,← Real.rpow_natCast (N^b) (7:ℕ),← Real.rpow_mul hN₀.le]
          have hProd : N^(1-40*b)*N^(b*(7:ℝ)) = N^(1-33*b) := by
            rw [← Real.rpow_add hN₀]; congr 1; ring
          norm_num at hProd ⊢
          calc
            _ = (3*2^7*10^12)*(N^(1-40*b)*N^(b*7)) := by ring
            _ = _ := by rw [hProd]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hSetup : (tripleSize (reserveInitialForbidden A raw R) : ℝ) ≤ 6*N^(1-33*b) := by
      have hThin (i : Fin 3) : ((R i).card : ℝ) ≤ N^(1-33*b) := by
        rw [hR i,denseExactReserveSize]
        exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      have hSdiff (i : Fin 3) : (((raw i \ A i).card : ℕ) : ℝ) ≤ N^(1-33*b) := by
        have hSub : ((raw i \ A i).card : ℝ) ≤ (raw i ∆ A i).card :=
          by exact_mod_cast card_le_card (symmDiff_subset_sdiff (s := raw i) (t := A i))
        exact hSub.trans ((hClose i).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
      rw [tripleSize,Fin.sum_univ_three]
      push_cast
      have hi (i : Fin 3) : ((reserveInitialForbidden A raw R i).card : ℝ) ≤ 2*N^(1-33*b) := by
        have hUnion : ((reserveInitialForbidden A raw R i).card : ℝ) ≤ (R i).card+(raw i \ A i).card :=
          by exact_mod_cast card_union_le (R i) (raw i \ A i)
        linarith [hThin i,hSdiff i]
      linarith [hi 0,hi 1,hi 2]
    apply Nat.le_floor
    push_cast
    linarith

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact From Absorber -/

section

/-! Reduce the exact matching problem to a small absorber and the raw random statistics. -/

open Finset Filter
open scoped BigOperators symmDiff ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

theorem eventually_exact_from_small_absorbers {b : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A Raw : CyclicParts n) (s m : ℕ),
      let B := (n : ℝ)^(1-25*b)
      BalancedZero A → (0 : ZMod n) ∉ A 0 → (0 : ZMod n) ∉ A 1 →
      (A 0).card = s → m ≤ n →
      (n : ℝ)^(1-b)/2+2*B ≤ s → (s : ℝ) ≤ 2*(n : ℝ)^(1-b) →
      (∀ i, ((A i ∆ Raw i).card : ℝ) ≤ B) →
      (∀ i, |((Raw i).card : ℝ)-m| ≤ B) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) →
        |((pairsFor Raw j k a).card : ℝ)-targetDegree n m| ≤ B) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (Raw i) x : ℂ)) a‖ ≤ B) →
      (n : ℝ)^(1-2*b)/8 + 3*B ≤ targetDegree n m →
      (∀ R : CyclicParts n, (∀ i, R i ⊆ A i) →
        (∀ i, (R i).card = denseExactReserveSize n b) →
        ∃ Abs : CyclicParts n, (∀ i, Abs i ⊆ A i \ R i) ∧ (∀ i, ((Abs i).card : ℝ) ≤ B) ∧
          ∀ S : CyclicParts n, BalancedZero S → (∀ i, S i ⊆ R i) →
            PerfectZeroSumMatching (fun i => Abs i ∪ S i)) →
      PerfectZeroSumMatching A := by
  filter_upwards [eventually_exact_from_reserve hb hbMax (show (0 : ℝ) ≤ 15 by norm_num),
    eventually_has_pair_reserve hb hbMax, eventually_ge_atTop (1 : ℕ)] with n hFinish hRes hn
  intro inst A Raw s m B hBal hZero₁ hZero₂ hSize hm hSLo hSHi hClose hRawCard hRawPairs hRawFour hD hBuild
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hCards (i : Fin 3) : (A i).card = s := (hBal.1 i).trans hSize
  have hPairs (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : ZMod n)
      (ha : a ≠ 0 ∨ i = 2) : (n : ℝ)^(1-2*b)/8 ≤ (pairsFor A j k a).card := by
    have hh := (abs_le.mp (pairsFor_card_change A Raw j k a)).1
    have hl := (abs_le.mp (hRawPairs i j k hij hik hjk a ha)).1
    linarith [hClose j,hClose k]
  have hSLo' : (n : ℝ)^(1-b)/2 ≤ s := by linarith
  obtain ⟨R,hRSub,hRCard,hFans⟩ := hRes A s hCards hSLo' hSHi hPairs
  obtain ⟨Abs,hAbsSub,hAbsCard,hAbsorbs⟩ := hBuild R hRSub hRCard
  have hAbsSub' (i : Fin 3) : Abs i ⊆ A i := (hAbsSub i).trans sdiff_subset
  have hRSub' (i : Fin 3) : R i ⊆ A i \ Abs i := by
    intro x hx
    exact mem_sdiff.mpr ⟨hRSub i hx,fun hAbs => (mem_sdiff.mp (hAbsSub i hAbs)).2 hx⟩
  have hThin (i : Fin 3) : ((R i).card : ℝ) ≤ B := by
    rw [hRCard i,denseExactReserveSize]
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  let Remain : CyclicParts n := fun i => (A i \ Abs i) \ R i
  have hRemainCards (i : Fin 3) : (Remain i).card = (Remain 0).card := by
    have hAbsPerfect : PerfectZeroSumMatching Abs := by
      simpa using hAbsorbs (fun _ => ∅) ⟨fun _ => rfl,by simp⟩ (fun _ => empty_subset _)
    have hEqCard (i : Fin 3) : (Abs i).card = (Abs 0).card := by
      obtain ⟨M,hM,rfl⟩ := exists_matching_of_perfect hAbsPerfect
      exact hM.balanced.1 i
    change ((A i \ Abs i) \ R i).card = ((A 0 \ Abs 0) \ R 0).card
    rw [card_sdiff_of_subset (hRSub' i), card_sdiff_of_subset (hRSub' 0),
      card_sdiff_of_subset (hAbsSub' i), card_sdiff_of_subset (hAbsSub' 0),
      hCards i, hCards 0, hEqCard i, hRCard i, hRCard 0]
  have hDeleted (i : Fin 3) : ((Remain i ∆ A i).card : ℝ) ≤ 2*B := by
    have hSub : Remain i ∆ A i ⊆ Abs i ∪ R i := by
      intro x hx
      rcases mem_symmDiff.mp hx with ⟨hRemain,hNoA⟩ | ⟨hA,hNoRemain⟩
      · exact (hNoA (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hRemain).1).1).elim
      · by_cases hAbs : x ∈ Abs i
        · exact mem_union_left _ hAbs
        · by_cases hR : x ∈ R i
          · exact mem_union_right _ hR
          · exact (hNoRemain (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hA,hAbs⟩,hR⟩)).elim
    have hBound : ((Remain i ∆ A i).card : ℝ) ≤ (Abs i).card+(R i).card := by
      exact_mod_cast (card_le_card hSub).trans (card_union_le _ _)
    linarith [hAbsCard i,hThin i]
  have hRemainSize : (n : ℝ)^(1-b)/2 ≤ (Remain 0).card := by
    have hLoss := (abs_le.mp ((abs_card_sub_le_symmDiff (Remain 0) (A 0)).trans (hDeleted 0))).1
    rw [hSize] at hLoss
    linarith
  have hRemainClose (i : Fin 3) : ((Remain i ∆ Raw i).card : ℝ) ≤ 3*B := by
    have hh : ((Remain i ∆ Raw i).card : ℝ) ≤ (Remain i ∆ A i).card+(A i ∆ Raw i).card := by
      exact_mod_cast (card_le_card (symmDiff_triangle (Remain i) (A i) (Raw i))).trans (card_union_le _ _)
    linarith [hDeleted i,hClose i]
  have hN : (Remain 0).card ≤ n := by simpa only [card_univ,ZMod.card] using card_le_card (subset_univ (Remain 0))
  have hNoZero (i : Fin 3) (hi : 0 ∉ A i) : 0 ∉ Remain i := fun h => hi (sdiff_subset (sdiff_subset h))
  obtain ⟨hDeg,hFour⟩ := exact_statistics_after_change Remain Raw hN hm hRemainCards hRemainClose
    hRawCard hRawPairs hRawFour (hNoZero 0 hZero₁) (hNoZero 1 hZero₂)
  apply hFinish A Abs R (denseExactReserveSize n b) hBal hZero₁ hZero₂ hAbsSub' hRSub' hRCard hAbsorbs
    hRemainSize _ _ hFans
  · intro i x hx
    exact (hDeg i x hx).trans (by change 3*B+4*(3*B) ≤ 15*B; linarith)
  · intro i a ha
    exact (hFour i a ha).trans (by change B+3*B ≤ 15*B; linarith)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact From Menus -/

section

/-! The raw matching statistics and the signed affine catalogue imply exact matching after small changes. -/

open Finset Filter
open scoped BigOperators symmDiff ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige WeightedGreedy

noncomputable section

theorem eventually_exact_from_signed_menus {b : ℝ} (hb : 0 < b) (hbMax : b ≤ 1/10000) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ (A Raw : CyclicParts n) (s m : ℕ),
      let B := (n : ℝ)^(1-25*b)
      BalancedZero A → (0 : ZMod n) ∉ A 0 → (0 : ZMod n) ∉ A 1 →
      (A 0).card = s → m ≤ n →
      (n : ℝ)^(1-b)/2+2*B ≤ s → (s : ℝ) ≤ 2*(n : ℝ)^(1-b) →
      (∀ i, ((Raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) →
      (∀ i, |((Raw i).card : ℝ)-m| ≤ B) →
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n,
        (a ≠ 0 ∨ i = 2) →
        |((pairsFor Raw j k a).card : ℝ)-targetDegree n m| ≤ B) →
      (∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (Raw i) x : ℂ)) a‖ ≤ B) →
      (n : ℝ)^(1-2*b)/8 + 3*B ≤ targetDegree n m →
      ∀ shifts : Fin 3 → Fin 3 → Finset (ZMod n),
      (∀ i j, 0 ∈ shifts i j) → (∀ i j, shifts i j ⊆ blockPartShifts n i j) →
      (∀ i j, (shifts i j).card ≤ D) →
      (∀ M : SignedMenu n, signedMenuCompatible M shifts →
        ∃ choices : Finset (ZMod n), (n : ℝ)^(1-15*b) < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ (flipThird Raw) (signedMenuPart M i)) →
      PerfectZeroSumMatching A := by
  have hBig : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ)^(1-40*b) := by
    have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    exact ((tendsto_rpow_atTop (by linarith : 0 < 1-40*b)).comp hN).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_exact_from_small_absorbers hb hbMax,eventually_exact_reserve_budget hb hbMax D,
    hBig,eventually_ge_atTop (1:ℕ)] with n hFinish hBudget hBig hn
  intro inst A Raw s m B hBal hZero0 hZero1 hSize hm hSLo hSHi hClose hCard hPair hFour hD
    shifts hZeroShift hShift hShiftD hSupply
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hClose' (i : Fin 3) : ((A i ∆ Raw i).card : ℝ) ≤ B := by
    rw [symmDiff_comm]
    exact (hClose i).trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
  apply hFinish A Raw s m hBal hZero0 hZero1 hSize hm hSLo hSHi hClose' hCard hPair hFour hD
  intro R hR hSizeR
  have hPos : 0 < (taggedVertices R).card := by
    have hReserve : 1 ≤ denseExactReserveSize n b := by
      unfold denseExactReserveSize
      apply Nat.le_floor
      simpa only [Nat.cast_one] using hBig
    rw [card_taggedVertices,tripleSize,Fin.sum_univ_three,hSizeR,hSizeR,hSizeR]
    omega
  obtain ⟨hDigits,hLarge,hMenuBound,hCost⟩ := hBudget A Raw R hSizeR hClose
  obtain ⟨Abs,hSub,hSize,hAbsorb⟩ :=
    build_reserve_absorber A Raw R hR hPos hDigits hZero0 hZero1 shifts D _ hZeroShift hShift hShiftD
      hLarge hCost (fun M hM => by
        obtain ⟨C,hC,hUsed⟩ := hSupply M hM
        exact ⟨C,by exact_mod_cast hMenuBound.trans hC,hUsed⟩)
  refine ⟨Abs,hSub,fun i => ?_,hAbsorb⟩
  have hPart := (single_le_sum (f := fun j => (Abs j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hSize
  have hPart' : ((Abs i).card : ℝ) ≤ ⌊(n : ℝ)^(1-25*b)⌋₊ := by exact_mod_cast hPart
  exact hPart'.trans (Nat.floor_le (by positivity))

end

end Lax902677Proofs.CompactDense

end
