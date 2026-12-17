import Lax902677Proofs.Core.ExactBlockAssembly
import Lax902677Proofs.Core.ExactCharge
import Lax902677Proofs.Core.ExactLibraryPartition
import Lax902677Proofs.Core.ExactPerturbation
import Lax902677Proofs.Core.ExactRelationTable

/-! ## Exact Physical Partition -/

section

/-! Lift the symbolic reserve partitions to actual tagged vertices. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.allBlocks (L : ReserveRelationLibrary R) (b : ℕ) : Finset (L.BlockIndex b) :=
  (L.tokens b).image Sum.inl ∪ (((L.occurrences b) ×ˢ (L.occurrences b)).filter (fun pq =>
    (occurrenceTerm L.label L.coordinate pq.1).1 = (occurrenceTerm L.label L.coordinate pq.2).1)).image Sum.inr

def ReserveRelationLibrary.inputPiece (L : ReserveRelationLibrary R) (b : ℕ)
    (j : L.BlockIndex b) (i : Fin 3) : Finset (ZMod n) :=
  (R i).filter (fun x => ∃ v : taggedVertices R, v.val = (i,x) ∧ j = Sum.inl (L.inputToken b v))

def ReserveRelationLibrary.physicalBlock (L : ReserveRelationLibrary R) (b : ℕ)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n)) (j : L.BlockIndex b) (i : Fin 3) : Finset (ZMod n) :=
  tripleUnion ((L.auxiliaryBlock b j) ∩ (L.occurrences b ×ˢ univ)) pieces i ∪ L.inputPiece b j i

theorem ReserveRelationLibrary.physicalBlock_subset (L : ReserveRelationLibrary R) (b : ℕ)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n)) (j : L.BlockIndex b) (i : Fin 3) :
    L.physicalBlock b pieces j i ⊆ tripleUnion (L.occurrences b ×ˢ univ) pieces i ∪ R i := by
  intro x hx
  rcases mem_union.mp hx with hAux | hInput
  · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hAux
    exact mem_union_left _ (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩)
  · exact mem_union_right _ ((mem_filter.mp hInput).1)

theorem partitioned_reserve_physical_blocks (R : Triple (ZMod n)) (hR : 0 < (taggedVertices R).card)
    {b : ℕ} (hb : n < 2^b) :
    ∃ L : ReserveRelationLibrary R, ∀ (pieces : L.Occurrence b × Bool → Triple (ZMod n)),
      (∀ i, Set.PairwiseDisjoint (↑(L.occurrences b ×ˢ (univ : Finset Bool)) : Set (L.Occurrence b × Bool))
        (fun u => pieces u i)) →
      (∀ i, Disjoint (tripleUnion (L.occurrences b ×ˢ univ) pieces i) (R i)) →
      ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
        ∃ chosen ⊆ L.allBlocks b,
          (∀ i, Set.PairwiseDisjoint (chosen : Set (L.BlockIndex b)) (fun j => L.physicalBlock b pieces j i)) ∧
          tripleUnion chosen (L.physicalBlock b pieces) =
            (fun i => tripleUnion (L.occurrences b ×ˢ univ) pieces i ∪ S i) := by
  classical
  obtain ⟨L,hL⟩ := exists_partitioning_reserve_library R hR hb
  refine ⟨L,fun pieces hDisj hAway S hS hSub => ?_⟩
  obtain ⟨chosen,hRows,hPairs,hInputs,hAuxDisj,hAuxCover⟩ := hL S hS hSub
  let copies := L.occurrences b ×ˢ (univ : Finset Bool)
  have hChosen : chosen ⊆ L.allBlocks b := by
    intro j hj
    cases j with
    | inl t => exact mem_union_left _ (mem_image_of_mem _ (hRows t hj))
    | inr pq =>
      obtain ⟨p,q⟩ := pq
      obtain ⟨hp,hq,hs⟩ := hPairs p q hj
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hs⟩))
  have hInputsInS (j : L.BlockIndex b) (hj : j ∈ chosen) (i : Fin 3) {x : ZMod n}
      (hx : x ∈ L.inputPiece b j i) : x ∈ S i := by
    obtain ⟨_,v,hv,rfl⟩ := mem_filter.mp hx
    have hS' := (hInputs v).mp hj
    rw [hv,mem_taggedVertices] at hS'
    exact hS'
  refine ⟨chosen,hChosen,fun i j hj l hl hne => ?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hx'
    rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hx' with h2 | h2
    · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h1
      obtain ⟨v,hv,hx'⟩ := mem_biUnion.mp h2
      have hE : u = v := by
        by_contra hUV
        exact disjoint_left.mp (hDisj i (mem_inter.mp hu).2 (mem_inter.mp hv).2 hUV) hx hx'
      subst v
      exact disjoint_left.mp (hAuxDisj hj hl hne) (mem_inter.mp hu).1 (mem_inter.mp hv).1
    · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h1
      exact disjoint_left.mp (hAway i) (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩) (mem_filter.mp h2).1
    · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp (hAway i) (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩) (mem_filter.mp h1).1
    · obtain ⟨_,v,hv,he⟩ := mem_filter.mp h1
      obtain ⟨_,w,hw,he'⟩ := mem_filter.mp h2
      have hV : v = w := Subtype.ext (hv.trans hw.symm)
      exact hne (he.trans (hV ▸ he').symm)
  · funext i
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h
        exact mem_union_left _ (mem_biUnion.mpr ⟨u,(mem_inter.mp hu).2,hx⟩)
      · exact mem_union_right _ (hInputsInS j hj i h)
    · intro hx
      rcases mem_union.mp hx with h | h
      · obtain ⟨u,hu,hx⟩ := mem_biUnion.mp h
        have hu' : u ∈ chosen.biUnion (L.auxiliaryBlock b) := hAuxCover ▸ hu
        obtain ⟨j,hj,hU⟩ := mem_biUnion.mp hu'
        exact mem_biUnion.mpr ⟨j,hj,mem_union_left _ (mem_biUnion.mpr ⟨u,mem_inter.mpr ⟨hU,hu⟩,hx⟩)⟩
      · let v : taggedVertices R := ⟨(i,x),(mem_taggedVertices _ _ _).mpr (hSub i h)⟩
        let j : L.BlockIndex b := Sum.inl (L.inputToken b v)
        have hj : j ∈ chosen := (hInputs v).mpr ((mem_taggedVertices _ _ _).mpr h)
        exact mem_biUnion.mpr ⟨j,hj,mem_union_right _ (mem_filter.mpr ⟨hSub i h,v,rfl,rfl⟩)⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Charge Assembly -/

section

/-! Add charges across disjoint fresh pieces. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]

theorem blockCharge_tripleUnion (indices : Finset J) (pieces : J → Triple G)
    (hDisj : ∀ i, Set.PairwiseDisjoint (indices : Set J) (fun j => pieces j i)) :
    blockCharge (tripleUnion indices pieces) = ∑ j ∈ indices, blockCharge (pieces j) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    rw [sum_empty,blockCharge_eq]
    simp [tripleUnion]
  | @insert j prior hj ih =>
    have hPrior (i : Fin 3) : Set.PairwiseDisjoint (prior : Set J) (fun j => pieces j i) :=
      fun x hx y hy hne => hDisj i (mem_insert_of_mem hx) (mem_insert_of_mem hy) hne
    have hFresh (i : Fin 3) : Disjoint (pieces j i) (tripleUnion prior pieces i) := by
      apply disjoint_left.mpr
      intro x hx hUsed
      obtain ⟨k,hk,hx'⟩ := mem_biUnion.mp hUsed
      exact disjoint_left.mp (hDisj i (mem_insert_self _ _) (mem_insert_of_mem hk)
        (fun h : j=k => hj (h.symm ▸ hk))) hx hx'
    have hSet : tripleUnion (insert j prior) pieces = (fun i => pieces j i ∪ tripleUnion prior pieces i) := by
      funext i
      exact biUnion_insert
    rw [hSet,blockCharge_union hFresh,ih hPrior,sum_insert hj]

theorem balanced_union_from_opposite_charge (A B : Triple G) (hDisj : ∀ i, Disjoint (A i) (B i))
    (hOpposite : blockCharge A = -blockCharge B) :
    BalancedZero (fun i => A i ∪ B i) := by
  apply (balanced_iff_charge_zero _).mpr
  rw [blockCharge_union hDisj,hOpposite,neg_add_cancel]

theorem balanced_piece_union (indices : Finset J) (pieces : J → Triple G)
    (hDisj : ∀ i, Set.PairwiseDisjoint (indices : Set J) (fun j => pieces j i))
    (hZero : (∑ j ∈ indices, blockCharge (pieces j)) = 0) :
    BalancedZero (tripleUnion indices pieces) :=
  (balanced_iff_charge_zero _).mpr ((blockCharge_tripleUnion indices pieces hDisj).trans hZero)

end Lax902677Proofs.CompactDense

end

/-! ## Exact Incidence -/

section

/-! A row can mention symbols only at one cube vertex or at the ends of its cube edge. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open CubeTransfers

noncomputable section

variable {d b n : ℕ}

def ExactSymbol.cubePoint : ExactSymbol d → Cube d
  | .input x => x
  | .digit _ x => x
  | .coordinate _ x => x

def exactRowCubeSites : ExactRelationRow d b (Fin 2) → Finset (Cube d)
  | .inl x => {x}
  | .inr (.inl x) => {x}
  | .inr (.inr (.inl (_,x))) => {x}
  | .inr (.inr (.inr (.inl (_,e)))) => {e.val.1,e.val.2}
  | .inr (.inr (.inr (.inr (_,e)))) => {e.val.1,e.val.2}

private theorem rowTerm_at_cube_site (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (row : ExactRelationRow d b (Fin 2)) (u : ExactSymbol d × ℤ) (hu : u ∈ exactRowTerms a w row) :
    u.1.cubePoint ∈ exactRowCubeSites row := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowTerms,List.singleton_append,List.mem_cons,List.mem_append,List.mem_ofFn] at hu
    rcases hu with (rfl | ⟨j,h⟩) | ⟨k,h⟩
    · simp [ExactSymbol.cubePoint,exactRowCubeSites]
    · rw [← h]
      simp [ExactSymbol.cubePoint,exactRowCubeSites]
    · rw [← h]
      simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · obtain ⟨j,h⟩ := List.mem_ofFn.mp hu
    rw [← h]
    simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [ExactSymbol.cubePoint,exactRowCubeSites]

theorem occurrence_at_cube_site (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (o : RowOccurrence a w b) :
    (occurrenceTerm a w o).1.cubePoint ∈ exactRowCubeSites o.1.1 := by
  have h : occurrenceTerm a w o ∈ exactTokenTerms a w o.1 := List.get_mem _ _
  rw [exactTokenTerms,List.mem_map] at h
  obtain ⟨v,hv,hEq⟩ := h
  rw [signedTerms,List.mem_flatMap] at hv
  obtain ⟨u,hu,hMem⟩ := hv
  have hv' := List.eq_of_mem_replicate hMem
  have hSym : (occurrenceTerm a w o).1 = u.1 := (congrArg Prod.fst hEq).symm.trans (congrArg Prod.fst hv')
  rw [hSym]
  exact rowTerm_at_cube_site a w o.1.1 u hu

abbrev NeighbourEdge (d : ℕ) (x : Cube d) := Bool × neighbours d x

def orientNeighbour (x : Cube d) (e : NeighbourEdge d x) : CubeEdge d :=
  if e.1 then ⟨(x,e.2.val),(mem_neighbours _ _ _).mp e.2.property⟩
  else ⟨(e.2.val,x),(adj_symmetric _ _ _).mp ((mem_neighbours _ _ _).mp e.2.property)⟩

private theorem orientNeighbour_covers (x : Cube d) (e : CubeEdge d) (hx : x ∈ ({e.val.1,e.val.2} : Finset _)) :
    ∃ t : NeighbourEdge d x, orientNeighbour x t=e := by
  obtain ⟨⟨u,v⟩,hUV⟩ := e
  change x ∈ ({u,v} : Finset _) at hx
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨(true,⟨v,(mem_neighbours _ _ _).mpr hUV⟩),rfl⟩
  · obtain rfl := mem_singleton.mp hx
    exact ⟨(false,⟨u,(mem_neighbours _ _ _).mpr ((adj_symmetric _ _ _).mp hUV)⟩),rfl⟩

abbrev RowAtCube (d b : ℕ) (x : Cube d) :=
  Bool ⊕ Fin b ⊕ (Fin 2 × NeighbourEdge d x) ⊕ (Fin b × NeighbourEdge d x)

def rowAtCube (x : Cube d) : RowAtCube d b x → ExactRelationRow d b (Fin 2)
  | .inl true => .inl x
  | .inl false => .inr (.inl x)
  | .inr (.inl j) => .inr (.inr (.inl (j,x)))
  | .inr (.inr (.inl (k,e))) => .inr (.inr (.inr (.inl (k,orientNeighbour x e))))
  | .inr (.inr (.inr (j,e))) => .inr (.inr (.inr (.inr (j,orientNeighbour x e))))

def rowsTouching (x : Cube d) : Finset (ExactRelationRow d b (Fin 2)) :=
  (univ : Finset (RowAtCube d b x)).image (rowAtCube x)

theorem mem_rowsTouching_of_cube_site (x : Cube d) {row : ExactRelationRow d b (Fin 2)}
    (h : x ∈ exactRowCubeSites row) : row ∈ rowsTouching x := by
  unfold rowsTouching
  rcases row with u | u | ⟨j,u⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨.inl true,mem_univ _,rfl⟩
  · obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨.inl false,mem_univ _,rfl⟩
  · obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨.inr (.inl j),mem_univ _,rfl⟩
  · obtain ⟨u,rfl⟩ := orientNeighbour_covers x e h
    exact mem_image.mpr ⟨.inr (.inr (.inl (k,u))),mem_univ _,rfl⟩
  · obtain ⟨u,rfl⟩ := orientNeighbour_covers x e h
    exact mem_image.mpr ⟨.inr (.inr (.inr (j,u))),mem_univ _,rfl⟩

theorem rowsTouching_card (x : Cube d) : (rowsTouching (b := b) x).card ≤ (2+b)*(1+2*d) := by
  refine card_image_le.trans_eq ?_
  simp only [card_univ,RowAtCube,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_prod,NeighbourEdge,Fintype.card_coe,card_neighbours]
  ring

theorem exactRowCapacity_le_eight (row : ExactRelationRow d b (Fin 2)) : exactRowCapacity row ≤ 8 := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩ <;> norm_num [exactRowCapacity]

theorem row_tokens_card_bound (S : Finset (ExactRelationRow d b (Fin 2))) :
    (S.sigma (fun row => (univ : Finset (Fin (exactRowCapacity row) × Bool)))).card ≤ 16*S.card := by
  rw [card_sigma]
  calc
    _ ≤ ∑ _ ∈ S, (16 : ℕ) := by
      apply sum_le_sum
      intro row _
      rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      exact Nat.mul_le_mul_right _ (exactRowCapacity_le_eight row)
    _ = _ := by simp [Nat.mul_comm]

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Library Size -/

section

/-! Polynomial bounds on the number of auxiliary occurrences and same-symbol partners. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open CubeTransfers DenseExact HallPaige DigitTrades

noncomputable section

variable {d b n : ℕ}

private theorem signedTerms_length_bound {U : Type*} (terms : List (U × ℤ))
    (hCoef : ∀ q ∈ terms, q.2.natAbs ≤ 2) : (signedTerms terms).length ≤ 2*terms.length := by
  induction terms with
  | nil => simp [signedTerms]
  | cons u tail ih =>
    have hHead := hCoef u (List.mem_cons_self)
    have hTail := ih (fun q hq => hCoef q (List.mem_cons_of_mem _ hq))
    simp only [signedTerms,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons]
    change _ + (signedTerms tail).length ≤ _
    omega

theorem exactTokenTerms_length_le (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (hW : ∀ x k, |w x k| ≤ 1) (t : ExactRowToken d b) :
    (exactTokenTerms a w t).length ≤ 2*(b+3) := by
  have hD (x j : ℕ) : (digit 2 x j : ℤ).natAbs ≤ 2 := by
    rw [Int.natAbs_natCast]
    exact (Nat.mod_lt (x / 2^j) (show 0 < 2 by decide)).le
  obtain ⟨row,q,s⟩ := t
  rw [exactTokenTerms,List.length_map]
  change (signedTerms (exactRowTerms a w row)).length ≤ _
  refine (signedTerms_length_bound _ ?_).trans (Nat.mul_le_mul_left 2 ?_)
  · intro q hq
    rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
    · simp only [exactRowTerms,List.singleton_append,List.mem_cons,List.mem_append,List.mem_ofFn] at hq
      rcases hq with (rfl | ⟨j,hj⟩) | ⟨k,hk⟩
      · norm_num
      · rw [← hj]
        simpa only [Int.natAbs_neg] using hD (a x).val j
      · rw [← hk]
        simp only [Int.natAbs_neg]
        have h := abs_le.mp (hW x k)
        omega
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hq
      rw [← hj]
      exact hD n j
    · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
  · rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩ <;> simp [exactRowTerms] <;> omega

private theorem allTokenOccurrences_card_le (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (hW : ∀ x k, |w x k| ≤ 1) (tokens : Finset (ExactRowToken d b)) :
    (tokens.sigma (fun t => (univ : Finset (Fin (exactTokenTerms a w t).length)))).card ≤
      2*(b+3)*tokens.card := by
  rw [card_sigma]
  calc
    _ ≤ ∑ _ ∈ tokens, 2*(b+3) := by
      apply sum_le_sum
      intro t _
      rw [card_univ,Fintype.card_fin]
      exact exactTokenTerms_length_le a w hW t
    _ = _ := by simp [Nat.mul_comm]

variable [NeZero n] {R : Triple (ZMod n)}

theorem ReserveRelationLibrary.occurrences_card_le (L : ReserveRelationLibrary R) (b : ℕ) :
    (L.occurrences b).card ≤ 2*(b+3)*(16*(2^L.d*(2+b+L.d*(2+b)))) := by
  apply (card_le_card (filter_subset _ _)).trans
  apply (allTokenOccurrences_card_le L.label L.coordinate L.coordinate_bound _).trans
  apply Nat.mul_le_mul_left
  have ht : L.tokens b ⊆ (univ : Finset (ExactRelationRow L.d b (Fin 2))).sigma (fun _ => univ) :=
    fun t _ => mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩
  refine (card_le_card ht).trans ((row_tokens_card_bound _).trans_eq ?_)
  rw [card_univ,card_exactRelationRow,Fintype.card_fin]

theorem ReserveRelationLibrary.symbol_fibre_card_le (L : ReserveRelationLibrary R) (b : ℕ)
    (a : ExactSymbol L.d) :
    ((L.occurrences b).filter (fun o => (occurrenceTerm L.label L.coordinate o).1=a)).card ≤
      2*(b+3)*(16*((2+b)*(1+2*L.d))) := by
  let T := (rowsTouching (b := b) a.cubePoint).sigma
    (fun row => (univ : Finset (Fin (exactRowCapacity row) × Bool)))
  have hSub : (L.occurrences b).filter (fun o => (occurrenceTerm L.label L.coordinate o).1=a) ⊆
      T.sigma (fun t => (univ : Finset (Fin (exactTokenTerms L.label L.coordinate t).length))) := by
    intro o ho
    have hAt := occurrence_at_cube_site L.label L.coordinate o
    rw [(mem_filter.mp ho).2] at hAt
    exact mem_sigma.mpr ⟨mem_sigma.mpr ⟨mem_rowsTouching_of_cube_site a.cubePoint hAt,mem_univ _⟩,mem_univ _⟩
  refine (card_le_card hSub).trans ((allTokenOccurrences_card_le _ _ L.coordinate_bound T).trans ?_)
  exact Nat.mul_le_mul_left _ ((row_tokens_card_bound _).trans
    (Nat.mul_le_mul_left _ (rowsTouching_card a.cubePoint)))

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Pack Pieces -/

section

/-! Pack disjoint auxiliary pieces using a bound on the previously occupied sites. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {G J A : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]

private theorem unionSize_le (X Y : Triple G) :
    tripleSize (fun i => X i ∪ Y i) ≤ tripleSize X + tripleSize Y := by
  simp only [tripleSize,← sum_add_distrib]
  exact sum_le_sum (fun i _ => card_union_le _ _)

theorem pack_charged_pieces (indices : Finset J) (ambient forbidden : Triple G) (charges : J → A)
    (chargeOf : Triple G → A) (size : ℕ) (budget : ℕ)
    (hBudget : tripleSize forbidden + indices.card*size ≤ budget)
    (hPlace : ∀ j ∈ indices, ∀ F : Triple G, tripleSize F ≤ budget →
      ∃ P : Triple G, (∀ i, P i ⊆ ambient i \ F i) ∧ tripleSize P ≤ size ∧ chargeOf P=charges j) :
    ∃ piece : J → Triple G,
      (∀ j ∈ indices, ∀ i, piece j i ⊆ ambient i \ forbidden i) ∧
      (∀ i, Set.PairwiseDisjoint (indices : Set J) (fun j => piece j i)) ∧
      (∀ j ∈ indices, tripleSize (piece j) ≤ size ∧ chargeOf (piece j)=charges j) ∧
      tripleSize (tripleUnion indices piece) ≤ indices.card*size := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => ∅,by simp,by simp [Set.PairwiseDisjoint,Set.Pairwise],by simp,by simp [tripleUnion,tripleSize]⟩
  | @insert j prev hj ih =>
    have hInc : prev.card*size+size = (insert j prev).card*size := by rw [card_insert_of_notMem hj,Nat.add_mul,one_mul]
    have hPrevBudget : tripleSize forbidden+prev.card*size ≤ budget := by omega
    obtain ⟨old,hOld,hSeparate,hLocal,hTotal⟩ := ih hPrevBudget
      (fun l hl => hPlace l (mem_insert_of_mem hl))
    let F : Triple G := fun i => forbidden i ∪ tripleUnion prev old i
    have hF : tripleSize F ≤ budget :=
      (unionSize_le _ _).trans ((Nat.add_le_add_left hTotal _).trans hPrevBudget)
    obtain ⟨P,hP,hPS,hPC⟩ := hPlace j (mem_insert_self _ _) F hF
    let piece := Function.update old j P
    have hAt : piece j = P := Function.update_self j P old
    have hPrev (l : J) (hl : l ∈ prev) : piece l = old l :=
      Function.update_of_ne (fun h : l=j => hj (h ▸ hl)) P old
    have hFresh (i : Fin 3) (l : J) (hl : l ∈ prev) : Disjoint (P i) (old l i) := by
      refine disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp (hP i hx)).2 ?_)
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,hx'⟩)
    refine ⟨piece,?_,?_,?_,?_⟩
    · intro l hl i
      rcases mem_insert.mp hl with rfl | hl
      · rw [hAt]
        intro x hx
        obtain ⟨ha,hf⟩ := mem_sdiff.mp (hP i hx)
        exact mem_sdiff.mpr ⟨ha,fun h => hf (mem_union_left _ h)⟩
      · rw [hPrev l hl]
        exact hOld l hl i
    · intro i l hl m hm hne
      change Disjoint (piece l i) (piece m i)
      rcases mem_insert.mp hl with hl' | hl' <;> rcases mem_insert.mp hm with hm' | hm'
      · exact (hne (hl'.trans hm'.symm)).elim
      · rw [hl',hAt,hPrev m hm']
        exact hFresh i m hm'
      · rw [hm',hAt,hPrev l hl']
        exact (hFresh i l hl').symm
      · rw [hPrev l hl',hPrev m hm']
        exact hSeparate i hl' hm' hne
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · rw [hAt]
        exact ⟨hPS,hPC⟩
      · rw [hPrev l hl]
        exact hLocal l hl
    · have hUnion : tripleUnion (insert j prev) piece = (fun i => P i ∪ tripleUnion prev old i) := by
        funext i
        rw [tripleUnion,biUnion_insert,hAt]
        congr 1
        exact biUnion_congr rfl (fun l hl => congrFun (hPrev l hl) i)
      rw [hUnion,← hInc]
      exact (unionSize_le _ _).trans (by omega)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Block Counting -/

section

/-! Count the candidate blocks and bound the new vertices required per block. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

theorem ReserveRelationLibrary.tokens_card_le (L : ReserveRelationLibrary R) (b : ℕ) :
    (L.tokens b).card ≤ 16*(2^L.d*(2+b+L.d*(2+b))) := by
  have hSub : L.tokens b ⊆ (univ : Finset (ExactRelationRow L.d b (Fin 2))).sigma (fun _ => univ) :=
    fun t _ => mem_sigma.mpr ⟨mem_univ _,mem_univ _⟩
  refine (card_le_card hSub).trans ((row_tokens_card_bound _).trans_eq ?_)
  rw [card_univ,card_exactRelationRow,Fintype.card_fin]

theorem ReserveRelationLibrary.allBlocks_card_le (L : ReserveRelationLibrary R) (b : ℕ) :
    (L.allBlocks b).card ≤ (L.tokens b).card +
      (L.occurrences b).card*(2*(b+3)*(16*((2+b)*(1+2*L.d)))) := by
  let O := L.occurrences b
  let symbol (o : L.Occurrence b) := (occurrenceTerm L.label L.coordinate o).1
  let P := (O ×ˢ O).filter (fun pq => symbol pq.1=symbol pq.2)
  have hPair : P ⊆ O.biUnion (fun p => (O.filter (fun q => symbol q=symbol p)).image (fun q => (p,q))) := by
    intro pq hp
    obtain ⟨hq,he⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hq
    exact mem_biUnion.mpr ⟨pq.1,h1,mem_image_of_mem _ (mem_filter.mpr ⟨h2,he.symm⟩)⟩
  have hCount : P.card ≤ O.card*(2*(b+3)*(16*((2+b)*(1+2*L.d)))) := by
    refine (card_le_card hPair).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (fun p (_ : p ∈ O) => card_image_le.trans (L.symbol_fibre_card_le b (symbol p)))).trans_eq ?_
    simp only [sum_const]
    rfl
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans hCount))

theorem ReserveRelationLibrary.auxiliaryBlock_card_le (L : ReserveRelationLibrary R) (b : ℕ)
    (j : L.BlockIndex b) : (L.auxiliaryBlock b j).card ≤ 2*(b+3) := by
  cases j with
  | inl t =>
    let T := (L.occurrences b).filter (fun o => o.1=t)
    let U := (univ : Finset (Fin (exactTokenTerms L.label L.coordinate t).length))
    let o (i : Fin (exactTokenTerms L.label L.coordinate t).length) : L.Occurrence b := ⟨t,i⟩
    have hSub : T ⊆ U.image o := by
      rintro ⟨row,i⟩ ho
      have ht : row=t := (mem_filter.mp ho).2
      subst row
      exact mem_image_of_mem _ (mem_univ _)
    refine card_image_le.trans ((card_le_card hSub).trans (card_image_le.trans ?_))
    rw [card_univ,Fintype.card_fin]
    exact exactTokenTerms_length_le L.label L.coordinate L.coordinate_bound t
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    refine (card_insert_le _ _).trans ?_
    rw [card_singleton]
    omega

theorem ReserveRelationLibrary.inputPiece_card_le (L : ReserveRelationLibrary R) (b : ℕ)
    (j : L.BlockIndex b) (i : Fin 3) : (L.inputPiece b j i).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,v,hv,he⟩ := mem_filter.mp hx
  obtain ⟨_,w,hw,he'⟩ := mem_filter.mp hy
  have hV := L.inputToken_injective b (Sum.inl.inj (he.symm.trans he'))
  exact congrArg Prod.snd (hv.symm.trans ((congrArg Subtype.val hV).trans hw))

theorem tripleUnion_size_le_sum {I G : Type*} [DecidableEq I] [DecidableEq G]
    (S : Finset I) (pieces : I → Triple G) : tripleSize (tripleUnion S pieces) ≤ ∑ j ∈ S, tripleSize (pieces j) := by
  unfold tripleSize
  rw [sum_comm]
  exact sum_le_sum (fun i _ => card_biUnion_le)

theorem ReserveRelationLibrary.physicalBlock_size_le (L : ReserveRelationLibrary R) (b : ℕ)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n))
    (hSmall : ∀ u ∈ L.occurrences b ×ˢ (univ : Finset Bool), tripleSize (pieces u) ≤ 8)
    (j : L.BlockIndex b) : tripleSize (L.physicalBlock b pieces j) ≤ 16*(b+3)+3 := by
  let belong := L.auxiliaryBlock b j ∩ (L.occurrences b ×ˢ (univ : Finset Bool))
  have hFew : belong.card ≤ 2*(b+3) :=
    (card_le_card (inter_subset_left)).trans (L.auxiliaryBlock_card_le b j)
  have hAdded : tripleSize (tripleUnion belong pieces) ≤ 16*(b+3) := by
    refine (tripleUnion_size_le_sum belong pieces).trans
      ((sum_le_sum (fun u hu => hSmall u (mem_inter.mp hu).2)).trans ?_)
    rw [sum_const]
    change belong.card*8 ≤ _
    exact (Nat.mul_le_mul_right 8 hFew).trans_eq (by ring)
  have hInput : tripleSize (L.inputPiece b j) ≤ 3 := by
    unfold tripleSize
    rw [Fin.sum_univ_three]
    have h0 := L.inputPiece_card_le b j 0
    have h1 := L.inputPiece_card_le b j 1
    have h2 := L.inputPiece_card_le b j 2
    omega
  refine LE.le.trans ?_ (Nat.add_le_add hAdded hInput)
  change (∑ i, ((tripleUnion belong pieces i) ∪ L.inputPiece b j i).card) ≤ _
  rw [tripleSize,tripleSize,← sum_add_distrib]
  exact sum_le_sum (fun i _ => card_union_le _ _)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Row Charges -/

section

/-! Every row of the reserve relation table has zero charge. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open CubeTransfers DigitTrades

noncomputable section

variable {d b n : ℕ} [NeZero n] {K W : Type*} [Fintype K] [DecidableEq K] [AddCommGroup W]

def exactRowSum (a : Cube d → ZMod n) (w : Cube d → K → ℤ) (input : Cube d → W)
    (digits : ℕ → Cube d → W) (coords : K → Cube d → W) : ExactRelationRow d b K → W
  | .inl x => input x - (∑ j : Fin b, (digit 2 (a x).val j.val : ℤ) • digits j x) -
    ∑ k, w x k • coords k x
  | .inr (.inl x) => ∑ j : Fin b, (digit 2 n j.val : ℤ) • digits j x
  | .inr (.inr (.inl (j,x))) => 2 • digits j x-digits (j.val+1) x
  | .inr (.inr (.inr (.inl (k,e)))) => coords k e.val.2-coords k e.val.1
  | .inr (.inr (.inr (.inr (j,e)))) => digits j e.val.2-digits j e.val.1

abbrev ExpandedCharge (n : ℕ) (K : Type*) := ZMod n × (K → ℤ)

def digitSymbol (j : ℕ) : ExpandedCharge n K := (2^j,0)

def integerSymbol (k : K) : ExpandedCharge n K := (0,fun l => if l=k then 1 else 0)

private theorem expanded_digit_value {x : ℕ} (hx : x < 2^b) :
    (∑ j : Fin b, (digit 2 x j.val : ℤ) • (digitSymbol j.val : ExpandedCharge n K)) =
      ((x : ZMod n),0) := by
  have hD := congrArg (fun x : ℤ => (x : ZMod n)) (digitSum hx)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_ofNat] at hD
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ j : Fin b, (digit 2 x j.val : ℤ) • ((2 : ZMod n)^j.val)) = (x : ZMod n)
    simp only [zsmul_eq_mul,Int.cast_natCast]
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => (digit 2 x j : ZMod n)*(2 : ZMod n)^j) b).trans
      (by simpa using hD)
  · rw [Prod.snd_sum]
    change (∑ j : Fin b, (digit 2 x j.val : ℤ) • (0 : K → ℤ)) = 0
    simp

private theorem expanded_coordinate_value (w : K → ℤ) :
    (∑ k, w k • (integerSymbol k : ExpandedCharge n K)) = (0,w) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    change (∑ k, w k • (0 : ZMod n)) = 0
    simp
  · rw [Prod.snd_sum]
    change (∑ k, w k • (fun l => if l=k then (1 : ℤ) else 0)) = w
    funext l
    simp only [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,
      mul_ite,mul_one,mul_zero]
    simp

theorem exact_row_charge_zero (a : Cube d → ZMod n) (w : Cube d → K → ℤ)
    (hb : n < 2^b) (row : ExactRelationRow d b K) :
    exactRowSum a w (fun x => ((a x), w x)) (fun j _ => digitSymbol j) (fun k _ => integerSymbol k) row = 0 := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowSum,expanded_digit_value ((a x).val_lt.trans hb),expanded_coordinate_value,
      ZMod.natCast_zmod_val,Prod.mk_sub_mk,sub_self,sub_zero]
  · rw [exactRowSum,expanded_digit_value hb,ZMod.natCast_self]
    rfl
  · apply Prod.ext
    · change (2 : ℕ) • ((2 : ZMod n)^j.val)-(2 : ZMod n)^(j.val+1)=0
      rw [two_nsmul,pow_succ']
      ring
    · change (2 : ℕ) • (0 : K → ℤ)-0=0
      simp
  · exact sub_self _
  · exact sub_self _

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Occurrence Charges -/

section

/-! The integer-coordinate and cyclic charges sum to zero along every token. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open CubeTransfers DenseExact HallPaige DigitTrades

noncomputable section

variable {d b n : ℕ} [NeZero n] {W U : Type*} [AddCommGroup W]

def signedCharge (positive : Bool) (x : W) : W := if positive then x else -x

def ExactSymbol.expandedCharge (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) :
    ExactSymbol d → ExpandedCharge n (Fin 2)
  | .input x => (a x,w x)
  | .digit j _ => digitSymbol j
  | .coordinate k _ => integerSymbol k

private theorem signedTerms_charge (terms : List (U × ℤ)) (value : U → W) :
    ((signedTerms terms).map (fun x => signedCharge x.2 (value x.1))).sum =
      (terms.map (fun x => x.2 • value x.1)).sum := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,c⟩ := head
    simp only [signedTerms,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_replicate,List.sum_replicate]
    rw [show ((tail.flatMap (fun item => List.replicate item.2.natAbs (item.1,decide (0 ≤ item.2)))).map
      (fun x => signedCharge x.2 (value x.1))).sum = _ from ih,← natCast_zsmul]
    by_cases hc : 0 ≤ c
    · simp [signedCharge,hc,Int.natAbs_of_nonneg hc]
    · have hf : (c.natAbs : ℤ) = -c := by rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (by omega : 0 ≤ -c)]
      simp [signedCharge,hc,hf]

private theorem exactRowTerms_charge (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (value : ExactSymbol d → W) (row : ExactRelationRow d b (Fin 2)) :
    ((exactRowTerms a w row).map (fun u => u.2 • value u.1)).sum =
      exactRowSum a w (fun x => value (.input x)) (fun j x => value (.digit j x))
        (fun k x => value (.coordinate k x)) row := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowTerms,exactRowSum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,one_zsmul,neg_zsmul,add_zero,sum_neg_distrib,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowSum,List.map_ofFn,List.sum_ofFn]
  · simp [exactRowTerms,exactRowSum,sub_eq_add_neg,two_zsmul,two_nsmul]
  · simp [exactRowTerms,exactRowSum,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowSum,sub_eq_add_neg]

private theorem signedCharge_reverse_sum (terms : List (U × Bool)) (value : U → W) :
    (terms.map (fun u => signedCharge (!u.2) (value u.1))).sum =
      -(terms.map (fun u => signedCharge u.2 (value u.1))).sum := by
  induction terms with
  | nil => simp
  | cons u tail ih =>
    obtain ⟨x,s⟩ := u
    cases s <;> simp only [List.map_cons,List.sum_cons,ih] <;> simp [signedCharge,add_comm]

theorem exact_token_generic_charge (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (value : ExactSymbol d → W) (t : ExactRowToken d b) :
    ((exactTokenTerms a w t).map (fun u => signedCharge u.2 (value u.1))).sum =
      signedCharge t.2.2 (exactRowSum a w (fun x => value (.input x)) (fun j x => value (.digit j x))
        (fun k x => value (.coordinate k x)) t.1) := by
  have hRow := (signedTerms_charge (exactRowTerms a w t.1) value).trans (exactRowTerms_charge a w value t.1)
  by_cases h : t.2.2 = true
  · simpa only [exactTokenTerms,List.map_map,Function.comp_def,h,ite_true,signedCharge,Prod.eta] using hRow
  · have hFalse := Bool.eq_false_of_not_eq_true h
    simp only [exactTokenTerms,List.map_map,Function.comp_def,hFalse,Bool.false_eq_true,ite_false]
    rw [signedCharge_reverse_sum,hRow,signedCharge]
    simp [hFalse]

theorem exact_token_expanded_charge_zero (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (hb : n < 2^b) (t : ExactRowToken d b) :
    ((exactTokenTerms a w t).map (fun u => signedCharge u.2 (ExactSymbol.expandedCharge a w u.1))).sum = 0 := by
  rw [exact_token_generic_charge]
  change signedCharge t.2.2
    (exactRowSum a w (fun x => (a x,w x)) (fun j _ => digitSymbol j) (fun k _ => integerSymbol k) t.1) = 0
  rw [exact_row_charge_zero a w hb t.1]
  simp [signedCharge]

def expandedToCharge : ExpandedCharge n (Fin 2) →+ Charge (ZMod n) where
  toFun x := (x.1,x.2 0,x.2 1)
  map_zero' := rfl
  map_add' _ _ := rfl

def ReserveRelationLibrary.symbolCharge {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (s : ExactSymbol L.d) : Charge (ZMod n) :=
  expandedToCharge (s.expandedCharge L.label L.coordinate)

theorem ReserveRelationLibrary.inputSymbol_charge {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (v : taggedVertices R) : L.symbolCharge (.input (L.place v)) = vertexCharge v.val := by
  simp only [ReserveRelationLibrary.symbolCharge,ExactSymbol.expandedCharge,expandedToCharge,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,ReserveRelationLibrary.coordinate,ReserveRelationLibrary.label,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Prod.mk.eta,L.input_value]

theorem ReserveRelationLibrary.token_charge_zero {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (hb : n < 2^b) (t : ExactRowToken L.d b) :
    ((exactTokenTerms L.label L.coordinate t).map (fun u => signedCharge u.2 (L.symbolCharge u.1))).sum = 0 := by
  have h := congrArg expandedToCharge (exact_token_expanded_charge_zero L.label L.coordinate hb t)
  simp only [map_list_sum,List.map_map,Function.comp_def,map_zero] at h
  have hMap (u : ExactSymbol L.d × Bool) : expandedToCharge
      (signedCharge u.2 (ExactSymbol.expandedCharge L.label L.coordinate u.1)) =
      signedCharge u.2 (L.symbolCharge u.1) := by
    obtain ⟨x,c⟩ := u
    cases c <;> simp [signedCharge,ReserveRelationLibrary.symbolCharge]
  simpa only [hMap] using h

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Auxiliary Charge Sum -/

section

/-! A valid row's auxiliary charges cancel exactly its input's charge. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.auxSymbolCharge (L : ReserveRelationLibrary R) :
    ExactSymbol L.d → ExpandedCharge n (Fin 2)
  | .input _ => 0
  | .digit j _ => digitSymbol j
  | .coordinate k _ => integerSymbol k

def ReserveRelationLibrary.rowInputCharge (L : ReserveRelationLibrary R) :
    ExactRelationRow L.d b (Fin 2) → ExpandedCharge n (Fin 2)
  | .inl x => (L.label x,L.coordinate x)
  | .inr _ => 0

theorem ReserveRelationLibrary.auxRow_charge (L : ReserveRelationLibrary R) (hb : n < 2^b)
    (row : ExactRelationRow L.d b (Fin 2)) :
    exactRowSum L.label L.coordinate (fun x => L.auxSymbolCharge (.input x))
      (fun j x => L.auxSymbolCharge (.digit j x))
      (fun k x => L.auxSymbolCharge (.coordinate k x)) row = -L.rowInputCharge row := by
  have hFull := exact_row_charge_zero L.label L.coordinate hb row
  cases row with
  | inl x =>
    simp only [exactRowSum,ReserveRelationLibrary.auxSymbolCharge,ReserveRelationLibrary.rowInputCharge]
    rw [exactRowSum] at hFull
    linear_combination hFull
  | inr row =>
    rcases row with x | ⟨j,x⟩ | ⟨l,e⟩ | ⟨j,e⟩ <;>
      simpa only [exactRowSum,ReserveRelationLibrary.auxSymbolCharge,ReserveRelationLibrary.rowInputCharge,neg_zero] using hFull

theorem ReserveRelationLibrary.auxiliaryOccurrences_in_row (L : ReserveRelationLibrary R)
    (hb : n < 2^b) (t : ExactRowToken L.d b) (ht : t ∈ L.tokens b) :
    (∑ o ∈ (L.occurrences b).filter (fun o => o.1=t),
      signedCharge (occurrenceTerm L.label L.coordinate o).2 (L.symbolCharge (occurrenceTerm L.label L.coordinate o).1)) =
      -expandedToCharge (L.rowInputCharge t.1) := by
  classical
  let term : L.Occurrence b → ExactSymbol L.d × Bool := occurrenceTerm L.label L.coordinate
  let U : Finset (Fin (exactTokenTerms L.label L.coordinate t).length) := univ
  let occurs (i : Fin (exactTokenTerms L.label L.coordinate t).length) : L.Occurrence b := ⟨t,i⟩
  let hasCharge (i : Fin (exactTokenTerms L.label L.coordinate t).length) : Prop :=
    (occurrenceTerm L.label L.coordinate (⟨t,i⟩ : L.Occurrence b)).1.IsAuxiliary
  have hIndex : Function.Injective occurs := fun _ _ he => eq_of_heq ((Sigma.mk.inj_iff.mp he).2)
  have hSet : (L.occurrences b).filter (fun o => o.1=t) = (U.filter hasCharge).image occurs := by
    ext ⟨row,i⟩
    constructor
    · intro ho
      obtain ⟨ho,hEq⟩ := mem_filter.mp ho
      change row=t at hEq
      subst row
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simpa only [hasCharge] using (mem_filter.mp ho).2
    · rintro ho
      obtain ⟨j,hj,he⟩ := mem_image.mp ho
      cases he
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨ht,mem_univ _⟩,?_⟩,rfl⟩
      simpa only [hasCharge] using (mem_filter.mp hj).2
  rw [hSet,sum_image hIndex.injOn,sum_filter]
  have hRewrite (i : Fin (exactTokenTerms L.label L.coordinate t).length) :
      (if hasCharge i then signedCharge (term (occurs i)).2 (L.symbolCharge (term (occurs i)).1) else 0) =
      expandedToCharge (signedCharge (term (occurs i)).2 (L.auxSymbolCharge (term (occurs i)).1)) := by
    simp only [hasCharge,term,occurs]
    generalize hTerm : occurrenceTerm L.label L.coordinate (⟨t,i⟩ : L.Occurrence b) = item
    obtain ⟨symbol,s⟩ := item
    cases symbol <;> cases s <;> simp [ExactSymbol.IsAuxiliary,signedCharge,ReserveRelationLibrary.symbolCharge,
      ReserveRelationLibrary.auxSymbolCharge,ExactSymbol.expandedCharge]
  have hSum := sum_congr (s₁ := U) (s₂ := U) rfl (fun i _ => hRewrite i)
  change (∑ i ∈ U, if hasCharge i then signedCharge (term (occurs i)).2 (L.symbolCharge (term (occurs i)).1) else 0) = _
  rw [hSum]
  rw [← map_sum]
  have hList : (∑ i ∈ U, signedCharge (term (occurs i)).2 (L.auxSymbolCharge (term (occurs i)).1)) =
      ((exactTokenTerms L.label L.coordinate t).map (fun u => signedCharge u.2 (L.auxSymbolCharge u.1))).sum := by
    rw [show U = univ from rfl,← List.sum_ofFn]
    conv_rhs => rw [← List.ofFn_get (exactTokenTerms L.label L.coordinate t),List.map_ofFn]
    rfl
  rw [hList,exact_token_generic_charge,L.auxRow_charge hb]
  by_cases hi : ∃ x, t.1 = Sum.inl x
  · obtain ⟨x,hx⟩ := hi
    simp [(mem_filter.mp ht).2 x hx |>.2,signedCharge]
  · have hRowZero : L.rowInputCharge t.1 = 0 := by
      generalize hEq : t.1 = row
      cases row with
      | inl x => exact (hi ⟨x,hEq⟩).elim
      | inr row => rfl
    simp [hRowZero,signedCharge]

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Balanced Blocks -/

section

/-! The pictured auxiliary sets make every selectable block balance exactly. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.copyCharge (L : ReserveRelationLibrary R) (u : L.Occurrence b × Bool) :
    Charge (ZMod n) := signedCharge u.2 (L.symbolCharge (occurrenceTerm L.label L.coordinate u.1).1)

private theorem auxiliaryBlock_subset_copies (L : ReserveRelationLibrary R)
    (j : L.BlockIndex b) (hj : j ∈ L.allBlocks b) :
    L.auxiliaryBlock b j ⊆ L.occurrences b ×ˢ (univ : Finset Bool) := by
  intro u hu
  obtain ⟨o,s⟩ := u
  cases j with
  | inl t =>
    obtain ⟨p,hp,he⟩ := mem_image.mp hu
    have hEq := congrArg Prod.fst he
    exact mem_product.mpr ⟨hEq ▸ (mem_filter.mp hp).1,mem_univ _⟩
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    have hPair : (p,q) ∈ ((L.occurrences b) ×ˢ (L.occurrences b)).filter (fun z =>
        (occurrenceTerm L.label L.coordinate z.1).1 = (occurrenceTerm L.label L.coordinate z.2).1) := by
      rcases mem_union.mp hj with h | h
      · obtain ⟨_,_,he⟩ := mem_image.mp h
        cases he
      · obtain ⟨v,hv,he⟩ := mem_image.mp h
        rwa [← Sum.inr.inj he]
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hPair).1
    change (o,s) ∈ ({(p,true),(q,false)} : Finset (L.Occurrence b × Bool)) at hu
    rcases mem_insert.mp hu with he | he
    · exact mem_product.mpr ⟨(congrArg Prod.fst he).symm ▸ hp,mem_univ _⟩
    · exact mem_product.mpr ⟨(congrArg Prod.fst (mem_singleton.mp he)).symm ▸ hq,mem_univ _⟩

private theorem row_input_piece_charge (L : ReserveRelationLibrary R) (t : ExactRowToken L.d b)
    (ht : t ∈ L.tokens b) :
    blockCharge (L.inputPiece b (.inl t)) = expandedToCharge (L.rowInputCharge t.1) := by
  cases ht₁ : t.1 with
  | inl x =>
    obtain ⟨⟨v,hv⟩,hSign⟩ := (mem_filter.mp ht).2 x ht₁
    have ht' : t = L.inputToken b v := L.eq_inputToken v t (ht₁.trans (congrArg Sum.inl hv.symm)) hSign
    have hPieces : L.inputPiece b (.inl t) = fun i => if i=v.val.1 then {v.val.2} else ∅ := by
      funext i
      ext y
      by_cases h : i=v.val.1
      · simp only [h,ite_true,mem_singleton]
        constructor
        · intro hy
          obtain ⟨_,w,hw,hw'⟩ := mem_filter.mp hy
          have hEq : v=w := L.inputToken_injective b (ht'.symm.trans (Sum.inl.inj hw'))
          exact (congrArg Prod.snd hw).symm.trans (congrArg (fun x : taggedVertices R => x.val.2) hEq).symm
        · rintro rfl
          exact mem_filter.mpr ⟨(mem_taggedVertices _ _ _).mp v.property,v,rfl,congrArg Sum.inl ht'⟩
      · simp only [h,ite_false,notMem_empty,iff_false]
        intro hy
        obtain ⟨_,w,hw,hw'⟩ := mem_filter.mp hy
        have hEq : v=w := L.inputToken_injective b (ht'.symm.trans (Sum.inl.inj hw'))
        exact h ((congrArg Prod.fst hw).symm.trans (congrArg (fun x : taggedVertices R => x.val.1) hEq).symm)
    rw [hPieces,ReserveRelationLibrary.rowInputCharge,← hv]
    have hCharge := L.inputSymbol_charge v
    change expandedToCharge (L.label (L.place v),L.coordinate (L.place v)) = vertexCharge v.val at hCharge
    rw [hCharge,blockCharge_eq,Fin.sum_univ_three]
    rcases v with ⟨⟨i,a⟩,ha⟩
    fin_cases i <;> simp [vertexCharge]
  | inr row =>
    have hEmpty : L.inputPiece b (.inl t) = fun _ => ∅ := by
      funext i
      refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      obtain ⟨_,v,_,he⟩ := mem_filter.mp hx
      have h := congrArg Sigma.fst (Sum.inl.inj he)
      rw [ht₁] at h
      cases h
    rw [hEmpty,ReserveRelationLibrary.rowInputCharge,map_zero,blockCharge_eq]
    simp

theorem physical_reserve_blocks_balanced (L : ReserveRelationLibrary R) (hb : n < 2^b)
    (pieces : L.Occurrence b × Bool → Triple (ZMod n))
    (hDisj : ∀ i, Set.PairwiseDisjoint (↑(L.occurrences b ×ˢ (univ : Finset Bool)) : Set (L.Occurrence b × Bool))
      (fun u => pieces u i))
    (hAway : ∀ i, Disjoint (tripleUnion (L.occurrences b ×ˢ univ) pieces i) (R i))
    (hCharges : ∀ u ∈ L.occurrences b ×ˢ (univ : Finset Bool), blockCharge (pieces u) = L.copyCharge u) :
    ∀ j ∈ L.allBlocks b, BalancedZero (L.physicalBlock b pieces j) := by
  intro j hj
  have hAux := auxiliaryBlock_subset_copies L j hj
  have hLocalAway (i : Fin 3) : Disjoint (tripleUnion (L.auxiliaryBlock b j) pieces i) (L.inputPiece b j i) := by
    refine disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨o,ho,hx⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (hAway i) (mem_biUnion.mpr ⟨o,hAux ho,hx⟩) (mem_filter.mp hx').1
  have hLocalDisj (i : Fin 3) : Set.PairwiseDisjoint (↑(L.auxiliaryBlock b j) : Set (L.Occurrence b × Bool))
      (fun u => pieces u i) := fun _ hu _ hv hne => hDisj i (hAux hu) (hAux hv) hne
  apply (balanced_iff_charge_zero _).mpr
  change blockCharge (fun i =>
    tripleUnion ((L.auxiliaryBlock b j) ∩ (L.occurrences b ×ˢ univ)) pieces i ∪ L.inputPiece b j i) = 0
  rw [inter_eq_left.mpr hAux]
  rw [blockCharge_union hLocalAway,blockCharge_tripleUnion _ _ hLocalDisj]
  rw [sum_congr rfl (fun u hu => hCharges u (hAux hu))]
  cases j with
  | inl t =>
    have ht : t ∈ L.tokens b := by
      rcases mem_union.mp hj with h | h
      · obtain ⟨v,hv,he⟩ := mem_image.mp h
        exact Sum.inl.inj he ▸ hv
      · obtain ⟨_,_,he⟩ := mem_image.mp h
        cases he
    change (∑ o ∈ ((L.occurrences b).filter (fun o => o.1=t)).image
      (fun o => (o,(occurrenceTerm L.label L.coordinate o).2)), L.copyCharge o) +
      blockCharge (L.inputPiece b (.inl t)) = 0
    rw [sum_image (fun x _ y _ he => congrArg Prod.fst he),row_input_piece_charge L t ht]
    exact (congrArg (fun a => a+expandedToCharge (L.rowInputCharge t.1))
      (L.auxiliaryOccurrences_in_row hb t ht)).trans (neg_add_cancel _)
  | inr pq =>
    obtain ⟨p,q⟩ := pq
    have hPair : (occurrenceTerm L.label L.coordinate p).1 = (occurrenceTerm L.label L.coordinate q).1 := by
      rcases mem_union.mp hj with h | h
      · obtain ⟨_,_,he⟩ := mem_image.mp h
        cases he
      · obtain ⟨v,hv,he⟩ := mem_image.mp h
        have hEq := Sum.inr.inj he
        subst v
        exact (mem_filter.mp hv).2
    have hEmpty : L.inputPiece b (.inr (p,q)) = fun _ => ∅ := by
      funext i
      refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      obtain ⟨_,v,_,he⟩ := mem_filter.mp hx
      cases he
    change (∑ o ∈ ({(p,true),(q,false)} : Finset (L.Occurrence b × Bool)), L.copyCharge o) +
      blockCharge (L.inputPiece b (.inr (p,q))) = 0
    rw [hEmpty,sum_pair (by simp),blockCharge_eq]
    simp [ReserveRelationLibrary.copyCharge,signedCharge,hPair]

end

end Lax902677Proofs.CompactDense

end
