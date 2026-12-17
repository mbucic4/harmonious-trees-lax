import Lax902677Proofs.Core.ExactCharge
import Lax902677Proofs.Core.ExactRelationTable
import Lax902677Proofs.ReserveMarking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic

/-! ## Exact Occurrence Pairs -/

section

/-! Pair the unused opposite copies after selecting a formally balanced
sublist of the digit relations. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {O A : Type*} [DecidableEq O] [DecidableEq A]

structure OppositePairing (P N : Finset O) (symbol : O → A) where
  swap : P ≃ N
  same_symbol : ∀ p : P, symbol (swap p : O) = symbol (p : O)

private def fiberFilterEquiv (P : Finset O) (symbol : O → A) (a : A) :
    {p : P // symbol (p : O) = a} ≃ (P.filter (fun p => symbol p=a) : Finset O) where
  toFun p := ⟨p.val.val,mem_filter.mpr ⟨p.val.property,p.property⟩⟩
  invFun p := ⟨⟨p.val,(mem_filter.mp p.property).1⟩,(mem_filter.mp p.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equal_fibres_have_opposite_pairing (P N : Finset O) (symbol : O → A)
    (hCard : ∀ a, (P.filter (fun p => symbol p=a)).card = (N.filter (fun p => symbol p=a)).card) :
    Nonempty (OppositePairing P N symbol) := by
  let f (u : P) := symbol (u : O)
  let g (v : N) := symbol (v : O)
  have hSize (a : A) : Fintype.card {p : P // f p=a} = Fintype.card {p : N // g p=a} := by
    rw [Fintype.card_congr (fiberFilterEquiv P symbol a), Fintype.card_congr (fiberFilterEquiv N symbol a)]
    simpa only [Fintype.card_coe] using hCard a
  let fibre (a : A) : {p : P // f p=a} ≃ {p : N // g p=a} :=
    Fintype.equivOfCardEq (hSize a)
  let swap : P ≃ N := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fibre).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨⟨swap, fun p => ?_⟩⟩
  exact (fibre (f p) ⟨p,rfl⟩).property

def positiveUsed (selected : Finset O) (positive : O → Bool) : Finset O :=
  selected.filter (fun o => positive o = true)

def negativeUsed (selected : Finset O) (positive : O → Bool) : Finset O :=
  selected.filter (fun o => positive o = false)

/-- The available positive and negative copies admit a same-symbol pairing
once the selected relations have cancelled each auxiliary symbol. -/
theorem pair_unused_copies (occurrences selected : Finset O) (hSub : selected ⊆ occurrences)
    (symbol : O → A) (positive : O → Bool)
    (hCancel : ∀ a, (∑ o ∈ selected.filter (fun o => symbol o=a),
      if positive o then (1 : ℤ) else -1) = 0) :
    Nonempty (OppositePairing (occurrences \ positiveUsed selected positive)
      (occurrences \ negativeUsed selected positive) symbol) := by
  apply equal_fibres_have_opposite_pairing
  intro a
  let fibreAll := occurrences.filter (fun o => symbol o=a)
  let Y := (positiveUsed selected positive).filter (fun o => symbol o=a)
  let N := (negativeUsed selected positive).filter (fun o => symbol o=a)
  have hY : Y ⊆ fibreAll := fun o ho =>
    mem_filter.mpr ⟨hSub (mem_filter.mp (mem_filter.mp ho).1).1,(mem_filter.mp ho).2⟩
  have hN : N ⊆ fibreAll := fun o ho =>
    mem_filter.mpr ⟨hSub (mem_filter.mp (mem_filter.mp ho).1).1,(mem_filter.mp ho).2⟩
  have hCount : Y.card = N.card := by
    have hZ := hCancel a
    have hEq (o : O) : (if positive o then (1 : ℤ) else -1) =
        (if positive o = true then 1 else 0) - (if positive o = false then 1 else 0) := by
      cases positive o <;> simp
    simp only [hEq, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hZ
    rw [filter_comm (p := (symbol · = a)) (q := (positive · = true)) selected,
      filter_comm (p := (symbol · = a)) (q := (positive · = false)) selected] at hZ
    change (Y.card : ℤ)-N.card = 0 at hZ
    exact_mod_cast sub_eq_zero.mp hZ
  have hFilterDiff (Q : Finset O) :
      (occurrences \ Q).filter (fun p => symbol p=a) =
        fibreAll \ (Q.filter (fun p => symbol p=a)) := by
    ext o
    simp only [mem_filter,mem_sdiff,fibreAll]
    tauto
  rw [hFilterDiff, hFilterDiff, card_sdiff_of_subset hY, card_sdiff_of_subset hN, hCount]

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Copy Partition -/

section

/-! The chosen relation blocks and opposite-sign pairs partition all auxiliary copies. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {O J A : Type*} [DecidableEq O] [DecidableEq J] [DecidableEq A]

def auxiliaryCopiesBlock (occurrences : Finset O) (owner : O → J) (positive : O → Bool) :
    J ⊕ (O × O) → Finset (O × Bool)
  | .inl j => (occurrences.filter (fun o => owner o=j)).image (fun o => (o,positive o))
  | .inr (p,q) => {(p,true),(q,false)}

private theorem pair_components {a b c d : O} (h : (a,b)=(c,d)) : a=c ∧ b=d :=
  ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem partition_auxiliary_copies (occurrences : Finset O) (rows : Finset J)
    (owner : O → J) (symbol : O → A) (positive : O → Bool)
    (hCancel : ∀ a, (∑ o ∈ occurrences.filter (fun o => owner o ∈ rows ∧ symbol o=a),
      if positive o then (1 : ℤ) else -1) = 0) :
    ∃ selected : Finset (J ⊕ (O × O)),
      (∀ j : J, Sum.inl j ∈ selected ↔ j ∈ rows) ∧
      (∀ p q, Sum.inr (p,q) ∈ selected → p ∈ occurrences ∧ q ∈ occurrences ∧ symbol p = symbol q) ∧
      Set.PairwiseDisjoint (selected : Set (J ⊕ (O × O))) (auxiliaryCopiesBlock occurrences owner positive) ∧
      selected.biUnion (auxiliaryCopiesBlock occurrences owner positive) = occurrences ×ˢ (univ : Finset Bool) := by
  classical
  let used := occurrences.filter (fun o => owner o ∈ rows)
  have hCancel' (a : A) : (∑ o ∈ used.filter (fun o => symbol o=a),
      if positive o then (1 : ℤ) else -1) = 0 := by
    simpa only [used, filter_filter, and_comm] using hCancel a
  obtain ⟨pairing⟩ := pair_unused_copies occurrences used (filter_subset _ _) symbol positive hCancel'
  let positives := occurrences \ positiveUsed used positive
  let negatives := occurrences \ negativeUsed used positive
  let p (v : positives) : O × O := (v.val,(pairing.swap v).val)
  let pairs := (univ : Finset positives).image p
  let selected := rows.image (Sum.inl : J → J ⊕ (O × O)) ∪ pairs.image Sum.inr
  let B := auxiliaryCopiesBlock occurrences owner positive
  have hRow (j : J) : Sum.inl j ∈ selected ↔ j ∈ rows := by
    simp [selected]
  have hPair (u v : O) : Sum.inr (u,v) ∈ selected ↔ ∃ x : positives, p x = (u,v) := by
    simp [selected,pairs]
  have hEnds (x : positives) : x.val ∈ occurrences ∧ (pairing.swap x).val ∈ occurrences :=
    ⟨(mem_sdiff.mp x.property).1,(mem_sdiff.mp (pairing.swap x).property).1⟩
  have hRowMem (j : J) (o : O) (s : Bool) :
      (o,s) ∈ B (Sum.inl j) ↔ o ∈ occurrences ∧ owner o=j ∧ positive o=s := by
    simp [B,auxiliaryCopiesBlock,and_assoc]
  have hBlockMem (u v o : O) (s : Bool) :
      (o,s) ∈ B (Sum.inr (u,v)) ↔ (o=u ∧ s=true) ∨ (o=v ∧ s=false) := by
    simp [B,auxiliaryCopiesBlock]
  have hAvoidPos (x : positives) : ¬(owner x.val ∈ rows ∧ positive x.val = true) := by
    intro h
    exact (mem_sdiff.mp x.property).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨(hEnds x).1,h.1⟩,h.2⟩)
  have hAvoidNeg (x : positives) : ¬(owner (pairing.swap x).val ∈ rows ∧ positive (pairing.swap x).val = false) := by
    intro h
    exact (mem_sdiff.mp (pairing.swap x).property).2
      (mem_filter.mpr ⟨mem_filter.mpr ⟨(hEnds x).2,h.1⟩,h.2⟩)
  refine ⟨selected,hRow,?_,?_,?_⟩
  · intro u v h
    obtain ⟨x,hx⟩ := (hPair u v).mp h
    rcases pair_components hx with ⟨hu,hv⟩
    exact ⟨hu ▸ (hEnds x).1,hv ▸ (hEnds x).2,hu ▸ hv ▸ (pairing.same_symbol x).symm⟩
  · intro a ha b hb hne
    change Disjoint (B a) (B b)
    apply disjoint_left.mpr
    rintro ⟨o,s⟩ ho₁ ho₂
    rcases a with j | ⟨u,v⟩ <;> rcases b with l | ⟨u',v'⟩
    · exact hne (congrArg Sum.inl (((hRowMem j o s).mp ho₁).2.1.symm.trans ((hRowMem l o s).mp ho₂).2.1))
    · obtain ⟨x,hx⟩ := (hPair u' v').mp hb
      rcases pair_components hx with ⟨rfl,rfl⟩
      obtain ⟨_,hOwner,hSign⟩ := (hRowMem j o s).mp ho₁
      rcases (hBlockMem _ _ o s).mp ho₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hAvoidPos x ⟨hOwner.symm ▸ (hRow j).mp ha,hSign⟩
      · exact hAvoidNeg x ⟨hOwner.symm ▸ (hRow j).mp ha,hSign⟩
    · obtain ⟨x,hx⟩ := (hPair u v).mp ha
      rcases pair_components hx with ⟨rfl,rfl⟩
      obtain ⟨_,hOwner,hSign⟩ := (hRowMem l o s).mp ho₂
      rcases (hBlockMem _ _ o s).mp ho₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hAvoidPos x ⟨hOwner.symm ▸ (hRow l).mp hb,hSign⟩
      · exact hAvoidNeg x ⟨hOwner.symm ▸ (hRow l).mp hb,hSign⟩
    · obtain ⟨x,hx⟩ := (hPair u v).mp ha
      obtain ⟨y,hy⟩ := (hPair u' v').mp hb
      rcases pair_components hx with ⟨rfl,rfl⟩
      rcases pair_components hy with ⟨rfl,rfl⟩
      apply hne
      apply congrArg Sum.inr
      apply congrArg p
      rcases (hBlockMem _ _ o s).mp ho₁ with ⟨hxo,rfl⟩ | ⟨hxo,rfl⟩
      · exact Subtype.ext (hxo.symm.trans (((hBlockMem _ _ o true).mp ho₂).resolve_right
          (fun h => Bool.noConfusion h.2)).1)
      · apply pairing.swap.injective
        exact Subtype.ext (hxo.symm.trans (((hBlockMem _ _ o false).mp ho₂).resolve_left
          (fun h => Bool.noConfusion h.2)).1)
  · ext ⟨o,s⟩
    simp only [mem_biUnion,mem_product,mem_univ,and_true]
    constructor
    · rintro ⟨j,hj,hMember⟩
      rcases j with l | ⟨p',q'⟩
      · exact ((hRowMem l o s).mp hMember).1
      · obtain ⟨x,hx⟩ := (hPair p' q').mp hj
        rcases pair_components hx with ⟨rfl,rfl⟩
        rcases (hBlockMem _ _ o s).mp hMember with ⟨rfl,_⟩ | ⟨rfl,_⟩
        · exact (hEnds x).1
        · exact (hEnds x).2
    · intro ho
      by_cases hUsed : owner o ∈ rows ∧ positive o=s
      · exact ⟨Sum.inl (owner o),(hRow _).mpr hUsed.1,(hRowMem _ _ _).mpr ⟨ho,rfl,hUsed.2⟩⟩
      · cases s
        · have hNeg : o ∈ negatives := mem_sdiff.mpr ⟨ho,fun h => hUsed
            ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩⟩
          let v : negatives := ⟨o,hNeg⟩
          let x := pairing.swap.symm v
          have hx : (pairing.swap x).val = o := congrArg Subtype.val (pairing.swap.apply_symm_apply v)
          refine ⟨Sum.inr (p x),(hPair _ _).mpr ⟨x,rfl⟩,(hBlockMem _ _ _ _).mpr (Or.inr ⟨hx.symm,rfl⟩)⟩
        · have hPos : o ∈ positives := mem_sdiff.mpr ⟨ho,fun h => hUsed
            ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩⟩
          let x : positives := ⟨o,hPos⟩
          exact ⟨Sum.inr (p x),(hPair _ _).mpr ⟨x,rfl⟩,(hBlockMem _ _ _ _).mpr (Or.inl ⟨rfl,rfl⟩)⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Cube Layout -/

section

/-! Place the tagged reserve vertices at distinct Boolean cube vertices. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem exists_reserve_cube (R : Triple G) (hNonempty : 0 < (taggedVertices R).card) :
    ∃ (d : ℕ) (place : taggedVertices R ↪ Cube d) (value : Cube d → Charge G),
      Fintype.card (Cube d) ≤ 2*(taggedVertices R).card ∧
      (∀ v : taggedVertices R, value (place v) = vertexCharge v.val) ∧
      (∀ x ∉ Set.range place, value x = 0) ∧
      ∀ S : Triple G, BalancedZero S → (∀ i, S i ⊆ R i) →
        ∃ r : Cube d → ℤ,
          (∀ x, (r x = 1 ↔ ∃ v : taggedVertices R, v.val ∈ taggedVertices S ∧ place v = x) ∧
            (r x = 0 ∨ r x = 1)) ∧
          (∑ x, r x • value x) = 0 := by
  classical
  let H := (taggedVertices R).card
  have hCube : ∃ d : ℕ, H ≤ 2^d ∧ 2^d ≤ 2*H := by
    refine ⟨Nat.log 2 H+1,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le,?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.ne_of_gt hNonempty))
  obtain ⟨d,hLower,hUpperBound⟩ := hCube
  have hPlace : Fintype.card (taggedVertices R) ≤ Fintype.card (Cube d) := by
    rw [ReserveMarking.card_cube,Fintype.card_coe]
    exact hLower
  obtain ⟨place⟩ : Nonempty (taggedVertices R ↪ Cube d) :=
    Function.Embedding.nonempty_of_card_le hPlace
  let value (x : Cube d) : Charge G := if hx : x ∈ Set.range place then vertexCharge hx.choose.val else 0
  have hVal (v : taggedVertices R) : value (place v) = vertexCharge v.val := by
    have hAt : place v ∈ Set.range place := ⟨v,rfl⟩
    simp only [value,dif_pos hAt]
    rw [place.injective hAt.choose_spec]
  have hUpper : Fintype.card (Cube d) ≤ 2*H := by
    rw [ReserveMarking.card_cube]
    exact hUpperBound
  refine ⟨d,place,value,hUpper,hVal,fun x hx => by simp only [value,dif_neg hx],?_⟩
  intro S hBal hSub
  let inputs := (univ : Finset (taggedVertices R)).filter (fun v => v.val ∈ taggedVertices S)
  let r (x : Cube d) : ℤ := if x ∈ inputs.image place then 1 else 0
  have hInputs : inputs.image Subtype.val = taggedVertices S := by
    ext ⟨i,x⟩
    constructor
    · intro hx
      obtain ⟨v,hv,he⟩ := mem_image.mp hx
      exact he ▸ (mem_filter.mp hv).2
    · intro hx
      have hTag : (i,x) ∈ taggedVertices R :=
        (mem_taggedVertices _ _ _).mpr (hSub i ((mem_taggedVertices _ _ _).mp hx))
      exact mem_image.mpr ⟨⟨(i,x),hTag⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hSelected (x : Cube d) : r x = 1 ↔ x ∈ inputs.image place := by
    by_cases hx : x ∈ inputs.image place
    · simp only [r,if_pos hx,hx]
    · simp only [r,if_neg hx,hx,zero_ne_one]
  have hCases (x : Cube d) : r x = 0 ∨ r x = 1 := by
    by_cases hx : x ∈ inputs.image place
    · exact Or.inr (if_pos hx)
    · exact Or.inl (if_neg hx)
  refine ⟨r,fun x => ⟨?_,hCases x⟩,?_⟩
  · rw [hSelected]
    simp only [inputs, mem_image,mem_filter,mem_univ,true_and]
  have hTerms (x : Cube d) : r x • value x = if x ∈ inputs.image place then value x else 0 := by
    by_cases hx : x ∈ inputs.image place
    · simp only [r,if_pos hx,one_zsmul]
    · simp only [r,if_neg hx,zero_zsmul]
  rw [show (∑ x, r x • value x) = ∑ x ∈ inputs.image place, value x by
    simp_rw [hTerms]
    rw [← sum_filter]
    have hSet : univ.filter (fun x => x ∈ inputs.image place) = inputs.image place := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
    rw [hSet]]
  rw [sum_image place.injective.injOn]
  simp only [hVal]
  rw [← sum_image (Subtype.val_injective.injOn),hInputs,← blockCharge]
  exact (balanced_iff_charge_zero S).mp hBal

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Reserve Relations -/

section

/-! A single signed relation library serves every balanced subset of the reserve. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n : ℕ} [NeZero n]

structure ReserveRelationLibrary (R : Triple (ZMod n)) where
  d : ℕ
  place : taggedVertices R ↪ Cube d
  value : Cube d → Charge (ZMod n)
  bounded_size : Fintype.card (Cube d) ≤ 2*(taggedVertices R).card
  input_value : ∀ v : taggedVertices R, value (place v) = vertexCharge v.val
  empty_value : ∀ x ∉ Set.range place, value x = 0

def ReserveRelationLibrary.label {R : Triple (ZMod n)} (L : ReserveRelationLibrary R) (x : Cube L.d) : ZMod n :=
  (L.value x).1

def ReserveRelationLibrary.coordinate {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (x : Cube L.d) (i : Fin 2) : ℤ :=
  ![(L.value x).2.1,(L.value x).2.2] i

theorem ReserveRelationLibrary.coordinate_bound {R : Triple (ZMod n)} (L : ReserveRelationLibrary R) (x : Cube L.d) (i : Fin 2) :
    |L.coordinate x i| ≤ 1 := by
  by_cases h : x ∈ Set.range L.place
  · obtain ⟨⟨⟨j,y⟩,hy⟩,rfl⟩ := h
    change |![((L.value (L.place ⟨(j,y),hy⟩)).2.1),((L.value (L.place ⟨(j,y),hy⟩)).2.2)] i| ≤ 1
    rw [L.input_value]
    fin_cases i <;> fin_cases j <;> norm_num [vertexCharge]
  · rw [ReserveRelationLibrary.coordinate,L.empty_value x h]
    fin_cases i <;> norm_num

/-- There is one library for the entire reserve. Every balanced subset selects
a sublist whose inputs are precisely that subset and whose formal sum contains
no auxiliary terms. -/
theorem exists_relation_library_for_reserve (R : Triple (ZMod n))
    (hNonempty : 0 < (taggedVertices R).card) {b : ℕ} (hb : n < 2^b) :
    ∃ L : ReserveRelationLibrary R,
      ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
        ∃ chosen : Finset (Σ row : ExactRelationRow L.d b (Fin 2), Fin (exactRowCapacity row) × Bool),
          (∀ token ∈ chosen, ∀ x, token.1 = Sum.inl x →
            (∃ v : taggedVertices R, v.val ∈ taggedVertices S ∧ L.place v=x) ∧ token.2.2=true) ∧
          (∀ v : taggedVertices R, v.val ∈ taggedVertices S →
            ∃ token ∈ chosen, token.1=Sum.inl (L.place v)) ∧
          ∀ (input : Cube L.d → ℤ) (digits : ℕ → Cube L.d → ℤ) (coords : Fin 2 → Cube L.d → ℤ),
            (∑ token ∈ chosen, signedValue token.2.2
              (exactRowValue L.label L.coordinate input digits coords token.1)) =
            ∑ v ∈ (univ : Finset (taggedVertices R)).filter (fun v => v.val ∈ taggedVertices S),
              input (L.place v) := by
  classical
  obtain ⟨d,place,value,hSize,hValue,hEmpty,hChoose⟩ := exists_reserve_cube R hNonempty
  let L : ReserveRelationLibrary R := ⟨d,place,value,hSize,hValue,hEmpty⟩
  refine ⟨L,fun S hBal hSub => ?_⟩
  obtain ⟨r,hr,hZero⟩ := hChoose S hBal hSub
  have hCyclic : ∑ x, (r x : ZMod n)*L.label x = 0 := by
    have h := congrArg Prod.fst hZero
    rw [Prod.fst_sum] at h
    change (∑ x, r x • L.label x) = 0 at h
    simpa only [zsmul_eq_mul] using h
  have hInt (i : Fin 2) : ∑ x, r x*L.coordinate x i = 0 := by
    have h := congrArg Prod.snd hZero
    rw [Prod.snd_sum] at h
    fin_cases i
    · have hh := congrArg Prod.fst h
      rw [Prod.fst_sum] at hh
      change (∑ x : Cube d, r x • (value x).2.1) = 0 at hh
      change (∑ x : Cube d, r x*(value x).2.1) = 0
      simpa only [zsmul_eq_mul,Int.cast_id] using hh
    · have hh := congrArg Prod.snd h
      rw [Prod.snd_sum] at hh
      change (∑ x : Cube d, r x • (value x).2.2) = 0 at hh
      change (∑ x : Cube d, r x*(value x).2.2) = 0
      simpa only [zsmul_eq_mul,Int.cast_id] using hh
  obtain ⟨chosen,hHas,hAll,hSum⟩ := exact_relation_table_for_selection hb L.label L.coordinate r
    (fun x => (hr x).2) L.coordinate_bound hCyclic hInt
  refine ⟨chosen,?_ ,?_ ,?_⟩
  · intro token ht x he
    obtain ⟨hR,hPos⟩ := hHas token ht x he
    exact ⟨(hr x).1.mp hR,hPos⟩
  · intro v hv
    exact hAll (L.place v) ((hr _).1.mpr ⟨v,hv,rfl⟩)
  · intro input digits coords
    let selected := (univ : Finset (taggedVertices R)).filter (fun v => v.val ∈ taggedVertices S)
    have hWeight (x : Cube d) : r x*input x = if x ∈ selected.image place then input x else 0 := by
      by_cases hx : x ∈ selected.image place
      · obtain ⟨v,hv,he⟩ := mem_image.mp hx
        simp [hx,(hr x).1.mpr ⟨v,(mem_filter.mp hv).2,he⟩]
      · have hNo : r x ≠ 1 := by
          intro hR
          obtain ⟨v,hv,he⟩ := (hr x).1.mp hR
          exact hx (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,he⟩)
        simp [hx,((hr x).2.resolve_right hNo)]
    rw [hSum]
    change (∑ x : Cube d, r x*input x) = _
    simp_rw [hWeight]
    rw [← sum_filter,show (univ.filter (fun x => x ∈ selected.image place)) = selected.image place by ext x; simp,
      sum_image place.injective.injOn]

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Term Lists -/

section

/-! Expand reserve rows into lists of signed input and auxiliary occurrences. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open CubeTransfers DigitTrades

noncomputable section

variable {d b n : ℕ}

inductive ExactSymbol (d : ℕ) : Type
  | input (x : Cube d)
  | digit (j : ℕ) (x : Cube d)
  | coordinate (k : Fin 2) (x : Cube d)

def ExactSymbol.evaluate (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ)
    (coords : Fin 2 → Cube d → ℤ) : ExactSymbol d → ℤ
  | .input x => input x
  | .digit j x => digits j x
  | .coordinate k x => coords k x

def exactRowTerms (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) :
    ExactRelationRow d b (Fin 2) → List (ExactSymbol d × ℤ)
  | .inl x => [(ExactSymbol.input x,1)] ++
      List.ofFn (fun j : Fin b => (.digit j x,-(digit 2 (a x).val j.val : ℤ))) ++
      List.ofFn (fun k : Fin 2 => (.coordinate k x,-w x k))
  | .inr (.inl x) => List.ofFn (fun j : Fin b => (.digit j x,digit 2 n j.val))
  | .inr (.inr (.inl (j,x))) => [(.digit j x,2),(.digit (j.val+1) x,-1)]
  | .inr (.inr (.inr (.inl (k,e)))) => [(.coordinate k e.val.2,1),(.coordinate k e.val.1,-1)]
  | .inr (.inr (.inr (.inr (j,e)))) => [(.digit j e.val.2,1),(.digit j e.val.1,-1)]

theorem exact_row_terms_evaluate (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ)
    (row : ExactRelationRow d b (Fin 2)) :
    ((exactRowTerms a w row).map (fun u => u.2 * ExactSymbol.evaluate input digits coords u.1)).sum =
      exactRowValue a w input digits coords row := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowTerms,exactRowValue,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.map_ofFn,List.sum_ofFn,ExactSymbol.evaluate,
      Function.comp_apply,one_mul,neg_mul,add_zero,sum_neg_distrib,sub_eq_add_neg] <;> abel
  · simp [exactRowTerms,exactRowValue,List.map_ofFn,List.sum_ofFn,ExactSymbol.evaluate]
  · simp [exactRowTerms,exactRowValue,ExactSymbol.evaluate,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowValue,ExactSymbol.evaluate,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowValue,ExactSymbol.evaluate,sub_eq_add_neg]

def signedTerms {U : Type*} (terms : List (U × ℤ)) : List (U × Bool) :=
  terms.flatMap (fun item => List.replicate item.2.natAbs (item.1,decide (0 ≤ item.2)))

theorem signed_terms_evaluate {U : Type*} (terms : List (U × ℤ)) (value : U → ℤ) :
    ((signedTerms terms).map (fun x => signedValue x.2 (value x.1))).sum =
      (terms.map (fun x => x.2*value x.1)).sum := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,c⟩ := head
    simp only [signedTerms,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_replicate,List.sum_replicate]
    rw [show ((tail.flatMap (fun item => List.replicate item.2.natAbs (item.1,decide (0 ≤ item.2)))).map
      (fun x => signedValue x.2 (value x.1))).sum = _ from ih]
    rw [nsmul_eq_mul]
    by_cases hc : 0 ≤ c
    · simp [signedValue,hc,Int.natAbs_of_nonneg hc]
    · have hf : (c.natAbs : ℤ) = -c := by rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (by omega : 0 ≤ -c)]
      simp [signedValue,hc,hf]

theorem exact_signed_row_evaluates (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ)
    (row : ExactRelationRow d b (Fin 2)) :
    ((signedTerms (exactRowTerms a w row)).map
      (fun u => signedValue u.2 (ExactSymbol.evaluate input digits coords u.1))).sum =
        exactRowValue a w input digits coords row :=
  (signed_terms_evaluate _ _).trans (exact_row_terms_evaluate a w input digits coords row)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Token Terms -/

section

/-! A signed row token records a distinct list of signed occurrences. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open CubeTransfers

noncomputable section

variable {d b n : ℕ}

abbrev ExactRowToken (d b : ℕ) :=
  Σ row : ExactRelationRow d b (Fin 2), Fin (exactRowCapacity row) × Bool

def exactTokenTerms (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) (token : ExactRowToken d b) :
    List (ExactSymbol d × Bool) :=
  (signedTerms (exactRowTerms a w token.1)).map (fun s => (s.1,if token.2.2 then s.2 else !s.2))

private theorem signed_list_negate {U : Type*} (terms : List (U × Bool)) (value : U → ℤ) :
    (terms.map (fun u => signedValue (!u.2) (value u.1))).sum =
      -(terms.map (fun u => signedValue u.2 (value u.1))).sum := by
  induction terms with
  | nil => simp
  | cons u tail ih =>
    rcases u with ⟨x,c⟩
    cases c <;> simp only [List.map_cons,List.sum_cons] <;> rw [ih] <;> simp [signedValue] <;> ring

theorem exact_token_terms_evaluate (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ)
    (token : ExactRowToken d b) :
    ((exactTokenTerms a w token).map
      (fun u => signedValue u.2 (ExactSymbol.evaluate input digits coords u.1))).sum =
      signedValue token.2.2 (exactRowValue a w input digits coords token.1) := by
  have hEval := exact_signed_row_evaluates a w input digits coords token.1
  by_cases h : token.2.2 = true
  · simpa only [exactTokenTerms,List.map_map,Function.comp_def,h,ite_true,signedValue,Prod.eta] using hEval
  · have hFalse : token.2.2 = false := Bool.eq_false_of_not_eq_true h
    simp only [exactTokenTerms,List.map_map,Function.comp_def,hFalse,Bool.false_eq_true,ite_false]
    rw [signed_list_negate,hEval]
    simp [signedValue,hFalse]

theorem exact_token_terms_evaluate_sum (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (selected : Finset (ExactRowToken d b))
    (input : Cube d → ℤ) (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ) :
    (∑ token ∈ selected, ((exactTokenTerms a w token).map
      (fun u => signedValue u.2 (ExactSymbol.evaluate input digits coords u.1))).sum) =
      ∑ token ∈ selected, signedValue token.2.2 (exactRowValue a w input digits coords token.1) :=
  sum_congr rfl (fun token _ => exact_token_terms_evaluate a w input digits coords token)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Occurrence Sum -/

section

/-! Formal cancellation as a sum over distinct indexed auxiliary occurrences. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open CubeTransfers

noncomputable section

variable {d b n : ℕ}

abbrev RowOccurrence (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) (b : ℕ) :=
  Σ token : ExactRowToken d b, Fin (exactTokenTerms a w token).length

def occurrenceTerm (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (o : RowOccurrence a w b) : ExactSymbol d × Bool :=
  (exactTokenTerms a w o.1).get o.2

def ExactSymbol.IsAuxiliary : ExactSymbol d → Prop
  | .input _ => False
  | _ => True

def auxiliaryOccurrences (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (keys : Finset (ExactRowToken d b)) : Finset (RowOccurrence a w b) :=
  (keys.sigma (fun _ => univ)).filter (fun o => (occurrenceTerm a w o).1.IsAuxiliary)

private theorem sum_indexed_signed_terms {U : Type*} (l : List (U × Bool)) (f : U → ℤ) :
    (∑ i : Fin l.length, signedValue (l.get i).2 (f (l.get i).1)) =
      (l.map (fun u => signedValue u.2 (f u.1))).sum := by
  rw [← List.sum_ofFn]
  conv_rhs => rw [← List.ofFn_get l,List.map_ofFn]
  rfl

theorem auxiliary_occurrence_cancellation (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (all selected : Finset (ExactRowToken d b)) (hSub : selected ⊆ all)
    (hZero : ∀ (digits : ℕ → Cube d → ℤ) (coords : Fin 2 → Cube d → ℤ),
      (∑ token ∈ selected, signedValue token.2.2
        (exactRowValue a w (fun _ => 0) digits coords token.1)) = 0)
    (u : ExactSymbol d) (hu : ∀ x, u ≠ ExactSymbol.input x) :
    (∑ o ∈ (auxiliaryOccurrences a w all).filter (fun o => o.1 ∈ selected ∧ (occurrenceTerm a w o).1=u),
      if (occurrenceTerm a w o).2 then (1 : ℤ) else -1) = 0 := by
  let digits (j : ℕ) (x : Cube d) : ℤ := if ExactSymbol.digit j x = u then 1 else 0
  let coords (k : Fin 2) (x : Cube d) : ℤ := if ExactSymbol.coordinate k x = u then 1 else 0
  let F := ExactSymbol.evaluate (fun _ => 0) digits coords
  have hF (v : ExactSymbol d) : F v = if v=u then 1 else 0 := by
    cases v
    · simp [F,ExactSymbol.evaluate,ne_comm,hu]
    · rfl
    · rfl
  have hSubset (o : RowOccurrence a w b) (ho : o.1 ∈ selected) (hSymbol : (occurrenceTerm a w o).1=u) :
      o ∈ auxiliaryOccurrences a w all := by
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨hSub ho,mem_univ _⟩,?_⟩
    rw [hSymbol]
    cases u with
    | input x => exact (hu x rfl).elim
    | digit _ _ => trivial
    | coordinate _ _ => trivial
  let S := selected.sigma (fun token => univ : ∀ token : ExactRowToken d b, Finset (Fin (exactTokenTerms a w token).length))
  have hSet : (auxiliaryOccurrences a w all).filter
      (fun o => o.1 ∈ selected ∧ (occurrenceTerm a w o).1=u) =
      S.filter (fun o => (occurrenceTerm a w o).1=u) := by
    ext o
    simp only [mem_filter,S,mem_sigma,mem_univ,and_true]
    exact ⟨fun ⟨_,ho,hu⟩ => ⟨ho,hu⟩,fun ⟨ho,hu⟩ => ⟨hSubset o ho hu,ho,hu⟩⟩
  have hEval (o : RowOccurrence a w b) :
      (if (occurrenceTerm a w o).1=u then (if (occurrenceTerm a w o).2 then (1 : ℤ) else -1) else 0) =
      signedValue (occurrenceTerm a w o).2 (F (occurrenceTerm a w o).1) := by
    rw [hF]
    by_cases he : (occurrenceTerm a w o).1=u <;> cases (occurrenceTerm a w o).2 <;> simp [signedValue,he]
  rw [hSet,sum_filter]
  simp_rw [hEval]
  rw [sum_sigma]
  simp_rw [occurrenceTerm, sum_indexed_signed_terms]
  exact (exact_token_terms_evaluate_sum a w selected (fun _ => 0) digits coords).trans (hZero digits coords)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Library Partition -/

section

/-! Turn reserve row cancellation into a partition with one copy of every selected input. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige CubeTransfers

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

def ReserveRelationLibrary.tokens (L : ReserveRelationLibrary R) (b : ℕ) :
    Finset (ExactRowToken L.d b) :=
  univ.filter (fun t => ∀ x, t.1 = Sum.inl x → x ∈ Set.range L.place ∧ t.2.2 = true)

abbrev ReserveRelationLibrary.Occurrence (L : ReserveRelationLibrary R) (b : ℕ) :=
  RowOccurrence L.label L.coordinate b

def ReserveRelationLibrary.occurrences (L : ReserveRelationLibrary R) (b : ℕ) :
    Finset (L.Occurrence b) := auxiliaryOccurrences L.label L.coordinate (L.tokens b)

abbrev ReserveRelationLibrary.BlockIndex (L : ReserveRelationLibrary R) (b : ℕ) :=
  ExactRowToken L.d b ⊕ (L.Occurrence b × L.Occurrence b)

def ReserveRelationLibrary.auxiliaryBlock (L : ReserveRelationLibrary R) (b : ℕ) :
    L.BlockIndex b → Finset (L.Occurrence b × Bool) :=
  auxiliaryCopiesBlock (L.occurrences b) Sigma.fst
    (fun o => (occurrenceTerm L.label L.coordinate o).2)

def ReserveRelationLibrary.inputToken (L : ReserveRelationLibrary R) (b : ℕ)
    (v : taggedVertices R) : ExactRowToken L.d b :=
  ⟨Sum.inl (L.place v),(0 : Fin 1),true⟩

theorem ReserveRelationLibrary.inputToken_injective (L : ReserveRelationLibrary R) (b : ℕ) :
    Function.Injective (L.inputToken b) := by
  intro x y h
  apply L.place.injective
  exact Sum.inl.inj (congrArg Sigma.fst h)

theorem ReserveRelationLibrary.eq_inputToken (L : ReserveRelationLibrary R)
    (v : taggedVertices R) (t : ExactRowToken L.d b) (hRow : t.1 = Sum.inl (L.place v))
    (hSign : t.2.2 = true) : t = L.inputToken b v := by
  obtain ⟨row,x,s⟩ := t
  change row = Sum.inl (L.place v) at hRow
  change s = true at hSign
  subst row
  subst s
  change Fin 1 at x
  have hx : x = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hx]
  rfl

theorem ReserveRelationLibrary.inputToken_mem (L : ReserveRelationLibrary R) (b : ℕ)
    (v : taggedVertices R) : L.inputToken b v ∈ L.tokens b := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun x h => ⟨⟨v,?_⟩,rfl⟩⟩
  exact Sum.inl.inj h

/-- A fixed library comes with a disjoint selection of blocks for every balanced
reserve subset, covering all the auxiliary copies and exactly the required inputs. -/
theorem exists_partitioning_reserve_library (R : Triple (ZMod n)) (hR : 0 < (taggedVertices R).card)
    {b : ℕ} (hb : n < 2^b) :
    ∃ L : ReserveRelationLibrary R, ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
      ∃ chosen : Finset (L.BlockIndex b),
        (∀ t, Sum.inl t ∈ chosen → t ∈ L.tokens b) ∧
        (∀ p q, Sum.inr (p,q) ∈ chosen → p ∈ L.occurrences b ∧ q ∈ L.occurrences b ∧
          (occurrenceTerm L.label L.coordinate p).1 = (occurrenceTerm L.label L.coordinate q).1) ∧
        (∀ v, Sum.inl (L.inputToken b v) ∈ chosen ↔ v.val ∈ taggedVertices S) ∧
        Set.PairwiseDisjoint (chosen : Set (L.BlockIndex b)) (L.auxiliaryBlock b) ∧
        chosen.biUnion (L.auxiliaryBlock b) = L.occurrences b ×ˢ (univ : Finset Bool) := by
  classical
  obtain ⟨L,hL⟩ := exists_relation_library_for_reserve R hR hb
  refine ⟨L,fun S hS hSub => ?_⟩
  obtain ⟨rows,hIn,hCover,hSum⟩ := hL S hS hSub
  have hRows : rows ⊆ L.tokens b := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _,fun x he => ?_⟩
    obtain ⟨⟨v,_,hv⟩,hs⟩ := hIn t ht x he
    exact ⟨⟨v,hv⟩,hs⟩
  have hFormal (digits : ℕ → Cube L.d → ℤ) (coords : Fin 2 → Cube L.d → ℤ) :
      (∑ t ∈ rows, signedValue t.2.2
        (exactRowValue L.label L.coordinate (fun _ => 0) digits coords t.1)) = 0 := by
    rw [hSum]
    simp
  let sym (o : L.Occurrence b) := (occurrenceTerm L.label L.coordinate o).1
  let sign (o : L.Occurrence b) := (occurrenceTerm L.label L.coordinate o).2
  have hCancel (a : ExactSymbol L.d) :
      (∑ o ∈ (L.occurrences b).filter (fun o => o.1 ∈ rows ∧ sym o=a),
        if sign o then (1 : ℤ) else -1) = 0 := by
    by_cases h : ∀ c, a ≠ ExactSymbol.input c
    · exact auxiliary_occurrence_cancellation L.label L.coordinate _ rows hRows hFormal a h
    · push Not at h
      obtain ⟨x,rfl⟩ := h
      have hEmpty : (L.occurrences b).filter
          (fun o => o.1 ∈ rows ∧ sym o=ExactSymbol.input x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro o ho
        obtain ⟨ha,_,hs⟩ := mem_filter.mp ho
        have hNot := (mem_filter.mp ha).2
        change (occurrenceTerm L.label L.coordinate o).1 = ExactSymbol.input x at hs
        rw [hs] at hNot
        exact hNot
      rw [hEmpty,sum_empty]
  obtain ⟨chosen,hChosen,hPairs,hDisj,hUnion⟩ := partition_auxiliary_copies
    (L.occurrences b) rows Sigma.fst sym sign hCancel
  refine ⟨chosen,fun t ht => hRows ((hChosen t).mp ht),hPairs,fun v => ?_,hDisj,hUnion⟩
  rw [hChosen]
  constructor
  · intro ht
    obtain ⟨⟨u,hu,he⟩,_⟩ := hIn _ ht (L.place v) rfl
    rwa [L.place.injective he] at hu
  · intro hv
    obtain ⟨t,ht,he⟩ := hCover v hv
    have hSign := (hIn t ht _ he).2
    rwa [← L.eq_inputToken v t he hSign]

end

end Lax902677Proofs.CompactDense

end
