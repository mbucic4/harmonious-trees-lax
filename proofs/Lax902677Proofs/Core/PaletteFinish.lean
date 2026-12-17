import Lax902677Proofs.LeafMatching

/-! Assigning the matched rows to the actual remaining leaves of each type. -/

namespace Lax902677Proofs.Compact

variable {V G I : Type*} [Finite V] [Finite G] [AddCommGroup G] {T : SimpleGraph V}

theorem rainbow_of_exact_shift_matching (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (old : (pendingᶜ : Set V) → G) (hOldInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (T.induce pendingᶜ) old)
    (shift : I → G) (leafType : pending → I) (hShift : ∀ v, old (parent v) = shift (leafType v))
    (rowType : ((Set.range old)ᶜ : Set G) → I)
    (hQuota : ∀ i, Nat.card {v // leafType v = i} = Nat.card {x // rowType x = i})
    (colour : ((Set.range old)ᶜ : Set G) → G) (hColour : Function.Injective colour)
    (hFresh : ∀ x (e : (T.induce pendingᶜ).edgeSet), colour x ≠ edgeSum old e.val)
    (hValid : ∀ x, x.val + shift (rowType x) = colour x) :
    ∃ label : V → G, IsRainbowBijection T label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  classical
  let byType (i : I) : {v // leafType v = i} ≃ {x // rowType x = i} := by
    let _ := Fintype.ofFinite {v // leafType v = i}
    let _ := Fintype.ofFinite {x // rowType x = i}
    apply Fintype.equivOfCardEq
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hQuota i
  let rows := Equiv.ofFiberEquiv byType
  have hRowType (v : pending) : rowType (rows v) = leafType v :=
    Equiv.ofFiberEquiv_map byType v
  have hSum (v : pending) : (rows v).val + old (parent v) = colour (rows v) := by
    rw [hShift v, ← hRowType v, hValid]
  apply rainbow_of_leaf_matching pending parent hLeaf old hOldInj hOld rows
  · simp only [hSum]
    exact hColour.comp rows.injective
  · intro v e
    rw [hSum]
    exact hFresh (rows v) e

/-- A matching indexed by arbitrary sites can be used directly, once each
unused row is represented exactly once. -/
theorem rainbow_of_indexed_shift_matching {U : Type*} [Finite U]
    (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (old : (pendingᶜ : Set V) → G) (hOldInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (T.induce pendingᶜ) old)
    (shift : I → G) (leafType : pending → I) (hShift : ∀ v, old (parent v) = shift (leafType v))
    (row colour : U → G) (type : U → I) (hRow : Function.Injective row)
    (hRows : Set.range row = (Set.range old)ᶜ) (hColour : Function.Injective colour)
    (hQuota : ∀ i, Nat.card {v // leafType v = i} = Nat.card {x // type x = i})
    (hFresh : ∀ x (e : (T.induce pendingᶜ).edgeSet), colour x ≠ edgeSum old e.val)
    (hValid : ∀ x, row x + shift (type x) = colour x) :
    ∃ label : V → G, IsRainbowBijection T label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  let rows : U ≃ ((Set.range old)ᶜ : Set G) := Equiv.ofBijective
    (fun x => ⟨row x, hRows ▸ Set.mem_range_self x⟩) (by
      constructor
      · intro x y h
        exact hRow (congrArg Subtype.val h)
      · intro y
        have hy : (y : G) ∈ Set.range row := by rw [hRows]; exact y.property
        obtain ⟨x, hx⟩ := hy
        exact ⟨x, Subtype.ext hx⟩)
  let rowType := type ∘ rows.symm
  have hTypes (i : I) : Nat.card {v // leafType v = i} = Nat.card {x // rowType x = i} := by
    let e : {x // type x = i} ≃ {x // rowType x = i} := Equiv.subtypeEquiv rows (fun x => by
      simp [rowType])
    exact (hQuota i).trans (Nat.card_congr e)
  refine rainbow_of_exact_shift_matching pending parent hLeaf old hOldInj hOld shift leafType hShift
    rowType hTypes (colour ∘ rows.symm) (hColour.comp rows.symm.injective) (fun x => hFresh (rows.symm x)) ?_
  intro x
  have hx : row (rows.symm x) = x.val := congrArg Subtype.val (rows.apply_symm_apply x)
  simpa only [rowType, Function.comp_apply, hx] using hValid (rows.symm x)

section ShiftTotals

open Finset

variable {U : Type*} [Fintype U] [Fintype I]

omit [Finite G] in
theorem shift_sum_by_type (shift : I → G) (type : U → I) :
    (∑ x, shift (type x)) = ∑ i, Nat.card {x // type x = i} • shift i := by
  classical
  let e := Equiv.sigmaFiberEquiv type
  calc
    _ = ∑ z : Σ i, {x // type x = i}, shift z.1 := by
      apply Fintype.sum_equiv e.symm
      intro x
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [sum_const, card_univ, Nat.card_eq_fintype_card]

omit [Finite G] in
/-- The aggregate displacement of a matching depends only on its row and column inventories. -/
theorem typed_matching_displacement (shift : I → G) (row colour : U → G) (type : U → I)
    (hValid : ∀ x, row x + shift (type x) = colour x) :
    (∑ i, Nat.card {x // type x = i} • shift i) = (∑ x, colour x) - ∑ x, row x := by
  rw [← shift_sum_by_type shift type, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← hValid x, add_sub_cancel_left]

end ShiftTotals

end Lax902677Proofs.Compact
