import Lax902677Proofs.HallPaigeAssembly
import Lax902677Proofs.HallPaigeGreedy

/-! Charge of a collection of tagged vertices in the exact matching appendix. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

abbrev Charge (G : Type*) := G × ℤ × ℤ

def vertexCharge (v : Fin 3 × G) : Charge G :=
  (v.2, ![1,0,-1] v.1, ![0,1,-1] v.1)

def blockCharge (A : Triple G) : Charge G :=
  ∑ v ∈ taggedVertices A, vertexCharge v

theorem blockCharge_eq (A : Triple G) :
    blockCharge A = (∑ i, ∑ x ∈ A i, x,
      ((A 0).card : ℤ)-(A 2).card, ((A 1).card : ℤ)-(A 2).card) := by
  classical
  have hSum : ∀ (f : Fin 3 × G → Charge G), (∑ v ∈ taggedVertices A, f v) =
      ∑ i, ∑ x ∈ A i, f (i,x) := by
    intro f
    rw [taggedVertices, sum_map, sum_sigma]
    rfl
  rw [blockCharge,hSum]
  apply Prod.ext
  · simp only [vertexCharge, Prod.fst_sum]
  · apply Prod.ext
    · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Fin.sum_univ_three]
      change (∑ _x ∈ A 0, (1 : ℤ)) + (∑ _x ∈ A 1, (0 : ℤ)) + (∑ _x ∈ A 2, (-1 : ℤ)) = _
      simp [nsmul_eq_mul,sub_eq_add_neg]
    · simp only [Prod.snd_add, Prod.snd_sum, Fin.sum_univ_three]
      change (∑ _x ∈ A 0, (0 : ℤ)) + (∑ _x ∈ A 1, (1 : ℤ)) + (∑ _x ∈ A 2, (-1 : ℤ)) = _
      simp [nsmul_eq_mul,sub_eq_add_neg]

theorem balanced_iff_charge_zero (A : Triple G) : BalancedZero A ↔ blockCharge A = 0 := by
  rw [blockCharge_eq]
  constructor
  · intro h
    have h0 := h.1 1
    have h1 := h.1 2
    simp [h0,h1,h.2]
  · intro h
    have hGroup := congrArg Prod.fst h
    have hLeft := congrArg (fun q : Charge G => q.2.1) h
    have hRight := congrArg (fun q : Charge G => q.2.2) h
    have h02 : (A 0).card = (A 2).card := by
      exact_mod_cast sub_eq_zero.mp hLeft
    have h12 : (A 1).card = (A 2).card := by
      exact_mod_cast sub_eq_zero.mp hRight
    refine ⟨?_,hGroup⟩
    intro i
    fin_cases i
    · rfl
    · exact h12.trans h02.symm
    · exact h02.symm

theorem blockCharge_union {A B : Triple G} (hDisj : ∀ i, Disjoint (A i) (B i)) :
    blockCharge (fun i => A i ∪ B i) = blockCharge A + blockCharge B := by
  have hUnion : taggedVertices (fun i => A i ∪ B i) = taggedVertices A ∪ taggedVertices B := by
    ext ⟨i,x⟩
    simp only [mem_union,mem_taggedVertices]
  have hTagged : Disjoint (taggedVertices A) (taggedVertices B) := by
    apply disjoint_left.mpr
    rintro ⟨i,x⟩ hx hy
    exact disjoint_left.mp (hDisj i) ((mem_taggedVertices _ _ _).mp hx)
      ((mem_taggedVertices _ _ _).mp hy)
  rw [blockCharge,hUnion,sum_union hTagged]
  rfl

end Lax902677Proofs.CompactDense
