import Lax902677Proofs.Core.LocalTrials
import Lax902677Proofs.HallPaigeFanProbability

/-! Independence of events determined by disjoint site sets. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {S C I J : Type*} [Fintype S] [DecidableEq S] [Fintype C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem product_sum_type_pair (μ : FiniteLaw C) :
    ((FiniteLaw.product (fun _ : I ⊕ J => μ)).map (fun x => (x ∘ Sum.inl, x ∘ Sum.inr))) =
      (FiniteLaw.product (fun _ : I => μ)).pair (FiniteLaw.product (fun _ : J => μ)) := by
  classical
  apply FiniteLaw.ext_weight
  intro y
  rw [← FiniteLaw.probability_atom, ← FiniteLaw.probability_atom, FiniteLaw.probability_map]
  have hEvent (x : I ⊕ J → C) :
      (x ∘ Sum.inl, x ∘ Sum.inr) = y ↔ x = Sum.elim y.1 y.2 := by
    constructor
    · intro h
      funext i
      cases i with
      | inl a => exact congrFun (congrArg Prod.fst h) a
      | inr a => exact congrFun (congrArg Prod.snd h) a
    · rintro rfl
      exact Prod.eta _
  simp_rw [hEvent]
  simp only [FiniteLaw.probability_atom]
  change (∏ i : I ⊕ J, μ.weight (Sum.elim y.1 y.2 i)) =
    (∏ i : I, μ.weight (y.1 i)) * (∏ j : J, μ.weight (y.2 j))
  rw [Fintype.prod_sum_type]
  rfl

theorem probability_pair_and {A B : Type*} [Fintype A] [Fintype B]
    (ν : FiniteLaw A) (ρ : FiniteLaw B) (p : A → Prop) (q : B → Prop) :
    (ν.pair ρ).probability (fun x => p x.1 ∧ q x.2) = ν.probability p * ρ.probability q := by
  classical
  unfold FiniteLaw.probability
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hx : p x <;> by_cases hy : q y <;> simp [FiniteLaw.pair,hx,hy]

theorem independent_of_disjoint_sites [Nonempty C] (μ : FiniteLaw C)
    (U V : Finset S) (hDisj : Disjoint U V) (p q : (S → C) → Prop)
    (hp : ∀ a b, (∀ x ∈ U, a x = b x) → (p a ↔ p b))
    (hq : ∀ a b, (∀ x ∈ V, a x = b x) → (q a ↔ q b)) :
    let law := FiniteLaw.product (fun _ : S => μ)
    law.probability (fun x => p x ∧ q x) = law.probability p * law.probability q := by
  classical
  let law := FiniteLaw.product (fun _ : S => μ)
  let emb (W : Finset S) : W ↪ S := ⟨Subtype.val, Subtype.val_injective⟩
  let full : U ⊕ V ↪ S := ⟨Sum.elim (emb U) (emb V), by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl ((emb U).injective h)
    · have he : (x : S) = (y : S) := h
      exact (Finset.disjoint_left.mp hDisj x.property (he.symm ▸ y.property)).elim
    · have he : (x : S) = (y : S) := h
      exact (Finset.disjoint_left.mp hDisj y.property (he ▸ x.property)).elim
    · exact congrArg Sum.inr ((emb V).injective h)⟩
  let extend (W : Finset S) (a : W → C) (x : S) : C :=
    if hx : x ∈ W then a ⟨x,hx⟩ else Classical.choice inferInstance
  let p' (a : U → C) := p (extend U a)
  let q' (a : V → C) := q (extend V a)
  have hP (x : S → C) : p x ↔ p' (x ∘ emb U) := by
    apply hp
    intro i hi
    simp [extend,emb,hi]
  have hQ (x : S → C) : q x ↔ q' (x ∘ emb V) := by
    apply hq
    intro i hi
    simp [extend,emb,hi]
  have hMaps (W : Finset S) (event : (W → C) → Prop) :
      law.probability (fun x => event (x ∘ emb W)) =
        (FiniteLaw.product (fun _ : W => μ)).probability event := by
    rw [← FiniteLaw.probability_map, FiniteLaw.restrict_product_sites]
  have hMapSum (event : (U ⊕ V → C) → Prop) :
      law.probability (fun x => event (x ∘ full)) =
        (FiniteLaw.product (fun _ : U ⊕ V => μ)).probability event := by
    rw [← FiniteLaw.probability_map, FiniteLaw.restrict_product_sites]
  change law.probability _ = law.probability p * law.probability q
  rw [show p = (fun x => p' (x ∘ emb U)) from funext (fun x => propext (hP x)),
    show q = (fun x => q' (x ∘ emb V)) from funext (fun x => propext (hQ x))]
  rw [hMaps U p', hMaps V q']
  change law.probability (fun x => p' ((x ∘ full) ∘ Sum.inl) ∧ q' ((x ∘ full) ∘ Sum.inr)) = _
  rw [hMapSum (fun y => p' (y ∘ Sum.inl) ∧ q' (y ∘ Sum.inr))]
  let combine (y : U ⊕ V → C) := (y ∘ Sum.inl, y ∘ Sum.inr)
  change (FiniteLaw.product (fun _ : U ⊕ V => μ)).probability
    (fun y => p' (combine y).1 ∧ q' (combine y).2) = _
  rw [← FiniteLaw.probability_map (FiniteLaw.product (fun _ : U ⊕ V => μ)) combine
    (fun y => p' y.1 ∧ q' y.2)]
  change ((FiniteLaw.product (fun _ : U ⊕ V => μ)).map (fun y => (y ∘ Sum.inl, y ∘ Sum.inr))).probability
    (fun y => p' y.1 ∧ q' y.2) = _
  rw [product_sum_type_pair, probability_pair_and]

end

end Lax902677Proofs.CompactDense
