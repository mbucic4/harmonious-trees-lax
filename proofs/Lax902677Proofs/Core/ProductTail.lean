import Lax902677Proofs.Core.LocalTrials
import Lax902677Proofs.HallPaigeFanProbability

/-! Bounded differences for independent coins with varying one-site laws. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]

theorem product_coordinate_atom (μ : I → FiniteLaw C) (i : I) (c : C) :
    (FiniteLaw.product μ).probability (fun draw => draw i = c) = (μ i).weight c := by
  have hEq : (fun draw : I → C => draw i = c) = (fun draw : I → C => ∀ j ∈ ({i} : Finset I), draw j = c) :=
    funext (fun draw => propext (by simp))
  rw [hEq,product_probability_on_sites μ {i} (fun _ d => d = c),prod_singleton,FiniteLaw.probability_atom]

/-- The diagonal of independent copies of a product law has that product law.
These copies provide one common law to which the bounded-differences theorem applies. -/
theorem product_diagonal (μ : I → FiniteLaw C) :
    ((FiniteLaw.product (fun _ : I => FiniteLaw.product μ)).map (fun x i => x i i)) = FiniteLaw.product μ := by
  classical
  apply FiniteLaw.ext_weight
  intro z
  rw [← FiniteLaw.probability_atom,← FiniteLaw.probability_atom,FiniteLaw.probability_map]
  rw [show (fun x : I → I → C => (fun i => x i i) = z) =
      (fun x : I → I → C => ∀ i, x i i = z i) from funext (fun x => propext funext_iff)]
  rw [FiniteLaw.product_probability_all (fun _ : I => FiniteLaw.product μ) (fun i x => x i = z i)]
  rw [FiniteLaw.probability_atom]
  change (∏ i, (FiniteLaw.product μ).probability (fun x => x i = z i)) = ∏ i, (μ i).weight (z i)
  exact prod_congr rfl (fun i _ => product_coordinate_atom μ i (z i))

theorem product_bounded_difference_tail_variable (μ : I → FiniteLaw C)
    (f : (I → C) → ℝ) {bound t : ℝ}
    (hBound : 0 < bound) (ht : 0 ≤ t) (ht₁ : t*bound ≤ 1)
    (hLipschitz : CoordinateLipschitz f bound) (d : ℝ) :
    (FiniteLaw.product μ).probability (fun x => d ≤ |f x-(FiniteLaw.product μ).expect f|) ≤
      2*Real.exp (-(t*d)+(Fintype.card I : ℝ)*(t*bound)^2) := by
  let law := FiniteLaw.product μ
  let copy := FiniteLaw.product (fun _ : I => law)
  let diag (x : I → I → C) (i : I) := x i i
  let F := f ∘ diag
  have hMap : copy.map diag = law := product_diagonal μ
  have hMean : law.expect f = copy.expect F := by rw [← hMap,FiniteLaw.expect_map]
  have hLipschitz' : CoordinateLipschitz F bound := by
    intro i x y h
    apply hLipschitz i
    intro j hj
    exact congrFun (h j hj) j
  change law.probability _ ≤ _
  rw [hMean, ← hMap,FiniteLaw.probability_map]
  exact product_bounded_difference_tail_fintype law F hBound ht ht₁ hLipschitz' d

end

end Lax902677Proofs.CompactDense
