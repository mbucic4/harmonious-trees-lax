import Lax902677Proofs.Core.CyclicFibres
import Lax902677Proofs.Core.LocalTrials

/-! A one-variable catalogue of simultaneous cyclic affine requests. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {C J : Type*} [Fintype C] [DecidableEq J]

def affineSites (requests : Finset J) (k : J → ℤ) (c : J → ZMod n)
    (offsets : J → Finset (ZMod n)) (x : ZMod n) : Finset (ZMod n) :=
  requests.biUnion (fun j => (offsets j).image (fun u => (k j : ZMod n)*x+c j+u))

theorem count_affine_site_uses (requests : Finset J) (k : J → ℤ) (c : J → ZMod n)
    (offsets : J → Finset (ZMod n)) (hk : ∀ j ∈ requests, k j ≠ 0)
    (choices : Finset (ZMod n)) (y : ZMod n) :
    (choices.filter (fun x => y ∈ affineSites requests k c offsets x)).card ≤
      ∑ j ∈ requests, (offsets j).card * (k j).natAbs := by
  classical
  let fibres (j : J) (u : ZMod n) := (univ : Finset (ZMod n)).filter
    (fun x => (k j : ZMod n)*x+(c j+u)=y)
  let domains (j : J) := (offsets j).biUnion (fibres j)
  have hSubset : choices.filter (fun x => y ∈ affineSites requests k c offsets x) ⊆
      requests.biUnion domains := by
    intro x hx
    obtain ⟨j,hj,hu⟩ := mem_biUnion.mp (mem_filter.mp hx).2
    obtain ⟨u,hu,hVal⟩ := mem_image.mp hu
    exact mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr
      ⟨mem_univ _,by simpa only [add_assoc] using hVal⟩⟩⟩
  apply (card_le_card hSubset).trans (card_biUnion_le.trans _)
  apply sum_le_sum
  intro j hj
  apply card_biUnion_le.trans
  calc
    (∑ u ∈ offsets j, (fibres j u).card) ≤ ∑ _u ∈ offsets j, (k j).natAbs :=
      sum_le_sum (fun u _ => int_affine_fibre_card_le (hk j hj) (c j+u) y)
    _ = _ := by simp [nsmul_eq_mul]

theorem count_forbidden_affine_choices (requests : Finset J) (k : J → ℤ) (c : J → ZMod n)
    (hk : ∀ j ∈ requests, k j ≠ 0) (choices forbidden : Finset (ZMod n)) :
    (choices.filter (fun x => ∃ j ∈ requests, (k j : ZMod n)*x+c j ∈ forbidden)).card ≤
      forbidden.card * ∑ j ∈ requests, (k j).natAbs := by
  classical
  let domains (j : J) := (univ : Finset (ZMod n)).filter
    (fun x => (k j : ZMod n)*x+c j ∈ forbidden)
  have hSub : choices.filter (fun x => ∃ j ∈ requests, (k j : ZMod n)*x+c j ∈ forbidden) ⊆
      requests.biUnion domains := by
    intro x hx
    obtain ⟨j,hj,hVal⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hVal⟩⟩
  apply (card_le_card hSub).trans (card_biUnion_le.trans _)
  rw [mul_sum]
  exact sum_le_sum (fun j hj => int_affine_preimage_card_le (hk j hj) (c j) forbidden)

/-- Uniform chance of success on valid trials and finite affine fibres give an
exponential failure estimate for each catalogue entry. -/
theorem affine_catalogue_lower_tail (μ : FiniteLaw C) (requests : Finset J)
    (k : J → ℤ) (c : J → ZMod n) (offsets : J → Finset (ZMod n))
    (hk : ∀ j ∈ requests, k j ≠ 0) (choices : Finset (ZMod n))
    (event : ZMod n → (ZMod n → C) → Prop) (K : ℕ) (hK : 0 < K)
    (hBudget : (∑ j ∈ requests, (offsets j).card * (k j).natAbs) ≤ K)
    (hLocal : ∀ x ∈ choices, ∀ a b : ZMod n → C,
      (∀ s ∈ affineSites requests k c offsets x, a s = b s) → (event x a ↔ event x b))
    {t q d : ℝ} (ht : 0 ≤ t) (htK : t*K ≤ 1)
    (hChance : ∀ x ∈ choices, q ≤ (FiniteLaw.product (fun _ : ZMod n => μ)).probability (event x)) :
    (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun x => ((successfulTrials choices event x).card : ℝ) ≤ choices.card*q-d) ≤
      2*Real.exp (-(t*d)+(n : ℝ)*(t*K)^2) := by
  simpa only [ZMod.card] using local_trial_count_lower_tail μ choices
    (affineSites requests k c offsets) event K hK hLocal
    (fun y => (count_affine_site_uses requests k c offsets hk choices y).trans hBudget) ht htK hChance

/-- A large collection of successful catalogue choices survives both forbidden
sites and extra nonconstant equalities. -/
theorem choose_fresh_affine_trial {E : Type*} [DecidableEq E]
    (requests : Finset J) (k : J → ℤ) (c : J → ZMod n) (hk : ∀ j ∈ requests, k j ≠ 0)
    (tests : Finset E) (slopes : E → ℤ) (constant : E → ZMod n)
    (hSlope : ∀ e ∈ tests, slopes e ≠ 0) (successes forbidden : Finset (ZMod n))
    (hCount : forbidden.card * (∑ j ∈ requests, (k j).natAbs) +
      (∑ e ∈ tests, (slopes e).natAbs) < successes.card) :
    ∃ x ∈ successes,
      (∀ j ∈ requests, (k j : ZMod n)*x+c j ∉ forbidden) ∧
      ∀ e ∈ tests, (slopes e : ZMod n)*x+constant e ≠ 0 := by
  classical
  let hits := successes.filter (fun x => ∃ j ∈ requests, (k j : ZMod n)*x+c j ∈ forbidden)
  let fibre (e : E) := (univ : Finset (ZMod n)).filter (fun x => (slopes e : ZMod n)*x+constant e=0)
  let excluded := hits ∪ tests.biUnion fibre
  have hHits := count_forbidden_affine_choices requests k c hk successes forbidden
  have hFibres : (tests.biUnion fibre).card ≤ ∑ e ∈ tests, (slopes e).natAbs :=
    card_biUnion_le.trans (sum_le_sum (fun e he => int_affine_fibre_card_le (hSlope e he) (constant e) 0))
  have hBad : excluded.card < successes.card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add hHits hFibres).trans_lt hCount)
  have hPick : ∃ x ∈ successes, x ∉ excluded := by
    by_contra! h
    exact (not_le_of_gt hBad) (card_le_card h)
  obtain ⟨x,hx,hFresh⟩ := hPick
  refine ⟨x,hx,fun j hj hf => ?_,fun e he hTest => ?_⟩
  · exact hFresh (mem_union_left _ (mem_filter.mpr ⟨hx,⟨j,hj,hf⟩⟩))
  · exact hFresh (mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,hTest⟩⟩))

end

end Lax902677Proofs.CompactDense
