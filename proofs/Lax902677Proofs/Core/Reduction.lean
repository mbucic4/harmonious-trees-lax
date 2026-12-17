import Lax902677Proofs.BoundedRoutingDelete
import Lax902677Proofs.Core.HubProfile
import Lax902677Proofs.Core.PaletteScales
import Lax902677Proofs.FiniteStatement

/-! From the compact manuscript's two reductions to the main theorem. -/

namespace Lax902677Proofs.Compact

open Filter

def AllRainbowTheorem : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
  ∃ label : Fin n → ZMod n, IsRainbowBijection G label

/-- For the harmonious target, the verified rooted theorem already covers
trees with bounded deficit from a star. -/
def HubCompletionBeyondStar : Prop := ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
  Tendsto n atTop atTop → (∀ i, (G i).IsTree) → ∀ profile : HubProfile n G,
  (∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leafNeighbourCount (G i) (profile.hubs i j)) atTop atTop) →
  ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

private theorem all_rainbow_counterexamples (hFail : ¬ AllRainbowTheorem) :
    ∃ T : ℕ → RainbowCounterexample, StrictMono (fun i => (T i).order) := by
  classical
  have small (N : ℕ) : ∃ T : RainbowCounterexample, N ≤ T.order := by
    unfold AllRainbowTheorem at hFail
    push Not at hFail
    obtain ⟨n, hN, G, hTree, hNo⟩ := hFail (max N 2)
    exact ⟨⟨n, by omega, G, hTree, fun ⟨label, hp⟩ => hNo label hp⟩, (le_max_left N 2).trans hN⟩
  choose pick hOrder using small
  let T : ℕ → RainbowCounterexample := Nat.rec (pick 2) (fun _ t => pick (t.order + 1))
  exact ⟨T, strictMono_nat_of_lt_succ (fun i => hOrder ((T i).order + 1))⟩

theorem all_rainbow_of_completion (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion)
    (hHubs : HubCompletion) : AllRainbowTheorem := by
  by_contra hFail
  obtain ⟨T, hT⟩ := all_rainbow_counterexamples hFail
  obtain ⟨_, hPrefix⟩ := prefix_mass_converges hDense hFlat
  obtain ⟨ψ, hψ, ⟨hub⟩⟩ := exists_hub_profile_subsequence T hT (hPrefix T hT)
  have hRainbow := hHubs _ _ ((hT.comp hψ).tendsto_atTop) (fun i => (T (ψ i)).tree) hub
  obtain ⟨i, hi⟩ := hRainbow.exists
  exact (T (ψ i)).noRainbow hi

theorem rainbow_beyond_star_of_completion (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion)
    (hHubs : HubCompletionBeyondStar) : RainbowTheorem := by
  by_contra hFail
  obtain ⟨T, hT, hDeficit⟩ := counterexample_sequence hFail
  obtain ⟨_, hPrefix⟩ := prefix_mass_converges hDense hFlat
  obtain ⟨ψ, hψ, ⟨hub⟩⟩ := exists_hub_profile_subsequence T hT (hPrefix T hT)
  have hGrowing (j : Fin hub.count) : Tendsto (fun i => ((T (ψ i)).order : ℝ) - 1 -
      leafNeighbourCount (T (ψ i)).graph (hub.hubs i j)) atTop atTop := by
    have hIndex : Tendsto (fun i => (ψ i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
    apply tendsto_atTop_mono' _ _ hIndex
    filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop 1] with i hOne
    have hMax := leafNeighbourCount_le_largestQuota (T (ψ i)).graph (hub.hubs i j)
    have hSize := hDeficit (ψ i)
    change ψ i ≤ (T (ψ i)).order - 1 - largestQuota (T (ψ i)).graph at hSize
    have hSum : ψ i + 1 + leafNeighbourCount (T (ψ i)).graph (hub.hubs i j) ≤ (T (ψ i)).order := by omega
    have hReal : (ψ i : ℝ) + 1 + leafNeighbourCount (T (ψ i)).graph (hub.hubs i j) ≤ (T (ψ i)).order := by
      exact_mod_cast hSum
    linarith
  have hRainbow := hHubs _ _ ((hT.comp hψ).tendsto_atTop) (fun i => (T (ψ i)).tree) hub hGrowing
  obtain ⟨i, hi⟩ := hRainbow.exists
  exact (T (ψ i)).noRainbow hi

/-- Deleting one leaf reduces harmonious labelling to an unrestricted
rainbow bijection on the smaller tree. -/
theorem main_of_all_rainbow (hRainbow : AllRainbowTheorem) : MainTheorem := by
  obtain ⟨N, hN⟩ := hRainbow
  refine ⟨max 2 (N + 1), le_max_left _ _, ?_⟩
  intro n hn G hTree
  have hnTwo : 2 ≤ n := by omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < n by omega))
  obtain ⟨leaf, g, hLeaf⟩ := exists_leafAt hTree
  let H := G.induce {v | v ≠ leaf}
  have hSize : Fintype.card {v : Fin n // v ≠ leaf} = n - 1 := by
    rw [← Nat.card_eq_fintype_card, card_delete_vertex leaf, Nat.card_fin]
  let iso := H.overFinIso hSize
  obtain ⟨old, hold⟩ := hN (n - 1) (by omega) _ (iso.isTree_iff.mp (isTree_delete_direct_leaf hTree hLeaf))
  have hr : ∃ label : {v : Fin n // v ≠ leaf} → ZMod (Nat.card (Fin n) - 1),
      IsRainbowBijection H label := by
    rw [Nat.card_fin]
    exact ⟨old ∘ iso, hold.1.comp iso.bijective, hold.2.comp_iso iso⟩
  have h := harmonious_of_direct_leaf_rainbow hTree hLeaf (by simpa using hnTwo) hr
  rw [Nat.card_fin] at h
  exact h

theorem finiteTrees_of_compact_completion (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion)
    (hHubs : HubCompletion) : MainTheoremOnFiniteTrees :=
  mainTheorem_iff_finiteTrees.mp (main_of_all_rainbow (all_rainbow_of_completion hDense hFlat hHubs))

theorem finiteTrees_of_compact_completion_beyond_star (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion)
    (hHubs : HubCompletionBeyondStar) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_rainbow (rainbow_beyond_star_of_completion hDense hFlat hHubs)

end Lax902677Proofs.Compact
