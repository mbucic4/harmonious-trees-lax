import Lax902677Proofs.QuotaReduction
import Lax902677Proofs.RootedInteger
import Lax902677Proofs.TreeCounts

/-!
The manuscript's main statement for arbitrary finite vertex types, with the
modulus explicitly equal to the cardinality of the edge set.
-/

namespace Lax902677Proofs

def MainTheoremOnFiniteTrees : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    N ≤ Nat.card V → G.IsTree →
      ∃ label : V → ZMod G.edgeSet.ncard, IsHarmoniousLabelling G label

theorem mainTheorem_iff_finiteTrees : MainTheorem ↔ MainTheoremOnFiniteTrees := by
  classical
  constructor
  · rintro ⟨N, hN, hMain⟩
    refine ⟨N, hN, ?_⟩
    intro V _ G hSize hTree
    let : Fintype V := Fintype.ofFinite V
    let n := Nat.card V
    have hCard : Fintype.card V = n := Nat.card_eq_fintype_card.symm
    let f := G.overFinIso hCard
    obtain ⟨label, hLabel⟩ := hMain n hSize _ (f.isTree_iff.mp hTree)
    have hEdges := (tree_edge_count hTree)
    have hm : G.edgeSet.ncard = n - 1 := by dsimp [n]; omega
    rw [hm]
    exact ⟨label ∘ f, hLabel.1.comp f.surjective, hLabel.2.comp_iso f⟩
  · rintro ⟨N, hN, hMain⟩
    refine ⟨N, hN, ?_⟩
    intro n hn G hTree
    obtain ⟨label, hLabel⟩ := hMain (Fin n) G (by simpa using hn) hTree
    have hEdges := (tree_edge_count hTree)
    rw [Nat.card_fin] at hEdges
    have hm : n - 1 = G.edgeSet.ncard := by omega
    rw [hm]
    exact ⟨label, hLabel⟩

theorem finiteTrees_of_completion_cases (hDense : DenseCompletion)
    (hIntermediate : IntermediateParentsCompletion) (hMany : ManyActiveParentsCompletion)
    (hThree : ThreeActiveParentsCompletion) (hOneHub : OneHubCompletion)
    (hTwoHubs : TwoHubCompletion) (hRooted : RootedIntegerTheorem) : MainTheoremOnFiniteTrees :=
  mainTheorem_iff_finiteTrees.mp
    (main_of_completion_cases hDense hIntermediate hMany hThree hOneHub hTwoHubs hRooted)

/-- The verified rooted integer theorem leaves the rainbow assertion as the sole premise
for the finite-tree harmonious-labelling theorem. -/
theorem finiteTrees_of_rainbow (hRainbow : RainbowTheorem) : MainTheoremOnFiniteTrees :=
  mainTheorem_iff_finiteTrees.mp (main_of_rainbow_and_rooted hRainbow rootedIntegerTheorem)

/-- The remaining premises of the main theorem are the six rainbow completion cases. -/
theorem finiteTrees_of_rainbow_completion_cases (hDense : DenseCompletion)
    (hIntermediate : IntermediateParentsCompletion) (hMany : ManyActiveParentsCompletion)
    (hThree : ThreeActiveParentsCompletion) (hOneHub : OneHubCompletion)
    (hTwoHubs : TwoHubCompletion) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_completion_cases hDense hIntermediate hMany hThree hOneHub hTwoHubs rootedIntegerTheorem

end Lax902677Proofs
