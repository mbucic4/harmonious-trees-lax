import Lax902677Proofs.BelowLeafResidualCases
import Lax902677Proofs.BelowLeafTwoCases
import Lax902677Proofs.DistanceThreeGraph
import Lax902677Proofs.StrictPairGraph
import Lax902677Proofs.TwoBranchCore

/-!
The rooted integer theorem, with both repeat-zero constructions on actual
graphs and both exceptional configurations in the count-two case.
-/

namespace Lax902677Proofs

open RootedOrientation

theorem rootedBelowLeaf_two : RootedBelowLeafCompletion 2 := by
  apply rootedBelowLeaf_two_of_fork_and_strict_pairs
  · intro V _ G hG g p hLeaf O u v hNe _ _ _ x hx hFork
    exact rootedInteger_of_fork_at_distance_three hG hLeaf O u v hNe x hx hFork
  · intro V _ G hG g p hLeaf O u v hNe hBranches pair hStrict
    exact rootedInteger_of_strict_pairs_at_p hG hLeaf O u v ⟨pair, hNe, hBranches⟩ hStrict

theorem rootedIntegerTheorem : RootedIntegerTheorem :=
  rootedInteger_of_two_core_cases rootedCoreCompletion_two rootedBelowLeaf_two

end Lax902677Proofs
