import Lax902677.Paths
import Lax902677.Parents

/-!
---
title: Trees with many nonleaves
type: lemma
---
Every sufficiently large tree with at least $n^{1-\delta}$ nonleaves has a rainbow bijection. The two proofs feeding this step use the number of distinct leaf parents to decide what to reserve.

A counterexample must therefore have almost all its vertices in leaves. The next question is how those leaves are distributed.
-/

namespace Lax902677.Dense

open Labels Skeleton

axiom large_skeleton :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (n : ℝ) ^ (1 - δ) ≤ (internalCount G : ℝ) → rainbow G

end Lax902677.Dense
