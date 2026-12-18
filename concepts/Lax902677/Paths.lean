import Lax902677.Skeleton

/-!
---
title: Few leaf parents give paths
type: lemma
---
Suppose the skeleton is large but at most $n^{1-2\delta}$ of its vertices have leaf neighbours. Every sufficiently large such tree admits a rainbow bijection.

# Where the flexibility comes from

Each leaf of the skeleton must have had a leaf neighbour in the original tree. A tree with few leaves also has few branching vertices. Most of this large skeleton therefore consists of degree-two vertices. The proof reserves disjoint stretches of paths and uses their internal vertices to finish the labelling.
-/

namespace Lax902677.Paths

open Filter Labels Skeleton

axiom rainbow_from_paths :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      [Fintype (core G)], G.IsTree →
      (n : ℝ) ^ (1 - δ) ≤ (Fintype.card (core G) : ℝ) →
      (parents G : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ) → rainbow G

end Lax902677.Paths
