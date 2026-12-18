import Lax902677.Skeleton

/-!
---
title: Many leaf parents give choices
type: lemma
---
Suppose the skeleton is large and at least $n^{1-2\delta}$ vertices of it have leaf neighbours. Every sufficiently large such tree admits a rainbow bijection.

# Why distinct parents matter

Reserve one leaf at each of many different parents. If the parent has label $a$, placing an unused label $x$ at its leaf creates the sum $a+x$. Different parents give different translates. The proof uses this freedom to assign the remaining labels without reusing an edge sum.
-/

namespace Lax902677.Parents

open Filter Labels Skeleton

axiom rainbow_from_parents :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      [Fintype (core G)], G.IsTree →
      (n : ℝ) ^ (1 - δ) ≤ (Fintype.card (core G) : ℝ) →
      (n : ℝ) ^ (1 - 2 * δ) ≤ (parents G : ℝ) → rainbow G

end Lax902677.Parents
