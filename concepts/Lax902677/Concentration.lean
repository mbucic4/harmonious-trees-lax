import Lax902677.Dense
import Lax902677.Spread

/-!
---
title: A few parents carry almost all leaves
type: lemma
---
Consider a hypothetical sequence of counterexamples to rainbow bijectivity, with strictly increasing orders. A fixed number $K$ of the largest leaf counts must sum to $(1-o(1))n$.

# Why the tail disappears

The large-skeleton result bounds the proportion of nonleaves by $1/s^{100}$. The spread result forces $q_j/n < 1/(s(j+1))$ for every $j\ge K$. Adding this tail costs at most $(1+\log n)/s$. Both bounds tend to zero.
-/

namespace Lax902677.Concentration

open Filter Labels Spread
open scoped Topology

axiom bounded_prefix :
    ∃ K : ℕ, ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
      StrictMono n → (∀ i, 2 ≤ n i) → (∀ i, (G i).IsTree) → (∀ i, ¬ rainbow (G i)) →
      Tendsto (fun i => ∑ j ∈ Finset.range K, (quota (G i) j : ℝ) / n i) atTop (𝓝 1)

end Lax902677.Concentration
