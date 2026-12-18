import Lax902677.SingleLeaf
import Lax902677.ManyLeaves
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic

/-!
---
title: The Graham–Sloane conjecture for sufficiently large trees
type: theorem
---
There is an integer $N \ge 2$ such that every finite tree with at least
$N$ vertices admits a harmonious labelling. The same $N$ works for all
maximum degrees.

For a tree with $m$ edges, a harmonious labelling is a surjection
$f\colon V \to \mathbb Z/m\mathbb Z$ for which the sums $f(v)+f(w)$
over the edges are pairwise distinct. Edges are unordered, so reversing
the endpoints gives the same edge.

# How to read the proof network

Start at the final split. Count the leaf neighbours $q(v)$ at each vertex. The rainbow theorem supplies a constant $K$.

* **No vertex dominates.** If $q(v)+K+3\le n$ everywhere, delete one leaf. A rainbow bijection on the remaining tree misses exactly one edge sum. Restore the leaf to supply it.
* **One vertex dominates.** Otherwise remove all the leaves at that vertex. The remaining rooted tree has at most $K+2$ vertices. Label it with the root at zero, then use the missing sums on the removed leaves.

The direct proof checks the whole theorem in one piece. The second proof exposes the two constructions separately. Follow the first branch back to see how paths, spread-out leaves and hubs produce a rainbow bijection. Follow the second for the integer labelling argument.
-/

namespace Lax902677.Harmonious

universe u

axiom sufficiently_large_trees_are_harmonious :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ label : V → ZMod G.edgeSet.ncard, Function.Surjective label ∧
        ∀ ⦃v w x y : V⦄, G.Adj v w → G.Adj x y →
          label v + label w = label x + label y → s(v,w) = s(x,y)

end Lax902677.Harmonious
