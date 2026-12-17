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
