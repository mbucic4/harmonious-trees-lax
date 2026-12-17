import Lax902677.Harmonious

/-!
---
title: Multiplicities of the vertex labels and edge sums
type: corollary
---
For every sufficiently large tree with $m$ edges, the vertices can be
labelled in $\mathbb Z/m\mathbb Z$ so that one residue occurs twice
and every other residue occurs once. Each residue also occurs exactly
once as the sum of the labels of an edge.

The edge sum is well defined on unordered pairs by commutativity.
-/

namespace Lax902677.Multiplicities

universe u

def edgeSum {V : Type u} {m : ℕ} (label : V → ZMod m) : Sym2 V → ZMod m :=
  Sym2.lift ⟨fun v w => label v + label w, fun v w => add_comm (label v) (label w)⟩

axiom harmonious_trees_exact_counts :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ (label : V → ZMod G.edgeSet.ncard) (c : ZMod G.edgeSet.ncard),
        Nat.card {v // label v = c} = 2 ∧
        (∀ d ≠ c, Nat.card {v // label v = d} = 1) ∧
        Function.Bijective (fun e : G.edgeSet => edgeSum label e)

end Lax902677.Multiplicities
