import Lax902677.Harmonious
import Lax902677.Multiplicities
import Lax902677Proofs.Conclusion

namespace Lax902677Proofs.Results

universe u

/--
---
conclusion: Lax902677.Harmonious.sufficiently_large_trees_are_harmonious
assumptions:
---
This direct proof uses only the standard Lean axioms. For the intermediate claims, follow the proof by cases in the proof network.

Away from stars, delete a leaf. The remaining tree admits a bijection
to the residues modulo the original number of edges, with distinct edge
sums. Exactly one sum is missing. Subtracting the label of the parent
from that sum gives the label of the deleted leaf.

If a vertex has almost all other vertices as leaf neighbours, removing
those leaves gives a bounded rooted tree. An integer labelling of this
tree survives reduction modulo any sufficiently large modulus. The root
has label zero, so each restored leaf contributes its own label as a sum.
-/
theorem harmonious :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ label : V → ZMod G.edgeSet.ncard, Function.Surjective label ∧
        ∀ ⦃v w x y : V⦄, G.Adj v w → G.Adj x y →
          label v + label w = label x + label y → s(v,w) = s(x,y) :=
  sufficiently_large_trees_are_harmonious.{u}

/--
---
conclusion: Lax902677.Multiplicities.harmonious_trees_exact_counts
assumptions:
---
This direct proof checks the full argument independently of the concept statements.

A tree with $m$ edges has $m+1$ vertices. The $m$ nonempty fibres of
the vertex labelling therefore have exactly one extra element between
them. The edge-sum map is injective between two sets of size $m$ and
is consequently bijective.
-/
theorem multiplicities :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      N ≤ Nat.card V → G.IsTree →
      ∃ (label : V → ZMod G.edgeSet.ncard) (c : ZMod G.edgeSet.ncard),
        Nat.card {v // label v = c} = 2 ∧
        (∀ d ≠ c, Nat.card {v // label v = d} = 1) ∧
        Function.Bijective (fun e : G.edgeSet => Lax902677.Multiplicities.edgeSum label e) :=
  harmonious_trees_exact_counts.{u}

end Lax902677Proofs.Results
