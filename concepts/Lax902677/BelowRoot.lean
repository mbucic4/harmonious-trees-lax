import Lax902677.RootLabels

/-!
---
title: Two branches one step below
type: lemma
---
Suppose the root is a leaf. Delete it temporarily and look at its neighbour $p$. If exactly two branches from $p$ continue beyond one edge, there is a suitable integer labelling of the original rooted tree.

The zero must be at the original root. Applying the result about two branches at $p$ without accounting for the deleted vertex would put zero in the wrong place.
-/

namespace Lax902677.BelowRoot

open Labels RootLabels

def continuing {V : Type} (G : SimpleGraph V) (r : V) : Set V :=
  {v | G.Adj v r ∧ ¬ leafAt G v r}

axiom two_below_root :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree →
      ∀ r p (h : leafAt G r p),
        (continuing (G.induce {v | v ≠ r}) ⟨p, h.1.ne.symm⟩).ncard = 2 →
        ∃ f, good G r f

end Lax902677.BelowRoot
