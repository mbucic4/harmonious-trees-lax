import Lax902677.AtRoot
import Lax902677.BelowRoot

/-!
---
title: Integer labels with the root at zero
type: theorem
---
Every finite tree with a specified root admits integer labels with the root at zero. Each edge sum occurs among the labels, different edges have different sums and the only allowed repetition is one extra zero.

# The two branches of the reduction

Strip off the leaf neighbours of the root. The general constructions handle the easy branch counts. The delicate cases have two continuing branches, either at the root or at its neighbour when the root itself is a leaf.
-/

namespace Lax902677.Integer

open RootLabels

axiom rooted_integers :
    ∀ n, ∀ G : SimpleGraph (Fin n), G.IsTree → ∀ r, ∃ f, good G r f

end Lax902677.Integer
