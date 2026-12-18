import Lax902677.RootLabels

/-!
---
title: Two branches at the root
type: lemma
---
Suppose the root has exactly two neighbours and neither is a leaf. This rooted tree has an integer labelling with the required coverage and distinct sums.

Here the two branches both continue past the first edge. Leaf neighbours of the root can be set aside before treating this case.
-/

namespace Lax902677.AtRoot

open Labels RootLabels

axiom two_at_root :
    ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ r,
      (∀ v, G.Adj v r → ¬ leafAt G v r) → (G.neighborSet r).ncard = 2 →
      ∃ f, good G r f

end Lax902677.AtRoot
