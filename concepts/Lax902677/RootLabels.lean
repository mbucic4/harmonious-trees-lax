import Lax902677.Labels

/-!
---
title: What the root must remember
type: definition
---
Give the root the integer label zero. Every edge sum must be a vertex label and the edge sums must be distinct. Only zero may repeat, and at most one vertex besides the root may carry it.

The coverage condition is the key. Any residue missing from the old vertex labels will also be missing from the old edge sums. A new leaf at the root can supply both at once.
-/

namespace Lax902677.RootLabels

open Labels

def good {V : Type} (G : SimpleGraph V) (r : V) (f : V → ℤ) : Prop :=
  f r = 0 ∧
  (∀ u v, f u = f v → u = v ∨ f u = 0) ∧
  (∀ u v, u ≠ r → v ≠ r → f u = 0 → f v = 0 → u = v) ∧
  distinct G f ∧ Set.MapsTo (colour f) G.edgeSet (Set.range f)

end Lax902677.RootLabels
