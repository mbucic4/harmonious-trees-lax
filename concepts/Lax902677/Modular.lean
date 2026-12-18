import Lax902677.Integer

/-!
---
title: One modulus bound for every small core
type: lemma
---
Fix a bound $L$ on the number of vertices. For every sufficiently large modulus $m$, every rooted tree of order at most $L$ has a labelling modulo $m$ with the root at zero, distinct edge sums and every sum present as a vertex label.

# Why one bound works

Choose an integer labelling for each numbered rooted tree of order at most $L$. There are finitely many of them. Take a bound larger than every difference between labels in any one labelling. Since edge sums are labels, reduction modulo $m$ cannot merge two sums once $m$ reaches this bound.
-/

namespace Lax902677.Modular

open Labels

axiom uniform_modulus :
    ∀ L : ℕ, ∃ B : ℕ, ∀ n ≤ L, ∀ G : SimpleGraph (Fin n), G.IsTree →
      ∀ r m, B ≤ m → ∃ f : Fin n → ZMod m,
        f r = 0 ∧ distinct G f ∧ Set.MapsTo (colour f) G.edgeSet (Set.range f)

end Lax902677.Modular
