import Lax902677.Modular

/-!
---
title: Restore all leaves at one root
type: lemma
---
Fix $K$. If some vertex has more than $n-K-3$ leaf neighbours, removing all of them leaves at most $K+2$ vertices. For sufficiently large $n$ this gives a harmonious labelling of the original tree.

# A five-edge example

Start with a path rooted at one end and labelled $0,1,-1$. Its sums are $1,0$. Reduce modulo $5$, giving vertex labels $0,1,4$. The unused sums are $2,3,4$. Attach three leaves to the root and give them precisely those labels.

Because the root has label zero, the new sums are $2,3,4$. Now every sum occurs once and the vertex label $4$ occurs twice. Notice that $4$ was already a vertex label. Restoring the leaves uses the missing **sums**, which include every missing label.
-/

namespace Lax902677.ManyLeaves

open Labels

axiom restore_many :
    ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (∃ r, n < K + 3 + leaves G r) → harmonious G

end Lax902677.ManyLeaves
