import Lax902677.Rainbow

/-!
---
title: Restore one leaf with the missing sum
type: lemma
---
For some $K$ and all sufficiently large $n$, if $q(v)+K+3\le n$ at every vertex, the tree has a harmonious labelling modulo $n-1$.

# A four-edge example

Delete the last vertex of a path with four edges. On the remaining path put $0,2,1,3$ in order. The edge sums modulo $4$ are $2,3,0$. The missing sum is $1$ and the parent has label $3$. Return the leaf with label $1-3=2$ modulo $4$. Now the labels are $0,2,1,3,2$ and the four edge sums are $2,3,0,1$. This small example illustrates the extension step.
-/

namespace Lax902677.SingleLeaf

open Labels

axiom restore_one :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (∀ r, K + 3 + leaves G r ≤ n) → harmonious G

end Lax902677.SingleLeaf
