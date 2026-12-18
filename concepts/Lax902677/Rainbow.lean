import Lax902677.Concentration
import Lax902677.Hubs

/-!
---
title: Rainbow bijections away from stars
type: theorem
---
There are constants $K,N$ such that an $n$-vertex tree with $n\ge N$ has a bijection to $\mathbb Z/n\mathbb Z$ with distinct edge sums whenever $n-1-q(v)\ge K$ at every vertex $v$.

# Why this is the right modulus

The main theorem asks for $m$ residues on $m+1$ vertices. Deleting one leaf leaves $m$ vertices. It is on this smaller tree that a bijection to the $m$ residues is useful.
-/

namespace Lax902677.Rainbow

open Labels

axiom rainbow_away_from_stars :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (∀ r, K + 1 + leaves G r ≤ n) → rainbow G

end Lax902677.Rainbow
