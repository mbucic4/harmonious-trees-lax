import Lax902677.Skeleton

/-!
---
title: Leaves spread over many parents
type: lemma
---
Sort the leaf counts as $q_0\ge q_1\ge\cdots$ and put $s=n^{\delta/100}$. For some fixed $K$, a sufficiently large tree with at most $n/s^{100}$ nonleaves admits a rainbow bijection if $(j+1)q_j\ge n/s$ for some $j\ge K$.

# Reading the inequality

The first $j+1$ parents each have at least $q_j$ leaves. Choosing $q_j$ leaves from each gives a large collection in equally sized groups. The construction can use these groups even when the largest few parents have very unequal numbers of leaves.
-/

namespace Lax902677.Spread

open Labels Skeleton
noncomputable section

def scale (n : ℕ) : ℝ := (n : ℝ) ^ (δ / 100)

def ranking {n : ℕ} (G : SimpleGraph (Fin n)) : List (Fin n) :=
  (Finset.univ : Finset (Fin n)).toList.mergeSort
    (fun u v => decide (leaves G v ≤ leaves G u))

def quota {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) : ℕ :=
  if h : j < (ranking G).length then leaves G ((ranking G)[j]'h) else 0

axiom spread_leaves :
    ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
      (internalCount G : ℝ) ≤ (n : ℝ) / scale n ^ (100 : ℕ) →
      (∃ j ≥ K, (n : ℝ) / scale n ≤ ((j + 1 : ℕ) : ℝ) * quota G j) →
      rainbow G

end

end Lax902677.Spread
