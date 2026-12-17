import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

namespace Lax902677Proofs

theorem neighbor_count {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.neighborSet v).ncard = G.degree v := by
  change Nat.card (G.neighborSet v) = G.degree v
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

end Lax902677Proofs
