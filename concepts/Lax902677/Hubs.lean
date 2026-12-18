import Lax902677.Labels
import Mathlib.Topology.Instances.Real.Lemmas

/-!
---
title: Completing around a fixed set of hubs
type: lemma
---
Take a sequence of growing trees and a fixed positive number of distinguished vertices, called hubs. Each hub supports a positive limiting fraction of the tree as leaves. The number of vertices outside these leaf sets is negligible compared with each hub's leaf count.

If $n-1-q(v)$ tends to infinity at every hub, then eventually these trees have rainbow bijections.

# What remains to be assigned

After removing the hub leaves, the smaller tree records where their parents sit. At a hub labelled $a$, the set of labels $X$ returned to its leaves creates exactly the colours $a+X$. The construction has to keep both the label sets and their translates disjoint. The growing deficit is what separates this argument from the bounded rooted case.
-/

namespace Lax902677.Hubs

open Filter Labels
open scoped Topology

axiom hub_completion :
    ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i, (G i).IsTree) →
      ∀ (k : ℕ), 0 < k → ∀ (v : ∀ i, Fin k ↪ Fin (n i)) (a : Fin k → ℝ),
      (∀ j, 0 < a j) →
      (∀ j, Tendsto (fun i => (leaves (G i) (v i j) : ℝ) / n i) atTop (𝓝 (a j))) →
      (∀ j, Tendsto (fun i =>
        ((n i : ℝ) - ∑ l : Fin k, (leaves (G i) (v i l) : ℝ)) /
          (leaves (G i) (v i j) : ℝ)) atTop (𝓝 0)) →
      (∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leaves (G i) (v i j)) atTop atTop) →
      ∀ᶠ i in atTop, rainbow (G i)

end Lax902677.Hubs
