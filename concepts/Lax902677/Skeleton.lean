import Lax902677.Labels
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
---
title: Where do the leaves sit?
type: definition
---
Remove the leaves once. What remains is the **skeleton**. A vertex of the skeleton is a leaf parent if it had a leaf neighbour in the original tree.

For the quantitative split put $\delta=10^{-9}$. A tree has a large skeleton if at least $n^{1-\delta}$ vertices are nonleaves. Inside that case we compare the number of leaf parents with $n^{1-2\delta}$.
-/

namespace Lax902677.Skeleton

open Labels Finset
open scoped Classical
noncomputable section

def δ : ℝ := 1 / 10 ^ (9 : ℕ)

variable {n : ℕ}

def core (G : SimpleGraph (Fin n)) : Set (Fin n) :=
  {v | ¬ (G.neighborSet v).Subsingleton}

def parents (G : SimpleGraph (Fin n)) [Fintype (core G)] : ℕ :=
  (univ.filter fun v : core G => ∃ w, leafAt G w v.val).card

def internalCount (G : SimpleGraph (Fin n)) : ℕ :=
  (univ \ univ.biUnion (fun r => univ.filter fun v => leafAt G v r)).card

end

end Lax902677.Skeleton
