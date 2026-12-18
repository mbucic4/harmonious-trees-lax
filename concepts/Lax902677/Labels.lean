import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic

/-!
---
title: Edge sums and leaf counts
type: definition
---
An edge $uv$ has colour $f(u)+f(v)$. Call a labelling **rainbow** if no two edges have the same colour.
A rainbow bijection on $n$ vertices uses all $n$ residues once. A harmonious labelling of that tree uses all $n-1$ residues, so one vertex label repeats.

Write $q(v)$ for the number of leaves adjacent to $v$. A star on $n$ vertices has a centre with $q(v)=n-1$. This is the statistic that decides which construction to use.
-/

namespace Lax902677.Labels

variable {V A : Type*}

def colour [AddCommMagma A] (f : V → A) : Sym2 V → A :=
  Sym2.lift ⟨fun u v => f u + f v, fun u v => add_comm (f u) (f v)⟩

def distinct [AddCommMagma A] (G : SimpleGraph V) (f : V → A) : Prop :=
  Set.InjOn (colour f) G.edgeSet

def leafAt (G : SimpleGraph V) (v r : V) : Prop :=
  G.Adj v r ∧ ∀ w, G.Adj v w → w = r

noncomputable def leaves (G : SimpleGraph V) (r : V) : ℕ :=
  {v | leafAt G v r}.ncard

def rainbow {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → ZMod n, Function.Bijective f ∧ distinct G f

def harmonious {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → ZMod (n - 1), Function.Surjective f ∧ distinct G f

end Lax902677.Labels
