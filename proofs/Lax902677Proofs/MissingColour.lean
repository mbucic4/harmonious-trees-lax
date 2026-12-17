import Lax902677Proofs.Main

open scoped BigOperators
open Finset

namespace Lax902677Proofs

variable {V A : Type*} [Fintype V] [DecidableEq V]

/-- Weighted incidence double count for a finite simple graph. -/
theorem sum_edgeSums_eq_sum_degree_mul [CommSemiring A] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → A) :
    (∑ e ∈ G.edgeFinset, edgeSum f e) = ∑ v, (G.degree v : A) * f v := by
  have hEdge (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      edgeSum f e = ∑ v ∈ e.toFinset, f v := by
    induction e using Sym2.inductionOn with
    | _ v w =>
      have hAdj : G.Adj v w := G.mem_edgeFinset.1 he
      simp [Sym2.toFinset_mk_eq, hAdj.ne]
  have hContents (e : Sym2 V) :
      (∑ v ∈ e.toFinset, f v) = ∑ v, if v ∈ e then f v else 0 := by
    have hFilter : e.toFinset = univ.filter (fun v => v ∈ e) := by
      ext v
      simp [Sym2.mem_toFinset]
    rw [hFilter, sum_filter]
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ v, if v ∈ e then f v else 0 := by
      exact sum_congr rfl (fun e he => (hEdge e he).trans (hContents e))
    _ = ∑ v, ∑ e ∈ G.edgeFinset, if v ∈ e then f v else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter, ← G.incidenceFinset_eq_filter, sum_const,
        G.card_incidenceFinset_eq_degree, nsmul_eq_mul]

section Residues

variable {n : ℕ} [NeZero n]

/-- The missing colour dictated by a labelled vertex set when every vertex
outside it has the same degree. The displayed degree differences are in
`ZMod n`, so they may represent negative integers. -/
def reservedColour (G : SimpleGraph V) [DecidableRel G.Adj] (labelled : Finset V)
    (r : ℕ) (f : V → ZMod n) : ZMod n :=
  (1 - (r : ZMod n)) * (∑ x : ZMod n, x) -
    ∑ v ∈ labelled, ((G.degree v : ZMod n) - (r : ZMod n)) * f v

theorem reservedColour_congr (G : SimpleGraph V) [DecidableRel G.Adj] (labelled : Finset V)
    (r : ℕ) {f g : V → ZMod n} (h : ∀ v ∈ labelled, f v = g v) :
    reservedColour G labelled r f = reservedColour G labelled r g := by
  unfold reservedColour
  congr 1
  exact sum_congr rfl fun v hv =>
    congrArg (fun x => ((G.degree v : ZMod n) - (r : ZMod n)) * x) (h v hv)

theorem totalEdgeSumFromPartial (G : SimpleGraph V) [DecidableRel G.Adj]
    (labelled : Finset V) (r : ℕ) (f : V → ZMod n) (hf : Function.Bijective f)
    (hDegree : ∀ v ∉ labelled, G.degree v = r) :
    (∑ e ∈ G.edgeFinset, edgeSum f e) = (∑ x : ZMod n, x) - reservedColour G labelled r f := by
  have hSupport :
      (∑ v ∈ labelled, ((G.degree v : ZMod n) - (r : ZMod n)) * f v) =
        ∑ v, ((G.degree v : ZMod n) - (r : ZMod n)) * f v := by
    apply sum_subset (subset_univ labelled)
    intro v _ hv
    rw [hDegree v hv, sub_self, zero_mul]
  have hLabels : (∑ v, f v) = ∑ x : ZMod n, x :=
    Fintype.sum_bijective f hf _ id (fun _ => rfl)
  have hWeights :
      (∑ v, (G.degree v : ZMod n) * f v) =
        (r : ZMod n) * (∑ v, f v) +
          ∑ v, ((G.degree v : ZMod n) - (r : ZMod n)) * f v := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [sum_edgeSums_eq_sum_degree_mul, hWeights, hLabels, reservedColour, hSupport]
  ring

/-- The colour missing from any rainbow completion must equal the reserved colour. -/
theorem missingColour_eq_reserved (G : SimpleGraph V) [DecidableRel G.Adj]
    (labelled : Finset V) (r : ℕ) (f : V → ZMod n) (c : ZMod n)
    (hDegree : ∀ v ∉ labelled, G.degree v = r) (hRainbow : IsRainbowBijection G f)
    (hUsedColours : G.edgeFinset.image (edgeSum f) = univ.erase c) :
    c = reservedColour G labelled r f := by
  have hSum := totalEdgeSumFromPartial G labelled r f hRainbow.1 hDegree
  have hImage : (∑ e ∈ G.edgeFinset, edgeSum f e) = ∑ x ∈ univ.erase c, x := by
    rw [← hUsedColours, sum_image]
    exact fun e he e' he' hh => hRainbow.2 (G.mem_edgeFinset.1 he) (G.mem_edgeFinset.1 he') hh
  have hErase : (∑ x ∈ univ.erase c, x) + c = ∑ x : ZMod n, x :=
    sum_erase_add _ _ (mem_univ c)
  linear_combination hImage + hErase - hSum

/-- The unused colours other than the reserved colour balance the unused
labels and the remaining labelled incidences. The already coloured edges
form a subgraph `Used` with degree zero at every unlabelled vertex. -/
theorem balanceUnusedColours_of_injOn (G Used : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Used.Adj]
    (hSub : Used ≤ G) (labelled : Finset V) (r : ℕ) (f : V → ZMod n)
    (hf : Set.InjOn f (labelled : Set V)) (hUsedZero : ∀ v ∉ labelled, Used.degree v = 0)
    (hDistinct : HasDistinctEdgeSums Used f)
    (hAvoid : reservedColour G labelled r f ∉ Used.edgeFinset.image (edgeSum f)) :
    let X := univ \ labelled.image f
    let Y := univ.erase (reservedColour G labelled r f) \ Used.edgeFinset.image (edgeSum f)
    (∑ y ∈ Y, y) = (r : ZMod n) * (∑ x ∈ X, x) +
      ∑ v ∈ labelled, (↑(G.degree v - Used.degree v) : ZMod n) * f v := by
  dsimp only
  let X := univ \ labelled.image f
  let c := reservedColour G labelled r f
  let usedColours := Used.edgeFinset.image (edgeSum f)
  let Y := univ.erase c \ usedColours
  have hX : (∑ x ∈ X, x) + ∑ v ∈ labelled, f v = ∑ x : ZMod n, x := by
    have hPartition := sum_sdiff (f := fun x : ZMod n => x) (subset_univ (labelled.image f))
    rw [sum_image (fun _ hv _ hw h => hf hv hw h)] at hPartition
    exact hPartition
  have hUsedSet : usedColours ⊆ univ.erase c := by
    have hNot : c ∉ usedColours := hAvoid
    intro x hx
    exact mem_erase.2 ⟨fun h => hNot (h ▸ hx), mem_univ x⟩
  have hUsedSum : (∑ x ∈ usedColours, x) = ∑ e ∈ Used.edgeFinset, edgeSum f e := by
    apply sum_image
    exact fun e he e' he' hh => hDistinct (Used.mem_edgeFinset.1 he) (Used.mem_edgeFinset.1 he') hh
  have hUsedSupport :
      (∑ v ∈ labelled, (Used.degree v : ZMod n) * f v) =
        ∑ v, (Used.degree v : ZMod n) * f v := by
    apply sum_subset (subset_univ labelled)
    intro v _ hv
    simp [hUsedZero v hv]
  have hY : (∑ y ∈ Y, y) + (∑ v ∈ labelled, (Used.degree v : ZMod n) * f v) + c =
      ∑ x : ZMod n, x := by
    have hPartition := sum_sdiff (f := fun x : ZMod n => x) hUsedSet
    rw [hUsedSum, sum_edgeSums_eq_sum_degree_mul, ← hUsedSupport] at hPartition
    rw [hPartition]
    exact sum_erase_add _ _ (mem_univ c)
  have hIncident :
      (∑ v ∈ labelled, (↑(G.degree v - Used.degree v) : ZMod n) * f v) =
        (∑ v ∈ labelled, ((G.degree v : ZMod n) - (r : ZMod n)) * f v) +
          (r : ZMod n) * (∑ v ∈ labelled, f v) -
          (∑ v ∈ labelled, (Used.degree v : ZMod n) * f v) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    rw [Nat.cast_sub (Used.degree_le_of_le hSub)]
    ring
  change (∑ y ∈ Y, y) = (r : ZMod n) * (∑ x ∈ X, x) + _
  rw [hIncident]
  dsimp only [c, reservedColour] at hY
  linear_combination hY - (r : ZMod n) * hX

theorem balanceUnusedColours (G Used : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Used.Adj]
    (hSub : Used ≤ G) (labelled : Finset V) (r : ℕ) (f : V → ZMod n)
    (hf : Function.Bijective f) (hUsedZero : ∀ v ∉ labelled, Used.degree v = 0)
    (hDistinct : HasDistinctEdgeSums Used f)
    (hAvoid : reservedColour G labelled r f ∉ Used.edgeFinset.image (edgeSum f)) :
    let X := univ \ labelled.image f
    let Y := univ.erase (reservedColour G labelled r f) \ Used.edgeFinset.image (edgeSum f)
    (∑ y ∈ Y, y) = (r : ZMod n) * (∑ x ∈ X, x) +
      ∑ v ∈ labelled, (↑(G.degree v - Used.degree v) : ZMod n) * f v :=
  balanceUnusedColours_of_injOn G Used hSub labelled r f hf.1.injOn hUsedZero hDistinct hAvoid

end Residues

end Lax902677Proofs
