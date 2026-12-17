import Lax902677Proofs.Main

/-!
Turn the permutation conclusions of the explicit integer constructions into
graph-level rooted labellings, once the vertex and edge enumerations are given.
-/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V}

/-- Distinct vertex labels with exactly one omitted colour certify a rooted integer labelling. -/
theorem rootedInteger_of_colour_permutation (root : V) (label : V → ℤ) (hRoot : label root = 0)
    (vertices : List V) (edges : List G.edgeSet) (missing : ℤ)
    (hVertices : ∀ v, v ∈ vertices) (hEdges : ∀ e, e ∈ edges)
    (hLabel : (vertices.map label).Nodup)
    (hPerm : (missing :: edges.map (fun e => edgeSum label e.val)).Perm (vertices.map label)) :
    Function.Injective label ∧ IsRootedIntegerLabelling G root label ∧
      missing ∈ Set.range label ∧ ∀ e ∈ G.edgeSet, edgeSum label e ≠ missing := by
  have hLabelInj : Function.Injective label :=
    fun u v h => List.inj_on_of_nodup_map hLabel (hVertices u) (hVertices v) h
  have hAllNodup := hPerm.nodup_iff.mpr hLabel
  obtain ⟨hMissing, hColourNodup⟩ := List.nodup_cons.mp hAllNodup
  have hColourInj : Function.Injective (fun e : G.edgeSet => edgeSum label e.val) :=
    fun a b h => List.inj_on_of_nodup_map hColourNodup (hEdges a) (hEdges b) h
  have hAllLabels (x : ℤ) (hx : x ∈ missing :: edges.map fun e => edgeSum label e.val) :
      x ∈ Set.range label := by
    obtain ⟨v, _, hv⟩ := List.mem_map.mp (hPerm.mem_iff.mp hx)
    exact ⟨v, hv⟩
  refine ⟨hLabelInj, ⟨hRoot, fun _ _ h => Or.inl (hLabelInj h),
    fun _ _ _ _ hu hv => hLabelInj (hu.trans hv.symm), ?_, ?_⟩, hAllLabels missing (by simp), ?_⟩
  · intro a ha b hb h
    exact congrArg Subtype.val (hColourInj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  · intro e he
    exact hAllLabels _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨e, he⟩, hEdges _, rfl⟩))
  · intro e he hEq
    exact hMissing (List.mem_map.mpr ⟨⟨e, he⟩, hEdges _, hEq⟩)

end Lax902677Proofs
