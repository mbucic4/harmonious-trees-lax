import Lax902677Proofs.Core.PaletteIncidenceBounds
import Lax902677Proofs.Core.PalettePairTests
import Lax902677Proofs.Core.PaletteSchedule
import Lax902677Proofs.Core.Segments

/-! ## Palette Pair Forms -/

section

/-! The tentative incidences of the actual graph use the four quartet probe forms. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n]

theorem proposed_new_label (new : Finset V) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n) (x : new) :
    extendQuartet new slot label d p x.val = quartet d p (slot x) := by
  simp only [extendQuartet, dif_pos x.property, Subtype.coe_eta]

theorem proposed_old_label (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n) (x : old) :
    extendQuartet new slot label d p x.val = label x.val := by
  have hx : x.val ∉ new := disjoint_left.mp hDisj x.property
  simp only [extendQuartet, dif_neg hx]

theorem proposed_cross_colour (T : SimpleGraph V) (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (e : BatchEdges T old new) :
    edgeSum (extendQuartet new slot label d p) (paletteBatchEdge T old new e) =
      quartet d p (slot e.val.1) + label e.val.2.val := by
  change extendQuartet new slot label d p e.val.1.val + extendQuartet new slot label d p e.val.2.val = _
  rw [proposed_new_label, proposed_old_label old new hDisj]

theorem simultaneous_colour_probe (T : SimpleGraph V) (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (e : BatchEdges T old new) (parent : new) (hNot : parent.val ∉ paletteBatchEdge T old new e) :
    ∃ test : PalettePairProbe n, ∀ p,
      edgeSum (extendQuartet new slot label d p) (paletteBatchEdge T old new e) -
        extendQuartet new slot label d p parent.val = test.value d p := by
  have hDistinct : slot e.val.1 ≠ slot parent := by
    intro he
    apply hNot
    have h := congrArg Subtype.val (slot.injective he)
    rw [← h]
    exact Sym2.mem_iff.mpr (Or.inl rfl)
  refine ⟨.difference (slot e.val.1) (slot parent) hDistinct (label e.val.2.val), fun p => ?_⟩
  rw [proposed_cross_colour T old new hDisj, proposed_new_label]
  simp only [PalettePairProbe.value]
  abel

theorem simultaneous_label_probe (new : Finset V) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (x parent : new) :
    ∃ test : PalettePairProbe n, ∀ p,
      extendQuartet new slot label d p x.val + extendQuartet new slot label d p parent.val = test.value d p := by
  refine ⟨.sum (slot x) (slot parent) 0, fun p => ?_⟩
  simp only [proposed_new_label, PalettePairProbe.value, add_zero]

theorem new_colour_old_parent_probe (T : SimpleGraph V) (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n) (e : BatchEdges T old new) (parent : old) :
    ∃ test : PalettePairProbe n, ∀ p,
      edgeSum (extendQuartet new slot label d p) (paletteBatchEdge T old new e) -
        extendQuartet new slot label d p parent.val = test.value d p := by
  refine ⟨.translated (slot e.val.1) (label e.val.2.val - label parent.val), fun p => ?_⟩
  rw [proposed_cross_colour T old new hDisj, proposed_old_label old new hDisj]
  simp only [PalettePairProbe.value]
  abel

theorem old_colour_new_parent_probe [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (e : Sym2 V) (he : e ∈ paletteExposedEdges T old)
    (parent : new) :
    ∃ test : PalettePairProbe n, ∀ p,
      edgeSum (extendQuartet new slot label d p) e - extendQuartet new slot label d p parent.val =
        test.value d p := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T old a b).mp he
    refine ⟨.reflected (slot parent) (label a + label b), fun p => ?_⟩
    change extendQuartet new slot label d p a + extendQuartet new slot label d p b -
      extendQuartet new slot label d p parent.val = (label a + label b) - quartet d p (slot parent)
    rw [proposed_old_label old new hDisj slot label d p ⟨a, ha⟩,
      proposed_old_label old new hDisj slot label d p ⟨b, hb⟩, proposed_new_label]

theorem new_label_old_parent_probe (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (x : new) (parent : old) :
    ∃ test : PalettePairProbe n, ∀ p,
      extendQuartet new slot label d p x.val + extendQuartet new slot label d p parent.val =
        test.value d p := by
  refine ⟨.translated (slot x) (label parent.val), fun p => ?_⟩
  rw [proposed_new_label, proposed_old_label old new hDisj]
  rfl

theorem old_label_new_parent_probe (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (x : old) (parent : new) :
    ∃ test : PalettePairProbe n, ∀ p,
      extendQuartet new slot label d p x.val + extendQuartet new slot label d p parent.val =
        test.value d p := by
  obtain ⟨test, h⟩ := new_label_old_parent_probe old new hDisj slot label d parent x
  exact ⟨test, fun p => (add_comm _ _).trans (h p)⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Graph Incidence -/

section

/-! Weighted incidence expectations for the actual newly exposed vertices and edges. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {n : ℕ} [NeZero n]

def rowPaletteTest (label : V → ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (i : I) (e : Sym2 V) : Prop :=
  parent i ∉ e ∧ edgeSum label e - label (parent i) ∈ S

def columnPaletteTest (label : V → ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (i : I) (x : V) : Prop :=
  label x + label (parent i) ∈ S

theorem rowPalette_new_edges_mean_le (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old ∪ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    law.expect (fun p => paletteIncidenceScore types edges weight
      (rowPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * edges.card * ∑ i ∈ types, weight i := by
  classical
  intro edges
  apply paletteIncidenceScore_expect_le types edges weight hWeight _ d S _ law K hK hDom
  intro i hi e he
  obtain ⟨e₀, _, rfl⟩ := mem_image.mp he
  rcases mem_union.mp (hTypes i hi) with hOld | hNew
  · obtain ⟨probe, h⟩ := new_colour_old_parent_probe T old new hDisj slot label d e₀ ⟨parent i, hOld⟩
    exact ⟨probe, fun p hp => h p ▸ hp.2⟩
  · by_cases hIncident : parent i ∈ paletteBatchEdge T old new e₀
    · exact ⟨.translated 0 0, fun _ hp => (hp.1 hIncident).elim⟩
    · obtain ⟨probe, h⟩ := simultaneous_colour_probe T old new hDisj slot label d e₀
        ⟨parent i, hNew⟩ hIncident
      exact ⟨probe, fun p hp => h p ▸ hp.2⟩

theorem rowPalette_new_type_mean_le (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types (paletteExposedEdges T old) weight
      (rowPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * (paletteExposedEdges T old).card * ∑ i ∈ types, weight i := by
  apply paletteIncidenceScore_expect_le types (paletteExposedEdges T old) weight hWeight _ d S _ law K hK hDom
  intro i hi e he
  obtain ⟨probe, h⟩ := old_colour_new_parent_probe T old new hDisj slot label d e he ⟨parent i, hTypes i hi⟩
  exact ⟨probe, fun p hp => h p ▸ hp.2⟩

theorem columnPalette_new_labels_mean_le (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old ∪ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types new weight
      (columnPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * new.card * ∑ i ∈ types, weight i := by
  apply paletteIncidenceScore_expect_le types new weight hWeight _ d S _ law K hK hDom
  intro i hi x hx
  rcases mem_union.mp (hTypes i hi) with h | h
  · obtain ⟨probe, hProbe⟩ := new_label_old_parent_probe old new hDisj slot label d ⟨x, hx⟩ ⟨parent i, h⟩
    exact ⟨probe, fun p hp => hProbe p ▸ hp⟩
  · obtain ⟨probe, hProbe⟩ := simultaneous_label_probe new slot label d ⟨x, hx⟩ ⟨parent i, h⟩
    exact ⟨probe, fun p hp => hProbe p ▸ hp⟩

theorem columnPalette_new_type_mean_le (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (S : Finset (ZMod n)) (parent : I → V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ new)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types old weight
      (columnPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * old.card * ∑ i ∈ types, weight i := by
  apply paletteIncidenceScore_expect_le types old weight hWeight _ d S _ law K hK hDom
  intro i hi x hx
  obtain ⟨probe, h⟩ := old_label_new_parent_probe old new hDisj slot label d ⟨x, hx⟩ ⟨parent i, hTypes i hi⟩
  exact ⟨probe, fun p hp => h p ▸ hp⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Partner Caps -/

section

/-! Each new observation can meet only the earlier labels in one shifted path segment. -/

namespace Lax902677Proofs.Compact

open Finset

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq I]

theorem shiftSegment_image_add (r : ℕ) (b d a : G) :
    (shiftSegment r b d).image (fun x => x + a) = shiftSegment r (b + a) d := by
  rw [shiftSegment, shiftSegment, image_image]
  apply image_congr
  intro j _
  simp only [Function.comp_apply]
  abel

theorem shiftSegment_image_reflect (r : ℕ) (b d a : G) :
    (shiftSegment r b d).image (fun x => a - x) = shiftSegment r (a - b - r • d) d := by
  rw [← shiftSegment_neg r (a - b) d, shiftSegment, shiftSegment, image_image]
  apply image_congr
  intro j _
  change a - (b + j • d) = a - b + j • (-d)
  rw [smul_neg]
  abel

theorem palette_partners_translate_le (available : Finset I) (label : I → G)
    (hLabel : Set.InjOn label available) (inventory : Finset G) (hInv : available.image label ⊆ inventory)
    (r : ℕ) (centre step a : G) {B : ℕ}
    (hBound : ∀ b, (inventory ∩ shiftSegment r b step).card ≤ B)
    (test : I → Prop) [DecidablePred test]
    (hTest : ∀ i ∈ available, test i → label i + a ∈ shiftSegment r centre step) :
    (available.filter test).card ≤ B := by
  let target := shiftSegment r (centre + -a) step
  have h : ∀ i ∈ available, test i → label i ∈ target := by
    intro i hi hp
    rw [show target = _ from (shiftSegment_image_add r centre step (-a)).symm]
    exact mem_image.mpr ⟨label i + a, hTest i hi hp, by simp⟩
  refine (filter_card_le_probe_intersection available label hLabel target test h).trans ?_
  exact (card_le_card (inter_subset_inter hInv (Subset.refl _))).trans (hBound _)

theorem palette_partners_reflect_le (available : Finset I) (label : I → G)
    (hLabel : Set.InjOn label available) (inventory : Finset G) (hInv : available.image label ⊆ inventory)
    (r : ℕ) (centre step a : G) {B : ℕ}
    (hBound : ∀ b, (inventory ∩ shiftSegment r b step).card ≤ B)
    (test : I → Prop) [DecidablePred test]
    (hTest : ∀ i ∈ available, test i → a - label i ∈ shiftSegment r centre step) :
    (available.filter test).card ≤ B := by
  let target := shiftSegment r (a - centre - r • step) step
  have h : ∀ i ∈ available, test i → label i ∈ target := by
    intro i hi hp
    rw [show target = _ from (shiftSegment_image_reflect r centre step a).symm]
    exact mem_image.mpr ⟨a - label i, hTest i hi hp, by simp⟩
  refine (filter_card_le_probe_intersection available label hLabel target test h).trans ?_
  exact (card_le_card (inter_subset_inter hInv (Subset.refl _))).trans (hBound _)

end Lax902677Proofs.Compact

end

/-! ## Palette Graph Caps -/

section

/-! Bound a batch's weighted incidences using its earlier label and colour occupancies. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem RainbowOn.exposed_colour_injective (T : SimpleGraph V) [DecidableRel T.Adj]
    (sites : Finset V) (label : V → ZMod n) (h : RainbowOn T sites label) :
    Set.InjOn (edgeSum label) (paletteExposedEdges T sites) := by
  intro e he f hf hef
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      obtain ⟨hab, ha, hb⟩ := (mem_paletteExposedEdges T sites a b).mp he
      obtain ⟨hcd, hc, hd⟩ := (mem_paletteExposedEdges T sites c d).mp hf
      exact h.2 ha hb hc hd hab hcd hef

private theorem old_edge_observation (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (p : ZMod n × ZMod n × ZMod n) (e : Sym2 V) (he : e ∈ paletteExposedEdges T old) :
    edgeSum (extendQuartet new slot label d p) e = edgeSum label e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T old a b).mp he
    change extendQuartet new slot label d p a + extendQuartet new slot label d p b = label a + label b
    rw [proposed_old_label old new hDisj slot label d p ⟨a, ha⟩,
      proposed_old_label old new hDisj slot label d p ⟨b, hb⟩]

theorem rowPalette_old_type_new_edges_cap (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B)
    (edges : Finset (Sym2 V)) :
    paletteIncidenceScore types edges weight
      (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      edges.card * B * M := by
  classical
  apply paletteIncidenceScore_column_le types edges weight _ hM hWeight
  intro e _
  let next := extendQuartet new slot label d p
  have hInj : Set.InjOn (label ∘ parent) types := fun i hi k hk h =>
    parent.injective (hPast.1 (hTypes i hi) (hTypes k hk) h)
  have hSub : types.image (label ∘ parent) ⊆ old.image label := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (hTypes i hi)
  apply palette_partners_reflect_le types (label ∘ parent) hInj (old.image label) hSub
    r centre step (edgeSum next e) hProbe
  intro i hi hHit
  have he := proposed_old_label old new hDisj slot label d p ⟨parent i, hTypes i hi⟩
  change next (parent i) = label (parent i) at he
  change edgeSum next e - label (parent i) ∈ shiftSegment r centre step
  rw [← he]
  exact hHit.2

theorem rowPalette_new_type_old_edges_cap (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I → V) (types : Finset I)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (batchOldColours T old label ∩ shiftSegment r b step).card ≤ B) :
    paletteIncidenceScore types (paletteExposedEdges T old) weight
      (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      types.card * B * M := by
  classical
  apply paletteIncidenceScore_row_le types _ weight _ hM hWeight
  intro i _
  let next := extendQuartet new slot label d p
  apply palette_partners_translate_le (paletteExposedEdges T old) (edgeSum label)
    (hPast.exposed_colour_injective T old label) (batchOldColours T old label)
    ((paletteExposedEdges_colours T old label).subset)
    r centre step (-next (parent i)) hProbe
  intro e he hHit
  rw [← old_edge_observation T old new hDisj slot label d p e he, ← sub_eq_add_neg]
  exact hHit.2

theorem columnPalette_old_type_new_vertices_cap (T : SimpleGraph V)
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B) :
    paletteIncidenceScore types new weight
      (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      new.card * B * M := by
  classical
  apply paletteIncidenceScore_column_le types new weight _ hM hWeight
  intro x _
  let next := extendQuartet new slot label d p
  have hInj : Set.InjOn (label ∘ parent) types := fun i hi k hk h =>
    parent.injective (hPast.1 (hTypes i hi) (hTypes k hk) h)
  have hSub : types.image (label ∘ parent) ⊆ old.image label := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (hTypes i hi)
  apply palette_partners_translate_le types (label ∘ parent) hInj (old.image label) hSub r centre step (next x) hProbe
  intro i hi hHit
  change label (parent i) + next x ∈ _
  rw [add_comm, ← proposed_old_label old new hDisj slot label d p ⟨parent i, hTypes i hi⟩]
  exact hHit

theorem columnPalette_new_type_old_vertices_cap (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : Set.InjOn label old) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I → V) (types : Finset I)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B) :
    paletteIncidenceScore types old weight
      (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      types.card * B * M := by
  classical
  apply paletteIncidenceScore_row_le types old weight _ hM hWeight
  intro i _
  let next := extendQuartet new slot label d p
  apply palette_partners_translate_le old label hPast (old.image label) (Subset.refl _)
    r centre step (next (parent i)) hProbe
  intro x hx hHit
  rw [← proposed_old_label old new hDisj slot label d p ⟨x, hx⟩]
  exact hHit

end Lax902677Proofs.Compact

end

/-! ## Palette Incidence Process -/

section

/-! The incidence scores are the accumulated pair counts of the actual graph schedule. -/

namespace Lax902677Proofs.Compact

open Finset RankedAffine

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

def paletteTypesAt (parent : I → V) (sites : Finset V) : Finset I :=
  univ.filter fun i => parent i ∈ sites

theorem paletteTypesAt_union (parent : I → V) (s t : Finset V) :
    paletteTypesAt parent (s ∪ t) = paletteTypesAt parent s ∪ paletteTypesAt parent t := by
  ext i
  simp [paletteTypesAt]

theorem paletteTypesAt_disjoint (parent : I → V) (s t : Finset V) (h : Disjoint s t) :
    Disjoint (paletteTypesAt parent s) (paletteTypesAt parent t) := by
  apply disjoint_left.mpr
  intro i hi ht
  exact disjoint_left.mp h (mem_filter.mp hi).2 (mem_filter.mp ht).2

theorem paletteTypesAt_card_le (parent : I ↪ V) (sites : Finset V) :
    (paletteTypesAt parent sites).card ≤ sites.card := by
  rw [← card_image_of_injective _ parent.injective]
  exact card_le_card (fun _ h => by obtain ⟨i, hi, rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2)

noncomputable def paletteIncidenceIncrement {E : Type*} (types fresh : Finset I)
    (observations added : Finset E) (weight : I → ℝ) (test : I → E → Prop) : ℝ :=
  paletteIncidenceScore types added weight test +
    paletteIncidenceScore fresh observations weight test + paletteIncidenceScore fresh added weight test

theorem paletteIncidenceIncrement_nonneg {E : Type*} [DecidableEq E] (types fresh : Finset I)
    (observations added : Finset E) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (test : I → E → Prop) :
    0 ≤ paletteIncidenceIncrement types fresh observations added μ test := by
  unfold paletteIncidenceIncrement
  exact add_nonneg (add_nonneg (paletteIncidenceScore_nonnegative types added μ hμ test)
    (paletteIncidenceScore_nonnegative fresh observations μ hμ test))
    (paletteIncidenceScore_nonnegative fresh added μ hμ test)

noncomputable def paletteIncidenceBatchMass {E : Type*} (types fresh : Finset I)
    (observations added : Finset E) (μ : I → ℝ) : ℝ :=
  (added.card : ℝ) * (∑ i ∈ types, μ i) + (observations.card : ℝ) * (∑ i ∈ fresh, μ i) +
    (added.card : ℝ) * ∑ i ∈ fresh, μ i

theorem paletteIncidenceBatchMass_nonneg {E : Type*} (types fresh : Finset I)
    (observations added : Finset E) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ paletteIncidenceBatchMass types fresh observations added μ := by
  unfold paletteIncidenceBatchMass
  exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hμ i))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hμ i)))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => hμ i))

theorem palette_row_score_eq_history (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → ZMod n) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n)
    (parent : I → V) (μ : I → ℝ) (S : Finset (ZMod n))
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ a ∈ batch j, ∀ b ∈ batch j, ¬ T.Adj a b)
    (k : ℕ) (history : Fin k → ZMod n × ZMod n × ZMod n) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot d
    let added (j : ℕ) := (univ : Finset (BatchEdges T (old j) (batch j))).image (paletteBatchEdge T (old j) (batch j))
    paletteIncidenceScore (paletteTypesAt parent (old k)) (paletteExposedEdges T (old k)) μ
      (rowPaletteTest (label k history) parent S) =
      historyScore (fun j hist p => paletteIncidenceIncrement (paletteTypesAt parent (old j))
        (paletteTypesAt parent (batch j)) (paletteExposedEdges T (old j)) (added j) μ
        (rowPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)) k history := by
  classical
  intro old label added
  apply paletteIncidenceScore_eq_history (fun j => paletteTypesAt parent (old j))
    (fun j => paletteExposedEdges T (old j)) (fun j => paletteTypesAt parent (batch j)) added
    (weight := μ) (test := fun j hist => rowPaletteTest (label j hist) parent S)
    (extendTest := fun j hist p =>
      rowPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)
    (k := k) (history := history)
  · exact Or.inl (by simp [old, stageVertices, paletteTypesAt])
  · exact fun j => paletteTypesAt_union parent (old j) (batch j)
  · exact fun j => (paletteExposedEdges_union T (old j) (batch j) (hDisj j) (hInd j)).1
  · exact fun j => paletteTypesAt_disjoint parent (old j) (batch j) (hDisj j)
  · exact fun j => (paletteExposedEdges_union T (old j) (batch j) (hDisj j) (hInd j)).2
  · intro j hist i hi e he
    have hParent : parent i ∈ old j := (mem_filter.mp hi).2
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T (old j) a b).mp he
      have same (x : V) (hx : x ∈ old j) : label (j + 1) hist x = label j (Fin.init hist) x :=
        paletteScheduleLabel_prefix_stable initial ∅ batch slot d (fun j _ => hDisj j)
          hist (Nat.le_succ j) hx
      simp only [rowPaletteTest, edgeSum_mk, same _ ha, same _ hb, same _ hParent]
  · intro j hist
    rfl

theorem palette_column_score_eq_history (initial : V → ZMod n) (batch : ℕ → Finset V)
    (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n) (parent : I → V) (μ : I → ℝ)
    (S : Finset (ZMod n)) (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (k : ℕ) (history : Fin k → ZMod n × ZMod n × ZMod n) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot d
    paletteIncidenceScore (paletteTypesAt parent (old k)) (old k) μ (columnPaletteTest (label k history) parent S) =
      historyScore (fun j hist p => paletteIncidenceIncrement (paletteTypesAt parent (old j))
        (paletteTypesAt parent (batch j)) (old j) (batch j) μ
        (columnPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)) k history := by
  classical
  intro old label
  apply paletteIncidenceScore_eq_history (fun j => paletteTypesAt parent (old j)) old
    (fun j => paletteTypesAt parent (batch j)) batch
    (weight := μ) (test := fun j hist => columnPaletteTest (label j hist) parent S)
    (extendTest := fun j hist p =>
      columnPaletteTest (extendQuartet (batch j) (slot j) (label j hist) (d j) p) parent S)
    (k := k) (history := history)
  · exact Or.inr rfl
  · exact fun j => paletteTypesAt_union parent (old j) (batch j)
  · exact fun _ => rfl
  · exact fun j => paletteTypesAt_disjoint parent (old j) (batch j) (hDisj j)
  · exact hDisj
  · intro j hist i hi x hx
    have hParent : parent i ∈ old j := (mem_filter.mp hi).2
    have same (y : V) (hy : y ∈ old j) : label (j + 1) hist y = label j (Fin.init hist) y :=
      paletteScheduleLabel_prefix_stable initial ∅ batch slot d (fun j _ => hDisj j)
        hist (Nat.le_succ j) hy
    simp only [columnPaletteTest, same _ hx, same _ hParent]
  · intro j hist
    rfl

end Lax902677Proofs.Compact

end

/-! ## Palette Core Batch Bounds -/

section

/-! Conditional means and caps for the newly counted pairs in one core batch. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem palette_row_batch_mean_le (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    let seen := paletteExposedEdges T old
    let added := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    law.expect (fun p => paletteIncidenceIncrement known fresh seen added μ
      (rowPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * paletteIncidenceBatchMass known fresh seen added μ := by
  classical
  intro known fresh seen added
  have hKnown : ∀ i ∈ known, parent i ∈ old := fun _ h => (mem_filter.mp h).2
  have hFresh : ∀ i ∈ fresh, parent i ∈ new := fun _ h => (mem_filter.mp h).2
  have hA := rowPalette_new_edges_mean_le T old new hDisj slot label d S parent known
    (fun i hi => mem_union_left _ (hKnown i hi)) μ hμ law K hK hDom
  have hB := rowPalette_new_type_mean_le T old new hDisj slot label d S parent fresh hFresh μ hμ law K hK hDom
  have hC := rowPalette_new_edges_mean_le T old new hDisj slot label d S parent fresh
    (fun i hi => mem_union_right _ (hFresh i hi)) μ hμ law K hK hDom
  dsimp only [paletteIncidenceIncrement, paletteIncidenceBatchMass]
  simp only [FiniteLaw.expect_add]
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

theorem palette_column_batch_mean_le (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    law.expect (fun p => paletteIncidenceIncrement known fresh old new μ
      (columnPaletteTest (extendQuartet new slot label d p) parent S)) ≤
      (K * (2 * S.card / n)) * paletteIncidenceBatchMass known fresh old new μ := by
  classical
  intro known fresh
  have hKnown : ∀ i ∈ known, parent i ∈ old := fun _ h => (mem_filter.mp h).2
  have hFresh : ∀ i ∈ fresh, parent i ∈ new := fun _ h => (mem_filter.mp h).2
  have hA := columnPalette_new_labels_mean_le old new hDisj slot label d S parent known
    (fun i hi => mem_union_left _ (hKnown i hi)) μ hμ law K hK hDom
  have hB := columnPalette_new_type_mean_le old new hDisj slot label d S parent fresh hFresh μ hμ law K hK hDom
  have hC := columnPalette_new_labels_mean_le old new hDisj slot label d S parent fresh
    (fun i hi => mem_union_right _ (hFresh i hi)) μ hμ law K hK hDom
  dsimp only [paletteIncidenceIncrement, paletteIncidenceBatchMass]
  simp only [FiniteLaw.expect_add]
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

theorem palette_row_batch_cap (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (μ : I → ℝ) {M : ℝ} {B : ℕ}
    (hM : 0 ≤ M) (hμ : ∀ i, μ i ≤ M)
    (hLabels : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B)
    (hColours : ∀ b, (batchOldColours T old label ∩ shiftSegment r b step).card ≤ B) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    let seen := paletteExposedEdges T old
    let added := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    paletteIncidenceIncrement known fresh seen added μ
      (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      ((added.card : ℝ) * B + (fresh.card : ℝ) * B + (fresh.card : ℝ) * added.card) * M := by
  classical
  intro known fresh seen added
  have hA := rowPalette_old_type_new_edges_cap T old new hDisj slot label hPast d p r centre step
    parent known (fun _ h => (mem_filter.mp h).2) μ hM (fun i _ => hμ i) hLabels added
  have hB := rowPalette_new_type_old_edges_cap T old new hDisj slot label hPast d p r centre step
    parent fresh μ hM (fun i _ => hμ i) hColours
  have hC := paletteIncidenceScore_row_le fresh added μ
    (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step))
    hM (fun i _ => hμ i) (fun i _ => card_filter_le _ _)
  unfold paletteIncidenceIncrement
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

theorem palette_column_batch_cap (T : SimpleGraph V) (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (μ : I → ℝ) {M : ℝ} {B : ℕ}
    (hM : 0 ≤ M) (hμ : ∀ i, μ i ≤ M)
    (hLabels : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B) :
    let known := paletteTypesAt parent old
    let fresh := paletteTypesAt parent new
    paletteIncidenceIncrement known fresh old new μ
      (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      ((new.card : ℝ) * B + (fresh.card : ℝ) * B + (fresh.card : ℝ) * new.card) * M := by
  classical
  intro known fresh
  have hA := columnPalette_old_type_new_vertices_cap T old new hDisj slot label hPast d p r centre step
    parent known (fun _ h => (mem_filter.mp h).2) μ hM (fun i _ => hμ i) hLabels
  have hB := columnPalette_new_type_old_vertices_cap old new hDisj slot label hPast.1 d p r centre step
    parent fresh μ hM (fun i _ => hμ i) hLabels
  have hC := paletteIncidenceScore_row_le fresh new μ
    (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step))
    hM (fun i _ => hμ i) (fun _ _ => card_filter_le _ _)
  unfold paletteIncidenceIncrement
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

end Lax902677Proofs.Compact

end

/-! ## Palette Combined Score -/

section

/-! Count both directions in the same random variable for a given path segment. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

noncomputable def paletteJointIncrement (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (parent : I → V) (μ : I → ℝ) (S : Finset (ZMod n))
    (after : V → ZMod n) : ℝ :=
  let known := paletteTypesAt parent old
  let fresh := paletteTypesAt parent new
  let seen := paletteExposedEdges T old
  let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
  paletteIncidenceIncrement known fresh seen edges μ (rowPaletteTest after parent S) +
    paletteIncidenceIncrement known fresh old new μ (columnPaletteTest after parent S)

noncomputable def paletteJointMass (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (parent : I → V) (μ : I → ℝ) : ℝ :=
  let known := paletteTypesAt parent old
  let fresh := paletteTypesAt parent new
  let seen := paletteExposedEdges T old
  let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
  paletteIncidenceBatchMass known fresh seen edges μ + paletteIncidenceBatchMass known fresh old new μ

theorem paletteJointMass_nonnegative (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (parent : I → V) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ paletteJointMass T old new parent μ :=
  add_nonneg (paletteIncidenceBatchMass_nonneg _ _ _ _ μ hμ) (paletteIncidenceBatchMass_nonneg _ _ _ _ μ hμ)

theorem paletteJointIncrement_mean_le (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (parent : I → V) (S : Finset (ZMod n))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      4 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteJointIncrement T old new parent μ S (extendQuartet new slot label d p)) ≤
      4 * (2 * S.card / n) * paletteJointMass T old new parent μ := by
  dsimp only [paletteJointIncrement, paletteJointMass]
  rw [FiniteLaw.expect_add, mul_add]
  exact add_le_add (palette_row_batch_mean_le T old new hDisj slot label d parent S μ hμ law 4 (by norm_num) hDom)
    (palette_column_batch_mean_le old new hDisj slot label d parent S μ hμ law 4 (by norm_num) hDom)

private theorem palette_half_cap {a b B : ℕ} {M : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B)
    (ha : a ≤ 32) (hb : b ≤ 4) :
    ((a : ℝ) * B + (b : ℝ) * B + b * a) * M ≤ (164 * (B : ℝ)) * M := by
  have ha' : (a : ℝ) ≤ 32 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 4 := by exact_mod_cast hb
  have hB' : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  apply mul_le_mul_of_nonneg_right _ hM
  nlinarith [mul_le_mul hb' ha' (Nat.cast_nonneg a) (by norm_num : (0 : ℝ) ≤ 4),
    mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α := ℝ) B)]

theorem paletteJointIncrement_range (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (μ : I → ℝ) {M : ℝ} {B : ℕ}
    (hM : 0 ≤ M) (hB : 1 ≤ B) (hμ : ∀ i, 0 ≤ μ i) (hUpper : ∀ i, μ i ≤ M)
    (hEdge : Fintype.card (BatchEdges T old new) ≤ new.card * 8)
    (hLabels : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B)
    (hColours : ∀ b, (batchOldColours T old label ∩ shiftSegment r b step).card ≤ B) :
    let value := paletteJointIncrement T old new parent μ (shiftSegment r centre step)
      (extendQuartet new slot label d p)
    0 ≤ value ∧ value ≤ 328 * (B : ℝ) * M := by
  intro value
  have hNew : new.card ≤ 4 := by
    simpa using Fintype.card_le_of_injective slot slot.injective
  have hFresh := (paletteTypesAt_card_le parent new).trans hNew
  have hAdded : ((univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)).card ≤ 32 :=
    card_image_le.trans (by rw [card_univ]; omega)
  have hR := palette_row_batch_cap T old new hDisj slot label hPast d p r centre step parent μ
    hM hUpper hLabels hColours
  have hC := palette_column_batch_cap T old new hDisj slot label hPast d p r centre step parent μ
    hM hUpper hLabels
  constructor
  · exact add_nonneg (paletteIncidenceIncrement_nonneg _ _ _ _ μ hμ _)
      (paletteIncidenceIncrement_nonneg _ _ _ _ μ hμ _)
  · exact (add_le_add (hR.trans (palette_half_cap hM hB hAdded hFresh))
      (hC.trans (palette_half_cap hM hB (by omega) hFresh))).trans_eq (by ring)

theorem sum_paletteJointMass_le (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (batch : ℕ → Finset V) (k : ℕ) (parent : I → V) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (label : V → ZMod n) (hLabel : RainbowOn T (stageVertices ∅ batch k) label) :
    (∑ j ∈ range k, paletteJointMass T (stageVertices ∅ batch j) (batch j) parent μ) ≤
      2 * ((stageVertices ∅ batch k).card : ℝ) := by
  classical
  let old := stageVertices ∅ batch
  let types j := paletteTypesAt parent (old j)
  let fresh j := paletteTypesAt parent (batch j)
  let seen j := paletteExposedEdges T (old j)
  let added j := (univ : Finset (BatchEdges T (old j) (batch j))).image (paletteBatchEdge T (old j) (batch j))
  have hZero : types 0 = ∅ := by simp [types,old,stageVertices,paletteTypesAt]
  have hT' (j) : types (j+1) = types j ∪ fresh j := paletteTypesAt_union parent (old j) (batch j)
  have hd (j) : Disjoint (types j) (fresh j) := paletteTypesAt_disjoint parent _ _ (hDisj j)
  have hE (j) := paletteExposedEdges_union T (old j) (batch j) (hDisj j) (hInd j)
  have hE₀ : seen 0 = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp [seen,old,stageVertices,mem_paletteExposedEdges]
  have hA := sum_incidence_batch_masses types fresh seen added hZero hE₀ hT'
    (fun j => (hE j).1) hd (fun j => (hE j).2) μ k
  have hB := sum_incidence_batch_masses types fresh old batch hZero rfl hT' (fun _ => rfl) hd hDisj μ k
  have hCard : (seen k).card ≤ (old k).card := by
    rw [show seen k = paletteExposedEdges T (old k) from rfl,
      ← card_image_of_injOn (RainbowOn.exposed_colour_injective T (old k) label hLabel),
      paletteExposedEdges_colours]
    exact card_batchOldColours_le T hT _ _
  have hMass : ∑ i ∈ types k, μ i ≤ 1 := by
    rw [← hTotal]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hμ i)
  unfold paletteJointMass
  rw [sum_add_distrib]
  refine (congrArg₂ (· + ·) hA hB).le.trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans (by
    rw [mul_one,two_mul]
    exact add_le_add (by exact_mod_cast hCard) le_rfl)

end Lax902677Proofs.Compact

end

/-! ## Palette Combined History -/

section

/-! From a single history bound to the two directed deletion estimates on the core. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

private theorem palette_history_add {A : Type*} (p q : ∀ j, (Fin j → A) → A → ℝ)
    (k : ℕ) (history : Fin k → A) :
    historyScore p k history + historyScore q k history =
      historyScore (fun j h a => p j h a + q j h a) k history := by
  induction k with
  | zero => simp [historyScore]
  | succ k ih =>
    simp only [historyScore]
    rw [← ih]
    ring

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem palette_joint_core_history (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → ZMod n) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n)
    (parent : I → V) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (S : Finset (ZMod n))
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ a ∈ batch j, ∀ b ∈ batch j, ¬ T.Adj a b)
    (k : ℕ) (history : Fin k → ZMod n × ZMod n × ZMod n)
    (hParent : ∀ i, parent i ∈ stageVertices ∅ batch k) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot d
    let f := label k history
    let total := historyScore (fun j h p => paletteJointIncrement T (old j) (batch j) parent μ S
      (extendQuartet (batch j) (slot j) (label j h) (d j) p)) k history
    (∀ R : Finset (ZMod n), (old k).image f ⊆ R →
      (∑ x ∈ S, if x ∈ R then 0 else
        shiftAverage (f ∘ parent) μ (fun y => if y ∈ batchOldColours T (old k) f then 1 else 0) x) ≤ total) ∧
      (∑ y ∈ S, shiftAverage (fun i => -f (parent i)) μ
        (fun x => if x ∈ (old k).image f then 1 else 0) y) ≤ total := by
  classical
  intro old label f total
  have hAll : paletteTypesAt parent (old k) = univ := by
    ext i
    simp [paletteTypesAt, old, hParent]
  have hJoint : paletteIncidenceScore univ (paletteExposedEdges T (old k)) μ (rowPaletteTest f parent S) +
      paletteIncidenceScore univ (old k) μ (columnPaletteTest f parent S) = total := by
    rw [← hAll]
    exact (congrArg₂ (· + ·)
      (palette_row_score_eq_history T initial batch slot d parent μ S hDisj hInd k history)
      (palette_column_score_eq_history initial batch slot d parent μ S hDisj k history)).trans
      (palette_history_add _ _ k history)
  rw [← hJoint]
  exact ⟨fun R hR => (palette_core_row_incidence_le T (old k) f parent μ hμ S R hR).trans
      (le_add_of_nonneg_right (paletteIncidenceScore_nonnegative _ _ μ hμ _)),
    (palette_core_column_incidence_le (old k) f parent μ hμ S).trans
      (le_add_of_nonneg_left (paletteIncidenceScore_nonnegative _ _ μ hμ _))⟩

end Lax902677Proofs.Compact

end
