import Lax902677Proofs.BoundedSkeletonApply
import Lax902677Proofs.BoundedSkeletonGraph

/-! Transport the routed labels to the complement of the residual leaves and
bound the sum of the remaining leaf shifts. -/

namespace Lax902677Proofs

open IntegerRayRouting
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

/-- The leaves still available after excluding the final hub and the vertices
that have already received labels. -/
def residualLeaves (excluded used : Set V) : Set (excludedᶜ : Set V) :=
  {w | w.val ∉ used}

/-- Taking the complement of the residual leaves recovers the labelled graph. -/
def residualComplementIso (G : SimpleGraph V) {excluded used : Set V}
    (hUsed : used ⊆ excludedᶜ) :
    (G.induce excludedᶜ).induce (residualLeaves excluded used)ᶜ ≃g G.induce used := by
  classical
  exact
    { toFun := fun w => ⟨w.val.val, not_not.mp w.property⟩
      invFun := fun w => ⟨⟨w.val, hUsed w.property⟩, not_not.mpr w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

@[simp] theorem residualComplementIso_symm_val {excluded used : Set V}
    (hUsed : used ⊆ excludedᶜ) (w : used) :
    ((residualComplementIso G hUsed).symm w).val.val = w.val := rfl

namespace IntegerRayRouting.RoutedLabels

variable {A B lo cap : ℤ} {S T : Finset ℤ} {forbidden : Set ℤ}
  {core : Set V} {old : core → ℤ} {z : ℤ}
  {R : Routing A B S T lo cap forbidden} {chosen : Fin R.arrows.length ↪ V}

/-- Transport the routed integer labels, missing colour, and pointwise
label restriction along the canonical induced-graph identification. -/
theorem residual_input_forall (answer : RoutedLabels G core old z R chosen)
    {excluded : Set V} (hUsed : core ∪ Set.range chosen ⊆ excludedᶜ)
    (property : ℤ → Prop) (hBounds : ∀ w, property (answer.label w)) :
    let pending := residualLeaves excluded (core ∪ Set.range chosen)
    let H := G.induce excludedᶜ
    ∃ values : (pendingᶜ : Set (excludedᶜ : Set V)) → ℤ,
      Function.Injective values ∧ HasDistinctEdgeSums (H.induce pendingᶜ) values ∧
      (∀ e : (H.induce pendingᶜ).edgeSet, edgeSum values e.val ≠ z) ∧
      (∀ x : ℤ, x ∈ Set.range values ↔ x = z ∨
        x ∈ Set.range (fun e : (H.induce pendingᶜ).edgeSet => edgeSum values e.val)) ∧
      (∀ w, property (values w)) ∧
      ∀ w : (pendingᶜ : Set (excludedᶜ : Set V)), ∀ (hw : w.val.val ∈ core),
        values w = old ⟨w.val.val, hw⟩ := by
  classical
  let e := residualComplementIso G hUsed
  let values := answer.label ∘ e
  have hRange : Set.range values = Set.range answer.label := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hEdge (f) : edgeSum values f.val = edgeSum answer.label (e.mapEdgeSet f).val := by
    exact edgeSum_comp e answer.label f.val
  refine ⟨values, answer.labels_injective.comp e.injective, answer.colours_injective.comp_iso e,
    fun f => hEdge f ▸ answer.missing_colour (e.mapEdgeSet f), ?_, fun w => hBounds (e w),
    fun w hw => ?_⟩
  · intro x
    rw [hRange, answer.labels_eq_colours_or_missing]
    apply or_congr_right
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨g, rfl⟩ := e.mapEdgeSet.surjective f
      exact ⟨g, hEdge g⟩
    · rintro ⟨g, rfl⟩
      exact ⟨e.mapEdgeSet g, (hEdge g).symm⟩
  · exact answer.extends_core ⟨w.val.val, hw⟩

/-- Transport the routed integer labels, missing colour, and interval along the
canonical identification of the two presentations of the induced graph. -/
theorem residual_input (answer : RoutedLabels G core old z R chosen)
    {excluded : Set V} (hUsed : core ∪ Set.range chosen ⊆ excludedᶜ)
    {lower upper : ℤ} (hBounds : ∀ w, answer.label w ∈ Set.Ico lower upper) :
    let pending := residualLeaves excluded (core ∪ Set.range chosen)
    let H := G.induce excludedᶜ
    ∃ values : (pendingᶜ : Set (excludedᶜ : Set V)) → ℤ,
      Function.Injective values ∧ HasDistinctEdgeSums (H.induce pendingᶜ) values ∧
      (∀ e : (H.induce pendingᶜ).edgeSet, edgeSum values e.val ≠ z) ∧
      (∀ x : ℤ, x ∈ Set.range values ↔ x = z ∨
        x ∈ Set.range (fun e : (H.induce pendingᶜ).edgeSet => edgeSum values e.val)) ∧
      (∀ w, values w ∈ Set.Ico lower upper) ∧
      ∀ w : (pendingᶜ : Set (excludedᶜ : Set V)), ∀ (hw : w.val.val ∈ core),
        values w = old ⟨w.val.val, hw⟩ :=
  answer.residual_input_forall hUsed (· ∈ Set.Ico lower upper) hBounds

end IntegerRayRouting.RoutedLabels

/-- Each residual nonhub leaf has its original unique neighbour inside the
labelled skeleton, even in the graph obtained by deleting the final hub leaves. -/
theorem exists_residual_leaf_parent (hG : G.Connected) {g : V}
    (hg : g ∈ skeletonVertices G) {used : Set V}
    (hCore : skeletonVertices G ⊆ used) (hUsed : used ⊆ (leafNeighbours G g)ᶜ) :
    let pending := residualLeaves (leafNeighbours G g) used
    let H := G.induce (leafNeighbours G g)ᶜ
    ∃ parent : pending → (pendingᶜ : Set ((leafNeighbours G g)ᶜ : Set V)),
      ∀ w, (parent w).val.val ∈ skeletonVertices G ∧
        IsLeafAt G w.val.val (parent w).val.val ∧ IsLeafAt H w.val (parent w).val := by
  classical
  let pending := residualLeaves (leafNeighbours G g) used
  have hOwner (w : pending) :
      ∃ p ∈ skeletonVertices G, IsLeafAt G w.val.val p :=
    outside_skeleton_leaf_at_skeleton hG hg (fun hw => w.property (hCore hw))
  choose owner ho hLeaf using hOwner
  let parent (w : pending) : (pendingᶜ : Set ((leafNeighbours G g)ᶜ : Set V)) :=
    ⟨⟨owner w, hUsed (hCore (ho w))⟩, fun hn => hn (hCore (ho w))⟩
  exact ⟨parent, fun w => ⟨ho w, hLeaf w, (hLeaf w).1,
    fun v h => Subtype.ext ((hLeaf w).2 v.val h)⟩⟩

/-- Neither skeleton vertices nor selected leaves at another hub are removed
when the last hub's leaves are reserved. -/
theorem routed_vertices_avoid_hub_leaves {g u v : V} (hgu : g ≠ u) (hgv : g ≠ v)
    {r : ℕ} {chosen : Fin r ↪ V}
    (hChosen : ∀ i, IsLeafAt G (chosen i) u ∨ IsLeafAt G (chosen i) v) :
    skeletonVertices G ∪ Set.range chosen ⊆ (leafNeighbours G g)ᶜ := by
  rintro w (hCore | ⟨i, rfl⟩) hAtG
  · exact leaf_outside_skeleton hAtG hCore
  · rcases hChosen i with h | h
    · exact hgu (h.2 _ hAtG.1)
    · exact hgv (h.2 _ hAtG.1)

namespace BoundedSkeletonResidues

/-- Every skeleton shift has absolute value at most the positive hub shift. -/
theorem vertex_label_interval (n : ℕ) (x : Vertex n) :
    Vertex.label n x ∈ Set.Icc (-modA n) (modB n) := by
  have hA := modA_gt_one n
  cases x with
  | hub =>
    change -modA n ≤ 0 ∧ 0 ≤ 4 * modA n + 1
    omega
  | u =>
    change -modA n ≤ -modA n ∧ -modA n ≤ 4 * modA n + 1
    omega
  | v =>
    change -modA n ≤ 4 * modA n + 1 ∧ modB n ≤ modB n
    omega
  | ordinary i =>
    have hPow : (2 : ℤ) ^ (i.val + 1) < modA n :=
      pow_lt_pow_right₀ (by decide) (by have := i.isLt; omega)
    have hPos : 0 < (2 : ℤ) ^ (i.val + 1) := by positivity
    change -modA n ≤ modA n + 2 ^ (i.val + 1) ∧
      modA n + 2 ^ (i.val + 1) ≤ 4 * modA n + 1
    omega

theorem vertex_label_abs_le (n : ℕ) (x : Vertex n) : |Vertex.label n x| ≤ modB n := by
  have hA := modA_gt_one n
  have hAB : modA n ≤ modB n := by unfold modB; omega
  exact abs_le.mpr ⟨(neg_le_neg hAB).trans (vertex_label_interval n x).1,
    (vertex_label_interval n x).2⟩

theorem vertex_label_nonneg_of_ne_u {n : ℕ} {x : Vertex n} (hx : x ≠ .u) :
    0 ≤ Vertex.label n x := (endpoint_row_bounds hx).1

theorem vertex_label_gt_A_of_pos {n : ℕ} {x : Vertex n} (hx : 0 < Vertex.label n x) :
    modA n < Vertex.label n x := by
  have hA := modA_gt_one n
  cases x with
  | hub => exact (Int.lt_irrefl 0 hx).elim
  | u => change 0 < -modA n at hx; omega
  | v => change modA n < 4 * modA n + 1; omega
  | ordinary i =>
    change modA n < modA n + 2 ^ (i.val + 1)
    have hPos : 0 < (2 : ℤ) ^ (i.val + 1) := by positivity
    omega

theorem gap_interval {n : ℕ} (H : SimpleGraph (Vertex n)) : gap H ∈ Set.Icc (-modA n) 0 := by
  classical
  have hA := modA_gt_one n
  by_cases h : H.Adj .hub .u
  · rw [gap, if_pos h]
    exact ⟨by omega, le_rfl⟩
  · rw [gap, if_neg h]
    exact ⟨le_rfl, by omega⟩

theorem routed_skeleton_interval {n : ℕ} {core : Set V} (e : core ≃ Vertex n)
    {S T : Finset ℤ} {excluded : Set ℤ}
    {R : Routing (modA n) (modB n) S T 0 (8 * modA n + modA n * modB n) excluded}
    {chosen : Fin R.arrows.length ↪ V} {z : ℤ}
    (answer : RoutedLabels G core (Vertex.label n ∘ e) z R chosen)
    (w : (core ∪ Set.range chosen : Set V)) :
    answer.label w ∈ Set.Ico (-modA n) (8 * modA n + modA n * modB n + 1) := by
  have hA := modA_gt_one n
  have hB := modB_pos n
  have hNonneg : 0 ≤ modA n * modB n := mul_nonneg (by omega) hB.le
  have hBLe : modB n ≤ 8 * modA n + modA n * modB n := by
    unfold modB at hNonneg ⊢
    omega
  have h := answer.label_bounds (by omega) hB (-modA n) (8 * modA n + modA n * modB n)
    (by omega) le_rfl
    (fun a => ⟨(vertex_label_interval n (e a)).1,
      (vertex_label_interval n (e a)).2.trans hBLe⟩) w
  exact ⟨h.1, Int.lt_add_one_iff.mpr h.2⟩

end BoundedSkeletonResidues

/-- Removing at most `K` leaves from the positive hub loses at most `B * K`
from the lower estimate, regardless of how many negative leaves were used. -/
theorem residual_shift_sum_lower_bound {W : Type*} [DecidableEq W]
    (pending leavesU leavesV removed : Finset W) (shift : W → ℤ) {A B : ℤ} {K : ℕ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRemoved : removed.card ≤ K) (hAvailable : leavesV \ removed ⊆ pending)
    (hDisj : Disjoint leavesU leavesV)
    (hU : ∀ w ∈ pending, w ∈ leavesU → shift w = -A)
    (hV : ∀ w ∈ pending, w ∈ leavesV → shift w = B)
    (hOther : ∀ w ∈ pending, w ∉ leavesU → w ∉ leavesV → 0 ≤ shift w) :
    B * ((leavesV.card : ℤ) - K) - A * (leavesU.card : ℤ) ≤
      ∑ w ∈ pending, shift w := by
  classical
  let negUsed := pending.filter (· ∈ leavesU)
  let posUsed := pending.filter (· ∈ leavesV)
  have hNeg : negUsed.card ≤ leavesU.card :=
    Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2
  have hPos : leavesV.card ≤ posUsed.card + K := by
    have hmem : leavesV \ removed ⊆ posUsed := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨hAvailable hw, (Finset.mem_sdiff.mp hw).1⟩
    have h₁ := Finset.card_le_card hmem
    have h₂ : leavesV.card ≤ (leavesV \ removed).card + removed.card :=
      Finset.card_le_card_sdiff_add_card
    omega
  have hCompare : (∑ w ∈ pending, ((if w ∈ leavesV then B else 0) +
      (if w ∈ leavesU then -A else 0))) ≤ ∑ w ∈ pending, shift w := by
    apply Finset.sum_le_sum
    intro w hw
    by_cases hu : w ∈ leavesU
    · have hv : w ∉ leavesV := fun hv => Finset.disjoint_left.mp hDisj hu hv
      simp [hv, hu, hU w hw hu]
    · by_cases hv : w ∈ leavesV
      · simp [hV w hw hv, hu, hv]
      · simpa [hu, hv] using hOther w hw hu hv
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hCompare
  change (∑ _w ∈ posUsed, B) + (∑ _w ∈ negUsed, -A) ≤ _ at hCompare
  simp only [Finset.sum_const, nsmul_eq_mul] at hCompare
  have hNegInt : (negUsed.card : ℤ) ≤ leavesU.card := by exact_mod_cast hNeg
  have hPosInt : (leavesV.card : ℤ) - K ≤ posUsed.card := by
    have h := (show (leavesV.card : ℤ) ≤ (posUsed.card : ℤ) + K by exact_mod_cast hPos)
    omega
  have h₁ := mul_le_mul_of_nonneg_left hNegInt hA
  have h₂ := mul_le_mul_of_nonneg_left hPosInt hB
  linarith only [hCompare, h₁, h₂]

/-- The manuscript's positive residual-shift condition follows from an
explicit threshold, with sufficient slack simultaneously for either hub. -/
theorem residual_shift_sum_gt {W : Type*} [DecidableEq W]
    (pending leavesU leavesV removed : Finset W) (shift : W → ℤ) {A B : ℤ} {K : ℕ}
    (hA : 0 < A) (hB : 2 * A < B)
    (hRemoved : removed.card ≤ K) (hAvailable : leavesV \ removed ⊆ pending)
    (hDisj : Disjoint leavesU leavesV) (hUV : leavesU.card ≤ leavesV.card)
    (hLarge : 2 * K + 1 ≤ leavesV.card)
    (hU : ∀ w ∈ pending, w ∈ leavesU → shift w = -A)
    (hV : ∀ w ∈ pending, w ∈ leavesV → shift w = B)
    (hOther : ∀ w ∈ pending, w ∉ leavesU → w ∉ leavesV → 0 ≤ shift w) :
    A < ∑ w ∈ pending, shift w := by
  have hB' : 0 ≤ B := by omega
  have h := residual_shift_sum_lower_bound pending leavesU leavesV removed shift hA.le hB'
    hRemoved hAvailable hDisj hU hV hOther
  have hUV' : (leavesU.card : ℤ) ≤ leavesV.card := by exact_mod_cast hUV
  have hLarge' : 2 * (K : ℤ) + 1 ≤ leavesV.card := by exact_mod_cast hLarge
  have h₁ := mul_le_mul_of_nonneg_left hUV' hA.le
  have h₂ := mul_le_mul_of_nonneg_left hLarge' (by omega : 0 ≤ B - A)
  have h₃ := mul_nonneg (show 0 ≤ B - 2 * A by omega) (Int.natCast_nonneg K)
  nlinarith only [h, hB, h₁, h₂, h₃]

/-- Enumerate the residual nonhub leaves and establish the required shift sum
using the actual leaf counts of the two auxiliary hubs before routing. -/
theorem exists_residual_shift_keys [Finite V] {g u v : V} (hgv : g ≠ v) (huv : u ≠ v)
    {r K : ℕ} (chosen : Fin r ↪ V) (hChosen : r ≤ K) {A B : ℤ}
    (hA : 0 < A) (hB : 2 * A < B)
    (hUV : (leafNeighbours G u).ncard ≤ (leafNeighbours G v).ncard)
    (hLarge : 2 * K + 1 ≤ (leafNeighbours G v).ncard)
    {pending : Set ((leafNeighbours G g)ᶜ : Set V)}
    (hPending : pending = residualLeaves (leafNeighbours G g) (skeletonVertices G ∪ Set.range chosen))
    (parent : pending → (pendingᶜ : Set ((leafNeighbours G g)ᶜ : Set V)))
    (hOwner : ∀ w : pending, IsLeafAt G w.val.val (parent w).val.val)
    (values : (pendingᶜ : Set ((leafNeighbours G g)ᶜ : Set V)) → ℤ)
    (hU : ∀ w, w.val.val = u → values w = -A)
    (hV : ∀ w, w.val.val = v → values w = B)
    (hOther : ∀ w : pending, (parent w).val.val ≠ u → (parent w).val.val ≠ v → 0 ≤ values (parent w)) :
    ∃ keys : List pending, keys.Nodup ∧ (∀ w, w ∈ keys) ∧
      keys.length ≤ Nat.card ((leafNeighbours G g)ᶜ : Set V) ∧
      A < (keys.map (values ∘ parent)).sum := by
  classical
  let incl : pending ↪ V :=
    ⟨fun w => w.val.val, fun _ _ he => Subtype.ext (Subtype.ext he)⟩
  let : Fintype pending := Fintype.ofFinite _
  let carrier := (Finset.univ : Finset pending).map incl
  let removed := (Finset.univ : Finset (Fin r)).map chosen
  let leavesU := directLeavesFinset G u
  let leavesV := directLeavesFinset G v
  let shift (w : V) : ℤ := if h : w ∈ Set.range incl then values (parent h.choose) else 0
  have hShift (w : pending) : shift (incl w) = values (parent w) := by
    have he : incl w ∈ Set.range incl := ⟨w, rfl⟩
    change (if h : incl w ∈ Set.range incl then values (parent h.choose) else 0) = _
    rw [dif_pos he, show he.choose = w from incl.injective he.choose_spec]
  have hRemove : removed.card ≤ K := by simpa [removed] using hChosen
  have hAvailability : leavesV \ removed ⊆ carrier := by
    intro w hw
    have hAtV : IsLeafAt G w v := mem_directLeavesFinset.mp (Finset.mem_sdiff.mp hw).1
    have hNotHub : w ∉ leafNeighbours G g := by
      intro hAtG
      exact hgv (hAtV.2 g hAtG.1)
    have hUnused : w ∉ skeletonVertices G ∪ Set.range chosen := by
      rintro (hCore | ⟨i, hi⟩)
      · exact leaf_outside_skeleton hAtV hCore
      · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hmem : (⟨w, hNotHub⟩ : ((leafNeighbours G g)ᶜ : Set V)) ∈ pending :=
      hPending.symm ▸ hUnused
    exact Finset.mem_map.mpr ⟨⟨⟨w, hNotHub⟩, hmem⟩, Finset.mem_univ _, rfl⟩
  have hCard : leavesU.card ≤ leavesV.card := by
    simpa only [leavesU, leavesV, directLeavesFinset_card] using hUV
  have hLarge' : 2 * K + 1 ≤ leavesV.card := by
    simpa only [leavesV, directLeavesFinset_card] using hLarge
  have hSum : A < ∑ w ∈ carrier, shift w := by
    apply residual_shift_sum_gt carrier leavesU leavesV removed shift hA hB hRemove hAvailability
      (directLeavesFinset_disjoint huv) hCard hLarge'
    · intro w hw hu
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw
      rw [hShift]
      exact hU _ ((mem_directLeavesFinset.mp hu).2 _ (hOwner t).1)
    · intro w hw hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw
      rw [hShift]
      exact hV _ ((mem_directLeavesFinset.mp hv).2 _ (hOwner t).1)
    · intro w hw hu hv
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw
      rw [hShift]
      apply hOther
      · intro he
        exact hu (mem_directLeavesFinset.mpr (he ▸ hOwner t))
      · intro he
        exact hv (mem_directLeavesFinset.mpr (he ▸ hOwner t))
  let keys := (Finset.univ : Finset pending).toList
  have hLength : keys.length ≤ Nat.card ((leafNeighbours G g)ᶜ : Set V) := by
    have h := Nat.card_le_card_of_injective (fun w : pending => w.val) Subtype.val_injective
    change (Finset.univ : Finset pending).toList.length ≤ _
    rw [Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact h
  refine ⟨keys, Finset.nodup_toList _, fun w => Finset.mem_toList.mpr (Finset.mem_univ w), hLength, ?_⟩
  simp only [carrier, Finset.sum_map, hShift] at hSum
  simpa only [keys, Finset.sum_map_toList, Function.comp_def] using hSum

end Lax902677Proofs
