import Lax902677Proofs.BoundedResidualInput
import Lax902677Proofs.BoundedRoutingDelete
import Lax902677Proofs.BoundedSkeletonApply
import Lax902677Proofs.BoundedSkeletonGraph
import Lax902677Proofs.BoundedSkeletonResidues
import Lax902677Proofs.BoundedTwoEventually
import Lax902677Proofs.ResidualLeafRoutes
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! ## Bounded Skeleton Leaves -/

section

/-!
Apply the coded skeleton routing directly to the induced nonleaf tree and its
available direct leaves.
-/

namespace Lax902677Proofs.BoundedSkeletonResidues

/-- The direct leaves at the auxiliary hubs realize the disjoint skeleton rays
whenever their counts exceed the fixed interval bound. -/
theorem exists_skeleton_routed_labels {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    (hTree : G.IsTree) (g u v : skeletonVertices G) (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v)
    (hCard : Nat.card (skeletonVertices G) = n + 3)
    (hCountU : (8 * modA n + modA n * modB n + 1).toNat ≤ (leafNeighbours G u.val).ncard)
    (hCountV : (8 * modA n + modA n * modB n + 1).toNat ≤ (leafNeighbours G v.val).ncard) :
    ∃ e : skeletonVertices G ≃ Vertex n, e g = .hub ∧ e u = .u ∧ e v = .v ∧
      let H := (G.induce (skeletonVertices G)).map e
      let old := Vertex.label n ∘ e
      ∃ R : IntegerRayRouting.Routing (modA n) (modB n) (starts H) (targets H) 0
        (8 * modA n + modA n * modB n) (occupied H),
        ∃ chosen : Fin R.arrows.length ↪ V,
          (∀ i, IsLeafAt G (chosen i) u.val ∨ IsLeafAt G (chosen i) v.val) ∧
          Nonempty (IntegerRayRouting.RoutedLabels G (skeletonVertices G) old (gap H) R chosen) := by
  obtain ⟨e, heG, heU, heV⟩ := exists_vertex_coding g u v hgu hgv huv hCard
  let leavesU := directLeavesFinset G u.val
  let leavesV := directLeavesFinset G v.val
  have hU (w) (hw : w ∈ leavesU) : IsLeafAt G w u.val ∧ w ∉ skeletonVertices G :=
    ⟨mem_directLeavesFinset.mp hw, leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩
  have hV (w) (hw : w ∈ leavesV) : IsLeafAt G w v.val ∧ w ∉ skeletonVertices G :=
    ⟨mem_directLeavesFinset.mp hw, leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩
  have hULength : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesU.card := by
    simpa only [leavesU, directLeavesFinset_card] using hCountU
  have hVLength : (8 * modA n + modA n * modB n + 1).toNat ≤ leavesV.card := by
    simpa only [leavesV, directLeavesFinset_card] using hCountV
  obtain ⟨R, chosen, hChosen, hLabels⟩ := exists_routed_labels_of_equiv G (skeletonVertices G)
    (skeleton_isTree hTree g.property) e u v heU heV leavesU leavesV hU hV hULength hVLength
  refine ⟨e, heG, heU, heV, R, chosen, fun i => ?_, hLabels⟩
  exact (hChosen i).elim (fun h => Or.inl (mem_directLeavesFinset.mp h))
    (fun h => Or.inr (mem_directLeavesFinset.mp h))

end Lax902677Proofs.BoundedSkeletonResidues

end

/-! ## Bounded Routing -/

section

/-! The bounded-skeleton construction with two auxiliary leaf-rich vertices and a final hub. -/

namespace Lax902677Proofs

open BoundedSkeletonResidues IntegerRayRouting

/-- A finite form of the bounded-routing lemma with explicit quota and modulus requirements. -/
theorem rainbow_of_bounded_skeleton_routing {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hTree : G.IsTree) (g u v : skeletonVertices G) (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v)
    (hCard : Nat.card (skeletonVertices G) = k + 3)
    (hCountU : (8 * modA k + modA k * modB k + 1).toNat ≤ (leafNeighbours G u.val).ncard)
    (hCountV : 2 * (8 * modA k + modA k * modB k + 1).toNat + 1 ≤ (leafNeighbours G v.val).ncard)
    (hUV : (leafNeighbours G u.val).ncard ≤ (leafNeighbours G v.val).ncard)
    (hWidth : 8 * modA k + modA k * modB k + 1 + modA k +
      (3 * modB k + 1) * (Nat.card ((leafNeighbours G g.val)ᶜ : Set V) : ℤ) ≤ (Nat.card V : ℤ)) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  let : Nonempty V := ⟨g.val⟩
  let : NeZero (Nat.card V) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  let K := (8 * modA k + modA k * modB k + 1).toNat
  have hVK : K ≤ (leafNeighbours G v.val).ncard := by
    change 2 * K + 1 ≤ (leafNeighbours G v.val).ncard at hCountV
    omega
  obtain ⟨e, heG, heU, heV, R, chosen, hChosen, ⟨answer⟩⟩ :=
    exists_skeleton_routed_labels hTree g u v hgu hgv huv hCard hCountU hVK
  let A := modA k
  let B := modB k
  let origin := 8 * A + A * B + 1
  let coded := (G.induce (skeletonVertices G)).map e
  let endpoint := gap coded
  have hA : 0 < A := (show (0 : ℤ) < 1 by norm_num).trans (modA_gt_one k)
  have hB : 0 < B := modB_pos k
  have hAB : 2 * A < B := by
    unfold B modB A
    have := modA_gt_one k
    omega
  have hStart : endpoint ≤ 0 := (gap_interval coded).2
  have hOrigin : endpoint < origin := by
    have hProd : 0 ≤ A * B := mul_nonneg hA.le hB.le
    dsimp [origin]
    omega
  let used := skeletonVertices G ∪ Set.range chosen
  let excluded := leafNeighbours G g.val
  have hgu' : g.val ≠ u.val := fun he => hgu (Subtype.ext he)
  have hgv' : g.val ≠ v.val := fun he => hgv (Subtype.ext he)
  have huv' : u.val ≠ v.val := fun he => huv (Subtype.ext he)
  have hUsed : used ⊆ excludedᶜ := routed_vertices_avoid_hub_leaves hgu' hgv' hChosen
  have hBounds : ∀ w, answer.label w ∈ Set.Ico (-A) origin := routed_skeleton_interval e answer
  obtain ⟨values, hValuesInj, hValuesColours, hNoEndpoint, hValuesSet, hValuesBounds, hAgree⟩ :=
    answer.residual_input hUsed hBounds
  let pending := residualLeaves excluded used
  obtain ⟨parent, hParent⟩ := exists_residual_leaf_parent hTree.connected g.property
    (show skeletonVertices G ⊆ used from Set.subset_union_left) hUsed
  have hUValue (w) (hw : w.val.val = u.val) : values w = -A := by
    have hCore : w.val.val ∈ skeletonVertices G := hw.symm ▸ u.property
    have hId : (⟨w.val.val, hCore⟩ : skeletonVertices G) = u := Subtype.ext hw
    rw [hAgree w hCore]
    change Vertex.label k (e ⟨w.val.val, hCore⟩) = -A
    rw [hId, heU]
    rfl
  have hVValue (w) (hw : w.val.val = v.val) : values w = B := by
    have hCore : w.val.val ∈ skeletonVertices G := hw.symm ▸ v.property
    have hId : (⟨w.val.val, hCore⟩ : skeletonVertices G) = v := Subtype.ext hw
    rw [hAgree w hCore]
    change Vertex.label k (e ⟨w.val.val, hCore⟩) = B
    rw [hId, heV]
    rfl
  have hParentValue (w : pending) :
      values (parent w) = Vertex.label k (e ⟨(parent w).val.val, (hParent w).1⟩) :=
    hAgree (parent w) (hParent w).1
  have hOther (w : pending) (hu : (parent w).val.val ≠ u.val) (_ : (parent w).val.val ≠ v.val) :
      0 ≤ values (parent w) := by
    rw [hParentValue]
    apply vertex_label_nonneg_of_ne_u
    intro h
    exact hu (congrArg Subtype.val (e.injective (h.trans heU.symm)))
  have hChosenLarge : R.arrows.length ≤ K := by
    simpa [K] using R.arrows_length_le hA hB
  obtain ⟨keys, hKeys, hCover, hLength, hTotal⟩ := exists_residual_shift_keys hgv' huv' chosen
    hChosenLarge hA hAB hUV hCountV (show pending = _ from rfl) parent
    (fun w => (hParent w).2.1) values hUValue hVValue hOther
  have hgKept : g.val ∈ excludedᶜ := hUsed (Or.inl g.property)
  let hub : (excludedᶜ : Set V) := ⟨g.val, hgKept⟩
  have hgReady : hub ∉ pending := fun h => h (Or.inl g.property)
  have hZero : values ⟨hub, hgReady⟩ = 0 := by
    rw [hAgree _ g.property]
    change Vertex.label k (e g) = 0
    rw [heG]
    rfl
  have hShift (w : pending) : |values (parent w)| ≤ B := by
    rw [hParentValue]
    exact vertex_label_abs_le k _
  have hPositive (w : pending) (hw : 0 < values (parent w)) : A < values (parent w) := by
    rw [hParentValue] at hw ⊢
    exact vertex_label_gt_A_of_pos hw
  have hWidth' : origin + A + (3 * B + 1) * (keys.length : ℤ) ≤ (Nat.card V : ℤ) := by
    have hLen : (keys.length : ℤ) ≤ (Nat.card (excludedᶜ : Set V) : ℤ) := by exact_mod_cast hLength
    have hCoef : 0 ≤ 3 * B + 1 := by omega
    have hMult := mul_le_mul_of_nonneg_left hLen hCoef
    have hOldWidth : origin + A + (3 * B + 1) * (Nat.card (excludedᶜ : Set V) : ℤ) ≤ (Nat.card V : ℤ) := hWidth
    omega
  exact rainbow_after_residual_leaf_routes rfl excluded hub (fun w => w.property) pending parent
    (fun w => (hParent w).2.2) hgReady values hZero hValuesInj hValuesColours keys hKeys hCover
    endpoint A B origin hA.le hStart hOrigin hValuesBounds hNoEndpoint hValuesSet hTotal hShift hPositive hWidth'

end Lax902677Proofs

end

/-! ## Bounded Routing Limits -/

section

/-!
A bounded skeleton and a sublinear deficit give the finite width and
leaf-supply hypotheses of the routing construction eventually.
-/

open Filter Set
open scoped Topology

namespace Lax902677Proofs.BoundedRoutingLimits

open BoundedSkeletonResidues

def routingCap (ordinary : ℕ) : ℤ :=
  8 * modA ordinary + modA ordinary * modB ordinary

def leafBudget (ordinary : ℕ) : ℕ :=
  (routingCap ordinary + 1).toNat

def routingWidth (ordinary deficit : ℕ) : ℤ :=
  routingCap ordinary + 1 + (3 * modB ordinary + 1) * deficit + modA ordinary

theorem modA_mono : Monotone modA := by
  intro i j hij
  exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.add_le_add_right hij 4)

theorem modB_mono : Monotone modB := by
  intro i j hij
  have h := modA_mono hij
  unfold modB
  omega

theorem routingCap_mono : Monotone routingCap := by
  intro i j hij
  have hA := modA_mono hij
  have hB := modB_mono hij
  have hAi : 0 ≤ modA i := le_trans (by decide) (modA_gt_one i).le
  have hAj : 0 ≤ modA j := hAi.trans hA
  have hBi : 0 ≤ modB i := (modB_pos i).le
  have hProduct : modA i * modB i ≤ modA j * modB j :=
    (mul_le_mul_of_nonneg_right hA hBi).trans (mul_le_mul_of_nonneg_left hB hAj)
  unfold routingCap
  omega

theorem routingCap_nonneg (ordinary : ℕ) : 0 ≤ routingCap ordinary := by
  have hA : 0 ≤ modA ordinary := le_trans (by decide) (modA_gt_one ordinary).le
  have hB : 0 ≤ modB ordinary := (modB_pos ordinary).le
  unfold routingCap
  positivity

theorem leafBudget_mono : Monotone leafBudget := by
  intro i j hij
  unfold leafBudget
  exact Int.toNat_le_toNat (add_le_add (routingCap_mono hij) le_rfl)

theorem routingWidth_mono {i j deficit : ℕ} (hij : i ≤ j) :
    routingWidth i deficit ≤ routingWidth j deficit := by
  have hA := modA_mono hij
  have hB := modB_mono hij
  have hScale : 3 * modB i + 1 ≤ 3 * modB j + 1 := by omega
  have hTerm := mul_le_mul_of_nonneg_right hScale (Int.natCast_nonneg deficit)
  have hCap := routingCap_mono hij
  unfold routingWidth
  omega

/-- A uniform bound on the ordinary vertices makes the routing constants
uniform. The width leaves one vertex of slack for deleting a direct hub leaf. -/
theorem eventually_routing_cutoffs {ι : Type*} {f : Filter ι}
    {ordinary size deficit minQuota : ι → ℕ} {ordinaryMax : ℕ}
    (hBound : ∀ᶠ i in f, ordinary i ≤ ordinaryMax)
    (hSize : Tendsto size f atTop)
    (hDeficit : Tendsto (fun i => (deficit i : ℝ) / (size i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto minQuota f atTop) :
    ∀ᶠ i in f, routingWidth (ordinary i) (deficit i) ≤ (size i : ℤ) - 1 ∧
      2 * leafBudget (ordinary i) + 1 ≤ minQuota i := by
  let overhead : ℝ := (routingCap ordinaryMax + 1 + modA ordinaryMax : ℤ)
  let slope : ℝ := (3 * modB ordinaryMax + 1 : ℤ)
  have hOverhead : 0 ≤ overhead := by
    have hCap := routingCap_nonneg ordinaryMax
    have hA := modA_gt_one ordinaryMax
    change (0 : ℝ) ≤ ((routingCap ordinaryMax + 1 + modA ordinaryMax : ℤ) : ℝ)
    exact_mod_cast (show (0 : ℤ) ≤ routingCap ordinaryMax + 1 + modA ordinaryMax by omega)
  have hSlope : 0 < slope := by
    have hB := modB_pos ordinaryMax
    change (0 : ℝ) < ((3 * modB ordinaryMax + 1 : ℤ) : ℝ)
    exact_mod_cast (show (0 : ℤ) < 3 * modB ordinaryMax + 1 by omega)
  have hSizeReal : Tendsto (fun i => (size i : ℝ)) f atTop :=
    tendsto_natCast_atTop_atTop.comp hSize
  have hLarge : ∀ᶠ i in f, 2 * (overhead + 1) ≤ (size i : ℝ) :=
    hSizeReal.eventually_ge_atTop _
  have hSmall : ∀ᶠ i in f, (deficit i : ℝ) / (size i : ℝ) < 1 / (2 * slope) :=
    hDeficit.eventually (Iio_mem_nhds (by positivity))
  have hMany : ∀ᶠ i in f, 2 * leafBudget ordinaryMax + 1 ≤ minQuota i :=
    hQuota.eventually_ge_atTop _
  filter_upwards [hBound, hLarge, hSmall, hMany] with i hiBound hiLarge hiSmall hiMany
  have hiSize : 0 < (size i : ℝ) := by linarith
  have hDeficitPart : slope * (deficit i : ℝ) ≤ (size i : ℝ) / 2 := by
    have hSmall' := (div_lt_iff₀ hiSize).mp hiSmall
    calc
      slope * (deficit i : ℝ) ≤ slope * (1 / (2 * slope) * (size i : ℝ)) :=
        mul_le_mul_of_nonneg_left hSmall'.le hSlope.le
      _ = (size i : ℝ) / 2 := by field_simp
  have hWidthCast : (routingWidth ordinaryMax (deficit i) : ℝ) =
      overhead + slope * (deficit i : ℝ) := by
    dsimp only [routingWidth, overhead, slope]
    push_cast
    ring
  have hWidthReal : (routingWidth ordinaryMax (deficit i) : ℝ) ≤ (size i : ℝ) - 1 := by
    rw [hWidthCast]
    linarith
  have hWidthInt : routingWidth ordinaryMax (deficit i) ≤ (size i : ℤ) - 1 := by
    exact_mod_cast hWidthReal
  exact ⟨(routingWidth_mono hiBound).trans hWidthInt, by
    have hBudget := leafBudget_mono hiBound
    omega⟩

end Lax902677Proofs.BoundedRoutingLimits

end

/-! ## Bounded Routing Eventually -/

section

/-! Deleting one hub leaf transfers the bounded-routing rainbow construction
to the harmonious modulus, with the same skeleton and routing width. -/

open Filter
open scoped Topology

namespace Lax902677Proofs

open BoundedSkeletonResidues BoundedRoutingLimits

private theorem hub_count_of_routing_width {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} {g : V}
    (hWidth : routingWidth k (Nat.card ((leafNeighbours G g)ᶜ : Set V)) ≤ (Nat.card V : ℤ) - 1) :
    3 ≤ (leafNeighbours G g).ncard := by
  have hScale : (1 : ℤ) ≤ 3 * modB k + 1 := by have := modB_pos k; omega
  have hOutside := mul_le_mul_of_nonneg_right hScale
    (Int.natCast_nonneg (Nat.card ((leafNeighbours G g)ᶜ : Set V)))
  rw [one_mul] at hOutside
  have hAH := modA_gt_one k
  have hCap := routingCap_nonneg k
  have hHubCard := Set.ncard_compl_add_ncard (leafNeighbours G g)
  change Nat.card ((leafNeighbours G g)ᶜ : Set V) + _ = _ at hHubCard
  unfold routingWidth at hWidth
  omega

/-- The finite bounded-routing conditions with one unit of width slack give
both labellings of the original tree. -/
theorem both_of_bounded_skeleton_routing {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hTree : G.IsTree) (g u v : skeletonVertices G) (hgu : g ≠ u) (hgv : g ≠ v) (huv : u ≠ v)
    (hCard : Nat.card (skeletonVertices G) = k + 3)
    (hCountU : leafBudget k ≤ (leafNeighbours G u.val).ncard)
    (hCountV : 2 * leafBudget k + 1 ≤ (leafNeighbours G v.val).ncard)
    (hUV : (leafNeighbours G u.val).ncard ≤ (leafNeighbours G v.val).ncard)
    (hWidth : routingWidth k (Nat.card ((leafNeighbours G g.val)ᶜ : Set V)) ≤ (Nat.card V : ℤ) - 1) :
    (∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label) ∧
    (∃ label : V → ZMod (Nat.card V - 1), IsHarmoniousLabelling G label) := by
  classical
  have hWidthExact : 8 * modA k + modA k * modB k + 1 + modA k +
      (3 * modB k + 1) * (Nat.card ((leafNeighbours G g.val)ᶜ : Set V) : ℤ) ≤
      (Nat.card V : ℤ) - 1 := by
    simpa only [routingWidth, routingCap, add_right_comm] using hWidth
  refine ⟨rainbow_of_bounded_skeleton_routing hTree g u v hgu hgv huv hCard
    hCountU hCountV hUV (hWidthExact.trans (by omega)), ?_⟩
  have hHubCard := Set.ncard_compl_add_ncard (leafNeighbours G g.val)
  have hHub := hub_count_of_routing_width hWidth
  have hN : 2 ≤ Nat.card V := by omega
  obtain ⟨leaf, hLeaf⟩ := (Set.ncard_pos (s := leafNeighbours G g.val)).mp (by omega)
  have hKeep := hub_in_skeleton_delete_direct_leaf hLeaf hHub
  let W := {w : V // w ≠ leaf}
  let H := G.induce {w | w ≠ leaf}
  let e := skeletonDeleteDirectLeafEquiv hLeaf hKeep
  let g' := e.symm g
  let u' := e.symm u
  let v' := e.symm v
  have hCard' : Nat.card (skeletonVertices H) = k + 3 := (Nat.card_congr e).trans hCard
  have hUCard : (leafNeighbours H u'.val).ncard = (leafNeighbours G u.val).ncard :=
    leaf_count_delete_at_other_hub hLeaf hKeep u'.val (fun he => hgu (Subtype.ext he.symm))
  have hVCard : (leafNeighbours H v'.val).ncard = (leafNeighbours G v.val).ncard :=
    leaf_count_delete_at_other_hub hLeaf hKeep v'.val (fun he => hgv (Subtype.ext he.symm))
  have hRemain : Nat.card ((leafNeighbours H g'.val)ᶜ : Set W) =
      Nat.card ((leafNeighbours G g.val)ᶜ : Set V) :=
    card_off_hub_delete_direct_leaf hLeaf hKeep g'.val rfl
  have hN' : Nat.card W = Nat.card V - 1 := card_delete_vertex leaf
  have hWidth' : 8 * modA k + modA k * modB k + 1 + modA k +
      (3 * modB k + 1) * (Nat.card ((leafNeighbours H g'.val)ᶜ : Set W) : ℤ) ≤
      (Nat.card W : ℤ) := by
    rw [hRemain, hN', Nat.cast_sub (by omega : 1 ≤ Nat.card V), Nat.cast_one]
    exact hWidthExact
  have hRainbow := rainbow_of_bounded_skeleton_routing (isTree_delete_direct_leaf hTree hLeaf)
    g' u' v' (e.symm.injective.ne hgu) (e.symm.injective.ne hgv) (e.symm.injective.ne huv) hCard'
    (hUCard.symm ▸ hCountU) (hVCard.symm ▸ hCountV) (hUCard.symm ▸ hVCard.symm ▸ hUV) hWidth'
  change ∃ label : W → ZMod (Nat.card W), IsRainbowBijection H label at hRainbow
  rw [hN'] at hRainbow
  exact harmonious_of_direct_leaf_rainbow hTree hLeaf hN hRainbow

/-- The bounded-routing lemma for any sequence with a uniformly bounded
skeleton, sublinear number of vertices off the final hub leaves, and two
ordered, growing auxiliary leaf quotas. -/
theorem eventually_both_of_bounded_skeleton_routing {ι : Type*} {f : Filter ι}
    (n k : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i)))
    (g u v : ∀ i, skeletonVertices (G i))
    (hTree : ∀ᶠ i in f, (G i).IsTree)
    (hDistinct : ∀ᶠ i in f, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i)
    (hCard : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) = k i + 3)
    {kMax : ℕ} (hBound : ∀ᶠ i in f, k i ≤ kMax)
    (hSize : Tendsto n f atTop)
    (hDeficit : Tendsto (fun i => (Nat.card ((leafNeighbours (G i) (g i).val)ᶜ :
      Set (Fin (n i))) : ℝ) / (n i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto (fun i => (leafNeighbours (G i) (u i).val).ncard) f atTop)
    (hUV : ∀ᶠ i in f, (leafNeighbours (G i) (u i).val).ncard ≤
      (leafNeighbours (G i) (v i).val).ncard) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  have hCutoffs := eventually_routing_cutoffs hBound hSize hDeficit hQuota
  filter_upwards [hTree, hDistinct, hCard, hUV, hCutoffs] with i hiTree hiDist hiCard hiUV hiCut
  obtain ⟨hgu, hgv, huv⟩ := hiDist
  obtain ⟨hWidth, hMin⟩ := hiCut
  have hU : leafBudget (k i) ≤ (leafNeighbours (G i) (u i).val).ncard := by omega
  have hWidth' : routingWidth (k i) (Nat.card ((leafNeighbours (G i) (g i).val)ᶜ : Set (Fin (n i)))) ≤
      (Nat.card (Fin (n i)) : ℤ) - 1 := by simpa only [Nat.card_fin] using hWidth
  have hBoth := both_of_bounded_skeleton_routing hiTree (g i) (u i) (v i)
    hgu hgv huv hiCard hU (hMin.trans hiUV) hiUV hWidth'
  rw [Nat.card_fin] at hBoth
  exact hBoth

/-- The bounded-routing lemma in the manuscript's variables. The deficit
`h` satisfies `n = q(g) + 1 + h`, and the smaller auxiliary leaf quota tends
to infinity. -/
theorem eventually_both_of_bounded_routing {ι : Type*} {f : Filter ι}
    (n h : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (g u v : ∀ i, Fin (n i))
    (hTree : ∀ᶠ i in f, (G i).IsTree)
    (hDistinct : ∀ᶠ i in f, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i)
    {skeletonMax : ℕ} (hBound : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) ≤ skeletonMax)
    (hCount : ∀ᶠ i in f, n i = (leafNeighbours (G i) (g i)).ncard + 1 + h i)
    (hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) f (𝓝 0))
    (hQuota : Tendsto (fun i => (leafNeighbours (G i) (u i)).ncard) f atTop)
    (hUV : ∀ᶠ i in f, (leafNeighbours (G i) (u i)).ncard ≤ (leafNeighbours (G i) (v i)).ncard) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  let k (i : ι) := Nat.card (skeletonVertices (G i)) - 3
  let deficit (i : ι) := Nat.card ((leafNeighbours (G i) (g i))ᶜ : Set (Fin (n i)))
  have hSize : Tendsto n f atTop := by
    apply tendsto_atTop_mono _ hQuota
    intro i
    simpa only [Set.ncard_univ, Nat.card_fin] using
      Set.ncard_le_ncard (Set.subset_univ (leafNeighbours (G i) (u i)))
  have hCast : Tendsto (fun i => (n i : ℝ)) f atTop :=
    tendsto_natCast_atTop_atTop.comp hSize
  have hDeficit : Tendsto (fun i => (deficit i : ℝ) / (n i : ℝ)) f (𝓝 0) := by
    have hInv : Tendsto (fun i => (n i : ℝ)⁻¹) f (𝓝 0) := tendsto_inv_atTop_zero.comp hCast
    have hSum : Tendsto (fun i => (h i : ℝ) / (n i : ℝ) + (n i : ℝ)⁻¹) f (𝓝 0) := by
      simpa only [zero_add] using hSmall.add hInv
    apply hSum.congr'
    filter_upwards [hCount] with i hi
    have hCompl := Set.ncard_compl_add_ncard (leafNeighbours (G i) (g i))
    change deficit i + _ = Nat.card (Fin (n i)) at hCompl
    rw [Nat.card_fin] at hCompl
    have hDef : deficit i = h i + 1 := by omega
    rw [hDef, Nat.cast_add, Nat.cast_one, add_div, one_div]
  have hOrdinary : ∀ᶠ i in f, k i ≤ skeletonMax := hBound.mono (fun _ hi => (Nat.sub_le _ _).trans hi)
  have hCutoffs := eventually_routing_cutoffs hOrdinary hSize hDeficit hQuota
  filter_upwards [hTree, hDistinct, hUV, hCutoffs] with i hiTree hiDistinct hiUV hiCut
  obtain ⟨hgu, hgv, huv⟩ := hiDistinct
  obtain ⟨hWidth, hMin⟩ := hiCut
  have hWidth' : routingWidth (k i) (deficit i) ≤ (Nat.card (Fin (n i)) : ℤ) - 1 := by
    simpa only [Nat.card_fin] using hWidth
  have hGCount : 3 ≤ (leafNeighbours (G i) (g i)).ncard := hub_count_of_routing_width hWidth'
  have hK : 1 ≤ leafBudget (k i) := by
    have := routingCap_nonneg (k i)
    unfold leafBudget
    omega
  have hUCount : 2 ≤ (leafNeighbours (G i) (u i)).ncard := by omega
  have hGCore : g i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; omega)
  have hUCore : u i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; exact hUCount)
  have hVCore : v i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
    rw [directLeavesFinset_card]; exact hUCount.trans hiUV)
  have hCard : Nat.card (skeletonVertices (G i)) = k i + 3 := by
    have hThree : ({g i, u i, v i} : Set (Fin (n i))).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨g i, u i, v i, hgu, hgv, huv, rfl⟩
    have hSubset : ({g i, u i, v i} : Set (Fin (n i))) ⊆ skeletonVertices (G i) := by
      intro w hw
      rcases (show w = g i ∨ w = u i ∨ w = v i from hw) with rfl | rfl | rfl
      · exact hGCore
      · exact hUCore
      · exact hVCore
    have hLower := Set.ncard_le_ncard hSubset
    change Nat.card ({g i, u i, v i} : Set (Fin (n i))) ≤ Nat.card (skeletonVertices (G i)) at hLower
    change Nat.card ({g i, u i, v i} : Set (Fin (n i))) = 3 at hThree
    unfold k
    omega
  have hUCutoff : leafBudget (k i) ≤ (leafNeighbours (G i) (u i)).ncard := by omega
  have hBoth := both_of_bounded_skeleton_routing hiTree ⟨g i, hGCore⟩ ⟨u i, hUCore⟩ ⟨v i, hVCore⟩
    (fun he => hgu (congrArg Subtype.val he)) (fun he => hgv (congrArg Subtype.val he))
    (fun he => huv (congrArg Subtype.val he)) hCard hUCutoff (hMin.trans hiUV) hiUV hWidth'
  rw [Nat.card_fin] at hBoth
  exact hBoth

end Lax902677Proofs

end

/-! ## Bounded One Counts -/

section

/-! A finite bound on the vertices outside the two reserved leaf sets. -/

namespace Lax902677Proofs

variable {V : Type*} [Finite V] {G : SimpleGraph V} {g b : V} {M : ℕ}

theorem card_twoHubCore_le_skeleton_mul (hConnected : G.Connected)
    (hg : g ∈ skeletonVertices G)
    (hBound : ∀ w ∈ skeletonVertices G, w ≠ g → w ≠ b → (leafNeighbours G w).ncard ≤ M) :
    Nat.card (twoHubCore G g b) ≤ Nat.card (skeletonVertices G) * (M + 1) := by
  classical
  let spine := (skeletonVertices G).toFinite.toFinset
  let core := (twoHubCore G g b).toFinite.toFinset
  let cluster w := insert w (if w = g ∨ w = b then ∅ else directLeavesFinset G w)
  have hSpineMem (w : V) : w ∈ spine ↔ w ∈ skeletonVertices G :=
    Set.Finite.mem_toFinset _
  have hCover : core ⊆ spine.biUnion cluster := by
    intro v hv
    have hvCore : v ∈ twoHubCore G g b := (Set.Finite.mem_toFinset _).mp hv
    apply Finset.mem_biUnion.mpr
    by_cases hvSpine : v ∈ skeletonVertices G
    · exact ⟨v, (hSpineMem v).mpr hvSpine, Finset.mem_insert_self _ _⟩
    obtain ⟨w, hw, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hConnected hg hvSpine
    have hwg : w ≠ g := by
      rintro rfl
      exact hvCore (Or.inl hLeaf)
    have hwb : w ≠ b := by
      rintro rfl
      exact hvCore (Or.inr hLeaf)
    refine ⟨w, (hSpineMem w).mpr hw, Finset.mem_insert_of_mem ?_⟩
    simpa [hwg, hwb] using mem_directLeavesFinset.mpr hLeaf
  have hCluster (w : V) (hw : w ∈ spine) : (cluster w).card ≤ M + 1 := by
    have hwSpine : w ∈ skeletonVertices G := (hSpineMem w).mp hw
    dsimp only [cluster]
    by_cases hwHub : w = g ∨ w = b
    · simp [hwHub]
    · rw [if_neg hwHub]
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      rw [directLeavesFinset_card]
      exact hBound w hwSpine (fun h => hwHub (Or.inl h)) (fun h => hwHub (Or.inr h))
  change (twoHubCore G g b).ncard ≤ (skeletonVertices G).ncard * (M + 1)
  rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  change core.card ≤ spine.card * (M + 1)
  calc
    _ ≤ (spine.biUnion cluster).card := Finset.card_le_card hCover
    _ ≤ ∑ w ∈ spine, (cluster w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ spine, (M + 1) := Finset.sum_le_sum hCluster
    _ = _ := by simp

end Lax902677Proofs

end

/-! ## Bounded One -/

section

/-! The bounded one-hub corollary, obtained by comparing the two largest
leaf quotas outside the hub along a filter of failures. -/

open Filter Set
open scoped Topology

namespace Lax902677Proofs

private theorem exists_top_two_outside {V : Type*} [Fintype V] (g : V) (q : V → ℕ)
    (hSize : 3 ≤ Fintype.card V) :
    ∃ uv : V × V, g ≠ uv.1 ∧ g ≠ uv.2 ∧ uv.1 ≠ uv.2 ∧ q uv.1 ≤ q uv.2 ∧
      ∀ w, w ≠ g → w ≠ uv.2 → q w ≤ q uv.1 := by
  classical
  let available := (Finset.univ : Finset V).erase g
  have hA : 2 ≤ available.card := by
    have he : available.card + 1 = Fintype.card V := by
      simpa only [available, Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ g)
    omega
  obtain ⟨v, hv, hvMax⟩ := available.exists_max_image q (Finset.card_pos.mp (by omega))
  let other := available.erase v
  have hO : 0 < other.card := by
    have he : other.card + 1 = available.card := Finset.card_erase_add_one hv
    omega
  obtain ⟨u, hu, huMax⟩ := other.exists_max_image q (Finset.card_pos.mp hO)
  obtain ⟨huv, huAvail⟩ := Finset.mem_erase.mp hu
  have hug : u ≠ g := (Finset.mem_erase.mp huAvail).1
  have hvg : v ≠ g := (Finset.mem_erase.mp hv).1
  refine ⟨(u, v), hug.symm, hvg.symm, huv, hvMax _ huAvail, ?_⟩
  intro w hwg hwv
  exact huMax w (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwg, Finset.mem_univ _⟩⟩)

private noncomputable def topTwoOutside {V : Type*} [Fintype V] (g : V) (q : V → ℕ) : V × V :=
  if h : 3 ≤ Fintype.card V then (exists_top_two_outside g q h).choose else (g, g)

private theorem topTwoOutside_spec {V : Type*} [Fintype V] (g : V) (q : V → ℕ)
    (hSize : 3 ≤ Fintype.card V) :
    let uv := topTwoOutside g q
    g ≠ uv.1 ∧ g ≠ uv.2 ∧ uv.1 ≠ uv.2 ∧ q uv.1 ≤ q uv.2 ∧
      ∀ w, w ≠ g → w ≠ uv.2 → q w ≤ q uv.1 := by
  simpa only [topTwoOutside, dif_pos hSize] using (exists_top_two_outside g q hSize).choose_spec

private theorem hub_quota_atTop {ι : Type*} {f : Filter ι} {n h q : ι → ℕ}
    (hSize : Tendsto n f atTop) (hCount : ∀ᶠ i in f, n i = q i + 1 + h i)
    (hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) f (𝓝 0)) : Tendsto q f atTop := by
  refine tendsto_atTop.2 (fun m => ?_)
  have hNear : ∀ᶠ i in f, (h i : ℝ) / (n i : ℝ) < 1 / 2 :=
    hSmall.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hSize.eventually_ge_atTop (2 * m + 2), hCount, hNear] with i hiLarge hiCount hiSmall
  have hPos : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
  have hLarge : (2 : ℝ) * m + 2 ≤ n i := by exact_mod_cast hiLarge
  have hSplit : (n i : ℝ) = q i + 1 + h i := by exact_mod_cast hiCount
  have hHalf := (div_lt_iff₀ hPos).mp hiSmall
  exact_mod_cast (show (m : ℝ) ≤ q i by linarith)

/-- A bounded skeleton and a growing, sublinear number of vertices off one
hub's direct leaves eventually give both labellings. -/
theorem eventually_both_of_bounded_one_hub {ι : Type*} {f : Filter ι}
    (n h : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (g : ∀ i, Fin (n i))
    (hTree : ∀ᶠ i in f, (G i).IsTree)
    {K : ℕ} (hBound : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) ≤ K)
    (hCount : ∀ᶠ i in f, n i = (leafNeighbours (G i) (g i)).ncard + 1 + h i)
    (hLarge : Tendsto h f atTop)
    (hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) f (𝓝 0)) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  classical
  let q (i : ι) (w : Fin (n i)) := (leafNeighbours (G i) w).ncard
  let both (i : ι) : Prop := (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
    (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label)
  show ∀ᶠ i in f, both i
  have hSize : Tendsto n f atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [hLarge.eventually_ge_atTop m, hCount] with i hiLarge hiCount
    omega
  have hGQuota : Tendsto (fun i => q i (g i)) f atTop := hub_quota_atTop hSize hCount hSmall
  let uv (i : ι) := topTwoOutside (g i) (q i)
  let u (i : ι) := (uv i).1
  let v (i : ι) := (uv i).2
  have hSelected : ∀ᶠ i in f, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i ∧ q i (u i) ≤ q i (v i) ∧
      ∀ w, w ≠ g i → w ≠ v i → q i w ≤ q i (u i) := by
    filter_upwards [hSize.eventually_ge_atTop 3] with i hi
    exact topTwoOutside_spec (g i) (q i) (by simpa only [Fintype.card_fin] using hi)
  by_contra hFailure
  let bad : Filter ι := f ⊓ 𝓟 {i | ¬ both i}
  have hFrequent : ∃ᶠ i in f, ¬ both i := by simpa only [Filter.Frequently, not_not] using hFailure
  let _ : NeBot bad := frequently_iff_neBot.mp hFrequent
  let uf := Ultrafilter.of bad
  have hUBad : (uf : Filter ι) ≤ bad := Ultrafilter.of_le bad
  have hUf : (uf : Filter ι) ≤ f := hUBad.trans inf_le_left
  have hFails : ∀ᶠ i in (uf : Filter ι), ¬ both i :=
    Filter.Eventually.filter_mono (hUBad.trans inf_le_right) (mem_principal_self {i | ¬ both i})
  have hQCond : ∀ᶠ i in (uf : Filter ι), q i (u i) ≤ q i (v i) :=
    (hSelected.mono fun _ hi => hi.2.2.2.1).filter_mono hUf
  have hNe : ∀ᶠ i in (uf : Filter ι), g i ≠ v i :=
    (hSelected.mono fun _ hi => hi.2.1).filter_mono hUf
  have hBoth : ∀ᶠ i in (uf : Filter ι), both i := by
    by_cases hBounded : ∃ M : ℕ, ∀ᶠ i in (uf : Filter ι), q i (u i) ≤ M
    · obtain ⟨M, hM⟩ := hBounded
      let deficit (i : ι) := Nat.card (twoHubCore (G i) (g i) (v i))
      have hCoreBound : ∀ᶠ i in (uf : Filter ι), deficit i ≤ K * (M + 1) := by
        have hGCount := (hGQuota.mono_left hUf).eventually_ge_atTop 2
        filter_upwards [hGCount, hSelected.filter_mono hUf, hM, hTree.filter_mono hUf,
          hBound.filter_mono hUf] with i hiG hiSel hiM hiTree hiBound
        have hg : g i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
          rw [directLeavesFinset_card]
          exact hiG)
        have hCore := card_twoHubCore_le_skeleton_mul hiTree.connected hg
          (fun w _ hwg hwv => (hiSel.2.2.2.2 w hwg hwv).trans hiM)
        exact hCore.trans (Nat.mul_le_mul_right _ hiBound)
      have hCountTwo : ∀ᶠ i in (uf : Filter ι), deficit i + q i (g i) + q i (v i) = n i := by
        filter_upwards [hNe] with i hi
        simpa only [Nat.card_fin] using card_twoHubCore (G := G i) hi
      have hVQuota : Tendsto (fun i => q i (v i)) (uf : Filter ι) atTop := by
        refine tendsto_atTop.2 fun L => ?_
        filter_upwards [(hLarge.mono_left hUf).eventually_ge_atTop (L + K * (M + 1)),
          hCount.filter_mono hUf, hCountTwo, hCoreBound] with i hiLarge hiCount hiCountTwo hiCore
        change n i = q i (g i) + 1 + h i at hiCount
        omega
      let minQuota (i : ι) := min (q i (g i)) (q i (v i))
      have hMin : Tendsto minQuota (uf : Filter ι) atTop := by
        refine tendsto_atTop.2 fun L => ?_
        filter_upwards [(hGQuota.mono_left hUf).eventually_ge_atTop L, hVQuota.eventually_ge_atTop L]
          with i hiG hiV
        exact Nat.le_min.mpr ⟨hiG, hiV⟩
      have hRatio : Tendsto (fun i => (deficit i : ℝ) / (minQuota i : ℝ)) (uf : Filter ι) (𝓝 0) := by
        apply tendsto_bdd_div_atTop_nhds_zero (B := ((K * (M + 1) : ℕ) : ℝ)) (b := 0)
        · exact Eventually.of_forall fun i => Nat.cast_nonneg (deficit i)
        · exact hCoreBound.mono fun i hi => by exact_mod_cast hi
        · exact tendsto_natCast_atTop_atTop.comp hMin
      exact eventually_both_of_bounded_two_hubs n deficit G g v (hTree.filter_mono hUf) hNe
        (hBound.filter_mono hUf) (hSize.mono_left hUf) (hMin.eventually_ge_atTop 1) hCountTwo hRatio
    · have hUQuota : Tendsto (fun i => q i (u i)) (uf : Filter ι) atTop := by
        refine tendsto_atTop.2 fun L => ?_
        rcases uf.em (fun i => q i (u i) ≤ L) with hLe | hGt
        · exact (hBounded ⟨L, hLe⟩).elim
        · exact hGt.mono fun i hi => Nat.le_of_lt (Nat.lt_of_not_ge hi)
      have hDistinct : ∀ᶠ i in (uf : Filter ι), g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i :=
        (hSelected.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩).filter_mono hUf
      exact eventually_both_of_bounded_routing n h G g u v (hTree.filter_mono hUf) hDistinct
        (hBound.filter_mono hUf) (hCount.filter_mono hUf) (hSmall.mono_left hUf) hUQuota hQCond
  obtain ⟨i, hi, hn⟩ := (hBoth.and hFails).exists
  exact hn hi

end Lax902677Proofs

end
