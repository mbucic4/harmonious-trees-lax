import Lax902677Proofs.Core.LayoutBudget
import Lax902677Proofs.Core.OrdinaryCore
import Lax902677Proofs.Core.OrdinaryHeavy
import Lax902677Proofs.Core.OrdinaryProfile
import Lax902677Proofs.Core.ProfileRankSeed
import Lax902677Proofs.Core.ProviderSlots
import Lax902677Proofs.Core.ReservoirPathOwners
import Mathlib.Data.Nat.Sqrt

/-! ## Digit Margin -/

section

/-! The number of used digit values is sublinear in the number of providers.
This is an explicit finite threshold for the compact greedy argument. -/

namespace Lax902677Proofs.Compact

def ceilSquareRoot (n : ℕ) : ℕ := if n = 0 then 0 else (n - 1).sqrt + 1

theorem ceilSquareRoot_bounds {I : ℕ} (hI : 0 < I) :
    0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ I ∧
      I ≤ ceilSquareRoot I * ceilSquareRoot I ∧ ceilSquareRoot I ≤ I.sqrt + 1 := by
  rw [ceilSquareRoot, if_neg hI.ne']
  have hLt := Nat.lt_succ_sqrt (I - 1)
  change I - 1 < ((I - 1).sqrt + 1) * ((I - 1).sqrt + 1) at hLt
  have hUpper := Nat.sqrt_le_self (I - 1)
  have hMono := Nat.sqrt_le_sqrt (Nat.sub_le I 1)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- For fixed `B`, `k`, and `K`, eventually the exact integer margin in the
provider allocation holds with `Q = KI` and `M = ⌈√I⌉`. -/
theorem eventually_digit_margin (B k K : ℕ) (hB : 0 < B) (hK : 0 < K) :
    ∃ I₀ : ℕ, ∀ I ≥ I₀,
      0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ K * I ∧
      12 + 12 * k + 2 * (2 * (K * I) / ceilSquareRoot I + 1 + ceilSquareRoot I) +
        4 * batchCapacity B ≤ I / B := by
  let constant := 14 + 12 * k + 4 * batchCapacity B
  let slope := 2 * (2 * K + 1)
  let cut := max 1 (B * (constant + 2 * slope))
  refine ⟨cut * cut, fun I hI => ?_⟩
  let height := I.sqrt
  let M := ceilSquareRoot I
  have hCut : cut ≤ height := Nat.le_sqrt.mpr hI
  have hHeight : 1 ≤ height := (le_max_left _ _).trans hCut
  have hConst : B * (constant + 2 * slope) ≤ height := (le_max_right _ _).trans hCut
  have hHP : 0 < I := Nat.sqrt_pos.mp hHeight
  obtain ⟨hM, hMI, hSq, hMH⟩ := ceilSquareRoot_bounds hHP
  have hMQ : M ≤ K * I := hMI.trans (by simpa using Nat.mul_le_mul_right I hK)
  have hDiv : 2 * (K * I) / M ≤ (2 * K) * M := by
    apply Nat.div_le_of_le_mul
    calc
      _ = (2 * K) * I := by ring
      _ ≤ (2 * K) * (M * M) := Nat.mul_le_mul_left _ hSq
      _ = _ := by ring
  have hLinear : constant + slope * M ≤ (constant + 2 * slope) * height := calc
    _ ≤ constant + slope * (height + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hMH) _
    _ = constant + slope * height + slope := by ring
    _ ≤ constant * height + slope * height + slope * height := by
      have hc : constant ≤ constant * height := by simpa using Nat.mul_le_mul_left constant hHeight
      have hs : slope ≤ slope * height := by simpa using Nat.mul_le_mul_left slope hHeight
      exact Nat.add_le_add (Nat.add_le_add hc le_rfl) hs
    _ = _ := by ring
  refine ⟨hM, hMQ, ?_⟩
  apply (Nat.le_div_iff_mul_le hB).mpr
  have hBound : 12 + 12 * k + 2 * (2 * (K * I) / M + 1 + M) + 4 * batchCapacity B ≤ constant + slope * M := calc
    _ ≤ 12 + 12 * k + 2 * ((2 * K) * M + 1 + M) + 4 * batchCapacity B := by omega
    _ = _ := by unfold constant slope; ring
  calc
    _ ≤ (constant + slope * M) * B := Nat.mul_le_mul_right _ hBound
    _ ≤ ((constant + 2 * slope) * height) * B := Nat.mul_le_mul_right _ hLinear
    _ = (B * (constant + 2 * slope)) * height := by ring
    _ ≤ height * height := Nat.mul_le_mul_right _ hConst
    _ ≤ I := Nat.sqrt_le I

end Lax902677Proofs.Compact

end

/-! ## Reservoir Scales -/

section

/-! One fixed linear scale supplies the ordinary-label bound, the affine
avoidance interval, and the digit-pair allocation for all large cores. -/

namespace Lax902677Proofs.Compact

theorem provider_candidate_count {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) {I candidates : ℕ}
    (hCandidates : α * (I : ℝ) ≤ (candidates : ℝ)) :
    let B := ⌈100 / α⌉₊
    100 ≤ B ∧ 100 * (I / B) ≤ candidates := by
  let B : ℕ := ⌈100 / α⌉₊
  have hCeil : 100 / α ≤ (B : ℝ) := Nat.le_ceil _
  have h100 : 100 ≤ (100 : ℝ) / α := (le_div_iff₀ hα).mpr (by nlinarith)
  have hB : (100 : ℝ) ≤ (B : ℝ) := h100.trans hCeil
  refine ⟨by exact_mod_cast hB, ?_⟩
  have hProduct : (100 : ℝ) ≤ α * (B : ℝ) := by
    have h := (div_le_iff₀ hα).mp hCeil
    simpa only [mul_comm] using h
  have hDiv : ((I / B : ℕ) : ℝ) * (B : ℝ) ≤ (I : ℝ) := by exact_mod_cast Nat.div_mul_le_self I B
  have hBound : (100 : ℝ) * ((I / B : ℕ) : ℝ) ≤ (candidates : ℝ) := calc
    _ ≤ (α * (B : ℝ)) * ((I / B : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hProduct (by positivity)
    _ = α * (((I / B : ℕ) : ℝ) * (B : ℝ)) := by ring
    _ ≤ α * (I : ℝ) := mul_le_mul_of_nonneg_left hDiv hα.le
    _ ≤ _ := hCandidates
  exact_mod_cast hBound

theorem eventually_reservoir_scales (B k hubCap : ℕ) (hB : 100 ≤ B) :
    ∃ K I₀ : ℕ, 0 < K ∧ 2 * (16 * B + 24) * 27 ≤ K ∧
      ∀ I ≥ I₀,
        4 + 2 * k ≤ I / B ∧ k ≤ I ∧ 3 * B + 70 ≤ I ∧
        10 * hubCap ≤ K * I ∧ 10 * (ordinaryMagnitudeBound k 0 * I) ≤ K * I ∧
        0 < ceilSquareRoot I ∧ ceilSquareRoot I ≤ K * I ∧
        12 + 12 * k + 2 * (2 * (K * I) / ceilSquareRoot I + 1 + ceilSquareRoot I) +
          4 * batchCapacity B ≤ I / B := by
  let K := max 1 (max (10 * ordinaryMagnitudeBound k 0) (2 * (16 * B + 24) * 27))
  have hK : 0 < K := (by decide : 0 < 1).trans_le (le_max_left _ _)
  obtain ⟨N, hDigit⟩ := eventually_digit_margin B k K (by omega) hK
  let I₀ := max (max N (B * (4 + 2 * k))) (max k (max (3 * B + 70) (10 * hubCap)))
  refine ⟨K, I₀, hK, (le_max_right _ _).trans (le_max_right _ _), fun I hI => ?_⟩
  have hN : N ≤ I := (le_max_left _ _).trans ((le_max_left _ _).trans hI)
  have hMass : B * (4 + 2 * k) ≤ I := (le_max_right _ _).trans ((le_max_left _ _).trans hI)
  have hk : k ≤ I := (le_max_left _ _).trans ((le_max_right _ _).trans hI)
  have hBlarge : 3 * B + 70 ≤ I := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hI))
  have hHub : 10 * hubCap ≤ I := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hI))
  have hHub' : 10 * hubCap ≤ K * I := hHub.trans (by simpa using Nat.mul_le_mul_right I hK)
  have hLabel : 10 * (ordinaryMagnitudeBound k 0 * I) ≤ K * I := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right I ((le_max_left _ _).trans (le_max_right _ _))
  have hBpos : 0 < B := by omega
  have hProvider : 4 + 2 * k ≤ I / B := (Nat.le_div_iff_mul_le hBpos).mpr (by simpa [Nat.mul_comm] using hMass)
  exact ⟨hProvider, hk, hBlarge, hHub', hLabel, hDigit I hN⟩

end Lax902677Proofs.Compact

end

/-! ## Reservoir Profile -/

section

/-! Use the same heavy-parent threshold in the ordinary and reservoir
branches of the compact manuscript. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter

attribute [local irreducible] ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def reservoirDensity : ℝ := 1 / ((2 * ordinaryDenominator : ℕ) : ℝ)

noncomputable def reservoirBlockSize : ℕ := ⌈100 / reservoirDensity⌉₊

theorem frequently_reservoir_candidates (h : ¬profile.SmallHeavy) :
    let B := reservoirBlockSize
    100 ≤ B ∧ ∃ᶠ i in atTop,
      100 * ((profile.nonhubParents i).card / B) ≤ (profile.heavy i (4 * B - 1)).card ∧
      ∀ v ∈ profile.heavy i (4 * B - 1), 4 * B ≤ leafNeighbourCount (G i) v := by
  intro B
  have hDen : (2 : ℝ) ≤ ((2 * ordinaryDenominator : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 ordinaryDenominator_pos
  have hDenPos : 0 < ((2 * ordinaryDenominator : ℕ) : ℝ) := by linarith
  have hPos : 0 < reservoirDensity := by unfold reservoirDensity; exact div_pos (by norm_num) hDenPos
  have hLe : reservoirDensity ≤ 1 := by
    unfold reservoirDensity
    exact (div_le_iff₀ hDenPos).mpr (by simpa only [one_mul] using (show (1 : ℝ) ≤ ((2 * ordinaryDenominator : ℕ) : ℝ) by linarith))
  have hB : 100 ≤ B := (provider_candidate_count (I := 0) (candidates := 0) hPos hLe (by simp)).1
  refine ⟨hB, (profile.not_smallHeavy_frequent_density h (4 * B - 1)).mono ?_⟩
  intro i hi
  refine ⟨(provider_candidate_count hPos hLe hi).2, ?_⟩
  intro v hv
  have hHeavy := (Finset.mem_filter.mp hv).2
  omega

noncomputable def reservoirCoreCandidates (i : ℕ) : Finset (skeletonVertices (G i)) := by
  classical
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  exact Finset.univ.filter (fun v => v.val ∈ profile.heavy i (4 * reservoirBlockSize - 1))

theorem mem_reservoirCoreCandidates (i : ℕ) (v : skeletonVertices (G i)) :
    v ∈ profile.reservoirCoreCandidates i ↔ v.val ∈ profile.heavy i (4 * reservoirBlockSize - 1) := by
  classical
  simp [reservoirCoreCandidates]

noncomputable def reservoirCoreLeaves (_profile : HubProfile n G) (i : ℕ) (v : skeletonVertices (G i)) : Finset (Fin (n i)) := by
  classical
  exact Finset.univ.filter (fun w => IsLeafAt (G i) w v.val)

theorem reservoirCoreLeaves_card (i : ℕ) (v : skeletonVertices (G i)) :
    (profile.reservoirCoreLeaves i v).card = leafNeighbourCount (G i) v.val := by
  have hSet : (profile.reservoirCoreLeaves i v : Set (Fin (n i))) = leafNeighbours (G i) v.val := by
    ext w
    simp [reservoirCoreLeaves, leafNeighbours]
  rw [← Set.ncard_coe_finset, hSet]

theorem reservoirCoreCandidates_card (i : ℕ) :
    (profile.reservoirCoreCandidates i).card = (profile.heavy i (4 * reservoirBlockSize - 1)).card := by
  classical
  let candidates := profile.heavy i (4 * reservoirBlockSize - 1)
  have hCore (v : candidates) : v.val ∈ skeletonVertices (G i) := by
    have h := (Finset.mem_sdiff.mp (Finset.mem_filter.mp v.property).1).1
    exact (Finset.mem_filter.mp h).2
  let e : (profile.reservoirCoreCandidates i) ≃ candidates :=
    { toFun := fun v => ⟨v.val.val, (profile.mem_reservoirCoreCandidates i v.val).mp v.property⟩
      invFun := fun v => ⟨⟨v.val, hCore v⟩, (profile.mem_reservoirCoreCandidates i _).mpr v.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  exact Finset.card_eq_of_equiv e

theorem frequently_reservoir_core_candidates (h : ¬profile.SmallHeavy) :
    100 ≤ reservoirBlockSize ∧ ∃ᶠ i in atTop,
      100 * ((profile.nonhubParents i).card / reservoirBlockSize) ≤ (profile.reservoirCoreCandidates i).card ∧
        ∀ v ∈ profile.reservoirCoreCandidates i, 4 * reservoirBlockSize ≤ (profile.reservoirCoreLeaves i v).card := by
  have hFreq := profile.frequently_reservoir_candidates h
  refine ⟨hFreq.1, hFreq.2.mono fun i hi => ⟨by rw [profile.reservoirCoreCandidates_card]; exact hi.1, ?_⟩⟩
  intro v hv
  have hMany := hi.2 v.val ((profile.mem_reservoirCoreCandidates i v).mp hv)
  rwa [profile.reservoirCoreLeaves_card]

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Reservoir Geometry -/

section

/-! The profile's chosen hubs, heavy parents, and direct leaves on the
induced skeleton used in the reservoir construction. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

def reservoirHubEmbedding (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Fin profile.count ↪ skeletonVertices (G i) :=
  ⟨fun j => ⟨profile.hubs i j, hCore j⟩,
    fun _ _ h => (profile.hubs i).injective (congrArg Subtype.val h)⟩

noncomputable def reservoirCoreHubs (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Finset (skeletonVertices (G i)) :=
  Finset.univ.map (profile.reservoirHubEmbedding i hCore)

theorem mem_reservoirCoreHubs (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    (v : skeletonVertices (G i)) : v ∈ profile.reservoirCoreHubs i hCore ↔ v.val ∈ profile.hubVertices i := by
  simp only [reservoirCoreHubs, hubVertices, Finset.mem_map, Finset.mem_univ, true_and]
  exact exists_congr (fun j => ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩)

@[simp] theorem reservoirCoreHubs_card (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    (profile.reservoirCoreHubs i hCore).card = profile.count := by
  simp [reservoirCoreHubs]

theorem reservoirCoreCandidates_disjoint (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Disjoint (profile.reservoirCoreHubs i hCore) (profile.reservoirCoreCandidates i) := by
  refine Finset.disjoint_left.mpr fun v hv hc => ?_
  have h := (profile.mem_reservoirCoreCandidates i v).mp hc
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ((profile.mem_reservoirCoreHubs i hCore v).mp hv)

theorem nonhubParents_card_eq (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    (profile.nonhubParents i).card + profile.count = Nat.card (skeletonVertices (G i)) := by
  classical
  have hs : profile.hubVertices i ⊆ profile.coreVertices i := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    simpa [coreVertices] using hCore j
  rw [← profile.hubVertices_card i, ← profile.coreVertices_card i]
  exact Finset.card_sdiff_add_card_eq_card hs

theorem reservoir_nonhub_core_card (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    Nat.card {v : skeletonVertices (G i) // v ∉ profile.reservoirCoreHubs i hCore} =
      (profile.nonhubParents i).card := by
  classical
  let into (v : {v : skeletonVertices (G i) // v ∉ profile.reservoirCoreHubs i hCore}) :
      profile.nonhubParents i :=
    ⟨v.val.val, Finset.mem_sdiff.mpr
      ⟨by simpa [coreVertices] using v.val.property,
        fun hv => v.property ((profile.mem_reservoirCoreHubs i hCore v.val).mpr hv)⟩⟩
  let out (v : profile.nonhubParents i) :
      {v : skeletonVertices (G i) // v ∉ profile.reservoirCoreHubs i hCore} :=
    ⟨⟨v.val, by simpa [coreVertices] using (Finset.mem_sdiff.mp v.property).1⟩,
      fun hv => (Finset.mem_sdiff.mp v.property).2 ((profile.mem_reservoirCoreHubs i hCore _).mp hv)⟩
  let e := Equiv.mk into out (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext rfl)
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

theorem eventually_reservoir_nonhub_size (hn : Tendsto n atTop atTop)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop) (minimum : ℕ) :
    ∀ᶠ i in atTop, (∀ j, profile.hubs i j ∈ skeletonVertices (G i)) ∧ minimum ≤ (profile.nonhubParents i).card := by
  filter_upwards [profile.eventually_hubs_in_skeleton hn,
    hGrowing.eventually_ge_atTop (minimum + profile.count)] with i hCore hSize
  exact ⟨hCore, by have h := profile.nonhubParents_card_eq i hCore; omega⟩

theorem reservoirCoreLeaves_eq (i : ℕ) (v : skeletonVertices (G i)) :
    profile.reservoirCoreLeaves i v = directLeavesFinset (G i) v.val := by
  classical
  ext w
  simp [reservoirCoreLeaves]

theorem exists_reservoir_leaf_owner (i : ℕ) (root : skeletonVertices (G i)) :
    ∃ owner : Fin (n i) → skeletonVertices (G i),
      ∀ v w, w ∈ profile.reservoirCoreLeaves i v → owner w = v := by
  classical
  let owner (w : Fin (n i)) := if h : ∃ v : skeletonVertices (G i), IsLeafAt (G i) w v.val then h.choose else root
  refine ⟨owner, fun v w hw => ?_⟩
  rw [reservoirCoreLeaves_eq, mem_directLeavesFinset] at hw
  have h : ∃ v : skeletonVertices (G i), IsLeafAt (G i) w v.val := ⟨v, hw⟩
  simp only [owner, dif_pos h]
  exact Subtype.ext (hw.2 _ h.choose_spec.1)

theorem reservoir_offHub_set (i : ℕ) (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i)) :
    (profile.offHubVertices i : Set (Fin (n i))) =
      {w | ∃ v ∈ profile.reservoirCoreHubs i hCore, w ∈ profile.reservoirCoreLeaves i v}ᶜ := by
  classical
  ext w
  change w ∈ profile.offHubVertices i ↔ ¬ ∃ v ∈ profile.reservoirCoreHubs i hCore, w ∈ profile.reservoirCoreLeaves i v
  simp only [offHubVertices, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion]
  apply not_congr
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨profile.reservoirHubEmbedding i hCore j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    rwa [reservoirCoreLeaves_eq]
  · rintro ⟨v, hv, hw⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact ⟨j, by rw [profile.reservoirCoreLeaves_eq] at hw; exact hw⟩

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Reservoir Model -/

section

/-! Instantiate the ranked core, child matches, digit allocation and
prepared returns at the reservoir's eventual choice of scales. -/

namespace Lax902677Proofs.Compact

open RankedAffine GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}

structure PreparedReservoirModel (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (available : V → Finset Leaf)
    (I B Q M : ℕ) (guard : ℤ) where
  rank : {v : V // v ∉ hubs} ≃ Rank I
  antitone : Antitone (rankedCoreWeights O available rank)
  core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank
  seed : core.RequestSeed available
  layout : RequestLayout core seed M
  paths : PreparedPaths core seed layout guard (-50 * Q)
  shiftsAllowed : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d

theorem exists_prepared_reservoir_model (O : RootedOrientation G g) (hTree : G.IsTree)
    (hubs candidates : Finset V) (hubLabel : V → ℤ) (available : V → Finset Leaf)
    (hg : g ∈ hubs) (hZero : hubLabel g = 0)
    (hHubInj : Set.InjOn (keyValue hubLabel) (keys hubs (rankedEdges G g hubs) : Set (V ⊕ G.edgeSet)))
    {I B Q M : ℕ} (hI : Fintype.card {v : V // v ∉ hubs} = I)
    (hCoreCard : Fintype.card V ≤ I + hubs.card) (hB : 100 ≤ B) (hLarge : 4 + 2 * hubs.card ≤ I / B)
    (hCandidateCount : 100 * (I / B) ≤ candidates.card) (hCandidateDisjoint : Disjoint hubs candidates)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card)
    (hQ : 0 < Q) (hHubSmall : ∀ v ∈ hubs, |10 * hubLabel v| ≤ Q)
    (hScale : 10 * (ordinaryMagnitudeBound hubs.card 0 * I) ≤ Q) (hM : 0 < M) (hMQ : M ≤ Q)
    (hMargin : 12 + 12 * hubs.card + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B)
    {guard : ℤ} (hGuard : 0 < guard) (hHubGuard : ∀ v ∈ hubs, v ≠ g → -guard < hubLabel v) :
    Nonempty (PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard) := by
  let weight (v : V) := (children O v).card + (available v).card
  obtain ⟨rank, hSorted⟩ := exists_nonhub_weight_rank hubs weight hI
  have hAnti := rankedCoreWeights_antitone O available rank hSorted
  obtain ⟨core⟩ := exists_reservoir_core_setup O hTree hubs candidates hubLabel hg hZero hHubInj rank hCoreCard
    (by omega) hLarge hCandidateCount hCandidateDisjoint Q (by exact_mod_cast hQ) hHubSmall (by exact_mod_cast hScale)
  obtain ⟨seed⟩ := exists_request_seed core available hLeaves
  obtain ⟨layout⟩ := exists_digit_layout core seed hg hQ hB hM hCoreCard hMargin
  have hFixedGuard (v : V) (hv : v ∈ hubs) (hne : v ≠ g) : -guard < core.fixed.label v := by
    rw [core.hubValues v hv]; exact hHubGuard v hv hne
  obtain ⟨paths⟩ := exists_prepared_paths core seed layout hg hQ hM hMQ hGuard (-50 * Q) hFixedGuard hAnti
  exact ⟨⟨rank, hAnti, core, seed, layout, paths, unmatchedShifts_allowed core seed hg hQ hGuard hFixedGuard hAnti⟩⟩

end Lax902677Proofs.Compact

end

/-! ## Reservoir Profile Model -/

section

/-! Prepare the reservoir on the actual induced skeleton at every index
with sufficiently many heavy parents. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter RankedAffine BoundedSkeletonResidues

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

theorem exists_profile_reservoir_model (i : ℕ) (hTree : (G i).IsTree)
    (hCore : ∀ j, profile.hubs i j ∈ skeletonVertices (G i))
    (root : Fin profile.count) (shift : Fin profile.count → ℤ) (hZero : shift root = 0)
    (hInj : Function.Injective shift)
    (hAvoid : ∀ {a b}, a ≠ root → b ≠ root → a ≠ b → ∀ c, shift a + shift b ≠ shift c)
    (hPair : ∀ {a b c d}, a ≠ root → b ≠ root → c ≠ root → d ≠ root → a ≠ b → c ≠ d →
      shift a + shift b = shift c + shift d → SameEndpoints (a, b) (c, d))
    {B K cap guardCap : ℕ} (hB : 100 ≤ B) (hGuard : 0 < guardCap)
    (hHubBound : ∀ j, |shift j| ≤ (cap : ℤ))
    (hHubGuard : ∀ j, j ≠ root → -(guardCap : ℤ) < shift j)
    (hCandidates : 100 * ((profile.nonhubParents i).card / B) ≤ (profile.reservoirCoreCandidates i).card)
    (hLeaves : ∀ v ∈ profile.reservoirCoreCandidates i, 4 * B ≤ (profile.reservoirCoreLeaves i v).card)
    (hMass : 4 + 2 * profile.count ≤ (profile.nonhubParents i).card / B)
    (hBound : 10 * cap ≤ K * (profile.nonhubParents i).card)
    (hScale : 10 * (ordinaryMagnitudeBound profile.count 0 * (profile.nonhubParents i).card) ≤
      K * (profile.nonhubParents i).card)
    (hK : 0 < K)
    (hM : 0 < ceilSquareRoot (profile.nonhubParents i).card)
    (hMQ : ceilSquareRoot (profile.nonhubParents i).card ≤ K * (profile.nonhubParents i).card)
    (hMargin : let I := (profile.nonhubParents i).card
      let M := ceilSquareRoot I
      12 + 12 * profile.count + 2 * (2 * (K * I) / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
    letI : DecidableRel ((G i).induce (skeletonVertices (G i))).Adj := Classical.decRel _
    let e := profile.reservoirHubEmbedding i hCore
    let hT := skeleton_isTree hTree (hCore root)
    let O := RootedOrientation.ofTree hT (e root)
    let I := (profile.nonhubParents i).card
    Nonempty (PreparedReservoirModel O hT (profile.reservoirCoreHubs i hCore) (profile.reservoirCoreCandidates i)
      (embeddedHubLabel e shift) (profile.reservoirCoreLeaves i) I B (K * I) (ceilSquareRoot I) guardCap) := by
  classical
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  letI : DecidableRel ((G i).induce (skeletonVertices (G i))).Adj := Classical.decRel _
  intro e hT O I
  let H := profile.reservoirCoreHubs i hCore
  have hH : H.card = profile.count := profile.reservoirCoreHubs_card i hCore
  have hRoot : e root ∈ H := Finset.mem_map.mpr ⟨root, Finset.mem_univ _, rfl⟩
  have hI : Fintype.card {v : skeletonVertices (G i) // v ∉ H} = I := by
    rw [← Nat.card_eq_fintype_card]
    exact profile.reservoir_nonhub_core_card i hCore
  have hCoreSize : Fintype.card (skeletonVertices (G i)) ≤ I + H.card := by
    rw [← Nat.card_eq_fintype_card, hH]
    exact le_of_eq (profile.nonhubParents_card_eq i hCore).symm
  have hQ : 0 < K * I := Nat.mul_pos hK (by
    have hDiv := Nat.div_le_self I B
    change 4 + 2 * profile.count ≤ I / B at hMass
    omega)
  have hSmall (v : skeletonVertices (G i)) (hv : v ∈ H) : |10 * embeddedHubLabel e shift v| ≤ (K * I : ℕ) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    rw [embeddedHubLabel_apply, abs_mul, abs_of_nonneg (by decide : 0 ≤ (10 : ℤ))]
    exact (mul_le_mul_of_nonneg_left (hHubBound j) (by decide)).trans (by exact_mod_cast hBound)
  have hGuard' (v : skeletonVertices (G i)) (hv : v ∈ H) (hNe : v ≠ e root) :
      -(guardCap : ℤ) < embeddedHubLabel e shift v := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    rw [embeddedHubLabel_apply]
    exact hHubGuard j (fun h => hNe (congrArg e h))
  exact exists_prepared_reservoir_model O hT H _ _ _ hRoot ((embeddedHubLabel_apply e shift root).trans hZero)
    (embeddedHubKeyValues_injective e shift root hInj hAvoid hPair) hI hCoreSize hB (by simpa only [hH] using hMass)
    hCandidates (profile.reservoirCoreCandidates_disjoint i hCore) hLeaves hQ hSmall
    (by simpa only [hH] using hScale) hM hMQ (by simpa only [hH] using hMargin) (by exact_mod_cast hGuard) hGuard'

end Lax902677Proofs.Compact.HubProfile

end
