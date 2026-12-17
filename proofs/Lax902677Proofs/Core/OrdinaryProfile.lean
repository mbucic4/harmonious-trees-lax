import Lax902677Proofs.BoundedOne
import Lax902677Proofs.Core.BoundedProfile
import Lax902677Proofs.Core.HubProfile
import Lax902677Proofs.Core.OrdinaryHeavy
import Lax902677Proofs.Core.OrdinaryOrientation
import Lax902677Proofs.Core.Reduction

/-! ## Bounded Small Hubs -/

section

/-! The compact hub profile with one or two hubs, using the checked bounded-skeleton cases. -/

namespace Lax902677Proofs.Compact

open Filter Finset
open scoped BigOperators Topology

private theorem eventual_positive_profile_quota {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (p : HubProfile n G) (j : Fin p.count) :
    ∀ᶠ i in atTop, 1 ≤ leafNeighbourCount (G i) (p.hubs i j) := by
  filter_upwards [(p.quota_limit j).eventually (Ioi_mem_nhds (p.positive_limit j))] with i hi
  change 0 < (leafNeighbourCount (G i) (p.hubs i j) : ℝ) / n i at hi
  by_contra h
  have he : leafNeighbourCount (G i) (p.hubs i j) = 0 := by omega
  simp [show (leafNeighbourCount (G i) (p.hubs i j) : ℝ) = 0 by exact_mod_cast he] at hi

private theorem leaves_lt_order {n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n) :
    leafNeighbourCount G g + 1 ≤ n := by
  have hSub : leafNeighbours G g ⊆ ({g} : Set (Fin n))ᶜ :=
    fun _ hw he => (show IsLeafAt G _ _ from hw).ne he
  have h := Set.ncard_le_ncard hSub
  rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at h
  change leafNeighbourCount G g ≤ _ at h
  have := g.isLt
  omega

theorem eventually_rainbow_of_one_bounded_profile {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (hTree : ∀ i, (G i).IsTree)
    (p : HubProfile n G) (hCount : p.count = 1)
    (hGrowing : ∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leafNeighbourCount (G i) (p.hubs i j)) atTop atTop)
    {K : ℕ} (hBound : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let j : Fin p.count := ⟨0, p.count_pos⟩
  let g (i : ℕ) := p.hubs i j
  let q (i : ℕ) := leafNeighbourCount (G i) (g i)
  let h (i : ℕ) := n i - 1 - q i
  have hSum (i : ℕ) : (∑ l : Fin p.count, (leafNeighbourCount (G i) (p.hubs i l) : ℝ)) = q i := by
    exact sum_eq_single j (fun l _ hl => False.elim (hl (Fin.ext (by
      change l.val = 0
      have := l.isLt
      omega)))) (by simp)
  have hQ (i : ℕ) : q i + 1 ≤ n i := leaves_lt_order (G i) (g i)
  have hNat (i : ℕ) : n i = q i + 1 + h i := by have := hQ i; unfold h; omega
  have hCast (i : ℕ) : (h i : ℝ) = (n i : ℝ) - 1 - q i := by
    have he : (n i : ℝ) = (q i : ℝ) + 1 + h i := by exact_mod_cast hNat i
    linarith
  have hLarge : Tendsto h atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(hGrowing j).eventually_ge_atTop (b : ℝ)] with i hi
    rw [← hCast i] at hi
    exact_mod_cast hi
  have hOff : Tendsto (fun i => ((n i : ℝ) - q i) / q i) atTop (𝓝 0) := by
    exact (p.off_hub_little_o j).congr (fun i => by rw [hSum i])
  have hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOff
      (Eventually.of_forall (fun i => by positivity)) ?_
    filter_upwards [eventual_positive_profile_quota p j] with i hi
    have hPos : 0 < (q i : ℝ) := by exact_mod_cast hi
    have hOrder : (q i : ℝ) ≤ n i := by exact_mod_cast (Nat.le_of_succ_le (hQ i))
    have hNum : (h i : ℝ) ≤ (n i : ℝ) - q i := by linarith [hCast i]
    exact (div_le_div_of_nonneg_right hNum (by positivity)).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hOrder) hPos hOrder)
  exact (eventually_both_of_bounded_one_hub n h G g (Eventually.of_forall hTree) hBound
    (Eventually.of_forall hNat) hLarge hSmall).mono (fun _ hi => hi.1)

theorem eventually_rainbow_of_two_bounded_profile {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (p : HubProfile n G) (hCount : p.count = 2)
    {K : ℕ} (hBound : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let j₀ : Fin p.count := ⟨0, by omega⟩
  let j₁ : Fin p.count := ⟨1, by omega⟩
  have hUnique : j₀ ≠ j₁ := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let g (i : ℕ) := p.hubs i j₀
  let b (i : ℕ) := p.hubs i j₁
  let q₀ (i : ℕ) := leafNeighbourCount (G i) (g i)
  let q₁ (i : ℕ) := leafNeighbourCount (G i) (b i)
  let h (i : ℕ) := Nat.card (twoHubCore (G i) (g i) (b i))
  have hNe (i : ℕ) : g i ≠ b i := (p.hubs i).injective.ne hUnique
  have hNat (i : ℕ) : h i + q₀ i + q₁ i = n i := by
    simpa only [Nat.card_fin] using card_twoHubCore (G := G i) (hNe i)
  have hUniv : (univ : Finset (Fin p.count)) = {j₀, j₁} := by
    ext l
    have hl := l.isLt
    have he : l.val = 0 ∨ l.val = 1 := by omega
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact he.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  have hCast (i : ℕ) : (h i : ℝ) = (n i : ℝ) - ∑ l : Fin p.count, (leafNeighbourCount (G i) (p.hubs i l) : ℝ) := by
    rw [hUniv, sum_pair hUnique]
    change (h i : ℝ) = (n i : ℝ) - ((q₀ i : ℝ) + q₁ i)
    have he : (h i : ℝ) + q₀ i + q₁ i = (n i : ℝ) := by exact_mod_cast hNat i
    linarith
  have hA : Tendsto (fun i => (h i : ℝ) / q₀ i) atTop (𝓝 0) :=
    (p.off_hub_little_o j₀).congr (fun i => by rw [hCast i])
  have hB : Tendsto (fun i => (h i : ℝ) / q₁ i) atTop (𝓝 0) :=
    (p.off_hub_little_o j₁).congr (fun i => by rw [hCast i])
  have hSmall : Tendsto (fun i => (h i : ℝ) / (min (q₀ i) (q₁ i) : ℕ)) atTop (𝓝 0) := by
    have hSum : Tendsto (fun i => (h i : ℝ) / q₀ i + (h i : ℝ) / q₁ i) atTop (𝓝 0) := by
      simpa only [add_zero] using hA.add hB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun i => by positivity) ?_
    intro i
    change (h i : ℝ) / (min (q₀ i) (q₁ i) : ℕ) ≤ (h i : ℝ) / q₀ i + (h i : ℝ) / q₁ i
    rcases le_total (q₀ i) (q₁ i) with he | he
    · rw [min_eq_left he]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right he]
      exact le_add_of_nonneg_left (by positivity)
  have hPos : ∀ᶠ i in atTop, 1 ≤ min (q₀ i) (q₁ i) := by
    filter_upwards [eventual_positive_profile_quota p j₀, eventual_positive_profile_quota p j₁] with i h₀ h₁
    exact le_min h₀ h₁
  exact (eventually_both_of_bounded_two_hubs n h G g b (Eventually.of_forall hTree)
    (Eventually.of_forall hNe) hBound hn hPos (Eventually.of_forall hNat) hSmall).mono (fun _ hi => hi.1)

end Lax902677Proofs.Compact

end

/-! ## Hub Dispatch -/

section

/-! Isolate the part of the compact hub theorem with a growing skeleton. -/

namespace Lax902677Proofs.Compact

open Filter
open scoped Topology

def GrowingSkeletonHubCompletion : Prop := ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))),
  Tendsto n atTop atTop → (∀ i, (G i).IsTree) → ∀ profile : HubProfile n G,
  (∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leafNeighbourCount (G i) (profile.hubs i j)) atTop atTop) →
  Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop →
  ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

private def HubProfile.reindex {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (p : HubProfile n G) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    HubProfile (n ∘ φ) (fun i => G (φ i)) where
  count := p.count
  count_pos := p.count_pos
  hubs i := p.hubs (φ i)
  limit := p.limit
  positive_limit := p.positive_limit
  quota_limit j := (p.quota_limit j).comp hφ.tendsto_atTop
  off_hub_little_o j := (p.off_hub_little_o j).comp hφ.tendsto_atTop

theorem hub_completion_from_growing_skeleton (hUnbounded : GrowingSkeletonHubCompletion) :
    HubCompletionBeyondStar := by
  intro n G hn hTree profile hStar
  by_contra hF
  have hFreq : ∃ᶠ i in atTop, ¬∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
    simpa only [Filter.Frequently, not_not] using hF
  obtain ⟨φ, hφ, hFailure⟩ := extraction_of_frequently_atTop hFreq
  let P := profile.reindex φ hφ
  have hn' : Tendsto (n ∘ φ) atTop atTop := hn.comp hφ.tendsto_atTop
  have hStar' (j : Fin P.count) :
      Tendsto (fun i => ((n ∘ φ) i : ℝ) - 1 - leafNeighbourCount (G (φ i)) (P.hubs i j)) atTop atTop :=
    (hStar j).comp hφ.tendsto_atTop
  let count (i : ℕ) := Nat.card (skeletonVertices (G (φ i)))
  by_cases hGrowing : Tendsto count atTop atTop
  · have hDone := hUnbounded (n ∘ φ) (fun i => G (φ i)) hn' (fun i => hTree (φ i)) P hStar' hGrowing
    obtain ⟨i, hi⟩ := hDone.exists
    exact hFailure i hi
  · have hBounded : ∃ K : ℕ, ∃ᶠ i in atTop, count i ≤ K := by
      rw [tendsto_atTop] at hGrowing
      push Not at hGrowing
      obtain ⟨b, hb⟩ := hGrowing
      exact ⟨b, hb.mono (fun _ hi => hi.le)⟩
    obtain ⟨K, hFQ⟩ := hBounded
    obtain ⟨ψ, hψ, hSmall⟩ := extraction_of_frequently_atTop hFQ
    let B := P.reindex ψ hψ
    let GP (i : ℕ) := G (φ (ψ i))
    have hSize : Tendsto ((n ∘ φ) ∘ ψ) atTop atTop := hn'.comp hψ.tendsto_atTop
    have hTree' (i : ℕ) : (GP i).IsTree := hTree _
    have hS : ∀ᶠ i in atTop, Nat.card (skeletonVertices (GP i)) ≤ K := Eventually.of_forall hSmall
    have hStarB (j : Fin B.count) :
        Tendsto (fun i => (((n ∘ φ) ∘ ψ) i : ℝ) - 1 - leafNeighbourCount (GP i) (B.hubs i j)) atTop atTop :=
      (hStar' j).comp hψ.tendsto_atTop
    have hDone : ∀ᶠ i in atTop, ∃ label : Fin (n (φ (ψ i))) → ZMod (n (φ (ψ i))),
        IsRainbowBijection (GP i) label := by
      rcases (show B.count = 1 ∨ B.count = 2 ∨ 3 ≤ B.count from by have := B.count_pos; omega) with
        hOne | hTwo | hThree
      · exact eventually_rainbow_of_one_bounded_profile hTree' B hOne hStarB hS
      · exact eventually_rainbow_of_two_bounded_profile hSize hTree' B hTwo hS
      · exact eventually_rainbow_of_bounded_hub_profile GP hSize hTree' B hThree hS
    obtain ⟨i, hi⟩ := hDone.exists
    exact hFailure (ψ i) hi

theorem finiteTrees_of_compact_with_growing_skeleton (hDense : DenseCompletion)
    (hFlat : FlatQuotaCompletion) (hHubs : GrowingSkeletonHubCompletion) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_compact_completion_beyond_star hDense hFlat (hub_completion_from_growing_skeleton hHubs)

end Lax902677Proofs.Compact

end

/-! ## Ordinary Profile -/

section

/-! The exact small-heavy condition and the corresponding initial
geometry for the growing-skeleton hub profile. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter Finset
open scoped BigOperators Topology

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def offHubVertices (i : ℕ) : Finset (Fin (n i)) :=
  Finset.univ \ Finset.univ.biUnion (fun j : Fin profile.count =>
    directLeavesFinset (G i) (profile.hubs i j))

theorem hubVertices_card (i : ℕ) : (profile.hubVertices i).card = profile.count := by
  simp [hubVertices]

theorem coreVertices_card (i : ℕ) :
    (profile.coreVertices i).card = Nat.card (skeletonVertices (G i)) := by
  classical
  have hSet : (profile.coreVertices i : Set (Fin (n i))) = skeletonVertices (G i) := by
    ext v
    simp [coreVertices]
  rw [← Set.ncard_coe_finset,hSet,Nat.card_coe_set_eq]

theorem core_subset_offHub (i : ℕ) : profile.coreVertices i ⊆ profile.offHubVertices i := by
  classical
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro h
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
  have hSk : v ∈ skeletonVertices (G i) := by simpa [coreVertices] using hv
  exact leaf_outside_skeleton (mem_directLeavesFinset.mp hj) hSk

theorem offHubVertices_card (i : ℕ) :
    ((profile.offHubVertices i).card : ℝ) =
      (n i : ℝ) - ∑ j : Fin profile.count, (leafNeighbourCount (G i) (profile.hubs i j) : ℝ) := by
  classical
  let leaves := fun j : Fin profile.count => directLeavesFinset (G i) (profile.hubs i j)
  have hDis : ((Finset.univ : Finset (Fin profile.count)) : Set (Fin profile.count)).PairwiseDisjoint leaves := by
    intro a _ b _ hNe
    exact directLeavesFinset_disjoint (fun he => hNe ((profile.hubs i).injective he))
  have hN : (Finset.univ.biUnion leaves).card ≤ n i := by simpa using Finset.card_le_univ (Finset.univ.biUnion leaves)
  rw [offHubVertices,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fin,Nat.cast_sub hN,Finset.card_biUnion hDis,Nat.cast_sum]
  simp [leaves,directLeavesFinset_card]

theorem eventually_quota_ge_const (hn : Tendsto n atTop atTop) (C : ℕ) :
    ∀ᶠ i in atTop, ∀ j : Fin profile.count, C ≤ leafNeighbourCount (G i) (profile.hubs i j) := by
  have hN : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hEach (j : Fin profile.count) :
      ∀ᶠ i in atTop, C ≤ leafNeighbourCount (G i) (profile.hubs i j) := by
    let α := profile.limit j/2
    have hα : 0 < α := by dsimp [α]; linarith [profile.positive_limit j]
    have hLt : α < profile.limit j := by dsimp [α]; linarith [profile.positive_limit j]
    filter_upwards [(profile.quota_limit j).eventually (Ioi_mem_nhds hLt),
      hN.eventually_ge_atTop ((C:ℝ)/α+1)] with i hQ hNI
    have hN₀ : 0 < (n i : ℝ) := by
      have hh : 0 ≤ (C:ℝ)/α := by positivity
      linarith
    have h₁ : α*(n i : ℝ) < leafNeighbourCount (G i) (profile.hubs i j) :=
      (lt_div_iff₀ hN₀).mp hQ
    have h₂ : (C:ℝ) ≤ α*(n i : ℝ) := by
      have h := (div_le_iff₀ hα).mp (show (C:ℝ)/α ≤ (n i:ℝ) by linarith)
      rwa [mul_comm]
    exact_mod_cast h₂.trans h₁.le
  simpa using (Set.finite_univ : (Set.univ : Set (Fin profile.count)).Finite).eventually_all.mpr
    (fun j _ => hEach j)

theorem eventually_hubs_in_skeleton (hn : Tendsto n atTop atTop) :
    ∀ᶠ i in atTop, ∀ j, profile.hubs i j ∈ skeletonVertices (G i) := by
  filter_upwards [profile.eventually_quota_ge_const hn 2] with i h j
  exact hub_in_skeleton_of_two_direct_leaves (by simpa [directLeavesFinset_card] using h j)

theorem eventually_offHub_small (hn : Tendsto n atTop atTop) (C : ℝ) (hC : 0 < C) (j : Fin profile.count) :
    ∀ᶠ i in atTop, (profile.offHubVertices i).card <
      C*(leafNeighbourCount (G i) (profile.hubs i j) : ℝ) := by
  filter_upwards [(profile.off_hub_little_o j).eventually (Iio_mem_nhds hC),
    profile.eventually_quota_ge_const hn 1] with i hi hq
  rw [← profile.offHubVertices_card i] at hi
  have hQ : 0 < (leafNeighbourCount (G i) (profile.hubs i j) : ℝ) := by
    exact_mod_cast (show 0 < leafNeighbourCount (G i) (profile.hubs i j) from hq j)
  exact (div_lt_iff₀ hQ).mp hi

theorem eventually_ordinary_trunk
    (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (hGrowing : Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop)
    (hFew : profile.SmallHeavy) (rootIndex : Fin profile.count) (M : ℕ) :
    ∃ L : ℕ, ∀ᶠ i in atTop,
      letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
      ∃ hr : profile.hubs i rootIndex ∈ skeletonVertices (G i),
      ∃ (H ends : Finset (skeletonVertices (G i))) (layer : ℕ),
        let P := ParentDepth.skeletonOrientation (hTree i) hr
        ∃ hg : P.root ∈ H,
          (∀ v : skeletonVertices (G i), v ∈ H ↔
            v.val ∈ profile.hubVertices i ∪ profile.heavy i L) ∧
          layer ≤ ordinaryDepth ∧
          (P.trunkLeaves H ends).card ≤ H.card+ends.card ∧
          (ordinaryDepth+1)*ends.card ≤ (P.trunk H ends).card ∧
          let D := P.trunk H ends
          let hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
          let t := (Finset.univ.filter (fun v => P.layer hD v = layer)).card
          (∀ v, P.layer hD v ≤ ordinaryDepth) ∧
          ordinaryDepth*(H.card+(Finset.univ.filter (fun v => P.layer hD v < layer)).card) ≤ t ∧
          M ≤ t ∧ Nat.card (skeletonVertices (G i)) ≤ 2*ordinaryDenominator*t := by
  classical
  obtain ⟨L,hL⟩ := hFew
  refine ⟨L,?_⟩
  filter_upwards [profile.eventually_hubs_in_skeleton hn,hL,
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator),
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator*profile.count),
    hGrowing.eventually_ge_atTop (2*ordinaryDenominator*M)] with i hHub hHeavy hCore hHubs hMin
  letI : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
  let root := profile.hubs i rootIndex
  have hr : root ∈ skeletonVertices (G i) := hHub rootIndex
  let P := ParentDepth.skeletonOrientation (hTree i) hr
  let vertices := profile.hubVertices i ∪ profile.heavy i L
  let H : Finset (skeletonVertices (G i)) := Finset.univ.filter (fun v => v.val ∈ vertices)
  have hg : P.root ∈ H := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_map.mpr ⟨rootIndex,Finset.mem_univ _,rfl⟩)⟩
  have hHCard : H.card ≤ (profile.heavy i L).card+profile.count := by
    have h := Finset.card_le_card (show H.image Subtype.val ⊆ vertices by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hw).2)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
    have h' := Finset.card_union_le (profile.hubVertices i) (profile.heavy i L)
    rw [profile.hubVertices_card] at h'
    change H.card ≤ _ at h
    exact h.trans (h'.trans (by omega))
  have hCard : Fintype.card (skeletonVertices (G i)) = Nat.card (skeletonVertices (G i)) :=
    Nat.card_eq_fintype_card.symm
  have hHeavy' : 2*ordinaryDenominator*(profile.heavy i L).card <
      Fintype.card (skeletonVertices (G i)) := by
    rw [hCard,← profile.coreVertices_card]
    exact hHeavy.trans_le (Finset.card_le_card Finset.sdiff_subset)
  obtain ⟨ends,layer,hLevel,hLeaves,hCover,hRadius,hDom,hLarge⟩ :=
    large_dominant_trunk_layer P H hg (hCard.symm ▸ hCore) hHeavy'
      (hCard.symm ▸ hHubs) hHCard
  refine ⟨hr,H,ends,layer,hg,fun v => by simp [H,vertices],hLevel,hLeaves,hCover,hRadius,hDom,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) ordinaryDenominator_pos)
    exact le_trans hMin (hCard ▸ hLarge)
  · exact hCard ▸ hLarge

end Lax902677Proofs.Compact.HubProfile

end
