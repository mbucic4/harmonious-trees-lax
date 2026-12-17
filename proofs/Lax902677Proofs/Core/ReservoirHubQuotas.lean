import Lax902677Proofs.BoundedSkeletonGraph
import Lax902677Proofs.Core.ReservoirFinish
import Lax902677Proofs.Core.ReservoirResidualInventory
import Lax902677Proofs.Core.ReservoirTerminalGraph

/-! ## Reservoir Exclusions -/

section

/-! The direct hub leaves omitted from the integer labelling of the
reservoir. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

variable {V U D : Type*} {G : SimpleGraph V} {T : SimpleGraph U} {g : V}
variable {hubs : Finset V} {available : V → Finset U}

def unusedHubLeaves (chosen : D ↪ U) : Set U :=
  {w | ∃ v ∈ hubs, w ∈ available v ∧ w ∉ Set.range chosen}

theorem unusedHubLeaves_are_leaves (iso : G ≃g T.induce (skeletonVertices T)) (chosen : D ↪ U)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val) {w : U}
    (hw : w ∈ unusedHubLeaves (hubs := hubs) (available := available) chosen) :
    ∃ v ∈ hubs, IsLeafAt T w (iso v).val := by
  obtain ⟨v, hv, hLeaf, _⟩ := hw
  exact ⟨v, hv, (hAvailable _ _).mp hLeaf⟩

theorem unusedHubLeaves_eq_single (iso : G ≃g T.induce (skeletonVertices T))
    (chosen : D ↪ U) (hg : g ∈ hubs) (hOnly : ∀ v ∈ hubs, v = g)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hNoHubUsed : ∀ d, chosen d ∉ available g) :
    unusedHubLeaves (hubs := hubs) (available := available) chosen = leafNeighbours T (iso g).val := by
  ext w
  constructor
  · rintro ⟨v, hv, hw, _⟩
    have h := hOnly v hv
    exact (hAvailable g w).mp (h ▸ hw)
  · intro hw
    have h := (hAvailable g w).mpr hw
    refine ⟨g, hg, h, ?_⟩
    rintro ⟨d, rfl⟩
    exact hNoHubUsed d h

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Residual Graph -/

section

/-! Identify the residual graph leaves with the unused nonhub leaves in
the combinatorial inventory. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U D : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] [Fintype D]
variable {G : SimpleGraph V} {T : SimpleGraph U} [Finite U]
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U}

theorem residual_graph_leaf_membership (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (chosen : D ↪ U) (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    let used := skeletonVertices T ∪ Set.range chosen
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let picked := (Finset.univ : Finset D).map chosen
    let leftover := (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))
    used ⊆ excludedᶜ ∧ (∀ w, w ∈ leftover ↔ w ∉ excluded ∧ w ∉ used) := by
  classical
  intro used excluded picked leftover
  have hPicked (w : U) : w ∈ picked ↔ w ∈ Set.range chosen := by
    simp [picked, Finset.mem_map, Set.mem_range]
  have hUsed : used ⊆ excludedᶜ := by
    intro w hw he
    obtain ⟨v, _, hv, hn⟩ := he
    rcases hw with hCore | hPick
    · exact hOutside v w hv hCore
    · exact hn hPick
  refine ⟨hUsed, fun w => ?_⟩
  change w ∈ (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq, nonhubLeaves_mem]
  constructor
  · rintro ⟨⟨v, hv, hw⟩, hp⟩
    have hNoCore := hOutside v w hw
    have hNoPick : w ∉ Set.range chosen := fun h => hp ((hPicked w).mpr h)
    refine ⟨?_, fun h => h.elim hNoCore hNoPick⟩
    rintro ⟨u, hu, huW, _⟩
    exact hv (((hOwner _ _ hw).symm.trans (hOwner _ _ huW)).symm ▸ hu)
  · rintro ⟨he, hu⟩
    have hNotCore : w ∉ skeletonVertices T := fun h => hu (Or.inl h)
    obtain ⟨p, hp, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hT (iso g).property hNotCore
    let v := iso.symm ⟨p, hp⟩
    have hv : (iso v).val = p := congrArg Subtype.val (iso.toEquiv.apply_symm_apply ⟨p, hp⟩)
    have hAv : w ∈ available v := (hAvailable v w).mpr (hv.symm ▸ hLeaf)
    have hn : w ∉ Set.range chosen := fun h => hu (Or.inr h)
    exact ⟨⟨v, fun hv => he ⟨v, hv, hAv, hn⟩, hAv⟩, fun hp => hn ((hPicked w).mp hp)⟩

theorem residual_graph_leaf_keys (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (chosen : D ↪ U) (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    let used := skeletonVertices T ∪ Set.range chosen
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let picked := (Finset.univ : Finset D).map chosen
    let leftover := (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))
    ∃ keys : List (residualLeaves excluded used), keys.Nodup ∧ (∀ v, v ∈ keys) ∧ keys.map (fun v => v.val.val) = leftover := by
  intro used excluded picked leftover
  have h := residual_graph_leaf_membership core iso hT chosen owner hOwner hAvailable hOutside
  have hNo : leftover.Nodup := (nonhub_leaf_lists_nodup owner hOwner).filter _
  exact residual_leaf_keys leftover hNo h.2

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Hub Quotas -/

section

/-! Read the exact remaining hub quotas after selecting reservoir leaves. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

variable {V U D : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] [Fintype D] [Finite U]
variable {G : SimpleGraph V} {T : SimpleGraph U} {g : V} {hubs : Finset V}
variable (available : V → Finset U) (hubLabel : V → ℤ) (chosen : D ↪ U)

def unusedAt (v : V) : Finset U := available v \ Finset.univ.map chosen

def negativeReservoirHubs (hubs : Finset V) (positive : V) (g : V) : Finset V := hubs \ {g, positive}

noncomputable def remainingHubQuotas (hubs : Finset V) (positive : V) (g : V) : NegativeQuotas :=
  (negativeReservoirHubs hubs positive g).toList.map (fun v => ((hubLabel v).natAbs, (unusedAt available chosen v).card))

noncomputable def remainingHubKeys (hubs : Finset V) (positive : V) (g : V) : List U :=
  (unusedAt available chosen positive).toList ++
    (negativeReservoirHubs hubs positive g).toList.flatMap (fun v => (unusedAt available chosen v).toList)

theorem unusedAt_mem {v : V} {w : U} : w ∈ unusedAt available chosen v ↔ w ∈ available v ∧ w ∉ Set.range chosen := by
  simp [unusedAt, Finset.mem_sdiff, Finset.mem_map, Set.mem_range]

theorem remainingHubKeys_mem (positive : V) (hPos : positive ∈ hubs) (hNe : positive ≠ g) (w : U) :
    w ∈ remainingHubKeys available chosen hubs positive g ↔
      ∃ v ∈ hubs, v ≠ g ∧ w ∈ unusedAt available chosen v := by
  constructor
  · intro hw
    rcases List.mem_append.mp hw with hi | hi
    · exact ⟨positive, hPos, hNe, Finset.mem_toList.mp hi⟩
    · obtain ⟨v, hv, hw⟩ := List.mem_flatMap.mp hi
      have h := Finset.mem_sdiff.mp (Finset.mem_toList.mp hv)
      exact ⟨v, h.1, fun he => h.2 (Finset.mem_insert.mpr (Or.inl he)), Finset.mem_toList.mp hw⟩
  · rintro ⟨v, hv, hAway, hw⟩
    by_cases he : v = positive
    · exact List.mem_append_left _ (Finset.mem_toList.mpr (he ▸ hw))
    · have hIn : v ∈ negativeReservoirHubs hubs positive g := Finset.mem_sdiff.mpr ⟨hv, by simp [hAway, he]⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr hIn, Finset.mem_toList.mpr hw⟩)

theorem remainingHubKeys_nodup (positive g : V) (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) :
    (remainingHubKeys available chosen hubs positive g).Nodup := by
  classical
  have hAt (v w : V) (hNe : v ≠ w) : List.Disjoint (unusedAt available chosen v).toList (unusedAt available chosen w).toList := by
    apply List.disjoint_left.mpr
    intro x hx hy
    have he := (hOwner _ _ ((unusedAt_mem available chosen).mp (Finset.mem_toList.mp hx)).1).symm.trans
      (hOwner _ _ ((unusedAt_mem available chosen).mp (Finset.mem_toList.mp hy)).1)
    exact hNe he
  refine List.nodup_append.mpr ⟨Finset.nodup_toList _, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun _ _ => Finset.nodup_toList _, (Finset.nodup_toList _).imp (fun {v w} hvw => hAt v w hvw)⟩
  · intro w hw v hv hEq
    subst v
    obtain ⟨q, hq, hw'⟩ := List.mem_flatMap.mp hv
    have hn := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hq)).2
    have hqp : positive ≠ q := fun he => hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he.symm)))
    exact List.disjoint_left.mp (hAt positive q hqp) hw hw'

theorem remainingHubKeys_shifts (positive g : V) {B : ℕ} (hPos : hubLabel positive = (B : ℤ))
    (hNeg : ∀ v ∈ negativeReservoirHubs hubs positive g, hubLabel v < 0)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) :
    (remainingHubKeys available chosen hubs positive g).map (hubLabel ∘ owner) =
      quotaShifts B (unusedAt available chosen positive).card (remainingHubQuotas available hubLabel chosen hubs positive g) := by
  let ks := (negativeReservoirHubs hubs positive g).toList
  have hAt (v : V) : ((unusedAt available chosen v).toList.map (hubLabel ∘ owner)) =
      List.replicate (unusedAt available chosen v).card (hubLabel v) := by
    have hEq : ((unusedAt available chosen v).toList.map (hubLabel ∘ owner)) =
        ((unusedAt available chosen v).toList.map (fun _ => hubLabel v)) := by
      apply List.map_congr_left
      intro w hw
      simp only [Function.comp_apply, hOwner v w ((unusedAt_mem available chosen).mp (Finset.mem_toList.mp hw)).1]
    rw [hEq, ← Finset.length_toList]
    generalize (unusedAt available chosen v).toList = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, List.replicate_succ]
  have hNegLabel (v : V) (hv : v ∈ ks) : hubLabel v = -((hubLabel v).natAbs : ℤ) := by
    have hn := hNeg v (Finset.mem_toList.mp hv)
    omega
  change ((unusedAt available chosen positive).toList ++ ks.flatMap (fun v => (unusedAt available chosen v).toList)).map _ = _
  simp only [quotaShifts, List.map_append, hAt positive, hPos, negativeShifts, remainingHubQuotas, List.map_map]
  congr 1
  rw [List.map_flatMap]
  change _ = ks.flatMap (fun v => List.replicate (unusedAt available chosen v).card (-((hubLabel v).natAbs : ℤ)))
  apply List.flatMap_congr
  intro v hv
  rw [hAt]
  exact congrArg (List.replicate (unusedAt available chosen v).card) (hNegLabel v hv)

theorem unused_hub_count (positive : V) (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    {nGuard : ℕ} (guardSelected : Fin nGuard ↪ U)
    (hGuard : ∀ i, guardSelected i ∈ available positive)
    (hUsedHub : ∀ w, (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔ w ∈ Set.range guardSelected)
    (v : V) (hv : v ∈ hubs) :
    (unusedAt available chosen v).card = (available v).card - (if v = positive then nGuard else 0) := by
  classical
  have hChosenMem (w : U) : w ∈ (Finset.univ : Finset D).map chosen ↔ w ∈ Set.range chosen := by
    simp [Finset.mem_map, Set.mem_range]
  have hGuardMem (w : U) : w ∈ (Finset.univ : Finset (Fin nGuard)).map guardSelected ↔ w ∈ Set.range guardSelected := by
    simp [Finset.mem_map, Set.mem_range]
  rw [unusedAt, Finset.card_sdiff]
  congr 1
  by_cases h : v = positive
  · subst v
    rw [if_pos rfl]
    have he : (Finset.univ.map chosen ∩ available positive) = Finset.univ.map guardSelected := by
      ext w
      constructor
      · intro hm
        obtain ⟨hCh, hA⟩ := Finset.mem_inter.mp hm
        exact (hGuardMem w).mpr ((hUsedHub w).mp ⟨(hChosenMem w).mp hCh, (hOwner _ _ hA).symm ▸ hv⟩)
      · intro hm
        obtain ⟨i, rfl⟩ := (hGuardMem w).mp hm
        exact Finset.mem_inter.mpr ⟨(hChosenMem _).mpr ((hUsedHub _).mpr ⟨i, rfl⟩).1, hGuard i⟩
    rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hCh, hA⟩ := Finset.mem_inter.mp hw
    obtain ⟨i, hEq⟩ := (hUsedHub w).mp ⟨(hChosenMem w).mp hCh, (hOwner _ _ hA).symm ▸ hv⟩
    exact h ((hOwner _ _ hA).symm.trans (hEq ▸ hOwner _ _ (hGuard i)))

def allHubLeaves (available : V → Finset U) (hubs : Finset V) : Set U :=
  {w | ∃ v ∈ hubs, w ∈ available v}

theorem reservoir_retained_count_le (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    {nGuard : ℕ} (guardSelected : Fin nGuard ↪ U)
    (hUsedHub : ∀ w, (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔ w ∈ Set.range guardSelected) :
    Nat.card ((unusedHubLeaves (hubs := hubs) (available := available) chosen)ᶜ : Set U) ≤
      Nat.card ((allHubLeaves available hubs)ᶜ : Set U) + nGuard := by
  classical
  let off := (allHubLeaves available hubs)ᶜ
  let retained := (unusedHubLeaves (hubs := hubs) (available := available) chosen)ᶜ
  have hSub : retained ⊆ off ∪ Set.range guardSelected := by
    intro w hw
    by_cases hOff : w ∈ allHubLeaves available hubs
    · obtain ⟨v, hv, hAv⟩ := hOff
      have hCh : w ∈ Set.range chosen := by by_contra h; exact hw ⟨v, hv, hAv, h⟩
      exact Or.inr ((hUsedHub w).mp ⟨hCh, (hOwner _ _ hAv).symm ▸ hv⟩)
    · exact Or.inl hOff
  change retained.ncard ≤ off.ncard + nGuard
  have hCard : (Set.range guardSelected).ncard = nGuard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofInjective guardSelected guardSelected.injective), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [← hCard]
  exact (Set.ncard_le_ncard hSub).trans (Set.ncard_union_le _ _)

theorem rainbow_of_remaining_hub_quotas (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.IsTree)
    {n : ℕ} [NeZero n] (hCard : Nat.card U = n) (hg : g ∈ hubs)
    (positive : V) (hPosHub : positive ∈ hubs) (hPosAway : positive ≠ g) {B : ℕ} (hB : 0 < B)
    (hZeroLabel : hubLabel g = 0) (hPosLabel : hubLabel positive = (B : ℤ))
    (hNegLabel : ∀ v ∈ negativeReservoirHubs hubs positive g, hubLabel v < 0)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    (hZeroUnused : ∀ w ∈ available g, w ∉ Set.range chosen) :
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let quotas := remainingHubQuotas available hubLabel chosen hubs positive g
    let qPos := (unusedAt available chosen positive).card
    ∀ (old : (excludedᶜ : Set U) → ℤ) {z hi : ℤ},
      Function.Injective old → HasDistinctEdgeSums (T.induce excludedᶜ) old →
      (∀ v ∈ hubs, ∃ hv : (iso v).val ∉ excluded, old ⟨(iso v).val, hv⟩ = hubLabel v) →
      (∀ v, old v ∈ Set.Icc z hi) →
      Set.range (fun e : (T.induce excludedᶜ).edgeSet => edgeSum old e.val) = Set.range old \ {z} →
      0 < (quotaShifts B qPos quotas).sum →
      hi - z + 1 - ((Set.range old).ncard : ℤ) + ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤
        ((leafNeighbours T (iso g).val).ncard : ℤ) →
      ∃ label : U → ZMod n, IsRainbowBijection T label := by
  classical
  intro excluded quotas qPos old z hi hInj hSums hKeeps hBounds hBalance hSum hHoles
  let zero := leafNeighbours T (iso g).val
  have hSub : zero ⊆ excluded := fun w hw => ⟨g, hg, (hAvailable _ _).mpr hw, hZeroUnused w ((hAvailable _ _).mpr hw)⟩
  have hRemain (v : V) : (iso v).val ∉ excluded := by
    rintro ⟨u, _, hu, _⟩
    exact hOutside u _ hu (iso v).property
  let root : (excludedᶜ : Set U) := ⟨(iso g).val, hRemain g⟩
  have hTree : (T.induce excludedᶜ).IsTree := induce_compl_leaves_isTree hT excluded ⟨_, root.property⟩ (fun w hw => by
    obtain ⟨v, _, hv, _⟩ := hw
    have hLeaf := (hAvailable v w).mp hv
    intro a ha b hb
    exact (hLeaf.2 a ha).trans (hLeaf.2 b hb).symm)
  let pending := residualLeaves zero excludedᶜ
  let raw := remainingHubKeys available chosen hubs positive g
  have hRaw (w : U) : w ∈ raw ↔ w ∉ zero ∧ w ∉ (excludedᶜ : Set U) := by
    change w ∈ remainingHubKeys available chosen hubs positive g ↔ _
    rw [remainingHubKeys_mem available chosen positive hPosHub hPosAway]
    constructor
    · rintro ⟨v, hv, hAway, hw⟩
      obtain ⟨hAv, hFresh⟩ := (unusedAt_mem available chosen).mp hw
      refine ⟨?_, not_not.mpr ⟨v, hv, hAv, hFresh⟩⟩
      intro h
      exact hAway ((hOwner v w hAv).symm.trans (hOwner g w ((hAvailable g w).mpr h)))
    · rintro ⟨hn, he⟩
      obtain ⟨v, hv, hAv, hFresh⟩ := not_not.mp he
      refine ⟨v, hv, ?_, (unusedAt_mem available chosen).mpr ⟨hAv, hFresh⟩⟩
      intro he
      subst v
      exact hn ((hAvailable g w).mp hAv)
  obtain ⟨keys, hKeys, hCover, hVal⟩ := residual_leaf_keys raw (remainingHubKeys_nodup available chosen positive g owner hOwner) hRaw
  let parent (d : pending) : (excludedᶜ : Set U) := ⟨(iso (owner d.val.val)).val, hRemain _⟩
  have hParent (d : pending) : owner d.val.val ∈ hubs ∧ d.val.val ∈ available (owner d.val.val) := by
    obtain ⟨v, hv, hAv, _⟩ := not_not.mp d.property
    rw [hOwner v d.val.val hAv]
    exact ⟨hv, hAv⟩
  have hLeaf (d : pending) : IsLeafAt T d.val.val (parent d).val := (hAvailable _ _).mp (hParent d).2
  have hOldParent (d : pending) : (old ∘ parent) d = hubLabel (owner d.val.val) := by
    obtain ⟨hp, he⟩ := hKeeps _ (hParent d).1
    exact he
  have hOldShift : keys.map (old ∘ parent) = raw.map (hubLabel ∘ owner) := by
    rw [← hVal, List.map_map]
    exact List.map_congr_left (fun d _ => hOldParent d)
  have hPerm : (quotaShifts B qPos quotas).Perm (keys.map (old ∘ parent)) := by
    rw [hOldShift, remainingHubKeys_shifts available hubLabel chosen positive g hPosLabel hNegLabel owner hOwner]
  have hQuotas : ∀ p ∈ quotas, 0 < p.1 := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    have hn := hNegLabel v (Finset.mem_toList.mp hv)
    omega
  obtain ⟨hr, hOldZero⟩ := hKeeps g hg
  exact rainbow_of_reservoir_exclusions hCard hSub root (fun v => v.property) hTree old
    (hOldZero.trans hZeroLabel) hInj hSums hBounds hBalance parent hLeaf keys hKeys hCover hB quotas hQuotas hPerm hSum hHoles

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
