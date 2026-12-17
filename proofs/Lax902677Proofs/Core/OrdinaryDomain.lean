import Lax902677Proofs.Core.GraphChildPacking
import Lax902677Proofs.Core.OrdinaryCore
import Lax902677Proofs.Core.OrdinaryLightProfile
import Lax902677Proofs.Core.PacketClaims
import Lax902677Proofs.Core.RankPartition
import Lax902677Proofs.Core.ReturnRequests

/-! ## Ordinary Fixed Labelling -/

section

/-! Rank the fixed vertices first and place the heavy opposite pairs.
Every other fixed vertex is a singleton. -/

namespace Lax902677Proofs.Compact

open RankedAffine GroupedRankPairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem cast_ranked_label {g : V} {child : G.edgeSet → V}
    {hubs used fixed : Finset V} (he : used = fixed)
    (R : RankedPartial g child hubs used ∅) :
    (he ▸ R : RankedPartial g child hubs fixed ∅).label = R.label := by
  subst fixed
  rfl

theorem exists_ordinary_fixed_labelling {g : V} {child : G.edgeSet → V}
    {hubs fixed heavy : Finset V} (hG : G.IsAcyclic) (hg : g ∈ hubs)
    (hHubs : hubs ⊆ fixed) (hHeavy : heavy ⊆ fixed)
    (hChild : ∀ e, child e ∈ e.val)
    (initial : RankedPartial g child hubs hubs ∅)
    (weight : V → ℕ) (hWeight : ∀ v, v ∉ heavy → weight v = 0) :
    let I := Fintype.card {v : V // v ∉ hubs}
    ∃ (r : {v : V // v ∉ hubs} ≃ Rank I)
      (part : CoreRankPartition G hubs ∅ (Finset.univ \ heavy) g I r)
      (R : RankedPartial g child hubs fixed ∅)
      (magnitude : part.grouped.pairs → ℤ),
      (∀ v ∈ hubs, R.label v = initial.label v) ∧
      (∀ v : {v : V // v ∉ hubs}, v.val ∈ fixed →
        R.label v.val = part.grouped.sign (r v) * magnitude (part.grouped.owner (r v))) ∧
      (∀ p : part.grouped.pairs, (∃ v : {v : V // v ∉ hubs}, v.val ∈ fixed ∧ part.grouped.owner (r v) = p) →
        1 ≤ magnitude p ∧ magnitude p ≤ (ordinaryMagnitudeBound hubs.card 0*p.val.1 : ℕ)) ∧
      (∀ v : {v : V // v ∉ hubs}, v.val ∈ fixed → (r v).val ≤ fixed.card) ∧
      (∀ v w : {v : V // v ∉ hubs}, (r v).val ≤ (r w).val → weight w.val ≤ weight v.val) := by
  classical
  intro I
  let priority (v : V) : ℕ := if v ∈ fixed then weight v+1 else 0
  obtain ⟨r,hRank⟩ := exists_nonhub_weight_rank hubs priority (I := I) rfl
  have hPrefix (v w : {v : V // v ∉ hubs}) (h : (r v).val ≤ (r w).val)
      (hw : w.val ∈ fixed) : v.val ∈ fixed := by
    have hh := hRank v w h
    by_contra hv
    simp [priority,hw,hv] at hh
  have hBound (v : {v : V // v ∉ hubs}) (hv : v.val ∈ fixed) : (r v).val ≤ fixed.card := by
    let into (i : Fin (r v).val) : fixed := by
      let j : Rank I := ⟨i.val+1,Finset.mem_Icc.mpr ⟨by omega, by
        have h := (Finset.mem_Icc.mp (r v).property).2
        have hi := i.isLt
        omega⟩⟩
      exact ⟨(r.symm j).val,hPrefix (r.symm j) v (by simp [j]) hv⟩
    have hInj : Function.Injective into := by
      intro i j he
      have hV := congrArg Subtype.val he
      have hRankEq := r.symm.injective (Subtype.ext hV)
      have hNat : i.val+1 = j.val+1 := congrArg Subtype.val hRankEq
      exact Fin.ext (Nat.succ.inj hNat)
    simpa using Fintype.card_le_of_injective into hInj
  have hAntitone (v w : {v : V // v ∉ hubs}) (h : (r v).val ≤ (r w).val) : weight w.val ≤ weight v.val := by
    by_cases hw : w.val ∈ fixed
    · have hv := hPrefix v w h hw
      simpa [priority,hv,hw] using hRank v w h
    · have hN : w.val ∉ heavy := fun hh => hw (hHeavy hh)
      simp [hWeight w.val hN]
  obtain ⟨K⟩ := exists_core_rank_partition (hubs := hubs) (providers := (∅ : Finset V))
    (forced := Finset.univ \ heavy) (q := g) hG r (by simp)
  let group := reservoirGroup K.grouped hubs r
  let active := Finset.univ.filter (fun p : K.grouped.pairs =>
    ∃ v : {v : V // v ∉ hubs}, v.val ∈ fixed ∧ K.grouped.owner (r v) = p)
  have hActive (u : {v : V // v ∉ hubs}) : K.grouped.owner (r u) ∈ active ↔ u.val ∈ fixed := by
    constructor
    · intro hu
      obtain ⟨v,hV,he⟩ := (Finset.mem_filter.mp hu).2
      by_cases hv : v.val ∈ heavy
      · have hgSrc : (r v).val ∉ K.exceptions := by
          rw [K.forcedSingles]
          have hNe : v.val ≠ g := fun h => v.property (h.symm ▸ hg)
          simp [hv,hNe]
        let p := K.grouped.owner (r v)
        have hs := (K.grouped.source p.val).mp p.property
        have hx (x : {v : V // v ∉ hubs}) (hOwner : K.grouped.owner (r x) = p) :
            ∀ t, p.val ∈ (K.grouped.classPairs t).pairs → (r x).val ∈ K.classes t := by
          intro t ht
          rcases (K.grouped.owner_eq_iff (r x) p).mp hOwner with h|h
          · exact h ▸ (K.grouped.classPairs t).first_mem p.val ht
          · have h₂ := (K.grouped.classPairs t).second_mem p.val ht
            have hn : p.val.2 ≠ I + 1 := by
              have he := (Finset.mem_Icc.mp (r x).property).2
              omega
            exact h ▸ h₂.resolve_right hn
        rcases hs with ⟨t,ht⟩|⟨hs,hTail⟩
        · have huClass := hx u he.symm t ht
          apply hHeavy
          by_contra hu
          have huEx : (r u).val ∈ K.exceptions := (K.forcedSingles u).mpr
            ⟨by simp,Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩)⟩
          exact Finset.disjoint_left.mp (K.exceptDisjoint t) huEx huClass
        · have he' := K.grouped.owner_contains (r v)
          change p.val.1 = (r v).val ∨ p.val.2 = (r v).val at he'
          have hVRank := (Finset.mem_Icc.mp (r v).property).2
          have hNe : p.val.2 ≠ (r v).val := by omega
          exact (hgSrc ((he'.resolve_right hNe).symm ▸ hs)).elim
      · have hEx : (r v).val ∈ K.exceptions := (K.forcedSingles v).mpr
          ⟨by simp,Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩)⟩
        have hOwner := (K.owner_first_eq_exception (r v) (r v) hEx).mpr rfl
        have he' := (K.owner_first_eq_exception (r u) (r v) hEx).mp
          ((congrArg (fun p : K.grouped.pairs => p.val.1) he).symm.trans hOwner)
        have hvEq := congrArg Subtype.val (r.injective he')
        exact hvEq.symm ▸ hV
    · intro hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,rfl⟩
  let Iact := active.image (Sum.inl : K.grouped.pairs → K.grouped.pairs ⊕ hubs)
  have hUsed : vertexBatches group Iact hubs = fixed := by
    ext v
    by_cases hv : v ∈ hubs
    · simp [vertexBatches,hv,hHubs hv]
    · have hGroup : group v = Sum.inl (K.grouped.owner (r ⟨v,hv⟩)) := by
        simp [group,reservoirGroup,hv]
      have hImage : ∀ p : K.grouped.pairs, Sum.inl p ∈ Iact ↔ p ∈ active := by
        intro p
        constructor
        · intro h
          obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
          exact Sum.inl.inj he ▸ hq
        · exact Finset.mem_image_of_mem _
      simp [vertexBatches,hv,hGroup,hImage,hActive]
  obtain ⟨R,mag,hKeep,hMag,hLabels⟩ :=
    exists_ordinary_core_labels hG hg hChild initial K.grouped r r.injective K.independent active
  let old : RankedPartial g child hubs fixed ∅ := hUsed ▸ R
  have hOld : old.label = R.label := cast_ranked_label hUsed R
  refine ⟨r,K,old,mag,?_,?_,?_,hBound,hAntitone⟩
  · intro v hv
    rw [hOld]
    exact hKeep v hv
  · intro v hv
    rw [hOld,hLabels v ((hActive v).mpr hv),reservoirSign,dif_neg v.property]
  · intro p hp
    exact hMag p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)

end Lax902677Proofs.Compact

end

/-! ## Heavy Leaf Plan -/

section

/-! Convert rank matching into the disjoint matched and unmatched heavy
leaves of the original tree, with their actual shifts. -/

namespace Lax902677Proofs.Compact

open GroupedRankPairs RankedAffine
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

structure HeavyLeafPlan (G : SimpleGraph V) (heavy : Finset V) (shift : V → ℤ) where
  unmatched : List V
  matched : List V
  magnitudes : List ℤ
  keys : (unmatched ++ matched).Nodup
  covers : ∀ v, v ∈ unmatched ++ matched ↔ ∃ u ∈ heavy, IsLeafAt G v u
  matchedShifts : matched.map shift = (magnitudes.map (fun a => [a,-a])).flatten
  positiveUnmatched : ∀ a ∈ unmatched.map shift, 0 < a
  magnitudeBound : ℤ
  magnitudesBounds : ∀ a ∈ magnitudes, 0 < a ∧ a ≤ magnitudeBound

theorem exists_heavy_leaf_plan {g : V} {child : G.edgeSet → V}
    {hubs fixed heavy : Finset V} (hG : G.IsAcyclic) (hg : g ∈ hubs)
    (hHubs : hubs ⊆ fixed) (hHeavy : heavy ⊆ fixed) (hNoHub : Disjoint heavy hubs)
    (hChild : ∀ e, child e ∈ e.val)
    (parent : V → V) (hParent : ∀ u v, IsLeafAt G v u → u ∈ heavy → parent v = u)
    (initial : RankedPartial g child hubs hubs ∅) :
    ∃ R : RankedPartial g child hubs fixed ∅,
      ∃ leaves : HeavyLeafPlan G heavy (R.label ∘ parent),
      (∀ v ∈ hubs, R.label v = initial.label v) ∧
      (∀ v ∈ fixed, v ∉ hubs → |R.label v| ≤ (ordinaryMagnitudeBound hubs.card 0*fixed.card : ℕ)) ∧
      leaves.magnitudeBound = (ordinaryMagnitudeBound hubs.card 0*fixed.card : ℕ) ∧
      ((leaves.unmatched.map (R.label ∘ parent)).sum:ℝ) ≤
        3*(ordinaryMagnitudeBound hubs.card 0:ℝ) * (removedHubLeaves G heavy).card := by
  classical
  let weight (u : V) := if u ∈ heavy then (directLeavesFinset G u).card else 0
  obtain ⟨r,K,R,mag,hKeep,hR,hMag,hRank,hOrder⟩ :=
    exists_ordinary_fixed_labelling hG hg hHubs hHeavy hChild initial weight (fun u hu => by simp [weight,hu])
  let I := Fintype.card {u : V // u ∉ hubs}
  let P := K.grouped
  let atRank (ℓ : ℕ) (h : ℓ ∈ Finset.Icc 1 I) := r.symm ⟨ℓ,h⟩
  let pool (ℓ : ℕ) : Finset V :=
    if h : ℓ ∈ Finset.Icc 1 I then
      if (atRank ℓ h).val ∈ heavy then directLeavesFinset G (atRank ℓ h).val else ∅
    else ∅
  have hPool (ℓ : ℕ) (h : ℓ ∈ Finset.Icc 1 I) :
      pool ℓ = if (atRank ℓ h).val ∈ heavy then directLeavesFinset G (atRank ℓ h).val else ∅ := by
    unfold pool
    rw [dif_pos h]
  have hWeight (w : {u : V // u ∉ hubs}) :
      (pool (r w).val).card = weight w.val := by
    rw [hPool _ (r w).property]
    by_cases hw : w.val ∈ heavy <;> simp [atRank,weight,hw]
  have hEmpty (ℓ : ℕ) (h : ℓ ∉ Finset.Icc 1 I) : pool ℓ = ∅ := by
    unfold pool
    rw [dif_neg h]
  have hDis (a b : ℕ) (hn : a ≠ b) : Disjoint (pool a) (pool b) := by
    by_cases ha : a ∈ Finset.Icc 1 I
    · by_cases hb : b ∈ Finset.Icc 1 I
      · rw [hPool a ha,hPool b hb]
        split_ifs <;> try simp
        exact directLeavesFinset_disjoint (fun h => hn (congrArg Subtype.val
          (r.symm.injective (Subtype.ext h))))
      · rw [hEmpty b hb]; simp
    · rw [hEmpty a ha]; simp
  let C := ordinaryMagnitudeBound hubs.card 0
  let atWeight (a : ℕ) := (pool (max a 1)).card
  have hRankWeight {a b : ℕ} (ha : a ∈ Finset.Icc 1 I) (hb : b ∈ Finset.Icc 1 I) (hab : a ≤ b) :
      (pool b).card ≤ (pool a).card := by
    have hA : r (atRank a ha) = ⟨a,ha⟩ := r.apply_symm_apply _
    have hB : r (atRank b hb) = ⟨b,hb⟩ := r.apply_symm_apply _
    have h := hOrder (atRank a ha) (atRank b hb) (hA.symm ▸ hB.symm ▸ hab)
    simpa only [hA,hB] using (hWeight (atRank b hb)).trans_le (h.trans_eq (hWeight (atRank a ha)).symm)
  have hMono : Antitone atWeight := by
    intro a b hab
    have hh : max a 1 ≤ max b 1 := max_le_max_right 1 hab
    by_cases hb : max b 1 ∈ Finset.Icc 1 I
    · exact hRankWeight (Finset.mem_Icc.mpr ⟨le_max_right _ _,hh.trans (Finset.mem_Icc.mp hb).2⟩) hb hh
    · simp [atWeight,hEmpty _ hb]
  have hSingle (a : ℕ) (ha : a ∈ K.exceptions) : pool a = ∅ := by
    by_cases hb : a ∈ Finset.Icc 1 I
    · have he : r (atRank a hb) = ⟨a,hb⟩ := r.apply_symm_apply _
      have hEx : (r (atRank a hb)).val ∈ K.exceptions := he.symm ▸ ha
      have hNo : (atRank a hb).val ∉ heavy := by
        rcases ((K.forcedSingles _).mp hEx).2 with h|h
        · exact fun _ => (atRank a hb).property (h.symm ▸ hg)
        · exact (Finset.mem_sdiff.mp h).2
      rw [hPool _ hb,if_neg hNo]
    · exact hEmpty _ hb
  have hFirst (q : P.pairs) : q.val.1 ∈ Finset.Icc 1 I := P.first_rank_mem q
  have hOwner (q : P.pairs) : P.owner (r (atRank q.val.1 (hFirst q))) = q := by
    apply (P.owner_eq_iff _ _).mpr
    exact Or.inl (by simp [atRank])
  let magnitude (a : ℕ) : ℤ :=
    if h : a ∈ Finset.Icc 1 I then
      if (atRank a h).val ∈ fixed then mag (P.owner ⟨a,h⟩) else 1
    else 1
  have hMagnitude (q : P.pairs) :
      1 ≤ magnitude q.val.1 ∧ magnitude q.val.1 ≤ (C*q.val.1 : ℕ) := by
    have hA : (1:ℤ) ≤ (C*q.val.1 : ℕ) := by
      have h := (Finset.mem_Icc.mp (hFirst q)).1
      have hC : 0 < C := by unfold C ordinaryMagnitudeBound; positivity
      exact_mod_cast Nat.mul_pos hC (by omega : 0 < q.val.1)
    unfold magnitude
    rw [dif_pos (hFirst q)]
    split_ifs with hh
    · have hOwn : P.owner ⟨q.val.1,hFirst q⟩ = q := (P.owner_eq_iff _ _).mpr (Or.inl rfl)
      rw [hOwn]
      exact hMag q ⟨atRank _ (hFirst q),hh,hOwner q⟩
    · exact ⟨le_rfl,hA⟩
  have hLeft (q : P.pairs) (v : V) (hv : v ∈ pool q.val.1) :
      (R.label ∘ parent) v = magnitude q.val.1 := by
    have h₁ := hFirst q
    let u := atRank q.val.1 h₁
    have hu : u.val ∈ heavy := by
      by_contra h
      simpa [hPool _ h₁,u,h] using hv
    have hf := hHeavy hu
    have hLeaf : IsLeafAt G v u.val := by
      rw [hPool _ h₁,if_pos hu] at hv
      exact mem_directLeavesFinset.mp hv
    have hs : P.sign (r u) = 1 := P.sign_first _ q (by simp [u,atRank])
    have hO : P.owner ⟨q.val.1,h₁⟩ = q := (P.owner_eq_iff _ _).mpr (Or.inl rfl)
    change R.label (parent v) = _
    rw [hParent _ _ hLeaf hu]
    change R.label u.val = _
    rw [hR u hf,hs,hOwner q,one_mul]
    unfold magnitude
    rw [dif_pos h₁,if_pos hf,hO]
  have hRight (q : P.pairs) (v : V) (hv : v ∈ pool q.val.2) :
      (R.label ∘ parent) v = -magnitude q.val.1 := by
    have h₂ : q.val.2 ∈ Finset.Icc 1 I := by
      by_contra h
      simpa [hEmpty _ h] using hv
    let u := atRank q.val.2 h₂
    have hu : u.val ∈ heavy := by
      by_contra h
      simpa [hPool _ h₂,u,h] using hv
    have hf := hHeavy hu
    have hLeaf : IsLeafAt G v u.val := by
      rw [hPool _ h₂,if_pos hu] at hv
      exact mem_directLeavesFinset.mp hv
    have hI := P.rankBounds q.val q.property
    have h₁ := hFirst q
    have hPool₁ : 0 < (pool q.val.1).card :=
      (Finset.card_pos.mpr ⟨v,hv⟩).trans_le (hRankWeight h₁ h₂ hI.2.1.le)
    have hF₁ : (atRank q.val.1 h₁).val ∈ fixed := by
      by_contra hn
      have hh : (atRank q.val.1 h₁).val ∉ heavy := fun h => hn (hHeavy h)
      simpa [hPool _ h₁,hh] using hPool₁
    have hs : P.sign (r u) = -1 := P.sign_second _ q (by simp [u,atRank])
    have hO : P.owner (r u) = q := (P.owner_eq_iff _ _).mpr (Or.inr (by simp [u,atRank]))
    have hO₁ : P.owner ⟨q.val.1,h₁⟩ = q := (P.owner_eq_iff _ _).mpr (Or.inl rfl)
    change R.label (parent v) = _
    rw [hParent _ _ hLeaf hu]
    change R.label u.val = _
    rw [hR u hf,hs,hO,neg_mul,one_mul]
    unfold magnitude
    rw [dif_pos h₁,if_pos hF₁,hO₁]
  have hAbs (v : V) (hv : v ∈ fixed) (hn : v ∉ hubs) : |R.label v| ≤ (C*fixed.card : ℕ) := by
    let u : {u : V // u ∉ hubs} := ⟨v,hn⟩
    let q := P.owner (r u)
    obtain ⟨hm₁,hm₂⟩ := hMag q ⟨u,hv,rfl⟩
    have hq := P.owner_contains (r u)
    have hp := (P.rankBounds q.val q.property).2.1
    have hBound : q.val.1 ≤ fixed.card := by
      have hh := hRank u hv
      change q.val.1 = (r u).val ∨ q.val.2 = (r u).val at hq
      omega
    change |R.label u.val| ≤ _
    rw [hR u hv,abs_mul,show |P.sign (r u)| = 1 by rcases P.sign_unit (r u) with h|h <;> simp [h],
      one_mul,abs_of_nonneg (by omega : 0 ≤ mag q)]
    exact hm₂.trans (by exact_mod_cast Nat.mul_le_mul_left C hBound)
  let shifts := P.unmatchedChildrenShifts (fun a => (pool a).card) (P.leafPack pool) magnitude
  obtain ⟨hShift,hMatch⟩ := P.packed_leaf_graph_shifts pool magnitude (R.label ∘ parent) hLeft hRight
  obtain ⟨hInv,hKeys⟩ := P.packed_leaf_inventory pool hEmpty hDis
  have hCover (v : V) : v ∈ P.unmatchedLeaves pool ++ P.matchedLeaves pool ↔
      ∃ u ∈ heavy, IsLeafAt G v u := by
    rw [hInv.mem_iff,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hv⟩
      have hA := Finset.mem_toList.mp ha
      have hLeaf := Finset.mem_toList.mp hv
      rw [hPool _ hA] at hLeaf
      split_ifs at hLeaf with h
      · exact ⟨_,h,mem_directLeavesFinset.mp hLeaf⟩
      · exact (Finset.notMem_empty _ hLeaf).elim
    · rintro ⟨u,hu,hLeaf⟩
      have hNotHub := fun hh => Finset.disjoint_left.mp hNoHub hu hh
      let w : {u : V // u ∉ hubs} := ⟨u,hNotHub⟩
      have hRk := (r w).property
      refine ⟨(r w).val,Finset.mem_toList.mpr hRk,Finset.mem_toList.mpr ?_⟩
      rw [hPool _ hRk]
      simpa [atRank,w,hu] using mem_directLeavesFinset.mpr hLeaf
  have hPosShift : ∀ a ∈ shifts, 0 < a := by
    intro a ha
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp ha
    have hP := P.rankBounds q.val q.property
    have hO : (pool q.val.2).card ≤ (pool q.val.1).card := by
      have hr := hMono hP.2.1.le
      simpa only [atWeight,max_eq_left hP.1,max_eq_left (hP.1.trans hP.2.1.le)] using hr
    exact (P.leafPack pool q).unmatchedShifts_pos hO
      (lt_of_lt_of_le Int.zero_lt_one (hMagnitude q).1) a hq
  have hBoundMatch : ∀ a ∈ P.matchedMagnitudes pool magnitude, 0 < a ∧ a ≤ (C*fixed.card : ℕ) := by
    intro a ha
    obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp ha
    obtain ⟨hNon,hA⟩ := List.mem_replicate.mp hq
    have hPoolL : (P.leafPack pool q).packing.pairs.length ≤ (pool q.val.1).card := by
      have h := (P.leafPack pool q).packing.left_perm.length_eq
      simpa [leafPack] using (show (P.leafPack pool q).packing.pairs.length ≤ (P.leafPack pool q).left.length by
        simp only [List.length_append,List.length_map] at h
        omega)
    have h₁ := hFirst q
    have hU : (atRank q.val.1 h₁).val ∈ heavy := by
      by_contra! hn
      rw [hPool _ h₁,if_neg hn,Finset.card_empty] at hPoolL
      omega
    have hRk := hRank (atRank q.val.1 h₁) (hHeavy hU)
    have he : (r (atRank q.val.1 h₁)).val = q.val.1 := by simp [atRank]
    rw [he] at hRk
    subst a
    exact ⟨lt_of_lt_of_le Int.zero_lt_one (hMagnitude q).1,
      (hMagnitude q).2.trans (by exact_mod_cast Nat.mul_le_mul_left C hRk)⟩
  have hSums : ∑ rnk ∈ Finset.Ico 1 (I+1), (atWeight rnk : ℝ) ≤ (removedHubLeaves G heavy).card := by
    have hLists := hInv.length_eq
    have hPerm := (List.perm_ext_iff_of_nodup (hInv.nodup_iff.mp hKeys)
      (removedHubLeaves G heavy).nodup_toList).mpr (fun v => by
        rw [← hInv.mem_iff,hCover]
        simp [removedHubLeaves])
    have hLength := hPerm.length_eq
    rw [List.length_flatMap,Finset.length_toList] at hLength
    have hEq := Finset.sum_map_toList (Finset.Icc 1 I) (fun a => (pool a).card)
    simp only [Finset.length_toList] at hLength
    have hLo : Finset.Ico 1 (I+1) = Finset.Icc 1 I := by ext a; simp
    rw [hLo]
    have hWeights : ∑ rnk ∈ Finset.Icc 1 I, (atWeight rnk : ℝ) =
        (∑ rnk ∈ Finset.Icc 1 I, (pool rnk).card : ℕ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun a ha => by rw [show atWeight a = (pool a).card from
        by simp [atWeight,max_eq_left (Finset.mem_Icc.mp ha).1]])
    rw [hWeights]
    exact_mod_cast ((hEq.symm.trans hLength).le)
  have hSum : (shifts.sum : ℝ) ≤ 3*(C:ℝ)*(removedHubLeaves G heavy).card := by
    have hEq := P.unmatchedChildrenShifts_sum (fun a => (pool a).card) (P.leafPack pool) magnitude
    have hR : (shifts.sum : ℝ) =
      ∑ q ∈ P.pairs, (magnitude q.1:ℝ)*((atWeight q.1:ℝ)-atWeight q.2) := by
      rw [hEq]
      push_cast
      exact Finset.sum_congr rfl (fun q hq => by
        have hq₁ := P.rankBounds q hq
        simp only [atWeight,max_eq_left hq₁.1,max_eq_left (hq₁.1.trans hq₁.2.1.le)])
    rw [hR]
    have hCap : ∀ q ∈ P.pairs, (magnitude q.1:ℝ) ≤ (C:ℝ)*q.1 := by
      intro q hq
      exact_mod_cast (hMagnitude ⟨q,hq⟩).2
    have hAnt : Antitone (fun a => (atWeight a:ℝ)) := by
      intro a b h
      change (atWeight b:ℝ) ≤ (atWeight a:ℝ)
      exact_mod_cast hMono h
    have hLast : (atWeight (I+1) : ℝ) = 0 := by
      have he : max (I+1) 1 = I+1 := by omega
      simp [atWeight,he,hEmpty (I+1) (by simp)]
    have hEx : ∀ a ∈ K.exceptions, (atWeight a : ℝ) = 0 := by
      intro a ha
      by_cases h : a = 0
      · subst a
        have hPair : (0,I+1) ∈ P.pairs := (P.source _).mpr (Or.inr ⟨ha,rfl⟩)
        have hR := (P.rankBounds _ hPair).1
        omega
      · have he : max a 1 = a := max_eq_left (Nat.pos_of_ne_zero h)
        change ((pool (max a 1)).card : ℝ) = 0
        rw [he,hSingle a ha,Finset.card_empty,Nat.cast_zero]
    have hBound := P.weighted_surplus_zero_exceptions (fun a => (atWeight a:ℝ)) (fun a => magnitude a)
      hAnt hLast hEx (show (0:ℝ) ≤ C by positivity) hCap
    have hBound' : (∑ q ∈ P.pairs, (magnitude q.1:ℝ)*((atWeight q.1:ℝ)-atWeight q.2)) ≤ 3*(C:ℝ)*∑ a ∈ Finset.Ico 1 (I+1), (atWeight a:ℝ) := by
      simpa only [Fintype.card_option,Fintype.card_fin,Nat.reduceAdd,Nat.cast_ofNat] using hBound
    exact hBound'.trans (mul_le_mul_of_nonneg_left hSums (by positivity))
  change (P.unmatchedLeaves pool).map (R.label ∘ parent) = shifts at hShift
  rw [← hShift] at hPosShift hSum
  exact ⟨R,⟨P.unmatchedLeaves pool,P.matchedLeaves pool,P.matchedMagnitudes pool magnitude,
    hKeys,hCover,hMatch,hPosShift,C*fixed.card,hBoundMatch⟩,hKeep,hAbs,rfl,hSum⟩

end Lax902677Proofs.Compact

end

/-! ## Initial Ordinary Table -/

section

/-! Perform the first complete graph phase on any selected fixed trunk
set. Its rows consist of the fixed nonleaves and the unmatched heavy-leaf
chain, and it prepares every distinct repair request. -/

namespace Lax902677Proofs.Compact.HubProfile

open RankedAffine
open scoped BigOperators Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem heavy_disjoint_hubs (i L : ℕ) : Disjoint (p.heavy i L) (p.hubVertices i) :=
  Finset.disjoint_left.mpr (fun _ hv hh => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hh)

theorem heavy_leaf_offHub (i L : ℕ) {v u : Fin (n i)} (hu : u ∈ p.heavy i L) (hv : IsLeafAt (G i) v u) :
    v ∈ p.offHubVertices i := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rintro h
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
  have hEq : p.hubs i j = u := hv.2 _ (mem_directLeavesFinset.mp hj).1
  exact Finset.disjoint_left.mp (p.heavy_disjoint_hubs i L) hu
    (hEq ▸ Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem removed_heavy_leaves_bound (i L : ℕ) :
    (removedHubLeaves (G i) (p.heavy i L)).card ≤ (p.offHubVertices i).card :=
  Finset.card_le_card (fun _ h => by
    obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.mp h
    exact p.heavy_leaf_offHub i L hu (mem_directLeavesFinset.mp hv))

noncomputable def orientationChild (i : ℕ) (hT : (G i).IsTree) (g : Fin (n i)) :
    (G i).edgeSet → Fin (n i) :=
  fun e => ((RootedOrientation.ofTree hT g).edgeEquiv hT).symm e |>.val

theorem orientationChild_mem (i : ℕ) (hT : (G i).IsTree) (g : Fin (n i)) (e : (G i).edgeSet) :
    orientationChild i hT g e ∈ e.val := by
  let O := RootedOrientation.ofTree hT g
  let v := (O.edgeEquiv hT).symm e
  have h : O.edgeFromChild v = e := (O.edgeEquiv hT).apply_symm_apply e
  change v.val ∈ e.val
  rw [← h]
  exact Sym2.mem_iff.mpr (Or.inl rfl)

structure InitialOrdinaryTable (i L : ℕ) (hT : (G i).IsTree) (rootIndex : Fin p.count)
    (fixed : Finset (Fin (n i))) (hubShift : Fin p.count → ℤ) (bound pairBound : ℤ) where
  rows : PartialRows (ParentDepth.ofTree hT (p.hubs i rootIndex)).parent (p.hubs i rootIndex)
  requests : FixedRepair.Requests rows
  unmatched : List (Fin (n i))
  matched : List (Fin (n i))
  pairShifts : List ℤ
  balanced : rows.Balanced 0
  use : ∀ v, v ∈ rows.used ↔ v ∈ fixed ∨ v ∈ unmatched
  hubValues : ∀ j, rows.value (p.hubs i j) = hubShift j
  pairKeys : (unmatched ++ matched).Nodup
  pairInventory : ∀ v, v ∈ unmatched ++ matched ↔ ∃ u ∈ p.heavy i L, IsLeafAt (G i) v u
  pairValues : matched.map (rows.value ∘ (ParentDepth.ofTree hT (p.hubs i rootIndex)).parent) =
    (pairShifts.map (fun a => [a,-a])).flatten
  pairMagnitude : ∀ a ∈ pairShifts, 0 < a ∧ a ≤ pairBound
  repairCount : requests.claims.length ≤ fixed.card+1
  repairMagnitude : ∀ A ∈ requests.claims, |A.output| ≤ bound ∧ |A.input| ≤ bound
  rowMagnitude : ∀ a ∈ rows.rows.map Prod.snd, |a| ≤ bound
  temporary : rows.temporary = fixed.erase (p.hubs i rootIndex) ∪ unmatched.toFinset
  restorations : ∀ v, (∃ A ∈ requests.claims, v ∈ A.edges) ↔
    v ∈ FixedRepair.sites (ParentDepth.ofTree hT (p.hubs i rootIndex)).parent (p.hubs i rootIndex) fixed ∨
      v ∈ unmatched

theorem exists_initial_ordinary_table (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (hG : p.hubs i j ∈ skeletonVertices (G i)) (fixed : Finset (Fin (n i)))
    (hFixed : fixed ⊆ p.coreVertices i) (hContains : p.distinguished i L ⊆ fixed)
    (initial : RankedPartial (p.hubs i j) (orientationChild i hT (p.hubs i j))
      (p.hubVertices i) (p.hubVertices i) ∅)
    (C : ℕ) (hC : ∀ j', |initial.label (p.hubs i j')| ≤ (C:ℤ)) :
    let h := (p.offHubVertices i).card
    let B := (ordinaryMagnitudeBound p.count 0+C : ℕ)
    Nonempty (InitialOrdinaryTable p i L hT j fixed (initial.label ∘ p.hubs i)
      (((5*B)*h+1 : ℕ):ℤ) ((B*h : ℕ):ℤ)) := by
  classical
  intro h B
  let root := p.hubs i j
  let D := ParentDepth.ofTree hT root
  let O := RootedOrientation.ofTree hT root
  have hg : root ∈ p.hubVertices i := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hHubs : p.hubVertices i ⊆ fixed := fun _ hv => hContains (Finset.mem_union_left _ hv)
  have hHeavy : p.heavy i L ⊆ fixed := fun _ hv => hContains (Finset.mem_union_right _ hv)
  have hRoot := hHubs hg
  have hSize : fixed.card ≤ h := Finset.card_le_card (hFixed.trans (p.core_subset_offHub i))
  have hPos : 1 ≤ h := Finset.card_pos.mpr ⟨root,p.core_subset_offHub i (hFixed hRoot)⟩
  obtain ⟨R,leaves,hKeep,hMagnitude,hPairMagnitude,hSum⟩ := exists_heavy_leaf_plan hT.isAcyclic hg
    hHubs hHeavy (p.heavy_disjoint_hubs i L) (orientationChild_mem i hT root)
    D.parent (fun u v hv _ => parent_of_direct_leaf i hT hG (mem_directLeavesFinset.mpr hv)) initial
  have hLeafShape (v : Fin (n i)) (hv : v ∈ leaves.unmatched ++ leaves.matched) :
      v ∉ fixed ∧ D.parent v ∈ fixed := by
    obtain ⟨u,hu,hv⟩ := (leaves.covers v).mp hv
    refine ⟨fun h => leaf_outside_skeleton hv ((p.core_mem_iff i v).mp (hFixed h)),?_⟩
    rw [parent_of_direct_leaf i hT hG (mem_directLeavesFinset.mpr hv)]
    exact hHeavy hu
  have hMag (v : Fin (n i)) (hv : v ∈ fixed) : |R.label v| ≤ (B*h : ℕ) := by
    by_cases hV : v ∈ p.hubVertices i
    · obtain ⟨j',_,rfl⟩ := Finset.mem_map.mp hV
      rw [hKeep _ hV]
      have hm : C ≤ B*h := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hPos)
      exact (hC j').trans (Int.ofNat_le.mpr hm)
    · have hh := hMagnitude v hv hV
      rw [p.hubVertices_card] at hh
      exact hh.trans (by exact_mod_cast Nat.mul_le_mul (Nat.le_add_right _ _) hSize)
  let parent := D.parent
  let chainShifts := leaves.unmatched.map (R.label ∘ parent)
  obtain ⟨start,S,hInitial,hBal,hDom,hCount,hRestore,hBounds,hSpan,hTemp⟩ :=
    FixedRepair.prepare_claims R hRoot O (fun v => ParentDepth.ofTree_parent_eq hT v.property)
      leaves.unmatched (List.nodup_append.mp leaves.keys).1
      (fun v hv => (hLeafShape v (List.mem_append_left _ hv)).1)
      (fun v hv => (hLeafShape v (List.mem_append_left _ hv)).2)
      leaves.positiveUnmatched (B*h : ℕ) (by positivity) hMag
  have hChainBound : chainShifts.sum ≤ 3*((B*h:ℕ):ℤ) := by
    have hh := p.removed_heavy_leaves_bound i L
    rw [p.hubVertices_card] at hSum
    have hC' : (ordinaryMagnitudeBound p.count 0 : ℝ) ≤ B := by
      exact_mod_cast Nat.le_add_right (ordinaryMagnitudeBound p.count 0) C
    have hH : ((removedHubLeaves (G i) (p.heavy i L)).card : ℝ) ≤ h := by exact_mod_cast hh
    have hM := mul_le_mul hC' hH (by positivity) (by positivity)
    have hReal : (chainShifts.sum:ℝ) ≤ 3*((B*h:ℕ):ℝ) := by
      rw [Nat.cast_mul]
      change (chainShifts.sum:ℝ) ≤ _ at hSum
      linarith only [hSum,hM]
    exact_mod_cast hReal
  have hBound : 2*((B*h:ℕ):ℤ)+1+chainShifts.sum ≤ (((5*B)*h+1 : ℕ):ℤ) := by
    push_cast at hChainBound ⊢
    linarith
  have hPairB : leaves.magnitudeBound ≤ ((B*h:ℕ):ℤ) := by
    rw [hPairMagnitude,p.hubVertices_card]
    exact_mod_cast Nat.mul_le_mul (Nat.le_add_right _ _) hSize
  have hValue (v : Fin (n i)) (hv : v ∈ fixed) : start.value v = R.label v :=
    (hInitial _ ((fixedRows_used R hRoot parent v).mpr hv)).2.trans (fixedRows_value R hRoot parent hv)
  have hPairs : leaves.matched.map (start.value ∘ parent) = (leaves.magnitudes.map (fun a => [a,-a])).flatten := by
    rw [← leaves.matchedShifts]
    exact List.map_congr_left (fun v hv => hValue _ (hLeafShape v (List.mem_append_right _ hv)).2)
  refine ⟨⟨start,S,leaves.unmatched,leaves.matched,leaves.magnitudes,hBal,hDom,?_,leaves.keys,
    leaves.covers,hPairs,?_,hCount,?_,?_,hTemp,hRestore⟩⟩
  · intro j'
    have hIn : p.hubs i j' ∈ p.hubVertices i := Finset.mem_map.mpr ⟨j',Finset.mem_univ _,rfl⟩
    exact (hValue _ (hHubs hIn)).trans (hKeep _ hIn)
  · intro a ha
    exact ⟨(leaves.magnitudesBounds a ha).1,(leaves.magnitudesBounds a ha).2.trans hPairB⟩
  · intro A hA
    exact ⟨(hBounds A hA).1.trans hBound,(hBounds A hA).2.trans hBound⟩
  · intro a ha
    exact (hSpan a ha).trans hBound

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Ordinary Domain -/

section

/-! The active vertex set omits just the paired heavy leaves and the
direct hub leaves. Every active vertex outside the light part is already
in the initial unmatched chain. -/

namespace Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

noncomputable def active : Finset (Fin (n i)) := p.offHubVertices i \ tab.matched.toFinset

theorem active_subset : tab.active ⊆ p.offHubVertices i := Finset.sdiff_subset

theorem pairs_outside_light (hg : p.hubs i j ∈ skeletonVertices (G i)) {v : Fin (n i)}
    (hv : v ∈ tab.unmatched ++ tab.matched) :
    v ∉ p.lightAmbient i L (g := p.hubs i j) hT := by
  obtain ⟨u,hu,hl⟩ := (tab.pairInventory v).mp hv
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact leaf_outside_skeleton hl ((p.core_mem_iff i _).mp h)
  · have hp := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2
    rw [parent_of_direct_leaf i hT hg (mem_directLeavesFinset.mpr hl)] at hp
    exact hp (Finset.mem_union_right _ hu)

theorem light_active (hg : p.hubs i j ∈ skeletonVertices (G i)) :
    p.lightAmbient i L (g := p.hubs i j) hT ⊆ tab.active := by
  intro v hv
  exact Finset.mem_sdiff.mpr ⟨p.lightAmbient_subset_offHub i L hT hg hv,fun he =>
    tab.pairs_outside_light hg (List.mem_append_right _ (List.mem_toFinset.mp he)) hv⟩

theorem active_mem (hg : p.hubs i j ∈ skeletonVertices (G i)) {v : Fin (n i)} (hv : v ∈ tab.active) :
    v ∈ p.lightAmbient i L (g := p.hubs i j) hT ∨ v ∈ tab.unmatched := by
  by_cases hc : v ∈ p.coreVertices i
  · exact Or.inl (Finset.mem_union_left _ hc)
  obtain ⟨hl,hp⟩ := p.parent_leaf i hT hg hc
  let u := (ParentDepth.ofTree hT (p.hubs i j)).parent v
  by_cases h : u ∈ p.distinguished i L
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨k,_,he⟩ := Finset.mem_map.mp h
      have hLeaf : IsLeafAt (G i) v (p.hubs i k) := he.symm ▸ (show IsLeafAt (G i) v u from hl)
      exact ((Finset.mem_sdiff.mp (tab.active_subset hv)).2 (Finset.mem_biUnion.mpr
        ⟨k,Finset.mem_univ _,mem_directLeavesFinset.mpr hLeaf⟩)).elim
    · have hPair := (tab.pairInventory v).mpr ⟨_,h,hl⟩
      exact Or.inr ((List.mem_append.mp hPair).resolve_right (fun hm =>
        (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr hm)))
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩,Finset.mem_sdiff.mpr ⟨hp,h⟩⟩))

theorem rows_active (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hFixed : fixed ⊆ p.coreVertices i) : ∀ v ∈ tab.rows.used, v ∈ tab.active := by
  intro v hv
  rcases (tab.use v).mp hv with h|h
  · exact tab.light_active hg (Finset.mem_union_left _ (hFixed h))
  · obtain ⟨u,hu,hl⟩ := (tab.pairInventory _).mp (List.mem_append_left _ h)
    exact Finset.mem_sdiff.mpr ⟨p.heavy_leaf_offHub _ _ hu hl,fun he =>
      (List.nodup_append.mp tab.pairKeys).2.2 _ h _ (List.mem_toFinset.mp he) rfl⟩

theorem fresh_in_light (hg : p.hubs i j ∈ skeletonVertices (G i)) {v : Fin (n i)}
    (hv : v ∈ p.lightAmbient i L (g := p.hubs i j) hT \ fixed) : v ∉ tab.rows.used := by
  intro h
  obtain ⟨hl,hf⟩ := Finset.mem_sdiff.mp hv
  exact tab.pairs_outside_light hg (List.mem_append_left _ (((tab.use v).mp h).resolve_left hf)) hl

theorem active_parent (hg : p.hubs i j ∈ skeletonVertices (G i))
    {v : Fin (n i)} (hv : v ∈ tab.active) :
    (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ tab.active := by
  rcases tab.active_mem hg hv with hl|hu
  · exact tab.light_active hg (p.lightAmbient_parent _ _ hT hg hl)
  · obtain ⟨u,hh,hLeaf⟩ := (tab.pairInventory v).mp (List.mem_append_left _ hu)
    rw [parent_of_direct_leaf i hT hg (mem_directLeavesFinset.mpr hLeaf)]
    exact tab.light_active hg (Finset.mem_union_left _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1)

theorem reserve_card :
    tab.requests.reserve.card ≤ fixed.card + 1 := by
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  exact tab.repairCount

theorem unrepaired_parent (hClosed : ∀ v ∈ fixed, v ≠ p.hubs i j →
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed)
    {v : Fin (n i)} (h : v ∈ tab.rows.temporary ∧ ¬ ∃ A ∈ tab.requests.claims, v ∈ A.edges) :
    (ParentDepth.ofTree hT (p.hubs i j)).parent v = p.hubs i j := by
  rw [tab.temporary,Finset.mem_union,List.mem_toFinset,tab.restorations] at h
  have hu : v ∉ tab.unmatched := fun he => h.2 (.inr he)
  obtain ⟨hn,hf⟩ := Finset.mem_erase.mp (h.1.resolve_right hu)
  by_contra he
  exact h.2 (.inl (Finset.mem_filter.mpr ⟨hf,hn,hClosed v hf hn,he⟩))

end Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

end
