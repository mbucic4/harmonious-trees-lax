import Lax902677Proofs.Core.CoreInventory
import Lax902677Proofs.Core.GraphReturnPath
import Lax902677Proofs.Core.ReservoirPathOwners
import Lax902677Proofs.Core.ReservoirSetup
import Lax902677Proofs.Core.ReservoirWalk
import Mathlib.Data.List.FinRange

/-! ## Graph Earlier -/

section

/-! Verify the common affine site table for the actual core, the corrected
return endpoints, and all physical auxiliary walk sites. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup

open GroupedRankPairs RankedAffine

variable {V Batch : Type*} [Fintype V] [DecidableEq V] [DecidableEq Batch]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q : ℤ} {I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel Q I B rank)

noncomputable abbrev CoreSites (G : SimpleGraph V) [Fintype G.edgeSet] (g : V) := keys Finset.univ (rankedEdges G g Finset.univ)

noncomputable abbrev EarlierKey (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ) :=
  (CoreSites G g) ⊕ ExtraSite exceptional doubled (Fin walk.length)

def restrictedProviderTags (doubled : Finset {v : V // v ≠ g}) (tag : ProviderTags V Batch) :
    ProviderTags doubled Batch where
  batch v := tag.batch v.val.val
  sign v := tag.sign v.val.val
  shifted v := tag.shifted v.val.val

noncomputable def graphEarlier (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) : EarlierKey (G := G) exceptional doubled walk → EarlierSite Batch :=
  Sum.elim (fun k => coreEarlierSite core.providers tag core.fixed.label k.val)
    (extraEarlierForm Q (fun v : exceptional => core.fixed.label v.val.val)
      (restrictedProviderTags doubled tag) (fun v : doubled => core.fixed.label (O.parent v.val)) (fun i => walk[i.val]))

theorem graphEarlier_core_eval [Fintype Batch] (hg : g ∈ hubs)
    (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ) (tag : ProviderTags V Batch)
    (digit values : Batch → ℤ) (k : CoreSites G g) :
    ((core.graphEarlier exceptional doubled walk tag (.inl k)).form digit).eval values =
      keyValue (coreLabel core.providers tag core.fixed.label digit values) k.val := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hRoot : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp⟩
  have hIndependent (v) (hv : v ∈ core.providers) (w) (hw : w ∈ core.providers) : ¬G.Adj v w :=
    core.independent _ (Finset.mem_insert_of_mem hv) _ (Finset.mem_insert_of_mem hw)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  exact coreEarlierSite_eval core.fixed hRoot Finset.sdiff_disjoint hIndependent tag digit values k.val (hAll.symm ▸ k.property)

theorem graphEarlier_valid_injective (hg : g ∈ hubs) (hQ : 0 < Q)
    (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (hTag : Set.InjOn tag.signature (core.providers : Set V))
    (hSign : ∀ v ∈ core.providers, tag.sign v = 1 ∨ tag.sign v = -1)
    (hException : ∀ v ∈ exceptional, v.val ∈ exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
    (hDoubled : ∀ v ∈ doubled, v.val ∈ core.providers ∧ O.parent v ≠ g)
    (hWalk : walk.Nodup) (hWalkSize : ∀ x ∈ walk, x ≤ -2 * Q ∨ x = -Q) :
    Function.Injective (core.graphEarlier exceptional doubled walk tag) ∧
      ∀ k, (core.graphEarlier exceptional doubled walk tag k).valid Q := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hUsed (v : V) (hv : v ∉ core.providers) : v ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  have hOld (v : V) (hv : v ∈ used) : v ∉ core.providers := (Finset.mem_sdiff.mp hv).2
  have hRoot : g ∈ used := hUsed g (fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp)
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hInd (u) (hu : u ∈ core.providers) (v) (hv : v ∈ core.providers) : ¬G.Adj u v :=
    core.independent u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hSmall (v : V) (hv : v ∈ used) (hne : v ≠ core.high) : |10 * core.fixed.label v| ≤ Q :=
    core.fixedSmall v (hOld v hv) hne
  have hNeighbour (v) (hv : v ∈ core.providers) (w) (hw : w ∈ used) (h : G.Adj v w) : |10 * core.fixed.label w| ≤ Q := by
    apply hSmall w hw
    intro he
    exact core.independent v (Finset.mem_insert_of_mem hv) core.high (Finset.mem_insert_self _ _) (he ▸ h)
  let old (k : CoreSites G g) := coreEarlierSite core.providers tag core.fixed.label k.val
  have hk (k : CoreSites G g) : k.val ∈ keys (used ∪ core.providers) (rankedEdges G g (used ∪ core.providers)) :=
    hAll.symm ▸ k.property
  have hOldInjective : Function.Injective old := fun a b he => Subtype.ext
    (coreEarlierSite_injective core.fixed hRoot hDisj hInd tag hTag (hk a) (hk b) he)
  have hOldValid (k : CoreSites G g) : (old k).valid Q :=
    coreEarlierSite_valid core.fixed hRoot hDisj hInd tag Q hQ.le hSign hNeighbour k.val (hk k)
  have hOldConstant (k : CoreSites G g) (z : ℤ) (he : old k = .constant z) : -2 * Q ≤ 10 * z :=
    coreEarlierSite_constant_lower core.fixed hRoot hDisj hInd tag hQ core.highValue hSmall k.val (hk k) z he
  have hOldProvider (k : CoreSites G g) b s t n (he : old k = .provider b s t n) : s = 1 ∨ s = -1 :=
    coreEarlierSite_provider_unit core.fixed hRoot hDisj hInd tag hSign k.val (hk k) b s t n he
  have hLabelInj : Set.InjOn core.fixed.label (used : Set V) := fun u hu v hv h =>
    Sum.inl.inj (core.fixed.distinct (mem_key_left.mpr hu) (mem_key_left.mpr hv) h)
  have hNonzero (v : V) (hv : v ∈ used) (hne : v ≠ g) : core.fixed.label v ≠ 0 :=
    fun he => hne (hLabelInj hv hRoot (he.trans core.fixed.zero.symm))
  have hExcUsed (v : exceptional) : v.val.val ∈ used := hUsed _ (fun hp =>
    Finset.disjoint_left.mp (core.exceptional_not_marked hg) (hException _ v.property) (Finset.mem_insert_of_mem hp))
  have hExcInj : Function.Injective (fun v : exceptional => core.fixed.label v.val.val) := fun u v he =>
    Subtype.ext (Subtype.ext (hLabelInj (hExcUsed u) (hExcUsed v) he))
  have hExcSmall (v : exceptional) : |10 * core.fixed.label v.val.val| ≤ Q ∧ core.fixed.label v.val.val ≠ 0 :=
    ⟨hSmall _ (hExcUsed v) (fun h => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
      (hException _ v.property) (Finset.mem_insert.mpr (Or.inl h))), hNonzero _ (hExcUsed v) v.val.property⟩
  have hDoubledTag : Function.Injective (restrictedProviderTags doubled tag).signature := fun u v he =>
    Subtype.ext (Subtype.ext (hTag (hDoubled _ u.property).1 (hDoubled _ v.property).1 he))
  have hDoubledParent (v : doubled) :
      |10 * core.fixed.label (O.parent v.val)| ≤ Q ∧ core.fixed.label (O.parent v.val) ≠ 0 := by
    have hv := hDoubled v.val v.property
    have hP : O.parent v.val ∈ used := hUsed _ (fun h => hInd _ hv.1 _ h (O.adjacent v.val))
    exact ⟨hNeighbour _ hv.1 _ hP (O.adjacent v.val), hNonzero _ hP hv.2⟩
  have hWalkInj : Function.Injective (fun i : Fin walk.length => walk[i.val]) := by
    intro i j h
    exact Fin.ext (hWalk.getElem_inj_iff.mp h)
  exact old_and_extra_forms hQ old hOldInjective hOldValid hOldConstant hOldProvider
    (fun v : exceptional => core.fixed.label v.val.val) hExcInj hExcSmall (restrictedProviderTags doubled tag)
    hDoubledTag (fun v => hSign _ (hDoubled _ v.property).1) (fun v : doubled => core.fixed.label (O.parent v.val))
    hDoubledParent (fun i : Fin walk.length => walk[i.val]) hWalkInj (fun i => hWalkSize _ (List.getElem_mem _))

theorem earlier_vertex_constant (tag : ProviderTags V Batch) {v : V} (hv : v ∉ core.providers) :
    coreEarlierSite core.providers tag core.fixed.label (G := G) (.inl v) = .constant (core.fixed.label v) := by
  simp [coreEarlierSite, hv]

theorem earlier_child_colour_constant (tag : ProviderTags V Batch) (v : {w : V // w ≠ g})
    (hv : v.val ∉ core.providers) (hp : O.parent v ∉ core.providers) :
    coreEarlierSite core.providers tag core.fixed.label (.inr (O.edgeFromChild v)) =
      .constant (core.fixed.label v.val + core.fixed.label (O.parent v)) := by
  let e := O.edgeFromChild v
  have hEndpoint (x : V) (h : x ∈ e.val) : x ∉ core.providers := by
    change x ∈ s(v.val, O.parent v) at h
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · exact hv
    · exact hp
  have hLeft := hEndpoint e.val.out.1 (Sym2.out_fst_mem _)
  have hRight := hEndpoint e.val.out.2 (Sym2.out_snd_mem _)
  change coreEarlierSite core.providers tag core.fixed.label (.inr e) = _
  simp only [coreEarlierSite, if_neg hLeft, if_neg hRight]
  rfl

theorem earlier_exceptional_value (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (v : exceptional) :
    core.graphEarlier exceptional doubled walk tag (.inr (.exception v)) = .constant (core.fixed.label v.val.val - Q) := rfl

theorem earlier_doubled_value (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (v : doubled) (finish : Bool) :
    core.graphEarlier exceptional doubled walk tag (.inr (.provider v finish)) =
      .provider (tag.batch v.val.val) (2 * tag.sign v.val.val) (tag.shifted v.val.val)
        (if finish then core.fixed.label (O.parent v.val) else 0) := rfl

theorem unit_slope_graphEarlier_from_core (exceptional doubled : Finset {v : V // v ≠ g}) (walk : List ℤ)
    (tag : ProviderTags V Batch) (hSign : ∀ v ∈ core.providers, tag.sign v = 1 ∨ tag.sign v = -1)
    (hDoubled : ∀ v ∈ doubled, v.val ∈ core.providers) (k : EarlierKey (G := G) exceptional doubled walk)
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : core.graphEarlier exceptional doubled walk tag k = .provider b s t n) (hUnit : s = 1 ∨ s = -1) :
    ∃ o : CoreSites G g, k = .inl o := by
  cases k with
  | inl o => exact ⟨o, rfl⟩
  | inr k =>
    cases k with
    | exception x => cases h
    | walk x => cases h
    | provider x finish =>
      have he := (EarlierSite.provider.inj h).2.1
      have hs := hSign x.val.val (hDoubled x.val x.property)
      change 2 * tag.sign x.val.val = s at he
      omega

theorem core_earlier_child_protection (hg : g ∈ hubs) (tag : ProviderTags V Batch)
    (x : {v : V // v ≠ g}) (hX : x.val ∉ core.providers) (k : CoreSites G g)
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : coreEarlierSite core.providers tag core.fixed.label k.val = .provider b s t n)
    (hAvoid : ∀ v ∈ core.providers, G.Adj v x.val → tag.batch v ≠ b) : core.fixed.label x.val ≠ n := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hRoot : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp⟩
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hIndependent (v) (hv : v ∈ core.providers) (w) (hw : w ∈ core.providers) : ¬G.Adj v w :=
    core.independent _ (Finset.mem_insert_of_mem hv) _ (Finset.mem_insert_of_mem hw)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  exact constant_child_avoids_provider_form core.fixed hRoot hDisj hIndependent tag
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hX⟩) x.property hAvoid k.val (hAll.symm ▸ k.property) h

theorem core_earlier_colour_protection (hg : g ∈ hubs) (tag : ProviderTags V Batch)
    (x : {v : V // v ≠ g}) (hX : x.val ∉ core.providers) (hP : O.parent x ∉ core.providers) (hAway : O.parent x ≠ g)
    (k : CoreSites G g) {b : Batch} {s : ℤ} {t : Bool} {n : ℤ}
    (h : coreEarlierSite core.providers tag core.fixed.label k.val = .provider b s t n) :
    core.fixed.label x.val + core.fixed.label (O.parent x) ≠ n := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  have hRoot : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp⟩
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hIndependent (v) (hv : v ∈ core.providers) (w) (hw : w ∈ core.providers) : ¬G.Adj v w :=
    core.independent _ (Finset.mem_insert_of_mem hv) _ (Finset.mem_insert_of_mem hw)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  let e := O.edgeFromChild x
  have hOwner : ∀ v ∈ e.val, v ∈ used := by
    intro v hv
    change v ∈ s(x.val, O.parent x) at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hX⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hP⟩
  have hRank := mem_rankedEdges.mp (O.child_in_rankedEdges hAway)
  have he : e ∈ rankedEdges G g used := mem_rankedEdges.mpr
    ⟨hOwner _ (Sym2.out_fst_mem _), hOwner _ (Sym2.out_snd_mem _), hRank.2.2.1, hRank.2.2.2⟩
  exact constant_colour_avoids_provider_form core.fixed hRoot hDisj hIndependent tag e he k.val (hAll.symm ▸ k.property) h

theorem exceptional_start_avoids_neighbour {x n : ℤ} (hQ : 0 < Q)
    (hx : |10 * x| ≤ Q) (hn : |10 * n| ≤ Q) : x - Q ≠ n := by
  have hx' := abs_le.mp hx
  have hn' := abs_le.mp hn
  omega

theorem walk_endpoint_avoids_neighbour {x n : ℤ} (hQ : 0 < Q)
    (hx : x ≤ -40 * Q) (hn : |10 * n| ≤ Q) : x ≠ n := by
  have hn' := abs_le.mp hn
  omega

end Lax902677Proofs.Compact.ReservoirCoreSetup

end

/-! ## Core Endpoint Keys -/

section

/-! Each actual return endpoint has a key in the common table of earlier sites. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.ProviderLayout

open RankedAffine GroupedRankPairs

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}
variable (layout : core.ProviderLayout requests shift M starts)
variable [Nonempty (Batch core layout)]

abbrev Child := {v : V // v ≠ g}

noncomputable abbrev placement : ProviderTags V (Batch core layout) := ProviderTags.fromSlots (vertexSlots core layout)

structure EndpointDomain (exceptional doubled : Finset (Child (g := g))) where
  child : Child (g := g)
  parentAway : O.parent child ≠ g
  exception : child.val ∈ core.exceptionalVertices → child ∈ exceptional
  provider : child.val ∈ core.providers → child ∈ doubled

noncomputable def coreEndpointKey {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ)
    (p : EndpointDomain core exceptional doubled) (finish : Bool) :
    EarlierKey (G := G) exceptional doubled walk :=
  if hp : p.child.val ∈ core.providers then .inr (.provider ⟨p.child, p.provider hp⟩ finish)
  else if finish then .inl ⟨.inr (O.edgeFromChild p.child), mem_key_right.mpr (O.child_in_rankedEdges p.parentAway)⟩
  else if he : p.child.val ∈ core.exceptionalVertices then .inr (.exception ⟨p.child, p.exception he⟩)
  else .inl ⟨.inl p.child.val, mem_key_left.mpr (Finset.mem_univ _)⟩

theorem coreEndpointKey_injective {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ) (finish : Bool) :
    Function.Injective (fun p : EndpointDomain core exceptional doubled => coreEndpointKey core walk p finish) := by
  classical
  intro a b h
  suffices hChild : a.child = b.child by cases a; cases b; cases hChild; rfl
  change coreEndpointKey core walk a finish = coreEndpointKey core walk b finish at h
  unfold coreEndpointKey at h
  by_cases ha : a.child.val ∈ core.providers
  · rw [dif_pos ha] at h
    by_cases hb : b.child.val ∈ core.providers
    · rw [dif_pos hb] at h
      exact congrArg Subtype.val (ExtraSite.provider.inj (Sum.inr.inj h)).1
    · rw [dif_neg hb] at h
      cases finish
      · simp only [Bool.false_eq_true, ite_false] at h
        split at h <;> cases h
      · simp only [ite_true] at h
        cases h
  · rw [dif_neg ha] at h
    by_cases hb : b.child.val ∈ core.providers
    · rw [dif_pos hb] at h
      cases finish
      · simp only [Bool.false_eq_true, ite_false] at h
        split at h <;> cases h
      · simp only [ite_true] at h
        cases h
    · rw [dif_neg hb] at h
      cases finish
      · simp only [Bool.false_eq_true, ite_false] at h
        by_cases he : a.child.val ∈ core.exceptionalVertices <;> by_cases hf : b.child.val ∈ core.exceptionalVertices
        · rw [dif_pos he, dif_pos hf] at h
          exact congrArg Subtype.val (ExtraSite.exception.inj (Sum.inr.inj h))
        · rw [dif_pos he, dif_neg hf] at h
          cases h
        · rw [dif_neg he, dif_pos hf] at h
          cases h
        · rw [dif_neg he, dif_neg hf] at h
          exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj h)))
      · simp only [ite_true] at h
        exact O.edgeFromChild_injective (Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj h)))

theorem coreEndpointKey_agrees {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ)
    (p : EndpointDomain core exceptional doubled) (hParent : O.parent p.child ∉ core.providers) (finish : Bool) :
    core.graphEarlier exceptional doubled walk (placement core layout) (coreEndpointKey core walk p finish) =
      earlierCoreEndpoint core layout p.child (decide (p.child.val ∈ core.exceptionalVertices)) finish := by
  classical
  by_cases hp : p.child.val ∈ core.providers
  · rw [coreEndpointKey, dif_pos hp, earlier_doubled_value, earlierCoreEndpoint, dif_pos hp]
    simp [placement, ProviderTags.fromSlots, hp]
  · rw [coreEndpointKey, dif_neg hp, earlierCoreEndpoint, dif_neg hp]
    cases finish
    · by_cases he : p.child.val ∈ core.exceptionalVertices
      · simp [he, earlier_exceptional_value, sub_eq_add_neg]
      · simp only [Bool.false_eq_true, ite_false, dif_neg he, decide_eq_false he, Nat.cast_zero, neg_zero, add_zero]
        exact core.earlier_vertex_constant (placement core layout) hp
    · simp only [ite_true]
      exact core.earlier_child_colour_constant (placement core layout) p.child hp hParent

theorem coreEndpointKey_ne_walk {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ)
    (p : EndpointDomain core exceptional doubled) (finish : Bool) (i : Fin walk.length) :
    coreEndpointKey core walk p finish ≠ .inr (.walk i) := by
  classical
  intro h
  unfold coreEndpointKey at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h

theorem constant_core_endpoint_data (v : Child (g := g)) (exceptional : Bool)
    (hCoeff : ((earlierCoreEndpoint core layout v exceptional false).form layout.allocation.batchDigit).coeff = 0) :
    v.val ∉ core.providers ∧
      ((earlierCoreEndpoint core layout v exceptional false).form layout.allocation.batchDigit).constant =
        core.fixed.label v.val - (if exceptional then (Q : ℤ) else 0) ∧
      ((earlierCoreEndpoint core layout v exceptional true).form layout.allocation.batchDigit).constant =
        core.fixed.label v.val + core.fixed.label (O.parent v) := by
  classical
  have hv : v.val ∉ core.providers := by
    intro hm
    let slot := vertexSlots core layout ⟨v.val, hm⟩
    rw [earlierCoreEndpoint, dif_pos hm] at hCoeff
    have he := congrFun hCoeff slot.1.1
    change (if slot.1.1 = slot.1.1 then 2 * (if slot.2 then (-1 : ℤ) else 1) else 0) = 0 at he
    cases hSide : slot.2 <;> simp [hSide] at he
  refine ⟨hv, ?_, ?_⟩ <;> simp [earlierCoreEndpoint, hv, EarlierSite.form, sub_eq_add_neg]

theorem constant_actual_core_endpoints (v : Child (g := g)) (exceptional : Bool)
    (hParent : O.parent v ∉ core.providers) (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))))
    (hEval : ∀ values : Batch core layout → ℤ,
      let x := integerLabel core layout values v.val
      let y := x + integerLabel core layout values (O.parent v)
      path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y))
    (hCoeff : path.start.coeff = 0) :
    v.val ∉ core.providers ∧
      path.start.constant = core.fixed.label v.val - (if exceptional then (Q : ℤ) else 0) ∧
      path.finish.constant = core.fixed.label v.val + core.fixed.label (O.parent v) := by
  obtain ⟨ha, hb⟩ := core_child_endpoint_forms core layout v exceptional hParent path hEval
  rw [ha] at hCoeff
  rw [ha, hb]
  exact constant_core_endpoint_data core layout v exceptional hCoeff

end Lax902677Proofs.Compact.ReservoirCoreSetup.ProviderLayout

end

/-! ## Reservoir Endpoint Table -/

section

/-! Attach the starts and ends of all prepared returns to their distinct
earlier affine sites. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable def routedChildren : Finset {v : V // v ≠ g} :=
  ((requests core seed).flatMap CoreReturnRequest.coreChildren).toFinset

noncomputable def routedExceptional : Finset {v : V // v ≠ g} :=
  (routedChildren core seed).filter (fun v => v.val ∈ core.exceptionalVertices)

noncomputable def routedDoubled : Finset {v : V // v ≠ g} :=
  (routedChildren core seed).filter (fun v => v.val ∈ core.providers)

noncomputable def coreReturnIndex (v : routedChildren core seed) : PathIndex core seed :=
  (pathOwner_core_covers core seed v.val (List.mem_toFinset.mp v.property)).choose

theorem coreReturnIndex_owner (v : routedChildren core seed) :
    pathOwner core seed (coreReturnIndex core seed v) = .inl v.val :=
  (pathOwner_core_covers core seed v.val (List.mem_toFinset.mp v.property)).choose_spec

theorem return_index_bijective (hg : g ∈ hubs) :
    Function.Bijective (Sum.elim (coreReturnIndex core seed)
      (fun j : AuxIndex core seed => (auxiliaryRequest core seed j, false))) := by
  let f := Sum.elim (coreReturnIndex core seed) (fun j : AuxIndex core seed => (auxiliaryRequest core seed j, false))
  have hOwner (a) : pathOwner core seed (f a) = Sum.map Subtype.val id a := by
    cases a with
    | inl v => exact coreReturnIndex_owner core seed v
    | inr j => exact pathOwner_auxiliary core seed j
  refine ⟨?_, ?_⟩
  · intro a b he
    have h := (hOwner a).symm.trans ((congrArg (pathOwner core seed) he).trans (hOwner b))
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  · intro i
    cases h : pathOwner core seed i with
    | inl v =>
      let x : routedChildren core seed := ⟨v, List.mem_toFinset.mpr (pathOwner_child core seed hg i v h).1⟩
      exact ⟨.inl x, pathOwner_injective core seed hg ((coreReturnIndex_owner core seed x).trans h.symm)⟩
    | inr j => exact ⟨.inr j, pathOwner_injective core seed hg ((pathOwner_auxiliary core seed j).trans h.symm)⟩

noncomputable def earlierWalk (guard : ℤ) : List ℤ :=
  reservoirWalkLeast Q guard (unmatchedShifts core seed) :: reservoirWalkSites Q guard (unmatchedShifts core seed)

noncomputable def blockAt (guard : ℤ) (j : AuxIndex core seed) : AuxiliaryBlock :=
  let e := auxiliaryEntry core seed guard (-50 * Q) j
  walkBlock guard e.1 e.2

noncomputable def auxEndpoint (guard : ℤ) (j : AuxIndex core seed) (finish : Bool) : ℤ :=
  if finish then (blockAt core seed guard j).target else (blockAt core seed guard j).source

set_option maxHeartbeats 600000 in
theorem auxiliaryEndpoint_inventory {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d) (finish : Bool) :
    Function.Injective (fun j : AuxIndex core seed => auxEndpoint core seed guard j finish) ∧
      ∀ j, auxEndpoint core seed guard j finish ∈ earlierWalk core seed guard ∧
        reservoirWalkLeast Q guard (unmatchedShifts core seed) + 20 * Q ≤ auxEndpoint core seed guard j finish ∧
        auxEndpoint core seed guard j finish ≤ -50 * Q := by
  let entries := auxiliaryEntries guard (-50 * (Q : ℤ)) (unmatchedShifts core seed)
  have hLength : (unmatched core seed).length = entries.length := by
    have h := congrArg List.length (auxiliaryEntries_shifts guard (-50 * (Q : ℤ)) (unmatchedShifts core seed))
    simpa only [entries, List.length_map, unmatchedShifts] using h.symm
  let toEntry : AuxIndex core seed ↪ Fin entries.length :=
    ⟨fun j => ⟨j.val, hLength ▸ j.isLt⟩,
      fun _ _ he => Fin.ext (congrArg (fun t : Fin entries.length => t.val) he)⟩
  let block (i : Fin entries.length) := walkBlock guard entries[i.val].1 entries[i.val].2
  have hBlocks : Function.Injective (fun i => (block i).source) ∧ Function.Injective (fun i => (block i).target) ∧
      ∀ i, let b := block i
        (b.source ∈ reservoirWalkSites Q guard (unmatchedShifts core seed) ∧
          b.target ∈ reservoirWalkSites Q guard (unmatchedShifts core seed)) ∧
        reservoirWalkLeast Q guard (unmatchedShifts core seed) + 20 * Q ≤ b.source ∧
        reservoirWalkLeast Q guard (unmatchedShifts core seed) + 20 * Q ≤ b.target ∧
        b.source ≤ -50 * (Q : ℤ) ∧ b.target ≤ -50 * (Q : ℤ) :=
    reservoirWalkBlock_indices (Q := (Q : ℤ)) hGuard (unmatchedShifts core seed) hShifts
  have hBlock (j : AuxIndex core seed) : block (toEntry j) = blockAt core seed guard j := by
    simp only [block, toEntry, blockAt, auxiliaryEntry, entries]
    rfl
  cases finish
  · refine ⟨?_, fun j => ?_⟩
    · intro j k h
      apply toEntry.injective
      apply hBlocks.1
      change (block (toEntry j)).source = (block (toEntry k)).source
      rw [hBlock, hBlock]
      exact h
    · have h := hBlocks.2.2 (toEntry j)
      dsimp only at h
      rw [hBlock] at h
      exact ⟨List.mem_cons_of_mem _ h.1.1, h.2.1, h.2.2.2.1⟩
  · refine ⟨?_, fun j => ?_⟩
    · intro j k h
      apply toEntry.injective
      apply hBlocks.2.1
      change (block (toEntry j)).target = (block (toEntry k)).target
      rw [hBlock, hBlock]
      exact h
    · have h := hBlocks.2.2 (toEntry j)
      dsimp only at h
      rw [hBlock] at h
      exact ⟨List.mem_cons_of_mem _ h.1.2, h.2.2.1, h.2.2.2.2⟩

noncomputable abbrev ActualOldKey (guard : ℤ) := EarlierKey (G := G) (routedExceptional core seed) (routedDoubled core seed)
  (earlierWalk core seed guard)

noncomputable def actualEarlier {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (guard : ℤ) : ActualOldKey core seed guard → EarlierSite (Batch core layout) :=
  core.graphEarlier (routedExceptional core seed) (routedDoubled core seed) (earlierWalk core seed guard) (placement core layout)

theorem actualEarlier_valid_injective {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d) :
    Function.Injective (actualEarlier core seed layout guard) ∧ ∀ k, (actualEarlier core seed layout guard k).valid Q := by
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hWalk := reservoirWalkSites_distinct hQi hGuard (unmatchedShifts core seed) hShifts
  refine core.graphEarlier_valid_injective hg hQi _ _ _ _ (ProviderTags.fromSlots_signature_injective _) ?_ ?_ ?_ hWalk.1 ?_
  · intro v hv
    exact ProviderTags.fromSlots_sign_unit _ hv
  · intro v h
    exact (Finset.mem_filter.mp h).2
  · intro v h
    obtain ⟨hv, hp⟩ := Finset.mem_filter.mp h
    exact ⟨hp, (parent_fixed core seed hg (List.mem_toFinset.mp hv)).2⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl (by have h := reservoirWalkLeast_le (Q := (Q : ℤ)) hGuard (unmatchedShifts core seed) hShifts; omega)
    · rcases (hWalk.2 _ hz).2 with h | ⟨i, hi, _, h⟩
      · exact Or.inl (by omega)
      · by_cases hOne : i = 1
        · exact Or.inr (by simp [h, hOne])
        · have hLow : (2 : ℤ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
          exact Or.inl (by rw [h]; exact mul_le_mul_of_nonneg_right (neg_le_neg hLow) hQi.le)

theorem actualEarlier_core_labelled {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (guard : ℤ) (values : Batch core layout → ℤ)
    (hVal : Function.Injective (fun k => ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values)) :
    let label := integerLabel core layout values
    let shared := O.rootChildren.map (label ∘ Subtype.val)
    let sources := O.otherChildren.map (label ∘ Subtype.val)
    let targets := O.otherChildren.map (O.childColour label)
    label g = 0 ∧ (∀ v ∉ core.providers, label v = core.fixed.label v) ∧
      Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      Set.range label = {x | x ∈ 0 :: shared ++ sources} ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = {x | x ∈ shared ++ targets} ∧
      (0 :: shared ++ (sources ++ targets)).Nodup := by
  have hOld : Set.InjOn (fun k : V ⊕ G.edgeSet =>
    ((coreEarlierSite core.providers (placement core layout) core.fixed.label k).form layout.allocation.batchDigit).eval values)
    (RankedAffine.keys Finset.univ (RankedAffine.rankedEdges G g Finset.univ) : Set (V ⊕ G.edgeSet)) := by
    intro a ha b hb he
    have hab := Sum.inl.inj (@hVal (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) he)
    exact congrArg Subtype.val hab
  have hLab := core.complete_core_labelled hg (placement core layout) layout.allocation.batchDigit values hOld
  rw [← integerLabel_eq_coreLabel core layout values] at hLab
  exact ⟨hLab.1, hLab.2.1, O.core_inventory hTree _ hLab.1 hLab.2.2⟩

theorem exists_actual_endpoints {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (finish : Bool) :
    ∃ key : PathIndex core seed ↪ ActualOldKey core seed guard,
      ∀ a, (if finish then (paths.path a.1 a.2).finish else (paths.path a.1 a.2).start) =
        (actualEarlier core seed layout guard (key a)).form layout.allocation.batchDigit := by
  classical
  let walk := earlierWalk core seed guard
  have hAux := auxiliaryEndpoint_inventory core seed hGuard hShifts finish
  have hWithin (j : AuxIndex core seed) : ∃ i : Fin walk.length, walk[i.val] = auxEndpoint core seed guard j finish := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hAux.2 j).1
    exact ⟨⟨i, hi⟩, he⟩
  choose index hIndex using hWithin
  let domain (v : routedChildren core seed) : EndpointDomain core (routedExceptional core seed) (routedDoubled core seed) :=
    ⟨v.val, (parent_fixed core seed hg (List.mem_toFinset.mp v.property)).2,
      fun he => Finset.mem_filter.mpr ⟨v.property, he⟩, fun hv => Finset.mem_filter.mpr ⟨v.property, hv⟩⟩
  let byOwner : (routedChildren core seed) ⊕ AuxIndex core seed → ActualOldKey core seed guard :=
    Sum.elim (fun v => coreEndpointKey core walk (domain v) finish) (fun j => .inr (.walk (index j)))
  have hOwners : Function.Injective byOwner := by
    rintro (a | a) (b | b) he
    · apply congrArg Sum.inl
      exact Subtype.ext (congrArg EndpointDomain.child (coreEndpointKey_injective core walk finish he))
    · exact (coreEndpointKey_ne_walk core walk (domain a) finish (index b) he).elim
    · exact (coreEndpointKey_ne_walk core walk (domain b) finish (index a) he.symm).elim
    · have hSame := ExtraSite.walk.inj (Sum.inr.inj he)
      exact congrArg Sum.inr (hAux.1 ((hIndex a).symm.trans ((congrArg (fun i : Fin walk.length => walk[i.val]) hSame).trans (hIndex b))))
  let owner (a : PathIndex core seed) : (routedChildren core seed) ⊕ AuxIndex core seed :=
    match h : pathOwner core seed a with
    | .inl v => .inl ⟨v, List.mem_toFinset.mpr (pathOwner_child core seed hg a v h).1⟩
    | .inr j => .inr j
  let plain : (routedChildren core seed) ⊕ AuxIndex core seed → ReturnOwner core seed := Sum.map Subtype.val id
  have hPlain (a) : plain (owner a) = pathOwner core seed a := by
    unfold owner
    split <;> rename_i _ he <;> exact he.symm
  have hInj : Function.Injective owner := fun a b he => pathOwner_injective core seed hg <|
    (hPlain a).symm.trans ((congrArg plain he).trans (hPlain b))
  refine ⟨⟨byOwner ∘ owner, hOwners.comp hInj⟩, ?_⟩
  intro a
  change _ = (actualEarlier core seed layout guard (byOwner (owner a))).form _
  have hr := (hPlain a).symm
  cases ho : owner a with
  | inl v =>
    rw [ho] at hr
    have hs := pathOwner_child core seed hg a v.val hr
    rw [show byOwner (.inl v) = coreEndpointKey core walk (domain v) finish from rfl, actualEarlier,
      coreEndpointKey_agrees core layout walk (domain v) hs.2.1 finish]
    have he := core_child_endpoint_forms core layout v.val (decide (v.val.val ∈ core.exceptionalVertices)) hs.2.1
      (paths.path a.1 a.2) (preparedPath_coreEndpoints core seed layout paths a v.val hr)
    cases finish
    · exact he.1
    · exact he.2
  | inr j =>
    rw [ho] at hr
    have hs := preparedPath_auxiliaryEndpoints core seed layout paths a j hr
    apply AffineForm.eq_of_eval_eq
    intro values
    change (if finish then (paths.path a.1 a.2).finish else (paths.path a.1 a.2).start).eval values =
      ((EarlierSite.constant walk[(index j).val]).form layout.allocation.batchDigit).eval values
    rw [hIndex]
    cases finish
    · simpa [auxEndpoint, blockAt, EarlierSite.form, AffineForm.eval] using (hs values).1
    · simpa [auxEndpoint, blockAt, EarlierSite.form, AffineForm.eval] using (hs values).2

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end

/-! ## Reservoir Core Routes -/

section

/-! At every actual core edge, the return route goes from its old colour
to its old child label. Leaf matches are the one-edge routes. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

variable {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
variable (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)

noncomputable def coreReturnPath (v : routedChildren core seed) : Path core seed layout :=
  let a := coreReturnIndex core seed v
  paths.path a.1 a.2

noncomputable def routeByChild (v : {w : V // w ≠ g}) : LeafRoute :=
  if hv : v ∈ routedChildren core seed then
    coreChildRoute core layout v (decide (v.val ∈ core.exceptionalVertices))
      (coreReturnPath core seed layout paths ⟨v, hv⟩) values
  else
    let label := integerLabel core layout values
    LeafRoute.direct (label v.val + label (O.parent v)) (label v.val)

theorem routeByChild_prepared (v : routedChildren core seed) :
    let label := integerLabel core layout values
    let route := routeByChild core seed layout paths values v.val
    let p := coreReturnPath core seed layout paths v
    let extraSites := if v.val.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
      else if v.val.val ∈ core.exceptionalVertices then [p.start.eval values] else []
    let extraShifts := if v.val.val ∈ core.providers then [label v.val.val, -label v.val.val]
      else if v.val.val ∈ core.exceptionalVertices then [(Q : ℤ)] else []
    route.source = label v.val.val + label (O.parent v.val) ∧ route.target = label v.val.val ∧
      route.interior.Perm ((p.leafRoute values).interior ++ extraSites) ∧
      (route.arrows.map (fun a => a.2 - a.1)).Perm ((p.leafRoute values).arrows.map (fun a => a.2 - a.1) ++ extraShifts) := by
  intro label route p es ed
  have he := preparedPath_coreEndpoints core seed layout paths (coreReturnIndex core seed v) v.val (coreReturnIndex_owner core seed v)
  unfold route routeByChild
  rw [dif_pos v.property]
  simpa only [p, es, ed, decide_eq_true_eq] using coreChildRoute_inventory core layout v.val
    (decide (v.val.val ∈ core.exceptionalVertices)) p values (he values)

theorem routeByChild_endpoints (v : {w : V // w ≠ g}) :
    let label := integerLabel core layout values
    let route := routeByChild core seed layout paths values v
    route.source = label v.val + label (O.parent v) ∧ route.target = label v.val := by
  intro label route
  by_cases hv : v ∈ routedChildren core seed
  · exact ⟨(routeByChild_prepared core seed layout paths values ⟨v, hv⟩).1,
      (routeByChild_prepared core seed layout paths values ⟨v, hv⟩).2.1⟩
  · exact ⟨by simp [route, routeByChild, hv, LeafRoute.direct, label], by simp [route, routeByChild, hv, LeafRoute.direct, label]⟩

theorem immediate_child_not_routed (hg : g ∈ hubs) (m : MatchedChildren {v : V // v ≠ g} Leaf)
    (hm : m ∈ matched core seed) {v : {w : V // w ≠ g}} (hv : v ∈ CoreReturnRequest.immediate m) :
    v ∉ routedChildren core seed := by
  have hNo := List.nodup_append.mp (request_inventory core seed hg).1
  intro h
  exact hNo.2.2 v (List.mem_toFinset.mp h) v (List.mem_flatMap.mpr ⟨m, hm, hv⟩) rfl

theorem core_return_coverage (hg : g ∈ hubs) :
    (((routedChildren core seed).toList.map (routeByChild core seed layout paths values)) ++
      ((matched core seed).flatMap CoreReturnRequest.immediate).map (routeByChild core seed layout paths values)).Perm
      (O.otherChildren.map (routeByChild core seed layout paths values)) := by
  classical
  let active := (requests core seed).flatMap CoreReturnRequest.coreChildren
  have hInv := request_inventory core seed hg
  have hPerm : (routedChildren core seed).toList.Perm active := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_append.mp hInv.1).1).mpr ?_
    intro v
    exact Finset.mem_toList.trans List.mem_toFinset
  rw [← List.map_append]
  exact (((hPerm.append_right _).trans hInv.2.1).map _)

theorem prepared_routes_partition (hg : g ∈ hubs) :
    let rs := (Finset.univ : Finset (RequestIndex core seed)).toList
    let route (a : PathIndex core seed) := (paths.path a.1 a.2).leafRoute values
    (((routedChildren core seed).attach.toList.map (fun v => (coreReturnPath core seed layout paths v).leafRoute values)) ++
      List.ofFn (fun j : AuxIndex core seed => (paths.path (auxiliaryRequest core seed j) false).leafRoute values)).Perm
      (rs.flatMap (fun i => [route (i, true), route (i, false)])) := by
  classical
  intro rs route
  let f := Sum.elim (coreReturnIndex core seed) (fun j : AuxIndex core seed => (auxiliaryRequest core seed j, false))
  have hF := return_index_bijective core seed hg
  let L := (routedChildren core seed).attach.toList.map (fun v => (Sum.inl v : (routedChildren core seed) ⊕ AuxIndex core seed))
  let R := List.ofFn (fun j : AuxIndex core seed => (Sum.inr j : (routedChildren core seed) ⊕ AuxIndex core seed))
  have hLR : (L ++ R).Nodup := by
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      List.nodup_ofFn_ofInjective Sum.inr_injective, ?_⟩
    intro x hx y hy he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    cases he
  have hExact (x : (routedChildren core seed) ⊕ AuxIndex core seed) : x ∈ L ++ R := by
    cases x with
    | inl v => exact List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ _)))
    | inr j => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let paired := rs.flatMap (fun i => [(i, true), (i, false)])
  have hPaired : paired.Nodup := by
    change (List.product rs [true, false]).Nodup
    exact (Finset.nodup_toList _).product (by decide)
  have hAll (a : PathIndex core seed) : a ∈ paired := by
    apply List.mem_flatMap.mpr
    refine ⟨a.1, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    rcases a with ⟨a, s⟩
    cases s <;> simp
  have hp : ((L ++ R).map f).Perm paired := by
    apply (List.perm_ext_iff_of_nodup (hLR.map hF.1) hPaired).mpr
    intro a
    refine iff_of_true ?_ (hAll a)
    obtain ⟨x, rfl⟩ := hF.2 a
    exact List.mem_map_of_mem (hExact x)
  have hFin := hp.map route
  simpa [L, R, f, route, paired, coreReturnPath, List.map_flatMap, List.map_append, List.map_map,
    List.map_ofFn, Function.comp_def] using hFin

end Lax902677Proofs.Compact.ReservoirCoreSetup.RequestSeed

end
