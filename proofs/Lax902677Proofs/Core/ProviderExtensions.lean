import Lax902677Proofs.Core.CoreForms
import Lax902677Proofs.Core.LeafRoutes
import Lax902677Proofs.Core.ProviderSlots
import Lax902677Proofs.Core.RankPartition
import Lax902677Proofs.Core.ReservoirSetup
import Lax902677Proofs.LeafMatching

/-! ## Provider Tags -/

section

/-! Give both vertices in every opposite pair their exact batch, offset and
sign. This includes the unused pairs assigned to empty batches. -/

namespace Lax902677Proofs.Compact

namespace ConsecutivePairs

variable {ranks : Finset ℕ} {last : ℕ} (plan : ConsecutivePairs ranks last)

noncomputable def pairPositionEquiv (hEven : ranks.card % 2 = 0) : plan.pairs × Bool ≃ ranks := by
  let select (a : plan.pairs × Bool) : ranks :=
    if a.2 then ⟨a.1.val.2, plan.no_tail_when_even hEven _ a.1.property⟩
    else ⟨a.1.val.1, plan.first_mem _ a.1.property⟩
  have hSelect (a : plan.pairs × Bool) : a.1.val.1 = (select a).val ∨ a.1.val.2 = (select a).val := by
    rcases a with ⟨p, side⟩
    cases side <;> simp [select]
  have hPairInjective : Function.Injective select := by
    rintro ⟨p, s⟩ ⟨q, t⟩ he
    have hp := hSelect (p, s)
    have hq := hSelect (q, t)
    rw [← he] at hq
    have hOwn := (plan.cover (select (p, s)).val (select (p, s)).property).unique
      ⟨p.property, hp⟩ ⟨q.property, hq⟩
    have hSame : p = q := Subtype.ext hOwn
    subst q
    have hStrict := plan.ascending p.val p.property
    cases s <;> cases t <;> simp [select] at he ⊢ <;> omega
  have hPairSurjective : Function.Surjective select := by
    intro r
    obtain ⟨p, ⟨hp, hr⟩, -⟩ := plan.cover r.val r.property
    rcases hr with hl | hh
    · exact ⟨(⟨p, hp⟩, false), Subtype.ext hl⟩
    · exact ⟨(⟨p, hp⟩, true), Subtype.ext hh⟩
  exact Equiv.ofBijective select ⟨hPairInjective, hPairSurjective⟩

@[simp] theorem pairPositionEquiv_first (hEven : ranks.card % 2 = 0) (p : plan.pairs) :
    (plan.pairPositionEquiv hEven (p, false)).val = p.val.1 := rfl

@[simp] theorem pairPositionEquiv_second (hEven : ranks.card % 2 = 0) (p : plan.pairs) :
    (plan.pairPositionEquiv hEven (p, true)).val = p.val.2 := rfl

end ConsecutivePairs

noncomputable def providerVertexSlots {V Batch : Type*} {providers : Finset V} {ranks : Finset ℕ} {last : ℕ}
    (rank : providers ≃ ranks) (plan : ConsecutivePairs ranks last) (hEven : ranks.card % 2 = 0)
    (slots : (Batch × Bool) ≃ plan.pairs) : providers ≃ (Batch × Bool) × Bool :=
  rank.trans ((plan.pairPositionEquiv hEven).symm.trans (slots.symm.prodCongr (Equiv.refl Bool)))

theorem providerForm_eval {Batch : Type*} [Fintype Batch] [DecidableEq Batch]
    (digit values : Batch → ℤ) (batch : Batch) (slope neighbour : ℤ) (shifted : Bool) :
    (providerForm digit batch slope shifted neighbour).eval values =
      slope * (values batch - if shifted then digit batch else 0) + neighbour := by
  cases shifted <;> simp [providerForm, singleAxis, AffineForm.eval, ite_mul] <;> ring

theorem provider_magnitude_range {Q digit value : ℤ} (hQ : 0 < Q)
    (hDigit : digit ∈ Set.Icc (-4 * Q) (6 * Q)) (hValue : value ∈ Set.Icc (8 * Q) (9 * Q)) (shifted : Bool) :
    value - (if shifted then digit else 0) ∈ Set.Icc (2 * Q) (13 * Q) := by
  obtain ⟨hdL, hdU⟩ := hDigit
  obtain ⟨hvL, hvU⟩ := hValue
  change _ ≤ value - _ ∧ value - _ ≤ _
  cases shifted <;> simp <;> omega

namespace ProviderTags

variable {V Batch : Type*} [DecidableEq V] [Nonempty Batch] {providers : Finset V}

noncomputable def fromSlots (e : providers ≃ (Batch × Bool) × Bool) : ProviderTags V Batch where
  batch v := if hv : v ∈ providers then (e ⟨v, hv⟩).1.1 else Classical.choice inferInstance
  sign v := if hv : v ∈ providers then if (e ⟨v, hv⟩).2 then -1 else 1 else 1
  shifted v := if hv : v ∈ providers then (e ⟨v, hv⟩).1.2 else false

theorem fromSlots_signature_of_mem (e : providers ≃ (Batch × Bool) × Bool) {v : V} (hv : v ∈ providers) :
    (fromSlots e).signature v = ((e ⟨v, hv⟩).1.1, (if (e ⟨v, hv⟩).2 then -1 else 1), (e ⟨v, hv⟩).1.2) := by
  simp [signature, fromSlots, hv]

theorem fromSlots_label_of_mem [Fintype Batch] [DecidableEq Batch]
    (e : providers ≃ (Batch × Bool) × Bool) {v : V} (hv : v ∈ providers) (old : V → ℤ)
    (digit values : Batch → ℤ) :
    coreLabel providers (fromSlots e) old digit values v =
      (if (e ⟨v, hv⟩).2 then -1 else 1) *
        (values (e ⟨v, hv⟩).1.1 - if (e ⟨v, hv⟩).1.2 then digit (e ⟨v, hv⟩).1.1 else 0) := by
  simp [coreLabel, hv, ProviderTags.site, EarlierSite.form, fromSlots, providerForm_eval]

theorem fromSlots_sign_unit (e : providers ≃ (Batch × Bool) × Bool) {v : V} (hv : v ∈ providers) :
    (fromSlots e).sign v = 1 ∨ (fromSlots e).sign v = -1 := by
  simp only [fromSlots, dif_pos hv]
  split <;> simp

theorem fromSlots_signature_injective (e : providers ≃ (Batch × Bool) × Bool) :
    Set.InjOn (fromSlots e).signature (providers : Set V) := by
  intro u hu v hv he
  rw [fromSlots_signature_of_mem e hu, fromSlots_signature_of_mem e hv] at he
  have hBatch := congrArg Prod.fst he
  have hShift := congrArg (fun t : Batch × ℤ × Bool => t.2.2) he
  have hSign := congrArg (fun t : Batch × ℤ × Bool => t.2.1) he
  have hSide : (e ⟨u, hu⟩).2 = (e ⟨v, hv⟩).2 := by
    change (if (e ⟨u, hu⟩).2 then (-1 : ℤ) else 1) = (if (e ⟨v, hv⟩).2 then -1 else 1) at hSign
    cases hU : (e ⟨u, hu⟩).2 <;> cases hV : (e ⟨v, hv⟩).2 <;> simp [hU, hV] at hSign ⊢
  exact congrArg Subtype.val (e.injective (Prod.ext (Prod.ext hBatch hShift) hSide))

theorem fromSlots_at_most_four [DecidableEq Batch] (e : providers ≃ (Batch × Bool) × Bool) (b : Batch) :
    (providers.filter (fun v => (fromSlots e).batch v = b)).card ≤ 4 := by
  classical
  let members := providers.filter (fun v => (fromSlots e).batch v = b)
  let pos (v : members) : (Batch × Bool) × Bool := e ⟨v.val, (Finset.mem_filter.mp v.property).1⟩
  have hBatch (v : members) : (pos v).1.1 = b := by
    have hv := Finset.mem_filter.mp v.property
    simpa [fromSlots, hv.1, pos] using hv.2
  let sides (v : members) : Bool × Bool := ((pos v).1.2, (pos v).2)
  have hInj : Function.Injective sides := by
    intro v w he
    have hShift : (pos v).1.2 = (pos w).1.2 := congrArg (fun z : Bool × Bool => z.1) he
    have hSign : (pos v).2 = (pos w).2 := congrArg (fun z : Bool × Bool => z.2) he
    have hPos : pos v = pos w := Prod.ext (Prod.ext ((hBatch v).trans (hBatch w).symm) hShift) hSign
    exact Subtype.ext (congrArg (fun z : providers => z.val) (e.injective hPos))
  have h := Fintype.card_le_of_injective sides hInj
  simpa [members, Fintype.card_prod, Fintype.card_coe] using h

end ProviderTags

end Lax902677Proofs.Compact

end

/-! ## Reservoir Providers -/

section

/-! Allocate concrete consecutive provider pairs to the digit requests of the
selected core. The graph itself determines every excluded pair. -/

namespace Lax902677Proofs.Compact

open GroupedRankPairs RankedAffine

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}

namespace ReservoirCoreSetup

variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

abbrev providerPlan := core.partition.grouped.classPairs none

noncomputable def ownerPair (v : V) : ℕ × ℕ :=
  if hv : v ∉ hubs then (core.partition.grouped.owner (rank ⟨v, hv⟩)).val else (0, 0)

noncomputable def excludedPairs (x : V) : Finset (ℕ × ℕ) :=
  adjacentProviderPairs (G := G) core.providers core.ownerPair x

theorem providerClass_even : (core.partition.classes none).card % 2 = 0 := by
  rw [core.partition.providerClass_card core.hubsDisjoint, core.providerCount]
  omega

theorem providerPlan_count : core.providerPlan.pairs.card = 24 * (I / B) := by
  rw [core.providerPlan.count, core.partition.providerClass_card core.hubsDisjoint, core.providerCount]
  omega

structure ProviderLayout (requests : Finset R) (shift : R → ℕ) (M : ℕ) (starts : R → Finset V) where
  allocation : ProviderAllocation requests shift B Q M core.providerPlan.pairs starts core.excludedPairs
  slots : allocation.CompleteSlots (12 * (I / B))

namespace ProviderLayout

variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}

noncomputable def vertexSlots (layout : core.ProviderLayout requests shift M starts) :
    core.providers ≃ (layout.allocation.Batch (12 * (I / B)) × Bool) × Bool :=
  providerVertexSlots (core.partition.providerRankEquiv core.hubsDisjoint) core.providerPlan core.providerClass_even
    layout.slots.pairAt

theorem vertexSlots_pair_owner (layout : core.ProviderLayout requests shift M starts) (v : core.providers) :
    (layout.slots.pairAt (ProviderLayout.vertexSlots core layout v).1).val = core.ownerPair v.val := by
  let pos := (core.providerPlan.pairPositionEquiv core.providerClass_even).symm
  let r := core.partition.providerRankEquiv core.hubsDisjoint v
  have he : core.providerPlan.pairPositionEquiv core.providerClass_even (pos r) = r :=
    (core.providerPlan.pairPositionEquiv core.providerClass_even).apply_symm_apply r
  let p := (pos r).1
  have hp : p.val ∈ core.partition.grouped.pairs := (core.partition.grouped.source p.val).mpr (Or.inl ⟨none, p.property⟩)
  have hNonHub : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
  let rv := rank ⟨v.val, hNonHub⟩
  have hr : r.val = rv.val := rfl
  have hOwn : core.partition.grouped.owner rv = ⟨p.val, hp⟩ := by
    apply (core.partition.grouped.owner_eq_iff rv ⟨p.val, hp⟩).mpr
    have he' : (core.providerPlan.pairPositionEquiv core.providerClass_even (p, (pos r).2)).val = rv.val :=
      (congrArg Subtype.val he).trans hr
    cases hs : (pos r).2 with
    | false => exact Or.inl (by simpa only [hs, ConsecutivePairs.pairPositionEquiv_first] using he')
    | true => exact Or.inr (by simpa only [hs, ConsecutivePairs.pairPositionEquiv_second] using he')
  have hPos : (ProviderLayout.vertexSlots core layout v).1 = layout.slots.pairAt.symm p := rfl
  rw [hPos, Equiv.apply_symm_apply, ownerPair, dif_pos hNonHub]
  exact (congrArg Subtype.val hOwn).symm

theorem vertexSlots_rank_position (layout : core.ProviderLayout requests shift M starts) (v : core.providers) :
    let pos := ProviderLayout.vertexSlots core layout v
    let pair := layout.slots.pairAt pos.1
    rankOfNonhub rank v.val = if pos.2 then pair.val.2 else pair.val.1 := by
  let p := (core.providerPlan.pairPositionEquiv core.providerClass_even).symm
    (core.partition.providerRankEquiv core.hubsDisjoint v)
  have hp : core.providerPlan.pairPositionEquiv core.providerClass_even p = core.partition.providerRankEquiv core.hubsDisjoint v :=
    (core.providerPlan.pairPositionEquiv core.providerClass_even).apply_symm_apply _
  have hNonHub : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
  change rankOfNonhub rank v.val = if p.2 then (layout.slots.pairAt (layout.slots.pairAt.symm p.1)).val.2
    else (layout.slots.pairAt (layout.slots.pairAt.symm p.1)).val.1
  rw [Equiv.apply_symm_apply, rankOfNonhub, dif_pos hNonHub]
  have hRank : (core.providerPlan.pairPositionEquiv core.providerClass_even p).val = (rank ⟨v.val, hNonHub⟩).val :=
    congrArg Subtype.val hp
  obtain ⟨pair, side⟩ := p
  cases side
  · rw [ConsecutivePairs.pairPositionEquiv_first] at hRank
    exact hRank.symm
  · rw [ConsecutivePairs.pairPositionEquiv_second] at hRank
    exact hRank.symm

theorem vertexSlots_sign (layout : core.ProviderLayout requests shift M starts) (v : core.providers) :
    (if (ProviderLayout.vertexSlots core layout v).2 then (-1 : ℤ) else 1) =
      reservoirSign core.partition.grouped hubs rank v.val := by
  let pos := ProviderLayout.vertexSlots core layout v
  let pair := layout.slots.pairAt pos.1
  have hOwner := ProviderLayout.vertexSlots_pair_owner core layout v
  have hRank := ProviderLayout.vertexSlots_rank_position core layout v
  have hNonHub : v.val ∉ hubs := fun h => Finset.disjoint_left.mp core.hubsDisjoint h v.property
  change pair.val = core.ownerPair v.val at hOwner
  rw [ownerPair, dif_pos hNonHub] at hOwner
  change rankOfNonhub rank v.val = (if pos.2 then pair.val.2 else pair.val.1) at hRank
  rw [rankOfNonhub, dif_pos hNonHub] at hRank
  rw [reservoirSign, dif_neg hNonHub, GroupedRankPairs.sign, ← hOwner]
  change (if pos.2 then (-1 : ℤ) else 1) = if (rank ⟨v.val, hNonHub⟩).val = pair.val.1 then 1 else -1
  have ha := core.providerPlan.ascending pair.val pair.property
  cases hs : pos.2
  · have hr : (rank ⟨v.val, hNonHub⟩).val = pair.val.1 := by simpa [hs] using hRank
    simp [hs, hr]
  · have hr : (rank ⟨v.val, hNonHub⟩).val = pair.val.2 := by simpa [hs] using hRank
    have hn : (rank ⟨v.val, hNonHub⟩).val ≠ pair.val.1 := by omega
    simp [hs, hn]

theorem vertexSlots_excludes_start (layout : core.ProviderLayout requests shift M starts)
    (r : requests) (side : Bool) {x : V} (hx : x ∈ starts r.val) (v : core.providers)
    (hNeighbour : v.val = x ∨ G.Adj v.val x) :
    (ProviderLayout.vertexSlots core layout v).1.1 ≠ layout.allocation.batchFor r side := by
  let pos := (ProviderLayout.vertexSlots core layout v).1
  let pair := layout.slots.pairAt pos
  have hOwner : pair.val = core.ownerPair v.val := ProviderLayout.vertexSlots_pair_owner core layout v
  have hExcluded : pair.val ∈ core.excludedPairs x := by
    rw [hOwner]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨v.property, hNeighbour⟩)
  have hAvoid := ProviderAllocation.CompleteSlots.batch_ne_of_excluded layout.allocation layout.slots r side hx pair hExcluded
  change (layout.slots.pairAt.symm (layout.slots.pairAt pos)).1 ≠ layout.allocation.batchFor r side at hAvoid
  rwa [Equiv.symm_apply_apply] at hAvoid

end ProviderLayout

theorem exists_provider_layout (requests : Finset R) (shift : R → ℕ) (M : ℕ) (starts : R → Finset V)
    {k : ℕ} (hB : 100 ≤ B) (hM : 0 < M) (hRequests : requests.card ≤ I + k)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q) (hStarts : ∀ r ∈ requests, (starts r).card ≤ 2)
    (hOrdinaryStarts : ∀ r ∈ requests, ∀ x ∈ starts r,
      x ∉ exceptionalParents Finset.univ core.providers O.totalParent B (I / B))
    (hMargin : 12 + 12 * k + 2 * (2 * Q / M + 1 + M) + 4 * batchCapacity B ≤ I / B) :
    Nonempty (core.ProviderLayout requests shift M starts) := by
  have hProviders := core.providerPlan_count
  have hExclude (r : R) (hr : r ∈ requests) (x : V) (hx : x ∈ starts r) :
      (core.excludedPairs x).card ≤ 2 + 16 * (I / B) / B :=
    adjacentProviderPairs_card O hTree core.providers core.ownerPair x (hOrdinaryStarts r hr x hx)
  obtain ⟨allocation⟩ := exists_provider_allocation requests shift core.providerPlan.pairs starts core.excludedPairs
    hB hM hRequests hShift hProviders.ge hStarts hExclude hMargin
  obtain ⟨slots⟩ := allocation.exists_complete_slots (m := 12 * (I / B)) (by omega) (by omega)
  exact ⟨⟨allocation, slots⟩⟩

theorem complete_core_labelled {Batch : Type*} [Fintype Batch] [DecidableEq Batch]
    (hg : g ∈ hubs) (tag : ProviderTags V Batch) (digit values : Batch → ℤ)
    (hDistinct : Set.InjOn (fun k : V ⊕ G.edgeSet =>
      ((coreEarlierSite core.providers tag core.fixed.label k).form digit).eval values)
      (keys Finset.univ (rankedEdges G g Finset.univ) : Set (V ⊕ G.edgeSet))) :
    let label := coreLabel core.providers tag core.fixed.label digit values
    label g = 0 ∧ (∀ v ∉ core.providers, label v = core.fixed.label v) ∧
      Set.InjOn (keyValue label) (keys Finset.univ (rankedEdges G g Finset.univ) : Set (V ⊕ G.edgeSet)) := by
  classical
  let used : Finset V := Finset.univ \ core.providers
  let label := coreLabel core.providers tag core.fixed.label digit values
  have hRoot : g ∉ core.providers := fun hp => Finset.disjoint_left.mp core.hubsDisjoint hg hp
  have hUsed : g ∈ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hRoot⟩
  have hDisj : Disjoint used core.providers := Finset.sdiff_disjoint
  have hInd (u) (hu : u ∈ core.providers) (v) (hv : v ∈ core.providers) : ¬G.Adj u v :=
    core.independent u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
  have hAll : used ∪ core.providers = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
  have hFixed (v : V) (hv : v ∉ core.providers) : label v = core.fixed.label v := by simp [label, coreLabel, hv]
  refine ⟨(hFixed g hRoot).trans core.fixed.zero, hFixed, ?_⟩
  intro k hk l hl he
  have hValue (s : V ⊕ G.edgeSet) (hs : s ∈ keys Finset.univ (rankedEdges G g Finset.univ)) :
      ((coreEarlierSite core.providers tag core.fixed.label s).form digit).eval values = keyValue label s :=
    coreEarlierSite_eval core.fixed hUsed hDisj hInd tag digit values s (hAll.symm ▸ hs)
  exact hDistinct hk hl ((hValue k hk).trans (he.trans (hValue l hl).symm))

end ReservoirCoreSetup

end Lax902677Proofs.Compact

end

/-! ## Demand Leaves -/

section

/-! A quota at each parent can be converted into an injective choice of
actual graph leaves, including multiple uses of the same parent. -/

namespace Lax902677Proofs.Compact

variable {V D : Type*} [Fintype D] {G : SimpleGraph V}

theorem sum_demand_fiber_card {A B Y Z : Type*} [Finite A] [Finite B] (f : A → Y) (t : B → Y) (embed : Y ↪ Z) (v : Y) :
    Nat.card {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} =
      Nat.card {d : A // f d = v} + Nat.card {d : B // t d = v} := by
  let into : {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} →
      {d : A // f d = v} ⊕ {d : B // t d = v} := by
    rintro ⟨d, hd⟩
    cases d with
    | inl a => exact .inl ⟨a, embed.injective hd⟩
    | inr b => exact .inr ⟨b, embed.injective hd⟩
  let back : {d : A // f d = v} ⊕ {d : B // t d = v} →
      {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} := by
    intro d
    cases d with
    | inl a => exact ⟨.inl a.val, congrArg embed a.property⟩
    | inr b => exact ⟨.inr b.val, congrArg embed b.property⟩
  let e : {d : A ⊕ B // Sum.elim (embed ∘ f) (embed ∘ t) d = embed v} ≃
      ({d : A // f d = v} ⊕ {d : B // t d = v}) :=
    { toFun := into
      invFun := back
      left_inv := by rintro ⟨d, hd⟩; cases d <;> rfl
      right_inv := by rintro (⟨d, hd⟩ | ⟨d, hd⟩) <;> rfl }
  exact (Nat.card_congr e).trans Nat.card_sum

def disjointDemandEmbedding {A B X : Type*} (first : A ↪ X) (second : B ↪ X)
    (hDisj : ∀ a b, first a ≠ second b) : A ⊕ B ↪ X where
  toFun := Sum.elim first second
  inj' := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (first.injective he)
    · exact (hDisj a b he).elim
    · exact (hDisj b a he.symm).elim
    · exact congrArg Sum.inr (second.injective he)

theorem leaf_selections_disjoint {A B : Type*} (first : A ↪ V) (second : B ↪ V) (parent : A → V) (other : B → V)
    (hFirst : ∀ a, IsLeafAt G (first a) (parent a)) (hSecond : ∀ b, IsLeafAt G (second b) (other b))
    (hSeparate : ∀ a b, parent a ≠ other b) : ∀ a b, first a ≠ second b := by
  intro a b he
  exact hSeparate a b (((hFirst a).2 _ (he.symm ▸ (hSecond b).1)).symm)

theorem choose_two_leaf_quotas (available : V → Finset V)
    (hLeaves : ∀ v w, w ∈ available v → IsLeafAt G w v)
    (q guard : V) (hDifferent : q ≠ guard) {nQ nGuard : ℕ}
    (hQ : nQ ≤ (available q).card) (hGuard : nGuard ≤ (available guard).card) :
    ∃ chosen : Fin nQ ⊕ Fin nGuard ↪ V,
      ∀ d, chosen d ∈ available (Sum.elim (fun _ => q) (fun _ => guard) d) ∧
        IsLeafAt G (chosen d) (Sum.elim (fun _ => q) (fun _ => guard) d) := by
  classical
  obtain ⟨pickQ⟩ : Nonempty (Fin nQ ↪ available q) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  obtain ⟨pickGuard⟩ : Nonempty (Fin nGuard ↪ available guard) := Function.Embedding.nonempty_of_card_le (by simpa using hGuard)
  let qLeaves := pickQ.trans ⟨Subtype.val, Subtype.val_injective⟩
  let guardLeaves := pickGuard.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hQl (i) : IsLeafAt G (qLeaves i) q := hLeaves q _ (pickQ i).property
  have hGl (i) : IsLeafAt G (guardLeaves i) guard := hLeaves guard _ (pickGuard i).property
  refine ⟨disjointDemandEmbedding qLeaves guardLeaves
    (leaf_selections_disjoint qLeaves guardLeaves (fun _ => q) (fun _ => guard) hQl hGl (fun _ _ => hDifferent)), ?_⟩
  rintro (i | i)
  · exact ⟨(pickQ i).property, hQl i⟩
  · exact ⟨(pickGuard i).property, hGl i⟩

theorem exists_demand_leaf_selection (parent : D → V) (available : V → Finset V)
    (hLeaves : ∀ v w, w ∈ available v → IsLeafAt G w v)
    (hQuota : ∀ v : V, Nat.card {d : D // parent d = v} ≤ (available v).card) :
    ∃ selected : D ↪ V, ∀ d, selected d ∈ available (parent d) ∧ IsLeafAt G (selected d) (parent d) := by
  classical
  have hEmbeds (v : V) : Nonempty ({d : D // parent d = v} ↪ available v) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    exact hQuota v
  let embed (v : V) := (hEmbeds v).some
  let select (d : D) : V := (embed (parent d) ⟨d, rfl⟩).val
  have hMem (d : D) : select d ∈ available (parent d) := (embed (parent d) ⟨d, rfl⟩).property
  have hLeaf (d : D) : IsLeafAt G (select d) (parent d) := hLeaves _ _ (hMem d)
  have hInj : Function.Injective select := by
    intro d e he
    have hParent : parent d = parent e := ((hLeaf d).2 _ (he.symm ▸ (hLeaf e).1)).symm
    let e' : {a : D // parent a = parent d} := ⟨e, hParent.symm⟩
    have hImages : (embed (parent d) ⟨d, rfl⟩).val = (embed (parent d) e').val := by
      refine he.trans ?_
      exact congrArg (fun ve : {v : V // parent e = v} => (embed ve.val ⟨e, ve.property⟩).val)
        (Subtype.ext hParent.symm : (⟨parent e, rfl⟩ : {v : V // parent e = v}) = ⟨parent d, hParent.symm⟩)
    exact congrArg Subtype.val ((embed (parent d)).injective (Subtype.ext hImages))
  exact ⟨⟨select, hInj⟩, fun d => ⟨hMem d, hLeaf d⟩⟩

theorem remaining_leaf_count [DecidableEq V] (parent : D → V) (available : V → Finset V)
    (hLeaves : ∀ v w, w ∈ available v → IsLeafAt G w v) (selected : D ↪ V)
    (hSelected : ∀ d, selected d ∈ available (parent d)) (v : V) :
    (available v \ (Finset.univ : Finset D).map selected).card =
      (available v).card - Nat.card {d : D // parent d = v} := by
  classical
  have hInter : (Finset.univ : Finset D).map selected ∩ available v =
      ((Finset.univ : Finset D).filter (fun d => parent d = v)).map selected := by
    ext w
    constructor
    · intro h
      obtain ⟨hMap, hAt⟩ := Finset.mem_inter.mp h
      obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp hMap
      have hOwner := (hLeaves _ _ (hSelected d)).2 _ (hLeaves _ _ hAt).1
      exact Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOwner.symm⟩, rfl⟩
    · intro h
      obtain ⟨d, hIn, rfl⟩ := Finset.mem_map.mp h
      have hOwner := (Finset.mem_filter.mp hIn).2
      exact Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), hOwner ▸ hSelected d⟩
  rw [Finset.card_sdiff, hInter, Finset.card_map, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Lax902677Proofs.Compact

end

/-! ## Batch Leaves -/

section

/-! Realize all digit occurrences with distinct reserved leaves of their four
providers. Each vertex in a batch contributes one leaf per occurrence. -/

namespace Lax902677Proofs.Compact

namespace ProviderAllocation

variable {R V P W : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providerPairs : Finset P} {starts : R → Finset V} {exclude : V → Finset P}
variable (allocation : ProviderAllocation requests shift B Q M providerPairs starts exclude)

abbrev BatchLeafDemand := (requests × Bool) × Bool × Bool

def requestLeafDemands (r : requests) : List (BatchLeafDemand (requests := requests)) :=
  [((r, true), false, false), ((r, true), false, true), ((r, true), true, false), ((r, true), true, true),
    ((r, false), false, false), ((r, false), false, true), ((r, false), true, false), ((r, false), true, true)]

theorem mem_requestLeafDemands (r : requests) (d : BatchLeafDemand (requests := requests)) :
    d ∈ requestLeafDemands r ↔ d.1.1 = r := by
  rcases d with ⟨⟨s, a⟩, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [requestLeafDemands]

theorem all_requestLeafDemands (rs : List requests) (hNo : rs.Nodup) (hAll : ∀ r : requests, r ∈ rs) :
    (rs.flatMap requestLeafDemands).Nodup ∧ ∀ d : BatchLeafDemand (requests := requests), d ∈ rs.flatMap requestLeafDemands := by
  refine ⟨List.nodup_flatMap.mpr ⟨fun r _ => by simp [requestLeafDemands], ?_⟩, ?_⟩
  · exact hNo.imp (fun {a b} h => by
      apply List.disjoint_left.mpr
      intro d ha hb
      exact h (((mem_requestLeafDemands a d).mp ha).symm.trans ((mem_requestLeafDemands b d).mp hb)))
  · intro d
    exact List.mem_flatMap.mpr ⟨d.1.1, hAll _, (mem_requestLeafDemands _ d).mpr rfl⟩

noncomputable def batchLeafParent {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (demand : BatchLeafDemand (requests := requests)) : providers :=
  slots.symm ((allocation.batchFor demand.1.1 demand.1.2, demand.2.1), demand.2.2)

theorem batchLeafParent_fiber_card {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (v : providers) :
    Nat.card {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} =
      ((Finset.univ : Finset (requests × Bool)).filter
        (fun p => allocation.batchFor p.1 p.2 = (slots v).1.1)).card := by
  classical
  let batch := (slots v).1.1
  let uses := (Finset.univ : Finset (requests × Bool)).filter
    (fun p => allocation.batchFor p.1 p.2 = batch)
  let map (d : {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v}) : uses := by
    have h := congrArg slots d.property
    rw [batchLeafParent, Equiv.apply_symm_apply] at h
    have hBatch := congrArg (fun p : (allocation.Batch m × Bool) × Bool => p.1.1) h
    exact ⟨d.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBatch⟩⟩
  have hMap : Function.Injective map := by
    intro d e he
    have hOccurrence : d.val.1 = e.val.1 := congrArg (fun z : uses => z.val) he
    have hParent : allocation.batchLeafParent slots d.val = allocation.batchLeafParent slots e.val :=
      d.property.trans e.property.symm
    have hSlot := slots.symm.injective hParent
    have hShifted : d.val.2.1 = e.val.2.1 := congrArg (fun p : (allocation.Batch m × Bool) × Bool => p.1.2) hSlot
    have hSign : d.val.2.2 = e.val.2.2 := congrArg (fun p : (allocation.Batch m × Bool) × Bool => p.2) hSlot
    exact Subtype.ext (Prod.ext hOccurrence (Prod.ext hShifted hSign))
  have hSurj : Function.Surjective map := by
    intro u
    let d : BatchLeafDemand (requests := requests) := (u.val, (slots v).1.2, (slots v).2)
    have hParent : allocation.batchLeafParent slots d = v := by
      apply slots.injective
      rw [batchLeafParent, Equiv.apply_symm_apply]
      exact Prod.ext (Prod.ext (Finset.mem_filter.mp u.property).2 rfl) rfl
    exact ⟨⟨d, hParent⟩, Subtype.ext rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective map ⟨hMap, hSurj⟩)).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe uses))

theorem batchLeafParent_count {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (v : providers) (hB : 100 ≤ B) :
    Nat.card {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} ≤ B - 2 := by
  rw [allocation.batchLeafParent_fiber_card slots v]
  have hLimit := allocation.batchFor_load (slots v).1.1 hB
  omega

theorem exists_batch_leaf_selection {H : SimpleGraph W} {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool)
    (parentVertex : providers ↪ W) (reserved : W → Finset W) (hB : 100 ≤ B)
    (hLeaves : ∀ v w, w ∈ reserved v → IsLeafAt H w v)
    (hReserved : ∀ v : providers, B - 2 ≤ (reserved (parentVertex v)).card) :
    ∃ selected : BatchLeafDemand (requests := requests) ↪ W, ∀ d,
      selected d ∈ reserved (parentVertex (allocation.batchLeafParent slots d)) ∧
      IsLeafAt H (selected d) (parentVertex (allocation.batchLeafParent slots d)) := by
  classical
  let parent := parentVertex ∘ allocation.batchLeafParent slots
  apply exists_demand_leaf_selection parent reserved hLeaves
  intro w
  by_cases h : w ∈ Set.range parentVertex
  · obtain ⟨v, rfl⟩ := h
    let into (d : {d : BatchLeafDemand (requests := requests) // parent d = parentVertex v}) :
        {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} :=
      ⟨d.val, parentVertex.injective d.property⟩
    have hInto : Function.Injective into := fun _ _ he => Subtype.ext
      (congrArg (fun z : {d : BatchLeafDemand (requests := requests) // allocation.batchLeafParent slots d = v} => z.val) he)
    exact (Nat.card_le_card_of_injective into hInto).trans ((allocation.batchLeafParent_count slots v hB).trans (hReserved v))
  · have hEmpty : IsEmpty {d : BatchLeafDemand (requests := requests) // parent d = w} :=
      ⟨fun d => h ⟨allocation.batchLeafParent slots d.val, d.property⟩⟩
    letI := hEmpty
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem request_return_pair_uses_reserved_leaves {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) [Nonempty (allocation.Batch m)]
    (old : V → ℤ) (values : allocation.Batch m → ℤ) (r : requests)
    (p q : TwoDigitPath (allocation.batchDigit (m := m)))
    (hFirst : p.first = allocation.batchFor r true) (hSecond : p.second = allocation.batchFor r false)
    (hQFirst : q.first = allocation.batchFor r true) (hQSecond : q.second = allocation.batchFor r false)
    (hOpposite : q.orientation = -p.orientation) :
    (((p.leafRoute values).arrows ++ (q.leafRoute values).arrows).map (fun a => a.2 - a.1)).Perm
      ((requestLeafDemands r).map (fun d => coreLabel providers (ProviderTags.fromSlots slots) old
        allocation.batchDigit values (allocation.batchLeafParent slots d).val)) := by
  classical
  have hp := p.leafRoutePair_shifts q values (hFirst.trans hQFirst.symm) (hSecond.trans hQSecond.symm) hOpposite
  have hProviderLabel (d : BatchLeafDemand (requests := requests)) :
      coreLabel providers (ProviderTags.fromSlots slots) old allocation.batchDigit values (allocation.batchLeafParent slots d).val =
        (if d.2.2 then -1 else 1) * (values (allocation.batchFor (m := m) d.1.1 d.1.2) -
          if d.2.1 then allocation.batchDigit (m := m) (allocation.batchFor (m := m) d.1.1 d.1.2) else 0) := by
    let v := allocation.batchLeafParent slots d
    let pos := ((allocation.batchFor (m := m) d.1.1 d.1.2, d.2.1), d.2.2)
    have hPos : slots ⟨v.val, v.property⟩ = pos := slots.apply_symm_apply pos
    rw [ProviderTags.fromSlots_label_of_mem slots v.property]
    rw [hPos]
  simpa only [requestLeafDemands, List.map_cons, List.map_nil, hProviderLabel, hFirst, hSecond,
    Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul, sub_zero] using hp

theorem all_return_pairs_use_reserved_leaves {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) [Nonempty (allocation.Batch m)]
    (old : V → ℤ) (values : allocation.Batch m → ℤ) (rs : List requests)
    (path : requests → Bool → TwoDigitPath (allocation.batchDigit (m := m)))
    (hFirst : ∀ r s, (path r s).first = allocation.batchFor r true)
    (hSecond : ∀ r s, (path r s).second = allocation.batchFor r false)
    (hOpposite : ∀ r, (path r false).orientation = -(path r true).orientation) :
    ((rs.flatMap (fun r => ((path r true).leafRoute values).arrows ++ ((path r false).leafRoute values).arrows)).map
      (fun a => a.2 - a.1)).Perm
      ((rs.flatMap requestLeafDemands).map (fun d => coreLabel providers (ProviderTags.fromSlots slots) old
        allocation.batchDigit values (allocation.batchLeafParent slots d).val)) := by
  rw [List.map_flatMap, List.map_flatMap]
  apply List.Perm.flatMap_left
  intro r hr
  exact allocation.request_return_pair_uses_reserved_leaves slots old values r (path r true) (path r false)
    (hFirst r true) (hSecond r true) (hFirst r false) (hSecond r false) (hOpposite r)

end ProviderAllocation

end Lax902677Proofs.Compact

end

/-! ## Provider Extensions -/

section

/-! Doubling one provider child uses one leaf at that provider and one at its
opposite. At most two such leaves are needed at either parent. -/

namespace Lax902677Proofs.Compact

namespace ProviderOpposite

variable {P Batch : Type*} (slots : P ≃ (Batch × Bool) × Bool)

def opposite (p : P) : P := slots.symm ((slots p).1, !(slots p).2)

theorem opposite_involutive : Function.Involutive (opposite slots) := by
  intro p
  simp [opposite]

theorem opposite_first (p : P) : (slots (opposite slots p)).1 = (slots p).1 := by simp [opposite]

theorem opposite_slot (p : P) : slots (opposite slots p) = ((slots p).1, !(slots p).2) := by
  exact slots.apply_symm_apply _

theorem opposite_has_no_fixed_point (p : P) : opposite slots p ≠ p := by
  intro h
  have he := congrArg (Prod.snd ∘ slots) h
  change (slots (opposite slots p)).2 = (slots p).2 at he
  rw [opposite_slot] at he
  cases hSide : (slots p).2 <;> simp [hSide] at he

variable [DecidableEq P] (extended : Finset P)

abbrev Demand := extended × Bool

def extensionParent (d : Demand extended) : P := if d.2 then opposite slots d.1.val else d.1.val

theorem extensionParent_toggle (d : Demand extended) :
    extensionParent slots extended (d.1, !d.2) = opposite slots (extensionParent slots extended d) := by
  rcases d with ⟨v, side⟩
  cases side with
  | false => rfl
  | true => exact (opposite_involutive slots v.val).symm

theorem extensionParent_fiber_le_two (v : P) :
    Nat.card {d : Demand extended // extensionParent slots extended d = v} ≤ 2 := by
  classical
  let side := fun d : {d : Demand extended // extensionParent slots extended d = v} => d.val.2
  have hSide : Function.Injective side := by
    rintro ⟨⟨p, s⟩, hp⟩ ⟨⟨q, t⟩, hq⟩ he
    have hS : s = t := he
    subst t
    have hParent : extensionParent slots extended (p, s) = extensionParent slots extended (q, s) := hp.trans hq.symm
    have hpq : p.val = q.val := by
      cases s with
      | false => exact hParent
      | true => exact (opposite_involutive slots).injective hParent
    exact Subtype.ext (Prod.ext (Subtype.ext hpq) rfl)
  simpa using Nat.card_le_card_of_injective side hSide

theorem extensionParent_fiber_opposite (v : P) :
    Nat.card {d : Demand extended // extensionParent slots extended d = opposite slots v} =
      Nat.card {d : Demand extended // extensionParent slots extended d = v} := by
  let toggle := fun d : Demand extended => (d.1, !d.2)
  let e : {d : Demand extended // extensionParent slots extended d = opposite slots v} ≃
      {d : Demand extended // extensionParent slots extended d = v} :=
    { toFun := fun d => ⟨toggle d.val, (extensionParent_toggle slots extended d.val).trans
        ((congrArg (opposite slots) d.property).trans (opposite_involutive slots v))⟩
      invFun := fun d => ⟨toggle d.val, (extensionParent_toggle slots extended d.val).trans
        (congrArg (opposite slots) d.property)⟩
      left_inv := fun d => Subtype.ext (by simp [toggle])
      right_inv := fun d => Subtype.ext (by simp [toggle]) }
  exact Nat.card_congr e

end ProviderOpposite

namespace ProviderOpposite

variable {V Batch : Type*} [DecidableEq V] [DecidableEq Batch] [Fintype Batch] [Nonempty Batch]
variable {providers : Finset V} (slots : providers ≃ (Batch × Bool) × Bool)

theorem opposite_label (old : V → ℤ) (digit values : Batch → ℤ) (v : providers) :
    coreLabel providers (ProviderTags.fromSlots slots) old digit values (opposite slots v).val =
      -coreLabel providers (ProviderTags.fromSlots slots) old digit values v.val := by
  rw [ProviderTags.fromSlots_label_of_mem _ (opposite slots v).property, ProviderTags.fromSlots_label_of_mem _ v.property]
  have he : slots ⟨(opposite slots v).val, (opposite slots v).property⟩ = ((slots v).1, !(slots v).2) := opposite_slot slots v
  rw [he]
  cases hSign : (slots v).2 <;> simp [hSign]

theorem paired_reserve_values {W : Type*} (remaining : providers → Finset W)
    (hSame : ∀ v, (remaining v).card = (remaining (opposite slots v)).card)
    (old : V → ℤ) (digit values : Batch → ℤ) (v : providers) :
    let label := coreLabel providers (ProviderTags.fromSlots slots) old digit values
    ((remaining v).toList.map (fun _ => label v.val) ++
      (remaining (opposite slots v)).toList.map (fun _ => label (opposite slots v).val)).Perm
      (List.replicate (remaining v).card [label v.val, -label v.val]).flatten := by
  intro label
  have hOpp : label (opposite slots v).val = -label v.val := opposite_label slots old digit values v
  rw [hOpp]
  have mapConstant (xs : List W) (z : ℤ) : xs.map (fun _ => z) = List.replicate xs.length z := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih, List.replicate_succ]
  rw [mapConstant, mapConstant, Finset.length_toList, Finset.length_toList, ← hSame v]
  generalize label v.val = a
  generalize (remaining v).card = n
  induction n with
  | zero => exact .nil
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, List.flatten_cons, List.nil_append]
    exact ((List.perm_middle (a := -a) (l₁ := List.replicate n a) (l₂ := List.replicate n (-a))).trans (ih.cons (-a))).cons a

end ProviderOpposite

namespace ProviderAllocation

variable {R V P W : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providerPairs : Finset P} {starts : R → Finset V} {exclude : V → Finset P}
variable (allocation : ProviderAllocation requests shift B Q M providerPairs starts exclude)

theorem exists_reserve_leaf_selection {H : SimpleGraph W} {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (extended : Finset providers)
    (parentVertex : providers ↪ W) (reserved : W → Finset W) (hB : 100 ≤ B)
    (hLeaves : ∀ v w, w ∈ reserved v → IsLeafAt H w v)
    (hReserved : ∀ v : providers, B ≤ (reserved (parentVertex v)).card) :
    let parent := Sum.elim (parentVertex ∘ allocation.batchLeafParent slots)
      (parentVertex ∘ ProviderOpposite.extensionParent slots extended)
    ∃ selected : (BatchLeafDemand (requests := requests) ⊕ ProviderOpposite.Demand extended) ↪ W,
      ∀ d, selected d ∈ reserved (parent d) ∧ IsLeafAt H (selected d) (parent d) := by
  classical
  let D := BatchLeafDemand (requests := requests)
  let E := ProviderOpposite.Demand extended
  let f := allocation.batchLeafParent slots
  let t := ProviderOpposite.extensionParent slots extended
  let parent := Sum.elim (parentVertex ∘ f) (parentVertex ∘ t)
  apply exists_demand_leaf_selection parent reserved hLeaves
  intro w
  by_cases hw : w ∈ Set.range parentVertex
  · obtain ⟨v, rfl⟩ := hw
    have hDigits := allocation.batchLeafParent_count slots v hB
    have hExtra := ProviderOpposite.extensionParent_fiber_le_two slots extended v
    change Nat.card {d : D // f d = v} ≤ B - 2 at hDigits
    change Nat.card {d : E // t d = v} ≤ 2 at hExtra
    have hSize := hReserved v
    change Nat.card {d : D ⊕ E // parent d = parentVertex v} ≤ _
    rw [sum_demand_fiber_card f t parentVertex v]
    calc
      _ ≤ (B - 2) + 2 := Nat.add_le_add hDigits hExtra
      _ = B := Nat.sub_add_cancel (le_trans (by decide : 2 ≤ 100) hB)
      _ ≤ _ := hSize
  · have hEmpty : IsEmpty {d : D ⊕ E // parent d = w} := ⟨fun d => by
      have he := d.property
      cases h : d.val with
      | inl p => rw [h] at he; exact hw ⟨f p, he⟩
      | inr p => rw [h] at he; exact hw ⟨t p, he⟩⟩
    letI := hEmpty
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem remaining_reserve_counts_equal {H : SimpleGraph W} [DecidableEq W] {m : ℕ} {providers : Finset V}
    (slots : providers ≃ (allocation.Batch m × Bool) × Bool) (extended : Finset providers)
    (parentVertex : providers ↪ W) (reserved : W → Finset W)
    (hLeaves : ∀ v w, w ∈ reserved v → IsLeafAt H w v)
    (selected : (BatchLeafDemand (requests := requests) ⊕ ProviderOpposite.Demand extended) ↪ W)
    (hSelected : ∀ d, selected d ∈ reserved (Sum.elim (parentVertex ∘ allocation.batchLeafParent slots)
      (parentVertex ∘ ProviderOpposite.extensionParent slots extended) d))
    (hSameSize : ∀ v, (reserved (parentVertex v)).card = (reserved (parentVertex (ProviderOpposite.opposite slots v))).card)
    (v : providers) :
    (reserved (parentVertex v) \ Finset.univ.map selected).card =
      (reserved (parentVertex (ProviderOpposite.opposite slots v)) \ Finset.univ.map selected).card := by
  classical
  let f := allocation.batchLeafParent slots
  let t := ProviderOpposite.extensionParent slots extended
  let parent := Sum.elim (parentVertex ∘ f) (parentVertex ∘ t)
  rw [remaining_leaf_count parent reserved hLeaves selected hSelected,
    remaining_leaf_count parent reserved hLeaves selected hSelected, hSameSize v,
    sum_demand_fiber_card f t parentVertex v, sum_demand_fiber_card f t parentVertex (ProviderOpposite.opposite slots v)]
  congr 2
  · change Nat.card {d // allocation.batchLeafParent slots d = v} =
      Nat.card {d // allocation.batchLeafParent slots d = ProviderOpposite.opposite slots v}
    rw [allocation.batchLeafParent_fiber_card, allocation.batchLeafParent_fiber_card, ProviderOpposite.opposite_first]
  · exact (ProviderOpposite.extensionParent_fiber_opposite slots extended v).symm

end ProviderAllocation

end Lax902677Proofs.Compact

end
