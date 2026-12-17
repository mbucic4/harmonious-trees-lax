import Lax902677Proofs.Core.LayoutBudget
import Lax902677Proofs.RankedGraphSchedule

/-! Represent actual core labels and edge sums by the earlier forms of the
compact reservoir, including exactly one variable at each provider edge. -/

namespace Lax902677Proofs.Compact

open RankedAffine
open scoped BigOperators

variable {V Batch : Type*} [DecidableEq V] [DecidableEq Batch] {G : SimpleGraph V} [Fintype G.edgeSet]

structure ProviderTags (V Batch : Type*) where
  batch : V → Batch
  sign : V → ℤ
  shifted : V → Bool

def ProviderTags.signature (tag : ProviderTags V Batch) (v : V) : Batch × ℤ × Bool :=
  (tag.batch v, tag.sign v, tag.shifted v)

def ProviderTags.site (tag : ProviderTags V Batch) (v : V) (neighbour : ℤ) : EarlierSite Batch :=
  .provider (tag.batch v) (tag.sign v) (tag.shifted v) neighbour

noncomputable def coreEarlierSite (providers : Finset V) (tag : ProviderTags V Batch) (old : V → ℤ) :
    V ⊕ G.edgeSet → EarlierSite Batch
  | .inl v => if v ∈ providers then tag.site v 0 else .constant (old v)
  | .inr e =>
    let u := e.val.out.1
    let v := e.val.out.2
    if u ∈ providers then tag.site u (old v)
    else if v ∈ providers then tag.site v (old u)
    else .constant (edgeSum old e.val)

omit [DecidableEq Batch] in
theorem core_site_cases {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hProviderIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) (k : V ⊕ G.edgeSet)
    (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers))) :
    (k ∈ keys used (rankedEdges G g used) ∧ coreEarlierSite providers tag old.label k = .constant (keyValue old.label k)) ∨
    ∃ v ∈ providers, ∃ neighbour ∈ used,
      coreEarlierSite providers tag old.label k = tag.site v (old.label neighbour) ∧
      ((neighbour = g ∧ k = Sum.inl v) ∨
        (neighbour ≠ g ∧ ∃ e : G.edgeSet, k = Sum.inr e ∧ e.val = s(v, neighbour))) := by
  rcases k with v | e
  · have hv := Finset.mem_union.mp (mem_key_left.mp hk)
    rcases hv with hOld | hp
    · have hn : v ∉ providers := fun h => Finset.disjoint_left.mp hDisj hOld h
      exact Or.inl ⟨mem_key_left.mpr hOld, by simp [coreEarlierSite, keyValue, hn]⟩
    · exact Or.inr ⟨v, hp, g, hg, by simp [coreEarlierSite, hp, old.zero], Or.inl ⟨rfl, rfl⟩⟩
  · let u := e.val.out.1
    let v := e.val.out.2
    obtain ⟨hu, hv, hug, hvg⟩ := mem_rankedEdges.mp (mem_key_right.mp hk)
    have hPair : s(u, v) = e.val := pair_eq_out e
    have hAdj : G.Adj u v := by change s(u, v) ∈ G.edgeSet; rw [hPair]; exact e.property
    by_cases hU : u ∈ providers
    · have hV : v ∉ providers := fun h => hProviderIndependent u hU v h hAdj
      have hv' := (Finset.mem_union.mp hv).resolve_right hV
      refine Or.inr ⟨u, hU, v, hv', ?_, Or.inr ⟨hvg, e, rfl, hPair.symm⟩⟩
      simp only [coreEarlierSite, if_pos (show e.val.out.1 ∈ providers from hU)]
      rfl
    · have hu' := (Finset.mem_union.mp hu).resolve_right hU
      by_cases hV : v ∈ providers
      · refine Or.inr ⟨v, hV, u, hu', ?_, Or.inr ⟨hug, e, rfl, hPair.symm.trans Sym2.eq_swap⟩⟩
        simp only [coreEarlierSite, if_neg (show e.val.out.1 ∉ providers from hU),
          if_pos (show e.val.out.2 ∈ providers from hV)]
        rfl
      · have hv' := (Finset.mem_union.mp hv).resolve_right hV
        refine Or.inl ⟨mem_key_right.mpr (mem_rankedEdges.mpr ⟨hu', hv', hug, hvg⟩), ?_⟩
        simp [coreEarlierSite, keyValue, show e.val.out.1 ∉ providers from hU, show e.val.out.2 ∉ providers from hV]

theorem coreEarlierSite_injective {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) (hTag : Set.InjOn tag.signature (providers : Set V)) :
    Set.InjOn (coreEarlierSite providers tag old.label)
      (keys (used ∪ providers) (rankedEdges G g (used ∪ providers)) : Set (V ⊕ G.edgeSet)) := by
  intro k hk l hl he
  obtain hK | ⟨v, hv, a, ha, hK, hA⟩ := core_site_cases old hg hDisj hIndependent tag k hk <;>
    obtain hL | ⟨w, hw, b, hb, hL, hB⟩ := core_site_cases old hg hDisj hIndependent tag l hl
  · exact old.distinct hK.1 hL.1 (EarlierSite.constant.inj (hK.2.symm.trans (he.trans hL.2)))
  · have h := hK.2.symm.trans (he.trans hL)
    simp [ProviderTags.site] at h
  · have h := hK.symm.trans (he.trans hL.2)
    simp [ProviderTags.site] at h
  · have h := hK.symm.trans (he.trans hL)
    change EarlierSite.provider (tag.batch v) (tag.sign v) (tag.shifted v) (old.label a) =
      EarlierSite.provider (tag.batch w) (tag.sign w) (tag.shifted w) (old.label b) at h
    injection h with hBatch hSign hShift hNeighbour
    have hV : v = w := hTag hv hw (Prod.ext hBatch (Prod.ext hSign hShift))
    have hA' : a = b := Sum.inl.inj (old.distinct (mem_key_left.mpr ha) (mem_key_left.mpr hb) hNeighbour)
    subst w
    subst b
    rcases hA with ⟨ha, rfl⟩ | ⟨hna, e, rfl, hEdgeE⟩ <;> rcases hB with ⟨hb, rfl⟩ | ⟨hnb, f, rfl, hEdgeF⟩
    · rfl
    · exact (hnb ha).elim
    · exact (hna hb).elim
    · exact congrArg Sum.inr (Subtype.ext (hEdgeE.trans hEdgeF.symm))

theorem coreEarlierSite_valid {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) (Q : ℤ) (hQ : 0 ≤ Q)
    (hSign : ∀ v ∈ providers, tag.sign v = 1 ∨ tag.sign v = -1)
    (hSmall : ∀ v ∈ providers, ∀ w ∈ used, G.Adj v w → |10 * old.label w| ≤ Q)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers))) :
    (coreEarlierSite providers tag old.label k).valid Q := by
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨_, h⟩ | ⟨v, hv, w, hw, he, hs⟩
  · simp [h, EarlierSite.valid]
  · rw [he]
    refine ⟨(hSign v hv).imp id (fun h => Or.inl h), ?_⟩
    rcases hs with ⟨rfl, _⟩ | ⟨_, e, _, hPath⟩
    · simpa [old.zero] using hQ
    · have hAdj : G.Adj v w := by change s(v, w) ∈ G.edgeSet; rw [← hPath]; exact e.property
      exact hSmall v hv w hw hAdj

variable [Fintype Batch]

def coreLabel (providers : Finset V) (tag : ProviderTags V Batch) (old : V → ℤ)
    (digit values : Batch → ℤ) (v : V) : ℤ :=
  if v ∈ providers then (tag.site v 0).form digit |>.eval values else old v

theorem coreEarlierSite_eval {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) (digit values : Batch → ℤ)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers))) :
    ((coreEarlierSite providers tag old.label k).form digit).eval values =
      keyValue (coreLabel providers tag old.label digit values) k := by
  classical
  let label := coreLabel providers tag old.label digit values
  have hOld (v) (hv : v ∈ used) : label v = old.label v := by
    have hn : v ∉ providers := fun h => Finset.disjoint_left.mp hDisj hv h
    simp [label, coreLabel, hn]
  have hNew (v) (hv : v ∈ providers) : label v = ((tag.site v 0).form digit).eval values := by
    simp [label, coreLabel, hv]
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨hk', he⟩ | ⟨v, hv, w, hw, he, hs⟩
  · rw [he]
    simp only [EarlierSite.form, AffineForm.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rcases k with v | e
    · exact (hOld v (mem_key_left.mp hk')).symm
    · obtain ⟨hl, hr, _, _⟩ := mem_rankedEdges.mp (mem_key_right.mp hk')
      change edgeSum old.label e.val = edgeSum label e.val
      rw [← pair_eq_out e, edgeSum_mk, edgeSum_mk, hOld _ hl, hOld _ hr]
  · rw [he]
    rcases hs with ⟨rfl, rfl⟩ | ⟨_, e, rfl, hEdge⟩
    · rw [old.zero]
      exact (hNew v hv).symm
    · change ((tag.site v (old.label w)).form digit).eval values = edgeSum label e.val
      rw [hEdge, edgeSum_mk, hNew v hv, hOld w hw]
      simp only [ProviderTags.site, EarlierSite.form, providerForm, singleAxis, AffineForm.eval]
      ring

end Lax902677Proofs.Compact
