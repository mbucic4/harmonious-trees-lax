import Lax902677Proofs.Core.RankPartition
import Lax902677Proofs.RankedLabelling

/-! Instantiate the ranked forest labelling with the compact consecutive
pair groups, leaving the chosen providers unlabelled for their digits. -/

namespace Lax902677Proofs.Compact

open RankedAffine

variable {V Index : Type*} [Fintype V] [DecidableEq V] [Fintype Index]
  {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}

noncomputable def reservoirGroup (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V)
    (rank : {v : V // v ∉ prescribed} → GroupedRankPairs.Rank L) (v : V) : P.pairs ⊕ prescribed :=
  if h : v ∈ prescribed then Sum.inr ⟨v, h⟩ else Sum.inl (P.owner (rank ⟨v, h⟩))

noncomputable def reservoirSign (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V)
    (rank : {v : V // v ∉ prescribed} → GroupedRankPairs.Rank L) (v : V) : ℤ :=
  if h : v ∈ prescribed then 1 else P.sign (rank ⟨v, h⟩)

noncomputable def reservoirRank (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V) :
    P.pairs ⊕ prescribed → ℕ :=
  Sum.elim (fun p => p.val.1) (fun p => L + 1 + ((Fintype.equivFin prescribed) p).val)

omit [Fintype V] in
private theorem reservoirRank_injective (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V) :
    Function.Injective (reservoirRank P prescribed) := by
  rintro (p | p) (q | q) h
  · exact congrArg Sum.inl (P.pair_rank_injective h)
  · have h₁ := (Finset.mem_Icc.mp (P.first_rank_mem p)).2
    change p.val.1 = L + 1 + ((Fintype.equivFin prescribed) q).val at h
    omega
  · have h₁ := (Finset.mem_Icc.mp (P.first_rank_mem q)).2
    change L + 1 + ((Fintype.equivFin prescribed) p).val = q.val.1 at h
    omega
  · apply congrArg Sum.inr
    apply (Fintype.equivFin prescribed).injective
    apply Fin.ext
    change L + 1 + ((Fintype.equivFin prescribed) p).val = L + 1 + ((Fintype.equivFin prescribed) q).val at h
    omega

private theorem reservoirRank_pos (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V)
    (p : P.pairs ⊕ prescribed) : 0 < reservoirRank P prescribed p := by
  cases p with
  | inl p => exact (P.rankBounds p.val p.property).1
  | inr p => simp [reservoirRank]

omit [Fintype V] in
private theorem reservoirSign_unit (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V)
    (rank : {v : V // v ∉ prescribed} → GroupedRankPairs.Rank L) (v : V) :
    reservoirSign P prescribed rank v = 1 ∨ reservoirSign P prescribed rank v = -1 := by
  unfold reservoirSign
  split_ifs with h
  · exact Or.inl rfl
  · exact P.sign_unit (rank ⟨v, h⟩)

omit [Fintype V] in
private theorem reservoirSign_injective (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V)
    (rank : {v : V // v ∉ prescribed} → GroupedRankPairs.Rank L) (hRank : Function.Injective rank)
    {v w : V} (hGroup : reservoirGroup P prescribed rank v = reservoirGroup P prescribed rank w)
    (hSign : reservoirSign P prescribed rank v = reservoirSign P prescribed rank w) : v = w := by
  by_cases hv : v ∈ prescribed <;> by_cases hw : w ∈ prescribed
  · simpa [reservoirGroup, hv, hw] using hGroup
  · simp [reservoirGroup, hv, hw] at hGroup
  · simp [reservoirGroup, hv, hw] at hGroup
  · have hOwned : P.owner (rank ⟨v, hv⟩) = P.owner (rank ⟨w, hw⟩) := by
      simpa [reservoirGroup, hv, hw] using hGroup
    have hSigned : P.sign (rank ⟨v, hv⟩) = P.sign (rank ⟨w, hw⟩) := by
      simpa [reservoirSign, hv, hw] using hSign
    exact congrArg Subtype.val (hRank (P.sign_injective_within_owner hOwned hSigned))

private theorem reservoirGroup_card_le_two (P : GroupedRankPairs classes exceptions L) (prescribed : Finset V)
    (rank : {v : V // v ∉ prescribed} → GroupedRankPairs.Rank L) (hRank : Function.Injective rank)
    (p : P.pairs ⊕ prescribed) : Nat.card {v // reservoirGroup P prescribed rank v = p} ≤ 2 := by
  let encode (v : {v // reservoirGroup P prescribed rank v = p}) : Fin 2 :=
    if reservoirSign P prescribed rank v.val = 1 then 0 else 1
  have hEnc : Function.Injective encode := by
    intro v w he
    apply Subtype.ext
    apply reservoirSign_injective P prescribed rank hRank (v.property.trans w.property.symm)
    have hv := reservoirSign_unit P prescribed rank v.val
    have hw := reservoirSign_unit P prescribed rank w.val
    rcases hv with hv | hv <;> rcases hw with hw | hw <;> rw [hv, hw] <;> simp [encode, hv, hw] at he
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective encode hEnc

def ordinaryMagnitudeBound (prescribed forbidden : ℕ) : ℕ :=
  let edgeBound := 8 + 2 * prescribed
  let N := 2 + edgeBound
  1 + N * N + N * (8 + (2 * prescribed + forbidden)) + 2 * edgeBound

/-- The compact labelling of all ordinary groups. Hubs stay prescribed and
provider groups need not be active. The magnitude depends linearly on the
earliest rank of the group. -/
theorem exists_ordinary_core_labels {G : SimpleGraph V} [Fintype G.edgeSet]
    {g : V} {child : G.edgeSet → V} {prescribed : Finset V} {forbidden : Finset ℤ}
    (hG : G.IsAcyclic) (hg : g ∈ prescribed) (hChild : ∀ e, child e ∈ e.val)
    (initial : RankedPartial g child prescribed prescribed forbidden)
    (P : GroupedRankPairs classes exceptions L)
    (rank : {v : V // v ∉ prescribed} → GroupedRankPairs.Rank L) (hRank : Function.Injective rank)
    (hClassIndep : ∀ i, ∀ v w : {v : V // v ∉ prescribed},
      (rank v).val ∈ classes i → (rank w).val ∈ classes i → ¬G.Adj v.val w.val)
    (active : Finset P.pairs) :
    let group := reservoirGroup P prescribed rank
    let ordinary := active.image (Sum.inl : P.pairs → P.pairs ⊕ prescribed)
    let sign := reservoirSign P prescribed rank
    ∃ (result : RankedPartial g child prescribed (vertexBatches group ordinary prescribed) forbidden)
      (magnitude : P.pairs → ℤ), (∀ v ∈ prescribed, result.label v = initial.label v) ∧
      (∀ pair ∈ active, 1 ≤ magnitude pair ∧
        magnitude pair ≤ (ordinaryMagnitudeBound prescribed.card forbidden.card * pair.val.1 : ℕ)) ∧
      (∀ v : {v : V // v ∉ prescribed}, P.owner (rank v) ∈ active →
        result.label v.val = sign v.val * magnitude (P.owner (rank v))) := by
  classical
  let group := reservoirGroup P prescribed rank
  let sign := reservoirSign P prescribed rank
  let ordinary := active.image (Sum.inl : P.pairs → P.pairs ⊕ prescribed)
  let adj (r s : ℕ) : Prop := ∃ v w : {v : V // v ∉ prescribed},
    (rank v).val = r ∧ (rank w).val = s ∧ G.Adj v.val w.val
  have hLoop (r : ℕ) : ¬adj r r := by
    rintro ⟨v, w, hv, hw, h⟩
    have he := hRank (Subtype.ext (hv.trans hw.symm))
    exact G.loopless.irrefl _ (he ▸ h)
  have hClasses (i : Index) (r : ℕ) (hr : r ∈ classes i) (s : ℕ) (hs : s ∈ classes i) : ¬adj r s := by
    rintro ⟨v, w, hv, hw, h⟩
    exact hClassIndep i v w (hv.symm ▸ hr) (hw.symm ▸ hs) h
  have hIndependent ⦃v w : V⦄ (hadj : G.Adj v w) : group v ≠ group w := by
    intro he
    by_cases hv : v ∈ prescribed <;> by_cases hw : w ∈ prescribed
    · have hEq : v = w := by simpa [group, reservoirGroup, hv, hw] using he
      exact G.loopless.irrefl _ (hEq ▸ hadj)
    · simp [group, reservoirGroup, hv, hw] at he
    · simp [group, reservoirGroup, hv, hw] at he
    · have he' : P.owner (rank ⟨v, hv⟩) = P.owner (rank ⟨w, hw⟩) := by
        simpa [group, reservoirGroup, hv, hw] using he
      have hEdge : adj (rank ⟨v, hv⟩).val (rank ⟨w, hw⟩).val := ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, rfl, hadj⟩
      exact P.owner_ne_of_adj hLoop (fun i r hr s hs => hClasses i r hr s hs) hEdge he'
  have hPres (v : V) (hv : v ∈ prescribed) : group v ∉ ordinary := by
    simp [group, reservoirGroup, hv, ordinary]
  obtain ⟨result, m, hKeep, hBound, hLabels⟩ := exists_ranked_forest_labelling initial hG hg hChild
    group ordinary (reservoirGroup_card_le_two P prescribed rank hRank) hIndependent hPres
    (reservoirRank P prescribed) (reservoirRank_injective P prescribed) (reservoirRank_pos P prescribed)
    sign (fun v _ => reservoirSign_unit P prescribed rank v)
    (fun _ _ _ hv _ hw h => reservoirSign_injective P prescribed rank hRank (hv.trans hw.symm) h) 1
  refine ⟨result, fun p => m (Sum.inl p), hKeep, ?_, ?_⟩
  · intro pair hp
    obtain ⟨hl, hu⟩ := hBound (Sum.inl pair) (Finset.mem_image_of_mem _ hp)
    refine ⟨hl, hu.trans ?_⟩
    have hRankPos := (P.rankBounds pair.val pair.property).1
    simp only [ordinaryMagnitudeBound, reservoirRank, Sum.elim_inl, Nat.add_mul, Nat.one_mul, Nat.cast_add]
    omega
  · intro v hv
    have he : group v.val = Sum.inl (P.owner (rank v)) := by simp [group, reservoirGroup, v.property]
    have hv' : group v.val ∈ ordinary := he.symm ▸ Finset.mem_image_of_mem _ hv
    simpa only [he] using hLabels v.val hv'

end Lax902677Proofs.Compact
