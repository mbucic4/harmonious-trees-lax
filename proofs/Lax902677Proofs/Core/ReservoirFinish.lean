import Lax902677Proofs.BoundedResidualInput
import Lax902677Proofs.Core.QuotaRotations
import Lax902677Proofs.ResidualLeafRoutes
import Lax902677Proofs.TreeCounts

/-! ## Rotation Labelling -/

section

/-! Convert the exact rotation packing to a labelling of the remaining leaves. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem extend_by_rotations (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    {X : Finset ℤ} {z lo hi : ℤ} (hz : z ∈ X)
    (hLabels : Set.range old = (X : Set ℤ))
    (hOldColours : Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) =
      (X.erase z : Set ℤ))
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (P : ResidualRotation X z lo hi (keys.map (old ∘ parent))) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      ∀ v, label v ∈ Set.Ico (lo - P.below) (hi + P.above + 1) := by
  classical
  obtain ⟨index,hIndex⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) P.arrows P.shifts_perm.symm
  let row (v : pending) : ℤ := P.arrows[(index.symm v).val].1
  let col (v : pending) : ℤ := P.arrows[(index.symm v).val].2
  have hEntry (v : pending) : (row v,col v) ∈ P.arrows := List.getElem_mem _
  have hMatch (v : pending) : row v + old (parent v) = col v := by
    have h := hIndex (index.symm v)
    rw [index.apply_symm_apply] at h
    change col v - row v = old (parent v) at h
    omega
  have hRows : Function.Injective row := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (P.rows_nodup.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hCols : Function.Injective col := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (P.columns_nodup.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hfresh (v : pending) : row v ∉ Set.range old := by
    rw [hLabels]
    exact P.rows_fresh _ (hEntry v)
  have hColoursFresh (v : pending) (e : (G.induce pendingᶜ).edgeSet) :
      row v + old (parent v) ≠ edgeSum old e.val := by
    rw [hMatch]
    intro he
    apply P.columns_fresh _ (hEntry v)
    have hm : col v ∈ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) := ⟨e,he.symm⟩
    rwa [hOldColours] at hm
  obtain ⟨label,hInjLabel,hDistinct,hAgree,hNewAgree,hRange⟩ :=
    extend_injective_leaf_labelling pending parent hLeaf old hInj hOld row hRows hfresh
      (fun a b h => hCols (by simpa only [hMatch] using h)) hColoursFresh
  have hUsedLabels : (X : Set ℤ) ⊆ Set.range label := by
    rw [← hLabels]
    rintro x ⟨v,rfl⟩
    exact ⟨v.val,hAgree v⟩
  have hUsedRows (x : ℤ) (hx : x ∈ P.arrows.map Prod.fst) : x ∈ Set.range label := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    let j : Fin P.arrows.length := ⟨i.val, by simpa using i.isLt⟩
    let v := index j
    have h : row v = x :=
      by simpa only [row,v,index.symm_apply_apply,List.get_eq_getElem,List.getElem_map,j] using hi
    exact ⟨v.val,(hNewAgree v).trans h⟩
  have hCovered : Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) := by
    intro e he
    have h : edgeSum label e ∈ Set.range (fun e : G.edgeSet => edgeSum label e.val) := ⟨⟨e,he⟩,rfl⟩
    rw [hRange,hOldColours] at h
    rcases h with h | ⟨v,hv⟩
    · exact hUsedLabels (Finset.mem_erase.mp h).2
    · dsimp only at hv
      rw [hMatch] at hv
      have hc : col v ∈ P.arrows.map Prod.snd := List.mem_map.mpr ⟨(row v,col v),hEntry v,rfl⟩
      have hBal := P.balanced.mem_iff.mp (List.mem_cons_of_mem _ hc)
      rw [← hv]
      rcases List.mem_cons.mp hBal with h | h
      · exact hUsedLabels (h.symm ▸ hz)
      · exact hUsedRows _ h
  refine ⟨label,hInjLabel,hDistinct,hCovered,hAgree,?_⟩
  intro v
  by_cases hv : v ∈ pending
  · have h := (P.inside _ (hEntry ⟨v,hv⟩)).1
    rw [show label v = row ⟨v,hv⟩ from hNewAgree ⟨v,hv⟩]
    exact ⟨h.1,Int.lt_add_one_iff.mpr h.2⟩
  · have hOldMem : old ⟨v,hv⟩ ∈ X := by
      have h : old ⟨v,hv⟩ ∈ Set.range old := ⟨⟨v,hv⟩,rfl⟩
      rwa [hLabels] at h
    obtain ⟨hLo,hHi⟩ := hBounds _ hOldMem
    rw [show label v = old ⟨v,hv⟩ from hAgree ⟨v,hv⟩]
    have hBelow := P.below_nonnegative
    have hAbove := P.above_nonnegative
    change lo ≤ old ⟨v,hv⟩ at hLo
    change old ⟨v,hv⟩ ≤ hi at hHi
    change _ ≤ _ ∧ _ < _
    omega

private theorem count_old_labels [Finite V] (oldSites : Set V)
    (old : oldSites → ℤ) (hinj : Function.Injective old) {X : Finset ℤ}
    (hRange : Set.range old = (X : Set ℤ)) : Nat.card oldSites = X.card := by
  calc
    _ = Nat.card (Set.range old) := Nat.card_congr (Equiv.ofInjective old hinj)
    _ = _ := by rw [hRange]; exact Nat.card_eq_fintype_card.trans (Fintype.card_coe X)

/-- The compact manuscript's rotation lemma, directly on the graph and with
the exact original quota bound. The final zero shift leaves fill unused residues. -/
theorem rainbow_of_quota_rotations [Finite V] {n : ℕ} [NeZero n]
    (hCard : Nat.card V = n) (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (zeroLeavesᶜ : Set V))
    (parent : pending → (pendingᶜ : Set (zeroLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce zeroLeavesᶜ) v.val (parent v).val)
    (hHubNotPending : hub ∉ pending)
    (old : (pendingᶜ : Set (zeroLeavesᶜ : Set V)) → ℤ)
    (hOldZero : old ⟨hub,hHubNotPending⟩ = 0) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums ((G.induce zeroLeavesᶜ).induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    {X : Finset ℤ} {z lo hi : ℤ} (hz : z ∈ X)
    (hLabels : Set.range old = (X : Set ℤ))
    (hOldColours : Set.range (fun e : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet =>
      edgeSum old e.val) = (X.erase z : Set ℤ))
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * (B : ℤ) ∉ X)
    (hPerm : (quotaShifts B qPos quotas).Perm (keys.map (old ∘ parent)))
    (hGap : z - (quotaShifts B qPos quotas).sum < lo)
    (hHoles : hi - lo + 1 - (X.card : ℤ) + ((B : ℤ) - 1) *
      ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  obtain ⟨packed,hPacked⟩ := quota_rotations hB hz hBounds hFall quotas hQuotas hGap
  let P := packed.permuteShifts hPerm
  obtain ⟨routed,hPartial,hColours,hUsed,hAgreement,hRoutedBounds⟩ :=
    extend_by_rotations pending parent hLeaf old hInj hOld keys hKeys hCover hz hLabels hOldColours hBounds P
  have hZero : routed hub = 0 := (hAgreement ⟨hub,hHubNotPending⟩).trans hOldZero
  have hOldCard := count_old_labels pendingᶜ old hInj hLabels
  let : Fintype pending := Fintype.ofFinite pending
  have hKeysCard : keys.length = Nat.card pending := by
    have hAll : keys.toFinset = Finset.univ := by ext v; simp [hCover v]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hAll, List.toFinset_card_of_nodup hKeys]
  have hSplit := Set.ncard_compl_add_ncard pending
  have hZeroSplit := Set.ncard_compl_add_ncard zeroLeaves
  change Nat.card (pendingᶜ : Set (zeroLeavesᶜ : Set V)) + Nat.card pending =
    Nat.card (zeroLeavesᶜ : Set V) at hSplit
  change Nat.card (zeroLeavesᶜ : Set V) + zeroLeaves.ncard = Nat.card V at hZeroSplit
  have hTotalCard : X.card + keys.length + zeroLeaves.ncard = n := by omega
  have hTotalCast : (X.card : ℤ) + (keys.length : ℤ) + (zeroLeaves.ncard : ℤ) = (n : ℤ) := by
    exact_mod_cast hTotalCard
  have hLength := hPerm.length_eq
  rw [List.length_map] at hLength
  have hLengthCast : ((quotaShifts B qPos quotas).length : ℤ) = (keys.length : ℤ) := by
    exact_mod_cast hLength
  have hWidth : hi + P.above + 1 - (lo - P.below) ≤ (n : ℤ) := by
    change hi + packed.above + 1 - (lo - packed.below) ≤ (n : ℤ)
    linarith
  have hSpan (u v : (zeroLeavesᶜ : Set V)) : (routed u - routed v).natAbs < n :=
    int_span_of_Ico (hRoutedBounds u) (hRoutedBounds v) hWidth
  obtain ⟨label,hLabel,_⟩ := rainbow_of_one_hub_integer_partial G hCard zeroLeaves hub hZeroLeaves
    routed hZero hPartial hColours hUsed hSpan
  exact ⟨label,hLabel⟩

end Lax902677Proofs.Compact

end

/-! ## Reservoir Finish -/

section

/-! Finish a reservoir labelling at the hubs once only its least row lacks a colour. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem missing_mem_of_tree [Finite V] (hTree : G.IsTree) (label : V → ℤ)
    (hInj : Function.Injective label) (hDistinct : HasDistinctEdgeSums G label) (z : ℤ)
    (hBalance : Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {z}) :
    z ∈ Set.range label := by
  by_contra hn
  have hBalance' : Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label := by
    rw [hBalance]
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx => ⟨hx, fun he => hn (he ▸ hx)⟩⟩
  have hEdgeInj : Function.Injective (fun e : G.edgeSet => edgeSum label e.val) := fun a b he =>
    Subtype.ext (hDistinct a.property b.property he)
  have hC : Nat.card G.edgeSet = Nat.card V := by
    rw [Nat.card_congr (Equiv.ofInjective _ hEdgeInj), hBalance', ← Nat.card_congr (Equiv.ofInjective label hInj)]
  have hCount := (tree_edge_count hTree)
  change Nat.card G.edgeSet + 1 = Nat.card V at hCount
  omega

theorem rainbow_of_reservoir_quota_finish [Finite V] {n : ℕ} [NeZero n]
    (hCard : Nat.card V = n) (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (zeroLeavesᶜ : Set V))
    (parent : pending → (pendingᶜ : Set (zeroLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce zeroLeavesᶜ) v.val (parent v).val)
    (hTree : ((G.induce zeroLeavesᶜ).induce pendingᶜ).IsTree) (hHubNotPending : hub ∉ pending)
    (old : (pendingᶜ : Set (zeroLeavesᶜ : Set V)) → ℤ)
    (hOldZero : old ⟨hub, hHubNotPending⟩ = 0) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums ((G.induce zeroLeavesᶜ).induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    {z hi : ℤ} (hBounds : ∀ v, old v ∈ Set.Icc z hi)
    (hBalance : Set.range (fun e : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum old e.val) =
      Set.range old \ {z})
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas) (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hPerm : (quotaShifts B qPos quotas).Perm (keys.map (old ∘ parent)))
    (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hHoles : hi - z + 1 - ((Set.range old).ncard : ℤ) + ((B : ℤ) - 1) *
      ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let X := (Set.finite_range old).toFinset
  have hX : Set.range old = (X : Set ℤ) := ((Set.finite_range old).coe_toFinset).symm
  have hZ : z ∈ X := by
    change z ∈ (X : Set ℤ)
    exact hX ▸ missing_mem_of_tree hTree old hInj hOld z hBalance
  have hColours : Set.range (fun e : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum old e.val) =
      (X.erase z : Set ℤ) := by
    rw [hBalance, hX]
    ext x
    simp [and_comm]
  have hRange (x : ℤ) (hx : x ∈ X) : x ∈ Set.Icc z hi := by
    have hx' := hX.symm ▸ (show x ∈ (X : Set ℤ) from hx)
    obtain ⟨v, rfl⟩ := hx'
    exact hBounds v
  have hFall (j : ℕ) (hj : 0 < j) : z - (j : ℤ) * (B : ℤ) ∉ X := by
    intro h
    have hp : 0 < (j : ℤ) * (B : ℤ) := mul_pos (by exact_mod_cast hj) (by exact_mod_cast hB)
    exact (not_le_of_gt (sub_lt_self z hp)) (hRange _ h).1
  have hCount : X.card = (Set.range old).ncard := (Set.ncard_eq_toFinset_card _).symm
  exact rainbow_of_quota_rotations hCard zeroLeaves hub hZeroLeaves pending parent hLeaf hHubNotPending old hOldZero
    hInj hOld keys hKeys hCover hZ hX hColours hRange hB quotas hQuotas hFall hPerm (sub_lt_self _ hSum)
    (by simpa only [hCount] using hHoles)

theorem rainbow_of_reservoir_single_hub [Finite V] {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (label : (zeroLeavesᶜ : Set V) → ℤ) (hZero : label hub = 0) (hInj : Function.Injective label)
    (hDistinct : HasDistinctEdgeSums (G.induce zeroLeavesᶜ) label) {lo hi : ℤ}
    (hBounds : ∀ v, label v ∈ Set.Icc lo hi) (hSpan : hi - lo < (n : ℤ))
    (hBalance : Set.range (fun e : (G.induce zeroLeavesᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {lo}) :
    ∃ full : V → ZMod n, IsRainbowBijection G full := by
  have hCovered : Set.MapsTo (edgeSum label) (G.induce zeroLeavesᶜ).edgeSet (Set.range label) := by
    intro e he
    have h : edgeSum label e ∈ Set.range (fun e : (G.induce zeroLeavesᶜ).edgeSet => edgeSum label e.val) :=
      ⟨⟨e, he⟩, rfl⟩
    rw [hBalance] at h
    exact h.1
  have hWidth : hi + 1 - lo ≤ (n : ℤ) := by omega
  have hWidth' (u v : (zeroLeavesᶜ : Set V)) : (label u - label v).natAbs < n :=
    int_span_of_Ico ⟨(hBounds u).1, Int.lt_add_one_iff.mpr (hBounds u).2⟩
      ⟨(hBounds v).1, Int.lt_add_one_iff.mpr (hBounds v).2⟩ hWidth
  obtain ⟨full, hFull, _⟩ := rainbow_of_one_hub_integer_partial G hCard zeroLeaves hub hZeroLeaves
    label hZero hInj hDistinct hCovered hWidth'
  exact ⟨full, hFull⟩

theorem rainbow_of_reservoir_exclusions [Finite V] {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    {zeroLeaves excluded : Set V} (hZeroSubset : zeroLeaves ⊆ excluded) (hub : (excludedᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (hTree : (G.induce excludedᶜ).IsTree) (old : (excludedᶜ : Set V) → ℤ) (hZero : old hub = 0)
    (hInj : Function.Injective old) (hOld : HasDistinctEdgeSums (G.induce excludedᶜ) old) {z hi : ℤ}
    (hBounds : ∀ v, old v ∈ Set.Icc z hi)
    (hBalance : Set.range (fun e : (G.induce excludedᶜ).edgeSet => edgeSum old e.val) = Set.range old \ {z})
    (parent : residualLeaves zeroLeaves excludedᶜ → (excludedᶜ : Set V))
    (hLeaf : ∀ d, IsLeafAt G d.val.val (parent d).val)
    (keys : List (residualLeaves zeroLeaves excludedᶜ)) (hKeys : keys.Nodup) (hCover : ∀ d, d ∈ keys)
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas) (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hPerm : (quotaShifts B qPos quotas).Perm (keys.map (old ∘ parent)))
    (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hHoles : hi - z + 1 - ((Set.range old).ncard : ℤ) + ((B : ℤ) - 1) *
      ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  have hUsed : (excludedᶜ : Set V) ⊆ zeroLeavesᶜ := fun _ hw hz => hw (hZeroSubset hz)
  let pending := residualLeaves zeroLeaves excludedᶜ
  let e := residualComplementIso G hUsed
  let before := old ∘ e
  let zHub : (zeroLeavesᶜ : Set V) := ⟨hub.val, hUsed hub.property⟩
  have hAtHub : zHub ∉ pending := not_not.mpr hub.property
  let newParent := e.symm ∘ parent
  have hLeaf' (d : pending) : IsLeafAt (G.induce zeroLeavesᶜ) d.val (newParent d).val :=
    ⟨(hLeaf d).1, fun v hv => Subtype.ext ((hLeaf d).2 v.val hv)⟩
  have hRange : Set.range before = Set.range old := e.surjective.range_comp _
  have hColours : Set.range (fun a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      Set.range (fun a : (G.induce excludedᶜ).edgeSet => edgeSum old a.val) := by
    have hCom (a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet) : edgeSum before a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      (fun a : (G.induce excludedᶜ).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext hCom]
    exact e.mapEdgeSet.surjective.range_comp _
  have hDraw : (quotaShifts B qPos quotas).Perm (keys.map (before ∘ newParent)) := by
    simpa only [before, newParent, Function.comp_def, e.apply_symm_apply] using hPerm
  have hTree' : ((G.induce zeroLeavesᶜ).induce pendingᶜ).IsTree := e.isTree_iff.mpr hTree
  exact rainbow_of_reservoir_quota_finish hCard zeroLeaves zHub hZeroLeaves pending newParent hLeaf' hTree' hAtHub before
    hZero (hInj.comp e.injective) (hOld.comp_iso e) keys hKeys hCover (fun v => hBounds (e v))
    (by rw [hColours, hRange]; exact hBalance) hB quotas hQuotas hDraw hSum (by rw [hRange]; exact hHoles)

theorem reservoir_quota_holes_of_remainder_bound {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) {width zeroQuota cap : ℤ}
    (hSum : 0 < (quotaShifts B qPos quotas).sum) (hCap : -cap ≤ (remainderNeg B quotas).sum)
    (hSize : (B : ℤ) * width + ((B : ℤ) - 1) * ((quotaShifts B qPos quotas).sum + cap) ≤ (B : ℤ) * zeroQuota) :
    width + ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ zeroQuota := by
  have hBi : 0 < (B : ℤ) := by exact_mod_cast hB
  have hB₁ : 0 ≤ (B : ℤ) - 1 := by omega
  have hRem := remainderNeg_sum_nonpos B quotas hQuotas
  have hExact := quota_remainder_sum B qPos quotas
  have hEnough : reservedPos B quotas ≤ qPos := by
    by_contra! hn
    have hi : (qPos : ℤ) - (reservedPos B quotas : ℤ) ≤ 0 := by exact sub_nonpos.mpr (by exact_mod_cast hn.le)
    have hNonpos := mul_nonpos_of_nonpos_of_nonneg hi hBi.le
    omega
  have hBound : (B : ℤ) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (quotaShifts B qPos quotas).sum + cap := by
    rw [Nat.cast_sub hEnough, mul_comm]
    omega
  apply le_of_mul_le_mul_left _ hBi
  calc
    (B : ℤ) * (width + ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ)) =
        (B : ℤ) * width + ((B : ℤ) - 1) * ((B : ℤ) * ((qPos - reservedPos B quotas : ℕ) : ℤ)) := by ring
    _ ≤ (B : ℤ) * width + ((B : ℤ) - 1) * ((quotaShifts B qPos quotas).sum + cap) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hBound hB₁)
    _ ≤ _ := hSize

theorem reservoir_quota_remainder_lower {B cap : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hCap : ∀ p ∈ quotas, p.1 ≤ cap) :
    -(B * cap * quotas.length : ℤ) ≤ (remainderNeg B quotas).sum := by
  induction quotas with
  | nil => simp [remainderNeg]
  | cons first rest ih =>
    rcases first with ⟨a, q⟩
    have hSmall : q % B ≤ B := (Nat.mod_lt q hB).le
    have ha : a ≤ cap := hCap _ (List.mem_cons_self ..)
    have hMass : ((q % B : ℕ) : ℤ) * (a : ℤ) ≤ (B : ℤ) * (cap : ℤ) := by
      exact_mod_cast Nat.mul_le_mul hSmall ha
    have hRest := ih (fun p hp => hCap p (List.mem_cons_of_mem _ hp))
    change -(B * cap * (rest.length + 1) : ℤ) ≤
      (List.replicate (q % B) (-(a : ℤ)) ++ remainderNeg B rest).sum
    rw [List.sum_append, List.sum_replicate]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_neg]
    omega

theorem reservoir_quota_holes_of_margin {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) (hCap : ∀ p ∈ quotas, p.1 ≤ B) (hLen : quotas.length ≤ B)
    {width zeroQuota : ℤ} (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hSize : (B : ℤ) * width + ((B : ℤ) - 1) * ((quotaShifts B qPos quotas).sum + (B : ℤ)^3) ≤ (B : ℤ) * zeroQuota) :
    width + ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ zeroQuota := by
  have hBound : (B : ℤ) * B * quotas.length ≤ (B : ℤ)^3 := by
    rw [pow_succ, pow_two]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) (by positivity)
  exact reservoir_quota_holes_of_remainder_bound hB quotas hQuotas hSum
    ((neg_le_neg hBound).trans (reservoir_quota_remainder_lower hB quotas hCap)) hSize

end Lax902677Proofs.Compact

end
