import Lax902677Proofs.Main
import Lax902677Proofs.TwoHubSeeds

/-! Extend a partial rainbow labelling by a matching between pending leaf labels and colours. -/

namespace Lax902677Proofs

variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

/-- Attach leaves whose labels and colours are distinct and avoid the corresponding old sets. -/
theorem extend_injective_leaf_labelling (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → A) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (rows : pending → A) (hRows : Function.Injective rows) (hFresh : ∀ v, rows v ∉ Set.range old)
    (hNew : Function.Injective (fun v : pending => rows v + old (parent v)))
    (hDisjoint : ∀ v : pending, ∀ e : (G.induce pendingᶜ).edgeSet,
      rows v + old (parent v) ≠ edgeSum old e.val) :
    ∃ label : V → A, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧ (∀ v : pending, label v.val = rows v) ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) =
        Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) ∪
          Set.range (fun v : pending => rows v + old (parent v)) := by
  classical
  let label (v : V) := if hv : v ∈ pending then rows ⟨v, hv⟩ else old ⟨v, hv⟩
  have hOldValue (v : (pendingᶜ : Set V)) : label v.val = old v := by
    have hn : v.val ∉ pending := v.property
    simp [label, hn]
  have hNewValue (v : pending) : label v.val = rows v := by simp [label, v.property]
  have hLabelInj : Function.Injective label := by
    intro v w he
    by_cases hv : v ∈ pending
    · let vx : pending := ⟨v, hv⟩
      rw [show label v = rows vx from hNewValue vx] at he
      by_cases hw : w ∈ pending
      · let wx : pending := ⟨w, hw⟩
        rw [show label w = rows wx from hNewValue wx] at he
        exact congrArg Subtype.val (hRows he)
      · let wx : (pendingᶜ : Set V) := ⟨w, hw⟩
        rw [show label w = old wx from hOldValue wx] at he
        exact (hFresh vx ⟨wx, he.symm⟩).elim
    · let vx : (pendingᶜ : Set V) := ⟨v, hv⟩
      rw [show label v = old vx from hOldValue vx] at he
      by_cases hw : w ∈ pending
      · let wx : pending := ⟨w, hw⟩
        rw [show label w = rows wx from hNewValue wx] at he
        exact (hFresh wx ⟨vx, he⟩).elim
      · let wx : (pendingᶜ : Set V) := ⟨w, hw⟩
        rw [show label w = old wx from hOldValue wx] at he
        exact congrArg Subtype.val (hInj he)
  let insert := (SimpleGraph.Embedding.induce (G := G) pendingᶜ).toHom.mapEdgeSet
  let newEdge (v : pending) : G.edgeSet := ⟨s(v.val, (parent v).val), (hLeaf v).1⟩
  let embed : ((G.induce pendingᶜ).edgeSet ⊕ pending) → G.edgeSet := Sum.elim insert newEdge
  have hEdgeSurj : Function.Surjective embed := by
    have go {v w : V} (ha : G.Adj v w) : ∃ t, embed t = (⟨s(v, w), ha⟩ : G.edgeSet) := by
      by_cases hv : v ∈ pending
      · let v' : pending := ⟨v, hv⟩
        have hp := (hLeaf v').2 w ha
        exact ⟨Sum.inr v', Subtype.ext (congrArg (fun t => s(v, t)) hp.symm)⟩
      by_cases hw : w ∈ pending
      · let w' : pending := ⟨w, hw⟩
        have hp := (hLeaf w').2 v ha.symm
        exact ⟨Sum.inr w', Subtype.ext ((congrArg (fun t => s(w, t)) hp.symm).trans Sym2.eq_swap)⟩
      · let e : (G.induce pendingᶜ).edgeSet := ⟨s(⟨v, hv⟩, ⟨w, hw⟩), ha⟩
        exact ⟨Sum.inl e, rfl⟩
    rintro ⟨e, he⟩
    revert he
    exact e.inductionOn (fun v w ha => go ha)
  have hOldColour (e : (G.induce pendingᶜ).edgeSet) :
      edgeSum label (embed (Sum.inl e)).val = edgeSum old e.val := by
    change edgeSum label (e.val.map Subtype.val) = edgeSum old e.val
    rw [← edgeSum_comp, show label ∘ Subtype.val = old from funext hOldValue]
  have hNewColour (v : pending) : edgeSum label (embed (Sum.inr v)).val = rows v + old (parent v) := by
    change label v.val + label (parent v).val = _
    rw [hNewValue, hOldValue]
  have hAllColour : Function.Injective (fun e => edgeSum label (embed e).val) := by
    rintro (e | v) (f | w) h <;> dsimp only at h
    · rw [hOldColour, hOldColour] at h
      exact congrArg Sum.inl (Subtype.ext (hOld e.property f.property h))
    · rw [hOldColour, hNewColour] at h
      exact (hDisjoint w e h.symm).elim
    · rw [hNewColour, hOldColour] at h
      exact (hDisjoint v f h).elim
    · rw [hNewColour, hNewColour] at h
      exact congrArg Sum.inr (hNew h)
  refine ⟨label, hLabelInj, ?_, hOldValue, hNewValue, ?_⟩
  · intro e he f hf h
    obtain ⟨a, ha⟩ := hEdgeSurj ⟨e, he⟩
    obtain ⟨b, hb⟩ := hEdgeSurj ⟨f, hf⟩
    have hab : a = b := hAllColour (by
      change edgeSum label (embed a).val = edgeSum label (embed b).val
      rw [ha, hb]
      exact h)
    exact congrArg Subtype.val (ha.symm.trans ((congrArg embed hab).trans hb))
  · ext colour
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨(edge | v), rfl⟩ := hEdgeSurj e
      · exact Or.inl ⟨edge, (hOldColour edge).symm⟩
      · exact Or.inr ⟨v, (hNewColour v).symm⟩
    · rintro (⟨e, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨embed (Sum.inl e), hOldColour e⟩
      · exact ⟨embed (Sum.inr v), hNewColour v⟩

/-- A bijective assignment of the unused labels to pending leaves extends the partial labelling
when the newly supplied colours are distinct and avoid the previous colours. -/
theorem rainbow_of_leaf_matching (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → A) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (rows : pending ≃ ((Set.range old)ᶜ : Set A))
    (hNew : Function.Injective (fun v : pending => (rows v).val + old (parent v)))
    (hDisjoint : ∀ v : pending, ∀ e : (G.induce pendingᶜ).edgeSet,
      (rows v).val + old (parent v) ≠ edgeSum old e.val) :
    ∃ label : V → A, IsRainbowBijection G label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  classical
  obtain ⟨label, hInjective, hColours, hOldValue, hNewValue, _⟩ :=
    extend_injective_leaf_labelling pending parent hLeaf old hInj hOld (fun v => (rows v).val)
      (fun _ _ h => rows.injective (Subtype.ext h)) (fun v => (rows v).property) hNew hDisjoint
  refine ⟨label, ⟨⟨hInjective, ?_⟩, hColours⟩, hOldValue⟩
  intro x
  by_cases hx : x ∈ Set.range old
  · obtain ⟨v, rfl⟩ := hx
    exact ⟨v.val, hOldValue v⟩
  · obtain ⟨v, hv⟩ := rows.surjective ⟨x, hx⟩
    exact ⟨v.val, (hNewValue v).trans (congrArg Subtype.val hv)⟩

/-- If every used colour is a used label, the remaining leaves at a zero-labelled hub may
take every unused label. -/
theorem rainbow_of_one_hub_partial [Finite V] [Finite A] (hCard : Nat.card V = Nat.card A)
    (pending : Set V) (hub : (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val hub.val)
    (old : (pendingᶜ : Set V) → A) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old) (hZero : old hub = 0)
    (hUsed : ∀ e : (G.induce pendingᶜ).edgeSet, edgeSum old e.val ∈ Set.range old) :
    ∃ label : V → A, IsRainbowBijection G label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  classical
  let : Fintype pending := Fintype.ofFinite _
  let : Fintype ((Set.range old)ᶜ : Set A) := Fintype.ofFinite _
  have h₁ := Set.ncard_compl_add_ncard pending
  have h₂ := Set.ncard_compl_add_ncard (Set.range old)
  have hRange : Nat.card (pendingᶜ : Set V) = Nat.card (Set.range old) :=
    Nat.card_congr (Equiv.ofInjective old hInj)
  have hUnused : Fintype.card pending = Fintype.card ((Set.range old)ᶜ : Set A) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change (pendingᶜ : Set V).ncard = (Set.range old).ncard at hRange
    change pending.ncard = ((Set.range old)ᶜ : Set A).ncard
    omega
  let rows := Fintype.equivOfCardEq hUnused
  refine rainbow_of_leaf_matching pending (fun _ => hub) hLeaf old hInj hOld rows ?_ ?_
  · intro u v he
    exact rows.injective (Subtype.ext (by simpa [hZero] using he))
  · intro v e he
    have hRow : (rows v).val = edgeSum old e.val := by simpa [hZero] using he
    exact (rows v).property (hRow.symm ▸ hUsed e)

/-- A binary flow with the required sizes completes a rainbow labelling at the two hubs. -/
theorem rainbow_of_two_hub_flow [Finite V] [Finite A] (left right : Set V) (hDisj : Disjoint left right)
    (first second : ((left ∪ right)ᶜ : Set V))
    (hLeft : ∀ v : left, IsLeafAt G v.val first.val) (hRight : ∀ v : right, IsLeafAt G v.val second.val)
    (old : ((left ∪ right)ᶜ : Set V) → A) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce ((left ∪ right)ᶜ)) old)
    (step : A) (hZero : old first = 0) (hStep : old second = step)
    (usedCols : Set A) (hUsed : ∀ e : (G.induce ((left ∪ right)ᶜ)).edgeSet, edgeSum old e.val ∈ usedCols)
    (direction : A → Bool) (hFlow : TwoShift.BinaryFlow step (Set.range old) usedCols direction)
    (hLeftCount : Nat.card left = Nat.card {x : ((Set.range old)ᶜ : Set A) // direction x.val = false})
    (hRightCount : Nat.card right = Nat.card {x : ((Set.range old)ᶜ : Set A) // direction x.val = true}) :
    ∃ label : V → A, IsRainbowBijection G label ∧
      ∀ v : ((left ∪ right)ᶜ : Set V), label v.val = old v := by
  classical
  let Available := ((Set.range old)ᶜ : Set A)
  let lrows : left ≃ {x : Available // direction x.val = false} := by
    let : Fintype left := Fintype.ofFinite _
    let : Fintype {x : Available // direction x.val = false} := Fintype.ofFinite _
    exact Fintype.equivOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using hLeftCount)
  let rrows : right ≃ {x : Available // direction x.val = true} := by
    let : Fintype right := Fintype.ofFinite _
    let : Fintype {x : Available // direction x.val = true} := Fintype.ofFinite _
    exact Fintype.equivOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using hRightCount)
  let pending := left ∪ right
  have hOnlyRight (v : pending) (h : v.val ∉ left) : v.val ∈ right :=
    (show v.val ∈ left ∨ v.val ∈ right from v.property).resolve_left h
  let parent (v : pending) := if v.val ∈ left then first else second
  let makeRow (v : pending) : Available := if h : v.val ∈ left then (lrows ⟨v.val, h⟩).val
    else (rrows ⟨v.val, hOnlyRight v h⟩).val
  have hMakeLeft (v : pending) (h : v.val ∈ left) : makeRow v = (lrows ⟨v.val, h⟩).val := by
    simp [makeRow, h]
  have hMakeRight (v : pending) (h : v.val ∉ left) : makeRow v = (rrows ⟨v.val, hOnlyRight v h⟩).val := by
    simp [makeRow, h]
  have hMakeInj : Function.Injective makeRow := by
    intro u v he
    by_cases hu : u.val ∈ left <;> by_cases hv : v.val ∈ left
    · rw [hMakeLeft u hu, hMakeLeft v hv] at he
      exact Subtype.ext (congrArg (fun w : left => w.val) (lrows.injective (Subtype.ext he)))
    · rw [hMakeLeft u hu, hMakeRight v hv] at he
      have hVal := congrArg (fun x : Available => direction x.val) he
      rw [(lrows ⟨u.val, hu⟩).property, (rrows ⟨v.val, hOnlyRight v hv⟩).property] at hVal
      cases hVal
    · rw [hMakeRight u hu, hMakeLeft v hv] at he
      have hVal := congrArg (fun x : Available => direction x.val) he
      rw [(rrows ⟨u.val, hOnlyRight u hu⟩).property, (lrows ⟨v.val, hv⟩).property] at hVal
      cases hVal
    · rw [hMakeRight u hu, hMakeRight v hv] at he
      exact Subtype.ext (congrArg (fun w : right => w.val) (rrows.injective (Subtype.ext he)))
  have hMakeSurj : Function.Surjective makeRow := by
    intro x
    cases h : direction x.val with
    | false =>
      obtain ⟨v, hv⟩ := lrows.surjective ⟨x, h⟩
      let z : pending := ⟨v.val, Or.inl v.property⟩
      exact ⟨z, (hMakeLeft z v.property).trans (congrArg Subtype.val hv)⟩
    | true =>
      obtain ⟨v, hv⟩ := rrows.surjective ⟨x, h⟩
      let z : pending := ⟨v.val, Or.inr v.property⟩
      have hz : z.val ∉ left := fun he => Set.disjoint_left.mp hDisj he v.property
      exact ⟨z, (hMakeRight z hz).trans (congrArg Subtype.val hv)⟩
  let rows := Equiv.ofBijective makeRow ⟨hMakeInj, hMakeSurj⟩
  obtain ⟨cols, hCols⟩ := TwoShift.matching hFlow
  have hLeaf (v : pending) : IsLeafAt G v.val (parent v).val := by
    by_cases h : v.val ∈ left
    · simpa only [parent, h, ite_true] using hLeft ⟨v.val, h⟩
    · simpa only [parent, h, ite_false] using hRight ⟨v.val, hOnlyRight v h⟩
  have hNewCol (v : pending) : (rows v).val + old (parent v) = (cols (rows v)).val := by
    change (makeRow v).val + old (parent v) = (cols (makeRow v)).val
    rw [hCols]
    by_cases h : v.val ∈ left
    · rw [hMakeLeft v h]
      simp [parent, h, hZero, TwoShift.destination, (lrows ⟨v.val, h⟩).property]
    · rw [hMakeRight v h]
      simp [parent, h, hStep, TwoShift.destination, (rrows ⟨v.val, hOnlyRight v h⟩).property]
  refine rainbow_of_leaf_matching pending parent hLeaf old hInj hOld rows ?_ ?_
  · intro u v he
    dsimp only at he
    rw [hNewCol, hNewCol] at he
    exact rows.injective (cols.injective (Subtype.ext he))
  · intro v e he
    rw [hNewCol] at he
    exact (cols (rows v)).property (he.symm ▸ hUsed e)

/-- A short-span integer partial labelling can be reduced modulo the order of the tree and
completed at its zero-labelled hub. -/
theorem rainbow_of_one_hub_integer_partial [Finite V] {n : ℕ} [NeZero n]
    (G : SimpleGraph V) (hCard : Nat.card V = n) (pending : Set V)
    (hub : (pendingᶜ : Set V)) (hLeaf : ∀ v : pending, IsLeafAt G v.val hub.val)
    (old : (pendingᶜ : Set V) → ℤ) (hZero : old hub = 0)
    (hInj : Function.Injective old) (hDistinct : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (hUsed : Set.MapsTo (edgeSum old) (G.induce pendingᶜ).edgeSet (Set.range old))
    (hSpan : ∀ u v, (old u - old v).natAbs < n) :
    ∃ label : V → ZMod n, IsRainbowBijection G label ∧
      ∀ v : (pendingᶜ : Set V), label v.val = (old v : ZMod n) := by
  have hInteger : IsRootedIntegerLabelling (G.induce pendingᶜ) hub old :=
    ⟨hZero, fun _ _ h => Or.inl (hInj h), fun _ _ _ _ hu hv => hInj (hu.trans hv.symm), hDistinct, hUsed⟩
  obtain ⟨hZero', hDistinct', hUsed'⟩ := hInteger.reduce hSpan
  let reduce (v : (pendingᶜ : Set V)) : ZMod n := old v
  have hReduceInj : Function.Injective reduce := by
    intro u v he
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (old u) (old v) n).mp he
    have hBound : (old v - old u).natAbs < (n : ℤ).natAbs := by simpa using hSpan v u
    exact hInj ((sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hBound)).symm)
  have hn : Nat.card V = Nat.card (ZMod n) := by
    rw [hCard, Nat.card_eq_fintype_card, ZMod.card]
  exact rainbow_of_one_hub_partial hn pending hub hLeaf reduce hReduceInj hDistinct' hZero'
    (fun e => hUsed' e.property)

end Lax902677Proofs
