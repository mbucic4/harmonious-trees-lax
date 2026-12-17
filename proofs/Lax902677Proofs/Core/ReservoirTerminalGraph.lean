import Lax902677Proofs.BoundedResidualInput
import Lax902677Proofs.Core.ArrowPatch
import Lax902677Proofs.Core.GraphClosingRound
import Lax902677Proofs.Core.OrdinaryDomain
import Lax902677Proofs.Core.ReservoirRouteNetwork
import Lax902677Proofs.Core.TripleFinish
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! ## Pair Cycles -/

section

/-! Place the unused opposite leaf pairs in a common interval, avoiding all
earlier labels without paying the sum of their shift magnitudes. -/

namespace Lax902677Proofs.Compact

private theorem fresh_pair_base (used slots : Finset ℤ) (shift : ℤ) (hRoom : 2 * used.card < slots.card) :
    ∃ t ∈ slots, t ∉ used ∧ t + shift ∉ used := by
  let blocked := used ∪ used.image (· - shift)
  have hBound : blocked.card ≤ 2 * used.card := by
    have h := (Finset.card_union_le used (used.image (· - shift))).trans
      (Nat.add_le_add_left Finset.card_image_le used.card)
    change (used ∪ used.image (· - shift)).card ≤ _
    omega
  have hSome : ∃ t ∈ slots, t ∉ blocked := by
    by_contra! no
    have h := Finset.card_le_card (show slots ⊆ blocked from fun t ht => no t ht)
    omega
  obtain ⟨t, ht, hn⟩ := hSome
  exact ⟨t, ht, fun h => hn (Finset.mem_union_left _ h), fun h => hn (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨t + shift, h, by omega⟩))⟩

/-- Give every remaining pair with shifts `a,-a` the two labels `t,t+a`.
Freshness requires only enough base choices to avoid the occupied sites. -/
theorem place_opposite_pair_cycles (shifts : List ℤ) (used : Finset ℤ) (origin maxShift : ℤ)
    (slots : ℕ) (hShift : ∀ a ∈ shifts, 0 < a ∧ a ≤ maxShift)
    (hRoom : 2 * (used.card + 2 * shifts.length) < slots + 1) :
    ∃ arrows : List (ℤ × ℤ),
      arrows.map (fun a => a.2 - a.1) = (shifts.map (fun a => [a, -a])).flatten ∧
      (arrows.map Prod.fst).Nodup ∧ (arrows.map Prod.snd).Nodup ∧
      (arrows.map Prod.fst).Perm (arrows.map Prod.snd) ∧
      ∀ a ∈ arrows, a.1 ∉ used ∧ a.2 ∉ used ∧
        a.1 ∈ Set.Icc origin (origin + slots + maxShift) ∧ a.2 ∈ Set.Icc origin (origin + slots + maxShift) := by
  induction shifts generalizing used with
  | nil => exact ⟨[], rfl, .nil, .nil, .nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons s shifts ih =>
    let interval := Finset.Icc origin (origin + slots)
    have hInterval : interval.card = slots + 1 := by
      unfold interval
      rw [Int.card_Icc]
      omega
    have hRoom' : 2 * used.card < interval.card := by
      rw [hInterval]
      omega
    obtain ⟨t, ht, h1, h2⟩ := fresh_pair_base used interval s hRoom'
    obtain ⟨hS, hMax⟩ := hShift s List.mem_cons_self
    let used' := insert t (insert (t + s) used)
    have hDifferent : t ≠ t + s := by omega
    have hNew : t ∉ insert (t + s) used := by simp [hDifferent, h1]
    have hSize : used'.card = used.card + 2 := by
      simp [used', Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem hNew, Nat.add_assoc]
    have hRoomNext : 2 * (used'.card + 2 * shifts.length) < slots + 1 := by
      rw [hSize]
      simp only [List.length_cons] at hRoom
      omega
    obtain ⟨arrows, hShifts, hRows, hCols, hPerm, hAvoid⟩ := ih used'
      (fun a ha => hShift a (List.mem_cons_of_mem _ ha)) hRoomNext
    have hT : t ∈ Set.Icc origin (origin + slots + maxShift) := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
      exact ⟨hl, by omega⟩
    have hTS : t + s ∈ Set.Icc origin (origin + slots + maxShift) := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
      exact ⟨by omega, by omega⟩
    have hOld : used ⊆ used' := fun u hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
    have hNewSite {pick : ℤ × ℤ → ℤ} (hPick : ∀ a, pick a = a.1 ∨ pick a = a.2) (x : ℤ)
        (hx : x ∈ used') : x ∉ arrows.map pick := by
      intro he
      obtain ⟨a, ha, he⟩ := List.mem_map.mp he
      obtain ⟨hn1, hn2, _, _⟩ := hAvoid a ha
      rcases hPick a with h | h
      · exact hn1 ((h.symm.trans he) ▸ hx)
      · exact hn2 ((h.symm.trans he) ▸ hx)
    have hRowT := hNewSite (pick := Prod.fst) (fun _ => Or.inl rfl) t (Finset.mem_insert_self _ _)
    have hRowTS := hNewSite (pick := Prod.fst) (fun _ => Or.inl rfl) (t + s)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hColT := hNewSite (pick := Prod.snd) (fun _ => Or.inr rfl) t (Finset.mem_insert_self _ _)
    have hColTS := hNewSite (pick := Prod.snd) (fun _ => Or.inr rfl) (t + s)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    refine ⟨(t, t + s) :: (t + s, t) :: arrows, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hShifts]
    · exact List.nodup_cons.mpr ⟨by simp [hDifferent, hRowT], List.nodup_cons.mpr ⟨hRowTS, hRows⟩⟩
    · exact List.nodup_cons.mpr ⟨by simp [hDifferent.symm, hColTS], List.nodup_cons.mpr ⟨hColT, hCols⟩⟩
    · exact (List.Perm.swap (t + s) t _).trans (hPerm.cons t |>.cons (t + s))
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨h1, h2, hT, hTS⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨h2, h1, hTS, hT⟩
      obtain ⟨h1', h2', hr, hc⟩ := hAvoid a ha
      exact ⟨fun h => h1' (hOld h), fun h => h2' (hOld h), hr, hc⟩

end Lax902677Proofs.Compact

end

/-! ## Ordinary Pair Finish -/

section

/-! Assign all matched heavy leaves on disjoint neutral two-cycles. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem install_saved_pairs (P : PartialRows parent root) (keys : List V) (hN : keys.Nodup)
    (hFresh : ∀ v ∈ keys, v ∉ P.used) (hParent : ∀ v ∈ keys, parent v ∈ P.used)
    (shifts : List ℤ) (origin maxShift : ℤ) (slots : ℕ)
    (hShift : ∀ a ∈ shifts, 0 < a ∧ a ≤ maxShift)
    (hGraphShifts : (keys.map (P.value ∘ parent)).Perm (shifts.map (fun a => [a,-a])).flatten)
    (hRoom : 2*((P.rows.map Prod.snd).toFinset.card + 2*shifts.length) < slots+1) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst).Perm keys ∧ Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧
      Q.Transfer [] [] ∧
      ∀ t ∈ Q.newRows.map Prod.snd, t ∈ Set.Icc origin (origin+slots+maxShift) := by
  obtain ⟨arrows,hArrows,hRows,_,hPerm,hAvoid⟩ :=
    place_opposite_pair_cycles shifts (P.rows.map Prod.snd).toFinset origin maxShift slots hShift hRoom
  have hValFresh (y : ℤ) (hy : y ∈ arrows.map Prod.fst) : y ∉ P.rows.map Prod.snd := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact fun h => (hAvoid e he).1 (List.mem_toFinset.mpr h)
  obtain ⟨Q,hQKeys,hQVals,hRestore,hTemp,hCols⟩ :=
    P.exists_arrow_patch keys hN hFresh hParent arrows (hArrows.symm ▸ hGraphShifts) hRows hValFresh
  have hTransfer : Q.Transfer [] [] := Q.arrow_transfer arrows hRestore hQVals hCols
    (by simpa only [List.nil_append,List.append_nil] using hPerm.symm)
  refine ⟨Q,hQKeys,hRestore,hTemp,hTransfer,?_⟩
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (hQVals ▸ ht)
  exact (hAvoid e he).2.2.1

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Ordinary Pair Restore -/

section

/-! Restore the paired heavy leaves after all ordinary layers. The scale
of each old shift is read from the row table, including in the one-hub case. -/

namespace Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

private theorem pair_length (l : List ℤ) :
    (l.map (fun a => [a,-a])).flatten.length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,ih,List.length_cons]
    simp [Nat.mul_add,Nat.add_comm]

private theorem pair_scale (l : List ℤ) (s : ℤ) :
    (l.map (fun a => [a,-a])).flatten.map (s*·) =
      ((l.map (s*·)).map (fun a => [a,-a])).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih,List.map_nil,mul_neg]

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

theorem matched_length : 2*tab.pairShifts.length = tab.matched.length := by
  have h := congrArg List.length tab.pairValues
  rw [List.length_map,pair_length] at h
  exact h.symm

theorem matched_offHub {v} (hv : v ∈ tab.matched) : v ∈ p.offHubVertices i := by
  obtain ⟨u,hu,hl⟩ := (tab.pairInventory v).mp (List.mem_append_right _ hv)
  exact p.heavy_leaf_offHub i L hu hl

theorem matched_card : tab.matched.length ≤ (p.offHubVertices i).card := by
  have h : tab.matched.toFinset ⊆ p.offHubVertices i :=
    fun _ hv => tab.matched_offHub (List.mem_toFinset.mp hv)
  simpa only [List.toFinset_card_of_nodup (List.nodup_append.mp tab.pairKeys).2.1] using Finset.card_le_card h

set_option maxHeartbeats 900000 in
theorem restore_pairs (hg : p.hubs i j ∈ skeletonVertices (G i)) (hHeavy : p.heavy i L ⊆ fixed)
    (P Q : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j))
    (hKeep : RoundPiece.Keeps tab.rows P)
    (ambient saved boundary : Finset (Fin (n i))) (s H : ℤ) (hs : 0 < s) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hPhase : RowPhase P Q ambient tab.active saved boundary s H)
    (hAway : ∀ v ∈ tab.matched, v ∉ ambient)
    (hSaved : saved ⊆ tab.active) :
    ∃ R : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j),
      RoundPiece.Keeps Q R ∧ RowPhase tab.rows R (ambient ∪ p.offHubVertices i) (p.offHubVertices i)
        saved boundary s (H+((2*(ambient.card+(p.offHubVertices i).card) : ℕ):ℤ)+s*E) := by
  let D := ParentDepth.ofTree hT (p.hubs i j)
  have hPar (v) (hv : v ∈ tab.matched) : D.parent v ∈ tab.rows.used := by
    obtain ⟨u,hu,hl⟩ := (tab.pairInventory _).mp (List.mem_append_right _ hv)
    have he : D.parent v = u := parent_of_direct_leaf i hT hg (mem_directLeavesFinset.mpr hl)
    rw [he]
    exact (tab.use _).mpr (.inl (hHeavy hu))
  have hUsed (v) (hv : v ∈ tab.rows.used) : v ∈ Q.used ∧ Q.value v = s*tab.rows.value v := by
    obtain ⟨hu,he⟩ := hKeep _ hv
    exact ⟨(hPhase.kept _ hu).1,by rw [(hPhase.kept _ hu).2,he]⟩
  have hMap : tab.matched.map (Q.value ∘ D.parent) =
      ((tab.pairShifts.map (s*·)).map (fun a => [a,-a])).flatten := by
    rw [← pair_scale,← tab.pairValues,List.map_map]
    exact List.map_congr_left (fun v hv => (hUsed _ (hPar v hv)).2)
  have hCard : (Q.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (Q.rows.map Prod.fst).toFinset ⊆ ambient :=
      fun v hv => hPhase.domain v (List.mem_toFinset.mp hv)
    rw [List.toFinset_card_of_nodup Q.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup Q.keys_nodup,List.length_map] using Finset.card_le_card h
  let slots := 2*(ambient.card+(p.offHubVertices i).card)
  have hRoom : 2*((Q.rows.map Prod.snd).toFinset.card+2*(tab.pairShifts.map (s*·)).length) < slots+1 := by
    rw [List.length_map,tab.matched_length]
    have := tab.matched_card
    dsimp [slots]
    omega
  obtain ⟨R,hKeys,hR,hN,hTransfer,hBound⟩ := Q.install_saved_pairs tab.matched
    (List.nodup_append.mp tab.pairKeys).2.1 (fun v hv hu => hAway _ hv (hPhase.domain v hu))
    (fun v hv => (hUsed _ (hPar v hv)).1) (tab.pairShifts.map (s*·)) 0 (s*E) slots (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨mul_pos hs (tab.pairMagnitude b hb).1,
        mul_le_mul_of_nonneg_left (tab.pairMagnitude b hb).2 hs.le⟩)
    (List.Perm.of_eq hMap) hRoom
  have hNew (v) : v ∈ R.apply.used ↔ v ∈ Q.used ∨ v ∈ tab.matched := by
    rw [R.used_append,List.mem_append,hKeys.mem_iff]
  have hk := (RoundPiece.Keeps.refl Q).extend R
  refine ⟨R.apply,hk,⟨?_,?_,?_,?_,?_,hTransfer.balance hPhase.balanced (by rfl),?_⟩⟩
  · intro v hv
    obtain ⟨hu,he⟩ := hUsed v hv
    exact ⟨(hk v hu).1,(hk v hu).2.trans he⟩
  · intro v hv
    exact Finset.mem_union.mpr (((hNew v).mp hv).imp (hPhase.domain v) tab.matched_offHub)
  · intro v hv hn
    apply (hNew v).mpr
    by_cases h : v ∈ tab.matched
    · exact .inr h
    · exact .inl (hPhase.covers v (Finset.mem_sdiff.mpr ⟨hv,by simpa using h⟩) hn)
  · intro v hv hu
    exact ((hNew v).mp hu).elim (hPhase.untouched v hv)
      (fun h => (Finset.mem_sdiff.mp (hSaved hv)).2 (List.mem_toFinset.mpr h))
  · change (Q.temporary \ R.restore) ∪ R.newTemporary = _
    simp [hR,hN,hPhase.temporary]
  · intro a ha
    change |a| ≤ H+(slots:ℤ)+s*E
    rw [R.values_append,List.mem_append] at ha
    rcases ha with ha|ha
    · have := hPhase.bound a ha
      have : 0 ≤ s*E := mul_nonneg hs.le hE
      omega
    · obtain ⟨h₁,h₂⟩ := hBound a ha
      rw [abs_of_nonneg h₁]
      omega

end Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

end

/-! ## Positive Chain -/

section

/-! Extend the least missing colour downwards by all unmatched positive shifts. -/

namespace Lax902677Proofs.Compact

def positiveChain : ℤ → List ℤ → List (ℤ × ℤ)
  | _, [] => []
  | top, shift :: rest => (top - shift, top) :: positiveChain (top - shift) rest

theorem positiveChain_shifts (top : ℤ) (shifts : List ℤ) :
    (positiveChain top shifts).map (fun a => a.2 - a.1) = shifts := by
  induction shifts generalizing top with
  | nil => rfl
  | cons a rest ih => simp [positiveChain, ih]

theorem positiveChain_balanced (top : ℤ) (shifts : List ℤ) :
    ((top - shifts.sum) :: (positiveChain top shifts).map Prod.snd).Perm
      (top :: (positiveChain top shifts).map Prod.fst) := by
  induction shifts generalizing top with
  | nil => simp [positiveChain]
  | cons a rest ih =>
    let bottom := top - (a :: rest).sum
    let tail := positiveChain (top - a) rest
    have hEq : bottom = top - a - rest.sum := by simp [bottom]; ring
    change (bottom :: top :: tail.map Prod.snd).Perm (top :: (top - a) :: tail.map Prod.fst)
    have hSwap := List.Perm.swap top bottom (tail.map Prod.snd)
    exact hSwap.trans ((hEq ▸ ih (top - a)).cons top)

theorem positiveChain_bounds (top : ℤ) (shifts : List ℤ) (hPos : ∀ a ∈ shifts, 0 < a) :
    ((positiveChain top shifts).map Prod.fst).Nodup ∧ ((positiveChain top shifts).map Prod.snd).Nodup ∧
    ∀ a ∈ positiveChain top shifts, a.1 ∈ Set.Ico (top - shifts.sum) top ∧
      a.2 ∈ Set.Ioc (top - shifts.sum) top := by
  induction shifts generalizing top with
  | nil => simp [positiveChain]
  | cons s shifts ih =>
    let tail := positiveChain (top - s) shifts
    obtain ⟨hRows, hCols, hBounds⟩ := ih (top - s) (fun a ha => hPos a (List.mem_cons_of_mem _ ha))
    have hS := hPos s List.mem_cons_self
    have hSum : 0 ≤ shifts.sum := List.sum_nonneg (fun a ha => (hPos a (List.mem_cons_of_mem _ ha)).le)
    change (((top - s, top) :: tail).map Prod.fst).Nodup ∧ (((top - s, top) :: tail).map Prod.snd).Nodup ∧ _
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_, hRows⟩, ⟨?_, hCols⟩, fun a ha => ?_⟩
    · intro ha
      obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
      have hu := (hBounds a ha).1.2
      omega
    · intro ha
      obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
      have hu := (hBounds a ha).2.2
      omega
    · change a ∈ (top - s, top) :: tail at ha
      simp only [List.sum_cons]
      rcases List.mem_cons.mp ha with he | ha
      · subst a
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩⟩
      · have hh := hBounds a ha
        exact ⟨⟨by have := hh.1.1; omega, by have := hh.1.2; omega⟩,
          ⟨by have := hh.2.1; omega, by have := hh.2.2; omega⟩⟩

end Lax902677Proofs.Compact

end

/-! ## Terminal Leaves -/

section

/-! Finish the integer labelling after the compact reservoir has paired the
core arrows. Remaining positive shifts extend the chain, and opposite
shifts are inserted as fresh two-cycles. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} {G : SimpleGraph V}

private theorem terminal_balance_logic {oldRows oldCols top low chainRows chainCols cycleRows cycleCols : Prop}
    (hold : oldRows ↔ top ∨ oldCols)
    (hchain : low ∨ chainCols ↔ top ∨ chainRows)
    (hcycles : cycleRows ↔ cycleCols) :
    oldRows ∨ (chainRows ∨ cycleRows) ↔ low ∨ (oldCols ∨ (chainCols ∨ cycleCols)) := by
  tauto

/-- When the remaining leaf shifts are positive unmatched shifts and
opposite pairs, there is a complete integer labelling. Its least label is
the only missing colour, and paired shifts require only a linear interval. -/
theorem finish_terminal_leaves (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (top upper origin maxShift : ℤ) (slots : ℕ) (positive pairs : List ℤ)
    (hOrigin : top < origin) (hPositive : ∀ a ∈ positive, 0 < a)
    (hPair : ∀ a ∈ pairs, 0 < a ∧ a ≤ maxShift)
    (hOldBound : ∀ v, old v ∈ Set.Icc top upper)
    (hOldBalance : Set.range old = insert top (Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val)))
    (hOldMissing : top ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val))
    (hShift : (keys.map (old ∘ parent)).Perm (positive ++ (pairs.map (fun a => [a, -a])).flatten))
    [Finite V]
    (hRoom : 2 * ((Set.range old).ncard + positive.length + 2 * pairs.length) < slots + 1) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      (∀ v, label v ∈ Set.Icc (top - positive.sum) (max upper (origin + slots + maxShift))) ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {top - positive.sum} := by
  classical
  let R := Set.range old
  let C := Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val)
  let low := top - positive.sum
  let chain := positiveChain top positive
  let oldSites := (Set.finite_range old).toFinset
  let chainRows := (chain.map Prod.fst).toFinset
  let used := oldSites ∪ chainRows
  have hCard : oldSites.card = R.ncard := (Set.ncard_eq_toFinset_card _).symm
  have hOldMem (x : ℤ) : x ∈ oldSites ↔ x ∈ R := Set.Finite.mem_toFinset _
  have hRBalance : R = insert top C := hOldBalance
  have hChainLength : chain.length = positive.length := by
    have h := congrArg List.length (positiveChain_shifts top positive)
    simpa [chain] using h
  have hChainNum : chainRows.card ≤ positive.length := by
    unfold chainRows
    exact (List.toFinset_card_le _).trans (by simp [hChainLength])
  have hUsed : used.card ≤ R.ncard + positive.length :=
    (Finset.card_union_le oldSites chainRows).trans (Nat.add_le_add (by rw [hCard]) hChainNum)
  have hSlots : 2 * (used.card + 2 * pairs.length) < slots + 1 := by
    change 2 * (R.ncard + positive.length + 2 * pairs.length) < slots + 1 at hRoom
    omega
  obtain ⟨cycles, hCycShift, hCycRows, hCycCols, hCycBalance, hCyc⟩ :=
    place_opposite_pair_cycles pairs used origin maxShift slots hPair hSlots
  obtain ⟨hChainRows, hChainCols, hChain⟩ := positiveChain_bounds top positive hPositive
  let arrows := chain ++ cycles
  have hRowBound : ∀ x ∈ R, x ∈ Set.Icc top upper := by
    rintro x ⟨v, rfl⟩
    exact hOldBound v
  have hCCard (x : ℤ) (hx : x ∈ C) : top < x := by
    have hIn : x ∈ R := by rw [hRBalance]; exact Set.mem_insert_of_mem top hx
    have hR := hRowBound x hIn
    exact lt_of_le_of_ne hR.1 (fun he => hOldMissing (he.symm ▸ hx))
  have hLow : low ≤ top := sub_le_self _ (List.sum_nonneg fun a ha => (hPositive a ha).le)
  have hTopU : top ≤ upper := by
    have hIn : top ∈ R := by rw [hRBalance]; exact Set.mem_insert top C
    exact (hRowBound top hIn).2
  have hShift' : (keys.map (old ∘ parent)).Perm (arrows.map (fun a => a.2 - a.1)) := by
    simpa [arrows, chain, positiveChain_shifts, hCycShift] using hShift
  have hRows' : (arrows.map Prod.fst).Nodup := by
    rw [show arrows = chain ++ cycles from rfl, List.map_append]
    refine List.nodup_append.mpr ⟨hChainRows, hCycRows, ?_⟩
    intro x hx y hy he
    obtain ⟨a, ha, haEq⟩ := List.mem_map.mp hy
    have hxUsed : x ∈ used := Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
    exact (hCyc a ha).1 ((haEq.trans he.symm).symm ▸ hxUsed)
  have hCols' : (arrows.map Prod.snd).Nodup := by
    rw [show arrows = chain ++ cycles from rfl, List.map_append]
    refine List.nodup_append.mpr ⟨hChainCols, hCycCols, ?_⟩
    intro x hx y hy he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact (not_lt_of_ge (hChain a ha).2.2) (he.symm ▸ hOrigin.trans_le (hCyc b hb).2.2.2.1)
  have hFresh' : ∀ a ∈ arrows, a.1 ∉ R := by
    intro a ha hx
    rcases List.mem_append.mp ha with h | h
    · exact (not_lt_of_ge (hRowBound _ hx).1) (hChain a h).1.2
    · exact (hCyc a h).1 (Finset.mem_union_left _ ((hOldMem _).mpr hx))
  have hDisjoint' : ∀ a ∈ arrows, a.2 ∉ C := by
    intro a ha hx
    rcases List.mem_append.mp ha with h | h
    · exact (not_lt_of_ge (hChain a h).2.2) (hCCard _ hx)
    · have hr : a.2 ∈ R := by rw [hRBalance]; exact Set.mem_insert_of_mem top hx
      exact (hCyc a h).2.1 (Finset.mem_union_left _ ((hOldMem _).mpr hr))
  have hNewBound' : ∀ a ∈ arrows, a.1 ∈ Set.Icc low (max upper (origin + slots + maxShift)) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨hl, hu⟩ := (hChain a h).1
      exact ⟨hl, hu.le.trans (hTopU.trans (le_max_left _ _))⟩
    · obtain ⟨hl, hu⟩ := (hCyc a h).2.2.1
      exact ⟨hLow.trans (hOrigin.le.trans hl), hu.trans (le_max_right _ _)⟩
  have hBalance : R ∪ {x | x ∈ arrows.map Prod.fst} = insert low (C ∪ {x | x ∈ arrows.map Prod.snd}) := by
    ext x
    have h₁ : x = low ∨ x ∈ chain.map Prod.snd ↔ x = top ∨ x ∈ chain.map Prod.fst := by
      simpa only [List.mem_cons] using (positiveChain_balanced top positive).mem_iff (a := x)
    have h₂ : x ∈ cycles.map Prod.fst ↔ x ∈ cycles.map Prod.snd := hCycBalance.mem_iff
    have h₃ : x ∈ R ↔ x = top ∨ x ∈ C := by
      rw [hRBalance]
      exact Set.mem_insert_iff
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, arrows, List.map_append, List.mem_append]
    exact terminal_balance_logic h₃ h₁ h₂
  have hMissing : low ∉ C ∪ {x | x ∈ arrows.map Prod.snd} := by
    rintro (h | h)
    · exact (not_lt_of_ge hLow) (hCCard low h)
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      rcases List.mem_append.mp ha with h | h
      · exact (not_lt_of_ge he.le) (hChain a h).2.1
      · have hUpper := (hCyc a h).2.2.2.1
        omega
  apply extend_from_balanced_arrow_plan pending parent hLeaf old hOldInj hOldColours keys hKeys hCover
    arrows hShift' hRows' hCols' hFresh' hDisjoint' low _ _ hNewBound' hBalance hMissing
  exact fun v => ⟨hLow.trans (hOldBound v).1, (hOldBound v).2.trans (le_max_left _ _)⟩

end Lax902677Proofs.Compact

end

/-! ## Reservoir Terminal Graph -/

section

/-! Join the routed core to the terminal nonhub leaf stage on the original
tree, while keeping the untouched direct hub leaves outside the integer graph. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem residual_leaf_keys {excluded used : Set V} (leaves : List V) (hNo : leaves.Nodup)
    (hMem : ∀ w, w ∈ leaves ↔ w ∉ excluded ∧ w ∉ used) :
    ∃ keys : List (residualLeaves excluded used), keys.Nodup ∧ (∀ v, v ∈ keys) ∧ keys.map (fun v => v.val.val) = leaves := by
  let into (x : {v : V // v ∈ leaves}) : residualLeaves excluded used :=
    ⟨⟨x.val, ((hMem x.val).mp x.property).1⟩, ((hMem x.val).mp x.property).2⟩
  have hInj : Function.Injective into := fun x y h => Subtype.ext (congrArg (fun v => v.val.val) h)
  refine ⟨leaves.attach.map into, (List.nodup_attach.mpr hNo).map hInj, ?_, ?_⟩
  · intro w
    let v : {v : V // v ∈ leaves} := ⟨w.val.val, (hMem _).mpr ⟨w.val.property, w.property⟩⟩
    exact List.mem_map.mpr ⟨v, List.mem_attach leaves v, Subtype.ext (Subtype.ext rfl)⟩
  · simpa only [List.map_map, Function.comp_def, into] using List.attach_map_subtype_val leaves

theorem reservoir_terminal_site_count (G : SimpleGraph V) [Finite V] {excluded used : Set V} (hUsed : used ⊆ excludedᶜ)
    (old : used → ℤ) (hInj : Function.Injective old)
    (keys : List (residualLeaves excluded used)) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys) :
    (Set.range old).ncard + keys.length = Nat.card (excludedᶜ : Set V) := by
  classical
  let pending := residualLeaves excluded used
  letI : Fintype pending := Fintype.ofFinite pending
  have hKeysFin : keys.toFinset = (Finset.univ : Finset pending) :=
    Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (hCover v)
  have hPending : Nat.card pending = keys.length := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hKeysFin, List.toFinset_card_of_nodup hKeys]
  have hOld : Nat.card used = (Set.range old).ncard := Nat.card_congr (Equiv.ofInjective old hInj)
  have hComp : Nat.card (pendingᶜ : Set (excludedᶜ : Set V)) = Nat.card used :=
    Nat.card_congr (residualComplementIso G hUsed).toEquiv
  have hCount := Set.ncard_compl_add_ncard pending
  change Nat.card (pendingᶜ : Set (excludedᶜ : Set V)) + Nat.card pending = Nat.card (excludedᶜ : Set V) at hCount
  rwa [hComp, hOld, hPending] at hCount

theorem residual_parents_in_core [Finite V] (hG : G.Connected) {g : V} (hg : g ∈ skeletonVertices G)
    {excluded used : Set V} (hCore : skeletonVertices G ⊆ used) (hUsed : used ⊆ excludedᶜ) :
    ∃ parent : residualLeaves excluded used → ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)),
      ∀ w, (parent w).val.val ∈ skeletonVertices G ∧
        IsLeafAt G w.val.val (parent w).val.val ∧
        IsLeafAt (G.induce excludedᶜ) w.val (parent w).val := by
  classical
  have hOwner (w : residualLeaves excluded used) : ∃ p ∈ skeletonVertices G, IsLeafAt G w.val.val p :=
    outside_skeleton_leaf_at_skeleton hG hg (fun hw => w.property (hCore hw))
  choose owner hIn hLeaf using hOwner
  let parent (w : residualLeaves excluded used) : ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)) :=
    ⟨⟨owner w, hUsed (hCore (hIn w))⟩, not_not.mpr (hCore (hIn w))⟩
  exact ⟨parent, fun w => ⟨hIn w, hLeaf w, (hLeaf w).1, fun u h => Subtype.ext ((hLeaf w).2 u.val h)⟩⟩

theorem finish_reservoir_nonhub_leaves [Finite V] {excluded used : Set V} (hUsed : used ⊆ excludedᶜ)
    (parent : residualLeaves excluded used → ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)))
    (hLeaf : ∀ w, IsLeafAt (G.induce excludedᶜ) w.val (parent w).val)
    (old : used → ℤ) (hInj : Function.Injective old) (hDistinct : HasDistinctEdgeSums (G.induce used) old)
    (top upper origin maximum : ℤ) (slots : ℕ) (positive pairs : List ℤ)
    (hTop : top ∈ Set.range old) (hBound : ∀ v, old v ∈ Set.Icc top upper)
    (hBalance : Set.range (fun e : (G.induce used).edgeSet => edgeSum old e.val) = Set.range old \ {top})
    (keys : List (residualLeaves excluded used)) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (hShifts : (keys.map (old ∘ residualComplementIso G hUsed ∘ parent)).Perm
      (positive ++ (pairs.map (fun a => [a, -a])).flatten))
    (hOrigin : top < origin) (hPositive : ∀ a ∈ positive, 0 < a)
    (hPairs : ∀ a ∈ pairs, 0 < a ∧ a ≤ maximum)
    (hRoom : 2 * ((Set.range old).ncard + positive.length + 2 * pairs.length) < slots + 1) :
    ∃ label : (excludedᶜ : Set V) → ℤ,
      Function.Injective label ∧ HasDistinctEdgeSums (G.induce excludedᶜ) label ∧
      (∀ v : used, label ⟨v.val, hUsed v.property⟩ = old v) ∧
      (∀ v, label v ∈ Set.Icc (top - positive.sum) (max upper (origin + slots + maximum))) ∧
      Set.range (fun e : (G.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {top - positive.sum} := by
  classical
  let pending := residualLeaves excluded used
  let e := residualComplementIso G hUsed
  let values := old ∘ e
  let H := G.induce excludedᶜ
  have hRange : Set.range values = Set.range old := e.surjective.range_comp _
  have hColours : Set.range (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val) =
      Set.range (fun a : (G.induce used).edgeSet => edgeSum old a.val) := by
    have hComp (a : (H.induce pendingᶜ).edgeSet) : edgeSum values a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val) =
      (fun a : (G.induce used).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext hComp]
    exact e.mapEdgeSet.surjective.range_comp _
  have h' : Set.range values = insert top (Set.range (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val)) := by
    rw [hRange, hColours, hBalance]
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    by_cases he : x = top
    · exact iff_of_true (he.symm ▸ hTop) (Or.inl he)
    · simp [he]
  have hMissing : top ∉ Set.range (fun a : (H.induce pendingᶜ).edgeSet => edgeSum values a.val) := by
    rw [hColours, hBalance]
    simp
  obtain ⟨label, hFullInj, hFullDistinct, hKeep, hFullBound, hFullBalance⟩ :=
    finish_terminal_leaves pending parent hLeaf values (hInj.comp e.injective) (hDistinct.comp_iso e)
      keys hKeys hCover top upper origin maximum slots positive pairs hOrigin hPositive hPairs
      (fun v => hBound (e v)) h' hMissing hShifts (by rw [hRange]; exact hRoom)
  refine ⟨label, hFullInj, hFullDistinct, fun v => ?_, hFullBound, hFullBalance⟩
  have hKeep' := hKeep (e.symm v)
  simp only [values, Function.comp_apply, e.apply_symm_apply] at hKeep'
  exact hKeep'

theorem finish_reservoir_nonhub_leaves_linear [Finite V] {excluded used : Set V} (hUsed : used ⊆ excludedᶜ)
    (parent : residualLeaves excluded used → ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set V)))
    (hLeaf : ∀ w, IsLeafAt (G.induce excludedᶜ) w.val (parent w).val)
    (old : used → ℤ) (hInj : Function.Injective old) (hDistinct : HasDistinctEdgeSums (G.induce used) old)
    (top upper maximum : ℤ) (positive pairs : List ℤ) (hTop : top ∈ Set.range old)
    (hBound : ∀ v, old v ∈ Set.Icc top upper)
    (hBalance : Set.range (fun e : (G.induce used).edgeSet => edgeSum old e.val) = Set.range old \ {top})
    (keys : List (residualLeaves excluded used)) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (hShifts : (keys.map (old ∘ residualComplementIso G hUsed ∘ parent)).Perm
      (positive ++ (pairs.map (fun a => [a, -a])).flatten))
    (hTopNonpos : top ≤ 0) (hPositive : ∀ a ∈ positive, 0 < a) (hPairs : ∀ a ∈ pairs, 0 < a ∧ a ≤ maximum) :
    let hi := max upper (1 + 2 * ((Set.range old).ncard + keys.length) + maximum)
    ∃ label : (excludedᶜ : Set V) → ℤ, Function.Injective label ∧ HasDistinctEdgeSums (G.induce excludedᶜ) label ∧
      (∀ v : used, label ⟨v.val, hUsed v.property⟩ = old v) ∧
      (∀ v, label v ∈ Set.Icc (top - positive.sum) hi) ∧
      Set.range (fun e : (G.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {top - positive.sum} := by
  intro hi
  have hCycleLength (ps : List ℤ) : (ps.map (fun a => [a, -a])).flatten.length = 2 * ps.length := by
    induction ps with
    | nil => rfl
    | cons a ps ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  have hLen := hShifts.length_eq
  simp only [List.length_map, List.length_append, hCycleLength] at hLen
  let slots := 2 * ((Set.range old).ncard + keys.length)
  have hRoom : 2 * ((Set.range old).ncard + positive.length + 2 * pairs.length) < slots + 1 := by dsimp [slots]; omega
  simpa only [hi, slots, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
    finish_reservoir_nonhub_leaves hUsed parent hLeaf old hInj hDistinct top upper 1 maximum slots positive pairs
      hTop hBound hBalance keys hKeys hCover hShifts (by omega) hPositive hPairs hRoom

end Lax902677Proofs.Compact

end
