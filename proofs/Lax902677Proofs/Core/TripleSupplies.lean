import Lax902677Proofs.Core.ClosingBatch
import Lax902677Proofs.Core.ClosingBudget
import Lax902677Proofs.Core.OrdinaryCycles
import Lax902677Proofs.Core.PartialRows
import Lax902677Proofs.Core.PreparedClosing
import Lax902677Proofs.Core.RoundBounds
import Lax902677Proofs.Core.StageRunner
import Mathlib.Data.Nat.Factorial.Basic

/-! ## Row Scaling -/

section

/-! Clear a common denominator once per ordinary layer without changing
the assigned vertices or the colour balance. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def scaleRows (P : PartialRows parent root) (c : ℤ) (hc : c ≠ 0) :
    PartialRows parent root where
  rows := P.rows.map (fun r => (r.1,c*r.2))
  temporary := P.temporary
  keys_nodup := by simpa only [List.map_map,Function.comp_def] using P.keys_nodup
  values_nodup := by
    rw [List.map_map]
    change (P.rows.map ((c*·) ∘ Prod.snd)).Nodup
    rw [← List.map_map]
    exact P.values_nodup.map (fun _ _ h => mul_left_cancel₀ hc h)
  root_row := List.mem_map.mpr ⟨(root,0),P.root_row,by simp⟩
  temporary_used := by
    intro v hv
    simpa only [List.map_map,Function.comp_def] using P.temporary_used v hv
  parent_used := by
    intro v hv hn ht
    simpa only [List.map_map,Function.comp_def] using P.parent_used v
      (by simpa only [List.map_map,Function.comp_def] using hv) hn ht

@[simp] theorem scaleRows_used (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) :
    (P.scaleRows c hc).used = P.used := by simp [used,scaleRows,List.map_map,Function.comp_def]

@[simp] theorem scaleRows_values (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) :
    (P.scaleRows c hc).rows.map Prod.snd = (P.rows.map Prod.snd).map (c*·) := by
  simp [scaleRows,List.map_map,Function.comp_def]

theorem scaleRows_value (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) {v : V}
    (hv : v ∈ P.used) : (P.scaleRows c hc).value v = c*P.value v := by
  obtain ⟨⟨u,a⟩,hu,he⟩ := List.mem_map.mp hv
  change u = v at he
  subst u
  have hh : (v,c*a) ∈ (P.scaleRows c hc).rows := List.mem_map.mpr ⟨(v,a),hu,rfl⟩
  rw [value,rowLabel_of_mem (P.scaleRows c hc).keys_nodup hh,value,rowLabel_of_mem P.keys_nodup hu]

theorem scaleRows_colour (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0) {v : V}
    (hv : v ∈ P.children) : (P.scaleRows c hc).colour v = c*P.colour v := by
  obtain ⟨hUse,hNe⟩ := List.mem_filter.mp hv
  by_cases h : v ∈ P.temporary
  · rw [colour,colour,if_pos (show v ∈ (P.scaleRows c hc).temporary from h),
      if_pos h,P.scaleRows_value hc hUse]
  · have hParent := P.parent_used v hUse (of_decide_eq_true hNe) h
    rw [colour,colour,if_neg (show v ∉ (P.scaleRows c hc).temporary from h),
      if_neg h,P.scaleRows_value hc hUse,P.scaleRows_value hc hParent,mul_add]

theorem scaleRows_balanced (P : PartialRows parent root) {c : ℤ} (hc : c ≠ 0)
    {missing : ℤ} (h : P.Balanced missing) : (P.scaleRows c hc).Balanced (c*missing) := by
  have hChild : (P.scaleRows c hc).children = P.children := by simp [children]
  have hCol : (P.scaleRows c hc).colours = P.colours.map (c*·) := by
    rw [colours,hChild,colours,List.map_map]
    exact List.map_congr_left (fun _ hv => P.scaleRows_colour hc hv)
  have hh := h.map (c*·)
  change (c*missing :: (P.scaleRows c hc).colours).Perm ((P.scaleRows c hc).rows.map Prod.snd)
  rw [hCol,P.scaleRows_values hc]
  exact hh

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Reusable Closing -/

section

/-! Prepare a closing assignment at any common integer scale. The number
of vertices and the coefficients stay bounded independently of the tree. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base R : PartialRows parent root}

theorem RoundPiece.Keeps.value_subset (hKeep : RoundPiece.Keeps base R) :
    ∀ a ∈ base.rows.map Prod.snd, a ∈ R.rows.map Prod.snd := by
  intro a ha
  rw [← map_rowLabel base.keys_nodup] at ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  change base.value v ∈ R.rows.map Prod.snd
  rw [← (hKeep v hv).2]
  exact R.value_mem_rows (hKeep v hv).1

def PreparedClosing.weaken (P : PreparedClosing base) (h : RoundPiece.Keeps base R) :
    PreparedClosing R where
  group := P.group
  negative := P.negative
  negative_nodup := P.negative_nodup
  keys := P.keys
  restore := P.restore
  install := fun w x K reserved old hKeep hB =>
    P.install w x K reserved old (h.trans hKeep) (fun a ha => hB a (h.value_subset a ha))

structure PreparedClosing.Small (P : PreparedClosing base) (K : ℕ) (c H : ℤ) : Prop where
  length : P.group.rows.length+P.negative.length ≤ K
  terminal : rowBound K ((K:ℤ)*H) P.group.terminal
  raw : ∀ r ∈ P.group.rows, rowBound K ((K:ℤ)*H) r
  offsets : ∀ o ∈ P.negative, |o| ≤ (K:ℤ)*H
  divisible : ∀ r ∈ P.group.seeds, c ∣ r.offset

theorem PreparedClosing.Small.mono {P : PreparedClosing base} {K N : ℕ} {c H : ℤ}
    (h : P.Small K c H) (hH : 0 ≤ H) (hk : K ≤ N) : P.Small N c H := by
  have hm := mul_le_mul_of_nonneg_right (show (K:ℤ) ≤ N by exact_mod_cast hk) hH
  exact ⟨h.length.trans hk,rowBound_mono hk hm h.terminal,
    fun r hr => rowBound_mono hk hm (h.raw r hr),fun o ho => (h.offsets o ho).trans hm,h.divisible⟩

def ReusableClosing (base : PartialRows parent root) (keys restore : Finset V) (K : ℕ) : Prop :=
  ∀ (c : ℤ) (hc : c ≠ 0) (H : ℤ), 0 ≤ H →
    (∀ a ∈ (base.scaleRows c hc).rows.map Prod.snd, |a| ≤ H) →
    ∃ P : PreparedClosing (base.scaleRows c hc), P.keys = keys ∧ P.restore = restore ∧ P.Small K c H

theorem ReusableClosing.realize {keys restore : Finset V} {K : ℕ}
    (h : ReusableClosing base keys restore K)
    (c : ℤ) (hc : c ≠ 0) (hKeep : RoundPiece.Keeps (base.scaleRows c hc) R)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ R.rows.map Prod.snd, |a| ≤ H) :
    ∃ P : PreparedClosing R, P.keys = keys ∧ P.restore = restore ∧ P.Small K c H := by
  obtain ⟨P,hKeys,hRest,hS⟩ := h c hc H hH (fun a ha => hB a (hKeep.value_subset a ha))
  exact ⟨P.weaken hKeep,hKeys,hRest,⟨hS.length,hS.terminal,hS.raw,hS.offsets,hS.divisible⟩⟩

theorem ReusableClosing.mono {keys restore : Finset V} {K N : ℕ}
    (h : ReusableClosing base keys restore K) (hk : K ≤ N) : ReusableClosing base keys restore N := by
  intro c hc H hH hB
  obtain ⟨P,hK,hR,hS⟩ := h c hc H hH hB
  exact ⟨P,hK,hR,hS.mono hH hk⟩

theorem PreparedClosing.small_of_seeds (P : PreparedClosing base) (L M : ℕ) (hM : 1 ≤ M)
    (c H : ℤ) (hH : 0 ≤ H)
    (hLen : P.group.seeds.length + P.group.shifts.length + P.negative.length ≤ L)
    (hSeed : ∀ r ∈ P.group.seeds, rowBound M ((M:ℤ)*H) r)
    (hNeg : ∀ o ∈ P.negative, |o| ≤ (M:ℤ)*H)
    (hDiv : ∀ r ∈ P.group.seeds, c ∣ r.offset) :
    P.Small (L+2^L*M) c H := by
  let N := L+2^L*M
  have hLen' : P.group.shifts.length ≤ L := by omega
  have hN : 2^P.group.shifts.length*M ≤ N :=
    (Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 0 < 2) hLen')).trans (Nat.le_add_left _ _)
  have hMN : M ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hN
  have hm := mul_le_mul_of_nonneg_right (show (M:ℤ) ≤ N by exact_mod_cast hMN) hH
  have hn : (2:ℤ)^P.group.shifts.length*((M:ℤ)*H) ≤ (N:ℤ)*H := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hH
  have hMH : 0 ≤ (M:ℤ)*H := by positivity
  refine ⟨?_,rowBound_mono hN hn (P.group.terminal_bound hM hMH hSeed),?_,
    fun o ho => (hNeg o ho).trans hm,hDiv⟩
  · simpa only [ClosingGroup.rows,ClosingGroup.chainLabels,List.length_append,chain_labels_length] using
      hLen.trans (Nat.le_add_right L (2^L*M))
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact rowBound_mono hMN hm (hSeed r hr)
    · apply rowBound_mono hN hn
      exact raw_labels_bound P.group.earlier
        (by simpa [rowBound,rawStart,start] using And.intro hM hMH) hSeed hr

end Lax902677Proofs.Compact

end

/-! ## Complete Closing -/

section

/-! Complete a closing triple for any sequence of exposed-parent shifts,
including repetitions and the case of an empty exposed list. -/

namespace Lax902677Proofs.Compact

open RootedChains

theorem exists_complete_integral_closing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {aHub bHub C : ℤ}
    (hC : 0 ≤ C) (hShift : ∀ d ∈ ordinary, |d| ≤ C)
    (hNegative : ∀ i, (negative i).Nodup) (hHub : 0 ≤ aHub*bHub)
    (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath aHub bHub s d)) :
    ∃ (path : List ℤ) (cycles : List (ℤ × ℤ)),
      (path ++ stepShifts cycles).Perm ordinary ∧
      (labels Int.add 0 path).Nodup ∧
      output Int.add 0 path = output Int.add 0 ordinary ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ (((ordinary.length*(S.card+ordinary.length)+1 : ℕ) : ℤ))+(ordinary.length : ℤ)*C) ∧
      Nonempty (IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) aHub bHub) := by
  obtain ⟨path,parts,hAll,hEnd,hPath,hParts⟩ := exists_simple_shift_chains ordinary
  have hSteps (ds : List ℤ) (hds : ds ∈ parts) (d : ℤ) (hd : d ∈ ds) : |d| ≤ C := by
    apply hShift d
    exact hAll.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨ds,hds,hd⟩))
  obtain ⟨cycles,hCycles,hRows,hPerm,hFresh⟩ :=
    exists_ordinary_cycle_arrows parts S hC hSteps (fun _ h => (hParts _ h).2)
  have hLen : parts.flatten.length ≤ ordinary.length := by
    have h := hAll.length_eq
    rw [List.length_append] at h
    omega
  refine ⟨path,cycles,hCycles.symm ▸ hAll,(List.nodup_append.mp hPath).1,hEnd,hRows,hPerm,?_,
    exists_integral_closing g path negative _ (by rw [hEnd]; exact hPath) hNegative hHub hInterval⟩
  intro x hx
  exact ⟨(hFresh x hx).1,(hFresh x hx).2.trans (by gcongr)⟩

end Lax902677Proofs.Compact

end

/-! ## Closing Denominator -/

section

/-! Scale once per layer to close integral forests when only the zero hub
is available. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains ClosingLayout

theorem raw_output_offset_dvd {m : ℤ} {assigned shifts : List RawRow} {input : RawRow}
    (h : RawEarlier assigned input shifts) (hi : m ∣ input.offset)
    (hs : ∀ r ∈ assigned, m ∣ r.offset) :
    m ∣ (output rawAdd input shifts).offset := by
  induction shifts generalizing assigned input with
  | nil => exact hi
  | cons r rest ih =>
    apply ih h.2 (dvd_add hi (hs r h.1))
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hi
    · exact hs u hu

theorem integer_output_dvd {m start : ℤ} {shifts : List ℤ}
    (hStart : m ∣ start) (hShifts : ∀ d ∈ shifts, m ∣ d) :
    m ∣ output Int.add start shifts := by
  induction shifts generalizing start with
  | nil => exact hStart
  | cons d rest ih =>
    exact ih (dvd_add hStart (hShifts d List.mem_cons_self))
      (fun a ha => hShifts a (List.mem_cons_of_mem _ ha))

/-- If all groups at one layer have terminal denominator at most `D`,
multiplying fixed offsets by `D!` supplies every needed divisor at once. -/
theorem factorial_common_divisor (D denominator : ℕ) (hPos : 0 < denominator)
    (hBound : denominator ≤ D) : (denominator : ℤ) ∣ (D.factorial : ℤ) := by
  exact_mod_cast Nat.dvd_factorial hPos hBound

theorem exists_closing_without_hub_use (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) (D : ℕ)
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup)
    (hDenominator : ∀ i, (g i).terminal.coeff.2 ≤ D)
    (hOffsets : ∀ i r, r ∈ (g i).seeds → (D.factorial : ℤ) ∣ r.offset)
    (hShift : ∀ d ∈ ordinary, (D.factorial : ℤ) ∣ d) :
    ∃ Q : IntegralClosing g ordinary negative S 0 1,
      Q.deficit = 0 ∧ Q.interval.arrows = [] := by
  have hDiv (i : Fin 3) : B g i ∣ (D.factorial : ℤ) :=
    factorial_common_divisor D _ (g i).B_pos (hDenominator i)
  have hR := (hDiv 0).trans (integer_output_dvd (dvd_zero _) hShift)
  have hc (i : Fin 3) : B g i ∣ C g i := (hDiv i).trans
    (raw_output_offset_dvd (g i).earlier (dvd_zero _) (hOffsets i))
  obtain ⟨Q,hQ⟩ := exists_integral_closing_without_interval g ordinary negative S
    hOrdinary hNegative hR hc
  have hWidth := Q.interval.width_zero hQ
  have hLen := Q.interval.length_le
  have hEmpty : Q.interval.arrows.length = 0 := by omega
  exact ⟨Q,hQ,List.length_eq_zero_iff.mp hEmpty⟩

end Lax902677Proofs.Compact

end

/-! ## Complete One Hub -/

section

/-! Close an arbitrary exposed list without drawing any hub leaves after
the common denominator of a one-hub layer has been cleared. -/

namespace Lax902677Proofs.Compact

open RootedChains

theorem exists_complete_one_hub_closing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {C : ℤ}
    (hC : 0 ≤ C) (hShift : ∀ d ∈ ordinary, |d| ≤ C)
    (hNegative : ∀ i, (negative i).Nodup) (D : ℕ)
    (hDenominator : ∀ i, (g i).terminal.coeff.2 ≤ D)
    (hOffsets : ∀ i r, r ∈ (g i).seeds → (D.factorial : ℤ) ∣ r.offset)
    (hDiv : ∀ d ∈ ordinary, (D.factorial : ℤ) ∣ d) :
    ∃ (path : List ℤ) (cycles : List (ℤ × ℤ)),
      (path ++ stepShifts cycles).Perm ordinary ∧
      (labels Int.add 0 path).Nodup ∧
      output Int.add 0 path = output Int.add 0 ordinary ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ (((ordinary.length*(S.card+ordinary.length)+1 : ℕ) : ℤ))+(ordinary.length : ℤ)*C) ∧
      ∃ Q : IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) 0 1,
        Q.deficit = 0 ∧ Q.interval.arrows = [] := by
  obtain ⟨path,parts,hAll,hEnd,hPath,hParts⟩ := exists_simple_shift_chains ordinary
  have hIn (a : ℤ) (ha : a ∈ path) : a ∈ ordinary :=
    hAll.mem_iff.mp (List.mem_append_left _ ha)
  have hSteps (ds : List ℤ) (hds : ds ∈ parts) (d : ℤ) (hd : d ∈ ds) : |d| ≤ C :=
    hShift d (hAll.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨ds,hds,hd⟩)))
  obtain ⟨cycles,hCycles,hRows,hPerm,hFresh⟩ :=
    exists_ordinary_cycle_arrows parts S hC hSteps (fun _ h => (hParts _ h).2)
  have hLen : parts.flatten.length ≤ ordinary.length := by
    have h := hAll.length_eq
    rw [List.length_append] at h
    omega
  have hFullPath : (labels Int.add 0 path ++ [output Int.add 0 path]).Nodup := by
    rwa [hEnd]
  refine ⟨path,cycles,hCycles.symm ▸ hAll,(List.nodup_append.mp hFullPath).1,hEnd,hRows,hPerm,?_,
    exists_closing_without_hub_use g path negative _ D hFullPath hNegative hDenominator hOffsets
      (fun a ha => hDiv a (hIn a ha))⟩
  intro x hx
  exact ⟨(hFresh x hx).1,(hFresh x hx).2.trans (by gcongr)⟩

end Lax902677Proofs.Compact

end

/-! ## Ordinary Batch Install -/

section

/-! Choose the coordinates of one graph batch and install it with a
bound common to the whole layer. -/

namespace Lax902677Proofs.Compact.PreparedClosing

open RootedChains TwoRootedChains ClosingLayout
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)

theorem installable_from_closing (exposed positives negatives : List V)
    (hShape : (shape pieces exposed ((positives ++ negatives).toFinset)).Pairwise shapeDisjoint)
    (hExposedN : exposed.Nodup) (hPoolN : (positives ++ negatives).Nodup)
    (hParents : ∀ v ∈ exposed ++ (positives ++ negatives), parent v ∈ base.used)
    {A B : ℤ} (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPos : ∀ v ∈ positives, base.value (parent v) = B)
    (hNeg : ∀ v ∈ negatives, base.value (parent v) = -A)
    (ambient : Finset V)
    (hDomain : (batch pieces exposed ((positives ++ negatives).toFinset)).footprint ⊆ ambient)
    (sites : ℕ) (H missing : ℤ) (hH : 0 ≤ H)
    (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hSize : (∑ i : Fin 3, ((pieces i).group.rows.length+(pieces i).negative.length)) +
      exposed.length + (ClosingLayout.B (fun i => (pieces i).group) 0+A*B).toNat ≤ sites)
    (hCoeffs : ∀ i, (pieces i).group.terminal.coeff.1 ≤ sites ∧ (pieces i).group.terminal.coeff.2 ≤ sites)
    (hRaw : ∀ i r, r ∈ (pieces i).group.rows → rowBound sites H r)
    (hOff : ∀ i, |(pieces i).group.terminal.offset| ≤ H)
    (hNegOff : ∀ i o, o ∈ (pieces i).negative → |o| ≤ H)
    (hClosing : ∀ S : Finset ℤ,
      let ord := exposed.map (base.value ∘ parent)
      ∃ path cycles,
        (path ++ stepShifts cycles).Perm ord ∧ (labels Int.add 0 path).Nodup ∧
        (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
        (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
          |x| ≤ ((ord.length*(S.card+ord.length)+1 : ℕ):ℤ)+(ord.length:ℤ)*H) ∧
        ∃ Q : IntegralClosing (fun i => (pieces i).group) path (fun i => (pieces i).negative)
          (S ∪ (cycles.map Prod.fst).toFinset) A B,
          Q.interval.arrows.length ≤ positives.length ∧
            (A = 0 ∨ Q.interval.arrows.length ≤ negatives.length)) :
    (batch pieces exposed ((positives ++ negatives).toFinset)).Installable base ambient
      (closingLayerCap ambient.card sites H) missing := by
  classical
  intro P hKeep hAmbient hReady hBalanced
  let S := (P.rows.map Prod.snd).toFinset
  let ord := exposed.map (base.value ∘ parent)
  let g := fun i => (pieces i).group
  let negative := fun i => (pieces i).negative
  let pool := (positives ++ negatives).toFinset
  let cap := (ClosingLayout.B g 0+A*B).toNat
  change (∑ i : Fin 3, ((pieces i).group.rows.length+(pieces i).negative.length)) +
    exposed.length + cap ≤ sites at hSize
  have hCapBound : cap ≤ sites := by omega
  have hOrd (d : ℤ) (hd : d ∈ ord) : |d| ≤ H := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    exact hBase _ (base.value_mem_rows (hParents _ (List.mem_append_left _ hv)))
  have hUsedCard : S.card ≤ ambient.card := by
    have hh : (P.rows.map Prod.fst).toFinset ⊆ ambient :=
      fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    change (P.rows.map Prod.snd).toFinset.card ≤ ambient.card
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card hh
  obtain ⟨path,cycles,hSteps,hPath,hCycN,hCyc,hCycFresh,Q,hPosSize,hNegSize⟩ := hClosing S
  let choices := (cycles.map Prod.fst).toFinset
  have hLen : path.length+(stepShifts cycles).length = exposed.length := by
    simpa only [List.length_append,List.length_map,ord] using hSteps.length_eq
  have hCycleLen : cycles.length ≤ exposed.length := by
    simp only [stepShifts,List.length_map] at hLen
    omega
  have hCountBound : exposed.length ≤ sites := by omega
  have hCCount : choices.card ≤ sites := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]
    exact hCycleLen.trans hCountBound
  have hcQ : Q.capacity ≤ cap := by
    have hh : (cap:ℤ) = ClosingLayout.B g 0+A*B :=
      Int.toNat_of_nonneg (add_nonneg (B_pos g 0).le hAB)
    have he := Q.capacity_bound
    rw [← hh] at he
    exact_mod_cast he
  have hSites : Fintype.card (SignedSite g (closingOffsets path Q.capacity) negative) ≤ sites := by
    rw [Q.signed_site_count]
    change (∑ i : Fin 3, ((pieces i).group.rows.length+(pieces i).negative.length)) +
      path.length + Q.capacity ≤ sites
    omega
  have hPathShift (d : ℤ) (hd : d ∈ path) : |d| ≤ H :=
    hOrd d (hSteps.mem_iff.mp (List.mem_append_left _ hd))
  have hCard' : (S ∪ choices).card ≤ ambient.card+sites :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hUsedCard hCCount)
  have ⟨hReserved,hAux⟩ := Q.closingLayerCap_controls ambient.card sites hH hCard' hSites
    (hcQ.trans hCapBound) hCoeffs hRaw hOff hNegOff (by omega : path.length ≤ sites)
    hPathShift choices hCCount
  have hCycleCap (a : ℤ) (ha : a ∈ cycles.map Prod.fst) :
      |a| ≤ closingLayerCap ambient.card sites H := by
    have hh := (hCycFresh a ha).2
    apply IntegralClosing.closingLayerCap_cycle hH hCountBound
    have he : ord.length = exposed.length := by simp [ord]
    rw [he] at hh
    refine hh.trans (add_le_add ?_ le_rfl)
    exact_mod_cast (show exposed.length*(S.card+exposed.length)+1 ≤
      exposed.length*(ambient.card+exposed.length)+1 from
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hUsedCard _)) _)
  have hKeepsShift : exposed.map (P.value ∘ parent) = ord := by
    apply List.map_congr_left
    intro v hv
    exact (hKeep _ (hParents _ (List.mem_append_left _ hv))).2
  have hHubsIn (hubs : List V) (hIn : ∀ v ∈ hubs, v ∈ positives ++ negatives) :
      hubs.toFinset ⊆ pool := fun _ h => List.mem_toFinset.mpr (hIn _ (List.mem_toFinset.mp h))
  obtain ⟨hubs,patch,hIn,_,hRound,hBal⟩ := Q.install_round_with_supply pieces cycles exposed positives negatives
    (fun z hz => Finset.mem_union_left _ (List.mem_toFinset.mpr hz)) hCycN hCyc
    (fun z hz => Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
    (fun z hz h => (hCycFresh _ hz).1 (List.mem_toFinset.mpr h))
    hPath hExposedN hPoolN
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_left _ hv))).1)
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_right _ hv))).1)
    ((List.Perm.of_eq hKeepsShift).trans hSteps.symm) hMoves
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_right _ (List.mem_append_left _ hv)))).2.trans
      (hPos v hv))
    (fun v hv => (hKeep _ (hParents _ (List.mem_append_right _ (List.mem_append_right _ hv)))).2.trans
      (hNeg v hv))
    hPosSize hNegSize
    (fun hs hi => roundPlan_graph_disjoint pieces Q cycles exposed hs (hHubsIn hs hi) hShape)
    (fun hs hi a ha => batch_piece_ready pieces Q cycles exposed hs hReady (hHubsIn hs hi) a ha)
    ambient hAmbient
    (fun hs hi a ha => ((piece_key_subset_glue ha).trans
      (batch_footprint_subset pieces Q cycles exposed hs (hHubsIn hs hi))).trans hDomain)
    H (closingLayerCap ambient.card sites H) missing hKeep hBase
    hReserved hCycleCap hAux hBalanced
  exact ⟨patch,batch_plan_finished pieces Q cycles exposed hubs (hHubsIn hubs hIn) hRound hBal⟩

theorem numerical_plan_with_supply (g : Fin 3 → ClosingGroup) (ord : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {A B H : ℤ} (hH : 0 ≤ H)
    (hShift : ∀ d ∈ ord, |d| ≤ H) (hN : ∀ i, (negative i).Nodup)
    (hAB : 0 ≤ A*B) (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d))
    (positiveSupply negativeSupply : ℕ)
    (hPos : (ClosingLayout.B g 0+A*B).toNat ≤ positiveSupply)
    (hNeg : A = 0 ∨ (ClosingLayout.B g 0+A*B).toNat ≤ negativeSupply) :
    ∃ path cycles,
      (path ++ stepShifts cycles).Perm ord ∧ (labels Int.add 0 path).Nodup ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ ((ord.length*(S.card+ord.length)+1 : ℕ):ℤ)+(ord.length:ℤ)*H) ∧
      ∃ Q : IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) A B,
        Q.interval.arrows.length ≤ positiveSupply ∧ (A = 0 ∨ Q.interval.arrows.length ≤ negativeSupply) := by
  obtain ⟨path,cycles,hAll,hPath,_,hCycN,hCyc,hFresh,⟨Q⟩⟩ :=
    exists_complete_integral_closing g ord negative S hH hShift hN hAB hInterval
  have hBound := Q.finite_interval_use
  have hNonneg : 0 ≤ ClosingLayout.B g 0+A*B := add_nonneg (B_pos g 0).le hAB
  rw [← Int.toNat_of_nonneg hNonneg] at hBound
  have hCount : Q.interval.arrows.length ≤ (ClosingLayout.B g 0+A*B).toNat := by
    exact_mod_cast hBound
  exact ⟨path,cycles,hAll,hPath,hCycN,hCyc,hFresh,Q,hCount.trans hPos,hNeg.imp id (hCount.trans ·)⟩

theorem numerical_plan_without_supply (g : Fin 3 → ClosingGroup) (ord : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {H : ℤ} (hH : 0 ≤ H)
    (hShift : ∀ d ∈ ord, |d| ≤ H) (hN : ∀ i, (negative i).Nodup)
    (D : ℕ) (hDenominator : ∀ i, (g i).terminal.coeff.2 ≤ D)
    (hOffsets : ∀ i r, r ∈ (g i).seeds → (D.factorial : ℤ) ∣ r.offset)
    (hDiv : ∀ d ∈ ord, (D.factorial : ℤ) ∣ d) :
    ∃ path cycles,
      (path ++ stepShifts cycles).Perm ord ∧ (labels Int.add 0 path).Nodup ∧
      (cycles.map Prod.fst).Nodup ∧ (cycles.map Prod.snd).Perm (cycles.map Prod.fst) ∧
      (∀ x ∈ cycles.map Prod.fst, x ∉ S ∧
        |x| ≤ ((ord.length*(S.card+ord.length)+1 : ℕ):ℤ)+(ord.length:ℤ)*H) ∧
      ∃ Q : IntegralClosing g path negative (S ∪ (cycles.map Prod.fst).toFinset) 0 1,
        Q.interval.arrows.length ≤ 0 ∧ ((0:ℤ) = 0 ∨ Q.interval.arrows.length ≤ 0) := by
  obtain ⟨path,cycles,hAll,hPath,_,hCycN,hCyc,hFresh,Q,_,hEmpty⟩ :=
    exists_complete_one_hub_closing g ord negative S hH hShift hN D hDenominator hOffsets hDiv
  exact ⟨path,cycles,hAll,hPath,hCycN,hCyc,hFresh,Q,by simp [hEmpty],Or.inl rfl⟩

end Lax902677Proofs.Compact.PreparedClosing

end

/-! ## Triple Costs -/

section

/-! One bound for all the batches of a layer, allowing either direct
interval supply from the hubs or integer scaling for one hub. -/

namespace Lax902677Proofs.Compact

def tripleSupply (K : ℕ) (A B : ℤ) := K+(A*B).toNat

def tripleSites (K M : ℕ) (A B : ℤ) := 3*K+M+tripleSupply K A B

def tripleHeight (K : ℕ) (H : ℤ) := ((K:ℤ)+1)*H

namespace PreparedClosing

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (P : Fin 3 → PreparedClosing base)

set_option maxHeartbeats 700000 in
theorem install_small (exposed pos neg : List V) (K M : ℕ) (c H A B : ℤ)
    (hS : ∀ i, (P i).Small K c H) (hM : exposed.length ≤ M)
    (hH : 0 ≤ H) (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (hShape : (shape P exposed (pos ++ neg).toFinset).Pairwise shapeDisjoint)
    (hExposedN : exposed.Nodup) (hPoolN : (pos ++ neg).Nodup)
    (hParents : ∀ v ∈ exposed ++ (pos ++ neg), parent v ∈ base.used)
    (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPos : ∀ v ∈ pos, base.value (parent v) = B)
    (hNeg : ∀ v ∈ neg, base.value (parent v) = -A)
    (hPlan :
      ((∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧
        tripleSupply K A B ≤ pos.length ∧ (A = 0 ∨ tripleSupply K A B ≤ neg.length)) ∨
      (A = 0 ∧ B = 1 ∧ pos = [] ∧ neg = [] ∧ (K.factorial:ℤ) ∣ c ∧
        ∀ v ∈ exposed, (K.factorial:ℤ) ∣ base.value (parent v)))
    (ambient : Finset V)
    (hDomain : (batch P exposed (pos ++ neg).toFinset).footprint ⊆ ambient) :
    (batch P exposed (pos ++ neg).toFinset).Installable base ambient
      (closingLayerCap ambient.card (tripleSites K M A B) (tripleHeight K H)) 0 := by
  have hk : K ≤ tripleSites K M A B := by unfold tripleSites; omega
  have hm : (K:ℤ)*H ≤ tripleHeight K H := by unfold tripleHeight; rw [add_mul,one_mul]; omega
  have hH' : H ≤ tripleHeight K H :=
    le_mul_of_one_le_left hH (by have := Nat.cast_nonneg (α := ℤ) K; omega)
  have hBase' (a) (ha : a ∈ base.rows.map Prod.snd) := (hBase a ha).trans hH'
  have hCap : (ClosingLayout.B (fun i => (P i).group) 0+A*B).toNat ≤ tripleSupply K A B := by
    have h := (hS 0).terminal.2.1
    change (((P 0).group.terminal.coeff.2:ℤ)+A*B).toNat ≤ K+(A*B).toNat
    omega
  have hCount : (∑ i : Fin 3, ((P i).group.rows.length+(P i).negative.length)) ≤ 3*K := by
    rw [Fin.sum_univ_three]
    have := (hS 0).length
    have := (hS 1).length
    have := (hS 2).length
    omega
  refine installable_from_closing P exposed pos neg hShape hExposedN hPoolN hParents
    hAB hMoves hPos hNeg ambient hDomain _ _ 0 (hH.trans hH') hBase'
    (Nat.add_le_add (Nat.add_le_add hCount hM) hCap)
    (fun i => ⟨(hS i).terminal.1.trans hk,(hS i).terminal.2.1.trans hk⟩)
    (fun i r hr => rowBound_mono hk hm ((hS i).raw r hr))
    (fun i => (hS i).terminal.2.2.trans hm)
    (fun i o ho => ((hS i).offsets o ho).trans hm) ?_
  intro S ord
  have hOrd (d) (hd : d ∈ ord) : |d| ≤ tripleHeight K H := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    exact hBase' _ (base.value_mem_rows (hParents _ (List.mem_append_left _ hv)))
  rcases hPlan with ⟨hI,hP,hN⟩|⟨rfl,rfl,rfl,rfl,hD,hDiv⟩
  · exact numerical_plan_with_supply (fun i => (P i).group) ord (fun i => (P i).negative) S
      (hH.trans hH') hOrd (fun i => (P i).negative_nodup) hAB hI pos.length neg.length
      (hCap.trans hP) (hN.imp id (hCap.trans ·))
  · refine numerical_plan_without_supply (fun i => (P i).group) ord (fun i => (P i).negative) S
      (hH.trans hH') hOrd (fun i => (P i).negative_nodup) K (fun i => (hS i).terminal.2.1)
      (fun i r hr => dvd_trans hD ((hS i).divisible r hr)) ?_
    intro d hd
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    exact hDiv v hv

end PreparedClosing
end Lax902677Proofs.Compact

end

/-! ## Triple Install -/

section

/-! Graph data for one triple, independent of later numerical choices. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

structure OrdinaryTriple (V : Type*) where
  exposed : List V
  pos : List V
  neg : List V
  keys : Fin 3 → Finset V
  restore : Fin 3 → Finset V

namespace OrdinaryTriple

variable (t : OrdinaryTriple V)

def pool := (t.pos ++ t.neg).toFinset

def stage : StageBatch V :=
  ⟨t.exposed.toFinset ∪ t.keys 0 ∪ t.keys 1 ∪ t.keys 2,t.pool,
    t.restore 0 ∪ t.restore 1 ∪ t.restore 2⟩

def shape : List (Finset V × Finset V) :=
  [(t.exposed.toFinset,∅),(t.keys 0,t.restore 0),(t.pool,∅),
   (t.keys 1,t.restore 1),(t.keys 2,t.restore 2)]

structure Prepared (base : PartialRows parent root) (K M : ℕ) : Prop where
  assignment : ∀ i, ReusableClosing base (t.keys i) (t.restore i) K
  bound : t.exposed.length ≤ M
  distinct : t.shape.Pairwise PreparedClosing.shapeDisjoint
  exposedN : t.exposed.Nodup
  poolN : (t.pos ++ t.neg).Nodup

def Supply (K : ℕ) (A B : ℤ) : Prop :=
  tripleSupply K A B ≤ t.pos.length ∧ (A = 0 ∨ tripleSupply K A B ≤ t.neg.length)

def Inputs (R : PartialRows parent root) (A B : ℤ) : Prop :=
  (∀ v ∈ t.exposed ++ (t.pos ++ t.neg), parent v ∈ R.used) ∧
  (∀ v ∈ t.pos, R.value (parent v) = B) ∧
  (∀ v ∈ t.neg, R.value (parent v) = -A)

theorem install {K M : ℕ} (h : t.Prepared base K M)
    (R : PartialRows parent root) (c : ℤ) (hc : c ≠ 0) (hKeep : RoundPiece.Keeps (base.scaleRows c hc) R)
    (H A B : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ R.rows.map Prod.snd, |a| ≤ H)
    (hInputs : t.Inputs R A B)
    (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPlan :
      ((∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧ t.Supply K A B) ∨
      (A = 0 ∧ B = 1 ∧ t.pos = [] ∧ t.neg = [] ∧ (K.factorial:ℤ) ∣ c ∧
        ∀ v ∈ t.exposed, (K.factorial:ℤ) ∣ R.value (parent v)))
    (ambient : Finset V) (hDomain : t.stage.footprint ⊆ ambient) :
    t.stage.Installable R ambient (closingLayerCap ambient.card (tripleSites K M A B) (tripleHeight K H)) 0 := by
  choose P hKeys hRestore hSmall using fun i => (h.assignment i).realize c hc hKeep H hH hB
  have he : PreparedClosing.batch P t.exposed (t.pos ++ t.neg).toFinset = t.stage := by
    simp only [PreparedClosing.batch,stage,hKeys,hRestore,pool]
  have hd : (PreparedClosing.shape P t.exposed (t.pos ++ t.neg).toFinset).Pairwise
      PreparedClosing.shapeDisjoint := by
    simpa only [PreparedClosing.shape,shape,pool,hKeys,hRestore] using h.distinct
  rw [← he] at hDomain ⊢
  exact PreparedClosing.install_small P t.exposed t.pos t.neg K M c H A B hSmall h.bound hH hB hd
    h.exposedN h.poolN hInputs.1 hAB hMoves hInputs.2.1 hInputs.2.2 hPlan ambient hDomain

end OrdinaryTriple
end Lax902677Proofs.Compact

end

/-! ## Layer Execution -/

section

/-! Run parent-ordered layers of graph batches. A layer may rescale its
existing integer rows before assigning its new vertices. -/

namespace Lax902677Proofs.Compact.StageBatch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure LayerStep (B : StageBatch V) (old next : PartialRows parent root)
    (missing bound : ℤ) : Prop where
  keep : ∀ v ∈ old.used, v ∈ next.used
  scaling : ∃ scale : ℤ, 0 < scale ∧ ∀ v ∈ old.used, next.value v = scale*old.value v
  assigned : ∀ v ∈ B.required, v ∈ next.used
  fresh : ∀ v ∈ next.used, v ∈ old.used ∨ v ∈ B.footprint
  temporary : next.temporary = old.temporary \ B.restore
  balanced : next.Balanced missing
  magnitude : ∀ a ∈ next.rows.map Prod.snd, |a| ≤ bound

theorem Finished.layerStep {B : StageBatch V} {P : PartialRows parent root}
    {C missing : ℤ} {Q : P.Patch} (h : B.Finished P C missing Q)
    (hOld : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ C) : B.LayerStep P Q.apply missing C := by
  refine ⟨?_,⟨1,by decide,fun v hv => by simpa using Q.value_kept v hv⟩,?_,?_,?_,h.balanced,?_⟩
  · intro v hv
    rw [Q.used_append]
    exact List.mem_append_left _ hv
  · intro v hv
    rw [Q.used_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp (h.required hv))
  · intro v hv
    rw [Q.used_append,List.mem_append] at hv
    exact hv.imp id (fun he => h.footprint (List.mem_toFinset.mpr he))
  · change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [h.restore,h.no_temp,Finset.union_empty]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.elim (hOld a) (h.magnitude a)

structure LayerPrefix (initial current : PartialRows parent root) (done : List (StageBatch V))
    (missing bound : ℤ) : Prop where
  kept : ∀ v ∈ initial.used, v ∈ current.used
  scaling : ∃ scale : ℤ, 0 < scale ∧ ∀ v ∈ initial.used, current.value v = scale*initial.value v
  assigned : ∀ v ∈ (merge done).required, v ∈ current.used
  fresh : ∀ v ∈ current.used, v ∈ initial.used ∨ v ∈ (merge done).footprint
  temporary : current.temporary = initial.temporary \ (merge done).restore
  balanced : current.Balanced missing
  magnitude : ∀ a ∈ current.rows.map Prod.snd, |a| ≤ bound

private theorem merge_append (front tail : List (StageBatch V)) :
    merge (front ++ tail) = ⟨(merge front).required ∪ (merge tail).required,
      (merge front).optional ∪ (merge tail).optional,(merge front).restore ∪ (merge tail).restore⟩ := by
  induction front with
  | nil => simp [merge]
  | cons a rest ih => simp [merge,ih,Finset.union_assoc]

theorem LayerPrefix.extend {initial old next : PartialRows parent root} {done : List (StageBatch V)}
    {missing oldBound bound : ℤ} {B : StageBatch V}
    (h : LayerPrefix initial old done missing oldBound) (step : B.LayerStep old next missing bound) :
    LayerPrefix initial next (done ++ [B]) missing bound := by
  have hKeys : (merge (done ++ [B])).required = (merge done).required ∪ B.required := by
    rw [merge_append]
    simp [merge]
  have hFoot : (merge (done ++ [B])).footprint = (merge done).footprint ∪ B.footprint := by
    rw [merge_append]
    simp [merge,footprint,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
  have hTemp : (merge (done ++ [B])).restore = (merge done).restore ∪ B.restore := by
    rw [merge_append]
    simp [merge]
  obtain ⟨p,hp,hP⟩ := h.scaling
  obtain ⟨q,hq,hQ⟩ := step.scaling
  have hScaling : ∃ scale : ℤ, 0 < scale ∧ ∀ v ∈ initial.used, next.value v = scale*initial.value v := by
    exact ⟨q*p,mul_pos hq hp,fun v hv => by rw [hQ _ (h.kept v hv),hP _ hv,mul_assoc]⟩
  refine ⟨fun v hv => step.keep v (h.kept v hv),hScaling,?_,?_,?_,step.balanced,step.magnitude⟩
  · intro v hv
    rw [hKeys,Finset.mem_union] at hv
    exact hv.elim (fun hm => step.keep v (h.assigned v hm)) (step.assigned v)
  · intro v hv
    rcases step.fresh v hv with hv|hv
    · exact (h.fresh v hv).imp id (fun he => hFoot.symm ▸ Finset.mem_union_left _ he)
    · exact Or.inr (hFoot.symm ▸ Finset.mem_union_right _ hv)
  · rw [step.temporary,h.temporary,hTemp]
    ext v
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto

theorem LayerPrefix.next_ready {initial old : PartialRows parent root} {done : List (StageBatch V)}
    {missing bound : ℤ} {B : StageBatch V} (h : LayerPrefix initial old done missing bound)
    (hInit : B.Ready initial)
    (hDis : Disjoint (merge done).footprint B.footprint)
    (hRestore : Disjoint (merge done).restore B.restore) : B.Ready old := by
  refine ⟨?_,?_⟩
  · intro v hv hu
    exact (h.fresh v hu).elim (hInit.1 v hv) (fun he => Finset.disjoint_left.mp hDis he hv)
  · intro v hv
    rw [h.temporary,Finset.mem_sdiff]
    exact ⟨hInit.2 hv,fun he => Finset.disjoint_left.mp hRestore he hv⟩

theorem disjoint_merge_of_independent {front : List (StageBatch V)} {B : StageBatch V}
    (h : ∀ A ∈ front, A.Independent B) :
    Disjoint (merge front).footprint B.footprint ∧ Disjoint (merge front).restore B.restore := by
  induction front with
  | nil => simp [merge,footprint]
  | cons A rest ih =>
    have ha := h A List.mem_cons_self
    obtain ⟨hB,hR⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hF : (merge (A::rest)).footprint = A.footprint ∪ (merge rest).footprint := by
      simp [merge,footprint,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
    rw [hF]
    exact ⟨Finset.disjoint_union_left.mpr ⟨ha.1,hB⟩,Finset.disjoint_union_left.mpr ⟨ha.2,hR⟩⟩

theorem exists_layer_execution (stages : List (StageBatch V)) (hI : stages.Pairwise Independent)
    (initial : PartialRows parent root) (missing : ℤ) (bounds : ℕ → ℤ)
    (hInit : initial.Balanced missing) (hMagnitude : ∀ a ∈ initial.rows.map Prod.snd, |a| ≤ bounds 0)
    (hReady : ∀ B ∈ stages, B.Ready initial)
    (hRun : ∀ (front back : List (StageBatch V)) (B : StageBatch V),
      stages = front ++ B :: back → ∀ old : PartialRows parent root,
      LayerPrefix initial old front missing (bounds front.length) →
      B.Ready old → ∃ next : PartialRows parent root, B.LayerStep old next missing
        (bounds (front.length+1))) :
    ∃ final : PartialRows parent root, LayerPrefix initial final stages missing (bounds stages.length) := by
  have step_count : ∀ k ≤ stages.length,
      ∃ current : PartialRows parent root, LayerPrefix initial current (stages.take k) missing (bounds k) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨initial,⟨fun _ h => h,⟨1,by decide,fun _ _ => by simp⟩,
        fun _ h => (Finset.notMem_empty _ h).elim,fun _ h => Or.inl h,
        by simp [merge],hInit,hMagnitude⟩⟩
    | succ k ih =>
      have hk' : k < stages.length := by omega
      obtain ⟨old,hOld⟩ := ih hk'.le
      let B := stages[k]
      let front := stages.take k
      let back := stages.drop (k+1)
      have hList : stages = front ++ B :: back := by
        have hh := List.take_append_drop k stages
        rw [List.drop_eq_getElem_cons hk'] at hh
        exact hh.symm
      have hTake : stages.take (k+1) = front ++ [B] := List.take_succ_eq_append_getElem hk'
      have hLen : front.length = k := by simp [front,Nat.min_eq_left hk'.le]
      have hi : ∀ A ∈ front, A.Independent B := by
        rw [hList,List.pairwise_append] at hI
        exact fun A hA => hI.2.2 A hA B List.mem_cons_self
      obtain ⟨hDis,hRest⟩ := disjoint_merge_of_independent hi
      have hIn : B ∈ stages := List.getElem_mem hk'
      have hR := hOld.next_ready (hReady B hIn) hDis hRest
      have hOldFront : LayerPrefix initial old front missing (bounds front.length) := by
        rw [hLen]
        exact hOld
      obtain ⟨next,hNext⟩ := hRun front back B hList old hOldFront hR
      refine ⟨next,?_⟩
      rw [hTake,← hLen]
      exact hOldFront.extend hNext
  simpa only [List.take_length] using step_count stages.length le_rfl

end Lax902677Proofs.Compact.StageBatch

end

/-! ## Triple Layer -/

section

/-! Rescale all the previous rows once, then process a whole layer
of independent triples without increasing its bound between batches. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

def layerCost (n K M : ℕ) (A B c H : ℤ) :=
  max (c*H) (closingLayerCap n (tripleSites K M A B) (tripleHeight K (c*H)))

def LayerMode (K : ℕ) (A B c : ℤ) (t : OrdinaryTriple V) : Prop :=
  (c = 1 ∧ (∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧ t.Supply K A B) ∨
  (A = 0 ∧ B = 1 ∧ t.pos = [] ∧ t.neg = [] ∧ (K.factorial : ℤ) ∣ c)

theorem PartialRows.Keeps_scale_mul {P R : PartialRows parent root}
    {c s : ℤ} (hc : c ≠ 0) (hs : s ≠ 0)
    (h : RoundPiece.Keeps (P.scaleRows s hs) R) :
    RoundPiece.Keeps (P.scaleRows (c*s) (mul_ne_zero hc hs)) (R.scaleRows c hc) := by
  intro v hv
  rw [scaleRows_used] at hv
  obtain ⟨hu,he⟩ := h v (by rw [scaleRows_used]; exact hv)
  exact ⟨by rw [scaleRows_used]; exact hu,by
    rw [R.scaleRows_value hc hu,he,P.scaleRows_value hs hv,P.scaleRows_value _ hv,mul_assoc]⟩

theorem OrdinaryTriple.inputs_scaled (t : OrdinaryTriple V) (P : PartialRows parent root)
    {K : ℕ} {A B c : ℤ} (hc : c ≠ 0) (hMode : LayerMode K A B c t)
    (h : t.Inputs P A B) : t.Inputs (P.scaleRows c hc) A B := by
  have hv : ∀ v ∈ t.exposed ++ (t.pos ++ t.neg), parent v ∈ (P.scaleRows c hc).used := by
    rw [PartialRows.scaleRows_used]
    exact h.1
  refine ⟨hv,?_⟩
  rcases hMode with ⟨he,_⟩|⟨_,_,hp,hn,_⟩
  · constructor
    · intro v hv
      rw [P.scaleRows_value hc (h.1 _ (List.mem_append_right _ (List.mem_append_left _ hv))),he,one_mul]
      exact h.2.1 v hv
    · intro v hv
      rw [P.scaleRows_value hc (h.1 _ (List.mem_append_right _ (List.mem_append_right _ hv))),he,one_mul]
      exact h.2.2 v hv
  · simp [hp,hn]

set_option maxHeartbeats 850000 in
theorem run_triple_layer (tasks : List (OrdinaryTriple V)) (K M : ℕ) (A B c : ℤ)
    (hC : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hPrepare : ∀ t ∈ tasks, t.Prepared base K M)
    (hMode : ∀ t ∈ tasks, LayerMode K A B c t)
    (hI : (tasks.map OrdinaryTriple.stage).Pairwise StageBatch.Independent)
    (ambient : Finset V) (hDomain : ∀ t ∈ tasks, t.stage.footprint ⊆ ambient)
    (P : PartialRows parent root) (s : ℤ) (hs : s ≠ 0)
    (hKeep : RoundPiece.Keeps (base.scaleRows s hs) P)
    (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hOld : P.Balanced 0)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H)
    (hReady : ∀ t ∈ tasks, t.stage.Ready P)
    (hInputs : ∀ t ∈ tasks, t.Inputs P A B) :
    ∃ next : PartialRows parent root,
      (StageBatch.merge (tasks.map OrdinaryTriple.stage)).LayerStep P next 0
        (layerCost ambient.card K M A B c H) ∧
      ∀ v ∈ P.used, next.value v = c*P.value v := by
  let R := P.scaleRows c hC.ne'
  have hUse : R.used = P.used := P.scaleRows_used hC.ne'
  have hR : R.Balanced 0 := by simpa only [mul_zero] using P.scaleRows_balanced hC.ne' hOld
  have hBR : ∀ a ∈ R.rows.map Prod.snd, |a| ≤ c*H := by
    intro a ha
    rw [show R.rows.map Prod.snd = _ from P.scaleRows_values hC.ne'] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [abs_mul,abs_of_pos hC]
    exact mul_le_mul_of_nonneg_left (hB b hb) hC.le
  let cost := closingLayerCap ambient.card (tripleSites K M A B) (tripleHeight K (c*H))
  have hInstall (t) (ht : t ∈ tasks) : t.stage.Installable R ambient cost 0 := by
    apply t.install (hPrepare t ht) R (c*s) (mul_ne_zero hC.ne' hs)
      (PartialRows.Keeps_scale_mul hC.ne' hs hKeep) (c*H) A B (mul_nonneg hC.le hH) hBR
      (t.inputs_scaled P hC.ne' (hMode t ht) (hInputs t ht)) hAB hMoves _ ambient (hDomain t ht)
    rcases hMode t ht with ⟨_,hp⟩|⟨ha,hb,hp,hn,hd⟩
    · exact Or.inl hp
    refine Or.inr ⟨ha,hb,hp,hn,dvd_mul_of_dvd_left hd _,?_⟩
    intro v hv
    rw [show R.value (parent v) = _ from
      P.scaleRows_value hC.ne' ((hInputs t ht).1 v (List.mem_append_left _ hv))]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨Q,hQ⟩ := StageBatch.exists_stage_patch _ hI R R (RoundPiece.Keeps.refl _)
    ambient (by rw [hUse]; exact hAmbient) (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact hDomain a ha) cost 0 hR (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact ⟨by rw [hUse]; exact (hReady a ha).1,(hReady a ha).2⟩) (by
      intro t ht
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
      exact hInstall a ha)
  have keep (v) (hv : v ∈ P.used) : Q.apply.value v = c*P.value v :=
    (Q.value_kept v (hUse.symm ▸ hv)).trans (P.scaleRows_value hC.ne' hv)
  refine ⟨Q.apply,⟨?_,⟨c,hC,keep⟩,?_,?_,?_,hQ.balanced,?_⟩,keep⟩
  · intro v hv
    rw [Q.used_append,hUse]
    exact List.mem_append_left _ hv
  · intro v hv
    rw [Q.used_append]
    exact List.mem_append_right _ (List.mem_toFinset.mp (hQ.required hv))
  · intro v hv
    rw [Q.used_append,hUse,List.mem_append] at hv
    exact hv.imp id (fun h => hQ.footprint (List.mem_toFinset.mpr h))
  · change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [hQ.no_temp,Finset.union_empty,hQ.restore]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.elim (fun h => le_max_of_le_left (hBR a h)) (fun h => le_max_of_le_right (hQ.magnitude a h))

end Lax902677Proofs.Compact

end

/-! ## Triple Supplies -/

section

/-! Allocate a disjoint reserve of direct hub leaves to each triple.
For a single hub the lists are empty and the scale clears denominators. -/

namespace Lax902677Proofs.Compact

variable {V J : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure TripleSupplies (J : Type*) (P : PartialRows parent root) (target ambient : Finset V)
    (K : ℕ) (A B c : ℤ) where
  pos : J → List V
  neg : J → List V
  nodup : ∀ j, (pos j ++ neg j).Nodup
  subset : ∀ j, (pos j ++ neg j).toFinset ⊆ ambient \ target
  disjoint : Pairwise (fun i j => Disjoint (pos i ++ neg i).toFinset (pos j ++ neg j).toFinset)
  positive : ∀ j v, v ∈ pos j → parent v ∈ P.used ∧ P.value (parent v) = B
  negative : ∀ j v, v ∈ neg j → parent v ∈ P.used ∧ P.value (parent v) = -A
  plan : ∀ j, (c = 1 ∧ (∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d)) ∧
    tripleSupply K A B ≤ (pos j).length ∧ (A = 0 ∨ tripleSupply K A B ≤ (neg j).length)) ∨
    (A = 0 ∧ B = 1 ∧ pos j = [] ∧ neg j = [] ∧ (K.factorial:ℤ) ∣ c)

namespace TripleSupplies

def single (J : Type*) (P : PartialRows parent root) (target : Finset V) (K : ℕ) :
    TripleSupplies J P target target K 0 1 (K.factorial:ℤ) where
  pos _ := []
  neg _ := []
  nodup := by simp
  subset := by simp
  disjoint := by intro i j _; simp
  positive := by simp
  negative := by simp
  plan := fun _ => Or.inr ⟨rfl,rfl,rfl,rfl,dvd_refl _⟩

theorem allocate_lists [Fintype J] (S : Finset V) (m : ℕ) (h : Fintype.card J*m ≤ S.card) :
    ∃ f : J → List V, (∀ j, (f j).Nodup ∧ (f j).length = m ∧ (f j).toFinset ⊆ S) ∧
      Pairwise (fun i j => Disjoint (f i).toFinset (f j).toFinset) := by
  classical
  obtain ⟨e⟩ : Nonempty ((J × Fin m) ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f (j : J) := List.ofFn (fun i : Fin m => (e (j,i)).val)
  refine ⟨f,fun j => ⟨?_,by simp [f],?_⟩,?_⟩
  · apply List.pairwise_ofFn.mpr
    intro a b hab he
    exact hab.ne (congrArg Prod.snd (e.injective (Subtype.ext he)))
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
    exact (e (j,i)).property
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨i,he⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hb)
    exact hab (congrArg Prod.fst (e.injective (Subtype.ext (he.trans hj.symm))))

theorem with_hubs (J : Type*) [Fintype J] (P : PartialRows parent root) (target : Finset V)
    (K : ℕ) (A B : ℤ)
    (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B s d))
    (pos neg : Finset V) (hPos : ∀ v ∈ pos, parent v ∈ P.used ∧ P.value (parent v) = B)
    (hNeg : ∀ v ∈ neg, parent v ∈ P.used ∧ P.value (parent v) = -A)
    (hDis : Disjoint pos neg) (hAway : Disjoint (pos ∪ neg) target)
    (hp : Fintype.card J*tripleSupply K A B ≤ pos.card)
    (hn : A = 0 ∨ Fintype.card J*tripleSupply K A B ≤ neg.card) :
    Nonempty (TripleSupplies J P target (target ∪ (pos ∪ neg)) K A B 1) := by
  classical
  let m := if A = 0 then 0 else tripleSupply K A B
  have hm : Fintype.card J*m ≤ neg.card := by
    unfold m
    split
    · simp
    · exact hn.resolve_left ‹A ≠ 0›
  obtain ⟨f,hf,hF⟩ := allocate_lists pos _ hp
  obtain ⟨g,hg,hG⟩ := allocate_lists neg _ hm
  refine ⟨⟨f,g,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j
    apply List.nodup_append.mpr
    refine ⟨(hf j).1,(hg j).1,?_⟩
    rintro v hv _ hw rfl
    exact Finset.disjoint_left.mp hDis ((hf j).2.2 (List.mem_toFinset.mpr hv))
      ((hg j).2.2 (List.mem_toFinset.mpr hw))
  · intro j
    rw [List.toFinset_append]
    have hh := Finset.union_subset_union (hf j).2.2 (hg j).2.2
    exact fun _ hv => Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hh hv),
      Finset.disjoint_left.mp hAway (hh hv)⟩
  · intro i j hij
    rw [List.toFinset_append,List.toFinset_append,Finset.disjoint_union_left,
      Finset.disjoint_union_right,Finset.disjoint_union_right]
    exact ⟨⟨hF hij,Disjoint.mono (hf i).2.2 (hg j).2.2 hDis⟩,
      Disjoint.mono (hg i).2.2 (hf j).2.2 hDis.symm,hG hij⟩
  · exact fun j v hv => hPos v ((hf j).2.2 (List.mem_toFinset.mpr hv))
  · exact fun j v hv => hNeg v ((hg j).2.2 (List.mem_toFinset.mpr hv))
  · intro j
    refine Or.inl ⟨rfl,hInterval,(hf j).2.1.ge,?_⟩
    by_cases h : A = 0
    · exact Or.inl h
    · exact Or.inr (by rw [(hg j).2.1]; simp [m,h])

end TripleSupplies
end Lax902677Proofs.Compact

end
