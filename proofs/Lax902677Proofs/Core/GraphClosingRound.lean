import Lax902677Proofs.BoundaryOrderedForest
import Lax902677Proofs.Core.ClosingInterval
import Lax902677Proofs.Core.ClosingLayout
import Lax902677Proofs.Core.PartialRows
import Lax902677Proofs.Core.PatchTransfer

/-! ## Closing Forest -/

section

/-! Realize the raw closing forms on an actual parent-ordered graph forest. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains

def rawShifts (prior : List RawRow) (input : RawRow) : List ℕ → List RawRow
  | [] => []
  | p :: rest =>
    let shift := prior[p]?.getD rawStart
    shift :: rawShifts (prior ++ [input]) (rawAdd input shift) rest

@[simp] theorem rawShifts_length (prior : List RawRow) (input : RawRow) (parents : List ℕ) :
    (rawShifts prior input parents).length = parents.length := by
  induction parents generalizing prior input with
  | nil => rfl
  | cons p rest ih => simp [rawShifts,ih]

theorem rawShifts_earlier {prior assigned : List RawRow} {input : RawRow} {parents : List ℕ}
    (h : ValidParents prior.length parents) (hPrior : ∀ p ∈ prior, p ∈ assigned) :
    RawEarlier assigned input (rawShifts prior input parents) := by
  induction parents generalizing prior assigned input with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨hp,hRest⟩ := h
    have hFound : prior[p]?.getD rawStart ∈ prior := by
      rw [List.getElem?_eq_getElem hp]
      exact List.getElem_mem _
    refine ⟨hPrior _ hFound, ih (by simpa using hRest) ?_⟩
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_cons_of_mem _ (hPrior _ hq)
    · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hq))

theorem rawShifts_final_lookup {prior : List RawRow} {input : RawRow} {parents : List ℕ}
    (h : ValidParents prior.length parents) :
    let shifts := rawShifts prior input parents
    let final := prior ++ labels rawAdd input shifts
    shifts = parents.map (fun i => final[i]?.getD rawStart) := by
  induction parents generalizing prior input with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hp,hRest⟩ := h
    let shift := prior[p]?.getD rawStart
    let other := rawShifts (prior ++ [input]) (rawAdd input shift) rest
    change shift :: other = (p :: rest).map
      (fun i => (prior ++ (input :: labels rawAdd (rawAdd input shift) other))[i]?.getD rawStart)
    congr 1
    · exact (congrArg (fun x => x.getD rawStart) (List.getElem?_append_left hp)).symm
    · simpa only [other,List.append_assoc,List.singleton_append] using
        ih (prior := prior ++ [input]) (input := rawAdd input shift) (by simpa using hRest)

theorem chain_colours_zip {α : Type} (add : α → α → α) (input : α) (shifts : List α) :
    colours add input shifts = List.zipWith add (labels add input shifts) shifts := by
  induction shifts generalizing input with
  | nil => rfl
  | cons s rest ih => simp [colours,labels,ih]

namespace ClosingForest

variable {V : Type*} {G : SimpleGraph V} {root : V} {O : RootedOrientation G root}
  {seeds : List V} {order : List {v : V // v ≠ root}}

def group (F : O.BoundaryOrderedForest seeds order) (seedRows : List RawRow)
    (hLength : seedRows.length = seeds.length) (hSeeds : seedRows.Nodup)
    (hCoeff : ∀ s ∈ seedRows, s.coeff.1 = 0 ∧ 0 < s.coeff.2) (hOrder : order ≠ []) :
    ClosingGroup where
  seeds := seedRows
  shifts := rawShifts seedRows rawStart F.parents
  seeds_nodup := hSeeds
  seeds_coeff := hCoeff
  nonempty := by
    intro he
    have hLen := congrArg List.length he
    simp only [rawShifts_length,RootedOrientation.BoundaryOrderedForest.parents,List.length_ofFn,
      List.length_nil,List.length_eq_zero_iff] at hLen
    exact hOrder hLen
  earlier := rawShifts_earlier (by simpa only [hLength] using F.parents_valid) (fun _ h => h)

theorem colour_values {A : Type} (F : O.BoundaryOrderedForest seeds order)
    (value : V → A) (add : A → A → A) (evaluate : RawRow → A)
    (hAdd : ∀ u v, evaluate (rawAdd u v) = add (evaluate u) (evaluate v))
    (prior : List RawRow) (input : RawRow)
    (hSeeds : seeds.map value = prior.map evaluate)
    (hRows : order.map (value ∘ Subtype.val) =
      (labels rawAdd input (rawShifts prior input F.parents)).map evaluate) :
    order.map (fun v => add (value v.val) (value (O.parent v))) =
      (colours rawAdd input (rawShifts prior input F.parents)).map evaluate := by
  have hLen : prior.length = seeds.length := by
    simpa only [List.length_map] using congrArg List.length hSeeds.symm
  have hParents := rawShifts_final_lookup (prior := prior) (input := input)
    (hLen.symm ▸ F.parents_valid)
  rw [map_endpoint_sums,chain_colours_zip]
  change List.zipWith add (order.map (value ∘ Subtype.val)) (order.map (value ∘ O.parent)) = _
  rw [F.parent_values value (evaluate rawStart),hRows,List.map_append,List.map_map,hSeeds,hRows,
    ← List.map_append,List.map_zipWith,List.zipWith_map]
  simp only [List.getElem?_map,Option.getD_map,hAdd]
  have hMap := congrArg (List.map evaluate) hParents
  simp only [List.map_map,Function.comp_def] at hMap
  rw [← List.zipWith_map_right,← hMap,List.zipWith_map_right]

end ClosingForest

end Lax902677Proofs.Compact

end

/-! ## Forest Patch -/

section

/-! Install a parent-ordered forest with the chosen affine closing
parameter and compute its actual incoming colours. -/

namespace Lax902677Proofs.Compact.ClosingForest

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {root : V}
  {parent : V → V} {O : RootedOrientation T root}
  {seeds : List V} {order : List {v : V // v ≠ root}}

theorem exists_forest_patch (P : PartialRows parent root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (F : O.BoundaryOrderedForest seeds order) (seedRows : List RawRow)
    (w x : ℤ) (hSeedLabels : seeds.map P.value = seedRows.map (evalRaw w x))
    (hSeedsReady : ∀ v ∈ seeds, v ∈ P.used) (hOrder : (order.map Subtype.val).Nodup)
    (hFresh : ∀ v ∈ order.map Subtype.val, v ∉ P.used)
    (hValN : ((labels rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map
      (evalRaw w x)).Nodup)
    (hValFresh : ∀ y ∈ (labels rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map
      (evalRaw w x), y ∉ P.rows.map Prod.snd) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst = order.map Subtype.val ∧
      Q.newRows.map Prod.snd =
        (labels rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map (evalRaw w x) ∧
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧
      (Q.newRows.map Prod.fst).map Q.apply.colour =
        (colours rawAdd rawStart (rawShifts seedRows rawStart F.parents)).map (evalRaw w x) := by
  let shifts := rawShifts seedRows rawStart F.parents
  let values := (labels rawAdd rawStart shifts).map (evalRaw w x)
  let L := (order.map Subtype.val).zip values
  have hLen : values.length = order.length := by
    simp [values,shifts,RootedOrientation.BoundaryOrderedForest.parents]
  have hKey : L.map Prod.fst = order.map Subtype.val :=
    List.map_fst_zip (by simpa only [List.length_map] using hLen.ge)
  have hValues : L.map Prod.snd = values :=
    List.map_snd_zip (by simpa only [List.length_map] using hLen.le)
  let Q : P.Patch := ⟨L,∅,∅,hKey.symm ▸ hOrder,hValues.symm ▸ hValN,
    fun v hv => hFresh v (hKey ▸ hv), (fun y hy => by
      apply hValFresh y
      change y ∈ values
      rwa [← hValues]),
    Finset.empty_subset _,
    fun v hv => (Finset.notMem_empty v hv).elim,
    fun v hv => (Finset.notMem_empty v hv).elim,
    fun v hv _ => by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hKey ▸ hv)
      obtain ⟨i,hi,hei⟩ := List.getElem_of_mem hu
      let j : Fin order.length := ⟨i,hi⟩
      have hOld : O.parent u ∈ seeds ++ order.map Subtype.val := by
        have hh := F.parentActual j
        change (seeds ++ order.map Subtype.val)[F.parentIndex j]? = some (O.parent order[i]) at hh
        rw [hei] at hh
        exact List.mem_of_getElem? hh
      rw [hActual u,hKey]
      rcases List.mem_append.mp hOld with ho|hn
      · exact List.mem_append_left _ (hSeedsReady _ ho)
      · exact List.mem_append_right _ hn⟩
  have hRows : (order.map Subtype.val).map Q.apply.value = values := by
    calc
      _ = (L.map Prod.fst).map Q.apply.value := congrArg (List.map Q.apply.value) hKey.symm
      _ = L.map Prod.snd := by
        rw [List.map_map]
        apply List.map_congr_left
        rintro ⟨v,y⟩ h
        exact Q.value_added v y h
      _ = values := hValues
  have hOld : seeds.map Q.apply.value = seedRows.map (evalRaw w x) := by
    rw [← hSeedLabels]
    exact List.map_congr_left (fun v hv => Q.value_kept v (hSeedsReady v hv))
  have hC := colour_values F Q.apply.value Int.add (evalRaw w x) (evalRaw_add _ _)
    seedRows rawStart hOld (by simpa only [List.map_map] using hRows)
  refine ⟨Q,hKey,hValues,rfl,rfl,?_⟩
  change (L.map Prod.fst).map Q.apply.colour = _
  rw [hKey,List.map_map,← hC]
  apply List.map_congr_left
  intro v hv
  have hvQ : v.val ∈ Q.newRows.map Prod.fst := hKey.symm ▸ List.mem_map_of_mem hv
  rw [Function.comp_apply,Q.new_actual_colour hvQ (Finset.notMem_empty _),hActual v]
  rfl

end Lax902677Proofs.Compact.ClosingForest

end

/-! ## Graph Closing Round -/

section

/-! The actual graph patches for the ordinary list, three forests, and
hub interval have cancelling endpoint colours. -/

namespace Lax902677Proofs.Compact.PartialRows.Patch

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root}

theorem arrow_transfer (Q : P.Patch) (edges : List (ℤ × ℤ))
    (hRestore : Q.restore = ∅)
    (hRows : Q.newRows.map Prod.snd = edges.map Prod.fst)
    (hColours : (Q.newRows.map Prod.fst).map Q.apply.colour = edges.map Prod.snd)
    {input output : List ℤ}
    (h : (input ++ edges.map Prod.snd).Perm (edges.map Prod.fst ++ output)) :
    Q.Transfer input output := by
  have hTemp : Q.restoredChildren = [] := by simp [restoredChildren,hRestore]
  simpa only [Transfer,support,hTemp,hRows,hColours,List.nil_append,List.map_nil] using h

theorem forest_transfer (Q : P.Patch) (shifts : List RawRow) (w x : ℤ)
    (hRestore : Q.restore = ∅)
    (hRows : Q.newRows.map Prod.snd = (labels rawAdd rawStart shifts).map (evalRaw w x))
    (hColours : (Q.newRows.map Prod.fst).map Q.apply.colour =
      (RootedChains.colours rawAdd rawStart shifts).map (evalRaw w x)) :
    Q.Transfer [w] [evalRaw w x (output rawAdd rawStart shifts)] := by
  have h := congrArg (List.map (evalRaw w x)) (chain_balance rawAdd rawStart shifts)
  simp only [List.map_cons,List.map_append,List.map_nil,evalRaw_start] at h
  have hTemp : Q.restoredChildren = [] := by simp [restoredChildren,hRestore]
  simpa only [Transfer,support,hTemp,hRows,hColours,List.singleton_append,
    List.nil_append,List.map_nil] using List.Perm.of_eq h

theorem hub_interval_transfer {A B s d : ℤ} (I : IntervalPath A B s d)
    (Q : P.Patch) (hRestore : Q.restore = ∅)
    (hRows : Q.newRows.map Prod.snd = I.arrows.map Prod.fst)
    (hColours : (Q.newRows.map Prod.fst).map Q.apply.colour = I.arrows.map Prod.snd) :
    Q.Transfer [s-d] [s] := by
  apply Q.arrow_transfer I.arrows hRestore hRows hColours
  exact I.balance.symm.trans (List.perm_append_singleton _ _).symm

/-- Closing the colour round preserves the missing label on the graph
after all five patches. -/
theorem close_graph_round (w v s₀ s t missing : ℤ)
    (ordinary : P.Patch) (first : ordinary.apply.Patch) (interval : first.apply.Patch)
    (second : interval.apply.Patch) (third : second.apply.Patch)
    (hP : P.Balanced missing)
    (hOrdinary : ordinary.Transfer [w] [v])
    (hFirst : first.Transfer [v] [s₀])
    (hInterval : interval.Transfer [s₀] [s])
    (hSecond : second.Transfer [s] [t])
    (hThird : third.Transfer [t] [w]) : third.apply.Balanced missing := by
  rw [transfer_iff_global] at hOrdinary hFirst hInterval hSecond hThird
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hOrdinary a
  have h₂ := List.perm_iff_count.mp hFirst a
  have h₃ := List.perm_iff_count.mp hInterval a
  have h₄ := List.perm_iff_count.mp hSecond a
  have h₅ := List.perm_iff_count.mp hThird a
  have h₆ := List.perm_iff_count.mp hP a
  simp only [List.count_append,List.count_cons,List.count_nil] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  omega

end Lax902677Proofs.Compact.PartialRows.Patch

end
