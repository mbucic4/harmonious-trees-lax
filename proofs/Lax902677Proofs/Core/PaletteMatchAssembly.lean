import Lax902677Proofs.Core.PaletteFinish
import Lax902677Proofs.TradePlacement

/-! ## Palette Switch -/

section

/-! Switching the reserved alternating cycles preserves the actual matched sites. -/

namespace Lax902677Proofs.Compact

open CycleTrades Finset

variable {G I : Type*}

structure PaletteEntry (I G : Type*) where
  type : I
  row : G
  colour : G

def positiveEntry : Edge I G → Option (PaletteEntry I G)
  | .positive i x y => some ⟨i, x, y⟩
  | .negative .. => none

def negativeEntry : Edge I G → Option (PaletteEntry I G)
  | .positive .. => none
  | .negative i x y => some ⟨i, x, y⟩

def tradeEntries (alternate : Bool) (cycle : List (Edge I G)) : List (PaletteEntry I G) :=
  if alternate then cycle.filterMap positiveEntry else cycle.filterMap negativeEntry

@[simp] theorem rows_tradeEntries (alternate : Bool) (cycle : List (Edge I G)) :
    (tradeEntries alternate cycle).map PaletteEntry.row =
      if alternate then positiveRows cycle else negativeRows cycle := by
  induction cycle with
  | nil => cases alternate <;> rfl
  | cons e es ih =>
    cases alternate <;> cases e <;>
      simp_all [tradeEntries, positiveEntry, negativeEntry, positiveRows, negativeRows, Edge.source, Edge.target,
        List.filterMap_cons, Sum.getLeft?]

@[simp] theorem colours_tradeEntries (alternate : Bool) (cycle : List (Edge I G)) :
    (tradeEntries alternate cycle).map PaletteEntry.colour =
      if alternate then positiveColumns cycle else negativeColumns cycle := by
  induction cycle with
  | nil => cases alternate <;> rfl
  | cons e es ih =>
    cases alternate <;> cases e <;>
      simp_all [tradeEntries, positiveEntry, negativeEntry, positiveColumns, negativeColumns, Edge.source, Edge.target,
        List.filterMap_cons, Sum.getRight?]

theorem tradeEntries_valid [AddGroup G] (shift : I → G) (alternate : Bool) (cycle : List (Edge I G))
    (hValid : ∀ e ∈ cycle, e.valid shift) :
    ∀ p ∈ tradeEntries alternate cycle, p.row + shift p.type = p.colour := by
  intro p hp
  cases alternate
  · change p ∈ cycle.filterMap negativeEntry at hp
    obtain ⟨e, hMem, hEntry⟩ := List.mem_filterMap.mp hp
    cases e with
    | positive => simp [negativeEntry] at hEntry
    | negative i x y =>
      cases Option.some.inj hEntry
      exact hValid _ hMem
  · change p ∈ cycle.filterMap positiveEntry at hp
    obtain ⟨e, hMem, hEntry⟩ := List.mem_filterMap.mp hp
    cases e with
    | positive i x y =>
      cases Option.some.inj hEntry
      exact hValid _ hMem
    | negative => simp [positiveEntry] at hEntry

theorem tradeEntries_perms (alternate : Bool) {cycle : List (Edge I G)} (hTrade : MatchingTrade cycle) :
    ((tradeEntries alternate cycle).map PaletteEntry.row).Perm ((tradeEntries false cycle).map PaletteEntry.row) ∧
      ((tradeEntries alternate cycle).map PaletteEntry.colour).Perm ((tradeEntries false cycle).map PaletteEntry.colour) := by
  cases alternate
  · exact ⟨List.Perm.refl _, List.Perm.refl _⟩
  · simpa using And.intro hTrade.sameRows hTrade.sameColumns

variable {J : Type*}

def paletteSwitch (base : List (PaletteEntry I G)) (catalogue : List J) (cycle : J → List (Edge I G))
    (select : J → Bool) : List (PaletteEntry I G) :=
  base ++ catalogue.flatMap (fun j => tradeEntries (select j) (cycle j))

theorem paletteSwitch_inventories (base : List (PaletteEntry I G)) (catalogue : List J)
    (cycle : J → List (Edge I G)) (select : J → Bool) (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j)) :
    ((paletteSwitch base catalogue cycle select).map PaletteEntry.row).Perm
      ((paletteSwitch base catalogue cycle (fun _ => false)).map PaletteEntry.row) ∧
    ((paletteSwitch base catalogue cycle select).map PaletteEntry.colour).Perm
      ((paletteSwitch base catalogue cycle (fun _ => false)).map PaletteEntry.colour) := by
  have hSub (l : List J) (hl : ∀ j ∈ l, MatchingTrade (cycle j)) :
      ((l.flatMap fun j => tradeEntries (select j) (cycle j)).map PaletteEntry.row).Perm
        ((l.flatMap fun j => tradeEntries false (cycle j)).map PaletteEntry.row) ∧
      ((l.flatMap fun j => tradeEntries (select j) (cycle j)).map PaletteEntry.colour).Perm
        ((l.flatMap fun j => tradeEntries false (cycle j)).map PaletteEntry.colour) := by
    induction l with
    | nil => exact ⟨List.Perm.nil, List.Perm.nil⟩
    | cons j rest ih =>
      have hHead := tradeEntries_perms (select j) (hl j (List.mem_cons_self ..))
      have hRest := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [List.flatMap_cons, List.map_append]
      exact ⟨hHead.1.append hRest.1, hHead.2.append hRest.2⟩
  have h := hSub catalogue hCycle
  simp only [paletteSwitch, List.map_append]
  exact ⟨(List.Perm.refl _).append h.1, (List.Perm.refl _).append h.2⟩

theorem paletteSwitch_valid [AddGroup G] (shift : I → G) (base : List (PaletteEntry I G)) (catalogue : List J)
    (cycle : J → List (Edge I G)) (select : J → Bool)
    (hBase : ∀ p ∈ base, p.row + shift p.type = p.colour)
    (hCycle : ∀ j ∈ catalogue, ∀ e ∈ cycle j, e.valid shift) :
    ∀ p ∈ paletteSwitch base catalogue cycle select, p.row + shift p.type = p.colour := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hBase p hp
  · obtain ⟨j, hj, hEntry⟩ := List.mem_flatMap.mp hp
    exact tradeEntries_valid shift (select j) (cycle j) (hCycle j hj) p hEntry

def entryCount [DecidableEq I] (entries : List (PaletteEntry I G)) (i : I) : ℕ :=
  (entries.map PaletteEntry.type).count i

theorem paletteSwitch_count_delta [DecidableEq I] (base : List (PaletteEntry I G)) (catalogue : List J)
    (cycle : J → List (Edge I G)) (select : J → Bool) (i : I) :
    (entryCount (paletteSwitch base catalogue cycle select) i : ℤ) -
      entryCount (paletteSwitch base catalogue cycle (fun _ => false)) i =
        (catalogue.map fun j => if select j then
          (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
          else 0).sum := by
  let delta (j : J) := if select j then
    (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i else 0
  have hSub : (entryCount (paletteSwitch [] catalogue cycle select) i : ℤ) -
      entryCount (paletteSwitch [] catalogue cycle (fun _ => false)) i = (catalogue.map delta).sum := by
    induction catalogue with
    | nil => simp [entryCount, paletteSwitch]
    | cons j rest ih =>
      simp only [paletteSwitch, List.nil_append, entryCount, List.flatMap_cons, List.map_append,
        List.count_append, Nat.cast_add, List.map_cons, List.sum_cons] at ih ⊢
      cases h : select j <;> simp [h, entryCount, delta] at ih ⊢ <;> omega
  change (entryCount (paletteSwitch base catalogue cycle select) i : ℤ) -
    entryCount (paletteSwitch base catalogue cycle (fun _ => false)) i = (catalogue.map delta).sum
  simp only [entryCount, paletteSwitch, List.map_append, List.count_append, Nat.cast_add, List.nil_append] at hSub ⊢
  omega

theorem matching_entry_count_eq [DecidableEq I] (entries : List (PaletteEntry I G)) (i : I) :
    Nat.card {j : Fin entries.length // (entries.get j).type = i} = entryCount entries i := by
  classical
  have hCard : Nat.card {j : Fin entries.length // (entries.get j).type = i} =
      ∑ j : Fin entries.length, if (entries.get j).type = i then 1 else 0 := by
    let f := (univ : Finset (Fin entries.length)).filter (fun j => (entries.get j).type = i)
    let e : f ≃ {j : Fin entries.length // (entries.get j).type = i} :=
      Equiv.subtypeEquivRight (fun _ => by simp [f])
    calc
      _ = Nat.card f := Nat.card_congr e.symm
      _ = f.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = _ := by rw [← sum_filter]; simp [f]
  rw [hCard]
  clear hCard
  induction entries with
  | nil => simp [entryCount]
  | cons p rest ih =>
    change (∑ j : Fin (rest.length + 1), if ((p :: rest).get j).type = i then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    change (if p.type = i then 1 else 0) + (∑ j : Fin rest.length, if (rest.get j).type = i then 1 else 0) = _
    rw [ih]
    simp only [entryCount, List.map_cons, List.count_cons, beq_iff_eq]
    by_cases hp : p.type = i <;> simp [hp, Nat.add_comm]

/-- Once a switched matching lists exactly the unused rows with the right
quota for each type, its entries label the pending leaves. -/
theorem rainbow_of_palette_entries {V : Type*} [Finite V] [Finite G] [AddCommGroup G] [DecidableEq I]
    {T : SimpleGraph V} (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (old : (pendingᶜ : Set V) → G) (hOldInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (T.induce pendingᶜ) old)
    (shift : I → G) (leafType : pending → I) (hShift : ∀ v, old (parent v) = shift (leafType v))
    (entries : List (PaletteEntry I G)) (hRows : (entries.map PaletteEntry.row).Nodup)
    (hColours : (entries.map PaletteEntry.colour).Nodup)
    (hUnused : ∀ x, x ∈ entries.map PaletteEntry.row ↔ x ∉ Set.range old)
    (hQuota : ∀ i, Nat.card {v // leafType v = i} = entryCount entries i)
    (hFresh : ∀ p ∈ entries, ∀ e : (T.induce pendingᶜ).edgeSet, p.colour ≠ edgeSum old e.val)
    (hValid : ∀ p ∈ entries, p.row + shift p.type = p.colour) :
    ∃ label : V → G, IsRainbowBijection T label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  let row (i : Fin entries.length) := (entries.get i).row
  let colour (i : Fin entries.length) := (entries.get i).colour
  let type (i : Fin entries.length) := (entries.get i).type
  have hInj (f : PaletteEntry I G → G) (hf : (entries.map f).Nodup) :
      Function.Injective (fun i : Fin entries.length => f (entries.get i)) := by
    intro i j he
    apply Fin.ext
    change f entries[i.val] = f entries[j.val] at he
    exact hf.getElem_inj_iff.mp (show (entries.map f)[i.val]'(by simp) =
      (entries.map f)[j.val]'(by simp) by simpa only [List.getElem_map] using he)
  refine rainbow_of_indexed_shift_matching pending parent hLeaf old hOldInj hOld shift leafType hShift
    row colour type (hInj _ hRows) ?_ (hInj _ hColours) ?_ ?_ ?_
  · ext x
    rw [Set.mem_compl_iff, ← hUnused x]
    change (∃ j : Fin entries.length, row j = x) ↔ x ∈ entries.map PaletteEntry.row
    rw [List.mem_map]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨entries.get j, List.get_mem entries j, hj⟩
    · rintro ⟨e, he, hx⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
      exact ⟨j, hx⟩
  · intro i
    exact (hQuota i).trans (matching_entry_count_eq entries i).symm
  · exact fun i => hFresh _ (List.get_mem entries i)
  · exact fun i => hValid _ (List.get_mem entries i)

/-- A switch library that contains the rounded discrepancy completes the
tree labelling. Switching changes the quotas while retaining both inventories. -/
theorem rainbow_of_switchable_palette {V : Type*} [Finite V] [Finite G] [AddCommGroup G]
    [Fintype I] [DecidableEq I] {T : SimpleGraph V}
    (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (old : (pendingᶜ : Set V) → G) (hOldInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (T.induce pendingᶜ) old)
    (shift : I → G) (leafType : pending → I) (hShift : ∀ v, old (parent v) = shift (leafType v))
    (base : List (PaletteEntry I G)) (catalogue : List J) (cycle : J → List (Edge I G)) (D : I → ℕ)
    (hCycle : ∀ j ∈ catalogue, MatchingTrade (cycle j) ∧ ∀ e ∈ cycle j, e.valid shift)
    (hBase : ∀ p ∈ base, p.row + shift p.type = p.colour) :
    let initial := paletteSwitch base catalogue cycle (fun _ => false)
    let delta (i : I) : ℤ := (Nat.card {v // leafType v = i} : ℤ) - entryCount initial i
    (initial.map PaletteEntry.row).Nodup → (initial.map PaletteEntry.colour).Nodup →
    (∀ x, x ∈ initial.map PaletteEntry.row ↔ x ∉ Set.range old) →
    (∀ y ∈ initial.map PaletteEntry.colour, ∀ e : (T.induce pendingᶜ).edgeSet, y ≠ edgeSum old e.val) →
    (∑ i, delta i) = 0 → (∑ i, delta i • shift i) = 0 → (∀ i, |delta i| ≤ (D i : ℤ)) →
    (∀ d : I → ℤ, (∑ i, d i) = 0 → (∑ i, d i • shift i) = 0 → (∀ i, |d i| ≤ (D i : ℤ)) →
      ∃ select : J → Bool, ∀ i, d i = (catalogue.map fun j => if select j then
        (entryCount (tradeEntries true (cycle j)) i : ℤ) - entryCount (tradeEntries false (cycle j)) i
        else 0).sum) →
    ∃ label : V → G, IsRainbowBijection T label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  intro initial delta hRows hColours hUnused hFresh hCount hDisp hBound hLibrary
  obtain ⟨select, hSelect⟩ := hLibrary delta hCount hDisp hBound
  let switched := paletteSwitch base catalogue cycle select
  have hSites := paletteSwitch_inventories base catalogue cycle select (fun j hj => (hCycle j hj).1)
  have hSigned (i : I) : (entryCount switched i : ℤ) - entryCount initial i = delta i :=
    (paletteSwitch_count_delta base catalogue cycle select i).trans (hSelect i).symm
  apply rainbow_of_palette_entries pending parent hLeaf old hOldInj hOld shift leafType hShift switched
    (hSites.1.nodup_iff.mpr hRows) (hSites.2.nodup_iff.mpr hColours)
  · intro x
    exact (hSites.1.mem_iff (a := x)).trans (hUnused x)
  · intro i
    have he := hSigned i
    dsimp only [delta] at he
    omega
  · intro p hp e
    have hpSite : p.colour ∈ switched.map PaletteEntry.colour := List.mem_map_of_mem hp
    exact hFresh p.colour (hSites.2.mem_iff.mp hpSite) e
  · exact paletteSwitch_valid shift base catalogue cycle select hBase (fun j hj => (hCycle j hj).2)

end Lax902677Proofs.Compact

end

/-! ## Palette Match Assembly -/

section

/-! Count the actual leaves and the displacement of the rounded and reserved entries together. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G]

omit [AddCommGroup G] in
theorem sum_palette_entry_counts (entries : List (PaletteEntry I G)) :
    ∑ i, entryCount entries i = entries.length := by
  classical
  induction entries with
  | nil => simp [entryCount]
  | cons p rest ih =>
    simp only [entryCount, List.map_cons, List.count_cons, beq_iff_eq, sum_add_distrib, List.length_cons] at ih ⊢
    simp [ih, Nat.add_comm]

theorem palette_entry_displacement (shift : I → G) (entries : List (PaletteEntry I G))
    (hValid : ∀ p ∈ entries, p.row + shift p.type = p.colour) :
    ∑ i, entryCount entries i • shift i =
      (entries.map PaletteEntry.colour).sum - (entries.map PaletteEntry.row).sum := by
  classical
  induction entries with
  | nil => simp [entryCount]
  | cons p rest ih =>
    have hCount (i : I) : entryCount (p :: rest) i = entryCount rest i + (if p.type = i then 1 else 0) := by
      simp [entryCount, List.count_cons]
    simp_rw [hCount, add_nsmul, sum_add_distrib, ih (fun q hq => hValid q (List.mem_cons_of_mem _ hq)),
      List.map_cons, List.sum_cons]
    have hOne : (∑ i : I, (if p.type = i then (1 : ℕ) else 0) • shift i) = shift p.type := by
      simp only [ite_smul, one_nsmul, zero_nsmul, sum_ite_eq, mem_univ, ite_true]
    rw [hOne, ← hValid p (List.mem_cons_self ..)]
    abel

theorem rounded_palette_discrepancy {V : Type*} [Fintype V] (type : V → I)
    (shift : I → G) (entries : List (PaletteEntry I G)) (D : I → ℕ)
    (hValid : ∀ p ∈ entries, p.row + shift p.type = p.colour)
    (hSize : entries.length = Fintype.card V)
    (hBalance : (entries.map PaletteEntry.colour).sum - (entries.map PaletteEntry.row).sum =
      ∑ i, Nat.card {v // type v = i} • shift i)
    (hError : ∀ i, |(Nat.card {v // type v = i} : ℤ) - entryCount entries i| ≤ (D i : ℤ)) :
    let delta (i : I) := (Nat.card {v // type v = i} : ℤ) - entryCount entries i
    (∑ i, delta i) = 0 ∧ (∑ i, delta i • shift i) = 0 ∧ ∀ i, |delta i| ≤ (D i : ℤ) := by
  classical
  intro delta
  have hMass : (∑ i, Nat.card {v // type v = i}) = Fintype.card V := by
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv type)
  refine ⟨?_, ?_, hError⟩
  · have hMassZ : ∑ i, (Nat.card {v // type v = i} : ℤ) = Fintype.card V := by exact_mod_cast hMass
    have hSizeZ : ∑ i, (entryCount entries i : ℤ) = Fintype.card V := by
      exact_mod_cast (sum_palette_entry_counts entries).trans hSize
    simp only [delta, sum_sub_distrib, hMassZ, hSizeZ, sub_self]
  · have hd (i : I) : delta i • shift i =
        Nat.card {v // type v = i} • shift i - entryCount entries i • shift i := by
      rw [show delta i = (Nat.card {v // type v = i} : ℤ) - entryCount entries i from rfl,
        sub_zsmul, natCast_zsmul, natCast_zsmul, sub_eq_add_neg]
    simp only [hd, sum_sub_distrib, palette_entry_displacement shift entries hValid, hBalance, sub_self]

omit [Fintype I] in
theorem exists_palette_matching_entries {V : Type*} [Fintype V] (shift : I → G)
    (row colour : V → G) (type : V → I)
    (hRow : Function.Injective row) (hColour : Function.Injective colour)
    (hValid : ∀ v, row v + shift (type v) = colour v) :
    ∃ entries : List (PaletteEntry I G), entries.length = Fintype.card V ∧
      (entries.map PaletteEntry.row).Nodup ∧ (entries.map PaletteEntry.colour).Nodup ∧
      (∀ x, x ∈ entries.map PaletteEntry.row ↔ x ∈ Set.range row) ∧
      (∀ y, y ∈ entries.map PaletteEntry.colour ↔ y ∈ Set.range colour) ∧
      (∀ i, entryCount entries i = Nat.card {v // type v = i}) ∧
      ∀ p ∈ entries, p.row + shift p.type = p.colour := by
  classical
  let e := Fintype.equivFin V
  let make (j : Fin (Fintype.card V)) : PaletteEntry I G := ⟨type (e.symm j), row (e.symm j), colour (e.symm j)⟩
  let entries := List.ofFn make
  have hLen : entries.length = Fintype.card V := List.length_ofFn
  have hMap (f : PaletteEntry I G → G) : entries.map f = List.ofFn (fun j => f (make j)) := by
    simp only [entries, List.map_ofFn, Function.comp_def]
  have hSites (f : V → G) (proj : PaletteEntry I G → G) (hf : ∀ j, proj (make j) = f (e.symm j)) (hInj : Function.Injective f) :
      (entries.map proj).Nodup ∧ ∀ x, x ∈ entries.map proj ↔ x ∈ Set.range f := by
    rw [hMap]
    simp only [hf]
    refine ⟨List.nodup_ofFn_ofInjective (hInj.comp e.symm.injective), fun x => ?_⟩
    rw [List.mem_ofFn, Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩, fun ⟨v, hv⟩ => ⟨e v, by simpa only [e.symm_apply_apply] using hv⟩⟩
  obtain ⟨hR, hRows⟩ := hSites row PaletteEntry.row (fun _ => rfl) hRow
  obtain ⟨hC, hCols⟩ := hSites colour PaletteEntry.colour (fun _ => rfl) hColour
  refine ⟨entries, hLen, hR, hC, hRows, hCols, fun i => ?_, ?_⟩
  · rw [← matching_entry_count_eq entries]
    let index : Fin entries.length ≃ V := (finCongr hLen).trans e.symm
    have he (j : Fin entries.length) : (entries.get j).type = type (index j) :=
      congrArg PaletteEntry.type (List.get_ofFn make j)
    exact Nat.card_congr (index.subtypeEquiv (fun j => by rw [he]))
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact hValid (e.symm j)

end Lax902677Proofs.Compact

end
