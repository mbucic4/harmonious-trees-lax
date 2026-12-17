import Lax902677Proofs.Core.AdaptiveTail
import Lax902677Proofs.Core.PaletteMatchAssembly
import Lax902677Proofs.Core.PaletteRelationWords
import Lax902677Proofs.Core.PaletteTradeLoad
import Lax902677Proofs.Core.PaletteTraversal
import Lax902677Proofs.Core.PaletteWalks
import Lax902677Proofs.Core.Segments
import Lax902677Proofs.FiniteExpectations
import Lax902677Proofs.TradePlacement

/-! ## Shift Sampling -/

section

/-! Sampling legal translations of the reserved trades. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact TradePlacement

variable {G J : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype J]

theorem exists_legal_shift_law (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    ∃ law : FiniteLaw G,
      (∀ z, 0 < law.weight z → ∀ j, Disjoint (translated (shape j) z) (blocked j)) ∧
      ∀ f : G → ℝ, (∀ z, 0 ≤ f z) → law.expect f ≤ 2 * (FiniteLaw.uniform G).expect f := by
  obtain ⟨weight, hTotal, hBound, hDisjoint⟩ := exists_good_shift_law shape blocked hHalf
  let law : FiniteLaw G := ⟨weight, fun z => (hBound z).1, hTotal⟩
  refine ⟨law, hDisjoint, ?_⟩
  intro f hF
  unfold FiniteLaw.expect
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  have hCoin : 2 * (FiniteLaw.uniform G).weight z = 2 / (Fintype.card G : ℝ) := by
    simp [FiniteLaw.uniform, div_eq_mul_inv]
  rw [← mul_assoc, hCoin]
  exact mul_le_mul_of_nonneg_right (hBound z).2 (hF z)

omit [Fintype J] in
theorem translated_visit_mean (shape probe : Finset G) :
    (FiniteLaw.uniform G).expect (fun z => ((translated shape z ∩ probe).card : ℝ)) =
      (shape.card : ℝ) * probe.card / Fintype.card G := by
  classical
  have hCount (z : G) : ((translated shape z ∩ probe).card : ℝ) =
      ∑ y ∈ shape, if y + z ∈ probe then 1 else 0 := by
    have hEq : translated shape z ∩ probe = (shape.filter (fun y => y + z ∈ probe)).image (fun y => y + z) := by
      ext x
      simp only [mem_inter, translated, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        exact ⟨y, ⟨hy, hx⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hx⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, hx⟩
    rw [hEq, card_image_of_injective _ (add_left_injective z), ← sum_filter]
    simp
  have hVisits (y : G) : (∑ z : G, if y + z ∈ probe then (1 : ℝ) else 0) = probe.card := by
    calc
      _ = ∑ z : G, if z ∈ probe then (1 : ℝ) else 0 := Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter]; simp
  unfold FiniteLaw.expect
  simp only [hCount, FiniteLaw.uniform, mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, hVisits, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

/-- The overlap count is controlled by the size of the trade times the size
of the probe, even though all of the trade's sites translate together. -/
theorem legal_shift_expected_visit_le (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    ∃ law : FiniteLaw G,
      (∀ z, 0 < law.weight z → ∀ j, Disjoint (translated (shape j) z) (blocked j)) ∧
      ∀ j probe, law.expect (fun z => ((translated (shape j) z ∩ probe).card : ℝ)) ≤
        2 * ((shape j).card : ℝ) * probe.card / Fintype.card G := by
  obtain ⟨law, hLaw, hDom⟩ := exists_legal_shift_law shape blocked hHalf
  refine ⟨law, hLaw, ?_⟩
  intro j probe
  apply (hDom _ (fun _ => by positivity)).trans_eq
  rw [translated_visit_mean]
  ring

end Lax902677Proofs.Compact

end

/-! ## Reserve Exposure -/

section

/-! Adaptive placement of all trades while retaining the translation-law bounds. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact TradePlacement

variable {G J : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J]

def reserveSites (initial : J → Finset G) (shape : ℕ → J → Finset G) :
    ∀ n, (Fin n → G) → J → Finset G
  | 0, _, j => initial j
  | n + 1, history, j => reserveSites initial shape n (Fin.init history) j ∪
      translated (shape n j) (history (Fin.last n))

def legalReserveHistory (initial : J → Finset G) (shape : ℕ → J → Finset G) :
    ∀ n, (Fin n → G) → Prop
  | 0, _ => True
  | n + 1, history => legalReserveHistory initial shape n (Fin.init history) ∧
      ∀ j, Disjoint (translated (shape n j) (history (Fin.last n)))
        (reserveSites initial shape n (Fin.init history) j)

omit [Fintype G] [Fintype J] in
theorem reserveSites_card_le (initial : J → Finset G) (shape : ℕ → J → Finset G)
    (n : ℕ) (history : Fin n → G) (j : J) :
    (reserveSites initial shape n history j).card ≤ (initial j).card + ∑ i ∈ range n, (shape i j).card := by
  induction n with
  | zero => simp [reserveSites]
  | succ n ih =>
    change (reserveSites initial shape n (Fin.init history) j ∪ translated (shape n j) (history (Fin.last n))).card ≤ _
    refine (card_union_le _ _).trans ?_
    rw [card_translated, sum_range_succ, ← Nat.add_assoc]
    exact Nat.add_le_add_right (ih (Fin.init history)) _

/-- Every next shift is supported on legal choices. All of its nonnegative
expected costs are bounded by twice those under uniform translation. -/
theorem exists_reserve_history_law (initial : J → Finset G) (shape : ℕ → J → Finset G) (k : ℕ)
    (hBudget : ∀ n < k, 2 * (∑ j, (shape n j).card * ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤
      Fintype.card G) :
    ∃ next : ∀ n, (Fin n → G) → FiniteLaw G,
      (∀ n history f, (∀ z, 0 ≤ f z) → (next n history).expect f ≤ 2 * (FiniteLaw.uniform G).expect f) ∧
      ∀ n ≤ k, ∀ history, supportedHistory next n history → legalReserveHistory initial shape n history := by
  classical
  have hStep (n : ℕ) (hn : n < k) (history : Fin n → G) :
      2 * (∑ j, (shape n j).card * (reserveSites initial shape n history j).card) ≤ Fintype.card G :=
    (Nat.mul_le_mul_left 2 (sum_le_sum (fun j _ =>
      Nat.mul_le_mul_left _ (reserveSites_card_le initial shape n history j)))).trans (hBudget n hn)
  have hChoice (n : ℕ) (hn : n < k) (history : Fin n → G) :=
    exists_legal_shift_law (shape n) (reserveSites initial shape n history) (hStep n hn history)
  choose law hSupport hDom using hChoice
  let base := FiniteLaw.uniform G
  let next (n : ℕ) (history : Fin n → G) := if hn : n < k then law n hn history else base
  refine ⟨next, ?_, ?_⟩
  · intro n history f hf
    unfold next
    split_ifs with hn
    · exact hDom n hn history f hf
    · have hNonneg := base.expect_le (f := fun _ => 0) hf
      rw [FiniteLaw.expect_const] at hNonneg
      change base.expect f ≤ 2 * base.expect f
      linarith
  · intro n
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ih =>
      intro hn history hHistory
      obtain ⟨hPast, hLast⟩ := hHistory
      have hn' : n < k := by omega
      have hp : 0 < (law n hn' (Fin.init history)).weight (history (Fin.last n)) := by
        simpa only [next, dif_pos hn'] using hLast
      exact ⟨ih hn'.le (Fin.init history) hPast, hSupport n hn' (Fin.init history) _ hp⟩

omit [Fintype G] [Fintype J] in
theorem legalReserveHistory.card_sites (initial : J → Finset G) (shape : ℕ → J → Finset G)
    (n : ℕ) (history : Fin n → G) (hLegal : legalReserveHistory initial shape n history) (j : J) :
    (reserveSites initial shape n history j).card = (initial j).card + ∑ i ∈ range n, (shape i j).card := by
  induction n with
  | zero => simp [reserveSites]
  | succ n ih =>
    obtain ⟨hPast, hNew⟩ := hLegal
    change (reserveSites initial shape n (Fin.init history) j ∪ translated (shape n j) (history (Fin.last n))).card = _
    rw [card_union_of_disjoint (hNew j).symm, card_translated, ih _ hPast, sum_range_succ, Nat.add_assoc]

omit [Fintype G] [Fintype J] in
theorem translated_subset_reserveSites (initial : J → Finset G) (shape : ℕ → J → Finset G)
    {n : ℕ} (history : Fin n → G) (j : J) (i : Fin n) :
    translated (shape i.val j) (history i) ⊆ reserveSites initial shape n history j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases hi : i.val = n
    · have he : i = Fin.last n := Fin.ext hi
      subst i
      exact subset_union_right
    · let i₀ : Fin n := ⟨i.val, by omega⟩
      have hGet : Fin.init history i₀ = history i := rfl
      have hSub := ih (Fin.init history) i₀
      rw [hGet] at hSub
      exact hSub.trans subset_union_left

omit [Fintype G] [Fintype J] in
theorem initial_subset_reserveSites (initial : J → Finset G) (shape : ℕ → J → Finset G)
    {n : ℕ} (history : Fin n → G) (j : J) :
    initial j ⊆ reserveSites initial shape n history j := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact (ih (Fin.init history)).trans subset_union_left

omit [Fintype G] [Fintype J] in
theorem legalReserveHistory.disjoint_initial {initial : J → Finset G} {shape : ℕ → J → Finset G}
    {n : ℕ} {history : Fin n → G} (hLegal : legalReserveHistory initial shape n history)
    (j : J) (i : Fin n) : Disjoint (translated (shape i.val j) (history i)) (initial j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨hPast, hNew⟩ := hLegal
    by_cases hi : i.val = n
    · have he : i = Fin.last n := Fin.ext hi
      subst i
      exact (hNew j).mono_right (initial_subset_reserveSites _ _ _ _)
    · let i₀ : Fin n := ⟨i.val, by omega⟩
      exact ih hPast i₀

omit [Fintype G] [Fintype J] in
theorem legalReserveHistory.disjoint_translates {initial : J → Finset G} {shape : ℕ → J → Finset G}
    {n : ℕ} {history : Fin n → G} (hLegal : legalReserveHistory initial shape n history)
    (j : J) (i q : Fin n) (h : i < q) :
    Disjoint (translated (shape i.val j) (history i)) (translated (shape q.val j) (history q)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨hPast, hNew⟩ := hLegal
    have hi : i.val < n := by have := i.isLt; have := q.isLt; change i.val < q.val at h; omega
    let i₀ : Fin n := ⟨i.val, hi⟩
    by_cases hq : q.val = n
    · have he : q = Fin.last n := Fin.ext hq
      subst q
      exact (hNew j).symm.mono_left (translated_subset_reserveSites _ _ (Fin.init history) j i₀)
    · let q₀ : Fin n := ⟨q.val, by have := q.isLt; omega⟩
      exact ih hPast i₀ q₀ h

theorem uniform_reserve_budget (initial : J → Finset G) (shape : ℕ → J → Finset G)
    {k b s m : ℕ}
    (hInitial : ∀ j, (initial j).card ≤ b)
    (hIndividual : ∀ i < k, ∀ j, (shape i j).card ≤ s)
    (hTotal : ∀ j, ∑ i ∈ range k, (shape i j).card ≤ m)
    (hSpace : 2 * (Fintype.card J * (s * (b + m))) ≤ Fintype.card G) :
    ∀ n < k, 2 * (∑ j, (shape n j).card *
      ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤ Fintype.card G := by
  intro n hn
  refine (Nat.mul_le_mul_left 2 ?_).trans hSpace
  calc
    _ ≤ ∑ _j : J, s * (b + m) := by
      apply sum_le_sum
      intro j _
      have hp : ∑ i ∈ range n, (shape i j).card ≤ m :=
        (sum_le_sum_of_subset_of_nonneg (range_mono hn.le) (fun _ _ _ => Nat.zero_le _)).trans (hTotal j)
      exact Nat.mul_le_mul (hIndividual n hn j) (Nat.add_le_add (hInitial j) hp)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

theorem exists_legal_reserve_history (initial : J → Finset G) (shape : ℕ → J → Finset G) (k : ℕ)
    (hBudget : ∀ n < k, 2 * (∑ j, (shape n j).card * ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤
      Fintype.card G) :
    ∃ history : Fin k → G, legalReserveHistory initial shape k history := by
  classical
  obtain ⟨next, _, hLegal⟩ := exists_reserve_history_law initial shape k hBudget
  let joint := historyLaw next k
  have hExists : ∃ history, 0 < joint.weight history := by
    by_contra! hn
    have hZero (x : Fin k → G) : joint.weight x = 0 := le_antisymm (hn x) (joint.nonnegative x)
    have h := joint.total
    simp only [hZero, sum_const_zero, zero_ne_one] at h
  obtain ⟨history, hPos⟩ := hExists
  exact ⟨history, hLegal k le_rfl history (supportedHistory_of_weight_pos next k history hPos)⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Cycle Library -/

section

/-! Split each closed relation word into independently placeable matching cycles. -/

namespace Lax902677Proofs.Compact

open CycleTrades WalkCycles TradeWalk TradePlacement

variable {G I : Type*} [AddCommGroup G] [DecidableEq I]

omit [AddCommGroup G] in
theorem entryCount_tradeEntries_true (l : List (Edge I G)) (i : I) :
    entryCount (tradeEntries true l) i = (l.filterMap Edge.positiveType).count i := by
  have he : (tradeEntries true l).map PaletteEntry.type = l.filterMap Edge.positiveType := by
    rw [tradeEntries, if_pos rfl, List.map_filterMap]
    apply List.filterMap_congr
    intro e _
    cases e <;> rfl
  rw [entryCount, he]

omit [AddCommGroup G] in
theorem entryCount_tradeEntries_false (l : List (Edge I G)) (i : I) :
    entryCount (tradeEntries false l) i = (l.filterMap Edge.negativeType).count i := by
  have he : (tradeEntries false l).map PaletteEntry.type = l.filterMap Edge.negativeType := by
    rw [tradeEntries, if_neg Bool.false_ne_true, List.map_filterMap]
    apply List.filterMap_congr
    intro e _
    cases e <;> rfl
  rw [entryCount, he]

omit [DecidableEq I] in
theorem realisedWord_signed_types (a : I → G) (w : List (I × I)) (x : G) :
    ((realisedWord a w (.inl x)).filterMap Edge.positiveType = w.map Prod.fst) ∧
      ((realisedWord a w (.inl x)).filterMap Edge.negativeType = w.map Prod.snd) := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    obtain ⟨i, j⟩ := p
    have h := ih (x + a i - a j)
    refine ⟨?_, ?_⟩
    · simpa only [realisedWord, steps, arcs, List.flatMap_cons, List.cons_append, List.nil_append,
        List.filterMap_cons, Edge.positiveType, List.map_cons] using congrArg (i :: ·) h.1
    · simpa only [realisedWord, steps, arcs, List.flatMap_cons, List.cons_append, List.nil_append,
        List.filterMap_cons, Edge.negativeType, List.map_cons] using congrArg (j :: ·) h.2

private theorem signed_cycle_counts (cycles : List (List (Edge I G))) (i : I) :
    (cycles.map fun c => (entryCount (tradeEntries true c) i : ℤ) - entryCount (tradeEntries false c) i).sum =
      ((cycles.flatten.filterMap Edge.positiveType).count i : ℤ) -
        (cycles.flatten.filterMap Edge.negativeType).count i := by
  induction cycles with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons, entryCount_tradeEntries_true, entryCount_tradeEntries_false,
      List.flatten_cons, List.filterMap_append, List.count_append, Int.natCast_add] at ih ⊢
    rw [ih]
    ring

theorem closed_palette_word_cycles (a : I → G) (word : List (I × I)) (x : G) (hClosed : shiftSum a word = 0) :
    ∃ cycles : List (List (Edge I G)),
      cycles.flatten.Perm (realisedWord a word (.inl x)) ∧
      (∀ c ∈ cycles, c ≠ [] ∧ (c.map Edge.source).Nodup ∧
        (∃ root, Traces Edge.source Edge.target c root root) ∧ MatchingTrade c ∧
        ∀ e ∈ c, e.valid a) ∧
      ∀ i, (cycles.map fun c => (entryCount (tradeEntries true c) i : ℤ) -
        entryCount (tradeEntries false c) i).sum = TradeWalk.change word i := by
  have hWalk : LegalPath a x (steps a x word) x := by
    simpa only [hClosed, add_zero] using stepsLegal a x word
  obtain ⟨cycles, hPerm, hCycle⟩ := tradesOfLegalClosedWalk hWalk
  change cycles.flatten.Perm (realisedWord a word (.inl x)) at hPerm
  refine ⟨cycles, hPerm, hCycle, fun i => ?_⟩
  rw [signed_cycle_counts, (hPerm.filterMap _).count_eq, (hPerm.filterMap _).count_eq,
    (realisedWord_signed_types a word x).1, (realisedWord_signed_types a word x).2]
  rfl

theorem translated_cycle_keeps_type_counts (z : G) (shift : I → G) (cycle : List (Edge I G)) (i : I)
    (root : Sum G G) (hTrace : Traces Edge.source Edge.target cycle root root)
    (hNodup : (cycle.map Edge.source).Nodup) (hValid : ∀ e ∈ cycle, e.valid shift) :
    let placed := cycle.map (edgeTranslation z)
    MatchingTrade placed ∧ (∀ e ∈ placed, e.valid shift) ∧
      entryCount (tradeEntries true placed) i = entryCount (tradeEntries true cycle) i ∧
      entryCount (tradeEntries false placed) i = entryCount (tradeEntries false cycle) i := by
  obtain ⟨hTrade, hRules, hPos, hNeg⟩ := translated_cycle_trade z shift cycle root hTrace hNodup hValid
  refine ⟨hTrade, hRules, ?_, ?_⟩
  · simp only [entryCount_tradeEntries_true, hPos]
  · simp only [entryCount_tradeEntries_false, hNeg]

end Lax902677Proofs.Compact

end

/-! ## Palette Placed Cycles -/

section

/-! Assemble all translated cycle matchings while preserving disjoint site inventories. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles TradePlacement

variable {I G : Type*} [AddCommGroup G] [DecidableEq G]

def paletteEntrySite (column : Bool) (entry : PaletteEntry I G) : G :=
  if column then entry.colour else entry.row

def cycleReserveShape (cycle : List (Edge I G)) (column : Bool) : Finset G :=
  ((tradeEntries false cycle).map (paletteEntrySite column)).toFinset

theorem cycleReserveShape_translate (cycle : List (Edge I G)) (column : Bool) (z : G) :
    cycleReserveShape (cycle.map (edgeTranslation z)) column = translated (cycleReserveShape cycle column) z := by
  let move (p : PaletteEntry I G) : PaletteEntry I G := ⟨p.type, p.row + z, p.colour + z⟩
  have hEntries : tradeEntries false (cycle.map (edgeTranslation z)) = (tradeEntries false cycle).map move := by
    induction cycle with
    | nil => rfl
    | cons e es ih =>
      cases e <;>
        simp only [List.map_cons, tradeEntries, Bool.false_eq_true, ite_false, List.filterMap_cons,
          edgeTranslation, negativeEntry, move] at ih ⊢ <;> rw [ih]
  have hList : (tradeEntries false (cycle.map (edgeTranslation z))).map (paletteEntrySite column) =
      ((tradeEntries false cycle).map (paletteEntrySite column)).map (fun x => x + z) := by
    rw [hEntries, List.map_map, List.map_map]
    congr 1
    funext p
    cases column <;> rfl
  rw [cycleReserveShape, hList]
  ext x
  simp only [translated, cycleReserveShape, List.mem_toFinset, List.mem_map, mem_image]

theorem placed_cycle_inventory_nodup {N : ℕ} (cycles : Fin N → List (Edge I G))
    (initial : Bool → Finset G) (column : Bool) (shape : ℕ → Bool → Finset G)
    (hShape : ∀ i, shape i.val = cycleReserveShape (cycles i))
    (history : Fin N → G) (hLegal : legalReserveHistory initial shape N history)
    (shift : I → G)
    (hCycle : ∀ i, ((cycles i).map Edge.source).Nodup)
    (hTrace : ∀ i, ∃ root, Traces Edge.source Edge.target (cycles i) root root)
    (hValid : ∀ i e, e ∈ cycles i → e.valid shift) :
    let placed (i : Fin N) := (cycles i).map (edgeTranslation (history i))
    let entries := (List.finRange N).flatMap (fun i => tradeEntries false (placed i))
    (entries.map (paletteEntrySite column)).Nodup ∧
      Disjoint (entries.map (paletteEntrySite column)).toFinset (initial column) := by
  intro placed entries
  let sites (i : Fin N) := (tradeEntries false (placed i)).map (paletteEntrySite column)
  have hSites (i : Fin N) : (sites i).toFinset = translated (shape i.val column) (history i) := by
    rw [hShape i]
    exact cycleReserveShape_translate (cycles i) column (history i)
  have hTrade (i : Fin N) : MatchingTrade (placed i) := by
    obtain ⟨root, h⟩ := hTrace i
    exact (translated_cycle_trade (history i) shift (cycles i) root h (hCycle i) (hValid i)).1
  have hList : entries.map (paletteEntrySite column) = (List.finRange N).flatMap sites := by
    simp only [entries, List.map_flatMap, sites]
  rw [hList]
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      have h := hTrade i
      cases column
      · change ((tradeEntries false (placed i)).map PaletteEntry.row).Nodup
        simpa only [rows_tradeEntries, Bool.false_eq_true, ite_false] using h.negativeRows_nodup
      · change ((tradeEntries false (placed i)).map PaletteEntry.colour).Nodup
        simpa only [colours_tradeEntries, Bool.false_eq_true, ite_false] using h.negativeColumns_nodup
    · exact (List.nodup_finRange N).imp (fun {i q} hne => by
        change (sites i).Disjoint (sites q)
        rw [← List.disjoint_toFinset_iff_disjoint, hSites i, hSites q]
        rcases lt_or_gt_of_ne hne with h | h
        · exact hLegal.disjoint_translates column i q h
        · exact (hLegal.disjoint_translates column q i h).symm)
  · rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, _, hMem⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    have he : x ∈ translated (shape i.val column) (history i) := hSites i ▸ List.mem_toFinset.mpr hMem
    exact Finset.disjoint_left.mp (hLegal.disjoint_initial column i) he

end Lax902677Proofs.Compact

end

/-! ## Palette Runs -/

section

/-! A trade word built from repeated pairs has a bounded segment cover. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades TradeWalk

variable {G I : Type*} [AddCommGroup G] [DecidableEq G]

def paletteRunWord (runs : List ((I × I) × ℕ)) : List (I × I) :=
  runs.flatMap (fun run => repeatWord [run.1] run.2)

def traversalColumn (e : Edge I G) : G :=
  match e with
  | .positive _ _ y | .negative _ _ y => y

private theorem zeroSegment (r : ℕ) (x : G) : shiftSegment r x 0 = {x} := by
  ext y
  simp only [shiftSegment, mem_image, nsmul_zero, add_zero, mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, mem_range.mpr (Nat.zero_lt_succ _), h.symm⟩⟩

private theorem one_run_segments (shift : I → G) (x : G) (a b : I) {k r : ℕ} (hk : k ≤ r)
    (good : G → Prop) (hGood : 1 < k → good (shift a - shift b)) :
    ∃ rows cols : List (G × G), rows.length ≤ 2 ∧ cols.length ≤ 2 ∧
      (∀ p ∈ rows ++ cols, p.2 = 0 ∨ good p.2) ∧
      ∀ e ∈ realisedWord shift (repeatWord [(a, b)] k) (.inl x),
        (∃ p ∈ rows, traversalRow e ∈ shiftSegment r p.1 p.2) ∧
        (∃ p ∈ cols, traversalColumn e ∈ shiftSegment r p.1 p.2) := by
  let d := shift a - shift b
  by_cases h : 1 < k
  · refine ⟨[(x, d)], [(x + shift a, d)], by simp, by simp, ?_, fun e he => ?_⟩
    · simp [d, hGood h]
    · have hRegion := repeatedPair_regions shift x a b hk e he
      have ht : traversalRow e ∈ shiftSegment r x d ∧ traversalColumn e ∈ shiftSegment r (x + shift a) d := by
        cases e <;> exact hRegion
      exact ⟨⟨_, List.mem_singleton.mpr rfl, ht.1⟩, ⟨_, List.mem_singleton.mpr rfl, ht.2⟩⟩
  · refine ⟨[(x, 0), (x + shift a - shift b, 0)], [(x + shift a, 0)], by simp, by simp,
      by simp, fun e he => ?_⟩
    have hK : k = 0 ∨ k = 1 := by omega
    rcases hK with rfl | rfl
    · simp [repeatWord, realisedWord, steps] at he
    · simp only [repeatWord, List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil,
        realisedWord, steps, arcs, List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [traversalRow, traversalColumn, zeroSegment]

theorem paletteRunWord_segments (shift : I → G) (runs : List ((I × I) × ℕ)) (x : G) (r : ℕ)
    (good : G → Prop)
    (hBound : ∀ run ∈ runs, run.2 ≤ r)
    (hGood : ∀ run ∈ runs, 1 < run.2 → good (shift run.1.1 - shift run.1.2)) :
    ∃ rows cols : List (G × G), rows.length ≤ 2 * runs.length ∧ cols.length ≤ 2 * runs.length ∧
      (∀ p ∈ rows ++ cols, p.2 = 0 ∨ good p.2) ∧
      ∀ e ∈ realisedWord shift (paletteRunWord runs) (.inl x),
        (∃ p ∈ rows, traversalRow e ∈ shiftSegment r p.1 p.2) ∧
        (∃ p ∈ cols, traversalColumn e ∈ shiftSegment r p.1 p.2) := by
  induction runs generalizing x with
  | nil =>
    exact ⟨[], [], le_rfl, le_rfl, by simp, by simp [paletteRunWord, realisedWord, steps]⟩
  | cons run rest ih =>
    obtain ⟨⟨a, b⟩, k⟩ := run
    let head := repeatWord [(a, b)] k
    obtain ⟨rows, cols, hRows, hCols, hSteps, hSites⟩ := one_run_segments shift x a b
      (hBound _ (List.mem_cons_self ..)) good (hGood _ (List.mem_cons_self ..))
    obtain ⟨rows', cols', hRows', hCols', hSteps', hSites'⟩ := ih (x + shiftSum shift head)
      (fun j hj => hBound j (List.mem_cons_of_mem _ hj)) (fun j hj => hGood j (List.mem_cons_of_mem _ hj))
    refine ⟨rows ++ rows', cols ++ cols', by simp only [List.length_append, List.length_cons]; omega,
      by simp only [List.length_append, List.length_cons]; omega, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with (hp | hp) | (hp | hp)
      · exact hSteps p (List.mem_append_left _ hp)
      · exact hSteps' p (List.mem_append_left _ hp)
      · exact hSteps p (List.mem_append_right _ hp)
      · exact hSteps' p (List.mem_append_right _ hp)
    · intro e he
      change e ∈ realisedWord shift (head ++ paletteRunWord rest) (.inl x) at he
      rw [realisedWord_append] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩ := hSites e he
        exact ⟨⟨a, List.mem_append_left _ ha, hA⟩, ⟨b, List.mem_append_left _ hb, hB⟩⟩
      · obtain ⟨⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩ := hSites' e he
        exact ⟨⟨a, List.mem_append_right _ ha, hA⟩, ⟨b, List.mem_append_right _ hb, hB⟩⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Digit Runs -/

section

/-! Each digit expansion has two runs per digit, in either sign. -/

namespace Lax902677Proofs.Compact

open TradeWalk

variable {I G : Type*} [AddCommGroup G]

def paletteDigitRuns (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) : List ((I × I) × ℕ) :=
  (List.finRange D).flatMap fun j =>
    let k := DigitTrades.digit r z j.val
    [(((group j).y, (group j).x), k), (((group j).w, (group j).z), k)]

theorem paletteDigitRuns_length (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    (paletteDigitRuns shift unit r D z group).length = 2 * D := by
  simp [paletteDigitRuns, List.length_flatMap, List.map_const', Nat.mul_comm]

theorem paletteDigitRuns_word_eq (shift : I → G) (unit : G) (r D z : ℕ)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) :
    paletteRunWord (paletteDigitRuns shift unit r D z group) = batchedDigitWord shift unit r D z group := by
  simp only [paletteRunWord, paletteDigitRuns, batchedDigitWord, List.flatMap_assoc]
  congr 1
  funext j
  simp [DigitPathGroup.batchedWord]

theorem paletteDigitRuns_good (shift : I → G) (unit : G) {r D z : ℕ} (hr : 0 < r)
    (group : ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • unit)) (good : G → Prop)
    (hGood : ∀ j, good (shift (group j).y - shift (group j).x) ∧ good (shift (group j).w - shift (group j).z)) :
    ∀ run ∈ paletteDigitRuns shift unit r D z group, run.2 ≤ r ∧ good (shift run.1.1 - shift run.1.2) := by
  intro run h
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  obtain rfl | rfl := hj
  · exact ⟨(Nat.mod_lt _ hr).le, (hGood j).1⟩
  · exact ⟨(Nat.mod_lt _ hr).le, (hGood j).2⟩

def negateRuns (runs : List ((I × I) × ℕ)) : List ((I × I) × ℕ) :=
  runs.map (fun q => (q.1.swap, q.2))

theorem paletteRunWord_append (a b : List ((I × I) × ℕ)) :
    paletteRunWord (a ++ b) = paletteRunWord a ++ paletteRunWord b := List.flatMap_append

theorem paletteRunWord_negate (runs : List ((I × I) × ℕ)) :
    paletteRunWord (negateRuns runs) = negateWord (paletteRunWord runs) := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    have hRepeat (k : ℕ) : negateWord (repeatWord [a.1] k) = repeatWord [a.1.swap] k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [repeatWord, List.replicate_succ, List.flatten_cons] at ih ⊢
        simp only [negateWord, List.map_append, List.map_cons, List.map_nil] at ih ⊢
        rw [ih]
    have he : paletteRunWord (negateRuns (a :: rest)) =
        repeatWord [a.1.swap] a.2 ++ paletteRunWord (negateRuns rest) := rfl
    rw [he, ih, ← hRepeat]
    exact (List.map_append ..).symm

theorem negateRuns_good (shift : I → G) (runs : List ((I × I) × ℕ)) (r : ℕ) (good : G → Prop)
    (hNeg : ∀ d, good d → good (-d))
    (hRuns : ∀ run ∈ runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2))) :
    ∀ run ∈ negateRuns runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2)) := by
  intro run h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  refine ⟨(hRuns a ha).1, fun hCount => ?_⟩
  rw [show shift a.1.swap.1 - shift a.1.swap.2 = -(shift a.1.1 - shift a.1.2) by
    simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]]
  exact hNeg _ ((hRuns a ha).2 hCount)

end Lax902677Proofs.Compact

end

/-! ## Palette Relation Runs -/

section

/-! A uniform bound on the number of short straight runs in a catalogue word. -/

namespace Lax902677Proofs.Compact

open TradeWalk CubeTransfers

variable {I : Type*} [DecidableEq I] {n r D dim : ℕ} [NeZero n]

private def PaletteRunsValid (shift : I → ZMod n) (r : ℕ) (good : ZMod n → Prop)
    (runs : List ((I × I) × ℕ)) : Prop :=
  ∀ run ∈ runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2))

private theorem PaletteRunsValid.append {shift : I → ZMod n} {good : ZMod n → Prop}
    {a b : List ((I × I) × ℕ)} (ha : PaletteRunsValid shift r good a)
    (hb : PaletteRunsValid shift r good b) : PaletteRunsValid shift r good (a ++ b) := by
  intro run h
  rcases List.mem_append.mp h with h | h
  · exact ha run h
  · exact hb run h

private def groupRuns {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) (k : ℕ) : List ((I × I) × ℕ) :=
  [((group.y, group.x), k), ((group.w, group.z), k)]

private theorem groupRuns_valid {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) {k : ℕ} (hk : k ≤ r)
    (good : ZMod n → Prop)
    (hg : good (shift group.y - shift group.x) ∧ good (shift group.w - shift group.z)) :
    PaletteRunsValid shift r good (groupRuns group k) := by
  intro u hu
  simp only [groupRuns, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨hk, fun _ => hg.1⟩
  · exact ⟨hk, fun _ => hg.2⟩

private theorem groupRuns_word {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) (k : ℕ) :
    paletteRunWord (groupRuns group k) = group.batchedWord k := by
  simp [paletteRunWord, groupRuns, DigitPathGroup.batchedWord]

private theorem groupRuns_one {shift : I → ZMod n} {d : ZMod n}
    (group : DigitPathGroup shift d) :
    paletteRunWord (groupRuns group 1) = group.word := by
  simp [paletteRunWord, groupRuns, repeatWord, DigitPathGroup.word]

theorem signedPaletteRelationWord_runs (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (good : ZMod n → Prop) (hNeg : ∀ d, good d → good (-d))
    (hGroups : ∀ x j, good (shift (group x j).y - shift (group x j).x) ∧
      good (shift (group x j).w - shift (group x j).z))
    (row : PaletteRelationRow dim D) (sign : Bool) :
    ∃ runs : List ((I × I) × ℕ), runs.length ≤ 4 * D + 4 ∧
      paletteRunWord runs = signedPaletteRelationWord shift input representative group row sign ∧
      ∀ run ∈ runs, run.2 ≤ r ∧ (1 < run.2 → good (shift run.1.1 - shift run.1.2)) := by
  have hDigits (x : Cube dim) (z : ℕ) :
      PaletteRunsValid shift r good (paletteDigitRuns shift 1 r D z (group x)) :=
    fun run h => let b := paletteDigitRuns_good shift 1 hr (group x) good (hGroups x) run h
      ⟨b.1, fun _ => b.2⟩
  have hUnit (x y : Cube dim) (a b : I) :
      ∃ runs, runs.length ≤ 4 * D + 4 ∧
        paletteRunWord runs = paletteUnitTrade shift r D (group x) (group y) a b ∧
        PaletteRunsValid shift r good runs := by
    let first := paletteDigitRuns shift 1 r D (shift a).val (group x)
    let last := paletteDigitRuns shift 1 r D (shift b).val (group y)
    let single : List ((I × I) × ℕ) := [((a, b), 1)]
    have hSingle : PaletteRunsValid shift r good single := by
      intro run h
      have e : run = ((a, b), 1) := List.mem_singleton.mp h
      subst run
      exact ⟨hr, fun h => (Nat.lt_irrefl 1 h).elim⟩
    refine ⟨single ++ (negateRuns first ++ last), ?_, ?_,
      hSingle.append (PaletteRunsValid.append (negateRuns_good shift first r good hNeg
        (hDigits x (shift a).val)) (hDigits y (shift b).val))⟩
    · simp only [List.length_append, single, List.length_cons, List.length_nil, negateRuns, List.length_map,
        first, last, paletteDigitRuns_length]
      omega
    · rw [paletteRunWord_append, paletteRunWord_append, paletteRunWord_negate]
      simp only [first, last, paletteDigitRuns_word_eq, paletteUnitTrade, residueTradeWord]
      simp [single, paletteRunWord, repeatWord]
  have hRow (row : PaletteRelationRow dim D) :
      ∃ runs, runs.length ≤ 4 * D + 4 ∧
        paletteRunWord runs = paletteRelationWord shift input representative group row ∧
        PaletteRunsValid shift r good runs := by
    rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
    · exact hUnit x x _ _
    · refine ⟨paletteDigitRuns shift 1 r D n (group x), ?_, paletteDigitRuns_word_eq .., hDigits x n⟩
      rw [paletteDigitRuns_length]
      omega
    · by_cases hj : j.val + 1 < D
      · let first := groupRuns (group x j) r
        let last := groupRuns (group x ⟨j.val + 1, hj⟩) 1
        refine ⟨first ++ negateRuns last, ?_, ?_, ?_⟩
        · simp [first, last, groupRuns, negateRuns]
        · rw [paletteRunWord_append, paletteRunWord_negate]
          dsimp only [first, last]
          rw [groupRuns_one, groupRuns_word, paletteRelationWord, dif_pos hj]
        · exact (groupRuns_valid _ le_rfl good (hGroups x j)).append
            (negateRuns_good shift last r good hNeg (groupRuns_valid _ hr good (hGroups x _)))
      · exact ⟨[], by simp, by simp [paletteRunWord, paletteRelationWord, hj], by simp [PaletteRunsValid]⟩
    · exact hUnit e.val.2 e.val.1 _ _
    · let first := groupRuns (group e.val.2 j) 1
      let last := groupRuns (group e.val.1 j) 1
      refine ⟨first ++ negateRuns last, ?_, ?_, ?_⟩
      · simp [first, last, groupRuns, negateRuns]
      · rw [paletteRunWord_append, paletteRunWord_negate]
        simp only [first, last, groupRuns_one, paletteRelationWord]
      · exact (groupRuns_valid _ hr good (hGroups _ j)).append
          (negateRuns_good shift last r good hNeg (groupRuns_valid _ hr good (hGroups _ j)))
  obtain ⟨runs, hLength, hWord, hGood⟩ := hRow row
  cases sign
  · refine ⟨negateRuns runs, ?_, ?_, negateRuns_good shift runs r good hNeg hGood⟩
    · simpa only [negateRuns, List.length_map] using hLength
    · rw [paletteRunWord_negate, hWord]
      rfl
  · exact ⟨runs, hLength, hWord, hGood⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Cycle Shapes -/

section

/-! Simple cycles inherit the geometric cover of their source words. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades TradeWalk CubeTransfers

variable {I : Type*} [DecidableEq I] {n r D dim : ℕ} [NeZero n]

theorem mem_cycleReserveShape_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (cycle : List (Edge I G)) (column : Bool) (s : G) :
    s ∈ cycleReserveShape cycle column ↔
      ∃ e ∈ cycle, ∃ p, negativeEntry e = some p ∧ paletteEntrySite column p = s := by
  simp only [cycleReserveShape, List.mem_toFinset, List.mem_map, tradeEntries,
    Bool.false_eq_true, ite_false, List.mem_filterMap]
  constructor
  · rintro ⟨p, ⟨e, he, hp⟩, hs⟩
    exact ⟨e, he, p, hp, hs⟩
  · rintro ⟨e, he, p, hp, hs⟩
    exact ⟨p, ⟨e, he, hp⟩, hs⟩

private theorem reserveSite_traversal {G : Type*} [AddCommGroup G]
    (e : Edge I G) (p : PaletteEntry I G) (column : Bool) (h : negativeEntry e = some p) :
    paletteEntrySite column p = if column then traversalColumn e else traversalRow e := by
  cases e
  · simp [negativeEntry] at h
  · cases h
    cases column <;> rfl

theorem cycleReserveShape_segments (shift : I → ZMod n) (hr : 0 < r)
    (input representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (good : ZMod n → Prop) (hNeg : ∀ d, good d → good (-d))
    (hGroups : ∀ x j, good (shift (group x j).y - shift (group x j).x) ∧
      good (shift (group x j).w - shift (group x j).z))
    (row : PaletteRelationRow dim D) (sign column : Bool) (cycle : List (Edge I (ZMod n)))
    (hSub : ∀ e ∈ cycle, e ∈ realisedWord shift
      (signedPaletteRelationWord shift input representative group row sign) (.inl 0)) :
    ∃ cover : List (ZMod n × ZMod n), cover.length ≤ 8 * D + 8 ∧
      (∀ p ∈ cover, p.2 = 0 ∨ good p.2) ∧
      ∀ s ∈ cycleReserveShape cycle column, ∃ p ∈ cover, s ∈ shiftSegment r p.1 p.2 := by
  obtain ⟨runs, hLen, hWord, hRuns⟩ :=
    signedPaletteRelationWord_runs shift hr input representative group good hNeg hGroups row sign
  obtain ⟨rows, cols, hRows, hCols, hGood, hCover⟩ :=
    paletteRunWord_segments shift runs 0 r good (fun u h => (hRuns u h).1) (fun u h => (hRuns u h).2)
  have hEdge (s : ZMod n) (hs : s ∈ cycleReserveShape cycle column) :
      ∃ e ∈ realisedWord shift (paletteRunWord runs) (.inl 0),
        s = if column then traversalColumn e else traversalRow e := by
    obtain ⟨e, he, p, hp, rfl⟩ := (mem_cycleReserveShape_iff cycle column s).mp hs
    refine ⟨e, ?_, reserveSite_traversal e p column hp⟩
    rw [hWord]
    exact hSub e he
  cases column
  · refine ⟨rows, by omega, fun p hp => hGood p (List.mem_append_left _ hp), ?_⟩
    intro s hs
    obtain ⟨e, he, rfl⟩ := hEdge s hs
    exact (hCover e he).1
  · refine ⟨cols, by omega, fun p hp => hGood p (List.mem_append_right _ hp), ?_⟩
    intro s hs
    obtain ⟨e, he, rfl⟩ := hEdge s hs
    exact (hCover e he).2

end Lax902677Proofs.Compact

end
