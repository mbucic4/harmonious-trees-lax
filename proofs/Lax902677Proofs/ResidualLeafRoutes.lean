import Lax902677Proofs.ArrowAssignment
import Lax902677Proofs.LeafMatching
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic

/-! ## Integer Routes -/

section

/-! Separate an integer route into zero-sum cycles and a path with distinct prefix sums. -/

namespace Lax902677Proofs.IntegerRoutes

def HasNoZeroSubmultiset (s : Multiset ℤ) : Prop :=
  ∀ t ≤ s, t ≠ 0 → t.sum ≠ 0

def IsMinimalZeroSum (s : Multiset ℤ) : Prop :=
  s ≠ 0 ∧ s.sum = 0 ∧ ∀ t < s, t ≠ 0 → t.sum ≠ 0

/-- Within any nonempty zero-sum multiset there is one of minimum cardinality. -/
theorem exists_minimal_zero_sum {s : Multiset ℤ} (hne : s ≠ 0) (hsum : s.sum = 0) :
    ∃ t ≤ s, IsMinimalZeroSum t := by
  classical
  have h : ∃ n : ℕ, ∃ t ≤ s, t ≠ 0 ∧ t.sum = 0 ∧ t.card = n := ⟨s.card, s, le_rfl, hne, hsum, rfl⟩
  obtain ⟨t, ht, htn, hts, hc⟩ := Nat.find_spec h
  refine ⟨t, ht, htn, hts, fun u hu hun hus => ?_⟩
  have hm := Nat.find_min' h (show ∃ v ≤ s, v ≠ 0 ∧ v.sum = 0 ∧ v.card = u.card from
    ⟨u, hu.le.trans ht, hun, hus, rfl⟩)
  have hn := Multiset.card_lt_card hu
  omega

/-- Split off minimal zero-sum submultisets until the remainder has no nonempty zero sum. -/
theorem factor_into_cycles (s : Multiset ℤ) :
    ∃ cycles : List (Multiset ℤ), ∃ rest : Multiset ℤ,
      cycles.sum + rest = s ∧ (∀ c ∈ cycles, IsMinimalZeroSum c) ∧ HasNoZeroSubmultiset rest := by
  classical
  have go (n : ℕ) : ∀ s : Multiset ℤ, s.card = n →
      ∃ cycles : List (Multiset ℤ), ∃ rest : Multiset ℤ,
        cycles.sum + rest = s ∧ (∀ c ∈ cycles, IsMinimalZeroSum c) ∧ HasNoZeroSubmultiset rest := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hn
      by_cases h : HasNoZeroSubmultiset s
      · exact ⟨[], s, by simp, fun c hc => (List.not_mem_nil hc).elim, h⟩
      · simp only [HasNoZeroSubmultiset, not_forall, not_not] at h
        obtain ⟨t, ht, hne, hsum⟩ := h
        obtain ⟨c, hct, hc⟩ := exists_minimal_zero_sum hne hsum
        obtain ⟨u, hu⟩ := exists_add_of_le (hct.trans ht)
        have hCard : u.card < n := by
          have hPos := Multiset.card_pos.mpr hc.1
          rw [hu, Multiset.card_add] at hn
          omega
        obtain ⟨cycles, rest, hPart, hCycles, hRest⟩ := ih u.card hCard u rfl
        refine ⟨c :: cycles, rest, ?_, ?_, hRest⟩
        · rw [List.sum_cons, add_assoc, hPart, hu]
        · intro x hx
          exact (List.mem_cons.mp hx).elim (fun he => he ▸ hc) (hCycles x)
  exact go s.card s rfl

theorem cycle_factor_preserves_sum (cycles : List (Multiset ℤ)) (rest s : Multiset ℤ)
    (hPart : cycles.sum + rest = s) (hCycles : ∀ c ∈ cycles, IsMinimalZeroSum c) : rest.sum = s.sum := by
  have hZero : cycles.sum.sum = 0 := by
    clear hPart
    induction cycles with
    | nil => rfl
    | cons c cs ih =>
      rw [List.sum_cons, Multiset.sum_add, (hCycles c List.mem_cons_self).2.1,
        ih (fun d hd => hCycles d (List.mem_cons_of_mem _ hd)), add_zero]
  rw [← hPart, Multiset.sum_add, hZero, zero_add]

def prefixSum (xs : List ℤ) (i : ℕ) : ℤ := (xs.take i).sum

theorem prefix_difference (xs : List ℤ) {i j : ℕ} (hij : i ≤ j) :
    prefixSum xs j - prefixSum xs i = ((xs.drop i).take (j - i)).sum := by
  have h := List.take_append_drop i (xs.take j)
  rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h
  unfold prefixSum
  rw [← h, List.sum_append]
  abel

private theorem prefix_slice_nonempty (xs : List ℤ) {i j : ℕ} (hij : i < j) (hj : j ≤ xs.length) :
    (((xs.drop i).take (j - i) : List ℤ) : Multiset ℤ) ≠ 0 := by
  intro h
  have hc := congrArg Multiset.card h
  simp [List.length_take, List.length_drop, Nat.min_eq_left (Nat.sub_le_sub_right hj _),
    Nat.sub_ne_zero_of_lt hij] at hc

private theorem prefix_slice_le (xs : List ℤ) (i j : ℕ) :
    (((xs.drop i).take (j - i) : List ℤ) : Multiset ℤ) ≤ (xs : Multiset ℤ) :=
  Multiset.coe_le.mpr ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subperm

/-- With no zero-sum submultiset, even the final prefix differs from all earlier prefixes. -/
theorem prefix_injective_of_no_zero_sum (xs : List ℤ) (hZero : HasNoZeroSubmultiset (xs : Multiset ℤ)) :
    Set.InjOn (prefixSum xs) (Set.Iic xs.length) := by
  intro i hi j hj hEq
  have step (a b : ℕ) (hab : a < b) (hb : b ≤ xs.length) (he : prefixSum xs a = prefixSum xs b) : False := by
    have hne := prefix_slice_nonempty xs hab hb
    apply hZero _ (prefix_slice_le xs a b) hne
    have h := prefix_difference xs hab.le
    rwa [he, sub_self, eq_comm] at h
  rcases lt_trichotomy i j with h | rfl | h
  · exact (step i j h hj hEq).elim
  · rfl
  · exact (step j i h hi hEq.symm).elim

/-- A minimal zero sum gives a cycle with no repeated vertex before it returns to the start. -/
theorem prefix_injective_of_minimal_zero_sum (xs : List ℤ) (hZero : IsMinimalZeroSum (xs : Multiset ℤ)) :
    Set.InjOn (prefixSum xs) (Set.Iio xs.length) := by
  intro i hi j hj hEq
  have step (a b : ℕ) (hab : a < b) (hb : b < xs.length) (he : prefixSum xs a = prefixSum xs b) : False := by
    have hne := prefix_slice_nonempty xs hab hb.le
    have hsLt : (((xs.drop a).take (b - a) : List ℤ) : Multiset ℤ) < (xs : Multiset ℤ) := by
      refine lt_of_le_of_ne (prefix_slice_le xs a b) (fun h => ?_)
      have hc := congrArg Multiset.card h
      simp only [Multiset.coe_card, List.length_take] at hc
      have hm := Nat.min_le_left (b - a) (xs.drop a).length
      omega
    apply hZero.2.2 _ hsLt hne
    have h := prefix_difference xs hab.le
    rwa [he, sub_self, eq_comm] at h
  rcases lt_trichotomy i j with h | rfl | h
  · exact (step i j h hj hEq).elim
  · rfl
  · exact (step j i h hi hEq.symm).elim

private theorem list_sum_nonpos {xs : List ℤ} (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_nonpos (h _ List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- If the positive shifts precede the nonpositive ones and are each larger than the boundary,
every nonempty prefix is larger than the boundary whenever the total is. -/
theorem prefix_gt_of_positives_first (pos neg : List ℤ) (A : ℤ) (hA : 0 ≤ A)
    (hPos : ∀ x ∈ pos, A < x) (hNeg : ∀ x ∈ neg, x ≤ 0) (hTotal : A < (pos ++ neg).sum)
    {i : ℕ} (hi : 0 < i) : A < prefixSum (pos ++ neg) i := by
  by_cases hSmall : i ≤ pos.length
  · rw [prefixSum, List.take_append_of_le_length hSmall]
    have hNonempty : pos.take i ≠ [] := by
      intro h
      have hh := congrArg List.length h
      simp [List.length_take, Nat.min_eq_left hSmall, Nat.ne_of_gt hi] at hh
    obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hNonempty
    have hx : A < x := hPos x (List.mem_of_mem_take (hxs.symm ▸ List.mem_cons_self))
    have hTail : 0 ≤ xs.sum := List.sum_nonneg (fun y hy => hA.trans <| le_of_lt <|
      hPos y (List.mem_of_mem_take (hxs.symm ▸ List.mem_cons_of_mem _ hy)))
    rw [hxs, List.sum_cons]
    exact hx.trans_le (le_add_of_nonneg_right hTail)
  · have hDrop : ((pos ++ neg).drop i).sum ≤ 0 := by
      apply list_sum_nonpos
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_ge hSmall), List.nil_append]
      exact fun x hx => hNeg x (List.mem_of_mem_drop hx)
    have hSplit := congrArg List.sum (List.take_append_drop i (pos ++ neg))
    rw [List.sum_append] at hSplit
    unfold prefixSum
    omega

theorem prefixSum_succ (xs : List ℤ) (i : Fin xs.length) :
    prefixSum xs (i.val + 1) = prefixSum xs i.val + xs[i.val] := by
  rw [prefixSum, List.take_succ_eq_append_getElem i.isLt, List.sum_append, List.sum_singleton]
  rfl

/-- Row of the arrow that uses the shift at position `i`. The route ends at `endpoint`. -/
def row (endpoint : ℤ) (xs : List ℤ) (i : Fin xs.length) : ℤ := endpoint - prefixSum xs (i.val + 1)

/-- Column of the arrow that uses the shift at position `i`. -/
def column (endpoint : ℤ) (xs : List ℤ) (i : Fin xs.length) : ℤ := endpoint - prefixSum xs i.val

theorem row_add_shift (endpoint : ℤ) (xs : List ℤ) (i : Fin xs.length) :
    row endpoint xs i + xs[i.val] = column endpoint xs i := by
  unfold row column
  rw [prefixSum_succ]
  abel

/-- The rows and columns agree after accounting for the route's two endpoints. -/
theorem path_endpoints (endpoint : ℤ) (xs : List ℤ) :
    ((endpoint - xs.sum) :: List.ofFn (column endpoint xs)).Perm (endpoint :: List.ofFn (row endpoint xs)) := by
  let steps (i : Fin (xs.length + 1)) := endpoint - prefixSum xs i.val
  have h₀ : List.ofFn steps = endpoint :: List.ofFn (row endpoint xs) := by
    rw [List.ofFn_succ]
    change (endpoint - prefixSum xs 0) :: List.ofFn (row endpoint xs) = _
    simp [prefixSum]
  have h₁ : List.ofFn steps = List.ofFn (column endpoint xs) ++ [endpoint - xs.sum] := by
    rw [List.ofFn_succ_last]
    change List.ofFn (column endpoint xs) ++ [endpoint - prefixSum xs xs.length] = _
    simp [prefixSum]
  rw [← h₀, h₁]
  simpa only [List.append_nil] using (List.perm_middle (a := endpoint - xs.sum)
    (l₁ := List.ofFn (column endpoint xs)) (l₂ := [])).symm

/-- Every minimal zero-sum list gives a cycle with distinct rows and columns. -/
theorem cycle (endpoint : ℤ) (xs : List ℤ) (hMin : IsMinimalZeroSum (xs : Multiset ℤ)) :
    (List.ofFn (row endpoint xs)).Nodup ∧ (List.ofFn (column endpoint xs)).Nodup ∧
      (List.ofFn (row endpoint xs)).Perm (List.ofFn (column endpoint xs)) := by
  have hSum : xs.sum = 0 := hMin.2.1
  have hp := path_endpoints endpoint xs
  rw [hSum, sub_zero] at hp
  have hPerm := hp.cons_inv.symm
  have hCol : (List.ofFn (column endpoint xs)).Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro i j h
    apply Fin.ext
    apply prefix_injective_of_minimal_zero_sum xs hMin i.isLt j.isLt
    unfold column at h
    exact sub_right_inj.mp h
  exact ⟨hPerm.nodup_iff.mpr hCol, hCol, hPerm⟩

end Lax902677Proofs.IntegerRoutes

end

/-! ## Integer Route Placement -/

section

/-! Place disjoint integer cycles and a final path, with bounds in terms of total shift magnitude. -/

namespace Lax902677Proofs.IntegerRoutes

def extent (xs : List ℤ) : ℤ := (xs.map abs).sum

theorem extent_nonneg (xs : List ℤ) : 0 ≤ extent xs :=
  List.sum_nonneg (fun _ hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg a)

theorem abs_prefixSum_le (xs : List ℤ) (i : ℕ) : |prefixSum xs i| ≤ extent xs := by
  induction xs generalizing i with
  | nil => simp [prefixSum, extent]
  | cons x xs ih =>
    cases i with
    | zero => simpa [prefixSum] using extent_nonneg (x :: xs)
    | succ i =>
      change |x + prefixSum xs i| ≤ |x| + extent xs
      exact (abs_add_le _ _).trans (by have h := ih i; omega)

/-- Use each shift once, ordered from the end of the path back to its start. -/
def arrows (endpoint : ℤ) (xs : List ℤ) : List (ℤ × ℤ) :=
  List.ofFn (fun i => (row endpoint xs i, column endpoint xs i))

@[simp] theorem arrowRows (endpoint : ℤ) (xs : List ℤ) :
    (arrows endpoint xs).map Prod.fst = List.ofFn (row endpoint xs) := by
  rw [arrows, List.map_ofFn]
  rfl

@[simp] theorem arrowColumns (endpoint : ℤ) (xs : List ℤ) :
    (arrows endpoint xs).map Prod.snd = List.ofFn (column endpoint xs) := by
  rw [arrows, List.map_ofFn]
  rfl

@[simp] theorem arrowShifts (endpoint : ℤ) (xs : List ℤ) :
    (arrows endpoint xs).map (fun e => e.2 - e.1) = xs := by
  rw [arrows, List.map_ofFn]
  calc
    _ = List.ofFn (fun i : Fin xs.length => xs[i.val]) := by
      apply congrArg List.ofFn
      funext i
      change column endpoint xs i - row endpoint xs i = xs[i.val]
      rw [← row_add_shift endpoint xs i]
      abel
    _ = xs := List.ofFn_getElem

theorem arrows_inside (endpoint : ℤ) (xs : List ℤ) (a : ℤ × ℤ) (ha : a ∈ arrows endpoint xs) :
    a.1 ∈ Set.Icc (endpoint - extent xs) (endpoint + extent xs) ∧
      a.2 ∈ Set.Icc (endpoint - extent xs) (endpoint + extent xs) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨h₁, h₂⟩ := abs_le.mp (abs_prefixSum_le xs (i.val + 1))
  obtain ⟨h₃, h₄⟩ := abs_le.mp (abs_prefixSum_le xs i.val)
  change (_ ≤ endpoint - prefixSum xs (i.val + 1) ∧ endpoint - prefixSum xs (i.val + 1) ≤ _) ∧
    (_ ≤ endpoint - prefixSum xs i.val ∧ endpoint - prefixSum xs i.val ≤ _)
  omega

theorem pathRows_nodup (endpoint : ℤ) (xs : List ℤ) (h : HasNoZeroSubmultiset (xs : Multiset ℤ)) :
    ((arrows endpoint xs).map Prod.fst).Nodup := by
  rw [arrowRows]
  apply List.nodup_ofFn_ofInjective
  intro i j he
  have hp : prefixSum xs (i.val + 1) = prefixSum xs (j.val + 1) := sub_right_inj.mp he
  have hn := prefix_injective_of_no_zero_sum xs h (show i.val + 1 ≤ xs.length from i.isLt)
    (show j.val + 1 ≤ xs.length from j.isLt) hp
  exact Fin.ext (Nat.add_right_cancel hn)

theorem pathColumns_nodup (endpoint : ℤ) (xs : List ℤ) (h : HasNoZeroSubmultiset (xs : Multiset ℤ)) :
    ((arrows endpoint xs).map Prod.snd).Nodup := by
  rw [arrowColumns]
  apply List.nodup_ofFn_ofInjective
  intro i j he
  exact Fin.ext (prefix_injective_of_no_zero_sum xs h i.isLt.le j.isLt.le (sub_right_inj.mp he))

def cycleWidth (cycles : List (List ℤ)) : ℤ := (cycles.map (fun xs => 2 * extent xs + 1)).sum

theorem cycleWidth_nonneg (cycles : List (List ℤ)) : 0 ≤ cycleWidth cycles := by
  apply List.sum_nonneg
  intro w hw
  obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hw
  have h := extent_nonneg xs
  omega

/-- Put minimal zero-sum cycles in separate intervals, spending at most two times their
combined shift magnitude plus one position per cycle. -/
theorem place_cycles (origin : ℤ) (cycles : List (List ℤ))
    (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ)) :
    ∃ out : List (ℤ × ℤ), (out.map (fun e => e.2 - e.1)) = cycles.flatten ∧
      (out.map Prod.fst).Nodup ∧ (out.map Prod.snd).Nodup ∧ (out.map Prod.fst).Perm (out.map Prod.snd) ∧
      ∀ a ∈ out, a.1 ∈ Set.Ico origin (origin + cycleWidth cycles) ∧
        a.2 ∈ Set.Ico origin (origin + cycleWidth cycles) := by
  induction cycles generalizing origin with
  | nil => exact ⟨[], rfl, List.nodup_nil, List.nodup_nil, .nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons xs cycles ih =>
    let next := origin + (2 * extent xs + 1)
    let head := arrows (origin + extent xs) xs
    obtain ⟨tail, hTailShift, hTailRows, hTailCols, hTailPerm, hTail⟩ :=
      ih next (fun ls hs => hMin _ (List.mem_cons_of_mem _ hs))
    obtain ⟨hHeadRows, hHeadCols, hHeadPerm⟩ := cycle (origin + extent xs) xs (hMin xs List.mem_cons_self)
    have hBoundary : origin + cycleWidth (xs :: cycles) = next + cycleWidth cycles := by
      simp [cycleWidth, next, add_assoc]
    have hHead (a : ℤ × ℤ) (ha : a ∈ head) : a.1 ∈ Set.Ico origin next ∧ a.2 ∈ Set.Ico origin next := by
      obtain ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩ := arrows_inside (origin + extent xs) xs a ha
      change (_ ≤ _ ∧ _ < _) ∧ (_ ≤ _ ∧ _ < _)
      unfold next
      omega
    have hNo {pick : ℤ × ℤ → ℤ} (h₁ : (head.map pick).Nodup) (h₂ : (tail.map pick).Nodup)
        (hp : ∀ a, pick a = a.1 ∨ pick a = a.2) : ((head ++ tail).map pick).Nodup := by
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨h₁, h₂, ?_⟩
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have hx' := hHead x hx
      have hy' := hTail y hy
      have hi : pick x < next := (hp x).elim (fun h => h.symm ▸ hx'.1.2) (fun h => h.symm ▸ hx'.2.2)
      have hj : next ≤ pick y := (hp y).elim (fun h => h.symm ▸ hy'.1.1) (fun h => h.symm ▸ hy'.2.1)
      exact ne_of_lt (hi.trans_le hj)
    refine ⟨head ++ tail, ?_, ?_, ?_, ?_, ?_⟩
    · simp [head, List.map_append, hTailShift]
    · exact hNo (by simpa [head] using hHeadRows) hTailRows (fun _ => Or.inl rfl)
    · exact hNo (by simpa [head] using hHeadCols) hTailCols (fun _ => Or.inr rfl)
    · rw [List.map_append, List.map_append, show head.map Prod.fst = _ from arrowRows _ _,
        show head.map Prod.snd = _ from arrowColumns _ _]
      exact hHeadPerm.append hTailPerm
    · intro a ha
      rw [hBoundary]
      have hNext : origin ≤ next := by have h := extent_nonneg xs; dsimp [next]; omega
      have hWidth := cycleWidth_nonneg cycles
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨h₁, h₂⟩ := hHead a h
        exact ⟨⟨h₁.1, h₁.2.trans_le (le_add_of_nonneg_right hWidth)⟩,
          ⟨h₂.1, h₂.2.trans_le (le_add_of_nonneg_right hWidth)⟩⟩
      · obtain ⟨h₁,h₂⟩ := hTail a h
        exact ⟨⟨hNext.trans h₁.1, h₁.2⟩, ⟨hNext.trans h₂.1, h₂.2⟩⟩

private theorem extent_append (xs ys : List ℤ) : extent (xs ++ ys) = extent xs + extent ys := by
  simp [extent]

private theorem cycleWidth_le (cycles : List (List ℤ)) (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ)) :
    cycleWidth cycles ≤ 2 * extent cycles.flatten + cycles.flatten.length := by
  induction cycles with
  | nil => simp [cycleWidth, extent]
  | cons xs cycles ih =>
    have hTail := ih (fun ys hy => hMin ys (List.mem_cons_of_mem _ hy))
    have hHead : 1 ≤ xs.length := by
      have h := (hMin xs List.mem_cons_self).1
      cases xs with
      | nil => exact (h rfl).elim
      | cons a as => simp
    simp only [cycleWidth, List.map_cons, List.sum_cons, List.flatten_cons, extent_append,
      List.length_append, Nat.cast_add] at hTail ⊢
    omega

private theorem flatten_toList (cycles : List (Multiset ℤ)) :
    (((cycles.map Multiset.toList).flatten : List ℤ) : Multiset ℤ) = cycles.sum := by
  induction cycles with
  | nil => rfl
  | cons x xs ih =>
    change (x.toList : Multiset ℤ) + (((xs.map Multiset.toList).flatten : List ℤ) : Multiset ℤ) = x + xs.sum
    rw [Multiset.coe_toList, ih]

/-- Place all shifts in cycles to the right or a single path below the left boundary. The
path supplies the missing column at `endpoint`, and its start becomes the new missing column. -/
theorem place_routes (xs : List ℤ) (A endpoint origin : ℤ) (hA : 0 ≤ A) (hEndpoint : endpoint ≤ 0)
    (hOrigin : endpoint < origin) (hTotal : A < xs.sum)
    (hPositive : ∀ x ∈ xs, 0 < x → A < x) :
    ∃ out : List (ℤ × ℤ), (out.map (fun e => e.2 - e.1)).Perm xs ∧
      (out.map Prod.fst).Nodup ∧ (out.map Prod.snd).Nodup ∧
      ((endpoint - xs.sum) :: out.map Prod.snd).Perm (endpoint :: out.map Prod.fst) ∧
      (∀ a ∈ out, a.1 ∈ Set.Ico (endpoint - extent xs) (-A) ∨
        a.1 ∈ Set.Ico origin (origin + (2 * extent xs + xs.length))) ∧
      (∀ a ∈ out, a.2 = endpoint ∨ a.2 ∈ Set.Ico (endpoint - extent xs) (-A) ∨
        a.2 ∈ Set.Ico origin (origin + (2 * extent xs + xs.length))) := by
  classical
  obtain ⟨parts, rest, hPart, hParts, hRest⟩ := factor_into_cycles (xs : Multiset ℤ)
  let cycles := parts.map Multiset.toList
  let pos := rest.toList.filter (fun x => decide (0 < x))
  let neg := rest.toList.filter (fun x => !(decide (0 < x)))
  let path := pos ++ neg
  have hRestPerm : path.Perm rest.toList := List.filter_append_perm _ _
  have hRestEq : (path : Multiset ℤ) = rest := (Multiset.coe_eq_coe.mpr hRestPerm).trans (Multiset.coe_toList _)
  have hCombined : (cycles.flatten ++ path).Perm xs := by
    apply Multiset.coe_eq_coe.mp
    change (cycles.flatten : Multiset ℤ) + (path : Multiset ℤ) = _
    rw [show (cycles.flatten : Multiset ℤ) = parts.sum from flatten_toList parts, hRestEq, hPart]
  have hPathSum : path.sum = xs.sum := by
    have h := cycle_factor_preserves_sum parts rest (xs : Multiset ℤ) hPart hParts
    rw [← hRestEq] at h
    exact h
  have hPathFree : HasNoZeroSubmultiset (path : Multiset ℤ) := hRestEq ▸ hRest
  have hCycles : ∀ ys ∈ cycles, IsMinimalZeroSum (ys : Multiset ℤ) := by
    intro ys hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    rw [Multiset.coe_toList]
    exact hParts s hs
  have hBoundExt : extent cycles.flatten + extent path = extent xs := by
    rw [← extent_append]
    exact (hCombined.map abs).sum_eq
  have hPathExtent : extent path ≤ extent xs := by
    have h := extent_nonneg cycles.flatten
    omega
  have hCyclesExtent : extent cycles.flatten ≤ extent xs := by
    have h := extent_nonneg path
    omega
  have hCycleLength : cycles.flatten.length ≤ xs.length := by
    have h := hCombined.length_eq
    rw [List.length_append] at h
    omega
  have hWidth : cycleWidth cycles ≤ 2 * extent xs + xs.length := by
    have h := cycleWidth_le cycles hCycles
    omega
  have hPathGt (i : ℕ) (hi : 0 < i) : A < prefixSum path i := by
    apply prefix_gt_of_positives_first pos neg A hA ?_ ?_ (hPathSum.symm ▸ hTotal) hi
    · intro x hx
      have hpos : 0 < x := of_decide_eq_true (List.mem_filter.mp hx).2
      have hInRest : x ∈ rest := Multiset.mem_toList.mp (List.mem_filter.mp hx).1
      have hSub : rest ≤ (xs : Multiset ℤ) := by rw [← hPart]; exact le_add_self
      exact hPositive x (Multiset.mem_of_le hSub hInRest) hpos
    · intro x hx
      have h := (List.mem_filter.mp hx).2
      exact le_of_not_gt (by simpa using h)
  obtain ⟨loops, hShifts, hRows, hCols, hBalance, hLoop⟩ := place_cycles origin cycles hCycles
  let chain := arrows endpoint path
  have hChain (a : ℤ × ℤ) (ha : a ∈ chain) :
      (a.1 ∈ Set.Ico (endpoint - extent xs) (-A)) ∧
        (a.2 = endpoint ∨ a.2 ∈ Set.Ico (endpoint - extent xs) (-A)) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hp := hPathGt (i.val + 1) (Nat.succ_pos _)
    have h₁ := (abs_le.mp (abs_prefixSum_le path (i.val + 1))).2
    have h₂ := (abs_le.mp (abs_prefixSum_le path i.val)).2
    change (endpoint - extent xs ≤ endpoint - prefixSum path (i.val + 1) ∧
      endpoint - prefixSum path (i.val + 1) < -A) ∧
      (endpoint - prefixSum path i.val = endpoint ∨
        (endpoint - extent xs ≤ endpoint - prefixSum path i.val ∧ endpoint - prefixSum path i.val < -A))
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases hi : i.val = 0
    · exact Or.inl (by simp [prefixSum, hi])
    · have hpi := hPathGt _ (Nat.pos_of_ne_zero hi)
      exact Or.inr ⟨by omega, by omega⟩
  have hPathBound (a : ℤ × ℤ) (ha : a ∈ chain) : a.1 ≤ endpoint ∧ a.2 ≤ endpoint := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have h₁ := hPathGt (i.val + 1) (Nat.succ_pos _)
    change endpoint - prefixSum path (i.val + 1) ≤ endpoint ∧ endpoint - prefixSum path i.val ≤ endpoint
    refine ⟨by omega, ?_⟩
    by_cases hi : i.val = 0
    · simp [prefixSum, hi]
    · have h₂ := hPathGt _ (Nat.pos_of_ne_zero hi)
      omega
  have hNodup {pick : ℤ × ℤ → ℤ} (hLoops : (loops.map pick).Nodup) (hChainNo : (chain.map pick).Nodup)
      (hp : ∀ a, pick a = a.1 ∨ pick a = a.2) : ((loops ++ chain).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hLoops, hChainNo, ?_⟩
    intro a ha b hb
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    have hL := (hp l).elim (fun h => h.symm ▸ (hLoop l hl).1.1) (fun h => h.symm ▸ (hLoop l hl).2.1)
    have hR := (hp r).elim (fun h => h.symm ▸ (hPathBound r hr).1) (fun h => h.symm ▸ (hPathBound r hr).2)
    exact ne_of_gt ((hR.trans_lt hOrigin).trans_le hL)
  refine ⟨loops ++ chain, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.map_append, hShifts, chain, arrowShifts] using hCombined
  · exact hNodup hRows (pathRows_nodup endpoint path hPathFree) (fun _ => Or.inl rfl)
  · exact hNodup hCols (pathColumns_nodup endpoint path hPathFree) (fun _ => Or.inr rfl)
  · have h := path_endpoints endpoint path
    have h' := (hBalance.symm.append h)
    simp only [List.map_append, ← hPathSum, chain, arrowColumns, arrowRows]
    refine List.perm_middle.symm.trans (h'.trans List.perm_middle)
  · intro a ha
    rcases List.mem_append.mp ha with hl | hc
    · have h := (hLoop a hl).1
      exact Or.inr ⟨h.1, h.2.trans_le (by omega)⟩
    · exact Or.inl (hChain a hc).1
  · intro a ha
    rcases List.mem_append.mp ha with hl | hc
    · have h := (hLoop a hl).2
      exact Or.inr (Or.inr ⟨h.1, h.2.trans_le (by omega)⟩)
    · exact (hChain a hc).2.imp_right Or.inl

end Lax902677Proofs.IntegerRoutes

end

/-! ## Residual Leaf Routes -/

section

/-! Attach the residual nonhub leaves after routing has left exactly one missing integer colour. -/

namespace Lax902677Proofs

open IntegerRoutes

variable {V : Type*} {G : SimpleGraph V}

theorem int_span_of_Ico {a b lo hi : ℤ} {n : ℕ} (ha : a ∈ Set.Ico lo hi)
    (hb : b ∈ Set.Ico lo hi) (hWidth : hi - lo ≤ n) : (a - b).natAbs < n := by
  have h : |a - b| < (n : ℤ) := abs_lt.mpr ⟨by have := ha.1; have := hb.2; omega,
    by have := ha.2; have := hb.1; omega⟩
  rw [← Int.natCast_natAbs, Int.ofNat_lt] at h
  exact h

/-- Complete the integer labelling away from the last hub using the cycle and path arrows. -/
theorem extend_by_residual_leaf_routes (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (endpoint A origin : ℤ) (hA : 0 ≤ A) (hEndpoint : endpoint ≤ 0) (hOrigin : endpoint < origin)
    (hOldBounds : ∀ v, old v ∈ Set.Ico (-A) origin)
    (hNoEndpoint : ∀ e : (G.induce pendingᶜ).edgeSet, edgeSum old e.val ≠ endpoint)
    (hOldSet : ∀ x, x ∈ Set.range old ↔ x = endpoint ∨
      x ∈ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val))
    (hTotal : A < (keys.map (old ∘ parent)).sum)
    (hPos : ∀ v : pending, 0 < old (parent v) → A < old (parent v)) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      ∀ v, label v ∈ Set.Ico (min (-A) (endpoint - extent (keys.map (old ∘ parent))))
        (origin + (2 * extent (keys.map (old ∘ parent)) + keys.length)) := by
  classical
  let shifts := keys.map (old ∘ parent)
  have hPositive (x : ℤ) (hx : x ∈ shifts) (h : 0 < x) : A < x := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hPos v h
  obtain ⟨arrows, hShifts, hRows, hCols, hBalance, hRowBounds, hColBounds⟩ :=
    place_routes shifts A endpoint origin hA hEndpoint hOrigin hTotal hPositive
  obtain ⟨index, hIndex⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) arrows hShifts.symm
  let row (v : pending) : ℤ := arrows[(index.symm v).val].1
  let col (v : pending) : ℤ := arrows[(index.symm v).val].2
  have hEntry (v : pending) : (row v, col v) ∈ arrows := List.getElem_mem _
  have hAssign (v : pending) : row v + old (parent v) = col v := by
    have h := hIndex (index.symm v)
    rw [index.apply_symm_apply] at h
    change col v - row v = old (parent v) at h
    omega
  have hRowInj : Function.Injective row := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (hRows.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hColInj : Function.Injective col := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (hCols.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hFresh (v : pending) : row v ∉ Set.range old := by
    rintro ⟨w, hw⟩
    have h := hOldBounds w
    rw [hw] at h
    rcases hRowBounds _ (hEntry v) with hr | hr
    · exact (not_lt_of_ge h.1) hr.2
    · exact (not_le_of_gt h.2) hr.1
  have hDisjoint (v : pending) (e : (G.induce pendingᶜ).edgeSet) :
      row v + old (parent v) ≠ edgeSum old e.val := by
    rw [hAssign]
    intro he
    rcases hColBounds _ (hEntry v) with hz | hr | hr
    · exact hNoEndpoint e (he.symm.trans hz)
    · obtain ⟨w, hw⟩ := (hOldSet _).mpr (Or.inr ⟨e, rfl⟩)
      have h := (hOldBounds w).1
      change -A ≤ old w at h
      change old w = edgeSum old e.val at hw
      rw [hw, ← he] at h
      exact (not_lt_of_ge h) hr.2
    · obtain ⟨w, hw⟩ := (hOldSet _).mpr (Or.inr ⟨e, rfl⟩)
      have h := (hOldBounds w).2
      change old w < origin at h
      change old w = edgeSum old e.val at hw
      rw [hw, ← he] at h
      exact (not_le_of_gt h) hr.1
  obtain ⟨label, hLabel, hColours, hOldValue, hNewValue, hUsed⟩ :=
    extend_injective_leaf_labelling pending parent hLeaf old hInj hOld row hRowInj hFresh
      (fun u v h => hColInj (by simpa only [hAssign] using h)) hDisjoint
  have hOldRange : Set.range old ⊆ Set.range label := by
    rintro x ⟨v, rfl⟩
    exact ⟨v.val, hOldValue v⟩
  have hRowsRange : ∀ x ∈ arrows.map Prod.fst, x ∈ Set.range label := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    let j : Fin arrows.length := ⟨i.val, by simpa using i.isLt⟩
    let v := index j
    have h : row v = x := by
      simpa only [row, v, index.symm_apply_apply, List.get_eq_getElem, List.getElem_map, j] using hi
    exact ⟨v.val, (hNewValue v).trans h⟩
  have hCovered : Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) := by
    intro e he
    have h : edgeSum label e ∈ Set.range (fun e : G.edgeSet => edgeSum label e.val) := ⟨⟨e, he⟩, rfl⟩
    rw [hUsed] at h
    rcases h with h | ⟨v, hv⟩
    · exact hOldRange ((hOldSet _).mpr (Or.inr h))
    · dsimp only at hv
      rw [hAssign] at hv
      have hc : col v ∈ arrows.map Prod.snd := List.mem_map.mpr ⟨(row v, col v), hEntry v, rfl⟩
      have hd := hBalance.mem_iff.mp (List.mem_cons_of_mem _ hc)
      rw [← hv]
      rcases List.mem_cons.mp hd with heq | hmem
      · exact hOldRange ((hOldSet _).mpr (Or.inl heq))
      · exact hRowsRange _ hmem
  refine ⟨label, hLabel, hColours, hCovered, hOldValue, ?_⟩
  intro v
  have hE := extent_nonneg (keys.map (old ∘ parent))
  have hEndOld : -A ≤ endpoint := by
    obtain ⟨w, hw⟩ := (hOldSet endpoint).mpr (Or.inl rfl)
    exact hw ▸ (hOldBounds w).1
  by_cases hv : v ∈ pending
  · have h := hRowBounds _ (hEntry ⟨v, hv⟩)
    rw [show label v = row ⟨v, hv⟩ from hNewValue ⟨v, hv⟩]
    rcases h with hl | hr
    · exact ⟨(min_le_right _ _).trans hl.1, hl.2.trans_le (by omega)⟩
    · exact ⟨(min_le_right _ _).trans (by dsimp [shifts]; omega : endpoint - extent shifts ≤ origin) |>.trans hr.1,
        by simpa [shifts] using hr.2⟩
  · have h := hOldBounds ⟨v, hv⟩
    rw [show label v = old ⟨v, hv⟩ from hOldValue ⟨v, hv⟩]
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans_le (by have hE' := extent_nonneg (keys.map (old ∘ parent)); omega)⟩

theorem extent_le_of_shift_bound (shifts : List ℤ) (B : ℤ) (h : ∀ x ∈ shifts, |x| ≤ B) :
    extent shifts ≤ B * shifts.length := by
  induction shifts with
  | nil => simp [extent]
  | cons x tail ih =>
    have hTail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hHead := h x List.mem_cons_self
    change |x| + extent tail ≤ B * ((tail.length + 1 : ℕ) : ℤ)
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega

/-- Route the remaining nonhub leaves within the available cyclic span and then fill the hub. -/
theorem rainbow_after_residual_leaf_routes [Finite V] {n : ℕ} [NeZero n]
    (hCard : Nat.card V = n) (hubLeaves : Set V) (hub : (hubLeavesᶜ : Set V))
    (hHubLeaves : ∀ v : hubLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (hubLeavesᶜ : Set V))
    (parent : pending → (pendingᶜ : Set (hubLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce hubLeavesᶜ) v.val (parent v).val)
    (hHubNotPending : hub ∉ pending)
    (old : (pendingᶜ : Set (hubLeavesᶜ : Set V)) → ℤ)
    (hOldZero : old ⟨hub, hHubNotPending⟩ = 0) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums ((G.induce hubLeavesᶜ).induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (endpoint A B origin : ℤ) (hA : 0 ≤ A) (hEndpoint : endpoint ≤ 0) (hOrigin : endpoint < origin)
    (hOldBounds : ∀ v, old v ∈ Set.Ico (-A) origin)
    (hNoEndpoint : ∀ e : ((G.induce hubLeavesᶜ).induce pendingᶜ).edgeSet, edgeSum old e.val ≠ endpoint)
    (hOldSet : ∀ x, x ∈ Set.range old ↔ x = endpoint ∨
      x ∈ Set.range (fun e : ((G.induce hubLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum old e.val))
    (hTotal : A < (keys.map (old ∘ parent)).sum) (hShift : ∀ v : pending, |old (parent v)| ≤ B)
    (hPos : ∀ v : pending, 0 < old (parent v) → A < old (parent v))
    (hWidth : origin + A + (3 * B + 1) * keys.length ≤ (n : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  obtain ⟨routed, hPartial, hColours, hUsed, hAgreement, hBounds⟩ := extend_by_residual_leaf_routes
    pending parent hLeaf old hInj hOld keys hKeys hCover endpoint A origin hA hEndpoint hOrigin hOldBounds
    hNoEndpoint hOldSet hTotal hPos
  have hZero : routed hub = 0 := (hAgreement ⟨hub, hHubNotPending⟩).trans hOldZero
  let shifts := keys.map (old ∘ parent)
  have hExtent := extent_le_of_shift_bound shifts B (fun x hx => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hShift v)
  have hE : extent shifts ≤ B * keys.length := by simpa [shifts] using hExtent
  have hNonneg := extent_nonneg shifts
  have hLower : -A ≤ endpoint := by
    obtain ⟨w, hw⟩ := (hOldSet endpoint).mpr (Or.inl rfl)
    exact hw ▸ (hOldBounds w).1
  have hLo : -A - extent shifts ≤ min (-A) (endpoint - extent shifts) :=
    le_min (by omega) (by omega)
  have hWidth' : origin + (2 * extent shifts + keys.length) -
      min (-A) (endpoint - extent shifts) ≤ (n : ℤ) := by
    have hM := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℤ) ≤ 3)
    rw [add_mul, one_mul, mul_assoc] at hWidth
    omega
  have hSpan (u v : (hubLeavesᶜ : Set V)) : (routed u - routed v).natAbs < n :=
    int_span_of_Ico (hBounds u) (hBounds v) hWidth'
  obtain ⟨label, hLabel, _⟩ := rainbow_of_one_hub_integer_partial G hCard hubLeaves hub hHubLeaves
    routed hZero hPartial hColours hUsed hSpan
  exact ⟨label, hLabel⟩

end Lax902677Proofs

end
