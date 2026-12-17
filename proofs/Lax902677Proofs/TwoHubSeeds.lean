import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! ## Two Shift -/

section

/-!
The two-shift completion rule used for the two-hub cases.
-/

namespace Lax902677Proofs.TwoShift

open scoped BigOperators

noncomputable def indicator {G : Type*} (S : Set G) (x : G) : ℤ := by
  classical
  exact if x ∈ S then 1 else 0

def rightWeight {G : Type*} (right : G → Bool) (x : G) : ℤ := (right x).toNat

variable {G : Type*} [AddGroup G]

/-- The balance equation counts arrivals, with no moves out of used rows or into used columns. -/
structure BinaryFlow (step : G) (usedRows usedCols : Set G) (right : G → Bool) : Prop where
  balance : ∀ x, rightWeight right x - rightWeight right (x - step) =
    indicator usedCols x - indicator usedRows x
  row : ∀ x ∈ usedRows, right x = false
  col : ∀ x ∈ usedCols, right (x - step) = false

def destination (step : G) (right : G → Bool) (x : G) : G :=
  if right x then x + step else x

private theorem predecessor_free {step : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) {y : G} (hy : right (y - step) = true) :
    y - step ∉ R ∧ y ∉ C := by
  refine ⟨fun hR => ?_, fun hC => ?_⟩
  · simpa [hy] using h.row (y - step) hR
  · simpa [hy] using h.col y hC

private theorem stay_iff {step : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) {y : G} (hy : right (y - step) = false) :
    y ∉ C ↔ y ∉ R ∧ right y = false := by
  have hb := h.balance y
  by_cases hR : y ∈ R <;> by_cases hC : y ∈ C <;> cases hr : right y
  all_goals simp_all [rightWeight, indicator]

/-- The balance equation yields a bijection on all unused sites. -/
theorem matching {step : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) :
    ∃ e : (Rᶜ : Set G) ≃ (Cᶜ : Set G), ∀ x, (e x).val = destination step right x.val := by
  classical
  have hDestination (x : (Rᶜ : Set G)) : destination step right x.val ∉ C := by
    cases hr : right x.val with
    | false =>
      by_cases hp : right (x.val - step) = true
      · simpa [destination, hr] using (predecessor_free h hp).2
      · have hPred : right (x.val - step) = false := Bool.eq_false_iff.mpr hp
        simpa [destination, hr] using (stay_iff h hPred).mpr ⟨x.property, hr⟩
    | true =>
      have hPred : right (x.val + step - step) = true := by simpa only [add_sub_cancel_right] using hr
      simpa [destination, hr] using (predecessor_free h hPred).2
  let forward (x : (Rᶜ : Set G)) : (Cᶜ : Set G) := ⟨destination step right x.val, hDestination x⟩
  let back (y : (Cᶜ : Set G)) : (Rᶜ : Set G) :=
    if hy : right (y.val - step) = true then ⟨y.val - step, (predecessor_free h hy).1⟩
    else ⟨y.val, ((stay_iff h (Bool.eq_false_iff.mpr hy)).mp y.property).1⟩
  refine ⟨⟨forward, back, ?_, ?_⟩, fun _ => rfl⟩
  · intro x
    apply Subtype.ext
    cases hr : right x.val with
    | false =>
      have hPred : right (x.val - step) ≠ true := by
        intro hp
        have he := h.balance x.val
        have hw : x.val ∉ R := x.property
        have hc := (predecessor_free h hp).2
        simp [rightWeight, indicator, hr, hp, hw, hc] at he
      simp [back, forward, destination, hr, hPred]
    | true => simp [back, forward, destination, hr]
  · intro y
    apply Subtype.ext
    by_cases hy : right (y.val - step) = true
    · simp [back, forward, destination, hy]
    · have hy' : right (y.val - step) = false := Bool.eq_false_iff.mpr hy
      have hStay := ((stay_iff h hy').mp y.property).2
      simp [back, forward, destination, hy, hStay]

/-- A half-open consecutive interval along repeated steps. A cyclic interval can wrap. -/
def progression (start step : G) (length : ℕ) : Set G :=
  {x | ∃ i < length, x = start + i • step}

private theorem progression_le {start step : G} {a b : ℕ} (hab : a ≤ b) :
    progression start step a ⊆ progression start step b := by
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans_le hab, rfl⟩

private theorem progression_predecessor (start step : G) (length : ℕ) (x : G) :
    x - step ∈ progression start step length ↔
      ∃ i : ℕ, 0 < i ∧ i ≤ length ∧ x = start + i • step := by
  constructor
  · rintro ⟨i, hi, he⟩
    refine ⟨i + 1, by omega, by omega, ?_⟩
    simpa [add_nsmul, add_assoc] using congrArg (· + step) he
  · rintro ⟨i, hi, hle, he⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact ⟨j, by omega, by
      rw [he, Nat.succ_eq_add_one, add_nsmul, one_nsmul, ← add_assoc, add_sub_cancel_right]⟩

/-- The difference of interval indicators is a source at its left end and a sink at its right end. -/
theorem progression_jump (start step : G) {length : ℕ} (hLength : 0 < length)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length)) (x : G) :
    indicator (progression start step length) x - indicator (progression start step length) (x - step) =
      indicator {start} x - indicator {start + length • step} x := by
  have hEnds : start ≠ start + length • step := by
    intro h
    have he : (0 : ℕ) = length := hInject (by simp) (by simp) (by simpa using h)
    omega
  by_cases hStart : x = start
  · subst x
    have hMem : start ∈ progression start step length := ⟨0, hLength, by simp⟩
    have hPrev : start - step ∉ progression start step length := by
      intro hp
      obtain ⟨i, hi, hle, he⟩ := (progression_predecessor _ _ _ _).mp hp
      have hZero : (0 : ℕ) = i := hInject (by simp) hle (by simpa using he)
      omega
    simp [indicator, hMem, hPrev, hEnds]
  · by_cases hEnd : x = start + length • step
    · subst x
      have hMem : start + length • step ∉ progression start step length := by
        rintro ⟨i, hi, he⟩
        have hEq : length = i := hInject (by simp) hi.le he
        omega
      have hPrev : start + length • step - step ∈ progression start step length :=
        (progression_predecessor _ _ _ _).mpr ⟨length, hLength, le_rfl, rfl⟩
      simp [indicator, hMem, hPrev, hEnds.symm]
    · have hBoth : x ∈ progression start step length ↔ x - step ∈ progression start step length := by
        rw [progression_predecessor]
        constructor
        · rintro ⟨i, hi, he⟩
          have hi' : i ≠ 0 := fun h => hStart (by simpa [h] using he)
          exact ⟨i, Nat.pos_of_ne_zero hi', hi.le, he⟩
        · rintro ⟨i, _, hi, he⟩
          have hi' : i ≠ length := fun h => hEnd (by simpa [h] using he)
          exact ⟨i, lt_of_le_of_ne hi hi', he⟩
      by_cases hMem : x ∈ progression start step length
      · simp [indicator, hMem, hBoth.mp hMem, hStart, hEnd]
      · have hPrev : x - step ∉ progression start step length := fun hp => hMem (hBoth.mpr hp)
        simp [indicator, hMem, hPrev, hStart, hEnd]

omit [AddGroup G] in
private theorem indicator_insert {a x : G} {S : Set G} (ha : a ∉ S) :
    indicator (insert a S) x = indicator S x + indicator {a} x := by
  classical
  by_cases hx : x = a
  · simp [indicator, hx, ha]
  · have hm : x ∈ insert a S ↔ x ∈ S := Set.mem_insert_iff.trans (or_iff_right hx)
    by_cases hS : x ∈ S
    · simp [indicator, hx, hS, hm.mpr hS]
    · have hi : x ∉ insert a S := fun hx' => hS (hm.mp hx')
      simp [indicator, hx, hS, hi]

noncomputable def changeRun (I : Set G) (value : Bool) (right : G → Bool) (x : G) : Bool := by
  classical
  exact if x ∈ I then value else right x

/-- Add a row at the left endpoint and a column at the right endpoint by clearing a one run. -/
theorem clear_one_run {step start : G} {R C : Set G} {right : G → Bool} {length : ℕ}
    (h : BinaryFlow step R C right) (hLength : 0 < length)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length))
    (hFresh : ∀ x ∈ progression start step (length + 1), x ∉ R ∧ x ∉ C)
    (hOne : ∀ x ∈ progression start step length, right x = true) :
    BinaryFlow step (insert start R) (insert (start + length • step) C)
      (changeRun (progression start step length) false right) := by
  classical
  let finish := start + length • step
  let I := progression start step length
  have hStart : start ∈ I := ⟨0, hLength, by simp⟩
  have hFinish : finish ∈ progression start step (length + 1) := ⟨length, by omega, rfl⟩
  have hSub : I ⊆ progression start step (length + 1) := progression_le (by omega)
  have hPred : finish - step ∈ I :=
    (progression_predecessor _ _ _ _).mpr ⟨length, hLength, le_rfl, rfl⟩
  have hWeight x : rightWeight (changeRun I false right) x =
      rightWeight right x - indicator I x := by
    by_cases hx : x ∈ I
    · simp [rightWeight, changeRun, indicator, hx, hOne x hx]
    · simp [rightWeight, changeRun, indicator, hx]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hJump := progression_jump start step hLength hInject x
    have hb := h.balance x
    change rightWeight (changeRun I false right) x - rightWeight (changeRun I false right) (x - step) =
        indicator (insert finish C) x - indicator (insert start R) x
    rw [hWeight, hWeight, indicator_insert (hFresh _ hFinish).2, indicator_insert (hFresh _ (hSub hStart)).1]
    change indicator I x - indicator I (x - step) = indicator {start} x - indicator {finish} x at hJump
    omega
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hR
    · exact if_pos hStart
    · have hNot : x ∉ I := fun hx' => (hFresh x (hSub hx')).1 hR
      simpa [changeRun, show x ∉ progression start step length from hNot] using h.row x hR
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hC
    · have hx' : x - step ∈ I := by simpa only [hx] using hPred
      exact if_pos hx'
    · by_cases hp : x - step ∈ I
      · exact if_pos hp
      · simpa [changeRun, show x - step ∉ progression start step length from hp] using h.col x hC

/-- Add a column at the left endpoint and a row at the right endpoint by filling a zero run. -/
theorem fill_zero_run {step start : G} {R C : Set G} {right : G → Bool} {length : ℕ}
    (h : BinaryFlow step R C right) (hLength : 0 < length)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length))
    (hFresh : ∀ x ∈ progression start step (length + 1), x ∉ R ∧ x ∉ C)
    (hZero : ∀ x ∈ progression start step (length + 1), right x = false) :
    BinaryFlow step (insert (start + length • step) R) (insert start C)
      (changeRun (progression start step length) true right) := by
  classical
  let finish := start + length • step
  let I := progression start step length
  have hSub : I ⊆ progression start step (length + 1) := progression_le (by omega)
  have hStart : start ∈ progression start step (length + 1) := ⟨0, by omega, by simp⟩
  have hFinish : finish ∈ progression start step (length + 1) := ⟨length, by omega, rfl⟩
  have hFinishOutside : finish ∉ I := by
    rintro ⟨i, hi, he⟩
    have hEq : length = i := hInject (by simp) hi.le he
    omega
  have hStartPredOutside : start - step ∉ I := by
    intro hp
    obtain ⟨i, hi, hle, he⟩ := (progression_predecessor _ _ _ _).mp hp
    have hEq : (0 : ℕ) = i := hInject (by simp) hle (by simpa using he)
    omega
  have hStartPredZero : right (start - step) = false := by
    have hb := h.balance start
    have hR := (hFresh start hStart).1
    have hC := (hFresh start hStart).2
    cases hr : right (start - step) <;> simp_all [indicator, rightWeight, hZero start hStart]
  have hWeight x : rightWeight (changeRun I true right) x =
      rightWeight right x + indicator I x := by
    by_cases hx : x ∈ I
    · simp [rightWeight, changeRun, indicator, hx, hZero x (hSub hx)]
    · simp [rightWeight, changeRun, indicator, hx]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hJump := progression_jump start step hLength hInject x
    have hb := h.balance x
    change rightWeight (changeRun I true right) x - rightWeight (changeRun I true right) (x - step) =
      indicator (insert start C) x - indicator (insert finish R) x
    rw [hWeight, hWeight, indicator_insert (hFresh _ hStart).2, indicator_insert (hFresh _ hFinish).1]
    change indicator I x - indicator I (x - step) = indicator {start} x - indicator {finish} x at hJump
    omega
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hR
    · have hOut : x ∉ progression start step length := by simpa only [hx] using hFinishOutside
      have hIn : x ∈ progression start step (length + 1) := by simpa only [hx] using hFinish
      simpa [changeRun, hOut] using hZero x hIn
    · have hOut : x ∉ progression start step length := fun hx' => (hFresh x (hSub hx')).1 hR
      simpa [changeRun, hOut] using h.row x hR
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hC
    · rw [hx]
      simpa [changeRun, show start - step ∉ progression start step length from hStartPredOutside]
        using hStartPredZero
    · have hOut : x - step ∉ progression start step length := by
        intro hp
        obtain ⟨i, _, hi, hx⟩ := (progression_predecessor _ _ _ _).mp hp
        exact (hFresh x ⟨i, Nat.lt_succ_of_le hi, hx⟩).2 hC
      simpa [changeRun, hOut] using h.col x hC

/-- Add a coincident free row and column to a zero run. -/
theorem insert_coincident {step x : G} {R C : Set G} {right : G → Bool}
    (h : BinaryFlow step R C right) (hR : x ∉ R) (hC : x ∉ C)
    (hx : right x = false) (hPrev : right (x - step) = false) :
    BinaryFlow step (insert x R) (insert x C) right := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hb := h.balance y
    rw [indicator_insert hC, indicator_insert hR]
    omega
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hx
    · exact h.row y hy
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hPrev
    · exact h.col y hy

/-- A unit-step interval of length less than the modulus has no repeated site. -/
theorem zmod_progression_injective {n length : ℕ} (hLength : length < n) (start : ZMod n) :
    Set.InjOn (fun i : ℕ => start + i • (1 : ZMod n)) (Set.Iic length) := by
  intro a ha b hb hEq
  have ha' : a < n := ha.trans_lt hLength
  have hb' : b < n := hb.trans_lt hLength
  have hCast : (a : ZMod n) = (b : ZMod n) := by simpa [nsmul_eq_mul] using hEq
  simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val hCast

theorem progression_ncard (start step : G) (length : ℕ)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length)) :
    (progression start step length).ncard = length := by
  let visit (i : Fin length) := start + i.val • step
  have hRange : progression start step length = Set.range visit := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.isLt, rfl⟩
  have hInj : Function.Injective visit := fun a b h => Fin.ext (hInject a.isLt.le b.isLt.le h)
  rw [hRange]
  exact (Set.ncard_range_of_injective hInj).trans (Nat.card_fin length)

omit [AddGroup G] in
private theorem sum_indicator_ncard [Fintype G] (S : Set G) :
    (∑ x, indicator S x) = (S.ncard : ℤ) := by
  classical
  change (∑ x, if x ∈ S then (1 : ℤ) else 0) = (S.ncard : ℤ)
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card]
  have hFilter : Finset.univ.filter (· ∈ S) = S.toFinite.toFinset := by
    ext x
    simp
  rw [hFilter]

/-- Clearing a one run removes `length` shifts, and filling a zero run adds `length`. -/
theorem sum_changeRun [Fintype G] (start step : G) (length : ℕ)
    (hInject : Set.InjOn (fun i : ℕ => start + i • step) (Set.Iic length))
    (right : G → Bool) (old fill : Bool)
    (hConstant : ∀ x ∈ progression start step length, right x = old) :
    (∑ x, rightWeight (changeRun (progression start step length) fill right) x) =
      (∑ x, rightWeight right x) + ((fill.toNat : ℤ) - old.toNat) * length := by
  classical
  let I := progression start step length
  let delta := (fill.toNat : ℤ) - old.toNat
  have hWeight (x : G) : rightWeight (changeRun I fill right) x =
      rightWeight right x + delta * indicator I x := by
    by_cases hx : x ∈ I
    · simp [rightWeight, changeRun, delta, indicator, hx, hConstant x hx]
    · simp [rightWeight, changeRun, indicator, hx]
  calc
    _ = (∑ x, (rightWeight right x + delta * indicator I x)) :=
      Finset.sum_congr rfl (fun x _ => hWeight x)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator_ncard, progression_ncard _ _ _ hInject]

end Lax902677Proofs.TwoShift

end

/-! ## Two Hub Cyclic -/

section

/-! Pass from the integer two-hub flow to a cyclic flow by inserting the missing colour at its cut. -/

namespace Lax902677Proofs.TwoShift

variable {n : ℕ} [NeZero n]

/-- The representative of a residue in the half-open interval of length `n` ending at `cut`. -/
def representative (cut : ℤ) (x : ZMod n) : ℤ := ((x - (cut : ZMod n)).val : ℤ) + cut - n

theorem representative_mem (cut : ℤ) (x : ZMod n) :
    representative cut x ∈ Set.Ico (cut - n) cut := by
  have h : ((x - (cut : ZMod n)).val : ℤ) < (n : ℤ) := by exact_mod_cast (x - (cut : ZMod n)).val_lt
  have hNonneg : 0 ≤ ((x - (cut : ZMod n)).val : ℤ) := Int.natCast_nonneg _
  change _ ≤ _ ∧ _ < _
  unfold representative
  omega

@[simp] theorem cast_representative (cut : ℤ) (x : ZMod n) :
    (representative cut x : ZMod n) = x := by
  unfold representative
  push_cast
  simp

omit [NeZero n] in
private theorem cast_injOn_cut (cut : ℤ) :
    Set.InjOn (fun a : ℤ => (a : ZMod n)) (Set.Ico (cut - n) cut) := by
  intro a ha b hb he
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp he
  have hBound : |b - a| < (n : ℤ) := by
    obtain ⟨h₁, h₂⟩ := ha
    obtain ⟨h₃, h₄⟩ := hb
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hSmall : (b - a).natAbs < (n : ℤ).natAbs := by
    rw [← Int.natCast_natAbs, Int.ofNat_lt] at hBound
    simpa using hBound
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hSmall)).symm

theorem representative_intCast (cut a : ℤ) (ha : a ∈ Set.Ico (cut - n) cut) :
    representative cut (a : ZMod n) = a :=
  cast_injOn_cut cut (representative_mem cut _) ha (cast_representative _ _)

/-- Every residue is represented once in the interval ending at the cut. -/
def representativeEquiv (cut : ℤ) : ZMod n ≃ (Set.Ico (cut - n) cut : Set ℤ) where
  toFun x := ⟨representative cut x, representative_mem cut x⟩
  invFun a := (a.val : ZMod n)
  left_inv x := cast_representative cut x
  right_inv a := Subtype.ext (representative_intCast cut a.val a.property)

omit [NeZero n] in
theorem representative_at_cut (cut : ℤ) : representative cut (cut : ZMod n) = cut - n := by
  simp [representative]

theorem representative_before_cut (cut : ℤ) : representative cut ((cut : ZMod n) - 1) = cut - 1 := by
  have hn : (0 : ℕ) < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [← Int.cast_one, ← Int.cast_sub]
  exact representative_intCast _ _ ⟨by omega, by omega⟩

theorem representative_predecessor (cut : ℤ) (x : ZMod n) (hx : x ≠ (cut : ZMod n)) :
    representative cut (x - 1) = representative cut x - 1 := by
  obtain ⟨hLower, hUpper⟩ := representative_mem cut x
  have hNe : representative cut x ≠ cut - n := by
    intro he
    apply hx
    have h := congrArg (fun a : ℤ => (a : ZMod n)) he
    simpa [cast_representative] using h
  have hMem : representative cut x - 1 ∈ Set.Ico (cut - n) cut := ⟨by omega, by omega⟩
  have h : ((representative cut x - 1 : ℤ) : ZMod n) = x - 1 := by
    simp [Int.cast_sub]
  rw [← h]
  exact representative_intCast cut _ hMem

private theorem mem_cast_image {cut : ℤ} {S : Set ℤ} (hS : S ⊆ Set.Ico (cut - n) cut) (x : ZMod n) :
    x ∈ (fun a : ℤ => (a : ZMod n)) '' S ↔ representative cut x ∈ S := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [representative_intCast cut a (hS ha)]
  · intro hx
    exact ⟨_, hx, cast_representative cut x⟩

/-- An integer flow with all already used positions strictly inside the cut interval becomes
a cyclic flow. The wrap from `cut - 1` to `cut - n` inserts one extra used column at `cut`. -/
theorem reduce_integer_flow (cut : ℤ) (usedRows usedCols : Set ℤ) (right : ℤ → Bool)
    (hFlow : BinaryFlow 1 usedRows usedCols right)
    (hRows : usedRows ⊆ Set.Ioo (cut - n) cut) (hCols : usedCols ⊆ Set.Ioo (cut - n) cut)
    (hLeft : right (cut - n) = true) (hRight : right (cut - 1) = false) :
    BinaryFlow (1 : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' usedRows)
      (insert (cut : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' usedCols))
      (right ∘ representative cut) := by
  classical
  let rowSet := (fun a : ℤ => (a : ZMod n)) '' usedRows
  let colSet := (fun a : ℤ => (a : ZMod n)) '' usedCols
  have hRow (x : ZMod n) : x ∈ rowSet ↔ representative cut x ∈ usedRows :=
    mem_cast_image (fun _ h => ⟨(hRows h).1.le, (hRows h).2⟩) x
  have hCol (x : ZMod n) : x ∈ colSet ↔ representative cut x ∈ usedCols :=
    mem_cast_image (fun _ h => ⟨(hCols h).1.le, (hCols h).2⟩) x
  have hNotRow : (cut : ZMod n) ∉ rowSet := by
    intro h
    have hr := hRows ((hRow _).mp h)
    rw [representative_at_cut] at hr
    exact hr.1.false
  have hRowInd (x : ZMod n) : indicator rowSet x = indicator usedRows (representative cut x) := by
    simp [indicator, hRow]
  have hColInd (x : ZMod n) : indicator colSet x = indicator usedCols (representative cut x) := by
    simp [indicator, hCol]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change rightWeight (right ∘ representative cut) x - rightWeight (right ∘ representative cut) (x - 1) =
      indicator (insert (cut : ZMod n) colSet) x - indicator rowSet x
    by_cases hx : x = (cut : ZMod n)
    · subst x
      simp [rightWeight, Function.comp_apply, representative_before_cut, representative_at_cut,
        indicator, hLeft, hRight, hNotRow]
    · have hInd : indicator (insert (cut : ZMod n) colSet) x = indicator colSet x := by
        simp [indicator, hx]
      rw [hInd, hRowInd, hColInd]
      simpa only [rightWeight, Function.comp_apply, representative_predecessor cut x hx] using
        hFlow.balance (representative cut x)
  · intro x hx
    exact hFlow.row _ ((hRow _).mp hx)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with he | hc
    · rw [he]
      simpa only [Function.comp_apply, representative_before_cut] using hRight
    · have hNe : x ≠ (cut : ZMod n) := by
        intro he
        have hMem := hCols ((hCol _).mp hc)
        rw [he, representative_at_cut] at hMem
        exact hMem.1.false
      simpa only [Function.comp_apply, representative_predecessor cut x hNe] using
        hFlow.col _ ((hCol _).mp hc)

/-- The finite net change to the number of ones, relative to the negative half-line. -/
noncomputable def integerCorrection (radius : ℤ) (right : ℤ → Bool) : ℤ :=
  ∑ x ∈ Finset.Icc (-radius) radius, (rightWeight right x - if x < 0 then 1 else 0)

/-- Moving the cut changes the number of one-rows by exactly the corresponding unit slope. -/
theorem cyclic_count_of_integer_tail (cut radius : ℤ) (right : ℤ → Bool)
    (hRadius : 0 ≤ radius) (hLo : cut - n ≤ -radius) (hHi : radius < cut)
    (hLeft : ∀ x < -radius, right x = true) (hRight : ∀ x > radius, right x = false) :
    (∑ x : ZMod n, rightWeight (right ∘ representative cut) x) =
      (n : ℤ) - cut + integerCorrection radius right := by
  classical
  let s := Finset.Ico (cut - n) cut
  let t := Finset.Icc (-radius) radius
  let e := representativeEquiv (n := n) cut
  let : Fintype (Set.Ico (cut - n) cut : Set ℤ) := Fintype.ofFinset s fun _ => Finset.mem_Ico
  have hReindex : (∑ x : ZMod n, rightWeight (right ∘ representative cut) x) = ∑ a ∈ s, rightWeight right a := by
    have h := Equiv.sum_comp e (fun a => rightWeight right a.val)
    change (∑ x : ZMod n, rightWeight (right ∘ representative cut) x) = _ at h
    exact h.trans (Finset.sum_subtype s (fun _ => Finset.mem_Ico) (rightWeight right)).symm
  let baseline (x : ℤ) : ℤ := if x < 0 then 1 else 0
  have hCountBaseline : (∑ a ∈ s, baseline a) = (n : ℤ) - cut := by
    have hFilt : s.filter (fun x => x < 0) = Finset.Ico (cut - n) 0 := by
      ext x
      simp only [s, Finset.mem_filter, Finset.mem_Ico]
      omega
    simp only [baseline]
    rw [← Finset.sum_filter, hFilt, Finset.sum_const, nsmul_eq_mul, mul_one,
      Int.card_Ico_of_le (cut - n) 0 (by omega)]
    omega
  have hSub : t ⊆ s := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hx
    exact Finset.mem_Ico.mpr ⟨hLo.trans h₁, h₂.trans_lt hHi⟩
  have hDiff : (∑ a ∈ s, (rightWeight right a - baseline a)) = integerCorrection radius right := by
    apply (Finset.sum_subset hSub ?_).symm
    intro x _ hx
    have hAway : x < -radius ∨ radius < x := by
      have h : ¬(-radius ≤ x ∧ x ≤ radius) := fun hx' => hx (Finset.mem_Icc.mpr hx')
      omega
    rcases hAway with h | h
    · have hlt : x < 0 := by omega
      simp [rightWeight, hLeft x h, baseline, hlt]
    · have hGe : ¬x < 0 := by omega
      simp [rightWeight, hRight x h, baseline, hGe]
  rw [Finset.sum_sub_distrib, hCountBaseline] at hDiff
  rw [hReindex]
  omega

end Lax902677Proofs.TwoShift

end

/-! ## Two Hub Integer -/

section

/-! Integer seeds and extensions for the bounded two-hub construction. -/

namespace Lax902677Proofs.TwoShift

/-- A row set with its least label omitted from the colours has a half-line flow. -/
theorem integer_flow_of_least_gap (usedRows : Set ℤ) (z : ℤ) (hz : z ∈ usedRows)
    (hLeast : ∀ w ∈ usedRows, z ≤ w) :
    BinaryFlow (1 : ℤ) usedRows (usedRows \ {z}) (fun x => decide (x < z)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hRow : x ∈ usedRows
    · have hLe := hLeast _ hRow
      by_cases he : x = z
      · subst x
        simp [rightWeight, indicator, hz]
      · have hNear : z ≤ x - 1 := by omega
        simp [rightWeight, indicator, hRow, he, not_lt.mpr hLe, not_lt.mpr hNear]
    · by_cases he : x < z
      · have hEarlier : x - 1 < z := by omega
        simp [rightWeight, indicator, hRow, he, hEarlier]
      · have hNe : x ≠ z := fun h => hRow (h.symm ▸ hz)
        have hNear : z ≤ x - 1 := by omega
        simp [rightWeight, indicator, hRow, he, not_lt.mpr hNear]
  · intro x h
    exact decide_eq_false (not_lt.mpr (hLeast x h))
  · intro x h
    have hLe := hLeast x h.1
    have hNe : x ≠ z := h.2
    exact decide_eq_false (by omega)

/-- The short path with the two extra leaves attached at its second hub. -/
theorem short_integer_flow :
    BinaryFlow (1 : ℤ) ({0, 2, 1, -2, 3} : Set ℤ) ({2, 3, -1, 1} : Set ℤ)
      (fun x => decide (x < -2 ∨ x = -1)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases h₁ : x < -2 ∨ x = -1 <;> by_cases h₂ : x - 1 < -2 ∨ x - 1 = -1 <;>
      by_cases h₃ : x = 2 ∨ x = 3 ∨ x = -1 ∨ x = 1 <;>
      by_cases h₄ : x = 0 ∨ x = 2 ∨ x = 1 ∨ x = -2 ∨ x = 3 <;>
      simp only [rightWeight, indicator, Set.mem_insert_iff, Set.mem_singleton_iff,
        h₁, h₂, h₃, h₄, decide_true, decide_false, ite_true, ite_false, Bool.toNat_true, Bool.toNat_false] <;> omega
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    apply decide_eq_false
    omega
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    apply decide_eq_false
    omega

theorem integer_progression (start : ℤ) (length : ℕ) :
    progression start (1 : ℤ) length = Set.Ico start (start + length) := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [nsmul_one]
    exact ⟨by omega, by omega⟩
  · rintro ⟨ha, hb⟩
    refine ⟨(x - start).toNat, by omega, ?_⟩
    rw [nsmul_one, Int.toNat_of_nonneg (by omega : 0 ≤ x - start)]
    omega

theorem integer_progression_injective (start : ℤ) (length : ℕ) :
    Set.InjOn (fun i : ℕ => start + i • (1 : ℤ)) (Set.Iic length) := by
  intro i _ j _ h
  simp only [nsmul_one] at h
  omega

/-- Insert a positive shift at a fresh interval in the one-run. -/
theorem integer_clear_interval {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (hFlow : BinaryFlow 1 usedRows usedCols right) (start d : ℤ) (hd : 0 < d)
    (hFresh : ∀ x ∈ Set.Icc start (start + d), x ∉ usedRows ∧ x ∉ usedCols)
    (hOne : ∀ x ∈ Set.Ico start (start + d), right x = true) :
    BinaryFlow 1 (insert start usedRows) (insert (start + d) usedCols)
      (changeRun (Set.Ico start (start + d)) false right) := by
  have hNat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hClosed : Set.Ico start (start + (d.toNat + 1 : ℕ)) = Set.Icc start (start + d) := by
    ext x
    simp only [Set.mem_Ico, Set.mem_Icc, Nat.cast_add, Nat.cast_one, hNat]
    omega
  have h := clear_one_run hFlow (start := start) (length := d.toNat) (by omega)
    (integer_progression_injective start _) (by simpa only [integer_progression, hClosed] using hFresh)
    (by simpa only [integer_progression, hNat] using hOne)
  simpa only [nsmul_one, integer_progression, hNat] using h

/-- Insert a negative shift at a fresh interval in the zero-run. -/
theorem integer_fill_interval {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (hFlow : BinaryFlow 1 usedRows usedCols right) (start d : ℤ) (hd : 0 < d)
    (hFresh : ∀ x ∈ Set.Icc start (start + d), x ∉ usedRows ∧ x ∉ usedCols)
    (hZero : ∀ x ∈ Set.Icc start (start + d), right x = false) :
    BinaryFlow 1 (insert (start + d) usedRows) (insert start usedCols)
      (changeRun (Set.Ico start (start + d)) true right) := by
  have hNat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd.le
  have hClosed : Set.Ico start (start + (d.toNat + 1 : ℕ)) = Set.Icc start (start + d) := by
    ext x
    simp only [Set.mem_Ico, Set.mem_Icc, Nat.cast_add, Nat.cast_one, hNat]
    omega
  have h := fill_zero_run hFlow (start := start) (length := d.toNat) (by omega)
    (integer_progression_injective start _) (by simpa only [integer_progression, hClosed] using hFresh)
    (by simpa only [integer_progression, hClosed] using hZero)
  simpa only [nsmul_one, integer_progression, hNat] using h

/-- The integer allocation has one constant run on each side of its already used positions. -/
structure BoundedIntegerFlow (bound : ℤ) (usedRows usedCols : Set ℤ) (right : ℤ → Bool) : Prop where
  flow : BinaryFlow 1 usedRows usedCols right
  rows : usedRows ⊆ Set.Icc (-bound) bound
  cols : usedCols ⊆ Set.Icc (-bound) bound
  left : ∀ x < -bound, right x = true
  rightmost : ∀ x > bound, right x = false

theorem BoundedIntegerFlow.enlarge {bound cap : ℤ} {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (h : BoundedIntegerFlow bound usedRows usedCols right) (hCap : bound ≤ cap) :
    BoundedIntegerFlow cap usedRows usedCols right := by
  refine ⟨h.flow, ?_, ?_, fun x hx => h.left x (by omega), fun x hx => h.rightmost x (by omega)⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := h.rows hx
    exact ⟨by omega, by omega⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := h.cols hx
    exact ⟨by omega, by omega⟩

private theorem extend_bounded_flow {bound cap x y : ℤ} {usedRows usedCols : Set ℤ} {right next : ℤ → Bool}
    (h : BoundedIntegerFlow bound usedRows usedCols right) (hCap : bound ≤ cap)
    (hX : x ∈ Set.Icc (-cap) cap) (hY : y ∈ Set.Icc (-cap) cap)
    (hFlow : BinaryFlow 1 (insert x usedRows) (insert y usedCols) next)
    (hAgree : ∀ a, a ∉ Set.Icc (-cap) cap → next a = right a) :
    BoundedIntegerFlow cap (insert x usedRows) (insert y usedCols) next := by
  have h' := h.enlarge hCap
  refine ⟨hFlow, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hX
    · exact h'.rows hw
  · intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hY
    · exact h'.cols hw
  · intro w hw
    rw [hAgree w (fun hm => (not_lt_of_ge hm.1) hw)]
    exact h'.left w hw
  · intro w hw
    rw [hAgree w (fun hm => (not_lt_of_ge hm.2) hw)]
    exact h'.rightmost w hw

/-- Each new vertex can be given a fresh row with the prescribed parent shift. The two runs
outside the occupied interval remain available, with a linear increase in radius. -/
theorem BoundedIntegerFlow.insert_shift {bound P s : ℤ} {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (h : BoundedIntegerFlow bound usedRows usedCols right) (hBound : 0 ≤ bound) (hShift : |s| ≤ P) :
    ∃ x : ℤ, ∃ next : ℤ → Bool, x ∉ usedRows ∧ x + s ∉ usedCols ∧
      BoundedIntegerFlow (bound + P + 2) (insert x usedRows) (insert (x + s) usedCols) next := by
  classical
  obtain ⟨hNegP, hPosP⟩ := abs_le.mp hShift
  have hP : 0 ≤ P := (abs_nonneg s).trans hShift
  let cap := bound + P + 2
  have hCap : bound ≤ cap := by dsimp [cap]; omega
  have hFresh (w : ℤ) (hw : w < -bound ∨ bound < w) : w ∉ usedRows ∧ w ∉ usedCols := by
    refine ⟨fun hr => ?_, fun hc => ?_⟩
    · obtain ⟨h₁,h₂⟩ := h.rows hr
      omega
    · obtain ⟨h₁,h₂⟩ := h.cols hc
      omega
  rcases lt_trichotomy 0 s with hPos | rfl | hNeg
  · let x := -bound - 1 - s
    have hFreshInterval (w : ℤ) (hw : w ∈ Set.Icc x (x + s)) : w ∉ usedRows ∧ w ∉ usedCols := by
      have hw' := hw.2
      exact hFresh w (Or.inl (by dsimp [x] at hw'; omega))
    have hx : x ∈ Set.Icc (-cap) cap := by dsimp [x, cap]; exact ⟨by omega, by omega⟩
    have hy : x + s ∈ Set.Icc (-cap) cap := by dsimp [x, cap]; exact ⟨by omega, by omega⟩
    let next := changeRun (Set.Ico x (x + s)) false right
    have hFlow := integer_clear_interval h.flow x s hPos hFreshInterval (by
      intro w hw
      have hw' := hw.2
      exact h.left w (by dsimp [x] at hw'; omega))
    refine ⟨x, next, (hFreshInterval _ ⟨le_rfl, by omega⟩).1,
      (hFreshInterval _ ⟨by omega, le_rfl⟩).2, extend_bounded_flow h hCap hx hy hFlow ?_⟩
    intro w hw
    have hOutside : w ∉ Set.Ico x (x + s) := fun he => hw
      ⟨hx.1.trans he.1, he.2.le.trans hy.2⟩
    simp [next, changeRun, hOutside]
  · let x := bound + 2
    have hOutside : bound < x := by dsimp [x]; omega
    have hx : x ∈ Set.Icc (-cap) cap := by dsimp [x, cap]; exact ⟨by omega, by omega⟩
    have hFlow := insert_coincident h.flow (hFresh x (Or.inr hOutside)).1 (hFresh x (Or.inr hOutside)).2
      (h.rightmost _ hOutside) (h.rightmost _ (by dsimp [x]; omega))
    refine ⟨x, right, (hFresh _ (Or.inr hOutside)).1, ?_, ?_⟩
    · simpa only [add_zero] using (hFresh x (Or.inr hOutside)).2
    · simpa only [add_zero] using extend_bounded_flow h hCap hx hx hFlow (fun _ _ => rfl)
  · let start := bound + 2
    let x := start - s
    have hEq : x + s = start := sub_add_cancel _ _
    have hFreshInterval (w : ℤ) (hw : w ∈ Set.Icc start (start + (-s))) : w ∉ usedRows ∧ w ∉ usedCols := by
      have hw' := hw.1
      exact hFresh w (Or.inr (by dsimp [start] at hw'; omega))
    have hx : x ∈ Set.Icc (-cap) cap := by dsimp [x, start, cap]; exact ⟨by omega, by omega⟩
    have hy : start ∈ Set.Icc (-cap) cap := by dsimp [start, cap]; exact ⟨by omega, by omega⟩
    have hStartEnd : start + (-s) = x := by simp [x, sub_eq_add_neg]
    let next := changeRun (Set.Ico start (start + (-s))) true right
    have hFlow := integer_fill_interval h.flow start (-s) (by omega) hFreshInterval (by
      intro w hw
      have hw' := hw.1
      exact h.rightmost w (by dsimp [start] at hw'; omega))
    rw [hStartEnd] at hFlow
    refine ⟨x, next, ?_, ?_, ?_⟩
    · exact (hFresh _ (Or.inr (by dsimp [x, start]; omega))).1
    · rw [hEq]
      exact (hFresh _ (Or.inr (by dsimp [start]; omega))).2
    · rw [hEq]
      refine extend_bounded_flow h hCap hx hy (by simpa only [next, hStartEnd] using hFlow) ?_
      intro w hw
      have hOutside : w ∉ Set.Ico start (start + (-s)) := by
        intro he
        have hWe := he.2
        rw [hStartEnd] at hWe
        exact hw ⟨hy.1.trans he.1, hWe.le.trans hx.2⟩
      simp [next, changeRun, hOutside]

/-- Replace a first edge of colour `a` by three edges, retaining colour `a` and adding the
two rows and two colours needed for `0, 4M, a - 4M, a`. -/
theorem BoundedIntegerFlow.lengthen_first_edge {M a : ℤ} {usedRows usedCols : Set ℤ} {right : ℤ → Bool}
    (h : BoundedIntegerFlow M usedRows usedCols right) (hA : 0 < a) (ha : a ≤ M) :
    let u := 4 * M
    let start := a - u
    let next := changeRun (Set.Ico start (start + a)) false right
    u ∉ usedRows ∧ u ∉ usedCols ∧ start ∉ usedRows ∧ start + a ∉ usedCols ∧
      BoundedIntegerFlow (4 * M) (insert start (insert u usedRows)) (insert (start + a) (insert u usedCols)) next := by
  classical
  let u := 4 * M
  let start := a - u
  have hM : 1 ≤ M := by omega
  have hCap : M ≤ u := by dsimp [u]; omega
  have hU : M < u := by dsimp [u]; omega
  have hUPrev : M < u - 1 := by dsimp [u]; omega
  have hUR : u ∉ usedRows := fun hu => (not_le_of_gt hU) (h.rows hu).2
  have hUC : u ∉ usedCols := fun hu => (not_le_of_gt hU) (h.cols hu).2
  have hBelow (x : ℤ) (hx : x ≤ start + a) : x < -M := by dsimp [start, u] at hx; omega
  have hStartR : start ∉ usedRows := fun hs =>
    (not_lt_of_ge (h.rows hs).1) (hBelow _ (by omega))
  have hFinishC : start + a ∉ usedCols := fun hs =>
    (not_lt_of_ge (h.cols hs).1) (hBelow _ le_rfl)
  have hFirst := insert_coincident h.flow hUR hUC (h.rightmost _ hU) (h.rightmost _ hUPrev)
  have hFresh (x : ℤ) (hx : x ∈ Set.Icc start (start + a)) :
      x ∉ insert u usedRows ∧ x ∉ insert u usedCols := by
    have hb := hBelow x hx.2
    have hNe : x ≠ u := by omega
    simp only [Set.mem_insert_iff, not_or]
    exact ⟨⟨hNe, fun hr => (not_lt_of_ge (h.rows hr).1) hb⟩,
      ⟨hNe, fun hc => (not_lt_of_ge (h.cols hc).1) hb⟩⟩
  have hSecond := integer_clear_interval hFirst start a hA hFresh
    (fun x hx => h.left x (hBelow _ hx.2.le))
  have hUbound : u ∈ Set.Icc (-u) u := ⟨by dsimp [u]; omega, le_rfl⟩
  have firstFlow : BoundedIntegerFlow u (insert u usedRows) (insert u usedCols) right :=
    extend_bounded_flow h hCap hUbound hUbound hFirst (fun _ _ => rfl)
  have hStart : start ∈ Set.Icc (-u) u := by dsimp [start, u]; exact ⟨by omega, by omega⟩
  have hFinish : start + a ∈ Set.Icc (-u) u := by dsimp [start, u]; exact ⟨by omega, by omega⟩
  refine ⟨hUR, hUC, hStartR, hFinishC, extend_bounded_flow firstFlow le_rfl hStart hFinish hSecond ?_⟩
  intro x hx
  have hOutside : x ∉ Set.Ico start (start + a) := fun he => hx
    ⟨hStart.1.trans he.1, he.2.le.trans hFinish.2⟩
  change changeRun (Set.Ico start (start + a)) false right x = right x
  rw [changeRun, if_neg hOutside]

end Lax902677Proofs.TwoShift

end

/-! ## Two Hub Seeds -/

section

/-! Seed flow labellings for the paths and short branch configurations at two hubs. -/

namespace Lax902677Proofs.TwoShift

def pathColours : List ℤ → List ℤ
  | u :: v :: tail => (u + v) :: pathColours (v :: tail)
  | _ => []

def sites (xs : List ℤ) : Set ℤ := {x | x ∈ xs}

theorem sites_insert (x : ℤ) (xs : List ℤ) : sites (x :: xs) = insert x (sites xs) := by
  ext y
  simp [sites]

structure HubPathSeed (order : ℕ) (extraRows extraCols : List ℤ) where
  second : ℤ
  tail : List ℤ
  second_pos : 0 < second
  order_eq : tail.length + 2 = order
  endpoint : (second :: tail).getLast? = some 1
  radius : ℤ
  radius_pos : 0 < radius
  direction : ℤ → Bool
  rows_nodup : ((0 :: second :: tail) ++ extraRows).Nodup
  cols_nodup : (pathColours (0 :: second :: tail) ++ extraCols).Nodup
  flow : BoundedIntegerFlow radius (sites ((0 :: second :: tail) ++ extraRows))
    (sites (pathColours (0 :: second :: tail) ++ extraCols)) direction

namespace HubPathSeed

variable {k : ℕ} {extraRows extraCols : List ℤ}

noncomputable def lengthen (seed : HubPathSeed k extraRows extraCols) : HubPathSeed (k + 2) extraRows extraCols := by
  let a := seed.second
  let u := 4 * seed.radius
  let l := a - u
  let next := changeRun (Set.Ico l (l + a)) false seed.direction
  have ha : a ∈ sites ((0 :: seed.second :: seed.tail) ++ extraRows) := by simp [a, sites]
  -- Projections keep the new radius independent of case analysis on the proof.
  have step := seed.flow.lengthen_first_edge seed.second_pos (seed.flow.rows ha).2
  have hU := step.1
  have hUC := step.2.1
  have hL := step.2.2.1
  have hLC := step.2.2.2.1
  have hFlow := step.2.2.2.2
  have hRPerm : ((0 :: u :: l :: a :: seed.tail) ++ extraRows).Perm
      (l :: u :: ((0 :: a :: seed.tail) ++ extraRows)) := by
    simp only [List.cons_append]
    exact (List.Perm.swap u 0 _).trans (((List.Perm.swap l 0 _).cons u).trans (List.Perm.swap l u _))
  have hCPerm : (pathColours (0 :: u :: l :: a :: seed.tail) ++ extraCols).Perm
      ((l + a) :: u :: (pathColours (0 :: a :: seed.tail) ++ extraCols)) := by
    simp only [pathColours, zero_add, List.cons_append]
    have hu : u + l = a := by unfold l; omega
    rw [hu]
    exact ((List.Perm.swap (l + a) a _).cons u).trans (List.Perm.swap (l + a) u _)
  have hRows : sites ((0 :: u :: l :: a :: seed.tail) ++ extraRows) =
      insert l (insert u (sites ((0 :: a :: seed.tail) ++ extraRows))) := by
    rw [← sites_insert, ← sites_insert]
    exact Set.ext fun _ => hRPerm.mem_iff
  have hCols : sites (pathColours (0 :: u :: l :: a :: seed.tail) ++ extraCols) =
      insert (l + a) (insert u (sites (pathColours (0 :: a :: seed.tail) ++ extraCols))) := by
    rw [← sites_insert, ← sites_insert]
    exact Set.ext fun _ => hCPerm.mem_iff
  have hRNe : l ≠ u := by
    have haM := (seed.flow.rows ha).2
    have hM := seed.radius_pos
    unfold l u a at *
    omega
  have hCNe : l + a ≠ u := by
    have haM := (seed.flow.rows ha).2
    have hM := seed.radius_pos
    unfold l u a at *
    omega
  refine ⟨u, l :: a :: seed.tail, by have h := seed.radius_pos; dsimp [u]; omega, ?_, ?_, u,
    by have h := seed.radius_pos; dsimp [u]; omega, next, ?_, ?_, ?_⟩
  · have h := seed.order_eq
    simp only [List.length_cons]
    omega
  · simpa [List.getLast?_cons] using seed.endpoint
  · apply hRPerm.nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨(fun hm => (List.mem_cons.mp hm).elim hRNe hL),
      List.nodup_cons.mpr ⟨hU, seed.rows_nodup⟩⟩
  · apply hCPerm.nodup_iff.mpr
    exact List.nodup_cons.mpr ⟨(fun hm => (List.mem_cons.mp hm).elim hCNe hLC),
      List.nodup_cons.mpr ⟨hUC, seed.cols_nodup⟩⟩
  · rw [hRows, hCols]
    exact hFlow

end HubPathSeed

theorem bounded_of_gap_lists (values colours : List ℤ) (z M : ℤ)
    (hLeast : ∀ x ∈ values, z ≤ x) (hz : z ∈ values)
    (hColours : sites colours = sites values \ {z})
    (hValues : ∀ x ∈ values, x ∈ Set.Icc (-M) M) :
    BoundedIntegerFlow M (sites values) (sites colours) (fun x => decide (x < z)) := by
  have hzBound := hValues z hz
  refine ⟨?_, hValues, ?_, ?_, ?_⟩
  · rw [hColours]
    exact integer_flow_of_least_gap _ _ hz hLeast
  · intro x hx
    rw [hColours] at hx
    exact hValues x hx.1
  · intro x hx
    exact decide_eq_true (hx.trans_le hzBound.1)
  · intro x hx
    exact decide_eq_false (not_lt.mpr (hzBound.2.trans hx.le))

def edge_seed : HubPathSeed 2 [] [] := by
  refine ⟨1, [], by decide, rfl, rfl, 1, by decide, fun x => decide (x < 0), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ 0 1
    · simp
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -1 ≤ x ∧ x ≤ 1; omega

def six_edge_seed : HubPathSeed 7 [] [] := by
  refine ⟨2, [-1, 4, -4, 3, 1], by decide, rfl, rfl, 4, by decide, fun x => decide (x < -4), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ (-4) 4
    · intro x hx; simp at hx; omega
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -4 ≤ x ∧ x ≤ 4; omega

def midpoint_two_edge_seed : HubPathSeed 3 [-2, 3] [0, 1] := by
  refine ⟨2, [1], by decide, rfl, rfl, 3, by decide, fun x => decide (x < -2), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ (-2) 3
    · intro x hx; simp at hx; omega
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -3 ≤ x ∧ x ≤ 3; omega

def endpoint_two_edge_seed : HubPathSeed 3 [-2, 3] [-1, 1] := by
  refine ⟨2, [1], by decide, rfl, rfl, 3, by decide, fun x => decide (x < -2 ∨ x = -1), ?_, ?_, ?_⟩
  · decide
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hR : sites ([0, 2, 1] ++ [-2, 3]) = ({0, 2, 1, -2, 3} : Set ℤ) := by ext x; simp [sites]
      have hC : sites (pathColours [0, 2, 1] ++ [-1, 1]) = ({2, 3, -1, 1} : Set ℤ) := by
        ext x; simp [sites, pathColours]
      exact hR.symm ▸ hC.symm ▸ short_integer_flow
    · intro x hx; simp [sites] at hx; change -3 ≤ x ∧ x ≤ 3; omega
    · intro x hx; simp [sites, pathColours] at hx; change -3 ≤ x ∧ x ≤ 3; omega
    · intro x hx; exact decide_eq_true (Or.inl (by omega))
    · intro x hx; exact decide_eq_false (by omega)

def midpoint_four_edge_seed : HubPathSeed 5 [3] [1] := by
  refine ⟨4, [-2, 2, 1], by decide, rfl, rfl, 4, by decide, fun x => decide (x < -2), ?_, ?_, ?_⟩
  · decide
  · decide
  · apply bounded_of_gap_lists _ _ (-2) 4
    · intro x hx; simp at hx; omega
    · decide
    · ext x; simp [sites, pathColours]; omega
    · intro x hx; simp at hx; change -4 ≤ x ∧ x ≤ 4; omega

end Lax902677Proofs.TwoShift

end
