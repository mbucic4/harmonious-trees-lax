import Lax902677Proofs.ShallowBranches

/-!
The final two explicit rooted configurations. Alternating-extreme forests use parent-before-child slots.
-/

namespace Lax902677Proofs.RemainingRooted

open Lax902677Proofs.RootedChains Lax902677Proofs.ShallowBranches

theorem negative_chain_data (input : Int) (shifts : List Int) (hn : ∀ a ∈ shifts, a < 0) :
    output Int.add input shifts ≤ input ∧ (labels Int.add input shifts).Nodup ∧
      ∀ a ∈ labels Int.add input shifts, output Int.add input shifts < a ∧ a ≤ input := by
  induction shifts generalizing input with
  | nil => simp [output, labels]
  | cons a rest ih =>
    obtain ⟨ho, hnd, hrows⟩ := ih (input + a) (fun q hq => hn q (List.mem_cons_of_mem _ hq))
    have ha := hn a (by simp)
    change output Int.add (input + a) rest ≤ input ∧
      (input :: labels Int.add (input + a) rest).Nodup ∧
      ∀ q ∈ input :: labels Int.add (input + a) rest, output Int.add (input + a) rest < q ∧ q ≤ input
    refine ⟨by omega, List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro hm
      have h := (hrows input hm).2
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨by omega, Int.le_refl _⟩
      · obtain ⟨h₁, h₂⟩ := hrows q hq
        exact ⟨h₁, by omega⟩

theorem output_replicate_int (input shift : Int) (k : Nat) :
    output Int.add input (List.replicate k shift) = input + (k : Int) * shift := by
  induction k generalizing input with
  | zero => simp [output]
  | succ k ih => simp only [List.replicate_succ, output, ih, Int.natCast_succ]; grind

/-- The one-child-side configuration. The forest at `c,d` and the side
branches at `v` are scheduled together using the initial labels `2,-2,1`.
The two root zeros contribute just one entry to `distinctLabels`. -/
theorem remaining_one_child (plan : List Nat) (hplan : ValidSlots 3 plan) (r t : Nat) :
    let run := extremeRun 2 2 [2, -2, 1] plan
    let B := run.depth + 1
    let a := -B - 2
    let b := -B
    let u := run.high + (r + 1 : Nat) * (B + 2) + (t : Int) * B
    let pre := u + a
    let shifts := List.replicate r a ++ List.replicate t b
    let distinctLabels := [0, u, a, b, 1, 2, -2] ++ (run.rows ++ labels Int.add pre shifts)
    let edgeColours := [0, u, b - 2, a + 2, 1] ++
      ((pre :: colours Int.add pre shifts) ++ ((1 + b) :: run.colours))
    distinctLabels.Nodup ∧ edgeColours.Perm distinctLabels := by
  let run := extremeRun 2 2 [2, -2, 1] plan
  let B := run.depth + 1
  let a := -B - 2
  let b := -B
  let u := run.high + (r + 1 : Nat) * (B + 2) + (t : Int) * B
  let pre := u + a
  let shifts := List.replicate r a ++ List.replicate t b
  have hi : ∀ v ∈ ([2, -2, 1] : List Int), v ≠ 0 ∧ -(2 : Int) ≤ v ∧ v ≤ 2 := by
    intro v hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  obtain ⟨hA, hD, hrun, hrange, hperm⟩ := extreme_run_data 2 2 [2, -2, 1] plan
    (by decide) (by decide) (by decide) hi hplan
  change 2 ≤ run.high at hA
  change 2 ≤ run.depth at hD
  change ([2, -2, 1] ++ run.rows).Nodup at hrun
  change ∀ v ∈ [2, -2, 1] ++ run.rows, v ≠ 0 ∧ -run.depth ≤ v ∧ v ≤ run.high at hrange
  have ha : a < -run.depth := by dsimp [a, B]; omega
  have hb : b < -run.depth := by dsimp [b, B]; omega
  have hba : a < b := by dsimp [a, b]; omega
  have hnegative : ∀ q ∈ shifts, q < 0 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have he := List.eq_of_mem_replicate hq
      omega
    · have he := List.eq_of_mem_replicate hq
      omega
  have hterminal : output Int.add pre shifts = run.high := by
    simp only [shifts, chain_output_append, output_replicate_int, pre, u, a, b, Int.natCast_succ]
    grind
  obtain ⟨hp, hLeafNth, hLeafRange⟩ := negative_chain_data pre shifts hnegative
  rw [hterminal] at hp hLeafRange
  have hPre : pre < u := by dsimp [pre]; omega
  have hU : run.high < u := by omega
  have hzero : 0 < u := by omega
  have hOld : ([1, 2, -2] ++ run.rows).Nodup := by
    have hmove : ([2, -2, 1] ++ run.rows).Perm ([1, 2, -2] ++ run.rows) :=
      List.perm_middle (a := (1 : Int)) (l₁ := [2, -2]) (l₂ := run.rows)
    exact hmove.nodup hrun
  have hOldRange (q : Int) (hq : q ∈ [1, 2, -2] ++ run.rows) : q ≠ 0 ∧ -run.depth ≤ q ∧ q ≤ run.high := by
    have hmove : ([2, -2, 1] ++ run.rows).Perm ([1, 2, -2] ++ run.rows) :=
      List.perm_middle (a := (1 : Int)) (l₁ := [2, -2]) (l₂ := run.rows)
    exact hrange _ (hmove.mem_iff.mpr hq)
  have hBlock : (([1, 2, -2] ++ run.rows) ++ labels Int.add pre shifts).Nodup := by
    rw [List.nodup_append]
    refine ⟨hOld, hLeafNth, ?_⟩
    intro q hq v hv he
    have hq' := (hOldRange q hq).2.2
    have hv' := (hLeafRange v hv).1
    omega
  have hPrefix : ([0, u, a, b] : List Int).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact Int.ne_of_lt hzero
    · exact (Int.ne_of_lt (show a < 0 by omega)).symm
    · exact (Int.ne_of_lt (show b < 0 by omega)).symm
    · exact (Int.ne_of_lt (show a < u by omega)).symm
    · exact (Int.ne_of_lt (show b < u by omega)).symm
    · exact ⟨Int.ne_of_lt hba, not_false⟩
  have hnd : ([0, u, a, b, 1, 2, -2] ++ (run.rows ++ labels Int.add pre shifts)).Nodup := by
    change ([0, u, a, b] ++ ([1, 2, -2] ++ (run.rows ++ labels Int.add pre shifts))).Nodup
    rw [← List.append_assoc [1, 2, -2], List.nodup_append]
    refine ⟨hPrefix, hBlock, ?_⟩
    intro q hq v hv he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨hnz, hlo, hhi⟩ := hOldRange v hv
      rcases hq with rfl | rfl | rfl | rfl <;> omega
    · obtain ⟨hlo, hhi⟩ := hLeafRange v hv
      rcases hq with rfl | rfl | rfl | rfl <;> omega
  refine ⟨hnd, ?_⟩
  change ([0, u, b - 2, a + 2, 1] ++ ((pre :: colours Int.add pre shifts) ++ ((1 + b) :: run.colours))).Perm _
  rw [show b - 2 = a from rfl, show a + 2 = b by dsimp [a, b]; omega]
  have hBalance := chain_balance Int.add pre shifts
  rw [hterminal] at hBalance
  have hEnd : 1 + b = -run.depth := by dsimp [b, B]; omega
  rw [hBalance, hEnd]
  have hmove : ((labels Int.add pre shifts ++ [run.high]) ++ (-run.depth :: run.colours)).Perm
      ((run.high :: -run.depth :: run.colours) ++ labels Int.add pre shifts) := by
    rw [List.append_assoc]
    exact List.perm_append_comm
  exact ((hmove.trans (hperm.symm.append_right (labels Int.add pre shifts))).append_left [0, u, a, b, 1])

/-! The two-child case, using twice the `(Z,Y)` coefficients. -/

def pairMultiple (k : Nat) (shift : LinearCoeff) : LinearCoeff := ((k : Int) * shift.1, (k : Int) * shift.2)

theorem output_replicate_pair (input shift : LinearCoeff) (k : Nat) :
    output addPair input (List.replicate k shift) = addPair input (pairMultiple k shift) := by
  induction k generalizing input with
  | zero => simp [output, addPair, pairMultiple]
  | succ k ih =>
    simp only [List.replicate_succ, output, ih, addPair, pairMultiple]
    apply Prod.ext <;> dsimp <;> grind

theorem labels_replicate_pair (input shift : LinearCoeff) (k : Nat) :
    labels addPair input (List.replicate k shift) =
      (List.range k).map (fun i => addPair input (pairMultiple i shift)) := by
  induction k generalizing input with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, labels, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h (i : Nat) : addPair (addPair input shift) (pairMultiple i shift) =
        addPair input (pairMultiple i.succ shift) := by
      apply Prod.ext <;> simp [addPair, pairMultiple, Int.natCast_succ] <;> grind
    simp only [Function.comp_def, h]
    simp [addPair, pairMultiple]

def pairA : LinearCoeff := (0, -2)
def pairB : LinearCoeff := (2, -2)
def standardU (D : Int) : LinearCoeff := (-D, 1)
def standardV (C : Int) (r t : Nat) : LinearCoeff := (C - (t : Int) - 1, (r : Int) + t + 1)

def standardAShifts (D : Int) : List LinearCoeff := [standardU D, standardU D]
def standardBShifts (C : Int) (r t : Nat) : List LinearCoeff :=
  [standardV C r t, standardV C r t] ++ (List.replicate t pairB ++ List.replicate r pairA)

def standardTail (C : Int) (r t : Nat) : List LinearCoeff :=
  ((List.range t).map (fun i : Nat => (2 * (C - (t : Int) + i), 2 * ((r : Int) + t - i)))) ++
    ((List.range r).map (fun i : Nat => (2 * C, 2 * ((r : Int) - i))))

theorem standard_a_output (D : Int) : output addPair pairA (standardAShifts D) = (-2 * D, 0) := by
  simp [output, addPair, pairA, standardAShifts, standardU]
  omega

theorem standard_b_output (C : Int) (r t : Nat) :
    output addPair pairB (standardBShifts C r t) = (2 * C, 0) := by
  rw [standardBShifts, chain_output_append, chain_output_append, output_replicate_pair, output_replicate_pair]
  apply Prod.ext <;> simp [pairA, pairB, standardV, addPair, pairMultiple, output] <;> omega

theorem standard_a_rows (D : Int) : labels addPair pairA (standardAShifts D) = [pairA, (-D, -1)] := by
  simp [standardAShifts, labels, addPair, pairA, standardU]

theorem standard_b_rows (C : Int) (r t : Nat) :
    labels addPair pairB (standardBShifts C r t) =
      pairB :: addPair pairB (standardV C r t) :: standardTail C r t := by
  rw [standardBShifts, chain_labels_append, chain_labels_append,
    labels_replicate_pair, labels_replicate_pair, output_replicate_pair]
  simp only [labels, output, List.cons_append, List.nil_append, List.cons.injEq, true_and]
  unfold standardTail
  congr 1
  · congr 1
    funext i
    apply Prod.ext <;> simp [standardV, pairB, addPair, pairMultiple] <;> omega
  · congr 1
    funext i
    apply Prod.ext <;> simp [standardV, pairB, pairA, addPair, pairMultiple] <;> omega

theorem standard_tail_data (C : Int) (r t : Nat) :
    (standardTail C r t).Nodup ∧
      ∀ u ∈ standardTail C r t, ∃ h : Nat,
        0 < h ∧ h ≤ r + t ∧ u.2 = 2 * (h : Int) ∧ (h ≤ r → u.1 = 2 * C) := by
  let high (i : Nat) : LinearCoeff := (2 * (C - (t : Int) + i), 2 * ((r : Int) + t - i))
  let low (i : Nat) : LinearCoeff := (2 * C, 2 * ((r : Int) - i))
  have highHeight {i : Nat} (hi : i < t) : ∃ h : Nat, 0 < h ∧ h ≤ r + t ∧
      (high i).2 = 2 * (h : Int) ∧ r < h := by
    refine ⟨r + t - i, by omega, by omega, ?_, by omega⟩
    change 2 * ((r : Int) + t - i) = 2 * ((r + t - i : Nat) : Int)
    rw [Int.ofNat_sub (by omega)]
    omega
  have lowHeight {i : Nat} (hi : i < r) : ∃ h : Nat, 0 < h ∧ h ≤ r ∧
      (low i).2 = 2 * (h : Int) := by
    refine ⟨r - i, by omega, by omega, ?_⟩
    change 2 * ((r : Int) - i) = 2 * ((r - i : Nat) : Int)
    rw [Int.ofNat_sub (by omega)]
  change ((List.range t).map high ++ (List.range r).map low).Nodup ∧ _
  constructor
  · rw [List.nodup_append]
    refine ⟨list_nodup_map_on List.nodup_range ?_, list_nodup_map_on List.nodup_range ?_, ?_⟩
    · intro i hi j hj h
      have hh := congrArg Prod.snd h
      change 2 * ((r : Int) + t - i) = 2 * ((r : Int) + t - j) at hh
      omega
    · intro i hi j hj h
      have hh := congrArg Prod.snd h
      change 2 * ((r : Int) - i) = 2 * ((r : Int) - j) at hh
      omega
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      obtain ⟨h, _, _, hh, hR⟩ := highHeight (List.mem_range.mp hi)
      obtain ⟨l, _, hL, hl⟩ := lowHeight (List.mem_range.mp hj)
      have he' := congrArg Prod.snd he
      rw [hh, hl] at he'
      omega
  · intro u hu
    change u ∈ (List.range t).map high ++ (List.range r).map low at hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      obtain ⟨h, hpos, hM, hh, hR⟩ := highHeight (List.mem_range.mp hi)
      exact ⟨h, hpos, hM, hh, by omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      obtain ⟨h, hpos, hR, hh⟩ := lowHeight (List.mem_range.mp hi)
      exact ⟨h, hpos, by omega, hh, fun _ => rfl⟩

def standardFixed (C D : Int) (r t : Nat) : List LinearCoeff :=
  [standardU D, standardV C r t, pairA, (-D, -1), pairB, addPair pairB (standardV C r t)]

theorem standard_fixed_data (C D : Int) (r t : Nat) (hC : 2 ≤ C) (hD : 2 ≤ D)
    (hrt : t ≤ r) (hm : r + t ≠ 1) :
    (standardFixed C D r t).Nodup ∧ ∀ u ∈ standardFixed C D r t, u.2 ≠ 0 := by
  constructor
  · simp [standardFixed, standardU, standardV, pairA, pairB, addPair, List.nodup_cons]
    omega
  · intro u hu
    simp only [standardFixed, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [standardU, standardV, addPair, pairA, pairB] <;> omega

theorem standard_fixed_disjoint_tail (C D : Int) (r t : Nat) (hC : 2 ≤ C)
    (hrt : t ≤ r) : ∀ u ∈ standardFixed C D r t, ∀ v ∈ standardTail C r t, u ≠ v := by
  intro u hu v hv he
  obtain ⟨h, hpos, hM, hh, hwidth⟩ := (standard_tail_data C r t).2 v hv
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp only [standardFixed, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [standardU] at he₂
    omega
  · simp only [standardV] at he₁ he₂
    have hle : h ≤ r := by omega
    rw [hwidth hle] at he₁
    omega
  · simp only [pairA] at he₂
    omega
  · omega
  · simp only [pairB] at he₂
    omega
  · simp only [standardV, addPair, pairB] at he₁ he₂
    have hle : h ≤ r := by omega
    rw [hwidth hle] at he₁
    omega

def exceptionalU (D : Int) : LinearCoeff := (-2 * D, 2)
def exceptionalV (C D : Int) : LinearCoeff := (C - 1 + D, 1)
def exceptionalAShifts (D : Int) : List LinearCoeff := [exceptionalU D]
def exceptionalBShifts (C D : Int) : List LinearCoeff :=
  [exceptionalV C D, pairA, exceptionalV C D, exceptionalU D]

theorem exceptional_a_output (D : Int) :
    output addPair pairA (exceptionalAShifts D) = (-2 * D, 0) := by
  simp [exceptionalAShifts, output, addPair, pairA, exceptionalU]

theorem exceptional_b_output (C D : Int) :
    output addPair pairB (exceptionalBShifts C D) = (2 * C, 0) := by
  simp [exceptionalBShifts, output, addPair, pairB, pairA, exceptionalU, exceptionalV]
  omega

theorem exceptional_a_rows (D : Int) : labels addPair pairA (exceptionalAShifts D) = [pairA] := rfl

theorem exceptional_b_rows (C D : Int) :
    let M := C - 1 + D
    labels addPair pairB (exceptionalBShifts C D) = [pairB, (2 + M, -1), (2 + M, -3), (2 + 2 * M, -2)] := by
  simp [exceptionalBShifts, labels, addPair, pairB, pairA, exceptionalU, exceptionalV]
  omega

def exceptionalFixed (C D : Int) : List LinearCoeff :=
  let M := C - 1 + D
  [exceptionalU D, exceptionalV C D, pairA, pairB, (2 + M, -1), (2 + M, -3), (2 + 2 * M, -2)]

theorem exceptional_fixed_data (C D : Int) (hC : 2 ≤ C) (hD : 2 ≤ D) :
    (exceptionalFixed C D).Nodup ∧ ∀ u ∈ exceptionalFixed C D, u.2 ≠ 0 := by
  constructor
  · simp [exceptionalFixed, exceptionalU, exceptionalV, pairA, pairB, List.nodup_cons]
    omega
  · intro u hu
    simp only [exceptionalFixed, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [exceptionalU, exceptionalV, pairA, pairB]

structure TwoEachPlan where
  u : LinearCoeff
  v : LinearCoeff
  aLeaves : List LinearCoeff
  bLeaves : List LinearCoeff

def TwoEachPlan.aShifts (g : TwoEachPlan) : List LinearCoeff := g.u :: g.aLeaves
def TwoEachPlan.bShifts (g : TwoEachPlan) : List LinearCoeff := g.v :: g.bLeaves

def TwoEachPlan.rows (g : TwoEachPlan) : List LinearCoeff :=
  g.u :: g.v :: (labels addPair pairA g.aShifts ++ labels addPair pairB g.bShifts)

def twoEachPlan (C D : Int) (r t : Nat) : TwoEachPlan :=
  if r + t = 1 then ⟨exceptionalU D, exceptionalV C D, [], [pairA, exceptionalV C D, exceptionalU D]⟩
  else ⟨standardU D, standardV C r t, [standardU D], standardV C r t :: (List.replicate t pairB ++ List.replicate r pairA)⟩

/-- The standard and exceptional formulas both close the prescribed chains.
Every displayed row lies off the horizontal axis and all displayed rows
are distinct. The tail shifts account for precisely the remaining leaves. -/
theorem two_each_plan_data (C D : Int) (r t : Nat) (hC : 2 ≤ C) (hD : 2 ≤ D) (hrt : t ≤ r) :
    let g := twoEachPlan C D r t
    output addPair pairA g.aShifts = (-2 * D, 0) ∧
      output addPair pairB g.bShifts = (2 * C, 0) ∧
      g.rows.Nodup ∧ (∀ v ∈ g.rows, v.2 ≠ 0) ∧
      (g.aLeaves ++ g.bLeaves).Perm ([g.u, g.v] ++ (List.replicate r pairA ++ List.replicate t pairB)) := by
  by_cases hm : r + t = 1
  · have hr : r = 1 := by omega
    have ht : t = 0 := by omega
    dsimp only
    rw [twoEachPlan, if_pos hm]
    obtain ⟨hnd, haxis⟩ := exceptional_fixed_data C D hC hD
    have hRows : (TwoEachPlan.mk (exceptionalU D) (exceptionalV C D) []
        [pairA, exceptionalV C D, exceptionalU D]).rows = exceptionalFixed C D := by
      change exceptionalU D :: exceptionalV C D :: (labels addPair pairA (exceptionalAShifts D) ++
        labels addPair pairB (exceptionalBShifts C D)) = exceptionalFixed C D
      rw [exceptional_a_rows, exceptional_b_rows]
      rfl
    refine ⟨exceptional_a_output D, exceptional_b_output C D, hRows.symm ▸ hnd, ?_, ?_⟩
    · rw [hRows]
      exact haxis
    · simp only [hr, ht, List.replicate_zero, List.replicate_succ, List.nil_append, List.cons_append]
      have h₁ := List.Perm.swap (exceptionalV C D) pairA [exceptionalU D]
      have h₂ := List.perm_middle (a := exceptionalU D) (l₁ := [exceptionalV C D, pairA]) (l₂ := [])
      exact h₁.trans h₂
  · dsimp only
    rw [twoEachPlan, if_neg hm]
    have hRows : (TwoEachPlan.mk (standardU D) (standardV C r t) [standardU D]
        (standardV C r t :: (List.replicate t pairB ++ List.replicate r pairA))).rows =
          standardFixed C D r t ++ standardTail C r t := by
      unfold TwoEachPlan.rows TwoEachPlan.aShifts TwoEachPlan.bShifts
      change standardU D :: standardV C r t :: (labels addPair pairA (standardAShifts D) ++
        labels addPair pairB (standardBShifts C r t)) = _
      rw [standard_a_rows, standard_b_rows]
      rfl
    obtain ⟨hnd, haxis⟩ := standard_fixed_data C D r t hC hD hrt hm
    obtain ⟨hndTail, hTail⟩ := standard_tail_data C r t
    refine ⟨standard_a_output D, standard_b_output C r t, ?_, ?_, ?_⟩
    · rw [hRows, List.nodup_append]
      exact ⟨hnd, hndTail, standard_fixed_disjoint_tail C D r t hC hrt⟩
    · rw [hRows]
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact haxis v hv
      · obtain ⟨h, hpos, _, h₂, _⟩ := hTail v hv
        omega
    · exact List.perm_append_comm.append_left [standardU D, standardV C r t]

theorem initial_two_extremes (plan : List Nat) (hplan : ValidSlots 4 plan) :
    let run := extremeRun 1 1 [1, -1] (0 :: 2 :: plan)
    2 ≤ run.high ∧ 2 ≤ run.depth := by
  have hb : ∀ q ∈ ([2, -2, 1, -1] : List Int), q ≠ 0 ∧ -(2 : Int) ≤ q ∧ q ≤ 2 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  have hd := extreme_run_data 2 2 [2, -2, 1, -1] plan (by decide) (by decide) (by decide) hb hplan
  exact ⟨hd.1, hd.2.1⟩

/-- Multiples of `Z` in the doubled coordinate system used for the chains. -/
def doubledAxis (a : Int) : LinearCoeff := (2 * a, 0)

theorem doubled_axis_injective {a b : Int} (h : doubledAxis a = doubledAxis b) : a = b := by
  have h' := congrArg Prod.fst h
  change 2 * a = 2 * b at h'
  omega

theorem two_chain_attach_perm {α : Type} (pref a b minus plus : α)
    {rows₁ rows₂ old ed₁ ed₂ oldEd : List α}
    (h₁ : (a :: ed₁).Perm (rows₁ ++ [minus]))
    (h₂ : (b :: ed₂).Perm (rows₂ ++ [plus]))
    (h₃ : (minus :: plus :: oldEd).Perm old) :
    (pref :: ((a :: ed₁) ++ ((b :: ed₂) ++ oldEd))).Perm
      (pref :: (rows₁ ++ (rows₂ ++ old))) := by
  apply List.Perm.cons
  have h := h₁.append (h₂.append (List.Perm.refl oldEd))
  refine h.trans ?_
  have hmove := (List.perm_middle (a := minus) (l₁ := rows₂) (l₂ := plus :: oldEd)).symm.append_left rows₁
  have hh := hmove.trans (h₃.append_left rows₂ |>.append_left rows₁)
  simpa only [List.append_assoc, List.singleton_append] using hh

/-- The two-child-side configuration. The first two extreme steps process
one child of each of `c,d`; the remaining steps are any valid continuation.
The old root and `p` both use zero, represented once in `distinctLabels`. -/
theorem remaining_two_children (plan : List Nat) (hplan : ValidSlots 4 plan)
    (r t : Nat) (hrt : t ≤ r) :
    ∃ base : Int,
      let run := extremeRun 1 1 [1, -1] (0 :: 2 :: plan)
      let g := twoEachPlan run.high run.depth r t
      let old := ([1, -1] ++ run.rows).map doubledAxis
      let distinctLabels := ((0, 0) :: (g.rows ++ old)).map (evaluatePair base)
      let oldColours := run.colours.map doubledAxis
      let aColour := addPair pairB (doubledAxis (-1))
      let bColour := addPair pairA (doubledAxis 1)
      let edgeColours := ([((0, 0) : LinearCoeff), g.u, g.v] ++
        ((aColour :: colours addPair pairA g.aShifts) ++
          ((bColour :: colours addPair pairB g.bShifts) ++ oldColours))).map (evaluatePair base)
      distinctLabels.Nodup ∧ edgeColours.Perm distinctLabels := by
  let run := extremeRun 1 1 [1, -1] (0 :: 2 :: plan)
  let g := twoEachPlan run.high run.depth r t
  let old := ([1, -1] ++ run.rows).map doubledAxis
  let oldColours := run.colours.map doubledAxis
  let allRows := (0, 0) :: (g.rows ++ old)
  obtain ⟨hC, hD⟩ := initial_two_extremes plan hplan
  obtain ⟨hAout, hBout, hRows, hAxis, _⟩ := two_each_plan_data run.high run.depth r t hC hD hrt
  have hValid : ValidSlots 2 (0 :: 2 :: plan) := ⟨by decide, by decide, hplan⟩
  have hstart : ∀ q ∈ ([1, -1] : List Int), q ≠ 0 ∧ -(1 : Int) ≤ q ∧ q ≤ 1 := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide
  obtain ⟨_, _, hOldNd, hOldData, hOldPerm⟩ := extreme_run_data 1 1 [1, -1] (0 :: 2 :: plan)
    (by decide) (by decide) (by decide) hstart hValid
  have hnd : allRows.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_append.mpr ⟨hRows, list_nodup_map_on hOldNd
      (fun _ _ _ _ h => doubled_axis_injective h), ?_⟩⟩
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hAxis _ hm rfl
      · obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
        exact (hOldData v hv).1 (doubled_axis_injective he)
    · intro a ha b hb he
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      exact hAxis a ha (congrArg Prod.snd he)
  obtain ⟨base, hinj, _⟩ := evaluate_pair_specialization allRows
  refine ⟨base, list_nodup_map_on hnd hinj, ?_⟩
  have hOldBalance : (doubledAxis (-run.depth) :: doubledAxis run.high :: oldColours).Perm old := by
    have h := (List.Perm.swap run.high (-run.depth) run.colours).trans hOldPerm.symm
    exact h.map doubledAxis
  have hA := chain_balance addPair pairA g.aShifts
  have hB := chain_balance addPair pairB g.bShifts
  rw [hAout] at hA
  rw [hBout] at hB
  have hAxisNeg : doubledAxis (-run.depth) = (-2 * run.depth, 0) := by
    simp [doubledAxis]
    omega
  rw [← hAxisNeg] at hA
  have hColors := two_chain_attach_perm (0, 0) pairA pairB (doubledAxis (-run.depth))
    (doubledAxis run.high) (List.Perm.of_eq hA) (List.Perm.of_eq hB) hOldBalance
  have hAttachA : addPair pairB (doubledAxis (-1)) = pairA := by decide
  have hAttachB : addPair pairA (doubledAxis 1) = pairB := by decide
  have hfull : ([((0, 0) : LinearCoeff), g.u, g.v] ++
      ((addPair pairB (doubledAxis (-1)) :: colours addPair pairA g.aShifts) ++
        ((addPair pairA (doubledAxis 1) :: colours addPair pairB g.bShifts) ++ oldColours))).Perm allRows := by
    rw [hAttachA, hAttachB]
    have h := ((List.perm_cons _).mp hColors).cons g.v |>.cons g.u |>.cons (0, 0)
    simpa only [allRows, TwoEachPlan.rows, List.cons_append, List.nil_append, List.append_assoc] using h
  exact hfull.map (evaluatePair base)

end Lax902677Proofs.RemainingRooted
