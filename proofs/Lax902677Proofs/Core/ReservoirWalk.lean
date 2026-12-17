import Lax902677Proofs.Core.LeafRoutes
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! ## Auxiliary Walk -/

section

/-! The auxiliary walk pairing each remaining core arrow with a disjoint
opposite displacement. Negative shifts use two guard leaves. -/

namespace Lax902677Proofs.Compact

structure AuxiliaryBlock where
  source : ℤ
  target : ℤ
  low : ℤ
  intermediates : List ℤ

def walkBlock (guard current shift : ℤ) : AuxiliaryBlock :=
  if shift < 0 then
    ⟨current - guard, current - guard - shift, current - 2 * guard - shift,
      [current - guard, current - guard - shift, current - 2 * guard - shift]⟩
  else ⟨current, current - shift, current - shift, [current - shift]⟩

def AllowedShift (guard shift : ℤ) : Prop := shift ≠ 0 ∧ -guard < shift

theorem walkBlock_spec {guard current shift : ℤ} (hGuard : 0 < guard) (hShift : AllowedShift guard shift) :
    let b := walkBlock guard current shift
    b.target - b.source = -shift ∧ b.low < b.source ∧ b.low ≤ b.target ∧
    b.source ≤ current ∧ b.target < current ∧ b.intermediates.Nodup ∧
    ∀ t ∈ b.intermediates, b.low ≤ t ∧ t < current := by
  obtain ⟨hShiftNZ, hBound⟩ := hShift
  by_cases hs : shift < 0
  · simp [walkBlock, hs]
    omega
  · simp [walkBlock, hs]
    omega

def auxiliaryBlocks (guard : ℤ) : ℤ → List ℤ → List AuxiliaryBlock
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    b :: auxiliaryBlocks guard b.low shifts

def auxiliaryTrace (guard : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    b.intermediates ++ auxiliaryTrace guard b.low shifts

def walkFinish (guard : ℤ) : ℤ → List ℤ → ℤ
  | current, [] => current
  | current, shift :: shifts => walkFinish guard (walkBlock guard current shift).low shifts

theorem auxiliaryTrace_length_le (guard current : ℤ) (shifts : List ℤ) :
    (auxiliaryTrace guard current shifts).length ≤ 3 * shifts.length := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryTrace]
  | cons shift shifts ih =>
    have h := ih (walkBlock guard current shift).low
    by_cases hs : shift < 0 <;> simp [auxiliaryTrace, walkBlock, hs] at h ⊢ <;> omega

theorem walkFinish_eq (guard current : ℤ) (shifts : List ℤ) :
    walkFinish guard current shifts = current - shifts.sum -
      2 * guard * (shifts.countP (fun shift => decide (shift < 0)) : ℕ) := by
  induction shifts generalizing current with
  | nil => simp [walkFinish]
  | cons shift shifts ih =>
    rw [walkFinish, ih]
    by_cases hs : shift < 0 <;> simp [walkBlock, hs, Nat.cast_add] <;> ring

theorem auxiliary_blocks_disjoint {guard : ℤ} (hGuard : 0 < guard) (current : ℤ) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    let blocks := auxiliaryBlocks guard current shifts
    (blocks.map AuxiliaryBlock.source).Nodup ∧ (blocks.map AuxiliaryBlock.target).Nodup ∧
    ∀ b ∈ blocks, b.source ≤ current ∧ b.target < current := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryBlocks]
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let rest := auxiliaryBlocks guard first.low shifts
    have hFirst : first.target - first.source = -shift ∧ first.low < first.source ∧ first.low ≤ first.target ∧
        first.source ≤ current ∧ first.target < current ∧ first.intermediates.Nodup ∧
        ∀ t ∈ first.intermediates, first.low ≤ t ∧ t < current :=
      walkBlock_spec hGuard (hShifts shift (List.mem_cons_self ..))
    have hRest : (rest.map AuxiliaryBlock.source).Nodup ∧ (rest.map AuxiliaryBlock.target).Nodup ∧
        ∀ b ∈ rest, b.source ≤ first.low ∧ b.target < first.low :=
      ih first.low (fun d hd => hShifts d (List.mem_cons_of_mem _ hd))
    change ((first :: rest).map AuxiliaryBlock.source).Nodup ∧
      ((first :: rest).map AuxiliaryBlock.target).Nodup ∧ _
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨⟨?_, hRest.1⟩, ⟨?_, hRest.2.1⟩, ?_⟩
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hLow := (hRest.2.2 b hb).1
      omega
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hLow := (hRest.2.2 b hb).2
      omega
    · intro b hb
      change b ∈ first :: rest at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hFirst.2.2.2.1, hFirst.2.2.2.2.1⟩
      · have hh := hRest.2.2 b hb
        omega

/-- The physical sites of the auxiliary walk are distinct. Each next block
starts below all sites of the previous block except its last site. -/
theorem auxiliary_trace_disjoint {guard : ℤ} (hGuard : 0 < guard) (current : ℤ) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    let trace := auxiliaryTrace guard current shifts
    trace.Nodup ∧ walkFinish guard current shifts ≤ current ∧
      ∀ t ∈ trace, walkFinish guard current shifts ≤ t ∧ t < current := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryTrace, walkFinish]
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let rest := auxiliaryTrace guard first.low shifts
    let finish := walkFinish guard first.low shifts
    have hFirst : first.target - first.source = -shift ∧ first.low < first.source ∧ first.low ≤ first.target ∧
        first.source ≤ current ∧ first.target < current ∧ first.intermediates.Nodup ∧
        ∀ t ∈ first.intermediates, first.low ≤ t ∧ t < current :=
      walkBlock_spec hGuard (hShifts shift (List.mem_cons_self ..))
    have hLow : first.low < current := hFirst.2.1.trans_le hFirst.2.2.2.1
    have hRest : rest.Nodup ∧ finish ≤ first.low ∧ ∀ t ∈ rest, finish ≤ t ∧ t < first.low :=
      ih first.low (fun d hd => hShifts d (List.mem_cons_of_mem _ hd))
    change (first.intermediates ++ rest).Nodup ∧ finish ≤ current ∧
      ∀ t ∈ first.intermediates ++ rest, finish ≤ t ∧ t < current
    refine ⟨List.nodup_append.mpr ⟨hFirst.2.2.2.2.2.1, hRest.1, ?_⟩, hRest.2.1.trans hLow.le, ?_⟩
    · intro a ha b hb he
      have hA := (hFirst.2.2.2.2.2.2 a ha).1
      have hB := (hRest.2.2 b hb).2
      omega
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨hLower, hUpper⟩ := hFirst.2.2.2.2.2.2 t ht
        exact ⟨hRest.2.1.trans hLower, hUpper⟩
      · obtain ⟨hLower, hUpper⟩ := hRest.2.2 t ht
        exact ⟨hLower, hUpper.trans hLow⟩

/-- The inputs to each block, keeping the original unmatched shift and the
current walk site at which it is processed. -/
def auxiliaryEntries (guard : ℤ) : ℤ → List ℤ → List (ℤ × ℤ)
  | _, [] => []
  | current, shift :: shifts => (current, shift) :: auxiliaryEntries guard (walkBlock guard current shift).low shifts

@[simp] theorem auxiliaryEntries_shifts (guard current : ℤ) (shifts : List ℤ) :
    (auxiliaryEntries guard current shifts).map Prod.snd = shifts := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryEntries, ih]

theorem auxiliaryEntries_blocks (guard current : ℤ) (shifts : List ℤ) :
    (auxiliaryEntries guard current shifts).map (fun a => walkBlock guard a.1 a.2) = auxiliaryBlocks guard current shifts := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryEntries, auxiliaryBlocks, ih]

theorem auxiliaryEntries_distinct {guard : ℤ} (hGuard : 0 < guard) (current : ℤ) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    ((auxiliaryEntries guard current shifts).map Prod.fst).Nodup ∧
      ∀ e ∈ auxiliaryEntries guard current shifts,
        let block := walkBlock guard e.1 e.2
        e.1 ≤ current ∧ walkFinish guard current shifts ≤ block.low ∧ block.source ≤ current ∧ block.target < current := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryEntries]
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let rest := auxiliaryEntries guard first.low shifts
    let finish := walkFinish guard first.low shifts
    have hTail : ∀ d ∈ shifts, AllowedShift guard d := fun d hd => hShifts d (List.mem_cons_of_mem _ hd)
    have hFirst := walkBlock_spec (current := current) hGuard (hShifts shift (List.mem_cons_self ..))
    have hLow : first.low < current := hFirst.2.1.trans_le hFirst.2.2.2.1
    have hEnd : finish ≤ first.low := (auxiliary_trace_disjoint hGuard first.low shifts hTail).2.1
    have hRest := ih first.low hTail
    change (current :: rest.map Prod.fst).Nodup ∧ ∀ e ∈ (current, shift) :: rest,
      e.1 ≤ current ∧ finish ≤ (walkBlock guard e.1 e.2).low ∧ (walkBlock guard e.1 e.2).source ≤ current ∧
        (walkBlock guard e.1 e.2).target < current
    refine ⟨List.nodup_cons.mpr ⟨?_, hRest.1⟩, ?_⟩
    · intro hMem
      obtain ⟨e, he, hEq⟩ := List.mem_map.mp hMem
      exact (hLow.not_ge (hEq ▸ (hRest.2 e he).1))
    · intro e he
      rcases List.mem_cons.mp he with rfl | hr
      · exact ⟨le_rfl, hEnd, hFirst.2.2.2.1, hFirst.2.2.2.2.1⟩
      · have hh := hRest.2 e hr
        exact ⟨hh.1.trans hLow.le, hh.2.1, hh.2.2.1.trans hLow.le, hh.2.2.2.trans hLow⟩

theorem auxiliaryEntries_endpoints (guard current : ℤ) (shifts : List ℤ) (e : ℤ × ℤ)
    (hEntry : e ∈ auxiliaryEntries guard current shifts) :
    let b := walkBlock guard e.1 e.2
    b.source ∈ current :: auxiliaryTrace guard current shifts ∧ b.target ∈ current :: auxiliaryTrace guard current shifts := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryEntries] at hEntry
  | cons shift shifts ih =>
    let first := walkBlock guard current shift
    let trail := auxiliaryTrace guard first.low shifts
    have hLow : first.low ∈ first.intermediates := by
      by_cases h : shift < 0 <;> simp [first, walkBlock, h]
    change e ∈ (current, shift) :: auxiliaryEntries guard first.low shifts at hEntry
    change (walkBlock guard e.1 e.2).source ∈ current :: (first.intermediates ++ trail) ∧
      (walkBlock guard e.1 e.2).target ∈ current :: (first.intermediates ++ trail)
    rcases List.mem_cons.mp hEntry with rfl | hRest
    · by_cases h : shift < 0 <;> simp [first, walkBlock, h]
    · have hRestIn := ih first.low hRest
      have hTransfer (x : ℤ) (hx : x ∈ first.low :: trail) : x ∈ current :: (first.intermediates ++ trail) := by
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp hx with rfl | ht
        · exact List.mem_append_left _ hLow
        · exact List.mem_append_right _ ht
      exact ⟨hTransfer _ hRestIn.1, hTransfer _ hRestIn.2⟩

end Lax902677Proofs.Compact

end

/-! ## Auxiliary Return -/

section

/-! The auxiliary walk is traversed in reverse, with a return path replacing
each of its unmatched steps and with guard leaves retained. -/

namespace Lax902677Proofs.Compact

def auxiliaryBlockReturn (guard current shift : ℤ) (inside : List ℤ) : LeafRoute :=
  let b := walkBlock guard current shift
  if shift < 0 then ⟨b.low, current, b.target :: inside ++ [b.source]⟩
  else ⟨b.low, current, inside⟩

@[simp] theorem auxiliaryBlockReturn_source (guard current shift : ℤ) (inside : List ℤ) :
    (auxiliaryBlockReturn guard current shift inside).source = (walkBlock guard current shift).low := by
  simp only [auxiliaryBlockReturn]
  split <;> rfl

@[simp] theorem auxiliaryBlockReturn_target (guard current shift : ℤ) (inside : List ℤ) :
    (auxiliaryBlockReturn guard current shift inside).target = current := by
  simp only [auxiliaryBlockReturn]
  split <;> rfl

theorem auxiliaryBlockReturn_inventory (guard current shift : ℤ) (inside : List ℤ) :
    let b := walkBlock guard current shift
    (b.low :: (auxiliaryBlockReturn guard current shift inside).interior).Perm (b.intermediates ++ inside) := by
  by_cases h : shift < 0
  · simp only [auxiliaryBlockReturn, walkBlock, h, ite_true]
    let s := current - guard
    let t := current - guard - shift
    let l := current - 2 * guard - shift
    exact (List.perm_append_singleton s inside |>.cons t |>.cons l).trans
      ((List.Perm.swap t l (s :: inside)).trans
        (((List.Perm.swap s l inside).cons t).trans (List.Perm.swap s t (l :: inside))))
  · simp [auxiliaryBlockReturn, walkBlock, h]

theorem auxiliaryBlockReturn_arrows (guard current shift : ℤ) (inside : List ℤ) :
    let b := walkBlock guard current shift
    let a : LeafRoute := ⟨b.target, b.source, inside⟩
    (auxiliaryBlockReturn guard current shift inside).arrows =
      if shift < 0 then (b.low, b.target) :: a.arrows ++ [(b.source, current)] else a.arrows := by
  by_cases h : shift < 0
  · simp only [auxiliaryBlockReturn, walkBlock, h, ite_true]
    let lo := current - 2 * guard - shift
    let t := current - guard - shift
    let s := current - guard
    let p : LeafRoute := ⟨t, s, inside⟩
    have hLeft := LeafRoute.join_arrows (LeafRoute.direct lo t) p rfl
    have hRight := LeafRoute.join_arrows ((LeafRoute.direct lo t).join p) (LeafRoute.direct s current) rfl
    rw [hLeft, LeafRoute.direct_arrows, LeafRoute.direct_arrows] at hRight
    exact hRight
  · simp [auxiliaryBlockReturn, walkBlock, h]

def auxiliaryBlockDemand (guard current shift : ℤ) (inside : List ℤ) : List ℤ :=
  let b := walkBlock guard current shift
  (LeafRoute.mk b.target b.source inside).arrows.map (fun a => a.2 - a.1) ++
    if shift < 0 then [guard, guard] else []

theorem auxiliaryBlockReturn_shifts (guard current shift : ℤ) (inside : List ℤ) :
    ((auxiliaryBlockReturn guard current shift inside).arrows.map (fun a => a.2 - a.1)).Perm
      (auxiliaryBlockDemand guard current shift inside) := by
  by_cases h : shift < 0
  · let b := walkBlock guard current shift
    have hLeft : b.target - b.low = guard := by simp [b, walkBlock, h] <;> ring
    have hRight : current - b.source = guard := by simp [b, walkBlock, h]
    rw [auxiliaryBlockReturn_arrows]
    simp only [auxiliaryBlockDemand, h, ite_true, List.map_append, List.map_cons, List.map_nil]
    change ((b.target - b.low) :: (LeafRoute.mk b.target b.source inside).arrows.map (fun a => a.2 - a.1) ++
      [current - b.source]).Perm _
    rw [hLeft, hRight]
    exact List.perm_middle.symm
  · simp [auxiliaryBlockReturn_arrows, auxiliaryBlockDemand, h]

def auxiliaryReturn (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute) :
    ℤ → List ℤ → LeafRoute
  | _, [] => tail
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    (auxiliaryReturn guard inside tail b.low shifts).join (auxiliaryBlockReturn guard current shift (inside current shift))

def auxiliaryReturnSites (guard : ℤ) (inside : ℤ → ℤ → List ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    inside current shift ++ auxiliaryReturnSites guard inside b.low shifts

def auxiliaryReturnDemand (guard : ℤ) (inside : ℤ → ℤ → List ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    auxiliaryBlockDemand guard current shift (inside current shift) ++ auxiliaryReturnDemand guard inside b.low shifts

def auxiliaryPureReturnDemand (guard : ℤ) (inside : ℤ → ℤ → List ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | current, shift :: shifts =>
    let b := walkBlock guard current shift
    (LeafRoute.mk b.target b.source (inside current shift)).arrows.map (fun a => a.2 - a.1) ++
      auxiliaryPureReturnDemand guard inside b.low shifts

theorem auxiliaryReturnSites_eq_flatMap (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (current : ℤ) (shifts : List ℤ) :
    auxiliaryReturnSites guard inside current shifts =
      (auxiliaryEntries guard current shifts).flatMap (fun a => inside a.1 a.2) := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryReturnSites, auxiliaryEntries, ih]

theorem auxiliaryPureReturnDemand_eq_flatMap (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (current : ℤ) (shifts : List ℤ) :
    auxiliaryPureReturnDemand guard inside current shifts = (auxiliaryEntries guard current shifts).flatMap (fun a =>
      let b := walkBlock guard a.1 a.2
      (LeafRoute.mk b.target b.source (inside a.1 a.2)).arrows.map (fun c => c.2 - c.1)) := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simp [auxiliaryPureReturnDemand, auxiliaryEntries, ih]

theorem auxiliaryReturnDemand_inventory (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (current : ℤ) (shifts : List ℤ) :
    (auxiliaryReturnDemand guard inside current shifts).Perm
      (auxiliaryPureReturnDemand guard inside current shifts ++
        List.replicate (2 * shifts.countP (fun d => decide (d < 0))) guard) := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryReturnDemand, auxiliaryPureReturnDemand]
  | cons shift shifts ih =>
    let b := walkBlock guard current shift
    let first := (LeafRoute.mk b.target b.source (inside current shift)).arrows.map (fun a => a.2 - a.1)
    let tail := auxiliaryPureReturnDemand guard inside b.low shifts
    let n := 2 * shifts.countP (fun d => decide (d < 0))
    change ((first ++ (if shift < 0 then [guard, guard] else [])) ++ auxiliaryReturnDemand guard inside b.low shifts).Perm
      ((first ++ tail) ++ List.replicate (2 * (shift :: shifts).countP (fun d => decide (d < 0))) guard)
    refine ((ih b.low).append_left _).trans ?_
    by_cases h : shift < 0
    · have hCount : 2 * (shift :: shifts).countP (fun d => decide (d < 0)) = 2 + n := by
        simp [h, n, Nat.mul_add, Nat.add_comm]
      rw [hCount, List.replicate_add, if_pos h]
      simp only [List.append_assoc]
      exact (List.perm_append_comm_assoc [guard, guard] tail (List.replicate n guard)).append_left first
    · have hCount : 2 * (shift :: shifts).countP (fun d => decide (d < 0)) = n := by simp [h, n]
      rw [hCount, if_neg h, List.append_nil, List.append_assoc]

@[simp] theorem auxiliaryReturn_source (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) : (auxiliaryReturn guard inside tail current shifts).source = tail.source := by
  induction shifts generalizing current with
  | nil => rfl
  | cons shift shifts ih => simpa only [auxiliaryReturn, LeafRoute.join] using ih (walkBlock guard current shift).low

theorem auxiliaryReturn_target (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) (ht : tail.target = walkFinish guard current shifts) :
    (auxiliaryReturn guard inside tail current shifts).target = current := by
  cases shifts with
  | nil => exact ht
  | cons shift shifts => simp only [auxiliaryReturn, LeafRoute.join, auxiliaryBlockReturn_target]

theorem auxiliaryReturn_shifts (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) (ht : tail.target = walkFinish guard current shifts) :
    ((auxiliaryReturn guard inside tail current shifts).arrows.map (fun a => a.2 - a.1)).Perm
      (tail.arrows.map (fun a => a.2 - a.1) ++ auxiliaryReturnDemand guard inside current shifts) := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryReturn, auxiliaryReturnDemand]
  | cons shift shifts ih =>
    let b := walkBlock guard current shift
    let rest := auxiliaryReturn guard inside tail b.low shifts
    let block := auxiliaryBlockReturn guard current shift (inside current shift)
    have hLow : tail.target = walkFinish guard b.low shifts := ht
    have hEnds : rest.target = block.source :=
      (auxiliaryReturn_target guard inside tail b.low shifts hLow).trans
        (auxiliaryBlockReturn_source guard current shift (inside current shift)).symm
    change ((rest.join block).arrows.map (fun a => a.2 - a.1)).Perm _
    rw [LeafRoute.join_arrows rest block hEnds, List.map_append]
    have hBlock := auxiliaryBlockReturn_shifts guard current shift (inside current shift)
    refine ((ih b.low hLow).append hBlock).trans ?_
    simp only [auxiliaryReturnDemand, List.append_assoc]
    exact (List.perm_append_comm).append_left _

theorem auxiliaryReturn_inventory (guard : ℤ) (inside : ℤ → ℤ → List ℤ) (tail : LeafRoute)
    (current : ℤ) (shifts : List ℤ) (ht : tail.target = walkFinish guard current shifts) :
    (auxiliaryReturn guard inside tail current shifts).interior.Perm
      (tail.interior ++ (auxiliaryTrace guard current shifts ++ auxiliaryReturnSites guard inside current shifts)) := by
  induction shifts generalizing current with
  | nil => simp [auxiliaryReturn, auxiliaryTrace, auxiliaryReturnSites]
  | cons shift shifts ih =>
    let b := walkBlock guard current shift
    have hLow : tail.target = walkFinish guard b.low shifts := ht
    have hTarget := auxiliaryReturn_target guard inside tail b.low shifts hLow
    let restTrace := auxiliaryTrace guard b.low shifts
    let restSites := auxiliaryReturnSites guard inside b.low shifts
    let firstSites := inside current shift
    let ret := auxiliaryBlockReturn guard current shift firstSites
    change ((auxiliaryReturn guard inside tail b.low shifts).interior ++
      (auxiliaryReturn guard inside tail b.low shifts).target :: ret.interior).Perm
      (tail.interior ++ ((b.intermediates ++ restTrace) ++ (firstSites ++ restSites)))
    rw [hTarget]
    have hRest := ih b.low hLow
    change (auxiliaryReturn guard inside tail b.low shifts).interior.Perm
      (tail.interior ++ (restTrace ++ restSites)) at hRest
    have hFirst : (b.low :: ret.interior).Perm (b.intermediates ++ firstSites) :=
      auxiliaryBlockReturn_inventory guard current shift firstSites
    refine (hRest.append hFirst).trans ?_
    simp only [List.append_assoc]
    apply List.Perm.append_left
    have hFront : ((restTrace ++ restSites) ++ (b.intermediates ++ firstSites)).Perm
        ((b.intermediates ++ firstSites) ++ (restTrace ++ restSites)) := List.perm_append_comm
    simp only [List.append_assoc] at hFront
    exact hFront.trans ((List.perm_append_comm_assoc firstSites restTrace restSites).append_left _)

/-- A run with `steps + 1` equally spaced arrows, starting at `base`. -/
def straightRun (step : ℤ) : ℤ → ℕ → LeafRoute
  | base, 0 => LeafRoute.direct base (base + step)
  | base, steps + 1 => (LeafRoute.direct base (base + step)).join (straightRun step (base + step) steps)

@[simp] theorem straightRun_source (step base : ℤ) (steps : ℕ) :
    (straightRun step base steps).source = base := by
  cases steps <;> rfl

theorem straightRun_target (step base : ℤ) (steps : ℕ) :
    (straightRun step base steps).target = base + (steps + 1 : ℕ) * step := by
  induction steps generalizing base with
  | zero => simp [straightRun, LeafRoute.direct]
  | succ n ih =>
    change (straightRun step (base + step) n).target = base + (n + 1 + 1 : ℕ) * step
    rw [ih]
    push_cast
    ring

theorem straightRun_shifts (step base : ℤ) (steps : ℕ) :
    ((straightRun step base steps).arrows.map (fun a => a.2 - a.1)) = List.replicate (steps + 1) step := by
  induction steps generalizing base with
  | zero => simp [straightRun]
  | succ n ih =>
    rw [straightRun, LeafRoute.join_arrows _ _ (by simp [LeafRoute.direct]), List.map_append, ih]
    simp [List.replicate_succ]

theorem straightRun_interior {step : ℤ} (hStep : 0 < step) (base : ℤ) (steps : ℕ) :
    (straightRun step base steps).interior.Nodup ∧
      ∀ x ∈ (straightRun step base steps).interior, base < x ∧ x < (straightRun step base steps).target := by
  induction steps generalizing base with
  | zero => simp [straightRun, LeafRoute.direct]
  | succ n ih =>
    have hTail := ih (base + step)
    have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have hTarget : base + step < (straightRun step (base + step) n).target := by
      rw [straightRun_target]
      exact lt_add_of_pos_right _ (mul_pos (by positivity) hStep)
    change ((base + step) :: (straightRun step (base + step) n).interior).Nodup ∧
      ∀ x ∈ (base + step) :: (straightRun step (base + step) n).interior,
        base < x ∧ x < (straightRun step (base + step) n).target
    refine ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ ((hTail.2 _ h).1)), hTail.1⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨by omega, hTarget⟩
    · exact ⟨(by omega : base < base + step).trans (hTail.2 x hm).1, (hTail.2 x hm).2⟩

theorem straightRun_interior_sites (step base : ℤ) (steps : ℕ) (x : ℤ)
    (hx : x ∈ (straightRun step base steps).interior) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ steps ∧ x = base + (i : ℤ) * step := by
  induction steps generalizing base with
  | zero => simp [straightRun, LeafRoute.direct] at hx
  | succ n ih =>
    change x ∈ (base + step) :: (straightRun step (base + step) n).interior at hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨1, le_rfl, by omega, by simp⟩
    · obtain ⟨i, hi, hb, he⟩ := ih (base + step) h
      refine ⟨i + 1, by omega, by omega, ?_⟩
      rw [he]
      push_cast
      ring

@[simp] theorem straightRun_interior_length (step base : ℤ) (steps : ℕ) :
    (straightRun step base steps).interior.length = steps := by
  induction steps generalizing base with
  | zero => rfl
  | succ n ih =>
    change ((base + step) :: (straightRun step (base + step) n).interior).length = n + 1
    rw [List.length_cons, ih]

end Lax902677Proofs.Compact

end

/-! ## Reservoir Walk -/

section

/-! The reservoir's fixed prefix and suffix protect all other sites. -/

namespace Lax902677Proofs.Compact

def reservoirWalkLeast (Q guard : ℤ) (shifts : List ℤ) : ℤ :=
  walkFinish guard (-50 * Q) shifts - 20 * Q

def reservoirWalkSites (Q guard : ℤ) (shifts : List ℤ) : List ℤ :=
  ((straightRun Q (reservoirWalkLeast Q guard shifts) 19).interior ++ auxiliaryTrace guard (-50 * Q) shifts) ++
    (-50 * Q) :: (straightRun Q (-50 * Q) 49).interior

def reservoirWalkReturn (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) : LeafRoute :=
  (auxiliaryReturn guard inside (straightRun Q (reservoirWalkLeast Q guard shifts) 19) (-50 * Q) shifts).join
    (straightRun Q (-50 * Q) 49)

theorem reservoirWalkSites_length_le (Q guard : ℤ) (shifts : List ℤ) :
    (reservoirWalkLeast Q guard shifts :: reservoirWalkSites Q guard shifts).length ≤ 70 + 3 * shifts.length := by
  have h := auxiliaryTrace_length_le guard (-50 * Q) shifts
  simp only [reservoirWalkSites, List.length_cons, List.length_append, straightRun_interior_length]
  omega

theorem reservoirWalkLeast_formula (Q guard : ℤ) (shifts : List ℤ) :
    reservoirWalkLeast Q guard shifts =
      -70 * Q - shifts.sum - 2 * guard * (shifts.countP (fun d => decide (d < 0)) : ℕ) := by
  rw [reservoirWalkLeast, walkFinish_eq]
  ring

theorem reservoirWalkLeast_span {Q guard shiftBudget : ℤ} (hGuard : 0 ≤ guard)
    (shifts : List ℤ) (hSum : shifts.sum ≤ shiftBudget) {n : ℕ} (hCount : shifts.length ≤ n) :
    -(70 * Q + shiftBudget + 2 * guard * n) ≤ reservoirWalkLeast Q guard shifts := by
  rw [reservoirWalkLeast_formula]
  have hCountLe : shifts.countP (fun d => decide (d < 0)) ≤ n := List.countP_le_length.trans hCount
  have hi : (shifts.countP (fun d => decide (d < 0)) : ℤ) ≤ n := by exact_mod_cast hCountLe
  have hGuardMass := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * guard by omega)
  omega

theorem reservoirWalkLeast_le {Q guard : ℤ} (hGuard : 0 < guard) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) : reservoirWalkLeast Q guard shifts ≤ -70 * Q := by
  have h := (auxiliary_trace_disjoint hGuard (-50 * Q) shifts hShifts).2.1
  simp only [reservoirWalkLeast]
  omega

@[simp] theorem reservoirWalkReturn_source (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    (reservoirWalkReturn Q guard shifts inside).source = reservoirWalkLeast Q guard shifts := by
  simp [reservoirWalkReturn, LeafRoute.join]

@[simp] theorem reservoirWalkReturn_target (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    (reservoirWalkReturn Q guard shifts inside).target = 0 := by
  simp only [reservoirWalkReturn, LeafRoute.join, straightRun_target]
  norm_num

private theorem reservoirWalkTail_target (Q guard : ℤ) (shifts : List ℤ) :
    (straightRun Q (reservoirWalkLeast Q guard shifts) 19).target = walkFinish guard (-50 * Q) shifts := by
  simp only [straightRun_target, reservoirWalkLeast]
  norm_num

theorem reservoirWalkReturn_inventory (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    (reservoirWalkReturn Q guard shifts inside).interior.Perm
      (reservoirWalkSites Q guard shifts ++ auxiliaryReturnSites guard inside (-50 * Q) shifts) := by
  let lead : ℤ := -50 * Q
  let tail := straightRun Q (reservoirWalkLeast Q guard shifts) 19
  let headRun := straightRun Q lead 49
  let trace := auxiliaryTrace guard lead shifts
  let sites := auxiliaryReturnSites guard inside lead shifts
  have ht : tail.target = walkFinish guard lead shifts := reservoirWalkTail_target Q guard shifts
  have hEnd := auxiliaryReturn_target guard inside tail lead shifts ht
  change ((auxiliaryReturn guard inside tail lead shifts).interior ++
    (auxiliaryReturn guard inside tail lead shifts).target :: headRun.interior).Perm
    (((tail.interior ++ trace) ++ lead :: headRun.interior) ++ sites)
  rw [hEnd]
  have hInv := auxiliaryReturn_inventory guard inside tail lead shifts ht
  refine (hInv.append_right (lead :: headRun.interior)).trans ?_
  have hSwap : (sites ++ (lead :: headRun.interior)).Perm ((lead :: headRun.interior) ++ sites) := List.perm_append_comm
  simpa only [List.append_assoc] using hSwap.append_left (tail.interior ++ trace)

theorem reservoirWalkReturn_shifts (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    ((reservoirWalkReturn Q guard shifts inside).arrows.map (fun a => a.2 - a.1)).Perm
      (List.replicate 70 Q ++ (auxiliaryPureReturnDemand guard inside (-50 * Q) shifts ++
        List.replicate (2 * shifts.countP (fun d => decide (d < 0))) guard)) := by
  let lead : ℤ := -50 * Q
  let tail := straightRun Q (reservoirWalkLeast Q guard shifts) 19
  let headRun := straightRun Q lead 49
  let insideWalk := auxiliaryReturn guard inside tail lead shifts
  have ht : tail.target = walkFinish guard lead shifts := reservoirWalkTail_target Q guard shifts
  have hEnd : insideWalk.target = headRun.source :=
    (auxiliaryReturn_target guard inside tail lead shifts ht).trans (straightRun_source Q lead 49).symm
  change ((insideWalk.join headRun).arrows.map (fun a => a.2 - a.1)).Perm _
  rw [LeafRoute.join_arrows _ _ hEnd, List.map_append, show (headRun.arrows.map (fun a => a.2 - a.1)) =
    List.replicate 50 Q from straightRun_shifts Q lead 49]
  have hRoute := auxiliaryReturn_shifts guard inside tail lead shifts ht
  rw [show (tail.arrows.map (fun a => a.2 - a.1)) = List.replicate 20 Q from straightRun_shifts Q _ 19] at hRoute
  refine (hRoute.append_right _).trans ?_
  have hSwap := List.perm_append_comm (l₁ := auxiliaryReturnDemand guard inside lead shifts) (l₂ := List.replicate 50 Q)
  have hFinal := (auxiliaryReturnDemand_inventory guard inside lead shifts).append_left (List.replicate 70 Q)
  have hStep : ((List.replicate 20 Q ++ auxiliaryReturnDemand guard inside lead shifts) ++ List.replicate 50 Q).Perm
      (List.replicate 20 Q ++ (List.replicate 50 Q ++ auxiliaryReturnDemand guard inside lead shifts)) := by
    simpa only [List.append_assoc] using hSwap.append_left (List.replicate 20 Q)
  rw [← List.append_assoc (List.replicate 20 Q) (List.replicate 50 Q), ← List.replicate_add] at hStep
  exact hStep.trans hFinal

theorem reservoirWalkSites_distinct {Q guard : ℤ} (hQ : 0 < Q) (hGuard : 0 < guard) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    (reservoirWalkLeast Q guard shifts :: reservoirWalkSites Q guard shifts).Nodup ∧
      ∀ x ∈ reservoirWalkSites Q guard shifts, reservoirWalkLeast Q guard shifts < x ∧
        (x ≤ -50 * Q ∨ ∃ i : ℕ, 1 ≤ i ∧ i < 50 ∧ x = -(i : ℤ) * Q) := by
  let lead : ℤ := -50 * Q
  let finish := walkFinish guard lead shifts
  let least := reservoirWalkLeast Q guard shifts
  let trace := auxiliaryTrace guard lead shifts
  let tail := straightRun Q least 19
  let headRun := straightRun Q lead 49
  have hTrace := auxiliary_trace_disjoint hGuard lead shifts hShifts
  change trace.Nodup ∧ finish ≤ lead ∧ ∀ t ∈ trace, finish ≤ t ∧ t < lead at hTrace
  have hTail := straightRun_interior hQ least 19
  rw [show (straightRun Q least 19).target = finish from reservoirWalkTail_target Q guard shifts] at hTail
  have hHead := straightRun_interior hQ lead 49
  have hLow : least < finish := sub_lt_self _ (mul_pos (by decide : 0 < (20 : ℤ)) hQ)
  have hTailTrace : (tail.interior ++ trace).Nodup := List.nodup_append.mpr ⟨hTail.1, hTrace.1, by
    intro a ha b hb he
    have hA := (hTail.2 a ha).2
    have hB := (hTrace.2.2 b hb).1
    omega⟩
  have hMid (x : ℤ) (hx : x ∈ tail.interior ++ trace) : least < x ∧ x < lead := by
    rcases List.mem_append.mp hx with h | h
    · have hx' := hTail.2 x h
      exact ⟨hx'.1, hx'.2.trans_le hTrace.2.1⟩
    · have hx' := hTrace.2.2 x h
      exact ⟨hLow.trans_le hx'.1, hx'.2⟩
  have hRight : (lead :: headRun.interior).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ (hHead.2 _ h).1), hHead.1⟩
  have hHeadLo (x : ℤ) (hx : x ∈ lead :: headRun.interior) : lead ≤ x := by
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_rfl
    · exact (hHead.2 x hm).1.le
  have hSites : (reservoirWalkSites Q guard shifts).Nodup := by
    exact List.nodup_append.mpr ⟨hTailTrace, hRight, fun a ha b hb he =>
      (not_lt_of_ge (hHeadLo b hb)) (he ▸ (hMid a ha).2)⟩
  have hBounds (x : ℤ) (hx : x ∈ reservoirWalkSites Q guard shifts) : least < x ∧
      (x ≤ lead ∨ ∃ i : ℕ, 1 ≤ i ∧ i < 50 ∧ x = -(i : ℤ) * Q) := by
    rcases List.mem_append.mp hx with hm | hr
    · exact ⟨(hMid x hm).1, Or.inl (hMid x hm).2.le⟩
    · have hxLow := (hLow.trans_le hTrace.2.1).trans_le (hHeadLo x hr)
      refine ⟨hxLow, ?_⟩
      rcases List.mem_cons.mp hr with rfl | hp
      · exact Or.inl le_rfl
      · obtain ⟨j, hJ, hMax, he⟩ := straightRun_interior_sites Q lead 49 x hp
        refine Or.inr ⟨50 - j, by omega, by omega, ?_⟩
        rw [he, Nat.cast_sub (show j ≤ 50 by omega)]
        dsimp [lead]
        push_cast
        ring
  exact ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ (hBounds least h).1), hSites⟩, hBounds⟩

theorem reservoirWalkBlock_indices {Q guard : ℤ} (hGuard : 0 < guard) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    let entries := auxiliaryEntries guard (-50 * Q) shifts
    let block := fun i : Fin entries.length => walkBlock guard entries[i.val].1 entries[i.val].2
    Function.Injective (fun i => (block i).source) ∧ Function.Injective (fun i => (block i).target) ∧
    ∀ i, let b := block i
      (b.source ∈ reservoirWalkSites Q guard shifts ∧ b.target ∈ reservoirWalkSites Q guard shifts) ∧
        reservoirWalkLeast Q guard shifts + 20 * Q ≤ b.source ∧
        reservoirWalkLeast Q guard shifts + 20 * Q ≤ b.target ∧ b.source ≤ -50 * Q ∧ b.target ≤ -50 * Q := by
  intro entries block
  have hBlocks := auxiliary_blocks_disjoint hGuard (-50 * Q) shifts hShifts
  rw [← auxiliaryEntries_blocks] at hBlocks
  have hEntry := auxiliaryEntries_distinct hGuard (-50 * Q) shifts hShifts
  have hInjective (pick : AuxiliaryBlock → ℤ) (hPick : ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick).Nodup) :
      Function.Injective (fun i => pick (block i)) := by
    intro i j he
    have hI : i.val < ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick).length := by simpa
    have hJ : j.val < ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick).length := by simpa
    apply Fin.ext
    exact hPick.getElem_inj_iff.mp (show ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick)[i.val]'hI =
      ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick)[j.val]'hJ from by simpa [block] using he)
  refine ⟨hInjective _ hBlocks.1, hInjective _ hBlocks.2.1, ?_⟩
  intro i b
  let e := entries[i.val]
  have he : e ∈ entries := List.getElem_mem _
  have hRaw := auxiliaryEntries_endpoints guard (-50 * Q) shifts e he
  have hInto (x : ℤ) (hx : x ∈ (-50 * Q) :: auxiliaryTrace guard (-50 * Q) shifts) :
      x ∈ reservoirWalkSites Q guard shifts := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  have hAt := hEntry.2 e he
  have hBlock := walkBlock_spec (current := e.1) hGuard (hShifts _ (by
    rw [← auxiliaryEntries_shifts guard (-50 * Q) shifts]
    exact List.mem_map.mpr ⟨e, he, rfl⟩))
  change b.source ∈ (-50 * Q) :: auxiliaryTrace guard (-50 * Q) shifts ∧
    b.target ∈ (-50 * Q) :: auxiliaryTrace guard (-50 * Q) shifts at hRaw
  change e.1 ≤ -50 * Q ∧ walkFinish guard (-50 * Q) shifts ≤ b.low ∧ b.source ≤ -50 * Q ∧ b.target < -50 * Q at hAt
  have hLow : walkFinish guard (-50 * Q) shifts ≤ b.source ∧ walkFinish guard (-50 * Q) shifts ≤ b.target :=
    ⟨hAt.2.1.trans hBlock.2.1.le, hAt.2.1.trans hBlock.2.2.1⟩
  refine ⟨⟨hInto _ hRaw.1, hInto _ hRaw.2⟩, ?_, ?_, hAt.2.2.1, hAt.2.2.2.le⟩
  · simpa [reservoirWalkLeast, sub_add_cancel] using hLow.1
  · simpa [reservoirWalkLeast, sub_add_cancel] using hLow.2

end Lax902677Proofs.Compact

end
