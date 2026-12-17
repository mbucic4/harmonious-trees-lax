import Lax902677Proofs.RootedChains

/-!
The shallow-branch constructions. The parent slots are read in parent-before-child order.
-/

namespace Lax902677Proofs.ShallowBranches

open Lax902677Proofs.RootedChains

/-- At each step, the parent slot refers to one of the labels already assigned.
Newly assigned vertices are prepended to the list, making slot zero the newest. -/
def ValidSlots (seen : Nat) : List Nat → Prop
  | [] => True
  | slot :: rest => slot < seen ∧ ValidSlots (seen + 1) rest

structure ExtremeStep where
  high : Int
  depth : Int
  row : Int
  colour : Int

/-- `depth` is the magnitude of the negative extreme. Negative parents extend
the positive end and positive parents extend the negative end. -/
def extremeStep (high depth parent : Int) : ExtremeStep :=
  if parent < 0 then ⟨high - parent, depth, high - parent, high⟩
  else ⟨high, depth + parent, -(depth + parent), -depth⟩

theorem extreme_step_colour (high depth parent : Int) :
    (extremeStep high depth parent).colour = (extremeStep high depth parent).row + parent := by
  by_cases h : parent < 0 <;> simp [extremeStep, h] <;> omega

theorem extreme_step_bounds {x y parent : Int} (hx : 0 ≤ x) (hy : 0 < y) (hp : parent ≠ 0) :
    let step := extremeStep x y parent
    x ≤ step.high ∧ y ≤ step.depth ∧
      (x < step.row ∨ step.row < -y) ∧ step.row ≠ 0 ∧ -step.depth ≤ step.row ∧ step.row ≤ step.high := by
  by_cases h : parent < 0 <;> simp [extremeStep, h] <;> omega

theorem extreme_step_balance (x y parent : Int) :
    let step := extremeStep x y parent
    [x, -y, step.row].Perm [step.high, -step.depth, step.colour] := by
  by_cases h : parent < 0
  · simp only [extremeStep, if_pos h]
    exact (List.perm_middle (a := x - parent) (l₁ := [x, -y]) (l₂ := [])).trans
      ((List.Perm.swap _ _ []).cons _)
  · simp only [extremeStep, if_neg h]
    exact (List.Perm.swap _ _ []).cons _

structure ExtremeRun where
  high : Int
  depth : Int
  rows : List Int
  colours : List Int

def extremeRun (x y : Int) (seen : List Int) : List Nat → ExtremeRun
  | [] => ⟨x, y, [], []⟩
  | slot :: rest =>
    let parent := seen[slot]?.getD 0
    let step := extremeStep x y parent
    let tail := extremeRun step.high step.depth (step.row :: seen) rest
    ⟨tail.high, tail.depth, step.row :: tail.rows, step.colour :: tail.colours⟩

/-- The two current extrema are counted with the rows until they appear as
incoming colours. The remaining rows are distinct and satisfy their bounds. -/
theorem extreme_run_data (x y : Int) (seen : List Int) (plan : List Nat)
    (hx : 0 ≤ x) (hy : 0 < y) (hseen : seen.Nodup)
    (hb : ∀ a ∈ seen, a ≠ 0 ∧ -y ≤ a ∧ a ≤ x)
    (hplan : ValidSlots seen.length plan) :
    let run := extremeRun x y seen plan
    x ≤ run.high ∧ y ≤ run.depth ∧ (seen ++ run.rows).Nodup ∧
      (∀ a ∈ seen ++ run.rows, a ≠ 0 ∧ -run.depth ≤ a ∧ a ≤ run.high) ∧
      (x :: -y :: run.rows).Perm (run.high :: -run.depth :: run.colours) := by
  induction plan generalizing x y seen with
  | nil => simpa [extremeRun] using And.intro hseen hb
  | cons slot rest ih =>
    obtain ⟨hslot, hrest⟩ := hplan
    let parent := seen[slot]?.getD 0
    have hp : parent ∈ seen := by
      simp only [parent, List.getElem?_eq_getElem hslot, Option.getD_some]
      exact List.mem_of_getElem rfl
    let step := extremeStep x y parent
    obtain ⟨hh, hd, hout, hnz, hlo, hup⟩ := extreme_step_bounds hx hy (hb parent hp).1
    change x ≤ step.high at hh
    change y ≤ step.depth at hd
    change x < step.row ∨ step.row < -y at hout
    change step.row ≠ 0 at hnz
    change -step.depth ≤ step.row at hlo
    change step.row ≤ step.high at hup
    have hnew : (step.row :: seen).Nodup := List.nodup_cons.mpr ⟨by
      intro hm
      obtain ⟨_, hleft, hright⟩ := hb step.row hm
      omega, hseen⟩
    have hnewb : ∀ a ∈ step.row :: seen, a ≠ 0 ∧ -step.depth ≤ a ∧ a ≤ step.high := by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨hnz, hlo, hup⟩
      · obtain ⟨hn, hl, hr⟩ := hb a hm
        exact ⟨hn, by omega, by omega⟩
    let tail := extremeRun step.high step.depth (step.row :: seen) rest
    obtain ⟨hhigh, hdepth, hrows, hrbounds, hperm⟩ := ih step.high step.depth (step.row :: seen)
      (by omega) (by omega) hnew hnewb hrest
    have hmove : (seen ++ step.row :: tail.rows).Perm ((step.row :: seen) ++ tail.rows) :=
      List.perm_middle
    refine ⟨Int.le_trans hh hhigh, Int.le_trans hd hdepth, hmove.symm.nodup hrows,
      fun a ha => hrbounds a (hmove.mem_iff.mp ha), ?_⟩
    change (x :: -y :: step.row :: tail.rows).Perm (tail.high :: -tail.depth :: step.colour :: tail.colours)
    exact ((extreme_step_balance x y parent).append_right tail.rows).trans
      ((List.perm_middle (l₁ := [step.high, -step.depth])).trans
        ((hperm.cons step.colour).trans (List.perm_middle (l₁ := [tail.high, -tail.depth])).symm))

/-- The positive extreme is nonzero after the first valid descendant of `u`.
That descendant must have parent `u`, whose label is `-1`. -/
theorem initial_extreme_is_positive {slot : Nat} {rest : List Nat}
    (hplan : ValidSlots 1 (slot :: rest)) : 0 < (extremeRun 0 1 [-1] (slot :: rest)).high := by
  have hslot : slot = 0 := by have h := hplan.1; omega
  subst slot
  have hd := extreme_run_data 1 1 [1, -1] rest (by decide) (by decide) (by decide)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha;
        rcases ha with rfl | rfl <;> decide) hplan.2
  exact hd.1

/-- Leaves at a single positive parent give a decreasing chain of negatives. -/
def negativeLeaves (parent depth : Int) : Nat → List Int
  | 0 => []
  | k + 1 => -(depth + parent) :: negativeLeaves parent (depth + parent) k

def negativeColours (parent depth : Int) : Nat → List Int
  | 0 => []
  | k + 1 => -depth :: negativeColours parent (depth + parent) k

theorem negative_colours_are_edge_sums (parent depth : Int) (k : Nat) :
    negativeColours parent depth k = (negativeLeaves parent depth k).map (· + parent) := by
  induction k generalizing depth with
  | zero => rfl
  | succ k ih => simp only [negativeColours, negativeLeaves, List.map_cons, ih]; congr 1; omega

theorem negative_leaves_data {parent : Int} (hp : 0 < parent) (depth : Int) (k : Nat) :
    (negativeLeaves parent depth k).Nodup ∧ ∀ a ∈ negativeLeaves parent depth k, a < -depth := by
  induction k generalizing depth with
  | zero => simp [negativeLeaves]
  | succ k ih =>
    obtain ⟨hnd, hb⟩ := ih (depth + parent)
    simp only [negativeLeaves, List.nodup_cons, List.mem_cons]
    refine ⟨⟨?_, hnd⟩, ?_⟩
    · intro hm
      have h := hb _ hm
      omega
    · intro a hm
      rcases hm with rfl | hm
      · omega
      · have h := hb _ hm
        omega

theorem negative_leaves_balance (parent depth : Int) (k : Nat) :
    (-(depth + (k : Int) * parent) :: negativeColours parent depth k).Perm
      (-depth :: negativeLeaves parent depth k) := by
  induction k generalizing depth with
  | zero => simp [negativeLeaves, negativeColours]
  | succ k ih =>
    rw [negativeColours, negativeLeaves]
    have h := (List.Perm.swap _ _ _).trans ((ih (depth + parent)).cons (-depth))
    have hm : depth + (k.succ : Nat) * parent = depth + parent + (k : Int) * parent := by
      simp only [Int.natCast_succ]; grind
    rw [hm]
    exact h

theorem extreme_attach_balance {x y parent missing : Int} {rows colours leaves leafColours : List Int}
    (hbody : (x :: -y :: colours).Perm (0 :: -1 :: rows))
    (hleaves : (missing :: leafColours).Perm (-y :: leaves)) :
    (missing :: parent :: x :: (colours ++ leafColours)).Perm
      (0 :: parent :: -1 :: (rows ++ leaves)) := by
  have h₁ : (missing :: parent :: x :: (colours ++ leafColours)).Perm
      ((parent :: x :: colours) ++ (missing :: leafColours)) :=
    (List.perm_middle (a := missing) (l₁ := parent :: x :: colours) (l₂ := leafColours)).symm
  have h₂ := hleaves.append_left (parent :: x :: colours)
  have h₃ := (List.perm_middle (a := -y) (l₁ := colours) (l₂ := leaves)).cons x |>.cons parent
  have h₄ := (hbody.append_right leaves).cons parent
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (List.Perm.swap _ _ _))))

/-- With one nonleaf child of `p`, execute the alternating-sign rule at
every proper descendant of that child, then put `high + 1` at `p`. -/
theorem shallow_one_nonleaf (slot : Nat) (rest : List Nat) (leafCount : Nat)
    (hplan : ValidSlots 1 (slot :: rest)) :
    let run := extremeRun 0 1 [-1] (slot :: rest)
    let parent := run.high + 1
    let vertices := 0 :: parent :: -1 :: (run.rows ++ negativeLeaves parent run.depth leafCount)
    let edges := parent :: run.high :: (run.colours ++ negativeColours parent run.depth leafCount)
    let missing := -(run.depth + (leafCount : Int) * parent)
    vertices.Nodup ∧ (missing :: edges).Perm vertices := by
  dsimp only
  let run := extremeRun 0 1 [-1] (slot :: rest)
  let parent := run.high + 1
  have hi : ∀ a ∈ ([-1] : List Int), a ≠ 0 ∧ -(1 : Int) ≤ a ∧ a ≤ 0 := by
    intro a hm
    rw [List.mem_singleton] at hm
    subst a
    decide
  obtain ⟨hh, hd, hnd, hb, hperm⟩ := extreme_run_data 0 1 [-1] (slot :: rest)
    (by decide) (by decide) (by simp) hi hplan
  change 0 ≤ run.high at hh
  change 1 ≤ run.depth at hd
  change ∀ a ∈ [-1] ++ run.rows, a ≠ 0 ∧ -run.depth ≤ a ∧ a ≤ run.high at hb
  have hp : 0 < parent := by change 0 < run.high + 1; omega
  have hp' : run.high < parent := by change run.high < run.high + 1; omega
  have hbody : (run.high :: -run.depth :: run.colours).Perm (0 :: -1 :: run.rows) := hperm.symm
  obtain ⟨hLeaf, hLeafb⟩ := negative_leaves_data hp run.depth leafCount
  have hAssembly : (([-1] ++ run.rows) ++ negativeLeaves parent run.depth leafCount).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, hLeaf, ?_⟩
    intro a ha b hb' he
    have h₁ := (hb a ha).2.1
    have h₂ := hLeafb b hb'
    omega
  change (0 :: parent :: -1 :: (run.rows ++ negativeLeaves parent run.depth leafCount)).Nodup ∧ _
  refine ⟨?_, extreme_attach_balance hbody (negative_leaves_balance parent run.depth leafCount)⟩
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    rcases List.mem_cons.mp hm with he | hm
    · omega
    · change 0 ∈ ([-1] ++ run.rows) ++ negativeLeaves parent run.depth leafCount at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact (hb 0 hm).1 rfl
      · have h := hLeafb 0 hm
        omega
  · intro hm
    change parent ∈ ([-1] ++ run.rows) ++ negativeLeaves parent run.depth leafCount at hm
    rcases List.mem_append.mp hm with hm | hm
    · have h := (hb parent hm).2.2
      omega
    · have h := hLeafb parent hm
      omega
  · exact hAssembly

/-- When `p` has no nonleaf child, use label one at `p` and successive negative
integers at its leaves. This includes the single edge from the root to `p`. -/
theorem shallow_no_nonleaf (leafCount : Nat) :
    let vertices := 0 :: 1 :: negativeLeaves 1 0 leafCount
    let edges := 1 :: negativeColours 1 0 leafCount
    vertices.Nodup ∧ ((-(leafCount : Int)) :: edges).Perm vertices := by
  dsimp only
  obtain ⟨hnd, hb⟩ := negative_leaves_data (parent := 1) (by decide) 0 leafCount
  refine ⟨?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, hnd⟩
    · intro hm
      rcases List.mem_cons.mp hm with h | h
      · omega
      · have hh := hb 0 h
        omega
    · intro hm
      have h := hb 1 hm
      omega
  · have h := negative_leaves_balance 1 0 leafCount
    simp only [Int.mul_one, Int.zero_add, Int.neg_zero] at h
    exact (List.Perm.swap _ _ _).trans ((h.cons 1).trans (List.Perm.swap _ _ _))

/-! The explicit shallow two-child construction, in the basis `X,T`. -/

def addPair (u v : LinearCoeff) : LinearCoeff := (u.1 + v.1, u.2 + v.2)

def shallowP (s : Coeff) : LinearCoeff := (-(s.1 : Int), -(s.2 : Int))

def shallowZ (s : Coeff) : LinearCoeff := (-(s.1 : Int), 1 - (s.2 : Int))

def zInserted (s : Coeff) (i : Nat) : LinearCoeff :=
  (1 + (i : Int) * s.1, (i : Int) * (s.2 - 1 : Int))

def lastInserted (s : Coeff) (b : Nat) (j : Int) : LinearCoeff :=
  (1 + (s.1 : Int) * ((b : Int) - j), (s.2 : Int) * ((b : Int) - j) - b)

theorem z_inserted_first_gt {s : Coeff} {i : Nat} (hc : 0 < s.1) (hi : 0 < i) :
    (s.1 : Int) < (zInserted s i).1 := by
  have hm := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (i : Int) by omega)
    (show 0 ≤ (s.1 : Int) by omega)
  simp only [Int.one_mul] at hm
  change (s.1 : Int) < 1 + (i : Int) * s.1
  omega

theorem z_inserted_injective {s : Coeff} {i l : Nat} (hc : 0 < s.1)
    (he : zInserted s i = zInserted s l) : i = l := by
  have h := congrArg Prod.fst he
  have hz : ((i : Int) - l) * s.1 = 0 := by simp only [zInserted] at h; grind
  have h₀ := (Int.mul_eq_zero.mp hz).resolve_right (by omega)
  omega

theorem last_inserted_injective {s : Coeff} {b : Nat} {i j : Int} (hc : 0 < s.1)
    (he : lastInserted s b i = lastInserted s b j) : i = j := by
  have h := congrArg Prod.fst he
  have hz : (s.1 : Int) * (i - j) = 0 := by simp only [lastInserted] at h; grind
  have h₀ := (Int.mul_eq_zero.mp hz).resolve_left (by omega)
  omega

/-- Every last insertion lies above the `X`-range of the branch, or has a
negative `T` coefficient. The assumption `j ≠ 0` is needed when `b = 0`. -/
theorem last_inserted_outside_nonnegative {s : Coeff} {b : Nat} {j : Int}
    (hc : 0 < s.1) (hd : 0 < s.2) (hj : j ≠ 0) :
    (s.1 : Int) < (lastInserted s b j).1 ∨ (lastInserted s b j).2 < 0 := by
  by_cases hb : j < b
  · left
    have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (b : Int) - j by omega)
      (show 0 ≤ (s.1 : Int) by omega)
    simp only [Int.mul_one] at hm
    change (s.1 : Int) < 1 + (s.1 : Int) * ((b : Int) - j)
    omega
  · right
    change (s.2 : Int) * ((b : Int) - j) - b < 0
    by_cases hb₀ : b = 0
    · have hm := Int.mul_lt_mul_of_pos_left (show (b : Int) - j < 0 by omega)
        (show 0 < (s.2 : Int) by omega)
      simp only [Int.mul_zero] at hm
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left (show (b : Int) - j ≤ 0 by omega)
        (show 0 ≤ (s.2 : Int) by omega)
      simp only [Int.mul_zero] at hm
      omega

theorem last_inserted_ne_z_inserted {s : Coeff} {b i : Nat} {j : Int}
    (hc : 0 < s.1) (hj : j ≠ 0) : lastInserted s b j ≠ zInserted s i := by
  intro he
  obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
  have hm : (s.1 : Int) * (((b : Int) - j) - i) = 0 := by grind
  have hz := (Int.mul_eq_zero.mp hm).resolve_left (by omega)
  have he' : (b : Int) - j = i := by omega
  have he'' : (s.2 : Int) * ((b : Int) - j) - b = (i : Int) * ((s.2 : Int) - 1) := he₂
  rw [he'] at he''
  have hEq : b = i := by grind
  omega

/-- The only way a last insertion can have the same `X` coefficient as
`P` or `T+P` gives an even smaller `T` coefficient. -/
theorem last_inserted_at_negative_first {s : Coeff} {b : Nat} {j : Int}
    (hc : 0 < s.1) (hd : 0 < s.2) (he : (lastInserted s b j).1 = -(s.1 : Int)) :
    (lastInserted s b j).2 < -(s.2 : Int) := by
  let r := j - (b : Int) - 1
  have hr : (s.1 : Int) * r = 1 := by simp only [r, lastInserted] at *; grind
  have hr₀ : 0 < r := by
    by_cases h : 0 < r
    · exact h
    · have hm := Int.mul_le_mul_of_nonneg_left (show r ≤ 0 by omega) (show 0 ≤ (s.1 : Int) by omega)
      rw [hr, Int.mul_zero] at hm
      omega
  have hc₁ : (s.1 : Int) = 1 := by
    have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ r by omega) (show 0 ≤ (s.1 : Int) by omega)
    rw [hr, Int.mul_one] at hm
    omega
  have hr₁ : r = 1 := by rw [hc₁, Int.one_mul] at hr; exact hr
  have hj : j = (b : Int) + 2 := by dsimp [r] at hr₁; omega
  change (s.2 : Int) * ((b : Int) - j) - b < -(s.2 : Int)
  rw [show (b : Int) - j = -2 by omega]
  omega

theorem last_inserted_ne_specials {s : Coeff} {b : Nat} {j : Int}
    (hc : 0 < s.1) (hd : 0 < s.2) :
    lastInserted s b j ≠ shallowP s ∧ lastInserted s b j ≠ shallowZ s := by
  constructor <;> intro he <;>
    have h₁ := congrArg Prod.fst he <;>
    have h₂ := congrArg Prod.snd he <;>
    have h := last_inserted_at_negative_first hc hd h₁ <;>
    rw [h₂] at h <;>
    dsimp [shallowP, shallowZ] at h <;> omega

/-- The label that reaches `target` after adding `shift` `i` times. -/
def prependRow (target shift : LinearCoeff) (i : Nat) : LinearCoeff :=
  (target.1 - i * shift.1, target.2 - i * shift.2)

def prependRows (target shift : LinearCoeff) (k : Nat) : List LinearCoeff :=
  (List.range k).reverse.map (fun i => prependRow target shift (i + 1))

theorem prepend_row_step (target shift : LinearCoeff) (k : Nat) :
    addPair (prependRow target shift (k + 1)) shift = prependRow target shift k := by
  apply Prod.ext <;> simp [prependRow, addPair] <;> grind

theorem prepend_chain_output (target shift : LinearCoeff) (k : Nat) :
    output addPair (prependRow target shift k) (List.replicate k shift) = target := by
  induction k with
  | zero => simp [output, prependRow]
  | succ k ih => simp [List.replicate_succ, output, prepend_row_step, ih]

theorem prepend_chain_labels (target shift : LinearCoeff) (k : Nat) :
    labels addPair (prependRow target shift k) (List.replicate k shift) = prependRows target shift k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, labels, prepend_row_step, ih]
    simp [prependRows, List.range_succ, List.reverse_append]

def shallowShift (s : Coeff) (atP : Bool) : LinearCoeff :=
  if atP then shallowP s else asLinear s

def signedInsertion (atP : Bool) (i : Nat) : Int := if atP then -(i : Int) else (i : Int)

def shallowR (s : Coeff) (b : Nat) : LinearCoeff := prependRow (asLinear start) (shallowZ s) b

theorem z_insertion_formula (s : Coeff) (i : Nat) :
    prependRow (asLinear start) (shallowZ s) i = zInserted s i := by
  apply Prod.ext <;> simp [prependRow, zInserted, shallowZ, asLinear, start] <;> grind

theorem last_insertion_formula (s : Coeff) (b i : Nat) (atP : Bool) :
    prependRow (shallowR s b) (shallowShift s atP) i = lastInserted s b (signedInsertion atP i) := by
  cases atP <;> apply Prod.ext <;>
    simp [prependRow, shallowR, shallowZ, shallowShift, shallowP, signedInsertion, lastInserted, asLinear, start] <;> grind

def shallowZRows (s : Coeff) (b : Nat) : List LinearCoeff :=
  (List.range b).reverse.map (fun i => zInserted s (i + 1))

def shallowLastRows (s : Coeff) (b k : Nat) (atP : Bool) : List LinearCoeff :=
  (List.range k).reverse.map (fun i => lastInserted s b (signedInsertion atP (i + 1)))

def shallowTwoForms (vs : List Coeff) (b k : Nat) (atP : Bool) : List LinearCoeff :=
  let s := output plus start vs
  [shallowP s, shallowZ s] ++
    ((root :: trace start vs).map asLinear ++ (shallowZRows s b ++ shallowLastRows s b k atP))

theorem shallow_two_forms_data (first : Coeff) (rest : List Coeff) (b k : Nat) (atP : Bool)
    (hv : EarlierParents [root] start (first :: rest)) :
    (shallowTwoForms (first :: rest) b k atP).Nodup ∧
      (0, 0) ∉ shallowTwoForms (first :: rest) b k atP := by
  let vs := first :: rest
  let s := output plus start vs
  let fixed := [shallowP s, shallowZ s]
  let vRows := root :: trace start vs
  let zRows := shallowZRows s b
  let lastRows := shallowLastRows s b k atP
  obtain ⟨hc, hd, hvnd, hvprops⟩ := fixed_chain_data hv
  change 0 < s.1 at hc
  change 0 < s.2 at hd
  have vdata (a : Coeff) (ha : a ∈ vRows) : a ≠ (0, 0) ∧ a.1 ≤ s.1 := by
    rcases List.mem_cons.mp ha with he | hm
    · subst a
      exact ⟨by decide, Nat.zero_le _⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact ⟨(hvprops a (List.mem_cons_of_mem _ hm)).1, (chain_coefficients_le_output _ _ hm).1⟩
      · rw [List.mem_singleton] at hm
        change a = s at hm
        subst a
        exact ⟨by intro h; simp [h] at hc, Nat.le_refl _⟩
  have fdata (a : LinearCoeff) (ha : a ∈ fixed) : a.1 = -(s.1 : Int) := by
    simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  have fixedNd : fixed.Nodup := by
    change [shallowP s, shallowZ s].Nodup
    rw [List.nodup_cons]
    refine ⟨?_, by simp⟩
    intro he
    have he' := congrArg Prod.snd (List.mem_singleton.mp he)
    simp only [shallowP, shallowZ] at he'
    omega
  have zdata {a : LinearCoeff} (ha : a ∈ zRows) : ∃ i : Nat, 0 < i ∧ a = zInserted s i := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact ⟨i + 1, by omega, rfl⟩
  have ldata {a : LinearCoeff} (ha : a ∈ lastRows) : ∃ j : Int, j ≠ 0 ∧ a = lastInserted s b j := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact ⟨signedInsertion atP (i + 1), by cases atP <;> simp [signedInsertion] <;> omega, rfl⟩
  have znd : zRows.Nodup := list_nodup_map_on ((List.reverse_perm _).symm.nodup List.nodup_range) (by
    intro i _ j _ he
    have h := z_inserted_injective hc he
    omega)
  have lnd : lastRows.Nodup := list_nodup_map_on ((List.reverse_perm _).symm.nodup List.nodup_range) (by
    intro i _ j _ he
    have h := last_inserted_injective hc he
    cases atP <;> simp only [signedInsertion, Bool.false_eq_true, ite_false, ite_true] at h <;> omega)
  change (fixed ++ (vRows.map asLinear ++ (zRows ++ lastRows))).Nodup ∧
    (0, 0) ∉ fixed ++ (vRows.map asLinear ++ (zRows ++ lastRows))
  constructor
  · rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨fixedNd, ⟨list_nodup_map_on hvnd (fun _ _ _ _ he => asLinear_injective he),
      ⟨znd, lnd, ?_⟩, ?_⟩, ?_⟩
    · intro u hu v hvm he
      obtain ⟨i, _, rfl⟩ := zdata hu
      obtain ⟨j, hj, rfl⟩ := ldata hvm
      exact last_inserted_ne_z_inserted hc hj he.symm
    · intro a ha v hvm he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      have h₁ := (vdata u hu).2
      rcases List.mem_append.mp hvm with hvz | hvl
      · obtain ⟨i, hi, rfl⟩ := zdata hvz
        have hi' := z_inserted_first_gt hc hi
        rw [← he] at hi'
        exact (Int.not_lt_of_ge (Int.ofNat_le.mpr h₁)) hi'
      · obtain ⟨j, hj, rfl⟩ := ldata hvl
        have hl := last_inserted_outside_nonnegative (b := b) hc hd hj
        rw [← he] at hl
        exact hl.elim (Int.not_lt_of_ge (Int.ofNat_le.mpr h₁))
          (Int.not_lt_of_ge (asLinear_nonnegative u).2)
    · intro a ha v hvm he
      have h₁ := fdata a ha
      rcases List.mem_append.mp hvm with hvv | hrest
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hvv
        rw [he] at h₁
        have hn := (asLinear_nonnegative u).1
        omega
      · rcases List.mem_append.mp hrest with hvz | hvl
        · obtain ⟨i, hi, rfl⟩ := zdata hvz
          have hn := z_inserted_first_gt hc hi
          rw [he] at h₁
          omega
        · obtain ⟨j, _, rfl⟩ := ldata hvl
          simp only [fixed, List.mem_cons, List.not_mem_nil, or_false] at ha
          exact ha.elim (fun h => (last_inserted_ne_specials hc hd).1 (he.symm.trans h))
            (fun h => (last_inserted_ne_specials hc hd).2 (he.symm.trans h))
  · intro he
    rcases List.mem_append.mp he with he | he
    · have h := fdata (0, 0) he
      change (0 : Int) = -(s.1 : Int) at h
      omega
    · rcases List.mem_append.mp he with hvv | hh
      · obtain ⟨u, hu, he⟩ := List.mem_map.mp hvv
        exact (vdata u hu).1 (asLinear_injective he)
      · rcases List.mem_append.mp hh with hvz | hvl
        · obtain ⟨i, hi, he⟩ := zdata hvz
          have h := z_inserted_first_gt hc hi
          rw [← he] at h
          change (s.1 : Int) < 0 at h
          omega
        · obtain ⟨j, hj, he⟩ := ldata hvl
          have h := last_inserted_outside_nonnegative (b := b) hc hd hj
          rw [← he] at h
          exact h.elim (by omega) (by omega)

def oppositeRows (shift : Int) (starts : List Int) : List Int :=
  starts.flatMap fun a => [a, a + shift]

def oppositeColours (shift : Int) (starts : List Int) : List Int :=
  starts.flatMap fun a => [a + shift, a + shift + (-shift)]

theorem opposite_colours_perm (shift : Int) (starts : List Int) :
    (oppositeColours shift starts).Perm (oppositeRows shift starts) := by
  induction starts with
  | nil => exact .nil
  | cons a rest ih =>
    simp only [oppositeColours, oppositeRows, List.flatMap_cons, List.cons_append, List.nil_append]
    have he : a + shift + (-shift) = a := by omega
    rw [he]
    exact (List.Perm.swap _ _ _).trans ((ih.cons (a + shift)).cons a)

theorem append_fresh_opposite_pairs (shift : Int) (hshift : shift ≠ 0)
    (rows : List Int) (hrows : rows.Nodup) (count : Nat) :
    ∃ starts : List Int, starts.length = count ∧ (rows ++ oppositeRows shift starts).Nodup := by
  have bounded (xs : List Int) : ∃ bound : Int, ∀ a ∈ xs, a ≤ bound := by
    induction xs with
    | nil => exact ⟨0, by simp⟩
    | cons a xs ih =>
      obtain ⟨bound, hb⟩ := ih
      refine ⟨max a bound, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have h := hb v hv
        omega
  induction count generalizing rows with
  | zero => exact ⟨[], rfl, by simpa [oppositeRows] using hrows⟩
  | succ n ih =>
    obtain ⟨bound, hb⟩ := bounded rows
    let x := max bound (bound - shift) + 1
    have h₁ : bound < x := by dsimp [x]; omega
    have h₂ : bound < x + shift := by dsimp [x]; omega
    have hn : (rows ++ [x, x + shift]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hrows, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, by simp⟩
        intro hm
        have he := List.mem_singleton.mp hm
        exact hshift (by omega)
      · intro a ha b hm he
        rcases List.mem_cons.mp hm with rfl | hm
        · have h := hb a ha
          omega
        · obtain rfl := List.mem_singleton.mp hm
          have h := hb a ha
          omega
    obtain ⟨starts, hlen, hnd⟩ := ih (rows ++ [x, x + shift]) hn
    exact ⟨x :: starts, by simp [hlen], by simpa [oppositeRows, List.append_assoc] using hnd⟩

theorem shallow_colour_reorder {α : Type} (zero p z t u : α)
    (last leaves descendants : List α) :
    (([p, zero, z, t] ++ (last ++ (leaves ++ descendants))) ++ [u]).Perm
      ([zero, p, z, t] ++ (descendants ++ ([u] ++ (leaves ++ last)))) := by
  have hcore : ((last ++ (leaves ++ descendants)) ++ [u]).Perm
      (descendants ++ ([u] ++ (leaves ++ last))) := by
    have h₁ := List.perm_append_comm (l₁ := last ++ leaves) (l₂ := descendants ++ [u])
    have h₂ := (List.perm_append_comm (l₁ := last) (l₂ := leaves)).append_left (descendants ++ [u])
    simpa only [List.append_assoc] using h₁.trans h₂
  have hhead := (List.Perm.swap p zero [z, t]).append_right (descendants ++ ([u] ++ (leaves ++ last)))
  have hmove : (([p, zero, z, t] ++ (last ++ (leaves ++ descendants))) ++ [u]).Perm
      ([p, zero, z, t] ++ (descendants ++ ([u] ++ (leaves ++ last)))) := by
    simpa only [List.append_assoc] using hcore.append_left [p, zero, z, t]
  exact hmove.trans hhead.symm

theorem evaluate_pair_add (base : Int) (u v : LinearCoeff) :
    evaluatePair base (addPair u v) = evaluatePair base u + evaluatePair base v := by
  simp [evaluatePair, evaluate, addPair]
  grind

theorem as_linear_add_pair (u v : Coeff) : asLinear (plus u v) = addPair (asLinear u) (asLinear v) := by
  simp [asLinear, plus, addPair]

def shallowTwoColours (base : Int) (vs : List Coeff) (b k : Nat) (atP : Bool) : List Int :=
  let s := output plus start vs
  let val := evaluatePair base
  let vp := val (shallowP s)
  let vu := val (asLinear s)
  let vt := val (asLinear root)
  let vz := val (shallowZ s)
  let shift := shallowShift s atP
  let input := val (prependRow (shallowR s b) shift k)
  let chain := List.replicate k (val shift) ++ (List.replicate b vz ++ vs.map (val ∘ asLinear))
  [vp, vp + vu, vp + vt, vu + vz] ++ colours Int.add input chain

/-- The shallow two-child schedule before adding matched leaf pairs. -/
theorem shallow_two_before_pairs (first : Coeff) (rest : List Coeff) (b k : Nat) (atP : Bool)
    (hv : EarlierParents [root] start (first :: rest)) :
    ∃ base : Int,
      let vs := first :: rest
      let s := output plus start vs
      let val := evaluatePair base
      let vp := val (shallowP s)
      let input := val (prependRow (shallowR s b) (shallowShift s atP) k)
      let vertices := 0 :: (shallowTwoForms vs b k atP).map val
      vp ≠ 0 ∧ vertices.Nodup ∧ (input :: shallowTwoColours base vs b k atP).Perm vertices := by
  let vs := first :: rest
  let s := output plus start vs
  let forms := shallowTwoForms vs b k atP
  obtain ⟨hForms, hZero⟩ := shallow_two_forms_data first rest b k atP hv
  obtain ⟨base, hInj, hNonzero⟩ := evaluate_pair_specialization forms
  let val := evaluatePair base
  let vp := val (shallowP s)
  let vu := val (asLinear s)
  let vt := val (asLinear root)
  let vz := val (shallowZ s)
  let shift := shallowShift s atP
  let input := val (prependRow (shallowR s b) shift k)
  let chain := List.replicate k (val shift) ++ (List.replicate b vz ++ vs.map (val ∘ asLinear))
  let vertices := 0 :: forms.map val
  have hnd : vertices.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, list_nodup_map_on hForms hInj⟩
    intro hm
    obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
    exact hZero (hNonzero f hf he ▸ hf)
  have hvp : vp ≠ 0 := by
    intro he
    have hm : shallowP s ∈ forms := List.mem_append_left _ (by simp [s])
    exact hZero (hNonzero _ hm he ▸ hm)
  refine ⟨base, hvp, hnd, ?_⟩
  have hPairAdd : ∀ u v, val (addPair u v) = val u + val v := evaluate_pair_add base
  have hVadd (u v : Coeff) : val (asLinear (plus u v)) = val (asLinear u) + val (asLinear v) := by
    rw [as_linear_add_pair, hPairAdd]
  have hPreOut (target shift : LinearCoeff) (m : Nat) :
      output Int.add (val (prependRow target shift m)) (List.replicate m (val shift)) = val target := by
    have hm := map_chain_output addPair Int.add val hPairAdd (prependRow target shift m) (List.replicate m shift)
    rwa [List.map_replicate, prepend_chain_output] at hm
  have hPreRows (target shift : LinearCoeff) (m : Nat) :
      labels Int.add (val (prependRow target shift m)) (List.replicate m (val shift)) =
        (prependRows target shift m).map val := by
    have hm := map_chain_labels addPair Int.add val hPairAdd (prependRow target shift m) (List.replicate m shift)
    rwa [List.map_replicate, prepend_chain_labels] at hm
  have hVout := map_chain_output plus Int.add (val ∘ asLinear) hVadd start vs
  have hVrows := map_chain_labels plus Int.add (val ∘ asLinear) hVadd start vs
  simp only [Function.comp_apply] at hVout hVrows
  have hout : output Int.add input chain = vu := by
    dsimp only [chain, input]
    rw [chain_output_append, hPreOut, chain_output_append]
    rw [show val (shallowR s b) = val (prependRow (asLinear start) (shallowZ s) b) from rfl]
    rw [show vz = val (shallowZ s) from rfl, hPreOut, hVout]
  have hrows : labels Int.add input chain = (shallowLastRows s b k atP).map val ++
      ((shallowZRows s b).map val ++ (labels plus start vs).map (val ∘ asLinear)) := by
    dsimp only [chain, input]
    rw [chain_labels_append, hPreOut, hPreRows, chain_labels_append]
    rw [show val (shallowR s b) = val (prependRow (asLinear start) (shallowZ s) b) from rfl]
    rw [show vz = val (shallowZ s) from rfl, hPreOut, hPreRows, hVrows]
    simp only [prependRows, shallowLastRows, shallowZRows, shift, last_insertion_formula, z_insertion_formula]
  have hpU : vp + vu = 0 := by simp [vp, vu, val, evaluatePair, evaluate, shallowP, asLinear]; grind
  have hpT : vp + vt = vz := by simp [vp, vt, vz, val, evaluatePair, evaluate, shallowP, shallowZ, asLinear, root]; grind
  have huZ : vu + vz = vt := by simp [vu, vz, vt, val, evaluatePair, evaluate, shallowZ, asLinear, root]; grind
  change (input :: ([vp, vp + vu, vp + vt, vu + vz] ++ colours Int.add input chain)).Perm vertices
  rw [hpU, hpT, huZ]
  have hm := (List.perm_middle (a := input) (l₁ := [vp, 0, vz, vt])
    (l₂ := colours Int.add input chain)).symm
  refine hm.trans ?_
  have hc := chain_balance Int.add input chain
  rw [hout, hrows] at hc
  rw [hc, ← List.append_assoc]
  have perm := shallow_colour_reorder 0 vp vz vt vu
    ((shallowLastRows s b k atP).map val) ((shallowZRows s b).map val)
    ((labels plus start vs).map (val ∘ asLinear))
  simpa only [vertices, forms, shallowTwoForms, trace, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_assoc, Function.comp_def, vp, vz, vt, vu, s] using perm

/-- The shallow two-child case, including any number of matched pairs of leaf
edges at its opposite parents. The unpaired leaves all attach on one side,
selected by `atP`. -/
theorem shallow_two_nonleaf (first : Coeff) (rest : List Coeff) (b k pairs : Nat) (atP : Bool)
    (hv : EarlierParents [root] start (first :: rest)) :
    ∃ (base : Int) (starts : List Int), starts.length = pairs ∧
      let vs := first :: rest
      let s := output plus start vs
      let val := evaluatePair base
      let vp := val (shallowP s)
      let input := val (prependRow (shallowR s b) (shallowShift s atP) k)
      let vertices := (0 :: (shallowTwoForms vs b k atP).map val) ++ oppositeRows vp starts
      let edges := shallowTwoColours base vs b k atP ++ oppositeColours vp starts
      vertices.Nodup ∧ (input :: edges).Perm vertices := by
  obtain ⟨base, hp, hnd, hprem⟩ := shallow_two_before_pairs first rest b k atP hv
  let s := output plus start (first :: rest)
  let vp := evaluatePair base (shallowP s)
  let vertices := 0 :: (shallowTwoForms (first :: rest) b k atP).map (evaluatePair base)
  obtain ⟨starts, hlen, hnd'⟩ := append_fresh_opposite_pairs vp hp vertices hnd pairs
  exact ⟨base, starts, hlen, hnd', hprem.append (opposite_colours_perm vp starts)⟩

end Lax902677Proofs.ShallowBranches
