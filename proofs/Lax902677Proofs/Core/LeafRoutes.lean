import Lax902677Proofs.Core.AffineChoices
import Mathlib.Data.List.Perm.Basic

/-! ## Return Forms -/

section

/-! The four-step return and its three interior sites as integer affine forms. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

variable {Batch : Type*} [DecidableEq Batch]

inductive Interior where
  | first | middle | last
  deriving DecidableEq

instance : Fintype Interior where
  elems := {.first, .middle, .last}
  complete x := by cases x <;> simp

structure TwoDigitPath (digit : Batch → ℤ) where
  start : AffineForm Batch ℤ
  orientation : ℤ
  orientation_unit : orientation = 1 ∨ orientation = -1
  first : Batch
  second : Batch
  first_pos : 0 < digit first
  second_neg : digit second < 0
  start_even : ∀ x, start.coeff x % 2 = 0
  start_first_zero : start.coeff first = 0
  start_second_zero : start.coeff second = 0

namespace TwoDigitPath

variable {digit : Batch → ℤ} (p : TwoDigitPath digit)

omit [DecidableEq Batch] in
theorem first_ne_second : p.first ≠ p.second := by
  intro he
  have hp := p.first_pos
  have hn := p.second_neg
  rw [he] at hp
  omega

def finish : AffineForm Batch ℤ :=
  ⟨p.start.coeff, p.start.constant + p.orientation * (digit p.first + digit p.second)⟩

def site (position : Interior) : AffineForm Batch ℤ :=
  ⟨fun x => p.start.coeff x +
    (if position ≠ .last ∧ x = p.first then p.orientation else 0) +
    (if position ≠ .first ∧ x = p.second then p.orientation else 0),
  p.start.constant + if position = .last then p.orientation * digit p.first else 0⟩

theorem site_odd (position : Interior) (x : Batch) : (p.site position).coeff x % 2 = 1 ↔
    (position ≠ .last ∧ x = p.first) ∨ (position ≠ .first ∧ x = p.second) := by
  change (p.start.coeff x +
      (if position ≠ .last ∧ x = p.first then p.orientation else 0) +
      (if position ≠ .first ∧ x = p.second then p.orientation else 0)) % 2 = 1 ↔ _
  have hEven := p.start_even x
  by_cases hFirst : position ≠ .last ∧ x = p.first
  · have hSecond : ¬ (position ≠ .first ∧ x = p.second) :=
      fun h => p.first_ne_second (hFirst.2.symm.trans h.2)
    rw [if_pos hFirst, if_neg hSecond]
    apply iff_of_true _ (Or.inl hFirst)
    rcases p.orientation_unit with h | h <;> omega
  · by_cases hSecond : position ≠ .first ∧ x = p.second
    · rw [if_neg hFirst, if_pos hSecond]
      apply iff_of_true _ (Or.inr hSecond)
      rcases p.orientation_unit with h | h <;> omega
    · rw [if_neg hFirst, if_neg hSecond]
      simp [hEven, hFirst, hSecond]

theorem site_coeff_first (position : Interior) (h : position ≠ .last) :
    (p.site position).coeff p.first = p.orientation := by
  simp [site, h, p.start_first_zero, p.first_ne_second]

theorem site_coeff_second (position : Interior) (h : position ≠ .first) :
    (p.site position).coeff p.second = p.orientation := by
  simp [site, h, p.start_second_zero, p.first_ne_second.symm]

private theorem first_role {q : TwoDigitPath digit} {i j : Interior}
    (hEq : p.site i = q.site j) (hUses : i ≠ .last) : j ≠ .last ∧ p.first = q.first := by
  have h := (p.site_odd i p.first).mpr (Or.inl ⟨hUses, rfl⟩)
  rw [hEq] at h
  obtain hh | hh := (q.site_odd j p.first).mp h
  · exact hh
  · have hp := p.first_pos
    rw [hh.2] at hp
    have hq := q.second_neg
    omega

private theorem second_role {q : TwoDigitPath digit} {i j : Interior}
    (hEq : p.site i = q.site j) (hUses : i ≠ .first) : j ≠ .first ∧ p.second = q.second := by
  have h := (p.site_odd i p.second).mpr (Or.inr ⟨hUses, rfl⟩)
  rw [hEq] at h
  obtain hh | hh := (q.site_odd j p.second).mp h
  · have hp := p.second_neg
    rw [hh.2] at hp
    have hq := q.first_pos
    omega
  · exact hh

/-- Odd coefficients determine the position and orientation. Equality then
requires identical starts at the first two sites or identical ends at the last. -/
theorem site_equality {q : TwoDigitPath digit} {i j : Interior} (he : p.site i = q.site j) :
    i = j ∧ p.orientation = q.orientation ∧
      (i ≠ .last → p.start = q.start) ∧ (i = .last → p.finish = q.finish) := by
  have hFirst : i ≠ .last ↔ j ≠ .last := ⟨fun h => (p.first_role he h).1, fun h => (q.first_role he.symm h).1⟩
  have hSecond : i ≠ .first ↔ j ≠ .first :=
    ⟨fun h => (p.second_role he h).1, fun h => (q.second_role he.symm h).1⟩
  have hPos : i = j := by cases i <;> cases j <;> simp_all
  subst j
  have hA : ∀ h : i ≠ .last, p.first = q.first := fun h => (p.first_role he h).2
  have hB : ∀ h : i ≠ .first, p.second = q.second := fun h => (p.second_role he h).2
  have hSign : p.orientation = q.orientation := by
    by_cases hi : i = .last
    · have hn : i ≠ .first := by simp [hi]
      have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.second) he
      rw [p.site_coeff_second i hn, hB hn, q.site_coeff_second i hn] at hh
      exact hh
    · have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.first) he
      rw [p.site_coeff_first i hi, hA hi, q.site_coeff_first i hi] at hh
      exact hh
  have hCoeff : p.start.coeff = q.start.coeff := by
    funext x
    have hx := congrArg (fun f : AffineForm Batch ℤ => f.coeff x) he
    change (p.site i).coeff x = (q.site i).coeff x at hx
    cases i with
    | first => simp [site, hSign, hA (by decide)] at hx; exact hx
    | middle => simp [site, hSign, hA (by decide), hB (by decide)] at hx; exact hx
    | last => simp [site, hSign, hB (by decide)] at hx; exact hx
  refine ⟨rfl, hSign, fun hi => AffineForm.ext hCoeff ?_, fun hi => AffineForm.ext hCoeff ?_⟩
  · have hh := congrArg AffineForm.constant he
    simpa [site, hi] using hh
  · subst i
    have hh := congrArg AffineForm.constant he
    have hh' : p.start.constant + p.orientation * digit p.first =
        q.start.constant + q.orientation * digit q.first := by simpa [site] using hh
    have hb := hB (by decide)
    simp only [finish, mul_add, hSign, hb]
    rw [hSign] at hh'
    omega

/-- Distinct starts and distinct ends preclude all coincidence between
interior site forms of two-digit returns. -/
theorem site_forms_injective {Request : Type*} (paths : Request → TwoDigitPath digit)
    (hStart : Function.Injective (fun i => (paths i).start))
    (hFinish : Function.Injective (fun i => (paths i).finish)) :
    Function.Injective (fun i : Request × Interior => (paths i.1).site i.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ he
  obtain ⟨hij, _, h₁, h₂⟩ := (paths a).site_equality he
  apply Prod.ext _ hij
  by_cases hi : i = .last
  · exact hFinish (h₂ hi)
  · exact hStart (h₁ hi)

variable [Fintype Batch]

omit [DecidableEq Batch] in
theorem eval_finish (values : Batch → ℤ) :
    p.finish.eval values = p.start.eval values + p.orientation * (digit p.first + digit p.second) := by
  simp only [finish, AffineForm.eval]
  ring

theorem eval_site (values : Batch → ℤ) (i : Interior) :
    (p.site i).eval values = match i with
    | .first => p.start.eval values + p.orientation * values p.first
    | .middle => p.start.eval values + p.orientation * (values p.first + values p.second)
    | .last => p.finish.eval values + p.orientation * (values p.second - digit p.second) := by
  classical
  cases i <;> simp [site, ite_mul, add_mul, Finset.sum_add_distrib, AffineForm.eval, finish] <;> ring

/-- The algebra of the two-digit return as directed steps. -/
theorem return_steps (values : Batch → ℤ) :
    (p.site .first).eval values - p.start.eval values = p.orientation * values p.first ∧
    (p.site .middle).eval values - (p.site .first).eval values = p.orientation * values p.second ∧
    (p.site .last).eval values - (p.site .middle).eval values = p.orientation * (digit p.first - values p.first) ∧
    p.finish.eval values - (p.site .last).eval values = p.orientation * (digit p.second - values p.second) := by
  simp only [p.eval_site, p.eval_finish]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end TwoDigitPath

end Lax902677Proofs.Compact

end

/-! ## Return Arrows -/

section

/-! Each pair of opposite returns consumes one leaf at both parents of
each provider pair. Replacing a return adds the same three sites to rows
and colours, with the original endpoints in their directed roles. -/

namespace Lax902677Proofs.Compact

variable {Batch : Type*} [DecidableEq Batch] [Fintype Batch] {digit : Batch → ℤ}

namespace TwoDigitPath

def internalSites (p : TwoDigitPath digit) (values : Batch → ℤ) : List ℤ :=
  [(p.site .first).eval values, (p.site .middle).eval values, (p.site .last).eval values]

def returnArrows (p : TwoDigitPath digit) (values : Batch → ℤ) : List (ℤ × ℤ) :=
  [((p.site .first).eval values, p.start.eval values),
    ((p.site .middle).eval values, (p.site .first).eval values),
    ((p.site .last).eval values, (p.site .middle).eval values),
    (p.finish.eval values, (p.site .last).eval values)]

@[simp] theorem returnArrows_rows (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.returnArrows values).map Prod.fst = p.internalSites values ++ [p.finish.eval values] := rfl

@[simp] theorem returnArrows_cols (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.returnArrows values).map Prod.snd = p.start.eval values :: p.internalSites values := rfl

theorem returnArrows_shifts (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.returnArrows values).map (fun a => a.2 - a.1) =
      [-(p.orientation * values p.first), -(p.orientation * values p.second),
        p.orientation * (values p.first - digit p.first), p.orientation * (values p.second - digit p.second)] := by
  obtain ⟨ha, hb, hc, hd⟩ := p.return_steps values
  have hA : p.start.eval values - (p.site .first).eval values = -(p.orientation * values p.first) := by omega
  have hB : (p.site .first).eval values - (p.site .middle).eval values = -(p.orientation * values p.second) := by omega
  have hC : (p.site .middle).eval values - (p.site .last).eval values =
      p.orientation * (values p.first - digit p.first) := by rw [mul_sub] at hc ⊢; omega
  have hD : (p.site .last).eval values - p.finish.eval values =
      p.orientation * (values p.second - digit p.second) := by rw [mul_sub] at hd ⊢; omega
  simp [returnArrows, hA, hB, hC, hD]

private theorem perm_reorder_opposite (r u b c : ℤ) :
    [r, u, b, c, -r, -u, -b, -c].Perm [r, -r, b, -b, u, -u, c, -c] := by
  have h₁ : [u, b, c, -r, -u, -b, -c].Perm [-r, u, b, c, -u, -b, -c] := by
    exact List.perm_middle (a := -r) (l₁ := [u, b, c]) (l₂ := [-u, -b, -c])
  have h₂ : [u, b, c, -u, -b, -c].Perm [b, u, c, -u, -b, -c] := List.Perm.swap b u _
  have h₃ : [u, c, -u, -b, -c].Perm [-b, u, c, -u, -c] :=
    List.perm_middle (a := -b) (l₁ := [u, c, -u]) (l₂ := [-c])
  have h₄ : [c, -u, -c].Perm [-u, c, -c] := List.Perm.swap (-u) c _
  exact (h₁.trans (((h₂.trans (h₃.cons b)).trans ((h₄.cons u).cons (-b) |>.cons b)).cons (-r))).cons r

/-- Both orientations of the return require one leaf at each of the two
opposite parents for both digits, including the shifted provider pair. -/
theorem returnPair_shifts (p q : TwoDigitPath digit) (values : Batch → ℤ)
    (hFirst : p.first = q.first) (hSecond : p.second = q.second) (hOpposite : q.orientation = -p.orientation) :
    ((p.returnArrows values ++ q.returnArrows values).map (fun a => a.2 - a.1)).Perm
      [values p.first, -values p.first, values p.first - digit p.first, -(values p.first - digit p.first),
        values p.second, -values p.second, values p.second - digit p.second, -(values p.second - digit p.second)] := by
  rw [List.map_append, returnArrows_shifts, returnArrows_shifts, ← hFirst, ← hSecond, hOpposite]
  rcases p.orientation_unit with h | h
  · rw [h]
    simp only [one_mul, neg_one_mul, neg_neg, List.cons_append, List.nil_append]
    have permuted := perm_reorder_opposite (-values p.first) (-values p.second)
      (values p.first - digit p.first) (values p.second - digit p.second)
    simp only [neg_neg] at permuted
    refine permuted.trans ?_
    exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _ |>.cons _ |>.cons _ |>.cons _)
  · rw [h]
    simp only [one_mul, neg_one_mul, neg_neg, List.cons_append, List.nil_append]
    have permuted := perm_reorder_opposite (values p.first) (values p.second)
      (-(values p.first - digit p.first)) (-(values p.second - digit p.second))
    simp only [neg_neg] at permuted
    refine permuted.trans ?_
    exact ((List.Perm.swap _ _ _).cons _ |>.cons _).trans
      ((List.Perm.swap _ _ _).cons _ |>.cons _ |>.cons _ |>.cons _ |>.cons _ |>.cons _)

/-- The first two interior sites are within `18Q` of their start, and
the last is within `13Q` of its end. -/
theorem interior_near_endpoints (p : TwoDigitPath digit) (values : Batch → ℤ) {Q : ℤ}
    (hValues : ∀ b, values b ∈ Set.Icc (8 * Q) (9 * Q))
    (hDigit : -(4 * Q) ≤ digit p.second ∧ digit p.second ≤ -(3 * Q)) :
    |(p.site .first).eval values - p.start.eval values| ≤ 18 * Q ∧
    |(p.site .middle).eval values - p.start.eval values| ≤ 18 * Q ∧
    |(p.site .last).eval values - p.finish.eval values| ≤ 13 * Q := by
  have hU := hValues p.first
  have hV := hValues p.second
  simp only [Set.mem_Icc] at hU hV
  simp only [eval_site]
  rw [abs_le, abs_le, abs_le]
  rcases p.orientation_unit with h | h <;> rw [h] <;> simp only [one_mul, neg_one_mul] <;> omega

theorem interior_in_reservoir_interval (p : TwoDigitPath digit) (values : Batch → ℤ) {Q W : ℤ}
    (hQ : 0 < Q) (hValues : ∀ b, values b ∈ Set.Icc (8 * Q) (9 * Q))
    (hDigit : -(4 * Q) ≤ digit p.second ∧ digit p.second ≤ -(3 * Q))
    (hStart : p.start.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q))
    (hFinish : p.finish.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q)) :
    ∀ x ∈ p.internalSites values, x ∈ Set.Icc (W + 2 * Q) (45 * Q) := by
  obtain ⟨hA, hB, hC⟩ := p.interior_near_endpoints values hValues hDigit
  obtain ⟨hSL, hSU⟩ := hStart
  obtain ⟨hFL, hFU⟩ := hFinish
  intro x hx
  simp only [internalSites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h := abs_le.mp hA
    exact ⟨by omega, by omega⟩
  · have h := abs_le.mp hB
    exact ⟨by omega, by omega⟩
  · have h := abs_le.mp hC
    exact ⟨by omega, by omega⟩

end TwoDigitPath

end Lax902677Proofs.Compact

end

/-! ## Leaf Routes -/

section

/-! Directed leaf routes, keeping both endpoint roles and every intermediate site. -/

namespace Lax902677Proofs.Compact

structure LeafRoute where
  source : ℤ
  target : ℤ
  interior : List ℤ

namespace LeafRoute

def edges (source target : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => [(source, target)]
  | next :: rest => (source, next) :: edges next target rest

def arrows (p : LeafRoute) : List (ℤ × ℤ) := edges p.source p.target p.interior

@[simp] theorem arrows_rows (p : LeafRoute) : p.arrows.map Prod.fst = p.source :: p.interior := by
  obtain ⟨s, t, middle⟩ := p
  simp only [arrows]
  induction middle generalizing s with
  | nil => rfl
  | cons i is ih => simp [edges, ih]

@[simp] theorem arrows_cols (p : LeafRoute) : p.arrows.map Prod.snd = p.interior ++ [p.target] := by
  obtain ⟨s, t, middle⟩ := p
  simp only [arrows]
  induction middle generalizing s with
  | nil => rfl
  | cons i is ih => simp [edges, ih]

def join (p q : LeafRoute) : LeafRoute := ⟨p.source, q.target, p.interior ++ p.target :: q.interior⟩

theorem join_arrows (p q : LeafRoute) (h : p.target = q.source) :
    (p.join q).arrows = p.arrows ++ q.arrows := by
  obtain ⟨s, t, middle⟩ := p
  obtain ⟨u, v, tail⟩ := q
  change t = u at h
  subst u
  simp only [join, arrows]
  induction middle generalizing s with
  | nil => rfl
  | cons i is ih => simp [edges, ih]

def direct (s t : ℤ) : LeafRoute := ⟨s, t, []⟩

@[simp] theorem direct_arrows (s t : ℤ) : (direct s t).arrows = [(s, t)] := rfl

theorem row_inventory (routes : List LeafRoute) :
    (routes.flatMap arrows |>.map Prod.fst).Perm (routes.map source ++ routes.flatMap interior) := by
  induction routes with
  | nil => exact .nil
  | cons p routes ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, arrows_rows, List.cons_append]
    exact ((List.Perm.append_left p.interior ih).trans (List.perm_append_comm_assoc _ _ _)).cons p.source

theorem column_inventory (routes : List LeafRoute) :
    (routes.flatMap arrows |>.map Prod.snd).Perm (routes.map target ++ routes.flatMap interior) := by
  induction routes with
  | nil => exact .nil
  | cons p routes ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, arrows_cols, List.cons_append]
    refine (ih.append_left (p.interior ++ [p.target])).trans ?_
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      List.perm_append_comm_assoc p.interior (p.target :: routes.map target) (routes.flatMap interior)

/-- The complete return inventory fills each old open colour and row, and carries one ending
site of the auxiliary walk as the new missing colour. -/
theorem completion_inventory (routes : List LeafRoute) (shared sources targets : List ℤ) (least : ℤ)
    (hSources : (routes.map source).Perm (least :: targets))
    (hTargets : (routes.map target).Perm (0 :: sources))
    (hDistinct : (least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap interior)))).Nodup) :
    let oldRows := 0 :: shared ++ sources
    let oldCols := shared ++ targets
    let rows := routes.flatMap arrows |>.map Prod.fst
    let cols := routes.flatMap arrows |>.map Prod.snd
    (oldRows ++ rows).Nodup ∧ (oldCols ++ cols).Nodup ∧
      (oldRows ++ rows).Perm (least :: (oldCols ++ cols)) ∧ least ∉ oldCols ++ cols := by
  let all := least :: 0 :: (shared ++ (sources ++ (targets ++ routes.flatMap interior)))
  let rows := routes.flatMap arrows |>.map Prod.fst
  let cols := routes.flatMap arrows |>.map Prod.snd
  have hr : rows.Perm (least :: targets ++ routes.flatMap interior) :=
    (row_inventory routes).trans (hSources.append_right _)
  have hc : cols.Perm (0 :: sources ++ routes.flatMap interior) :=
    (column_inventory routes).trans (hTargets.append_right _)
  have pRows : ((0 :: shared ++ sources) ++ rows).Perm all := by
    refine (hr.append_left _).trans ?_
    simp only [all, List.cons_append, List.append_assoc]
    simpa only [List.append_assoc] using
      ((List.perm_middle (a := least) (l₁ := shared ++ sources) (l₂ := targets ++ routes.flatMap interior)).cons 0).trans
        (List.Perm.swap _ _ _)
  have pCols : (least :: ((shared ++ targets) ++ cols)).Perm all := by
    refine (hc.append_left _ |>.cons least).trans ?_
    simp only [all, List.append_assoc]
    apply List.Perm.cons
    have hMiddle := List.perm_middle (a := 0) (l₁ := shared ++ targets)
      (l₂ := sources ++ routes.flatMap interior)
    have hSwap := (List.perm_append_comm_assoc targets sources (routes.flatMap interior) |>.append_left shared).cons 0
    simp only [List.append_assoc] at hMiddle
    simpa only [List.append_assoc, List.cons_append] using hMiddle.trans hSwap
  have hr' := pRows.nodup_iff.mpr hDistinct
  have hc' := pCols.nodup_iff.mpr hDistinct
  exact ⟨hr', (List.nodup_cons.mp hc').2, pRows.trans pCols.symm, (List.nodup_cons.mp hc').1⟩

end LeafRoute

variable {Batch : Type*} [DecidableEq Batch] [Fintype Batch] {digit : Batch → ℤ}

def TwoDigitPath.leafRoute (p : TwoDigitPath digit) (values : Batch → ℤ) : LeafRoute :=
  ⟨p.finish.eval values, p.start.eval values, (p.internalSites values).reverse⟩

theorem TwoDigitPath.leafRoute_arrows (p : TwoDigitPath digit) (values : Batch → ℤ) :
    (p.leafRoute values).arrows = (p.returnArrows values).reverse := rfl

theorem TwoDigitPath.leafRoutePair_shifts (p q : TwoDigitPath digit) (values : Batch → ℤ)
    (hFirst : p.first = q.first) (hSecond : p.second = q.second) (hOpposite : q.orientation = -p.orientation) :
    (((p.leafRoute values).arrows ++ (q.leafRoute values).arrows).map (fun a => a.2 - a.1)).Perm
      [values p.first, -values p.first, values p.first - digit p.first, -(values p.first - digit p.first),
        values p.second, -values p.second, values p.second - digit p.second, -(values p.second - digit p.second)] := by
  rw [p.leafRoute_arrows, q.leafRoute_arrows]
  exact ((p.returnArrows values).reverse_perm.append (q.returnArrows values).reverse_perm |>.map _).trans
    (p.returnPair_shifts q values hFirst hSecond hOpposite)

end Lax902677Proofs.Compact

end
