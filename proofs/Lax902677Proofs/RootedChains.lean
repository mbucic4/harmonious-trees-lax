import Lean

/-!
The chain rule and the coefficient calculations for `lem:fixed-chain`.
-/

namespace Lax902677Proofs.RootedChains

/-- A chain assigns the current value, then adds the new vertex's parent label. -/
def labels {α : Type} (add : α → α → α) (input : α) : List α → List α
  | [] => []
  | shift :: rest => input :: labels add (add input shift) rest

def colours {α : Type} (add : α → α → α) (input : α) : List α → List α
  | [] => []
  | shift :: rest => add input shift :: colours add (add input shift) rest

def output {α : Type} (add : α → α → α) (input : α) : List α → α
  | [] => input
  | shift :: rest => output add (add input shift) rest

/-- The input precedes the incoming colours, which end with the terminal value. -/
theorem chain_balance {α : Type} (add : α → α → α) (input : α) (shifts : List α) :
    input :: colours add input shifts = labels add input shifts ++ [output add input shifts] := by
  induction shifts generalizing input with
  | nil => rfl
  | cons shift rest ih => simp only [labels, colours, output, List.cons_append, ih]

/-- The precise replacement of the first label by the output (including multiplicity). -/
theorem chain_colours_replace_input {α : Type} (add : α → α → α) (input shift : α)
    (rest : List α) :
    colours add input (shift :: rest) =
      (labels add input (shift :: rest)).tail ++ [output add input (shift :: rest)] := by
  exact List.cons.inj (chain_balance add input (shift :: rest)) |>.2

/-- A closed chain permutes its labels, without requiring any distinctness. -/
theorem closed_chain_colours_perm {α : Type} (add : α → α → α) (input : α)
    (shifts : List α) (h : output add input shifts = input) :
    (colours add input shifts).Perm (labels add input shifts) := by
  cases shifts with
  | nil => exact .nil
  | cons shift rest =>
    rw [chain_colours_replace_input, h]
    simpa only [labels, List.tail_cons] using
      (List.perm_append_singleton input (labels add (add input shift) rest))

abbrev Coeff := Nat × Nat

def plus (p q : Coeff) : Coeff := (p.1 + q.1, p.2 + q.2)

/-- The formal root label `R` in the independent basis `W,R`. -/
def root : Coeff := (0, 1)

/-- The formal first chain label `W` in the independent basis `W,R`. -/
def start : Coeff := (1, 0)

/-- Each step uses either the root or a label already assigned to an earlier vertex. -/
def EarlierParents (assigned : List Coeff) (input : Coeff) : List Coeff → Prop
  | [] => True
  | shift :: rest =>
    shift ∈ assigned ∧ EarlierParents (input :: assigned) (plus input shift) rest

def Grows (p q : Coeff) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q

theorem grows_trans {p q r : Coeff} (h₁ : Grows p q) (h₂ : Grows q r) : Grows p r := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2.1 h₂.2.1, ?_⟩
  intro heq
  apply h₁.2.2
  apply Prod.ext
  · exact Nat.le_antisymm h₁.1 (heq ▸ h₂.1)
  · exact Nat.le_antisymm h₁.2.1 (heq ▸ h₂.2.1)

theorem grows_add {p s : Coeff} (hs : s ≠ (0, 0)) : Grows p (plus p s) := by
  rcases p with ⟨i, j⟩
  rcases s with ⟨k, l⟩
  refine ⟨by simp [plus], by simp [plus], ?_⟩
  intro heq
  obtain ⟨hi, hj⟩ := Prod.mk.inj heq
  dsimp [plus] at hi hj
  exact hs (Prod.ext (by omega) (by omega))

theorem nonzero_add {p s : Coeff} (hp : p ≠ (0, 0)) : plus p s ≠ (0, 0) := by
  intro heq
  rcases p with ⟨i, j⟩
  rcases s with ⟨k, l⟩
  obtain ⟨hi, hj⟩ := Prod.mk.inj heq
  dsimp [plus] at hi hj
  exact hp (Prod.ext (by omega) (by omega))

def trace (input : Coeff) (shifts : List Coeff) : List Coeff :=
  labels plus input shifts ++ [output plus input shifts]

theorem trace_nil (p : Coeff) : trace p [] = [p] := rfl

theorem trace_cons (p s : Coeff) (rest : List Coeff) :
    trace p (s :: rest) = p :: trace (plus p s) rest := rfl

theorem trace_bounds (p : Coeff) (shifts : List Coeff) {q : Coeff}
    (hq : q ∈ trace p shifts) : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  induction shifts generalizing p with
  | nil =>
    rw [trace_nil, List.mem_singleton] at hq
    subst q
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons shift rest ih =>
    rw [trace_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have hb := ih (plus p shift) hq
      exact ⟨by dsimp [plus] at hb; omega, by dsimp [plus] at hb; omega⟩

/-- Distinctness includes the terminal value, which follows every chain label. -/
theorem trace_pairwise (assigned : List Coeff) (p : Coeff) (shifts : List Coeff)
    (hp : p ≠ (0, 0)) (ha : ∀ s ∈ assigned, s ≠ (0, 0))
    (hv : EarlierParents assigned p shifts) : (trace p shifts).Pairwise Grows := by
  induction shifts generalizing assigned p with
  | nil => simp [trace_nil]
  | cons shift rest ih =>
    rcases hv with ⟨hm, hv⟩
    have hstep := grows_add (p := p) (ha shift hm)
    rw [trace_cons, List.pairwise_cons]
    refine ⟨?_, ih (p :: assigned) (plus p shift) (nonzero_add hp) ?_ hv⟩
    · intro q hq
      have hb := trace_bounds _ _ hq
      refine ⟨Nat.le_trans hstep.1 hb.1, Nat.le_trans hstep.2.1 hb.2, ?_⟩
      intro heq
      subst q
      exact hstep.2.2 (Prod.ext (Nat.le_antisymm hstep.1 hb.1)
        (Nat.le_antisymm hstep.2.1 hb.2))
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hp
      · exact ha _ hs

theorem chain_coefficients_le_output (p : Coeff) (shifts : List Coeff) {q : Coeff}
    (hq : q ∈ labels plus p shifts) :
    q.1 ≤ (output plus p shifts).1 ∧ q.2 ≤ (output plus p shifts).2 := by
  induction shifts generalizing p with
  | nil => simp [labels] at hq
  | cons shift rest ih =>
    rw [labels, List.mem_cons] at hq
    rcases hq with heq | hq
    · subst q
      exact trace_bounds p (shift :: rest) (by simp [trace])
    · exact ih _ hq

theorem fixed_first_shift {s : Coeff} {rest : List Coeff}
    (h : EarlierParents [root] start (s :: rest)) : s = root :=
  List.mem_singleton.mp h.1

/-- Integer numerators of the new `W,Z` coefficients, with common denominator `B`.
For terminal coefficients `(A,B)`, solving `A W + B R = Z` replaces `(i,j)` by
`((B*i - A*j)/B, j/B)`. -/
def solved (terminal label : Coeff) : Int × Int :=
  ((terminal.2 : Int) * label.1 - (terminal.1 : Int) * label.2, label.2)

theorem solved_injective {terminal : Coeff} (hb : 0 < terminal.2)
    {p q : Coeff} (heq : solved terminal p = solved terminal q) : p = q := by
  rcases terminal with ⟨a, b⟩
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  obtain ⟨hw, hz⟩ := Prod.mk.inj heq
  dsimp [solved] at hw hz hb
  have h : j = l := by omega
  subst l
  have hm : (b : Int) * ((i : Int) - k) = 0 := by grind
  have hz' : (i : Int) - k = 0 := (Int.mul_eq_zero.mp hm).resolve_left (by omega)
  exact Prod.ext (by omega) rfl

/-- The formal root substitution really gives `A W + B R = Z`: the
terminal numerator pair is `(0,B)`, with common denominator `B`. -/
theorem solves_terminal (t : Coeff) : solved t t = (0, (t.2 : Int)) := by
  simp [solved, Int.mul_comm]

theorem fixed_chain_data {s : Coeff} {rest : List Coeff}
    (h : EarlierParents [root] start (s :: rest)) :
    let terminal := output plus start (s :: rest)
    0 < terminal.1 ∧ 0 < terminal.2 ∧
      (root :: trace start (s :: rest)).Nodup ∧
      ∀ p ∈ root :: labels plus start (s :: rest),
        p ≠ (0, 0) ∧ p ≠ terminal ∧ p.2 ≤ terminal.2 ∧ (p.2 = 0 → p.1 = 1) := by
  have hstart : start ≠ (0, 0) := by decide
  have hroot : root ≠ (0, 0) := by decide
  have hg := trace_pairwise [root] start (s :: rest) hstart (by simpa using hroot) h
  have hs := fixed_first_shift h
  subst s
  let t := output plus start (root :: rest)
  have ht : t ∈ trace (plus start root) rest := by simp [t, trace, output]
  have hbound := trace_bounds _ _ ht
  have ht₁ : 0 < t.1 := hbound.1
  have ht₂ : 0 < t.2 := hbound.2
  have hn : (root :: trace start (root :: rest)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, hg.imp (fun g => g.2.2)⟩
    intro hm
    have hb := (trace_bounds _ _ hm).1
    simp [start, root] at hb
  refine ⟨ht₁, ht₂, hn, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · refine ⟨hroot, ?_, ht₂, by simp [root]⟩
    intro heq
    change root = t at heq
    simp [← heq, root] at ht₁
  · have hpTrace : p ∈ trace start (root :: rest) := List.mem_append_left _ hp
    have hb := trace_bounds _ _ hpTrace
    refine ⟨?_, ?_, (chain_coefficients_le_output _ _ hp).2, ?_⟩
    · intro heq
      simp [heq, start] at hb
    · intro heq
      have hnt : (trace start (root :: rest)).Nodup := (List.nodup_cons.mp hn).2
      rw [trace, List.nodup_append] at hnt
      exact (hnt.2.2 p hp _ (by simp)) heq
    · intro hzero
      rw [trace_cons, List.mem_cons] at hpTrace
      rcases hpTrace with heq | hrest
      · simp [heq, start]
      · have hh := (trace_bounds _ _ hrest).2
        simp [plus, start, root, hzero] at hh

/-- The endpoint inequalities in (16.1), expressed over the positive common
denominator, and distinctness and nonvanishing after substitution. -/
theorem fixed_chain_endpoints {s : Coeff} {rest : List Coeff}
    (h : EarlierParents [root] start (s :: rest)) :
    let terminal := output plus start (s :: rest)
    let rows := root :: labels plus start (s :: rest)
    0 < terminal.2 ∧ (rows.map (solved terminal)).Nodup ∧
      ∀ p ∈ rows,
        solved terminal p ≠ (0, 0) ∧
        0 ≤ (solved terminal p).2 ∧ (solved terminal p).2 ≤ (terminal.2 : Int) ∧
        ((solved terminal p).2 = 0 → (solved terminal p).1 = (terminal.2 : Int)) ∧
        ((solved terminal p).1 = 0 →
          0 < (solved terminal p).2 ∧ (solved terminal p).2 < (terminal.2 : Int)) := by
  rcases fixed_chain_data h with ⟨_, hB, hnodup, hdata⟩
  dsimp only
  let t := output plus start (s :: rest)
  have hrows : (root :: labels plus start (s :: rest)).Nodup := by
    have h' : ((root :: labels plus start (s :: rest)) ++ [t]).Nodup := hnodup
    rw [List.nodup_append] at h'
    exact h'.1
  refine ⟨hB, ?_, ?_⟩
  · exact hrows.map _ (fun _ _ hne heq => hne (solved_injective hB heq))
  · intro p hp
    obtain ⟨hzero, hterminal, hle, hinput⟩ := hdata p hp
    refine ⟨?_, by simp [solved], by simpa [solved] using hle, ?_, ?_⟩
    · intro heq
      apply hzero
      exact solved_injective hB (heq.trans (by simp [solved]))
    · intro hz
      have hz' : p.2 = 0 := by simpa [solved] using hz
      simp [solved, hinput hz', hz']
    · intro ha
      have hp0 : p.2 ≠ 0 := by
        intro hz
        have ht : (t.2 : Int) = 0 := by simpa [t, solved, hz, hinput hz] using ha
        change 0 < t.2 at hB
        omega
      have hpB : p.2 ≠ t.2 := by
        intro heq
        apply hterminal
        apply solved_injective hB
        exact Prod.ext (by simpa [solves_terminal] using ha)
          (by change (p.2 : Int) = (t.2 : Int); omega)
      change p.2 ≤ t.2 at hle
      change 0 < (p.2 : Int) ∧ (p.2 : Int) < (t.2 : Int)
      exact ⟨by omega, by omega⟩

/-! The fixed-path order in the second part of the lemma. -/

/-- A forest processed from `W` has a positive input coefficient. -/
theorem forest_output_positive_input (shifts : List Coeff) :
    0 < (output plus start shifts).1 := by
  have h := (trace_bounds start shifts (q := output plus start shifts)
    (by simp [trace])).1
  exact h

/-- When every side subtree is a leaf, each increment is the same root form
and the input coefficient stays one. -/
theorem leaf_forest_input_coefficient (p : Coeff) (n : Nat) :
    (output plus p (List.replicate n root)).1 = p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, output, plus, root] using ih (plus p root)

abbrev LinearCoeff := Int × Int

def combine (a b : Int) (q v : LinearCoeff) : LinearCoeff :=
  (a * q.1 + b * v.1, a * q.2 + b * v.2)

def det (q v : LinearCoeff) : Int := q.1 * v.2 - q.2 * v.1

theorem det_process_sides (q v : LinearCoeff) (a b : Int) :
    det q (combine b a q v) = a * det q v := by
  unfold det combine
  grind

theorem det_advance (q v : LinearCoeff) :
    det v (combine 1 1 v q) = -det q v := by
  unfold det combine
  grind

/-- Traversing the distinguished path alternates processing side forests with
advancing to the next path vertex. Coefficient `a` is positive by the forest
bound and is one when the forest consists of leaves. -/
inductive PathOperation
  | processSides (a b : Nat)
  | advance

def PathOperation.factor : PathOperation → Int
  | .processSides a _ => a
  | .advance => -1

def PathOperation.apply (pair : LinearCoeff × LinearCoeff) :
    PathOperation → LinearCoeff × LinearCoeff
  | .processSides a b => (pair.1, combine b a pair.1 pair.2)
  | .advance => (pair.2, combine 1 1 pair.2 pair.1)

def pathEnd (pair : LinearCoeff × LinearCoeff) :
    List PathOperation → LinearCoeff × LinearCoeff
  | [] => pair
  | step :: rest => pathEnd (step.apply pair) rest

def pathFactor : List PathOperation → Int
  | [] => 1
  | step :: rest => pathFactor rest * step.factor

theorem path_end_determinant (pair : LinearCoeff × LinearCoeff) (ops : List PathOperation) :
    det (pathEnd pair ops).1 (pathEnd pair ops).2 = pathFactor ops * det pair.1 pair.2 := by
  induction ops generalizing pair with
  | nil => simp [pathEnd, pathFactor]
  | cons step rest ih =>
    rw [pathEnd, ih, pathFactor, Int.mul_assoc]
    cases step with
    | processSides a b => exact congrArg (pathFactor rest * ·) (det_process_sides _ _ _ _)
    | advance => simp [PathOperation.apply, PathOperation.factor, det_advance]

theorem path_factor_nonzero (ops : List PathOperation)
    (h : ∀ step ∈ ops, step.factor ≠ 0) : pathFactor ops ≠ 0 := by
  induction ops with
  | nil => decide
  | cons step rest ih =>
    intro hzero
    exact (Int.mul_eq_zero.mp hzero).elim
      (ih (by intro s hs; exact h s (List.mem_cons_of_mem _ hs))) (h step (by simp))

theorem path_factor_unit (ops : List PathOperation)
    (h : ∀ step ∈ ops, step.factor = 1 ∨ step.factor = -1) :
    pathFactor ops = 1 ∨ pathFactor ops = -1 := by
  induction ops with
  | nil => exact Or.inl rfl
  | cons step rest ih =>
    have hr := ih (by intro s hs; exact h s (List.mem_cons_of_mem _ hs))
    have hs := h step (by simp)
    rcases hr with hr | hr <;> rcases hs with hs | hs <;> simp [pathFactor, hr, hs]

theorem linear_coeff_independence {q v : LinearCoeff} (hdet : det q v ≠ 0)
    {a b : Int} (h : combine a b q v = (0, 0)) : a = 0 ∧ b = 0 := by
  unfold combine at h
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  have ha : a * det q v = 0 := by
    unfold det
    calc
      _ = (a * q.1 + b * v.1) * v.2 - (a * q.2 + b * v.2) * v.1 := by grind
      _ = 0 := by simp [hx, hy]
  have hb : b * det q v = 0 := by
    unfold det
    calc
      _ = q.1 * (a * q.2 + b * v.2) - q.2 * (a * q.1 + b * v.1) := by grind
      _ = 0 := by simp [hx, hy]
  exact ⟨(Int.mul_eq_zero.mp ha).resolve_right hdet, (Int.mul_eq_zero.mp hb).resolve_right hdet⟩

theorem linear_coeff_integer_basis {q v : LinearCoeff} (hdet : det q v = 1 ∨ det q v = -1)
    (target : LinearCoeff) : ∃ a b : Int, combine a b q v = target := by
  refine ⟨det q v * det target v, det q v * det q target, Prod.ext ?_ ?_⟩
  · change (det q v * det target v) * q.1 + (det q v * det q target) * v.1 = target.1
    calc
      _ = det q v * det q v * target.1 := by unfold det; grind
      _ = _ := by rcases hdet with hd | hd <;> simp [hd]
  · change (det q v * det target v) * q.2 + (det q v * det q target) * v.2 = target.2
    calc
      _ = det q v * det q v * target.2 := by unfold det; grind
      _ = _ := by rcases hdet with hd | hd <;> simp [hd]

def pathStart : LinearCoeff × LinearCoeff := ((0, 1), (1, 0))

/-- No nonzero relation between the distinguished label and the output after
clearing denominators in the relation. -/
theorem path_label_and_output_independent (ops : List PathOperation)
    (h : ∀ step ∈ ops, step.factor ≠ 0) {a b : Int}
    (hr : combine a b (pathEnd pathStart ops).1 (pathEnd pathStart ops).2 = (0, 0)) :
    a = 0 ∧ b = 0 := by
  apply linear_coeff_independence ?_ hr
  rw [path_end_determinant]
  have hf := path_factor_nonzero ops h
  simpa [pathStart, det] using hf

/-- If each off-path forest consists of leaves, the distinguished label and
the output span the integer coefficient lattice. -/
theorem path_label_and_output_integer_basis (ops : List PathOperation)
    (h : ∀ step ∈ ops, step.factor = 1 ∨ step.factor = -1) (target : LinearCoeff) :
    ∃ a b : Int, combine a b (pathEnd pathStart ops).1 (pathEnd pathStart ops).2 = target := by
  apply linear_coeff_integer_basis ?_ target
  rw [path_end_determinant]
  have hu := path_factor_unit ops h
  rcases hu with hu | hu <;> simp [pathStart, det, hu]

/-! Joining the chains in the branches at zero. -/

def branchForm {ι : Type} [DecidableEq ι] (i j : ι) (coeff : LinearCoeff) (atVar : ι) : Int :=
  if atVar = i then coeff.1 else if atVar = j then coeff.2 else 0

def EndpointShape (scale : Int) (coeff : LinearCoeff) : Prop :=
  (coeff.2 = 0 → coeff.1 = scale) ∧ (coeff.1 = 0 → 0 < coeff.2 ∧ coeff.2 < scale)

def scaleCoefficients (scale : Int) (coeff : LinearCoeff) : LinearCoeff :=
  (scale * coeff.1, scale * coeff.2)

theorem endpoint_shape_scale {scale factor : Int} {p : LinearCoeff} (hf : 0 < factor)
    (hp : EndpointShape scale p) :
    EndpointShape (factor * scale) (scaleCoefficients factor p) := by
  have hmul : ∀ x : Int, factor * x = 0 → x = 0 :=
    fun _ hz => (Int.mul_eq_zero.mp hz).resolve_left (by omega)
  constructor
  · intro h
    exact congrArg (factor * ·) (hp.1 (hmul _ h))
  · intro h
    have hb := hp.2 (hmul _ h)
    exact ⟨Int.mul_pos hf hb.1, Int.mul_lt_mul_of_pos_left hb.2 hf⟩

/-- Branches of a cyclic arrangement have different inputs and different
outputs. If they share at most one variable, the endpoint conditions exclude
equality even for forms which involve only the shared variable. -/
theorem crossing_branch_forms_ne {ι : Type} [DecidableEq ι]
    {i j k l : ι} {p q : LinearCoeff} {scale : Int}
    (hscale : 0 < scale) (hp : EndpointShape scale p) (hq : EndpointShape scale q)
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hjl : j ≠ l)
    (hn : ¬ (i = l ∧ j = k)) : branchForm i j p ≠ branchForm k l q := by
  intro heq
  have hi := congrFun heq i
  have hj := congrFun heq j
  have hk := congrFun heq k
  have hl := congrFun heq l
  by_cases hil : i = l
  · have hjk : j ≠ k := fun h => hn ⟨hil, h⟩
    subst l
    have hpβ : p.2 = 0 := by simpa [branchForm, hij.symm, hjk] using hj
    have hqα : q.1 = 0 := by simpa [branchForm, hik.symm, hjk.symm] using hk.symm
    have he : p.1 = q.2 := by simpa [branchForm, hik] using hi
    have h₁ := hp.1 hpβ
    have h₂ := (hq.2 hqα).2
    omega
  · by_cases hjk : j = k
    · subst k
      have hpα : p.1 = 0 := by simpa [branchForm, hij, hil] using hi
      have hli : l ≠ i := fun h => hil h.symm
      have hqβ : q.2 = 0 := by simpa [branchForm, hli, hjl.symm] using hl.symm
      have he : p.2 = q.1 := by simpa [branchForm, hij.symm] using hj
      have h₁ := (hp.2 hpα).2
      have h₂ := hq.1 hqβ
      omega
    · have hpα : p.1 = 0 := by simpa [branchForm, hik, hil] using hi
      have hpβ : p.2 = 0 := by simpa [branchForm, hij.symm, hjk, hjl] using hj
      have hb := hp.1 hpβ
      omega

/-- The comparison of two chains written with a common denominator. -/
theorem fixed_chains_branch_forms_ne {ι : Type} [DecidableEq ι]
    {i j k l : ι} {s₁ s₂ : Coeff} {r₁ r₂ : List Coeff} {p q : Coeff}
    (h₁ : EarlierParents [root] start (s₁ :: r₁))
    (h₂ : EarlierParents [root] start (s₂ :: r₂))
    (hp : p ∈ root :: labels plus start (s₁ :: r₁))
    (hq : q ∈ root :: labels plus start (s₂ :: r₂))
    (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hjl : j ≠ l)
    (hn : ¬ (i = l ∧ j = k)) :
    let t₁ := output plus start (s₁ :: r₁)
    let t₂ := output plus start (s₂ :: r₂)
    branchForm i j (scaleCoefficients t₂.2 (solved t₁ p)) ≠
      branchForm k l (scaleCoefficients t₁.2 (solved t₂ q)) := by
  dsimp only
  let t₁ := output plus start (s₁ :: r₁)
  let t₂ := output plus start (s₂ :: r₂)
  obtain ⟨hb₁, _, hf₁⟩ := fixed_chain_endpoints h₁
  obtain ⟨hb₂, _, hf₂⟩ := fixed_chain_endpoints h₂
  have hs₁ : 0 < (t₁.2 : Int) := Int.natCast_pos.mpr hb₁
  have hs₂ : 0 < (t₂.2 : Int) := Int.natCast_pos.mpr hb₂
  have he₁ : EndpointShape t₁.2 (solved t₁ p) := (hf₁ p hp).2.2.2
  have he₂ : EndpointShape t₂.2 (solved t₂ q) := (hf₂ q hq).2.2.2
  apply crossing_branch_forms_ne (Int.mul_pos hs₂ hs₁) (endpoint_shape_scale hs₂ he₁) _
    hij hkl hik hjl hn
  simpa only [Int.mul_comm (t₂.2 : Int)] using endpoint_shape_scale hs₁ he₂

/-- The flattening of any collection of nonempty chains has the same list of
inner values on both sides. The excess values are respectively the inputs and
the outputs. -/
theorem chains_balance {α : Type} (add : α → α → α) (inputs : List α)
    (shifts : List (List α)) (hlen : inputs.length = shifts.length)
    (hne : ∀ s ∈ shifts, s ≠ []) :
    let inner := (List.zipWith (fun input s => (labels add input s).tail) inputs shifts).flatten
    ((List.zipWith (labels add) inputs shifts).flatten).Perm (inputs ++ inner) ∧
    ((List.zipWith (colours add) inputs shifts).flatten).Perm
      (List.zipWith (output add) inputs shifts ++ inner) := by
  induction inputs generalizing shifts with
  | nil => cases shifts <;> simp_all
  | cons a inputs ih =>
    cases shifts with
    | nil => simp at hlen
    | cons s rest =>
      have hlen' : inputs.length = rest.length := by simpa using hlen
      have ⟨hrows, hcols⟩ := ih rest hlen' (fun t ht => hne t (by simp [ht]))
      cases s with
      | nil => exact False.elim (hne [] (by simp) rfl)
      | cons shift s =>
        dsimp only [List.zipWith_cons_cons, List.flatten_cons, labels, List.tail_cons, List.cons_append]
        constructor
        · apply List.Perm.cons
          exact (hrows.append_left _).trans (List.perm_append_comm_assoc ..)
        · have hfirst := chain_colours_replace_input add a shift s
          rw [hfirst, labels, List.tail_cons]
          have hm := (List.perm_append_singleton (output add a (shift :: s))
            (labels add (add a shift) s)).append hcols
          exact hm.trans (List.Perm.cons _ (List.perm_append_comm_assoc ..))

/-- Matching the outputs to a cyclic rotation of the inputs permutes all the
new labels. The root edge of each branch at zero already supplies its own label. -/
theorem cycle_of_chains_colours_perm {α : Type} (add : α → α → α) (input : α)
    (inputs : List α) (shifts : List (List α))
    (hlen : (input :: inputs).length = shifts.length)
    (hne : ∀ s ∈ shifts, s ≠ [])
    (hout : List.zipWith (output add) (input :: inputs) shifts = inputs ++ [input]) :
    ((List.zipWith (colours add) (input :: inputs) shifts).flatten).Perm
      ((List.zipWith (labels add) (input :: inputs) shifts).flatten) := by
  obtain ⟨hrows, hcols⟩ := chains_balance add (input :: inputs) shifts hlen hne
  rw [hout] at hcols
  exact hcols.trans (((List.perm_append_singleton input inputs).append_right _).trans hrows.symm)

def cyclicNext {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem cyclic_next_value {n : Nat} (i : Fin n) :
    (cyclicNext i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  by_cases h : i.val + 1 = n
  · simp [cyclicNext, h]
  · have hlt : i.val + 1 < n := by omega
    simp [cyclicNext, h, Nat.mod_eq_of_lt hlt]

theorem cyclic_next_ne {n : Nat} (hn : 3 ≤ n) (i : Fin n) : i ≠ cyclicNext i := by
  intro he
  have h := congrArg Fin.val he
  rw [cyclic_next_value] at h
  split at h <;> omega

theorem cyclic_next_injective {n : Nat} {i j : Fin n} (h : cyclicNext i = cyclicNext j) : i = j := by
  have h' := congrArg Fin.val h
  rw [cyclic_next_value, cyclic_next_value] at h'
  apply Fin.ext
  split at h' <;> split at h' <;> omega

theorem cyclic_next_no_two_cycle {n : Nat} (hn : 3 ≤ n) (i j : Fin n) :
    ¬ (i = cyclicNext j ∧ j = cyclicNext i) := by
  rintro ⟨hi, hj⟩
  have hi' := congrArg Fin.val hi
  have hj' := congrArg Fin.val hj
  rw [cyclic_next_value] at hi' hj'
  split at hi' <;> split at hj' <;> omega

/-- In a cycle of at least three branches each pair of branches satisfies
exactly the endpoint-incidence constraints used in the comparison. -/
theorem cyclic_branch_forms_ne {n : Nat} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j)
    {p q : LinearCoeff} {scale : Int} (hscale : 0 < scale)
    (hp : EndpointShape scale p) (hq : EndpointShape scale q) :
    branchForm i (cyclicNext i) p ≠ branchForm j (cyclicNext j) q :=
  crossing_branch_forms_ne hscale hp hq (cyclic_next_ne hn i) (cyclic_next_ne hn j) hij
    (fun h => hij (cyclic_next_injective h))
    (fun h => cyclic_next_no_two_cycle hn i j ⟨h.1, h.2.symm⟩)

/-! Specialization of finitely many integer forms after clearing denominators. -/

/-- Give the variables the successive powers of one integer. -/
def evaluate (base : Int) : List Int → Int
  | [] => 0
  | a :: rest => a + base * evaluate base rest

theorem evaluate_zero (base : Int) (n : Nat) : evaluate base (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, evaluate, ih]

theorem evaluate_add (base : Int) (p q : List Int) (hlen : p.length = q.length) :
    evaluate base (List.zipWith (· + ·) p q) = evaluate base p + evaluate base q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [evaluate]
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      simp only [List.zipWith_cons_cons, evaluate, ih q (by simpa using hlen)]
      grind

/-- If the base exceeds twice the coefficient bound, two equal-length
coefficient lists have equal evaluated values only when the lists agree. -/
theorem evaluate_injective_on_bounded {base bound : Int} (hbound : 0 ≤ bound)
    (hbase : 2 * bound < base) (p q : List Int) (hlen : p.length = q.length)
    (hp : ∀ a ∈ p, -bound ≤ a ∧ a ≤ bound) (hq : ∀ b ∈ q, -bound ≤ b ∧ b ≤ bound)
    (h : evaluate base p = evaluate base q) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      have hlen' : p.length = q.length := by simpa using hlen
      have hpos : 0 ≤ base := by omega
      have ha := hp a (by simp)
      have hb := hq b (by simp)
      dsimp only [evaluate] at h
      have hm : a - b = base * (evaluate base q - evaluate base p) := by grind
      have heval : evaluate base p = evaluate base q := by
        apply Classical.byContradiction
        intro hne
        rcases Int.lt_or_lt_of_ne hne with hlt | hgt
        · have hgap : 1 ≤ evaluate base q - evaluate base p := by omega
          have hprod := Int.mul_le_mul_of_nonneg_left hgap hpos
          rw [Int.mul_one] at hprod
          omega
        · have hgap : evaluate base q - evaluate base p ≤ -1 := by omega
          have hprod := Int.mul_le_mul_of_nonneg_left hgap hpos
          rw [Int.mul_neg_one] at hprod
          omega
      have hab : a = b := by rw [heval] at h; omega
      have hpq := ih q hlen'
        (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) heval
      rw [hab, hpq]

theorem finite_specialization (forms : List (List Int)) (n : Nat)
    (hlen : ∀ f ∈ forms, f.length = n) :
    ∃ base : Int, 0 < base ∧
      (∀ p ∈ forms, ∀ q ∈ forms, evaluate base p = evaluate base q → p = q) ∧
      (∀ p ∈ forms, evaluate base p = 0 → p = List.replicate n 0) := by
  have hasBound (xs : List Int) : ∃ bound : Int, 0 ≤ bound ∧
      ∀ x ∈ xs, -bound ≤ x ∧ x ≤ bound := by
    induction xs with
    | nil => exact ⟨0, by decide, by simp⟩
    | cons a xs ih =>
      obtain ⟨bound, hn, hb⟩ := ih
      refine ⟨max bound (max a (-a)), by omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have hbx := hb x hx
        omega
  obtain ⟨bound, hb, hcoeff⟩ := hasBound forms.flatten
  refine ⟨2 * bound + 1, by omega, ?_, ?_⟩
  · intro p hp q hq he
    exact evaluate_injective_on_bounded hb (by omega) p q ((hlen p hp).trans (hlen q hq).symm)
      (fun _ hx => hcoeff _ (List.mem_flatten_of_mem hp hx))
      (fun _ hx => hcoeff _ (List.mem_flatten_of_mem hq hx)) he
  · intro p hp he
    apply evaluate_injective_on_bounded (base := 2 * bound + 1) hb (by omega) p
      (List.replicate n 0) (by simp [hlen p hp])
      (fun _ hx => hcoeff _ (List.mem_flatten_of_mem hp hx))
    · intro x hx
      have : x = 0 := List.eq_of_mem_replicate hx
      omega
    · exact he.trans (evaluate_zero _ _).symm

/-! Implementing the same common scale in every branch. -/

def addForms {ι : Type} (u v : ι → Int) (i : ι) : Int := u i + v i

def variableForm {ι : Type} [DecidableEq ι] (scale : Int) (i atVar : ι) : Int :=
  if atVar = i then scale else 0

def scaledBranch {ι : Type} [DecidableEq ι] (i j : ι) (terminal : Coeff)
    (factor : Nat) (p : Coeff) : ι → Int :=
  branchForm i j (scaleCoefficients factor (solved terminal p))

theorem scaled_branch_add {ι : Type} [DecidableEq ι] (i j : ι) (t : Coeff)
    (factor : Nat) (p q : Coeff) : scaledBranch i j t factor (plus p q) =
      addForms (scaledBranch i j t factor p) (scaledBranch i j t factor q) := by
  funext atVar
  simp only [scaledBranch, addForms, branchForm]
  by_cases hi : atVar = i
  · simp [hi, scaleCoefficients, solved, plus]
    grind
  · by_cases hj : atVar = j <;> simp [hi, hj, scaleCoefficients, solved, plus] <;> grind

theorem scaled_branch_input {ι : Type} [DecidableEq ι] (i j : ι) (t : Coeff) (factor : Nat) :
    scaledBranch i j t factor start = variableForm ((factor * t.2 : Nat) : Int) i := by
  funext atVar
  simp [scaledBranch, branchForm, scaleCoefficients, solved, start, variableForm]

theorem scaled_branch_terminal {ι : Type} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (t : Coeff) (factor : Nat) :
    scaledBranch i j t factor t = variableForm ((factor * t.2 : Nat) : Int) j := by
  funext atVar
  by_cases h : atVar = i
  · subst atVar
    simp [scaledBranch, branchForm, scaleCoefficients, solves_terminal, variableForm, hij]
  · simp [scaledBranch, branchForm, scaleCoefficients, solves_terminal, variableForm, h]

theorem map_chain_output {α β : Type} (add₁ : α → α → α) (add₂ : β → β → β)
    (f : α → β) (hf : ∀ p q, f (add₁ p q) = add₂ (f p) (f q))
    (p : α) (shifts : List α) :
    output add₂ (f p) (shifts.map f) = f (output add₁ p shifts) := by
  induction shifts generalizing p with
  | nil => rfl
  | cons shift rest ih => simp only [List.map_cons, output, ← hf, ih]

theorem map_chain_labels {α β : Type} (add₁ : α → α → α) (add₂ : β → β → β)
    (f : α → β) (hf : ∀ p q, f (add₁ p q) = add₂ (f p) (f q))
    (p : α) (shifts : List α) :
    labels add₂ (f p) (shifts.map f) = (labels add₁ p shifts).map f := by
  induction shifts generalizing p with
  | nil => rfl
  | cons shift rest ih => simp only [List.map_cons, labels, ← hf, ih]

theorem map_chain_colours {α β : Type} (add₁ : α → α → α) (add₂ : β → β → β)
    (f : α → β) (hf : ∀ p q, f (add₁ p q) = add₂ (f p) (f q))
    (p : α) (shifts : List α) :
    colours add₂ (f p) (shifts.map f) = (colours add₁ p shifts).map f := by
  induction shifts generalizing p with
  | nil => rfl
  | cons shift rest ih => simp only [List.map_cons, colours, ← hf, ih]

theorem common_positive_scale (xs : List Nat) (h : ∀ x ∈ xs, 0 < x) :
    ∃ scale : Nat, 0 < scale ∧ ∀ x ∈ xs, ∃ factor : Nat, 0 < factor ∧ factor * x = scale := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨scale, hscale, factors⟩ := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    refine ⟨scale * a, Nat.mul_pos hscale ha, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨scale, hscale, rfl⟩
    · obtain ⟨factor, hf, he⟩ := factors x hx
      exact ⟨factor * a, Nat.mul_pos hf ha, by rw [Nat.mul_right_comm, he]⟩

/-- A cyclic family admits a common-scale coefficient labelling which starts each
chain at its own variable and ends at the next one. Labels in different
branches are distinct as coefficient functions. -/
theorem cyclic_scaled_branch_chains {n : Nat} (hn : 3 ≤ n) (first : Fin n → Coeff)
    (rest : Fin n → List Coeff) (h : ∀ i, EarlierParents [root] start (first i :: rest i)) :
    let shifts := fun i => first i :: rest i
    let terminal := fun i => output plus start (shifts i)
    ∃ (scale : Nat) (factor : Fin n → Nat), 0 < scale ∧
      (∀ i, 0 < factor i ∧ factor i * (terminal i).2 = scale) ∧
      (∀ i, output addForms (variableForm (scale : Int) i)
          ((shifts i).map (scaledBranch i (cyclicNext i) (terminal i) (factor i))) =
        variableForm (scale : Int) (cyclicNext i)) ∧
      ∀ ⦃i j⦄, i ≠ j → ∀ p ∈ root :: labels plus start (shifts i),
        ∀ q ∈ root :: labels plus start (shifts j),
          scaledBranch i (cyclicNext i) (terminal i) (factor i) p ≠
            scaledBranch j (cyclicNext j) (terminal j) (factor j) q := by
  dsimp only
  let shifts (i : Fin n) := first i :: rest i
  let terminal (i : Fin n) := output plus start (shifts i)
  have hb (i : Fin n) : 0 < (terminal i).2 := (fixed_chain_endpoints (h i)).1
  obtain ⟨scale, hscale, hs⟩ := common_positive_scale (List.ofFn fun i => (terminal i).2)
    (fun _ hm => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm; exact hb i)
  have hf (i : Fin n) : ∃ f : Nat, 0 < f ∧ f * (terminal i).2 = scale :=
    hs _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let factor (i : Fin n) := Classical.choose (hf i)
  have hfactor (i : Fin n) : 0 < factor i ∧ factor i * (terminal i).2 = scale :=
    Classical.choose_spec (hf i)
  refine ⟨scale, factor, hscale, hfactor, ?_, ?_⟩
  · intro i
    have hinput := scaled_branch_input i (cyclicNext i) (terminal i) (factor i)
    have hout := scaled_branch_terminal (cyclic_next_ne hn i) (terminal i) (factor i)
    rw [(hfactor i).2] at hinput hout
    rw [← hinput, map_chain_output plus addForms _ (scaled_branch_add _ _ _ _)]
    exact hout
  · intro i j hne p hp q hq
    have he (i : Fin n) (v : Coeff) (hv : v ∈ root :: labels plus start (shifts i)) :
        EndpointShape (Int.ofNat scale)
          (scaleCoefficients (factor i) (solved (terminal i) v)) := by
      have hshape : EndpointShape (Int.ofNat (terminal i).2) (solved (terminal i) v) :=
        ((fixed_chain_endpoints (h i)).2.2 v hv).2.2.2
      have hscaled := endpoint_shape_scale (Int.natCast_pos.mpr (hfactor i).1) hshape
      change EndpointShape (((factor i * (terminal i).2 : Nat) : Int)) _ at hscaled
      rw [(hfactor i).2] at hscaled
      exact hscaled
    exact cyclic_branch_forms_ne hn hne (Int.natCast_pos.mpr hscale) (he i p hp) (he j q hq)

theorem cyclic_outputs_are_rotation {n : Nat} {α : Type} (f : Fin (n + 1) → α) :
    List.ofFn (fun i => f (cyclicNext i)) =
      (List.ofFn fun i : Fin n => f i.succ) ++ [f 0] := by
  rw [List.ofFn_succ_last]
  have hsucc (i : Fin n) : cyclicNext i.castSucc = i.succ := by
    apply Fin.ext
    have hin : i.val ≠ n := Nat.ne_of_lt i.isLt
    simp [cyclic_next_value, hin]
  have hlast : cyclicNext (Fin.last n) = 0 := by
    apply Fin.ext
    simp [cyclic_next_value]
  simp [hsucc, hlast]

def evaluateForm {n : Nat} (base : Int) (f : Fin n → Int) : Int :=
  evaluate base (List.ofFn f)

theorem ofFn_addForms {n : Nat} (p q : Fin n → Int) :
    List.ofFn (addForms p q) = List.zipWith (· + ·) (List.ofFn p) (List.ofFn q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := p), List.ofFn_succ (f := q), List.zipWith_cons_cons]
    exact congrArg ((p 0 + q 0) :: ·) (ih (fun i => p i.succ) (fun i => q i.succ))

theorem evaluate_form_add {n : Nat} (base : Int) (p q : Fin n → Int) :
    evaluateForm base (addForms p q) = evaluateForm base p + evaluateForm base q := by
  simp only [evaluateForm, ofFn_addForms]
  exact evaluate_add base _ _ (by simp)

theorem evaluate_form_specialization {n : Nat} (forms : List (Fin n → Int)) :
    ∃ base : Int, 0 < base ∧
      (∀ p ∈ forms, ∀ q ∈ forms, evaluateForm base p = evaluateForm base q → p = q) ∧
      (∀ p ∈ forms, evaluateForm base p = 0 → p = fun _ => 0) := by
  have hinj {p q : Fin n → Int} (heq : List.ofFn p = List.ofFn q) : p = q := by
    funext i
    have h := congrArg (fun xs : List Int => xs[i.val]?) heq
    simpa [List.getElem?_ofFn, i.isLt] using h
  have hzeros : (List.ofFn (fun _ : Fin n => (0 : Int))) = List.replicate n 0 := by
    clear forms hinj
    induction n with
    | zero => rfl
    | succ n ih => simp [List.ofFn_succ, List.replicate_succ, ih]
  obtain ⟨base, hb, he, hz⟩ := finite_specialization (forms.map List.ofFn) n (by
    intro f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    simp)
  refine ⟨base, hb, ?_, ?_⟩
  · intro p hp q hq hv
    exact hinj (he _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) hv)
  · intro p hp hv
    apply hinj
    rw [hzeros]
    exact hz _ (List.mem_map_of_mem hp) hv

theorem scaled_branch_injective {ι : Type} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {t : Coeff} (hb : 0 < t.2) {factor : Nat} (hf : 0 < factor) {p q : Coeff}
    (h : scaledBranch i j t factor p = scaledBranch i j t factor q) : p = q := by
  have cancel {x y : Int} (he : (factor : Int) * x = (factor : Int) * y) : x = y := by
    have hm : (factor : Int) * (x - y) = 0 := by grind
    have hz := (Int.mul_eq_zero.mp hm).resolve_left (by omega)
    omega
  apply solved_injective hb
  apply Prod.ext
  · apply cancel
    simpa [scaledBranch, branchForm, scaleCoefficients] using congrFun h i
  · apply cancel
    simpa [scaledBranch, branchForm, scaleCoefficients, hij.symm] using congrFun h j

/-- The branch construction specialized to integers. Within each branch the
valid occurrence order makes the coefficient labels distinct, the specialization
preserves distinctness within and across branches, and the output of each chain
is the input of the next one. -/
theorem cyclic_integer_branch_chains {n : Nat} (hn : 3 ≤ n) (first : Fin n → Coeff)
    (rest : Fin n → List Coeff) (h : ∀ i, EarlierParents [root] start (first i :: rest i)) :
    let shifts := fun i => first i :: rest i
    let rows := fun i => root :: labels plus start (shifts i)
    ∃ lab : Fin n → Coeff → Int,
      (∀ i p q, lab i (plus p q) = lab i p + lab i q) ∧
      (∀ i, output Int.add (lab i start) ((shifts i).map (lab i)) = lab (cyclicNext i) start) ∧
      (∀ i p, p ∈ rows i → lab i p ≠ 0) ∧
      (∀ i p q, p ∈ rows i → q ∈ rows i → lab i p = lab i q → p = q) ∧
      ∀ ⦃i j⦄, i ≠ j → ∀ p ∈ rows i, ∀ q ∈ rows j, lab i p ≠ lab j q := by
  dsimp only
  let shifts (i : Fin n) := first i :: rest i
  let terminal (i : Fin n) := output plus start (shifts i)
  let rows (i : Fin n) := root :: labels plus start (shifts i)
  obtain ⟨scale, factor, _, hfactor, houtput, hdiff⟩ := cyclic_scaled_branch_chains hn first rest h
  let form (i : Fin n) := scaledBranch i (cyclicNext i) (terminal i) (factor i)
  let allForms := (List.ofFn fun i => (rows i).map (form i)).flatten
  obtain ⟨base, _, heval, hzero⟩ := evaluate_form_specialization allForms
  have hmem (i : Fin n) (p : Coeff) (hp : p ∈ rows i) : form i p ∈ allForms :=
    List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_map_of_mem hp⟩
  have hadd (i : Fin n) (p q : Coeff) : form i (plus p q) = addForms (form i p) (form i q) :=
    scaled_branch_add _ _ _ _ _ _
  let lab (i : Fin n) (p : Coeff) := evaluateForm base (form i p)
  have hinput (i : Fin n) : form i start = variableForm (scale : Int) i := by
    have hi := scaled_branch_input i (cyclicNext i) (terminal i) (factor i)
    rw [(hfactor i).2] at hi
    exact hi
  have hinj (i : Fin n) {p q : Coeff} (he : form i p = form i q) : p = q :=
    scaled_branch_injective (cyclic_next_ne hn i) (fixed_chain_endpoints (h i)).1 (hfactor i).1 he
  refine ⟨lab, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p q
    simp only [lab, hadd, evaluate_form_add]
  · intro i
    change output Int.add (evaluateForm base (form i start))
      ((shifts i).map (evaluateForm base ∘ form i)) =
        evaluateForm base (form (cyclicNext i) start)
    rw [← List.map_map, map_chain_output addForms Int.add _ (evaluate_form_add base), hinput, hinput]
    exact congrArg (evaluateForm base) (houtput i)
  · intro i p hp he
    have hform := hzero _ (hmem i p hp) he
    have hzeroForm : form i (0, 0) = fun _ => 0 := by
      funext atVar
      simp [form, scaledBranch, branchForm, scaleCoefficients, solved]
    have hcoeff := hinj i (hform.trans hzeroForm.symm)
    exact ((fixed_chain_data (h i)).2.2.2 p hp).1 hcoeff
  · intro i p q hp hq he
    exact hinj i (heval _ (hmem i p hp) _ (hmem i q hq) he)
  · intro i j hij p hp q hq he
    exact hdiff hij p hp q hq (heval _ (hmem i p hp) _ (hmem j q hq) he)

theorem zipWith_ofFn {α β γ : Type} {n : Nat} (combine : α → β → γ)
    (f : Fin n → α) (g : Fin n → β) :
    List.zipWith combine (List.ofFn f) (List.ofFn g) = List.ofFn fun i => combine (f i) (g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.zipWith_cons_cons]
    exact congrArg (combine (f 0) (g 0) :: ·) (ih (fun i => f i.succ) (fun i => g i.succ))

theorem flatten_ofFn_cons_perm {α : Type} {n : Nat} (heads : Fin n → α) (tails : Fin n → List α) :
    (List.ofFn fun i => heads i :: tails i).flatten.Perm (List.ofFn heads ++ (List.ofFn tails).flatten) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append]
    apply List.Perm.cons
    exact ((ih (fun i => heads i.succ) (fun i => tails i.succ)).append_left _).trans
      (List.perm_append_comm_assoc ..)

theorem flatten_ofFn_nodup {α : Type} {n : Nat} (blocks : Fin n → List α)
    (hblock : ∀ i, (blocks i).Nodup)
    (hdisjoint : ∀ ⦃i j⦄, i ≠ j → ∀ x ∈ blocks i, ∀ y ∈ blocks j, x ≠ y) :
    (List.ofFn blocks).flatten.Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.nodup_append]
    refine ⟨hblock 0, ih _ (fun i => hblock i.succ) ?_, ?_⟩
    · intro i j hne
      apply hdisjoint
      intro he
      apply hne
      apply Fin.ext
      have he' := congrArg Fin.val he
      simp_all
    · intro x hx y hy
      obtain ⟨xs, hs, hy⟩ := List.mem_flatten.mp hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
      exact hdisjoint (Fin.succ_ne_zero j).symm x hx y hy

/-- The three-or-more-branches construction at a vertex labelled zero, for
branches specified by their parent-before-child chain schedules. The first
colour in each branch is the root edge's colour, equal to that branch root's
label. All the other colours arise by adding the recorded parent labels. -/
theorem many_rooted_branches {n : Nat} (hn : 3 ≤ n + 1) (first : Fin (n + 1) → Coeff)
    (rest : Fin (n + 1) → List Coeff)
    (h : ∀ i, EarlierParents [root] start (first i :: rest i)) :
    let shifts := fun i => first i :: rest i
    ∃ lab : Fin (n + 1) → Coeff → Int,
      let vertexLabels := (List.ofFn fun i => (root :: labels plus start (shifts i)).map (lab i)).flatten
      let edgeColours := (List.ofFn fun i =>
        lab i root :: colours Int.add (lab i start) ((shifts i).map (lab i))).flatten
      (∀ i p q, lab i (plus p q) = lab i p + lab i q) ∧ vertexLabels.Nodup ∧
        (∀ x ∈ vertexLabels, x ≠ 0) ∧ edgeColours.Perm vertexLabels := by
  dsimp only
  let shifts (i : Fin (n + 1)) := first i :: rest i
  let rows (i : Fin (n + 1)) := root :: labels plus start (shifts i)
  obtain ⟨lab, hadd, hout, hzero, hinj, hdisjoint⟩ := cyclic_integer_branch_chains hn first rest h
  refine ⟨lab, hadd, ?_, ?_, ?_⟩
  · apply flatten_ofFn_nodup
    · intro i
      have hd := (fixed_chain_data (h i)).2.2.1
      have ht : ((rows i) ++ [output plus start (shifts i)]).Nodup := hd
      have hr := (List.nodup_append.mp ht).1
      have aux {xs : List Coeff} (hx : xs.Nodup) (hm : ∀ x ∈ xs, x ∈ rows i) :
          (xs.map (lab i)).Nodup := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          obtain ⟨hnx, hnx'⟩ := List.nodup_cons.mp hx
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnx' (fun y hy => hm y (List.mem_cons_of_mem _ hy))⟩
          intro hx'
          obtain ⟨y, hy, he⟩ := List.mem_map.mp hx'
          have he' := hinj i y x (hm y (List.mem_cons_of_mem _ hy)) (hm x (by simp)) he
          exact hnx (he' ▸ hy)
      exact aux hr (fun _ hx => hx)
    · intro i j hij x hx y hy he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      exact hdisjoint hij p hp q hq he
  · intro x hx
    obtain ⟨rs, hrs, hr⟩ := List.mem_flatten.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact hzero i p hp
  · let inputs (i : Fin (n + 1)) := lab i start
    let heads (i : Fin (n + 1)) := lab i root
    let usedShifts (i : Fin (n + 1)) := (shifts i).map (lab i)
    let rowTails (i : Fin (n + 1)) := labels Int.add (inputs i) (usedShifts i)
    let colourTails (i : Fin (n + 1)) := colours Int.add (inputs i) (usedShifts i)
    have hlab i : rowTails i = (labels plus start (shifts i)).map (lab i) :=
      map_chain_labels plus Int.add (lab i) (hadd i) start (shifts i)
    have hp : (List.ofFn colourTails).flatten.Perm (List.ofFn rowTails).flatten := by
      have hc := cycle_of_chains_colours_perm Int.add (inputs 0) (List.ofFn fun i : Fin n => inputs i.succ)
        (List.ofFn usedShifts) (by simp) (by
          intro ss hss
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hss
          simp [usedShifts, shifts]) (by
          rw [← List.ofFn_succ, zipWith_ofFn]
          simp only [usedShifts, inputs, shifts, hout]
          exact cyclic_outputs_are_rotation inputs)
      rw [← List.ofFn_succ, zipWith_ofFn, zipWith_ofFn] at hc
      exact hc
    have hrootC := flatten_ofFn_cons_perm heads colourTails
    have hrootL := flatten_ofFn_cons_perm heads rowTails
    simp only [heads] at hrootC
    simp only [hlab, heads, shifts] at hrootL
    exact hrootC.trans ((hp.append_left (List.ofFn heads)).trans hrootL.symm)

/-! Two branches, with a single downward spine in the first branch.
The branch root is included in each row list. Coefficients for the resulting
integer labels are written in the original basis of the first branch. -/

def asLinear (p : Coeff) : LinearCoeff := (p.1, p.2)

theorem asLinear_injective {p q : Coeff} (h : asLinear p = asLinear q) : p = q := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext (by omega) (by omega)

theorem asLinear_nonnegative (p : Coeff) : 0 ≤ (asLinear p).1 ∧ 0 ≤ (asLinear p).2 := by
  simp [asLinear]

theorem combine_injective_coefficients {p q : LinearCoeff} (hd : det p q ≠ 0)
    {a b c d : Int} (h : combine a b p q = combine c d p q) : a = c ∧ b = d := by
  unfold combine at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hz : combine (a - c) (b - d) p q = (0, 0) := by
    apply Prod.ext <;> dsimp [combine] <;> grind
  obtain ⟨ha, hb⟩ := linear_coeff_independence hd hz
  exact ⟨by omega, by omega⟩

theorem positive_scale_coefficients_injective {f : Int} (hf : 0 < f)
    {u v : LinearCoeff} (h : scaleCoefficients f u = scaleCoefficients f v) : u = v := by
  have cancel {a b : Int} (he : f * a = f * b) : a = b := by
    have hm : f * (a - b) = 0 := by grind
    have hz := (Int.mul_eq_zero.mp hm).resolve_left (by omega)
    omega
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext (cancel h₁) (cancel h₂)

/-- Write the second branch with input `T` and terminal `-P`, clearing its
terminal coefficient `f`. Its label for `(i,j)` is `(fi-ej)T-jP`. -/
def spineSecondForm (firstOutput spineLabel secondOutput row : Coeff) : LinearCoeff :=
  combine (solved secondOutput row).1 (-(solved secondOutput row).2)
    (asLinear firstOutput) (asLinear spineLabel)

def spineFirstForm (secondOutput row : Coeff) : LinearCoeff :=
  scaleCoefficients secondOutput.2 (asLinear row)

theorem spine_first_form_injective {s u v : Coeff} (hf : 0 < s.2)
    (h : spineFirstForm s u = spineFirstForm s v) : u = v :=
  asLinear_injective (positive_scale_coefficients_injective (Int.natCast_pos.mpr hf) h)

theorem spine_second_form_injective {t p s u v : Coeff} (hf : 0 < s.2)
    (hd : det (asLinear t) (asLinear p) ≠ 0)
    (h : spineSecondForm t p s u = spineSecondForm t p s v) : u = v := by
  obtain ⟨ha, hb⟩ := combine_injective_coefficients hd h
  exact solved_injective hf (Prod.ext ha (by omega))

theorem spine_second_form_input (t p s : Coeff) :
    spineSecondForm t p s start = spineFirstForm s t := by
  simp [spineSecondForm, spineFirstForm, solved, asLinear, combine, scaleCoefficients, start]

theorem spine_second_form_terminal (t p s : Coeff) :
    spineSecondForm t p s s = scaleCoefficients (-(s.2 : Int)) (asLinear p) := by
  simp [spineSecondForm, solves_terminal, combine, scaleCoefficients]

/-- The key separation of the two branches. For `0 < j < f`, the coefficient
of `P` is not a multiple of `f` in the integer basis `T,P`. For `j = f`,
the form is nonpositive and nonzero. For `j = 0`, the form is the label `fT`. -/
theorem spine_branches_separate {t p s u v : Coeff} (hf : 0 < s.2)
    (hd : det (asLinear t) (asLinear p) = 1 ∨ det (asLinear t) (asLinear p) = -1)
    (hu : u ≠ t) (hv₁ : v.1 ≤ s.1) (hv₂ : v.2 ≤ s.2)
    (hinput : v.2 = 0 → v.1 = 1) : spineSecondForm t p s v ≠ spineFirstForm s u := by
  have hn : det (asLinear t) (asLinear p) ≠ 0 := by rcases hd with h | h <;> omega
  intro heq
  by_cases hv0 : v.2 = 0
  · have hstart : v = start := Prod.ext (hinput hv0) hv0
    rw [hstart, spine_second_form_input] at heq
    exact hu (spine_first_form_injective hf heq.symm)
  · by_cases hvf : v.2 = s.2
    · let a : Int := (solved s v).1
      let b : Int := -(solved s v).2
      have ha : a ≤ 0 := by
        have hle := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hv₁)
          (show 0 ≤ (s.2 : Int) by omega)
        change (s.2 : Int) * v.1 - (s.1 : Int) * v.2 ≤ 0
        rw [hvf, Int.mul_comm (s.1 : Int)]
        omega
      have hb : b ≤ 0 := by simp [b, solved]
      have first_nonpositive : (spineSecondForm t p s v).1 ≤ 0 := by
        change a * (t.1 : Int) + b * (p.1 : Int) ≤ 0
        have h₁ := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ (t.1 : Int) by omega)
        have h₂ := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ (p.1 : Int) by omega)
        simp only [Int.zero_mul] at h₁ h₂
        omega
      have second_nonpositive : (spineSecondForm t p s v).2 ≤ 0 := by
        change a * (t.2 : Int) + b * (p.2 : Int) ≤ 0
        have h₁ := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ (t.2 : Int) by omega)
        have h₂ := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ (p.2 : Int) by omega)
        simp only [Int.zero_mul] at h₁ h₂
        omega
      have hnonneg₁ : 0 ≤ (spineFirstForm s u).1 :=
        Int.mul_nonneg (by omega) (by simp [asLinear])
      have hnonneg₂ : 0 ≤ (spineFirstForm s u).2 :=
        Int.mul_nonneg (by omega) (by simp [asLinear])
      have hz : spineSecondForm t p s v = spineSecondForm t p s (0, 0) := by
        have hzero : spineSecondForm t p s (0, 0) = (0, 0) := by
          simp [spineSecondForm, solved, combine]
        rw [hzero]
        exact Prod.ext (by rw [heq] at first_nonpositive ⊢; omega)
          (by rw [heq] at second_nonpositive ⊢; omega)
      have hv : v = (0, 0) := spine_second_form_injective hf hn hz
      exact hv0 (congrArg Prod.snd hv)
    · obtain ⟨c, d, hc⟩ := linear_coeff_integer_basis hd (asLinear u)
      have hfirst : spineFirstForm s u = combine (s.2 * c) (s.2 * d) (asLinear t) (asLinear p) := by
        simp only [spineFirstForm, ← hc, scaleCoefficients, combine]
        apply Prod.ext <;> dsimp <;> grind
      obtain ⟨_, hsecond⟩ := combine_injective_coefficients hn (heq.trans hfirst)
      have he : -(v.2 : Int) = s.2 * d := hsecond
      have hpos : 0 ≤ (s.2 : Int) := by omega
      by_cases hd0 : 0 ≤ d
      · have hm := Int.mul_nonneg hpos hd0
        omega
      · have hneg : d ≤ -1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hneg hpos
        rw [Int.mul_neg_one] at hm
        omega

theorem chain_output_append {α : Type} (add : α → α → α) (input : α) (xs ys : List α) :
    output add input (xs ++ ys) = output add (output add input xs) ys := by
  induction xs generalizing input with
  | nil => rfl
  | cons shift rest ih => exact ih (add input shift)

theorem chain_labels_append {α : Type} (add : α → α → α) (input : α) (xs ys : List α) :
    labels add input (xs ++ ys) = labels add input xs ++ labels add (output add input xs) ys := by
  induction xs generalizing input with
  | nil => rfl
  | cons shift rest ih => simp only [List.cons_append, labels, output, ih]

theorem chain_colours_append {α : Type} (add : α → α → α) (input : α) (xs ys : List α) :
    colours add input (xs ++ ys) = colours add input xs ++ colours add (output add input xs) ys := by
  induction xs generalizing input with
  | nil => rfl
  | cons shift rest ih => simp only [List.cons_append, colours, output, ih]

theorem earlier_parents_append (seen : List Coeff) (input : Coeff) (xs ys : List Coeff)
    (hx : EarlierParents seen input xs)
    (hy : EarlierParents ((labels plus input xs).reverse ++ seen) (output plus input xs) ys) :
    EarlierParents seen input (xs ++ ys) := by
  induction xs generalizing seen input with
  | nil => exact hy
  | cons shift rest ih =>
    refine ⟨hx.1, ih (input :: seen) (plus input shift) hx.2 ?_⟩
    simpa only [labels, output, List.reverse_cons, List.append_assoc, List.singleton_append] using hy

theorem earlier_parents_replicate (seen : List Coeff) (input parent : Coeff)
    (m : Nat) (h : parent ∈ seen) : EarlierParents seen input (List.replicate m parent) := by
  induction m generalizing seen input with
  | zero => trivial
  | succ m ih =>
    rw [List.replicate_succ]
    exact ⟨h, ih (input :: seen) (plus input parent) (List.mem_cons_of_mem _ h)⟩

def leafOutput (parent input : Coeff) (m : Nat) : Coeff :=
  (input.1 + m * parent.1, input.2 + m * parent.2)

theorem output_replicate (parent input : Coeff) (m : Nat) :
    output plus input (List.replicate m parent) = leafOutput parent input m := by
  induction m generalizing input with
  | zero => simp [output, leafOutput]
  | succ m ih =>
    simp only [List.replicate_succ, output, ih, leafOutput, plus]
    apply Prod.ext <;> dsimp <;> grind

theorem det_leaf_output (parent input : Coeff) (m : Nat) :
    det (asLinear parent) (asLinear (leafOutput parent input m)) = det (asLinear parent) (asLinear input) := by
  have h : asLinear (leafOutput parent input m) = combine m 1 (asLinear parent) (asLinear input) := by
    apply Prod.ext <;> simp [leafOutput, combine, asLinear, Int.add_comm]
  rw [h, det_process_sides, Int.one_mul]

/-- The earlier spine vertices are specified by their numbers of off-path
leaves. At each one, process those leaves and then advance. At the final
spine vertex process all but the leaf reserved for the zero colour. -/
def spineShifts (parent input : Coeff) (terminalLeaves : Nat) : List Nat → List Coeff
  | [] => List.replicate terminalLeaves parent
  | m :: rest =>
    let next := leafOutput parent input m
    (List.replicate m parent ++ [parent]) ++ spineShifts next (plus next parent) terminalLeaves rest

def spineParent (parent input : Coeff) : List Nat → Coeff
  | [] => parent
  | m :: rest =>
    let next := leafOutput parent input m
    spineParent next (plus next parent) rest

theorem spine_prefix_output (parent input : Coeff) (m : Nat) :
    output plus input (List.replicate m parent ++ [parent]) = plus (leafOutput parent input m) parent := by
  simp [chain_output_append, output_replicate, output]

theorem spine_next_mem_prefix (parent input : Coeff) (m : Nat) :
    leafOutput parent input m ∈ labels plus input (List.replicate m parent ++ [parent]) := by
  simp [chain_labels_append, output_replicate, labels]

theorem spine_shifts_valid (seen : List Coeff) (parent input : Coeff) (terminalLeaves : Nat)
    (earlierLeaves : List Nat) (hparent : parent ∈ seen) :
    EarlierParents seen input (spineShifts parent input terminalLeaves earlierLeaves) := by
  induction earlierLeaves generalizing seen parent input with
  | nil => exact earlier_parents_replicate seen input parent terminalLeaves hparent
  | cons m rest ih =>
    simp only [spineShifts]
    apply earlier_parents_append
    · have h : List.replicate m parent ++ [parent] = List.replicate (m + 1) parent := by
        simpa only [List.replicate_succ, List.replicate_zero] using
          (List.replicate_append_replicate (n := m) (m := 1) (a := parent))
      rw [h]
      exact earlier_parents_replicate seen input parent (m + 1) hparent
    · rw [spine_prefix_output]
      apply ih
      exact List.mem_append_left _ (List.mem_reverse.mpr (spine_next_mem_prefix parent input m))

theorem spine_parent_occurs (parent input : Coeff) (terminalLeaves : Nat) (earlierLeaves : List Nat) :
    spineParent parent input earlierLeaves ∈
      parent :: labels plus input (spineShifts parent input terminalLeaves earlierLeaves) := by
  induction earlierLeaves generalizing parent input with
  | nil => exact List.mem_cons_self
  | cons m rest ih =>
    dsimp only [spineShifts, spineParent]
    rw [chain_labels_append, spine_prefix_output]
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp (ih (leafOutput parent input m) (plus (leafOutput parent input m) parent))
      with he | hm
    · rw [he]
      exact List.mem_append_left _ (spine_next_mem_prefix parent input m)
    · exact List.mem_append_right _ hm

/-- The coefficient determinant of the final spine label and the output is
the initial determinant up to sign. This is where the spine hypothesis is used. -/
theorem spine_determinant (parent input : Coeff) (terminalLeaves : Nat) (earlierLeaves : List Nat) :
    let p := asLinear (spineParent parent input earlierLeaves)
    let t := asLinear (output plus input (spineShifts parent input terminalLeaves earlierLeaves))
    det p t = det (asLinear parent) (asLinear input) ∨
      det p t = -det (asLinear parent) (asLinear input) := by
  induction earlierLeaves generalizing parent input with
  | nil => exact Or.inl (by simp [spineParent, spineShifts, output_replicate, det_leaf_output])
  | cons m rest ih =>
    dsimp only [spineParent, spineShifts]
    rw [chain_output_append, spine_prefix_output]
    let next := leafOutput parent input m
    have hs : asLinear (plus next parent) = combine 1 1 (asLinear next) (asLinear parent) := by
      simp [asLinear, plus, combine]
    have hdet : det (asLinear next) (asLinear (plus next parent)) =
        -det (asLinear parent) (asLinear input) := by
      rw [hs, det_advance, det_leaf_output]
    rcases ih next (plus next parent) with h₁ | h₂
    · exact Or.inr (h₁.trans hdet)
    · exact Or.inl (by rw [h₂, hdet, Int.neg_neg])

theorem spine_terminal_basis (terminalLeaves : Nat) (earlierLeaves : List Nat) :
    let p := asLinear (spineParent root start earlierLeaves)
    let t := asLinear (output plus start (spineShifts root start terminalLeaves earlierLeaves))
    det t p = 1 ∨ det t p = -1 := by
  have hflip (p t : LinearCoeff) : det t p = -det p t := by unfold det; grind
  dsimp only
  rw [hflip]
  rcases spine_determinant root start terminalLeaves earlierLeaves with hd | hd <;>
    rw [hd] <;> simp [det, asLinear, root, start]

theorem rooted_trace_nodup (shifts : List Coeff) (h : EarlierParents [root] start shifts) :
    ((root :: labels plus start shifts) ++ [output plus start shifts]).Nodup := by
  have hstart : start ≠ (0, 0) := by decide
  have hroot : root ≠ (0, 0) := by decide
  have hg := trace_pairwise [root] start shifts hstart (by simpa using hroot) h
  change (root :: trace start shifts).Nodup
  apply List.nodup_cons.mpr
  refine ⟨?_, hg.imp (fun g => g.2.2)⟩
  intro hm
  have hb := (trace_bounds _ _ hm).1
  simp [start, root] at hb

theorem rooted_rows_nonzero (shifts : List Coeff) {p : Coeff}
    (hp : p ∈ root :: labels plus start shifts) : p ≠ (0, 0) := by
  rcases List.mem_cons.mp hp with rfl | hp
  · decide
  · have h := (trace_bounds _ _ (List.mem_append_left [_] hp : p ∈ trace start shifts)).1
    intro he
    simp [start, he] at h

theorem list_nodup_map_on {α β : Type} {xs : List α} {f : α → β} (hx : xs.Nodup)
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hx
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hrest (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact ha (hf b (List.mem_cons_of_mem _ hb) a (by simp) he ▸ hb)

def evaluatePair (base : Int) (v : LinearCoeff) : Int := evaluate base [v.1, v.2]

theorem evaluate_pair_specialization (forms : List LinearCoeff) : ∃ base : Int,
    (∀ p ∈ forms, ∀ q ∈ forms, evaluatePair base p = evaluatePair base q → p = q) ∧
    (∀ p ∈ forms, evaluatePair base p = 0 → p = (0, 0)) := by
  let coeffList (p : LinearCoeff) := [p.1, p.2]
  have hlen : ∀ f ∈ forms.map coeffList, f.length = 2 := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    rfl
  obtain ⟨base, _, he, hz⟩ := finite_specialization (forms.map coeffList) 2 hlen
  have hinj {p q : LinearCoeff} (h : coeffList p = coeffList q) : p = q := by
    obtain ⟨h₁, hrest⟩ := List.cons.inj h
    exact Prod.ext h₁ (List.cons.inj hrest).1
  refine ⟨base, ?_, ?_⟩
  · intro p hp q hq h
    exact hinj (he _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) h)
  · intro p hp h
    exact hinj (hz _ (List.mem_map_of_mem hp) h)

theorem evaluate_spine_first_add (base : Int) (s p q : Coeff) :
    evaluatePair base (spineFirstForm s (plus p q)) =
      evaluatePair base (spineFirstForm s p) + evaluatePair base (spineFirstForm s q) := by
  simp [evaluatePair, evaluate, spineFirstForm, scaleCoefficients, asLinear, plus]
  grind

theorem evaluate_spine_second_add (base : Int) (t p s u v : Coeff) :
    evaluatePair base (spineSecondForm t p s (plus u v)) =
      evaluatePair base (spineSecondForm t p s u) + evaluatePair base (spineSecondForm t p s v) := by
  simp [evaluatePair, evaluate, spineSecondForm, solved, combine, asLinear, plus]
  grind

/-- The two-branch spine construction, with the original root labelled zero.
The last shift comes from the reserved leaf's parent in the first branch.
Putting the chain input in front of the edge colours gives precisely the
vertex labels up to permutation, so it is the unique missing colour. -/
theorem two_rooted_branches_spine_data (terminalLeaves : Nat) (earlierLeaves : List Nat)
    (bFirst : Coeff) (bRest : List Coeff) (hb : EarlierParents [root] start (bFirst :: bRest)) :
    let aShifts := spineShifts root start terminalLeaves earlierLeaves
    let bShifts := bFirst :: bRest
    let p := spineParent root start earlierLeaves
    ∃ labA labB : Coeff → Int,
      let vertices := 0 :: ((root :: labels plus start aShifts).map labA ++
        (((root :: labels plus start bShifts) ++ [output plus start bShifts]).map labB))
      let chain := aShifts.map labA ++ (bShifts.map labB ++ [labA p])
      let edges := labA root :: labB root :: colours Int.add (labA start) chain
      (∀ u v, labA (plus u v) = labA u + labA v) ∧
      (∀ u v, labB (plus u v) = labB u + labB v) ∧
      labA (output plus start aShifts) = labB start ∧
      labB (output plus start bShifts) + labA p = 0 ∧
      vertices.Nodup ∧ (labA start :: edges).Perm vertices := by
  dsimp only
  let aShifts := spineShifts root start terminalLeaves earlierLeaves
  let bShifts := bFirst :: bRest
  let p := spineParent root start earlierLeaves
  let t := output plus start aShifts
  let s := output plus start bShifts
  let aRows := root :: labels plus start aShifts
  let bRows := (root :: labels plus start bShifts) ++ [s]
  let formA := spineFirstForm s
  let formB := spineSecondForm t p s
  let forms := aRows.map formA ++ bRows.map formB
  have ha : EarlierParents [root] start aShifts :=
    spine_shifts_valid [root] root start terminalLeaves earlierLeaves (by simp)
  have hf : 0 < s.2 := (fixed_chain_data hb).2.1
  have hbasis : det (asLinear t) (asLinear p) = 1 ∨ det (asLinear t) (asLinear p) = -1 :=
    spine_terminal_basis terminalLeaves earlierLeaves
  have hdet : det (asLinear t) (asLinear p) ≠ 0 := by rcases hbasis with h | h <;> omega
  obtain ⟨base, heval, hzero⟩ := evaluate_pair_specialization forms
  let labA := fun v => evaluatePair base (formA v)
  let labB := fun v => evaluatePair base (formB v)
  have hAadd (u v : Coeff) : labA (plus u v) = labA u + labA v := evaluate_spine_first_add base s u v
  have hBadd (u v : Coeff) : labB (plus u v) = labB u + labB v := evaluate_spine_second_add base t p s u v
  have hAform (u : Coeff) (hu : u ∈ aRows) : formA u ∈ forms :=
    List.mem_append_left _ (List.mem_map_of_mem hu)
  have hBform (v : Coeff) (hv : v ∈ bRows) : formB v ∈ forms :=
    List.mem_append_right _ (List.mem_map_of_mem hv)
  have hArows : aRows.Nodup ∧ ∀ u ∈ aRows, u ≠ t := by
    have htrace : (aRows ++ [t]).Nodup := rooted_trace_nodup _ ha
    obtain ⟨hr, _, hsep⟩ := List.nodup_append.mp htrace
    exact ⟨hr, fun u hu => hsep _ hu _ (by simp)⟩
  have hBrows : bRows.Nodup := rooted_trace_nodup _ hb
  have hBdata (v : Coeff) (hv : v ∈ bRows) :
      v ≠ (0, 0) ∧ v.1 ≤ s.1 ∧ v.2 ≤ s.2 ∧ (v.2 = 0 → v.1 = 1) := by
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨h₀, _, h₂, hi⟩ := (fixed_chain_data hb).2.2.2 v hv
      refine ⟨h₀, ?_, h₂, hi⟩
      rcases List.mem_cons.mp hv with rfl | hloc
      · exact Nat.zero_le _
      · exact (chain_coefficients_le_output _ _ hloc).1
    · rw [List.mem_singleton] at hv
      subst v
      exact ⟨by intro he; simp [he] at hf, Nat.le_refl _, Nat.le_refl _, by omega⟩
  have hdistinctA : (aRows.map labA).Nodup := list_nodup_map_on hArows.1 (by
    intro u hu v hv h
    exact spine_first_form_injective hf (heval _ (hAform _ hu) _ (hAform _ hv) h))
  have hdistinctB : (bRows.map labB).Nodup := list_nodup_map_on hBrows (by
    intro u hu v hv h
    exact spine_second_form_injective hf hdet (heval _ (hBform _ hu) _ (hBform _ hv) h))
  have hdistinct : (aRows.map labA ++ bRows.map labB).Nodup := by
    rw [List.nodup_append]
    refine ⟨hdistinctA, hdistinctB, ?_⟩
    intro x hx y hy he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, hv₁, hv₂, hinput⟩ := hBdata v hv
    exact spine_branches_separate hf hbasis (hArows.2 u hu) hv₁ hv₂ hinput
      (heval _ (hBform _ hv) _ (hAform _ hu) he.symm)
  have hnonzero : 0 ∉ aRows.map labA ++ bRows.map labB := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
      have hform : formA u = (0, 0) := hzero _ (hAform _ hu) he
      have hu₀ : u = (0, 0) := spine_first_form_injective hf (hform.trans (by
        simp [spineFirstForm, scaleCoefficients, asLinear]))
      exact rooted_rows_nonzero _ hu hu₀
    · obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
      have hform : formB v = (0, 0) := hzero _ (hBform _ hv) he
      have hv₀ : v = (0, 0) := spine_second_form_injective hf hdet (hform.trans (by
        simp [spineSecondForm, solved, combine]))
      exact (hBdata v hv).1 hv₀
  let chain := aShifts.map labA ++ (bShifts.map labB ++ [labA p])
  have hAout : output Int.add (labA start) (aShifts.map labA) = labA t :=
    map_chain_output plus Int.add labA hAadd start aShifts
  have hBinput : labB start = labA t := congrArg (evaluatePair base) (spine_second_form_input t p s)
  have hBout : output Int.add (labB start) (bShifts.map labB) = labB s :=
    map_chain_output plus Int.add labB hBadd start bShifts
  have hlast : labB s + labA p = 0 := by
    simp [labB, formB, spine_second_form_terminal, labA, formA, spineFirstForm,
      scaleCoefficients, asLinear, evaluatePair, evaluate]
    grind
  refine ⟨labA, labB, hAadd, hBadd, hBinput.symm, hlast,
    List.nodup_cons.mpr ⟨hnonzero, hdistinct⟩, ?_⟩
  have hout : output Int.add (labA start) chain = 0 := by
    dsimp only [chain]
    rw [chain_output_append, hAout, ← hBinput, chain_output_append, hBout]
    exact hlast
  have hArows' : labels Int.add (labA start) (aShifts.map labA) = (labels plus start aShifts).map labA :=
    map_chain_labels plus Int.add labA hAadd start aShifts
  have hBrows' : labels Int.add (labB start) (bShifts.map labB) = (labels plus start bShifts).map labB :=
    map_chain_labels plus Int.add labB hBadd start bShifts
  have hchainRows : labels Int.add (labA start) chain =
      (labels plus start aShifts).map labA ++ ((labels plus start bShifts).map labB ++ [labB s]) := by
    dsimp only [chain]
    rw [chain_labels_append, hAout, ← hBinput, chain_labels_append, hBout, hArows', hBrows']
    rfl
  have hmoveInput :
      (labA start :: labA root :: labB root :: colours Int.add (labA start) chain).Perm
        (labA root :: labB root :: labA start :: colours Int.add (labA start) chain) := by
    exact (List.perm_middle (l₁ := [labA root, labB root])).symm
  have hmoveRoot :
      (labA root :: labB root :: labels Int.add (labA start) chain).Perm (aRows.map labA ++ bRows.map labB) := by
    rw [hchainRows]
    simpa only [aRows, bRows, List.map_cons, List.map_append, List.cons_append, List.map_nil] using
      ((List.perm_middle (a := labB root) (l₁ := (labels plus start aShifts).map labA)
        (l₂ := (labels plus start bShifts).map labB ++ [labB s])).symm.cons (labA root))
  have hbalance := chain_balance Int.add (labA start) chain
  rw [hout] at hbalance
  change (labA start :: labA root :: labB root :: colours Int.add (labA start) chain).Perm
    (0 :: (aRows.map labA ++ bRows.map labB))
  refine hmoveInput.trans ?_
  rw [show labA root :: labB root :: labA start :: colours Int.add (labA start) chain =
    [labA root, labB root] ++ (labA start :: colours Int.add (labA start) chain) from rfl, hbalance, ← List.append_assoc]
  exact (hmoveRoot.append_right [0]).trans (List.perm_append_singleton 0 _)

theorem two_rooted_branches_spine (terminalLeaves : Nat) (earlierLeaves : List Nat)
    (bFirst : Coeff) (bRest : List Coeff) (hb : EarlierParents [root] start (bFirst :: bRest)) :
    let aShifts := spineShifts root start terminalLeaves earlierLeaves
    let bShifts := bFirst :: bRest
    let p := spineParent root start earlierLeaves
    ∃ labA labB : Coeff → Int,
      let vertices := 0 :: ((root :: labels plus start aShifts).map labA ++
        (((root :: labels plus start bShifts) ++ [output plus start bShifts]).map labB))
      let chain := aShifts.map labA ++ (bShifts.map labB ++ [labA p])
      let edges := labA root :: labB root :: colours Int.add (labA start) chain
      (∀ u v, labA (plus u v) = labA u + labA v) ∧
      (∀ u v, labB (plus u v) = labB u + labB v) ∧
      vertices.Nodup ∧ (labA start :: edges).Perm vertices := by
  obtain ⟨labA, labB, hA, hB, _, _, hRows, hPerm⟩ :=
    two_rooted_branches_spine_data terminalLeaves earlierLeaves bFirst bRest hb
  exact ⟨labA, labB, hA, hB, hRows, hPerm⟩

/-! The deepest-fork construction for two nontrivial branches. Coordinates in
the three-variable part are ordered `T,t,P`. -/

abbrev ForkForm := Int × Int × Int

def forkAdd (u v : ForkForm) : ForkForm := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

def forkScale (f : Int) (u : ForkForm) : ForkForm := (f * u.1, f * u.2.1, f * u.2.2)

def oldLift (u : Coeff) : ForkForm := (u.1, 0, u.2)

/-- Change from `T,t,P` to the independent original variables `w,t,r`. -/
def forkInOld (t p : Coeff) (u : ForkForm) : ForkForm :=
  (u.1 * t.1 + u.2.2 * p.1, u.2.1, u.1 * t.2 + u.2.2 * p.2)

theorem fork_in_old_injective {t p : Coeff} (hd : det (asLinear t) (asLinear p) ≠ 0)
    {u v : ForkForm} (h : forkInOld t p u = forkInOld t p v) : u = v := by
  obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj h
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
  have he : combine u.1 u.2.2 (asLinear t) (asLinear p) =
      combine v.1 v.2.2 (asLinear t) (asLinear p) := Prod.ext h₁ h₃
  obtain ⟨h₁', h₃'⟩ := combine_injective_coefficients hd he
  exact Prod.ext h₁' (Prod.ext h₂ h₃')

theorem fork_scale_injective {f : Int} (hf : 0 < f) {u v : ForkForm}
    (h : forkScale f u = forkScale f v) : u = v := by
  obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj h
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
  have h₁₃ := positive_scale_coefficients_injective hf
    (Prod.ext h₁ h₃ : scaleCoefficients f (u.1, u.2.2) = scaleCoefficients f (v.1, v.2.2))
  have h₂' := positive_scale_coefficients_injective hf
    (Prod.ext h₂ h₂ : scaleCoefficients f (u.2.1, u.2.1) = scaleCoefficients f (v.2.1, v.2.1))
  obtain ⟨h₁', h₃'⟩ := Prod.mk.inj h₁₃
  exact Prod.ext h₁' (Prod.ext (Prod.mk.inj h₂').1 h₃')

theorem fork_in_old_scale (t p : Coeff) (a : Int) (u : ForkForm) :
    forkInOld t p (forkScale a u) = forkScale a (forkInOld t p u) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [forkInOld, forkScale] <;> grind

def forkU : ForkForm := (0, 0, -1)
def forkZ : ForkForm := (0, 1, 0)
def forkV : ForkForm := (0, 1, -1)

def forkFirst (u : Coeff) : ForkForm := (u.1, u.2, 0)

def forkSecond (x u : Coeff) : ForkForm :=
  ((x.1 : Int) * u.1, (x.2 : Int) * u.1 + u.2, -(u.2 : Int))

def forkLeaf (x z : Coeff) (j : Nat) : ForkForm :=
  ((x.1 : Int) * z.1, (x.2 : Int) * z.1 + z.2, -(z.2 : Int) - j)

/-- Clearing the final positive denominator `f`, the C-branch form for `(i,j)`
is `(fi-ej) W - jP`. -/
def forkFinal (w : ForkForm) (terminal row : Coeff) : ForkForm :=
  let a := (solved terminal row).1
  (a * w.1, a * w.2.1, a * w.2.2 - (row.2 : Int))

theorem fork_final_input (w : ForkForm) (terminal : Coeff) :
    forkFinal w terminal start = forkScale terminal.2 w := by simp [forkFinal, solved, start, forkScale]

theorem fork_final_terminal (w : ForkForm) (terminal : Coeff) :
    forkFinal w terminal terminal = forkScale terminal.2 forkU := by
  simp [forkFinal, solves_terminal, forkScale, forkU]

theorem fork_final_injective {w : ForkForm} {terminal u v : Coeff}
    (hw : 0 < w.2.1) (hf : 0 < terminal.2) (he : forkFinal w terminal u = forkFinal w terminal v) : u = v := by
  obtain ⟨_, hrest⟩ := Prod.mk.inj he
  obtain ⟨ht, hp⟩ := Prod.mk.inj hrest
  have ha : (solved terminal u).1 = (solved terminal v).1 := by
    have h : ((solved terminal u).1 - (solved terminal v).1) * w.2.1 = 0 := by grind
    have h' := (Int.mul_eq_zero.mp h).resolve_right (by omega)
    omega
  have hj : (u.2 : Int) = (v.2 : Int) := by rw [ha] at hp; omega
  exact solved_injective hf (Prod.ext ha hj)

theorem fork_first_ne_final {x z terminal u v : Coeff} {k : Nat}
    (hx : 0 < x.1) (hz : 0 < z.1) (hd : 0 < z.2) (hf : 0 < terminal.2)
    (hu : 0 < u.1) (hv : 0 < v.2) :
    forkScale terminal.2 (forkFirst u) ≠ forkFinal (forkLeaf x z k) terminal v := by
  intro heq
  obtain ⟨hT, hRest⟩ := Prod.mk.inj heq
  have hP := (Prod.mk.inj hRest).2
  let a := (solved terminal v).1
  have hpos : 0 < (terminal.2 : Int) * u.1 := Int.mul_pos (by omega) (by omega)
  have hW : 0 < (x.1 : Int) * z.1 := Int.mul_pos (by omega) (by omega)
  change (terminal.2 : Int) * u.1 = a * ((x.1 : Int) * z.1) at hT
  have ha : 0 < a := by
    by_cases h : 0 < a
    · exact h
    · have hle : a ≤ 0 := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hW)
      rw [hT] at hpos
      simp only [Int.zero_mul] at hm
      omega
  change (terminal.2 : Int) * 0 = a * (-(z.2 : Int) - k) - (v.2 : Int) at hP
  have hneg := Int.mul_lt_mul_of_pos_left (show -(z.2 : Int) - k < 0 by omega) ha
  simp only [Int.mul_zero] at hP hneg
  omega

theorem fork_second_ne_final {x z terminal u v : Coeff} {k : Nat}
    (hx : 0 < x.1) (hz : 0 < z.1) (hf : 0 < terminal.2) (hu : 0 < u.1) (hv : 0 < v.2) :
    forkScale terminal.2 (forkSecond x u) ≠ forkFinal (forkLeaf x z k) terminal v := by
  intro heq
  obtain ⟨hT, hRest⟩ := Prod.mk.inj heq
  obtain ⟨ht, hP⟩ := Prod.mk.inj hRest
  let a := (solved terminal v).1
  have hpos : 0 < (terminal.2 : Int) * ((x.1 : Int) * u.1) := Int.mul_pos (by omega)
    (Int.mul_pos (by omega) (by omega))
  have hW : 0 < (x.1 : Int) * z.1 := Int.mul_pos (by omega) (by omega)
  change (terminal.2 : Int) * ((x.1 : Int) * u.1) = a * ((x.1 : Int) * z.1) at hT
  have ha : 0 < a := by
    by_cases h : 0 < a
    · exact h
    · have hle : a ≤ 0 := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hW)
      rw [hT] at hpos
      simp only [Int.zero_mul] at hm
      omega
  change (terminal.2 : Int) * ((x.2 : Int) * u.1 + u.2) = a * ((x.2 : Int) * z.1 + z.2) at ht
  change (terminal.2 : Int) * (-(u.2 : Int)) = a * (-(z.2 : Int) - k) - (v.2 : Int) at hP
  have hc : ((x.1 : Int) * ((terminal.2 : Int) * u.1 - a * z.1)) = 0 := by grind
  have hc' := (Int.mul_eq_zero.mp hc).resolve_left (by omega)
  have hzero : a * (k : Int) + (v.2 : Int) = 0 := by grind
  have hpos' := Int.mul_nonneg (Int.le_of_lt ha) (show 0 ≤ (k : Int) by omega)
  omega

theorem fork_leaf_ne_final {x z terminal v : Coeff} {j k : Nat}
    (hx : 0 < x.1) (hz : 0 < z.1) (hf : 0 < terminal.2) (hj : j ≤ k) (hv : 0 < v.2) :
    forkScale terminal.2 (forkLeaf x z j) ≠ forkFinal (forkLeaf x z k) terminal v := by
  intro heq
  obtain ⟨hT, hRest⟩ := Prod.mk.inj heq
  have hP := (Prod.mk.inj hRest).2
  let a := (solved terminal v).1
  change (terminal.2 : Int) * ((x.1 : Int) * z.1) = a * ((x.1 : Int) * z.1) at hT
  have hxz : 0 < (x.1 : Int) * z.1 := Int.mul_pos (by omega) (by omega)
  have he : ((terminal.2 : Int) - a) * ((x.1 : Int) * z.1) = 0 := by grind
  have hf' : (terminal.2 : Int) = a := by
    have hw := (Int.mul_eq_zero.mp he).resolve_right (by omega)
    omega
  change (terminal.2 : Int) * (-(z.2 : Int) - j) = a * (-(z.2 : Int) - k) - (v.2 : Int) at hP
  rw [← hf'] at hP
  have he' : (terminal.2 : Int) * j = (terminal.2 : Int) * k + (v.2 : Int) := by grind
  have hle := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hj) (show 0 ≤ (terminal.2 : Int) by omega)
  omega

def forkSpecials : List ForkForm := [forkU, forkZ, forkV]

theorem fork_specials_nodup : forkSpecials.Nodup := by decide

theorem fork_special_nonzero {u : ForkForm} (h : u ∈ forkSpecials) : u ≠ (0, 0, 0) := by
  simp only [forkSpecials, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem fork_special_first_zero {u : ForkForm} (h : u ∈ forkSpecials) : u.1 = 0 := by
  simp only [forkSpecials, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- The three prescribed labels do not collide with the earlier nonnegative
forms. In the old coordinates, the latter have zero `t`-coefficient. -/
theorem fork_special_ne_old {t p u : Coeff} {f : Int} {v : ForkForm}
    (hp : p ≠ (0, 0)) (hf : 0 < f) (hv : v ∈ forkSpecials) :
    forkInOld t p (forkScale f v) ≠ forkScale f (oldLift u) := by
  intro he
  rw [fork_in_old_scale] at he
  have h := fork_scale_injective hf he
  simp only [forkSpecials, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj h
    have h₃ := (Prod.mk.inj h₂₃).2
    simp only [forkU, Int.zero_mul, Int.zero_add, Int.neg_one_mul] at h₁ h₃
    exact hp (Prod.ext (by omega) (by omega))
  · have ht := (Prod.mk.inj (Prod.mk.inj h).2).1
    change (1 : Int) = 0 at ht
    omega
  · have ht := (Prod.mk.inj (Prod.mk.inj h).2).1
    change (1 : Int) = 0 at ht
    omega

/-- A nonterminal final-chain label cannot repeat the terminal `-P`, and
it cannot repeat either of the other two prescribed labels. -/
theorem fork_final_ne_special {w u : ForkForm} {terminal v : Coeff}
    (hT : 0 < w.1) (ht : 0 < w.2.1) (hf : 0 < terminal.2) (hterminal : v ≠ terminal)
    (hu : u ∈ forkSpecials) : forkFinal w terminal v ≠ forkScale terminal.2 u := by
  intro he
  simp only [forkSpecials, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · rw [← fork_final_terminal w terminal] at he
    exact hterminal (fork_final_injective ht hf he)
  · obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj he
    have h₂ := (Prod.mk.inj h₂₃).1
    simp only [forkZ, Int.mul_zero, Int.mul_one] at h₁ h₂
    have ha := (Int.mul_eq_zero.mp h₁).resolve_right (by omega)
    rw [ha, Int.zero_mul] at h₂
    omega
  · obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj he
    have h₂ := (Prod.mk.inj h₂₃).1
    simp only [forkV, Int.mul_zero, Int.mul_one] at h₁ h₂
    have ha := (Int.mul_eq_zero.mp h₁).resolve_right (by omega)
    rw [ha, Int.zero_mul] at h₂
    omega

/-- Final-chain labels after the input are either genuinely `t`-dependent
or are nonzero negative multiples of `P`. Both cases avoid the earlier rows. -/
theorem fork_final_ne_old {t p u terminal v : Coeff} {w : ForkForm}
    (hp : p ≠ (0, 0)) (ht : 0 < w.2.1) (hf : 0 < terminal.2) (hv : 0 < v.2) :
    forkInOld t p (forkFinal w terminal v) ≠ forkScale terminal.2 (oldLift u) := by
  intro he
  obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj he
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₂₃
  simp only [forkFinal, oldLift, Int.mul_zero] at h₁ h₂ h₃
  have ha := (Int.mul_eq_zero.mp h₂).resolve_right (by omega)
  simp only [ha, Int.zero_mul, Int.zero_sub, Int.zero_add] at h₁ h₃
  have hpos : 0 < (v.2 : Int) := by omega
  have hneg : -(v.2 : Int) < 0 := by omega
  apply hp
  apply Prod.ext
  · by_cases h : p.1 = 0
    · exact h
    · have hm := Int.mul_lt_mul_of_neg_left (show 0 < (p.1 : Int) by omega) hneg
      rw [Int.mul_zero, h₁] at hm
      have hn := Int.mul_nonneg (show 0 ≤ (terminal.2 : Int) by omega) (show 0 ≤ (u.1 : Int) by omega)
      omega
  · by_cases h : p.2 = 0
    · exact h
    · have hm := Int.mul_lt_mul_of_neg_left (show 0 < (p.2 : Int) by omega) hneg
      rw [Int.mul_zero, h₃] at hm
      have hn := Int.mul_nonneg (show 0 ≤ (terminal.2 : Int) by omega) (show 0 ≤ (u.2 : Int) by omega)
      omega

theorem valid_trace_input_characterization {shifts : List Coeff}
    (h : EarlierParents [root] start shifts) {u : Coeff} (hu : u ∈ trace start shifts) :
    0 < u.1 ∧ (u.2 = 0 → u = start) := by
  refine ⟨(trace_bounds _ _ hu).1, ?_⟩
  intro hzero
  cases shifts with
  | nil => simpa [trace_nil] using hu
  | cons shift rest =>
    have hs := fixed_first_shift h
    subst shift
    rw [trace_cons, List.mem_cons] at hu
    rcases hu with hfirst | hrest
    · exact hfirst
    · have hb := (trace_bounds _ _ hrest).2
      simp [plus, start, root, hzero] at hb

theorem fork_first_injective {u v : Coeff} (h : forkFirst u = forkFirst v) : u = v := by
  obtain ⟨hx, hr⟩ := Prod.mk.inj h
  have ht := (Prod.mk.inj hr).1
  exact Prod.ext (by omega) (by omega)

theorem fork_second_injective {x u v : Coeff} (hx : 0 < x.1)
    (h : forkSecond x u = forkSecond x v) : u = v := by
  obtain ⟨hT, hrest⟩ := Prod.mk.inj h
  have hP := (Prod.mk.inj hrest).2
  have hd : (x.1 : Int) * ((u.1 : Int) - v.1) = 0 := by grind
  have hu := (Int.mul_eq_zero.mp hd).resolve_left (by omega)
  exact Prod.ext (by omega) (by omega)

theorem fork_leaf_injective {x z : Coeff} {j k : Nat}
    (h : forkLeaf x z j = forkLeaf x z k) : j = k := by
  have hP := (Prod.mk.inj (Prod.mk.inj h).2).2
  omega

theorem fork_middle_first_ne_second {x u v : Coeff}
    (huT : u.1 ≤ x.1) (hut : u.2 ≤ x.2) (hu : u ≠ x) (hv : 0 < v.1) :
    forkFirst u ≠ forkSecond x v := by
  intro heq
  obtain ⟨hT, hr⟩ := Prod.mk.inj heq
  have ht := (Prod.mk.inj hr).1
  have hmT := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ v.1 by omega)
    (show 0 ≤ (x.1 : Int) by omega)
  have hmt := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ v.1 by omega)
    (show 0 ≤ (x.2 : Int) by omega)
  simp only [Int.mul_one] at hmT hmt
  apply hu
  exact Prod.ext (by omega) (by omega)

theorem fork_middle_first_ne_leaf {x z u : Coeff} {j : Nat}
    (huT : u.1 ≤ x.1) (hut : u.2 ≤ x.2) (hu : u ≠ x) (hz : 0 < z.1) :
    forkFirst u ≠ forkLeaf x z j := by
  intro heq
  obtain ⟨hT, hr⟩ := Prod.mk.inj heq
  have ht := (Prod.mk.inj hr).1
  have hmT := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ z.1 by omega)
    (show 0 ≤ (x.1 : Int) by omega)
  have hmt := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ z.1 by omega)
    (show 0 ≤ (x.2 : Int) by omega)
  simp only [Int.mul_one] at hmT hmt
  apply hu
  exact Prod.ext (by omega) (by omega)

theorem fork_middle_second_ne_leaf {x z v : Coeff} {j : Nat} (hx : 0 < x.1) (hv : v ≠ z) :
    forkSecond x v ≠ forkLeaf x z j := by
  intro heq
  obtain ⟨hT, hr⟩ := Prod.mk.inj heq
  have ht := (Prod.mk.inj hr).1
  have hd : (x.1 : Int) * ((v.1 : Int) - z.1) = 0 := by grind
  have hv₁' := (Int.mul_eq_zero.mp hd).resolve_left (by omega)
  have hv₁ : v.1 = z.1 := by omega
  rw [hv₁] at ht
  exact hv (Prod.ext hv₁ (by omega))

/-- The only middle-chain value with zero `t` coefficient is the initial
value `T`. It remains distinct from the rows before the middle chain. -/
theorem fork_middle_ne_old {t p u : Coeff} {v : ForkForm} {f : Int}
    (hf : 0 < f) (hu : u ≠ t) (hv : v.2.1 = 0 → v = (1, 0, 0)) :
    forkInOld t p (forkScale f v) ≠ forkScale f (oldLift u) := by
  intro he
  rw [fork_in_old_scale] at he
  have he' := fork_scale_injective hf he
  have hz : v.2.1 = 0 := (Prod.mk.inj (Prod.mk.inj he').2).1
  rw [hv hz] at he'
  obtain ⟨h₁, hr⟩ := Prod.mk.inj he'
  have h₃ := (Prod.mk.inj hr).2
  simp only [Int.one_mul, Int.zero_mul, Int.add_zero] at h₁ h₃
  exact hu (Prod.ext (by omega) (by omega))

theorem fork_second_only_input_not_new {x u : Coeff}
    (hu : 0 < u.1) (hzx : x.2 = 0 → x = start) (hzu : u.2 = 0 → u = start)
    (h : (forkSecond x u).2.1 = 0) : forkSecond x u = (1, 0, 0) := by
  change (x.2 : Int) * u.1 + u.2 = 0 at h
  have hge : 0 ≤ (x.2 : Int) * u.1 := Int.mul_nonneg (by omega) (by omega)
  have hu₂ : u.2 = 0 := by omega
  have hz : (x.2 : Int) * u.1 = 0 := by omega
  have hx₂ := (Int.mul_eq_zero.mp hz).resolve_right (by omega)
  rw [hzx (by omega), hzu hu₂]
  decide

def forkMiddle (zs vs : List Coeff) (k : Nat) : List ForkForm :=
  let x := output plus start zs
  let z := output plus start vs
  (labels plus start zs).map forkFirst ++
    ((labels plus start vs).map (forkSecond x) ++ (List.range k).map (forkLeaf x z))

theorem fork_middle_data (zs : List Coeff) (vFirst : Coeff) (vRest : List Coeff) (k : Nat)
    (hzs : EarlierParents [root] start zs)
    (hvs : EarlierParents [root] start (vFirst :: vRest)) :
    let vs := vFirst :: vRest
    let x := output plus start zs
    let z := output plus start vs
    let all := forkMiddle zs vs k ++ [forkLeaf x z k]
    all.Nodup ∧
      ∀ u ∈ all, 0 < u.1 ∧ (u.2.1 = 0 → u = (1, 0, 0)) := by
  dsimp only
  let vs := vFirst :: vRest
  let x := output plus start zs
  let z := output plus start vs
  have hjoin : forkMiddle zs vs k ++ [forkLeaf x z k] =
      (labels plus start zs).map forkFirst ++ ((labels plus start vs).map (forkSecond x) ++
        (List.range (k + 1)).map (forkLeaf x z)) := by
    simp [forkMiddle, List.range_succ, List.append_assoc, x, z]
  rw [show vFirst :: vRest = vs from rfl, hjoin]
  have hznd : (labels plus start zs).Nodup ∧ ∀ u ∈ labels plus start zs, u ≠ x := by
    obtain ⟨hRows, _, hSep⟩ := List.nodup_append.mp (rooted_trace_nodup zs hzs)
    exact ⟨(List.nodup_cons.mp hRows).2, fun u hu => hSep _ (List.mem_cons_of_mem _ hu) _ (by simp [x])⟩
  have hvnd : (labels plus start vs).Nodup ∧ ∀ u ∈ labels plus start vs, u ≠ z := by
    obtain ⟨hRows, _, hSep⟩ := List.nodup_append.mp (rooted_trace_nodup vs hvs)
    exact ⟨(List.nodup_cons.mp hRows).2, fun u hu => hSep _ (List.mem_cons_of_mem _ hu) _ (by simp [z])⟩
  have hx₁ : 0 < x.1 := forest_output_positive_input zs
  have hxzero : x.2 = 0 → x = start := (valid_trace_input_characterization hzs (by simp [trace, x])).2
  obtain ⟨hz₁, hz₂, _, _⟩ := fixed_chain_data hvs
  change 0 < z.1 at hz₁
  change 0 < z.2 at hz₂
  have zPositive (u : Coeff) (hu : u ∈ labels plus start zs) : 0 < u.1 ∧ (u.2 = 0 → u = start) :=
    valid_trace_input_characterization hzs (List.mem_append_left _ hu)
  have vPositive (u : Coeff) (hu : u ∈ labels plus start vs) : 0 < u.1 ∧ (u.2 = 0 → u = start) :=
    valid_trace_input_characterization hvs (List.mem_append_left _ hu)
  constructor
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨list_nodup_map_on hznd.1 (fun _ _ _ _ h => fork_first_injective h),
      ⟨list_nodup_map_on hvnd.1 (fun _ _ _ _ h => fork_second_injective hx₁ h),
        list_nodup_map_on List.nodup_range (fun _ _ _ _ h => fork_leaf_injective h), ?_⟩, ?_⟩
    · intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      exact fork_middle_second_ne_leaf hx₁ (hvnd.2 a ha)
    · intro u hu v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      have hle := chain_coefficients_le_output _ _ ha
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
        exact fork_middle_first_ne_second hle.1 hle.2 (hznd.2 a ha) (vPositive b hb).1
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
        exact fork_middle_first_ne_leaf hle.1 hle.2 (hznd.2 a ha) hz₁
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      refine ⟨Int.natCast_pos.mpr (zPositive a ha).1, ?_⟩
      intro he
      change (a.2 : Int) = 0 at he
      rw [(zPositive a ha).2 (by omega)]
      rfl
    · rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hu
        have hpos := (vPositive b hb).1
        refine ⟨Int.mul_pos (Int.natCast_pos.mpr hx₁) (Int.natCast_pos.mpr hpos), ?_⟩
        exact fork_second_only_input_not_new hpos hxzero (vPositive b hb).2
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
        refine ⟨Int.mul_pos (Int.natCast_pos.mpr hx₁) (Int.natCast_pos.mpr hz₁), ?_⟩
        intro he
        have hn : 0 ≤ (x.2 : Int) * z.1 := Int.mul_nonneg (by omega) (by omega)
        change (x.2 : Int) * z.1 + z.2 = 0 at he
        omega

theorem fork_middle_ne_final (zs : List Coeff) (vFirst : Coeff) (vRest : List Coeff) (k : Nat)
    (hzs : EarlierParents [root] start zs)
    (hvs : EarlierParents [root] start (vFirst :: vRest))
    {cFirst : Coeff} {cRest : List Coeff} (hcs : EarlierParents [root] start (cFirst :: cRest))
    {u : ForkForm} (hu : u ∈ forkMiddle zs (vFirst :: vRest) k)
    {v : Coeff} (hv : v ∈ root :: labels plus start (cFirst :: cRest)) :
    let x := output plus start zs
    let z := output plus start (vFirst :: vRest)
    let s := output plus start (cFirst :: cRest)
    forkScale s.2 u ≠ forkFinal (forkLeaf x z k) s v := by
  dsimp only
  let x := output plus start zs
  let z := output plus start (vFirst :: vRest)
  let s := output plus start (cFirst :: cRest)
  have hx₁ : 0 < x.1 := forest_output_positive_input zs
  obtain ⟨hz₁, hz₂, _, _⟩ := fixed_chain_data hvs
  obtain ⟨_, hf, _, hC⟩ := fixed_chain_data hcs
  by_cases hv₀ : v.2 = 0
  · have hv₁ := (hC v hv).2.2.2 hv₀
    have he : v = start := Prod.ext hv₁ hv₀
    rw [he, fork_final_input]
    intro hc
    have hEq := fork_scale_injective (Int.natCast_pos.mpr hf) hc
    have hd := (fork_middle_data zs vFirst vRest k hzs hvs).1
    exact (List.nodup_append.mp hd).2.2 _ hu _ (by simp) hEq
  · have hvpos : 0 < v.2 := by omega
    simp only [forkMiddle, List.mem_append] at hu
    rcases hu with hu | hu | hu
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      have ha₁ := (valid_trace_input_characterization hzs (List.mem_append_left _ ha)).1
      exact fork_first_ne_final hx₁ hz₁ hz₂ hf ha₁ hvpos
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
      have ha₁ := (valid_trace_input_characterization hvs (List.mem_append_left _ ha)).1
      exact fork_second_ne_final hx₁ hz₁ hf ha₁ hvpos
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      exact fork_leaf_ne_final hx₁ hz₁ hf (Nat.le_of_lt (List.mem_range.mp hj)) hvpos

def forkForms (as zs vs cs : List Coeff) (p : Coeff) (k : Nat) : List ForkForm :=
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  (root :: labels plus start as).map (fun u => forkScale s.2 (oldLift u)) ++
    (forkSpecials.map (fun u => forkInOld t p (forkScale s.2 u)) ++
      ((forkMiddle zs vs k).map (fun u => forkInOld t p (forkScale s.2 u)) ++
        (root :: labels plus start cs).map (fun u => forkInOld t p (forkFinal w s u))))

/-- All four parts of the deepest-fork construction give distinct, nonzero
forms before specialization. The only overlap with the terminal is the
intended occurrence of `-P` among the three prescribed labels. -/
theorem fork_forms_data (as zs : List Coeff) (vFirst : Coeff) (vRest : List Coeff)
    (cFirst : Coeff) (cRest : List Coeff) (p : Coeff) (k : Nat)
    (has : EarlierParents [root] start as) (hzs : EarlierParents [root] start zs)
    (hvs : EarlierParents [root] start (vFirst :: vRest))
    (hcs : EarlierParents [root] start (cFirst :: cRest))
    (hp : p ∈ root :: labels plus start as)
    (hdet : det (asLinear (output plus start as)) (asLinear p) ≠ 0) :
    let forms := forkForms as zs (vFirst :: vRest) (cFirst :: cRest) p k
    forms.Nodup ∧ (0, 0, 0) ∉ forms := by
  let vs := vFirst :: vRest
  let cs := cFirst :: cRest
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  let old := root :: labels plus start as
  let mid := forkMiddle zs vs k
  let final := root :: labels plus start cs
  let oldMap (u : Coeff) := forkScale s.2 (oldLift u)
  let newMap (u : ForkForm) := forkInOld t p (forkScale s.2 u)
  let finalMap (v : Coeff) := forkInOld t p (forkFinal w s v)
  have hP : p ≠ (0, 0) := rooted_rows_nonzero as hp
  have hx₁ : 0 < x.1 := forest_output_positive_input zs
  obtain ⟨hz₁, hz₂, _, _⟩ := fixed_chain_data hvs
  change 0 < z.1 at hz₁
  change 0 < z.2 at hz₂
  have hwT : 0 < w.1 := Int.mul_pos (Int.natCast_pos.mpr hx₁) (Int.natCast_pos.mpr hz₁)
  have hwt : 0 < w.2.1 := by
    change 0 < (x.2 : Int) * z.1 + z.2
    have hpos : 0 ≤ (x.2 : Int) * z.1 := Int.mul_nonneg (by omega) (by omega)
    omega
  obtain ⟨_, hf, _, hC⟩ := fixed_chain_data hcs
  have hfi : 0 < (s.2 : Int) := Int.natCast_pos.mpr hf
  obtain ⟨hOld, _, hOldT⟩ := List.nodup_append.mp (rooted_trace_nodup as has)
  obtain ⟨hFinal, _, _⟩ := List.nodup_append.mp (rooted_trace_nodup cs hcs)
  obtain ⟨hMidW, hMidData⟩ := fork_middle_data zs vFirst vRest k hzs hvs
  have hMid := (List.nodup_append.mp hMidW).1
  have oldInj {u v : Coeff} (he : oldMap u = oldMap v) : u = v := by
    have h := fork_scale_injective hfi he
    exact Prod.ext (by have hp := (Prod.mk.inj h).1; omega)
      (by have hp := (Prod.mk.inj (Prod.mk.inj h).2).2; omega)
  have newInj {u v : ForkForm} (he : newMap u = newMap v) : u = v :=
    fork_scale_injective hfi (fork_in_old_injective hdet he)
  have finInj {u v : Coeff} (he : finalMap u = finalMap v) : u = v :=
    fork_final_injective hwt hf (fork_in_old_injective hdet he)
  have oldSep (u : Coeff) (hu : u ∈ old) : u ≠ t := hOldT u hu _ (List.mem_singleton.mpr rfl)
  have midData (u : ForkForm) (hu : u ∈ mid) : 0 < u.1 ∧ (u.2.1 = 0 → u = (1, 0, 0)) :=
    hMidData u (List.mem_append_left _ hu)
  have wData : w.2.1 = 0 → w = (1, 0, 0) :=
    (hMidData w (List.mem_append_right _ (List.mem_singleton.mpr rfl))).2
  change (old.map oldMap ++ (forkSpecials.map newMap ++ (mid.map newMap ++ final.map finalMap))).Nodup ∧
    (0, 0, 0) ∉ old.map oldMap ++ (forkSpecials.map newMap ++ (mid.map newMap ++ final.map finalMap))
  constructor
  · rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨list_nodup_map_on hOld (fun _ _ _ _ h => oldInj h),
      ⟨list_nodup_map_on fork_specials_nodup (fun _ _ _ _ h => newInj h),
        ⟨list_nodup_map_on hMid (fun _ _ _ _ h => newInj h),
          list_nodup_map_on hFinal (fun _ _ _ _ h => finInj h), ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      exact fork_middle_ne_final zs vFirst vRest k hzs hvs hcs hu hv (fork_in_old_injective hdet he)
    · intro a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        have hEq := congrArg Prod.fst (newInj he)
        have hu₀ := fork_special_first_zero hu
        have hv₁ := (midData v hv).1
        omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact fork_final_ne_special hwT hwt hf (hC v hv).2.1 hu (fork_in_old_injective hdet he.symm)
    · intro a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact fork_special_ne_old hP hfi hv he.symm
      · rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          exact fork_middle_ne_old hfi (oldSep u hu) (midData v hv).2 he.symm
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          by_cases hj : v.2 = 0
          · have he' : v = start := Prod.ext ((hC v hv).2.2.2 hj) hj
            change oldMap u = forkInOld t p (forkFinal w s v) at he
            rw [he', fork_final_input] at he
            exact fork_middle_ne_old hfi (oldSep u hu) wData he.symm
          · exact fork_final_ne_old hP hwt hf (by omega) he.symm
  · intro hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
      have hzero : oldMap (0, 0) = (0, 0, 0) := by simp [oldMap, oldLift, forkScale]
      exact rooted_rows_nonzero as hu (oldInj (he.trans hzero.symm))
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
        have hzero : newMap (0, 0, 0) = (0, 0, 0) := by simp [newMap, forkInOld, forkScale]
        exact fork_special_nonzero hu (newInj (he.trans hzero.symm))
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
          have hzero : newMap (0, 0, 0) = (0, 0, 0) := by simp [newMap, forkInOld, forkScale]
          have he' := congrArg Prod.fst (newInj (he.trans hzero.symm))
          have hpos := (midData u hu).1
          omega
        · obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
          have hzero : finalMap (0, 0) = (0, 0, 0) := by simp [finalMap, forkFinal, solved, forkInOld]
          exact (hC v hv).1 (finInj (he.trans hzero.symm))

def evaluateFork (base : Int) (u : ForkForm) : Int := evaluate base [u.1, u.2.1, u.2.2]

theorem evaluate_fork_add (base : Int) (u v : ForkForm) :
    evaluateFork base (forkAdd u v) = evaluateFork base u + evaluateFork base v := by
  simp only [evaluateFork, evaluate, forkAdd]
  grind

theorem evaluate_fork_specialization (forms : List ForkForm) : ∃ base : Int,
    (∀ p ∈ forms, ∀ q ∈ forms, evaluateFork base p = evaluateFork base q → p = q) ∧
    (∀ p ∈ forms, evaluateFork base p = 0 → p = (0, 0, 0)) := by
  let coeffList (p : ForkForm) := [p.1, p.2.1, p.2.2]
  have hlen : ∀ f ∈ forms.map coeffList, f.length = 3 := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    rfl
  obtain ⟨base, _, he, hz⟩ := finite_specialization (forms.map coeffList) 3 hlen
  have hinj {p q : ForkForm} (h : coeffList p = coeffList q) : p = q := by
    obtain ⟨h₁, hrest⟩ := List.cons.inj h
    obtain ⟨h₂, hlast⟩ := List.cons.inj hrest
    exact Prod.ext h₁ (Prod.ext h₂ (List.cons.inj hlast).1)
  refine ⟨base, ?_, ?_⟩
  · intro p hp q hq h
    exact hinj (he _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) h)
  · intro p hp h
    exact hinj (hz _ (List.mem_map_of_mem hp) h)

theorem fork_old_add (u v : Coeff) : oldLift (plus u v) = forkAdd (oldLift u) (oldLift v) := by
  simp [oldLift, plus, forkAdd]

theorem fork_first_add (u v : Coeff) : forkFirst (plus u v) = forkAdd (forkFirst u) (forkFirst v) := by
  simp [forkFirst, plus, forkAdd]

theorem fork_second_add (x u v : Coeff) :
    forkSecond x (plus u v) = forkAdd (forkSecond x u) (forkSecond x v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [forkSecond, plus, forkAdd] <;> grind

theorem fork_final_add (w : ForkForm) (s u v : Coeff) :
    forkFinal w s (plus u v) = forkAdd (forkFinal w s u) (forkFinal w s v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [forkFinal, solved, plus, forkAdd] <;> grind

theorem fork_scale_add (f : Int) (u v : ForkForm) :
    forkScale f (forkAdd u v) = forkAdd (forkScale f u) (forkScale f v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [forkScale, forkAdd, Int.mul_add]

theorem fork_in_old_add (t p : Coeff) (u v : ForkForm) :
    forkInOld t p (forkAdd u v) = forkAdd (forkInOld t p u) (forkInOld t p v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [forkInOld, forkAdd] <;> grind

theorem fork_first_input (t p : Coeff) : forkInOld t p (forkFirst start) = oldLift t := by
  simp [forkInOld, forkFirst, start, oldLift]

theorem fork_second_input (x : Coeff) : forkSecond x start = forkFirst x := by
  simp [forkSecond, forkFirst, start]

theorem fork_leaf_input (x z : Coeff) : forkLeaf x z 0 = forkSecond x z := by
  simp [forkLeaf, forkSecond]

theorem fork_leaf_step (x z : Coeff) (j : Nat) : forkAdd (forkLeaf x z j) forkU = forkLeaf x z (j + 1) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [forkLeaf, forkAdd, forkU] <;> omega

theorem fork_leaf_output (x z : Coeff) (offset k : Nat) :
    output forkAdd (forkLeaf x z offset) (List.replicate k forkU) = forkLeaf x z (offset + k) := by
  induction k generalizing offset with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, output, fork_leaf_step, ih, Nat.add_right_comm, Nat.add_assoc]

theorem fork_leaf_labels (x z : Coeff) (offset k : Nat) :
    labels forkAdd (forkLeaf x z offset) (List.replicate k forkU) =
      (List.range k).map (fun j => forkLeaf x z (offset + j)) := by
  induction k generalizing offset with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, labels, fork_leaf_step, ih, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem fork_colour_reorder {α : Type} (zero aRoot cRoot u z v : α) (a middle c : List α) :
    (([aRoot, cRoot, zero, v, z] ++ (a ++ (middle ++ c))) ++ [u]).Perm
      ([zero, aRoot] ++ (a ++ ([u, z, v] ++ (middle ++ (cRoot :: c))))) := by
  have hhead : [aRoot, cRoot, zero, v, z, u].Perm [zero, aRoot, u, z, v, cRoot] := by
    let assign : Nat → α
      | 0 => aRoot
      | 1 => cRoot
      | 2 => zero
      | 3 => v
      | 4 => z
      | _ => u
    have h : ([0, 1, 2, 3, 4, 5] : List Nat).Perm [2, 0, 5, 4, 3, 1] := by decide
    exact h.map assign
  calc
    List.Perm _ ([aRoot, cRoot, zero, v, z, u] ++ (a ++ (middle ++ c))) := by
      rw [List.append_assoc]
      exact (List.perm_append_singleton u (a ++ (middle ++ c))).append_left _
    List.Perm _ ([zero, aRoot, u, z, v, cRoot] ++ (a ++ (middle ++ c))) := hhead.append_right _
    List.Perm _ ([zero, aRoot] ++ (a ++ ([u, z, v, cRoot] ++ (middle ++ c)))) :=
      (List.perm_append_comm_assoc [u, z, v, cRoot] a (middle ++ c)).append_left [zero, aRoot]
    List.Perm _ _ :=
      (((List.perm_middle (a := cRoot) (l₁ := middle) (l₂ := c)).symm.append_left
        [u, z, v]).append_left a).append_left [zero, aRoot]

/-- The list of actual incoming colours, with the prescribed three edges
written out and the other non-root edges in chain order. -/
def deepestForkColours (base : Int) (as zs vs cs : List Coeff) (p : Coeff) (k : Nat) : List Int :=
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  let old u := evaluateFork base (forkScale s.2 (oldLift u))
  let mid u := evaluateFork base (forkInOld t p (forkScale s.2 u))
  let final u := evaluateFork base (forkInOld t p (forkFinal w s u))
  let chain := as.map old ++ (zs.map (mid ∘ forkFirst) ++ (vs.map (mid ∘ forkSecond x) ++
    (List.replicate k (mid forkU) ++ cs.map final)))
  [old root, final root, old p + mid forkU, mid forkU + mid forkZ, old p + mid forkV] ++
    colours Int.add (old start) chain

/-- The deepest-fork case: with the path-order determinant hypothesis, all
integer vertex labels are distinct and the input at the start of the chain
is the unique label absent from the incoming colours. -/
theorem two_rooted_branches_deepest_fork (as zs : List Coeff) (vFirst : Coeff) (vRest : List Coeff)
    (cFirst : Coeff) (cRest : List Coeff) (p : Coeff) (k : Nat)
    (has : EarlierParents [root] start as) (hzs : EarlierParents [root] start zs)
    (hvs : EarlierParents [root] start (vFirst :: vRest))
    (hcs : EarlierParents [root] start (cFirst :: cRest))
    (hp : p ∈ root :: labels plus start as)
    (hdet : det (asLinear (output plus start as)) (asLinear p) ≠ 0) :
    ∃ base : Int,
      let vs := vFirst :: vRest
      let cs := cFirst :: cRest
      let s := output plus start cs
      let vertices := 0 :: (forkForms as zs vs cs p k).map (evaluateFork base)
      let input := evaluateFork base (forkScale s.2 (oldLift start))
      vertices.Nodup ∧ (input :: deepestForkColours base as zs vs cs p k).Perm vertices := by
  let vs := vFirst :: vRest
  let cs := cFirst :: cRest
  let t := output plus start as
  let x := output plus start zs
  let z := output plus start vs
  let s := output plus start cs
  let w := forkLeaf x z k
  let forms := forkForms as zs vs cs p k
  obtain ⟨hnd, hzero⟩ := fork_forms_data as zs vFirst vRest cFirst cRest p k has hzs hvs hcs hp hdet
  obtain ⟨base, hspecialize, hnonzero⟩ := evaluate_fork_specialization forms
  have hn : (0 :: forms.map (evaluateFork base)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, list_nodup_map_on hnd hspecialize⟩
    intro hm
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
    exact hzero (hnonzero u hu he ▸ hu)
  refine ⟨base, hn, ?_⟩
  let old (u : Coeff) := evaluateFork base (forkScale s.2 (oldLift u))
  let mid (u : ForkForm) := evaluateFork base (forkInOld t p (forkScale s.2 u))
  let final (u : Coeff) := evaluateFork base (forkInOld t p (forkFinal w s u))
  let fromZ (u : Coeff) := mid (forkFirst u)
  let fromV (u : Coeff) := mid (forkSecond x u)
  let chain := as.map old ++ (zs.map fromZ ++ (vs.map fromV ++
    (List.replicate k (mid forkU) ++ cs.map final)))
  have hOldAdd (u v : Coeff) : old (plus u v) = old u + old v := by
    simp only [old, fork_old_add, fork_scale_add, evaluate_fork_add]
  have hMidAdd (u v : ForkForm) : mid (forkAdd u v) = mid u + mid v := by
    simp only [mid, fork_scale_add, fork_in_old_add, evaluate_fork_add]
  have hZAdd (u v : Coeff) : fromZ (plus u v) = fromZ u + fromZ v := by
    simp only [fromZ, fork_first_add, hMidAdd]
  have hVAdd (u v : Coeff) : fromV (plus u v) = fromV u + fromV v := by
    simp only [fromV, fork_second_add, hMidAdd]
  have hFinalAdd (u v : Coeff) : final (plus u v) = final u + final v := by
    simp only [final, fork_final_add, fork_in_old_add, evaluate_fork_add]
  have hInZ : fromZ start = old t := by
    simp only [fromZ, mid, old, fork_in_old_scale, fork_first_input]
  have hInV : fromV start = fromZ x := by simp only [fromV, fromZ, fork_second_input]
  have hInLeaf : mid (forkLeaf x z 0) = fromV z := by simp only [fromV, fork_leaf_input]
  have hInFinal : final start = mid w := by simp only [final, mid, fork_final_input]
  have hOutFinal : final s = mid forkU := by simp only [final, mid, fork_final_terminal]
  have hOldOut := map_chain_output plus Int.add old hOldAdd start as
  have hZOut := map_chain_output plus Int.add fromZ hZAdd start zs
  have hVOut := map_chain_output plus Int.add fromV hVAdd start vs
  have hFinalOut := map_chain_output plus Int.add final hFinalAdd start cs
  have hLeafOut := map_chain_output forkAdd Int.add mid hMidAdd
    (forkLeaf x z 0) (List.replicate k forkU)
  rw [List.map_replicate, fork_leaf_output, hInLeaf, Nat.zero_add] at hLeafOut
  have hOut : output Int.add (old start) chain = mid forkU := by
    dsimp only [chain]
    rw [chain_output_append, hOldOut, ← hInZ, chain_output_append, hZOut, ← hInV,
      chain_output_append, hVOut, chain_output_append, hLeafOut, ← hInFinal, hFinalOut, hOutFinal]
  have hOldRows := map_chain_labels plus Int.add old hOldAdd start as
  have hZRows := map_chain_labels plus Int.add fromZ hZAdd start zs
  have hVRows := map_chain_labels plus Int.add fromV hVAdd start vs
  have hFinalRows := map_chain_labels plus Int.add final hFinalAdd start cs
  have hLeafRows := map_chain_labels forkAdd Int.add mid hMidAdd
    (forkLeaf x z 0) (List.replicate k forkU)
  rw [List.map_replicate, fork_leaf_labels, hInLeaf, List.map_map] at hLeafRows
  have hLeafRows' : labels Int.add (fromV z) (List.replicate k (mid forkU)) =
      (List.range k).map (mid ∘ forkLeaf x z) := by simpa only [Nat.zero_add, Function.comp_def] using hLeafRows
  have hrows : labels Int.add (old start) chain =
      (labels plus start as).map old ++ ((forkMiddle zs vs k).map mid ++ (labels plus start cs).map final) := by
    dsimp only [chain]
    rw [chain_labels_append, hOldOut, hOldRows, ← hInZ, chain_labels_append, hZOut, hZRows, ← hInV,
      chain_labels_append, hVOut, hVRows, chain_labels_append, hLeafOut, hLeafRows', ← hInFinal, hFinalRows]
    simp only [forkMiddle, fromZ, fromV, List.map_append, List.map_map, List.append_assoc,
      Function.comp_def, x, z]
  have hu : old p + mid forkU = 0 := by
    simp [old, mid, evaluateFork, evaluate, forkU, forkScale, forkInOld, oldLift]
    grind
  have hv : mid forkU + mid forkZ = mid forkV := hMidAdd forkU forkZ |>.symm
  have hz : old p + mid forkV = mid forkZ := by
    rw [← hv, ← Int.add_assoc, hu, Int.zero_add]
  have hcol : deepestForkColours base as zs vs cs p k =
      [old root, final root, 0, mid forkV, mid forkZ] ++ colours Int.add (old start) chain := by
    change [old root, final root, old p + mid forkU, mid forkU + mid forkZ, old p + mid forkV] ++
      colours Int.add (old start) chain = _
    rw [hu, hv, hz]
  have hbalance := chain_balance Int.add (old start) chain
  rw [hOut, hrows] at hbalance
  change (old start :: deepestForkColours base as zs vs cs p k).Perm (0 :: forms.map (evaluateFork base))
  rw [hcol]
  have hmove := (List.perm_middle (a := old start) (l₁ := [old root, final root, 0, mid forkV, mid forkZ])
    (l₂ := colours Int.add (old start) chain)).symm
  refine hmove.trans ?_
  rw [hbalance, ← List.append_assoc]
  simpa only [forms, forkForms, old, mid, final, forkSpecials, List.map_append, List.map_map,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, Function.comp_def, t, s, w, x, z] using
      (fork_colour_reorder 0 (old root) (final root) (mid forkU) (mid forkZ) (mid forkV)
        ((labels plus start as).map old) ((forkMiddle zs vs k).map mid) ((labels plus start cs).map final))

end Lax902677Proofs.RootedChains
