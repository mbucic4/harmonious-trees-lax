import Lax902677Proofs.RootedChains

/-!
The signed forests and the two closing chains.
-/

namespace Lax902677Proofs.TwoRootedChains

open Lax902677Proofs.RootedChains

/-- Available parents of the roots of a forest, in its basis `input, ±a`. -/
def forestParents (multiples : List Nat) : List Coeff := multiples.map fun m => (0, m)

theorem forest_trace_data (multiples : List Nat) (shifts : List Coeff)
    (hm : ∀ m ∈ multiples, 0 < m)
    (hs : EarlierParents (forestParents multiples) start shifts) :
    (trace start shifts).Nodup ∧
      (∀ u ∈ trace start shifts, 0 < u.1) ∧
      (shifts ≠ [] → 0 < (output plus start shifts).2) := by
  have h0 : ∀ p ∈ forestParents multiples, p ≠ (0, 0) := by
    intro p hp he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have h := hm i hi
    have h' := (Prod.mk.inj he).2
    omega
  have hnd := (trace_pairwise (forestParents multiples) start shifts (by decide) h0 hs).imp
    (fun h => h.2.2)
  refine ⟨hnd, fun u hu => (trace_bounds start shifts hu).1, ?_⟩
  intro hn
  cases shifts with
  | nil => exact False.elim (hn rfl)
  | cons shift rest =>
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hs.1
    subst shift
    have hpos := hm i hi
    have hle := (trace_bounds (plus start (0, i)) rest
      (q := output plus (plus start (0, i)) rest) (by simp [trace])).2
    simpa [output, plus, start] using Nat.lt_of_lt_of_le hpos (by simpa [plus, start] using hle)

def forestForm (first : Bool) (scale : Int) (u : Coeff) : ForkForm :=
  if first then (scale * u.1, 0, -(scale * u.2)) else (0, scale * u.1, scale * u.2)

theorem forest_form_injective {first : Bool} {scale : Int} (hs : 0 < scale) {u v : Coeff}
    (h : forestForm first scale u = forestForm first scale v) : u = v := by
  cases first with
  | false =>
    have h' : scaleCoefficients scale (asLinear u) = scaleCoefficients scale (asLinear v) :=
      (Prod.mk.inj h).2
    exact asLinear_injective (positive_scale_coefficients_injective hs h')
  | true =>
    obtain ⟨h₁, h₂₃⟩ := Prod.mk.inj h
    have h₃ := (Prod.mk.inj h₂₃).2
    have h' : scaleCoefficients scale (asLinear u) = scaleCoefficients scale (asLinear v) :=
      Prod.ext h₁ (by dsimp [scaleCoefficients, asLinear] at *; omega)
    exact asLinear_injective (positive_scale_coefficients_injective hs h')

/-- Common-denominator versions of the endpoint conditions. The last field
remembers that the input is the actual prescribed form `W`. -/
structure GroupEndpointShape (scale : Int) (r : ForkForm) : Prop where
  beta_nonnegative : 0 ≤ r.2.1
  beta_zero : r.2.1 = 0 → r.1 = scale ∧ r.2.2 = 0
  alpha_zero : r.1 = 0 → 0 < r.2.1 ∧ r.2.1 < scale

def firstGroupForm (C D : Nat) (r : ForkForm) : ForkForm :=
  ((C : Int) * r.1, r.2.1, -(D : Int) * r.1 + r.2.2)

def secondGroupForm (H J : Nat) (r : ForkForm) : ForkForm :=
  (r.2.1, (H : Int) * r.1, (J : Int) * r.1 + r.2.2)

/-- If two group labels agree, comparison in the first two coordinates forces
both endpoint coefficients for both labels to be strictly positive. -/
theorem overlap_endpoint_coefficients {S : Int} {C H D J : Nat} {u v : ForkForm}
    (hS : 0 < S) (hC : 0 < C) (hH : 0 < H)
    (hu : GroupEndpointShape S u) (hv : GroupEndpointShape S v)
    (he : firstGroupForm C D u = secondGroupForm H J v) :
    0 < u.1 ∧ 0 < u.2.1 ∧ 0 < v.1 ∧ 0 < v.2.1 := by
  obtain ⟨hw, hs'⟩ := Prod.mk.inj he
  have hs := (Prod.mk.inj hs').1
  change (C : Int) * u.1 = v.2.1 at hw
  change u.2.1 = (H : Int) * v.1 at hs
  have hCi : 0 < (C : Int) := by omega
  have hHi : 0 < (H : Int) := by omega
  have hbu : 0 < u.2.1 := by
    have hbu := hu.beta_nonnegative
    by_cases h : u.2.1 = 0
    · have hv0 : v.1 = 0 := (Int.mul_eq_zero.mp (hs.symm.trans h)).resolve_left (by omega)
      have hlt := (hv.alpha_zero hv0).2
      have hOne : (1 : Int) ≤ C := by omega
      have hge := Int.mul_le_mul_of_nonneg_right hOne (Int.le_of_lt hS)
      rw [(hu.beta_zero h).1] at hw
      rw [Int.one_mul, hw] at hge
      omega
    · omega
  have hbv : 0 < v.2.1 := by
    have hbv := hv.beta_nonnegative
    by_cases h : v.2.1 = 0
    · have hu0 : u.1 = 0 := (Int.mul_eq_zero.mp (hw.trans h)).resolve_left (by omega)
      have hlt := (hu.alpha_zero hu0).2
      have hOne : (1 : Int) ≤ H := by omega
      have hge := Int.mul_le_mul_of_nonneg_right hOne (Int.le_of_lt hS)
      rw [(hv.beta_zero h).1] at hs
      rw [Int.one_mul, ← hs] at hge
      omega
    · omega
  have hau : 0 < u.1 := by
    by_cases h : 0 < u.1
    · exact h
    · have hn := Int.mul_le_mul_of_nonneg_left (show u.1 ≤ 0 by omega) (Int.le_of_lt hCi)
      rw [hw, Int.mul_zero] at hn
      omega
  have hav : 0 < v.1 := by
    by_cases h : 0 < v.1
    · exact h
    · have hn := Int.mul_le_mul_of_nonneg_left (show v.1 ≤ 0 by omega) (Int.le_of_lt hHi)
      rw [← hs, Int.mul_zero] at hn
      omega
  exact ⟨hau, hbu, hav, hbv⟩

/-- Comparison of the `a` coefficients rules out any cross-group collision.
One strict contribution suffices, from either forest or either group. -/
theorem two_groups_cross_ne {S : Int} {C H D J : Nat} {u v : ForkForm}
    (hS : 0 < S) (hC : 0 < C) (hH : 0 < H)
    (hu : GroupEndpointShape S u) (hv : GroupEndpointShape S v)
    (hleft : 0 < u.1 → 0 < u.2.1 → u.2.2 ≤ 0)
    (hright : 0 < v.1 → 0 < v.2.1 → 0 ≤ v.2.2)
    (hstrict : 0 < D ∨ 0 < J ∨ (0 < u.1 → 0 < u.2.1 → u.2.2 < 0) ∨
      (0 < v.1 → 0 < v.2.1 → 0 < v.2.2)) :
    firstGroupForm C D u ≠ secondGroupForm H J v := by
  intro he
  obtain ⟨ha, hb, hc, hd⟩ := overlap_endpoint_coefficients hS hC hH hu hv he
  have he' := (Prod.mk.inj (Prod.mk.inj he).2).2
  change -(D : Int) * u.1 + u.2.2 = (J : Int) * v.1 + v.2.2 at he'
  have hDn := Int.mul_le_mul_of_nonneg_right (show -(D : Int) ≤ 0 by omega) (Int.le_of_lt ha)
  have hJp := Int.mul_nonneg (show 0 ≤ (J : Int) by omega) (Int.le_of_lt hc)
  simp only [Int.zero_mul] at hDn
  have hl := hleft ha hb
  have hr := hright hc hd
  rcases hstrict with hD | hJ | hs | hs
  · have hneg := Int.mul_lt_mul_of_pos_right (show -(D : Int) < 0 by omega) ha
    simp only [Int.zero_mul] at hneg
    omega
  · have hpos := Int.mul_pos (show 0 < (J : Int) by omega) hc
    omega
  · have hl' := hs ha hb
    omega
  · have hr' := hs hc hd
    omega

theorem first_group_ne_first_forest {S : Int} {C D : Nat} {u : ForkForm} {v : Coeff}
    (hS : 0 < S) (hu : GroupEndpointShape S u) (hv : v ≠ (C, D)) :
    firstGroupForm C D u ≠ forestForm true S v := by
  intro he
  obtain ⟨hw, hs'⟩ := Prod.mk.inj he
  obtain ⟨hs, ha⟩ := Prod.mk.inj hs'
  have hu₀ := hu.beta_zero hs
  change (C : Int) * u.1 = S * v.1 at hw
  change -(D : Int) * u.1 + u.2.2 = -(S * v.2) at ha
  rw [hu₀.1] at hw ha
  rw [hu₀.2, Int.add_zero] at ha
  have hC : S * ((C : Int) - v.1) = 0 := by grind
  have hD : S * ((D : Int) - v.2) = 0 := by grind
  have h₁ := (Int.mul_eq_zero.mp hC).resolve_left (by omega)
  have h₂ := (Int.mul_eq_zero.mp hD).resolve_left (by omega)
  exact hv (Prod.ext (by omega) (by omega))

theorem first_group_ne_second_forest {S : Int} {C D : Nat} {u : ForkForm} {v : Coeff}
    (hS : 0 < S) (hC : 0 < C) (hu : GroupEndpointShape S u) (hv : 0 < v.1) :
    firstGroupForm C D u ≠ forestForm false S v := by
  intro he
  obtain ⟨hw, hs'⟩ := Prod.mk.inj he
  have hs := (Prod.mk.inj hs').1
  change (C : Int) * u.1 = 0 at hw
  change u.2.1 = S * v.1 at hs
  have h₀ := (Int.mul_eq_zero.mp hw).resolve_left (by omega)
  have hlt := (hu.alpha_zero h₀).2
  have hge := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (v.1 : Int) by omega) (Int.le_of_lt hS)
  rw [Int.mul_one, ← hs] at hge
  omega

theorem second_group_ne_first_forest {S : Int} {H J : Nat} {u : ForkForm} {v : Coeff}
    (hS : 0 < S) (hH : 0 < H) (hu : GroupEndpointShape S u) (hv : 0 < v.1) :
    secondGroupForm H J u ≠ forestForm true S v := by
  intro he
  obtain ⟨hw, hs'⟩ := Prod.mk.inj he
  have hs := (Prod.mk.inj hs').1
  change (H : Int) * u.1 = 0 at hs
  change u.2.1 = S * v.1 at hw
  have h₀ := (Int.mul_eq_zero.mp hs).resolve_left (by omega)
  have hlt := (hu.alpha_zero h₀).2
  have hge := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (v.1 : Int) by omega) (Int.le_of_lt hS)
  rw [Int.mul_one, ← hw] at hge
  omega

theorem second_group_ne_second_forest {S : Int} {H J : Nat} {u : ForkForm} {v : Coeff}
    (hS : 0 < S) (hu : GroupEndpointShape S u) (hv : v ≠ (H, J)) :
    secondGroupForm H J u ≠ forestForm false S v := by
  intro he
  obtain ⟨hw, hs'⟩ := Prod.mk.inj he
  obtain ⟨hs, ha⟩ := Prod.mk.inj hs'
  have hu₀ := hu.beta_zero hw
  change (H : Int) * u.1 = S * v.1 at hs
  change (J : Int) * u.1 + u.2.2 = S * v.2 at ha
  rw [hu₀.1] at hs ha
  rw [hu₀.2, Int.add_zero] at ha
  have hH : S * ((H : Int) - v.1) = 0 := by grind
  have hJ : S * ((J : Int) - v.2) = 0 := by grind
  have h₁ := (Int.mul_eq_zero.mp hH).resolve_left (by omega)
  have h₂ := (Int.mul_eq_zero.mp hJ).resolve_left (by omega)
  exact hv (Prod.ext (by omega) (by omega))

/-! A group of one or two rooted trees. -/

structure GroupPlan where
  two : Bool
  first : List Coeff
  second : List Coeff
  firstValid : EarlierParents [root] start first
  secondValid : EarlierParents [root] start second
  oneTree : two = false → second = []
  nonempty : first ++ second ≠ []

structure RawRow where
  coeff : Coeff
  offset : Int

def transplant (x u : Coeff) : Coeff := (x.1 * u.1, x.2 * u.1 + u.2)

theorem transplant_add (x u v : Coeff) :
    transplant x (plus u v) = plus (transplant x u) (transplant x v) := by
  apply Prod.ext <;> simp [transplant, plus] <;> grind

theorem transplant_start (x : Coeff) : transplant x start = x := by simp [transplant, start]

theorem transplant_root (x : Coeff) : transplant x root = root := by simp [transplant, root]

theorem earlier_parents_map (f : Coeff → Coeff) (hf : ∀ u v, f (plus u v) = plus (f u) (f v))
    (assigned : List Coeff) (input : Coeff) (shifts : List Coeff)
    (h : EarlierParents assigned input shifts) :
    EarlierParents (assigned.map f) (f input) (shifts.map f) := by
  induction shifts generalizing assigned input with
  | nil => trivial
  | cons a rest ih =>
    rcases h with ⟨ha, hr⟩
    rw [List.map_cons]
    refine ⟨List.mem_map_of_mem ha, ?_⟩
    rw [← hf]
    exact ih (input :: assigned) (plus input a) hr

theorem earlier_parents_mono {small large : List Coeff} {input : Coeff} {shifts : List Coeff}
    (hincl : ∀ u ∈ small, u ∈ large) (h : EarlierParents small input shifts) :
    EarlierParents large input shifts := by
  induction shifts generalizing small large input with
  | nil => trivial
  | cons a rest ih =>
    rcases h with ⟨ha, hr⟩
    refine ⟨hincl a ha, ih ?_ hr⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hincl _ hu)

def GroupPlan.x (g : GroupPlan) : Coeff := output plus start g.first
def GroupPlan.z (g : GroupPlan) : Coeff := output plus start g.second
def GroupPlan.terminal (g : GroupPlan) : Coeff := transplant g.x g.z

def sideSign (firstSide : Bool) : Int := if firstSide then 1 else -1

def GroupPlan.epsilon (g : GroupPlan) (firstSide : Bool) : Int :=
  if g.two then sideSign firstSide else 0

def GroupPlan.projectionShifts (g : GroupPlan) : List Coeff :=
  g.first ++ g.second.map (transplant g.x)

theorem GroupPlan.projection_valid (g : GroupPlan) :
    EarlierParents [root] start g.projectionShifts := by
  unfold GroupPlan.projectionShifts
  apply earlier_parents_append _ _ _ _ g.firstValid
  have hm := earlier_parents_map (transplant g.x) (transplant_add g.x) [root] start g.second g.secondValid
  rw [transplant_start] at hm
  simp only [List.map_cons, List.map_nil, transplant_root] at hm
  apply earlier_parents_mono _ hm
  intro u hu
  exact List.mem_append_right _ hu

theorem GroupPlan.projection_nonempty (g : GroupPlan) : g.projectionShifts ≠ [] := by
  intro h
  obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.mp h
  have h₃ : g.second = [] := by simpa using h₂
  exact g.nonempty (by simp [h₁, h₃])

theorem GroupPlan.projection_terminal (g : GroupPlan) :
    output plus start g.projectionShifts = g.terminal := by
  rw [GroupPlan.projectionShifts, chain_output_append]
  have h := map_chain_output plus plus (transplant g.x) (transplant_add g.x) start g.second
  rw [transplant_start] at h
  exact h

def rawFirst (u : Coeff) : RawRow := ⟨u, 0⟩

def rawSecond (x : Coeff) (eps : Int) (u : Coeff) : RawRow :=
  ⟨transplant x u, eps * u.2⟩

def GroupPlan.roots (g : GroupPlan) (firstSide : Bool) : List RawRow :=
  if g.two then [rawFirst root, rawSecond g.x (g.epsilon firstSide) root] else [rawFirst root]

def GroupPlan.chainRows (g : GroupPlan) (firstSide : Bool) : List RawRow :=
  (labels plus start g.first).map rawFirst ++
    (labels plus start g.second).map (rawSecond g.x (g.epsilon firstSide))

def GroupPlan.rows (g : GroupPlan) (firstSide : Bool) : List RawRow := g.roots firstSide ++ g.chainRows firstSide

def GroupPlan.rawTerminal (g : GroupPlan) (firstSide : Bool) : RawRow := rawSecond g.x (g.epsilon firstSide) g.z

/-- Numerators after substituting `Q = (Z - A W - e f a) / B`. -/
def solveGroup (terminal row : RawRow) : ForkForm :=
  let w := solved terminal.coeff row.coeff
  (w.1, w.2, (terminal.coeff.2 : Int) * row.offset - terminal.offset * (row.coeff.2 : Int))

theorem GroupPlan.chain_projection (g : GroupPlan) (firstSide : Bool) :
    (g.chainRows firstSide).map RawRow.coeff = labels plus start g.projectionShifts := by
  have hm := map_chain_labels plus plus (transplant g.x) (transplant_add g.x) start g.second
  rw [transplant_start] at hm
  unfold GroupPlan.chainRows GroupPlan.projectionShifts
  rw [chain_labels_append]
  simp [rawFirst, rawSecond, Function.comp_def, ← hm]
  rfl

theorem GroupPlan.row_projected_mem (g : GroupPlan) (firstSide : Bool) {row : RawRow}
    (h : row ∈ g.rows firstSide) : row.coeff ∈ root :: labels plus start g.projectionShifts := by
  rcases List.mem_append.mp h with hr | hc
  · unfold GroupPlan.roots at hr
    split at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [rawFirst, rawSecond, transplant_root]
    · rw [List.mem_singleton] at hr
      rw [hr]
      simp [rawFirst]
  · exact List.mem_cons_of_mem _ (g.chain_projection firstSide ▸ List.mem_map_of_mem hc)

theorem GroupPlan.row_cases (g : GroupPlan) (firstSide : Bool) {row : RawRow}
    (hr : row ∈ g.rows firstSide) :
    (∃ u, row = rawFirst u) ∨ (∃ u, row = rawSecond g.x (g.epsilon firstSide) u) := by
  rcases List.mem_append.mp hr with hr | hr
  · unfold GroupPlan.roots at hr
    split at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact hr.elim (fun h => Or.inl ⟨root, h⟩) (fun h => Or.inr ⟨root, h⟩)
    · exact Or.inl ⟨root, List.mem_singleton.mp hr⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨u, _, he⟩ := List.mem_map.mp hr
      exact Or.inl ⟨u, he.symm⟩
    · obtain ⟨u, _, he⟩ := List.mem_map.mp hr
      exact Or.inr ⟨u, he.symm⟩

theorem GroupPlan.coeff_positive (g : GroupPlan) : 0 < g.terminal.1 ∧ 0 < g.terminal.2 := by
  cases h : g.projectionShifts with
  | nil => exact False.elim (g.projection_nonempty h)
  | cons a rest =>
    have hv := g.projection_valid
    rw [h] at hv
    obtain ⟨ha, hb, _, _⟩ := fixed_chain_data hv
    rw [← h, g.projection_terminal] at ha hb
    exact ⟨ha, hb⟩

theorem GroupPlan.endpoint_shape (g : GroupPlan) (firstSide : Bool) {row : RawRow}
    (h : row ∈ g.rows firstSide) :
    GroupEndpointShape (g.terminal.2 : Int) (solveGroup (g.rawTerminal firstSide) row) := by
  have hp := g.row_projected_mem firstSide h
  have hValid := g.projection_valid
  have hEnd := g.projection_terminal
  cases hsh : g.projectionShifts with
  | nil => exact False.elim (g.projection_nonempty hsh)
  | cons a rest =>
    rw [hsh] at hp hValid hEnd
    obtain ⟨_, _, hData⟩ := fixed_chain_endpoints hValid
    rw [hEnd] at hData
    obtain ⟨_, hβ, _, hZeroβ, hZeroα⟩ := hData row.coeff hp
    refine ⟨hβ, ?_, hZeroα⟩
    intro hzero
    refine ⟨hZeroβ hzero, ?_⟩
    have hzero' : row.coeff.2 = 0 := by change (row.coeff.2 : Int) = 0 at hzero; omega
    have hρ : row.offset = 0 := by
      rcases g.row_cases firstSide h with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rfl
      · change g.x.2 * u.1 + u.2 = 0 at hzero'
        have hu : u.2 = 0 := by omega
        simp [rawSecond, hu]
    simp [solveGroup, hρ, hzero']

theorem solve_first_rho (x z u : Coeff) (eps : Int) :
    (solveGroup (rawSecond x eps z) (rawFirst u)).2.2 = -eps * z.2 * u.2 := by
  simp only [solveGroup, rawSecond, rawFirst, Int.mul_zero, Int.zero_sub]
  grind

/-- In the second tree, eliminating the shared root coordinate gives
`c * rho = -epsilon * d * alpha`, avoiding division in the checker. -/
theorem solve_second_rho (x z u : Coeff) (eps : Int) :
    (x.1 : Int) * (solveGroup (rawSecond x eps z) (rawSecond x eps u)).2.2 =
      -eps * x.2 * (solveGroup (rawSecond x eps z) (rawSecond x eps u)).1 := by
  simp only [solveGroup, rawSecond, transplant, solved, Int.natCast_add, Int.natCast_mul]
  grind

theorem first_coeff_positive_of_output (shifts : List Coeff) : 0 < (output plus start shifts).1 :=
  forest_output_positive_input shifts

theorem second_coeff_positive_of_nonempty (shifts : List Coeff)
    (hv : EarlierParents [root] start shifts) (hn : shifts ≠ []) : 0 < (output plus start shifts).2 := by
  cases shifts with
  | nil => exact False.elim (hn rfl)
  | cons a rest => exact (fixed_chain_data hv).2.1

theorem solve_group_injective {terminal u v : RawRow} (hB : 0 < terminal.coeff.2)
    (h : solveGroup terminal u = solveGroup terminal v) : u = v := by
  obtain ⟨hα, hrem⟩ := Prod.mk.inj h
  obtain ⟨hβ, hρ⟩ := Prod.mk.inj hrem
  have hc : u.coeff = v.coeff := solved_injective hB (Prod.ext hα hβ)
  have hq : (terminal.coeff.2 : Int) * (u.offset - v.offset) = 0 := by
    change (terminal.coeff.2 : Int) * u.offset - terminal.offset * (u.coeff.2 : Int) =
      (terminal.coeff.2 : Int) * v.offset - terminal.offset * (v.coeff.2 : Int) at hρ
    rw [hc] at hρ
    grind
  have hh := (Int.mul_eq_zero.mp hq).resolve_left (by omega)
  have he : u.offset = v.offset := by omega
  cases u
  cases v
  cases hc
  cases he
  rfl

theorem GroupPlan.raw_rows_nodup (g : GroupPlan) (firstSide : Bool) : (g.rows firstSide).Nodup := by
  have hfull := List.nodup_append.mp (rooted_trace_nodup g.projectionShifts g.projection_valid)
  have hbase := List.nodup_cons.mp hfull.1
  rw [GroupPlan.rows, List.nodup_append]
  have hchain : (g.chainRows firstSide).Nodup := by
    have hm : ((g.chainRows firstSide).map RawRow.coeff).Nodup := by
      rw [g.chain_projection firstSide]
      exact hbase.2
    exact List.Pairwise.of_map RawRow.coeff (fun _ _ h he => h (congrArg RawRow.coeff he)) hm
  refine ⟨?_, hchain, ?_⟩
  · unfold GroupPlan.roots
    split
    · rename_i ht
      rw [List.nodup_cons]
      refine ⟨?_, by simp⟩
      intro he
      have h := congrArg RawRow.offset (List.mem_singleton.mp he)
      simp [rawFirst, rawSecond, GroupPlan.epsilon, ht, sideSign, root] at h
      cases firstSide <;> simp_all
    · simp
  · intro u hu v hv he
    have hroot : u.coeff = root := by
      unfold GroupPlan.roots at hu
      split at hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [rawFirst, rawSecond, transplant_root]
      · rw [List.mem_singleton] at hu
        simp [hu, rawFirst]
    have hmem := List.mem_map_of_mem (f := RawRow.coeff) hv
    rw [g.chain_projection firstSide, ← he, hroot] at hmem
    exact hbase.1 hmem

theorem GroupPlan.solved_rows_nodup (g : GroupPlan) (firstSide : Bool) :
    ((g.rows firstSide).map (solveGroup (g.rawTerminal firstSide))).Nodup :=
  (g.raw_rows_nodup firstSide).map _
    (fun _ _ hne he => hne (solve_group_injective g.coeff_positive.2 he))

theorem sign_epsilon (g : GroupPlan) (firstSide : Bool) :
    sideSign firstSide * (-g.epsilon firstSide) = -(if g.two then (1 : Int) else 0) := by
  cases h : g.two <;> cases firstSide <;> simp [GroupPlan.epsilon, sideSign, h]

/-- The first group has nonpositive offset and the second nonnegative offset
for a label with both endpoint coefficients positive. Both trees being
nontrivial forces the respective inequality to be strict. -/
theorem GroupPlan.signed_offset (g : GroupPlan) (firstSide : Bool) {row : RawRow}
    (hr : row ∈ g.rows firstSide)
    (ha : 0 < (solveGroup (g.rawTerminal firstSide) row).1)
    (hb : 0 < (solveGroup (g.rawTerminal firstSide) row).2.1) :
    let rho := sideSign firstSide * (solveGroup (g.rawTerminal firstSide) row).2.2
    rho ≤ 0 ∧ (g.first ≠ [] → g.second ≠ [] → rho < 0) := by
  let m : Int := if g.two then 1 else 0
  have hnorm := sign_epsilon g firstSide
  change sideSign firstSide * (-g.epsilon firstSide) = -m at hnorm
  have hm : 0 ≤ m := by simp [m]; split <;> omega
  have hmOne (h : g.second ≠ []) : m = 1 := by
    have ht : g.two = true := by
      cases ht : g.two
      · exact False.elim (h (g.oneTree ht))
      · rfl
    simp [m, ht]
  rcases g.row_cases firstSide hr with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have hcalc : sideSign firstSide * (solveGroup (g.rawTerminal firstSide) (rawFirst u)).2.2 =
        -(m * (g.z.2 : Int) * u.2) := by
      rw [GroupPlan.rawTerminal, solve_first_rho]
      grind
    rw [hcalc]
    refine ⟨?_, ?_⟩
    · have hprod := Int.mul_nonneg (Int.mul_nonneg hm (show 0 ≤ (g.z.2 : Int) by omega))
        (show 0 ≤ (u.2 : Int) by omega)
      omega
    · intro _ hs
      have hz : 0 < (g.z.2 : Int) := Int.natCast_pos.mpr (second_coeff_positive_of_nonempty _ g.secondValid hs)
      have hu : 0 < (u.2 : Int) := hb
      rw [hmOne hs, Int.one_mul]
      have hprod := Int.mul_pos hz hu
      omega
  · let form := solveGroup (g.rawTerminal firstSide) (rawSecond g.x (g.epsilon firstSide) u)
    change 0 < form.1 at ha
    have hx : 0 < (g.x.1 : Int) := Int.natCast_pos.mpr (first_coeff_positive_of_output g.first)
    have hrho : (g.x.1 : Int) * form.2.2 = -g.epsilon firstSide * g.x.2 * form.1 :=
      solve_second_rho g.x g.z u (g.epsilon firstSide)
    have hcalc : (g.x.1 : Int) * (sideSign firstSide * form.2.2) = -(m * (g.x.2 : Int) * form.1) := by
      grind
    change sideSign firstSide * form.2.2 ≤ 0 ∧
      (g.first ≠ [] → g.second ≠ [] → sideSign firstSide * form.2.2 < 0)
    refine ⟨?_, ?_⟩
    · by_cases h : sideSign firstSide * form.2.2 ≤ 0
      · exact h
      · have hp := Int.mul_pos hx (show 0 < sideSign firstSide * form.2.2 by omega)
        have hnonneg := Int.mul_nonneg (Int.mul_nonneg hm (show 0 ≤ (g.x.2 : Int) by omega))
          (Int.le_of_lt ha)
        rw [hcalc] at hp
        omega
    · intro hs ht
      by_cases h : sideSign firstSide * form.2.2 < 0
      · exact h
      · have hn := Int.mul_nonneg (Int.le_of_lt hx) (show 0 ≤ sideSign firstSide * form.2.2 by omega)
        have hDx : 0 < (g.x.2 : Int) := Int.natCast_pos.mpr (second_coeff_positive_of_nonempty _ g.firstValid hs)
        have hp := Int.mul_pos hDx ha
        rw [hcalc, hmOne ht, Int.one_mul] at hn
        omega

theorem endpoint_shape_scale {S f : Int} {u : ForkForm} (hf : 0 < f)
    (h : GroupEndpointShape S u) : GroupEndpointShape (f * S) (forkScale f u) := by
  have cancel {x : Int} (hz : f * x = 0) : x = 0 :=
    (Int.mul_eq_zero.mp hz).resolve_left (by omega)
  refine ⟨Int.mul_nonneg (Int.le_of_lt hf) h.beta_nonnegative, ?_, ?_⟩
  · intro hz
    have he := h.beta_zero (cancel hz)
    simp [forkScale, he.1, he.2]
  · intro hz
    have he := h.alpha_zero (cancel hz)
    exact ⟨Int.mul_pos hf he.1, Int.mul_lt_mul_of_pos_left he.2 hf⟩

theorem first_group_form_injective {C D : Nat} (hC : 0 < C) {u v : ForkForm}
    (h : firstGroupForm C D u = firstGroupForm C D v) : u = v := by
  obtain ⟨hT, hre⟩ := Prod.mk.inj h
  obtain ⟨ht, hA⟩ := Prod.mk.inj hre
  have hz : (C : Int) * (u.1 - v.1) = 0 := by grind
  have hu : u.1 = v.1 := by
    have h' := (Int.mul_eq_zero.mp hz).resolve_left (by omega)
    omega
  rw [hu] at hA
  exact Prod.ext hu (Prod.ext ht (by omega))

theorem second_group_form_injective {H J : Nat} (hH : 0 < H) {u v : ForkForm}
    (h : secondGroupForm H J u = secondGroupForm H J v) : u = v := by
  obtain ⟨hT, hre⟩ := Prod.mk.inj h
  obtain ⟨ht, hA⟩ := Prod.mk.inj hre
  have hz : (H : Int) * (u.1 - v.1) = 0 := by grind
  have hu : u.1 = v.1 := by
    have h' := (Int.mul_eq_zero.mp hz).resolve_left (by omega)
    omega
  rw [hu] at hA
  exact Prod.ext hu (Prod.ext hT (by omega))

theorem GroupPlan.scaled_shape (g : GroupPlan) (side : Bool) {factor : Int}
    (hf : 0 < factor) {u : RawRow} (hu : u ∈ g.rows side) :
    GroupEndpointShape (factor * g.terminal.2) (forkScale factor (solveGroup (g.rawTerminal side) u)) :=
  endpoint_shape_scale hf (g.endpoint_shape side hu)

theorem GroupPlan.scaled_signed_offset (g : GroupPlan) (side : Bool) {factor : Int}
    (hf : 0 < factor) {u : RawRow} (hu : u ∈ g.rows side)
    (ha : 0 < (forkScale factor (solveGroup (g.rawTerminal side) u)).1)
    (hb : 0 < (forkScale factor (solveGroup (g.rawTerminal side) u)).2.1) :
    let rho := sideSign side * (forkScale factor (solveGroup (g.rawTerminal side) u)).2.2
    rho ≤ 0 ∧ (g.first ≠ [] → g.second ≠ [] → rho < 0) := by
  let r := solveGroup (g.rawTerminal side) u
  have h_pos {x : Int} (hx : 0 < factor * x) : 0 < x := by
    by_cases hz : 0 < x
    · exact hz
    · have hn := Int.mul_le_mul_of_nonneg_left (show x ≤ 0 by omega) (Int.le_of_lt hf)
      rw [Int.mul_zero] at hn
      omega
  have ha' : 0 < r.1 := h_pos ha
  have hb' : 0 < r.2.1 := h_pos hb
  obtain ⟨hρ, his⟩ := g.signed_offset side hu ha' hb'
  have he : sideSign side * (forkScale factor r).2.2 = factor * (sideSign side * r.2.2) := by
    simp [forkScale]; grind
  change sideSign side * (forkScale factor r).2.2 ≤ 0 ∧
    (g.first ≠ [] → g.second ≠ [] → sideSign side * (forkScale factor r).2.2 < 0)
  rw [he]
  refine ⟨?_, ?_⟩
  · have hh := Int.mul_le_mul_of_nonneg_left hρ (Int.le_of_lt hf)
    simpa using hh
  · intro h₁ h₂
    have hh := Int.mul_lt_mul_of_pos_left (his h₁ h₂) hf
    simpa using hh

structure ForestPlan where
  multiples : List Nat
  shifts : List Coeff
  positive : ∀ m ∈ multiples, 0 < m
  valid : EarlierParents (forestParents multiples) start shifts

def ForestPlan.terminal (f : ForestPlan) : Coeff := output plus start f.shifts
def ForestPlan.rows (f : ForestPlan) : List Coeff := labels plus start f.shifts

theorem ForestPlan.row_data (f : ForestPlan) : f.rows.Nodup ∧
    (∀ r ∈ f.rows, r ≠ f.terminal ∧ 0 < r.1) ∧ 0 < f.terminal.1 ∧
    (f.shifts ≠ [] → 0 < f.terminal.2) := by
  obtain ⟨hnd, hpos, hSecond⟩ := forest_trace_data f.multiples f.shifts f.positive f.valid
  have hf : (f.rows ++ [f.terminal]).Nodup := hnd
  obtain ⟨hRows, _, hSep⟩ := List.nodup_append.mp hf
  exact ⟨hRows, fun r hr => ⟨hSep _ hr _ (by simp), hpos _ (List.mem_append_left _ hr)⟩,
    hpos _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), hSecond⟩

structure TwoChainPlan where
  eForest : ForestPlan
  fForest : ForestPlan
  firstGroup : GroupPlan
  secondGroup : GroupPlan
  strict : eForest.shifts ≠ [] ∨ fForest.shifts ≠ [] ∨
    (firstGroup.first ≠ [] ∧ firstGroup.second ≠ []) ∨ (secondGroup.first ≠ [] ∧ secondGroup.second ≠ [])

def TwoChainPlan.scale (plan : TwoChainPlan) : Int :=
  (plan.firstGroup.terminal.2 : Int) * plan.secondGroup.terminal.2

def TwoChainPlan.firstNumerator (plan : TwoChainPlan) (u : RawRow) : ForkForm :=
  forkScale plan.secondGroup.terminal.2 (solveGroup (plan.firstGroup.rawTerminal true) u)

def TwoChainPlan.secondNumerator (plan : TwoChainPlan) (u : RawRow) : ForkForm :=
  forkScale plan.firstGroup.terminal.2 (solveGroup (plan.secondGroup.rawTerminal false) u)

def TwoChainPlan.firstForm (plan : TwoChainPlan) (u : RawRow) : ForkForm :=
  firstGroupForm plan.eForest.terminal.1 plan.eForest.terminal.2 (plan.firstNumerator u)

def TwoChainPlan.secondForm (plan : TwoChainPlan) (u : RawRow) : ForkForm :=
  secondGroupForm plan.fForest.terminal.1 plan.fForest.terminal.2 (plan.secondNumerator u)

def TwoChainPlan.forms (plan : TwoChainPlan) : List ForkForm :=
  plan.eForest.rows.map (forestForm true plan.scale) ++
    ((plan.firstGroup.rows true).map plan.firstForm ++
      (plan.fForest.rows.map (forestForm false plan.scale) ++ (plan.secondGroup.rows false).map plan.secondForm))

theorem TwoChainPlan.scale_positive (plan : TwoChainPlan) : 0 < plan.scale :=
  Int.mul_pos (Int.natCast_pos.mpr plan.firstGroup.coeff_positive.2)
    (Int.natCast_pos.mpr plan.secondGroup.coeff_positive.2)

theorem TwoChainPlan.first_shape (plan : TwoChainPlan) {u : RawRow} (hu : u ∈ plan.firstGroup.rows true) :
    GroupEndpointShape plan.scale (plan.firstNumerator u) := by
  have h := plan.firstGroup.scaled_shape true (Int.natCast_pos.mpr plan.secondGroup.coeff_positive.2) hu
  simpa only [TwoChainPlan.scale, TwoChainPlan.firstNumerator, Int.mul_comm] using h

theorem TwoChainPlan.second_shape (plan : TwoChainPlan) {u : RawRow} (hu : u ∈ plan.secondGroup.rows false) :
    GroupEndpointShape plan.scale (plan.secondNumerator u) :=
  plan.secondGroup.scaled_shape false (Int.natCast_pos.mpr plan.firstGroup.coeff_positive.2) hu

theorem TwoChainPlan.group_separation (plan : TwoChainPlan) {u v : RawRow}
    (hu : u ∈ plan.firstGroup.rows true) (hv : v ∈ plan.secondGroup.rows false) : plan.firstForm u ≠ plan.secondForm v := by
  have hleft (ha : 0 < (plan.firstNumerator u).1) (hb : 0 < (plan.firstNumerator u).2.1) :=
    plan.firstGroup.scaled_signed_offset true (Int.natCast_pos.mpr plan.secondGroup.coeff_positive.2) hu ha hb
  have hright (ha : 0 < (plan.secondNumerator v).1) (hb : 0 < (plan.secondNumerator v).2.1) :=
    plan.secondGroup.scaled_signed_offset false (Int.natCast_pos.mpr plan.firstGroup.coeff_positive.2) hv ha hb
  apply two_groups_cross_ne plan.scale_positive plan.eForest.row_data.2.2.1 plan.fForest.row_data.2.2.1
    (plan.first_shape hu) (plan.second_shape hv)
  · intro ha hb
    simpa [sideSign, TwoChainPlan.firstNumerator] using (hleft ha hb).1
  · intro ha hb
    have h := (hright ha hb).1
    simp [sideSign] at h
    exact h
  · rcases plan.strict with hE | hF | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (plan.eForest.row_data.2.2.2 hE)
    · exact Or.inr (Or.inl (plan.fForest.row_data.2.2.2 hF))
    · refine Or.inr (Or.inr (Or.inl ?_))
      intro ha hb
      simpa [sideSign, TwoChainPlan.firstNumerator] using (hleft ha hb).2 h₁ h₂
    · refine Or.inr (Or.inr (Or.inr ?_))
      intro ha hb
      have h := (hright ha hb).2 h₁ h₂
      simp [sideSign] at h
      exact h

/-- At the common positive scale all four blocks give distinct labels, and
every new label has a nonzero coordinate away from the old `a`-axis. -/
theorem TwoChainPlan.forms_data (plan : TwoChainPlan) : plan.forms.Nodup ∧
    ∀ u ∈ plan.forms, u.1 ≠ 0 ∨ u.2.1 ≠ 0 := by
  let e := plan.eForest
  let f := plan.fForest
  let g₁ := plan.firstGroup
  let g₂ := plan.secondGroup
  let S := plan.scale
  have hS := plan.scale_positive
  obtain ⟨heND, heRows, hePos, _⟩ := e.row_data
  obtain ⟨hfND, hfRows, hfPos, _⟩ := f.row_data
  have heInj {u v : Coeff} (h : forestForm true S u = forestForm true S v) : u = v :=
    forest_form_injective hS h
  have hfInj {u v : Coeff} (h : forestForm false S u = forestForm false S v) : u = v :=
    forest_form_injective hS h
  have hg₁Inj {u v : RawRow} (h : plan.firstForm u = plan.firstForm v) : u = v :=
    solve_group_injective g₁.coeff_positive.2
      (fork_scale_injective (Int.natCast_pos.mpr g₂.coeff_positive.2) (first_group_form_injective hePos h))
  have hg₂Inj {u v : RawRow} (h : plan.secondForm u = plan.secondForm v) : u = v :=
    solve_group_injective g₂.coeff_positive.2
      (fork_scale_injective (Int.natCast_pos.mpr g₁.coeff_positive.2) (second_group_form_injective hfPos h))
  change (e.rows.map (forestForm true S) ++ ((g₁.rows true).map plan.firstForm ++
    (f.rows.map (forestForm false S) ++ (g₂.rows false).map plan.secondForm))).Nodup ∧ _
  constructor
  · rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨list_nodup_map_on heND (fun _ _ _ _ h => heInj h),
      ⟨list_nodup_map_on (g₁.raw_rows_nodup true) (fun _ _ _ _ h => hg₁Inj h),
        ⟨list_nodup_map_on hfND (fun _ _ _ _ h => hfInj h),
          list_nodup_map_on (g₂.raw_rows_nodup false) (fun _ _ _ _ h => hg₂Inj h), ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      exact second_group_ne_second_forest hS (plan.second_shape hv) (hfRows u hu).1 he.symm
    · intro a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact first_group_ne_second_forest hS hePos (plan.first_shape hu) (hfRows v hv).2 he
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact plan.group_separation hu hv he
    · intro a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact first_group_ne_first_forest hS (plan.first_shape hv) (heRows u hu).1 he.symm
      · rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          have hEq := congrArg Prod.fst he
          change S * (u.1 : Int) = 0 at hEq
          have hp := Int.mul_pos hS (Int.natCast_pos.mpr (heRows u hu).2)
          exact (Int.ne_of_gt hp) hEq
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          exact second_group_ne_first_forest hS hfPos (plan.second_shape hv) (heRows u hu).2 he.symm
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      left
      exact Int.ne_of_gt (Int.mul_pos hS (Int.natCast_pos.mpr (heRows v hv).2))
    · rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        by_cases h : (plan.firstForm v).1 = 0
        · right
          change (e.terminal.1 : Int) * (plan.firstNumerator v).1 = 0 at h
          have hn := (Int.mul_eq_zero.mp h).resolve_left (by omega)
          exact Int.ne_of_gt ((plan.first_shape hv).alpha_zero hn).1
        · exact Or.inl h
      · rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          right
          exact Int.ne_of_gt (Int.mul_pos hS (Int.natCast_pos.mpr (hfRows v hv).2))
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          by_cases h : (plan.secondForm v).2.1 = 0
          · left
            change (f.terminal.1 : Int) * (plan.secondNumerator v).1 = 0 at h
            have hn := (Int.mul_eq_zero.mp h).resolve_left (by omega)
            exact Int.ne_of_gt ((plan.second_shape hv).alpha_zero hn).1
          · exact Or.inr h

/-! Connecting the solved forms back to the chain recurrences. -/

def rawAdd (u v : RawRow) : RawRow := ⟨plus u.coeff v.coeff, u.offset + v.offset⟩

def GroupPlan.rawShifts (g : GroupPlan) (firstSide : Bool) : List RawRow :=
  g.first.map rawFirst ++ g.second.map (rawSecond g.x (g.epsilon firstSide))

theorem raw_first_add (u v : Coeff) : rawFirst (plus u v) = rawAdd (rawFirst u) (rawFirst v) := rfl

theorem raw_second_add (x : Coeff) (eps : Int) (u v : Coeff) :
    rawSecond x eps (plus u v) = rawAdd (rawSecond x eps u) (rawSecond x eps v) := by
  simp only [rawSecond, rawAdd, transplant_add]
  simp [plus, Int.mul_add]

theorem raw_second_input (x : Coeff) (eps : Int) : rawSecond x eps start = rawFirst x := by
  simp only [rawSecond, transplant_start]
  simp [rawFirst, start]

theorem GroupPlan.raw_chain_output (g : GroupPlan) (side : Bool) :
    output rawAdd (rawFirst start) (g.rawShifts side) = g.rawTerminal side := by
  have h₁ := map_chain_output plus rawAdd rawFirst raw_first_add start g.first
  have h₂ := map_chain_output plus rawAdd (rawSecond g.x (g.epsilon side))
    (raw_second_add g.x (g.epsilon side)) start g.second
  rw [raw_second_input] at h₂
  rw [GroupPlan.rawShifts, chain_output_append, h₁, ← show g.x = output plus start g.first from rfl, h₂]
  rfl

theorem GroupPlan.raw_chain_labels (g : GroupPlan) (side : Bool) :
    labels rawAdd (rawFirst start) (g.rawShifts side) = g.chainRows side := by
  have h₁ := map_chain_output plus rawAdd rawFirst raw_first_add start g.first
  have h₁' := map_chain_labels plus rawAdd rawFirst raw_first_add start g.first
  have h₂ := map_chain_labels plus rawAdd (rawSecond g.x (g.epsilon side))
    (raw_second_add g.x (g.epsilon side)) start g.second
  rw [raw_second_input] at h₂
  rw [GroupPlan.rawShifts, chain_labels_append, h₁, h₁', ← show g.x = output plus start g.first from rfl, h₂]
  rfl

theorem solve_group_add (terminal u v : RawRow) :
    solveGroup terminal (rawAdd u v) = forkAdd (solveGroup terminal u) (solveGroup terminal v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [solveGroup, solved, rawAdd, forkAdd, plus] <;> grind

theorem first_group_form_add (C D : Nat) (u v : ForkForm) :
    firstGroupForm C D (forkAdd u v) = forkAdd (firstGroupForm C D u) (firstGroupForm C D v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [firstGroupForm, forkAdd] <;> grind

theorem second_group_form_add (H J : Nat) (u v : ForkForm) :
    secondGroupForm H J (forkAdd u v) = forkAdd (secondGroupForm H J u) (secondGroupForm H J v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [secondGroupForm, forkAdd] <;> grind

theorem forest_form_add (side : Bool) (S : Int) (u v : Coeff) :
    forestForm side S (plus u v) = forkAdd (forestForm side S u) (forestForm side S v) := by
  cases side <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [forestForm, forkAdd, plus] <;> grind

theorem TwoChainPlan.first_form_add (plan : TwoChainPlan) (u v : RawRow) :
    plan.firstForm (rawAdd u v) = forkAdd (plan.firstForm u) (plan.firstForm v) := by
  simp only [TwoChainPlan.firstForm, TwoChainPlan.firstNumerator, solve_group_add, fork_scale_add,
    first_group_form_add]

theorem TwoChainPlan.second_form_add (plan : TwoChainPlan) (u v : RawRow) :
    plan.secondForm (rawAdd u v) = forkAdd (plan.secondForm u) (plan.secondForm v) := by
  simp only [TwoChainPlan.secondForm, TwoChainPlan.secondNumerator, solve_group_add, fork_scale_add,
    second_group_form_add]

theorem solved_group_input (terminal : RawRow) :
    solveGroup terminal (rawFirst start) = ((terminal.coeff.2 : Int), 0, 0) := by
  simp [solveGroup, solved, rawFirst, start]

theorem solved_group_output (terminal : RawRow) :
    solveGroup terminal terminal = (0, (terminal.coeff.2 : Int), 0) := by
  simp [solveGroup, solves_terminal, Int.mul_comm]

theorem TwoChainPlan.first_form_input (plan : TwoChainPlan) :
    plan.firstForm (rawFirst start) = forestForm true plan.scale plan.eForest.terminal := by
  unfold TwoChainPlan.firstForm TwoChainPlan.firstNumerator
  rw [solved_group_input]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [TwoChainPlan.scale, firstGroupForm, forestForm, forkScale, GroupPlan.rawTerminal,
      GroupPlan.terminal, rawSecond] <;> grind

theorem TwoChainPlan.first_form_output (plan : TwoChainPlan) :
    plan.firstForm (plan.firstGroup.rawTerminal true) = forestForm false plan.scale start := by
  unfold TwoChainPlan.firstForm TwoChainPlan.firstNumerator
  rw [solved_group_output]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [TwoChainPlan.scale, firstGroupForm, forestForm, forkScale, GroupPlan.rawTerminal,
      GroupPlan.terminal, rawSecond, start] <;> grind

theorem TwoChainPlan.second_form_input (plan : TwoChainPlan) :
    plan.secondForm (rawFirst start) = forestForm false plan.scale plan.fForest.terminal := by
  unfold TwoChainPlan.secondForm TwoChainPlan.secondNumerator
  rw [solved_group_input]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [TwoChainPlan.scale, secondGroupForm, forestForm, forkScale, GroupPlan.rawTerminal,
      GroupPlan.terminal, rawSecond] <;> grind

theorem TwoChainPlan.second_form_output (plan : TwoChainPlan) :
    plan.secondForm (plan.secondGroup.rawTerminal false) = forestForm true plan.scale start := by
  unfold TwoChainPlan.secondForm TwoChainPlan.secondNumerator
  rw [solved_group_output]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [TwoChainPlan.scale, secondGroupForm, forestForm, forkScale, GroupPlan.rawTerminal,
      GroupPlan.terminal, rawSecond, start] <;> grind

def axisForm (scale a : Int) : ForkForm := (0, 0, scale * a)

theorem solved_group_root_difference (g : GroupPlan) (side : Bool) :
    solveGroup (g.rawTerminal side) (rawSecond g.x (g.epsilon side) root) =
      forkAdd (solveGroup (g.rawTerminal side) (rawFirst root))
        (axisForm g.terminal.2 (g.epsilon side)) := by
  simp only [solveGroup, rawSecond, rawFirst, forkAdd, GroupPlan.rawTerminal,
    GroupPlan.terminal, transplant_root, axisForm]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [root] <;> grind

theorem TwoChainPlan.first_root_difference (plan : TwoChainPlan) (h : plan.firstGroup.two = true) :
    plan.firstForm (rawSecond plan.firstGroup.x (plan.firstGroup.epsilon true) root) =
      forkAdd (plan.firstForm (rawFirst root)) (axisForm plan.scale (sideSign true)) := by
  simp only [TwoChainPlan.firstForm, TwoChainPlan.firstNumerator, solved_group_root_difference,
    fork_scale_add, first_group_form_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [axisForm, firstGroupForm, forkScale, TwoChainPlan.scale, GroupPlan.epsilon, h, sideSign] <;> grind

theorem TwoChainPlan.second_root_difference (plan : TwoChainPlan) (h : plan.secondGroup.two = true) :
    plan.secondForm (rawSecond plan.secondGroup.x (plan.secondGroup.epsilon false) root) =
      forkAdd (plan.secondForm (rawFirst root)) (axisForm plan.scale (sideSign false)) := by
  simp only [TwoChainPlan.secondForm, TwoChainPlan.secondNumerator, solved_group_root_difference,
    fork_scale_add, second_group_form_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [axisForm, secondGroupForm, forkScale, TwoChainPlan.scale, GroupPlan.epsilon, h, sideSign] <;> grind

def GroupPlan.rootShifts (g : GroupPlan) (side : Bool) : List Int :=
  if g.two then [sideSign side, -sideSign side] else [0]

/-- A single root has a zero parent shift. In a two-tree group the two
opposite parent shifts interchange the root labels. -/
theorem GroupPlan.root_colours_perm (g : GroupPlan) (side : Bool) (S : Int) (lab : RawRow → ForkForm)
    (hdiff : g.two = true → lab (rawSecond g.x (g.epsilon side) root) =
      forkAdd (lab (rawFirst root)) (axisForm S (sideSign side))) :
    (List.zipWith forkAdd ((g.roots side).map lab) ((g.rootShifts side).map (axisForm S))).Perm
      ((g.roots side).map lab) := by
  cases h : g.two
  · simp [GroupPlan.roots, GroupPlan.rootShifts, h, forkAdd, axisForm]
  · simp only [GroupPlan.roots, GroupPlan.rootShifts, h, ite_true, List.map_cons, List.map_nil,
      List.zipWith_cons_cons]
    have hfirst := hdiff h
    have hsecond : forkAdd (lab (rawSecond g.x (g.epsilon side) root)) (axisForm S (-sideSign side)) =
        lab (rawFirst root) := by
      rw [hfirst]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [forkAdd, axisForm] <;> grind
    rw [← hfirst, hsecond]
    exact List.Perm.swap _ _ _

def TwoChainPlan.chainShifts (plan : TwoChainPlan) : List ForkForm :=
  plan.eForest.shifts.map (forestForm true plan.scale) ++
    ((plan.firstGroup.rawShifts true).map plan.firstForm ++
      (plan.fForest.shifts.map (forestForm false plan.scale) ++
        (plan.secondGroup.rawShifts false).map plan.secondForm))

def TwoChainPlan.input (plan : TwoChainPlan) : ForkForm := forestForm true plan.scale start

theorem TwoChainPlan.first_chain_output (plan : TwoChainPlan) :
    output forkAdd (plan.firstForm (rawFirst start)) ((plan.firstGroup.rawShifts true).map plan.firstForm) =
      forestForm false plan.scale start := by
  rw [map_chain_output rawAdd forkAdd _ plan.first_form_add, GroupPlan.raw_chain_output, plan.first_form_output]

theorem TwoChainPlan.second_chain_output (plan : TwoChainPlan) :
    output forkAdd (plan.secondForm (rawFirst start)) ((plan.secondGroup.rawShifts false).map plan.secondForm) =
      plan.input := by
  rw [map_chain_output rawAdd forkAdd _ plan.second_form_add, GroupPlan.raw_chain_output, plan.second_form_output]
  rfl

theorem TwoChainPlan.chain_closes (plan : TwoChainPlan) :
    output forkAdd plan.input plan.chainShifts = plan.input := by
  dsimp only [TwoChainPlan.chainShifts]
  rw [chain_output_append]
  have he := map_chain_output plus forkAdd (forestForm true plan.scale) (forest_form_add true plan.scale)
    start plan.eForest.shifts
  have hf := map_chain_output plus forkAdd (forestForm false plan.scale) (forest_form_add false plan.scale)
    start plan.fForest.shifts
  change output forkAdd plan.input (plan.eForest.shifts.map (forestForm true plan.scale)) =
    forestForm true plan.scale plan.eForest.terminal at he
  change _ = forestForm false plan.scale plan.fForest.terminal at hf
  rw [he, ← plan.first_form_input, chain_output_append, plan.first_chain_output, chain_output_append,
    hf, ← plan.second_form_input, plan.second_chain_output]

theorem TwoChainPlan.chain_labels (plan : TwoChainPlan) :
    labels forkAdd plan.input plan.chainShifts =
      plan.eForest.rows.map (forestForm true plan.scale) ++
        ((plan.firstGroup.chainRows true).map plan.firstForm ++
          (plan.fForest.rows.map (forestForm false plan.scale) ++
            (plan.secondGroup.chainRows false).map plan.secondForm)) := by
  dsimp only [TwoChainPlan.chainShifts]
  rw [chain_labels_append]
  have he := map_chain_output plus forkAdd (forestForm true plan.scale) (forest_form_add true plan.scale)
    start plan.eForest.shifts
  have hf := map_chain_output plus forkAdd (forestForm false plan.scale) (forest_form_add false plan.scale)
    start plan.fForest.shifts
  change output forkAdd plan.input (plan.eForest.shifts.map (forestForm true plan.scale)) =
    forestForm true plan.scale plan.eForest.terminal at he
  change _ = forestForm false plan.scale plan.fForest.terminal at hf
  have hel := map_chain_labels plus forkAdd (forestForm true plan.scale) (forest_form_add true plan.scale)
    start plan.eForest.shifts
  have hfl := map_chain_labels plus forkAdd (forestForm false plan.scale) (forest_form_add false plan.scale)
    start plan.fForest.shifts
  change labels forkAdd plan.input (plan.eForest.shifts.map (forestForm true plan.scale)) =
    plan.eForest.rows.map (forestForm true plan.scale) at hel
  change _ = plan.fForest.rows.map (forestForm false plan.scale) at hfl
  rw [hel, he, ← plan.first_form_input, chain_labels_append, plan.first_chain_output, chain_labels_append,
    hfl, hf, ← plan.second_form_input]
  rw [map_chain_labels rawAdd forkAdd _ plan.first_form_add, GroupPlan.raw_chain_labels,
    map_chain_labels rawAdd forkAdd _ plan.second_form_add, GroupPlan.raw_chain_labels]

def TwoChainPlan.colours (plan : TwoChainPlan) : List ForkForm :=
  let firstRoots := (plan.firstGroup.roots true).map plan.firstForm
  let secondRoots := (plan.secondGroup.roots false).map plan.secondForm
  List.zipWith forkAdd firstRoots ((plan.firstGroup.rootShifts true).map (axisForm plan.scale)) ++
    (List.zipWith forkAdd secondRoots ((plan.secondGroup.rootShifts false).map (axisForm plan.scale)) ++
      RootedChains.colours forkAdd plan.input plan.chainShifts)

theorem interleave_group_roots {α : Type} (r₁ r₂ e f g₁ g₂ : List α) :
    ((r₁ ++ r₂) ++ (e ++ (g₁ ++ (f ++ g₂)))).Perm
      (e ++ ((r₁ ++ g₁) ++ (f ++ (r₂ ++ g₂)))) := by
  have h₁ := List.perm_append_comm_assoc (r₁ ++ r₂) e (g₁ ++ (f ++ g₂))
  have h₂ := ((List.perm_append_comm_assoc r₂ (g₁ ++ f) g₂).append_left r₁).append_left e
  exact h₁.trans (by simpa only [List.append_assoc] using h₂)

/-- The roots contribute a permutation of their own forms and the remaining
colours come from the single closed chain. -/
theorem TwoChainPlan.colours_perm (plan : TwoChainPlan) : plan.colours.Perm plan.forms := by
  have hroot₁ := plan.firstGroup.root_colours_perm true plan.scale plan.firstForm plan.first_root_difference
  have hroot₂ := plan.secondGroup.root_colours_perm false plan.scale plan.secondForm plan.second_root_difference
  have hchain := closed_chain_colours_perm forkAdd plan.input plan.chainShifts plan.chain_closes
  rw [plan.chain_labels] at hchain
  have h := (hroot₁.append hroot₂).append hchain
  unfold TwoChainPlan.colours TwoChainPlan.forms
  simp only [GroupPlan.rows, List.map_append]
  simpa only [List.append_assoc] using h.trans (interleave_group_roots
    ((plan.firstGroup.roots true).map plan.firstForm) ((plan.secondGroup.roots false).map plan.secondForm)
    (plan.eForest.rows.map (forestForm true plan.scale)) (plan.fForest.rows.map (forestForm false plan.scale))
    ((plan.firstGroup.chainRows true).map plan.firstForm) ((plan.secondGroup.chainRows false).map plan.secondForm))

theorem evaluate_axis_multiple (base S a : Int) :
    evaluateFork base (axisForm S a) = a * evaluateFork base (axisForm S 1) := by
  simp [evaluateFork, evaluate, axisForm]
  grind

theorem positive_fork_specialization (forms : List ForkForm) : ∃ base : Int, 0 < base ∧
    ∀ p ∈ forms, ∀ q ∈ forms, evaluateFork base p = evaluateFork base q → p = q := by
  let coeffList (p : ForkForm) := [p.1, p.2.1, p.2.2]
  have hlen : ∀ f ∈ forms.map coeffList, f.length = 3 := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    rfl
  obtain ⟨base, hb, he, _⟩ := finite_specialization (forms.map coeffList) 3 hlen
  refine ⟨base, hb, ?_⟩
  intro p hp q hq h
  have h' := he _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq) h
  obtain ⟨h₁, hrest⟩ := List.cons.inj h'
  obtain ⟨h₂, hlast⟩ := List.cons.inj hrest
  exact Prod.ext h₁ (Prod.ext h₂ (List.cons.inj hlast).1)

/-- The two-chains lemma in the schedule model. The output includes a
nonzero common value for `a`, avoids every supplied old multiple, and gives
distinct integer labels whose incoming edge colours permute those labels. -/
theorem two_closing_chains (plan : TwoChainPlan) (oldMultiples : List Int) :
    ∃ base : Int,
      let a := evaluateFork base (axisForm plan.scale 1)
      let rows := plan.forms.map (evaluateFork base)
      let edgeColours := plan.colours.map (evaluateFork base)
      0 < a ∧ rows.Nodup ∧ (∀ m ∈ oldMultiples, m * a ∉ rows) ∧ edgeColours.Perm rows := by
  let old := oldMultiples.map (axisForm plan.scale)
  obtain ⟨base, hb, hinj⟩ := positive_fork_specialization (plan.forms ++ old)
  obtain ⟨hnd, hoff⟩ := plan.forms_data
  have hpos : 0 < evaluateFork base (axisForm plan.scale 1) := by
    have hs := plan.scale_positive
    simp [evaluateFork, evaluate, axisForm]
    exact Int.mul_pos hb (Int.mul_pos hb hs)
  refine ⟨base, hpos, list_nodup_map_on hnd ?_, ?_, plan.colours_perm.map _⟩
  · intro p hp q hq he
    exact hinj p (List.mem_append_left _ hp) q (List.mem_append_left _ hq) he
  · intro m hm hrow
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hrow
    have hm' : axisForm plan.scale m ∈ old := List.mem_map_of_mem hm
    rw [← evaluate_axis_multiple] at he
    have he' := hinj u (List.mem_append_left _ hu) (axisForm plan.scale m) (List.mem_append_right _ hm') he
    have hh := hoff u hu
    rw [he'] at hh
    exact hh.elim (fun h => h rfl) (fun h => h rfl)

end Lax902677Proofs.TwoRootedChains
