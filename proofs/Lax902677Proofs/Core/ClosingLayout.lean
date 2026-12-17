import Lax902677Proofs.Core.AffineChoices
import Lax902677Proofs.TwoRootedChains

/-! ## Closing Groups -/

section

/-! The affine rows of one of the three compact closing groups. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains

def rawStart : RawRow := ⟨start,0⟩

def RawEarlier (assigned : List RawRow) (input : RawRow) : List RawRow → Prop
  | [] => True
  | shift :: rest =>
    shift ∈ assigned ∧ RawEarlier (input :: assigned) (rawAdd input shift) rest

theorem RawEarlier.projection {assigned shifts : List RawRow} {input : RawRow}
    (h : RawEarlier assigned input shifts) :
    EarlierParents (assigned.map RawRow.coeff) input.coeff (shifts.map RawRow.coeff) := by
  induction shifts generalizing assigned input with
  | nil => trivial
  | cons shift rest ih =>
    exact ⟨List.mem_map_of_mem h.1, ih h.2⟩

structure ClosingGroup where
  seeds : List RawRow
  shifts : List RawRow
  seeds_nodup : seeds.Nodup
  seeds_coeff : ∀ seed ∈ seeds, seed.coeff.1 = 0 ∧ 0 < seed.coeff.2
  nonempty : shifts ≠ []
  earlier : RawEarlier seeds rawStart shifts

namespace ClosingGroup

def chainLabels (g : ClosingGroup) : List RawRow := labels rawAdd rawStart g.shifts

def terminal (g : ClosingGroup) : RawRow := output rawAdd rawStart g.shifts

def rows (g : ClosingGroup) : List RawRow := g.seeds ++ g.chainLabels

theorem terminal_coeff (g : ClosingGroup) :
    g.terminal.coeff = output plus start (g.shifts.map RawRow.coeff) := by
  simpa only [terminal,rawStart] using
    (map_chain_output rawAdd plus RawRow.coeff (fun _ _ => rfl) rawStart g.shifts).symm

theorem chainLabels_coeff (g : ClosingGroup) :
    g.chainLabels.map RawRow.coeff = labels plus start (g.shifts.map RawRow.coeff) := by
  simpa only [chainLabels,rawStart] using
    (map_chain_labels rawAdd plus RawRow.coeff (fun _ _ => rfl) rawStart g.shifts).symm

private theorem seed_projection (g : ClosingGroup) :
    g.seeds.map RawRow.coeff = forestParents (g.seeds.map (fun s => s.coeff.2)) := by
  rw [forestParents,List.map_map]
  apply List.map_congr_left
  intro s hs
  exact Prod.ext (g.seeds_coeff s hs).1 rfl

theorem chain_trace_data (g : ClosingGroup) :
    ((g.chainLabels.map RawRow.coeff) ++ [g.terminal.coeff]).Nodup ∧
    (∀ u ∈ (g.chainLabels.map RawRow.coeff) ++ [g.terminal.coeff], 0 < u.1) ∧
    0 < g.terminal.coeff.2 := by
  have hValid := g.earlier.projection
  rw [g.seed_projection] at hValid
  have hm (m : ℕ) (h : m ∈ g.seeds.map (fun s => s.coeff.2)) : 0 < m := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    exact (g.seeds_coeff s hs).2
  obtain ⟨hn, hp, hB⟩ := forest_trace_data _ _ hm hValid
  have hNe : g.shifts.map RawRow.coeff ≠ [] := by simpa using g.nonempty
  simpa only [g.chainLabels_coeff,g.terminal_coeff,trace] using And.intro hn ⟨hp,hB hNe⟩

theorem A_pos (g : ClosingGroup) : 0 < g.terminal.coeff.1 :=
  g.chain_trace_data.2.1 _ (by simp)

theorem B_pos (g : ClosingGroup) : 0 < g.terminal.coeff.2 := g.chain_trace_data.2.2

theorem rows_nodup (g : ClosingGroup) : g.rows.Nodup := by
  obtain ⟨hn,hPos,_⟩ := g.chain_trace_data
  have hdn := (List.nodup_append.mp hn).1
  refine List.nodup_append.mpr ⟨g.seeds_nodup,hdn.of_map,?_⟩
  intro s hs l hl he
  subst l
  have h := hPos s.coeff (List.mem_append_left _ (List.mem_map_of_mem hl))
  rw [(g.seeds_coeff s hs).1] at h
  omega

theorem chain_label_coeff_data (g : ClosingGroup) {row : RawRow} (h : row ∈ g.chainLabels) :
    row.coeff ≠ g.terminal.coeff ∧ row.coeff.2 ≤ g.terminal.coeff.2 :=
  ⟨(List.nodup_append.mp g.chain_trace_data.1).2.2 _
    (List.mem_map_of_mem h) _ (by simp), by
      rw [g.terminal_coeff]
      have he : row.coeff ∈ g.chainLabels.map RawRow.coeff := List.mem_map_of_mem h
      rw [g.chainLabels_coeff] at he
      exact (chain_coefficients_le_output _ _ he).2⟩

theorem row_zero_second (g : ClosingGroup) {row : RawRow} (h : row ∈ g.rows)
    (hZero : row.coeff.2 = 0) : row = rawStart := by
  rcases List.mem_append.mp h with hSeed | hChain
  · exact (Nat.ne_of_gt (g.seeds_coeff row hSeed).2 hZero).elim
  · obtain ⟨shift,rest,he⟩ := List.exists_cons_of_ne_nil g.nonempty
    have hRaw : row ∈ rawStart :: labels rawAdd (rawAdd rawStart shift) rest := by
      simpa only [chainLabels,he,labels] using hChain
    rcases List.mem_cons.mp hRaw with hFirst | hTail
    · exact hFirst
    · have hEarlier := g.earlier
      rw [he] at hEarlier
      have hShift : 0 < shift.coeff.2 := (g.seeds_coeff shift hEarlier.1).2
      have hFormal : row.coeff ∈ labels plus (plus start shift.coeff) (rest.map RawRow.coeff) := by
        have hMem : row.coeff ∈ (labels rawAdd (rawAdd rawStart shift) rest).map RawRow.coeff :=
          List.mem_map_of_mem hTail
        rw [← map_chain_labels rawAdd plus RawRow.coeff (fun _ _ => rfl)] at hMem
        exact hMem
      have hBounds := (trace_bounds _ _ (List.mem_append_left _
        hFormal : row.coeff ∈ trace (plus start shift.coeff) (rest.map RawRow.coeff))).2
      simp only [plus,start,zero_add,hZero] at hBounds
      omega

theorem row_endpoints (g : ClosingGroup) {row : RawRow} (h : row ∈ g.rows) :
    EndpointShape (g.terminal.coeff.2 : ℤ) (solved g.terminal.coeff row.coeff) := by
  let t := g.terminal.coeff
  have hA : 0 < t.1 := g.A_pos
  have hB : 0 < t.2 := g.B_pos
  rcases List.mem_append.mp h with hSeed | hChain
  · have ⟨ha,hb⟩ := g.seeds_coeff row hSeed
    have hNZ : (solved t row.coeff).1 ≠ 0 := by
      simp only [solved, ha, Nat.cast_zero, mul_zero,zero_sub,neg_ne_zero]
      exact mul_ne_zero (by omega) (by omega)
    exact ⟨fun hz => by simp [solved] at hz; omega, fun he => (hNZ he).elim⟩
  · obtain ⟨hDiff,hLe⟩ := g.chain_label_coeff_data hChain
    constructor
    · intro hb
      have hb' : row.coeff.2 = 0 := by simpa [solved] using hb
      simp [solved,g.row_zero_second h hb',rawStart,start]
    · intro ha
      have hz : row.coeff.2 ≠ 0 := by
        intro hb
        have hp : 0 < row.coeff.1 :=
          g.chain_trace_data.2.1 _ (List.mem_append_left _ (List.mem_map_of_mem hChain))
        have h : (t.2 : ℤ) * row.coeff.1 ≠ 0 := mul_ne_zero (by omega) (by omega)
        exact h (by simpa [solved,t,hb] using ha)
      have hNe : row.coeff.2 ≠ t.2 := by
        intro hb
        have hDiff' : row.coeff ≠ t := hDiff
        apply hDiff'
        apply solved_injective hB
        rw [solves_terminal]
        exact Prod.ext ha (by simp [solved,hb])
      dsimp only [t] at hNe
      simp only [solved]
      omega

theorem solved_rows_nodup (g : ClosingGroup) :
    (g.rows.map (solveGroup g.terminal)).Nodup :=
  g.rows_nodup.map (fun _ _ he => solve_group_injective g.B_pos he)

end ClosingGroup

end Lax902677Proofs.Compact

end

/-! ## Closing Residues -/

section

/-! Residue classes that keep all three closing parameters integral. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains

structure ClosingResidues (A B C : Fin 3 → ℤ) (R : ℤ) where
  base : Fin 3 → ℤ
  step : ℤ
  deficit : ℤ
  step_pos : 0 < step
  deficit_nonneg : 0 ≤ deficit
  deficit_lt : deficit < B 0
  integer_parameters : ∀ a : Fin 3 → ℤ,
    let w := base 0 + step*a 0
    let s := base 1 + step*a 1
    let t := base 2 + step*a 2
    (B 0 ∣ s-deficit-A 0*(w+R)-C 0) ∧
    (B 1 ∣ t-A 1*s-C 1) ∧
    (B 2 ∣ w-A 2*t-C 2)

theorem closing_residues_with_bounds (A B C : Fin 3 → ℤ) (R : ℤ) (hB : ∀ i, 0 < B i) :
    ∃ res : ClosingResidues A B C R,
      res.step = B 0 * B 1 * B 2 ∧
      ∀ i, |res.base i| ≤ |A 2*C 1|+|C 2|+|C 1| := by
  let b := A 2 * C 1 + C 2
  let D := B 0 * B 1 * B 2
  let n := -A 0*(b+R)-C 0
  let d := n % B 0
  have hD (i : Fin 3) : B i ∣ D := by
    fin_cases i
    · exact ⟨B 1 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 1, by dsimp [D]; ring⟩
  have dNonneg : 0 ≤ d := Int.emod_nonneg _ (hB 0).ne'
  have dSmall : d < B 0 := Int.emod_lt_of_pos _ (hB 0)
  refine ⟨⟨![b,0,C 1],D,d,mul_pos (mul_pos (hB 0) (hB 1)) (hB 2),dNonneg,dSmall,?_⟩,
    rfl,?_⟩
  · intro a
    change (B 0 ∣ 0+D*a 1-d-A 0*(b+D*a 0+R)-C 0) ∧
      (B 1 ∣ C 1+D*a 2-A 1*(0+D*a 1)-C 1) ∧
      (B 2 ∣ b+D*a 0-A 2*(C 1+D*a 2)-C 2)
    have h0 : B 0 ∣ n-d := by
      refine ⟨n / B 0,?_⟩
      have h := Int.emod_add_mul_ediv n (B 0)
      change d + B 0*(n / B 0) = n at h
      omega
    refine ⟨?_,?_,?_⟩
    · rw [show (0+D*a 1-d-A 0*(b+D*a 0+R)-C 0) =
        (n-d)+D*(a 1-A 0*a 0) by dsimp [n]; ring]
      exact dvd_add h0 (dvd_mul_of_dvd_left (hD 0) _)
    · rw [show C 1+D*a 2-A 1*(0+D*a 1)-C 1 = D*(a 2-A 1*a 1) by ring]
      exact dvd_mul_of_dvd_left (hD 1) _
    · rw [show b+D*a 0-A 2*(C 1+D*a 2)-C 2 = D*(a 0-A 2*a 2) by dsimp [b]; ring]
      exact dvd_mul_of_dvd_left (hD 2) _
  · intro i
    fin_cases i
    · exact (abs_add_le (A 2*C 1) (C 2)).trans (le_add_of_nonneg_right (abs_nonneg _))
    · change |(0:ℤ)| ≤ _
      simp
      positivity
    · change |C 1| ≤ _
      have ha := abs_nonneg (A 2*C 1)
      have hc := abs_nonneg (C 2)
      omega

theorem closing_residues (A B C : Fin 3 → ℤ) (R : ℤ) (hB : ∀ i, 0 < B i) :
    Nonempty (ClosingResidues A B C R) := by
  obtain ⟨res,_,_⟩ := closing_residues_with_bounds A B C R hB
  exact ⟨res⟩

/-- If the fixed offsets have the necessary common divisor, the three
integer chains close directly with no hub shifts. -/
theorem closing_residues_without_interval_bound (A B C : Fin 3 → ℤ) (R : ℤ)
    (hB : ∀ i, 0 < B i) (hR : B 0 ∣ R) (hC : ∀ i, B i ∣ C i) :
    ∃ res : ClosingResidues A B C R,
      res.deficit = 0 ∧ res.base = (fun _ => 0) ∧ res.step = B 0*B 1*B 2 := by
  let D := B 0 * B 1 * B 2
  have hD (i : Fin 3) : B i ∣ D := by
    fin_cases i
    · exact ⟨B 1 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 2, by dsimp [D]; ring⟩
    · exact ⟨B 0 * B 1, by dsimp [D]; ring⟩
  refine ⟨⟨fun _ => 0,D,0,mul_pos (mul_pos (hB 0) (hB 1)) (hB 2),le_rfl,hB 0,?_⟩,
    rfl,rfl,rfl⟩
  intro a
  simp only [zero_add,sub_zero]
  refine ⟨?_,?_,?_⟩
  · rw [show D*a 1-A 0*(D*a 0+R)-C 0 = D*(a 1-A 0*a 0)-(A 0*R+C 0) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (hD 0) _) (dvd_add (dvd_mul_of_dvd_right hR _) (hC 0))
  · rw [show D*a 2-A 1*(D*a 1)-C 1 = D*(a 2-A 1*a 1)-C 1 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (hD 1) _) (hC 1)
  · rw [show D*a 0-A 2*(D*a 2)-C 2 = D*(a 0-A 2*a 2)-C 2 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left (hD 2) _) (hC 2)

theorem closing_residues_without_interval (A B C : Fin 3 → ℤ) (R : ℤ)
    (hB : ∀ i, 0 < B i) (hR : B 0 ∣ R) (hC : ∀ i, B i ∣ C i) :
    ∃ res : ClosingResidues A B C R, res.deficit = 0 := by
  obtain ⟨res,h,_,_⟩ := closing_residues_without_interval_bound A B C R hB hR hC
  exact ⟨res,h⟩

def evalRaw (a b : ℤ) (row : RawRow) : ℤ :=
  (row.coeff.1 : ℤ)*a + (row.coeff.2 : ℤ)*b + row.offset

theorem evalRaw_add (a b : ℤ) (u v : RawRow) :
    evalRaw a b (rawAdd u v) = evalRaw a b u + evalRaw a b v := by
  simp only [evalRaw,rawAdd,plus,Nat.cast_add]
  ring

@[simp] theorem evalRaw_start (a b : ℤ) : evalRaw a b rawStart = a := by
  simp [evalRaw,rawStart,start]

theorem raw_terminal_value {t : RawRow} {v z : ℤ}
    (hDiv : (t.coeff.2 : ℤ) ∣ z - t.coeff.1*v - t.offset) :
    evalRaw v ((z-t.coeff.1*v-t.offset) / t.coeff.2) t = z := by
  have h := Int.mul_ediv_cancel' hDiv
  unfold evalRaw
  omega

theorem raw_numerator (t row : RawRow) (v x z : ℤ) (h : evalRaw v x t = z) :
    (t.coeff.2 : ℤ) * evalRaw v x row =
      (solveGroup t row).1*v + (solveGroup t row).2.1*z + (solveGroup t row).2.2 := by
  dsimp [solveGroup,solved,evalRaw] at *
  rw [← h]
  ring

theorem ClosingGroup.chain_closes (g : ClosingGroup) {v z : ℤ}
    (hv : (g.terminal.coeff.2 : ℤ) ∣ z - g.terminal.coeff.1*v - g.terminal.offset) :
    let x := (z-g.terminal.coeff.1*v-g.terminal.offset) / g.terminal.coeff.2
    output Int.add v (g.shifts.map (evalRaw v x)) = z := by
  dsimp only
  let x := (z-g.terminal.coeff.1*v-g.terminal.offset) / g.terminal.coeff.2
  have h := map_chain_output rawAdd Int.add (evalRaw v x) (evalRaw_add v x) rawStart g.shifts
  rw [evalRaw_start] at h
  exact h.trans (raw_terminal_value hv)

end Lax902677Proofs.Compact

end

/-! ## Closing Layout -/

section

/-! Distinct affine forms for the three cyclic closing groups and the
positions of the ordinary path and reserved interval. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains

namespace ClosingLayout

def B (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ := (g i).terminal.coeff.2

def scale (g : Fin 3 → ClosingGroup) : ℤ := B g 0 * B g 1 * B g 2

def factor (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ :=
  B g (i+1) * B g (i+2)

theorem B_pos (g : Fin 3 → ClosingGroup) (i : Fin 3) : 0 < B g i := by
  change (0:ℤ) < ((g i).terminal.coeff.2 : ℤ)
  exact_mod_cast (g i).B_pos

theorem factor_pos (g : Fin 3 → ClosingGroup) (i : Fin 3) : 0 < factor g i :=
  mul_pos (B_pos _ _) (B_pos _ _)

theorem scale_pos (g : Fin 3 → ClosingGroup) : 0 < scale g :=
  mul_pos (mul_pos (B_pos _ _) (B_pos _ _)) (B_pos _ _)

theorem factor_mul_B (g : Fin 3 → ClosingGroup) (i : Fin 3) : factor g i * B g i = scale g := by
  fin_cases i
  · change B g 1 * B g 2 * B g 0 = B g 0 * B g 1 * B g 2
    ring
  · change B g 2 * B g 0 * B g 1 = B g 0 * B g 1 * B g 2
    ring
  · rfl

def groupForm (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ) (i : Fin 3) (row : RawRow) :
    AffineForm (Fin 3) ℤ :=
  let num := solveGroup (g i).terminal row
  let fac := factor g i
  ⟨branchForm i (i+1) (scaleCoefficients fac (num.1,num.2.1)),
    fac * (num.1*input i + num.2.1*output i + num.2.2)⟩

def axisForm (g : Fin 3 → ClosingGroup) (i : Fin 3) (a : ℤ) : AffineForm (Fin 3) ℤ :=
  ⟨fun j => if j = i then scale g else 0,scale g*a⟩

private theorem next_ne (i : Fin 3) : i+1 ≠ i := by fin_cases i <;> decide

private theorem next_injective : Function.Injective (fun i : Fin 3 => i+1) :=
  fun _ _ he => add_right_cancel he

private theorem next_not_mutual (i j : Fin 3) : ¬(i = j+1 ∧ i+1 = j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem group_shape (g : Fin 3 → ClosingGroup) {i : Fin 3} {row : RawRow}
    (h : row ∈ (g i).rows) :
    EndpointShape (scale g) (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)) := by
  rw [← factor_mul_B g i]
  exact RootedChains.endpoint_shape_scale (factor_pos g i) ((g i).row_endpoints h)

theorem groupForm_injective (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ) (i : Fin 3) :
    Function.Injective (groupForm g input output i) := by
  intro u v he
  have hfac := (factor_pos g i).ne'
  have h₁ := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) he
  have h₂ := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) he
  have h₀ := congrArg (fun f : AffineForm (Fin 3) ℤ => f.constant) he
  have hh₁ : factor g i * (solveGroup (g i).terminal u).1 =
      factor g i * (solveGroup (g i).terminal v).1 := by simpa [groupForm,branchForm,scaleCoefficients] using h₁
  have hh₂ : factor g i * (solveGroup (g i).terminal u).2.1 =
      factor g i * (solveGroup (g i).terminal v).2.1 := by
    simpa [groupForm,branchForm,scaleCoefficients,next_ne i] using h₂
  simp only [groupForm] at h₀
  have h₁' := mul_left_cancel₀ hfac hh₁
  have h₂' := mul_left_cancel₀ hfac hh₂
  have h₀' := mul_left_cancel₀ hfac h₀
  rw [h₁',h₂'] at h₀'
  exact solve_group_injective (g i).B_pos (Prod.ext h₁' (Prod.ext h₂' (add_left_cancel h₀')))

theorem groupForm_ne_cross (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i j : Fin 3} {u v : RawRow} (hij : i ≠ j) (hu : u ∈ (g i).rows) (hv : v ∈ (g j).rows) :
    groupForm g input output i u ≠ groupForm g input output j v := by
  intro h
  exact crossing_branch_forms_ne (scale_pos g) (group_shape g hu) (group_shape g hv)
    (next_ne i).symm (next_ne j).symm hij (fun he => hij (next_injective he))
    (next_not_mutual i j) (congrArg AffineForm.coeff h)

theorem groupForm_coeff_ne_zero (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i : Fin 3} {row : RawRow} (hr : row ∈ (g i).rows) :
    (groupForm g input output i row).coeff ≠ fun _ => 0 := by
  intro h
  have h₁ := congrFun h i
  have h₂ := congrFun h (i+1)
  have hh₁ : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).1 = 0 := by
    simpa [groupForm,branchForm,solveGroup] using h₁
  have hh₂ : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).2 = 0 := by
    simpa [groupForm,branchForm,solveGroup,next_ne i] using h₂
  have hp := (group_shape g hr).1 hh₂
  exact (scale_pos g).ne' (hp.symm.trans hh₁)

theorem axisForm_coeff_ne_zero (g : Fin 3 → ClosingGroup) (i : Fin 3) (a : ℤ) :
    (axisForm g i a).coeff ≠ fun _ => 0 := by
  intro h
  exact (scale_pos g).ne' (by simpa [axisForm] using congrFun h i)

theorem groupForm_ne_axis (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i j : Fin 3} {row : RawRow} {a : ℤ} (hr : row ∈ (g i).rows)
    (hInput : a ≠ input j) :
    groupForm g input output i row ≠ axisForm g j a := by
  intro h
  have hx := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) h
  have hy := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) h
  have hFac := (factor_pos g i).ne'
  by_cases hi : i = j
  · subst j
    have hβ : row.coeff.2 = 0 := by
      simpa [groupForm,branchForm,scaleCoefficients,next_ne i,axisForm,solveGroup,solved,hFac] using hy
    have hRow := (g i).row_zero_second hr hβ
    subst row
    have hh := congrArg (fun f : AffineForm (Fin 3) ℤ => f.constant) h
    simp only [groupForm,axisForm,solveGroup,solved,rawStart,start,Nat.cast_one,
      Nat.cast_zero,mul_one,mul_zero,zero_mul,sub_zero,add_zero] at hh
    change factor g i * (B g i * input i) = scale g*a at hh
    rw [← mul_assoc,factor_mul_B] at hh
    exact hInput (mul_left_cancel₀ (scale_pos g).ne' hh.symm)
  · have hx' : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).1 = 0 := by
      simpa [groupForm,axisForm,branchForm,solveGroup,hi] using hx
    have hEnd := ((group_shape g hr).2 hx').2
    by_cases hj : i+1 = j
    · have hy' : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).2 =
          scale g := by
        have hj' : j ≠ i := fun h => hi h.symm
        simpa [groupForm,axisForm,branchForm,solveGroup,next_ne i,hj,hj'] using hy
      exact (ne_of_lt hEnd) hy'
    · have hy' : (scaleCoefficients (factor g i) (solved (g i).terminal.coeff row.coeff)).2 = 0 := by
        simpa [groupForm,axisForm,branchForm,solveGroup,next_ne i,hj] using hy
      exact ((group_shape g hr).2 hx').1.ne' hy'

end ClosingLayout

end Lax902677Proofs.Compact

end
