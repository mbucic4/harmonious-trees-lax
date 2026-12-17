import Lax902677Proofs.Core.BridgeChain
import Lax902677Proofs.Core.ClosingInterval
import Lax902677Proofs.Core.ClosingLayout
import Lax902677Proofs.Core.OrdinaryCycles
import Lax902677Proofs.Core.RoundPieces
import Lax902677Proofs.RootedChains

/-! ## Affine Progressions -/

section

/-! Simultaneous affine avoidance on prescribed arithmetic progressions. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

namespace AffineForm

variable {X : Type*} [Fintype X]

def progression (base : X → ℤ) (step : ℤ) (f : AffineForm X ℤ) : AffineForm X ℤ :=
  ⟨fun i => step * f.coeff i, f.eval base⟩

theorem progression_eval (base : X → ℤ) (step : ℤ) (f : AffineForm X ℤ) (a : X → ℤ) :
    (f.progression base step).eval a = f.eval (fun i => base i+step*a i) := by
  unfold progression eval
  simp only [mul_add,Finset.sum_add_distrib]
  have hSum : (∑ i, step * f.coeff i * a i) = ∑ i, f.coeff i * (step * a i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSum,add_assoc]

theorem progression_injective (base : X → ℤ) {step : ℤ} (hStep : step ≠ 0) :
    Function.Injective (progression base step) := by
  intro f g h
  have hc : f.coeff = g.coeff := funext (fun i =>
    mul_left_cancel₀ hStep (congrArg (fun F : AffineForm X ℤ => F.coeff i) h))
  have hh := congrArg (fun F : AffineForm X ℤ => F.constant) h
  change f.eval base = g.eval base at hh
  unfold eval at hh
  rw [hc] at hh
  exact AffineForm.ext hc (add_right_cancel hh)

end AffineForm

/-- Choose the free variables in fixed positive-length progressions while
avoiding pairwise collisions and all previous sites. -/
theorem exists_distinct_on_progressions {X F : Type*} [Fintype X] [Fintype F]
    [DecidableEq X] [DecidableEq F] (base : X → ℤ) {step : ℤ} (hStep : step ≠ 0)
    (forms : F → AffineForm X ℤ) (hInj : Function.Injective forms)
    (hMove : ∀ i, (forms i).coeff ≠ fun _ => 0) (S : Finset ℤ) :
    let N := 2*Fintype.card F*(Fintype.card F+S.card)+1
    ∃ a : X → ℤ, (∀ i, 1 ≤ a i ∧ a i ≤ (N:ℤ)) ∧
      Function.Injective (fun f => (forms f).eval (fun i => base i+step*a i)) ∧
      ∀ f, (forms f).eval (fun i => base i+step*a i) ∉ S := by
  classical
  let N := 2*Fintype.card F*(Fintype.card F+S.card)+1
  let sites : Finset (F ⊕ S) := Finset.univ
  let family : F ⊕ S → AffineForm X ℤ :=
    Sum.elim (fun f => (forms f).progression base step) (fun x => ⟨fun _ => 0,x.val⟩)
  have hInj' : Set.InjOn family (sites : Set (F ⊕ S)) := by
    rintro (i|v) _ (j|w) _ h
    · exact congrArg Sum.inl (hInj (AffineForm.progression_injective base hStep h))
    · apply False.elim
      apply hMove i
      funext x
      have hz : step*(forms i).coeff x = 0 :=
        congrArg (fun f : AffineForm X ℤ => f.coeff x) h
      exact (mul_eq_zero.mp hz).resolve_left hStep
    · apply False.elim
      apply hMove j
      funext x
      have hz : step*(forms j).coeff x = 0 :=
        congrArg (fun f : AffineForm X ℤ => f.coeff x) h.symm
      exact (mul_eq_zero.mp hz).resolve_left hStep
    · exact congrArg Sum.inr (Subtype.ext (congrArg AffineForm.constant h))
  have hCard : sites.card = Fintype.card F+S.card := by simp [sites,Fintype.card_sum]
  have hFilter (x : X) : (sites.filter (fun f => x ∈ (family f).support)).card ≤ Fintype.card F := by
    have hSub : sites.filter (fun f => x ∈ (family f).support) ⊆
        (Finset.univ : Finset F).image (Sum.inl : F → F ⊕ S) := by
      rintro (i|v) hm
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · have h := (Finset.mem_filter.mp hm).2
        simp [family] at h
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans_eq (by simp))
  obtain ⟨a,ha,hChosen⟩ := exists_distinct_affine_values sites family
    (fun _ => Finset.Icc 1 (N:ℤ)) hInj' (fun x => by
      rw [positive_interval_card,hCard]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hFilter x))).trans_lt (by simp [N]))
  have hE (f : F) : (family (Sum.inl f)).eval a = (forms f).eval (fun i => base i+step*a i) :=
    AffineForm.progression_eval base step (forms f) a
  have hC (v : S) : (family (Sum.inr v)).eval a = v.val := by simp [family,AffineForm.eval]
  refine ⟨a, fun x => Finset.mem_Icc.mp (ha x),?_,?_⟩
  · intro f g he
    exact Sum.inl.inj (hChosen (Finset.mem_univ _) (Finset.mem_univ _) (by
      simpa only [hE] using he))
  · intro f hb
    have he : (family (Sum.inl f)).eval a =
        (family (Sum.inr ⟨(forms f).eval (fun i => base i+step*a i),hb⟩)).eval a := by
      rw [hE,hC]
    cases hChosen (Finset.mem_univ _) (Finset.mem_univ _) he

end Lax902677Proofs.Compact

end

/-! ## Closing Positions -/

section

/-! Choose three integral forest-chain parameters at mutually distinct sites. -/

namespace Lax902677Proofs.Compact.ClosingLayout

open Lax902677Proofs.RootedChains Lax902677Proofs.TwoRootedChains
open scoped BigOperators

def inputOffset (R : ℤ) : Fin 3 → ℤ := ![R,0,0]
def outputOffset (d : ℤ) : Fin 3 → ℤ := ![-d,0,0]

def A (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ := (g i).terminal.coeff.1
def C (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ := (g i).terminal.offset

abbrev Site (g : Fin 3 → ClosingGroup) (extra : Fin 3 → List ℤ) :=
  (Σ i : Fin 3, Fin (g i).rows.length) ⊕ (Σ i : Fin 3, Fin (extra i).length)

def candidate (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ) :
    Site g extra → AffineForm (Fin 3) ℤ :=
  Sum.elim (fun s => groupForm g (inputOffset R) (outputOffset d) s.1 ((g s.1).rows.get s.2))
    (fun s => axisForm g s.1 ((extra s.1).get s.2))

theorem candidate_injective (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ)
    (hExtra : ∀ i, (extra i).Nodup) (hInput : ∀ i, inputOffset R i ∉ extra i) :
    Function.Injective (candidate g R d extra) := by
  rintro (⟨i,u⟩|⟨i,u⟩) (⟨j,v⟩|⟨j,v⟩) he
  · by_cases hij : i = j
    · subst j
      have hv := groupForm_injective g _ _ i he
      have huv : u = v := Fin.ext ((g i).rows_nodup.getElem_inj_iff.mp hv)
      subst v
      rfl
    · exact (groupForm_ne_cross g _ _ hij (List.get_mem _ _) (List.get_mem _ _) he).elim
  · have hNe : (extra j).get v ≠ inputOffset R j :=
      fun e => hInput j (e ▸ List.get_mem _ v)
    exact (groupForm_ne_axis g _ _ (List.get_mem _ _) hNe he).elim
  · have hNe : (extra i).get u ≠ inputOffset R i :=
      fun e => hInput i (e ▸ List.get_mem _ u)
    exact (groupForm_ne_axis g _ _ (List.get_mem _ _) hNe he.symm).elim
  · have hCoeff := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) he
    have hij : i = j := by
      by_contra h
      exact (scale_pos g).ne' (by simpa [candidate,axisForm,h] using hCoeff)
    subst j
    have hConstant := congrArg (fun f : AffineForm (Fin 3) ℤ => f.constant) he
    have hv : (extra i).get u = (extra i).get v :=
      mul_left_cancel₀ (scale_pos g).ne' hConstant
    have huv : u = v := Fin.ext ((hExtra i).getElem_inj_iff.mp hv)
    subst v
    rfl

theorem candidate_coeff_ne_zero (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ)
    (s : Site g extra) : (candidate g R d extra s).coeff ≠ fun _ => 0 := by
  cases s with
  | inl s => exact groupForm_coeff_ne_zero g _ _ (List.get_mem _ _)
  | inr s => exact axisForm_coeff_ne_zero g _ _

private theorem groupForm_eval (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) (row : RawRow) (values : Fin 3 → ℤ) :
    let n := solveGroup (g i).terminal row
    (groupForm g input output i row).eval values =
      factor g i * (n.1*(values i+input i)+n.2.1*(values (i+1)+output i)+n.2.2) := by
  fin_cases i <;>
    simp [groupForm,AffineForm.eval,Fin.sum_univ_three,branchForm,scaleCoefficients] <;> ring

private theorem axisForm_eval (g : Fin 3 → ClosingGroup) (i : Fin 3) (a : ℤ) (values : Fin 3 → ℤ) :
    (axisForm g i a).eval values = scale g * (values i+a) := by
  fin_cases i <;> simp [axisForm,AffineForm.eval,Fin.sum_univ_three] <;> ring

def siteValue (g : Fin 3 → ClosingGroup) (R : ℤ) (extra : Fin 3 → List ℤ)
    (values parameter : Fin 3 → ℤ) : Site g extra → ℤ :=
  Sum.elim (fun s => evalRaw (values s.1+inputOffset R s.1) (parameter s.1) ((g s.1).rows.get s.2))
    (fun s => values s.1+(extra s.1).get s.2)

theorem candidate_eval_of_terminal (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra : Fin 3 → List ℤ)
    (values parameter : Fin 3 → ℤ)
    (hTerminal : ∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
      values (i+1)+outputOffset d i) (s : Site g extra) :
    (candidate g R d extra s).eval values = scale g * siteValue g R extra values parameter s := by
  rcases s with ⟨i,row⟩|⟨i,k⟩
  · simp only [candidate,siteValue,Sum.elim_inl]
    rw [groupForm_eval,← raw_numerator (g i).terminal _ _ _ _ (hTerminal i),
      ← mul_assoc,← B, factor_mul_B]
  · exact axisForm_eval g i _ values

def chosenCoordinates {g : Fin 3 → ClosingGroup} {R : ℤ}
    (res : ClosingResidues (A g) (B g) (C g) R) (a : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => res.base i+res.step*a i

def chosenParameters {g : Fin 3 → ClosingGroup} {R : ℤ}
    (res : ClosingResidues (A g) (B g) (C g) R) (a : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => (chosenCoordinates res a (i+1)+outputOffset res.deficit i -
    A g i*(chosenCoordinates res a i+inputOffset R i)-C g i) / B g i

theorem chosen_terminal {g : Fin 3 → ClosingGroup} {R : ℤ}
    (res : ClosingResidues (A g) (B g) (C g) R) (a : Fin 3 → ℤ) (i : Fin 3) :
    evalRaw (chosenCoordinates res a i+inputOffset R i) (chosenParameters res a i) (g i).terminal =
      chosenCoordinates res a (i+1)+outputOffset res.deficit i := by
  let values := chosenCoordinates res a
  let d := res.deficit
  have hDiv : B g i ∣ values (i+1)+outputOffset d i-A g i*(values i+inputOffset R i)-C g i := by
    obtain ⟨h₀,h₁,h₂⟩ := res.integer_parameters a
    fin_cases i
    · change B g 0 ∣ values 1 + -d - A g 0*(values 0+R)-C g 0
      simpa only [values,chosenCoordinates,d,sub_eq_add_neg] using h₀
    · change B g 1 ∣ values 2+0-A g 1*(values 1+0)-C g 1
      simpa only [values,chosenCoordinates,add_zero] using h₁
    · change B g 2 ∣ values 0+0-A g 2*(values 2+0)-C g 2
      simpa only [values,chosenCoordinates,add_zero] using h₂
  exact raw_terminal_value hDiv

/-- Select the cyclic input and output sites in their required residue
classes. The additional positions can include the earlier path and the
entire reserved interval apart from the second input. -/
theorem exists_closing_positions_with_residue (g : Fin 3 → ClosingGroup) (R : ℤ) (S : Finset ℤ)
    (extra : ℤ → Fin 3 → List ℤ) (hExtra : ∀ d i, (extra d i).Nodup)
    (hInput : ∀ d i, inputOffset R i ∉ extra d i)
    (res : ClosingResidues (A g) (B g) (C g) R) :
    let n := Fintype.card (Site g (extra res.deficit))
    ∃ (values parameter : Fin 3 → ℤ),
      (∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset res.deficit i) ∧
      Function.Injective (siteValue g R (extra res.deficit) values parameter) ∧
      (∀ s, siteValue g R (extra res.deficit) values parameter s ∉ S) ∧
      ∀ i, |values i| ≤ |res.base i|+res.step*((2*n*(n+S.card)+1 : ℕ) : ℤ) := by
  classical
  let d := res.deficit
  let scaleSites := S.image (scale g * ·)
  obtain ⟨a,hBound,hInj,hFresh⟩ := exists_distinct_on_progressions res.base res.step_pos.ne'
    (candidate g R d (extra d)) (candidate_injective g R d _ (hExtra d) (hInput d))
    (candidate_coeff_ne_zero g R d _) scaleSites
  let values := chosenCoordinates res a
  let parameter := chosenParameters res a
  have hTerm (i : Fin 3) :
      evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset d i :=
    chosen_terminal res a i
  refine ⟨values,parameter,hTerm,?_,?_,?_⟩
  · intro u v he
    apply hInj
    change (candidate g R d (extra d) u).eval values = (candidate g R d (extra d) v).eval values
    rw [candidate_eval_of_terminal g R d _ values parameter hTerm,
      candidate_eval_of_terminal g R d _ values parameter hTerm,he]
  · intro u hu
    apply hFresh u
    change (candidate g R d (extra d) u).eval values ∈ scaleSites
    rw [candidate_eval_of_terminal g R d _ values parameter hTerm]
    exact Finset.mem_image_of_mem _ hu
  · intro i
    have h₁ : 0 ≤ a i := by have := (hBound i).1; omega
    have h₂ := abs_add_le (res.base i) (res.step*a i)
    rw [abs_mul,abs_of_pos res.step_pos,abs_of_nonneg h₁] at h₂
    have hCard : scaleSites.card ≤ S.card := Finset.card_image_le
    apply h₂.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ res.step_pos.le
    exact (hBound i).2.trans (by exact_mod_cast (show 2*Fintype.card (Site g (extra d))*
      (Fintype.card (Site g (extra d))+scaleSites.card)+1 ≤
        2*Fintype.card (Site g (extra d))*(Fintype.card (Site g (extra d))+S.card)+1 by gcongr))

theorem exists_closing_positions (g : Fin 3 → ClosingGroup) (R : ℤ) (S : Finset ℤ)
    (extra : ℤ → Fin 3 → List ℤ) (hExtra : ∀ d i, (extra d i).Nodup)
    (hInput : ∀ d i, inputOffset R i ∉ extra d i) :
    ∃ (d : ℤ) (values parameter : Fin 3 → ℤ),
      (0 ≤ d ∧ d < B g 0) ∧
      (∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset d i) ∧
      Function.Injective (siteValue g R (extra d) values parameter) ∧
      ∀ s, siteValue g R (extra d) values parameter s ∉ S := by
  obtain ⟨res⟩ := closing_residues (A g) (B g) (C g) R (B_pos g)
  obtain ⟨values,parameter,hTerm,hInj,hFresh,_⟩ :=
    exists_closing_positions_with_residue g R S extra hExtra hInput res
  exact ⟨res.deficit,values,parameter,⟨res.deficit_nonneg,res.deficit_lt⟩,hTerm,hInj,hFresh⟩

end Lax902677Proofs.Compact.ClosingLayout

end

/-! ## Closing Negative -/

section

/-! The negative-slope spine rows used by a side-path closing assignment. -/

namespace Lax902677Proofs.Compact.ClosingLayout

open Lax902677Proofs.RootedChains Lax902677Proofs.TwoRootedChains

def negativeCoefficients (g : Fin 3 → ClosingGroup) (i : Fin 3) : ℤ × ℤ :=
  (factor g i * (g i).terminal.coeff.1,-factor g i)

def negativeForm (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ) (i : Fin 3) (offset : ℤ) :
    AffineForm (Fin 3) ℤ :=
  let c := negativeCoefficients g i
  ⟨branchForm i (i+1) c,
    c.1*input i + c.2*output i + factor g i*(B g i * offset + (g i).terminal.offset)⟩

private theorem next_ne (i : Fin 3) : i+1 ≠ i := by fin_cases i <;> decide

private theorem next_not_mutual (i j : Fin 3) : ¬(i = j+1 ∧ i+1 = j) := by
  fin_cases i <;> fin_cases j <;> decide

theorem negative_coefficients_bounds (g : Fin 3 → ClosingGroup) (i : Fin 3) :
    0 < (negativeCoefficients g i).1 ∧ (negativeCoefficients g i).2 < 0 := by
  have h : 0 < ((g i).terminal.coeff.1 : ℤ) := by exact_mod_cast (g i).A_pos
  exact ⟨mul_pos (factor_pos g i) h,neg_neg_of_pos (factor_pos g i)⟩

theorem negative_shape (g : Fin 3 → ClosingGroup) (i : Fin 3) :
    EndpointShape (scale g) (negativeCoefficients g i) :=
  ⟨fun h => ((negative_coefficients_bounds g i).2.ne h).elim,
    fun h => ((negative_coefficients_bounds g i).1.ne' h).elim⟩

theorem negativeForm_injective (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) : Function.Injective (negativeForm g input output i) := by
  intro a b h
  have eq := congrArg AffineForm.constant h
  simp only [negativeForm] at eq
  exact mul_left_cancel₀ (B_pos g i).ne' (add_right_cancel
    (mul_left_cancel₀ (factor_pos g i).ne' (add_left_cancel eq)))

theorem negativeForm_ne_negative (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    {i j : Fin 3} (h : i ≠ j) (a b : ℤ) :
    negativeForm g input output i a ≠ negativeForm g input output j b := by
  intro he
  exact crossing_branch_forms_ne (scale_pos g) (negative_shape g i) (negative_shape g j)
    (next_ne i).symm (next_ne j).symm h (fun e => h (add_right_cancel e))
    (next_not_mutual i j) (congrArg AffineForm.coeff he)

theorem negativeForm_ne_group (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i j : Fin 3) (a : ℤ) {r : RawRow} (hRow : r ∈ (g j).rows) :
    negativeForm g input output i a ≠ groupForm g input output j r := by
  intro h
  by_cases hij : i = j
  · subst j
    have eq := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) h
    have eq' : (negativeCoefficients g i).2 = factor g i*r.coeff.2 := by
      simpa [negativeForm,groupForm,branchForm,next_ne i,scaleCoefficients,solveGroup,solved] using eq
    have hNonneg : 0 ≤ factor g i*(r.coeff.2 : ℤ) :=
      mul_nonneg (factor_pos g i).le (by positivity)
    exact (not_lt_of_ge (eq' ▸ hNonneg)) (negative_coefficients_bounds g i).2
  · exact crossing_branch_forms_ne (scale_pos g) (negative_shape g i) (group_shape g hRow)
      (next_ne i).symm (next_ne j).symm hij (fun e => hij (add_right_cancel e))
      (next_not_mutual i j) (congrArg AffineForm.coeff h)

theorem negativeForm_ne_axis (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i j : Fin 3) (a b : ℤ) : negativeForm g input output i a ≠ axisForm g j b := by
  intro h
  by_cases hij : i = j
  · subst j
    have he := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff (i+1)) h
    exact (negative_coefficients_bounds g i).2.ne
      (by simpa [negativeForm,branchForm,axisForm,next_ne i] using he)
  · have he := congrArg (fun f : AffineForm (Fin 3) ℤ => f.coeff i) h
    exact (negative_coefficients_bounds g i).1.ne'
      (by simpa [negativeForm,branchForm,axisForm,hij] using he)

theorem negativeForm_coeff_ne_zero (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) (offset : ℤ) : (negativeForm g input output i offset).coeff ≠ fun _ => 0 := by
  intro h
  exact (negative_coefficients_bounds g i).1.ne'
    (by simpa [negativeForm,branchForm] using congrFun h i)

end Lax902677Proofs.Compact.ClosingLayout

end

/-! ## Closing Signed -/

section

/-! Include the negative spine rows when choosing the actual integral
positions of a side-path closing triple. -/

namespace Lax902677Proofs.Compact.ClosingLayout

open Lax902677Proofs.RootedChains Lax902677Proofs.TwoRootedChains
open scoped BigOperators

abbrev SignedSite (g : Fin 3 → ClosingGroup) (extra negative : Fin 3 → List ℤ) :=
  Site g extra ⊕ (Σ i : Fin 3, Fin (negative i).length)

def signedCandidate (g : Fin 3 → ClosingGroup) (R d : ℤ) (extra negative : Fin 3 → List ℤ) :
    SignedSite g extra negative → AffineForm (Fin 3) ℤ :=
  Sum.elim (candidate g R d extra)
    (fun s => negativeForm g (inputOffset R) (outputOffset d) s.1 ((negative s.1).get s.2))

theorem signedCandidate_injective (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (extra negative : Fin 3 → List ℤ)
    (hExtra : ∀ i, (extra i).Nodup) (hInput : ∀ i, inputOffset R i ∉ extra i)
    (hNeg : ∀ i, (negative i).Nodup) : Function.Injective (signedCandidate g R d extra negative) := by
  rintro (u|⟨i,u⟩) (v|⟨j,v⟩) he
  · exact congrArg Sum.inl (candidate_injective g R d extra hExtra hInput he)
  · cases u with
    | inl u =>
      exact (negativeForm_ne_group g _ _ j u.1 _ (List.get_mem _ _) he.symm).elim
    | inr u => exact (negativeForm_ne_axis g _ _ j u.1 _ _ he.symm).elim
  · cases v with
    | inl v =>
      exact (negativeForm_ne_group g _ _ i v.1 _ (List.get_mem _ _) he).elim
    | inr v => exact (negativeForm_ne_axis g _ _ i v.1 _ _ he).elim
  · by_cases hij : i = j
    · subst j
      have hRow := negativeForm_injective g _ _ i he
      have hIndex : u = v := Fin.ext ((hNeg i).getElem_inj_iff.mp hRow)
      subst v
      rfl
    · exact (negativeForm_ne_negative g _ _ hij _ _ he).elim

theorem signedCandidate_moves (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (extra negative : Fin 3 → List ℤ) (s : SignedSite g extra negative) :
    (signedCandidate g R d extra negative s).coeff ≠ fun _ => 0 := by
  cases s with
  | inl s => exact candidate_coeff_ne_zero g R d extra s
  | inr s => exact negativeForm_coeff_ne_zero g _ _ _ _

def signedValue (g : Fin 3 → ClosingGroup) (R : ℤ) (extra negative : Fin 3 → List ℤ)
    (values parameter : Fin 3 → ℤ) : SignedSite g extra negative → ℤ :=
  Sum.elim (siteValue g R extra values parameter)
    (fun s => (negative s.1).get s.2-parameter s.1)

private theorem negativeForm_eval (g : Fin 3 → ClosingGroup) (input output : Fin 3 → ℤ)
    (i : Fin 3) (offset : ℤ) (values : Fin 3 → ℤ) :
    (negativeForm g input output i offset).eval values =
      factor g i * (A g i*(values i+input i) - (values (i+1)+output i) +
        B g i*offset + C g i) := by
  fin_cases i <;>
    simp [negativeForm,negativeCoefficients,AffineForm.eval,Fin.sum_univ_three,branchForm,A,C] <;> ring

theorem signedCandidate_eval_of_terminal (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (extra negative : Fin 3 → List ℤ) (values parameter : Fin 3 → ℤ)
    (hTerminal : ∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
      values (i+1)+outputOffset d i) (s : SignedSite g extra negative) :
    (signedCandidate g R d extra negative s).eval values =
      scale g * signedValue g R extra negative values parameter s := by
  rcases s with s|⟨i,k⟩
  · exact candidate_eval_of_terminal g R d extra values parameter hTerminal s
  · simp only [signedCandidate,signedValue,Sum.elim_inr]
    rw [negativeForm_eval,← hTerminal i,← factor_mul_B g i]
    simp only [evalRaw,A,B,C]
    ring

/-- The closing assignments can use both positive-slope seed labels and
the negative-slope internal vertices of the side-path gadget. -/
theorem exists_signed_closing_positions (g : Fin 3 → ClosingGroup) (R : ℤ) (S : Finset ℤ)
    (extra : ℤ → Fin 3 → List ℤ) (negative : Fin 3 → List ℤ)
    (hExtra : ∀ d i, (extra d i).Nodup)
    (hInput : ∀ d i, inputOffset R i ∉ extra d i) (hNeg : ∀ i, (negative i).Nodup)
    (res : ClosingResidues (A g) (B g) (C g) R) :
    let n := Fintype.card (SignedSite g (extra res.deficit) negative)
    ∃ values parameter : Fin 3 → ℤ,
      (∀ i, evalRaw (values i+inputOffset R i) (parameter i) (g i).terminal =
        values (i+1)+outputOffset res.deficit i) ∧
      Function.Injective (signedValue g R (extra res.deficit) negative values parameter) ∧
      (∀ s, signedValue g R (extra res.deficit) negative values parameter s ∉ S) ∧
      ∀ i, |values i| ≤ |res.base i|+res.step*((2*n*(n+S.card)+1 : ℕ) : ℤ) := by
  classical
  let d := res.deficit
  let scaleSites := S.image (scale g * ·)
  obtain ⟨a,hBound,hInjective,hFresh⟩ := exists_distinct_on_progressions res.base res.step_pos.ne'
    (signedCandidate g R d (extra d) negative)
    (signedCandidate_injective g R d _ _ (hExtra d) (hInput d) hNeg)
    (signedCandidate_moves g R d _ _) scaleSites
  let coordinates := chosenCoordinates res a
  let parameters := chosenParameters res a
  have he (s : SignedSite g (extra d) negative) :
      (signedCandidate g R d (extra d) negative s).eval coordinates =
        scale g * signedValue g R (extra d) negative coordinates parameters s :=
    signedCandidate_eval_of_terminal g R d _ _ coordinates parameters (chosen_terminal res a) s
  refine ⟨coordinates,parameters,chosen_terminal res a,?_,?_,?_⟩
  · intro u v h
    apply hInjective
    change (signedCandidate g R d (extra d) negative u).eval coordinates =
      (signedCandidate g R d (extra d) negative v).eval coordinates
    rw [he,he,h]
  · intro s hs
    apply hFresh s
    change (signedCandidate g R d (extra d) negative s).eval coordinates ∈ scaleSites
    rw [he]
    exact Finset.mem_image_of_mem _ hs
  · intro i
    have h₁ : 0 ≤ a i := by have := (hBound i).1; omega
    have h₂ := abs_add_le (res.base i) (res.step*a i)
    rw [abs_mul,abs_of_pos res.step_pos,abs_of_nonneg h₁] at h₂
    have hCard : scaleSites.card ≤ S.card := Finset.card_image_le
    apply h₂.trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ res.step_pos.le
    exact (hBound i).2.trans (by exact_mod_cast (show 2*Fintype.card (SignedSite g (extra d) negative)*
      (Fintype.card (SignedSite g (extra d) negative)+scaleSites.card)+1 ≤
        2*Fintype.card (SignedSite g (extra d) negative)*
          (Fintype.card (SignedSite g (extra d) negative)+S.card)+1 by gcongr))

end Lax902677Proofs.Compact.ClosingLayout

end

/-! ## Closing Balance -/

section

/-! Colour balance of the ordinary path, three closing chains, and optional
hub-leaf interval. -/

namespace Lax902677Proofs.Compact

open RootedChains

theorem closing_cycle_balance {A : Type} [DecidableEq A] (add : A → A → A)
    (w v s₀ s t : A) (ordinary first second third bridgeLabels bridgeColours : List A)
    (hOrdinary : output add w ordinary = v) (hFirst : output add v first = s₀)
    (hBridge : (s :: bridgeLabels).Perm (s₀ :: bridgeColours))
    (hSecond : output add s second = t) (hThird : output add t third = w) :
    (colours add w ordinary ++ colours add v first ++ bridgeColours ++
      colours add s second ++ colours add t third).Perm
    (labels add w ordinary ++ labels add v first ++ bridgeLabels ++
      labels add s second ++ labels add t third) := by
  apply List.perm_iff_count.mpr
  intro a
  have h₀ := congrArg (List.count a) (chain_balance add w ordinary)
  have h₁ := congrArg (List.count a) (chain_balance add v first)
  have h₂ := congrArg (List.count a) (chain_balance add s second)
  have h₃ := congrArg (List.count a) (chain_balance add t third)
  have hB := List.perm_iff_count.mp hBridge a
  simp only [hOrdinary,hFirst,hSecond,hThird,List.count_append,List.count_cons,List.count_nil]
    at h₀ h₁ h₂ h₃ hB ⊢
  omega

theorem closing_cycle_balance_with_interval {A B s d : ℤ} (P : IntervalPath A B s d)
    (w v t : ℤ) (ordinary first second third : List ℤ)
    (hOrdinary : output Int.add w ordinary = v)
    (hFirst : output Int.add v first = s-d)
    (hSecond : output Int.add s second = t) (hThird : output Int.add t third = w) :
    (colours Int.add w ordinary ++ colours Int.add v first ++ P.arrows.map Prod.snd ++
      colours Int.add s second ++ colours Int.add t third).Perm
    (labels Int.add w ordinary ++ labels Int.add v first ++ P.arrows.map Prod.fst ++
      labels Int.add s second ++ labels Int.add t third) :=
  closing_cycle_balance Int.add w v (s-d) s t ordinary first second third
    (P.arrows.map Prod.fst) (P.arrows.map Prod.snd) hOrdinary hFirst P.balance hSecond hThird

end Lax902677Proofs.Compact

end

/-! ## Ordinary Closing -/

section

/-! Assemble one ordinary path and a triple of closing forests with an
interval made from the available hub shifts. -/

namespace Lax902677Proofs.Compact

open RootedChains TwoRootedChains ClosingLayout

def closingOffsets (ordinary : List ℤ) (capacity : ℕ) : Fin 3 → List ℤ :=
  ![labels Int.add 0 ordinary,reservedOffsets capacity,[]]

def actualShifts (g : Fin 3 → ClosingGroup) (R : ℤ)
    (coordinates parameters : Fin 3 → ℤ) (i : Fin 3) : List ℤ :=
  (g i).shifts.map (evalRaw (coordinates i+inputOffset R i) (parameters i))

theorem actualShifts_output (g : Fin 3 → ClosingGroup) (R d : ℤ)
    (coordinates parameters : Fin 3 → ℤ) (i : Fin 3)
    (h : evalRaw (coordinates i+inputOffset R i) (parameters i) (g i).terminal =
      coordinates (i+1)+outputOffset d i) :
    output Int.add (coordinates i+inputOffset R i) (actualShifts g R coordinates parameters i) =
      coordinates (i+1)+outputOffset d i := by
  let v := coordinates i+inputOffset R i
  have he := map_chain_output rawAdd Int.add (evalRaw v (parameters i))
    (evalRaw_add _ _) rawStart (g i).shifts
  rw [evalRaw_start] at he
  exact he.trans h

structure IntegralClosing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) (aHub bHub : ℤ) where
  deficit : ℤ
  coordinates : Fin 3 → ℤ
  parameters : Fin 3 → ℤ
  capacity : ℕ
  capacity_bound : (capacity : ℤ) ≤ B g 0 + aHub*bHub
  deficit_nonneg : 0 ≤ deficit
  deficit_lt : deficit < B g 0
  interval : IntervalPath aHub bHub (coordinates 1) deficit
  interval_width : interval.width ≤ (capacity : ℤ)
  terminal : ∀ i, evalRaw (coordinates i+inputOffset (output Int.add 0 ordinary) i)
      (parameters i) (g i).terminal =
        coordinates (i+1)+outputOffset deficit i
  sites_injective : Function.Injective
    (signedValue g (output Int.add 0 ordinary) (closingOffsets ordinary capacity) negative
      coordinates parameters)
  sites_fresh : ∀ s,
    signedValue g (output Int.add 0 ordinary) (closingOffsets ordinary capacity) negative
      coordinates parameters s ∉ S
  interval_in_reserved : ∀ y ∈ interval.arrows.map Prod.fst,
    y-coordinates 1 ∈ reservedOffsets capacity
  coordinate_bound : ∀ i,
    let n := Fintype.card (SignedSite g (closingOffsets ordinary capacity) negative)
    |coordinates i| ≤ |A g 2*C g 1|+|C g 2|+|C g 1|+
      scale g*((2*n*(n+S.card)+1 : ℕ) : ℤ)

theorem exists_integral_closing_for_residues (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {aHub bHub : ℤ}
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup) (hHub : 0 ≤ aHub*bHub)
    (res : ClosingResidues (A g) (B g) (C g) (output Int.add 0 ordinary))
    (hStep : res.step = scale g) (hBase : ∀ i, |res.base i| ≤ |A g 2*C g 1|+|C g 2|+|C g 1|)
    (hInterval : ∀ s : ℤ, Nonempty (IntervalPath aHub bHub s res.deficit)) :
    ∃ Q : IntegralClosing g ordinary negative S aHub bHub, Q.deficit = res.deficit := by
  let R := output Int.add 0 ordinary
  let L := (B g 0+aHub*bHub).toNat
  let extra : ℤ → Fin 3 → List ℤ := fun _ => closingOffsets ordinary L
  have hN (d : ℤ) (i : Fin 3) : (extra d i).Nodup := by
    fin_cases i
    · exact (List.nodup_append.mp hOrdinary).1
    · exact reservedOffsets_nodup L
    · exact .nil
  have hExtra (d : ℤ) (i : Fin 3) : inputOffset R i ∉ extra d i := by
    fin_cases i
    · intro he
      change R ∈ labels Int.add 0 ordinary at he
      exact (List.nodup_append.mp hOrdinary).2.2 R he R (by simp [R]) rfl
    · intro he
      exact (lt_irrefl (0 : ℤ)) ((mem_reservedOffsets.mp he).2)
    · exact List.not_mem_nil
  obtain ⟨values,params,hTerm,hInj,hFresh,hMagnitude⟩ :=
    exists_signed_closing_positions g R S extra negative hN hExtra hNegative res
  obtain ⟨P⟩ := hInterval (values 1)
  have hW : P.width ≤ (L : ℤ) := by
    have hh : 0 ≤ B g 0+aHub*bHub := add_nonneg (B_pos g 0).le hHub
    rw [show (L : ℤ) = B g 0+aHub*bHub from Int.toNat_of_nonneg hh]
    exact P.width_upper.trans (by have h := res.deficit_lt; omega)
  have hCap : (L : ℤ) ≤ B g 0+aHub*bHub := by
    change ((B g 0+aHub*bHub).toNat : ℤ) ≤ _
    rw [Int.toNat_of_nonneg (add_nonneg (B_pos g 0).le hHub)]
  refine ⟨⟨res.deficit,values,params,L,hCap,res.deficit_nonneg,res.deficit_lt,P,hW,hTerm,hInj,hFresh,
    (fun y hy => interval_rows_inside_offsets P hW hy),?_⟩,rfl⟩
  intro i
  have hi := hMagnitude i
  rw [hStep] at hi
  exact hi.trans (add_le_add_left (hBase i) _)

theorem exists_integral_closing (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ) {aHub bHub : ℤ}
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup) (hHub : 0 ≤ aHub*bHub)
    (hInterval : ∀ s d : ℤ, 0 ≤ d → Nonempty (IntervalPath aHub bHub s d)) :
    Nonempty (IntegralClosing g ordinary negative S aHub bHub) := by
  obtain ⟨res,hS,hB⟩ := closing_residues_with_bounds (A g) (B g) (C g)
    (output Int.add 0 ordinary) (B_pos g)
  obtain ⟨Q,_⟩ := exists_integral_closing_for_residues g ordinary negative S hOrdinary hNegative
    hHub res hS hB (fun s => hInterval s _ res.deficit_nonneg)
  exact ⟨Q⟩

theorem exists_integral_closing_without_interval (g : Fin 3 → ClosingGroup) (ordinary : List ℤ)
    (negative : Fin 3 → List ℤ) (S : Finset ℤ)
    (hOrdinary : (labels Int.add 0 ordinary ++ [output Int.add 0 ordinary]).Nodup)
    (hNegative : ∀ i, (negative i).Nodup)
    (hR : B g 0 ∣ output Int.add 0 ordinary) (hC : ∀ i, B g i ∣ C g i) :
    ∃ Q : IntegralClosing g ordinary negative S 0 1, Q.deficit = 0 := by
  obtain ⟨res,hDeficit,hBase,hStep⟩ := closing_residues_without_interval_bound (A g) (B g) (C g)
    (output Int.add 0 ordinary) (B_pos g) hR hC
  have hB (i : Fin 3) : |res.base i| ≤ |A g 2*C g 1|+|C g 2|+|C g 1| := by
    rw [hBase]
    simp
    positivity
  obtain ⟨Q,hQ⟩ := exists_integral_closing_for_residues g ordinary negative S hOrdinary hNegative
    (aHub := 0) (bHub := 1) (by simp) res hStep hB (fun s => by
      rw [hDeficit]
      exact unit_interval_path (by decide : (0:ℤ) ≤ 0))
  exact ⟨Q,hQ.trans hDeficit⟩

theorem IntegralClosing.colours_balance {g : Fin 3 → ClosingGroup} {ordinary : List ℤ}
    {negative : Fin 3 → List ℤ} {S : Finset ℤ} {aHub bHub : ℤ}
    (P : IntegralClosing g ordinary negative S aHub bHub) :
    let R := output Int.add 0 ordinary
    let shifts := actualShifts g R P.coordinates P.parameters
    let w := P.coordinates 0
    let s := P.coordinates 1
    let t := P.coordinates 2
    (colours Int.add w ordinary ++ colours Int.add (w+R) (shifts 0) ++
      P.interval.arrows.map Prod.snd ++ colours Int.add s (shifts 1) ++
      colours Int.add t (shifts 2)).Perm
    (labels Int.add w ordinary ++ labels Int.add (w+R) (shifts 0) ++
      P.interval.arrows.map Prod.fst ++ labels Int.add s (shifts 1) ++
      labels Int.add t (shifts 2)) := by
  dsimp only
  apply closing_cycle_balance_with_interval P.interval
  · simpa only [add_zero] using output_translate (P.coordinates 0) 0 ordinary
  · exact actualShifts_output g _ _ P.coordinates P.parameters 0 (P.terminal 0)
  · simpa [inputOffset,outputOffset] using
      actualShifts_output g _ _ P.coordinates P.parameters 1 (P.terminal 1)
  · simpa [inputOffset,outputOffset] using
      actualShifts_output g _ _ P.coordinates P.parameters 2 (P.terminal 2)

theorem IntegralClosing.parameter_bound {g : Fin 3 → ClosingGroup} {ordinary : List ℤ}
    {negative : Fin 3 → List ℤ} {S : Finset ℤ} {aHub bHub : ℤ}
    (P : IntegralClosing g ordinary negative S aHub bHub) (i : Fin 3) :
    |P.parameters i| ≤
      |P.coordinates (i+1)+outputOffset P.deficit i| +
      |A g i*(P.coordinates i+inputOffset (output Int.add 0 ordinary) i)| + |C g i| := by
  let lhs := B g i*P.parameters i
  have h := P.terminal i
  change A g i*(P.coordinates i+inputOffset (output Int.add 0 ordinary) i) + lhs + C g i =
    P.coordinates (i+1)+outputOffset P.deficit i at h
  have hEq : lhs = P.coordinates (i+1)+outputOffset P.deficit i -
      A g i*(P.coordinates i+inputOffset (output Int.add 0 ordinary) i)-C g i := by omega
  have hB : 1 ≤ B g i := by have := B_pos g i; omega
  have hLe : |P.parameters i| ≤ |lhs| := by
    rw [show lhs = B g i*P.parameters i from rfl,abs_mul,abs_of_pos (B_pos g i)]
    exact le_mul_of_one_le_left (abs_nonneg _) hB
  refine hLe.trans ?_
  rw [hEq]
  have hSub (a b : ℤ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  exact (hSub _ _).trans (add_le_add_left (hSub _ _) _)

end Lax902677Proofs.Compact

end

/-! ## Closing Sites -/

section

/-! Expose the labels of an integral closing through graph-friendly
lists for its three groups, ordinary path, and hub interval. -/

namespace Lax902677Proofs.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {g : Fin 3 → ClosingGroup} {ordinary : List ℤ} {negative : Fin 3 → List ℤ}
  {S : Finset ℤ} {A B : ℤ} (Q : IntegralClosing g ordinary negative S A B)

def input (i : Fin 3) : ℤ := Q.coordinates i + inputOffset (output Int.add 0 ordinary) i

def evalSite : SignedSite g (closingOffsets ordinary Q.capacity) negative → ℤ :=
  signedValue g (output Int.add 0 ordinary) (closingOffsets ordinary Q.capacity) negative
    Q.coordinates Q.parameters

noncomputable def reserved : Finset ℤ :=
  Finset.univ.image Q.evalSite

def groupRows (i : Fin 3) : List ℤ :=
  ((g i).rows.map (evalRaw (Q.input i) (Q.parameters i))) ++
    (negative i).map (fun o => o-Q.parameters i)

def groupIndex (i : Fin 3) (k : Fin (Q.groupRows i).length) :
    SignedSite g (closingOffsets ordinary Q.capacity) negative :=
  if h : k.val < (g i).rows.length then
    Sum.inl (Sum.inl ⟨i,⟨k.val,h⟩⟩)
  else
    Sum.inr ⟨i,⟨k.val-(g i).rows.length,by
      have hK := k.isLt
      simp only [groupRows,List.length_append,List.length_map] at hK
      omega⟩⟩

theorem groupIndex_eval (i : Fin 3) (k : Fin (Q.groupRows i).length) :
    Q.evalSite (Q.groupIndex i k) = (Q.groupRows i).get k := by
  by_cases h : k.val < (g i).rows.length
  · rw [groupIndex,dif_pos h]
    change evalRaw (Q.input i) (Q.parameters i) ((g i).rows.get ⟨k.val,h⟩) = _
    rw [List.get_eq_getElem,List.get_eq_getElem]
    unfold groupRows
    exact (by rw [List.getElem_append_left
      (show k.val < ((g i).rows.map (evalRaw (Q.input i) (Q.parameters i))).length by simpa),
      List.getElem_map])
  · rw [groupIndex,dif_neg h]
    change (negative i).get _-Q.parameters i = _
    rw [List.get_eq_getElem,List.get_eq_getElem]
    unfold groupRows
    simp only [List.getElem_append_right
      (show ((g i).rows.map (evalRaw (Q.input i) (Q.parameters i))).length ≤ k.val by
        simpa only [List.length_map] using Nat.le_of_not_gt h),List.getElem_map,List.length_map]

theorem groupIndex_occupied {i j : Fin 3} {k : Fin (Q.groupRows i).length}
    {l : Fin (Q.groupRows j).length} (h : Q.groupIndex i k = Q.groupIndex j l) : i = j := by
  by_cases hk : k.val < (g i).rows.length <;> by_cases hl : l.val < (g j).rows.length
  · simp only [groupIndex,dif_pos hk,dif_pos hl,Sum.inl.injEq,Sigma.mk.injEq] at h
    exact h.1
  · simp only [groupIndex,dif_pos hk,dif_neg hl,reduceCtorEq] at h
  · simp only [groupIndex,dif_neg hk,dif_pos hl,reduceCtorEq] at h
  · simp only [groupIndex,dif_neg hk,dif_neg hl,Sum.inr.injEq,Sigma.mk.injEq] at h
    exact h.1

theorem groupIndex_injective (i : Fin 3) : Function.Injective (Q.groupIndex i) := by
  intro k l h
  by_cases hk : k.val < (g i).rows.length <;> by_cases hl : l.val < (g i).rows.length
  · simp only [groupIndex,dif_pos hk,dif_pos hl,Sum.inl.injEq,Sigma.mk.injEq,
      heq_eq_eq,true_and,Fin.mk.injEq] at h
    exact Fin.ext h
  · simp only [groupIndex,dif_pos hk,dif_neg hl,reduceCtorEq] at h
  · simp only [groupIndex,dif_neg hk,dif_pos hl,reduceCtorEq] at h
  · simp only [groupIndex,dif_neg hk,dif_neg hl,Sum.inr.injEq,Sigma.mk.injEq,
      heq_eq_eq,true_and,Fin.mk.injEq] at h
    exact Fin.ext (by omega)

theorem groupRows_nodup (i : Fin 3) : (Q.groupRows i).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro k l h
  apply Q.groupIndex_injective i
  apply Q.sites_injective
  change Q.evalSite (Q.groupIndex i k) = Q.evalSite (Q.groupIndex i l)
  rwa [Q.groupIndex_eval,Q.groupIndex_eval]

theorem groupRows_site {i : Fin 3} {z : ℤ} (h : z ∈ Q.groupRows i) :
    ∃ k : Fin (Q.groupRows i).length, Q.evalSite (Q.groupIndex i k) = z := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨k,Q.groupIndex_eval i k⟩

theorem groupRows_fresh {i : Fin 3} {z : ℤ} (h : z ∈ Q.groupRows i) : z ∉ S := by
  obtain ⟨k,rfl⟩ := Q.groupRows_site h
  exact Q.sites_fresh (Q.groupIndex i k)

theorem groupRows_protected {i : Fin 3} {z : ℤ} (h : z ∈ Q.groupRows i) :
    z ∈ Q.reserved := by
  obtain ⟨k,rfl⟩ := Q.groupRows_site h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (Q.groupIndex i k))

theorem groupRows_disjoint {i j : Fin 3} (hij : i ≠ j) :
    (Q.groupRows i).Disjoint (Q.groupRows j) := by
  intro z hi hj
  obtain ⟨k,hk⟩ := Q.groupRows_site hi
  obtain ⟨l,hl⟩ := Q.groupRows_site hj
  exact hij (Q.groupIndex_occupied (Q.sites_injective (hk.trans hl.symm)))

def axisIndex (i : Fin 3) (k : Fin ((closingOffsets ordinary Q.capacity) i).length) :
    SignedSite g (closingOffsets ordinary Q.capacity) negative :=
  Sum.inl (Sum.inr ⟨i,k⟩)

theorem axisIndex_ne_groupIndex {i j : Fin 3}
    (k : Fin ((closingOffsets ordinary Q.capacity) i).length) (l : Fin (Q.groupRows j).length) :
    Q.axisIndex i k ≠ Q.groupIndex j l := by
  unfold axisIndex groupIndex
  split <;> simp

def pathRows : List ℤ := labels Int.add (Q.coordinates 0) ordinary

theorem pathRows_site {z : ℤ} (h : z ∈ Q.pathRows) :
    ∃ k : Fin ((closingOffsets ordinary Q.capacity) 0).length,
      Q.evalSite (Q.axisIndex 0 k) = z := by
  have he : Q.pathRows = (labels Int.add 0 ordinary).map (Q.coordinates 0+·) := by
    simpa only [add_zero,pathRows] using labels_translate (Q.coordinates 0) 0 ordinary
  rw [he,List.mem_map] at h
  obtain ⟨d,hd,rfl⟩ := h
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hd
  exact ⟨k,rfl⟩

theorem intervalRows_site {z : ℤ} (h : z ∈ Q.interval.arrows.map Prod.fst) :
    ∃ k : Fin ((closingOffsets ordinary Q.capacity) 1).length,
      Q.evalSite (Q.axisIndex 1 k) = z := by
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (Q.interval_in_reserved z h)
  refine ⟨k,?_⟩
  change Q.coordinates 1 + (reservedOffsets Q.capacity).get k = z
  rw [hk]
  omega

theorem pathRows_fresh {z : ℤ} (h : z ∈ Q.pathRows) : z ∉ S := by
  obtain ⟨k,rfl⟩ := Q.pathRows_site h
  exact Q.sites_fresh (Q.axisIndex 0 k)

theorem intervalRows_fresh {z : ℤ} (h : z ∈ Q.interval.arrows.map Prod.fst) : z ∉ S := by
  obtain ⟨k,rfl⟩ := Q.intervalRows_site h
  exact Q.sites_fresh (Q.axisIndex 1 k)

theorem pathRows_nodup (h : (labels Int.add 0 ordinary).Nodup) : Q.pathRows.Nodup := by
  have he := labels_translate (Q.coordinates 0) 0 ordinary
  rw [add_zero] at he
  change (labels Int.add (Q.coordinates 0) ordinary).Nodup
  rw [he]
  exact h.map (fun _ _ => add_left_cancel)

theorem pathRows_ne_groupRows {i : Fin 3} :
    Q.pathRows.Disjoint (Q.groupRows i) := by
  intro z ht hg
  obtain ⟨k,hk⟩ := Q.pathRows_site ht
  obtain ⟨l,hl⟩ := Q.groupRows_site hg
  exact Q.axisIndex_ne_groupIndex k l (Q.sites_injective (hk.trans hl.symm))

theorem intervalRows_ne_groupRows {i : Fin 3} :
    (Q.interval.arrows.map Prod.fst).Disjoint (Q.groupRows i) := by
  intro z ht hg
  obtain ⟨k,hk⟩ := Q.intervalRows_site ht
  obtain ⟨l,hl⟩ := Q.groupRows_site hg
  exact Q.axisIndex_ne_groupIndex k l (Q.sites_injective (hk.trans hl.symm))

theorem pathRows_ne_intervalRows :
    Q.pathRows.Disjoint (Q.interval.arrows.map Prod.fst) := by
  intro z hp hi
  obtain ⟨k,hk⟩ := Q.pathRows_site hp
  obtain ⟨l,hl⟩ := Q.intervalRows_site hi
  have he := Q.sites_injective (hk.trans hl.symm)
  have hh : (0 : Fin 3) = 1 := by
    simp only [axisIndex,Sum.inl.injEq,Sum.inr.injEq,Sigma.mk.injEq] at he
    exact he.1
  contradiction

end Lax902677Proofs.Compact.IntegralClosing

end

/-! ## Prepared Closing -/

section

/-! A prepared piece fixes its graph vertices and affine rows before
the numerical coordinates of a closing round are chosen. -/

namespace Lax902677Proofs.Compact

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def preparedValues (g : ClosingGroup) (negative : List ℤ) (w x : ℤ) : List ℤ :=
  g.rows.map (evalRaw w x) ++ negative.map (fun o => o-x)

def auxiliaryClosingBound (oldRows reservedRows : ℕ) (K w x : ℤ) : ℤ :=
  5*((20*(10+oldRows+24+reservedRows)+1 : ℕ) : ℤ)+6*(2*K+|x|+|w|)

structure PreparedClosing (base : PartialRows parent root) where
  group : ClosingGroup
  negative : List ℤ
  negative_nodup : negative.Nodup
  keys : Finset V
  restore : Finset V
  install : ∀ (w x K : ℤ) (reserved : Finset ℤ) (P : PartialRows parent root),
    RoundPiece.Keeps base P →
    (∀ a ∈ base.rows.map Prod.snd, |a| ≤ K) →
    (∀ v ∈ keys, v ∉ P.used) → restore ⊆ P.temporary →
    (preparedValues group negative w x).Nodup →
    (∀ a ∈ preparedValues group negative w x, a ∉ P.rows.map Prod.snd) →
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst).toFinset = keys ∧ Q.restore = restore ∧
      Q.newTemporary = ∅ ∧ Q.Transfer [w] [evalRaw w x group.terminal] ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a ∈ preparedValues group negative w x ∨
        (a ∉ reserved ∧ |a| ≤ auxiliaryClosingBound (P.rows.map Prod.snd).toFinset.card
          reserved.card K w x)

namespace PreparedClosing

variable {base : PartialRows parent root} (P : PreparedClosing base)

def roundPiece (w x : ℤ) : RoundPiece V :=
  ⟨P.keys,P.restore,(preparedValues P.group P.negative w x).toFinset,
    [w],[evalRaw w x P.group.terminal]⟩

theorem roundPiece_installable (w x K C : ℤ) (ambient : Finset V) (reserved : Finset ℤ)
    (start : PartialRows parent root) (hStart : RoundPiece.Keeps base start)
    (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ K)
    (hN : (preparedValues P.group P.negative w x).Nodup)
    (hSites : ∀ a ∈ preparedValues P.group P.negative w x, |a| ≤ C)
    (hAux : auxiliaryClosingBound ambient.card reserved.card K w x ≤ C) :
    (P.roundPiece w x).Installable start ambient reserved (fun a => |a| ≤ C) := by
  intro old hKeep hAmbient hReady
  obtain ⟨Q,hKeys,hRestore,hTemp,hTransfer,hNew⟩ :=
    P.install w x K reserved old (RoundPiece.Keeps.trans hStart hKeep) hBase hReady.1 hReady.2.1 hN
      (fun a ha => hReady.2.2 a (List.mem_toFinset.mpr ha))
  refine ⟨Q,⟨hKeys,hRestore,hTemp,hTransfer,?_,?_⟩⟩
  · intro z hz
    exact (hNew z hz).imp List.mem_toFinset.mpr And.left
  · intro z hz
    rcases hNew z hz with ha|⟨_,ha⟩
    · exact hSites z ha
    · have hCard : (old.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
        have hh : (old.rows.map Prod.fst).toFinset ⊆ ambient :=
          fun _ h => hAmbient _ (List.mem_toFinset.mp h)
        rw [List.toFinset_card_of_nodup old.values_nodup,List.length_map]
        simpa only [List.toFinset_card_of_nodup old.keys_nodup,List.length_map] using Finset.card_le_card hh
      apply ha.trans (?_ : auxiliaryClosingBound _ _ _ _ _ ≤ _)
      apply le_trans _ hAux
      simp only [auxiliaryClosingBound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      have hh : ((old.rows.map Prod.snd).toFinset.card : ℤ) ≤ ambient.card := by
        exact_mod_cast hCard
      linarith

end PreparedClosing

end Lax902677Proofs.Compact

end
