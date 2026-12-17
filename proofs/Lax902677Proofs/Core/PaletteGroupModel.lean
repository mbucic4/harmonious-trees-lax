import Lax902677Proofs.Core.PaletteBudgets
import Lax902677Proofs.Core.PaletteRawLoad
import Lax902677Proofs.Core.ProductTail
import Lax902677Proofs.Core.UniformWalk
import Lax902677Proofs.FiniteExpectations

/-! ## Palette Raw Survival -/

section

/-! The segment incidence bounds make the raw palette walks survive deletion. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades DenseExact

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I]

theorem probability_dead_palette_word_le_of_incidences
    {A : Type*} [Fintype A] (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r) (hD : 0 < D)
    (law : FiniteLaw I) (digits : FiniteLaw A)
    (residue : A → ZMod n) (groups : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hStart : liveSite rows columns (sideVertex forward base))
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift law.weight (deletedSiteIndicator columns) y else 0) ≤ δ)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) law.weight (deletedSiteIndicator rows) y ≤ δ) :
    (digits.pair (law.pair law)).probability (fun p => ¬ ∀ e ∈
      realisedWord shift (paletteWord shift r D p.2 (residue p.1) (groups p.1)) (sideVertex forward base),
        isLiveEdge rows columns e) ≤ (2 + 4 * (D : ℝ)) * (2 * δ) := by
  classical
  let P := shiftAverage shift law.weight
  let Pstar := shiftAverage (fun i => -shift i) law.weight
  let a := deletedSiteIndicator rows
  let b := deletedSiteIndicator columns
  let u (x : ZMod n) := if x ∈ rows then P b x else 0
  let v := Pstar a
  have hIndicator (S : Finset (ZMod n)) (x : ZMod n) : 0 ≤ deletedSiteIndicator S x := by
    unfold deletedSiteIndicator
    split_ifs <;> norm_num
  have hP (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : ZMod n) : 0 ≤ P f x :=
    sum_nonneg (fun i _ => mul_nonneg (law.nonnegative i) (hf _))
  have hPstar (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : ZMod n) : 0 ≤ Pstar f x :=
    sum_nonneg (fun i _ => mul_nonneg (law.nonnegative i) (hf _))
  have hU (x : ZMod n) : 0 ≤ u x := by
    unfold u
    split_ifs
    · exact hP b (hIndicator columns) x
    · exact le_rfl
  have hV (x : ZMod n) : 0 ≤ v x := hPstar a (hIndicator rows) x
  have hAt (j : Fin D) (x : ZMod n) :
      x ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n) :=
    mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ r), by simp⟩
  have hSingle (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (j : Fin D) (x : ZMod n) :
      f x ≤ ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), f y :=
    single_le_sum (fun y _ => hf y) (hAt j x)
  have hTwo (j : Fin D) :
      (∀ x, (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), P v y) ≤ δ) ∧
      (∀ x, (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), Pstar (P b) y) ≤ 2 * δ) := by
    have h := palette_two_step_deletion_bounds shift law.weight law.nonnegative law.total
      (univ \ rows) (univ \ columns) r ((r ^ j.val : ℕ) : ZMod n) δ
    simp only [mem_sdiff, mem_univ, true_and, ite_not] at h
    exact h (hRows j) (hColumns j)
  have hQR (j : Fin D) := (hTwo j).1
  have hQC (j : Fin D) := (hTwo j).2
  have hRow (j : Fin D) (x : ZMod n) :
      (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), doubleAverage shift law.weight forward a y) ≤ 2 * δ := by
    have h : doubleAverage shift law.weight forward a = P v := by
      funext y
      cases forward
      · exact doubleAverage_agrees shift law.weight a y
      · rfl
    rw [h]
    exact (hQR j x).trans (by linarith)
  have hCol (j : Fin D) (x : ZMod n) :
      (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), doubleAverage shift law.weight forward b y) ≤ 2 * δ := by
    have h : doubleAverage shift law.weight forward b = Pstar (P b) := by
      funext y
      cases forward
      · rfl
      · exact (doubleAverage_agrees shift law.weight b y).symm
    rw [h]
    exact hQC j x
  let j₀ : Fin D := ⟨0, hD⟩
  refine probability_dead_palette_word_le shift hr law digits residue groups forward base rows columns
    (2 * δ) hStart ?_ ?_ hRow hCol
  · cases forward
    · change v base ≤ 2 * δ
      exact ((hSingle v hV j₀ base).trans (hColumns j₀ base)).trans (by linarith)
    · have hBase : base ∈ rows := hStart
      change P b base ≤ 2 * δ
      have hValue : u base = P b base := if_pos hBase
      rw [← hValue]
      exact ((hSingle u hU j₀ base).trans (hRows j₀ base)).trans (by linarith)
  · cases forward
    · change Pstar (P b) base ≤ 2 * δ
      exact (hSingle (Pstar (P b)) (hPstar _ (hP _ (hIndicator columns))) j₀ base).trans (hQC j₀ base)
    · change P v base ≤ 2 * δ
      exact ((hSingle (P v) (hP _ hV) j₀ base).trans (hQR j₀ base)).trans (by linarith)

end Lax902677Proofs.Compact

end

/-! ## Palette Sampling -/

section

/-! Sample the independent offset, word groups, and initial two moves. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades DenseExact TradeWalk

private theorem rotate_paired_law {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (a : FiniteLaw A) (b : FiniteLaw B) (c : FiniteLaw C) :
    ((a.pair b).pair c).map (fun p => ((p.2, p.1.1), p.1.2)) = (c.pair a).pair b := by
  classical
  let e : (A × B) × C ≃ (C × A) × B :=
    { toFun := fun p => ((p.2, p.1.1), p.1.2)
      invFun := fun p => ((p.1.2, p.2), p.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply FiniteLaw.ext_weight
  intro x
  have he (p : (A × B) × C) : ((p.2, p.1.1), p.1.2) = x ↔ p = e.symm x := e.eq_symm_apply.symm
  simp_rw [FiniteLaw.map, he, sum_ite_eq', mem_univ, ite_true]
  change a.weight x.1.2 * b.weight x.2 * c.weight x.1.1 =
    c.weight x.1.1 * a.weight x.1.2 * b.weight x.2
  ring

universe u v w

variable {n : ℕ} [NeZero n] {I : Type u} {A : Type v} [Fintype I] [Fintype A]

noncomputable def paletteDrawLaw (initial : FiniteLaw I) (groups : FiniteLaw A) :
    FiniteLaw ((A × ZMod n) × (I × I)) :=
  (groups.pair (FiniteLaw.uniform (ZMod n))).pair (initial.pair initial)

def paletteDrawWord (shift : I → ZMod n) (r D : ℕ)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (draw : (A × ZMod n) × (I × I)) : List (I × I) :=
  paletteWord shift r D draw.2 draw.1.2 (choose draw.1.1)

def paletteDrawFinish (shift : I → ZMod n) (r D : ℕ)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start : ZMod n) (draw : (A × ZMod n) × (I × I)) : ZMod n :=
  let d := shiftSum shift (paletteDrawWord shift r D choose draw)
  if forward then start + d else start - d

omit [NeZero n] [Fintype I] [Fintype A] in
theorem paletteDraw_traces (shift : I → ZMod n) (r D : ℕ)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start : ZMod n) (draw : (A × ZMod n) × (I × I)) :
    WalkCycles.Traces Edge.source Edge.target
      (realisedWord shift (paletteDrawWord shift r D choose draw) (sideVertex forward start))
      (sideVertex forward start) (sideVertex forward (paletteDrawFinish shift r D choose forward start draw)) := by
  have h := realisedWord_traces shift (paletteDrawWord shift r D choose draw) (sideVertex forward start)
  cases forward <;> exact h

theorem paletteDraw_uniform (shift : I → ZMod n) {r D : ℕ} (hBase : n ≤ r ^ D)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start target : ZMod n) :
    (paletteDrawLaw initial groups).probability
      (fun p => paletteDrawFinish shift r D choose forward start p = target) = 1 / (n : ℝ) := by
  let rotated := ((initial.pair initial).pair groups).pair (FiniteLaw.uniform (ZMod n))
  have hRot : (paletteDrawLaw initial groups).map (fun p => ((p.2, p.1.1), p.1.2)) = rotated :=
    rotate_paired_law groups _ (initial.pair initial)
  let finish (p : ((I × I) × A) × ZMod n) :=
    let d := shiftSum shift (paletteWord shift r D p.1.1 p.2 (choose p.1.2))
    if forward then start + d else start - d
  have hP : (paletteDrawLaw initial groups).probability
      (fun p => paletteDrawFinish shift r D choose forward start p = target) =
      rotated.probability (fun p => finish p = target) := by
    rw [← hRot, FiniteLaw.probability_map]
    rfl
  rw [hP]
  have h := paletteWord_uniform_finish shift hBase ((initial.pair initial).pair groups) Prod.fst
    (choose ∘ Prod.snd) (sideVertex forward start) target
  cases forward
  · simpa only [rotated, sideVertex, Bool.false_eq_true, ite_false, realisedFinish, Sum.inr.injEq,
      Function.comp_apply, ZMod.card, finish] using h
  · simpa only [rotated, sideVertex, ite_true, realisedFinish, Sum.inl.injEq,
      Function.comp_apply, ZMod.card, finish] using h

theorem exists_uniform_live_palette_walk {U : Type w} [Fintype U] [Nonempty U] [DecidableEq I]
    (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r) (hD : 0 < D) (hBase : n ≤ r ^ D)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (rows columns : Finset (ZMod n)) (place : U → ZMod n) (start : U)
    {δ : ℝ} (hδ : 0 ≤ δ) (hSmall : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4)
    (hLive : ∀ x, liveSite rows columns (sideVertex forward (place x)))
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift initial.weight (deletedSiteIndicator columns) y else 0) ≤ δ)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) initial.weight (deletedSiteIndicator rows) y ≤ δ) :
    let len := 2 + 4 * D * (r - 1)
    let law := paletteDrawLaw initial groups
    let raw (x : U) p := realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward (place x))
    ∃ P : UniformLiveWalk.{w, max w u v} shift rows columns (sideVertex forward ∘ place) start (len + len),
      ∀ i x, @FiniteLaw.expect P.Sample P.finite P.law (fun p => pathLoad (P.path p) i x) ≤
        2 * (law.expect (fun p => pathLoad (raw start p) i x) +
          (∑ t, law.expect (fun p => pathLoad (raw t p) i x)) / (Fintype.card U : ℝ)) := by
  intro len law raw
  let finish (x : U) p := paletteDrawFinish shift r D choose forward (place x) p
  apply exists_uniform_live_walk shift rows columns _ (sideVertex forward) start raw finish (fun _ => law)
    (fun x p => paletteDraw_traces shift r D choose forward (place x) p)
    (fun x p => realisedWord_valid shift (paletteDrawWord shift r D choose p) (sideVertex forward (place x)))
    (fun x p => paletteWord_path_length shift hr p.2 p.1.2 (choose p.1.1) (sideVertex forward (place x)))
    (c := 1 / (n : ℝ)) (by exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))))
    (fun x y => paletteDraw_uniform shift hBase initial groups choose forward (place x) y)
  intro x
  exact (probability_dead_palette_word_le_of_incidences shift hr hD initial
    (groups.pair (FiniteLaw.uniform (ZMod n))) Prod.snd (choose ∘ Prod.fst) forward (place x)
    rows columns hδ (hLive x) hRows hColumns).trans hSmall

end Lax902677Proofs.Compact

end

/-! ## Live Path Family -/

section

/-! Combining the uniform row and column walks for the margin correction. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles DenseExact

universe u v w

variable {G I : Type*} {R : Type u} {C : Type v}
variable [AddCommGroup G] [DecidableEq G] [Fintype I] [DecidableEq I] [Fintype R] [Fintype C]

omit [AddCommGroup G] in
private theorem uniform_destination_image {U A : Type*} [Fintype U] [Nonempty U] [Fintype A]
    (law : FiniteLaw A) (dest : A → U) (hDest : ∀ u, law.probability (fun p => dest p = u) = 1 / (Fintype.card U : ℝ))
    (label : U → G) (x : G) : law.probability (fun p => label (dest p) = x) =
      (∑ u : U, if label u = x then 1 else 0) / (Fintype.card U : ℝ) := by
  classical
  have hMap : law.map dest = FiniteLaw.uniform U := by
    apply FiniteLaw.ext_weight
    intro u
    rw [← FiniteLaw.probability_atom (law.map dest), FiniteLaw.probability_map, hDest]
    simp [FiniteLaw.uniform, one_div]
  rw [← FiniteLaw.probability_map law dest (fun u => label u = x), hMap]
  unfold FiniteLaw.probability
  rw [sum_div]
  apply sum_congr rfl
  intro u _
  by_cases hu : label u = x <;> simp [hu, FiniteLaw.uniform, one_div]

variable {shift : I → G} {row : R → G} {col : C → G} (rows columns : Finset G)

omit [Fintype I] in
/-- Joined live walks supply the entire path family with its exact endpoint laws. -/
theorem exists_margin_path_family [Nonempty R] [Nonempty C] {L : ℕ}
    (rowWalk : ∀ r, UniformLiveWalk.{u, w} shift rows columns (fun x => Sum.inl (row x)) r L)
    (colWalk : ∀ c, UniformLiveWalk.{v, w} shift rows columns (fun y => Sum.inr (col y)) c L) :
    ∃ (Sample : Sum R C → Type w) (finite : ∀ z, Fintype (Sample z)),
      let _ := finite
      ∃ P : MarginPathFamily shift row col Sample,
      (∀ z p, (P.path z p).length ≤ L) ∧
      (∀ z p e, e ∈ P.path z p → isLiveEdge rows columns e) ∧
      (∀ x, P.rowMass x = (∑ r : R, if row r = x then 1 else 0) / (Fintype.card R : ℝ)) ∧
      (∀ y, P.columnMass y = (∑ c : C, if col c = y then 1 else 0) / (Fintype.card C : ℝ)) ∧
      (∀ r i x, P.meanLoad (.inl r) i x = @FiniteLaw.expect (rowWalk r).Sample (rowWalk r).finite
        (rowWalk r).law (fun p => pathLoad ((rowWalk r).path p) i x)) ∧
      (∀ c i x, P.meanLoad (.inr c) i x = @FiniteLaw.expect (colWalk c).Sample (colWalk c).finite
        (colWalk c).law (fun p => pathLoad ((colWalk c).path p) i x)) := by
  classical
  let Sample : Sum R C → Type w
    | .inl r => (rowWalk r).Sample
    | .inr c => (colWalk c).Sample
  let finite (z : Sum R C) : Fintype (Sample z) := match z with
    | .inl r => (rowWalk r).finite
    | .inr c => (colWalk c).finite
  let _ (z : Sum R C) : Fintype (Sample z) := finite z
  let P : MarginPathFamily shift row col Sample := {
    law := fun | .inl r => (rowWalk r).law | .inr c => (colWalk c).law
    path := fun | .inl r, p => (rowWalk r).path p | .inr c, p => (colWalk c).path p
    finish := fun | .inl r, p => .inl (row ((rowWalk r).dest p)) | .inr c, p => .inr (col ((colWalk c).dest p))
    traces := fun | .inl r, p => (rowWalk r).traces p | .inr c, p => (colWalk c).traces p
    valid := fun | .inl r, p, e, he => ((rowWalk r).valid p e he).1
                 | .inr c, p, e, he => ((colWalk c).valid p e he).1
    rowMass := fun x => (∑ r : R, if row r = x then 1 else 0) / (Fintype.card R : ℝ)
    columnMass := fun y => (∑ c : C, if col c = y then 1 else 0) / (Fintype.card C : ℝ)
    row_probability := by
      intro z x
      cases z with
      | inl r =>
        let _ := (rowWalk r).finite
        change (rowWalk r).law.probability (fun p => Sum.inl (row ((rowWalk r).dest p)) =
          (Sum.inl x : Sum G G)) = _
        simpa only [Sum.inl.injEq] using uniform_destination_image (rowWalk r).law (rowWalk r).dest
          (rowWalk r).destination row x
      | inr c =>
        let _ := (colWalk c).finite
        change (colWalk c).law.probability (fun p => Sum.inr (col ((colWalk c).dest p)) =
          (Sum.inl x : Sum G G)) = 0
        simp [FiniteLaw.probability]
    column_probability := by
      intro z y
      cases z with
      | inl r =>
        let _ := (rowWalk r).finite
        change (rowWalk r).law.probability (fun p => Sum.inl (row ((rowWalk r).dest p)) =
          (Sum.inr y : Sum G G)) = 0
        simp [FiniteLaw.probability]
      | inr c =>
        let _ := (colWalk c).finite
        change (colWalk c).law.probability (fun p => Sum.inr (col ((colWalk c).dest p)) =
          (Sum.inr y : Sum G G)) = _
        simpa only [Sum.inr.injEq] using uniform_destination_image (colWalk c).law (colWalk c).dest
          (colWalk c).destination col y }
  refine ⟨Sample, finite, P, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · intro z
    cases z with
    | inl r => exact (rowWalk r).length
    | inr c => exact (colWalk c).length
  · intro z
    cases z with
    | inl r => exact fun p e he => ((rowWalk r).valid p e he).2
    | inr c => exact fun p e he => ((colWalk c).valid p e he).2

end Lax902677Proofs.Compact

end

/-! ## Palette Joined Bounds -/

section

/-! Load budgets after joining two independently sampled walks to a common endpoint. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V : Type*} [Fintype V] [Nonempty V]

theorem joined_unit_cost_le (raw joined : V → ℝ) (B : ℝ)
    (hBound : ∑ x, raw x ≤ B)
    (hJoin : ∀ x, joined x ≤ 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ))) :
    (∑ x, joined x) ≤ 4 * B := by
  have hCard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ x, 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ)) :=
      sum_le_sum (fun x _ => hJoin x)
    _ = 4 * ∑ x, raw x := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp [hCard.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (by norm_num)

omit [Nonempty V] in
theorem joined_weighted_cost_le (mass raw joined : V → ℝ) {B C m : ℝ}
    (hMass : ∀ x, 0 ≤ mass x) (hTotal : ∑ x, mass x ≤ m)
    (hRaw₀ : ∀ x, 0 ≤ raw x) (hRaw : ∑ x, raw x ≤ B)
    (hWeighted : ∑ x, mass x * raw x ≤ C)
    (hJoin : ∀ x, joined x ≤ 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ))) :
    (∑ x, mass x * joined x) ≤ 2 * (C + (m / (Fintype.card V : ℝ)) * B) := by
  have hMass₀ : 0 ≤ (∑ x, mass x) := sum_nonneg (fun x _ => hMass x)
  have hRawMass₀ : 0 ≤ (∑ x, raw x) := sum_nonneg (fun x _ => hRaw₀ x)
  have hM : 0 ≤ m := hMass₀.trans hTotal
  exact (joined_cost_with_source_mass mass raw joined raw hMass hJoin).trans
    (mul_le_mul_of_nonneg_left (add_le_add hWeighted
      (mul_le_mul (div_le_div_of_nonneg_right hTotal (Nat.cast_nonneg _)) hRaw hRawMass₀
        (div_nonneg hM (Nat.cast_nonneg _)))) (by norm_num))

theorem joined_total_weighted_cost_le (mass raw joined : V → ℝ) {B m : ℝ}
    (hMass : ∀ x, 0 ≤ mass x) (hTotal : ∑ x, mass x ≤ m)
    (hB : 0 ≤ B) (hRaw : ∀ x, raw x ≤ B)
    (hJoin : ∀ x, joined x ≤ 2 * (raw x + (∑ y, raw y) / (Fintype.card V : ℝ))) :
    (∑ x, mass x * joined x) ≤ 4 * m * B := by
  have hCard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hMean : (∑ y, raw y) / (Fintype.card V : ℝ) ≤ B := by
    rw [div_le_iff₀ hCard]
    have h := sum_le_sum (fun y (_ : y ∈ univ) => hRaw y)
    simpa [sum_const, nsmul_eq_mul, mul_comm] using h
  have hPoint (x : V) : joined x ≤ 4 * B := (hJoin x).trans (by linarith [hRaw x])
  calc
    _ ≤ ∑ x, mass x * (4 * B) := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hPoint x) (hMass x))
    _ = (∑ x, mass x) * (4 * B) := by rw [sum_mul]
    _ ≤ m * (4 * B) := mul_le_mul_of_nonneg_right hTotal (by positivity)
    _ = _ := by ring

end Lax902677Proofs.Compact

end

/-! ## Palette Margin Paths -/

section

/-! Transfer all three raw-walk load bounds to the uniform live path family. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact CycleTrades

universe u v t

variable {n : ℕ} [NeZero n] {I : Type u} {A : Type v} {U : Type t}
variable [Fintype I] [DecidableEq I] [Fintype A] [Fintype U] [Nonempty U]

theorem exists_palette_margin_paths (shift : I → ZMod n) {r D : ℕ}
    (hr : 0 < r) (hD : 0 < D) (hBase : n ≤ r ^ D)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (rows cols : Finset (ZMod n)) (row col : U → ZMod n)
    (hRow : ∀ s, row s ∈ rows) (hCol : ∀ s, col s ∈ cols)
    {δ : ℝ} (hδ : 0 ≤ δ) (hSmall : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift initial.weight (deletedSiteIndicator cols) y else 0) ≤ δ)
    (hCols : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) initial.weight (deletedSiteIndicator rows) y ≤ δ)
    (u v : U → ℝ) (hu₀ : ∀ s, 0 ≤ u s) (hv₀ : ∀ s, 0 ≤ v s)
    {m : ℝ} (hu : ∑ s, u s ≤ m) (hv : ∑ s, v s ≤ m)
    (B C E : I → ℝ) (hE : ∀ i, 0 ≤ E i) :
    let L := (2 + 4 * D * (r - 1)) + (2 + 4 * D * (r - 1))
    let raw (forward : Bool) (start : ZMod n) (i : I) (x : ZMod n) :=
      (paletteDrawLaw initial groups).expect (fun p =>
        pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)
    (∀ i x, (∑ s, raw true (row s) i x) ≤ B i) →
    (∀ i x, (∑ s, raw false (col s) i x) ≤ B i) →
    (∀ i x, (∑ s, u s * raw true (row s) i x) ≤ C i) →
    (∀ i x, (∑ s, v s * raw false (col s) i x) ≤ C i) →
    (∀ s i, (∑ x, raw true (row s) i x) ≤ E i) →
    (∀ s i, (∑ x, raw false (col s) i x) ≤ E i) →
    ∃ (Sample : Sum U U → Type (max u v t)) (finite : ∀ z, Fintype (Sample z)),
      let _ := finite
      ∃ P : MarginPathFamily shift row col Sample,
        (∀ z p, (P.path z p).length ≤ L) ∧
        (∀ z p e, e ∈ P.path z p → isLiveEdge rows cols e) ∧
        (∀ x, P.rowMass x = (∑ s, if row s = x then 1 else 0) / (Fintype.card U : ℝ)) ∧
        (∀ i x, (∑ s, P.meanLoad (.inl s) i x) + (∑ s, P.meanLoad (.inr s) i x) ≤ 8 * B i) ∧
        (∀ i x, P.weightedLoad u v i x ≤ 4 * (C i + (m / (Fintype.card U : ℝ)) * B i)) ∧
        ∀ i, (∑ x, P.weightedLoad u v i x) ≤ 8 * m * E i := by
  classical
  intro L raw hUR hUC hWR hWC hTR hTC
  have hRaw (forward : Bool) (start : ZMod n) (i : I) (x : ZMod n) : 0 ≤ raw forward start i x := by
    have h := (paletteDrawLaw initial groups).expect_le
      (f := fun _ => 0)
      (g := fun p => pathLoad
        (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)
      (fun _ => pathLoad_nonneg _ i x)
    rw [FiniteLaw.expect_const] at h
    exact h
  choose rowWalk hRW using fun s => exists_uniform_live_palette_walk shift hr hD hBase initial groups
    choose true rows cols row s hδ hSmall hRow hRows hCols
  choose colWalk hCW using fun s => exists_uniform_live_palette_walk shift hr hD hBase initial groups
    choose false rows cols col s hδ hSmall hCol hRows hCols
  obtain ⟨Sample, finite, P, hLen, hPath, hMassRow, _, hR, hC⟩ :=
    exists_margin_path_family rows cols rowWalk colWalk
  let rLoad (s : U) i x := P.meanLoad (.inl s) i x
  let cLoad (s : U) i x := P.meanLoad (.inr s) i x
  have hRBound (s : U) (i : I) (x : ZMod n) : rLoad s i x ≤
      2 * (raw true (row s) i x + (∑ s', raw true (row s') i x) / (Fintype.card U : ℝ)) :=
    (hR s i x).le.trans (hRW s i x)
  have hCBound (s : U) (i : I) (x : ZMod n) : cLoad s i x ≤
      2 * (raw false (col s) i x + (∑ s', raw false (col s') i x) / (Fintype.card U : ℝ)) :=
    (hC s i x).le.trans (hCW s i x)
  have hTotalJoin (place : U → ZMod n) (forward : Bool) (load : U → I → ZMod n → ℝ)
      (hBound : ∀ s i x, load s i x ≤
        2 * (raw forward (place s) i x + (∑ t, raw forward (place t) i x) / (Fintype.card U : ℝ)))
      (s : U) (i : I) :
      (∑ x, load s i x) ≤ 2 * ((∑ x, raw forward (place s) i x) +
        (∑ t, ∑ x, raw forward (place t) i x) / (Fintype.card U : ℝ)) := by
    refine (sum_le_sum (fun x _ => hBound s i x)).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, ← sum_div,
      show (∑ x, ∑ t, raw forward (place t) i x) = ∑ t, ∑ x, raw forward (place t) i x from sum_comm]
  refine ⟨Sample, finite, P, hLen, hPath, hMassRow, ?_, ?_, ?_⟩
  · intro i x
    have a := joined_unit_cost_le (fun s => raw true (row s) i x) (fun s => rLoad s i x) (B i)
      (hUR i x) (fun s => hRBound s i x)
    have b := joined_unit_cost_le (fun s => raw false (col s) i x) (fun s => cLoad s i x) (B i)
      (hUC i x) (fun s => hCBound s i x)
    change (∑ s, rLoad s i x) + (∑ s, cLoad s i x) ≤ _
    linarith
  · intro i x
    have a := joined_weighted_cost_le u (fun s => raw true (row s) i x) (fun s => rLoad s i x)
      hu₀ hu (fun s => hRaw true (row s) i x) (hUR i x) (hWR i x) (fun s => hRBound s i x)
    have b := joined_weighted_cost_le v (fun s => raw false (col s) i x) (fun s => cLoad s i x)
      hv₀ hv (fun s => hRaw false (col s) i x) (hUC i x) (hWC i x) (fun s => hCBound s i x)
    change (∑ s, u s * rLoad s i x) + (∑ s, v s * cLoad s i x) ≤ _
    linarith
  · intro i
    have a := joined_total_weighted_cost_le u (fun s => ∑ x, raw true (row s) i x)
      (fun s => ∑ x, rLoad s i x) hu₀ hu (hE i) (fun s => hTR s i)
      (fun s => hTotalJoin row true rLoad hRBound s i)
    have b := joined_total_weighted_cost_le v (fun s => ∑ x, raw false (col s) i x)
      (fun s => ∑ x, cLoad s i x) hv₀ hv (hE i) (fun s => hTC s i)
      (fun s => hTotalJoin col false cLoad hCBound s i)
    have eRow : (∑ x, ∑ s, u s * rLoad s i x) = ∑ s, u s * ∑ x, rLoad s i x := by
      rw [sum_comm]
      simp only [mul_sum]
    have eCol : (∑ x, ∑ s, v s * cLoad s i x) = ∑ s, v s * ∑ x, cLoad s i x := by
      rw [sum_comm]
      simp only [mul_sum]
    change (∑ x, ((∑ s, u s * rLoad s i x) + (∑ s, v s * cLoad s i x))) ≤ _
    rw [sum_add_distrib, eRow, eCol]
    linarith

end Lax902677Proofs.Compact

end

/-! ## Palette Group Law -/

section

/-! How uniform selection of a palette group controls the usage of each type. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {I : Type*}

/-- At most one group contains the specified type, since the groups are disjoint. -/
theorem uniform_group_cost_le {M : ℕ} (hM : 0 < M) (group : Fin M × Fin 4 ↪ I)
    (i : I) (cost : Fin M → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hCost : ∀ j, cost j ≤ A)
    (hZero : ∀ j, (∀ k : Fin 4, group (j, k) ≠ i) → cost j ≤ 0) :
    let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (FiniteLaw.uniform (Fin M)).expect cost ≤ A / M := by
  classical
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  by_cases hi : ∃ t : Fin M × Fin 4, group t = i
  · obtain ⟨⟨j₀, k₀⟩, hj₀⟩ := hi
    have hPoint (j : Fin M) : cost j ≤ if j = j₀ then A else 0 := by
      by_cases hj : j = j₀
      · simp [hj, hCost]
      · rw [if_neg hj]
        apply hZero
        intro k hk
        exact hj (congrArg Prod.fst (group.injective (hk.trans hj₀.symm)))
    apply ((FiniteLaw.uniform (Fin M)).expect_le hPoint).trans_eq
    unfold FiniteLaw.expect
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, FiniteLaw.uniform,
      Fintype.card_fin, div_eq_mul_inv, mul_comm]
  · have hPoint (j : Fin M) : cost j ≤ 0 := hZero j (fun k hk => hi ⟨(j, k), hk⟩)
    exact ((FiniteLaw.uniform (Fin M)).expect_le hPoint).trans
      (by simpa only [FiniteLaw.expect_const] using (show 0 ≤ A / (M : ℝ) by positivity))

end Lax902677Proofs.Compact

end

/-! ## Palette Sample Load -/

section

/-! Average the raw matching-cell load over the independent palette sample. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades DenseExact

variable {n : ℕ} [NeZero n] {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

theorem weighted_palette_draw_load_le (shift : I → ZMod n) {r D : ℕ}
    (hr : 0 < r) (hD : 0 < D) (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (i : I) (target : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x) (H : ℝ)
    (hSegment : ∀ j : Fin D, ∀ v, ∑ x ∈ shiftSegment r v ((r ^ j.val : ℕ) : ZMod n), mass x ≤ H) :
    let count (a : A) := ∑ j : Fin D,
      (((realisedWord shift (choose a j).word (sideVertex forward 0)).map traversalType).count i : ℝ)
    (paletteDrawLaw initial groups).expect (fun p => ∑ x, mass x * pathLoad
      (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward x)) i target) ≤
      (2 * initial.weight i + groups.expect count) * H := by
  intro count
  unfold paletteDrawLaw
  rw [FiniteLaw.expect_pair]
  refine ((groups.pair (FiniteLaw.uniform (ZMod n))).expect_le (g := fun a =>
    2 * H * initial.weight i + count a.1 * H) (fun a => ?_)).trans_eq ?_
  · exact weighted_palette_word_load_le shift hr hD initial forward a.2 (choose a.1) i target mass hMass H hSegment
  · rw [FiniteLaw.expect_pair]
    simp only [FiniteLaw.expect_const, FiniteLaw.expect_add, FiniteLaw.expect_mul_right]
    ring

private theorem product_expect_coordinate {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B]
    (laws : V → FiniteLaw B) (j : V) (f : B → ℝ) :
    (FiniteLaw.product laws).expect (fun p => f (p j)) = (laws j).expect f := by
  have he : (FiniteLaw.product laws).map (fun (p : V → B) => p j) = laws j := by
    apply FiniteLaw.ext_weight
    intro x
    rw [← FiniteLaw.probability_atom, FiniteLaw.probability_map, CompactDense.product_coordinate_atom]
  change (FiniteLaw.product laws).expect (f ∘ fun p => p j) = _
  simpa only [he] using
    (FiniteLaw.expect_map (FiniteLaw.product laws) (fun (p : V → B) => p j) f).symm

omit [Fintype I] [DecidableEq I] in
theorem product_group_count_le {M D : ℕ} [Nonempty (Fin M)]
    (hM : 0 < M) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (cost : Fin D → Fin M → ℝ) (i : I) {H : ℝ} (hH : 0 ≤ H)
    (hCost : ∀ j k, cost j k ≤ H)
    (hZero : ∀ j k, (∀ s, slot (j, k, s) ≠ i) → cost j k ≤ 0) :
    let groupLaw := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    groupLaw.expect (fun p => ∑ j, cost j (p j)) ≤ (D : ℝ) * H / M := by
  intro groupLaw
  have he : groupLaw.expect (fun p => ∑ j, cost j (p j)) =
      ∑ j, (FiniteLaw.uniform (Fin M)).expect (cost j) := by
    simp only [FiniteLaw.expect, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact product_expect_coordinate (fun _ : Fin D => FiniteLaw.uniform (Fin M)) j (cost j)
  rw [he]
  have hPoint (j : Fin D) : (FiniteLaw.uniform (Fin M)).expect (cost j) ≤ H / M := by
    let fibre : Fin M × Fin 4 ↪ I := ⟨fun q => slot (j, q), fun q₁ q₂ he => congrArg Prod.snd (slot.injective he)⟩
    exact uniform_group_cost_le hM fibre i (cost j) hH (hCost j) (hZero j)
  exact (sum_le_sum (fun j _ => hPoint j)).trans_eq (by
    simp [nsmul_eq_mul, ← mul_div_assoc])

end Lax902677Proofs.Compact

end

/-! ## Palette Group Model -/

section

/-! Uniformly sample the actual path types and the disjoint digit groups. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact CycleTrades

variable {I : Type*} [Fintype I] [DecidableEq I] {n D M : ℕ} [NeZero n]

noncomputable def palettePathTypeLaw [Nonempty (Fin D)] [Nonempty (Fin M)]
    (slot : Fin D × Fin M × Fin 4 ↪ I) : FiniteLaw I :=
  (FiniteLaw.uniform (Fin D × Fin M × Fin 4)).map slot

theorem palettePathTypeLaw_weight [Nonempty (Fin D)] [Nonempty (Fin M)]
    (slot : Fin D × Fin M × Fin 4 ↪ I) (i : I) :
    (palettePathTypeLaw slot).weight i = if i ∈ Set.range slot then 1 / (4 * (D : ℝ) * M) else 0 := by
  classical
  rw [← FiniteLaw.probability_atom, palettePathTypeLaw, FiniteLaw.probability_map]
  by_cases hi : i ∈ Set.range slot
  · obtain ⟨s, rfl⟩ := hi
    have he (t : Fin D × Fin M × Fin 4) : slot t = slot s ↔ t = s := slot.injective.eq_iff
    simp_rw [he, FiniteLaw.probability_atom]
    simp only [Set.mem_range_self, ite_true, FiniteLaw.uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat, one_div]
    ring_nf
  · rw [if_neg hi]
    unfold FiniteLaw.probability
    exact sum_eq_zero (fun s _ => if_neg (fun h => hi ⟨s, h⟩))

def paletteDigitGroups (shift : I → ZMod n) (r : ℕ) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (draw : Fin D → Fin M) (j : Fin D) : DigitPathGroup shift ((r ^ j.val : ℕ) : ZMod n) where
  x := slot (j, draw j, 0)
  y := slot (j, draw j, 1)
  z := slot (j, draw j, 2)
  w := slot (j, draw j, 3)
  represents := hStep j (draw j)

omit [Fintype I] [DecidableEq I] [NeZero n] in
theorem paletteDigitGroups_word_types (shift : I → ZMod n) (r : ℕ) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (draw : Fin D → Fin M) (j : Fin D) (forward : Bool) :
    ((realisedWord shift (paletteDigitGroups shift r slot hStep draw j).word
      (sideVertex forward 0)).map traversalType) =
      [slot (j, draw j, 1), slot (j, draw j, 0), slot (j, draw j, 3), slot (j, draw j, 2)] := by
  cases forward <;> rfl

theorem paletteDigitGroups_expected_count_le [Nonempty (Fin D)] [Nonempty (Fin M)]
    (shift : I → ZMod n) (r : ℕ) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (i : I) :
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    groups.expect (fun draw => ∑ j : Fin D,
      (((realisedWord shift (paletteDigitGroups shift r slot hStep draw j).word (sideVertex forward 0)).map traversalType).count i : ℝ)) ≤
      16 * (D : ℝ) ^ 2 * (palettePathTypeLaw slot).weight i := by
  classical
  intro groups
  simp_rw [paletteDigitGroups_word_types]
  let count (j : Fin D) (k : Fin M) : ℝ :=
    ([slot (j, k, 1), slot (j, k, 0), slot (j, k, 3), slot (j, k, 2)].count i : ℝ)
  change (groups.expect (fun draw => ∑ j, count j (draw j))) ≤ _
  rw [palettePathTypeLaw_weight]
  have hM : 0 < M := by simpa using Fintype.card_pos (α := Fin M)
  have hD : 0 < D := by simpa using Fintype.card_pos (α := Fin D)
  by_cases hi : i ∈ Set.range slot
  · rw [if_pos hi]
    have h := product_group_count_le hM slot count i (show (0 : ℝ) ≤ 4 by norm_num)
      (fun j k => by
        have hLen := List.count_le_length (a := i)
          (l := [slot (j, k, 1), slot (j, k, 0), slot (j, k, 3), slot (j, k, 2)])
        norm_num at hLen
        dsimp only [count]
        exact_mod_cast hLen)
      (fun j k hm => by simp [count, hm])
    refine h.trans_eq ?_
    have hDpos : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
    have hMpos : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    field_simp [hDpos, hMpos]
    ring
  · have hZero (j : Fin D) (k : Fin M) : count j k = 0 := by
      have hp (s : Fin 4) : slot (j, k, s) ≠ i := fun hs => hi ⟨_, hs⟩
      simp [count, hp]
    simp only [hZero, sum_const_zero, FiniteLaw.expect_const, hi, ite_false, mul_zero, le_refl]

theorem palettePathTypeLaw_quota_lower [Nonempty (Fin D)] [Nonempty (Fin M)]
    (slot : Fin D × Fin M × Fin 4 ↪ I) (q : I → ℕ) {p N w : ℝ}
    (hw : 0 < w) (hCount : p ≤ 16 * (4 * (D : ℝ) * M))
    (hQuota : ∀ j k s, N / w ≤ p * q (slot (j, k, s))) (i : I) :
    N * (palettePathTypeLaw slot).weight i / (16 * w) ≤ q i := by
  classical
  rw [palettePathTypeLaw_weight]
  by_cases hi : i ∈ Set.range slot
  · obtain ⟨⟨j, k, s⟩, rfl⟩ := hi
    rw [if_pos (Set.mem_range_self (j, k, s))]
    have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin D))
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (by simpa using Fintype.card_pos (α := Fin M))
    exact path_type_quota_lower hw (by positivity) hCount (hQuota j k s) (Nat.cast_nonneg _)
  · simp only [hi, ite_false, mul_zero, zero_div]
    exact Nat.cast_nonneg _

theorem weighted_palette_draw_load_of_groups [Nonempty (Fin D)] [Nonempty (Fin M)]
    (shift : I → ZMod n) {r : ℕ} (hr : 0 < r) (slot : Fin D × Fin M × Fin 4 ↪ I)
    (hStep : ∀ (j : Fin D) (k : Fin M),
      (shift (slot (j, k, 1)) - shift (slot (j, k, 0))) + (shift (slot (j, k, 3)) - shift (slot (j, k, 2))) =
        ((r ^ j.val : ℕ) : ZMod n))
    (forward : Bool) (i : I) (target : ZMod n) (mass : ZMod n → ℝ) (hMass : ∀ x, 0 ≤ mass x)
    {H : ℝ} (hH : 0 ≤ H)
    (hSegment : ∀ j : Fin D, ∀ v, ∑ x ∈ shiftSegment r v ((r ^ j.val : ℕ) : ZMod n), mass x ≤ H) :
    let initial := palettePathTypeLaw slot
    let groups := FiniteLaw.product (fun _ : Fin D => FiniteLaw.uniform (Fin M))
    (paletteDrawLaw initial groups).expect (fun p => ∑ x, mass x * pathLoad
      (realisedWord shift (paletteDrawWord shift r D (paletteDigitGroups shift r slot hStep) p)
        (sideVertex forward x)) i target) ≤ (2 + 16 * (D : ℝ) ^ 2) * H * initial.weight i := by
  intro initial groups
  have hD : 0 < D := by simpa using Fintype.card_pos (α := Fin D)
  refine (weighted_palette_draw_load_le shift hr hD initial groups (paletteDigitGroups shift r slot hStep)
    forward i target mass hMass H hSegment).trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (paletteDigitGroups_expected_count_le shift r slot hStep forward i)) hH).trans_eq ?_
  change (2 * initial.weight i + 16 * (D : ℝ) ^ 2 * initial.weight i) * H = _
  ring

end Lax902677Proofs.Compact

end
