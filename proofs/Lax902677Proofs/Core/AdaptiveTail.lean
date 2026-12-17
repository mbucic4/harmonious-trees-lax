import Lax902677Proofs.FiniteExpectations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Exponential tails for bounded increments in the sequential palette exposure. -/

namespace Lax902677Proofs.Compact

open DenseExact Finset
open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def extendLaw (μ : FiniteLaw A) (next : A → FiniteLaw B) : FiniteLaw (A × B) where
  weight p := μ.weight p.1 * (next p.1).weight p.2
  nonnegative p := mul_nonneg (μ.nonnegative _) ((next _).nonnegative _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, FiniteLaw.total, mul_one]

theorem expect_extendLaw (μ : FiniteLaw A) (next : A → FiniteLaw B) (f : A × B → ℝ) :
    (extendLaw μ next).expect f = μ.expect (fun a => (next a).expect (fun b => f (a, b))) := by
  unfold FiniteLaw.expect
  rw [Fintype.sum_prod_type]
  simp only [extendLaw, mul_sum, mul_assoc]

noncomputable def emptyHistoryWeight (A : Type*) [Fintype A] : FiniteLaw (Fin 0 → A) :=
  FiniteLaw.uniform (Fin 0 → A)

noncomputable def historyLaw (next : ∀ n, (Fin n → A) → FiniteLaw A) :
    ∀ n, FiniteLaw (Fin n → A)
  | 0 => emptyHistoryWeight A
  | n + 1 => (extendLaw (historyLaw next n) (next n)).map (fun p => Fin.snoc p.1 p.2)

def supportedHistory (next : ∀ n, (Fin n → A) → FiniteLaw A) :
    ∀ n, (Fin n → A) → Prop
  | 0, _ => True
  | n + 1, path => supportedHistory next n (Fin.init path) ∧
      0 < (next n (Fin.init path)).weight (path (Fin.last n))

private theorem history_weight_succ (next : ∀ n, (Fin n → A) → FiniteLaw A) (n : ℕ)
    (path : Fin (n + 1) → A) :
    (historyLaw next (n + 1)).weight path =
      (historyLaw next n).weight (Fin.init path) * (next n (Fin.init path)).weight (path (Fin.last n)) := by
  classical
  let prev := Fin.init path
  let entry := path (Fin.last n)
  rw [← FiniteLaw.probability_atom (historyLaw next (n + 1)) path, historyLaw, FiniteLaw.probability_map]
  unfold FiniteLaw.probability
  have hMatch (p : (Fin n → A) × A) : Fin.snoc p.1 p.2 = path ↔ p = (prev, entry) := by
    constructor
    · intro h
      apply Prod.ext
      · simpa only [Fin.init_snoc] using congrArg Fin.init h
      · simpa only [Fin.snoc_last] using congrFun h (Fin.last n)
    · rintro rfl
      exact Fin.snoc_init_self path
  simp_rw [hMatch]
  rw [sum_ite_eq', if_pos (mem_univ _)]
  rfl

theorem supportedHistory_of_weight_pos (next : ∀ n, (Fin n → A) → FiniteLaw A) (n : ℕ)
    (path : Fin n → A) (hPos : 0 < (historyLaw next n).weight path) : supportedHistory next n path := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [history_weight_succ] at hPos
    have hp := (historyLaw next n).nonnegative (Fin.init path)
    have hl := (next n (Fin.init path)).nonnegative (path (Fin.last n))
    have hPrefix : 0 < (historyLaw next n).weight (Fin.init path) := by
      by_contra! h
      have he := le_antisymm h hp
      simp [he] at hPos
    have hLast : 0 < (next n (Fin.init path)).weight (path (Fin.last n)) := by
      by_contra! h
      have he := le_antisymm h hl
      simp [he] at hPos
    exact ⟨ih _ hPrefix, hLast⟩

def historyScore (increment : ∀ n, (Fin n → A) → A → ℝ) : ∀ n, (Fin n → A) → ℝ
  | 0, _ => 0
  | n + 1, path => historyScore increment n (Fin.init path) + increment n (Fin.init path) (path (Fin.last n))

private theorem expect_history_succ (next : ∀ n, (Fin n → A) → FiniteLaw A) (n : ℕ)
    (f : (Fin (n + 1) → A) → ℝ) :
    (historyLaw next (n + 1)).expect f =
      (historyLaw next n).expect (fun h => (next n h).expect (fun a => f (Fin.snoc h a))) := by
  rw [historyLaw, FiniteLaw.expect_map, expect_extendLaw]
  rfl

omit [Fintype A] in
private theorem historyScore_snoc (increment : ∀ n, (Fin n → A) → A → ℝ) (n : ℕ)
    (path : Fin n → A) (last : A) :
    historyScore increment (n + 1) (Fin.snoc path last) = historyScore increment n path + increment n path last := by
  simp [historyScore, Fin.init_snoc]

private theorem bounded_increment_moment (μ : FiniteLaw A) (f : A → ℝ) {H t m : ℝ}
    (hH : 0 < H) (ht : 0 ≤ t) (hRange : ∀ x, 0 ≤ f x ∧ f x ≤ H) (hMean : μ.expect f ≤ m) :
    μ.expect (fun x => Real.exp (t * f x)) ≤ Real.exp (((Real.exp (t * H) - 1) / H) * m) := by
  let c := (Real.exp (t * H) - 1) / H
  have hc : 0 ≤ c := by
    have h : 1 ≤ Real.exp (t * H) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
    exact div_nonneg (sub_nonneg.mpr h) hH.le
  have hPoint (x : A) : Real.exp (t * f x) ≤ 1 + c * f x := by
    let p := f x / H
    have hp : 0 ≤ p := div_nonneg (hRange x).1 hH.le
    have hp₁ : p ≤ 1 := (div_le_one hH).mpr (hRange x).2
    have hConv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * H))
      (sub_nonneg.mpr hp₁) hp (show (1 - p) + p = 1 by ring)
    have hArg : (1 - p) • (0 : ℝ) + p • (t * H) = t * f x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      dsimp [p]
      field_simp
    rw [hArg, Real.exp_zero] at hConv
    calc
      _ ≤ (1 - p) • (1 : ℝ) + p • Real.exp (t * H) := hConv
      _ = _ := by
        simp only [smul_eq_mul, mul_one]
        dsimp [p, c]
        ring
  calc
    _ ≤ μ.expect (fun x => 1 + c * f x) := μ.expect_le hPoint
    _ = 1 + c * μ.expect f := by rw [μ.expect_add, μ.expect_const, μ.expect_mul_left]
    _ ≤ 1 + c * m := add_le_add le_rfl (mul_le_mul_of_nonneg_left hMean hc)
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (c * m)

theorem history_score_moment (next : ∀ n, (Fin n → A) → FiniteLaw A)
    (increment : ∀ n, (Fin n → A) → A → ℝ) (mean : ℕ → ℝ)
    {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t)
    (hRange : ∀ i h a, 0 ≤ increment i h a ∧ increment i h a ≤ H)
    (hMean : ∀ i h, (next i h).expect (increment i h) ≤ mean i) (n : ℕ) :
    (historyLaw next n).expect (fun path => Real.exp (t * historyScore increment n path)) ≤
      Real.exp (((Real.exp (t * H) - 1) / H) * ∑ i ∈ range n, mean i) := by
  let c := (Real.exp (t * H) - 1) / H
  induction n with
  | zero => simp [historyScore]
  | succ n ih =>
    rw [expect_history_succ]
    have hPoint (h : Fin n → A) :
        (next n h).expect (fun a => Real.exp (t * historyScore increment (n + 1) (Fin.snoc h a))) ≤
          Real.exp (t * historyScore increment n h) * Real.exp (c * mean n) := by
      simp_rw [historyScore_snoc, mul_add, Real.exp_add]
      rw [FiniteLaw.expect_mul_left]
      exact mul_le_mul_of_nonneg_left (bounded_increment_moment (next n h) _ hH ht (hRange n h)
        (hMean n h)) (Real.exp_nonneg _)
    refine ((historyLaw next n).expect_le hPoint).trans ?_
    rw [FiniteLaw.expect_mul_right]
    apply (mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)).trans_eq
    rw [sum_range_succ, mul_add, Real.exp_add]

/-- Conditional bounds on the mean of each increment suffice. The law of
the next increment can otherwise depend on the entire observed history. -/
theorem history_score_tail (next : ∀ n, (Fin n → A) → FiniteLaw A)
    (increment : ∀ n, (Fin n → A) → A → ℝ) (mean : ℕ → ℝ)
    {H t : ℝ} (hH : 0 < H) (ht : 0 ≤ t)
    (hRange : ∀ i h a, 0 ≤ increment i h a ∧ increment i h a ≤ H)
    (hMean : ∀ i h, (next i h).expect (increment i h) ≤ mean i) (n : ℕ) (threshold : ℝ) :
    (historyLaw next n).probability (fun path => threshold ≤ historyScore increment n path) ≤
      Real.exp (-(t * threshold) + ((Real.exp (t * H) - 1) / H) * ∑ i ∈ range n, mean i) := by
  refine ((historyLaw next n).exponential_tail (historyScore increment n) ht threshold).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_left (history_score_moment next increment mean hH ht hRange hMean n)
    (Real.exp_nonneg _)

/-- The palette bound with arbitrary logarithmic failure parameter. -/
theorem history_palette_tail (next : ∀ n, (Fin n → A) → FiniteLaw A)
    (increment : ∀ n, (Fin n → A) → A → ℝ) (mean : ℕ → ℝ)
    {H w : ℝ} (hH : 0 < H) (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hRange : ∀ i h a, 0 ≤ increment i h a ∧ increment i h a ≤ H)
    (hMean : ∀ i h, (next i h).expect (increment i h) ≤ mean i) (hNonneg : ∀ i, 0 ≤ mean i)
    (n : ℕ) (b : ℝ) :
    (historyLaw next n).probability
      (fun path => w * (∑ i ∈ range n, mean i) + b * H / Real.log w ≤ historyScore increment n path) ≤
      Real.exp (-b) := by
  let M := ∑ i ∈ range n, mean i
  let t := Real.log w / H
  have hLogPos : 0 < Real.log w := zero_lt_one.trans_le hLog
  have ht : 0 ≤ t := div_nonneg hLogPos.le hH.le
  have hexp : Real.exp (t * H) = w := by
    rw [show t * H = Real.log w from div_mul_cancel₀ _ hH.ne', Real.exp_log hw]
  apply (history_score_tail next increment mean hH ht hRange hMean n _).trans
  rw [hexp]
  apply Real.exp_le_exp.mpr
  change -(t * (w * M + b * H / Real.log w)) + (w - 1) / H * M ≤ -b
  have hRewrite : -(t * (w * M + b * H / Real.log w)) + (w - 1) / H * M =
      -b - (((Real.log w - 1) * w + 1) * M / H) := by
    dsimp [t]
    field_simp
    ring
  rw [hRewrite]
  have hM : 0 ≤ M := sum_nonneg fun i _ => hNonneg i
  have hC : 0 ≤ (Real.log w - 1) * w + 1 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hLog) hw.le) zero_le_one
  exact sub_le_self _ (div_nonneg (mul_nonneg hC hM) hH.le)

/-- Simultaneous exposure bounds can be realised by one history which takes
only supported choices, even when the next law depends on the whole history. -/
theorem exists_history_palette_bounds {C : Type*} [Fintype C]
    (next : ∀ n, (Fin n → A) → FiniteLaw A)
    (increment : C → ∀ n, (Fin n → A) → A → ℝ) (mean : C → ℕ → ℝ)
    {H w : ℝ} (hH : 0 < H) (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hRange : ∀ c i h a, 0 ≤ increment c i h a ∧ increment c i h a ≤ H)
    (hMean : ∀ c i h, (next i h).expect (increment c i h) ≤ mean c i)
    (hNonneg : ∀ c i, 0 ≤ mean c i) (n : ℕ) (b : C → ℝ)
    (hBudget : (∑ c, Real.exp (-b c)) < 1) :
    ∃ path, supportedHistory next n path ∧ ∀ c,
      historyScore (increment c) n path < w * (∑ i ∈ range n, mean c i) + b c * H / Real.log w := by
  classical
  let law := historyLaw next n
  let bad (c : C) (path : Fin n → A) :=
    w * (∑ i ∈ range n, mean c i) + b c * H / Real.log w ≤ historyScore (increment c) n path
  have hFail : law.probability (fun p => ∃ c, bad c p) < 1 := by
    apply (law.probability_exists_le_sum bad).trans_lt
    exact (sum_le_sum (fun c _ => history_palette_tail next (increment c) (mean c) hH hw hLog
      (hRange c) (hMean c) (hNonneg c) n (b c))).trans_lt hBudget
  have hGood : 0 < law.probability (fun p => ¬ ∃ c, bad c p) := by
    rw [FiniteLaw.probability_not]
    linarith
  have hExists : ∃ p, 0 < law.weight p ∧ ¬ ∃ c, bad c p := by
    by_contra! hNo
    have hZero : law.probability (fun p => ¬ ∃ c, bad c p) = 0 := by
      unfold FiniteLaw.probability
      apply sum_eq_zero
      intro p _
      by_cases hp : ∃ c, bad c p
      · simp [hp]
      · have hWeight : law.weight p = 0 := by
          apply le_antisymm _ (law.nonnegative p)
          exact le_of_not_gt (fun h => hp (hNo p h))
        simp [hWeight]
    rw [hZero] at hGood
    exact (lt_irrefl _ hGood)
  obtain ⟨p, hp, hOk⟩ := hExists
  exact ⟨p, supportedHistory_of_weight_pos next n p hp, fun c => lt_of_not_ge (fun hc => hOk ⟨c, hc⟩)⟩

/-- Different tests may use different per-step ranges in a common history. -/
theorem exists_history_palette_bounds_varying {C : Type*} [Fintype C]
    (next : ∀ n, (Fin n → A) → FiniteLaw A)
    (increment : C → ∀ n, (Fin n → A) → A → ℝ) (mean : C → ℕ → ℝ)
    (H : C → ℝ) (hH : ∀ c, 0 < H c) {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hRange : ∀ c i h a, 0 ≤ increment c i h a ∧ increment c i h a ≤ H c)
    (hMean : ∀ c i h, (next i h).expect (increment c i h) ≤ mean c i)
    (hNonneg : ∀ c i, 0 ≤ mean c i) (n : ℕ) (b : C → ℝ)
    (hBudget : (∑ c, Real.exp (-b c)) < 1) :
    ∃ path, supportedHistory next n path ∧ ∀ c,
      historyScore (increment c) n path < w * (∑ i ∈ range n, mean c i) + b c * H c / Real.log w := by
  let norm (c : C) (i : ℕ) (h : Fin i → A) (a : A) := increment c i h a / H c
  let mean' (c : C) (i : ℕ) := mean c i / H c
  have hBound (c : C) (i : ℕ) (h : Fin i → A) (a : A) : 0 ≤ norm c i h a ∧ norm c i h a ≤ 1 :=
    ⟨div_nonneg (hRange c i h a).1 (hH c).le, (div_le_one (hH c)).mpr (hRange c i h a).2⟩
  have hMean' (c : C) (i : ℕ) (h : Fin i → A) : (next i h).expect (norm c i h) ≤ mean' c i := by
    simp only [norm, mean', div_eq_mul_inv, FiniteLaw.expect_mul_right]
    exact mul_le_mul_of_nonneg_right (hMean c i h) (inv_nonneg.mpr (hH c).le)
  obtain ⟨path, hp, h⟩ := exists_history_palette_bounds next norm mean' (by norm_num : 0 < (1 : ℝ)) hw hLog
    hBound hMean' (fun c i => div_nonneg (hNonneg c i) (hH c).le) n b hBudget
  refine ⟨path, hp, fun c => ?_⟩
  have hNorm (k : ℕ) (path : Fin k → A) :
      historyScore (norm c) k path = historyScore (increment c) k path / H c := by
    induction k with
    | zero => simp [historyScore]
    | succ k ih => simp only [historyScore, norm, ← add_div, ih]
  have hh := h c
  rw [hNorm n path, div_lt_iff₀ (hH c)] at hh
  refine hh.trans_eq ?_
  simp only [mean', ← sum_div, mul_one]
  field_simp [(hH c).ne', (show Real.log w ≠ 0 by linarith)]

noncomputable def guardedHistoryIncrement (good : ∀ n, (Fin n → A) → Prop)
    (increment : ∀ n, (Fin n → A) → A → ℝ) (n : ℕ) (path : Fin n → A) (a : A) : ℝ := by
  classical
  exact if good n path then increment n path a else 0

omit [Fintype A] in
theorem historyScore_guarded_eq (good : ∀ n, (Fin n → A) → Prop)
    (increment : ∀ n, (Fin n → A) → A → ℝ)
    (n : ℕ) (path : Fin n → A)
    (hGood : ∀ i (hi : i < n), good i (fun j => path (Fin.castLE hi.le j))) :
    historyScore (guardedHistoryIncrement good increment) n path =
      historyScore increment n path := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    have hPast : ∀ i (hi : i < n), good i (fun j => Fin.init path (Fin.castLE hi.le j)) :=
      fun i hi => hGood i (by omega)
    have hTrue : good n (Fin.init path) := hGood n (Nat.lt_succ_self _)
    simp only [historyScore, guardedHistoryIncrement, hTrue, ite_true, ih _ hPast]

theorem guardedHistoryIncrement_mean_le (next : ∀ n, (Fin n → A) → FiniteLaw A)
    (good : ∀ n, (Fin n → A) → Prop)
    (increment : ∀ n, (Fin n → A) → A → ℝ) (mean : ℕ → ℝ) (hMean : ∀ i, 0 ≤ mean i)
    (hBound : ∀ i path, good i path → (next i path).expect (increment i path) ≤ mean i) :
    ∀ i path, (next i path).expect (guardedHistoryIncrement good increment i path) ≤ mean i := by
  classical
  intro i path
  by_cases h : good i path
  · have he : guardedHistoryIncrement good increment i path = increment i path := by
      funext a
      simp only [guardedHistoryIncrement, h, ite_true]
    rw [he]
    exact hBound i path h
  · have he : guardedHistoryIncrement good increment i path = fun _ => 0 := by
      funext a
      simp only [guardedHistoryIncrement, h, ite_false]
    rw [he, FiniteLaw.expect_const]
    exact hMean i

end Lax902677Proofs.Compact
