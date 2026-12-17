import Lax902677Proofs.Core.LeafRoutes
import Mathlib.Data.Int.Interval

/-! ## Return Exclusions -/

section

/-! Distinguish the compact return sites from the previously occupied forms. -/

namespace Lax902677Proofs.Compact

variable {Batch : Type*} [DecidableEq Batch]

def singleAxis (batch : Batch) (slope constant : ℤ) : AffineForm Batch ℤ :=
  ⟨fun x => if x = batch then slope else 0, constant⟩

def providerForm (digit : Batch → ℤ) (batch : Batch) (slope : ℤ) (shifted : Bool) (neighbour : ℤ) :
    AffineForm Batch ℤ := singleAxis batch slope
  (neighbour - if shifted then slope * digit batch else 0)

theorem providerForms_eq {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q) {b d : Batch}
    {u v x y : ℤ} {s t : Bool} (hU : u ≠ 0) (hV : v ≠ 0)
    (hDigit : 3 * Q ≤ |digit b|) (hx : |10 * x| ≤ Q) (hy : |10 * y| ≤ Q)
    (he : providerForm digit b u s x = providerForm digit d v t y) : b = d ∧ u = v ∧ s = t ∧ x = y := by
  have hAxis := congrArg (fun f : AffineForm Batch ℤ => f.coeff b) he
  have hbd : b = d := by
    by_contra hne
    exact hU (by simpa [providerForm, singleAxis, hne] using hAxis)
  subst d
  have huv : u = v := by simpa [providerForm, singleAxis] using hAxis
  subst v
  have hConst := congrArg AffineForm.constant he
  have hxy := abs_le.mp hx
  have hyy := abs_le.mp hy
  have hSlope : 1 ≤ |u| := by
    by_cases h : 0 ≤ u
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg (by omega)]; omega
  have hLarge : 3 * Q ≤ |u * digit b| := calc
    _ ≤ |digit b| := hDigit
    _ = 1 * |digit b| := (one_mul _).symm
    _ ≤ |u| * |digit b| := mul_le_mul_of_nonneg_right hSlope (abs_nonneg _)
    _ = _ := (abs_mul _ _).symm
  have hSmall : |x - y| < 3 * Q := by
    apply abs_lt.mpr
    omega
  have hSmall' : |y - x| < 3 * Q := by simpa only [abs_sub_comm] using hSmall
  cases s <;> cases t <;> simp [providerForm, singleAxis] at hConst ⊢
  · exact hConst
  · have h : u * digit b = y - x := by omega
    rw [h] at hLarge
    omega
  · have h : u * digit b = x - y := by omega
    rw [h] at hLarge
    omega
  · omega

namespace TwoDigitPath

variable {digit : Batch → ℤ} (p : TwoDigitPath digit)

theorem site_ne_even (i : Interior) {form : AffineForm Batch ℤ}
    (hEven : ∀ b, form.coeff b % 2 = 0) : p.site i ≠ form := by
  intro h
  by_cases hi : i = .last
  · have hp := (p.site_odd i p.second).mpr (Or.inr ⟨by simp [hi], rfl⟩)
    rw [h, hEven] at hp
    contradiction
  · have hp := (p.site_odd i p.first).mpr (Or.inl ⟨hi, rfl⟩)
    rw [h, hEven] at hp
    contradiction

private theorem singleAxis_odd (b x : Batch) {u c : ℤ} (hu : u = 1 ∨ u = -1) :
    (singleAxis b u c).coeff x % 2 = 1 ↔ x = b := by
  rcases hu with rfl | rfl <;> by_cases hx : x = b <;> simp [singleAxis, hx]

/-- A collision with a single odd coefficient can only occur at the first
or last interior site of a path with constant endpoints. -/
theorem site_eq_singleAxis {i : Interior} {b : Batch} {u c : ℤ} (hu : u = 1 ∨ u = -1)
    (he : p.site i = singleAxis b u c) :
    p.start.coeff = 0 ∧ p.orientation = u ∧
      ((i = .first ∧ b = p.first ∧ p.start.constant = c) ∨
      (i = .last ∧ b = p.second ∧ p.finish.constant - p.orientation * digit b = c)) := by
  have hFirst (hi : i ≠ .last) : p.first = b := by
    have hp := (p.site_odd i p.first).mpr (Or.inl ⟨hi, rfl⟩)
    rw [he, singleAxis_odd b p.first hu] at hp
    exact hp
  have hSecond (hi : i ≠ .first) : p.second = b := by
    have hp := (p.site_odd i p.second).mpr (Or.inr ⟨hi, rfl⟩)
    rw [he, singleAxis_odd b p.second hu] at hp
    exact hp
  have hi : i = .first ∨ i = .last := by
    cases i with
    | first => exact Or.inl rfl
    | last => exact Or.inr rfl
    | middle =>
      exact (p.first_ne_second ((hFirst (by decide)).trans (hSecond (by decide)).symm)).elim
  rcases hi with rfl | rfl
  · have hb := hFirst (by decide)
    subst b
    have ho : p.orientation = u := by
      have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.first) he
      exact (p.site_coeff_first .first (by decide)).symm.trans (hh.trans (by simp [singleAxis]))
    refine ⟨funext (fun x => ?_), ho, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff x) he
      by_cases hx : x = p.first <;> simpa [site, singleAxis, ho, hx] using hh
    · simpa [site, singleAxis] using congrArg AffineForm.constant he
  · have hb := hSecond (by decide)
    subst b
    have ho : p.orientation = u := by
      have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.second) he
      exact (p.site_coeff_second .last (by decide)).symm.trans (hh.trans (by simp [singleAxis]))
    refine ⟨funext (fun x => ?_), ho, Or.inr ⟨rfl, rfl, ?_⟩⟩
    · have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff x) he
      by_cases hx : x = p.second <;> simpa [site, singleAxis, ho, hx] using hh
    · have hh := congrArg AffineForm.constant he
      have h : p.start.constant + p.orientation * digit p.first = c := by simpa [site, singleAxis] using hh
      simp only [finish, mul_add]
      omega

private theorem shifted_not_endpoint {Q d x z u : ℤ} (hQ : 0 < Q) (hd : 3 * Q ≤ |d|)
    (hdUpper : |d| ≤ 6 * Q) (hx : |10 * x| ≤ Q) (hz : |z| ≤ 2 * Q ∨ z ≤ -40 * Q)
    (hu : u = 1 ∨ u = -1) : z ≠ x + u * d := by
  intro he
  have hx' := abs_le.mp hx
  have hb := abs_le.mp hdUpper
  rcases hu with rfl | rfl <;> simp only [one_mul, neg_one_mul] at he
  all_goals
    rcases hz with hz | hz
    · have hs := abs_le.mp hz
      by_cases hn : 0 ≤ d
      · rw [abs_of_nonneg hn] at hd
        omega
      · rw [abs_of_neg (by omega)] at hd
        omega
    · omega

/-- A constant core endpoint is small or lies far down the walk. A digit
offset cannot move a provider neighbourhood to such a point. The only
unshifted coincidences are the ones removed by the batch exclusions and the
distinctness of the old labels and colours. -/
theorem site_ne_provider {i : Interior} {b : Batch} {u neighbour Q : ℤ} {shifted : Bool}
    (hQ : 0 < Q) (hu : u = 1 ∨ u = -1) (hd : 3 * Q ≤ |digit b|) (hdUpper : |digit b| ≤ 6 * Q)
    (hSmallNeighbour : |10 * neighbour| ≤ Q)
    (hStartSize : p.start.coeff = 0 → |p.start.constant| ≤ 2 * Q ∨ p.start.constant ≤ -40 * Q)
    (hEndSize : p.start.coeff = 0 → |p.finish.constant| ≤ 2 * Q ∨ p.finish.constant ≤ -40 * Q)
    (hStartSafe : b = p.first → p.start.coeff = 0 → p.start.constant ≠ neighbour)
    (hEndSafe : b = p.second → p.start.coeff = 0 → p.finish.constant ≠ neighbour) :
    p.site i ≠ providerForm digit b u shifted neighbour := by
  intro he
  obtain ⟨hConstant, hOrientation, hCollision⟩ := p.site_eq_singleAxis hu he
  rcases hCollision with ⟨_, hb, h⟩ | ⟨_, hb, h⟩
  · cases shifted with
    | false => exact hStartSafe hb hConstant (by simpa using h)
    | true =>
      have h' : p.start.constant = neighbour + (-u) * digit b := by simpa [sub_eq_add_neg] using h
      apply shifted_not_endpoint hQ hd hdUpper hSmallNeighbour (hStartSize hConstant) ?_ h'
      rcases hu with rfl | rfl <;> norm_num
  · rw [hOrientation] at h
    cases shifted with
    | false =>
      have h' : p.finish.constant = neighbour + u * digit b := by simp at h; omega
      exact shifted_not_endpoint hQ hd hdUpper hSmallNeighbour (hEndSize hConstant) hu h'
    | true =>
      have h' : p.finish.constant = neighbour := by simp at h; omega
      exact hEndSafe hb hConstant h'

end TwoDigitPath

end Lax902677Proofs.Compact

end

/-! ## Return Layout -/

section

/-! Choose the common batch magnitudes so earlier sites and all return sites
evaluate to distinct integers. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

variable {Batch Req Old : Type*} [DecidableEq Batch]

inductive EarlierSite (Batch : Type*) where
  | constant (value : ℤ)
  | provider (batch : Batch) (slope : ℤ) (shifted : Bool) (neighbour : ℤ)

def EarlierSite.form (digit : Batch → ℤ) : EarlierSite Batch → AffineForm Batch ℤ
  | .constant z => ⟨0, z⟩
  | .provider b s t n => providerForm digit b s t n

def EarlierSite.valid (Q : ℤ) : EarlierSite Batch → Prop
  | .constant _ => True
  | .provider _ s _ n => (s = 1 ∨ s = -1 ∨ s = 2 ∨ s = -2) ∧ |10 * n| ≤ Q

theorem EarlierSite.form_injective_on {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q)
    (hDigits : ∀ b, 3 * Q ≤ |digit b|) :
    Set.InjOn (EarlierSite.form digit) {x | x.valid Q} := by
  intro left ha right hb he
  cases left with
  | constant x =>
    cases right with
    | constant y =>
      exact congrArg EarlierSite.constant (congrArg AffineForm.constant he)
    | provider d v t y =>
      have h := congrArg (fun f : AffineForm Batch ℤ => f.coeff d) he
      have hZero : 0 = v := by simpa [EarlierSite.form, providerForm, singleAxis] using h
      have hh : v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 := hb.1
      omega
  | provider b u s x =>
    cases right with
    | constant y =>
      have h := congrArg (fun f : AffineForm Batch ℤ => f.coeff b) he
      have hZero : u = 0 := by simpa [EarlierSite.form, providerForm, singleAxis] using h
      have hh : u = 1 ∨ u = -1 ∨ u = 2 ∨ u = -2 := ha.1
      omega
    | provider d v t y =>
      have hu : u ≠ 0 := by have hh : u = 1 ∨ u = -1 ∨ u = 2 ∨ u = -2 := ha.1; omega
      have hv : v ≠ 0 := by have hh : v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 := hb.1; omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := providerForms_eq hQ hu hv (hDigits b) ha.2 hb.2 he
      rfl

private theorem provider_even {digit : Batch → ℤ} (b : Batch) (u : ℤ) (shifted : Bool) (neighbour : ℤ)
    (h : u = 2 ∨ u = -2) : ∀ x, (providerForm digit b u shifted neighbour).coeff x % 2 = 0 := by
  intro x
  rcases h with rfl | rfl <;> by_cases hx : x = b <;> simp [providerForm, singleAxis, hx]

def layoutForm {digit : Batch → ℤ} (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit) :
    Old ⊕ (Req × Interior) → AffineForm Batch ℤ :=
  Sum.elim (fun x => (old x).form digit) (fun x => (paths x.1).site x.2)

/-- Earlier sites and return sites are syntactically distinct. For the
nontrivial first and last comparisons, only the stated constant-neighbour
exclusion is needed; the digit-sized offsets cannot cause a collision. -/
theorem layoutForm_injective {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q)
    (hDigits : ∀ b, 3 * Q ≤ |digit b| ∧ |digit b| ≤ 6 * Q)
    (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (hOldInj : Function.Injective old) (hOldValid : ∀ x, (old x).valid Q)
    (hStartInj : Function.Injective (fun r => (paths r).start))
    (hEndInj : Function.Injective (fun r => (paths r).finish))
    (hStartSize : ∀ r, (paths r).start.coeff = 0 →
      |(paths r).start.constant| ≤ 2 * Q ∨ (paths r).start.constant ≤ -40 * Q)
    (hEndSize : ∀ r, (paths r).start.coeff = 0 →
      |(paths r).finish.constant| ≤ 2 * Q ∨ (paths r).finish.constant ≤ -40 * Q)
    (hStartProtect : ∀ r o b s t n, old o = .provider b s t n → (s = 1 ∨ s = -1) →
      b = (paths r).first → (paths r).start.coeff = 0 → (paths r).start.constant ≠ n)
    (hEndProtect : ∀ r o b s t n, old o = .provider b s t n → (s = 1 ∨ s = -1) →
      b = (paths r).second → (paths r).start.coeff = 0 → (paths r).finish.constant ≠ n) :
    Function.Injective (layoutForm old paths) := by
  have hCross (r : Req) (i : Interior) (o : Old) : (paths r).site i ≠ (old o).form digit := by
    cases ho : old o with
    | constant z =>
      exact (paths r).site_ne_even i (by simp [EarlierSite.form])
    | provider b u t n =>
      have hv := hOldValid o
      rw [ho] at hv
      obtain ⟨hu, hN⟩ := hv
      by_cases hUnit : u = 1 ∨ u = -1
      · exact (paths r).site_ne_provider hQ hUnit (hDigits b).1 (hDigits b).2 hN (hStartSize r) (hEndSize r)
          (hStartProtect r o b u t n ho hUnit) (hEndProtect r o b u t n ho hUnit)
      · have hDouble : u = 2 ∨ u = -2 := by tauto
        exact (paths r).site_ne_even i (provider_even b u t n hDouble)
  rintro (a | a) (b | b) he
  · exact congrArg Sum.inl (hOldInj (EarlierSite.form_injective_on hQ (fun b => (hDigits b).1)
      (hOldValid a) (hOldValid b) he))
  · exact (hCross b.1 b.2 a he.symm).elim
  · exact (hCross a.1 a.2 b he).elim
  · exact congrArg Sum.inr (TwoDigitPath.site_forms_injective paths hStartInj hEndInj he)

variable [Fintype Batch] [Fintype Req] [Fintype Old]

/-- After distinctness as forms is checked, choose all batch variables at
once in `[8Q,9Q]`. The degree budget charges each variable only for pairs
of forms in which it occurs. -/
theorem choose_layout_values {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q)
    (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (hInjective : Function.Injective (layoutForm old paths))
    (hBudget : ∀ b : Batch, 2 * ((Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
        (fun s => b ∈ (layoutForm old paths s).support)).card * Fintype.card (Old ⊕ (Req × Interior)) < Q.toNat + 1) :
    ∃ values : Batch → ℤ, (∀ b, values b ∈ Set.Icc (8 * Q) (9 * Q)) ∧
      Function.Injective (fun s => (layoutForm old paths s).eval values) := by
  classical
  let interval := Finset.Icc (8 * Q) (9 * Q)
  have hCard : interval.card = Q.toNat + 1 := by
    rw [show interval = Finset.Icc (8 * Q) (9 * Q) from rfl, Int.card_Icc]
    omega
  obtain ⟨values, hOptions, hSafe⟩ := exists_distinct_affine_values Finset.univ (layoutForm old paths)
    (fun _ => interval) hInjective.injOn (fun b => by simpa only [Finset.card_univ, hCard] using hBudget b)
  exact ⟨values, fun b => Finset.mem_Icc.mp (hOptions b), fun _ _ he => hSafe (Finset.mem_univ _) (Finset.mem_univ _) he⟩

end Lax902677Proofs.Compact

end

/-! ## Layout Budget -/

section

/-! Count the site forms in which a particular batch variable occurs. -/

namespace Lax902677Proofs.Compact

variable {Batch Req Old : Type*} [DecidableEq Batch] [Fintype Batch] [Fintype Req] [Fintype Old]

theorem layoutSupport_card_le {digit : Batch → ℤ} (old : Old → EarlierSite Batch)
    (paths : Req → TwoDigitPath digit) (b : Batch) :
    let oldSupport := Finset.univ.filter (fun o => b ∈ ((old o).form digit).support)
    let starts := Finset.univ.filter (fun r => b ∈ (paths r).start.support)
    let first := Finset.univ.filter (fun r => (paths r).first = b)
    let second := Finset.univ.filter (fun r => (paths r).second = b)
    ((Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
        (fun s => b ∈ (layoutForm old paths s).support)).card ≤
      oldSupport.card + 3 * (starts.card + first.card + second.card) := by
  classical
  let oldSupport := Finset.univ.filter (fun o => b ∈ ((old o).form digit).support)
  let starts := Finset.univ.filter (fun r => b ∈ (paths r).start.support)
  let first := Finset.univ.filter (fun r => (paths r).first = b)
  let second := Finset.univ.filter (fun r => (paths r).second = b)
  let requests := starts ∪ first ∪ second
  let support := (Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
    (fun s => b ∈ (layoutForm old paths s).support)
  have hSub : support ⊆ oldSupport.disjSum (requests ×ˢ Finset.univ) := by
    intro index hi
    have hs := (Finset.mem_filter.mp hi).2
    rcases index with o | ⟨r, position⟩
    · exact Finset.mem_disjSum.mpr (Or.inl ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    · have hr : r ∈ requests := by
        by_contra hn
        have hStart : (paths r).start.coeff b = 0 := by
          by_contra hNonzero
          exact hn (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (AffineForm.mem_support _ _).mpr hNonzero⟩)))
        have hFirst : b ≠ (paths r).first := by
          intro he
          exact hn (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, he.symm⟩)))
        have hSecond : b ≠ (paths r).second := by
          intro he
          exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩))
        have hNonzero : ((paths r).site position).coeff b ≠ 0 := (AffineForm.mem_support _ _).mp hs
        exact hNonzero (by simp [TwoDigitPath.site, hStart, hFirst, hSecond])
      exact Finset.mem_disjSum.mpr (Or.inr ⟨(r, position), Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩, rfl⟩)
  have hInterior : Fintype.card Interior = 3 := by decide
  have hRequests : requests.card ≤ starts.card + first.card + second.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  calc
    support.card ≤ (oldSupport.disjSum (requests ×ˢ (Finset.univ : Finset Interior))).card :=
      Finset.card_le_card hSub
    _ = oldSupport.card + 3 * requests.card := by
      simp [Finset.card_disjSum, Finset.card_product, hInterior, Nat.mul_comm]
    _ ≤ oldSupport.card + 3 * (starts.card + first.card + second.card) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hRequests) _

theorem choose_layout_with_count_bounds {digit : Batch → ℤ} {I A C K : ℕ}
    (hI : 0 < I) (hK : 0 < K) (hSize : Fintype.card (Old ⊕ (Req × Interior)) ≤ C * I)
    (hKLarge : 2 * A * C ≤ K)
    (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (hInj : Function.Injective (layoutForm old paths))
    (hCount : ∀ b : Batch, ((Finset.univ : Finset (Old ⊕ (Req × Interior))).filter
      (fun s => b ∈ (layoutForm old paths s).support)).card ≤ A) :
    ∃ values : Batch → ℤ, (∀ b, values b ∈ Set.Icc (8 * (K * I : ℕ) : ℤ) (9 * (K * I : ℕ) : ℤ)) ∧
      Function.Injective (fun s => (layoutForm old paths s).eval values) := by
  have hQ : (0 : ℤ) < (K * I : ℕ) := by exact_mod_cast Nat.mul_pos hK hI
  refine choose_layout_values hQ old paths hInj (fun b => ?_)
  rw [Int.toNat_natCast]
  have hBudget := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hCount b)) hSize
  have hLarge := Nat.mul_le_mul_right I hKLarge
  rw [← Nat.mul_assoc] at hBudget
  exact Nat.lt_succ_of_le (hBudget.trans hLarge)

theorem reservoir_layout_total_bound {I k B core exceptional doubled walk requests : ℕ}
    (hI₁ : k ≤ I) (hI₂ : 3 * B + 70 ≤ I) (hCore : core ≤ 2 * (I + k))
    (hExceptional : exceptional ≤ 3 * B) (hDoubled : doubled ≤ 2 * (I + k))
    (hWalk : walk ≤ 70 + 3 * (I + k)) (hRequests : requests ≤ I + k) :
    core + exceptional + doubled + walk + 3 * (2 * requests) ≤ 27 * I := by omega

theorem reservoir_layout_support_bound {B oldCore doubled first second starts : ℕ}
    (hCore : oldCore ≤ 4 * (B + 1)) (hDoubled : doubled ≤ 8)
    (hStarts : starts ≤ 4) (hFirst : first ≤ 2 * B) (hSecond : second ≤ 2 * B) :
    oldCore + doubled + 3 * (starts + first + second) ≤ 16 * B + 24 := by omega

end Lax902677Proofs.Compact

end
