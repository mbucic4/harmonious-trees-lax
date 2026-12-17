import Lax902677Proofs.Core.AffineChoices
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval

/-! ## Neutral Bridge -/

section

/-! The eleven-edge neutral bridge in the compact manuscript. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

def pathSums {A : Type*} [Add A] : List A → List A
  | a :: b :: xs => (a+b) :: pathSums (b :: xs)
  | _ => []

theorem pathSums_append_overlap {A : Type*} [Add A] (left : List A) (middle : A) (right : List A) :
    pathSums (left ++ middle :: right) =
      pathSums (left ++ [middle]) ++ pathSums (middle :: right) := by
  induction left with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => simp [pathSums]
    | cons b bs =>
      change (a+b) :: pathSums (b :: (bs ++ middle :: right)) =
        (a+b) :: (pathSums (b :: (bs ++ [middle])) ++ pathSums (middle :: right))
      exact congrArg ((a+b) :: ·) ih

def NeutralGap {A : Type*} [Add A] (p q : A) (internal : List A) : Prop :=
  (pathSums (p :: internal ++ [q])).Perm (q :: internal)

theorem NeutralGap.append {A : Type*} [Add A] {p q r : A} {xs ys : List A}
    (h : NeutralGap p q xs) (h' : NeutralGap q r ys) : NeutralGap p r (xs ++ q :: ys) := by
  unfold NeutralGap at *
  have ht : p :: (xs ++ q :: ys) ++ [r] = (p :: xs) ++ q :: (ys ++ [r]) := by simp
  rw [ht,pathSums_append_overlap]
  exact (h.append h').trans (List.perm_middle.trans (List.perm_middle.symm.cons r))

section Algebra

variable {A : Type*} [CommRing A]

def bridgeInternal (p q w : A) : List A :=
  let t := 2*w+p-q
  [2*t-p,-t,2*t,-w-2*t,w,q-w,t-p,t,-2*t,-w]

theorem bridge_neutral (p q w : A) : NeutralGap p q (bridgeInternal p q w) := by
  classical
  let t := 2*w+p-q
  let x₁ := 2*t-p
  let x₂ := -t
  let x₃ := 2*t
  let x₄ := -w-2*t
  let x₅ := w
  let x₆ := q-w
  let x₇ := t-p
  let x₈ := t
  let x₉ := -2*t
  let x₁₀ := -w
  have hColours : pathSums (p :: bridgeInternal p q w ++ [q]) =
      [x₃,x₇,x₈,x₁₀,x₉,q,x₅,x₁,x₂,x₄,x₆] := by
    dsimp [bridgeInternal,pathSums,t,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,x₁₀]
    repeat' apply congrArg₂ List.cons
    all_goals ring
  unfold NeutralGap
  rw [hColours]
  change List.Perm [x₃,x₇,x₈,x₁₀,x₉,q,x₅,x₁,x₂,x₄,x₆]
    [q,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉,x₁₀]
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_cons,List.count_nil]
  omega

def bridgeSlopes (A : Type*) [CommRing A] : Fin 10 → A :=
  ![4,-2,4,-5,1,-1,2,2,-4,-1]

def bridgeOffsets (p q : A) : Fin 10 → A :=
  ![p-2*q,-p+q,2*p-2*q,-2*p+2*q,0,q,-q,p-q,-2*p+2*q,0]

def bridgeForm (p q : A) (i : Fin 10) : AffineForm Unit A :=
  ⟨fun _ => bridgeSlopes A i, bridgeOffsets p q i⟩

theorem bridge_values (p q w : A) :
    bridgeInternal p q w = List.ofFn (fun i => (bridgeForm p q i).eval (fun _ => w)) := by
  simp [bridgeInternal,List.ofFn_succ,bridgeForm,bridgeSlopes,bridgeOffsets,AffineForm.eval]
  ring_nf
  simp

theorem bridgeForm_slope_nonzero [CharZero A] (p q : A) (i : Fin 10) :
    (bridgeForm p q i).coeff () ≠ 0 := by
  fin_cases i <;> norm_num [bridgeForm,bridgeSlopes]

theorem bridgeForm_injective [CharZero A] {p q : A} (hp : p ≠ 0) (hq : q ≠ 0) :
    Function.Injective (bridgeForm p q) := by
  intro i j h
  have hc := congrArg (fun f : AffineForm Unit A => f.coeff ()) h
  have hd := congrArg (fun f : AffineForm Unit A => f.constant) h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals exfalso
  all_goals norm_num [bridgeForm,bridgeSlopes,bridgeOffsets] at hc
  all_goals
    norm_num [bridgeForm,bridgeSlopes,bridgeOffsets] at hd
    first
    | contradiction
    | exact hp (by linear_combination hd)
    | exact hq (by linear_combination hd)
    | exact hp (by linear_combination -hd)
    | exact hq (by linear_combination -hd)

end Algebra

section Choice

variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [DecidableEq A]

/-- The fresh parameter for one neutral bridge, with a linear candidate count. -/
theorem exists_neutral_bridge (p q : A) (hp : p ≠ 0) (hq : q ≠ 0)
    (forbidden options : Finset A) (hOptions : 20 * (10 + forbidden.card) < options.card) :
    ∃ w ∈ options, (bridgeInternal p q w).Nodup ∧
      (∀ x ∈ bridgeInternal p q w, x ∉ forbidden) ∧ NeutralGap p q (bridgeInternal p q w) := by
  classical
  let sites : Finset ((Fin 10) ⊕ forbidden) := Finset.univ
  let forms : (Fin 10 ⊕ forbidden) → AffineForm Unit A :=
    Sum.elim (bridgeForm p q) (fun x => ⟨fun _ => 0,x.val⟩)
  have hInj : Set.InjOn forms (sites : Set ((Fin 10) ⊕ forbidden)) := by
    rintro (i|a) _ (j|b) _ h
    · exact congrArg Sum.inl (bridgeForm_injective hp hq h)
    · exact ((bridgeForm_slope_nonzero p q i)
        (congrArg (fun f : AffineForm Unit A => f.coeff ()) h)).elim
    · exact ((bridgeForm_slope_nonzero p q j)
        (congrArg (fun f : AffineForm Unit A => f.coeff ()) h.symm)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun f : AffineForm Unit A => f.constant) h))
  have hSupport : (sites.filter (fun f => () ∈ (forms f).support)).card ≤ 10 := by
    have hImg : sites.filter (fun f => () ∈ (forms f).support) ⊆
        (Finset.univ : Finset (Fin 10)).image (Sum.inl : Fin 10 → (Fin 10) ⊕ forbidden) := by
      intro a ha
      cases a with
      | inl i => exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      | inr w =>
        have he := (Finset.mem_filter.mp ha).2
        simp [forms] at he
    exact (Finset.card_le_card hImg).trans ((Finset.card_image_le).trans_eq (by simp))
  have hCard : sites.card = 10 + forbidden.card := by simp [sites,Fintype.card_sum]
  obtain ⟨a,ha,hDifferent⟩ := exists_distinct_affine_values sites forms (fun _ => options)
    hInj (fun x => by
      cases x
      rw [hCard]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSupport)).trans_lt hOptions)
  let w := a ()
  have hConst : a = fun _ => w := by funext x; cases x; rfl
  have hNewInj : Function.Injective (fun i : Fin 10 => (bridgeForm p q i).eval a) := by
    intro i j h
    have hs (c : (Fin 10) ⊕ forbidden) : c ∈ sites := Finset.mem_univ _
    exact Sum.inl.inj (hDifferent (hs _) (hs _) h)
  refine ⟨w,ha (),?_,?_,bridge_neutral p q w⟩
  · rw [bridge_values,← hConst]
    exact List.nodup_ofFn_ofInjective hNewInj
  · intro x hx hForbid
    rw [bridge_values,← hConst] at hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    have hs (c : (Fin 10) ⊕ forbidden) : c ∈ sites := Finset.mem_univ _
    have hEval : (forms (Sum.inl i)).eval a = (forms (Sum.inr ⟨x,hForbid⟩)).eval a := by
      change (bridgeForm p q i).eval a = _
      simpa [forms,AffineForm.eval] using hi
    cases hDifferent (hs _) (hs _) hEval

end Choice

end Lax902677Proofs.Compact

end

/-! ## Bridge Chain -/

section

/-! Filling consecutive eleven-edge gaps while protecting every old site. -/

namespace Lax902677Proofs.Compact

theorem bridge_internal_length (p q w : ℤ) : (bridgeInternal p q w).length = 10 := rfl

theorem bridge_internal_abs_le {p q w Q W v : ℤ}
    (hp : |p| ≤ Q) (hq : |q| ≤ Q) (hw : |w| ≤ W)
    (hv : v ∈ bridgeInternal p q w) : |v| ≤ 5 * W + 6 * Q := by
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  have hw' := abs_le.mp hw
  have hQ : 0 ≤ Q := (abs_nonneg p).trans hp
  have hW : 0 ≤ W := (abs_nonneg w).trans hw
  let t := 2 * w + p - q
  have ht : -(2 * W + 2 * Q) ≤ t ∧ t ≤ 2 * W + 2 * Q := by
    dsimp [t]
    constructor <;> linarith only [hp'.1, hp'.2, hq'.1, hq'.2, hw'.1, hw'.2]
  change v ∈ [2*t-p,-t,2*t,-w-2*t,w,q-w,t-p,t,-2*t,-w] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [hp'.1, hp'.2, hq'.1, hq'.2, hw'.1, hw'.2, ht.1, ht.2, hQ, hW]

theorem positive_interval_card (N : ℕ) : (Finset.Icc 1 (N : ℤ)).card = N := by
  rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]

theorem exists_fresh_positive (S : Finset ℤ) {N : ℕ} (hSize : S.card < N) :
    ∃ w : ℤ, 0 < w ∧ w ≤ (N : ℤ) ∧ w ∉ S := by
  have hMissing : ∃ w ∈ Finset.Icc 1 (N : ℤ), w ∉ S := by
    by_contra! h
    apply (Nat.not_le_of_lt hSize)
    simpa only [positive_interval_card] using Finset.card_le_card h
  obtain ⟨w,hw, hNew⟩ := hMissing
  exact ⟨w, by have := (Finset.mem_Icc.mp hw).1; omega, (Finset.mem_Icc.mp hw).2, hNew⟩

private theorem exists_bounded_single_bridge (p q : ℤ) (S : Finset ℤ) {cap : ℕ} {Q : ℤ}
    (hCap : S.card ≤ cap) (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q) :
    ∃ inside : List ℤ, inside.length = 10 ∧ inside.Nodup ∧
      (∀ x ∈ inside, x ∉ S ∧ |x| ≤ 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q) ∧
      NeutralGap p q inside := by
  let N := 20*(10+cap)+1
  have hChoices : 20 * (10+S.card) < (Finset.Icc (1 : ℤ) (N : ℤ)).card := by
    rw [positive_interval_card]
    dsimp [N]
    omega
  obtain ⟨w, hw, hN, hFresh, hNeutral⟩ := exists_neutral_bridge p q hp hq _ _ hChoices
  have hw' := Finset.mem_Icc.mp hw
  have hAbs : |w| ≤ (N : ℤ) := by
    rw [abs_of_nonneg (by omega : 0 ≤ w)]
    exact hw'.2
  exact ⟨bridgeInternal p q w, bridge_internal_length _ _ _, hN,
    fun x hx => ⟨hFresh x hx, bridge_internal_abs_le hpQ hqQ hAbs hx⟩, hNeutral⟩

/-- A gap of `11*m` edges, with fresh nonzero positions and a magnitude bound
uniform in `m`. The protected set includes zero and both endpoints. -/
theorem exists_neutral_bridge_chain {m cap : ℕ} {p q Q : ℤ} (S : Finset ℤ)
    (hm : 0 < m) (hSize : S.card + 11*m ≤ cap)
    (hZero : 0 ∈ S) (hpS : p ∈ S) (hqS : q ∈ S)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q)
    (hQ : ((cap+1 : ℕ) : ℤ) ≤ Q) :
    ∃ inside : List ℤ, inside.length + 1 = 11*m ∧ inside.Nodup ∧
      (∀ x ∈ inside, x ∉ S ∧ |x| ≤ 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q) ∧
      NeutralGap p q inside := by
  induction m generalizing p S with
  | zero => omega
  | succ m ih =>
    by_cases hm' : m = 0
    · subst m
      obtain ⟨inside, hi, hn, hf, hg⟩ := exists_bounded_single_bridge p q S
        (by omega : S.card ≤ cap) hp hq hpQ hqQ
      exact ⟨inside, by omega, hn, hf, hg⟩
    · obtain ⟨u, hu, huCap, huFresh⟩ := exists_fresh_positive S (by omega : S.card < cap+1)
      let S' := insert u S
      have hCard : S'.card = S.card+1 := Finset.card_insert_of_notMem huFresh
      have huQ : |u| ≤ Q := by rw [abs_of_pos hu]; exact huCap.trans hQ
      obtain ⟨left, hl, hlN, hlFresh, hlGap⟩ := exists_bounded_single_bridge p u S'
        (by omega : S'.card ≤ cap) hp hu.ne' hpQ huQ
      let S'' := S' ∪ left.toFinset
      have hSub : S' ⊆ S'' := Finset.subset_union_left
      have hOld : S ⊆ S' := fun x hx => Finset.mem_insert_of_mem hx
      have hLeft : left.toFinset ⊆ S'' := Finset.subset_union_right
      have hCard' : S''.card ≤ S.card+11 := by
        have h : S''.card ≤ S'.card + left.toFinset.card := Finset.card_union_le _ _
        have hh := List.toFinset_card_le left
        omega
      obtain ⟨right, hr, hrN, hrFresh, hrGap⟩ := ih S'' (by omega) (by omega)
        (hSub (hOld hZero)) (hSub (Finset.mem_insert_self u S)) (hSub (hOld hqS)) hu.ne' huQ
      have huBound : |u| ≤ 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q := by
        have hQ' : 0 ≤ Q := (abs_nonneg u).trans huQ
        have hPos : 0 ≤ ((20*(10+cap)+1 : ℕ) : ℤ) := by positivity
        linarith
      refine ⟨left ++ u :: right, by simp [hl]; omega, ?_, ?_, hlGap.append hrGap⟩
      · refine List.nodup_append.mpr ⟨hlN, List.nodup_cons.mpr ⟨?_,hrN⟩,?_⟩
        · intro h
          exact (hrFresh u h).1 (hSub (Finset.mem_insert_self u S))
        · intro x hx y hy hxy
          subst y
          rcases List.mem_cons.mp hy with huEq | hy'
          · subst x
            exact (hlFresh u hx).1 (Finset.mem_insert_self u S)
          · exact (hrFresh x hy').1 (hLeft (List.mem_toFinset.mpr hx))
      · intro x hx
        rcases List.mem_append.mp hx with hL | hR
        · exact ⟨fun h => (hlFresh x hL).1 (hOld h), (hlFresh x hL).2⟩
        · rcases List.mem_cons.mp hR with hU | hNext
          · subst x
            exact ⟨huFresh, huBound⟩
          · exact ⟨fun h => (hrFresh x hNext).1 (hSub (hOld h)), (hrFresh x hNext).2⟩

end Lax902677Proofs.Compact

end
