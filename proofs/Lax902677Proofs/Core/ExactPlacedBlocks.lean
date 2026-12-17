import Lax902677Proofs.Core.AffineChoices
import Lax902677Proofs.Core.ExactPlaceAuxiliary
import Lax902677Proofs.DenseMatching
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Fin

/-! ## Exact Block -/

section

/-! The appendix's cyclic block with two explicit sum matchings. -/

open Finset

namespace Lax902677Proofs.CompactDense

open DenseExact

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]

noncomputable section

def coordinateImages {J : Type*} [Fintype J] (f : Fin 3 → J → G) : Triple G :=
  fun i => univ.image (f i)

private def coordinateEquiv {J : Type*} [Fintype J] (f : J → G) (hf : Function.Injective f) :
    J ≃ ((univ : Finset J).image f) :=
  Equiv.ofBijective (fun x => ⟨f x, mem_image_of_mem f (mem_univ x)⟩) (by
    constructor
    · intro x y h
      exact hf (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, hx⟩ := mem_image.1 y.property
      exact ⟨x, Subtype.ext hx⟩)

theorem perfectSumMatching_of_coordinateImages {J : Type*} [Fintype J] (f : Fin 3 → J → G)
    (hInj : ∀ i, Function.Injective (f i)) (hSum : ∀ q, f 0 q + f 1 q = f 2 q) :
    PerfectSumMatching (coordinateImages f) := by
  let E (i : Fin 3) := coordinateEquiv (f i) (hInj i)
  refine ⟨(E 0).symm.trans (E 1), (E 0).symm.trans (E 2), fun x => ?_⟩
  have hx : f 0 ((E 0).symm x) = (x : G) := congrArg Subtype.val ((E 0).apply_symm_apply x)
  change (x : G) + f 1 ((E 0).symm x) = f 2 ((E 0).symm x)
  rw [← hx]
  exact hSum _

/-- The six new labels per index, with the cyclic phase recurrence imposed. -/
structure BlockPlan (I G : Type*) [AddCommGroup G] where
  input : Fin 3 → I → G
  previous : Equiv.Perm I
  phase : I → G
  slot : I → G
  phase_difference : ∀ j, phase j - phase (previous j) = input 0 j + input 1 j - input 2 j

def BlockPlan.x (P : BlockPlan I G) (j : I) : G := P.slot (P.previous j) - P.input 1 j
def BlockPlan.y (P : BlockPlan I G) (j : I) : G := P.slot j - P.x j
def BlockPlan.X (P : BlockPlan I G) (j : I) : G := P.x j + P.phase j
def BlockPlan.Y (P : BlockPlan I G) (j : I) : G := P.input 2 j - P.X (P.previous j)
def BlockPlan.Z (P : BlockPlan I G) (j : I) : G := P.input 0 j + P.y (P.previous j)

def BlockPlan.fresh (P : BlockPlan I G) (i : Fin 3) (q : Fin 2 × I) : G :=
  ![![P.x, P.X], ![P.y, P.Y], ![P.slot, P.Z]] i q.1 q.2

theorem BlockPlan.first_row_sum (P : BlockPlan I G) (j : I) : P.x j + P.y j = P.slot j := by
  simp [BlockPlan.y]

theorem BlockPlan.second_row_sum (P : BlockPlan I G) (j : I) : P.X j + P.Y j = P.Z j := by
  calc
    _ = P.x j - P.x (P.previous j) + (P.phase j - P.phase (P.previous j)) + P.input 2 j := by
      simp only [BlockPlan.Y, BlockPlan.X]
      abel
    _ = _ := by
      rw [P.phase_difference]
      simp only [BlockPlan.Z, BlockPlan.y, BlockPlan.x]
      abel

private def splitRows (I : Type*) : (Fin 3 × I) ≃ (I ⊕ (Fin 2 × I)) where
  toFun q := ![fun x => Sum.inl x, fun x => Sum.inr (0,x), fun x => Sum.inr (1,x)] q.1 q.2
  invFun r := r.elim (fun x => (0,x)) (fun q => (q.1.succ,q.2))
  left_inv q := by rcases q with ⟨i,x⟩; fin_cases i <;> rfl
  right_inv q := by
    rcases q with x | ⟨i,x⟩
    · rfl
    · fin_cases i <;> rfl

private def rearrange (π : Equiv.Perm (Fin 3)) (advance : Fin 3 → Equiv.Perm I) : Equiv.Perm (Fin 3 × I) where
  toFun q := (π q.1, advance q.1 q.2)
  invFun q := (π.symm q.1, (advance (π.symm q.1)).symm q.2)
  left_inv q := by simp
  right_inv q := by simp

private def rowPlace (i : Fin 3) : Equiv.Perm (Fin 3) :=
  ![Equiv.addRight (1 : Fin 3), Equiv.swap 1 2, Equiv.swap 0 1] i

private def BlockPlan.wholeIndex (P : BlockPlan I G) (i : Fin 3) : (Fin 3 × I) ≃ (I ⊕ (Fin 2 × I)) :=
  (rearrange (rowPlace i) (fun r => if r = i+1 then P.previous else Equiv.refl I)).trans (splitRows I)

private def BlockPlan.whole (P : BlockPlan I G) (i : Fin 3) (q : Fin 3 × I) : G :=
  Sum.elim (P.input i) (P.fresh i) (P.wholeIndex i q)

private theorem BlockPlan.whole_sums (P : BlockPlan I G) (q : Fin 3 × I) :
    P.whole 0 q + P.whole 1 q = P.whole 2 q := by
  rcases q with ⟨i,j⟩
  fin_cases i
  · change P.x j + P.input 1 j = P.slot (P.previous j)
    simp [BlockPlan.x]
  · change P.X (P.previous j) + P.Y j = P.input 2 j
    simp [BlockPlan.Y]
  · change P.input 0 j + P.y (P.previous j) = P.Z j
    rfl

private theorem BlockPlan.whole_images (P : BlockPlan I G) : coordinateImages P.whole =
    (fun i => coordinateImages P.fresh i ∪ coordinateImages P.input i) := by
  funext i
  ext x
  constructor
  · intro hx
    obtain ⟨r,_,rfl⟩ := mem_image.1 hx
    unfold BlockPlan.whole
    cases h : P.wholeIndex i r with
    | inl u => exact mem_union_right _ (mem_image.2 ⟨u,mem_univ _,rfl⟩)
    | inr v => exact mem_union_left _ (mem_image.2 ⟨v,mem_univ _,rfl⟩)
  · intro hx
    rcases mem_union.1 hx with hy | hy
    · obtain ⟨a,_,rfl⟩ := mem_image.1 hy
      obtain ⟨r,hr⟩ := (P.wholeIndex i).surjective (Sum.inr a)
      exact mem_image.2 ⟨r,mem_univ _,by simp [BlockPlan.whole,hr]⟩
    · obtain ⟨a,_,rfl⟩ := mem_image.1 hy
      obtain ⟨r,hr⟩ := (P.wholeIndex i).surjective (Sum.inl a)
      exact mem_image.2 ⟨r,mem_univ _,by simp [BlockPlan.whole,hr]⟩

/-- The same fresh labels can be matched either alone or together with the input
block. The only placement assumptions are injectivity and freshness in each part. -/
theorem BlockPlan.two_matchings (P : BlockPlan I G)
    (hInput : ∀ i, Function.Injective (P.input i)) (hFresh : ∀ i, Function.Injective (P.fresh i))
    (hAway : ∀ i, Disjoint (coordinateImages P.fresh i) (coordinateImages P.input i)) :
    PerfectSumMatching (coordinateImages P.fresh) ∧
      PerfectSumMatching (fun i => coordinateImages P.fresh i ∪ coordinateImages P.input i) := by
  refine ⟨perfectSumMatching_of_coordinateImages P.fresh hFresh ?_, ?_⟩
  · rintro ⟨i,j⟩
    fin_cases i
    · exact P.first_row_sum j
    · exact P.second_row_sum j
  · rw [← P.whole_images]
    apply perfectSumMatching_of_coordinateImages P.whole _ P.whole_sums
    intro i
    apply Function.Injective.comp _ (P.wholeIndex i).injective
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (hInput i h)
      | inr b => exact (Finset.disjoint_left.1 (hAway i) (mem_image_of_mem _ (mem_univ b))
          (mem_image.2 ⟨a,mem_univ _,h⟩)).elim
    | inr a =>
      cases b with
      | inl b => exact (Finset.disjoint_left.1 (hAway i) (mem_image_of_mem _ (mem_univ a))
          (mem_image.2 ⟨b,mem_univ _,h.symm⟩)).elim
      | inr b => exact congrArg Sum.inr (hFresh i h)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Block Forms -/

section

/-! The six cyclic block site formulas as affine forms in the free slots. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open Compact

variable {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} [NeZero n]

def slotIndicator (j i : I) : ℤ := if j=i then 1 else 0

def slotCoeff (p : Equiv.Perm I) (form : Fin 6 × I) (i : I) : ℤ :=
  let j := form.2
  let u k := slotIndicator k i
  ![u (p j), u j-u (p j), u (p j), -(u (p (p j))), u j, u (p j)-u (p (p j))] form.1

def slotConstant (P : BlockPlan I (ZMod n)) (form : Fin 6 × I) : ZMod n :=
  let j := form.2
  let b := P.input 1
  ![-b j,b j,-b j+P.phase j,P.input 2 j+b (P.previous j)-P.phase (P.previous j),
    0,P.input 0 j+b (P.previous j)] form.1

def blockSlotForm (P : BlockPlan I (ZMod n)) (form : Fin 6 × I) : AffineForm I (ZMod n) :=
  ⟨fun i => slotCoeff P.previous form i,slotConstant P form⟩

private theorem sum_slot (assigned : I → ZMod n) (j : I) :
    (∑ i, (if j=i then (1 : ZMod n) else 0)*assigned i) = assigned j := by
  simp [ite_mul, Finset.sum_ite_eq]

private theorem sum_slot_int (assigned : I → ZMod n) (j : I) :
    (∑ i, (slotIndicator j i : ZMod n)*assigned i) = assigned j := by
  calc
    _ = ∑ i, (if j=i then (1 : ZMod n) else 0)*assigned i := by
      apply sum_congr rfl
      intro i _
      unfold slotIndicator
      split_ifs <;> norm_num
    _ = _ := sum_slot assigned j

theorem blockSlotForm_eval (P : BlockPlan I (ZMod n)) (form : Fin 6 × I) :
    (blockSlotForm P form).eval P.slot =
      ![P.x form.2,P.y form.2,P.X form.2,P.Y form.2,P.slot form.2,P.Z form.2] form.1 := by
  obtain ⟨f,j⟩ := form
  fin_cases f
  · change -P.input 1 j + (∑ i, (slotIndicator (P.previous j) i : ZMod n)*P.slot i) = P.x j
    rw [sum_slot_int,BlockPlan.x]
    abel
  · change P.input 1 j + (∑ i, (Int.cast (slotIndicator j i-slotIndicator (P.previous j) i) : ZMod n)*P.slot i) = P.y j
    simp only [Int.cast_sub,sub_mul,sum_sub_distrib,sum_slot_int,BlockPlan.y,BlockPlan.x]
    abel
  · change -P.input 1 j + P.phase j +
      (∑ i, (slotIndicator (P.previous j) i : ZMod n)*P.slot i) = P.X j
    simp only [sum_slot_int,BlockPlan.X,BlockPlan.x]
    abel
  · change P.input 2 j+P.input 1 (P.previous j)-P.phase (P.previous j) +
      (∑ i, (Int.cast (-slotIndicator (P.previous (P.previous j)) i) : ZMod n)*P.slot i) = P.Y j
    simp only [Int.cast_neg,neg_mul,sum_neg_distrib,sum_slot_int,BlockPlan.Y,BlockPlan.X,BlockPlan.x]
    abel
  · change 0+(∑ i, (slotIndicator j i : ZMod n)*P.slot i) = P.slot j
    rw [sum_slot_int,zero_add]
  · change P.input 0 j+P.input 1 (P.previous j) +
      (∑ i, (Int.cast (slotIndicator (P.previous j) i-slotIndicator (P.previous (P.previous j)) i) : ZMod n)*
        P.slot i) = P.Z j
    simp only [Int.cast_sub,sub_mul,sum_sub_distrib,sum_slot_int,BlockPlan.Z,BlockPlan.y,BlockPlan.x]
    abel

theorem slotCoeff_abs_le_one (p : Equiv.Perm I) (form : Fin 6 × I) (i : I) :
    |slotCoeff p form i| ≤ 1 := by
  obtain ⟨f,j⟩ := form
  fin_cases f
  all_goals simp only [slotCoeff,slotIndicator,Matrix.cons_val_succ,Matrix.cons_val_zero]
  all_goals split_ifs <;> norm_num

private def incidentSlotForms (p : Equiv.Perm I) (i : I) : Finset (Fin 6 × I) :=
  (univ : Finset (Fin 8)).image (fun q =>
    ![(0, p.symm i), (1,i), (1,p.symm i), (2,p.symm i),
      (3,p.symm (p.symm i)), (4,i), (5,p.symm i), (5,p.symm (p.symm i))] q)

theorem count_slot_coeff_occurrences (p : Equiv.Perm I) (i : I) :
    ((univ : Finset (Fin 6 × I)).filter (fun f => slotCoeff p f i ≠ 0)).card ≤ 8 := by
  classical
  have hSub : ((univ : Finset (Fin 6 × I)).filter (fun f => slotCoeff p f i ≠ 0)) ⊆ incidentSlotForms p i := by
    rintro ⟨f,j⟩ hf
    have h := (mem_filter.mp hf).2
    have h1 (hEq : p j = i) : j = p.symm i := (p.eq_symm_apply).mpr hEq
    have h2 (hEq : p (p j) = i) : j = p.symm (p.symm i) :=
      (p.eq_symm_apply).mpr ((p.eq_symm_apply).mpr hEq)
    fin_cases f
    · have he : p j = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨0,mem_univ _,by rw [h1 he]; rfl⟩
    · by_cases hj : j = i
      · exact mem_image.mpr ⟨1,mem_univ _,by subst j; rfl⟩
      · have he : p j = i := by simpa [slotCoeff,slotIndicator,hj] using h
        exact mem_image.mpr ⟨2,mem_univ _,by rw [h1 he]; rfl⟩
    · have he : p j = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨3,mem_univ _,by rw [h1 he]; rfl⟩
    · have he : p (p j) = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨4,mem_univ _,by rw [h2 he]; rfl⟩
    · have he : j = i := by simpa [slotCoeff,slotIndicator] using h
      exact mem_image.mpr ⟨5,mem_univ _,by subst j; rfl⟩
    · by_cases hj : p j = i
      · exact mem_image.mpr ⟨6,mem_univ _,by rw [h1 hj]; rfl⟩
      · have he : p (p j) = i := by simpa [slotCoeff,slotIndicator,hj] using h
        exact mem_image.mpr ⟨7,mem_univ _,by rw [h2 he]; rfl⟩
  exact (card_le_card hSub).trans (by simpa [incidentSlotForms] using
    (card_image_le : ((univ : Finset (Fin 8)).image _).card ≤ univ.card))

def positiveSlot (p : Equiv.Perm I) (f : Fin 6 × I) : Option I :=
  let j := f.2
  ![some (p j),some j,some (p j),none,some j,some (p j)] f.1

def negativeSlot (p : Equiv.Perm I) (f : Fin 6 × I) : Option I :=
  let j := f.2
  ![none,some (p j),none,some (p (p j)),none,some (p (p j))] f.1

private theorem slotCoeff_eq_slot_indicators (p : Equiv.Perm I) (f : Fin 6 × I) (i : I) :
    slotCoeff p f i = (if positiveSlot p f = some i then 1 else 0) -
      (if negativeSlot p f = some i then 1 else 0) := by
  obtain ⟨f,j⟩ := f
  fin_cases f <;> simp [slotCoeff,slotIndicator,positiveSlot,negativeSlot]

private theorem slots_distinct (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j)
    (f : Fin 6 × I) (j : I) :
    ¬(positiveSlot p f = some j ∧ negativeSlot p f = some j) := by
  obtain ⟨f,i⟩ := f
  fin_cases f <;> simp [positiveSlot,negativeSlot]
  · rintro rfl h
    exact hp i h
  · rintro h₁ h₂
    exact hp (p i) (h₂.trans h₁.symm)

theorem slotCoeff_eq_one_iff (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j)
    (f : Fin 6 × I) (i : I) : slotCoeff p f i = 1 ↔ positiveSlot p f = some i := by
  rw [slotCoeff_eq_slot_indicators]
  have h := slots_distinct p hp f i
  by_cases hp' : positiveSlot p f = some i <;> by_cases hn' : negativeSlot p f = some i <;> simp_all

theorem slotCoeff_eq_neg_one_iff (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j)
    (f : Fin 6 × I) (i : I) : slotCoeff p f i = -1 ↔ negativeSlot p f = some i := by
  rw [slotCoeff_eq_slot_indicators]
  have h := slots_distinct p hp f i
  by_cases hp' : positiveSlot p f = some i <;> by_cases hn' : negativeSlot p f = some i <;> simp_all

private theorem slot_eq_of_cases {a b : Option I} (h : ∀ i : I, a=some i ↔ b=some i) : a=b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some i => exact (by simpa using (h i).mpr rfl)
  | some i => exact ((h i).mp rfl).symm

theorem slotCoeff_eq_iff (p : Equiv.Perm I) (hp : ∀ j, p j ≠ j) (f g : Fin 6 × I) :
    slotCoeff p f = slotCoeff p g ↔
      positiveSlot p f = positiveSlot p g ∧ negativeSlot p f = negativeSlot p g := by
  constructor
  · intro h
    refine ⟨slot_eq_of_cases (fun i => ?_),slot_eq_of_cases (fun i => ?_)⟩
    · simp only [← slotCoeff_eq_one_iff p hp,h]
    · simp only [← slotCoeff_eq_neg_one_iff p hp,h]
  · rintro ⟨hPos,hNeg⟩
    funext i
    simp only [slotCoeff_eq_slot_indicators,hPos,hNeg]

end Lax902677Proofs.CompactDense

end

/-! ## Exact Block Separation -/

section

/-! Equal-slope block requests have distinct sites at every prohibited shift. -/

open Finset

namespace Lax902677Proofs.CompactDense

variable {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ} [NeZero n]

def blockSitePart (j : Fin 6) : Fin 3 := ![0,1,0,1,2,2] j

def blockLabelWindow (n : ℕ) : Finset (ZMod n) := {0,2,-2,4,-4,6,-6}

def blockConflictShifts (i j : Fin 6) : Finset (ZMod n) :=
  if (blockSitePart i = 0 ∧ blockSitePart j ≠ 2) ∨
      (blockSitePart j = 0 ∧ blockSitePart i ≠ 2) then blockLabelWindow n
  else if blockSitePart i = 2 ∧ blockSitePart j = 2 then {0,2,-2} else {0}

private theorem blockLabelWindow_neg (r : ZMod n) : -r ∈ blockLabelWindow n ↔ r ∈ blockLabelWindow n := by
  simp only [blockLabelWindow,mem_insert,mem_singleton,neg_eq_iff_eq_neg,neg_neg,neg_zero]
  tauto

theorem block_equal_slopes_separate (P : BlockPlan I (ZMod n)) (hp : ∀ j, P.previous j ≠ j)
    (ha : ∀ j, P.input 0 j ≠ 0) (hb : ∀ j, P.input 1 j ≠ 0)
    (hPhase : ∀ j, P.phase j ∉ blockLabelWindow n)
    (hPhaseInput : ∀ j, P.phase j ≠ P.input 1 j)
    {f g : Fin 6 × I} (hDistinct : f ≠ g)
    (hCoeff : slotCoeff P.previous f = slotCoeff P.previous g)
    {δ : ZMod n} (hShift : δ ∈ blockConflictShifts f.1 g.1) :
    slotConstant P f - slotConstant P g ≠ δ := by
  obtain ⟨hPos,hNeg⟩ := (slotCoeff_eq_iff P.previous hp f g).mp hCoeff
  rcases f with ⟨u,i⟩
  rcases g with ⟨v,j⟩
  fin_cases u <;> fin_cases v
  all_goals simp [positiveSlot,negativeSlot] at hPos hNeg
  all_goals try exact (hDistinct (by subst_vars; rfl)).elim
  all_goals
    simp only [blockConflictShifts,blockSitePart,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_succ,Prod.fst] at hShift
  all_goals try simp [blockConflictShifts,blockSitePart] at hShift
  all_goals subst_vars
  all_goals intro he
  case «0».«2» =>
    change -P.input 1 j-(-P.input 1 j+P.phase j) = δ at he
    have h : -P.phase j = δ := by linear_combination he
    exact hPhase j ((blockLabelWindow_neg _).mp (by rwa [h]))
  case «0».«4» =>
    change -P.input 1 i-0 = 0 at he
    apply hb i
    linear_combination -he
  case «1».«5» =>
    change P.input 1 (P.previous j)-(P.input 0 j+P.input 1 (P.previous j)) = 0 at he
    apply ha j
    linear_combination -he
  case «2».«0» =>
    change (-P.input 1 j+P.phase j)-(-P.input 1 j) = δ at he
    have h : P.phase j = δ := by linear_combination he
    exact hPhase j (by rwa [h])
  case «2».«4» =>
    change (-P.input 1 i+P.phase i)-0 = 0 at he
    apply hPhaseInput i
    linear_combination he
  case «4».«0» =>
    change 0-(-P.input 1 j) = 0 at he
    apply hb j
    linear_combination he
  case «4».«2» =>
    change 0-(-P.input 1 j+P.phase j) = 0 at he
    apply hPhaseInput j
    linear_combination -he
  case «5».«1» =>
    change (P.input 0 i+P.input 1 (P.previous i))-P.input 1 (P.previous i) = 0 at he
    apply ha i
    linear_combination he

end Lax902677Proofs.CompactDense

end

/-! ## Exact Phases -/

section

/-! A cyclic additive phase recurrence with finitely many excluded translations. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] {k : ℕ}

private theorem phase_prefix_difference (r : Fin (k+1) → G) (hSum : ∑ i, r i = 0) :
    ∃ f : Fin (k+1) → G, ∀ i, f i-f ((finRotate (k+1)).symm i) = r i := by
  classical
  let f (i : Fin (k+1)) := ∑ j ∈ Iic i, r j
  refine ⟨f,fun i => ?_⟩
  by_cases h : i = 0
  · subst i
    have hPrev : (finRotate (k+1)).symm 0 = Fin.last k :=
      (finRotate (k+1)).symm_apply_eq.mpr (finRotate_last).symm
    have hTop : Iic (Fin.last k) = univ := by
      ext j
      simp [Fin.le_last]
    have hBot : Iic (0 : Fin (k+1)) = {0} := by
      ext j
      simp
    rw [hPrev]
    simp only [f,hTop,hBot,sum_singleton,hSum,sub_zero]
  · let p := (finRotate (k+1)).symm i
    have hPrev : (p : ℕ) = (i : ℕ)-1 := coe_finRotate_symm_of_ne_zero h
    have hLt : p < i := (finRotate_symm_lt_iff_ne_zero i).mpr h
    have hInterval : Iic i = insert i (Iic p) := by
      ext j
      simp only [mem_Iic,mem_insert]
      constructor
      · intro hji
        rcases lt_or_eq_of_le hji with hji | he
        · exact Or.inr (by omega)
        · exact Or.inl he
      · rintro (rfl | hp)
        · exact le_rfl
        · exact hp.trans hLt.le
    have hNot : i ∉ Iic p := by simpa only [mem_Iic] using not_le_of_gt hLt
    change f i-f p = _
    simp only [f, hInterval, sum_insert hNot, add_sub_cancel_right]

/-- Start with a prefix-sum solution, then translate all phases by a common value
avoiding the union of the translated forbidden sets. -/
theorem exists_cyclic_phases (r : Fin (k+1) → G) (hSum : ∑ i, r i = 0)
    (forbidden : Fin (k+1) → Finset G) (hFew : (∑ i, (forbidden i).card) < Fintype.card G) :
    ∃ f : Fin (k+1) → G, ∀ i,
      f i-f ((finRotate (k+1)).symm i) = r i ∧ f i ∉ forbidden i := by
  obtain ⟨base,hBase⟩ := phase_prefix_difference r hSum
  let bad := univ.biUnion (fun i => (forbidden i).image (fun a => a-base i))
  have hCard : bad.card < Fintype.card G := by
    apply card_biUnion_le.trans_lt
    exact (sum_le_sum (fun i (_ : i ∈ univ) => card_image_le)).trans_lt hFew
  have hPick : ∃ g : G, g ∉ bad := by
    by_contra! h
    exact (not_le_of_gt hCard) (by simpa using card_le_card (s := univ) (t := bad) (fun a _ => h a))
  obtain ⟨shift,hShift⟩ := hPick
  refine ⟨fun i => base i+shift,fun i => ⟨?_,?_⟩⟩
  · simpa only [add_sub_add_right_eq_sub] using hBase i
  · intro hi
    apply hShift
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨base i+shift,hi,by abel⟩⟩

end Lax902677Proofs.CompactDense

end

/-! ## Exact Placed Blocks -/

section

/-! Place the explicit two-matching block using a signed affine catalogue. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open Compact DenseExact

noncomputable section

variable {n k : ℕ} [NeZero n]

def blockPartShifts (n : ℕ) (i j : Fin 3) : Finset (ZMod n) :=
  if (i=0 ∧ j≠2) ∨ (j=0 ∧ i≠2) then blockLabelWindow n
  else if i=2 ∧ j=2 then {0,2,-2} else {0}

private theorem block_slot_shift_eq (i j : Fin 6) :
    blockConflictShifts (n := n) i j = blockPartShifts n (blockSitePart i) (blockSitePart j) := rfl

private def blockFreshSite (i : Fin 3) (r : Fin 2) : Fin 6 := ![![0,2],![1,3],![4,5]] i r

private theorem part_of_blockFreshSite (i : Fin 3) (r : Fin 2) : blockSitePart (blockFreshSite i r) = i := by
  fin_cases i <;> fin_cases r <;> rfl

private theorem blockFreshSite_injective (i : Fin 3) : Function.Injective (blockFreshSite i) := by
  intro r s h
  fin_cases i <;> fin_cases r <;> fin_cases s <;> first | rfl | contradiction

private theorem blockFreshSite_value (P : BlockPlan (Fin (k+1)) (ZMod n)) (i : Fin 3)
    (r : Fin 2) (j : Fin (k+1)) :
    (blockSlotForm P (blockFreshSite i r,j)).eval P.slot = P.fresh i (r,j) := by
  rw [blockSlotForm_eval]
  fin_cases i <;> fin_cases r <;> rfl

private theorem block_slot_support_nonempty (p : Equiv.Perm (Fin (k+1))) (hPrev : ∀ j, p j ≠ j)
    (f : Fin 6 × Fin (k+1)) : (intFormSupport (slotCoeff p f)).Nonempty := by
  rcases f with ⟨u,j⟩
  have hPos (x : Fin (k+1)) (hx : positiveSlot p (u,j) = some x) :
      x ∈ intFormSupport (slotCoeff p (u,j)) := by
    rw [mem_intFormSupport,(slotCoeff_eq_one_iff p hPrev _ _).mpr hx]
    decide
  have hNeg (x : Fin (k+1)) (hx : negativeSlot p (u,j) = some x) :
      x ∈ intFormSupport (slotCoeff p (u,j)) := by
    rw [mem_intFormSupport,(slotCoeff_eq_neg_one_iff p hPrev _ _).mpr hx]
    decide
  fin_cases u
  · exact ⟨p j,hPos _ rfl⟩
  · exact ⟨j,hPos _ rfl⟩
  · exact ⟨p j,hPos _ rfl⟩
  · exact ⟨p (p j),hNeg _ rfl⟩
  · exact ⟨j,hPos _ rfl⟩
  · exact ⟨p j,hPos _ rfl⟩

theorem exists_placed_two_matchings (input : Fin 3 → Fin (k+1) → ZMod n)
    (hK : 1 ≤ k) (hLarge : 8*(k+1) < n)
    (hInj : ∀ i, Function.Injective (input i))
    (hFirst : ∀ j, input 0 j ≠ 0) (hSecond : ∀ j, input 1 j ≠ 0)
    (hSum : ∑ j, (input 0 j+input 1 j-input 2 j) = 0)
    (available : Triple (ZMod n)) (forbidden : Finset (ZMod n)) (hInput : ∀ i j, input i j ∈ forbidden)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hZero : ∀ i j, 0 ∈ shifts i j) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*forbidden.card+2*(requestConflicts (univ : Finset (Fin 6 × Fin (k+1)))
          (fun q => blockSitePart q.1) shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ E : Triple (ZMod n), (∀ i, E i ⊆ available i \ forbidden) ∧
      (∀ i, (E i).card = 2*(k+1)) ∧
      PerfectSumMatching E ∧ PerfectSumMatching (fun i => E i ∪ coordinateImages input i) := by
  let previous := (finRotate (k+1)).symm
  have hPrevious (j : Fin (k+1)) : previous j ≠ j := by
    by_cases h : j=0
    · subst j
      have hPrevZero : previous 0 = Fin.last k := (finRotate (k+1)).symm_apply_eq.mpr finRotate_last.symm
      rw [hPrevZero]
      intro he
      have ht := congrArg Fin.val he
      simp at ht
      omega
    · exact ne_of_lt ((finRotate_symm_lt_iff_ne_zero j).mpr h)
  let ban (j : Fin (k+1)) := insert (input 1 j) (blockLabelWindow n)
  have hBan (j : Fin (k+1)) : (ban j).card ≤ 8 := by
    apply (card_insert_le _ _).trans
    unfold blockLabelWindow
    have h : ({(0 : ZMod n),2,-2,4,-4,6,-6} : Finset (ZMod n)).card ≤ 7 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
            (Nat.add_le_add_right (card_singleton _).le _)) _)) _)) _)) _)) _)
    exact Nat.add_le_add_right h 1
  have hBanSum : (∑ j, (ban j).card) < Fintype.card (ZMod n) := by
    rw [ZMod.card]
    calc
      _ ≤ ∑ _j : Fin (k+1), 8 := sum_le_sum (fun j _ => hBan j)
      _ = 8*(k+1) := by simp [nsmul_eq_mul,mul_comm]
      _ < _ := hLarge
  obtain ⟨phase,hPhase⟩ := exists_cyclic_phases (fun j => input 0 j+input 1 j-input 2 j) hSum ban hBanSum
  let P : BlockPlan (Fin (k+1)) (ZMod n) := ⟨input,previous,phase,fun _ => 0,fun j => (hPhase j).1⟩
  obtain ⟨slot,hMembership,hDistinct⟩ := repair_from_signed_catalogue available forbidden
    (univ : Finset (Fin 6 × Fin (k+1))) (slotCoeff previous) (slotConstant P) (fun q => blockSitePart q.1)
    shifts (fun f _ => block_slot_support_nonempty previous hPrevious f)
    (fun f _ x => slotCoeff_abs_le_one previous f x)
    (fun x => (count_slot_coeff_occurrences previous x).trans (by decide))
    (fun u _ v _ hNe hCoeff δ hδ => block_equal_slopes_separate P hPrevious hFirst hSecond
      (fun j h => (hPhase j).2 (mem_insert_of_mem h))
      (fun j h => (hPhase j).2 (by change phase j = input 1 j at h; rw [h]; exact mem_insert_self _ _))
      hNe hCoeff ((block_slot_shift_eq (n := n) _ _).symm ▸ hShift _ _ hδ)) hSupply
  let Q : BlockPlan (Fin (k+1)) (ZMod n) := { P with slot := slot }
  have hEq (i : Fin 3) (r : Fin 2) (j : Fin (k+1)) :
      (intForm (slotCoeff previous (blockFreshSite i r,j)) (slotConstant P (blockFreshSite i r,j))).eval slot =
        Q.fresh i (r,j) := blockFreshSite_value Q i r j
  have hMem (i : Fin 3) (r : Fin 2) (j : Fin (k+1)) :
      Q.fresh i (r,j) ∈ available i ∧ Q.fresh i (r,j) ∉ forbidden := by
    simpa only [hEq,part_of_blockFreshSite] using hMembership (blockFreshSite i r,j) (mem_univ _)
  have hFreshInj (i : Fin 3) : Function.Injective (Q.fresh i) := by
    rintro ⟨r,j⟩ ⟨s,l⟩ he
    by_contra hNe
    have hNe' : (blockFreshSite i r,j) ≠ (blockFreshSite i s,l) := by
      intro h
      exact hNe (Prod.ext (blockFreshSite_injective i (congrArg Prod.fst h))
        (congrArg (fun p : Fin 6 × Fin (k+1) => p.2) h))
    apply hDistinct _ (mem_univ _) _ (mem_univ _) hNe' 0 (hZero _ _)
    simpa only [hEq] using sub_eq_zero.mpr he
  have hAway (i : Fin 3) : Disjoint (coordinateImages Q.fresh i) (coordinateImages input i) := by
    refine disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨⟨r,j⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hx'
    exact (hMem i r j).2 (hv ▸ hInput i v)
  obtain ⟨hAlone,hWith⟩ := Q.two_matchings hInj hFreshInj hAway
  refine ⟨coordinateImages Q.fresh,fun i x hx => ?_,fun i => ?_,hAlone,hWith⟩
  · obtain ⟨⟨r,j⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr (hMem i r j)
  · rw [coordinateImages,card_image_of_injective _ (hFreshInj i)]
    simp

end

end Lax902677Proofs.CompactDense

end
