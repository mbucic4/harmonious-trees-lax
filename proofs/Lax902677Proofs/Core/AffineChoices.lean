import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! Avoid simultaneous finite tests by charging each test to the last variable
on which it depends. The same argument permits multi-valued forbidden fibres. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

variable {X A E : Type*} [DecidableEq X] [DecidableEq A] [DecidableEq E] [Fintype X]

omit [DecidableEq E] in
/-- An assignment avoiding every finite test exists if at each variable the
total number of values each incident test could exclude is less than the
number of allowed values. A test with empty support must always be false. -/
theorem exists_avoiding_local_tests [Nonempty A] (tests : Finset E) (options : X → Finset A)
    (support : E → Finset X) (bad : E → (X → A) → Prop) [∀ e v, Decidable (bad e v)]
    (budget : E → X → ℕ)
    (hLocal : ∀ e ∈ tests, ∀ v w : X → A, (∀ x ∈ support e, v x = w x) → (bad e v ↔ bad e w))
    (hEmpty : ∀ e ∈ tests, support e = ∅ → ∀ v, ¬bad e v)
    (hFibre : ∀ e ∈ tests, ∀ x ∈ support e, ∀ a : X → A,
      ((options x).filter (fun z => bad e (Function.update a x z))).card ≤ budget e x)
    (hChoices : ∀ x : X, (∑ e ∈ tests.filter (fun e => x ∈ support e), budget e x) < (options x).card) :
    ∃ a : X → A, (∀ x, a x ∈ options x) ∧ ∀ e ∈ tests, ¬bad e a := by
  classical
  have hPartial (chosen : Finset X) : ∃ a : X → A, (∀ x ∈ chosen, a x ∈ options x) ∧
      ∀ e ∈ tests, support e ⊆ chosen → ¬bad e a := by
    induction chosen using Finset.induction_on with
    | empty =>
      let a : X → A := fun _ => Classical.choice inferInstance
      exact ⟨a, by simp, fun e he hs => hEmpty e he (Finset.subset_empty.mp hs) a⟩
    | @insert x earlier hx ih =>
      obtain ⟨a, ha, hEarlier⟩ := ih
      let incident := tests.filter (fun e => x ∈ support e)
      let fails (e : E) := (options x).filter (fun z => bad e (Function.update a x z))
      let forbidden := incident.biUnion fails
      have hCount : forbidden.card < (options x).card := by
        apply Finset.card_biUnion_le.trans_lt
        apply LE.le.trans_lt _ (hChoices x)
        exact Finset.sum_le_sum (fun e he => hFibre e (Finset.mem_filter.mp he).1 x (Finset.mem_filter.mp he).2 a)
      have hPick : ∃ z ∈ options x, z ∉ forbidden := by
        by_contra! no
        exact (Nat.not_le_of_lt hCount) (Finset.card_le_card no)
      obtain ⟨z, hz, hFree⟩ := hPick
      let next := Function.update a x z
      refine ⟨next, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with h | hy
        · simpa [next, h] using hz
        · have hn : y ≠ x := fun he => hx (he ▸ hy)
          simpa only [next, Function.update_of_ne hn] using ha y hy
      · intro e he hs hb
        by_cases hAt : x ∈ support e
        · apply hFree
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hAt⟩,
            Finset.mem_filter.mpr ⟨hz, hb⟩⟩
        · have hPrior : support e ⊆ earlier := fun y hy =>
            (Finset.mem_insert.mp (hs hy)).resolve_left (fun heq => hAt (heq ▸ hy))
          have hStable : ∀ y ∈ support e, next y = a y := fun y hy =>
            Function.update_of_ne (fun hn : y = x => hAt (hn ▸ hy)) _ _
          exact hEarlier e he hPrior ((hLocal e he next a hStable).mp hb)
  obtain ⟨a, ha, h⟩ := hPartial Finset.univ
  exact ⟨a, fun x => ha x (Finset.mem_univ _), fun e he => h e he (Finset.subset_univ _)⟩

@[ext] structure AffineForm (X A : Type*) where
  coeff : X → A
  constant : A

namespace AffineForm

variable [CommRing A]

def eval (form : AffineForm X A) (values : X → A) : A :=
  form.constant + ∑ x, form.coeff x * values x

def support (form : AffineForm X A) : Finset X :=
  Finset.univ.filter (fun x => form.coeff x ≠ 0)

omit [DecidableEq X] in
@[simp] theorem mem_support (form : AffineForm X A) (x : X) :
    x ∈ form.support ↔ form.coeff x ≠ 0 := by simp [support]

def difference (left right : AffineForm X A) : AffineForm X A :=
  ⟨fun x => left.coeff x - right.coeff x, left.constant - right.constant⟩

omit [DecidableEq X] in
theorem eval_congr_support {form : AffineForm X A} {v w : X → A}
    (h : ∀ x ∈ form.support, v x = w x) : form.eval v = form.eval w := by
  unfold eval
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h0 : form.coeff x = 0
  · simp [h0]
  · rw [h x ((form.mem_support x).mpr h0)]

omit [DecidableEq X] [DecidableEq A] in
@[simp] theorem eval_difference (left right : AffineForm X A) (v : X → A) :
    (left.difference right).eval v = left.eval v - right.eval v := by
  unfold eval difference
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

omit [DecidableEq A] in
private theorem eval_update (form : AffineForm X A) (v : X → A) (x : X) (z : A) :
    form.eval (Function.update v x z) = form.constant +
      (∑ y ∈ Finset.univ.erase x, form.coeff y * v y) + form.coeff x * z := by
  unfold eval
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), Function.update_self, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro y hy
  rw [Function.update_of_ne (Finset.mem_erase.mp hy).1]

theorem zero_fibre_card_le_one [IsDomain A] (form : AffineForm X A) (options : Finset A)
    (v : X → A) (x : X) (hx : x ∈ form.support) :
    (options.filter fun z => form.eval (Function.update v x z) = 0).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y hy z hz
  have he : form.eval (Function.update v x y) = form.eval (Function.update v x z) :=
    (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hz).2.symm
  simp only [eval_update, add_right_inj] at he
  exact mul_left_cancel₀ ((form.mem_support x).mp hx) he

end AffineForm

omit [DecidableEq E] in
/-- Integer or rational affine equalities can be avoided whenever each
variable has more choices than the number of tests with nonzero slope in it. -/
theorem exists_avoiding_affine_equalities [CommRing A] [IsDomain A]
    (tests : Finset E) (options : X → Finset A) (left right : E → AffineForm X A)
    (hDifferent : ∀ e ∈ tests, left e ≠ right e)
    (hChoices : ∀ x : X,
      (tests.filter (fun e => (left e).coeff x ≠ (right e).coeff x)).card < (options x).card) :
    ∃ a : X → A, (∀ x, a x ∈ options x) ∧ ∀ e ∈ tests, (left e).eval a ≠ (right e).eval a := by
  let delta e := (left e).difference (right e)
  let support e := (delta e).support
  have hEmpty : ∀ e ∈ tests, support e = ∅ → ∀ v, (delta e).eval v ≠ 0 := by
    intro e he hSupport v
    have hCoeff (x : X) : (delta e).coeff x = 0 := by
      by_contra h
      have hh := ((delta e).mem_support x).mpr h
      change x ∈ support e at hh
      rw [hSupport] at hh
      exact Finset.notMem_empty _ hh
    have hConst : (delta e).constant ≠ 0 := by
      intro h
      apply hDifferent e he
      exact AffineForm.ext (funext (fun x => sub_eq_zero.mp (hCoeff x))) (sub_eq_zero.mp h)
    simpa [AffineForm.eval, hCoeff] using hConst
  have hCard (x : X) :
      (∑ e ∈ tests.filter (fun e => x ∈ support e), (1 : ℕ)) < (options x).card := by
    simpa [support, delta, AffineForm.difference, sub_ne_zero] using hChoices x
  obtain ⟨a, hA, hAvoid⟩ := exists_avoiding_local_tests tests options support
    (fun e v => (delta e).eval v = 0) (fun _ _ => 1)
    (fun _ _ _ _ h => by rw [AffineForm.eval_congr_support h]) hEmpty
    (fun e _ x hx v => (delta e).zero_fibre_card_le_one (options x) v x hx) hCard
  exact ⟨a, hA, fun e he h => hAvoid e he (by simp [delta, h])⟩

variable {F : Type*} [DecidableEq F]

/-- A variable appearing in `d` forms can contribute to at most `2*d*n`
pairwise comparisons among `n` forms. -/
theorem exists_distinct_affine_values [CommRing A] [IsDomain A]
    (sites : Finset F) (form : F → AffineForm X A) (options : X → Finset A)
    (hDistinct : Set.InjOn form (sites : Set F))
    (hChoices : ∀ x : X,
      2 * (sites.filter (fun f => x ∈ (form f).support)).card * sites.card < (options x).card) :
    ∃ a : X → A, (∀ x, a x ∈ options x) ∧ Set.InjOn (fun s => (form s).eval a) (sites : Set F) := by
  classical
  let tests := (sites ×ˢ sites).filter (fun p => p.1 ≠ p.2)
  have hDiff (p : F × F) (hp : p ∈ tests) : form p.1 ≠ form p.2 := by
    obtain ⟨hBoth, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hBoth
    exact fun he => hne (hDistinct hl hr he)
  have hCard (x : X) : (tests.filter (fun p => (form p.1).coeff x ≠ (form p.2).coeff x)).card <
      (options x).card := by
    let hit := sites.filter (fun f => x ∈ (form f).support)
    have hSubset : tests.filter (fun p => (form p.1).coeff x ≠ (form p.2).coeff x) ⊆
        (hit ×ˢ sites) ∪ (sites ×ˢ hit) := by
      rintro ⟨f, g⟩ hp
      obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hp
      obtain ⟨hf, hg⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
      by_cases hF : (form f).coeff x = 0
      · have hG : (form g).coeff x ≠ 0 := fun hg0 => hn (hF.trans hg0.symm)
        exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hf, Finset.mem_filter.mpr
          ⟨hg, ((form g).mem_support x).mpr hG⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨hf, ((form f).mem_support x).mpr hF⟩, hg⟩)
    apply (Finset.card_le_card hSubset).trans_lt
    apply (Finset.card_union_le _ _).trans_lt
    rw [Finset.card_product, Finset.card_product]
    have hSum : hit.card * sites.card + sites.card * hit.card = 2 * hit.card * sites.card := by ring
    rw [hSum]
    exact hChoices x
  obtain ⟨a, ha, hSafe⟩ := exists_avoiding_affine_equalities tests options
    (fun p => form p.1) (fun p => form p.2) hDiff hCard
  refine ⟨a, ha, fun f hf g hg he => ?_⟩
  by_contra hne
  exact hSafe (f, g) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg⟩, hne⟩) he

end Lax902677Proofs.Compact
