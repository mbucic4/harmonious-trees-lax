import Lax902677Proofs.Core.AffineChoices
import Lax902677Proofs.Core.CyclicFibres
import Lax902677Proofs.Core.ExactCharge
import Lax902677Proofs.Core.ExactPerturbation
import Lax902677Proofs.Core.LocalTrials
import Lax902677Proofs.Core.SignedMenuChoices

/-! ## Affine Repair -/

section

/-! Sequentially complete local membership requests and avoid affine equalities. -/

namespace Lax902677Proofs.CompactDense

open Finset Compact
open scoped BigOperators Classical

variable {X A J E : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
  [DecidableEq J] [DecidableEq E]

/-- At each step the supplied choices satisfy the newly completed requests.
The fibre bounds let us choose among them while avoiding all completed tests. -/
theorem exists_repairing_local_requests [Nonempty A]
    (requests : Finset J) (tests : Finset E)
    (requestSupport : J → Finset X) (testSupport : E → Finset X)
    (good : J → (X → A) → Prop) (bad : E → (X → A) → Prop)
    (budget : E → X → ℕ)
    (hGoodLocal : ∀ j ∈ requests, ∀ a b, (∀ x ∈ requestSupport j, a x = b x) → (good j a ↔ good j b))
    (hBadLocal : ∀ e ∈ tests, ∀ a b, (∀ x ∈ testSupport e, a x = b x) → (bad e a ↔ bad e b))
    (hGoodEmpty : ∀ j ∈ requests, requestSupport j = ∅ → ∀ a, good j a)
    (hBadEmpty : ∀ e ∈ tests, testSupport e = ∅ → ∀ a, ¬bad e a)
    (hFibre : ∀ e ∈ tests, ∀ x ∈ testSupport e, ∀ a (choices : Finset A),
      (choices.filter (fun z => bad e (Function.update a x z))).card ≤ budget e x)
    (hSupply : ∀ (chosen : Finset X) (x : X) (a : X → A), x ∉ chosen →
      (∀ e ∈ tests, testSupport e ⊆ chosen → ¬bad e a) →
      ∃ choices : Finset A,
        (∑ e ∈ tests.filter (fun e => x ∈ testSupport e), budget e x) < choices.card ∧
        ∀ z ∈ choices, ∀ j ∈ requests, x ∈ requestSupport j →
          requestSupport j ⊆ insert x chosen → good j (Function.update a x z)) :
    ∃ a : X → A, (∀ j ∈ requests, good j a) ∧ ∀ e ∈ tests, ¬bad e a := by
  classical
  have hPartial (chosen : Finset X) : ∃ a : X → A,
      (∀ j ∈ requests, requestSupport j ⊆ chosen → good j a) ∧
      ∀ e ∈ tests, testSupport e ⊆ chosen → ¬bad e a := by
    induction chosen using Finset.induction_on with
    | empty =>
      let a : X → A := fun _ => Classical.choice inferInstance
      exact ⟨a, fun j hj hs => hGoodEmpty j hj (subset_empty.mp hs) a,
        fun e he hs => hBadEmpty e he (subset_empty.mp hs) a⟩
    | @insert x chosen hx ih =>
      obtain ⟨a, ha, hAvoid⟩ := ih
      obtain ⟨choices, hChoices, hFinish⟩ := hSupply chosen x a hx hAvoid
      let incident := tests.filter (fun e => x ∈ testSupport e)
      let fails (e : E) := choices.filter (fun z => bad e (Function.update a x z))
      let forbidden := incident.biUnion fails
      have hCount : forbidden.card < choices.card := by
        apply card_biUnion_le.trans_lt
        apply LE.le.trans_lt _ hChoices
        exact sum_le_sum (fun e he => hFibre e (mem_filter.mp he).1 x (mem_filter.mp he).2 a choices)
      have hPick : ∃ z ∈ choices, z ∉ forbidden := by
        by_contra! h
        exact (not_le_of_gt hCount) (card_le_card h)
      obtain ⟨z, hz, hFree⟩ := hPick
      let next := Function.update a x z
      have hUnchanged {support : Finset X} (hs : x ∉ support) :
          ∀ y ∈ support, next y = a y := by
        intro y hy
        exact Function.update_of_ne (fun h : y = x => hs (h ▸ hy)) _ _
      have hPrior {support : Finset X} (hs : support ⊆ insert x chosen) (hx : x ∉ support) :
          support ⊆ chosen := fun y hy =>
        (mem_insert.mp (hs hy)).resolve_left (fun h : y = x => hx (h ▸ hy))
      refine ⟨next, ?_, ?_⟩
      · intro j hj hs
        by_cases h : x ∈ requestSupport j
        · exact hFinish z hz j hj h hs
        · exact (hGoodLocal j hj next a (hUnchanged h)).mpr (ha j hj (hPrior hs h))
      · intro e he hs hBad
        by_cases h : x ∈ testSupport e
        · exact hFree (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he,h⟩, mem_filter.mpr ⟨hz,hBad⟩⟩)
        · exact hAvoid e he (hPrior hs h) ((hBadLocal e he next a (hUnchanged h)).mp hBad)
  obtain ⟨a, ha, hAvoid⟩ := hPartial univ
  exact ⟨a, fun j hj => ha j hj (subset_univ _), fun e he => hAvoid e he (subset_univ _)⟩

variable {n : ℕ} [NeZero n]

/-- For a cyclic affine form, a nonzero integer slope bounds the fibre over any
target even when the modulus is composite. -/
theorem affine_update_fibre_card_le (form : AffineForm X (ZMod n)) (a : X → ZMod n)
    (x : X) (choices : Finset (ZMod n)) (target : ZMod n) {k : ℤ}
    (hk : k ≠ 0) (hCoeff : form.coeff x = k) :
    (choices.filter (fun z => form.eval (Function.update a x z) = target)).card ≤ k.natAbs := by
  classical
  let offset := form.constant + ∑ y ∈ univ.erase x, form.coeff y * a y
  have hEval (z : ZMod n) :
      form.eval (Function.update a x z) = (k : ZMod n) * z + offset := by
    unfold AffineForm.eval
    rw [← sum_erase_add _ _ (mem_univ x), Function.update_self, hCoeff, ← add_assoc, add_comm]
    dsimp only [offset]
    congr 2
    apply sum_congr rfl
    intro y hy
    rw [Function.update_of_ne (mem_erase.mp hy).1]
  apply LE.le.trans (card_le_card (s := choices.filter _) (t := univ.filter
    (fun z => (k : ZMod n) * z + offset = target)) ?_) (int_affine_fibre_card_le hk offset target)
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (hEval z).symm.trans (mem_filter.mp hz).2⟩

end Lax902677Proofs.CompactDense

end

/-! ## Menu Repair -/

section

/-! Place multivariable affine requests using a one-variable signed menu catalogue. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open Compact DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {X J : Type*} [Fintype X] [DecidableEq X] [DecidableEq J]

def intForm {X : Type*} (k : X → ℤ) (c : ZMod n) : AffineForm X (ZMod n) :=
  ⟨fun i => k i,c⟩

def intFormSupport (k : X → ℤ) : Finset X := univ.filter (fun x => k x ≠ 0)

theorem mem_intFormSupport (k : X → ℤ) (x : X) : x ∈ intFormSupport k ↔ k x ≠ 0 := by
  simp [intFormSupport]

theorem intForm_eval_local (k : X → ℤ) (c : ZMod n) (a b : X → ZMod n)
    (h : ∀ x ∈ intFormSupport k, a x = b x) : (intForm k c).eval a = (intForm k c).eval b := by
  unfold AffineForm.eval
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : k x = 0
  · simp [intForm,hx]
  · rw [h x ((mem_intFormSupport k x).mpr hx)]

theorem intForm_eval_update (k : X → ℤ) (c : ZMod n) (a : X → ZMod n) (x : X) (z : ZMod n) :
    (intForm k c).eval (Function.update a x z) =
      (k x : ZMod n)*z + (intForm k c).eval (Function.update a x 0) := by
  rw [AffineForm.eval,AffineForm.eval,← sum_erase_add _ _ (mem_univ x),← sum_erase_add _ _ (mem_univ x)]
  simp only [Function.update_self,intForm,mul_zero,add_zero]
  have hSum : (∑ i ∈ univ.erase x, (k i : ZMod n)*Function.update a x z i) =
      ∑ i ∈ univ.erase x, (k i : ZMod n)*Function.update a x 0 i := by
    exact sum_congr rfl (fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1,
      Function.update_of_ne (mem_erase.mp hi).1])
  rw [hSum]
  abel

theorem intForm_eval_sub (k l : X → ℤ) (c d : ZMod n) (a : X → ZMod n) :
    (intForm (fun x => k x-l x) (c-d)).eval a = (intForm k c).eval a - (intForm l d).eval a := by
  simp only [AffineForm.eval,intForm,Int.cast_sub,sub_mul,sum_sub_distrib]
  abel

def requestConflicts (requests : Finset J) (part : J → Fin 3)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) : Finset (J × J × ZMod n) :=
  ((requests ×ˢ requests).filter (fun ij => ij.1 ≠ ij.2)).biUnion
    (fun ij => (shifts (part ij.1) (part ij.2)).image (fun δ => (ij.1,ij.2,δ)))

theorem mem_requestConflicts (requests : Finset J) (part : J → Fin 3)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (i j : J) (δ : ZMod n) :
    (i,j,δ) ∈ requestConflicts requests part shifts ↔
      i ∈ requests ∧ j ∈ requests ∧ i ≠ j ∧ δ ∈ shifts (part i) (part j) := by
  simp only [requestConflicts,mem_biUnion,mem_filter,mem_product,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hne⟩,d,hd,hEq⟩
    rcases hEq with ⟨rfl,rfl,rfl⟩
    exact ⟨hu,hv,hne,hd⟩
  · rintro ⟨hi,hj,hne,hδ⟩
    exact ⟨(i,j),⟨⟨hi,hj⟩,hne⟩,δ,hδ,rfl,rfl,rfl⟩

theorem repair_from_signed_catalogue (available : Triple (ZMod n)) (forbidden : Finset (ZMod n))
    (requests : Finset J) (k : J → X → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hActive : ∀ j ∈ requests, (intFormSupport (k j)).Nonempty)
    (hSlope : ∀ j ∈ requests, ∀ x, |k j x| ≤ 1)
    (hFew : ∀ x, (requests.filter (fun j => k j x ≠ 0)).card ≤ 10)
    (hCompatible : ∀ i ∈ requests, ∀ j ∈ requests, i ≠ j → k i = k j →
      ∀ δ ∈ shifts (part i) (part j), c i-c j ≠ δ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n), 10*forbidden.card+2*(requestConflicts requests part shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ assignment : X → ZMod n,
      (∀ j ∈ requests, (intForm (k j) (c j)).eval assignment ∈ available (part j) ∧
        (intForm (k j) (c j)).eval assignment ∉ forbidden) ∧
      ∀ i ∈ requests, ∀ j ∈ requests, i ≠ j → ∀ δ ∈ shifts (part i) (part j),
        (intForm (k i) (c i)).eval assignment-(intForm (k j) (c j)).eval assignment ≠ δ := by
  classical
  let P := requestConflicts requests part shifts
  let I := J ⊕ (J × J × ZMod n)
  let tests : Finset I := requests.image Sum.inl ∪ P.image Sum.inr
  let req (j : J) (a : X → ZMod n) := (intForm (k j) (c j)).eval a ∈ available (part j)
  let difference (e : J × J × ZMod n) (x : X) : ℤ := k e.1 x-k e.2.1 x
  let supp : I → Finset X
    | .inl j => intFormSupport (k j)
    | .inr e => intFormSupport (difference e)
  let bad : I → (X → ZMod n) → Prop
    | .inl j => fun a => (intForm (k j) (c j)).eval a ∈ forbidden
    | .inr e => fun a => (intForm (difference e) (c e.1-c e.2.1)).eval a = e.2.2
  let budget : I → X → ℕ
    | .inl _ => fun _ => forbidden.card
    | .inr _ => fun _ => 2
  have hTests (i : I) : i ∈ tests ↔ i.elim (fun j => j ∈ requests) (fun e => e ∈ P) := by
    cases i with
    | inl j =>
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨v,hv,hEq⟩ := mem_image.mp h
          exact Sum.inl.inj hEq ▸ hv
        · obtain ⟨v,_,hEq⟩ := mem_image.mp h
          cases hEq
      · intro h
        exact mem_union_left _ (mem_image_of_mem _ h)
    | inr e =>
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨v,_,hEq⟩ := mem_image.mp h
          cases hEq
        · obtain ⟨v,hv,hEq⟩ := mem_image.mp h
          exact Sum.inr.inj hEq ▸ hv
      · intro h
        exact mem_union_right _ (mem_image_of_mem _ h)
  have hUnary (j : J) (hj : j ∈ requests) (x : X) (hx : k j x ≠ 0) : k j x = 1 ∨ k j x = -1 := by
    have := abs_le.mp (hSlope j hj x)
    omega
  have hCost (x : X) : (∑ e ∈ tests.filter (fun e => x ∈ supp e), budget e x) ≤
      10*forbidden.card+2*P.card := by
    let A := requests.filter (fun j => k j x ≠ 0)
    have hFilter : tests.filter (fun e => x ∈ supp e) ⊆ A.image (Sum.inl : J → I) ∪ P.image Sum.inr := by
      intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      have h := (hTests e).mp he
      cases e with
      | inl j => exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨h,(mem_intFormSupport _ _).mp hs⟩))
      | inr e => exact mem_union_right _ (mem_image_of_mem _ h)
    refine (sum_le_sum_of_subset hFilter).trans ?_
    have hDisj : Disjoint (A.image (Sum.inl : J → I)) (P.image (Sum.inr : (J × J × ZMod n) → I)) := by
      refine disjoint_left.mpr (fun z hz hz' => ?_)
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      obtain ⟨e,_,he⟩ := mem_image.mp hz'
      cases he
    rw [sum_union hDisj,sum_image Sum.inl_injective.injOn,sum_image Sum.inr_injective.injOn]
    change (∑ _j ∈ A, forbidden.card)+(∑ _e ∈ P, 2) ≤ _
    rw [sum_const,sum_const]
    change A.card*forbidden.card+P.card*2 ≤ 10*forbidden.card+2*P.card
    rw [mul_comm P.card]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hFew x)) _
  have hBadEmpty (e : I) (he : e ∈ tests) (hEmpty : supp e = ∅) (a : X → ZMod n) : ¬bad e a := by
    have h := (hTests e).mp he
    cases e with
    | inl j => exact ((hActive j h).ne_empty hEmpty).elim
    | inr e =>
      obtain ⟨hi,hj,hne,hδ⟩ := (mem_requestConflicts requests part shifts _ _ _).mp h
      have hk : k e.1 = k e.2.1 := by
        funext x
        by_contra hDiff
        have hMem := (mem_intFormSupport (difference e) x).mpr (sub_ne_zero.mpr hDiff)
        rw [show intFormSupport (difference e) = ∅ from hEmpty] at hMem
        exact (notMem_empty _ hMem)
      simpa [bad,difference,hk,AffineForm.eval,intForm] using hCompatible _ hi _ hj hne hk _ hδ
  have hFibre (e : I) (he : e ∈ tests) (x : X) (hx : x ∈ supp e)
      (a : X → ZMod n) (choices : Finset (ZMod n)) :
      (choices.filter (fun z => bad e (Function.update a x z))).card ≤ budget e x := by
    have h := (hTests e).mp he
    cases e with
    | inl j =>
      have hk := (mem_intFormSupport _ _).mp hx
      let c₀ := (intForm (k j) (c j)).eval (Function.update a x 0)
      have hPre := int_affine_preimage_card_le (n := n) hk c₀ forbidden
      rw [show (k j x).natAbs = 1 by rcases hUnary j h x hk with hl | hl <;> rw [hl] <;> decide,mul_one] at hPre
      refine (card_le_card (t := univ.filter (fun z => (k j x : ZMod n)*z+c₀ ∈ forbidden)) ?_).trans hPre
      intro z hz
      have hz' := ((@Finset.mem_filter _ (fun z => bad (.inl j) (Function.update a x z))
        (fun _ => Classical.propDecidable _) choices z).mp hz).2
      change (intForm (k j) (c j)).eval (Function.update a x z) ∈ forbidden at hz'
      rw [intForm_eval_update] at hz'
      exact mem_filter.mpr ⟨mem_univ _,hz'⟩
    | inr e =>
      obtain ⟨hi,hj,_,_⟩ := (mem_requestConflicts requests part shifts _ _ _).mp h
      have hs₁ := abs_le.mp (hSlope e.1 hi x)
      have hs₂ := abs_le.mp (hSlope e.2.1 hj x)
      have hd : (difference e x).natAbs ≤ 2 := by dsimp only [difference]; omega
      have hf := affine_update_fibre_card_le (intForm (difference e) (c e.1-c e.2.1))
        a x choices e.2.2 ((mem_intFormSupport _ _).mp hx) rfl
      refine (card_le_card (t := choices.filter (fun z =>
        (intForm (difference e) (c e.1-c e.2.1)).eval (Function.update a x z)=e.2.2)) ?_).trans (hf.trans hd)
      intro z hz
      have hh := (@Finset.mem_filter _ (fun z => bad (.inr e) (Function.update a x z))
        (fun _ => Classical.propDecidable _) choices z).mp hz
      exact mem_filter.mpr ⟨hh.1,hh.2⟩
  have hEnough (chosen : Finset X) (x : X) (a : X → ZMod n) (hX : x ∉ chosen)
      (hAvoid : ∀ e ∈ tests, supp e ⊆ chosen → ¬bad e a) :
      ∃ choices : Finset (ZMod n),
        (∑ e ∈ tests.filter (fun e => x ∈ supp e), budget e x) < choices.card ∧
        ∀ z ∈ choices, ∀ j ∈ requests, x ∈ intFormSupport (k j) →
          intFormSupport (k j) ⊆ insert x chosen → req j (Function.update a x z) := by
    let ready := requests.filter (fun j => k j x ≠ 0 ∧ intFormSupport (k j) ⊆ insert x chosen)
    let offset (j : J) := (intForm (k j) (c j)).eval (Function.update a x 0)
    have hCount : ready.card ≤ 10 := (card_le_card (fun j hj => mem_filter.mpr
      ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩)).trans (hFew x)
    obtain ⟨M,iso,hMenu⟩ := signed_menu_represents ready hCount (fun j => k j x) offset part
      (fun j hj => hUnary j (mem_filter.mp hj).1 x (mem_filter.mp hj).2.1)
    have hGoodMenu : signedMenuCompatible M shifts := by
      rintro ⟨i,j,δ⟩ he hEqual
      obtain ⟨hi,hj,hne,hδ⟩ := (mem_signedMenuTests M shifts i j δ).mp he
      let u := iso.symm ⟨i,hi⟩
      let v := iso.symm ⟨j,hj⟩
      have hu := hMenu u
      have hv := hMenu v
      have hui : (iso u : Fin 10) = i := congrArg Subtype.val (iso.apply_symm_apply ⟨i,hi⟩)
      have hvj : (iso v : Fin 10) = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j,hj⟩)
      rw [hui] at hu
      rw [hvj] at hv
      change signedMenuSlope M i = signedMenuSlope M j at hEqual
      have hK := hu.1.symm.trans (hEqual.trans hv.1)
      have huR := mem_filter.mp u.property
      have hvR := mem_filter.mp v.property
      have hNe : u.val ≠ v.val := fun h => hne (hui.symm.trans (congrArg (fun w : ready => (iso w : Fin 10)) (Subtype.ext h)) |>.trans hvj)
      let e : J × J × ZMod n := (u.val,v.val,δ)
      have hE : e ∈ P := (mem_requestConflicts requests part shifts _ _ _).mpr
        ⟨huR.1,hvR.1,hNe,by simpa only [signedMenuPart,hu.2.2,hv.2.2] using hδ⟩
      have hSupp : supp (.inr e) ⊆ chosen := by
        intro y hy
        have hDiff := (mem_intFormSupport (difference e) y).mp hy
        have hyx : y ≠ x := fun h => hDiff (by subst y; exact sub_eq_zero.mpr hK)
        have hy' : y ∈ insert x chosen := by
          by_cases hU : k u.val y = 0
          · exact hvR.2.2 ((mem_intFormSupport _ _).mpr (fun hV => hDiff (by simp [difference,e,hU,hV])))
          · exact huR.2.2 ((mem_intFormSupport _ _).mpr hU)
        exact (mem_insert.mp hy').resolve_left hyx
      have hTest : Sum.inr e ∈ tests := (hTests _).mpr hE
      have hSafe := hAvoid (.inr e) hTest hSupp
      intro hEq
      apply hSafe
      change (intForm (difference e) (c e.1-c e.2.1)).eval a = δ
      have hBefore := intForm_eval_local (difference e) (c e.1-c e.2.1)
        a (Function.update a x 0) (fun y hy => (Function.update_of_ne
          (fun h : y=x => hX (h ▸ hSupp hy)) _ _).symm)
      rw [hBefore,intForm_eval_sub]
      change offset u.val-offset v.val = δ
      rw [← hu.2.1,← hv.2.1]
      exact hEq
    obtain ⟨choices,hChoices,hAvailable⟩ := hSupply M hGoodMenu
    refine ⟨choices,(hCost x).trans_lt hChoices,?_⟩
    intro z hz j hj hx hs
    have hJ : j ∈ ready := mem_filter.mpr ⟨hj,(mem_intFormSupport _ _).mp hx,hs⟩
    have hj' := hMenu ⟨j,hJ⟩
    have hVal := hAvailable z hz (iso ⟨j,hJ⟩) (iso ⟨j,hJ⟩).property
    simp only [signedMenuValue,signedMenuPart,signedMenuOffset,hj'.1,hj'.2.1,hj'.2.2] at hVal
    change (intForm (k j) (c j)).eval (Function.update a x z) ∈ available (part j)
    rw [intForm_eval_update]
    exact hVal
  obtain ⟨a,hMembership,hAvoid⟩ := exists_repairing_local_requests requests tests
    (fun j => intFormSupport (k j)) supp req bad budget
    (fun j _ a b h => by dsimp only [req]; rw [intForm_eval_local _ _ _ _ h])
    (fun e _ a b h => by cases e <;> dsimp only [bad,supp] at * <;> rw [intForm_eval_local _ _ _ _ h])
    (fun j hj hs => ((hActive j hj).ne_empty hs).elim) hBadEmpty hFibre hEnough
  refine ⟨a,fun j hj => ⟨hMembership j hj,hAvoid (.inl j) ((hTests _).mpr hj)⟩,?_⟩
  intro i hi j hj hNe δ hδ
  have hE : (i,j,δ) ∈ P := (mem_requestConflicts requests part shifts _ _ _).mpr ⟨hi,hj,hNe,hδ⟩
  have hBad := hAvoid (.inr (i,j,δ)) ((hTests _).mpr hE)
  simpa only [bad,difference,intForm_eval_sub] using hBad

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Auxiliary Sets -/

section

/-! Realise a requested auxiliary charge by fixing the final label. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def auxiliaryLast {a b : ℕ} (z : G) (first : Fin a → G) (second : Fin b → G) (t : G) : G :=
  z-(∑ i, first i)-(∑ j, second j)-t

def auxiliaryPieces {a b : ℕ} (z : G) (first : Fin a → G) (second : Fin b → G) (t : G) : Triple G :=
  ![univ.image first,univ.image second,{t,auxiliaryLast z first second t}]

theorem auxiliary_piece_charge {a b : ℕ} (z : G)
    (first : Fin a → G) (second : Fin b → G) (t : G)
    (hI : Function.Injective first) (hJ : Function.Injective second)
    (hThird : t ≠ auxiliaryLast z first second t) :
    blockCharge (auxiliaryPieces z first second t) = (z,(a : ℤ)-2,(b : ℤ)-2) := by
  rw [blockCharge_eq,Fin.sum_univ_three]
  change ((∑ x ∈ univ.image first, x)+(∑ x ∈ univ.image second, x)+
    (∑ x ∈ ({t,auxiliaryLast z first second t} : Finset G), x),
    ((univ.image first).card : ℤ)-({t,auxiliaryLast z first second t} : Finset G).card,
    ((univ.image second).card : ℤ)-({t,auxiliaryLast z first second t} : Finset G).card) = _
  rw [sum_image hI.injOn, sum_image hJ.injOn, sum_pair hThird,
    card_image_of_injective _ hI,card_image_of_injective _ hJ,card_pair hThird,
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  congr 1
  unfold auxiliaryLast
  abel

theorem auxiliary_unit_coordinate_charge (z : G) (i j : ℤ) (hi : |i| ≤ 1) (hj : |j| ≤ 1)
    (first : Fin (2+i).toNat → G) (second : Fin (2+j).toNat → G) (t : G)
    (hI : Function.Injective first) (hJ : Function.Injective second)
    (hThird : t ≠ auxiliaryLast z first second t) :
    blockCharge (auxiliaryPieces z first second t) = (z,i,j) := by
  rw [auxiliary_piece_charge z first second t hI hJ hThird]
  have hi' : 0 ≤ 2+i := by have := (abs_le.mp hi).1; omega
  have hj' : 0 ≤ 2+j := by have := (abs_le.mp hj).1; omega
  rw [Int.toNat_of_nonneg hi',Int.toNat_of_nonneg hj']
  congr 2 <;> omega

end Lax902677Proofs.CompactDense

end

/-! ## Exact Place Auxiliary -/

section

/-! Build a fresh auxiliary set of any prescribed unit-coordinate charge. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open Compact DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

abbrev AuxFree (a b : ℕ) := Fin a ⊕ Fin b ⊕ Unit

abbrev AuxRequest (a b : ℕ) := AuxFree a b ⊕ Unit

def auxPart {a b : ℕ} : AuxRequest a b → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr (.inl _)) => 1
  | .inl (.inr (.inr _)) => 2
  | .inr _ => 2

def auxCoinCoeff {a b : ℕ} : AuxRequest a b → AuxFree a b → ℤ
  | .inl x, y => if x=y then 1 else 0
  | .inr _, .inr (.inr _) => -1
  | .inr _, _ => 1

def auxOffset {a b : ℕ} (z : ZMod n) : AuxRequest a b → ZMod n
  | .inl _ => 0
  | .inr _ => -z

private theorem auxCoeff_inj {a b : ℕ} : Function.Injective (@auxCoinCoeff a b) := by
  intro i j h
  rcases i with x | ⟨⟩ <;> rcases j with y | ⟨⟩
  · by_cases hxy : x=y
    · exact congrArg Sum.inl hxy
    · have he := congrFun h x
      simp [auxCoinCoeff,Ne.symm hxy] at he
  · have he := congrFun h (.inr (.inr ()))
    change (if x=.inr (.inr ()) then (1 : ℤ) else 0) = -1 at he
    split_ifs at he <;> norm_num at he
  · have he := congrFun h (.inr (.inr ()))
    change (-1 : ℤ) = (if y=.inr (.inr ()) then 1 else 0) at he
    split_ifs at he <;> norm_num at he
  · rfl

private theorem auxForm_free {a b : ℕ} (z : ZMod n) (f : AuxFree a b → ZMod n) (x : AuxFree a b) :
    (intForm (auxCoinCoeff (.inl x)) (auxOffset z (.inl x))).eval f = f x := by
  simp only [AffineForm.eval,intForm,auxCoinCoeff,auxOffset,zero_add]
  have h (y : AuxFree a b) : (↑(if x=y then (1 : ℤ) else 0) : ZMod n)*f y = if y=x then f y else 0 := by
    by_cases he : y=x
    · subst y
      simp
    · simp [he,Ne.symm he]
  simp_rw [h]
  simp

private theorem auxForm_last {a b : ℕ} (z : ZMod n) (f : AuxFree a b → ZMod n) :
    (intForm (auxCoinCoeff (.inr ())) (auxOffset (a := a) (b := b) z (.inr ()))).eval f =
      -auxiliaryLast z (fun i => f (.inl i)) (fun j => f (.inr (.inl j))) (-f (.inr (.inr ()))) := by
  simp [AffineForm.eval,intForm,auxOffset,Fintype.sum_sum_type,auxCoinCoeff,auxiliaryLast] <;> abel

theorem exists_auxiliary_charge_from_signed_catalogue (available : Triple (ZMod n))
    (forbidden : Finset (ZMod n)) (shifts : Fin 3 → Fin 3 → Finset (ZMod n))
    (hZero : ∀ i j, 0 ∈ shifts i j)
    (z : ZMod n) (u v : ℤ) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*forbidden.card+2*(requestConflicts
          (univ : Finset (AuxRequest (2+u).toNat (2+v).toNat)) auxPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ P : Triple (ZMod n), blockCharge (flipThird P) = (z,u,v) ∧
      (∀ i, P i ⊆ available i \ forbidden) ∧ tripleSize P ≤ 8 := by
  let a := (2+u).toNat
  let b := (2+v).toNat
  have hU := abs_le.mp hu
  have hV := abs_le.mp hv
  have hSize : a+b+2 ≤ 8 := by dsimp only [a,b]; omega
  have hCoeff (i : AuxRequest a b) : (intFormSupport (auxCoinCoeff i)).Nonempty := by
    cases i with
    | inl x => exact ⟨x,by simp [mem_intFormSupport,auxCoinCoeff]⟩
    | inr _ => exact ⟨.inr (.inr ()),by simp [mem_intFormSupport,auxCoinCoeff]⟩
  have hSmall (i : AuxRequest a b) (x : AuxFree a b) : |auxCoinCoeff i x| ≤ 1 := by
    rcases i with y | s
    · change |(if y=x then (1 : ℤ) else 0)| ≤ 1
      split_ifs <;> decide
    · rcases x with p | q
      · change |(1 : ℤ)| ≤ 1
        decide
      · cases q
        · change |(1 : ℤ)| ≤ 1
          decide
        · change |(-1 : ℤ)| ≤ 1
          decide
  have hFew (x : AuxFree a b) : ((univ : Finset (AuxRequest a b)).filter
      (fun i => auxCoinCoeff i x ≠ 0)).card ≤ 10 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_univ,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_unit]
    omega
  obtain ⟨f,hMem,hSeparate⟩ := repair_from_signed_catalogue available forbidden (univ : Finset (AuxRequest a b))
    auxCoinCoeff (auxOffset z) auxPart shifts (fun i _ => hCoeff i) (fun i _ x => hSmall i x) hFew
    (fun i _ j _ hne he _ _ => (hne (auxCoeff_inj he)).elim) hSupply
  let g (i : AuxRequest a b) := (intForm (auxCoinCoeff i) (auxOffset z i)).eval f
  have hg : Function.Injective g := by
    intro i j h
    by_contra he
    exact hSeparate i (mem_univ _) j (mem_univ _) he 0 (hZero _ _) (sub_eq_zero.mpr h)
  let first (i : Fin a) := f (.inl i)
  let second (j : Fin b) := f (.inr (.inl j))
  let t := -f (.inr (.inr ()))
  let raw := auxiliaryPieces z first second t
  have hFirst : Function.Injective first := by
    intro i j h
    have hEq : g (.inl (.inl i)) = g (.inl (.inl j)) := by simpa only [g,auxForm_free] using h
    exact Sum.inl.inj (Sum.inl.inj (hg hEq))
  have hSecond : Function.Injective second := by
    intro i j h
    have hEq : g (.inl (.inr (.inl i))) = g (.inl (.inr (.inl j))) := by simpa only [g,auxForm_free] using h
    exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (hg hEq)))
  have hThird : t ≠ auxiliaryLast z first second t := by
    intro h
    have hEq : g (.inr ()) = g (.inl (.inr (.inr ()))) := by
      simp only [g,auxForm_free,auxForm_last]
      rw [show auxiliaryLast z (fun i => f (.inl i)) (fun j => f (.inr (.inl j))) (-f (.inr (.inr ()))) = t from h.symm]
      simp [t]
    cases hg hEq
  have hCharge : blockCharge raw = (z,u,v) :=
    auxiliary_unit_coordinate_charge z u v hu hv _ _ _ hFirst hSecond hThird
  let P : Triple (ZMod n) := ![univ.image first,univ.image second,{f (.inr (.inr ())),g (.inr ())}]
  have hFlip : flipThird P = raw := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change negateSet ({f (.inr (.inr ())),g (.inr ())} : Finset (ZMod n)) = {t,auxiliaryLast z first second t}
      ext x
      simp [mem_negateSet,t,g,auxForm_last,first,second,neg_eq_iff_eq_neg]
  refine ⟨P,by rw [hFlip]; exact hCharge,fun i x hx => ?_,?_⟩
  · fin_cases i
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      change first j ∈ available 0 \ forbidden
      exact mem_sdiff.mpr (by simpa only [auxForm_free,auxPart,first] using hMem (.inl (.inl j)) (mem_univ _))
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      change second j ∈ available 1 \ forbidden
      exact mem_sdiff.mpr (by simpa only [auxForm_free,auxPart,second] using hMem (.inl (.inr (.inl j))) (mem_univ _))
    · rcases mem_insert.mp hx with rfl | hx
      · change f (.inr (.inr ())) ∈ available 2 \ forbidden
        exact mem_sdiff.mpr (by simpa only [auxForm_free,auxPart] using hMem (.inl (.inr (.inr ()))) (mem_univ _))
      · obtain rfl := mem_singleton.mp hx
        exact mem_sdiff.mpr (hMem (.inr ()) (mem_univ _))
  · rw [tripleSize,Fin.sum_univ_three]
    change (univ.image first).card+(univ.image second).card+
      ({f (.inr (.inr ())),g (.inr ())} : Finset (ZMod n)).card ≤ _
    rw [card_image_of_injective _ hFirst,card_image_of_injective _ hSecond,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.add_le_add_left ((card_insert_le _ _).trans (by simp)) _).trans hSize

end

end Lax902677Proofs.CompactDense

end
