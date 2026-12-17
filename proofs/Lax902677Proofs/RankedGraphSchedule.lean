import Lax902677Proofs.Main
import Lax902677Proofs.TreeCounts
import Mathlib.Data.Int.Interval

/-! ## Ranked Affine -/

section

/-! Finite affine forbidden-value counting for one stage of the ranked
labelling construction. -/

namespace Lax902677Proofs.RankedAffine

@[ext] structure Affine where
  slope : ℤ
  offset : ℤ
  deriving DecidableEq

def Affine.eval (f : Affine) (a : ℤ) : ℤ := f.slope * a + f.offset

def Affine.nonzero (f : Affine) : Prop := f.slope ≠ 0 ∨ f.offset ≠ 0

def Affine.diff (f g : Affine) : Affine := ⟨f.slope - g.slope, f.offset - g.offset⟩

def Affine.avoid (f : Affine) (b : ℤ) : Affine := ⟨f.slope, f.offset - b⟩

def Affine.childAndColour (child colour : Affine) (j : ℤ) : Affine :=
  ⟨child.slope + j * colour.slope, child.offset + j * colour.offset⟩

@[simp] theorem Affine.eval_diff (f g : Affine) (a : ℤ) :
    (f.diff g).eval a = f.eval a - g.eval a := by
  simp only [Affine.diff, Affine.eval]
  ring

@[simp] theorem Affine.eval_avoid (f : Affine) (b a : ℤ) :
    (f.avoid b).eval a = f.eval a - b := by
  simp only [Affine.avoid, Affine.eval]
  ring

@[simp] theorem Affine.eval_childAndColour (child colour : Affine) (j a : ℤ) :
    (child.childAndColour colour j).eval a = child.eval a + j * colour.eval a := by
  simp only [Affine.childAndColour, Affine.eval]
  ring

theorem Affine.diff_nonzero {f g : Affine} (h : f ≠ g) : (f.diff g).nonzero := by
  change f.slope - g.slope ≠ 0 ∨ f.offset - g.offset ≠ 0
  by_contra! hn
  apply h
  exact Affine.ext (sub_eq_zero.mp hn.1) (sub_eq_zero.mp hn.2)

theorem Affine.avoid_nonzero {f : Affine} (h : f.slope ≠ 0) (b : ℤ) :
    (f.avoid b).nonzero :=
  Or.inl h

/-- For a new edge, the slope of its child is either zero or the edge
slope itself, so each of the two extra tests excludes at most one value. -/
theorem Affine.childAndColour_nonzero {child colour : Affine}
    (hc : colour.slope = 1 ∨ colour.slope = -1)
    (hChild : child.slope = 0 ∨ child.slope = colour.slope)
    {j : ℤ} (hj : 0 < j) : (child.childAndColour colour j).nonzero := by
  left
  change child.slope + j * colour.slope ≠ 0
  rcases hChild with h | h <;> rcases hc with he | he <;> rw [h, he] <;> omega

private theorem Affine.zero_at_most_once {f : Affine} (hn : f.nonzero) {a b : ℤ}
    (ha : f.eval a = 0) (hb : f.eval b = 0) : a = b := by
  have hs : f.slope ≠ 0 := by
    intro h
    have hc : f.offset = 0 := by simpa [Affine.eval, h] using ha
    exact hn.elim (fun hs => hs h) (fun hc' => hc' hc)
  have he : f.slope * (a - b) = 0 := by
    rw [mul_sub]
    unfold Affine.eval at ha hb
    omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hs)

/-- In an interval with one more integer than tests, a value avoids every
test that is a nonzero affine function. -/
theorem exists_integer_avoiding_affine (A : ℤ) (tests : Finset Affine)
    (hNonzero : ∀ f ∈ tests, f.nonzero) :
    ∃ a ∈ Set.Icc A (A + (tests.card : ℤ)), ∀ f ∈ tests, f.eval a ≠ 0 := by
  classical
  let interval := Finset.Icc A (A + (tests.card : ℤ))
  have hInt : interval.card = tests.card + 1 := by
    change (Finset.Icc A (A + (tests.card : ℤ))).card = _
    rw [Int.card_Icc]
    omega
  by_contra hNone
  have hHit (a : interval) : ∃ f ∈ tests, f.eval a.val = 0 := by
    by_contra hAvoid
    apply hNone
    exact ⟨a.val, Finset.mem_Icc.mp a.property, fun f hf he => hAvoid ⟨f, hf, he⟩⟩
  choose pick hpick hZero using hHit
  let assign (a : interval) : tests := ⟨pick a, hpick a⟩
  have hInj : Function.Injective assign := by
    intro a b h
    have he : pick a = pick b := congrArg Subtype.val h
    exact Subtype.ext (Affine.zero_at_most_once (hNonzero _ (hpick a)) (hZero a) (he.symm ▸ hZero b))
  have hCard := Fintype.card_le_of_injective assign hInj
  simp only [Fintype.card_coe] at hCard
  omega

/-- Assign a common magnitude to a batch. New affine expressions are
pairwise distinct at the chosen magnitude, avoid all blocked values and
satisfy the additional nonzero affine tests. -/
theorem exists_batch_magnitude (A : ℤ) (new : Finset Affine) (blocked : Finset ℤ) (extra : Finset Affine)
    (hSlope : ∀ f ∈ new, f.slope ≠ 0) (hExtra : ∀ f ∈ extra, f.nonzero) :
    ∃ a ∈ Set.Icc A (A + (new.card * new.card + new.card * blocked.card + extra.card : ℕ)),
      (∀ f ∈ new, ∀ g ∈ new, f.eval a = g.eval a → f = g) ∧
      (∀ f ∈ new, f.eval a ∉ blocked) ∧
      (∀ f ∈ extra, f.eval a ≠ 0) := by
  classical
  let within := (new ×ˢ new).filter (fun p => p.1 ≠ p.2)
  let against := new ×ˢ blocked
  let diff (p : Affine × Affine) := p.1.diff p.2
  let avoid (p : Affine × ℤ) := p.1.avoid p.2
  let tests := within.image diff ∪ against.image avoid ∪ extra
  have hNonzero (f : Affine) (hf : f ∈ tests) : f.nonzero := by
    rcases Finset.mem_union.mp hf with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact Affine.diff_nonzero (Finset.mem_filter.mp hp).2
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        exact Affine.avoid_nonzero (hSlope _ (Finset.mem_product.mp hp).1) _
    · exact hExtra f h
  have hTestCount : tests.card ≤ new.card * new.card + new.card * blocked.card + extra.card := by
    have hWithin : (within.image diff).card ≤ new.card * new.card := by
      apply Finset.card_image_le.trans
      simpa only [Finset.card_product] using
        Finset.card_le_card (show within ⊆ new ×ˢ new from Finset.filter_subset _ _)
    have hAgainst : (against.image avoid).card ≤ new.card * blocked.card := by
      simpa only [against, Finset.card_product] using (Finset.card_image_le (s := against) (f := avoid))
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add hWithin hAgainst)) _)
  obtain ⟨a, ha, hAvoid⟩ := exists_integer_avoiding_affine A tests hNonzero
  have hTestCountZ : (tests.card : ℤ) ≤ (new.card * new.card + new.card * blocked.card + extra.card : ℕ) := by
    exact_mod_cast hTestCount
  refine ⟨a, ⟨ha.1, ha.2.trans (by omega)⟩, ?_, ?_, ?_⟩
  · intro f hf g hg he
    by_contra hne
    have hin : f.diff g ∈ tests := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨(f, g), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg⟩, hne⟩, rfl⟩))))
    exact hAvoid _ hin ((f.eval_diff g a).trans (sub_eq_zero.mpr he))
  · intro f hf hab
    have hin : f.avoid (f.eval a) ∈ tests := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨(f, f.eval a), Finset.mem_product.mpr ⟨hf, hab⟩, rfl⟩))))
    exact hAvoid _ hin ((f.eval_avoid (f.eval a) a).trans (sub_self _))
  · exact fun f hf => hAvoid f (Finset.mem_union.mpr (Or.inr hf))

/-- If the batch and extra tests have constant size and the blocked set
grows linearly in the positive rank, the magnitude needs only a linear
interval in that rank. -/
theorem exists_batch_magnitude_of_rank (A : ℤ) (new : Finset Affine) (blocked : Finset ℤ)
    (extra : Finset Affine) {i N B D F : ℕ} (hi : 0 < i)
    (hN : new.card ≤ N) (hBlocked : blocked.card ≤ B * i + D) (hF : extra.card ≤ F)
    (hSlope : ∀ f ∈ new, f.slope ≠ 0) (hExtra : ∀ f ∈ extra, f.nonzero) :
    ∃ a ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * i : ℕ)),
      (∀ f ∈ new, ∀ g ∈ new, f.eval a = g.eval a → f = g) ∧
      (∀ f ∈ new, f.eval a ∉ blocked) ∧
      (∀ f ∈ extra, f.eval a ≠ 0) := by
  obtain ⟨a, ha, hInj, hAvoid, hTests⟩ := exists_batch_magnitude A new blocked extra hSlope hExtra
  have hMulOne (x : ℕ) : x ≤ x * i := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x hi
  have hBlocked' : blocked.card ≤ (B + D) * i := by
    rw [Nat.add_mul]
    exact hBlocked.trans (Nat.add_le_add_left (hMulOne D) _)
  have hBudget :
      new.card * new.card + new.card * blocked.card + extra.card ≤ (N * N + N * (B + D) + F) * i := by
    calc
      _ ≤ (N * N) * i + N * ((B + D) * i) + F * i :=
        Nat.add_le_add
          (Nat.add_le_add ((Nat.mul_le_mul hN hN).trans (hMulOne _)) (Nat.mul_le_mul hN hBlocked'))
          (hF.trans (hMulOne _))
      _ = _ := by ring
  have hBudgetZ : ((new.card * new.card + new.card * blocked.card + extra.card : ℕ) : ℤ) ≤
      ((N * N + N * (B + D) + F) * i : ℕ) := by exact_mod_cast hBudget
  exact ⟨a, ⟨ha.1, ha.2.trans (by omega)⟩, hInj, hAvoid, hTests⟩

end Lax902677Proofs.RankedAffine

end

/-! ## Ranked Batch -/

section

/-! One group in a ranked labelling. Every new edge joins this group to an
earlier vertex, with either endpoint allowed to be the child. -/

namespace Lax902677Proofs.RankedAffine

variable {V E : Type*}

/-- The labels in one group have different signs. Fresh edge sums with the
same sign are distinguished by their old neighbour labels. -/
theorem exists_group_magnitude (A : ℤ) (newVertices : Finset V) (newEdges : Finset E) (blocked : Finset ℤ)
    (freshEnd oldEnd : E → V) (isFreshChild : E → Bool) (sign old : V → ℤ)
    (hFresh : ∀ e ∈ newEdges, freshEnd e ∈ newVertices)
    (hSign : ∀ v ∈ newVertices, sign v = 1 ∨ sign v = -1)
    (hSignInj : Set.InjOn sign (newVertices : Set V))
    (hOldNonzero : ∀ e ∈ newEdges, old (oldEnd e) ≠ 0)
    (hEndsInj : ∀ e ∈ newEdges, ∀ f ∈ newEdges,
      freshEnd e = freshEnd f → old (oldEnd e) = old (oldEnd f) → e = f)
    {i N B D F : ℕ} (hi : 0 < i)
    (hN : newVertices.card + newEdges.card ≤ N) (hBlocked : blocked.card ≤ B * i + D)
    (hF : 2 * newEdges.card ≤ F) :
    ∃ a ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * i : ℕ)),
      let row (v : V) := sign v * a
      let colour (e : E) := row (freshEnd e) + old (oldEnd e)
      let child (e : E) := if isFreshChild e then row (freshEnd e) else old (oldEnd e)
      Set.InjOn row (newVertices : Set V) ∧ Set.InjOn colour (newEdges : Set E) ∧
      (∀ v ∈ newVertices, ∀ e ∈ newEdges, row v ≠ colour e) ∧
      (∀ v ∈ newVertices, row v ∉ blocked) ∧
      (∀ e ∈ newEdges, colour e ∉ blocked ∧ child e + colour e ≠ 0 ∧ child e + 2 * colour e ≠ 0) := by
  classical
  let rowFn (v : V) : Affine := ⟨sign v, 0⟩
  let colourFn (e : E) : Affine := ⟨sign (freshEnd e), old (oldEnd e)⟩
  let childFn (e : E) : Affine := if isFreshChild e then rowFn (freshEnd e) else ⟨0, old (oldEnd e)⟩
  let test (p : E × ℤ) := (childFn p.1).childAndColour (colourFn p.1) p.2
  let new := newVertices.image rowFn ∪ newEdges.image colourFn
  let extra := (newEdges ×ˢ ({1, 2} : Finset ℤ)).image test
  have hNewCard : new.card ≤ N := by
    refine (Finset.card_union_le _ _).trans ?_
    exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans hN
  have hExtraCard : extra.card ≤ F := by
    have hc : ({1, 2} : Finset ℤ).card = 2 := by decide
    have he : ((newEdges ×ˢ ({1, 2} : Finset ℤ)).image test).card ≤
        (newEdges ×ˢ ({1, 2} : Finset ℤ)).card := Finset.card_image_le
    rw [Finset.card_product, hc, mul_comm] at he
    exact he.trans hF
  have hRow (v : V) (hv : v ∈ newVertices) : rowFn v ∈ new :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hv))
  have hCol (e : E) (he : e ∈ newEdges) : colourFn e ∈ new :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ he))
  have hTest (e : E) (he : e ∈ newEdges) (j : ℤ) (hj : j ∈ ({1, 2} : Finset ℤ)) :
      test (e, j) ∈ extra := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he, hj⟩)
  have hNonzero (f : Affine) (hf : f ∈ new) : f.slope ≠ 0 := by
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hf
      change sign v ≠ 0
      rcases hSign v hv with h | h <;> omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
      change sign (freshEnd e) ≠ 0
      rcases hSign _ (hFresh e he) with h | h <;> omega
  have hExtra (f : Affine) (hf : f ∈ extra) : f.nonzero := by
    obtain ⟨⟨e, j⟩, he, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨he, hj⟩ := Finset.mem_product.mp he
    have hjPos : 0 < j := by
      rcases (show j = 1 ∨ j = 2 by simpa using hj) with rfl | rfl <;> decide
    apply Affine.childAndColour_nonzero (hSign _ (hFresh _ he)) ?_ hjPos
    cases hc : isFreshChild e <;> simp [childFn, rowFn, colourFn, hc]
  obtain ⟨a, ha, hInjective, hAvoid, hAvoidExtra⟩ := exists_batch_magnitude_of_rank A new blocked extra
    hi hNewCard hBlocked hExtraCard hNonzero hExtra
  have hEvalRow (v : V) : (rowFn v).eval a = sign v * a := by simp [rowFn, Affine.eval]
  have hEvalColour (e : E) : (colourFn e).eval a = sign (freshEnd e) * a + old (oldEnd e) := rfl
  have hEvalChild (e : E) : (childFn e).eval a =
      if isFreshChild e then sign (freshEnd e) * a else old (oldEnd e) := by
    cases h : isFreshChild e <;> simp [childFn, rowFn, Affine.eval, h]
  refine ⟨a, ha, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw he
    apply hSignInj hv hw
    have hEq := hInjective _ (hRow v hv) _ (hRow w hw) (by simpa only [hEvalRow] using he)
    exact congrArg Affine.slope hEq
  · intro e he f hf h
    have hEq := hInjective _ (hCol e he) _ (hCol f hf) (by simpa only [hEvalColour] using h)
    apply hEndsInj e he f hf (hSignInj (hFresh e he) (hFresh f hf) (congrArg Affine.slope hEq))
    exact congrArg Affine.offset hEq
  · intro v hv e he h
    have hEq := hInjective _ (hRow v hv) _ (hCol e he) (by
      simpa only [hEvalRow, hEvalColour] using h)
    exact hOldNonzero e he (congrArg Affine.offset hEq).symm
  · intro v hv
    simpa only [hEvalRow] using hAvoid _ (hRow v hv)
  · intro e he
    have hKeep := hAvoid _ (hCol e he)
    have hTest' (j : ℤ) (hj : j ∈ ({1, 2} : Finset ℤ)) :
        (if isFreshChild e then sign (freshEnd e) * a else old (oldEnd e)) +
          j * (sign (freshEnd e) * a + old (oldEnd e)) ≠ 0 := by
      have h := hAvoidExtra _ (hTest e he j hj)
      simpa only [test, Affine.eval_childAndColour, hEvalChild, hEvalColour] using h
    exact ⟨by simpa only [hEvalColour] using hKeep,
      by simpa only [one_mul] using hTest' 1 (by simp),
      hTest' 2 (by simp)⟩

end Lax902677Proofs.RankedAffine

end

/-! ## Ranked Graph Step -/

section

/-! Extend a partial ranked labelling by a singleton or nonadjacent pair
in the original forest. -/

namespace Lax902677Proofs.RankedAffine

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

noncomputable def rankedEdges (G : SimpleGraph V) [Fintype G.edgeSet] (g : V)
    (used : Finset V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => e.val.out.1 ∈ used ∧ e.val.out.2 ∈ used ∧
    e.val.out.1 ≠ g ∧ e.val.out.2 ≠ g)

@[simp] theorem mem_rankedEdges {g : V} {used : Finset V} {e : G.edgeSet} :
    e ∈ rankedEdges G g used ↔ e.val.out.1 ∈ used ∧ e.val.out.2 ∈ used ∧
      e.val.out.1 ≠ g ∧ e.val.out.2 ≠ g := by
  classical
  simp [rankedEdges]

def keys (vertices : Finset V) (edges : Finset G.edgeSet) : Finset (V ⊕ G.edgeSet) :=
  vertices.disjSum edges

def keyValue (label : V → ℤ) : V ⊕ G.edgeSet → ℤ :=
  Sum.elim label (fun e => edgeSum label e.val)

structure RankedPartial (g : V) (child : G.edgeSet → V) (prescribed used : Finset V)
    (forbidden : Finset ℤ) where
  label : V → ℤ
  zero : label g = 0
  distinct : Set.InjOn (keyValue label) (keys used (rankedEdges G g used) : Set (V ⊕ G.edgeSet))
  avoids : ∀ a ∈ keys used (rankedEdges G g used),
    a ∉ keys prescribed (rankedEdges G g prescribed) → keyValue label a ∉ forbidden
  edge_tests : ∀ e ∈ rankedEdges G g used, e ∉ rankedEdges G g prescribed →
    label (child e) + edgeSum label e.val ≠ 0 ∧
      label (child e) + 2 * edgeSum label e.val ≠ 0

/-- The initial forest imposes only distinct labels and colours on the
prescribed vertices. Extra tests are checked as new edges are exposed. -/
def RankedPartial.prescribe (g : V) (child : G.edgeSet → V) (prescribed : Finset V)
    (forbidden : Finset ℤ) (label : V → ℤ) (hZero : label g = 0)
    (hDistinct : Set.InjOn (keyValue label) (keys prescribed (rankedEdges G g prescribed) : Set (V ⊕ G.edgeSet))) :
    RankedPartial g child prescribed prescribed forbidden :=
  ⟨label, hZero, hDistinct, fun _ h hn => (hn h).elim, fun _ h hn => (hn h).elim⟩

omit [DecidableEq V] [Fintype G.edgeSet] in
theorem mem_key_left {vertices : Finset V} {edges : Finset G.edgeSet} {v : V} :
    Sum.inl v ∈ keys vertices edges ↔ v ∈ vertices := by simp [keys]

omit [DecidableEq V] [Fintype G.edgeSet] in
theorem mem_key_right {vertices : Finset V} {edges : Finset G.edgeSet} {e : G.edgeSet} :
    Sum.inr e ∈ keys vertices edges ↔ e ∈ edges := by simp [keys]

omit [DecidableEq V] [Fintype G.edgeSet] in
theorem pair_eq_out (e : G.edgeSet) :
    s(e.val.out.1, e.val.out.2) = e.val := pair_of_out _

/-- Add one independent group in the graph. All edges and prohibited
expressions exposed by the addition stay distinct and avoid the old values. -/
theorem RankedPartial.add_group {g : V} {child : G.edgeSet → V} {used prescribed : Finset V}
    {forbidden : Finset ℤ} (current : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hChild : ∀ e, child e ∈ e.val)
    (new : Finset V) (hDisj : Disjoint used new)
    (hIndep : ∀ v ∈ new, ∀ w ∈ new, ¬G.Adj v w)
    (sign : V → ℤ) (hSign : ∀ v ∈ new, sign v = 1 ∨ sign v = -1)
    (hSignInj : Set.InjOn sign (new : Set V))
    (A : ℤ) {i N B D F : ℕ} (hi : 0 < i)
    (hN : new.card + (rankedEdges G g (used ∪ new) \ rankedEdges G g used).card ≤ N)
    (hBlocked : used.card + (rankedEdges G g used).card + forbidden.card ≤ B * i + D)
    (hF : 2 * (rankedEdges G g (used ∪ new) \ rankedEdges G g used).card ≤ F) :
    ∃ (a : ℤ) (next : RankedPartial g child prescribed (used ∪ new) forbidden),
      a ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * i : ℕ)) ∧
      (∀ v ∈ used, next.label v = current.label v) ∧ (∀ v ∈ new, next.label v = sign v * a) := by
  classical
  let oldEdges := rankedEdges G g used
  let afterEdges := rankedEdges G g (used ∪ new)
  let newEdges := afterEdges \ oldEdges
  let priorKeys := keys used oldEdges
  let addedKeys := keys new newEdges
  let blocked := priorKeys.image (keyValue current.label) ∪ forbidden
  let first (e : G.edgeSet) := e.val.out.1
  let second (e : G.edgeSet) := e.val.out.2
  let freshEnd (e : G.edgeSet) := if first e ∈ new then first e else second e
  let oldEnd (e : G.edgeSet) := if first e ∈ new then second e else first e
  have hEndpoints (e : G.edgeSet) (he : e ∈ newEdges) :
      freshEnd e ∈ new ∧ oldEnd e ∈ used ∧ oldEnd e ≠ g ∧
        s(freshEnd e, oldEnd e) = e.val := by
    obtain ⟨hAfter, hOld⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h₁, h₂, hg₁, hg₂⟩ := mem_rankedEdges.mp hAfter
    change first e ∈ used ∪ new at h₁
    change second e ∈ used ∪ new at h₂
    by_cases hFirst : first e ∈ new
    · have hSecond : second e ∉ new := by
        intro h
        apply hIndep _ hFirst _ h
        change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet
        rw [pair_eq_out]
        exact e.property
      have hSecond' := (Finset.mem_union.mp h₂).resolve_right hSecond
      simpa only [freshEnd, oldEnd, if_pos hFirst] using ⟨hFirst, hSecond', hg₂, pair_eq_out e⟩
    · have hFirst' := (Finset.mem_union.mp h₁).resolve_right hFirst
      have hSecond : second e ∈ new := by
        refine (Finset.mem_union.mp h₂).resolve_left ?_
        intro h
        exact hOld (mem_rankedEdges.mpr ⟨hFirst', h, hg₁, hg₂⟩)
      simpa only [freshEnd, oldEnd, if_neg hFirst] using
        ⟨hSecond, hFirst', hg₁, (Sym2.eq_swap : s(second e, first e) = s(first e, second e)).trans (pair_eq_out e)⟩
  have hOldInjective : Set.InjOn current.label (used : Set V) := by
    intro u hu v hv h
    exact Sum.inl.inj (current.distinct (mem_key_left.mpr hu) (mem_key_left.mpr hv) h)
  have hOldNonzero (e : G.edgeSet) (he : e ∈ newEdges) :
      current.label (oldEnd e) ≠ 0 := by
    intro hz
    exact (hEndpoints e he).2.2.1
      (hOldInjective (hEndpoints e he).2.1 hg (hz.trans current.zero.symm))
  have hEndsInj (e : G.edgeSet) (he : e ∈ newEdges) (f : G.edgeSet) (hf : f ∈ newEdges)
      (hfresh : freshEnd e = freshEnd f) (hold : current.label (oldEnd e) = current.label (oldEnd f)) :
      e = f := by
    have hOld := hOldInjective (hEndpoints e he).2.1 (hEndpoints f hf).2.1 hold
    apply Subtype.ext
    rw [← (hEndpoints e he).2.2.2, ← (hEndpoints f hf).2.2.2, hfresh, hOld]
  have hBlocked' : blocked.card ≤ B * i + D := by
    have hImg : (priorKeys.image (keyValue current.label)).card ≤ used.card + oldEdges.card := by
      simpa only [priorKeys, keys, Finset.card_disjSum] using
        (Finset.card_image_le (f := keyValue current.label) (s := priorKeys))
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_right hImg _).trans hBlocked)
  let isFreshChild (e : G.edgeSet) := decide (child e = freshEnd e)
  obtain ⟨a, ha, hRows, hColours, hCross, hAvoidRow, hAvoidColour⟩ :=
    exists_group_magnitude A new newEdges blocked freshEnd oldEnd isFreshChild sign current.label
      (fun e he => (hEndpoints e he).1) hSign hSignInj hOldNonzero hEndsInj hi hN hBlocked' hF
  let lab (v : V) := if v ∈ new then sign v * a else current.label v
  have hKeep (v : V) (hv : v ∈ used) : lab v = current.label v :=
    if_neg (fun hn => Finset.disjoint_left.mp hDisj hv hn)
  have hAdd (v : V) (hv : v ∈ new) : lab v = sign v * a := if_pos hv
  have hOldColour (e : G.edgeSet) (he : e ∈ oldEdges) : edgeSum lab e.val = edgeSum current.label e.val := by
    obtain ⟨h₁, h₂, _, _⟩ := mem_rankedEdges.mp he
    rw [← pair_eq_out e, edgeSum_mk, edgeSum_mk, hKeep _ h₁, hKeep _ h₂]
  have hNewColour (e : G.edgeSet) (he : e ∈ newEdges) :
      edgeSum lab e.val = sign (freshEnd e) * a + current.label (oldEnd e) := by
    obtain ⟨hf, ho, _, heq⟩ := hEndpoints e he
    rw [← heq, edgeSum_mk, hAdd _ hf, hKeep _ ho]
  have hOldValue (k : V ⊕ G.edgeSet) (hk : k ∈ priorKeys) :
      keyValue lab k = keyValue current.label k := by
    rcases k with v | e
    · exact hKeep _ (mem_key_left.mp hk)
    · exact hOldColour _ (mem_key_right.mp hk)
  have hNewInj : Set.InjOn (keyValue lab) (addedKeys : Set (V ⊕ G.edgeSet)) := by
    rintro (v | e) hv (w | f) hw h
    · exact congrArg Sum.inl (hRows (mem_key_left.mp hv) (mem_key_left.mp hw) (by
        simpa only [keyValue, Sum.elim_inl, hAdd _ (mem_key_left.mp hv), hAdd _ (mem_key_left.mp hw)] using h))
    · exact (hCross _ (mem_key_left.mp hv) _ (mem_key_right.mp hw) (by
        simpa only [keyValue, Sum.elim_inl, Sum.elim_inr, hAdd _ (mem_key_left.mp hv),
          hNewColour _ (mem_key_right.mp hw)] using h)).elim
    · exact (hCross _ (mem_key_left.mp hw) _ (mem_key_right.mp hv) (by
        simpa only [keyValue, Sum.elim_inl, Sum.elim_inr, hAdd _ (mem_key_left.mp hw),
          hNewColour _ (mem_key_right.mp hv)] using h.symm)).elim
    · exact congrArg Sum.inr (hColours (mem_key_right.mp hv) (mem_key_right.mp hw) (by
        simpa only [keyValue, Sum.elim_inr, hNewColour _ (mem_key_right.mp hv),
          hNewColour _ (mem_key_right.mp hw)] using h))
  have hNewAvoid (k : V ⊕ G.edgeSet) (hk : k ∈ addedKeys) : keyValue lab k ∉ blocked := by
    rcases k with v | e
    · change lab v ∉ blocked
      rw [hAdd _ (mem_key_left.mp hk)]
      exact hAvoidRow _ (mem_key_left.mp hk)
    · change edgeSum lab e.val ∉ blocked
      rw [hNewColour _ (mem_key_right.mp hk)]
      exact (hAvoidColour _ (mem_key_right.mp hk)).1
  have hSplit (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ new) afterEdges) :
      k ∈ priorKeys ∨ k ∈ addedKeys := by
    rcases k with v | e
    · exact (Finset.mem_union.mp (mem_key_left.mp hk)).imp mem_key_left.mpr mem_key_left.mpr
    · by_cases he : e ∈ oldEdges
      · exact Or.inl (mem_key_right.mpr he)
      · exact Or.inr (mem_key_right.mpr (Finset.mem_sdiff.mpr ⟨mem_key_right.mp hk, he⟩))
  have hPriorBlocked (k : V ⊕ G.edgeSet) (hk : k ∈ priorKeys) : keyValue lab k ∈ blocked := by
    rw [hOldValue k hk]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hk))
  have hChildNew (e : G.edgeSet) (he : e ∈ newEdges) : lab (child e) =
      if isFreshChild e then sign (freshEnd e) * a else current.label (oldEnd e) := by
    have hc : child e = freshEnd e ∨ child e = oldEnd e := by
      exact Sym2.mem_iff.mp ((hEndpoints e he).2.2.2.symm ▸ hChild e)
    by_cases h : child e = freshEnd e
    · rw [show isFreshChild e = true by simp [isFreshChild, h], h]
      exact hAdd _ (hEndpoints e he).1
    · rw [show isFreshChild e = false by simp [isFreshChild, h], hc.resolve_left h]
      exact hKeep _ (hEndpoints e he).2.1
  have hChildOld (e : G.edgeSet) (he : e ∈ oldEdges) : lab (child e) = current.label (child e) := by
    obtain ⟨h₁, h₂, _, _⟩ := mem_rankedEdges.mp he
    have hc : child e = first e ∨ child e = second e :=
      Sym2.mem_iff.mp ((pair_eq_out e).symm ▸ hChild e)
    exact hKeep _ (hc.elim (fun h => h.symm ▸ h₁) (fun h => h.symm ▸ h₂))
  refine ⟨a, ⟨lab, (hKeep _ hg).trans current.zero, ?_, ?_, ?_⟩, ha, hKeep, hAdd⟩
  · intro k hk l hl h
    rcases hSplit k hk with ho | hn <;> rcases hSplit l hl with ho' | hn'
    · exact current.distinct ho ho' (by simpa only [hOldValue _ ho, hOldValue _ ho'] using h)
    · exact (hNewAvoid l hn' (h ▸ hPriorBlocked k ho)).elim
    · exact (hNewAvoid k hn (h.symm ▸ hPriorBlocked l ho')).elim
    · exact hNewInj hn hn' h
  · intro k hk hp
    rcases hSplit k hk with ho | hn
    · rw [hOldValue k ho]
      exact current.avoids k ho hp
    · exact fun hf => hNewAvoid k hn (Finset.mem_union.mpr (Or.inr hf))
  · intro e he hNotPrescribed
    by_cases ho : e ∈ oldEdges
    · rw [hChildOld _ ho, hOldColour _ ho]
      exact current.edge_tests _ ho hNotPrescribed
    · have hn : e ∈ newEdges := Finset.mem_sdiff.mpr ⟨he, ho⟩
      rw [hChildNew _ hn, hNewColour _ hn]
      exact (hAvoidColour _ hn).2

end Lax902677Proofs.RankedAffine

end

/-! ## Ranked Graph Schedule -/

section

/-! Compose the graph extension over an ordered list of groups. -/

namespace Lax902677Proofs.RankedAffine

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

def stageVertices (prescribed : Finset V) (group : ℕ → Finset V) : ℕ → Finset V
  | 0 => prescribed
  | k + 1 => stageVertices prescribed group k ∪ group k

omit [Fintype G.edgeSet] in
theorem prescribed_subset_stageVertices (prescribed : Finset V) (group : ℕ → Finset V) (k : ℕ) :
    prescribed ⊆ stageVertices prescribed group k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans Finset.subset_union_left

omit [Fintype G.edgeSet] in
theorem group_subset_stageVertices (prescribed : Finset V) (group : ℕ → Finset V)
    {j k : ℕ} (hj : j < k) : group j ⊆ stageVertices prescribed group k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · subst j
      exact Finset.subset_union_right
    · exact (ih (by omega)).trans Finset.subset_union_left

/-- Label all scheduled groups with the same rank-dependent coefficient.
The counts are the number of newly visible rows and colours, old or
forbidden values, and oriented extra tests at each stage. -/
theorem exists_ranked_labelling_of_schedule {g : V} {child : G.edgeSet → V} {prescribed : Finset V}
    {forbidden : Finset ℤ} (initial : RankedPartial g child prescribed prescribed forbidden)
    (hg : g ∈ prescribed) (hChild : ∀ e, child e ∈ e.val)
    (group : ℕ → Finset V) (rank : ℕ → ℕ) (sign : V → ℤ) (k : ℕ) (A : ℤ) (N B D F : ℕ)
    (hRank : ∀ j < k, 0 < rank j)
    (hDisj : ∀ j < k, Disjoint (stageVertices prescribed group j) (group j))
    (hIndep : ∀ j < k, ∀ v ∈ group j, ∀ w ∈ group j, ¬G.Adj v w)
    (hSign : ∀ j < k, ∀ v ∈ group j, sign v = 1 ∨ sign v = -1)
    (hSignInj : ∀ j < k, Set.InjOn sign (group j : Set V))
    (hN : ∀ j < k, (group j).card + (rankedEdges G g (stageVertices prescribed group (j + 1)) \
      rankedEdges G g (stageVertices prescribed group j)).card ≤ N)
    (hBlocked : ∀ j < k,
      (stageVertices prescribed group j).card + (rankedEdges G g (stageVertices prescribed group j)).card +
      forbidden.card ≤ B * rank j + D)
    (hF : ∀ j < k, 2 * (rankedEdges G g (stageVertices prescribed group (j + 1)) \
      rankedEdges G g (stageVertices prescribed group j)).card ≤ F) :
    ∃ (result : RankedPartial g child prescribed (stageVertices prescribed group k) forbidden),
      ∃ magnitude : ℕ → ℤ, (∀ v ∈ prescribed, result.label v = initial.label v) ∧
      ∀ j < k, magnitude j ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * rank j : ℕ)) ∧
        ∀ v ∈ group j, result.label v = sign v * magnitude j := by
  have go (n : ℕ) (hn : n ≤ k) :
      ∃ (result : RankedPartial g child prescribed (stageVertices prescribed group n) forbidden),
        ∃ magnitude : ℕ → ℤ, (∀ v ∈ prescribed, result.label v = initial.label v) ∧
        ∀ j < n, magnitude j ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * rank j : ℕ)) ∧
          ∀ v ∈ group j, result.label v = sign v * magnitude j := by
    induction n with
    | zero => exact ⟨initial, fun _ => A, fun _ _ => rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ n ih =>
      have hn' : n < k := by omega
      obtain ⟨prior, magnitude, hInit, hPrior⟩ := ih (by omega)
      obtain ⟨a, next, ha, hKeep, hNew⟩ := prior.add_group
        (prescribed_subset_stageVertices prescribed group n hg) hChild (group n) (hDisj n hn')
        (hIndep n hn') sign (hSign n hn') (hSignInj n hn') A (hRank n hn')
        (hN n hn') (hBlocked n hn') (hF n hn')
      let mag := Function.update magnitude n a
      refine ⟨next, mag, fun v hv => (hKeep v (prescribed_subset_stageVertices prescribed group n hv)).trans
        (hInit v hv), ?_⟩
      intro j hj
      by_cases he : j = n
      · subst j
        simpa only [mag, Function.update_self] using And.intro ha hNew
      · have hj' : j < n := by omega
        obtain ⟨hjBound, hjLab⟩ := hPrior j hj'
        have hMag : mag j = magnitude j := Function.update_of_ne he _ _
        exact ⟨hMag.symm ▸ hjBound, fun v hv => (hKeep v (group_subset_stageVertices prescribed group hj' hv)).trans
          (by rw [hMag]; exact hjLab v hv)⟩
  exact go k le_rfl

end Lax902677Proofs.RankedAffine

end
