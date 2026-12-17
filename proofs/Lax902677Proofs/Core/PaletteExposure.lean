import Lax902677Proofs.Core.PalettePairTests
import Lax902677Proofs.Core.UniformWalk
import Lax902677Proofs.Main
import Lax902677Proofs.TreeCounts

/-! ## Quartet Testing -/

section

/-! Rejection sampling for injectivity and edge-colour tests on palette groups. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {G : Type*} [AddCommGroup G]

inductive QuartetTest (G : Type*) where
  | fixed (i : Fin 4) (value : G)
  | difference (i j : Fin 4) (distinct : i ≠ j) (value : G)

def QuartetTest.collision (test : QuartetTest G) (labels : Fin 4 → G) : Prop :=
  match test with
  | .fixed i value => labels i = value
  | .difference i j _ value => labels j - labels i = value

variable [Fintype G]

theorem QuartetTest.collision_probability (test : QuartetTest G) (d : G) :
    (FiniteLaw.uniform (G × G × G)).probability (fun p => test.collision (quartet d p)) =
      1 / (Fintype.card G : ℝ) := by
  classical
  cases test with
  | fixed i value =>
    change (FiniteLaw.uniform (G × G × G)).probability (fun p => quartet d p i = value) = _
    rw [quartet_probability_one d i (fun x => x = value), FiniteLaw.probability_atom]
    simp [FiniteLaw.uniform, one_div]
  | difference i j hij value =>
    simpa only [QuartetTest.collision, mem_singleton, card_singleton, Nat.cast_one] using
      quartet_probability_increment d hij {value}

/-- Conditioning on a menu of at most half as many collision tests as sites retains
at least half the uniform proposals and at most doubles each nonnegative expected load. -/
theorem exists_tested_quartet_law {I : Type*} [Fintype I]
    (test : I → QuartetTest G) (d : G) (hSize : 2 * Fintype.card I ≤ Fintype.card G) :
    ∃ law : FiniteLaw (G × G × G),
      (∀ p, 0 < law.weight p → ∀ i, ¬ (test i).collision (quartet d p)) ∧
      ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
        law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f := by
  classical
  let base := FiniteLaw.uniform (G × G × G)
  let good (p : G × G × G) := ∀ i, ¬ (test i).collision (quartet d p)
  have hNat : 2 * (Fintype.card I : ℝ) ≤ Fintype.card G := by exact_mod_cast hSize
  have hCard : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hReject : base.probability (fun p => ¬ good p) ≤ 1 / 2 := by
    unfold good
    push Not
    apply (base.probability_exists_le_sum _).trans
    simp only [base, QuartetTest.collision_probability, sum_const, card_univ, nsmul_eq_mul]
    rw [← div_eq_mul_one_div, div_le_iff₀ hCard]
    linarith
  have hAccept : 1 / 2 ≤ base.probability good := by
    rw [base.probability_not good] at hReject
    linarith
  have hPos : 0 < base.probability good := by linarith
  let law := (base.restrict good hPos).map Subtype.val
  refine ⟨law, ?_, ?_⟩
  · intro p hp
    change good p
    by_contra hNot
    have hZero : law.probability (fun q => q = p) = 0 := by
      rw [show law = (base.restrict good hPos).map Subtype.val from rfl, FiniteLaw.probability_map]
      unfold FiniteLaw.probability
      apply sum_eq_zero
      intro a _
      have hne : (a : G × G × G) ≠ p := fun h => hNot (h ▸ a.property)
      exact if_neg hne
    rw [FiniteLaw.probability_atom] at hZero
    simp [hZero] at hp
  · intro f hf
    rw [show law = (base.restrict good hPos).map Subtype.val from rfl, FiniteLaw.expect_map]
    simp only [Function.comp_def]
    rw [restricted_expect_formula base good hPos f]
    calc
      _ ≤ base.expect f / base.probability good := by
        apply div_le_div_of_nonneg_right _ hPos.le
        apply base.expect_le
        intro p
        split_ifs <;> simp [hf p]
      _ ≤ 2 * base.expect f := by
        have hNonneg : 0 ≤ base.expect f := sum_nonneg fun p _ => mul_nonneg (base.nonnegative p) (hf p)
        rw [div_le_iff₀ hPos]
        nlinarith [mul_nonneg hNonneg (sub_nonneg.mpr hAccept)]

end Lax902677Proofs.Compact

end

/-! ## Quartet Batch -/

section

/-! Labelling a batch of four independent marked vertices and all their new edges. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {G E : Type*} [AddCommGroup G] [Fintype G] [Fintype E]

/-- Each new edge has one previously labelled endpoint with label `oldEnd`.
The proposed group is accepted while preserving injectivity of labels and colours. -/
theorem exists_quartet_batch_law (L B : Finset G) (slot : E → Fin 4) (oldEnd : E → G) (d : G)
    (hSame : ∀ e f, slot e = slot f → oldEnd e = oldEnd f → e = f)
    (hSize : 2 * (4 * L.card + Fintype.card E * B.card + 16 + (Fintype.card E) ^ 2) ≤ Fintype.card G) :
    ∃ law : FiniteLaw (G × G × G),
      (∀ p, 0 < law.weight p →
        Function.Injective (quartet d p) ∧ (∀ i, quartet d p i ∉ L) ∧
        Function.Injective (fun e => quartet d p (slot e) + oldEnd e) ∧
        ∀ e, quartet d p (slot e) + oldEnd e ∉ B) ∧
      ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
        law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f := by
  classical
  let Pair := {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}
  let Cross := {ef : E × E // slot ef.1 ≠ slot ef.2}
  let tests : (Fin 4 × L) ⊕ (E × B) ⊕ Pair ⊕ Cross → QuartetTest G :=
    fun t => match t with
    | .inl ⟨i, y⟩ => .fixed i y
    | .inr (.inl ⟨e, y⟩) => .fixed (slot e) (y.val - oldEnd e)
    | .inr (.inr (.inl ij)) => .difference ij.val.1 ij.val.2 ij.property 0
    | .inr (.inr (.inr ef)) => .difference (slot ef.val.1) (slot ef.val.2) ef.property
        (oldEnd ef.val.1 - oldEnd ef.val.2)
  have hPairs : Fintype.card Pair ≤ 16 := by
    calc
      _ ≤ Fintype.card (Fin 4 × Fin 4) := Fintype.card_le_of_injective
        (Subtype.val : Pair → Fin 4 × Fin 4) Subtype.val_injective
      _ = 16 := by simp
  have hCross : Fintype.card Cross ≤ (Fintype.card E) ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective
      (Subtype.val : Cross → E × E) Subtype.val_injective
  have hCount : 2 * Fintype.card ((Fin 4 × L) ⊕ (E × B) ⊕ Pair ⊕ Cross) ≤ Fintype.card G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨law, hSupports, hLoad⟩ := exists_tested_quartet_law tests d hCount
  refine ⟨law, ?_, hLoad⟩
  intro p hp
  have hAccept := hSupports p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j he
    by_contra hne
    apply hAccept (.inr (.inr (.inl ⟨(i, j), hne⟩)))
    change quartet d p j - quartet d p i = 0
    exact sub_eq_zero.mpr he.symm
  · intro i hi
    exact hAccept (.inl (i, ⟨_, hi⟩)) rfl
  · intro e f he
    by_cases h : slot e = slot f
    · exact hSame e f h (add_left_cancel (by simpa only [h] using he))
    · exfalso
      apply hAccept (.inr (.inr (.inr ⟨(e, f), h⟩)))
      change quartet d p (slot f) - quartet d p (slot e) = oldEnd e - oldEnd f
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using he.symm)
  · intro e he
    apply hAccept (.inr (.inl (e, ⟨_, he⟩)))
    change quartet d p (slot e) = quartet d p (slot e) + oldEnd e - oldEnd e
    rw [add_sub_cancel_right]

variable {J : Type*} [Fintype J]

noncomputable def quartetOccupancy (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (p : G × G × G) : ℝ := by
  classical
  exact ∑ j, if quartet d p (slot j) + offset j ∈ sites then 1 else 0

omit [Fintype G] in
theorem quartetOccupancy_range (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (p : G × G × G) :
    0 ≤ quartetOccupancy d slot offset sites p ∧ quartetOccupancy d slot offset sites p ≤ Fintype.card J := by
  classical
  unfold quartetOccupancy
  constructor
  · exact sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  · calc
      _ ≤ ∑ _j : J, (1 : ℝ) := sum_le_sum (fun j _ => by split_ifs <;> norm_num)
      _ = _ := by simp

/-- Counting the batch's visits to a test set needs only its single-coordinate
marginals. Both proposed labels and proposed edge colours have this form. -/
theorem quartetOccupancy_uniform_mean (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) :
    (FiniteLaw.uniform (G × G × G)).expect (quartetOccupancy d slot offset sites) =
      (Fintype.card J : ℝ) * ((sites.card : ℝ) / Fintype.card G) := by
  classical
  let uni := FiniteLaw.uniform (G × G × G)
  change uni.expect _ = _
  unfold FiniteLaw.expect quartetOccupancy
  simp only [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ j, uni.probability (fun p => quartet d p (slot j) + offset j ∈ sites) := by
      apply sum_congr rfl
      intro j _
      unfold FiniteLaw.probability
      apply sum_congr rfl
      intro p _
      by_cases h : quartet d p (slot j) + offset j ∈ sites <;> simp [h]
    _ = _ := by simp only [uni, quartet_probability_offset_mem, sum_const, card_univ, nsmul_eq_mul]

theorem quartetOccupancy_mean_factor_le (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (law : FiniteLaw (G × G × G)) (K : ℝ)
    (hDom : ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ K * (FiniteLaw.uniform (G × G × G)).expect f) :
    law.expect (quartetOccupancy d slot offset sites) ≤
      K * (Fintype.card J : ℝ) * sites.card / Fintype.card G := by
  apply (hDom _ (fun p => (quartetOccupancy_range d slot offset sites p).1)).trans_eq
  rw [quartetOccupancy_uniform_mean]
  ring

theorem quartetOccupancy_mean_le (d : G) (slot : J → Fin 4) (offset : J → G)
    (sites : Finset G) (law : FiniteLaw (G × G × G))
    (hDom : ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f) :
    law.expect (quartetOccupancy d slot offset sites) ≤
      2 * (Fintype.card J : ℝ) * sites.card / Fintype.card G :=
  quartetOccupancy_mean_factor_le d slot offset sites law 2 hDom

end Lax902677Proofs.Compact

end

/-! ## Palette Exposure -/

section

/-! Extending an actual partial rainbow labelling by an independent batch. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def RainbowOn (T : SimpleGraph V) (sites : Finset V) (label : V → G) : Prop :=
  Set.InjOn label (sites : Set V) ∧
  ∀ ⦃u v x y⦄, u ∈ sites → v ∈ sites → x ∈ sites → y ∈ sites → T.Adj u v → T.Adj x y →
    label u + label v = label x + label y → s(u, v) = s(x, y)

omit [DecidableEq V] [Fintype G] [DecidableEq G] in
theorem RainbowOn.induced {T : SimpleGraph V} {sites : Finset V} {label : V → G}
    (h : RainbowOn T sites label) :
    Function.Injective (fun x : sites => label x.val) ∧
      HasDistinctEdgeSums (T.induce (sites : Set V)) (fun x => label x.val) := by
  refine ⟨fun x y he => Subtype.ext (h.1 x.property y.property he), ?_⟩
  intro e he f hf hEq
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction f using Sym2.inductionOn with
    | _ u v =>
      have hc : label x.val + label y.val = label u.val + label v.val := hEq
      have hImage := h.2 x.property y.property u.property v.property he hf hc
      rcases (Sym2.mk_eq_mk_iff (p := (x.val, y.val)) (q := (u.val, v.val))).mp hImage with hSame | hReverse
      · have hx : x = u := Subtype.ext (congrArg Prod.fst hSame)
        have hy : y = v := Subtype.ext (congrArg Prod.snd hSame)
        rw [hx, hy]
      · have hx : x = v := Subtype.ext (congrArg Prod.fst hReverse)
        have hy : y = u := Subtype.ext (congrArg Prod.snd hReverse)
        rw [hx, hy, Sym2.eq_swap]

omit [Fintype G] in
theorem RainbowOn.lift_embedding {U : Type*} [DecidableEq U] {S : SimpleGraph U} {T : SimpleGraph V}
    {sites : Finset U} {label : U → G} (h : RainbowOn S sites label) (place : U ↪ V)
    (hAdj : ∀ x y, T.Adj (place x) (place y) → S.Adj x y) :
    ∃ target : V → G, RainbowOn T (sites.map place) target ∧ ∀ x, target (place x) = label x := by
  classical
  let target (x : V) := if h : ∃ u, place u = x then label h.choose else 0
  have hAt (x : U) : target (place x) = label x := by
    have he : ∃ u, place u = place x := ⟨x, rfl⟩
    simp only [target, dif_pos he, place.injective he.choose_spec]
  refine ⟨target, ⟨?_, ?_⟩, hAt⟩
  · intro x hx y hy he
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    rw [hAt, hAt] at he
    exact congrArg place (h.1 hu hv he)
  · intro a b u v ha hb hu hv hab huv he
    obtain ⟨a₀, ha₀, hA⟩ := mem_map.mp ha
    obtain ⟨b₀, hb₀, hB⟩ := mem_map.mp hb
    obtain ⟨u₀, hu₀, hU⟩ := mem_map.mp hu
    obtain ⟨v₀, hv₀, hV⟩ := mem_map.mp hv
    subst a
    subst b
    subst u
    subst v
    simp only [hAt] at he
    exact congrArg (Sym2.map place) (h.2 ha₀ hb₀ hu₀ hv₀ (hAdj _ _ hab) (hAdj _ _ huv) he)

abbrev BatchEdges (T : SimpleGraph V) (old new : Finset V) :=
  {z : new × old // T.Adj z.1.val z.2.val}

def batchOldColours (T : SimpleGraph V) [DecidableRel T.Adj] (old : Finset V) (label : V → G) : Finset G :=
  (((old ×ˢ old).filter (fun p => T.Adj p.1 p.2)).image (fun p => label p.1 + label p.2))

omit [Fintype G] [DecidableEq V] in
theorem batchOldColours_map {U : Type*} [DecidableEq U] {S : SimpleGraph U} [DecidableRel S.Adj]
    {T : SimpleGraph V} [DecidableRel T.Adj] (sites : Finset U) (place : U ↪ V) (label : U → G) (target : V → G)
    (hAdj : ∀ x y, T.Adj (place x) (place y) ↔ S.Adj x y)
    (hAt : ∀ x, target (place x) = label x) :
    batchOldColours T (sites.map place) target = batchOldColours S sites label := by
  ext c
  constructor
  · intro hc
    obtain ⟨⟨u, v⟩, hp, hcol⟩ := mem_image.mp hc
    obtain ⟨hm, hadj⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hm
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, (hAdj x y).mp hadj⟩,
      by simpa only [hAt] using hcol⟩
  · intro hc
    obtain ⟨⟨x, y⟩, hp, hcol⟩ := mem_image.mp hc
    obtain ⟨hm, hadj⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    exact mem_image.mpr ⟨(place x, place y), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_map_of_mem _ hx, mem_map_of_mem _ hy⟩, (hAdj x y).mpr hadj⟩,
      by simpa only [hAt] using hcol⟩

def extendQuartet (new : Finset V) (slot : new ↪ Fin 4) (label : V → G) (d : G)
    (p : G × G × G) (v : V) : G :=
  if h : v ∈ new then quartet d p (slot ⟨v, h⟩) else label v

/-- A graph-facing rejection step. Each introduced edge has one old endpoint,
and its colour test is among the tests of the quartet law. -/
theorem exists_palette_batch_extension (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisjoint : Disjoint old new)
    (hIndependent : ∀ u ∈ new, ∀ v ∈ new, ¬ T.Adj u v)
    (slot : new ↪ Fin 4) (label : V → G) (hOld : RainbowOn T old label) (d : G)
    (hBudget : 2 * (4 * (old.image label).card + Fintype.card (BatchEdges T old new) *
      (batchOldColours T old label).card + 16 + (Fintype.card (BatchEdges T old new)) ^ 2) ≤ Fintype.card G) :
    ∃ law : FiniteLaw (G × G × G),
      (∀ p, 0 < law.weight p → RainbowOn T (old ∪ new) (extendQuartet new slot label d p)) ∧
      ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
        law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f := by
  classical
  let E := BatchEdges T old new
  let edgeSlot (e : E) := slot e.val.1
  let edgeOffset (e : E) := label e.val.2.val
  have hPair (e f : E) (hSlot : edgeSlot e = edgeSlot f) (hOffset : edgeOffset e = edgeOffset f) : e = f := by
    refine Subtype.ext (Prod.ext (slot.injective hSlot) (Subtype.ext ?_))
    exact hOld.1 e.val.2.property f.val.2.property hOffset
  obtain ⟨law, hSupports, hLoad⟩ := exists_quartet_batch_law (old.image label)
    (batchOldColours T old label) edgeSlot edgeOffset d hPair hBudget
  refine ⟨law, ?_, hLoad⟩
  intro p hp
  obtain ⟨hQuartet, hLabel, hEdges, hColour⟩ := hSupports p hp
  let f := extendQuartet new slot label d p
  have hAtOld {v : V} (hv : v ∈ old) : f v = label v := by
    have hn : v ∉ new := fun h => (disjoint_left.mp hDisjoint) hv h
    simp [f, extendQuartet, hn]
  have hAtNew {v : V} (hv : v ∈ new) : f v = quartet d p (slot ⟨v, hv⟩) := by
    simp [f, extendQuartet, hv]
  have hDifferent {v w : V} (hv : v ∈ old) (hw : w ∈ new) : f v ≠ f w := by
    rw [hAtOld hv, hAtNew hw]
    intro he
    apply hLabel (slot ⟨w, hw⟩)
    rw [← he]
    exact mem_image.mpr ⟨v, hv, rfl⟩
  change RainbowOn T (old ∪ new) f
  constructor
  · intro v hv w hw he
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
    · exact hOld.1 hv hw (by simpa only [hAtOld hv, hAtOld hw] using he)
    · exact (hDifferent hv hw he).elim
    · exact (hDifferent hw hv he.symm).elim
    · rw [hAtNew hv, hAtNew hw] at he
      exact congrArg Subtype.val (slot.injective (hQuartet he))
  · intro u v x y hu hv hx hy huv hxy hEq
    have classify {a b : V} (ha : a ∈ old ∪ new) (hb : b ∈ old ∪ new) (hab : T.Adj a b) :
        (a ∈ old ∧ b ∈ old) ∨
          ∃ e : E, s(a, b) = s(e.val.1.val, e.val.2.val) ∧
            f a + f b = quartet d p (edgeSlot e) + edgeOffset e := by
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact Or.inl ⟨ha, hb⟩
      · let e : E := ⟨(⟨b, hb⟩, ⟨a, ha⟩), hab.symm⟩
        refine Or.inr ⟨e, Sym2.eq_swap, ?_⟩
        simp only [hAtOld ha, hAtNew hb, edgeSlot, edgeOffset, e, add_comm]
      · let e : E := ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
        exact Or.inr ⟨e, rfl, congrArg₂ (· + ·) (hAtNew ha) (hAtOld hb)⟩
      · exact (hIndependent a ha b hb hab).elim
    have oldColour {a b : V} (ha : a ∈ old) (hb : b ∈ old) (hab : T.Adj a b) :
        f a + f b ∈ batchOldColours T old label := by
      rw [hAtOld ha, hAtOld hb]
      exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    rcases classify hu hv huv with ⟨hu₀, hv₀⟩ | ⟨e, he, hNewE⟩ <;>
      rcases classify hx hy hxy with ⟨hx₀, hy₀⟩ | ⟨g, hg, hNewG⟩
    · exact hOld.2 hu₀ hv₀ hx₀ hy₀ huv hxy (by simpa only [hAtOld hu₀, hAtOld hv₀, hAtOld hx₀, hAtOld hy₀] using hEq)
    · exact (hColour g (hNewG ▸ hEq ▸ oldColour hu₀ hv₀ huv)).elim
    · exact (hColour e (hNewE ▸ hEq.symm ▸ oldColour hx₀ hy₀ hxy)).elim
    · have same : e = g := by
        apply hEdges
        change quartet d p (edgeSlot e) + edgeOffset e = quartet d p (edgeSlot g) + edgeOffset g
        rwa [← hNewE, ← hNewG]
      subst g
      exact he.trans hg.symm

omit [DecidableEq V] in
theorem card_batchEdges_le (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    {L : ℕ} (hDegree : ∀ u : new, Fintype.card {v : old // T.Adj u.val v.val} ≤ L) :
    Fintype.card (BatchEdges T old new) ≤ new.card * L := by
  classical
  let e : BatchEdges T old new ≃ Σ u : new, {v : old // T.Adj u.val v.val} :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      invFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  calc
    _ ≤ ∑ _u : new, L := sum_le_sum (fun u _ => hDegree u)
    _ = _ := by simp

omit [DecidableEq V] [Fintype G] in
theorem card_batchOldColours_le (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (old : Finset V) (label : V → G) : (batchOldColours T old label).card ≤ old.card := by
  classical
  rcases old.eq_empty_or_nonempty with h | h
  · simp [h, batchOldColours]
  let U := T.induce (old : Set V)
  let _ : Nonempty (old : Set V) := ⟨⟨h.choose, h.choose_spec⟩⟩
  let colours := U.edgeFinset.image (edgeSum (label ∘ Subtype.val))
  have hSub : batchOldColours T old label ⊆ colours := by
    intro c hc
    obtain ⟨⟨u, v⟩, hPair, rfl⟩ := mem_image.mp hc
    obtain ⟨huv, hEdge⟩ := mem_filter.mp hPair
    have hu := (mem_product.mp huv).1
    have hv := (mem_product.mp huv).2
    exact mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), U.mem_edgeFinset.mpr hEdge, rfl⟩
  have hCount : U.edgeFinset.card ≤ old.card := by
    have hForest := forest_edge_bound (hT.induce (old : Set V))
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have hCard : Nat.card (old : Set V) = old.card := Set.ncard_coe_finset old
    rw [hCard] at hForest
    change U.edgeSet.ncard + 1 ≤ old.card at hForest
    omega
  exact (card_le_card hSub).trans (card_image_le.trans hCount)

end Lax902677Proofs.Compact

end
