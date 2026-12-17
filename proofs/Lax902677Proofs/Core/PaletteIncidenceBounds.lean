import Lax902677Proofs.Core.AdaptiveTail
import Lax902677Proofs.Core.PaletteIncidenceSums
import Lax902677Proofs.Core.PalettePairTests
import Lax902677Proofs.Core.PaletteSchedule

/-! ## Palette Edge Observations -/

section

/-! Identify exactly which physical edges appear at an independent vertex batch. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def paletteExposedEdges (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) : Finset (Sym2 V) :=
  T.edgeFinset.filter (fun e => e.toFinset ⊆ sites)

theorem mem_paletteExposedEdges (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) (a b : V) :
    s(a, b) ∈ paletteExposedEdges T sites ↔ T.Adj a b ∧ a ∈ sites ∧ b ∈ sites := by
  simp only [paletteExposedEdges, mem_filter, T.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.toFinset_mk_eq,
    insert_subset_iff, singleton_subset_iff]

def paletteBatchEdge (T : SimpleGraph V) (old new : Finset V) (e : BatchEdges T old new) : Sym2 V :=
  s(e.val.1.val, e.val.2.val)

theorem paletteBatchEdge_injective (T : SimpleGraph V) (old new : Finset V)
    (hDisj : Disjoint old new) : Function.Injective (paletteBatchEdge T old new) := by
  intro e f he
  rcases (Sym2.mk_eq_mk_iff (p := (e.val.1.val, e.val.2.val)) (q := (f.val.1.val, f.val.2.val))).mp he with h | h
  · exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  · have hSwap : e.val.1.val = f.val.2.val := congrArg Prod.fst h
    have hMem := e.val.1.property
    rw [hSwap] at hMem
    exact (disjoint_left.mp hDisj f.val.2.property hMem).elim

theorem paletteExposedEdges_union (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    (hDisj : Disjoint old new) (hIndependent : ∀ a ∈ new, ∀ b ∈ new, ¬ T.Adj a b) :
    let edges := (univ : Finset (BatchEdges T old new)).image (paletteBatchEdge T old new)
    paletteExposedEdges T (old ∪ new) = paletteExposedEdges T old ∪ edges ∧
      Disjoint (paletteExposedEdges T old) edges := by
  classical
  intro edges
  constructor
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      constructor
      · intro h
        obtain ⟨hAdj, hx, hy⟩ := (mem_paletteExposedEdges T (old ∪ new) x y).mp h
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact mem_union_left _ ((mem_paletteExposedEdges T old x y).mpr ⟨hAdj, hx, hy⟩)
        · let e : BatchEdges T old new := ⟨(⟨y, hy⟩, ⟨x, hx⟩), hAdj.symm⟩
          exact mem_union_right _ (mem_image.mpr ⟨e, mem_univ _, Sym2.eq_swap⟩)
        · let e : BatchEdges T old new := ⟨(⟨x, hx⟩, ⟨y, hy⟩), hAdj⟩
          exact mem_union_right _ (mem_image.mpr ⟨e, mem_univ _, rfl⟩)
        · exact (hIndependent x hx y hy hAdj).elim
      · intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨hAdj, hx, hy⟩ := (mem_paletteExposedEdges T old x y).mp h
          exact (mem_paletteExposedEdges T (old ∪ new) x y).mpr
            ⟨hAdj, mem_union_left _ hx, mem_union_left _ hy⟩
        · obtain ⟨e, _, he⟩ := mem_image.mp h
          rw [← he]
          exact (mem_paletteExposedEdges T (old ∪ new) _ _).mpr
            ⟨e.property, mem_union_right _ e.val.1.property, mem_union_left _ e.val.2.property⟩
  · apply disjoint_left.mpr
    intro e he hnew
    obtain ⟨f, _, rfl⟩ := mem_image.mp hnew
    have hOld := (mem_paletteExposedEdges T old _ _).mp he
    exact disjoint_left.mp hDisj hOld.2.1 f.val.1.property

theorem paletteExposedEdges_colours {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) (label : V → G) :
    (paletteExposedEdges T sites).image (edgeSum label) = batchOldColours T sites label := by
  ext c
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := (mem_paletteExposedEdges T sites a b).mp he
      exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
  · intro h
    obtain ⟨⟨a, b⟩, hPair, rfl⟩ := mem_image.mp h
    obtain ⟨hMem, hab⟩ := mem_filter.mp hPair
    obtain ⟨ha, hb⟩ := mem_product.mp hMem
    exact mem_image.mpr ⟨s(a, b), (mem_paletteExposedEdges T sites a b).mpr ⟨hab, ha, hb⟩, rfl⟩

end Lax902677Proofs.Compact

end

/-! ## Palette Incidence Schedule -/

section

/-! Charge an incidence at the first stage where both of its observations are present. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {I E A : Type*} [DecidableEq I] [DecidableEq E] [Fintype A]

noncomputable def paletteIncidenceScore (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (test : I → E → Prop) : ℝ := by
  classical
  exact ∑ i ∈ types, ∑ e ∈ observations, if test i e then weight i else 0

theorem paletteIncidenceScore_union (known newTypes : Finset I) (old new : Finset E)
    (hTypes : Disjoint known newTypes) (hObservations : Disjoint old new)
    (weight : I → ℝ) (test : I → E → Prop) :
    paletteIncidenceScore (known ∪ newTypes) (old ∪ new) weight test =
      paletteIncidenceScore known old weight test +
        (paletteIncidenceScore known new weight test +
        paletteIncidenceScore newTypes old weight test + paletteIncidenceScore newTypes new weight test) := by
  classical
  simp_rw [paletteIncidenceScore, sum_union hTypes, sum_union hObservations, sum_add_distrib]
  ring

theorem paletteIncidenceScore_congr {types : Finset I} {observations : Finset E} (weight : I → ℝ)
    {p q : I → E → Prop} (h : ∀ i ∈ types, ∀ e ∈ observations, p i e ↔ q i e) :
    paletteIncidenceScore types observations weight p = paletteIncidenceScore types observations weight q := by
  classical
  unfold paletteIncidenceScore
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun e he => ?_))
  simp only [h i hi e he]

theorem paletteIncidenceScore_mono {types moreTypes : Finset I} {observations moreObservations : Finset E}
    (hTypes : types ⊆ moreTypes) (hObservations : observations ⊆ moreObservations)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i) {p q : I → E → Prop}
    (h : ∀ i ∈ types, ∀ e ∈ observations, p i e → q i e) :
    paletteIncidenceScore types observations weight p ≤ paletteIncidenceScore moreTypes moreObservations weight q := by
  classical
  unfold paletteIncidenceScore
  have h₀ (i : I) (e : E) : 0 ≤ if q i e then weight i else 0 := by
    split_ifs <;> first | exact hWeight i | rfl
  refine (sum_le_sum (fun i hi => ?_)).trans (sum_le_sum_of_subset_of_nonneg hTypes
    (fun i _ _ => sum_nonneg (fun e _ => h₀ i e)))
  refine (sum_le_sum (fun e he => ?_)).trans (sum_le_sum_of_subset_of_nonneg hObservations (fun e _ _ => h₀ i e))
  by_cases hp : p i e
  · rw [if_pos hp, if_pos (h i hi e he hp)]
  · rw [if_neg hp]
    exact h₀ i e

theorem paletteIncidenceScore_eq_history (known : ℕ → Finset I) (seen : ℕ → Finset E)
    (newTypes : ℕ → Finset I) (newObservations : ℕ → Finset E)
    (hInitial : known 0 = ∅ ∨ seen 0 = ∅)
    (hTypes : ∀ j, known (j + 1) = known j ∪ newTypes j)
    (hObservations : ∀ j, seen (j + 1) = seen j ∪ newObservations j)
    (hTypesDisj : ∀ j, Disjoint (known j) (newTypes j))
    (hObsDisj : ∀ j, Disjoint (seen j) (newObservations j))
    (weight : I → ℝ) (test : ∀ j, (Fin j → A) → I → E → Prop)
    (hStable : ∀ j (hist : Fin (j + 1) → A), ∀ i ∈ known j, ∀ e ∈ seen j,
      test (j + 1) hist i e ↔ test j (Fin.init hist) i e)
    (extendTest : ∀ j, (Fin j → A) → A → I → E → Prop)
    (hExtend : ∀ j hist, extendTest j (Fin.init hist) (hist (Fin.last j)) = test (j + 1) hist)
    (k : ℕ) (history : Fin k → A) :
    paletteIncidenceScore (known k) (seen k) weight (test k history) =
      historyScore (fun j hist a =>
        paletteIncidenceScore (known j) (newObservations j) weight (extendTest j hist a) +
        paletteIncidenceScore (newTypes j) (seen j) weight (extendTest j hist a) +
        paletteIncidenceScore (newTypes j) (newObservations j) weight (extendTest j hist a)) k history := by
  induction k with
  | zero =>
    rcases hInitial with h | h <;> simp [h, paletteIncidenceScore, historyScore]
  | succ k ih =>
    rw [hTypes k, hObservations k, paletteIncidenceScore_union _ _ _ _ (hTypesDisj k) (hObsDisj k)]
    rw [paletteIncidenceScore_congr weight (hStable k history), ih,
      historyScore, hExtend k history]

end Lax902677Proofs.Compact

end

/-! ## Palette Tree Incidences -/

section

/-! The tree's deleted labels and colours are bounded by its exposed incidence scores. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V I G : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [AddCommGroup G] [DecidableEq G]

theorem palette_core_row_incidence_le (T : SimpleGraph V) [DecidableRel T.Adj]
    (sites : Finset V) (label : V → G) (parent : I → V)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (segment : Finset G) (removed : Finset G)
    (hRemoved : sites.image label ⊆ removed) :
    (∑ x ∈ segment, if x ∈ removed then 0 else
      shiftAverage (label ∘ parent) μ (fun y => if y ∈ batchOldColours T sites label then 1 else 0) x) ≤
      paletteIncidenceScore univ (paletteExposedEdges T sites) μ
        (fun i e => parent i ∉ e ∧ edgeSum label e - label (parent i) ∈ segment) := by
  classical
  rw [row_segment_incidence_sum]
  simp only [paletteIncidenceScore, Function.comp_apply]
  apply sum_le_sum
  intro i _
  let good (e : Sym2 V) := parent i ∉ e ∧ edgeSum label e - label (parent i) ∈ segment
  let candidates := (paletteExposedEdges T sites).filter good
  have hInc (e : Sym2 V) (he : e ∈ paletteExposedEdges T sites) (hp : parent i ∈ e) :
      edgeSum label e - label (parent i) ∈ removed := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T sites a b).mp he
      rw [Sym2.mem_iff] at hp
      rcases hp with h | h
      · have hEq : edgeSum label s(a, b) - label (parent i) = label b := by
          change label a + label b - label (parent i) = _
          rw [h, add_comm, add_sub_cancel_right]
        rw [hEq]
        exact hRemoved (mem_image_of_mem _ hb)
      · have hEq : edgeSum label s(a, b) - label (parent i) = label a := by
          change label a + label b - label (parent i) = _
          rw [h, add_sub_cancel_right]
        rw [hEq]
        exact hRemoved (mem_image_of_mem _ ha)
  have hSub :
      (batchOldColours T sites label).filter (fun y => y - label (parent i) ∈ segment ∧
        y - label (parent i) ∉ removed) ⊆ candidates.image (edgeSum label) := by
    intro y hy
    obtain ⟨hyUsed, hySeg, hyLive⟩ := mem_filter.mp hy
    rw [← paletteExposedEdges_colours T sites label] at hyUsed
    obtain ⟨e, he, rfl⟩ := mem_image.mp hyUsed
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, fun h => hyLive (hInc e he h), hySeg⟩, rfl⟩
  have hCard := (card_le_card hSub).trans card_image_le
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (hμ i)).trans_eq ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : good e
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he]

theorem palette_core_column_incidence_le (sites : Finset V) (label : V → G)
    (parent : I → V) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (segment : Finset G) :
    (∑ y ∈ segment, shiftAverage (fun i => -label (parent i)) μ (fun x => if x ∈ sites.image label then 1 else 0) y) ≤
      paletteIncidenceScore univ sites μ (fun i x => label x + label (parent i) ∈ segment) := by
  classical
  have h := column_segment_incidence_sum (label ∘ parent) μ segment (sites.image label)
  simp only [Function.comp_apply] at h
  rw [h]
  unfold paletteIncidenceScore
  apply sum_le_sum
  intro i _
  let good (x : V) := label x + label (parent i) ∈ segment
  have hSub : ((sites.image label).filter (fun x => x + label (parent i) ∈ segment)) ⊆
      (sites.filter good).image label := by
    intro x hx
    obtain ⟨hLabel, hSeg⟩ := mem_filter.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hLabel
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hSeg⟩, rfl⟩
  have hCard := (card_le_card hSub).trans card_image_le
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (hμ i)).trans_eq ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hv : good v
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]

end Lax902677Proofs.Compact

end

/-! ## Palette Batch Incidence -/

section

/-! Bound the weighted incidences between two batches of observations. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {n : ℕ} [NeZero n] {I E : Type*} [Fintype I] [Fintype E]

noncomputable def paletteBatchIncidences (w : I → ℝ)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (p : ZMod n × ZMod n × ZMod n) : ℝ :=
  weightedIncidences (fun q : I × E => w q.1) (fun q x => test q.1 q.2 x) p

theorem paletteBatchIncidences_mean_le (d : ZMod n) (S : Finset (ZMod n)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (observe : I → E → PalettePairProbe n)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop)
    (hTest : ∀ i e p, test i e p → (observe i e).value d p ∈ S)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n))
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) →
      law.expect f ≤ 2 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (paletteBatchIncidences w test) ≤
      (4 * S.card / n) * ((Fintype.card E : ℝ) * ∑ i, w i) := by
  classical
  have hProb (i : I) (e : E) : law.probability (test i e) ≤ 4 * S.card / n :=
    (law.probability_mono (hTest i e)).trans ((observe i e).probability_hit_le d S law hDom)
  refine (expect_weightedIncidences_le law (fun q : I × E => w q.1) (fun q p => test q.1 q.2 p)
    (fun _ => 4 * S.card / n) (fun q => hw q.1) (fun q => hProb q.1 q.2)).trans_eq ?_
  simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, ← sum_mul]
  ring

omit [NeZero n] in
theorem paletteBatchIncidences_column_cap (w : I → ℝ) (M : ℝ) (hw : ∀ i, w i ≤ M)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (p : ZMod n × ZMod n × ZMod n)
    (B : ℕ) (hB : ∀ e, let _ := Classical.propDecidable
      ((univ : Finset I).filter (fun i => test i e p)).card ≤ B)
    (hM : 0 ≤ M) :
    paletteBatchIncidences w test p ≤ (Fintype.card E : ℝ) * B * M := by
  classical
  unfold paletteBatchIncidences weightedIncidences
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _e : E, (B : ℝ) * M := by
      apply sum_le_sum
      intro e _
      exact (weightedIncidences_le_card w (fun i p => test i e p) p M hw).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hB e) hM)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]

omit [NeZero n] in
theorem paletteBatchIncidences_row_cap (w : I → ℝ) (M : ℝ) (hw : ∀ i, w i ≤ M)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (p : ZMod n × ZMod n × ZMod n)
    (B : ℕ) (hB : ∀ i, let _ := Classical.propDecidable
      ((univ : Finset E).filter (fun e => test i e p)).card ≤ B)
    (hM : 0 ≤ M) :
    paletteBatchIncidences w test p ≤ (Fintype.card I : ℝ) * B * M := by
  classical
  unfold paletteBatchIncidences weightedIncidences
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : I, (B : ℝ) * M := by
      apply sum_le_sum
      intro i _
      exact (weightedIncidences_le_card (fun _ : E => w i) (test i) p M (fun _ => hw i)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hB i) hM)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]

end Lax902677Proofs.Compact

end

/-! ## Palette Incidence Bounds -/

section

/-! Mean and pointwise bounds for one block of a weighted incidence score. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {I E : Type*} [DecidableEq I] [DecidableEq E]
variable {n : ℕ} [NeZero n]

theorem paletteIncidenceScore_nonnegative (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (test : I → E → Prop) :
    0 ≤ paletteIncidenceScore types observations weight test := by
  classical
  unfold paletteIncidenceScore
  exact sum_nonneg (fun i _ => sum_nonneg (fun e _ => by split_ifs <;> first | exact hWeight i | rfl))

theorem paletteIncidenceScore_expect_le (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (test : I → E → ZMod n × ZMod n × ZMod n → Prop) (d : ZMod n) (S : Finset (ZMod n))
    (hProbe : ∀ i ∈ types, ∀ e ∈ observations, ∃ probe : PalettePairProbe n,
      ∀ p, test i e p → probe.value d p ∈ S)
    (law : FiniteLaw (ZMod n × ZMod n × ZMod n)) (K : ℝ) (hK : 0 ≤ K)
    (hDom : ∀ f : ZMod n × ZMod n × ZMod n → ℝ, (∀ p, 0 ≤ f p) → law.expect f ≤
      K * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) :
    law.expect (fun p => paletteIncidenceScore types observations weight (fun i e => test i e p)) ≤
      (K * (2 * S.card / n)) * observations.card * ∑ i ∈ types, weight i := by
  classical
  let probeTest (q : types × observations) p := test q.1.val q.2.val p
  have hFun : (fun p => paletteIncidenceScore types observations weight (fun i e => test i e p)) =
      weightedIncidences (fun q : types × observations => weight q.1.val) probeTest := by
    funext p
    simp only [paletteIncidenceScore, weightedIncidences, Fintype.sum_prod_type, probeTest]
    rw [← attach_eq_univ, ← types.sum_attach
      (fun i => ∑ e ∈ observations, if test i e p then weight i else 0)]
    apply sum_congr rfl
    intro i _
    rw [← attach_eq_univ]
    exact (observations.sum_attach (fun e => if test i.val e p then weight i.val else 0)).symm
  rw [hFun]
  refine (expect_weightedIncidences_le law _ probeTest (fun _ => K * (2 * S.card / n))
    (fun x => hWeight x.1.val) (fun x => ?_)).trans_eq ?_
  · obtain ⟨probe, h⟩ := hProbe x.1.val x.1.property x.2.val x.2.property
    exact (law.probability_mono h).trans (probe.probability_hit_factor_le d S law K hK hDom)
  · simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [← mul_sum, ← sum_mul, ← attach_eq_univ, types.sum_attach weight]
    ring

theorem paletteIncidenceScore_row_le (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (test : I → E → Prop) {B : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hRows : ∀ i ∈ types, let _ := Classical.propDecidable
      (observations.filter (test i)).card ≤ B) :
    paletteIncidenceScore types observations weight test ≤ types.card * B * M := by
  classical
  unfold paletteIncidenceScore
  calc
    _ = ∑ i ∈ types, ∑ e ∈ observations.filter (test i), weight i := by simp only [sum_filter]
    _ ≤ ∑ _ ∈ types, (B : ℝ) * M := by
      apply sum_le_sum
      intro i hi
      refine (sum_le_sum (fun _ _ => hWeight i hi)).trans ?_
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hRows i hi) hM
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem paletteIncidenceScore_column_le (types : Finset I) (observations : Finset E)
    (weight : I → ℝ) (test : I → E → Prop) {B : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hColumns : ∀ e ∈ observations, let _ := Classical.propDecidable
      (types.filter (fun i => test i e)).card ≤ B) :
    paletteIncidenceScore types observations weight test ≤ observations.card * B * M := by
  classical
  unfold paletteIncidenceScore
  rw [sum_comm]
  calc
    _ = ∑ e ∈ observations, ∑ i ∈ types.filter (fun i => test i e), weight i := by simp only [sum_filter]
    _ ≤ ∑ _ ∈ observations, (B : ℝ) * M := by
      apply sum_le_sum
      intro e he
      refine (sum_le_sum (fun i hi => hWeight i (mem_filter.mp hi).1)).trans ?_
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hColumns e he) hM
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- The total estimated mean only counts each type and observation pair once. -/
theorem sum_incidence_batch_masses (known newTypes : ℕ → Finset I) (seen newObs : ℕ → Finset E)
    (hZeroTypes : known 0 = ∅) (hZeroObs : seen 0 = ∅)
    (hTypes : ∀ j, known (j + 1) = known j ∪ newTypes j)
    (hObs : ∀ j, seen (j + 1) = seen j ∪ newObs j)
    (hTypeDisj : ∀ j, Disjoint (known j) (newTypes j)) (hObsDisj : ∀ j, Disjoint (seen j) (newObs j))
    (weight : I → ℝ) (k : ℕ) :
    (∑ j ∈ range k,
      (((newObs j).card : ℝ) * (∑ i ∈ known j, weight i) +
        ((seen j).card : ℝ) * (∑ i ∈ newTypes j, weight i) +
        ((newObs j).card : ℝ) * (∑ i ∈ newTypes j, weight i))) =
      ((seen k).card : ℝ) * ∑ i ∈ known k, weight i := by
  induction k with
  | zero => simp [hZeroTypes, hZeroObs]
  | succ k ih =>
    rw [sum_range_succ, ih, hTypes k, hObs k, sum_union (hTypeDisj k),
      card_union_of_disjoint (hObsDisj k)]
    push_cast
    ring

theorem filter_card_le_probe_intersection {G : Type*} [DecidableEq G]
    (sites : Finset I) (label : I → G) (hLabel : Set.InjOn label sites)
    (probe : Finset G) (test : I → Prop) [DecidablePred test]
    (hTest : ∀ i ∈ sites, test i → label i ∈ probe) :
    (sites.filter test).card ≤ (sites.image label ∩ probe).card := by
  have hInj : Set.InjOn label (sites.filter test) := hLabel.mono (by
    intro i hi
    exact (mem_filter.mp hi).1)
  rw [← card_image_of_injOn hInj]
  apply card_le_card
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨hSite, hHit⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨mem_image_of_mem _ hSite, hTest i hSite hHit⟩

end Lax902677Proofs.Compact

end
