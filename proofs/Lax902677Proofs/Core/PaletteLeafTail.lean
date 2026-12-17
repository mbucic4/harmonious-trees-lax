import Lax902677Proofs.Core.AdaptiveTail
import Lax902677Proofs.Core.PaletteBuildCatalogue
import Lax902677Proofs.Core.PaletteColourBalance
import Lax902677Proofs.Core.PaletteCycleShapes
import Lax902677Proofs.Core.PaletteIncidenceSums
import Lax902677Proofs.Core.PaletteMissingBudget
import Lax902677Proofs.Core.PaletteProbeScales
import Lax902677Proofs.Core.PaletteRepeatSurvival
import Lax902677Proofs.Core.Segments
import Lax902677Proofs.TradePlacement

/-! ## Palette Incidence -/

section

/-! Counting the incidences of one trade segment with a fixed path segment. -/

namespace Lax902677Proofs.Compact

open Finset TradePlacement

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem add_mem_shiftSegment_iff {r : ℕ} {x a b h : G} :
    x + a ∈ shiftSegment r b h ↔ x ∈ shiftSegment r (b - a) h := by
  simp only [shiftSegment, mem_image]
  constructor <;> rintro ⟨j, hj, he⟩ <;> refine ⟨j, hj, ?_⟩
  · calc
      _ = b + j • h - a := by abel
      _ = _ := by rw [he, add_sub_cancel_right]
  · calc
      _ = (b - a + j • h) + a := by abel
      _ = _ := by rw [he]

/-- A label which participates in an incidence must lie in a segment-difference set,
and contributes at most one hit when the increments pass the intersection test. -/
theorem trade_segment_incidence_le_of_intersection (r : ℕ) (x y h step : G) (labels sites : Finset G)
    (hSites : sites ⊆ shiftSegment r x h)
    (hIntersection : ∀ a, (shiftSegment r x h ∩ shiftSegment r a step).card ≤ 1)
    (μ : G → ℝ) {M : ℝ} (hNonneg : ∀ a, 0 ≤ μ a) (hWeight : ∀ a ∈ labels, μ a ≤ M) :
    (∑ a ∈ labels, μ a * ((sites.filter fun z => z + a ∈ shiftSegment r y step).card : ℝ)) ≤
      M * ((labels ∩ badShifts (shiftSegment r x h) (shiftSegment r y step)).card : ℝ) := by
  classical
  let T := shiftSegment r x h
  let S := shiftSegment r y step
  let D := badShifts T S
  let hits (a : G) := sites.filter (fun z => z + a ∈ S)
  have hCard (a : G) : (hits a).card ≤ 1 := by
    apply (card_le_card (t := T ∩ shiftSegment r (y - a) step) ?_).trans
      (hIntersection (y - a))
    intro z hz
    obtain ⟨hSite, hPath⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨hSites hSite, add_mem_shiftSegment_iff.mp hPath⟩
  have hEmpty (a : G) (ha : a ∉ D) : hits a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hSite, hPath⟩ := mem_filter.mp hz
    exact ha (mem_image.mpr ⟨(z + a, z), mem_product.mpr ⟨hPath, hSites hSite⟩, by dsimp; abel⟩)
  change (∑ a ∈ labels, μ a * ((hits a).card : ℝ)) ≤ M * ((labels ∩ D).card : ℝ)
  calc
    _ = ∑ a ∈ labels ∩ D, μ a * ((hits a).card : ℝ) := by
      apply (sum_subset inter_subset_left ?_).symm
      intro a ha haD
      have hNot : a ∉ D := fun h => haD (mem_inter.mpr ⟨ha, h⟩)
      simp [hEmpty a hNot]
    _ ≤ ∑ _a ∈ labels ∩ D, M := by
      apply sum_le_sum
      intro a ha
      have hOne : ((hits a).card : ℝ) ≤ 1 := by exact_mod_cast hCard a
      have hBound := mul_le_mul_of_nonneg_left hOne (hNonneg a)
      rw [mul_one] at hBound
      exact hBound.trans (hWeight a (mem_inter.mp ha).1)
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

theorem trade_segment_incidence_le (r : ℕ) (x y h step : G) (labels sites : Finset G)
    (hSites : sites ⊆ shiftSegment r x h)
    (hAvoid : ∀ j : ℕ, 1 ≤ j → j ≤ r → ∀ k : ℤ, -(r : ℤ) ≤ k → k ≤ r → j • h ≠ k • step)
    (μ : G → ℝ) {M : ℝ} (hNonneg : ∀ a, 0 ≤ μ a) (hWeight : ∀ a ∈ labels, μ a ≤ M) :
    (∑ a ∈ labels, μ a * ((sites.filter fun z => z + a ∈ shiftSegment r y step).card : ℝ)) ≤
      M * ((labels ∩ badShifts (shiftSegment r x h) (shiftSegment r y step)).card : ℝ) :=
  trade_segment_incidence_le_of_intersection r x y h step labels sites hSites
    (fun a => shift_segments_intersect_at_most_once r x a h step hAvoid) μ hNonneg hWeight

theorem covered_trade_incidence_le {J : Type*} [Fintype J]
    (r : ℕ) (centre step : G) (base increment : J → G) (labels sites : Finset G)
    (hCover : sites ⊆ univ.biUnion (fun j => shiftSegment r (base j) (increment j)))
    (hIntersection : ∀ j a, (shiftSegment r (base j) (increment j) ∩ shiftSegment r a step).card ≤ 1)
    (μ : G → ℝ) {M B : ℝ} (hNonneg : ∀ a, 0 ≤ μ a) (hWeight : ∀ a ∈ labels, μ a ≤ M)
    (hM : 0 ≤ M)
    (hProbe : ∀ j, ((labels ∩ badShifts (shiftSegment r (base j) (increment j))
      (shiftSegment r centre step)).card : ℝ) ≤ B) :
    (∑ a ∈ labels, μ a * ((sites.filter (fun z => z + a ∈ shiftSegment r centre step)).card : ℝ)) ≤
      (Fintype.card J : ℝ) * M * B := by
  classical
  let localSites (j : J) := sites ∩ shiftSegment r (base j) (increment j)
  let hits (s : Finset G) (a : G) := s.filter (fun z => z + a ∈ shiftSegment r centre step)
  have hLocal (a : G) : (hits sites a).card ≤ ∑ j, (hits (localSites j) a).card := by
    apply (card_le_card (t := univ.biUnion (fun j => hits (localSites j) a)) ?_).trans card_biUnion_le
    intro z hz
    obtain ⟨hSite, hTest⟩ := mem_filter.mp hz
    obtain ⟨j, hj, hIn⟩ := mem_biUnion.mp (hCover hSite)
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_inter.mpr ⟨hSite, hIn⟩, hTest⟩⟩
  change (∑ a ∈ labels, μ a * ((hits sites a).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ a ∈ labels, μ a * (∑ j, ((hits (localSites j) a).card : ℝ)) :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hLocal a) (hNonneg a))
    _ = ∑ j, ∑ a ∈ labels, μ a * ((hits (localSites j) a).card : ℝ) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _j : J, M * B := by
      apply sum_le_sum
      intro j _
      exact (trade_segment_incidence_le_of_intersection r (base j) centre (increment j) step labels
        (localSites j) inter_subset_right (hIntersection j) μ hNonneg hWeight).trans
          (mul_le_mul_of_nonneg_left (hProbe j) hM)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end Lax902677Proofs.Compact

end

/-! ## Palette Reserve Scores -/

section

/-! Concentrate the weighted probe visits of translated reserve cycles. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact TradePlacement

variable {G I J : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]

noncomputable def weightedShiftVisits (shape : Finset G) (μ : I → ℝ) (probe : I → Finset G) (z : G) : ℝ :=
  ∑ i, μ i * ((translated shape z ∩ probe i).card : ℝ)

theorem weightedShiftVisits_mean_le (shape : Finset G) (μ : I → ℝ) (probe : I → Finset G)
    (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) (B : ℕ) (hProbe : ∀ i, (probe i).card ≤ B)
    (law : FiniteLaw G)
    (hDom : ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → law.expect f ≤ 2 * (FiniteLaw.uniform G).expect f) :
    law.expect (weightedShiftVisits shape μ probe) ≤ 2 * (shape.card : ℝ) * B / Fintype.card G := by
  classical
  have hCost (z : G) : 0 ≤ weightedShiftVisits shape μ probe z :=
    sum_nonneg (fun i _ => mul_nonneg (hμ₀ i) (Nat.cast_nonneg _))
  have hMean : (FiniteLaw.uniform G).expect (weightedShiftVisits shape μ probe) ≤
      (shape.card : ℝ) * B / Fintype.card G := by
    unfold FiniteLaw.expect weightedShiftVisits
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i, μ i * (FiniteLaw.uniform G).expect (fun z => ((translated (shape) z ∩ probe i).card : ℝ)) := by
        apply sum_congr rfl
        intro i _
        rw [FiniteLaw.expect, mul_sum]
        exact sum_congr rfl (fun z _ => by ring)
      _ ≤ ∑ i, μ i * ((shape.card : ℝ) * B / Fintype.card G) := by
        apply sum_le_sum
        intro i _
        rw [translated_visit_mean]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hProbe i) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (hμ₀ i)
      _ = _ := by rw [← sum_mul, hμ, one_mul]
  exact ((hDom _ hCost).trans (mul_le_mul_of_nonneg_left hMean (by norm_num))).trans_eq (by ring)

theorem exists_reserve_with_weighted_probes {C : Type*} [Fintype C]
    (initial : J → Finset G) (shape : ℕ → J → Finset G) (k : ℕ)
    (hBudget : ∀ n < k, 2 * (∑ j, (shape n j).card * ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤
      Fintype.card G)
    (μ : I → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1)
    (side : C → J) (probe : C → I → Finset G) (B : C → ℕ) (hSize : ∀ c i, (probe c i).card ≤ B c)
    (H : C → ℝ) (hH : ∀ c, 0 < H c)
    (hCap : ∀ c n z, weightedShiftVisits (shape n (side c)) μ (probe c) z ≤ H c)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (b : C → ℝ) (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ history : Fin k → G, legalReserveHistory initial shape k history ∧ ∀ c,
      historyScore (fun n _ => weightedShiftVisits (shape n (side c)) μ (probe c)) k history <
        w * (∑ n ∈ range k, 2 * ((shape n (side c)).card : ℝ) * B c / Fintype.card G) +
          b c * H c / Real.log w := by
  classical
  obtain ⟨next, hDom, hLegal⟩ := exists_reserve_history_law initial shape k hBudget
  obtain ⟨history, hPath, hProbe⟩ := exists_history_palette_bounds_varying next
    (fun c n _ => weightedShiftVisits (shape n (side c)) μ (probe c))
    (fun c n => 2 * ((shape n (side c)).card : ℝ) * B c / Fintype.card G) H hH hw hLog
    (fun c n _ z => ⟨sum_nonneg (fun i _ => mul_nonneg (hμ₀ i) (Nat.cast_nonneg _)), hCap c n z⟩)
    (fun c n history => weightedShiftVisits_mean_le (shape n (side c)) μ (probe c) hμ₀ hμ (B c)
      (hSize c) (next n history) (hDom n history))
    (fun _ _ => by positivity) k b hFail
  exact ⟨history, hLegal k le_rfl history hPath, hProbe⟩

noncomputable def weightedSiteProbe (μ : I → ℝ) (probe : I → Finset G) (sites : Finset G) : ℝ :=
  ∑ i, μ i * ((sites ∩ probe i).card : ℝ)

omit [Fintype G] [Fintype J] in
theorem reserveSites_probe_le_history (initial : J → Finset G) (shape : ℕ → J → Finset G)
    (side : J) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (probe : I → Finset G) (k : ℕ) (history : Fin k → G) :
    weightedSiteProbe μ probe (reserveSites initial shape k history side) ≤
      weightedSiteProbe μ probe (initial side) +
        historyScore (fun n _ => weightedShiftVisits (shape n side) μ probe) k history := by
  classical
  induction k with
  | zero => simp [reserveSites, historyScore]
  | succ k ih =>
    let old := reserveSites initial shape k (Fin.init history) side
    let z := history (Fin.last k)
    let placed := translated (shape k side) z
    change weightedSiteProbe μ probe (old ∪ placed) ≤
      weightedSiteProbe μ probe (initial side) +
        (historyScore (fun n _ => weightedShiftVisits (shape n side) μ probe) k (Fin.init history) +
          weightedShiftVisits (shape k side) μ probe z)
    have hStep : weightedSiteProbe μ probe (old ∪ placed) ≤
        weightedSiteProbe μ probe old + weightedShiftVisits (shape k side) μ probe z := by
      simp only [weightedSiteProbe, weightedShiftVisits, ← sum_add_distrib, ← mul_add]
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hμ i)
      rw [show (old ∪ placed) ∩ probe i = (old ∩ probe i) ∪ (placed ∩ probe i) from union_inter_distrib_right ..]
      exact_mod_cast card_union_le (old ∩ probe i) (placed ∩ probe i)
    exact (hStep.trans (add_le_add (ih (Fin.init history)) le_rfl)).trans_eq (add_assoc ..)

end Lax902677Proofs.Compact

end

/-! ## Palette Reserve Segments -/

section

/-! A bounded segment cover controls every translated placement increment. -/

namespace Lax902677Proofs.Compact

open Finset TradePlacement

variable {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G]

def translatedSegmentProbe (segment : Finset G) (shift : I → G) (i : I) : Finset G :=
  translated segment (-shift i)

theorem translatedSegmentProbe_card (segment : Finset G) (shift : I → G) (i : I) :
    (translatedSegmentProbe segment shift i).card = segment.card :=
  card_translated segment (-shift i)

theorem weightedShiftVisits_segment_le [Nonempty I] (r : ℕ) (centre step : G)
    (shape : Finset G) (z : G) (shift : I → G) (hShift : Function.Injective shift)
    (μ : I → ℝ) {M B : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, 0 ≤ μ i) (hμM : ∀ i, μ i ≤ M)
    (cover : List (G × G))
    (hCover : ∀ s ∈ shape, ∃ p ∈ cover, s ∈ shiftSegment r p.1 p.2)
    (hIntersection : ∀ p ∈ cover, ∀ a b, (shiftSegment r a p.2 ∩ shiftSegment r b step).card ≤ 1)
    (hProbes : ∀ p ∈ cover,
      ((((univ : Finset I).image shift) ∩ badShifts (shiftSegment r (p.1 + z) p.2)
        (shiftSegment r centre step)).card : ℝ) ≤ B) :
    weightedShiftVisits shape μ (translatedSegmentProbe (shiftSegment r centre step) shift) z ≤
      cover.length * M * B := by
  classical
  let J := Fin cover.length
  let base (j : J) := (cover.get j).1 + z
  let increment (j : J) := (cover.get j).2
  let sites := translated shape z
  let labels := (univ : Finset I).image shift
  let weight (a : G) := μ (Function.invFun shift a)
  let S := shiftSegment r centre step
  have hCover' : sites ⊆ univ.biUnion (fun j : J => shiftSegment r (base j) (increment j)) := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    obtain ⟨p, hp, hm⟩ := hCover y hy
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    obtain ⟨k, hk, he⟩ := mem_image.mp hm
    refine mem_biUnion.mpr ⟨j, mem_univ _, mem_image.mpr ⟨k, hk, ?_⟩⟩
    simp only [base, increment, hj, ← he]
    abel
  have hInter' (j : J) (a : G) : (shiftSegment r (base j) (increment j) ∩ shiftSegment r a step).card ≤ 1 :=
    hIntersection (cover.get j) (List.get_mem _ _) _ _
  have hProbe' (j : J) :
      ((labels ∩ badShifts (shiftSegment r (base j) (increment j)) (shiftSegment r centre step)).card : ℝ) ≤ B :=
    hProbes (cover.get j) (List.get_mem _ _)
  have hScore := covered_trade_incidence_le r centre step base increment labels sites hCover' hInter'
    weight (fun x => hμ _) (fun x _ => hμM _) hM hProbe'
  have hSet (i : I) :
      sites ∩ translatedSegmentProbe S shift i = sites.filter (fun y => y + shift i ∈ S) := by
    ext y
    simp only [mem_inter, translatedSegmentProbe, translated, mem_image, mem_filter]
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨hy, by simpa only [add_assoc, neg_add_cancel, add_zero]⟩
    · rintro ⟨hy, hx⟩
      exact ⟨hy, y + shift i, hx, by simp⟩
  change (∑ i, μ i * ((sites ∩ translatedSegmentProbe S shift i).card : ℝ)) ≤ _
  simp_rw [hSet]
  rw [show (∑ i : I, μ i * ((sites.filter fun y => y + shift i ∈ S).card : ℝ)) =
      ∑ a ∈ labels, weight a * ((sites.filter fun y => y + a ∈ S).card : ℝ) from by
        rw [show labels = (univ : Finset I).image shift from rfl, sum_image hShift.injOn]
        apply sum_congr rfl
        intro i _
        simp only [weight, Function.leftInverse_invFun hShift i]]
  simpa only [J, Fintype.card_fin] using hScore

end Lax902677Proofs.Compact

end

/-! ## Palette Deletion Union -/

section

/-! Pass from the preliminary deletions and new reserve visits to the final segment deficits. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades TradePlacement

variable {I G : Type*} [Fintype I] [AddCommGroup G] [DecidableEq G] {n : ℕ} [NeZero n]

theorem mem_translatedSegmentProbe (S : Finset G) (shift : I → G) (i : I) (y : G) :
    y ∈ translatedSegmentProbe S shift i ↔ y + shift i ∈ S := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simpa only [add_assoc, neg_add_cancel, add_zero] using hx
  · exact fun h => mem_image.mpr ⟨y + shift i,h,by simp⟩

theorem weightedSiteProbe_mono (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (probe : I → Finset G) {s t : Finset G} (h : s ⊆ t) :
    weightedSiteProbe μ probe s ≤ weightedSiteProbe μ probe t := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (inter_subset_inter h (Subset.refl _)))) (hμ i)

theorem placed_entry_probe_le_history {N : ℕ} (cycles : Fin N → List (Edge I G))
    (history : Fin N → G) (side : Bool) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (probe : I → Finset G) :
    weightedSiteProbe μ probe ((placedPaletteEntries cycles history).map (paletteEntrySite side)).toFinset ≤
      historyScore (fun k _ => weightedShiftVisits (reserveCycleShapes cycles k side) μ probe) N history := by
  let empty : Bool → Finset G := fun _ => ∅
  have h := weightedSiteProbe_mono μ hμ probe (reserveCycleShapes_sites cycles history empty side)
  refine (h.trans (reserveSites_probe_le_history empty (reserveCycleShapes cycles) side μ hμ probe
    N history)).trans_eq ?_
  rw [show weightedSiteProbe μ probe (empty side) = 0 by simp [weightedSiteProbe,empty],zero_add]

private theorem deleted_compl_eq (s : Finset (ZMod n)) :
    deletedSiteIndicator (univ \ s) = (fun x => if x ∈ s then 1 else 0) := by
  funext x
  by_cases h : x ∈ s <;> simp [deletedSiteIndicator,h]

theorem palette_row_union_le (shift : I → ZMod n) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (S A B rows cols : Finset (ZMod n)) :
    (∑ x ∈ S, if x ∈ univ \ (A ∪ rows) then
      shiftAverage shift μ (deletedSiteIndicator (univ \ (B ∪ cols))) x else 0) ≤
    (∑ x ∈ S, if x ∈ A then 0 else shiftAverage shift μ (fun y => if y ∈ B then 1 else 0) x) +
      weightedSiteProbe μ (translatedSegmentProbe S (fun i => -shift i)) cols := by
  classical
  rw [deleted_compl_eq]
  simp only [mem_sdiff,mem_univ,true_and,ite_not]
  rw [row_segment_incidence_sum, row_segment_incidence_sum, weightedSiteProbe, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ i)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y hy
  obtain ⟨hm,hS,ha⟩ := mem_filter.mp hy
  rcases mem_union.mp hm with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨h,hS,fun hx => ha (mem_union_left _ hx)⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨h,(mem_translatedSegmentProbe ..).mpr
      (by simpa only [sub_eq_add_neg] using hS)⟩)

theorem palette_column_union_le (shift : I → ZMod n) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (S A rows : Finset (ZMod n)) :
    (∑ y ∈ S, shiftAverage (fun i => -shift i) μ (deletedSiteIndicator (univ \ (A ∪ rows))) y) ≤
    (∑ y ∈ S, shiftAverage (fun i => -shift i) μ (fun x => if x ∈ A then 1 else 0) y) +
      weightedSiteProbe μ (translatedSegmentProbe S shift) rows := by
  classical
  rw [deleted_compl_eq, column_segment_incidence_sum, column_segment_incidence_sum,
    weightedSiteProbe, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ i)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hm,hS⟩ := mem_filter.mp hx
  rcases mem_union.mp hm with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨h,hS⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨h,(mem_translatedSegmentProbe ..).mpr hS⟩)

end Lax902677Proofs.Compact

end

/-! ## Palette Reserve Tail -/

section

/-! Simultaneously bound the incidences caused by translating all the reserve cycles. -/

namespace Lax902677Proofs.Compact

open Finset TradePlacement

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n D r : ℕ} [NeZero n]

abbrev PaletteSegmentTest (n D : ℕ) := Bool × Fin D × ZMod n

def paletteSegmentAt (n r : ℕ) (j : Fin D) (x : ZMod n) : Finset (ZMod n) :=
  shiftSegment r x ((r ^ j.val : ℕ) : ZMod n)

def paletteProbeShift (shift : I → ZMod n) (side : Bool) (i : I) : ZMod n :=
  if side then -shift i else shift i

theorem paletteProbeShift_injective (shift : I → ZMod n) (hi : Function.Injective shift)
    (side : Bool) : Function.Injective (paletteProbeShift shift side) := by
  cases side
  · exact hi
  · exact neg_injective.comp hi

theorem palette_segment_test_card :
    Fintype.card (PaletteSegmentTest n D) ≤ 2 * D * n ^ 2 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [PaletteSegmentTest, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    ZMod.card, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem palette_shift_probe_bound (shift : I → ZMod n) {B : ℝ}
    (h : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (h' x y : ZMod n) :
    (((univ : Finset I).image (paletteProbeShift shift side) ∩
      badShifts (shiftSegment r x h') (paletteSegmentAt n r j y)).card : ℝ) ≤ B := by
  unfold paletteSegmentAt
  rw [badShifts_shiftSegment]
  cases side
  · exact h j h' (y-x)
  · let S := paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h' (y-x)
    let negative := (univ : Finset I).image (paletteProbeShift shift true)
    have hSub : (negative ∩ S).image (fun a => -a) ⊆
        (univ : Finset I).image shift ∩ S.image (fun a => -a) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨hn,hs⟩ := mem_inter.mp hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,by simp [paletteProbeShift]⟩,mem_image_of_mem _ hs⟩
    have hCard := card_le_card hSub
    rw [card_image_of_injective _ neg_injective] at hCard
    change ((negative ∩ S).card : ℝ) ≤ B
    refine (Nat.cast_le.mpr hCard).trans ?_
    dsimp only [S]
    rw [paletteDifferenceProbe_negate]
    exact h j h' _

noncomputable def paletteReserveBound (n D r : ℕ) (w B M : ℝ) :=
  w * (2 * ((n : ℝ) / w ^ 21) * (r + 1) / n) +
    (4 * Real.log (n : ℝ)) * ((8 * (D : ℝ) + 8) * M * B) / Real.log w

namespace PaletteReserveList

variable {shift : I → ZMod n} {q : I → ℕ} {w : ℝ} (R : PaletteReserveList shift q D r w)

theorem weighted_probe_cap (hShift : Function.Injective shift) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hWeight : ∀ i, μ i ≤ M)
    (hOccupancy : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (x : ZMod n) (k : ℕ) (z : ZMod n) :
    weightedShiftVisits (reserveCycleShapes R.cycles k side) μ
      (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side)) z ≤
      (8 * (D : ℝ) + 8) * M * B := by
  obtain ⟨cover,hLen,hGood,hCover⟩ := R.shapes_cover k side
  refine (weightedShiftVisits_segment_le r x ((r ^ j.val : ℕ) : ZMod n)
    (reserveCycleShapes R.cycles k side) z _ (paletteProbeShift_injective shift hShift side)
    μ hM hμ hWeight cover hCover (fun p hp => hGood p hp j)
      (fun p _ => palette_shift_probe_bound shift hOccupancy side j p.2 _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) hM) hB

set_option maxHeartbeats 550000 in
theorem exists_good_translation (initial : Bool → Finset (ZMod n)) {b : ℕ}
    (hInitial : ∀ j, (initial j).card ≤ b) (hw : 3 ≤ w)
    (hb : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36) (hR : (r : ℝ) ≤ 2 * w)
    (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w) (hSum : ∑ i, q i ≤ n)
    (hLog : 1 ≤ Real.log w) (hn : 2 * D < n ^ 2)
    (hShift : Function.Injective shift) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    {M B : ℝ} (hM : 0 < M) (hB : 0 < B) (hWeight : ∀ i, μ i ≤ M)
    (hOccupancy : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B) :
    ∃ history : Fin R.size → ZMod n, legalReserveHistory initial (reserveCycleShapes R.cycles) R.size history ∧
      ∀ side (j : Fin D) (x : ZMod n),
        weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
          ((placedPaletteEntries R.cycles history).map (paletteEntrySite side)).toFinset ≤
        paletteReserveBound n D r w B M := by
  classical
  let shape := reserveCycleShapes R.cycles
  let probe (c : PaletteSegmentTest n D) :=
    translatedSegmentProbe (paletteSegmentAt n r c.2.1 c.2.2) (paletteProbeShift shift c.1)
  let H := (8 * (D : ℝ) + 8) * M * B
  have hw₀ : 0 < w := by linarith
  have hn₀ : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hFail : (∑ _ : PaletteSegmentTest n D, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
    refine (palette_probe_failure_bound hn₀ palette_segment_test_card).trans_lt ?_
    exact (div_lt_one (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by exact_mod_cast hn)
  obtain ⟨history, hLegal, hTail⟩ := exists_reserve_with_weighted_probes initial shape R.size
    (R.placement_budget initial hInitial hw hb hR hLarge hSum)
    μ hμ hTotal Prod.fst probe (fun _ => r + 1)
    (fun c i => (translatedSegmentProbe_card _ _ i).le.trans (shiftSegment_card_le _ _ _))
    (fun _ => H) (fun _ => by dsimp only [H]; positivity)
    (fun c k z => R.weighted_probe_cap hShift μ hμ hM.le hB.le hWeight hOccupancy c.1 c.2.1 c.2.2 k z)
    hw₀ hLog (fun _ => 4 * Real.log (n : ℝ)) hFail
  refine ⟨history,hLegal,fun side j x => ?_⟩
  have hBound := placed_entry_probe_le_history R.cycles history side μ hμ (probe (side,j,x))
  refine (hBound.trans (hTail (side,j,x)).le).trans ?_
  have hCard : ((∑ k ∈ range R.size, (shape k side).card : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 21 := by
    rw [show shape = reserveCycleShapes R.cycles from rfl,
      reserveCycleShapes_card R.cycles history (fun k => (R.placed_trade history k).1)]
    exact palette_reserve_length_le _ q hw₀ hSum (R.quota history)
  rw [Nat.cast_sum] at hCard
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hw₀.le
  rw [← sum_div, ← sum_mul, ← mul_sum, ZMod.card, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hCard (by norm_num)) (by positivity)) hnR.le

end PaletteReserveList

end Lax902677Proofs.Compact

end

/-! ## Palette Missing Step -/

section

/-! Complete the last nonleaf and carry its reserved colour to subsequent batches. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [DecidableEq G]

theorem rainbowOn_insert_of_fresh (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → G) (hRainbow : RainbowOn T sites label) {v : V} (hv : v ∉ sites) (z : G)
    (hLabel : z ∉ sites.image label)
    (hEdge : ∀ x ∈ sites, T.Adj v x → z + label x ∉ batchOldColours T sites label) :
    RainbowOn T (insert v sites) (Function.update label v z) := by
  classical
  let f := Function.update label v z
  have hAtV : f v = z := Function.update_self ..
  have hOld {x : V} (hx : x ∈ sites) : f x = label x := by
    have hne : x ≠ v := fun he => hv (he ▸ hx)
    exact Function.update_of_ne hne _ _
  have hNe {x : V} (hx : x ∈ sites) : z ≠ label x := fun h =>
    hLabel (mem_image.mpr ⟨x, hx, h.symm⟩)
  constructor
  · intro a ha b hb he
    change a ∈ insert v sites at ha
    change b ∈ insert v sites at hb
    change f a = f b at he
    rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
    · exact ha.trans hb.symm
    · subst a
      exact (hNe hb ((hAtV.symm.trans he).trans (hOld hb))).elim
    · subst b
      exact (hNe ha ((hAtV.symm.trans he.symm).trans (hOld ha))).elim
    · exact hRainbow.1 ha hb ((hOld ha).symm.trans (he.trans (hOld hb)))
  · intro a b u w ha hb hu hw hab huw he
    change f a + f b = f u + f w at he
    have hClass {x y : V} (hx : x ∈ insert v sites) (hy : y ∈ insert v sites) (hxy : T.Adj x y) :
        (x ∈ sites ∧ y ∈ sites ∧ f x + f y ∈ batchOldColours T sites label) ∨
        ∃ q ∈ sites, T.Adj v q ∧ s(x, y) = s(v, q) ∧ f x + f y = z + label q := by
      rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
      · subst x
        subst y
        exact (T.loopless.irrefl _ hxy).elim
      · subst x
        exact Or.inr ⟨y, hy, hxy, rfl, by rw [hAtV, hOld hy]⟩
      · subst y
        exact Or.inr ⟨x, hx, hxy.symm, Sym2.eq_swap, by rw [hAtV, hOld hx, add_comm]⟩
      · refine Or.inl ⟨hx, hy, ?_⟩
        rw [hOld hx, hOld hy]
        exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
    rcases hClass ha hb hab with ⟨ha, hb, h₁⟩ | ⟨x, hx, hAdj, h₁, h₁'⟩ <;>
      rcases hClass hu hw huw with ⟨hu, hw, h₂⟩ | ⟨y, hy, hAdy, h₂, h₂'⟩
    · exact hRainbow.2 ha hb hu hw hab huw (by simpa only [hOld ha, hOld hb, hOld hu, hOld hw] using he)
    · exact (hEdge y hy hAdy (h₂' ▸ he ▸ h₁)).elim
    · exact (hEdge x hx hAdj (h₁' ▸ he.symm ▸ h₂)).elim
    · have hEq : x = y := hRainbow.1 hx hy (add_left_cancel (h₁'.symm.trans (he.trans h₂')))
      exact h₁.trans (by rw [hEq]; exact h₂.symm)

theorem batchOldColours_insert (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → G) {v : V} (hv : v ∉ sites) (z : G) :
    batchOldColours T (insert v sites) (Function.update label v z) =
      batchOldColours T sites label ∪ ((sites.filter (T.Adj v)).image (fun x => z + label x)) := by
  classical
  let f := Function.update label v z
  have hAtV : f v = z := Function.update_self ..
  have hOld {x : V} (hx : x ∈ sites) : f x = label x := by
    have hne : x ≠ v := fun he => hv (he ▸ hx)
    exact Function.update_of_ne hne _ _
  ext c
  constructor
  · intro hc
    obtain ⟨⟨x, y⟩, hPair, he⟩ := mem_image.mp hc
    obtain ⟨hMem, hAdj⟩ := mem_filter.mp hPair
    obtain ⟨hx, hy⟩ := mem_product.mp hMem
    change x ∈ insert v sites at hx
    change y ∈ insert v sites at hy
    change T.Adj x y at hAdj
    change f x + f y = c at he
    rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
    · subst x
      subst y
      exact (T.loopless.irrefl _ hAdj).elim
    · subst x
      rw [hAtV, hOld hy] at he
      exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hAdj⟩, he⟩)
    · subst y
      rw [hAtV, hOld hx, add_comm] at he
      exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj.symm⟩, he⟩)
    · rw [hOld hx, hOld hy] at he
      exact mem_union_left _ (mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hAdj⟩, he⟩)
  · intro hc
    rcases mem_union.mp hc with hc | hc
    · obtain ⟨⟨x, y⟩, hPair, he⟩ := mem_image.mp hc
      obtain ⟨hMem, hAdj⟩ := mem_filter.mp hPair
      obtain ⟨hx, hy⟩ := mem_product.mp hMem
      exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_of_mem hx, mem_insert_of_mem hy⟩, hAdj⟩, by
          change f x + f y = c
          rwa [hOld hx, hOld hy]⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      obtain ⟨hx, hAdj⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨(v, x), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_self _ _, mem_insert_of_mem hx⟩, hAdj⟩, by
          change f v + f x = z + label x
          rw [hAtV, hOld hx]⟩

theorem exists_palette_last_nonleaf [Fintype V] {n : ℕ} [NeZero n]
    (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) (label : V → ZMod n)
    (hRainbow : RainbowOn T sites label) {v : V} (hv : v ∉ sites) (hDeg : 1 ≤ T.degree v) :
    let rows := sites.image label
    let colours := batchOldColours T sites label
    let neighbours := (sites.filter (T.Adj v)).image label
    let c := reservedColour T sites 1 label
    let w := T.degree v - 1
    rows.card + neighbours.card * colours.card +
      (colours ∩ affineValues (-(w : ZMod n)) c).card * (n / addOrderOf (-(w : ZMod n))) +
      neighbours.card * (w + 1) < n →
    ∃ z : ZMod n, let f := Function.update label v z
      RainbowOn T (insert v sites) f ∧ reservedColour T (insert v sites) 1 f ∉ batchOldColours T (insert v sites) f := by
  intro rows colours neighbours c w hBudget
  obtain ⟨z, hRows, hRes, hEdges⟩ := exists_palette_missing_label rows colours neighbours c w hBudget
  refine ⟨z, rainbowOn_insert_of_fresh T sites label hRainbow hv z hRows (fun x hx hAdj => ?_), ?_⟩
  · exact (hEdges (label x) (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj⟩, rfl⟩)).1
  · rw [reservedColour_update_missing T sites label hv z, batchOldColours_insert T sites label hv z]
    have hw : (w : ZMod n) = (T.degree v : ZMod n) - 1 := by
      change ((T.degree v - 1 : ℕ) : ZMod n) = _
      rw [Nat.cast_sub hDeg, Nat.cast_one]
    rw [← hw]
    intro hc
    rcases mem_union.mp hc with hc | hc
    · exact hRes hc
    · obtain ⟨x, hx, he⟩ := mem_image.mp hc
      exact (hEdges (label x) (mem_image.mpr ⟨x, hx, rfl⟩)).2 he

end Lax902677Proofs.Compact

end

/-! ## Palette Leaf Exposure -/

section

/-! Expose an inactive leaf and avoid the reserved missing colour. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact TradePlacement

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exists_palette_leaf_law (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → G) (hRainbow : RainbowOn T sites label) {v p : V} (hv : v ∉ sites) (_hp : p ∈ sites)
    (hLeaf : IsLeafAt T v p) (c : G) (hc : c ∉ batchOldColours T sites label)
    (hBudget : 2 * ((sites.image label).card + (insert c (batchOldColours T sites label)).card) ≤ Fintype.card G) :
    ∃ law : FiniteLaw G,
      (∀ z, 0 < law.weight z →
        RainbowOn T (insert v sites) (Function.update label v z) ∧
        c ∉ batchOldColours T (insert v sites) (Function.update label v z)) ∧
      ∀ f : G → ℝ, (∀ z, 0 ≤ f z) → law.expect f ≤ 2 * (FiniteLaw.uniform G).expect f := by
  classical
  let shape (colour : Bool) : Finset G := if colour then {label p} else {0}
  let blocked (colour : Bool) : Finset G := if colour then insert c (batchOldColours T sites label) else sites.image label
  have hCard : 2 * (∑ colour, (shape colour).card * (blocked colour).card) ≤ Fintype.card G := by
    simpa only [Fintype.sum_bool, shape, blocked, ite_true, Bool.false_eq_true, ite_false, card_singleton,
      one_mul, Nat.add_comm] using hBudget
  obtain ⟨law, hSupport, hDom⟩ := exists_legal_shift_law shape blocked hCard
  refine ⟨law, fun z hz => ?_, hDom⟩
  have hRow : z ∉ sites.image label := by
    intro h
    have hIn : z ∈ translated (shape false) z := by simp [shape, translated]
    exact disjoint_left.mp (hSupport z hz false) hIn h
  have hCol : z + label p ∉ insert c (batchOldColours T sites label) := by
    intro h
    have hIn : z + label p ∈ translated (shape true) z := by simp [shape, translated, add_comm]
    exact disjoint_left.mp (hSupport z hz true) hIn h
  have hEdges (x : V) (_ : x ∈ sites) (hx : T.Adj v x) : z + label x ∉ batchOldColours T sites label := by
    rw [hLeaf.2 x hx]
    exact fun hm => hCol (mem_insert_of_mem hm)
  refine ⟨rainbowOn_insert_of_fresh T sites label hRainbow hv z hRow hEdges, ?_⟩
  rw [batchOldColours_insert T sites label hv z]
  intro h
  rcases mem_union.mp h with h | h
  · exact hc h
  · obtain ⟨x, hx, he⟩ := mem_image.mp h
    have hxp := hLeaf.2 x (mem_filter.mp hx).2
    exact hCol (mem_insert.mpr (Or.inl (hxp ▸ he)))

section ReservedColour

variable [Fintype V] {n : ℕ} [NeZero n]

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem reservedColour_inactive_leaf (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → ZMod n) {v p : V} (hv : v ∉ sites) (hLeaf : IsLeafAt T v p) (z : ZMod n) :
    reservedColour T (insert v sites) 1 (Function.update label v z) = reservedColour T sites 1 label := by
  have hDeg : T.degree v = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have he : T.neighborFinset v = {p} := by
      ext x
      exact (T.mem_neighborFinset v x).trans ⟨fun h => mem_singleton.mpr (hLeaf.2 x h),
        fun h => (mem_singleton.mp h).symm ▸ hLeaf.1⟩
    rw [he, card_singleton]
  rw [reservedColour_update_missing T sites label hv z, hDeg, Nat.cast_one, sub_self, zero_mul, sub_zero]

end ReservedColour
end Lax902677Proofs.Compact

end

/-! ## Palette Leaf Schedule -/

section

/-! Label the inactive leaves after the missing colour has been chosen. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def paletteLeafScheduleLabel (initial : V → G) (leaves : List V) : ∀ n, (Fin n → G) → V → G
  | 0, _ => initial
  | n + 1, history =>
    if hn : n < leaves.length then
      Function.update (paletteLeafScheduleLabel initial leaves n (Fin.init history)) leaves[n] (history (Fin.last n))
    else paletteLeafScheduleLabel initial leaves n (Fin.init history)

theorem exists_palette_leaf_schedule_law (T : SimpleGraph V) [DecidableRel T.Adj]
    (prescribed : Finset V) (initial : V → G) (hInitial : RainbowOn T prescribed initial)
    (c : G) (hc : c ∉ batchOldColours T prescribed initial)
    (leaves : List V) (hNodup : leaves.Nodup) (hNew : ∀ v ∈ leaves, v ∉ prescribed)
    (root : V → V) (hLeaf : ∀ v ∈ leaves, IsLeafAt T v (root v) ∧ root v ∈ prescribed)
    (hBudget : ∀ j < leaves.length, ∀ label : V → G,
      let old := prescribed ∪ (leaves.take j).toFinset
      2 * ((old.image label).card + (insert c (batchOldColours T old label)).card) ≤ Fintype.card G) :
    ∃ next : ∀ j, (Fin j → G) → FiniteLaw G,
      (∀ j history f, (∀ x, 0 ≤ f x) → (next j history).expect f ≤ 2 * (FiniteLaw.uniform G).expect f) ∧
      ∀ j ≤ leaves.length, ∀ history, supportedHistory next j history →
        let old := prescribed ∪ (leaves.take j).toFinset
        let label := paletteLeafScheduleLabel initial leaves j history
        RainbowOn T old label ∧ c ∉ batchOldColours T old label := by
  classical
  let old (j : ℕ) := prescribed ∪ (leaves.take j).toFinset
  let label := paletteLeafScheduleLabel initial leaves
  let good (j : ℕ) (history : Fin j → G) :=
    RainbowOn T (old j) (label j history) ∧ c ∉ batchOldColours T (old j) (label j history)
  have hStep (j : ℕ) (hj : j < leaves.length) (history : Fin j → G) (hPast : good j history) := by
    have hLeafMem : leaves[j] ∈ leaves := List.getElem_mem hj
    have hFree : leaves[j] ∉ old j := by
      intro hv
      rcases mem_union.mp hv with hv | hv
      · exact hNew leaves[j] hLeafMem hv
      · have hi := (List.mem_take_iff_idxOf_lt hLeafMem).mp (List.mem_toFinset.mp hv)
        rw [hNodup.idxOf_getElem j hj] at hi
        omega
    exact exists_palette_leaf_law T (old j) (label j history) hPast.1 hFree
      (mem_union_left _ (hLeaf leaves[j] hLeafMem).2) (hLeaf leaves[j] hLeafMem).1
      c hPast.2 (hBudget j hj (label j history))
  choose law hAccept hDom using hStep
  let uni := FiniteLaw.uniform G
  let next (j : ℕ) (history : Fin j → G) : FiniteLaw G :=
    if hj : j < leaves.length then
      if h : good j history then law j hj history h else uni
    else uni
  refine ⟨next, ?_, ?_⟩
  · intro j history f hf
    have hUni : uni.expect f ≤ 2 * uni.expect f := by
      have h := uni.expect_le (f := fun _ => 0) hf
      rw [FiniteLaw.expect_const] at h
      linarith
    unfold next
    split_ifs with hj h
    · exact hDom j hj history h f hf
    · exact hUni
    · exact hUni
  · intro j
    induction j with
    | zero =>
      intro _ history _
      simpa only [List.take_zero, List.toFinset_nil, Finset.union_empty, paletteLeafScheduleLabel]
        using And.intro hInitial hc
    | succ j ih =>
      intro hj history hs
      have hJ : j < leaves.length := by omega
      obtain ⟨hPrefix, hWeight⟩ := hs
      have hPast : good j (Fin.init history) := ih hJ.le (Fin.init history) hPrefix
      have hW : 0 < (law j hJ (Fin.init history) hPast).weight (history (Fin.last j)) := by
        simpa only [next, dif_pos hJ, dif_pos hPast] using hWeight
      have hSites : old (j + 1) = insert leaves[j] (old j) := by
        simp only [old, List.take_succ_eq_append_getElem hJ, List.toFinset_append,
          List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
        rw [← Finset.union_assoc, Finset.union_comm _ {leaves[j]}, Finset.singleton_union]
      have hLab : label (j + 1) history =
          Function.update (label j (Fin.init history)) leaves[j] (history (Fin.last j)) := by
        simp only [label, paletteLeafScheduleLabel, dif_pos hJ]
      have hGood : good (j + 1) history := by
        unfold good
        rw [hSites, hLab]
        exact hAccept j hJ (Fin.init history) hPast (history (Fin.last j)) hW
      exact hGood

end Lax902677Proofs.Compact

end

/-! ## Palette Leaf Sites -/

section

/-! The two deleted sites of an inactive leaf are translates of fixed singletons. -/

namespace Lax902677Proofs.Compact

open Finset TradePlacement

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

def paletteLeafOffset (initial : V → ZMod n) (leaves : List V) (root : V → V) (j : ℕ) (side : Bool) :
    ZMod n :=
  if h : j < leaves.length then if side then initial (root leaves[j]) else 0 else 0

theorem palette_leaf_sites (T : SimpleGraph V) [DecidableRel T.Adj]
    (prescribed : Finset V) (initial : V → ZMod n)
    (leaves : List V) (hNodup : leaves.Nodup) (hNew : ∀ v ∈ leaves, v ∉ prescribed)
    (root : V → V) (hLeaf : ∀ v ∈ leaves, IsLeafAt T v (root v) ∧ root v ∈ prescribed)
    (k : ℕ) (hk : k ≤ leaves.length) (history : Fin k → ZMod n) :
    let sites := prescribed ∪ (leaves.take k).toFinset
    let f := paletteLeafScheduleLabel initial leaves k history
    let extra := reserveSites (fun _ => ∅) (fun j s => {paletteLeafOffset initial leaves root j s}) k history
    (∀ v ∈ prescribed, f v = initial v) ∧
    reservedColour T sites 1 f = reservedColour T prescribed 1 initial ∧
    sites.image f = prescribed.image initial ∪ extra false ∧
    batchOldColours T sites f = batchOldColours T prescribed initial ∪ extra true := by
  classical
  induction k with
  | zero => simp [paletteLeafScheduleLabel, reserveSites]
  | succ j ih =>
    have hj : j < leaves.length := hk
    let old := prescribed ∪ (leaves.take j).toFinset
    let label := paletteLeafScheduleLabel initial leaves j (Fin.init history)
    let extra := reserveSites (fun _ => ∅) (fun k s => {paletteLeafOffset initial leaves root k s})
      j (Fin.init history)
    let v := leaves[j]
    let z := history (Fin.last j)
    have hm : v ∈ leaves := List.getElem_mem hj
    have hFree : v ∉ old := by
      intro hv
      rcases mem_union.mp hv with h | h
      · exact hNew _ hm h
      · have hi := (List.mem_take_iff_idxOf_lt hm).mp (List.mem_toFinset.mp h)
        dsimp only [v] at hi
        rw [hNodup.idxOf_getElem j hj] at hi
        omega
    have hSites : prescribed ∪ (leaves.take (j + 1)).toFinset = insert v old := by
      simp only [old, List.take_succ_eq_append_getElem hj, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      rw [← Finset.union_assoc, Finset.union_comm _ {leaves[j]}, Finset.singleton_union]
    have hLabel : paletteLeafScheduleLabel initial leaves (j + 1) history = Function.update label v z := by
      simp only [paletteLeafScheduleLabel, dif_pos hj] <;> rfl
    obtain ⟨hAt, hC, hRows, hCols⟩ := ih hj.le (Fin.init history)
    have hAgree (x : V) (hx : x ∈ old) : Function.update label v z x = label x :=
      Function.update_of_ne (show x ≠ v from fun he => hFree (he ▸ hx)) _ _
    obtain ⟨hL, hRoot⟩ := hLeaf v hm
    have hOnly : old.filter (T.Adj v) = {root v} := by
      ext x
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => hL.2 _ h.2, fun he => he.symm ▸ ⟨mem_union_left _ hRoot,hL.1⟩⟩
    dsimp only
    rw [hSites, hLabel]
    refine ⟨fun x hx => (hAgree x (mem_union_left _ hx)).trans (hAt x hx), ?_, ?_, ?_⟩
    · exact (reservedColour_inactive_leaf T old label hFree hL z).trans hC
    · have hOld : old.image (Function.update label v z) = prescribed.image initial ∪ extra false :=
        (image_congr hAgree).trans hRows
      rw [image_insert, Function.update_self, hOld]
      simp [extra, reserveSites, translated, paletteLeafOffset, hj, z, ← union_assoc]
    · have hEdge : batchOldColours T old label = batchOldColours T prescribed initial ∪ extra true := hCols
      have hParent : label (root v) = initial (root v) := hAt _ hRoot
      rw [batchOldColours_insert T old label hFree z, hEdge, hOnly, image_singleton, hParent]
      simp [extra, reserveSites, translated, paletteLeafOffset, hj, z, v, ← union_assoc, add_comm]

end Lax902677Proofs.Compact

end

/-! ## Palette Leaf Tail -/

section

/-! Simultaneous incidence tests for both sites of each exposed inactive leaf. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact TradePlacement

variable {I : Type*} [Fintype I] [Nonempty I] {n D r : ℕ} [NeZero n]

noncomputable def paletteLeafBound (n r k : ℕ) (w B M : ℝ) : ℝ :=
  w * (2 * (k : ℝ) * (r + 1) / n) + 4 * Real.log (n : ℝ) * (M * B) / Real.log w

theorem palette_single_visit_le (shift : I → ZMod n) (hShift : Function.Injective shift)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) {M B : ℝ} (hM : 0 ≤ M) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (x a z : ZMod n) :
    weightedShiftVisits {a} μ (translatedSegmentProbe (paletteSegmentAt n r j x)
      (paletteProbeShift shift side)) z ≤ M * B := by
  classical
  refine (weightedShiftVisits_segment_le r x ((r ^ j.val : ℕ) : ZMod n)
    {a} z _ (paletteProbeShift_injective shift hShift side) μ hM hμ hWeight [(a,0)] ?_ ?_
    (fun p _ => palette_shift_probe_bound shift hOcc side j p.2 _ _)).trans_eq (by simp)
  · intro y hy
    rw [mem_singleton] at hy
    refine ⟨(a,0), by simp, ?_⟩
    exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [hy]⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact palette_safe_zero j

set_option maxHeartbeats 650000 in
theorem exists_palette_leaf_history (shift : I → ZMod n) (hShift : Function.Injective shift)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    {M B w : ℝ} (hM : 0 < M) (hB : 0 < B) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hn : 2 * D < n ^ 2)
    (offset : ℕ → Bool → ZMod n) (k : ℕ) (next : ∀ j, (Fin j → ZMod n) → FiniteLaw (ZMod n))
    (hDom : ∀ j history f, (∀ x, 0 ≤ f x) →
      (next j history).expect f ≤ 2 * (FiniteLaw.uniform (ZMod n)).expect f) :
    ∃ hist : Fin k → ZMod n, supportedHistory next k hist ∧
      ∀ side (j : Fin D) x,
        weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
          (reserveSites (fun _ => ∅) (fun t s => {offset t s}) k hist side) ≤
        paletteLeafBound n r k w B M := by
  classical
  let probe (c : PaletteSegmentTest n D) :=
    translatedSegmentProbe (paletteSegmentAt n r c.2.1 c.2.2) (paletteProbeShift shift c.1)
  let shape (t : ℕ) (side : Bool) := ({offset t side} : Finset (ZMod n))
  let inc (c : PaletteSegmentTest n D) (t : ℕ) (_ : Fin t → ZMod n) :=
    weightedShiftVisits (shape t c.1) μ (probe c)
  let mean := 2 * ((r : ℝ) + 1) / n
  have hn₀ := Nat.pos_of_ne_zero (NeZero.ne n)
  have hFail : (∑ _ : PaletteSegmentTest n D, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
    refine (palette_probe_failure_bound hn₀ palette_segment_test_card).trans_lt ?_
    exact (div_lt_one (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by exact_mod_cast hn)
  have hRange (c t h z) : 0 ≤ inc c t h z ∧ inc c t h z ≤ M * B :=
    ⟨sum_nonneg (fun i _ => mul_nonneg (hμ i) (Nat.cast_nonneg _)),
      palette_single_visit_le shift hShift μ hμ hM.le hWeight hOcc c.1 c.2.1 c.2.2 (offset t c.1) z⟩
  have hMean (c t h) : (next t h).expect (inc c t h) ≤ mean := by
    refine (weightedShiftVisits_mean_le (shape t c.1) μ (probe c) hμ hTotal (r+1)
      (fun i => (translatedSegmentProbe_card _ _ i).le.trans (shiftSegment_card_le _ _ _))
      (next t h) (hDom t h)).trans_eq ?_
    simp [shape, ZMod.card, mean]
  obtain ⟨hist,hs,hBound⟩ := exists_history_palette_bounds_varying next inc (fun _ _ => mean)
    (fun _ => M * B) (fun _ => mul_pos hM hB) hw hLog hRange hMean
    (fun _ _ => by unfold mean; positivity) k (fun _ => 4 * Real.log n) hFail
  refine ⟨hist,hs,fun side j x => ?_⟩
  have h := reserveSites_probe_le_history (fun _ => ∅) shape side μ hμ (probe (side,j,x)) k hist
  rw [show weightedSiteProbe μ (probe (side,j,x)) ∅ = 0 by simp [weightedSiteProbe],zero_add] at h
  refine (h.trans (hBound (side,j,x)).le).trans_eq ?_
  simp only [paletteLeafBound, sum_const, card_range, nsmul_eq_mul, mean]
  ring

end Lax902677Proofs.Compact

end
