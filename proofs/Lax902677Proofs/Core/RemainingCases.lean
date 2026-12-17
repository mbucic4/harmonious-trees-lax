import Lax902677Proofs.Core.MarkedPalette
import Lax902677Proofs.Core.OrdinaryHeavy
import Lax902677Proofs.Core.OrdinaryProfile
import Lax902677Proofs.Core.PaletteBudgets
import Lax902677Proofs.Core.PaletteBuildCatalogue
import Lax902677Proofs.Core.PaletteCoreTail
import Lax902677Proofs.Core.PaletteExposure
import Lax902677Proofs.Core.PaletteFinishPreliminary
import Lax902677Proofs.Core.PaletteGroupModel
import Lax902677Proofs.Core.PaletteLeafTail
import Lax902677Proofs.Core.PaletteMissingBudget
import Lax902677Proofs.Core.PaletteProbeScales
import Lax902677Proofs.Core.ReservoirEnvelope

/-! ## Palette Segment Extension -/

section

/-! Accumulate the costs of the missing vertex and inactive leaves in both directions. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact TradePlacement

variable {I : Type*} [Fintype I] {n D r : ℕ} [NeZero n]

structure PaletteSegmentEstimates (shift : I → ZMod n) (μ : I → ℝ) (rows cols : Finset (ZMod n))
    (D r : ℕ) (ε : ℝ) : Prop where
  row : ∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x, if y ∈ rows then 0 else
      shiftAverage shift μ (fun z => if z ∈ cols then 1 else 0) y) ≤ ε
  column : ∀ j : Fin D, ∀ x, (∑ y ∈ paletteSegmentAt n r j x,
      shiftAverage (fun i => -shift i) μ (fun z => if z ∈ rows then 1 else 0) y) ≤ ε

variable {μ : I → ℝ} {shift : I → ZMod n} {rows cols : Finset (ZMod n)} {ε : ℝ}

theorem PaletteSegmentEstimates.extend (h : PaletteSegmentEstimates shift μ rows cols D r ε)
    (hμ : ∀ i, 0 ≤ μ i) (extra : Bool → Finset (ZMod n)) {cost : ℝ}
    (hCost : ∀ side (j : Fin D) x,
      weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
        (extra side) ≤ cost) :
    PaletteSegmentEstimates shift μ (rows ∪ extra false) (cols ∪ extra true) D r (ε + cost) := by
  have hDel (s : Finset (ZMod n)) : deletedSiteIndicator (univ \ s) =
      (fun y => if y ∈ s then 1 else 0) := by
    funext y
    by_cases hy : y ∈ s <;> simp [deletedSiteIndicator,hy]
  constructor
  · intro j x
    have hu := palette_row_union_le shift μ hμ (paletteSegmentAt n r j x) rows cols (extra false) (extra true)
    rw [hDel] at hu
    simp only [mem_sdiff,mem_univ,true_and,ite_not] at hu
    exact hu.trans (add_le_add (h.row j x) (hCost true j x))
  · intro j x
    have hu := palette_column_union_le shift μ hμ (paletteSegmentAt n r j x) rows (extra false)
    rw [hDel] at hu
    exact hu.trans (add_le_add (h.column j x) (hCost false j x))

theorem palette_set_visit_le [Nonempty I] (hShift : Function.Injective shift)
    (hμ : ∀ i, 0 ≤ μ i) {M B : ℝ} (hM : 0 ≤ M) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (side : Bool) (j : Fin D) (x : ZMod n) (s : Finset (ZMod n)) :
    weightedSiteProbe μ (translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side))
      s ≤ s.card * (M * B) := by
  classical
  let probe := translatedSegmentProbe (paletteSegmentAt n r j x) (paletteProbeShift shift side)
  change weightedSiteProbe μ probe s ≤ _
  induction s using Finset.induction_on with
  | empty => simp [weightedSiteProbe]
  | @insert a s ha ih =>
    have hOne : weightedSiteProbe μ probe {a} ≤ M * B := by
      have hh := palette_single_visit_le shift hShift μ hμ hM hWeight hOcc side j x a 0
      simpa only [weightedShiftVisits, translated, image_singleton, add_zero, weightedSiteProbe, probe] using hh
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine le_trans ?_ (add_le_add ih hOne)
    unfold weightedSiteProbe
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (hμ i)
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro y hy
    obtain ⟨hs,hp⟩ := mem_inter.mp hy
    rcases mem_insert.mp hs with he | hs
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton.mpr he,hp⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hs,hp⟩)

theorem PaletteSegmentEstimates.map_group [DecidableEq I] {m : ℕ}
    [Nonempty (Fin D)] [Nonempty (Fin m)] (slot : Fin D × Fin m × Fin 4 ↪ I)
    (h : PaletteSegmentEstimates (shift ∘ slot) (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight
      rows cols D r ε) :
    PaletteSegmentEstimates shift (palettePathTypeLaw slot).weight rows cols D r ε := by
  have hAvg (f : I → ZMod n) (g : ZMod n → ℝ) (x : ZMod n) :
      shiftAverage f (palettePathTypeLaw slot).weight g x =
        shiftAverage (f ∘ slot) (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight g x :=
    FiniteLaw.expect_map _ _ (fun i => g (x + f i))
  constructor
  · intro j x
    simp_rw [hAvg]
    exact h.row j x
  · intro j x
    simp_rw [hAvg]
    exact h.column j x

end Lax902677Proofs.Compact

end

/-! ## Palette Physical Leaves -/

section

/-! Separate inactive leaves for the exposure schedule and identify the remaining physical fibres. -/

namespace Lax902677Proofs.Compact

open Finset ActiveMass

variable {n : ℕ}

noncomputable def palettePrelabelSites (T : SimpleGraph (Fin n)) (w : ℝ) : Finset (Fin n) :=
  univ \ palettePending T w

theorem palette_nonleaves_prelabel (T : SimpleGraph (Fin n)) (w : ℝ) :
    nonleaves T ⊆ palettePrelabelSites T w := by
  intro v hv
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp h
  exact (mem_sdiff.mp hv).2 ((mem_leafVertices T v).mpr ⟨p,(mem_leafSet T).mp hp⟩)

theorem exists_palette_inactive_list (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) (w : ℝ) :
    ∃ (leaves : List (Fin n)) (root : Fin n → Fin n), leaves.Nodup ∧
      (∀ v ∈ leaves, v ∉ nonleaves T) ∧
      (∀ v ∈ leaves, IsLeafAt T v (root v) ∧ root v ∈ nonleaves T) ∧
      nonleaves T ∪ leaves.toFinset = palettePrelabelSites T w ∧
      leaves.length ≤ (palettePrelabelSites T w).card := by
  classical
  let s := palettePrelabelSites T w \ nonleaves T
  have hEach (v : Fin n) : ∃ p, v ∈ s → IsLeafAt T v p ∧ p ∈ nonleaves T := by
    by_cases hv : v ∈ s
    · have hm : v ∈ leafVertices T := by
        by_contra h
        exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
      obtain ⟨p,hp⟩ := (mem_leafVertices T v).mp hm
      have hCount : 0 < leafNeighbourCount T p := by
        rw [← card_leafSet]
        exact card_pos.mpr ⟨v,(mem_leafSet T).mpr hp⟩
      exact ⟨p, fun _ => ⟨hp,parents_subset_nonleaves T hT hn (mem_filter.mpr ⟨mem_univ _,hCount⟩)⟩⟩
    · exact ⟨v,fun h => (hv h).elim⟩
  choose root hRoot using hEach
  refine ⟨s.toList,root,nodup_toList _,fun _ hv => (mem_sdiff.mp (mem_toList.mp hv)).2,
    fun v hv => hRoot v (mem_toList.mp hv),?_,?_⟩
  · rw [toList_toFinset]
    ext v
    simp only [s,mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun hv => palette_nonleaves_prelabel T w hv) And.left,
      fun h => or_iff_not_imp_left.mpr (fun hn => ⟨h,hn⟩)⟩
  · rw [length_toList]
    exact card_le_card sdiff_subset

theorem exists_palette_physical_types (T : SimpleGraph (Fin n)) (hT : T.Connected)
    (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    let sites := palettePrelabelSites T w
    ∃ type : {v : Fin n // v ∉ sites} → paletteParents T w,
      (∀ v, IsLeafAt T v.val (type v).val) ∧
      (∀ v, (type v).val ∈ sites) ∧
      ∀ p, Nat.card {v // type v = p} = leafNeighbourCount T p.val := by
  classical
  intro sites
  obtain ⟨p,hp,hOld,hCount⟩ := exists_palette_pending_parent T hT hn hw
  let e : {v : Fin n // v ∉ sites} ≃ palettePending T w :=
    Equiv.subtypeEquivRight (fun v => by simp [sites,palettePrelabelSites])
  refine ⟨p ∘ e,fun v => hp (e v),fun v => palette_nonleaves_prelabel T w (hOld (e v)),fun i => ?_⟩
  let eqv : {v // (p ∘ e) v = i} ≃ {v // p v = i} :=
    ⟨fun v => ⟨e v.val,v.property⟩, fun v => ⟨e.symm v.val,by simp [v.property]⟩,
      fun v => Subtype.ext (e.symm_apply_apply _),fun v => Subtype.ext (e.apply_symm_apply _)⟩
  exact (Nat.card_congr eqv).trans (hCount i)

end Lax902677Proofs.Compact

end

/-! ## Palette Leaf Joint -/

section

/-! Extend to every inactive leaf, preserving the missing colour and the two deletion bounds. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact ActiveMass

variable {n D r : ℕ} [NeZero n] {I : Type*} [Fintype I] [Nonempty I]

set_option maxHeartbeats 700000 in
theorem exists_palette_inactive_labelling (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 3 ≤ n) (label : Fin n → ZMod n)
    (shift : I → ZMod n) (hShift : Function.Injective shift)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    {M B w ε : ℝ} (hM : 0 < M) (hB : 0 < B) (hWeight : ∀ i, μ i ≤ M)
    (hOcc : ∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ B)
    (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hFail : 2 * D < n ^ 2)
    (hSpace : 4 * (palettePrelabelSites T w).card + 2 ≤ n) :
    let P := nonleaves T
    let c := reservedColour T P 1 label
    let S := palettePrelabelSites T w
    RainbowOn T P label → c ∉ batchOldColours T P label →
    PaletteSegmentEstimates shift μ (P.image label) (insert c (batchOldColours T P label)) D r ε →
    ∃ f : Fin n → ZMod n, (∀ v ∈ P, f v = label v) ∧ RainbowOn T S f ∧
      reservedColour T S 1 f ∉ batchOldColours T S f ∧
      PaletteSegmentEstimates shift μ (S.image f)
        (insert (reservedColour T S 1 f) (batchOldColours T S f)) D r
        (ε + paletteLeafBound n r S.card w B M) := by
  classical
  intro P c S hRain hc hSeg
  obtain ⟨leaves,root,hNodup,hNew,hLeaf,hUnion,hLen⟩ := exists_palette_inactive_list T hT.connected hn w
  change P ∪ leaves.toFinset = S at hUnion
  have hBudget (j : ℕ) (_ : j < leaves.length) (f : Fin n → ZMod n) :
      let old := P ∪ (leaves.take j).toFinset
      2 * ((old.image f).card + (insert c (batchOldColours T old f)).card) ≤ Fintype.card (ZMod n) := by
    intro old
    have hSub : old ⊆ S := by
      rw [← hUnion]
      apply union_subset_union (Subset.refl _)
      intro v hv
      exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have ha : (old.image f).card ≤ S.card := card_image_le.trans (card_le_card hSub)
    have hb := (card_batchOldColours_le T hT.isAcyclic old f).trans (card_le_card hSub)
    have hd := card_insert_le c (batchOldColours T old f)
    rw [ZMod.card]
    change 4 * S.card + 2 ≤ n at hSpace
    omega
  obtain ⟨next,hDom,hLegal⟩ := exists_palette_leaf_schedule_law T P label hRain c hc
    leaves hNodup hNew root hLeaf hBudget
  let offset := paletteLeafOffset label leaves root
  obtain ⟨hist,hHist,hCost⟩ := exists_palette_leaf_history shift hShift μ hμ hTotal hM hB hWeight
    hOcc hw hLog hFail offset leaves.length next hDom
  let f := paletteLeafScheduleLabel label leaves leaves.length hist
  let extra := reserveSites (fun _ => ∅) (fun t s => {offset t s}) leaves.length hist
  have hL := hLegal leaves.length le_rfl hist hHist
  have hSites := palette_leaf_sites T P label leaves hNodup hNew root hLeaf leaves.length le_rfl hist
  simp only [List.take_length, hUnion] at hL hSites
  obtain ⟨hAgree,hC,hRows,hCols⟩ := hSites
  refine ⟨f,hAgree,hL.1,?_,?_⟩
  · change reservedColour T S 1 f = c at hC
    rw [hC]
    exact hL.2
  · change reservedColour T S 1 f = c at hC
    change S.image f = P.image label ∪ extra false at hRows
    change batchOldColours T S f = batchOldColours T P label ∪ extra true at hCols
    rw [hRows,hC,hCols,← insert_union]
    refine hSeg.extend hμ extra (fun side j x => (hCost side j x).trans ?_)
    unfold paletteLeafBound
    gcongr

end Lax902677Proofs.Compact

end

/-! ## Palette Core Joint Label -/

section

/-! The digit identities and both safe increments hold on the same core as all probe estimates. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {V : Type*} [Fintype V] [DecidableEq V] {n D m : ℕ} [NeZero n]

def PaletteQuartetCondition (values : Fin 4 → ZMod n) (d : ZMod n) (bad : Finset (ZMod n)) : Prop :=
  (values 1 - values 0) + (values 3 - values 2) = d ∧
    values 1 - values 0 ∉ bad ∧ values 3 - values 2 ∉ bad

set_option maxHeartbeats 650000 in
theorem exists_palette_core_joint_label (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (marked : Finset V)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    (group : (Fin D × Fin m × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val)
    (hBudget : 2 * (36 * (univ : Finset V).card + 1040) ≤ Fintype.card (ZMod n))
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n)
    (μ : Fin D × Fin m × Fin 4 → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (r B : ℕ) (step : Fin D → ZMod n) (slope : ZMod n)
    {w M : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hM : 0 < M) (hUpper : ∀ i, μ i ≤ M)
    (hFail : D + 1 + D < n ^ 2) (hB : 1 ≤ B)
    (hSmall : paletteCoreProbeBound n (univ : Finset V).card ((r + 1) ^ 2) w ≤ B) :
    ∃ label : V → ZMod n, PaletteCoreEstimates T univ label (fun i => (group i).val) μ r B step slope w M ∧
      ∀ j l, PaletteQuartetCondition (fun s => label (group (j,l,s)).val) (step j) bad := by
  classical
  let e := Fintype.equivFin (Fin D × Fin m)
  let grouped := (((e.symm.prodCongr (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc ..)).toEmbedding).trans group
  let step' x := step (e.symm x).1
  obtain ⟨k, batch, slot, stage, hSites, hPrior, hDisj, hInd, hEdges, hGroups⟩ :=
    exists_palette_core_schedule T parent depth hOrientation hDepth univ marked (subset_univ _) hClosed grouped
      (fun x => hGroupDeg _) (fun x y => hGroupInd _ _)
  let A := Fin (Fintype.card (Fin D × Fin m))
  let d (j : ℕ) : ZMod n := if h : ∃ i : A, (stage i).val = j then step' h.choose else 0
  have hAt (i : A) : d (stage i).val = step' i := by
    have h : ∃ t : A, (stage t).val = (stage i).val := ⟨i, rfl⟩
    simp only [d, dif_pos h, stage.injective (Fin.ext h.choose_spec)]
  have hBatch (j : ℕ) : (batch j).card ≤ 4 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective (slot j) (slot j).injective
  have hRejection (j : ℕ) (_ : j < k) (label : V → ZMod n) :=
    palette_batch_budget T hT (stageVertices ∅ batch j) (batch j) label (card_le_card (hPrior j))
      ((hEdges j).trans (Nat.mul_le_mul_right 8 (hBatch j))) hBudget
  let index := group.trans (Function.Embedding.subtype fun z : V => z ∈ marked)
  obtain ⟨path, hCore, hGood⟩ := exists_palette_core_history T hT (fun _ => 0) batch slot d k hDisj hInd
    hEdges hRejection bad hBad index (by rw [hSites]; exact fun _ => mem_univ _)
    μ hμ hTotal r B step slope hw hLog hM hUpper hFail hB (by rwa [hSites])
  let label := paletteScheduleLabel (fun _ => 0) batch slot d k path
  rw [hSites] at hCore
  refine ⟨label, hCore, fun j l => ?_⟩
  have hCond (i : A) : PaletteQuartetCondition (fun s => label (grouped (i,s)).val) (step' i) bad := by
    have hCoord (s : Fin 4) : label (grouped (i, s)).val = quartet (step' i) (path (stage i)) s := by
      obtain ⟨hMem, hSlot⟩ := hGroups i s
      have he := paletteScheduleLabel_at_batch (fun _ => (0 : ZMod n)) ∅ batch slot d
        (fun j _ => hDisj j) path (stage i).isLt ⟨(grouped (i, s)).val, hMem⟩
      change label (grouped (i, s)).val =
        quartet (d (stage i).val) (path (stage i)) (slot (stage i).val ⟨(grouped (i, s)).val, hMem⟩) at he
      rw [hAt i, hSlot] at he
      exact he
    have hh := hGood (stage i)
    rw [hAt] at hh
    simp only [PaletteQuartetCondition, hCoord]
    exact ⟨quartet_displacement (step' i) (path (stage i)), hh⟩
  simpa [grouped, step', Equiv.prodAssoc] using hCond (e (j,l))

end Lax902677Proofs.Compact

end

/-! ## Palette Tree Joint Label -/

section

/-! Transfer the marked core schedule and all incidence tests back to the original tree. -/

namespace Lax902677Proofs.Compact

open Finset ActiveMass

variable {n : ℕ} [NeZero n]

set_option maxHeartbeats 650000 in
theorem exists_palette_tree_joint_label (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)]
    (hT : T.IsTree) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w) (hLog : 1 ≤ Real.log w)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j D : ℕ} (hD : 0 < D) (hj : 64 * D ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hBudget : 2 * (36 * (nonleaves T).card + 1040) ≤ n)
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n)
    (μ : Fin D × Fin ((j + 1) / (32 * D)) × Fin 4 → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (r B : ℕ) (step : Fin D → ZMod n) (slope : Fin n → ZMod n)
    {M : ℝ} (hM : 0 < M) (hUpper : ∀ i, μ i ≤ M) (hFail : D + 1 + D < n ^ 2) (hB : 1 ≤ B)
    (hSmall : paletteCoreProbeBound n (nonleaves T).card ((r + 1) ^ 2) w ≤ B) :
    ∃ (missing : skeletonVertices T) (group : (Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) ↪ Fin n)
      (label : Fin n → ZMod n),
      let sites := (nonleaves T).erase missing.val
      PaletteCoreEstimates T sites label group μ r B step (slope missing.val) w M ∧
      (T.induce (skeletonVertices T)).degree missing ≤ 2 ∧
      T.degree missing.val * (nonleaves T).card ≤ 8 * n ∧
      (∀ i, group i ∈ sites ∧ w ^ 64 ≤ (leafNeighbourCount T (group i) : ℝ) ∧
        (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * leafNeighbourCount T (group i)) ∧
      ∀ a k, PaletteQuartetCondition (fun s => label (group (a,k,s))) (step a) bad := by
  classical
  obtain ⟨missing, hDegree, hExternal, parent, marked, group, hOrient, hDepth, hClosed, hGroupDeg, hGroupInd, hQuota⟩ :=
    exists_palette_tree_groups T hT hn hw hSparse hD hj hFlat
  let U := T.induce (skeletonVertices T)
  let W := {u : skeletonVertices T // u ≠ missing}
  let core := U.induce {u : skeletonVertices T | u ≠ missing}
  let place : W ↪ Fin n := (Function.Embedding.subtype (fun u : skeletonVertices T => u ≠ missing)).trans
    (Function.Embedding.subtype (fun v : Fin n => v ∈ skeletonVertices T))
  let sites := (nonleaves T).erase missing.val
  have hSkeleton := skeleton_eq_nonleaves T hT.connected (by omega : 2 ≤ n)
  have hSites : (univ : Finset W).map place = sites := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      have hMem : place u ∈ (nonleaves T : Set (Fin n)) :=
        Eq.mp (congrArg (fun s : Set (Fin n) => place u ∈ s) hSkeleton) u.val.property
      exact mem_erase.mpr ⟨fun he => u.property (Subtype.ext he), hMem⟩
    · intro hx
      obtain ⟨hne, hm⟩ := mem_erase.mp hx
      have hMem : x ∈ (nonleaves T : Set (Fin n)) := hm
      rw [← hSkeleton] at hMem
      let u : skeletonVertices T := ⟨x, hMem⟩
      exact mem_map.mpr ⟨⟨u, fun he => hne (congrArg Subtype.val he)⟩, mem_univ _, rfl⟩
  have hBound : 2 * (36 * (univ : Finset W).card + 1040) ≤ Fintype.card (ZMod n) := by
    rw [← card_map place, hSites, ZMod.card]
    have h : sites.card ≤ (nonleaves T).card := card_le_card (erase_subset missing.val (nonleaves T))
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 36 h) _)).trans hBudget
  have hSmall' : paletteCoreProbeBound n (univ : Finset W).card ((r + 1) ^ 2) w ≤ B := by
    rw [← card_map place, hSites]
    have h : sites.card ≤ (nonleaves T).card := card_le_card (erase_subset missing.val (nonleaves T))
    have hw' := zero_le_one.trans hw
    apply le_trans _ hSmall
    unfold paletteCoreProbeBound
    gcongr
  obtain ⟨lab, hEst, hStep⟩ := exists_palette_core_joint_label core
    ((skeleton_isTree hT missing.property).isAcyclic.induce _) parent
    (fun x : W => U.dist x.val missing) hOrient hDepth marked hClosed
    group hGroupDeg hGroupInd hBound bad hBad μ hμ hTotal r B step (slope missing.val) (zero_lt_one.trans_le hw)
    hLog hM hUpper hFail hB hSmall'
  have hRainbow := hEst.rainbow
  have hAdj (x y : W) : T.Adj (place x) (place y) ↔ core.Adj x y := Iff.rfl
  obtain ⟨label, hLabel, hAt⟩ := hRainbow.lift_embedding place (fun _ _ => (hAdj _ _).mp)
  let group' := group.trans ((Function.Embedding.subtype fun z : W => z ∈ marked).trans place)
  have hGroupAt (i : Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) :
      label (group' i) = lab (group i).val := hAt _
  have hCard : Fintype.card (skeletonVertices T) = (nonleaves T).card := by
    rw [← Nat.card_eq_fintype_card]
    change (skeletonVertices T).ncard = _
    rw [hSkeleton, Set.ncard_coe_finset]
  have hFinal : RainbowOn T sites label := by rwa [← hSites]
  have hExt : T.degree missing.val * (nonleaves T).card ≤ 8 * n := by rwa [← hCard]
  have hImages : sites.image label = (univ : Finset W).image lab := by
    rw [← hSites, Finset.map_eq_image, image_image]
    exact image_congr (fun x _ => hAt x)
  have hColours : batchOldColours T sites label = batchOldColours core univ lab := by
    rw [← hSites]
    exact batchOldColours_map (univ : Finset W) place lab label hAdj hAt
  have hSiteCard : sites.card = (univ : Finset W).card := by rw [← hSites, card_map]
  have hShift : label ∘ group' = fun i => lab (group i).val := funext hGroupAt
  have hCore : PaletteCoreEstimates T sites label group' μ r B step (slope missing.val) w M := by
    refine ⟨hFinal, fun c => ?_, fun a x R hR => ?_, fun a x => ?_⟩
    · dsimp only
      rw [hImages, hColours, hSiteCard]
      exact hEst.occupancy c
    · rw [hShift, hColours, hSiteCard]
      rw [hImages] at hR
      exact hEst.row a x R hR
    · simp only [hGroupAt, hImages, hSiteCard]
      exact hEst.column a x
  refine ⟨missing, group', label, hCore, hDegree, hExt, fun i => ?_, fun a k => ?_⟩
  · have hm : group' i ∈ sites := by
      rw [← hSites]
      exact mem_map.mpr ⟨(group i).val, mem_univ _, rfl⟩
    exact ⟨hm, hQuota i⟩
  · simp only [hGroupAt]
    exact hStep a k

end Lax902677Proofs.Compact

end

/-! ## Palette Choose Missing -/

section

/-! The attainable affine class of the last vertex is known when the core probes are chosen. -/

namespace Lax902677Proofs.Compact

open Finset ActiveMass

variable {n D : ℕ} [NeZero n]

noncomputable def paletteMissingSlope (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (v : Fin n) : ZMod n := -((T.degree v - 1 : ℕ) : ZMod n)

theorem palette_missing_neighbors (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.Connected) (hn : 2 ≤ n)
    (v : skeletonVertices T) (hDegree : (T.induce (skeletonVertices T)).degree v ≤ 2) :
    (((nonleaves T).erase v.val).filter (T.Adj v.val)).card ≤ 2 := by
  classical
  let U := T.induce (skeletonVertices T)
  have hS := skeleton_eq_nonleaves T hT hn
  have hSub : ((nonleaves T).erase v.val).filter (T.Adj v.val) ⊆
      (U.neighborFinset v).image Subtype.val := by
    intro x hx
    obtain ⟨hMem,ha⟩ := mem_filter.mp hx
    have he : x ∈ skeletonVertices T := by
      rw [hS]
      exact (mem_erase.mp hMem).2
    exact mem_image.mpr ⟨⟨x, he⟩, (U.mem_neighborFinset v _).mpr ha, rfl⟩
  refine (card_le_card hSub).trans (card_image_le.trans ?_)
  rw [SimpleGraph.card_neighborFinset_eq_degree]
  exact hDegree

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem palette_choose_missing (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hTree : T.IsAcyclic)
    [Fintype (skeletonVertices T)] (hT : T.Connected) (hn : 2 ≤ n)
    (v : skeletonVertices T) (hDegree : (T.induce (skeletonVertices T)).degree v ≤ 2)
    (hExt : T.degree v.val * (nonleaves T).card ≤ 8 * n)
    {w : ℝ} (hw : 64 ≤ w) (hLog : Real.log (n : ℝ) / Real.log w = D)
    (hI : 4 * (1152 * D + 16) ≤ (nonleaves T).card)
    (hSparse : ((nonleaves T).card : ℝ) ≤ (n : ℝ) / w ^ 100) (label : Fin n → ZMod n) :
    let old := (nonleaves T).erase v.val
    let a := paletteMissingSlope T v.val
    RainbowOn T old label →
    (∀ c, ((batchOldColours T old label ∩ affineValues a c).card : ℝ) ≤
      paletteCoreProbeBound n old.card (affineValues a c).card w) →
    ∃ z : ZMod n, let f := Function.update label v.val z
      RainbowOn T (nonleaves T) f ∧ reservedColour T (nonleaves T) 1 f ∉ batchOldColours T (nonleaves T) f := by
  classical
  intro old a hRainbow hAff
  have hv : v.val ∈ nonleaves T := by
    exact Eq.mp (congrArg (fun s : Set (Fin n) => v.val ∈ s) (skeleton_eq_nonleaves T hT hn)) v.property
  have hdeg := (mem_nonleaves_iff_degree_ge_two T hT hn v.val).mp hv
  have hv' : v.val ∉ old := notMem_erase _ _
  have he : insert v.val old = nonleaves T := insert_erase hv
  have hSize : old.card ≤ (nonleaves T).card := card_le_card (erase_subset _ _)
  let s := addOrderOf a
  have hSlope : (nonleaves T).card ≤ 8 * s :=
    missing_colour_order_lower (n := n) (w := T.degree v.val - 1) (by omega)
      ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hExt)
  have hAff' (c) : ((batchOldColours T old label ∩ affineValues a c).card : ℝ) ≤
      36 * w * (nonleaves T).card * s / n + 144 * D := by
    apply (hAff c).trans
    unfold paletteCoreProbeBound
    have hCount : (affineValues a c).card ≤ s := card_affineValues_le _ _
    have hw' : 0 ≤ w := by linarith only [hw]
    rw [show 4 * Real.log (n : ℝ) * 36 / Real.log w = 144 * D by rw [← hLog]; ring,
      show 36 * w * ((nonleaves T).card : ℝ) * s / n =
        w * (36 * (nonleaves T).card * s / n) by ring]
    gcongr
  have hCard : (batchOldColours T old label).card ≤ (nonleaves T).card :=
    (card_batchOldColours_le T hTree old label).trans hSize
  have hChoice := exists_palette_last_nonleaf T old label hRainbow hv' (by omega)
  rw [he] at hChoice
  apply hChoice
  refine palette_missing_budget_of_bounds (by omega : 0 < n) hw hI hSparse
    (card_image_le.trans hSize) hCard
    (card_image_le.trans (palette_missing_neighbors T hT hn v hDegree)) ?_ hSlope (hAff' _)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T.degree v.val)]
  exact hExt

end Lax902677Proofs.Compact

end

/-! ## Palette Missing Extension -/

section

/-! The last core vertex adds at most three deleted colours and one deleted label. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact ActiveMass

variable {n D m r B : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin m)]
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {w M : ℝ}

theorem palette_insert_probe_le (old : Finset (Fin n)) (label : Fin n → ZMod n)
    (v : Fin n) (hv : v ∉ old) (z : ZMod n) (parent : I → Fin n)
    (hParent : ∀ i, parent i ∈ insert v old) (P : Finset (ZMod n))
    (hP : ((old.image label ∩ P).card : ℝ) ≤ B) :
    ((univ.image (Function.update label v z ∘ parent) ∩ P).card : ℝ) ≤ (B : ℝ) + 1 := by
  classical
  have hSub : univ.image (Function.update label v z ∘ parent) ∩ P ⊆ insert z (old.image label ∩ P) := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rcases mem_insert.mp (hParent i) with he | he
    · exact mem_insert.mpr (Or.inl (by simp [he]))
    · have hne : parent i ≠ v := fun h => hv (h ▸ he)
      exact mem_insert_of_mem (mem_inter.mpr ⟨mem_image.mpr ⟨parent i,he,by simp [hne]⟩,hb⟩)
  have hSize := (card_le_card hSub).trans (card_insert_le _ _)
  exact (Nat.cast_le.mpr hSize).trans (by push_cast; exact add_le_add hP le_rfl)

set_option maxHeartbeats 900000 in
theorem palette_extend_missing (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (old : Finset (Fin n)) (label : Fin n → ZMod n) (v : Fin n) (hv : v ∉ old) (z : ZMod n)
    (hNeigh : (old.filter (T.Adj v)).card ≤ 2)
    (parent : I ↪ Fin n) (hParent : ∀ i, parent i ∈ insert v old)
    (slot : Fin D × Fin m × Fin 4 ↪ I) (hOld : ∀ t, parent (slot t) ∈ old)
    (slope : ZMod n) (hw : 0 < w) (hM : 0 < M) (hWeight : ∀ i, (palettePathTypeLaw slot).weight i ≤ M)
    (hSmall : paletteCoreProbeBound n old.card ((r + 1) ^ 2) w ≤ B)
    (hEst : PaletteCoreEstimates T old label (parent ∘ slot)
      (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight r B
      (fun j : Fin D => ((r ^ j.val : ℕ) : ZMod n)) slope w M)
    (hRain : RainbowOn T (insert v old) (Function.update label v z)) :
    let f := Function.update label v z
    let sites := insert v old
    let shift := f ∘ parent
    let used := insert (reservedColour T sites 1 f) (batchOldColours T sites f)
    Function.Injective shift ∧
    (∀ j : Fin D, ∀ h x, (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ (B : ℝ) + 1) ∧
    PaletteSegmentEstimates shift (palettePathTypeLaw slot).weight (sites.image f) used D r
      (paletteCoreSegmentBound n old.card r B w M + 3 * (M * ((B : ℝ) + 1))) := by
  classical
  intro f sites shift used
  let μ := (palettePathTypeLaw slot).weight
  have hμ : ∀ i, 0 ≤ μ i := (palettePathTypeLaw slot).nonnegative
  have hAt (x) (hx : x ∈ old) : f x = label x :=
    Function.update_of_ne (show x ≠ v from fun he => hv (he ▸ hx)) _ _
  have hShift : Function.Injective shift := fun i j he =>
    parent.injective (hRain.1 (hParent i) (hParent j) he)
  have hOcc (j : Fin D) (h x : ZMod n) : (((univ : Finset I).image shift ∩
      paletteDifferenceProbe r ((r ^ j.val : ℕ) : ZMod n) h x).card : ℝ) ≤ (B : ℝ) + 1 := by
    apply palette_insert_probe_le old label v hv z parent hParent _ (B := B)
    have hp := hEst.occupancy (.inl (j,h,x))
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (hp.trans (palette_core_probe_small hw.le hSmall (paletteDifferenceProbe_card_le _ _ _ _)))
  refine ⟨hShift,hOcc,?_⟩
  have hCore : PaletteSegmentEstimates shift μ (old.image label) (batchOldColours T old label) D r
      (paletteCoreSegmentBound n old.card r B w M) := by
    apply PaletteSegmentEstimates.map_group slot
    have hEq : shift ∘ slot = label ∘ (parent ∘ slot) := funext fun t => hAt _ (hOld t)
    rw [hEq]
    exact ⟨fun j x => hEst.row j x _ (Subset.refl _), hEst.column⟩
  let newCols := (old.filter (T.Adj v)).image (fun x => z + label x)
  let c := reservedColour T sites 1 f
  let extra (side : Bool) : Finset (ZMod n) := if side then insert c newCols else {z}
  have hCount (side : Bool) : (extra side).card ≤ 3 := by
    cases side
    · simp [extra]
    · have hc : newCols.card ≤ 2 := card_image_le.trans hNeigh
      exact (card_insert_le c newCols).trans (by omega)
  have hRows : sites.image f = old.image label ∪ extra false := by
    have hOld' : old.image f = old.image label := image_congr hAt
    change (insert v old).image f = old.image label ∪ {z}
    rw [image_insert,hOld',show f v = z from Function.update_self ..,union_comm,singleton_union]
  have hCols : used = batchOldColours T old label ∪ extra true := by
    change insert c (batchOldColours T (insert v old) (Function.update label v z)) =
      batchOldColours T old label ∪ insert c newCols
    rw [batchOldColours_insert T old label hv z]
    exact (union_insert _ _ _).symm
  rw [hRows,hCols]
  refine hCore.extend hμ extra (fun side j x => ?_)
  exact (palette_set_visit_le hShift hμ hM.le hWeight hOcc side j x (extra side)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hCount side) (by positivity))

end Lax902677Proofs.Compact

end

/-! ## Palette Group Sizes -/

section

/-! Numerical and graph-size consequences of a large sorted quota. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact ActiveMass

variable {n D m p : ℕ}

theorem palette_group_weight {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty (Fin D)] [Nonempty (Fin m)]
    (slot : Fin D × Fin m × Fin 4 ↪ I) (hp : 0 < p) (hSize : p ≤ 16 * (4 * D * m)) :
    (∀ t, (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight t ≤ 16 / (p : ℝ)) ∧
    (∀ i, (palettePathTypeLaw slot).weight i ≤ 16 / (p : ℝ)) := by
  have hD : 0 < D := by simpa using Fintype.card_pos (α := Fin D)
  have hm : 0 < m := by simpa using Fintype.card_pos (α := Fin m)
  have h : 1 / (4 * (D : ℝ) * m) ≤ 16 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hSize
  constructor
  · intro t
    refine le_trans (le_of_eq ?_) h
    simp only [FiniteLaw.uniform,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,one_div]
    ring
  · intro i
    rw [palettePathTypeLaw_weight]
    split
    · exact h
    · positivity

theorem palette_uniform_group_weight [Nonempty (Fin D)] [Nonempty (Fin m)]
    (hp : 0 < p) (hSize : p ≤ 16 * (4 * D * m)) :
    ∀ t, (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight t ≤ 16 / (p : ℝ) :=
  (palette_group_weight (Function.Embedding.refl (Fin D × Fin m × Fin 4)) hp hSize).1

theorem palette_core_large_of_quota (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j : ℕ} (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j) :
    j + 1 ≤ (nonleaves T).card := by
  obtain ⟨e,_⟩ := exists_first_palette_parents T hT hn hw hSparse hFlat
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card] at h
  change j + 1 ≤ (skeletonVertices T).ncard at h
  rwa [skeleton_eq_nonleaves T hT (by omega : 2 ≤ n),Set.ncard_coe_finset] at h

theorem palette_labelling_space (T : SimpleGraph (Fin n)) (hT : T.Connected) (hn : 4160 ≤ n)
    {w : ℝ} (hw : 2 ≤ w) (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100) :
    2 * (36 * (nonleaves T).card + 1040) ≤ n ∧ 4 * (univ \ palettePending T w).card + 2 ≤ n := by
  have hw' : 1 ≤ w := by linarith
  have hs := palettePrelabelSites_card_le T hT (by omega) hw' hSparse
  have h₁ := palette_batch_size_budget hn hw hs
  have h₂ : ((nonleaves T).card : ℝ) ≤ 2 * (n : ℝ) / w ^ 36 := by
    have hw₀ := zero_lt_one.trans_le hw'
    refine hSparse.trans (le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (n : ℝ))
      (pow_pos hw₀ 36) (pow_le_pow_right₀ hw' (by decide : 36 ≤ 100))))
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have h₃ := palette_batch_size_budget hn hw h₂
  omega

end Lax902677Proofs.Compact

end

/-! ## Palette Active Stage -/

section

/-! All nonleaves have labels. The selected groups are embedded into the actual active parents. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact ActiveMass

variable {n D j r : ℕ} [NeZero n] [Nonempty (Fin D)] [Nonempty (Fin ((j + 1) / (32 * D)))]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem exists_palette_active_stage (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.IsTree) (hn : 4160 ≤ n) {w : ℝ}
    (hw : 324 ≤ w) (hLog : 1 ≤ Real.log w) (hRatio : Real.log (n : ℝ) / Real.log w = D)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    (hD : 0 < D) (hj : 64 * D ≤ j + 1) (hBig : 4 * (1152 * D + 16) ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hFail : D + 1 + D < n ^ 2) (hR : (r : ℝ) ≤ 2 * w)
    (hRej : 8 * (D * (r * (2 * r + 1) * r)) ≤ n) :
    let B := paletteProbeCap D
    let M := 16 / ((j + 1 : ℕ) : ℝ)
    let P := nonleaves T
    ∃ (l : ℕ) (slot : Fin D × Fin ((j + 1) / (32 * D)) × Fin 4 ↪ paletteParents T w)
      (f : Fin n → ZMod n),
      let shift (i : paletteParents T w) := f i.val
      let μ := (palettePathTypeLaw slot).weight
      l ≤ P.card ∧ RainbowOn T P f ∧ reservedColour T P 1 f ∉ batchOldColours T P f ∧
      Function.Injective shift ∧ (∀ i, μ i ≤ M) ∧
      (∀ i, (n : ℝ) * μ i / (16*w) ≤ (leafNeighbourCount T i.val : ℝ)) ∧
      (∀ a b, (shift (slot (a,b,1)) - shift (slot (a,b,0))) +
        (shift (slot (a,b,3)) - shift (slot (a,b,2))) = ((r ^ a.val : ℕ) : ZMod n)) ∧
      (∀ a b, PaletteSafeIncrement n D r (shift (slot (a,b,1)) - shift (slot (a,b,0))) ∧
        PaletteSafeIncrement n D r (shift (slot (a,b,3)) - shift (slot (a,b,2)))) ∧
      (∀ a : Fin D, ∀ h x, (((univ : Finset (paletteParents T w)).image shift ∩
        paletteDifferenceProbe r ((r ^ a.val : ℕ) : ZMod n) h x).card : ℝ) ≤ (B : ℝ) + 1) ∧
      PaletteSegmentEstimates shift μ (P.image f) (insert (reservedColour T P 1 f) (batchOldColours T P f))
        D r (paletteCoreSegmentBound n l r B w M + 3 * (M * ((B : ℝ) + 1))) := by
  classical
  intro B M P
  have hw₀ : 0 < w := by linarith only [hw]
  have hw₁ : 1 ≤ w := by linarith only [hw]
  have hn₃ : 3 ≤ n := by omega
  let m := (j + 1) / (32 * D)
  have hSize := (palette_group_count (j+1) D hD hj).2
  have hI := hBig.trans (palette_core_large_of_quota T hT.connected hn₃ hw₁ hSparse hFlat)
  let step (a : Fin D) := ((r ^ a.val : ℕ) : ZMod n)
  obtain ⟨bad,hBad,hSafe⟩ := exists_bad_palette_increments r step
  let u := FiniteLaw.uniform (Fin D × Fin m × Fin 4)
  have hM : 0 < M := by unfold M; positivity
  have hB : 1 ≤ B := paletteProbeCap_pos D
  have hCore := (palette_labelling_space T hT.connected hn (by linarith : 2 ≤ w) hSparse).1
  have hSmall := palette_core_small_of_sparse (by omega : 0 < n) hw hRatio hSparse hR
  obtain ⟨v,group,label,hEst,hDeg,hExt,hGroups,hCond⟩ :=
    exists_palette_tree_joint_label T hT hn₃ hw₁ hLog hSparse hD hj hFlat hCore bad
      ((Nat.mul_le_mul_left 8 hBad).trans hRej) u.weight u.nonnegative u.total r B step (paletteMissingSlope T)
      hM (palette_uniform_group_weight (Nat.succ_pos _) hSize) hFail hB hSmall
  let old := P.erase v.val
  have hv : v.val ∈ P := by
    exact Eq.mp (congrArg (fun s : Set (Fin n) => v.val ∈ s)
      (skeleton_eq_nonleaves T hT.connected (by omega : 2 ≤ n))) v.property
  have hi : insert v.val old = P := insert_erase hv
  have hOld : old.card ≤ P.card := card_le_card (erase_subset _ _)
  have hAf (c) := hEst.occupancy (.inr c)
  obtain ⟨z,hRain,hAvoid⟩ := palette_choose_missing T hT.isAcyclic hT.connected (by omega) v hDeg hExt
    (by linarith : 64 ≤ w) hRatio hI hSparse label hEst.rainbow
    (fun c => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hAf c))
  let f := Function.update label v.val z
  let parent := Function.Embedding.subtype fun i : Fin n => i ∈ paletteParents T w
  let slot : Fin D × Fin m × Fin 4 ↪ paletteParents T w :=
    ⟨fun t => ⟨group t,mem_filter.mpr ⟨mem_univ _,(hGroups t).2.1⟩⟩,
      fun _ _ he => group.injective (congrArg Subtype.val he)⟩
  letI : Nonempty (paletteParents T w : Type) := ⟨slot (Classical.arbitrary _)⟩
  have hParent (i) : parent i ∈ insert v.val old := by
    rw [hi]
    exact paletteParents_subset_nonleaves T hT.connected hn₃ hw₀ i.property
  have hWeight := (palette_group_weight slot (Nat.succ_pos _) hSize).2
  have hSmall' : paletteCoreProbeBound n old.card ((r+1)^2) w ≤ B := by
    apply le_trans _ hSmall
    unfold paletteCoreProbeBound
    gcongr
  have hLast := palette_extend_missing T old label v.val (notMem_erase _ _) z
    (palette_missing_neighbors T hT.connected (by omega) v hDeg) parent hParent slot
    (fun t => (hGroups t).1) (paletteMissingSlope T v.val) hw₀ hM hWeight hSmall' hEst
    (by rw [hi]; exact hRain)
  dsimp only at hLast
  rw [hi] at hLast
  have hCond' (a : Fin D) (b : Fin m) :
      PaletteQuartetCondition (fun s => f (slot (a,b,s)).val) (step a) bad := by
    have hEq (t : Fin D × Fin m × Fin 4) : f (slot t).val = label (group t) :=
      Function.update_of_ne (mem_erase.mp (hGroups t).1).1 _ _
    simp only [hEq]
    exact hCond a b
  refine ⟨old.card,slot,f,hOld,hRain,hAvoid,hLast.1,hWeight,?_,fun a b => (hCond' a b).1,
    fun a b => ⟨hSafe _ (hCond' a b).2.1,hSafe _ (hCond' a b).2.2⟩,hLast.2.1,hLast.2.2⟩
  exact palettePathTypeLaw_quota_lower slot (fun i => leafNeighbourCount T i.val)
    (p := ((j+1 : ℕ) : ℝ)) hw₀ (by exact_mod_cast hSize) (fun a b s => (hGroups (a,b,s)).2.2)

end Lax902677Proofs.Compact

end

/-! ## Palette Tail Scales -/

section

/-! One constant controls the sum of all four incidence costs in each direction. -/

namespace Lax902677Proofs.Compact

noncomputable def paletteIncidenceConstant (D : ℕ) : ℝ :=
  120 + paletteTailCoefficient D (paletteProbeCap D)

theorem paletteIncidenceConstant_nonneg (D : ℕ) : 0 ≤ paletteIncidenceConstant D :=
  add_nonneg (by norm_num) (paletteTailCoefficient_nonneg _ _)

set_option maxHeartbeats 650000 in
theorem palette_all_incidence_costs {n D I b r p : ℕ} {w : ℝ}
    (hn : 0 < n) (hw : 1 ≤ w) (hLog : Real.log (n : ℝ) / Real.log w = D)
    (hr : (r : ℝ) ≤ 2 * w) (hSparse : (I : ℝ) ≤ n / w ^ 100)
    (hSites : (b : ℝ) ≤ 2 * (n : ℝ) / w ^ 36) :
    let B := paletteProbeCap D
    let M := 16 / (p : ℝ)
    paletteCoreSegmentBound n I r B w M + 3 * (M * ((B : ℝ) + 1)) +
      paletteLeafBound n r b w ((B : ℝ) + 1) M + paletteReserveBound n D r w ((B : ℝ) + 1) M ≤
      paletteIncidenceConstant D * (1 / (p : ℝ) + 1 / w ^ 16) := by
  intro B M
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hMean := palette_mean_scale (Nat.cast_pos.mpr hn : 0 < (n : ℝ)) hw (Nat.cast_nonneg r) hr
    (Nat.cast_nonneg I) (Nat.cast_nonneg b) hSparse hSites
  have hLogTerm (y : ℝ) : 4 * Real.log (n : ℝ) * y / Real.log w = 4 * (D : ℝ) * y := by
    rw [← hLog]
    ring
  have hTail : 4 * (D : ℝ) * (328 * B * M) + 3 * (M * ((B : ℝ) + 1)) +
      4 * D * (M * ((B : ℝ) + 1)) + 4 * D * ((8 * (D : ℝ) + 8) * M * ((B : ℝ) + 1)) =
      paletteTailCoefficient D B * (1 / (p : ℝ)) := by
    unfold M paletteTailCoefficient
    ring
  have hMix : 120 * (1 / w ^ 16) + paletteTailCoefficient D B * (1 / (p : ℝ)) ≤
      paletteIncidenceConstant D * (1 / (p : ℝ) + 1 / w ^ 16) := by
    change _ ≤ (120 + paletteTailCoefficient D B) * _
    have hPos := paletteTailCoefficient_nonneg D B
    have hOne : 0 ≤ 120 * (1 / (p : ℝ)) := by positivity
    have hTwo : 0 ≤ paletteTailCoefficient D B * (1 / w ^ 16) := by positivity
    linarith only [hOne,hTwo]
  unfold paletteCoreSegmentBound paletteLeafBound paletteReserveBound
  rw [hLogTerm, hLogTerm, hLogTerm]
  apply le_trans _ hMix
  rw [← hTail]
  linarith only [hMean]

end Lax902677Proofs.Compact

end

/-! ## Palette Preliminary Stage -/

section

/-! Assemble the core, inactive leaves, reserve catalogue and exact matching on one tree. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact ActiveMass

variable {n D j r : ℕ} [NeZero n]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem rainbow_of_palette_parameters (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.IsTree) (hn : 4160 ≤ n) {w : ℝ}
    (hw : 324 ≤ w) (hLog : 1 ≤ Real.log w) (hRatio : Real.log (n : ℝ) / Real.log w = D)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    (hD : 0 < D) (hj : 64 * D ≤ j + 1) (hBig : 4 * (1152 * D + 16) ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hFail : D + 1 + D < n ^ 2) (hr : 2 ≤ r) (hR : (r : ℝ) ≤ 2 * w) (hBase : n < r ^ D)
    (hRej : 8 * (D * (r * (2 * r + 1) * r)) ≤ n)
    (hLarge : 8 * (8 * (D : ℝ) + 12) ≤ w)
    (hCost : ∀ H ≤ n, paletteCatalogueFactor D * (r : ℝ) * ((Nat.log 2 H : ℝ) + 2) ≤ w ^ 2 / 64)
    (budget : PalettePathBudget n D r w (paletteIncidenceConstant D *
      (1 / ((j + 1 : ℕ) : ℝ) + 1 / w ^ 16))) :
    ∃ final : Fin n → ZMod n, IsRainbowBijection T final := by
  classical
  have hn₃ : 3 ≤ n := by omega
  have hw₀ : 0 < w := by linarith only [hw]
  have hw₁ : 1 ≤ w := by linarith only [hw]
  have hw₂ : 2 ≤ w := by linarith only [hw]
  have hFail' : 2 * D < n ^ 2 := by omega
  let m := (j + 1) / (32 * D)
  have hm : 0 < m := Nat.div_pos (by omega) (by omega)
  letI : Nonempty (Fin D) := ⟨⟨0,hD⟩⟩
  letI : Nonempty (Fin ((j + 1) / (32 * D))) := ⟨⟨0,hm⟩⟩
  let B := paletteProbeCap D
  let M := 16 / ((j + 1 : ℕ) : ℝ)
  let S := palettePrelabelSites T w
  obtain ⟨l,slot,f,hCount,hRain,hMissing,hShift,hWeight,hLower,hStep,hSafe,hOcc,hSeg⟩ :=
    exists_palette_active_stage T hT hn hw hLog hRatio hSparse hD hj hBig hFlat hFail hR hRej
  let shift (i : paletteParents T w) := f i.val
  letI : Nonempty (paletteParents T w : Type) := ⟨slot (Classical.arbitrary _)⟩
  let law := palettePathTypeLaw slot
  have hSpace : 4 * S.card + 2 ≤ n := (palette_labelling_space T hT.connected hn hw₂ hSparse).2
  have hM : 0 < M := by unfold M; positivity
  have hB : 0 < (B : ℝ) + 1 := by positivity
  obtain ⟨g,hAgree,hG,hAvoid,hDone⟩ := exists_palette_inactive_labelling T hT hn₃ f shift hShift
    law.weight law.nonnegative law.total hM hB hWeight hOcc hw₀ hLog hFail' hSpace hRain hMissing hSeg
  have hOld (i : paletteParents T w) : i.val ∈ nonleaves T :=
    paletteParents_subset_nonleaves T hT.connected hn₃ hw₀ i.property
  have hSites : S.Nonempty := by
    let i : paletteParents T w := Classical.arbitrary _
    exact ⟨i.val,palette_nonleaves_prelabel T w (hOld i)⟩
  obtain ⟨type,hLeaf,hMem,hQuota⟩ := exists_palette_physical_types T hT.connected hn₃ hw₀
  let parent (v : {v : Fin n // v ∉ S}) : S := ⟨(type v).val,hMem v⟩
  let q (i : paletteParents T w) := Nat.card {v // type v = i}
  have hQ (i : paletteParents T w) : w ^ 64 ≤ (q i : ℝ) := by
    rw [show q i = _ from hQuota i]
    exact (mem_filter.mp i.property).2
  have hPath (i) : (n : ℝ) * law.weight i / (16 * w) ≤ q i := by
    rw [show q i = _ from hQuota i]
    exact hLower i
  have hSum : ∑ i, q i ≤ n := by
    unfold q
    simp_rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv type)]
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin n)
  obtain ⟨R⟩ := exists_palette_reserve_list shift slot hr hBase hStep hSafe hw₂ q hQ hSum hPath hCost
  have hb : (S.card : ℝ) ≤ 2 * (n : ℝ) / w ^ 36 :=
    palettePrelabelSites_card_le T hT.connected hn₃ hw₁ hSparse
  have hSmall : (l : ℝ) ≤ (n : ℝ) / w ^ 100 := (Nat.cast_le.mpr hCount).trans hSparse
  have hBound := palette_all_incidence_costs (p := j+1) (by omega : 0 < n) hw₁ hRatio hR hSmall hb
  exact rainbow_of_palette_preliminary T hT (Fintype.card_fin n) S hSites g hG hAvoid parent hLeaf shift
    type (fun v => hAgree _ (hOld (type v))) hShift slot (by omega) hBase.le hStep budget R
    (by linarith only [hw]) hLog hFail' hb hR hLarge hM hB hBound hQ hPath hWeight hOcc hDone.row hDone.column

end Lax902677Proofs.Compact

end

/-! ## Palette Flat Completion -/

section

/-! The flat-quota alternative for every sufficiently large finite tree. -/

namespace Lax902677Proofs.Compact

open Filter Finset ActiveMass

set_option maxRecDepth 5000 in
set_option maxHeartbeats 750000 in
theorem flat_quota_completion : FlatQuotaCompletion := by
  classical
  let D := paletteDimension
  have hD : 0 < D := by norm_num [D,paletteDimension]
  obtain ⟨K,hPath⟩ := eventually_palette_path_budget (paletteIncidenceConstant D)
    (paletteIncidenceConstant_nonneg D)
  let threshold := max K (max (64 * D) (4 * (1152 * D + 16)))
  refine ⟨threshold, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (4160 : ℕ), eventually_ge_atTop (D + 1 + D + 1),
    (tendsto_atTop.mp tendsto_palette_scale) 324,
    (tendsto_atTop.mp tendsto_palette_scale) (Real.exp 1),
    (tendsto_atTop.mp tendsto_palette_scale) (8 * (8 * (D : ℝ) + 12)),
    eventually_palette_increment_budget, eventually_palette_catalogue_factor, hPath] with
      n hn hnD hw hExp hLarge hRej hCost hBudget T hT hSparse hFlat
  obtain ⟨j,hj,hQuota⟩ := hFlat
  obtain ⟨hk,hj',hBig⟩ := (show K ≤ j ∧ 64 * D ≤ j ∧ 4 * (1152 * D + 16) ≤ j by
    simpa only [threshold,max_le_iff] using hj)
  have hn₂ : 2 ≤ n := by omega
  letI : NeZero n := ⟨by omega⟩
  have hLog : 1 ≤ Real.log (scale n) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hExp
  have hFail : D + 1 + D < n ^ 2 :=
    lt_of_lt_of_le (show D + 1 + D < n by omega) (by nlinarith)
  have hr : 2 ≤ paletteRadix n := by
    have hOne : 1 ≤ ⌊scale n⌋₊ := Nat.le_floor (show (↑(1 : ℕ) : ℝ) ≤ scale n by
      push_cast
      linarith only [hw])
    unfold paletteRadix
    omega
  have hR : (paletteRadix n : ℝ) ≤ 2 * scale n :=
    (palette_radix_bound n).trans (by linarith only [hw])
  exact rainbow_of_palette_parameters T hT hn hw hLog (palette_log_ratio hn₂) hSparse hD
    (hj'.trans (Nat.le_succ _)) (hBig.trans (Nat.le_succ _)) hQuota hFail hr hR
    (palette_radix_power n) hRej hLarge hCost (hBudget (j+1) (hk.trans (Nat.le_succ _)))

end Lax902677Proofs.Compact

end

/-! ## Hub Branches -/

section

/-! The two growing-skeleton arguments may each give only a frequent conclusion.
The failure subsequence is chosen before the heavy-parent dichotomy. -/

namespace Lax902677Proofs.Compact

open Filter

def HubBranch (ordinary : Bool) : Prop :=
  ∀ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))), Tendsto n atTop atTop →
    (∀ i, (G i).IsTree) → ∀ profile : HubProfile n G,
    (∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leafNeighbourCount (G i) (profile.hubs i j)) atTop atTop) →
    Tendsto (fun i => Nat.card (skeletonVertices (G i))) atTop atTop →
    (if ordinary then profile.SmallHeavy else ¬profile.SmallHeavy) →
    ∃ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label

theorem growing_hubs_of_branches (hOrdinary : HubBranch true) (hReservoir : HubBranch false) :
    GrowingSkeletonHubCompletion := by
  intro n G hn hTree p hStar hGrowing
  by_contra hF
  have hFreq : ∃ᶠ i in atTop, ¬∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
    simpa only [Filter.Frequently, not_not] using hF
  obtain ⟨φ,hφ,hFailure⟩ := extraction_of_frequently_atTop hFreq
  let P : HubProfile (n ∘ φ) (fun i => G (φ i)) :=
    { count := p.count
      count_pos := p.count_pos
      hubs := fun i => p.hubs (φ i)
      limit := p.limit
      positive_limit := p.positive_limit
      quota_limit := fun j => (p.quota_limit j).comp hφ.tendsto_atTop
      off_hub_little_o := fun j => (p.off_hub_little_o j).comp hφ.tendsto_atTop }
  have hStar' (j : Fin P.count) :
      Tendsto (fun i => ((n ∘ φ) i : ℝ) - 1 - leafNeighbourCount (G (φ i)) (P.hubs i j)) atTop atTop :=
    (hStar j).comp hφ.tendsto_atTop
  have hSome : ∃ᶠ i in atTop, ∃ label : Fin (n (φ i)) → ZMod (n (φ i)), IsRainbowBijection (G (φ i)) label := by
    by_cases h : P.SmallHeavy
    · exact hOrdinary (n ∘ φ) (fun i => G (φ i)) (hn.comp hφ.tendsto_atTop) (fun i => hTree (φ i))
        P hStar' (hGrowing.comp hφ.tendsto_atTop) (by simpa using h)
    · exact hReservoir (n ∘ φ) (fun i => G (φ i)) (hn.comp hφ.tendsto_atTop) (fun i => hTree (φ i))
        P hStar' (hGrowing.comp hφ.tendsto_atTop) (by simpa using h)
  obtain ⟨i,hi⟩ := hSome.exists
  exact hFailure i hi

theorem finiteTrees_of_compact_branches (hDense : DenseCompletion) (hFlat : FlatQuotaCompletion)
    (hOrdinary : HubBranch true) (hReservoir : HubBranch false) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_compact_with_growing_skeleton hDense hFlat (growing_hubs_of_branches hOrdinary hReservoir)

end Lax902677Proofs.Compact

end

/-! ## Remaining Cases -/

section

/-! Combine the flat-quota and reservoir proofs with the subsequence argument. -/

namespace Lax902677Proofs.Compact

theorem reservoir_hub_branch : HubBranch false := by
  intro n G hn hTree profile _hStar hGrowing hHeavy
  exact profile.frequently_reservoir_rainbow hn hTree hGrowing hHeavy

theorem finiteTrees_of_dense_and_ordinary (hDense : DenseCompletion)
    (hOrdinary : HubBranch true) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_compact_branches hDense flat_quota_completion hOrdinary reservoir_hub_branch

end Lax902677Proofs.Compact

end
