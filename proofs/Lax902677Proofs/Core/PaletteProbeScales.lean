import Lax902677Proofs.Core.MarkedPalette
import Lax902677Proofs.Core.PaletteMissingBudget
import Lax902677Proofs.Core.PaletteScales
import Lax902677Proofs.Core.PaletteSchedule
import Lax902677Proofs.Core.Segments
import Lax902677Proofs.RootedOrientation

/-! ## Palette Observations -/

section

/-! Translating adaptive palette occupancy into counts on the actual partial tree. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev BatchObservation (T : SimpleGraph V) (old new : Finset V) :=
  new ⊕ BatchEdges T old new

def batchCoordinate (T : SimpleGraph V) (old new : Finset V) (slot : new ↪ Fin 4) :
    BatchObservation T old new → Fin 4
  | .inl v => slot v
  | .inr e => slot e.val.1

def batchOffset (T : SimpleGraph V) (old new : Finset V) (label : V → G) :
    BatchObservation T old new → G
  | .inl _ => 0
  | .inr e => label e.val.2.val

omit [DecidableEq V] in
theorem batch_observations_card (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    {E : ℕ} (hEdges : Fintype.card (BatchEdges T old new) ≤ new.card * E) :
    Fintype.card (BatchObservation T old new) ≤ (E + 1) * new.card := by
  rw [Fintype.card_sum, Fintype.card_coe, Nat.add_mul, one_mul, Nat.mul_comm E]
  omega

theorem sum_stage_card (batch : ℕ → Finset V) (k : ℕ)
    (hDisj : ∀ j < k, Disjoint (stageVertices ∅ batch j) (batch j)) :
    ∑ j ∈ range k, (batch j).card = (stageVertices ∅ batch k).card := by
  induction k with
  | zero => simp [stageVertices]
  | succ k ih =>
    rw [sum_range_succ, ih (fun j hj => hDisj j (Nat.lt_succ_of_lt hj)), stageVertices,
      card_union_of_disjoint (hDisj k (Nat.lt_succ_self k))]

omit [Fintype G] in
/-- A proposal contributes one test for each new vertex and one for each
edge crossing from the new batch to the previous sites. -/
theorem batch_occupation_increment (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new)
    (hInd : ∀ u ∈ new, ∀ v ∈ new, ¬ T.Adj u v) (slot : new ↪ Fin 4)
    (label : V → G) (d : G) (p : G × G × G) (probe : Finset G) :
    let after := extendQuartet new slot label d p
    (((old ∪ new).image after ∩ probe).card : ℝ) +
        ((batchOldColours T (old ∪ new) after ∩ probe).card : ℝ) ≤
      ((old.image label ∩ probe).card : ℝ) + ((batchOldColours T old label ∩ probe).card : ℝ) +
        quartetOccupancy d (batchCoordinate T old new slot) (batchOffset T old new label) probe p := by
  classical
  dsimp only
  let after := extendQuartet new slot label d p
  let readout (x : BatchObservation T old new) := quartet d p (batchCoordinate T old new slot x) +
    batchOffset T old new label x
  let vertex (x : new) := readout (.inl x)
  let colour (e : BatchEdges T old new) := readout (.inr e)
  have hOld {x : V} (hx : x ∈ old) : after x = label x := by
    exact dif_neg (fun h => disjoint_left.mp hDisj hx h)
  have hNew {x : V} (hx : x ∈ new) : after x = vertex ⟨x, hx⟩ := by
    change extendQuartet new slot label d p x = quartet d p (slot ⟨x, hx⟩) + 0
    rw [extendQuartet, dif_pos hx, add_zero]
  have hCross (e : BatchEdges T old new) : after e.val.1.val + after e.val.2.val = colour e := by
    rw [hNew e.val.1.property, hOld e.val.2.property]
    change quartet d p (slot e.val.1) + 0 + label e.val.2.val = _
    rw [add_zero]
    rfl
  let vHits := (univ : Finset new).filter (fun v => vertex v ∈ probe)
  let eHits := (univ : Finset (BatchEdges T old new)).filter (fun e => colour e ∈ probe)
  have hRows : (old ∪ new).image after ∩ probe ⊆ (old.image label ∩ probe) ∪ vHits.image vertex := by
    intro x hx
    obtain ⟨ha, ht⟩ := mem_inter.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    rcases mem_union.mp hv with hv | hv
    · rw [hOld hv] at ht ⊢
      exact mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr ⟨v, hv, rfl⟩, ht⟩)
    · rw [hNew hv] at ht ⊢
      exact mem_union_right _ (mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
  have hColours : batchOldColours T (old ∪ new) after ∩ probe ⊆
      (batchOldColours T old label ∩ probe) ∪ eHits.image colour := by
    intro x hx
    obtain ⟨ha, ht⟩ := mem_inter.mp hx
    obtain ⟨⟨v, w⟩, hPair, rfl⟩ := mem_image.mp ha
    obtain ⟨hMem, hAdj⟩ := mem_filter.mp hPair
    obtain ⟨hv, hw⟩ := mem_product.mp hMem
    change T.Adj v w at hAdj
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
    · rw [hOld hv, hOld hw] at ht ⊢
      exact mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr ⟨(v, w),
        mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, hAdj⟩, rfl⟩, ht⟩)
    · let e : BatchEdges T old new := ⟨(⟨w, hw⟩, ⟨v, hv⟩), hAdj.symm⟩
      have he : after v + after w = colour e := (add_comm ..).trans (hCross e)
      rw [he] at ht ⊢
      exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
    · let e : BatchEdges T old new := ⟨(⟨v, hv⟩, ⟨w, hw⟩), hAdj⟩
      rw [show after v + after w = colour e from hCross e] at ht ⊢
      exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
    · exact (hInd v hv w hw hAdj).elim
  have hV := (card_le_card hRows).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hE := (card_le_card hColours).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hScore : quartetOccupancy d (batchCoordinate T old new slot) (batchOffset T old new label) probe p =
      (vHits.card : ℝ) + (eHits.card : ℝ) := by
    unfold quartetOccupancy
    rw [Fintype.sum_sum_type]
    calc
      _ = (∑ v : new, if vertex v ∈ probe then (1 : ℝ) else 0) +
          (∑ e : BatchEdges T old new, if colour e ∈ probe then (1 : ℝ) else 0) := by
        congr 1 <;> apply sum_congr rfl
        · intro v _
          have he : quartet d p (batchCoordinate T old new slot (.inl v)) +
              batchOffset T old new label (.inl v) = vertex v := rfl
          by_cases hv : vertex v ∈ probe <;> simp only [he, hv, ite_true, ite_false]
        · intro e _
          have he : quartet d p (batchCoordinate T old new slot (.inr e)) +
              batchOffset T old new label (.inr e) = colour e := rfl
          by_cases hv : colour e ∈ probe <;> simp only [he, hv, ite_true, ite_false]
      _ = _ := by simp only [vHits, eHits, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hScore]
  have hv : (((old ∪ new).image after ∩ probe).card : ℝ) ≤
      ((old.image label ∩ probe).card : ℝ) + vHits.card := by exact_mod_cast hV
  have he : ((batchOldColours T (old ∪ new) after ∩ probe).card : ℝ) ≤
      ((batchOldColours T old label ∩ probe).card : ℝ) + eHits.card := by exact_mod_cast hE
  linarith

theorem paletteSchedule_occupation_le_history (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → G) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4)
    (displacement : ℕ → G) (probe : Finset G) (k : ℕ)
    (hDisj : ∀ j < k, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j < k, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (path : Fin k → G × G × G) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot displacement
    (((old k).image (label k path) ∩ probe).card : ℝ) +
        ((batchOldColours T (old k) (label k path) ∩ probe).card : ℝ) ≤
      historyScore (fun j history => quartetOccupancy (displacement j)
        (batchCoordinate T (old j) (batch j) (slot j))
        (batchOffset T (old j) (batch j) (label j history)) probe) k path := by
  induction k with
  | zero => simp [historyScore, stageVertices, batchOldColours]
  | succ k ih =>
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot displacement
    have hLast := Nat.lt_succ_self k
    have hStep := batch_occupation_increment T (old k) (batch k) (hDisj k hLast) (hInd k hLast)
      (slot k) (label k (Fin.init path)) (displacement k) (path (Fin.last k)) probe
    have hEarlier := ih (fun j hj => hDisj j (Nat.lt_succ_of_lt hj))
      (fun j hj => hInd j (Nat.lt_succ_of_lt hj)) (Fin.init path)
    exact hStep.trans (add_le_add hEarlier le_rfl)

theorem exists_palette_labelling_with_probes {C : Type*} [Fintype C] (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → G) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4)
    (displacement : ℕ → G) (k : ℕ)
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (hBudget : ∀ j < k, ∀ label : V → G,
      let old := stageVertices ∅ batch j
      let E := BatchEdges T old (batch j)
      2 * (4 * (old.image label).card + Fintype.card E * (batchOldColours T old label).card +
        16 + (Fintype.card E) ^ 2) ≤ Fintype.card G)
    {E : ℕ} (hEdges : ∀ j, Fintype.card (BatchEdges T (stageVertices ∅ batch j) (batch j)) ≤
      (batch j).card * E) (probe : C → Finset G)
    {H w : ℝ} (hH : 0 < H) (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hSize : ∀ j, ((E + 1 : ℕ) : ℝ) * (batch j).card ≤ H) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ path : Fin k → G × G × G,
      let old := stageVertices ∅ batch k
      let label := paletteScheduleLabel initial batch slot displacement k path
      RainbowOn T old label ∧ ∀ c,
        (((old.image label ∩ probe c).card : ℝ) + ((batchOldColours T old label ∩ probe c).card : ℝ)) <
          w * (2 * ((E + 1 : ℕ) : ℝ) * old.card * (probe c).card / Fintype.card G) + b c * H / Real.log w := by
  classical
  have hEmpty : RainbowOn T (∅ : Finset V) initial := by simp [RainbowOn, Set.InjOn]
  obtain ⟨next, hDom, hRainbow⟩ := exists_palette_schedule_law T initial ∅ hEmpty batch slot displacement k
    (fun j _ => hDisj j) (fun j _ => hInd j) hBudget
  let old := stageVertices ∅ batch
  let label := paletteScheduleLabel initial batch slot displacement
  let Obs (j : ℕ) := BatchObservation T (old j) (batch j)
  let _ (j : ℕ) : Fintype (Obs j) := inferInstanceAs (Fintype (BatchObservation T (old j) (batch j)))
  have hCard (j : ℕ) : (Fintype.card (Obs j) : ℝ) ≤ ((E + 1 : ℕ) : ℝ) * (batch j).card := by
    exact_mod_cast batch_observations_card T (old j) (batch j) (hEdges j)
  obtain ⟨path, hPath, hCount⟩ := exists_palette_exposure_with_probes next hDom Obs
    (fun j => batchCoordinate T (old j) (batch j) (slot j))
    (fun j history => batchOffset T (old j) (batch j) (label j history)) displacement probe
    hH hw hLog (fun j => (hCard j).trans (hSize j)) k b hFail
  refine ⟨path, hRainbow k le_rfl path hPath, fun c => ?_⟩
  apply ((paletteSchedule_occupation_le_history T initial batch slot displacement (probe c) k
    (fun j _ => hDisj j) (fun j _ => hInd j) path).trans_lt (hCount c)).trans_le
  gcongr
  calc
    _ ≤ ∑ j ∈ range k, 2 * (((E + 1 : ℕ) : ℝ) * (batch j).card) * (probe c).card / Fintype.card G := by
      exact sum_le_sum (fun j _ => by gcongr; exact hCard j)
    _ = _ := by
      have hs : (∑ j ∈ range k, ((batch j).card : ℝ)) = ((old k).card : ℝ) := by
        exact_mod_cast sum_stage_card batch k (fun j _ => hDisj j)
      rw [← hs]
      simp only [mul_sum, sum_mul, sum_div]
      apply sum_congr rfl
      intro j _
      ring

end Lax902677Proofs.Compact

end

/-! ## Palette Ordering -/

section

/-! The earlier-neighbour bounds for the palette's marked-then-downward exposure. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Away from the marks, the earlier neighbours are the parent and the already
marked children. Under the closure property this gives at most two tests. -/
theorem earlierNeighbours_le_marked_children (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (marked old : Finset V) (v : V) (hEarlier : ∀ u ∈ old, u ∉ marked → depth u ≤ depth v) :
    (old.filter (T.Adj v)).card ≤ 1 + (markedChildren parent marked v).card := by
  classical
  let up := (univ : Finset V).filter (fun u => parent v = some u)
  have hUp : up.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu x hx
    exact Option.some.inj ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hx).2)
  have hSub : old.filter (T.Adj v) ⊆ up ∪ markedChildren parent marked v := by
    intro u hu
    obtain ⟨huOld, huAdj⟩ := mem_filter.mp hu
    rcases hOrientation v u huAdj with hUp | hDown
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hUp⟩)
    · have huMarked : u ∈ marked := by
        by_contra h
        exact (not_lt_of_ge (hEarlier u huOld h)) (hDepth u v hDown)
      exact mem_union_right _ (mem_filter.mpr ⟨huMarked, hDown⟩)
  exact (card_le_card hSub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hUp _))

theorem rootedForest_parent_orientation {T : SimpleGraph V} (hT : T.IsTree) (root : V) :
    ∃ parent : {v : V // v ≠ root} → Option {v : V // v ≠ root},
      (∀ u v, T.Adj u.val v.val → parent u = some v ∨ parent v = some u) ∧
      ∀ u v, parent u = some v → T.dist v.val root < T.dist u.val root := by
  classical
  let O := RootedOrientation.ofTree hT root
  let parent (u : {v : V // v ≠ root}) : Option {v : V // v ≠ root} :=
    if hp : O.parent u ≠ root then some ⟨O.parent u, hp⟩ else none
  have hParent (u v : {v : V // v ≠ root}) : parent u = some v ↔ O.parent u = v.val := by
    by_cases hu : O.parent u ≠ root
    · simp only [parent, dif_pos hu, Option.some.injEq, Subtype.ext_iff]
    · have he := not_ne_iff.mp hu
      simp [parent, he, Ne.symm v.property]
  refine ⟨parent, ?_, ?_⟩
  · intro u v hAd
    let e : T.edgeSet := ⟨s(u.val, v.val), hAd⟩
    obtain ⟨x, hx, _⟩ := O.edge_is_parent_edge hT e
    have hEq : s(x.val, O.parent x) = s(u.val, v.val) := congrArg Subtype.val hx
    rcases (Sym2.mk_eq_mk_iff (p := (x.val, O.parent x)) (q := (u.val, v.val))).mp hEq with he | he
    · have hxU : x = u := Subtype.ext (congrArg Prod.fst he)
      subst x
      exact Or.inl ((hParent u v).mpr (congrArg Prod.snd he))
    · have hxV : x = v := Subtype.ext (congrArg Prod.fst he)
      subst x
      exact Or.inr ((hParent v u).mpr (congrArg Prod.snd he))
  · intro u v h
    have he := O.parentDistance u
    rw [(hParent u v).mp h] at he
    omega

end Lax902677Proofs.Compact

end

/-! ## Palette Tree Core -/

section

/-! Select the distinguished nonleaf and the digit groups in the actual tree core. -/

namespace Lax902677Proofs.Compact

open Finset

variable {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]

theorem exists_palette_tree_groups [Fintype (skeletonVertices T)] (hT : T.IsTree) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w)
    (hSparse : ((ActiveMass.nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j D : ℕ} (hD : 0 < D) (hj : 64 * D ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j) :
    ∃ missing : skeletonVertices T,
      let U := T.induce (skeletonVertices T)
      let W := {u : skeletonVertices T // u ≠ missing}
      let core := U.induce {u : skeletonVertices T | u ≠ missing}
      U.degree missing ≤ 2 ∧ T.degree missing.val * Fintype.card (skeletonVertices T) ≤ 8 * n ∧
      ∃ (parent : W → Option W) (marked : Finset W)
        (group : (Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) ↪ marked),
        (∀ u v : W, core.Adj u v → parent u = some v ∨ parent v = some u) ∧
        (∀ u v : W, parent u = some v → U.dist v.val missing < U.dist u.val missing) ∧
        (∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1) ∧
        (∀ i, (core.induce (marked : Set W)).degree (group i) ≤ 8) ∧
        (∀ i k, ¬ core.Adj (group i).val (group k).val) ∧
        ∀ i, let q := leafNeighbourCount T (group i).val.val.val
          w ^ 64 ≤ (q : ℝ) ∧ (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * q := by
  classical
  obtain ⟨first, hFirst⟩ := exists_first_palette_parents T hT.connected hn hw hSparse hFlat
  have hN : 0 < j + 1 := by omega
  have hCore : 0 < Fintype.card (skeletonVertices T) :=
    Fintype.card_pos_iff.mpr ⟨first ⟨0, hN⟩⟩
  obtain ⟨missing, hMissingDeg, hMissingOut⟩ := exists_missing_colour_vertex hT hCore
  refine ⟨missing, hMissingDeg, by simpa only [Fintype.card_fin] using hMissingOut, ?_⟩
  let U := T.induce (skeletonVertices T)
  let W := {u : skeletonVertices T // u ≠ missing}
  let core := U.induce {u : skeletonVertices T | u ≠ missing}
  have hU := skeleton_isTree hT missing.property
  obtain ⟨parent, hOrient, hDepth⟩ := rootedForest_parent_orientation hU missing
  let kept := (univ : Finset (Fin (j + 1))).filter (fun k => first k ≠ missing)
  let removed := (univ : Finset (Fin (j + 1))).filter (fun k => first k = missing)
  have hRemoved : removed.card ≤ 1 := card_le_one.mpr (fun i hi k hk => first.injective
    ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))
  have hSplit : kept.card + removed.card = j + 1 := by
    simpa [kept, removed] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin (j + 1)))) (fun k => first k ≠ missing)
  let candidate (k : kept) : W := ⟨first k.val, (mem_filter.mp k.property).2⟩
  have hInj : Function.Injective candidate := fun _ _ he => Subtype.ext (first.injective (congrArg Subtype.val he))
  let H := (univ : Finset kept).image candidate
  have hCard : H.card = kept.card := by
    rw [show H = (univ : Finset kept).image candidate from rfl, card_image_of_injective _ hInj, card_univ,
      Fintype.card_coe]
  obtain ⟨marked, group, hH, _, hClosed, hGroup, hIndependent⟩ :=
    exists_marked_palette_groups core (hU.isAcyclic.induce _) parent H hD hj (by omega) (by omega)
  refine ⟨parent, marked, group, hOrient, hDepth, hClosed, fun i => (hGroup i).2, hIndependent, ?_⟩
  intro i
  have hm : (group i).val ∈ H := (hGroup i).1
  obtain ⟨k, _, hk⟩ := mem_image.mp hm
  have hSame : (group i).val.val = first k.val := (congrArg Subtype.val hk).symm
  simpa only [hSame] using hFirst k.val

end Lax902677Proofs.Compact

end

/-! ## Palette Core Schedule -/

section

/-! The marked vertices and the four-parent groups give an ordered batch schedule. -/

namespace Lax902677Proofs.Compact

open Finset RankedAffine

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem stageVertices_filter_rank (sites : Finset V) (time : V → ℕ) (j : ℕ) :
    stageVertices ∅ (fun i => sites.filter (fun x => time x = i)) j =
      sites.filter (fun x => time x < j) := by
  induction j with
  | zero => simp [stageVertices]
  | succ j ih =>
    rw [stageVertices, ih]
    ext x
    by_cases hx : x ∈ sites <;> simp [hx]; omega

/-- The nongroup marks are scheduled by depth, then each group is exposed
as one batch, then the unmarked vertices are scheduled by depth. -/
theorem exists_palette_core_schedule (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (sites marked : Finset V) (hMarked : marked ⊆ sites)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    {B : ℕ} (group : (Fin B × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val) :
    ∃ (k : ℕ) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (stage : Fin B ↪ Fin k),
      stageVertices ∅ batch k = sites ∧
      (∀ j, stageVertices ∅ batch j ⊆ sites) ∧
      (∀ j, Disjoint (stageVertices ∅ batch j) (batch j)) ∧
      (∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v) ∧
      (∀ j, Fintype.card (BatchEdges T (stageVertices ∅ batch j) (batch j)) ≤ (batch j).card * 8) ∧
      ∀ (i : Fin B) (s : Fin 4), ∃ h : (group (i, s)).val ∈ batch (stage i).val,
        slot (stage i).val ⟨(group (i, s)).val, h⟩ = s := by
  classical
  let tag := Fintype.equivFin V
  let N := Fintype.card V
  let L := (∑ v, depth v) + 1
  let cut := L * N
  let idx (v : V) := depth v * N + (tag v).val
  let vGroup := group.trans (Function.Embedding.subtype fun x => x ∈ marked)
  let groupSites := (univ : Finset (Fin B × Fin 4)).image vGroup
  have hIdx (v : V) : idx v < cut := by
    have hd : depth v < L := by
      have hs : depth v ≤ ∑ u, depth u := single_le_sum (fun u _ => Nat.zero_le (depth u)) (mem_univ v)
      dsimp [L]
      omega
    have ht : (tag v).val < N := (tag v).isLt
    calc
      idx v < (depth v + 1) * N := by simp only [idx, Nat.add_mul, one_mul]; omega
      _ ≤ cut := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)
  have hIdxDepth {u v : V} (h : idx u ≤ idx v) : depth u ≤ depth v := by
    by_contra! hd
    have ht : (tag v).val < N := (tag v).isLt
    have huv : (depth v + 1) * N ≤ depth u * N := Nat.mul_le_mul_right _ hd
    simp only [Nat.add_mul, one_mul] at huv
    dsimp [idx] at h
    omega
  have hIdxInj : Function.Injective idx := by
    intro u v h
    have hd := le_antisymm (hIdxDepth h.le) (hIdxDepth h.ge)
    apply tag.injective
    apply Fin.ext
    dsimp [idx] at h
    rw [hd] at h
    omega
  have hGroupSite (i : Fin B) (s : Fin 4) : vGroup (i, s) ∈ groupSites :=
    mem_image.mpr ⟨(i, s), mem_univ _, rfl⟩
  let time (v : V) : ℕ :=
    if h : v ∈ groupSites then cut + (mem_image.mp h).choose.1.val
    else if v ∈ marked then idx v else cut + B + idx v
  have hTimeGroup (i : Fin B) (s : Fin 4) : time (vGroup (i, s)) = cut + i.val := by
    simp only [time, dif_pos (hGroupSite i s)]
    have he := vGroup.injective (mem_image.mp (hGroupSite i s)).choose_spec.2
    rw [he]
  have hTimeMark {v : V} (hv : v ∈ marked) (hg : v ∉ groupSites) : time v = idx v := by
    simp only [time, dif_neg hg, if_pos hv]
  have hTimeOther {v : V} (hv : v ∉ marked) : time v = cut + B + idx v := by
    have hg : v ∉ groupSites := by
      intro h
      obtain ⟨q, _, rfl⟩ := mem_image.mp h
      exact hv (group q).property
    simp only [time, dif_neg hg, if_neg hv]
  let k := cut + B + cut
  let stage : Fin B ↪ Fin k :=
    ⟨fun i => ⟨cut + i.val, by have := i.isLt; dsimp [k]; omega⟩,
      fun _ _ h => Fin.ext (by simpa only [Nat.add_left_cancel_iff] using congrArg Fin.val h)⟩
  let batch (j : ℕ) := sites.filter (fun x => time x = j)
  let old (j : ℕ) := stageVertices ∅ batch j
  have hOld (j : ℕ) : old j = sites.filter (fun x => time x < j) := stageVertices_filter_rank _ _ _
  have hAtGroup (i : Fin B) : batch (stage i).val = (univ : Finset (Fin 4)).image (fun s => vGroup (i, s)) := by
    ext v
    constructor
    · intro hv
      have ht : time v = cut + i.val := (mem_filter.mp hv).2
      by_cases hg : v ∈ groupSites
      · obtain ⟨⟨j, s⟩, _, rfl⟩ := mem_image.mp hg
        have he : j = i := Fin.ext (by rw [hTimeGroup] at ht; omega)
        subst j
        exact mem_image.mpr ⟨s, mem_univ _, rfl⟩
      · have hi := i.isLt
        have hb := hIdx v
        by_cases hm : v ∈ marked
        · rw [hTimeMark hm hg] at ht
          omega
        · rw [hTimeOther hm] at ht
          omega
    · intro hv
      obtain ⟨s, _, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨hMarked (group (i, s)).property, hTimeGroup i s⟩
  have hRange {j : ℕ} (h : cut ≤ j ∧ j < cut + B) : ∃ i : Fin B, (stage i).val = j :=
    ⟨⟨j - cut, by omega⟩, by change cut + (j - cut) = j; omega⟩
  have hOrd {j : ℕ} (hj : ¬ (cut ≤ j ∧ j < cut + B)) {v : V} (hv : v ∈ batch j) :
      (j < cut ∧ v ∈ marked ∧ time v = idx v) ∨
        (cut + B ≤ j ∧ v ∉ marked ∧ time v = cut + B + idx v) := by
    have ht : time v = j := (mem_filter.mp hv).2
    have hb := hIdx v
    by_cases hg : v ∈ groupSites
    · obtain ⟨⟨i, s⟩, _, rfl⟩ := mem_image.mp hg
      rw [hTimeGroup] at ht
      have hi := i.isLt
      omega
    · by_cases hm : v ∈ marked
      · have he := hTimeMark hm hg
        exact Or.inl ⟨by omega, hm, he⟩
      · have he := hTimeOther hm
        exact Or.inr ⟨by omega, hm, he⟩
  have hOrdUnique {j : ℕ} (hj : ¬ (cut ≤ j ∧ j < cut + B)) {u v : V}
      (hu : u ∈ batch j) (hv : v ∈ batch j) : u = v := by
    have htu : time u = j := (mem_filter.mp hu).2
    have htv : time v = j := (mem_filter.mp hv).2
    apply hIdxInj
    rcases hOrd hj hu with ⟨hl, _, h₁⟩ | ⟨hr, _, h₁⟩ <;>
      rcases hOrd hj hv with ⟨hl', _, h₂⟩ | ⟨hr', _, h₂⟩ <;> omega
  have hCount (j : ℕ) : (batch j).card ≤ 4 := by
    by_cases hj : cut ≤ j ∧ j < cut + B
    · obtain ⟨i, rfl⟩ := hRange hj
      rw [hAtGroup i]
      exact card_image_le.trans (by simp)
    · exact (card_le_one.mpr (fun _ hu _ hv => hOrdUnique hj hu hv)).trans (by decide)
  let groupIndex (j : ℕ) (h : cut ≤ j ∧ j < cut + B) : Fin B := ⟨j - cut, by omega⟩
  have hStage (j : ℕ) (h : cut ≤ j ∧ j < cut + B) : (stage (groupIndex j h)).val = j := by
    change cut + (j - cut) = j
    omega
  have hGroupBatch (j : ℕ) (h : cut ≤ j ∧ j < cut + B) (u : batch j) :
      ∃ s : Fin 4, vGroup (groupIndex j h, s) = u.val := by
    have he : batch j = (univ : Finset (Fin 4)).image (fun s => vGroup (groupIndex j h, s)) :=
      (congrArg batch (hStage j h)).symm.trans (hAtGroup _)
    have hMem : u.val ∈ (univ : Finset (Fin 4)).image (fun s => vGroup (groupIndex j h, s)) := he ▸ u.property
    obtain ⟨s, _, hs⟩ := mem_image.mp hMem
    exact ⟨s, hs⟩
  let slot (j : ℕ) : batch j ↪ Fin 4 :=
    if h : cut ≤ j ∧ j < cut + B then
      ⟨fun v => (hGroupBatch j h v).choose,
        fun u v hEq => Subtype.ext ((hGroupBatch j h u).choose_spec.symm.trans
          ((congrArg (fun s => vGroup (groupIndex j h, s)) hEq).trans (hGroupBatch j h v).choose_spec))⟩
    else ((Fintype.equivFin (batch j)).toEmbedding.trans (Fin.castLEEmb (by
      rw [Fintype.card_coe]; exact hCount j)))
  refine ⟨k, batch, slot, stage, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change old k = sites
    rw [hOld k]
    ext v
    simp only [mem_filter, and_iff_left_iff_imp]
    intro _
    have hb := hIdx v
    by_cases hg : v ∈ groupSites
    · obtain ⟨⟨i, s⟩, _, rfl⟩ := mem_image.mp hg
      rw [hTimeGroup]
      have hi := i.isLt
      dsimp [k]
      omega
    · by_cases hm : v ∈ marked
      · rw [hTimeMark hm hg]
        dsimp [k]
        omega
      · rw [hTimeOther hm]
        dsimp [k]
        omega
  · intro j
    change old j ⊆ sites
    rw [hOld j]
    exact filter_subset _ _
  · intro j
    change Disjoint (old j) (batch j)
    rw [disjoint_left, hOld j]
    intro v hv hw
    exact (ne_of_lt (mem_filter.mp hv).2) (mem_filter.mp hw).2
  · intro j u hu v hv
    by_cases hj : cut ≤ j ∧ j < cut + B
    · obtain ⟨i, rfl⟩ := hRange hj
      rw [hAtGroup i] at hu hv
      obtain ⟨s, _, rfl⟩ := mem_image.mp hu
      obtain ⟨t, _, rfl⟩ := mem_image.mp hv
      exact hGroupInd (i, s) (i, t)
    · rw [← hOrdUnique hj hu hv]
      exact T.loopless.irrefl u
  · intro j
    apply card_batchEdges_le T (old j) (batch j) (L := 8)
    intro u
    have hMarkedOld (h : j ≤ cut + B) : old j ⊆ marked := by
      intro v hv
      by_contra hn
      rw [hOld] at hv
      have ht := (mem_filter.mp hv).2
      rw [hTimeOther hn] at ht
      omega
    have hDegree {v : V} (hv : v ∈ marked) (h : old j ⊆ marked) :
          Fintype.card {x : old j // T.Adj v x.val} ≤ (T.induce (marked : Set V)).degree ⟨v, hv⟩ := by
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_le_of_injective
          (fun x => (⟨⟨x.val.val, h x.val.property⟩, x.property⟩ :
            (T.induce (marked : Set V)).neighborSet ⟨v, hv⟩))
          (fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) he)))
    by_cases hj : cut ≤ j ∧ j < cut + B
    · let i := groupIndex j hj
      obtain ⟨s, hs⟩ := hGroupBatch j hj u
      have hm : u.val ∈ marked := by rw [← hs]; exact (group (i, s)).property
      exact (hDegree hm (hMarkedOld hj.2.le)).trans (by
        have he : (⟨u.val, hm⟩ : marked) = group (i, s) := Subtype.ext hs.symm
        rw [he]; exact hGroupDeg (i, s))
    · rcases hOrd hj u.property with ⟨hEarly, hm, hu⟩ | ⟨_, hm, hu⟩
      · have hEarlier (x : V) (hx : x ∈ old j) (ha : T.Adj u.val x) :
            parent u.val = some x := by
          have ht := (mem_filter.mp (hOld j ▸ hx)).2
          have huj : time u.val = j := (mem_filter.mp u.property).2
          have hg : x ∉ groupSites := by
            intro hg
            obtain ⟨⟨i, s⟩, _, rfl⟩ := mem_image.mp hg
            rw [hTimeGroup] at ht
            omega
          rw [hTimeMark (hMarkedOld (by omega) hx) hg] at ht
          have hdx : depth x ≤ depth u.val := hIdxDepth (by omega)
          exact (hOrientation _ _ ha).resolve_right (fun hc => (not_lt_of_ge hdx) (hDepth _ _ hc))
        have hOne (x y : {x : old j // T.Adj u.val x.val}) : x = y := by
          apply Subtype.ext
          apply Subtype.ext
          exact Option.some.inj ((hEarlier _ x.val.property x.property).symm.trans
            (hEarlier _ y.val.property y.property))
        have hSub : Subsingleton {x : old j // T.Adj u.val x.val} := ⟨hOne⟩
        exact (Fintype.card_le_one_iff_subsingleton.mpr hSub).trans (by decide)
      · have hEarlier (x : V) (hx : x ∈ old j) (hn : x ∉ marked) : depth x ≤ depth u.val := by
          have ht := (mem_filter.mp (hOld j ▸ hx)).2
          have huj : time u.val = j := (mem_filter.mp u.property).2
          rw [hTimeOther hn] at ht
          exact hIdxDepth (by omega)
        let e : {x : old j // T.Adj u.val x.val} ≃ (old j).filter (T.Adj u.val) :=
          { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨x.val.property, x.property⟩⟩
            invFun := fun x => ⟨⟨x.val, (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_coe]
        exact (earlierNeighbours_le_marked_children T parent depth hOrientation hDepth marked (old j)
          u.val hEarlier).trans (by have := hClosed _ hm; omega)
  · intro i s
    have hMem : (group (i, s)).val ∈ batch (stage i).val := by
      rw [hAtGroup]
      exact mem_image.mpr ⟨s, mem_univ _, rfl⟩
    refine ⟨hMem, ?_⟩
    have hi := i.isLt
    have hj : cut ≤ (stage i).val ∧ (stage i).val < cut + B := by change cut ≤ cut + i.val ∧ cut + i.val < cut + B; omega
    simp only [slot, dif_pos hj]
    let v : batch (stage i).val := ⟨(group (i, s)).val, hMem⟩
    let chosen := (hGroupBatch (stage i).val hj v).choose
    change chosen = s
    have hI : groupIndex (stage i).val hj = i := stage.injective (Fin.ext (hStage (stage i).val hj))
    have hChosen : vGroup (groupIndex (stage i).val hj, chosen) = vGroup (i, s) :=
      (hGroupBatch (stage i).val hj v).choose_spec
    exact congrArg Prod.snd (vGroup.injective (by simpa only [hI] using hChosen))

end Lax902677Proofs.Compact

end

/-! ## Palette Core Label -/

section

/-! Expose the core, respecting each digit relation and all prescribed occupancy tests. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exists_palette_core_labelling {C : Type*} [Fintype C] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (sites marked : Finset V) (hMarked : marked ⊆ sites)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    {B : ℕ} (group : (Fin B × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val)
    (step : Fin B → G) (probe : C → Finset G)
    (hBudget : 2 * (36 * sites.card + 1040) ≤ Fintype.card G)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ label : V → G, RainbowOn T sites label ∧
      (∀ i, (label (group (i, 1)).val - label (group (i, 0)).val) +
        (label (group (i, 3)).val - label (group (i, 2)).val) = step i) ∧
      ∀ c, (((sites.image label ∩ probe c).card : ℝ) +
        ((batchOldColours T sites label ∩ probe c).card : ℝ)) <
          w * (18 * sites.card * (probe c).card / Fintype.card G) + b c * 36 / Real.log w := by
  classical
  obtain ⟨k, batch, slot, stage, hSites, hPrior, hDisj, hInd, hEdges, hGroups⟩ :=
    exists_palette_core_schedule T parent depth hOrientation hDepth sites marked hMarked hClosed group hGroupDeg hGroupInd
  let displacement (j : ℕ) : G := if h : ∃ i : Fin B, (stage i).val = j then step h.choose else 0
  have hAt (i : Fin B) : displacement (stage i).val = step i := by
    have h : ∃ t : Fin B, (stage t).val = (stage i).val := ⟨i, rfl⟩
    simp only [displacement, dif_pos h, stage.injective (Fin.ext h.choose_spec)]
  have hBatch (j : ℕ) : (batch j).card ≤ 4 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective (slot j) (slot j).injective
  have hRejection (j : ℕ) (_ : j < k) (label : V → G) :=
    palette_batch_budget T hT (stageVertices ∅ batch j) (batch j) label (card_le_card (hPrior j))
      ((hEdges j).trans (Nat.mul_le_mul_right 8 (hBatch j))) hBudget
  obtain ⟨path, hLab, hProbe⟩ := exists_palette_labelling_with_probes T (fun _ => 0) batch slot displacement k
    hDisj hInd hRejection hEdges probe (by norm_num : (0 : ℝ) < 36) hw hLog
    (fun j => by
      have hj : ((batch j).card : ℝ) ≤ 4 := by exact_mod_cast hBatch j
      norm_num
      linarith) b hFail
  let label := paletteScheduleLabel (fun _ => 0) batch slot displacement k path
  refine ⟨label, hSites ▸ hLab, fun i => ?_, ?_⟩
  · have hCoord (s : Fin 4) : label (group (i, s)).val = quartet (step i) (path (stage i)) s := by
      obtain ⟨hMem, hSlot⟩ := hGroups i s
      have he := paletteScheduleLabel_at_batch (fun _ => (0 : G)) ∅ batch slot displacement
        (fun j _ => hDisj j) path (stage i).isLt ⟨(group (i, s)).val, hMem⟩
      change label (group (i, s)).val =
        quartet (displacement (stage i).val) (path (stage i)) (slot (stage i).val ⟨(group (i, s)).val, hMem⟩) at he
      rw [hAt i, hSlot] at he
      exact he
    simp only [hCoord]
    exact quartet_displacement (step i) (path (stage i))
  · simpa only [hSites, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) * 9 = 18 by norm_num] using hProbe

theorem exists_palette_digit_labelling {C : Type*} [Fintype C] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (sites marked : Finset V) (hMarked : marked ⊆ sites)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    {D M : ℕ} (group : (Fin D × Fin M × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val)
    (step : Fin D → G) (probe : C → Finset G)
    (hBudget : 2 * (36 * sites.card + 1040) ≤ Fintype.card G)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ label : V → G, RainbowOn T sites label ∧
      (∀ j m, (label (group (j, m, 1)).val - label (group (j, m, 0)).val) +
        (label (group (j, m, 3)).val - label (group (j, m, 2)).val) = step j) ∧
      ∀ c, (((sites.image label ∩ probe c).card : ℝ) +
        ((batchOldColours T sites label ∩ probe c).card : ℝ)) <
          w * (18 * sites.card * (probe c).card / Fintype.card G) + b c * 36 / Real.log w := by
  let e := Fintype.equivFin (Fin D × Fin M)
  let group' := (((e.symm.prodCongr (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc ..)).toEmbedding).trans group
  let step' x := step (e.symm x).1
  obtain ⟨label, hLab, hStep, hProbe⟩ := exists_palette_core_labelling T hT parent depth hOrientation hDepth sites
    marked hMarked hClosed group' (fun x => hGroupDeg _) (fun x y => hGroupInd _ _) step' probe hBudget hw hLog b hFail
  refine ⟨label, hLab, fun j m => ?_, hProbe⟩
  have h := hStep (e (j, m))
  simpa [group', step', Equiv.prodAssoc] using h

end Lax902677Proofs.Compact

end

/-! ## Palette Tree Label -/

section

/-! Transfer the marked core schedule and its colour tests back to the original tree. -/

namespace Lax902677Proofs.Compact

open Finset ActiveMass

variable {n : ℕ} [NeZero n]

theorem exists_palette_tree_core_label {C : Type*} [Fintype C] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)]
    (hT : T.IsTree) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w) (hLog : 1 ≤ Real.log w)
    (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j D : ℕ} (hD : 0 < D) (hj : 64 * D ≤ j + 1)
    (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j)
    (hBudget : 2 * (36 * (nonleaves T).card + 1040) ≤ n)
    (step : Fin D → ZMod n) (probe : C → Finset (ZMod n)) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ (missing : skeletonVertices T) (group : (Fin D × Fin ((j + 1) / (32 * D)) × Fin 4) ↪ Fin n)
      (label : Fin n → ZMod n),
      let sites := (nonleaves T).erase missing.val
      RainbowOn T sites label ∧
      (T.induce (skeletonVertices T)).degree missing ≤ 2 ∧
      T.degree missing.val * (nonleaves T).card ≤ 8 * n ∧
      (∀ i, group i ∈ sites ∧ w ^ 64 ≤ (leafNeighbourCount T (group i) : ℝ) ∧
        (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * leafNeighbourCount T (group i)) ∧
      (∀ j k, (label (group (j, k, 1)) - label (group (j, k, 0))) +
        (label (group (j, k, 3)) - label (group (j, k, 2))) = step j) ∧
      ∀ c, (((sites.image label ∩ probe c).card : ℝ) +
        ((batchOldColours T sites label ∩ probe c).card : ℝ)) <
          w * (18 * sites.card * (probe c).card / n) + b c * 36 / Real.log w := by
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
  obtain ⟨lab, hRainbow, hStep, hProbe⟩ := exists_palette_digit_labelling core
    ((skeleton_isTree hT missing.property).isAcyclic.induce _) parent
    (fun x : W => U.dist x.val missing) hOrient hDepth univ marked (subset_univ _) hClosed
    group hGroupDeg hGroupInd step probe hBound (zero_lt_one.trans_le hw) hLog b hFail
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
  refine ⟨missing, group', label, hFinal, hDegree, hExt, fun i => ?_,
    fun j k => ?_, fun c => ?_⟩
  · have hm : group' i ∈ sites := by
      rw [← hSites]
      exact mem_map.mpr ⟨(group i).val, mem_univ _, rfl⟩
    exact ⟨hm, hQuota i⟩
  · simp only [hGroupAt]
    exact hStep j k
  · have hImages : sites.image label = (univ : Finset W).image lab := by
      rw [← hSites, Finset.map_eq_image, image_image]
      exact image_congr (fun x _ => hAt x)
    have hColours := batchOldColours_map (univ : Finset W) place lab label hAdj hAt
    have hSiteCard : sites.card = (univ : Finset W).card := by rw [← hSites, card_map]
    change (((sites.image label ∩ probe c).card : ℝ) + ((batchOldColours T sites label ∩ probe c).card : ℝ)) < _
    rw [hImages, hSiteCard, ← hSites, hColours]
    simpa only [ZMod.card] using hProbe c

end Lax902677Proofs.Compact

end

/-! ## Palette Probe Sets -/

section

/-! Simultaneous tests for segment differences and attainable missing-colour classes. -/

namespace Lax902677Proofs.Compact

open Finset TradePlacement

variable {n D : ℕ} [NeZero n]

abbrev PaletteProbe (n D : ℕ) := (Fin D × ZMod n × ZMod n) ⊕ ZMod n

def paletteDifferenceProbe (r : ℕ) (step h x : ZMod n) : Finset (ZMod n) :=
  badShifts (shiftSegment r 0 h) (shiftSegment r x step)

theorem shiftSegment_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (r : ℕ) (x step : G) : (shiftSegment r x step).card ≤ r + 1 :=
  card_image_le.trans_eq (card_range _)

theorem paletteDifferenceProbe_card_le (r : ℕ) (step h x : ZMod n) :
    (paletteDifferenceProbe r step h x).card ≤ (r + 1) ^ 2 := by
  refine (card_badShifts_le _ _).trans ?_
  rw [pow_two]
  exact Nat.mul_le_mul (shiftSegment_card_le r _ _) (shiftSegment_card_le r _ _)

theorem badShifts_shiftSegment (r : ℕ) (d h x y : ZMod n) :
    badShifts (shiftSegment r x h) (shiftSegment r y d) = paletteDifferenceProbe r d h (y - x) := by
  ext a
  simp only [paletteDifferenceProbe, badShifts, mem_image]
  constructor
  · rintro ⟨⟨v, u⟩, hm, rfl⟩
    obtain ⟨hv, hu⟩ := mem_product.mp hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    refine ⟨((y - x) + j • d, 0 + i • h),
      mem_product.mpr ⟨mem_image.mpr ⟨j, hj, rfl⟩, mem_image.mpr ⟨i, hi, rfl⟩⟩, ?_⟩
    dsimp only
    abel
  · rintro ⟨⟨v, u⟩, hm, rfl⟩
    obtain ⟨hv, hu⟩ := mem_product.mp hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    refine ⟨(y + j • d, x + i • h),
      mem_product.mpr ⟨mem_image.mpr ⟨j, hj, rfl⟩, mem_image.mpr ⟨i, hi, rfl⟩⟩, ?_⟩
    dsimp only
    abel

theorem paletteDifferenceProbe_zero (r : ℕ) (d x : ZMod n) :
    paletteDifferenceProbe r d 0 x = shiftSegment r x d := by
  have hZero : shiftSegment r (0 : ZMod n) 0 = {0} := by
    ext a
    simp only [shiftSegment, mem_image, nsmul_zero, add_zero, mem_singleton]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, mem_range.mpr (Nat.zero_lt_succ _), h.symm⟩⟩
  ext a
  simp only [paletteDifferenceProbe, hZero, badShifts, mem_image]
  constructor
  · rintro ⟨⟨v, u⟩, h, rfl⟩
    obtain ⟨hv, hu⟩ := mem_product.mp h
    rwa [mem_singleton.mp hu, sub_zero]
  · intro ha
    exact ⟨(a, 0), mem_product.mpr ⟨ha, mem_singleton_self _⟩, sub_zero _⟩

theorem paletteDifferenceProbe_negate (r : ℕ) (d h x : ZMod n) :
    (paletteDifferenceProbe r d h x).image (fun a => -a) =
      paletteDifferenceProbe r d h (-x - r • d + r • h) := by
  have hNeg (a b : ZMod n) : -(a - b) = -a - -b := by abel
  have hImage (a t : ZMod n) : (shiftSegment r a t).image (fun v => -v) =
      shiftSegment r (-a - r • t) t := by
    rw [← shiftSegment_neg]
    rw [shiftSegment, shiftSegment, image_image]
    exact image_congr (fun j _ => by simp [add_comm])
  have hShifts (u v : Finset (ZMod n)) : (badShifts u v).image (fun a => -a) =
      badShifts (u.image (fun a => -a)) (v.image (fun a => -a)) := by
    ext a
    simp only [badShifts, mem_image]
    constructor
    · rintro ⟨_, ⟨⟨q, p⟩, h, rfl⟩, rfl⟩
      obtain ⟨hq, hp⟩ := mem_product.mp h
      exact ⟨(-q, -p), mem_product.mpr ⟨mem_image.mpr ⟨q, hq, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩, (hNeg q p).symm⟩
    · rintro ⟨⟨q, p⟩, h, rfl⟩
      obtain ⟨h1,h2⟩ := mem_product.mp h
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h1
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
      exact ⟨q - p, ⟨(q, p), mem_product.mpr ⟨hq, hp⟩, rfl⟩, hNeg q p⟩
  change (badShifts (shiftSegment r 0 h) (shiftSegment r x d)).image (fun a => -a) = _
  rw [hShifts, hImage, hImage, badShifts_shiftSegment]
  congr 1
  abel

noncomputable def paletteProbeSet (r : ℕ) (step : Fin D → ZMod n) (slope : ZMod n) :
    PaletteProbe n D → Finset (ZMod n)
  | .inl (j, h, x) => paletteDifferenceProbe r (step j) h x
  | .inr c => affineValues slope c

theorem paletteProbe_count_le : Fintype.card (PaletteProbe n D) ≤ (D + 1) * n ^ 2 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [PaletteProbe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.add_mul, one_mul]
  have hN : n ≤ n ^ 2 := by nlinarith
  rw [← pow_two]
  exact Nat.add_le_add_left hN _

theorem paletteProbe_failure_sum_lt_one (h : D + 1 < n ^ 2) :
    (∑ _ : PaletteProbe n D, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  refine (palette_probe_failure_bound hn (paletteProbe_count_le (D := D) (n := n))).trans_lt ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (div_lt_one (pow_pos hn' _)).mpr (by exact_mod_cast h)

end Lax902677Proofs.Compact

end

/-! ## Palette Core Probe Bound -/

section

/-! The common error budget for occupation probes and weighted segment tests. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact RankedAffine

variable {n D : ℕ} [NeZero n]

theorem palette_joint_failure_lt_one (h : D + 1 + D < n ^ 2) :
    (∑ _ : PaletteProbe n D, Real.exp (-(4 * Real.log (n : ℝ)))) +
      (∑ _ : Fin D × ZMod n, Real.exp (-(4 * Real.log (n : ℝ)))) < 1 := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hCount : Fintype.card (Fin D × ZMod n) ≤ D * n ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine (add_le_add (palette_probe_failure_bound hn (paletteProbe_count_le (n := n) (D := D)))
    (palette_probe_failure_bound hn hCount)).trans_lt ?_
  rw [← add_div]
  exact (div_lt_one (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by exact_mod_cast h)

noncomputable def paletteCoreProbeBound (n I s : ℕ) (w : ℝ) : ℝ :=
  w * (36 * (I : ℝ) * s / n) + 4 * Real.log n * 36 / Real.log w

noncomputable def paletteCoreSegmentBound (n I r B : ℕ) (w M : ℝ) : ℝ :=
  w * (4 * (2 * ((r : ℝ) + 1) / n) * (2 * I)) + 4 * Real.log n * (328 * B * M) / Real.log w

theorem palette_core_probe_sum {V : Type*} [DecidableEq V] (batch : ℕ → Finset V)
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j)) (k s : ℕ) (w : ℝ) :
    w * (∑ j ∈ range k, 36 * ((batch j).card : ℝ) * s / n) + 4 * Real.log n * 36 / Real.log w =
      paletteCoreProbeBound n (stageVertices ∅ batch k).card s w := by
  have hSum : (∑ j ∈ range k, ((batch j).card : ℝ)) = ((stageVertices ∅ batch k).card : ℝ) := by
    exact_mod_cast sum_stage_card batch k (fun j _ => hDisj j)
  unfold paletteCoreProbeBound
  rw [← hSum]
  simp only [mul_sum, sum_mul, sum_div]

theorem palette_core_probe_small {I B r : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hSmall : paletteCoreProbeBound n I ((r + 1) ^ 2) w ≤ B)
    {s : ℕ} (hs : s ≤ (r + 1) ^ 2) : paletteCoreProbeBound n I s w ≤ B := by
  apply le_trans _ hSmall
  unfold paletteCoreProbeBound
  gcongr

end Lax902677Proofs.Compact

end

/-! ## Palette Probe Scales -/

section

/-! Bound the unweighted probes and all three mean terms by powers of the common scale. -/

namespace Lax902677Proofs.Compact

def paletteProbeCap (D : ℕ) : ℕ := 1 + 144 * D

theorem paletteProbeCap_pos (D : ℕ) : 1 ≤ paletteProbeCap D := by
  unfold paletteProbeCap
  omega

set_option maxRecDepth 4096 in
theorem palette_core_small_of_sparse {n D I r : ℕ} {w : ℝ}
    (hn : 0 < n) (hw : 324 ≤ w) (hLog : Real.log (n : ℝ) / Real.log w = D)
    (hSparse : (I : ℝ) ≤ (n : ℝ) / w ^ 100) (hR : (r : ℝ) ≤ 2 * w) :
    paletteCoreProbeBound n I ((r + 1) ^ 2) w ≤ paletteProbeCap D := by
  have hw₁ : 1 ≤ w := by linarith only [hw]
  have hw₀ : 0 < w := zero_lt_one.trans_le hw₁
  have hr : (r : ℝ) + 1 ≤ 3 * w := by linarith only [hR,hw₁]
  have hCost : w * (36 * ((r : ℝ) + 1) ^ 2) ≤ w ^ 100 := by
    calc
      _ ≤ w * (36 * (3*w) ^ 2) := by gcongr
      _ = 324 * w ^ 3 := by ring
      _ ≤ w * w ^ 3 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = w ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hw₁ (by decide : 4 ≤ 100)
  have hI := (le_div_iff₀ (pow_pos hw₀ 100)).mp hSparse
  have hDirect : w * (36 * (I : ℝ) * ((r : ℝ) + 1) ^ 2 / n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n),one_mul]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hCost (Nat.cast_nonneg I)).trans hI)
    exact le_of_eq (by ring)
  unfold paletteCoreProbeBound paletteProbeCap
  push_cast
  apply add_le_add hDirect
  rw [← hLog]
  exact le_of_eq (by ring)

theorem palette_mean_scale {w n r I b : ℝ}
    (hn : 0 < n) (hw : 1 ≤ w) (hr : 0 ≤ r) (hR : r ≤ 2 * w)
    (hI : 0 ≤ I) (hb : 0 ≤ b) (hSparse : I ≤ n / w ^ 100) (hSites : b ≤ 2 * n / w ^ 36) :
    w * (4 * (2 * (r + 1) / n) * (2 * I)) + w * (2 * b * (r + 1) / n) +
      w * (2 * (n / w ^ 21) * (r + 1) / n) ≤ 120 * (1 / w ^ 16) := by
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hRad : r + 1 ≤ 3 * w := by linarith only [hR,hw]
  have hTwo : n ≤ 2 * n := by linarith only [hn]
  have hCore : I ≤ 2 * n / w ^ 18 :=
    (hSparse.trans (div_le_div_of_nonneg_right hTwo (by positivity))).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hw (by decide : 18 ≤ 100)))
  have hLeaf : b ≤ 2 * n / w ^ 18 :=
    hSites.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hw (by decide : 18 ≤ 36)))
  have hRes : n / w ^ 21 ≤ 2 * n / w ^ 18 :=
    (div_le_div_of_nonneg_right hTwo (by positivity : 0 ≤ w ^ 21)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hw (by decide : 18 ≤ 21)))
  calc
    _ ≤ w * (4 * (2 * (3*w) / n) * (2 * (2*n/w^18))) +
        w * (2 * (2*n/w^18) * (3*w) / n) +
        w * (2 * (2*n/w^18) * (3*w) / n) := by
      gcongr
    _ = _ := by field_simp <;> ring

noncomputable def paletteTailCoefficient (D B : ℕ) : ℝ :=
  16 * (4 * (D : ℝ) * 328 * B + 3 * ((B : ℝ) + 1) + 4 * D * (B + 1) +
    4 * D * (8 * (D : ℝ) + 8) * (B + 1))

theorem paletteTailCoefficient_nonneg (D B : ℕ) : 0 ≤ paletteTailCoefficient D B := by
  unfold paletteTailCoefficient
  positivity

end Lax902677Proofs.Compact

end
