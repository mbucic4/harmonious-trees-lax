import Lax902677Proofs.Core.DenseEnergy
import Lax902677Proofs.Core.DenseLeafRepairBatch
import Lax902677Proofs.Core.DenseStarEmbedding
import Lax902677Proofs.WeightedGreedyIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! ## Dense Scales -/

section

/-! Scale estimates for the weighted greedy bound of compact Lemma dense-approx. -/

open Filter
open scoped Topology

namespace Lax902677Proofs.CompactDense

noncomputable section

def denseDegreeCutoff (n : ℕ) (δ : ℝ) : ℕ := ⌈(n : ℝ)^(3*δ)⌉₊

def denseApproxCutoff (n s : ℕ) (δ : ℝ) : ℕ := ⌊(s : ℝ)*(n : ℝ)^(-δ)⌋₊

private theorem compound_power {N : ℝ} (hN : 0 ≤ N) (a : ℝ) (k : ℕ) :
    (N^a)^k = N^(a*(k : ℝ)) := by rw [Real.rpow_mul hN, Real.rpow_natCast]

private theorem approximate_normalized_bound {N S T R B δ : ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hS : N^(1-6*δ)/4 ≤ S) (hT : 0 < T)
    (hCutoff : S*N^(-δ)/2 ≤ T) (hR0 : 0 ≤ R) (hR : R ≤ N^(1-50*δ))
    (hB0 : 0 ≤ B) (hB : B ≤ N^(1/2+δ)) :
    (S/T)^13*(3*B^2*R/(S^2/N)^2 + 100*R/(S^2/N)) ≤
      (2 : ℝ)^13*(768+1600)*N^(-11*δ) := by
  let D := S^2/N
  have hNpos : 0 < N := by linarith
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hS
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hDL : 0 < N^(1-12*δ)/16 := by positivity
  have hD : N^(1-12*δ)/16 ≤ D := by
    calc
      _ = (N^(1-6*δ)/4)^2/N := by
        rw [div_pow, compound_power (by positivity) _ 2]
        rw [show (1-6*δ)*(2 : ℕ) = (1-12*δ)+1 by push_cast; ring, Real.rpow_add hNpos, Real.rpow_one]
        field_simp [hNpos.ne']; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS 2) hNpos.le
  have hBsq : B^2 ≤ N^(1+2*δ) := by
    calc
      _ ≤ (N^(1/2+δ))^2 := pow_le_pow_left₀ hB0 hB 2
      _ = _ := by rw [compound_power hNpos.le]; congr 1; push_cast; ring
  have hNumerator : 3*B^2*R ≤ 3*N^(2-48*δ) := by
    calc
      _ ≤ 3*N^(1+2*δ)*N^(1-50*δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBsq (by norm_num)) hR hR0 (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
  have hDegreeTerm : 3*B^2*R/D^2 ≤ 768*N^(-24*δ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hDpos)).2
    have hScale : 768*N^(-24*δ)*(N^(1-12*δ)/16)^2 = 3*N^(2-48*δ) := by
      rw [div_pow, compound_power hNpos.le (1-12*δ) 2]
      rw [show (1-12*δ)*(2 : ℕ) = 2-24*δ by push_cast; ring]
      calc
        _ = 3*(N^(-24*δ)*N^(2-24*δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; ring
    exact (hNumerator.trans_eq hScale.symm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDL.le hD 2) (by positivity))
  have hCodegreeTerm : 100*R/D ≤ 1600*N^(-38*δ) := by
    apply (div_le_iff₀ hDpos).2
    have hScale : 1600*N^(-38*δ)*(N^(1-12*δ)/16) = 100*N^(1-50*δ) := by
      calc
        _ = 100*(N^(-38*δ)*N^(1-12*δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; ring
    exact ((mul_le_mul_of_nonneg_left hR (by norm_num : 0 ≤ (100 : ℝ))).trans_eq hScale.symm).trans
      (mul_le_mul_of_nonneg_left hD (by positivity))
  have hRatio : S/T ≤ 2*N^δ := by
    apply (div_le_iff₀ hT).2
    have hCancel : 2*N^δ*(S*N^(-δ)/2) = S := by
      calc
        _ = S*(N^δ*N^(-δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
    exact hCancel.symm.trans_le (mul_le_mul_of_nonneg_left hCutoff (by positivity))
  have hRpow : N^(-38*δ) ≤ N^(-24*δ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hTotalTerms : 3*B^2*R/D^2 + 100*R/D ≤ (768+1600)*N^(-24*δ) := by
    rw [add_mul]
    exact add_le_add hDegreeTerm (hCodegreeTerm.trans (mul_le_mul_of_nonneg_left hRpow (by norm_num)))
  change (S/T)^13*(3*B^2*R/D^2 + 100*R/D) ≤ _
  calc
    _ ≤ (2*N^δ)^13*((768+1600)*N^(-24*δ)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hRatio 13) hTotalTerms (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, compound_power hNpos.le δ 13]
      calc
        _ = (2:ℝ)^13*(768+1600)*(N^(δ*(13 : ℕ))*N^(-24*δ)) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 2; push_cast; ring

theorem eventually_denseApprox_scales {δ : ℝ} (hδ : 0 < δ) (hδUpper : δ ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (s r : ℕ), (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s →
      (r : ℝ) ≤ (n : ℝ)^(1-50*δ) →
      0 < denseApproxCutoff n s δ ∧ denseApproxCutoff n s δ ≤ s ∧
      ((s : ℝ)/(denseApproxCutoff n s δ : ℝ))^13 *
        (3*((n : ℝ)^(1/2+δ))^2*(r : ℝ)/((s : ℝ)^2/n)^2 + 100*r/((s : ℝ)^2/n)) ≤ 1/2 := by
  have hGrowExp : 0 < 1-7*δ := by linarith
  have hGrow : ∀ᶠ n : ℕ in atTop, 8 ≤ (n : ℝ)^(1-7*δ) :=
    ((tendsto_rpow_atTop hGrowExp).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)
  have hDecay : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^13*(768+1600)*(n : ℝ)^(-11*δ) ≤ 1/2 := by
    have hLim := ((tendsto_rpow_neg_atTop (show 0 < 11*δ by positivity)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul
        ((2 : ℝ)^13*(768+1600))
    have hLim' : Tendsto (fun n : ℕ => (2 : ℝ)^13*(768+1600)*(n : ℝ)^(-11*δ)) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_mul, Function.comp_def] using hLim
    exact (hLim'.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).mono (fun _ hn => hn.le)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow, hDecay] with n hn hGrow hDecay s r hSize hR
  let N : ℝ := n
  let M : ℕ := denseDegreeCutoff n δ
  let T : ℕ := denseApproxCutoff n s δ
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hnPos : 0 < N := by linarith
  have hPower : 1 ≤ N^(3*δ) := Real.one_le_rpow hN (by positivity)
  have hMpos : 0 < (M : ℝ) := by
    have hM : N^(3*δ) ≤ (M : ℝ) := Nat.le_ceil _
    linarith
  have hM : (M : ℝ) ≤ 2*N^(3*δ) := by
    have h := Nat.ceil_lt_add_one (a := N^(3*δ)) (by positivity : 0 ≤ N^(3*δ))
    change (M : ℝ) < N^(3*δ)+1 at h
    linarith
  have hS : N^(1-6*δ)/4 ≤ (s : ℝ) := by
    calc
      _ = N/(2*N^(3*δ))^2 := by
        rw [mul_pow, compound_power hnPos.le, show (3*δ)*(2 : ℕ) = 6*δ by push_cast; ring,
          Real.rpow_sub hnPos, Real.rpow_one]
        field_simp; norm_num
      _ ≤ N/(M : ℝ)^2 := div_le_div_of_nonneg_left hnPos.le (sq_pos_of_pos hMpos)
        (pow_le_pow_left₀ hMpos.le hM 2)
      _ ≤ _ := hSize
  have hGrow' : 2 ≤ (s : ℝ)*N^(-δ) := by
    have h := mul_le_mul_of_nonneg_right hS (show 0 ≤ N^(-δ) by positivity)
    have hFactor : N^(1-6*δ)/4*N^(-δ) = N^(1-7*δ)/4 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hnPos]
      congr 2
      ring
    rw [hFactor] at h
    linarith
  have hT : (s : ℝ)*N^(-δ)/2 ≤ (T : ℝ) := by
    have h := Nat.lt_floor_add_one ((s : ℝ)*N^(-δ))
    change (s : ℝ)*N^(-δ) < (T : ℝ)+1 at h
    linarith
  have hTpos : 0 < (T : ℝ) := by linarith
  have hTS : T ≤ s := by
    have h : N^(-δ) ≤ 1 := by
      rw [← Real.rpow_zero N]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have hLower : (T : ℝ) ≤ (s : ℝ)*N^(-δ) := Nat.floor_le (by positivity)
    have hBound : (s : ℝ)*N^(-δ) ≤ (s : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s : (0 : ℝ) ≤ (s : ℝ))
    exact_mod_cast hLower.trans hBound
  refine ⟨show 0 < T from by exact_mod_cast hTpos, hTS, ?_⟩
  exact (approximate_normalized_bound hN hδ hS hTpos hT (Nat.cast_nonneg r) hR (by positivity) le_rfl).trans hDecay

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Approx -/

section

/-! The compact dense approximate matching, including distinct labelled occurrences. -/

open Finset Filter
open scoped BigOperators ZMod

namespace Lax902677Proofs.CompactDense

open WeightedGreedy

variable {n s : ℕ} [NeZero n]

noncomputable section

structure PairMatching (w : Fin s → ZMod n) (V C : Finset (ZMod n)) (P : Finset (Fin s × ZMod n)) : Prop where
  edges : P ⊆ goodPairs w V C
  occurrences : Set.InjOn Prod.fst (P : Set (Fin s × ZMod n))
  rows : Set.InjOn Prod.snd (P : Set (Fin s × ZMod n))
  colours : Set.InjOn (fun p => w p.1+p.2) (P : Set (Fin s × ZMod n))

theorem supportedMatching_to_pairs (w : Fin s → ZMod n) (V C : Finset (ZMod n))
    {M : Finset (Edge (Occurrence s (ZMod n)))} (hM : (weightedState w V C).SupportedMatching M) :
    ∃ P : Finset (Fin s × ZMod n), PairMatching w V C P ∧ P.card = M.card := by
  let P := (goodPairs w V C).filter (fun p => candidate w p ∈ M)
  have hImage : P.image (candidate w) = M := by
    ext e
    constructor
    · rintro h
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      exact (mem_filter.1 hp).2
    · intro he
      obtain ⟨p, hp, rfl⟩ := positive_weight_iff.1 (hM.positive e he)
      exact mem_image.2 ⟨p, mem_filter.2 ⟨hp, he⟩, rfl⟩
  have hInj (i : Fin 3) : Set.InjOn (fun p => candidate w p i) (P : Set (Fin s × ZMod n)) := by
    intro a ha b hb h
    exact candidate_injective w (hM.distinct i (mem_filter.1 ha).2 (mem_filter.1 hb).2 h)
  refine ⟨P, ⟨filter_subset _ _, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha b hb h
    exact hInj 0 ha hb (congrArg Sum.inl h)
  · intro a ha b hb h
    exact hInj 1 ha hb (congrArg Sum.inr h)
  · intro a ha b hb h
    exact hInj 2 ha hb (congrArg Sum.inr h)
  rw [← hImage, card_image_of_injective _ (candidate_injective w)]

/-- The compact approximate matching under its explicit finite-scale inequality. -/
theorem denseApprox_of_threshold (w : Fin s → ZMod n) {V C : Finset (ZMod n)}
    (hV : V.card = s) (hC : C.card = s) {r cutoff : ℕ} (hr : 1 ≤ r) (hCut : 0 < cutoff) (hCS : cutoff ≤ s)
    (hMultiplicity : ∀ x, multiplicity w x ≤ r) {B : ℝ}
    (hFourV : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ ≤ B)
    (hFourC : ∀ k ≠ 0, ‖𝓕 (fun x => (indicator C x : ℂ)) k‖ ≤ B)
    (hThreshold : ((s : ℝ)/(cutoff : ℝ))^13 *
      (3*B^2*(r : ℝ)/(targetDegree n s)^2 + 100*r/targetDegree n s) ≤ 1/2) :
    ∃ P : Finset (Fin s × ZMod n), PairMatching w V C P ∧ P.card = s-cutoff := by
  let A := weightedState w V C
  let D := targetDegree n s
  have hSN : s ≤ n := by
    have h := card_le_card (subset_univ V)
    rw [card_univ, ZMod.card] at h
    exact hV ▸ h
  have hS : 0 < (s : ℝ) := by exact_mod_cast hCut.trans_le hCS
  have hN : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hD : 0 < D := by unfold D targetDegree; positivity
  have hParts i := weightedState_parts_card w hV hC i
  have hCode := weightedState_codegree_bound w V C hr hMultiplicity
  have hZ : A.error D ≤ 3*B^2*(r : ℝ)*(s : ℝ) := weightedState_error_le w hV hC hMultiplicity hFourV hFourC
  have hScale : A.error D/((s : ℝ)*D^2) ≤ 3*B^2*(r : ℝ)/D^2 := by
    have h := div_le_div_of_nonneg_right hZ (show 0 ≤ (s : ℝ)*D^2 by positivity)
    refine h.trans (le_of_eq ?_)
    field_simp [hS.ne', hD.ne']
  have hInit : ((s : ℝ)/(cutoff : ℝ))^13 * (A.error D/((s : ℝ)*D^2) + 100*r/D) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (add_le_add hScale le_rfl) (by positivity)).trans hThreshold
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M, hM, hMcard⟩ := A.greedy_to_cutoff_normalized hCut hCS hSN hParts hr' hCode hInit
  obtain ⟨P, hP, hPcard⟩ := supportedMatching_to_pairs w V C hM
  exact ⟨P, hP, hPcard.trans hMcard⟩

/-- Compact Lemma dense-approx, for arbitrary cyclic moduli and occurrence labels. -/
theorem eventually_denseApprox {δ : ℝ} (hδ : 0 < δ) (hδUpper : δ ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], ∀ {s r : ℕ} (w : Fin s → ZMod n) (V C : Finset (ZMod n)),
      V.card = s → C.card = s → (n : ℝ)/(denseDegreeCutoff n δ : ℝ)^2 ≤ s →
      1 ≤ r → (r : ℝ) ≤ (n : ℝ)^(1-50*δ) → (∀ x, multiplicity w x ≤ r) →
      (∀ k ≠ 0, ‖𝓕 (fun x => (indicator V x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
      (∀ k ≠ 0, ‖𝓕 (fun x => (indicator C x : ℂ)) k‖ ≤ (n : ℝ)^(1/2+δ)) →
      ∃ P : Finset (Fin s × ZMod n), PairMatching w V C P ∧ ((s-P.card : ℕ) : ℝ) ≤ (s : ℝ)*(n : ℝ)^(-δ) := by
  filter_upwards [eventually_denseApprox_scales hδ hδUpper] with n hScale
  intro hn s r w V C hV hC hSize hr hR hMultiplicity hFV hFC
  obtain ⟨hCut, hCS, hThreshold⟩ := hScale s r hSize hR
  obtain ⟨P, hP, hCard⟩ := denseApprox_of_threshold w hV hC hr hCut hCS hMultiplicity hFV hFC hThreshold
  have hMissing : s-P.card = denseApproxCutoff n s δ := by omega
  exact ⟨P, hP, by
    rw [hMissing]
    exact Nat.floor_le (by positivity)⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Batch Matching -/

section

/-! Discard conflicts in a dense matching and use its surviving rows to extend the forest. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} {n s : ℕ} [NeZero n] {G : SimpleGraph V}

def cleanDenseMatching (w : Fin s → ZMod n) (P : Finset (Fin s × ZMod n))
    (usedLabels usedColours : Finset (ZMod n)) : Finset (Fin s × ZMod n) :=
  P.filter (fun p => p.2 ∉ usedLabels ∧ w p.1+p.2 ∉ usedColours)

theorem clean_dense_matching_intersect_card (w : Fin s → ZMod n) (V C : Finset (ZMod n))
    (P : Finset (Fin s × ZMod n)) (hP : PairMatching w V C P)
    (usedLabels usedColours : Finset (ZMod n)) :
    P.card ≤ (cleanDenseMatching w P usedLabels usedColours).card+(usedLabels ∩ V).card+(usedColours ∩ C).card := by
  let clean := cleanDenseMatching w P usedLabels usedColours
  let R := P.filter (fun p => p.2 ∈ usedLabels)
  let Q := P.filter (fun p => w p.1+p.2 ∈ usedColours)
  have hRows (p : Fin s × ZMod n) (hp : p ∈ P) : p.2 ∈ V := (mem_goodPairs.mp (hP.edges hp)).1
  have hCols (p : Fin s × ZMod n) (hp : p ∈ P) : w p.1+p.2 ∈ C := (mem_goodPairs.mp (hP.edges hp)).2
  have hR : R.card ≤ (usedLabels ∩ V).card := card_le_card_of_injOn Prod.snd
    (fun p hp => mem_inter.mpr ⟨(mem_filter.mp hp).2,hRows p (mem_filter.mp hp).1⟩)
    (fun _ ha _ hb he => hP.rows (mem_filter.mp ha).1 (mem_filter.mp hb).1 he)
  have hQ : Q.card ≤ (usedColours ∩ C).card := card_le_card_of_injOn (fun p => w p.1+p.2)
    (fun p hp => mem_inter.mpr ⟨(mem_filter.mp hp).2,hCols p (mem_filter.mp hp).1⟩)
    (fun _ ha _ hb he => hP.colours (mem_filter.mp ha).1 (mem_filter.mp hb).1 he)
  have hCover : P ⊆ clean ∪ R ∪ Q := by
    intro p hp
    by_cases hRow : p.2 ∈ usedLabels
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hRow⟩))
    · by_cases hCol : w p.1+p.2 ∈ usedColours
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hCol⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hRow,hCol⟩))
  exact (card_le_card hCover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hR _)) hQ))

theorem clean_dense_matching_card (w : Fin s → ZMod n) (V C : Finset (ZMod n))
    (P : Finset (Fin s × ZMod n)) (hP : PairMatching w V C P)
    (usedLabels usedColours : Finset (ZMod n)) :
    P.card ≤ (cleanDenseMatching w P usedLabels usedColours).card+usedLabels.card+usedColours.card :=
  (clean_dense_matching_intersect_card w V C P hP usedLabels usedColours).trans
    (add_le_add (add_le_add le_rfl (card_le_card inter_subset_left)) (card_le_card inter_subset_left))

theorem extend_from_dense_batch_matching (core : Set V) (old : core → ZMod n)
    (hOldInj : Function.Injective old) (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (batch : Fin s ↪ V) (parent : Fin s → core)
    (hNew : ∀ i, batch i ∉ core) (hParent : ∀ i, G.Adj (batch i) (parent i).val)
    (hOnly : ∀ i x, x ∈ core ∪ Set.range batch → G.Adj (batch i) x → x=(parent i).val)
    (V₀ C₀ : Finset (ZMod n)) (P : Finset (Fin s × ZMod n))
    (hP : PairMatching (fun i => old (parent i)) V₀ C₀ P)
    (usedLabels usedColours : Finset (ZMod n))
    (hBadRows : Set.range old ⊆ (usedLabels : Set (ZMod n)))
    (hBadCols : ∀ e : (G.induce core).edgeSet, edgeSum old e.val ∈ usedColours) :
    let clean := cleanDenseMatching (fun i => old (parent i)) P usedLabels usedColours
    let used := core ∪ Set.range (fun q : clean => batch q.val.1)
    ∃ label : used → ZMod n, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val,Or.inl v.property⟩=old v) ∧
      (∀ p : clean, label ⟨batch p.val.1,Or.inr ⟨p,rfl⟩⟩=p.val.2) ∧
      P.card ≤ clean.card+usedLabels.card+usedColours.card := by
  intro clean used
  let chosen : clean ↪ V := ⟨fun q => batch q.val.1,fun x y h => Subtype.ext
    (hP.occurrences (mem_filter.mp x.property).1 (mem_filter.mp y.property).1 (batch.injective h))⟩
  have hChosen := fun q : clean => hNew q.val.1
  have hUnique (q : clean) (v : V) (hv : v ∈ core ∪ Set.range chosen) (h : G.Adj (chosen q) v) :
      v=(parent q.val.1).val := by
    apply hOnly _ _ _ h
    rcases hv with hv | ⟨c,rfl⟩
    · exact Or.inl hv
    · exact Or.inr ⟨c.val.1,rfl⟩
  have hRows : Function.Injective (fun q : clean => q.val.2) :=
    fun a b he => Subtype.ext (hP.rows (mem_filter.mp a.property).1 (mem_filter.mp b.property).1 he)
  have hCols : Function.Injective (fun q : clean => q.val.2+old (parent q.val.1)) := by
    intro a b he
    exact Subtype.ext (hP.colours (mem_filter.mp a.property).1 (mem_filter.mp b.property).1
      (by simpa only [add_comm] using he))
  have hRowsAway (q : clean) : q.val.2 ∉ Set.range old := fun h =>
    (mem_filter.mp q.property).2.1 (hBadRows h)
  have hColsAway (q : clean) (e : (G.induce core).edgeSet) : q.val.2+old (parent q.val.1) ≠ edgeSum old e.val := by
    intro he
    have he' : old (parent q.val.1)+q.val.2 = edgeSum old e.val := by simpa only [add_comm] using he
    exact (mem_filter.mp q.property).2.2 (he'.symm ▸ hBadCols e)
  obtain ⟨label,hInj,hDistinct,hOld,hPart,_⟩ := extend_dense_successful_batch core old hOldInj hOldColours chosen
    (fun q => parent q.val.1) (fun q => q.val.2) hChosen (fun q => hParent q.val.1) hUnique hRows hRowsAway hCols hColsAway
  exact ⟨label,hInj,hDistinct,hOld,hPart,clean_dense_matching_card _ _ _ _ hP _ _⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Batch Step -/

section

/-! Insert the successful part of one ordinary matching into the finite forest state. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n s : ℕ} [NeZero n]

theorem extend_dense_partial_batch (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V)
    (parent : Fin s → S) (hNew : ∀ i, batch i ∉ S) (hParent : ∀ i, T.Adj (batch i) (parent i).val)
    (hOnly : ∀ i w, w ∈ (S : Set V) ∪ Set.range batch → T.Adj (batch i) w → w=(parent i).val)
    (labels colours : Finset (ZMod n)) (P : Finset (Fin s × ZMod n))
    (hMatch : PairMatching (fun i => f (parent i)) labels colours P) :
    let usedLabels := S.image f
    let usedColours := denseUsedColours T S f
    let good := cleanDenseMatching (fun i => f (parent i)) P usedLabels usedColours
    let selected := (univ : Finset good).image (fun q => batch q.val.1)
    ∃ g : V → ZMod n, DensePartial T (S ∪ selected) g ∧ (∀ w ∈ S, g w=f w) ∧
      (∀ q : good, g (batch q.val.1)=q.val.2) ∧
      (∀ w ∈ selected, g w ∈ labels) ∧
      denseUsedColours T (S ∪ selected) g ⊆ usedColours ∪ colours ∧
      P.card ≤ selected.card+(usedLabels ∩ labels).card+(usedColours ∩ colours).card := by
  intro usedLabels usedColours good selected
  let old (v : (S : Set V)) := f v.val
  obtain ⟨hInj,hDist⟩ := (dense_partial_iff_induced T S f).mp hPart
  obtain ⟨e,hE⟩ := dense_used_edge_equiv T S
  have hRows : Set.range old ⊆ (usedLabels : Set (ZMod n)) := by
    rintro _ ⟨v,rfl⟩
    exact mem_image_of_mem _ v.property
  have hColours (a : (T.induce (S : Set V)).edgeSet) : edgeSum old a.val ∈ usedColours := by
    refine mem_image.mpr ⟨(e a).val,(e a).property,?_⟩
    rw [hE]
    exact (edgeSum_comp Subtype.val f a.val).symm
  obtain ⟨q,hQ,hColour,hOld,hNewLab,_⟩ := extend_from_dense_batch_matching (G := T) (S : Set V) old hInj hDist
    batch (fun i => parent i) hNew hParent hOnly labels colours P hMatch usedLabels usedColours hRows hColours
  let joined := (S : Set V) ∪ Set.range (fun q : good => batch q.val.1)
  have hJoined : ((S ∪ selected : Finset V) : Set V)=joined := by
    ext v
    simp only [coe_union,Set.mem_union,mem_coe,joined,Set.mem_range,selected,mem_image,mem_univ,true_and]
  have hChoice : Function.Injective (fun q : good => batch q.val.1) := fun x y h => Subtype.ext
    (hMatch.occurrences (mem_filter.mp x.property).1 (mem_filter.mp y.property).1 (batch.injective h))
  have hCount : selected.card=good.card := by
    dsimp only [selected]
    rw [card_image_of_injective _ hChoice,card_univ,Fintype.card_coe]
  let g (v : V) := if h : v ∈ joined then q ⟨v,h⟩ else f v
  have hVal (w : joined) : g w.val=q w := by simp [g,w.property]
  have hFull : DensePartial T (S ∪ selected) g := by
    apply (dense_partial_iff_induced T (S ∪ selected) g).mpr
    rw [hJoined]
    simp_rw [hVal]
    exact ⟨hQ,hColour⟩
  have hExt (w : V) (hw : w ∈ S) : g w=f w :=
    (hVal ⟨w,Or.inl hw⟩).trans (hOld ⟨w,hw⟩)
  have hAssigned (w : good) : g (batch w.val.1)=w.val.2 :=
    (hVal ⟨batch w.val.1,Or.inr ⟨w,rfl⟩⟩).trans (hNewLab w)
  have hAvailable (w : good) : w.val.2 ∈ labels ∧ f (parent w.val.1)+w.val.2 ∈ colours :=
    mem_goodPairs.mp (hMatch.edges (mem_filter.mp w.property).1)
  refine ⟨g,hFull,hExt,hAssigned,?_,?_,?_⟩
  · intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    rw [hAssigned p]
    exact (hAvailable p).1
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    induction a using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,hu,hv⟩ := (denseUsedEdges_mk T _ u v).mp ha
      have hUV (w : V) (hw : w ∈ S ∪ selected) : w ∈ (S : Set V) ∪ Set.range batch := by
        rcases mem_union.mp hw with h | h
        · exact Or.inl h
        · obtain ⟨p,_,rfl⟩ := mem_image.mp h
          exact Or.inr ⟨p.val.1,rfl⟩
      rcases mem_union.mp hu with hu' | hu'
      · rcases mem_union.mp hv with hv' | hv'
        · rw [edgeSum_mk,hExt u hu',hExt v hv']
          exact mem_union_left _ (mem_image.mpr ⟨s(u,v),(denseUsedEdges_mk T S u v).mpr ⟨hAdj,hu',hv'⟩,rfl⟩)
        · obtain ⟨p,_,rfl⟩ := mem_image.mp hv'
          have hParentEq := hOnly p.val.1 u (hUV u hu) hAdj.symm
          rw [edgeSum_mk,hAssigned p,hExt u hu',hParentEq]
          exact mem_union_right _ (hAvailable p).2
      · obtain ⟨p,_,rfl⟩ := mem_image.mp hu'
        have hParentEq := hOnly p.val.1 v (hUV v hv) hAdj
        rw [edgeSum_mk,hAssigned p,hParentEq,hExt _ (parent p.val.1).property,add_comm]
        exact mem_union_right _ (hAvailable p).2
  · rw [hCount]
    exact clean_dense_matching_intersect_card _ labels colours P hMatch usedLabels usedColours

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Match Repair -/

section

/-! Complete a leaf-model batch using its good matching rows and individual repairs. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n s K : ℕ} [NeZero n]

theorem match_and_repair_dense_leaf_batch (T : SimpleGraph V) [DecidableRel T.Adj] (S R : Finset V)
    (hAway : Disjoint R S) (hIndependent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w)
    (hEarlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2)
    (f : V → ZMod n) (hPart : DensePartial T S f) (batch : Fin s ↪ V) (hBatch : ∀ i, batch i ∈ R)
    (parent : Fin s → S) (hParent : ∀ i, T.Adj (batch i) (parent i).val)
    (hOnly : ∀ i w, w ∈ S → T.Adj (batch i) w → w=(parent i).val)
    (labels colours : Finset (ZMod n)) (P : Finset (Fin s × ZMod n))
    (hMatch : PairMatching (fun i => f (parent i)) labels colours P)
    (draw : ZMod n → Fin 3) (hLabels : ∀ x ∈ labels, draw x ≠ 2) (hColours : ∀ x ∈ colours, draw x ≠ 2)
    {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) (c : ZMod n) :
    let gap := R.card-P.card+(S.image f ∩ labels).card+(denseUsedColours T S f ∩ colours).card
    (denseHeldBan T S f draw c).card+3*gap ≤ B →
    ∃ (g : V → ZMod n) (selected : Finset V), selected ⊆ R ∧ DensePartial T (R ∪ S) g ∧
      (∀ w ∈ S, g w=f w) ∧ (∀ w ∈ selected, g w ∈ labels) ∧
      (∀ w ∈ R \ selected, draw (g w)=2) ∧
      (∀ y ∈ denseUsedColours T (R ∪ S) g, draw y ≠ 2 → y ∈ denseUsedColours T S f ∪ colours) ∧
      R.card ≤ selected.card+gap ∧ (denseHeldBan T (R ∪ S) g draw c).card ≤ (denseHeldBan T S f draw c).card+3*gap := by
  intro gap hBudget
  have hNew (i : Fin s) : batch i ∉ S := fun h => disjoint_left.mp hAway (hBatch i) h
  have hOnly' (i : Fin s) (w : V) (hw : w ∈ (S : Set V) ∪ Set.range batch) (h : T.Adj (batch i) w) :
      w=(parent i).val := by
    rcases hw with hw | ⟨j,rfl⟩
    · exact hOnly i w hw h
    · exact (hIndependent (batch i) (hBatch i) (batch j) (hBatch j) h).elim
  obtain ⟨g,hG,hExt,hGood,hMatched,hOldColors,hSize⟩ := extend_dense_partial_batch T S f hPart batch parent
    hNew hParent hOnly' labels colours P hMatch
  let good := cleanDenseMatching (fun i => f (parent i)) P (S.image f) (denseUsedColours T S f)
  let selected := (univ : Finset good).image (fun q => batch q.val.1)
  let newS := S ∪ selected
  let remaining := R \ selected
  have hSelected : selected ⊆ R := by
    intro w hw
    obtain ⟨q,_,rfl⟩ := mem_image.mp hw
    exact hBatch q.val.1
  have hRemaining : remaining.card ≤ gap := by
    change P.card ≤ selected.card+(S.image f ∩ labels).card+(denseUsedColours T S f ∩ colours).card at hSize
    rw [card_sdiff_of_subset hSelected]
    dsimp only [gap]
    omega
  have hBan : denseHeldBan T newS g draw c ⊆ denseHeldBan T S f draw c := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    · obtain ⟨hx,hDraw'⟩ := mem_filter.mp hx
      apply mem_insert_of_mem ∘ mem_filter.mpr
      refine ⟨?_,hDraw'⟩
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        rcases mem_union.mp hw with hw | hw
        · rw [hExt w hw]
          exact mem_union_left _ (mem_image_of_mem _ hw)
        · exact (hLabels _ (hMatched w hw) hDraw').elim
      · rcases mem_union.mp (hOldColors hx) with hx | hx
        · exact mem_union_right _ hx
        · exact (hColours _ hx hDraw').elim
  have hNo : Disjoint remaining newS := by
    apply disjoint_left.mpr
    intro w hw h
    obtain ⟨hR,hNot⟩ := mem_sdiff.mp hw
    exact (mem_union.mp h).elim (fun h => disjoint_left.mp hAway hR h) hNot
  have hNeighbors (w : V) (hw : w ∈ remaining) : newS ∩ T.neighborFinset w=S ∩ T.neighborFinset w := by
    ext v
    simp only [newS,mem_union,mem_inter]
    refine ⟨fun ⟨hu,hv⟩ => ⟨hu.resolve_right (fun hs => ?_),hv⟩,fun h => ⟨Or.inl h.1,h.2⟩⟩
    exact hIndependent w (mem_sdiff.mp hw).1 v (hSelected hs) ((T.mem_neighborFinset _ _).mp hv)
  obtain ⟨full,hFull,hKeep,hFinRepair,hPres,hFinalCount⟩ := repair_dense_leaf_independent T draw hDraw hK B hRoom
    remaining newS hNo (fun v hv w hw => hIndependent v (mem_sdiff.mp hv).1 w (mem_sdiff.mp hw).1)
    (fun v hv => by rw [hNeighbors v hv]; exact hEarlier v (mem_sdiff.mp hv).1) g hG c
    ((add_le_add (card_le_card hBan) (Nat.mul_le_mul_left 3 hRemaining)).trans hBudget)
  have hSet : remaining ∪ newS=R ∪ S := by
    ext w
    simp only [remaining,newS,mem_union,mem_sdiff]
    have h (hw : w ∈ selected) := hSelected hw
    tauto
  rw [hSet] at hFull hPres hFinalCount
  refine ⟨full,selected,hSelected,hFull,fun w hw => (hKeep w (mem_union_left _ hw)).trans (hExt w hw),
    ?_,hFinRepair,fun y hy hn => hOldColors (hPres y hy hn),?_,?_⟩
  · intro w hw
    rw [hKeep w (mem_union_right _ hw)]
    exact hMatched w hw
  · have hCover := card_sdiff_add_card_eq_card hSelected
    change remaining.card+selected.card=R.card at hCover
    omega
  · exact hFinalCount.trans (add_le_add (card_le_card hBan) (Nat.mul_le_mul_left 3 hRemaining))

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Stages -/

section

/-! Compose the level batches. Ordinary rows and colours spent in one batch
cannot collide with any later block, even after all individual repairs. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

structure DenseLeafStage (T : SimpleGraph V) [DecidableRel T.Adj] (S R : Finset V)
    (labels colours : Finset (ZMod n)) (short : ℕ) : Prop where
  fresh : Disjoint R S
  independent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w
  earlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2
  supply : ∀ f : V → ZMod n, DensePartial T S f →
    ∃ (s : ℕ) (batch : Fin s ↪ V) (parent : Fin s → S) (P : Finset (Fin s × ZMod n)),
      (∀ i, batch i ∈ R) ∧ (∀ i, T.Adj (batch i) (parent i).val) ∧
      (∀ i w, w ∈ S → T.Adj (batch i) w → w=(parent i).val) ∧
      PairMatching (fun i => f (parent i)) labels colours P ∧ R.card-P.card ≤ short

def denseStageLoss (T : SimpleGraph V) [DecidableRel T.Adj] (start : Finset V) (f : V → ZMod n)
    (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ) (j : ℕ) : ℕ :=
  short j + (start.image f ∩ labels j).card + (denseUsedColours T start f ∩ colours j).card

set_option maxHeartbeats 850000 in
theorem execute_dense_leaf_stages (T : SimpleGraph V) [DecidableRel T.Adj]
    (S R : ℕ → Finset V) (labels colours : ℕ → Finset (ZMod n)) (short : ℕ → ℕ)
    (draw : ZMod n → Fin 3) {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) (c : ZMod n)
    (f : V → ZMod n) (hPart : DensePartial T (S 0) f) (N : ℕ)
    (hS : ∀ i < N, S (i+1) = R i ∪ S i)
    (hStages : ∀ i < N, DenseLeafStage T (S i) (R i) (labels i) (colours i) (short i))
    (hLabels : ∀ i < N, ∀ x ∈ labels i, draw x ≠ 2)
    (hColours : ∀ i < N, ∀ x ∈ colours i, draw x ≠ 2)
    (hL : ∀ i j, i < j → j < N → Disjoint (labels i) (labels j))
    (hC : ∀ i j, i < j → j < N → Disjoint (colours i) (colours j)) :
    let loss := denseStageLoss T (S 0) f labels colours short
    (denseHeldBan T (S 0) f draw c).card + 3 * (∑ j ∈ range N, loss j) ≤ B →
    ∃ g : V → ZMod n, DensePartial T (S N) g ∧ (∀ v ∈ S 0, g v = f v) ∧
      (∀ i < N, ∃ selected ⊆ R i, (R i).card ≤ selected.card + loss i ∧
        (∀ v ∈ selected, g v ∈ labels i) ∧ (∀ v ∈ R i \ selected, draw (g v)=2)) ∧
      (denseHeldBan T (S N) g draw c).card ≤ (denseHeldBan T (S 0) f draw c).card +
        3 * (∑ j ∈ range N, loss j) := by
  intro loss hBudget
  let spent (k : ℕ) := (denseHeldBan T (S 0) f draw c).card + 3 * (∑ j ∈ range k, loss j)
  have hCap (k) (hk : k ≤ N) : spent k ≤ B := by
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ?_) _) hBudget
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => Nat.zero_le _)
  have hSub (k : ℕ) (hk : k ≤ N) : S 0 ⊆ S k ∧ ∀ i < k, R i ⊆ S k := by
    induction k with
    | zero => exact ⟨Subset.refl _,by simp⟩
    | succ k ih =>
      have h := ih (by omega)
      rw [hS k hk]
      refine ⟨h.1.trans subset_union_right,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | ht
      · subst i
        exact subset_union_left
      · exact (h.2 i ht).trans subset_union_right
  have hRun (k : ℕ) (hk : k ≤ N) :
      ∃ g : V → ZMod n, DensePartial T (S k) g ∧ (∀ v ∈ S 0, g v = f v) ∧
        (∀ i < k, ∃ selected ⊆ R i, (R i).card ≤ selected.card + loss i ∧
          (∀ v ∈ selected, g v ∈ labels i) ∧ (∀ v ∈ R i \ selected, draw (g v)=2)) ∧
        (denseHeldBan T (S k) g draw c).card ≤ spent k ∧
        ∀ i, k ≤ i → i < N →
          ((S k).image g ∩ labels i) ⊆ ((S 0).image f ∩ labels i) ∧
          (denseUsedColours T (S k) g ∩ colours i) ⊆ (denseUsedColours T (S 0) f ∩ colours i) := by
    induction k with
    | zero =>
      exact ⟨f,hPart,fun _ _ => rfl,by simp,by simp [spent],fun _ _ _ => ⟨Subset.refl _,Subset.refl _⟩⟩
    | succ k ih =>
      have hk₀ : k ≤ N := by omega
      obtain ⟨g,hG,hOld,hDone,hBan,hFuture⟩ := ih hk₀
      have hStep := hStages k hk
      obtain ⟨s,batch,parent,P,hBatch,hParent,hOnly,hMatch,hGap⟩ := hStep.supply g hG
      let gap := (R k).card-P.card+((S k).image g ∩ labels k).card+
        (denseUsedColours T (S k) g ∩ colours k).card
      have hLoss : gap ≤ loss k := Nat.add_le_add (Nat.add_le_add hGap
        (card_le_card (hFuture k le_rfl hk).1)) (card_le_card (hFuture k le_rfl hk).2)
      have hSpent : spent (k+1) = spent k + 3*loss k := by
        simp only [spent,sum_range_succ,Nat.mul_add,Nat.add_assoc]
      have hNext := Nat.add_le_add hBan (Nat.mul_le_mul_left 3 hLoss)
      rw [← hSpent] at hNext
      obtain ⟨g',A,hA,hG',hKeep,hGood,hMiss,hUsed,hCount,hBan'⟩ :=
        match_and_repair_dense_leaf_batch T (S k) (R k) hStep.fresh hStep.independent hStep.earlier g hG
          batch hBatch parent hParent hOnly (labels k) (colours k) P hMatch draw
          (hLabels k hk) (hColours k hk) hDraw hK B hRoom c (hNext.trans (hCap (k+1) hk))
      rw [hS k hk]
      refine ⟨g',hG',fun v hv => (hKeep v ((hSub k hk₀).1 hv)).trans (hOld v hv),?_,hBan'.trans hNext,?_⟩
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | ht
        · subst i
          exact ⟨A,hA,hCount.trans (Nat.add_le_add_left hLoss _),hGood,hMiss⟩
        obtain ⟨U,hU,hCount',hGood',hMiss'⟩ := hDone i ht
        refine ⟨U,hU,hCount',fun v hv => ?_,fun v hv => ?_⟩
        · rw [hKeep v ((hSub k hk₀).2 i ht (hU hv))]
          exact hGood' v hv
        · rw [hKeep v ((hSub k hk₀).2 i ht (mem_sdiff.mp hv).1)]
          exact hMiss' v hv
      · intro i hi hiN
        have hPrev := hFuture i (by omega) hiN
        constructor
        · intro x hx
          obtain ⟨hx,hIn⟩ := mem_inter.mp hx
          obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
          rcases mem_union.mp hv with hv | hv
          · by_cases ha : v ∈ A
            · exact (disjoint_left.mp (hL k i hi hiN) (hGood v ha) hIn).elim
            · exact (hLabels i hiN _ hIn (hMiss v (mem_sdiff.mpr ⟨hv,ha⟩))).elim
          · exact hPrev.1 (mem_inter.mpr ⟨mem_image.mpr ⟨v,hv,(hKeep v hv).symm⟩,hIn⟩)
        · intro y hy
          obtain ⟨hy,hIn⟩ := mem_inter.mp hy
          have hu := mem_union.mp (hUsed y hy (hColours i hiN y hIn))
          exact hPrev.2 (mem_inter.mpr ⟨hu.resolve_right
            (fun hc => disjoint_left.mp (hC k i hi hiN) hc hIn),hIn⟩)
  obtain ⟨g,hG,hOld,hDone,hBan,_⟩ := hRun N le_rfl
  exact ⟨g,hG,hOld,hDone,hBan⟩

end

end Lax902677Proofs.CompactDense

end
