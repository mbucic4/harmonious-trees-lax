import Lax902677Proofs.Core.DenseEnergy
import Lax902677Proofs.HallPaigeNearPerfect

/-! Degree updates for the weight adjustment in the compact manuscript's appendix. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {n : ℕ} [NeZero n]

noncomputable section

abbrev CyclicEdge (n : ℕ) := Fin 3 → ZMod n
abbrev CyclicParts (n : ℕ) := Triple (ZMod n)

def exactWeightedDegree (A : CyclicParts n) (w : CyclicEdge n → ℝ) (i : Fin 3) (x : ZMod n) : ℝ :=
  ∑ e ∈ (zeroSumEdges A).filter (fun e => e i = x), w e

def exactError (A : CyclicParts n) (w : CyclicEdge n → ℝ) (d : ℝ) (i : Fin 3) (x : ZMod n) : ℝ :=
  if x ∈ A i then exactWeightedDegree A w i x - d else 0

def exactMean (A : CyclicParts n) (w : CyclicEdge n → ℝ) (s : ℕ) (d : ℝ) : ℝ :=
  (∑ e ∈ zeroSumEdges A, w e)/(s : ℝ) - d

def decreaseWeights (A : CyclicParts n) (w : CyclicEdge n → ℝ) (s : ℕ) (d : ℝ) : CyclicEdge n → ℝ :=
  fun e => w e - ((∑ i, exactError A w d i (e i)) - 2*exactMean A w s d)/d

theorem exactWeightedDegree_const_one (A : CyclicParts n) (i : Fin 3) (x : ZMod n) :
    exactWeightedDegree A (fun _ => 1) i x = zeroSumDegree A i x := by
  simp [exactWeightedDegree, zeroSumDegree]

theorem exactWeightedDegree_total (A : CyclicParts n) (w : CyclicEdge n → ℝ) (i : Fin 3) :
    (∑ x ∈ A i, exactWeightedDegree A w i x) = ∑ e ∈ zeroSumEdges A, w e := by
  simp_rw [exactWeightedDegree, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun e he => by simp [(mem_filter.1 he).2.2 i])

theorem exactError_part_total (A : CyclicParts n) (w : CyclicEdge n → ℝ) {s : ℕ} (hs : 0 < s)
    (hCard : ∀ i, (A i).card = s) (d : ℝ) (i : Fin 3) :
    (∑ x ∈ A i, exactError A w d i x) = (s : ℝ)*exactMean A w s d := by
  have hS : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  calc
    _ = (∑ x ∈ A i, (exactWeightedDegree A w i x - d)) := sum_congr rfl (fun x hx => by simp [exactError, hx])
    _ = _ := by
      rw [sum_sub_distrib, exactWeightedDegree_total, sum_const, nsmul_eq_mul, hCard, exactMean]
      field_simp

private theorem all_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

private theorem sum_three {K : Type*} [AddCommMonoid K] {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin 3 → K) : ∑ l, f l = f i + f j + f k := by
  have hAll : ({i,j,k} : Finset (Fin 3)) = univ := by
    ext l
    simpa only [mem_insert, mem_singleton, mem_univ, iff_true] using all_three hij hik hjk l
  have hNotI : i ∉ ({j,k} : Finset (Fin 3)) := by simp [hij,hik]
  have hNotJ : j ∉ ({k} : Finset (Fin 3)) := by simpa using hjk
  rw [← hAll, sum_insert hNotI, sum_insert hNotJ, sum_singleton, add_assoc]

private def completeEdge (i j : Fin 3) (x y : ZMod n) : CyclicEdge n :=
  fun l => if l = i then x else if l = j then y else -x-y

omit [NeZero n] in
private theorem completeEdge_at_third {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (x y : ZMod n) :
    completeEdge i j x y k = -x-y := by simp [completeEdge, hik.symm, hjk.symm]

omit [NeZero n] in
private theorem completeEdge_eq_zero {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y : ZMod n) : (∑ l, completeEdge i j x y l) = 0 := by
  rw [sum_three hij hik hjk, completeEdge_at_third hik hjk]
  simp [completeEdge, hij.symm]

private theorem completeEdge_mem {A : CyclicParts n} {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y : ZMod n}
    (hx : x ∈ A i) (hy : y ∈ A j) (hz : -x-y ∈ A k) : completeEdge i j x y ∈ zeroSumEdges A := by
  refine mem_filter.2 ⟨mem_univ _, completeEdge_eq_zero hij hik hjk x y, fun l => ?_⟩
  rcases all_three hij hik hjk l with rfl | rfl | rfl
  · simpa [completeEdge] using hx
  · simpa [completeEdge, hij.symm] using hy
  · rwa [completeEdge_at_third hik hjk]

/-- A slice with one fixed vertex is parametrised by either of the other parts. -/
theorem sum_exact_neighbours (A : CyclicParts n) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ZMod n} (hx : x ∈ A i) (u : ZMod n → ℝ) :
    (∑ e ∈ (zeroSumEdges A).filter (fun e => e i = x), u (e j)) =
      ∑ y ∈ A j, if -x-y ∈ A k then u y else 0 := by
  let Y := (A j).filter (fun y => -x-y ∈ A k)
  have hImage : (zeroSumEdges A).filter (fun e => e i = x) = Y.image (completeEdge i j x) := by
    ext e
    constructor
    · intro h
      obtain ⟨he, hi⟩ := mem_filter.1 h
      obtain ⟨heZero, hePart⟩ := (mem_filter.1 he).2
      have hEq : completeEdge i j x (e j) = e := zeroSum_linear
        (completeEdge_eq_zero hij hik hjk _ _) heZero hij (by simp [completeEdge, hi]) (by simp [completeEdge, hij.symm])
      refine mem_image.2 ⟨e j, mem_filter.2 ⟨hePart j, ?_⟩, hEq⟩
      have hAt : completeEdge i j x (e j) k = e k := congrFun hEq k
      have hTarget := hePart k
      rwa [← hAt, completeEdge_at_third hik hjk] at hTarget
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨completeEdge_mem hij hik hjk hx (mem_filter.1 hy).1 (mem_filter.1 hy).2,
        by simp [completeEdge]⟩
  have hInj : Function.Injective (completeEdge i j x) := by
    intro y z h
    simpa [completeEdge, hij.symm] using congrFun h j
  rw [hImage, sum_image hInj.injOn]
  simp only [completeEdge, if_neg hij.symm, ite_true, Y, sum_filter]

theorem exactWeightedDegree_decrease (A : CyclicParts n) (w : CyclicEdge n → ℝ) (s : ℕ) (d : ℝ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : ZMod n} (hx : x ∈ A i) :
    exactWeightedDegree A (decreaseWeights A w s d) i x = exactWeightedDegree A w i x -
      ((zeroSumDegree A i x : ℝ)*(exactError A w d i x - 2*exactMean A w s d) +
      (∑ y ∈ A j, if -x-y ∈ A k then exactError A w d j y else 0) +
      (∑ y ∈ A k, if -x-y ∈ A j then exactError A w d k y else 0))/d := by
  let E := (zeroSumEdges A).filter (fun e => e i = x)
  let u := exactError A w d
  let m := exactMean A w s d
  have hSum : (∑ e ∈ E, ((∑ l, u l (e l)) - 2*m)) =
      (E.card : ℝ)*(u i x - 2*m) + (∑ e ∈ E, u j (e j)) + ∑ e ∈ E, u k (e k) := by
    calc
      _ = ∑ e ∈ E, ((u i x - 2*m) + u j (e j) + u k (e k)) := by
        apply sum_congr rfl
        intro e he
        rw [sum_three hij hik hjk, (mem_filter.1 he).2]
        ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  unfold exactWeightedDegree decreaseWeights
  rw [sum_sub_distrib, ← sum_div]
  change (∑ e ∈ E, w e) - (∑ e ∈ E, ((∑ l, u l (e l))-2*m))/d = _
  rw [hSum, sum_exact_neighbours A hij hik hjk hx, sum_exact_neighbours A hik hij hjk.symm hx]
  rfl

end

end Lax902677Proofs.CompactDense
