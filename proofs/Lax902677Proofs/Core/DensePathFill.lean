import Lax902677Proofs.Core.DensePathUnpaired
import Lax902677Proofs.Core.RobustLeafSample
import Lax902677Proofs.DenseMatching
import Lax902677Proofs.Main
import Mathlib.Tactic

/-! ## Dense Path Matching -/

section

/-! The exact matching fills the three free slots of each ordinary six-edge path. -/

namespace Lax902677Proofs.CompactDense

open DenseExact

variable {I G : Type*} [AddCommGroup G]

def ordinaryPathLabels (x step : G) (y : Fin 3 → G) : Fin 7 → G :=
  ![x,y 0,x+step,y 1,x+2 • step,y 2,x+3 • step]

def ordinaryPathColors (step : G) (z : Fin 3 → G) : Fin 6 → G :=
  ![z 0,z 0+step,z 1,z 1+step,z 2,z 2+step]

theorem ordinaryPath_edge_sum (x step : G) (y z : Fin 3 → G)
    (h : ∀ j : Fin 3, x + j.val • step + y j = z j) (i : Fin 6) :
    ordinaryPathLabels x step y i.castSucc + ordinaryPathLabels x step y i.succ =
      ordinaryPathColors step z i := by
  have h₀ : x+y 0 = z 0 := by simpa using h 0
  have h₁ : x+step+y 1 = z 1 := by simpa using h 1
  have h₂ : x+2 • step+y 2 = z 2 := h 2
  fin_cases i
  · exact h₀
  · change y 0+(x+step)=z 0+step
    rw [← h₀]
    abel
  · exact h₁
  · change y 1+(x+2 • step)=z 1+step
    rw [← h₁]
    abel
  · exact h₂
  · change y 2+(x+3 • step)=z 2+step
    rw [← h₂]
    abel

theorem ordinary_path_slots_of_matching (parts : Triple G) (start : I → G) (step : G)
    (slots : I × Fin 3 ≃ parts 0)
    (hSlots : ∀ x : I × Fin 3, (slots x : G) = start x.1+x.2.val • step)
    (hMatching : PerfectSumMatching parts) :
    ∃ (labels : I × Fin 3 ≃ parts 1) (colors : I × Fin 3 ≃ parts 2),
      ∀ x : I, ∀ i : Fin 6,
        ordinaryPathLabels (start x) step (fun j => labels (x,j)) i.castSucc +
          ordinaryPathLabels (start x) step (fun j => labels (x,j)) i.succ =
        ordinaryPathColors step (fun j => colors (x,j)) i := by
  obtain ⟨m₁,m₂,h⟩ := hMatching
  refine ⟨slots.trans m₁,slots.trans m₂,fun x i => ordinaryPath_edge_sum _ _ _ _ ?_ i⟩
  intro j
  simpa only [← hSlots (x,j),Equiv.trans_apply] using h (slots (x,j))

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Graph -/

section

/-! Apply the ordinary six-edge path matchings to the remaining vertices and edges of a graph. -/

open Finset

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {V U I E A : Type*} [Fintype V] [Fintype A] [AddCommGroup A] [DecidableEq A]

def densePathVertexIndex (upper lower : I → U) (x : I) (j : Fin 7) :
    U ⊕ (I × (Fin 3 ⊕ Fin 2)) :=
  ![.inl (upper x),.inr (x,.inl 0),.inr (x,.inr 0),.inr (x,.inl 1),
    .inr (x,.inr 1),.inr (x,.inl 2),.inl (lower x)] j

private def densePathColorSlot : Fin 6 → Fin 3 × Bool :=
  ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

private theorem densePathColorSlot_injective : Function.Injective densePathColorSlot := by decide

private theorem ordinaryPathColors_slot (step : A) (z : Fin 3 → A) (j : Fin 6) :
    ordinaryPathColors step z j =
      z (densePathColorSlot j).1 + (if (densePathColorSlot j).2 then step else 0) := by
  fin_cases j <;> simp [ordinaryPathColors,densePathColorSlot]

theorem rainbow_from_dense_path_matching (G : SimpleGraph V) (hSize : Fintype.card V=Fintype.card A)
    (vertices : (U ⊕ (I × (Fin 3 ⊕ Fin 2))) ≃ V) (edges : (E ⊕ (I × Fin 6)) ≃ G.edgeSet)
    (oldEnds : E → U × U) (upper lower : I → U)
    (hOldEdges : ∀ e, (edges (.inl e)).val =
      s(vertices (.inl (oldEnds e).1),vertices (.inl (oldEnds e).2)))
    (hPathEdges : ∀ x j, (edges (.inr (x,j))).val =
      s(vertices (densePathVertexIndex upper lower x j.castSucc),
        vertices (densePathVertexIndex upper lower x j.succ)))
    (old : U → A) (start : I → A) (step : A) (hOld : Function.Injective old)
    (hUpper : ∀ x, old (upper x)=start x)
    (hLower : ∀ x, old (lower x)=start x+3 • step)
    (parts : Triple A) (slots : I × Fin 3 ≃ parts 0)
    (hSlots : ∀ x : I × Fin 3, (slots x : A) = start x.1+x.2.val • step)
    (hSlotDisj : Disjoint (parts 0) (parts 1))
    (hFreshFree : ∀ u, old u ∉ parts 1)
    (hFreshEven : ∀ (u : U) (x : I) (j : Fin 2), old u ≠ (slots (x,j.succ) : A))
    (hOldColours : Function.Injective (fun e => old (oldEnds e).1+old (oldEnds e).2))
    (hPairColours : Function.Injective (fun e : parts 2 × Bool =>
      (e.1 : A)+(if e.2 then step else 0)))
    (hColourDisj : ∀ (e : E) (z : parts 2) (s : Bool),
      old (oldEnds e).1+old (oldEnds e).2 ≠ (z : A)+(if s then step else 0))
    (hMatching : PerfectSumMatching parts) :
    ∃ label : V → A, IsRainbowBijection G label ∧ ∀ u, label (vertices (.inl u))=old u := by
  obtain ⟨free,color,hSums⟩ := ordinary_path_slots_of_matching parts start step slots hSlots hMatching
  let table : U ⊕ (I × (Fin 3 ⊕ Fin 2)) → A :=
    Sum.elim old (fun x => x.2.elim (fun j => (free (x.1,j) : A)) (fun j => (slots (x.1,j.succ) : A)))
  let label := table ∘ vertices.symm
  have hLab (q) : label (vertices q) = table q := by simp [label]
  have hFreeInj : Function.Injective (fun x : I × Fin 3 => (free x : A)) :=
    fun x y h => free.injective (Subtype.ext h)
  have hEvenInj : Function.Injective (fun x : I × Fin 2 => (slots (x.1,x.2.succ) : A)) := by
    intro x y h
    have he := slots.injective (Subtype.ext h)
    exact Prod.ext (congrArg (fun q : I × Fin 3 => q.1) he)
      (Fin.succ_injective _ (congrArg (fun q : I × Fin 3 => q.2) he))
  have hTable : Function.Injective table := by
    intro x y h
    rcases x with u | ⟨x,j⟩ <;> rcases y with v | ⟨y,k⟩
    · exact congrArg Sum.inl (hOld h)
    · cases k with
      | inl k =>
        change old u = (free (y,k) : A) at h
        exact (hFreshFree u (h.symm ▸ (free (y,k)).property)).elim
      | inr k => exact (hFreshEven u y k h).elim
    · cases j with
      | inl j =>
        change (free (x,j) : A) = old v at h
        exact (hFreshFree v (h ▸ (free (x,j)).property)).elim
      | inr j => exact (hFreshEven v x j h.symm).elim
    · rcases j with j | j <;> rcases k with k | k
      · have he := hFreeInj h
        exact congrArg (fun q : I × Fin 3 => Sum.inr (q.1,Sum.inl q.2)) he
      · have he : (free (x,j) : A) = (slots (y,k.succ) : A) := h
        exact (disjoint_left.mp hSlotDisj (slots (y,k.succ)).property
          (he ▸ (free (x,j)).property)).elim
      · have he : (slots (x,j.succ) : A) = (free (y,k) : A) := h
        exact (disjoint_left.mp hSlotDisj (slots (x,j.succ)).property
          (he.symm ▸ (free (y,k)).property)).elim
      · have he := hEvenInj (a₁ := (x,j)) (a₂ := (y,k)) h
        exact congrArg (fun q : I × Fin 2 => Sum.inr (q.1,Sum.inr q.2)) he
  have hBij : Function.Bijective label :=
    (Fintype.bijective_iff_injective_and_card label).mpr ⟨hTable.comp vertices.symm.injective,hSize⟩
  have hPathValue (x : I) (j : Fin 7) :
      label (vertices (densePathVertexIndex upper lower x j)) = ordinaryPathLabels (start x) step
        (fun i => (free (x,i) : A)) j := by
    rw [hLab]
    fin_cases j
    · exact hUpper x
    · rfl
    · simpa [table,densePathVertexIndex,ordinaryPathLabels] using hSlots (x,1)
    · rfl
    · simpa [table,densePathVertexIndex,ordinaryPathLabels] using hSlots (x,2)
    · rfl
    · exact hLower x
  have hPathColour (x : I) (j : Fin 6) :
      edgeSum label (edges (.inr (x,j))).val =
      (color (x,(densePathColorSlot j).1) : A) + (if (densePathColorSlot j).2 then step else 0) := by
    rw [hPathEdges,edgeSum_mk,hPathValue,hPathValue,hSums x j,ordinaryPathColors_slot]
  have hOldColour (e : E) :
      edgeSum label (edges (.inl e)).val = old (oldEnds e).1+old (oldEnds e).2 := by
    rw [hOldEdges,edgeSum_mk,hLab,hLab]
    rfl
  have hNewInj : Function.Injective (fun x : I × Fin 6 => edgeSum label (edges (.inr x)).val) := by
    rintro ⟨x,j⟩ ⟨y,k⟩ h
    change edgeSum label (edges (.inr (x,j))).val = edgeSum label (edges (.inr (y,k))).val at h
    rw [hPathColour,hPathColour] at h
    have hKey := hPairColours (a₁ := (color (x,(densePathColorSlot j).1),(densePathColorSlot j).2))
      (a₂ := (color (y,(densePathColorSlot k).1),(densePathColorSlot k).2)) h
    have he := color.injective (congrArg Prod.fst hKey)
    exact Prod.ext (congrArg (fun q : I × Fin 3 => q.1) he) (densePathColorSlot_injective
      (Prod.ext (congrArg (fun q : I × Fin 3 => q.2) he)
        (congrArg (fun q : parts 2 × Bool => q.2) hKey)))
  refine ⟨label,⟨hBij,?_⟩,fun u => hLab (.inl u)⟩
  intro e he f hf hEq
  let x : G.edgeSet := ⟨e,he⟩
  let y : G.edgeSet := ⟨f,hf⟩
  change edgeSum label x.val = edgeSum label y.val at hEq
  rw [← edges.apply_symm_apply x,← edges.apply_symm_apply y] at hEq
  have hKeys : edges.symm x = edges.symm y := by
    generalize hx : edges.symm x = p at hEq ⊢
    generalize hy : edges.symm y = q at hEq ⊢
    rcases p with e | ⟨i,j⟩ <;> rcases q with f | ⟨k,l⟩
    · rw [hOldColour,hOldColour] at hEq
      exact congrArg Sum.inl (hOldColours hEq)
    · rw [hOldColour,hPathColour] at hEq
      exact (hColourDisj _ _ _ hEq).elim
    · rw [hPathColour,hOldColour] at hEq
      exact (hColourDisj _ _ _ hEq.symm).elim
    · exact congrArg Sum.inr (hNewInj hEq)
  exact congrArg Subtype.val (edges.symm.injective hKeys)

end

end Lax902677Proofs.CompactDense

end

/-! ## Exact Sum Sample -/

section

/-! Read a zero-sum robust sample using the equation `x+y=z`. -/

open Finset
open scoped BigOperators symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

variable {n : ℕ} [NeZero n]

theorem sum_matching_of_robust_sample {raw A : CyclicParts n} {b : ℝ}
    (hExact : DenseExactSampleGood (flipThird raw) b)
    (hCard : ∀ i, (A i).card=(A 0).card)
    (hSum : (∑ x ∈ A 0,x)+(∑ y ∈ A 1,y)=∑ z ∈ A 2,z)
    (hZero₀ : 0 ∉ A 0) (hZero₁ : 0 ∉ A 1)
    (hNear : ∀ i, ((raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    PerfectSumMatching A := by
  apply (sum_matching_flip A).mp
  refine hExact (flipThird A) ?_ hZero₀ hZero₁ ?_
  · refine ⟨?_,?_⟩
    · intro i
      fin_cases i <;> simp only [flipThird,Fin.reduceFinMk,Fin.isValue,reduceCtorEq,ite_false,ite_true,card_negateSet] <;>
        first | rfl | exact hCard _
    · rw [Fin.sum_univ_three]
      change (∑ x ∈ A 0,x)+(∑ y ∈ A 1,y)+∑ z ∈ negateSet (A 2),z=0
      rw [show (∑ z ∈ negateSet (A 2), z) = -(∑ z ∈ A 2,z) by
        unfold negateSet
        rw [sum_image (fun _ _ _ _ h => neg_injective h),sum_neg_distrib],hSum,add_neg_cancel]
  · intro i
    fin_cases i
    · exact hNear 0
    · exact hNear 1
    · change ((negateSet (raw 2) ∆ negateSet (A 2)).card : ℝ) ≤ _
      have hSet : negateSet (raw 2) ∆ negateSet (A 2) = negateSet (raw 2 ∆ A 2) := by
        ext x
        simp only [mem_negateSet,mem_symmDiff]
      rw [hSet,card_negateSet]
      exact hNear 2

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Close -/

section

/-! Convert the corrected path residual to equal-sized matching parts. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

def densePathSlot (K : Finset (ZMod n)) (x : K × Fin 3) : ZMod n :=
  x.1.val+x.2.val • (2 : ZMod n)

def densePathEven (K : Finset (ZMod n)) (x : K × Fin 2) : ZMod n :=
  densePathSlot K (x.1,x.2.succ)

def densePathClosingParts (K L Z : Finset (ZMod n)) : CyclicParts n :=
  let X := univ.image (densePathSlot K)
  ![X,L \ X,Z]

theorem ordinary_path_matching_of_residual (K L Z : Finset (ZMod n))
    (hSlots : Function.Injective (densePathSlot K))
    (hInside : ∀ x, densePathEven K x ∈ L) (hDisj : Disjoint K L)
    (hL : L.card=5*K.card) (hZ : Z.card=3*K.card) (hSum : pathResidualSum K L Z=0)
    (hZero : 0 ∉ K) (hZero' : 0 ∉ L) (raw : CyclicParts n) (b : ℝ)
    (hGood : DenseExactSampleGood (flipThird raw) b)
    (hDist : ∀ i, ((raw i ∆ densePathClosingParts K L Z i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    let A := densePathClosingParts K L Z
    ∃ slots : K × Fin 3 ≃ A 0, (∀ x, (slots x : ZMod n)=densePathSlot K x) ∧
      Disjoint (A 0) (A 1) ∧ PerfectSumMatching A := by
  intro A
  let X := univ.image (densePathSlot K)
  let E := univ.image (densePathEven K)
  have hSub : E ⊆ L := by intro x hx; obtain ⟨u,_,rfl⟩ := mem_image.mp hx; exact hInside u
  have hAway : Disjoint K E := hDisj.mono_right hSub
  have hLayout : X=K ∪ E := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_image.mp hy
      induction j using Fin.cases with
      | zero => exact mem_union_left _ (by simpa [densePathSlot] using u.property)
      | succ j => exact mem_union_right _ (mem_image_of_mem (densePathEven K) (mem_univ (u,j)))
    · intro hy
      rcases mem_union.mp hy with h | h
      · exact mem_image.mpr ⟨(⟨y,h⟩,0),mem_univ _,by simp [densePathSlot]⟩
      · obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem (densePathSlot K) (mem_univ (u,j.succ))
  have hRemove : L \ X=L \ E := by
    rw [hLayout]
    ext x
    simp only [mem_sdiff,mem_union,not_or]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨h,e⟩ => ⟨h,fun k => disjoint_left.mp hDisj k h,e⟩⟩
  have hXE : X.card=3*K.card := by
    rw [card_image_of_injective _ hSlots,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]
  have hEven : Function.Injective (densePathEven K) := by
    intro x y h
    have hEq := hSlots h
    exact Prod.ext (congrArg (fun q : K × Fin 3 => q.1) hEq)
      (Fin.succ_injective _ (congrArg (fun q : K × Fin 3 => q.2) hEq))
  have hE : E.card=2*K.card := by
    rw [card_image_of_injective _ hEven,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]
  have hRemain : (L \ X).card=3*K.card := by
    rw [hRemove,card_sdiff_of_subset hSub,hE,hL]
    omega
  have hBalance : (∑ x ∈ X,x)+(∑ y ∈ L \ X,y)=∑ z ∈ Z,z := by
    rw [hRemove,hLayout,sum_union hAway]
    have hPart := sum_sdiff (f := fun x : ZMod n => x) hSub
    unfold pathResidualSum at hSum
    linear_combination hSum+hPart
  let slots : K × Fin 3 ≃ A 0 := Equiv.ofBijective
    (fun x => ⟨densePathSlot K x,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun x y h => hSlots (congrArg Subtype.val h),fun ⟨_,hz⟩ => by
      obtain ⟨w,_,h⟩ := mem_image.mp hz
      exact ⟨w,Subtype.ext h⟩⟩
  have hMatch : PerfectSumMatching A := by
    refine sum_matching_of_robust_sample hGood ?_ hBalance ?_ ?_ hDist
    · intro i
      fin_cases i
      · rfl
      · exact hRemain.trans hXE.symm
      · exact hZ.trans hXE.symm
    · change 0 ∉ X
      rw [hLayout]
      exact fun h => (mem_union.mp h).elim hZero (fun he => hZero' (hSub he))
    · exact fun h => hZero' (mem_sdiff.mp h).1
  refine ⟨slots,fun _ => rfl,?_,hMatch⟩
  exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Fill -/

section

/-! Keep the five new labels and six new sums for each path in separate injective arrays. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

structure PathRows {m : ℕ} (K U : Finset (ZMod n)) (v : ZMod n → Fin m → ZMod n) : Prop where
  mem : ∀ x ∈ K, ∀ j, v x j ∈ U
  inj : ∀ x ∈ K, ∀ y ∈ K, ∀ j k, v x j = v y k → x=y ∧ j=k

def pathInner (f : ZMod n → Fin 7 → ZMod n) (x : ZMod n) (j : Fin 5) : ZMod n :=
  f x j.succ.castSucc

def pathSums (f : ZMod n → Fin 7 → ZMod n) (x : ZMod n) (j : Fin 6) : ZMod n :=
  f x j.castSucc + f x j.succ

structure DensePathFill (K L C : Finset (ZMod n)) where
  value : ZMod n → Fin 7 → ZMod n
  upper : ∀ x ∈ K, value x 0 = x
  lower : ∀ x ∈ K, value x 6 = x+3 • (2 : ZMod n)
  inner : PathRows K L (pathInner value)
  sums : PathRows K C (pathSums value)

def PathPairInj (Z : Finset (ZMod n)) :=
  Set.InjOn (fun x : ZMod n × Bool => x.1+(if x.2 then (2 : ZMod n) else 0))
    (↑(Z ×ˢ (univ : Finset Bool) : Finset (ZMod n × Bool)) : Set (ZMod n × Bool))

theorem PathRows.extend {m : ℕ} {K U V : Finset (ZMod n)} {x : ZMod n}
    {v w : ZMod n → Fin m → ZMod n} (h : PathRows (K.erase x) V v)
    (hSub : V ⊆ U) (hRest : ∀ y, y ≠ x → ∀ j, w y j = v y j)
    (hRow : Function.Injective (w x)) (hMem : ∀ j, w x j ∈ U) (hFresh : ∀ j, w x j ∉ V) :
    PathRows K U w := by
  constructor
  · intro y hy j
    by_cases he : y=x
    · subst y; exact hMem j
    rw [hRest y he]
    exact hSub (h.mem y (mem_erase.mpr ⟨he,hy⟩) j)
  · intro y hy z hz j k he
    by_cases a : y=x
    · subst y
      by_cases b : z=x
      · subst z; exact ⟨rfl,hRow he⟩
      rw [hRest z b] at he
      exact (hFresh j (he.symm ▸ h.mem z (mem_erase.mpr ⟨b,hz⟩) k)).elim
    rw [hRest y a] at he
    by_cases b : z=x
    · subst z
      exact (hFresh k (he ▸ h.mem y (mem_erase.mpr ⟨a,hy⟩) j)).elim
    rw [hRest z b] at he
    exact h.inj y (mem_erase.mpr ⟨a,hy⟩) z (mem_erase.mpr ⟨b,hz⟩) j k he

def innerKey : Fin 5 → Fin 3 ⊕ Fin 2 := ![.inl 0,.inr 0,.inl 1,.inr 1,.inl 2]

def colorKey : Fin 6 → Fin 3 × Bool :=
  ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

theorem innerKey_injective : Function.Injective innerKey := by decide
theorem colorKey_injective : Function.Injective colorKey := by decide

theorem densePathFill_of_matching (K L Z : Finset (ZMod n))
    (hInside : ∀ x, densePathEven K x ∈ L) (hPair : PathPairInj Z)
    (slots : K × Fin 3 ≃ densePathClosingParts K L Z 0)
    (hSlots : ∀ x, (slots x : ZMod n)=densePathSlot K x)
    (hDisj : Disjoint (densePathClosingParts K L Z 0) (densePathClosingParts K L Z 1))
    (hMatching : PerfectSumMatching (densePathClosingParts K L Z)) :
    Nonempty (DensePathFill K L (pathColourPairSet Z 2)) := by
  let A := densePathClosingParts K L Z
  obtain ⟨free,color,hSums⟩ := ordinary_path_slots_of_matching A (fun x : K => x.val) 2 slots hSlots hMatching
  let f (x : ZMod n) : Fin 7 → ZMod n :=
    if h : x ∈ K then ordinaryPathLabels x 2 (fun j => (free (⟨x,h⟩,j)).val) else 0
  have hf (x : K) : f x.val = ordinaryPathLabels x.val 2 (fun j => (free (x,j)).val) := by
    simp only [f,dif_pos x.property]
  let entry (x : K) (p : Fin 3 ⊕ Fin 2) : ZMod n :=
    p.elim (fun j => (free (x,j)).val) (fun j => (slots (x,j.succ)).val)
  have hEntry (x : K) (j : Fin 5) : pathInner f x.val j = entry x (innerKey j) := by
    rw [pathInner,hf]
    fin_cases j
    · rfl
    · simpa [entry,innerKey,ordinaryPathLabels,densePathSlot] using (hSlots (x,1)).symm
    · rfl
    · simpa [entry,innerKey,ordinaryPathLabels,densePathSlot] using (hSlots (x,2)).symm
    · rfl
  have hInj (x y : K) (i j) (h : entry x i = entry y j) : x=y ∧ i=j := by
    rcases i with i | i <;> rcases j with j | j
    · have he : (x,i)=(y,j) := free.injective (Subtype.ext h)
      exact ⟨congrArg Prod.fst he,congrArg Sum.inl (congrArg Prod.snd he)⟩
    · change (free (x,i)).val = (slots (y,j.succ)).val at h
      exact (disjoint_left.mp hDisj (slots (y,j.succ)).property (h ▸ (free (x,i)).property)).elim
    · change (slots (x,i.succ)).val = (free (y,j)).val at h
      exact (disjoint_left.mp hDisj (slots (x,i.succ)).property (h.symm ▸ (free (y,j)).property)).elim
    · have he : (x,i.succ)=(y,j.succ) := slots.injective (Subtype.ext h)
      exact ⟨congrArg Prod.fst he,congrArg Sum.inr (Fin.succ_injective _ (congrArg Prod.snd he))⟩
  let key (x : K) (j : Fin 6) : ZMod n × Bool := ((color (x,(colorKey j).1)).val,(colorKey j).2)
  have hKey (x : K) (j : Fin 6) : key x j ∈ Z ×ˢ (univ : Finset Bool) :=
    mem_product.mpr ⟨(color (x,(colorKey j).1)).property,mem_univ _⟩
  have hCol (x : K) (j : Fin 6) : pathSums f x.val j =
      (key x j).1+(if (key x j).2 then 2 else 0) := by
    rw [pathSums,hf,hSums x j]
    fin_cases j <;> simp [ordinaryPathColors,key,colorKey]
  refine ⟨⟨f,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · intro x hx; rw [hf ⟨x,hx⟩]; rfl
  · intro x hx; rw [hf ⟨x,hx⟩]; rfl
  · intro x hx j
    rw [hEntry ⟨x,hx⟩]
    cases innerKey j with
    | inl i => exact (mem_sdiff.mp (show (free (⟨x,hx⟩,i)).val ∈ L \ univ.image (densePathSlot K)
        from (free (⟨x,hx⟩,i)).property)).1
    | inr i =>
      change (slots (⟨x,hx⟩,i.succ)).val ∈ L
      rw [hSlots]
      exact hInside (⟨x,hx⟩,i)
  · intro x hx y hy j k h
    rw [hEntry ⟨x,hx⟩,hEntry ⟨y,hy⟩] at h
    obtain ⟨a,b⟩ := hInj _ _ _ _ h
    exact ⟨congrArg Subtype.val a,innerKey_injective b⟩
  · intro x hx j
    exact mem_image.mpr ⟨_,hKey ⟨x,hx⟩ j,(hCol ⟨x,hx⟩ j).symm⟩
  · intro x hx y hy j k h
    rw [hCol ⟨x,hx⟩,hCol ⟨y,hy⟩] at h
    have he := hPair (hKey ⟨x,hx⟩ j) (hKey ⟨y,hy⟩ k) h
    have hp : ((⟨x,hx⟩ : K),(colorKey j).1)=(⟨y,hy⟩,(colorKey k).1) :=
      color.injective (Subtype.ext (congrArg Prod.fst he))
    exact ⟨congrArg (fun u : K × Fin 3 => u.1.val) hp,
      colorKey_injective (Prod.ext (congrArg Prod.snd hp) (congrArg (fun p : ZMod n × Bool => p.2) he))⟩

end
end Lax902677Proofs.CompactDense

end
