import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.SymmDiff
import Mathlib.Tactic

/-! ## Path Finish -/

section

/-! The exceptional six-edge path and the sum correction on its chosen phases. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

variable {G I : Type*} [AddCommGroup G] [DecidableEq I] [Fintype I]

/-- Correct the sum by changing one phase by an element in the kernel of doubling. -/
theorem adjust_doubled_phases [Nonempty I] (γ η e : I → G) (step σ : G)
    (hDouble : ∀ i, 2 • e i = η i-γ i-3 • step)
    (hSum : 2 • σ = ∑ i, (γ i+η i-step)) :
    ∃ e' : I → G, (∀ i, 2 • e' i = η i-γ i-3 • step) ∧
      (∑ i, (γ i+e' i+step)) = σ := by
  classical
  let old := ∑ i, (γ i+e i+step)
  let δ := σ-old
  have hOld : 2 • old = ∑ i, (γ i+η i-step) := by
    rw [show old = _ from rfl, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_add, smul_add, hDouble]
    abel
  have hδ : 2 • δ = 0 := by rw [show δ = σ-old from rfl, smul_sub, hOld, hSum, sub_self]
  let j : I := Classical.choice inferInstance
  let e' := Function.update e j (e j+δ)
  have hPt (i : I) : e' i = e i + (if i=j then δ else 0) := by
    by_cases h : i=j
    · subst i
      simp [e']
    · simp [e',h,Function.update_of_ne]
  refine ⟨e', fun i => ?_, ?_⟩
  · simp only [hPt, smul_add, smul_ite, smul_zero, hδ, ite_self, add_zero, hDouble]
  · have hReorder (i : I) (v : G) : γ i+(e i+v)+step = (γ i+e i+step)+v := by abel
    simp_rw [hPt,hReorder]
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
    change old+δ = σ
    dsimp [δ]
    abel

def exceptionalPathLabels (x γ t e step : G) : Fin 7 → G :=
  let u := γ-x
  ![x,u,t-u,u+e,t+step-u-e,u+2 • e,x+3 • step]

def exceptionalPathColors (γ η t e step : G) : Fin 6 → G :=
  ![γ,t,t+e,t+step,t+e+step,η]

/-- The six prescribed colors are exactly the edge sums of the exceptional path. -/
theorem exceptionalPath_edge_sum (x γ η t e step : G)
    (hDouble : 2 • e = η-γ-3 • step) (i : Fin 6) :
    exceptionalPathLabels x γ t e step i.castSucc + exceptionalPathLabels x γ t e step i.succ =
      exceptionalPathColors γ η t e step i := by
  fin_cases i
  · change x+(γ-x)=γ
    abel
  · change (γ-x)+(t-(γ-x))=t
    abel
  · change (t-(γ-x))+((γ-x)+e)=t+e
    abel
  · change ((γ-x)+e)+(t+step-(γ-x)-e)=t+step
    abel
  · change (t+step-(γ-x)-e)+((γ-x)+2 • e)=t+e+step
    abel
  · change ((γ-x)+2 • e)+(x+3 • step)=η
    rw [hDouble]
    abel

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Balance -/

section

/-! Removing one exceptional path decreases the residual sum by its chosen phase charge. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def pathResidualSum (K L Z : Finset G) : G :=
  (∑ x ∈ K, x)+(∑ y ∈ L, y)-(∑ z ∈ Z, z)

def exceptionalInterior (x γ t e step : G) (j : Fin 5) : G :=
  exceptionalPathLabels x γ t e step j.succ.castSucc

theorem exceptional_inner_sum (x γ t e step : G) :
    (∑ j, exceptionalInterior x γ t e step j) = (γ-x)+2 • t+step+2 • e := by
  rw [Fin.sum_univ_five]
  simp only [exceptionalInterior,exceptionalPathLabels,Fin.succ_mk,Fin.castSucc_mk]
  change (γ-x)+(t-(γ-x))+((γ-x)+e)+(t+step-(γ-x)-e)+((γ-x)+2 • e) = _
  abel

theorem exceptional_path_residual_sum (K L Z : Finset G) (x γ t e step : G)
    (hx : x ∈ K) (ht : t ∈ Z) (hte : t+e ∈ Z) (he : e ≠ 0)
    (hDistinct : Function.Injective (exceptionalInterior x γ t e step))
    (hInside : ∀ j, exceptionalInterior x γ t e step j ∈ L) :
    pathResidualSum (K.erase x) (L \ univ.image (exceptionalInterior x γ t e step)) (Z \ {t,t+e}) =
      pathResidualSum K L Z - (γ+e+step) := by
  have hInside' : univ.image (exceptionalInterior x γ t e step) ⊆ L := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hInside j
  have hZinside : ({t,t+e} : Finset G) ⊆ Z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact ht
    · obtain rfl := mem_singleton.mp h
      exact hte
  have hStart := sum_erase_add K (fun x : G => x) hx
  have hLabels := sum_sdiff (f := fun x : G => x) hInside'
  rw [sum_image hDistinct.injOn,exceptional_inner_sum] at hLabels
  have hColors := sum_sdiff (f := fun x : G => x) hZinside
  have hNe : t ≠ t+e := fun h => he (by
    have h' := congrArg (fun z => z-t) h
    simpa [add_sub_cancel_left,add_comm] using h'.symm)
  rw [sum_pair hNe] at hColors
  unfold pathResidualSum
  rw [eq_sub_of_add_eq hStart,eq_sub_of_add_eq hLabels,eq_sub_of_add_eq hColors]
  abel

theorem double_path_residual_sum (K L starts unpaired colours : Finset G) (step : G)
    (hColours : (∑ z ∈ colours, z) = 2 • (∑ z ∈ starts, z)+starts.card • step+∑ z ∈ unpaired, z)
    (hLabels : (∑ z ∈ colours, z) = 2 • ((∑ x ∈ K, x)+(∑ y ∈ L, y))+(3*K.card) • step)
    (hCard : 2*starts.card+unpaired.card=6*K.card)
    (hEven : Even unpaired.card) :
    2 • pathResidualSum K L starts = (∑ z ∈ unpaired, z)-(unpaired.card/2) • step := by
  have hCount : starts.card+unpaired.card/2=3*K.card := by
    obtain ⟨j,hj⟩ := hEven
    omega
  have hCountStep : starts.card • step+(unpaired.card/2) • step=(3*K.card) • step := by
    rw [← add_nsmul,hCount]
  unfold pathResidualSum
  rw [nsmul_sub]
  calc
    _ = ((∑ z ∈ colours, z)-(3*K.card) • step)-2 • (∑ z ∈ starts,z) := by rw [hLabels]; abel
    _ = _ := by rw [hColours,← hCountStep]; abel

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Parity -/

section

/-! Pair the uncovered colors using the doubling equation required by the exceptional paths. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

theorem exceptional_path_phase_exists (γ η : ZMod n)
    (hParity : n%2=0 → γ.val%2=η.val%2) :
    ∃ e : ZMod n, 2 • e = η-γ-6 := by
  let d : ℤ := (η.val : ℤ)-γ.val-6
  let shift : ℤ := if d%2=0 then 0 else n
  have hEven : (d+shift)%2=0 := by
    by_cases h : d%2=0
    · simp [shift,h]
    · have hN : (n : ℤ)%2=1 := by
        by_contra h'
        have he : n%2=0 := by omega
        have := hParity he
        apply h
        dsimp only [d]
        omega
      have hD : d%2=1 := by omega
      dsimp only [shift]
      rw [if_neg h]
      omega
  have hRound : (2 : ℤ)*((d+shift)/2) = d+shift := by omega
  have hShift : (shift : ZMod n)=0 := by
    dsimp only [shift]
    split_ifs <;> simp
  refine ⟨(((d+shift)/2 : ℤ) : ZMod n),?_⟩
  have he := congrArg (fun x : ℤ => (x : ZMod n)) hRound
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,hShift,add_zero] at he
  rw [two_nsmul,← two_mul,he]
  simp [d]

private theorem ordinary_sum_no_wrap {x : ℕ} (hn : x<n) (h : 0<x) : (x : ZMod n) ≠ 0 := by
  intro he
  have hEq := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hn,ZMod.val_zero] at hEq
  exact Nat.ne_of_gt h hEq

theorem order_exceptional_pair (hn : 20<n) (γ η : ZMod n) :
    η-γ ∉ ({2,6,10} : Finset (ZMod n)) ∨ γ-η ∉ ({2,6,10} : Finset (ZMod n)) := by
  by_contra! h
  obtain ⟨h1,h2⟩ := h
  simp only [mem_insert,mem_singleton] at h1 h2
  have hNo (x y : ℕ) (hX : x=2 ∨ x=6 ∨ x=10) (hY : y=2 ∨ y=6 ∨ y=10)
      (hx : η-γ=(x : ZMod n)) (hy : γ-η=(y : ZMod n)) : False := by
    have hZero : ((x+y : ℕ) : ZMod n) = 0 := by push_cast; rw [← hx,← hy]; abel
    have hx0 : 0 < x+y := by omega
    have hxN : x+y < n := by omega
    exact ordinary_sum_no_wrap hxN hx0 hZero
  rcases h1 with hx | hx | hx <;> rcases h2 with hy | hy | hy
  · exact hNo 2 2 (by decide) (by decide) hx hy
  · exact hNo 2 6 (by decide) (by decide) hx hy
  · exact hNo 2 10 (by decide) (by decide) hx hy
  · exact hNo 6 2 (by decide) (by decide) hx hy
  · exact hNo 6 6 (by decide) (by decide) hx hy
  · exact hNo 6 10 (by decide) (by decide) hx hy
  · exact hNo 10 2 (by decide) (by decide) hx hy
  · exact hNo 10 6 (by decide) (by decide) hx hy
  · exact hNo 10 10 (by decide) (by decide) hx hy

theorem exceptional_phase_separates (γ η e : ZMod n)
    (hGap : η-γ ∉ ({2,6,10} : Finset (ZMod n))) (hDouble : 2 • e=η-γ-6) :
    (2 : ℕ) • e ≠ 0 ∧ e ≠ 2 ∧ e ≠ -2 := by
  simp only [mem_insert,mem_singleton,not_or] at hGap
  refine ⟨fun h => hGap.2.1 ?_,fun h => hGap.2.2 ?_,fun h => hGap.1 ?_⟩
  · rw [h] at hDouble
    linear_combination -hDouble
  · rw [h,two_nsmul] at hDouble
    linear_combination -hDouble
  · rw [h,two_nsmul] at hDouble
    linear_combination -hDouble

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Color Pairing -/

section

/-! Pair all uncovered colours, respecting parity when the cyclic order is even. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {G : Type*} [DecidableEq G] {n : ℕ} [NeZero n]

private theorem pairing_even_set (W : Finset G) (hW : W.card%2=0) :
    ∃ k : ℕ, Nonempty ((Fin k × Bool) ≃ W) := by
  let k := W.card/2
  have hCount : k*2=W.card := by dsimp only [k]; omega
  exact ⟨k,⟨Fintype.equivOfCardEq (by simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe] using hCount)⟩⟩

private theorem odd_color_count_even (W : Finset (ZMod n)) (σ : ZMod n)
    (hEven : n%2=0) (hSize : W.card%2=0)
    (hSum : 2 • σ = (∑ x ∈ W, x)-(W.card : ZMod n)) :
    (W.filter (fun x => x.val%2=1)).card%2=0 := by
  let hom := ZMod.castHom (Nat.dvd_of_mod_eq_zero hEven) (ZMod 2)
  have h := congrArg hom hSum
  have hSizeCast : (W.card : ZMod 2)=0 := by
    rw [← ZMod.val_eq_zero,ZMod.val_natCast]
    exact hSize
  have hTwo (z : ZMod 2) : (2 : ℕ) • z = 0 := by
    rw [nsmul_eq_mul]
    change (2 : ZMod 2)*z=0
    rw [show (2:ZMod 2)=0 by decide,zero_mul]
  simp only [map_nsmul,map_sub,map_sum,map_natCast,hSizeCast,hTwo,sub_zero] at h
  have hAt (x : ZMod n) : hom x = if x.val%2=1 then 1 else 0 := by
    apply (ZMod.val_injective 2)
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
    by_cases hx : x.val%2=1
    · simp [hx]
      decide
    · have h0 : x.val%2=0 := by omega
      simp [hx,h0]
  simp_rw [hAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  have hVal := congrArg ZMod.val h.symm
  simpa only [ZMod.val_natCast,ZMod.val_zero] using hVal

theorem exists_parity_color_pairing (W : Finset (ZMod n)) (σ : ZMod n) (hSize : W.card%2=0)
    (hSum : 2 • σ = (∑ x ∈ W, x)-(W.card : ZMod n)) :
    ∃ (I : Type) (_ : Fintype I) (pairs : I × Bool ≃ W),
      ∀ i, n%2=0 → (pairs (i,false)).val.val%2 = (pairs (i,true)).val.val%2 := by
  classical
  by_cases hEven : n%2=0
  · let O := W.filter (fun x => x.val%2=1)
    let E := W.filter (fun x => x.val%2≠1)
    have hOdd : O.card%2=0 := odd_color_count_even W σ hEven hSize hSum
    have hTotal : O.card+E.card=W.card := card_filter_add_card_filter_not (s := W) _
    have hEvenCard : E.card%2=0 := by omega
    obtain ⟨o,⟨odd⟩⟩ := pairing_even_set O hOdd
    obtain ⟨e,⟨even⟩⟩ := pairing_even_set E hEvenCard
    let F : O ⊕ E ≃ W :=
      ⟨Sum.elim (fun x => ⟨x.val,(mem_filter.mp x.property).1⟩) (fun x => ⟨x.val,(mem_filter.mp x.property).1⟩),
        fun x => if hx : x.val.val%2=1 then .inl ⟨x.val,mem_filter.mpr ⟨x.property,hx⟩⟩
          else .inr ⟨x.val,mem_filter.mpr ⟨x.property,hx⟩⟩,
        by rintro (x | x) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
          first | simp [(mem_filter.mp x.property).2] | rfl,
        fun x => by by_cases hx : x.val.val%2=1 <;> simp [hx]⟩
    let I := Fin o ⊕ Fin e
    let pairs : I × Bool ≃ W :=
      (Equiv.sumProdDistrib (Fin o) (Fin e) Bool).trans ((Equiv.sumCongr odd even).trans F)
    refine ⟨I,inferInstance,pairs,fun i _ => ?_⟩
    cases i with
    | inl i =>
      change (odd (i,false)).val.val%2=(odd (i,true)).val.val%2
      exact ((mem_filter.mp (odd (i,false)).property).2).trans ((mem_filter.mp (odd (i,true)).property).2).symm
    | inr i =>
      change (even (i,false)).val.val%2=(even (i,true)).val.val%2
      have h0 := (mem_filter.mp (even (i,false)).property).2
      have h1 := (mem_filter.mp (even (i,true)).property).2
      omega
  · obtain ⟨k,⟨pairs⟩⟩ := pairing_even_set W hSize
    exact ⟨Fin k,inferInstance,pairs,fun _ hn => (hEven hn).elim⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Colour Pairs -/

section

/-! Keep every available sampled colour pair and bound the unpaired colours. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

def pathColourPairSet (S : Finset A) (step : A) : Finset A :=
  (S ×ˢ (univ : Finset Bool)).image (fun x => x.1+(if x.2 then step else 0))

def availablePathStarts (S colours : Finset A) (step : A) : Finset A :=
  S.filter fun x => x ∈ colours ∧ x+step ∈ colours

theorem path_colour_pair_set_card (S : Finset A) (step : A)
    (hInj : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(S ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool))) :
    (pathColourPairSet S step).card=2*S.card ∧
      (∑ z ∈ pathColourPairSet S step,z)=2 • (∑ x ∈ S,x)+S.card • step := by
  constructor
  · rw [pathColourPairSet,card_image_of_injOn hInj,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  · rw [pathColourPairSet,sum_image hInj,sum_product]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, add_zero]
    simp only [sum_add_distrib, sum_const, two_nsmul]
    abel

theorem retain_available_path_pairs (S colours : Finset A) (step : A)
    (hInj : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(S ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool))) :
    let R := availablePathStarts S colours step
    let W := colours \ pathColourPairSet R step
    R ⊆ S ∧ pathColourPairSet R step ⊆ colours ∧
      (S \ R).card ≤ (pathColourPairSet S step \ colours).card ∧
      W.card ≤ 2*(pathColourPairSet S step ∆ colours).card ∧
      2*R.card+W.card=colours.card ∧
      (∑ z ∈ colours,z)=2 • (∑ x ∈ R,x)+R.card • step+∑ w ∈ W,w := by
  intro R W
  have hSub : R ⊆ S := filter_subset _ _
  have hAvail : pathColourPairSet R step ⊆ colours := by
    intro x hx
    obtain ⟨⟨z,s⟩,hPair,rfl⟩ := mem_image.mp hx
    have hR := (mem_filter.mp (mem_product.mp hPair).1).2
    cases s
    · simpa using hR.1
    · exact hR.2
  let miss (z : A) : Bool := decide (z ∈ colours)
  let lost (z : A) := z+(if miss z then step else 0)
  have hMiss : (S \ R).card ≤ (pathColourPairSet S step \ colours).card := by
    apply card_le_card_of_injOn lost
    · intro z hz
      obtain ⟨hS,hR⟩ := mem_sdiff.mp hz
      have hC : z ∉ colours ∨ z+step ∉ colours := by
        by_contra! h
        exact hR (mem_filter.mpr ⟨hS,h⟩)
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(z,miss z),mem_product.mpr ⟨hS,mem_univ _⟩,rfl⟩,?_⟩
      by_cases h : z ∈ colours
      · simpa [lost,miss,h] using hC.resolve_left (by simpa using h)
      · simpa [lost,miss,h] using h
    · intro x hx y hy h
      exact congrArg Prod.fst (@hInj (x,miss x) (mem_product.mpr ⟨(mem_sdiff.mp hx).1,mem_univ _⟩)
        (y,miss y) (mem_product.mpr ⟨(mem_sdiff.mp hy).1,mem_univ _⟩) h)
  have hW : W ⊆ (colours \ pathColourPairSet S step) ∪ pathColourPairSet (S \ R) step := by
    intro z hz
    obtain ⟨hC,hMissing⟩ := mem_sdiff.mp hz
    by_cases h : z ∈ pathColourPairSet S step
    · obtain ⟨⟨x,s⟩,hx,rfl⟩ := mem_image.mp h
      have hxS := (mem_product.mp hx).1
      have hxR : x ∉ R := fun h => hMissing (mem_image_of_mem _ (mem_product.mpr ⟨h,mem_univ s⟩))
      exact mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hxS,hxR⟩,mem_univ s⟩))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hC,h⟩)
  have hMono (R' : Finset A) (h : R' ⊆ S) : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(R' ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool)) :=
    hInj.mono (fun _ hp => mem_product.mpr ⟨h (mem_product.mp hp).1,(mem_product.mp hp).2⟩)
  have hUnpaired : W.card ≤ 2*(pathColourPairSet S step ∆ colours).card := by
    have hh := (card_le_card hW).trans (card_union_le _ _)
    rw [(path_colour_pair_set_card (S \ R) step (hMono _ sdiff_subset)).1] at hh
    have hSymm : (pathColourPairSet S step ∆ colours).card =
        (pathColourPairSet S step \ colours).card+(colours \ pathColourPairSet S step).card := by
      rw [symmDiff_def]
      apply Finset.card_union_of_disjoint
      exact disjoint_left.mpr (fun z h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)
    rw [hSymm]
    omega
  have ⟨hSize,hSum⟩ := path_colour_pair_set_card R step (hMono _ hSub)
  have hRem : W.card+(pathColourPairSet R step).card=colours.card := card_sdiff_add_card_eq_card hAvail
  have hSumRem := sum_sdiff (f := fun z : A => z) hAvail
  refine ⟨hSub,hAvail,hMiss,hUnpaired,by omega,?_⟩
  change (∑ w ∈ W,w)+(∑ z ∈ pathColourPairSet R step,z)=∑ z ∈ colours,z at hSumRem
  rw [← hSumRem,hSum]
  abel

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Unpaired -/

section

/-! Leave a nonempty even set of exceptional colours, so a phase can absorb
the possible element of order two in the residual sum. -/

open Finset
open scoped Classical symmDiff BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

theorem retain_pairs_with_remainder (S colours : Finset A) (step : A) (hc : colours.Nonempty)
    (hInj : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(S ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool))) :
    ∃ R W : Finset A, R ⊆ S ∧ pathColourPairSet R step ⊆ colours ∧ W.Nonempty ∧
      W = colours \ pathColourPairSet R step ∧
      (S \ R).card ≤ (pathColourPairSet S step \ colours).card + 1 ∧
      W.card ≤ 2*(pathColourPairSet S step ∆ colours).card + 2 ∧
      2*R.card+W.card=colours.card ∧
      (∑ z ∈ colours,z)=2 • (∑ x ∈ R,x)+R.card • step+∑ w ∈ W,w := by
  let U := availablePathStarts S colours step
  let W := colours \ pathColourPairSet U step
  obtain ⟨hUS,hAvail,hMiss,hW,hCount,hSum⟩ := retain_available_path_pairs S colours step hInj
  change U ⊆ S at hUS
  change pathColourPairSet U step ⊆ colours at hAvail
  change (S \ U).card ≤ _ at hMiss
  change W.card ≤ _ at hW
  change 2 * U.card + W.card = colours.card at hCount
  rcases W.eq_empty_or_nonempty with hEmpty | hSome
  · rw [hEmpty,card_empty] at hCount
    have hPos := card_pos.mpr hc
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
    let R := U.erase x
    let V := colours \ pathColourPairSet R step
    have hRU : R ⊆ U := erase_subset _ _
    have hRS := hRU.trans hUS
    have hSub : R ×ˢ (univ : Finset Bool) ⊆ S ×ˢ univ :=
      product_subset_product hRS (Subset.refl _)
    have hRC : pathColourPairSet R step ⊆ colours :=
      (Finset.image_mono (fun x : A × Bool => x.1 + (if x.2 then step else 0))
        (product_subset_product hRU (Subset.refl (univ : Finset Bool)))).trans hAvail
    obtain ⟨hSize,hValue⟩ := path_colour_pair_set_card R step (hInj.mono hSub)
    have hR : R.card + 1 = U.card := card_erase_add_one hx
    have hV : V.card + (pathColourPairSet R step).card = colours.card := card_sdiff_add_card_eq_card hRC
    have hSR := card_sdiff_add_card_eq_card hRS
    have hSU := card_sdiff_add_card_eq_card hUS
    refine ⟨R,V,hRS,hRC,card_pos.mp (by omega),rfl,by omega,by omega,by omega,?_⟩
    have hp := sum_sdiff (f := fun a : A => a) hRC
    change (∑ w ∈ V,w) + (∑ y ∈ pathColourPairSet R step,y) = (∑ y ∈ colours,y) at hp
    rw [← hp,hValue,add_comm]
  · exact ⟨U,W,hUS,hAvail,hSome,rfl,by omega,by omega,hCount,hSum⟩

theorem path_unpaired_charge_sum {n : ℕ} [NeZero n] (K L Z W colours : Finset (ZMod n))
    (hC : colours.card = 6 * K.card)
    (hParts : 2 * Z.card + W.card = colours.card)
    (hSum : (∑ z ∈ colours,z) = 2 • (∑ x ∈ Z,x) + Z.card • (2 : ZMod n) + ∑ w ∈ W,w)
    (hLabels : (∑ z ∈ colours,z) = 2 • ((∑ x ∈ K,x)+(∑ y ∈ L,y)) + (3*K.card) • (2 : ZMod n)) :
    W.card % 2 = 0 ∧ 2 • pathResidualSum K L Z = (∑ w ∈ W,w) - (W.card : ZMod n) := by
  have he : Even W.card := ⟨W.card/2,by omega⟩
  have hh := double_path_residual_sum K L Z W colours 2 hSum hLabels (hParts.trans hC) he
  have hc : (W.card / 2) • (2 : ZMod n) = (W.card : ZMod n) := by
    rw [nsmul_eq_mul]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ZMod n)) (show W.card/2*2=W.card by omega)
  rw [hc] at hh
  exact ⟨by omega,hh⟩

end

end Lax902677Proofs.CompactDense

end
