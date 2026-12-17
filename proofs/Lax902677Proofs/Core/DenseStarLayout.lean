import Lax902677Proofs.Core.DenseVertexStep
import Lax902677Proofs.Core.StarCertificate
import Lax902677Proofs.RootedOrientation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! ## Star Cuts -/

section

/-! Round all star-block quotas using integer prefix cuts. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

variable {k : ℕ}

def starPrefix (demand : Fin k → ℕ) (j : ℕ) : ℕ :=
  ∑ i, if i.val < j then demand i else 0

def starCut (n : ℕ) (demand : Fin k → ℕ) (j : ℕ) : ℕ :=
  n*starPrefix demand j/(∑ i, demand i)

theorem starPrefix_monotone (demand : Fin k → ℕ) : Monotone (starPrefix demand) := by
  intro x y h
  apply sum_le_sum
  intro i _
  split_ifs with hx hy
  · rfl
  · exact (hy (hx.trans_le h)).elim
  · exact Nat.zero_le _
  · rfl

theorem starCut_monotone (n : ℕ) (demand : Fin k → ℕ) : Monotone (starCut n demand) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_left n (starPrefix_monotone demand h))

@[simp] theorem starCut_zero (n : ℕ) (demand : Fin k → ℕ) : starCut n demand 0 = 0 := by
  simp [starCut,starPrefix]

theorem starCut_end (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i) :
    starCut n demand k = n := by
  have hPrefix : starPrefix demand k = ∑ i, demand i := by simp [starPrefix]
  rw [starCut,hPrefix,Nat.mul_div_cancel _ hPositive]

theorem starPrefix_succ (demand : Fin k → ℕ) (i : Fin k) :
    starPrefix demand (i.val+1) = starPrefix demand i.val + demand i := by
  have hStep (j : Fin k) : (if j.val < i.val+1 then demand j else 0) =
      (if j.val < i.val then demand j else 0)+(if j=i then demand i else 0) := by
    by_cases he : j=i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun h => he (Fin.ext h)
      have hLt : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [hLt,he]
  unfold starPrefix
  simp_rw [hStep]
  rw [sum_add_distrib]
  simp

theorem starCut_quota_error (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i) (i : Fin k) :
    |(((starCut n demand (i.val+1)-starCut n demand i.val)*(∑ j, demand j) : ℕ) : ℤ)-
      (n : ℤ)*demand i| < ((∑ j, demand j : ℕ) : ℤ) := by
  let N := ∑ j, demand j
  let x := n*starPrefix demand i.val
  let y := n*starPrefix demand (i.val+1)
  have hY : y=x+n*demand i := by dsimp only [x,y]; rw [starPrefix_succ,Nat.mul_add]
  have hx := Nat.mod_add_div x N
  have hy := Nat.mod_add_div y N
  have hxLt := Nat.mod_lt x hPositive
  have hyLt := Nat.mod_lt y hPositive
  change x%N < N at hxLt
  change y%N < N at hyLt
  have hCuts := starCut_monotone n demand (show i.val ≤ i.val+1 by omega)
  change x/N ≤ y/N at hCuts
  have hNat : (y/N-x/N)*N + y%N = x%N+n*demand i := by
    rw [Nat.sub_mul,mul_comm (y/N),mul_comm (x/N)]
    have hMul := Nat.mul_le_mul_left N hCuts
    omega
  have hInt : (((y/N-x/N)*N : ℕ) : ℤ) - (n : ℤ)*demand i = (x%N : ℕ)-(y%N : ℕ) := by
    exact sub_eq_sub_iff_add_eq_add.mpr (by exact_mod_cast hNat)
  change |(((y/N-x/N)*N : ℕ) : ℤ)-(n : ℤ)*demand i| < (N : ℤ)
  rw [hInt,abs_lt]
  exact ⟨by omega,by omega⟩

end Lax902677Proofs.CompactDense

end

/-! ## Star Permutation -/

section

/-! Consecutive star blocks give an injective partial translation with bounded overflow. -/

open Finset

namespace Lax902677Proofs.CompactDense

noncomputable section

theorem exists_star_translation_permutation {n k : ℕ}
    (owner : Fin n → Fin k) (hOwner : Monotone owner)
    (shift : Fin k → ℕ) (hShift : Monotone shift) (U : ℕ) (hBound : ∀ i, shift i ≤ U) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ x : Fin n, x.val+shift (owner x) < n → (π x).val = x.val+shift (owner x)) ∧
      ((univ : Finset (Fin n)).filter (fun x => n ≤ x.val+shift (owner x))).card ≤ U := by
  classical
  let good : Set (Fin n) := {x | x.val+shift (owner x)<n}
  let f (x : Fin n) : Fin n := ⟨(x.val+shift (owner x))%n,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩
  have hF (x : Fin n) (hx : x ∈ good) : (f x).val = x.val+shift (owner x) := Nat.mod_eq_of_lt hx
  have hStrict {x y : Fin n} (h : x < y) : x.val+shift (owner x) < y.val+shift (owner y) :=
    Nat.add_lt_add_of_lt_of_le h (hShift (hOwner h.le))
  have hInj : Set.InjOn f good := by
    intro x hx y hy he
    have h := congrArg Fin.val he
    rw [hF x hx,hF y hy] at h
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact ((hStrict hlt).ne h).elim
    · rfl
    · exact ((hStrict hgt).ne h.symm).elim
  have hMaps : good.MapsTo f (univ : Finset (Fin n)) := by
    intro x _
    exact mem_univ _
  obtain ⟨π,hPi⟩ := hMaps.exists_equiv_extend_of_card_eq (by simp) hInj
  let toAll : (univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val,fun x => ⟨x,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨π.trans toAll,fun x hx => ?_,?_⟩
  · change ((π x).val : Fin n).val = _
    rw [hPi x hx,hF x hx]
  · let bad := (univ : Finset (Fin n)).filter (fun x => n ≤ x.val+shift (owner x))
    let mirror (x : bad) : Fin U :=
      ⟨n-1-x.val.val,by
        have hs := hBound (owner x)
        have hx := (mem_filter.mp x.property).2
        have hx' := x.val.isLt
        omega⟩
    have hMirror : Function.Injective mirror := by
      intro x y h
      apply Subtype.ext
      apply Fin.ext
      have hh := congrArg Fin.val h
      change n-1-x.val.val = n-1-y.val.val at hh
      have hx := x.val.isLt
      have hy := y.val.isLt
      omega
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective mirror hMirror

end

end Lax902677Proofs.CompactDense

end

/-! ## Star Schedule -/

section

/-! The rounded star cuts determine a monotone assignment and a cyclic permutation. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n k : ℕ}

theorem exists_monotone_star_schedule (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i) :
    ∃ owner : Fin n → Fin k, Monotone owner ∧
      ∀ i, ((univ : Finset (Fin n)).filter (fun x => owner x=i)).card =
        starCut n demand (i.val+1)-starCut n demand i.val := by
  classical
  have hK : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    subst k
    simp at hPositive
  let cut := starCut n demand
  have hMono := starCut_monotone n demand
  have hEnd : cut k = n := starCut_end n demand hPositive
  let witness (x : Fin n) : ∃ j : ℕ, x.val < cut (j+1) ∧ j < k := by
    refine ⟨k-1,?_,by omega⟩
    rw [show k-1+1=k by omega,hEnd]
    exact x.isLt
  let owner (x : Fin n) : Fin k := ⟨Nat.find (witness x),(Nat.find_spec (witness x)).2⟩
  have hRight (x : Fin n) : x.val < cut ((owner x).val+1) := (Nat.find_spec (witness x)).1
  have hLeft (x : Fin n) : cut (owner x).val ≤ x.val := by
    by_contra! h
    have hIndex : 0 < (owner x).val := by
      by_contra! hl
      have hz : (owner x).val=0 := by omega
      rw [hz,show cut 0=0 from starCut_zero n demand] at h
      omega
    have hSmaller : (owner x).val-1 < Nat.find (witness x) := by
      change (owner x).val-1 < (owner x).val
      omega
    refine Nat.find_min (witness x) hSmaller ⟨?_,Nat.lt_of_le_of_lt (Nat.sub_le _ _) (owner x).isLt⟩
    rwa [show (owner x).val-1+1=(owner x).val by omega]
  have hMon : Monotone owner := by
    intro x y h
    by_contra! h'
    have hi : (owner y).val+1 ≤ (owner x).val := by omega
    exact (hRight y).not_ge ((hMono hi).trans ((hLeft x).trans h))
  refine ⟨owner,hMon,fun i => ?_⟩
  have hRange (x : Fin n) : owner x=i ↔ cut i.val ≤ x.val ∧ x.val < cut (i.val+1) := by
    constructor
    · rintro rfl
      exact ⟨hLeft x,hRight x⟩
    · intro hx
      apply Fin.ext
      rcases lt_trichotomy (owner x).val i.val with hlt | he | hgt
      · exact ((hRight x).not_ge ((hMono (show (owner x).val+1 ≤ i.val by omega)).trans hx.1)).elim
      · exact he
      · exact (hx.2.not_ge ((hMono (show i.val+1 ≤ (owner x).val by omega)).trans (hLeft x))).elim
  let S := (univ : Finset (Fin n)).filter (fun x => owner x=i)
  have hImage : S.image Fin.val = Ico (cut i.val) (cut (i.val+1)) := by
    ext a
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hRange x).mp (mem_filter.mp hx).2
    · intro ha
      have hi := hMono (show i.val+1 ≤ k by have := i.isLt; omega)
      change cut (i.val+1) ≤ cut k at hi
      rw [hEnd] at hi
      let x : Fin n := ⟨a,ha.2.trans_le hi⟩
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(hRange x).mpr ha⟩,rfl⟩
  change S.card = _
  rw [← card_image_of_injective S Fin.val_injective,hImage,Nat.card_Ico]

theorem exists_star_quota_schedule (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i)
    (shift : Fin k → ℕ) (hShift : Monotone shift) (U : ℕ) (hBound : ∀ i, shift i ≤ U) :
    ∃ (owner : Fin n → Fin k) (π : Equiv.Perm (Fin n)),
      (∀ i, |(((((univ : Finset (Fin n)).filter (fun x => owner x=i)).card*(∑ j, demand j) : ℕ)) : ℤ)-
        (n : ℤ)*demand i| < ((∑ j, demand j : ℕ) : ℤ)) ∧
      (∀ x : Fin n, x.val+shift (owner x) < n → (π x).val = x.val+shift (owner x)) ∧
      ((univ : Finset (Fin n)).filter (fun x => n ≤ x.val+shift (owner x))).card ≤ U := by
  obtain ⟨owner,hOwner,hCard⟩ := exists_monotone_star_schedule n demand hPositive
  obtain ⟨π,hπ,hOver⟩ := exists_star_translation_permutation owner hOwner shift hShift U hBound
  refine ⟨owner,π,fun i => ?_,hπ,hOver⟩
  rw [hCard i]
  exact starCut_quota_error n demand hPositive i

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Greedy Forest -/

section

/-! Initial small labels for a forest given in a parent-first order. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

theorem greedily_label_ordered_forest {k : ℕ} (parent : Fin k → Option (Fin k))
    (hParent : ∀ v u, parent v=some u → u<v) (C : Finset A) (hC : 2*k ≤ C.card) (hZero : 0 ∈ C) :
    ∃ f : Fin k → A, Function.Injective f ∧ (∀ v, f v ∈ C) ∧ (∀ v, v.val=0 → f v=0) ∧
      Set.InjOn (fun v => f v+f ((parent v).getD v)) {v | (parent v).isSome} := by
  let visited (i : ℕ) := (univ : Finset (Fin k)).filter (fun v => v.val < i)
  let inner (i : ℕ) := (visited i).filter (fun v => (parent v).isSome)
  let edge (f : Fin k → A) (v : Fin k) := f v+f ((parent v).getD v)
  have hCount (i : ℕ) (hi : i ≤ k) : (visited i).card ≤ i := by
    exact (card_le_card_of_injOn Fin.val (t := range i) (fun v hv => mem_range.mpr (mem_filter.mp hv).2)
      Fin.val_injective.injOn).trans_eq (card_range i)
  have hStep : ∀ i ≤ k, ∃ f : Fin k → A, Set.InjOn f (visited i : Set (Fin k)) ∧
      (∀ v ∈ visited i, f v ∈ C) ∧ (∀ v ∈ visited i, v.val=0 → f v=0) ∧
      Set.InjOn (edge f) (inner i : Set (Fin k)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hEmpty : visited 0=∅ := by ext v; simp [visited]
      refine ⟨fun _ => 0,?_,?_,?_,?_⟩ <;> simp [inner,hEmpty,Set.injOn_empty]
    | succ i ih =>
      intro hi
      obtain ⟨old,hInj,hInside,hAtZero,hEdge⟩ := ih (by omega)
      let v : Fin k := ⟨i,by omega⟩
      let p := (parent v).getD v
      let bad := (visited i).image old ∪ ((inner i).image (edge old)).image (fun z => z-old p)
      have hBad : bad.card ≤ 2*i := by
        have hVisit := hCount i (by omega)
        have hInner : (inner i).card ≤ i := (card_le_card (filter_subset _ _)).trans hVisit
        exact (card_union_le _ _).trans (add_le_add (card_image_le.trans hVisit)
          (card_image_le.trans (card_image_le.trans hInner)) |>.trans_eq (by omega))
      have hPick : ∃ x ∈ C, x ∉ bad ∧ (i=0 → x=0) := by
        by_cases h : i=0
        · have hEmpty : bad.card=0 := by omega
          exact ⟨0,hZero,by rw [card_eq_zero.mp hEmpty]; simp,fun _ => rfl⟩
        · have hSmall : bad.card<C.card := by omega
          obtain ⟨x,hx,hy⟩ := exists_mem_notMem_of_card_lt_card hSmall
          exact ⟨x,hx,hy,fun e => (h e).elim⟩
      obtain ⟨x,hx,hFresh,hRoot⟩ := hPick
      let f := Function.update old v x
      have hv : v ∉ visited i := by simp [visited,v]
      have hFix (w : Fin k) (hw : w ∈ visited i) : f w=old w :=
        Function.update_of_ne (fun he : w=v => hv (he ▸ hw)) _ _
      have hFv : f v=x := Function.update_self v x old
      have hVisited : visited (i+1)=insert v (visited i) := by
        ext w
        simp only [visited,mem_filter,mem_univ,true_and,mem_insert]
        constructor
        · intro h
          by_cases hs : w.val < i
          · exact Or.inr hs
          · exact Or.inl (Fin.ext (by change w.val=i; omega))
        · rintro (rfl | h)
          · exact Nat.lt_succ_self i
          · omega
      have hOldEdge (w : Fin k) (hw : w ∈ inner i) : edge f w=edge old w := by
        obtain ⟨hw,hs⟩ := mem_filter.mp hw
        cases hP : parent w with
        | none => simp [hP] at hs
        | some u =>
          have hUp : u.val < w.val := hParent w u hP
          have hW : w.val < i := (mem_filter.mp hw).2
          have hu : u ∈ visited i := mem_filter.mpr ⟨mem_univ _,by omega⟩
          simp only [edge,hP,Option.getD_some,hFix w hw,hFix u hu]
      have hNewEdge (hs : (parent v).isSome) : edge f v=x+old p := by
        cases hP : parent v with
        | none => simp [hP] at hs
        | some u =>
          have hUp : u.val < i := hParent v u hP
          have hu : u ∈ visited i := mem_filter.mpr ⟨mem_univ _,hUp⟩
          simp only [edge,p,hP,Option.getD_some,hFv,hFix u hu]
      have hX (w : Fin k) (hw : w ∈ visited i) : x ≠ old w := fun he =>
        hFresh (mem_union_left _ (mem_image.mpr ⟨w,hw,he.symm⟩))
      have hColour (w : Fin k) (hw : w ∈ inner i) : x+old p ≠ edge old w := fun he =>
        hFresh (mem_union_right _ (mem_image.mpr ⟨edge old w,mem_image_of_mem _ hw,(eq_sub_of_add_eq he).symm⟩))
      refine ⟨f,?_,?_,?_,?_⟩
      · intro u hu w hw he
        rw [mem_coe,hVisited] at hu hw
        rcases mem_insert.mp hu with he' | hu' <;> rcases mem_insert.mp hw with he'' | hw'
        · exact he'.trans he''.symm
        · rw [he',hFv,hFix w hw'] at he
          exact (hX w hw' he).elim
        · rw [he'',hFv,hFix u hu'] at he
          exact (hX u hu' he.symm).elim
        · rw [hFix u hu',hFix w hw'] at he
          exact hInj hu' hw' he
      · intro w hw
        rw [hVisited] at hw
        rcases mem_insert.mp hw with rfl | hw
        · rwa [hFv]
        · rw [hFix w hw]
          exact hInside w hw
      · intro w hw hz
        rw [hVisited] at hw
        rcases mem_insert.mp hw with he | hw
        · have h : i=0 := by change v.val=0; rwa [← he]
          rw [he,hFv]
          exact hRoot h
        · rw [hFix w hw]
          exact hAtZero w hw hz
      · intro u hu w hw he
        obtain ⟨hu,huP⟩ := mem_filter.mp hu
        obtain ⟨hw,hwP⟩ := mem_filter.mp hw
        rw [hVisited] at hu hw
        rcases mem_insert.mp hu with he' | hu' <;> rcases mem_insert.mp hw with he'' | hw'
        · exact he'.trans he''.symm
        · have hwI : w ∈ inner i := mem_filter.mpr ⟨hw',hwP⟩
          rw [he',hNewEdge (he' ▸ huP),hOldEdge w hwI] at he
          exact (hColour w hwI he).elim
        · have huI : u ∈ inner i := mem_filter.mpr ⟨hu',huP⟩
          rw [he'',hNewEdge (he'' ▸ hwP),hOldEdge u huI] at he
          exact (hColour u huI he.symm).elim
        · have huI : u ∈ inner i := mem_filter.mpr ⟨hu',huP⟩
          have hwI : w ∈ inner i := mem_filter.mpr ⟨hw',hwP⟩
          rw [hOldEdge u huI,hOldEdge w hwI] at he
          exact hEdge huI hwI he
  obtain ⟨f,hInj,hC,hZero,hEdge⟩ := hStep k le_rfl
  have hAll (v : Fin k) : v ∈ visited k := mem_filter.mpr ⟨mem_univ _,v.isLt⟩
  exact ⟨f,fun u v h => hInj (hAll u) (hAll v) h,fun v => hC v (hAll v),
    fun v => hZero v (hAll v),fun u hu v hv he => hEdge (mem_filter.mpr ⟨hAll u,hu⟩) (mem_filter.mpr ⟨hAll v,hv⟩) he⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Small Core -/

section

/-! Give the marked subforest a rainbow labelling in the first twice-many residues. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

theorem label_dense_small_core (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (r : V)
    (hr : r ∈ S) (parent : V → Option V) (rank : V → ℕ)
    (hRoot : parent r=none) (hRank : ∀ v w, parent v=some w → rank w < rank v)
    (hEdges : ∀ v w, v ∈ S → w ∈ S → T.Adj v w → parent v=some w ∨ parent w=some v)
    (hN : 2*S.card ≤ n) :
    ∃ f : V → ZMod n, DensePartial T S f ∧ f r=0 ∧ ∀ v ∈ S, (f v).val < 2*S.card := by
  let k := Fintype.card S
  let metric (v : S) := if v.val=r then 0 else rank v.val+1
  let e : Fin k ≃ S := RootedOrientation.increasingEnumeration metric
  have hStrict (v w : S) (he : parent v.val=some w.val) : metric w < metric v := by
    have hv : v.val ≠ r := fun h => by rw [h,hRoot] at he; contradiction
    have h := hRank v.val w.val he
    by_cases hw : w.val=r <;> simp [metric,hv,hw] <;> omega
  let pred (i : Fin k) : Option (Fin k) :=
    if h : ∃ w : S, parent (e i).val=some w.val then some (e.symm h.choose) else none
  have hPred (i : Fin k) (w : S) (h : parent (e i).val=some w.val) : pred i=some (e.symm w) := by
    let hw : ∃ x : S, parent (e i).val=some x.val := ⟨w,h⟩
    dsimp only [pred]
    rw [dif_pos hw]
    exact congrArg some (congrArg e.symm (Subtype.ext (Option.some.inj (hw.choose_spec.symm.trans h))))
  have hOrder : Monotone (metric ∘ e) := RootedOrientation.increasingEnumeration_monotone metric
  have hPredRank (i j : Fin k) (h : pred i=some j) : j < i := by
    by_cases hExists : ∃ w : S, parent (e i).val=some w.val
    · dsimp only [pred] at h
      rw [dif_pos hExists] at h
      have he : e.symm hExists.choose=j := Option.some.inj h
      have hlt : metric (e j) < metric (e i) := by
        rw [← he,e.apply_symm_apply]
        exact hStrict _ _ hExists.choose_spec
      exact lt_of_not_ge (fun h => hlt.not_ge (hOrder h))
    · dsimp only [pred] at h
      rw [dif_neg hExists] at h
      contradiction
  let C := (range (2*S.card)).image (fun t : ℕ => (t : ZMod n))
  have hC : 2*k ≤ C.card := by
    have hCast : Set.InjOn (fun t : ℕ => (t : ZMod n)) (range (2*S.card) : Set ℕ) := by
      intro u hu v hv h
      have he := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ((mem_range.mp hu).trans_le hN),
        ZMod.val_natCast_of_lt ((mem_range.mp hv).trans_le hN)] at he
      exact he
    rw [card_image_of_injOn hCast,card_range]
    simp only [k,Fintype.card_coe,le_refl]
  have hZ : 0 ∈ C := by
    have hPos := card_pos.mpr ⟨r,hr⟩
    exact mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.cast_zero⟩
  obtain ⟨lab,hLab,hBox,hZero,hColour⟩ := greedily_label_ordered_forest pred hPredRank C hC hZ
  let f (v : V) := if hv : v ∈ S then lab (e.symm ⟨v,hv⟩) else 0
  have hF (v : S) : f v.val=lab (e.symm v) := by simp [f,v.property]
  have hF' (i : Fin k) : f (e i).val=lab i := by rw [hF,e.symm_apply_apply]
  have hColourAt (a : Sym2 V) (ha : a ∈ denseUsedEdges T S) :
      ∃ i : Fin k, (pred i).isSome ∧ a=s((e i).val,(e ((pred i).getD i)).val) := by
    induction a using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,hu,hv⟩ := (denseUsedEdges_mk T S u v).mp ha
      let U : S := ⟨u,hu⟩
      let W : S := ⟨v,hv⟩
      rcases hEdges u v hu hv hAdj with h | h
      · have hp : pred (e.symm U)=some (e.symm W) := hPred _ W (by simpa only [e.apply_symm_apply] using h)
        exact ⟨e.symm U,by simp [hp],by simp [hp,U,W]⟩
      · have hp : pred (e.symm W)=some (e.symm U) := hPred _ U (by simpa only [e.apply_symm_apply] using h)
        exact ⟨e.symm W,by simp [hp],by simpa [hp,U,W] using (show s(u,v)=s(v,u) from Sym2.eq_swap)⟩
  have hZeroIndex : (e.symm ⟨r,hr⟩).val=0 := by
    let j : Fin k := e.symm ⟨r,hr⟩
    let z : Fin k := ⟨0,j.pos⟩
    have h := hOrder (show z ≤ j by exact Nat.zero_le j.val)
    change metric (e z) ≤ metric (e j) at h
    have hR : e j=(⟨r,hr⟩ : S) := e.apply_symm_apply _
    rw [hR,show metric (⟨r,hr⟩ : S)=0 by simp [metric]] at h
    have hEq : (e z).val=r := by
      by_contra hne
      simp [metric,hne] at h
    have hE : e z=e j := (Subtype.ext hEq).trans hR.symm
    exact (congrArg Fin.val (e.injective hE)).symm
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · intro v hv w hw he
    have hh := hLab ((hF ⟨v,hv⟩).symm.trans (he.trans (hF ⟨w,hw⟩)))
    exact congrArg Subtype.val (e.symm.injective hh)
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := hColourAt a ha
    obtain ⟨j,hj,rfl⟩ := hColourAt b hb
    simp only [edgeSum_mk,hF'] at h
    have he := hColour hi hj h
    rw [he]
  · rw [show f r=lab (e.symm ⟨r,hr⟩) from hF ⟨r,hr⟩]
    exact hZero _ hZeroIndex
  · intro v hv
    obtain ⟨j,hj,he⟩ := mem_image.mp (hBox (e.symm ⟨v,hv⟩))
    rw [show f v=lab (e.symm ⟨v,hv⟩) from hF ⟨v,hv⟩,← he,
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hN)]
    exact mem_range.mp hj

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Allocation -/

section

/-! Allocate retained positions to ordered stars, with a bound on the total number of gaps. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {G I : Type*} [DecidableEq G] [DecidableEq I] [Fintype I]

def positionsFor (positions : Finset G) (owner : G → I) (i : I) : Finset G :=
  positions.filter (fun x => owner x=i)

theorem allocate_retained_star_positions (retained forbidden : Finset G) (owner : G → I)
    (quota : I → ℕ) :
    ∃ part : I → Finset G,
      (∀ i, part i ⊆ positionsFor (retained \ forbidden) owner i ∧ (part i).card ≤ quota i) ∧
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      (∑ i, (quota i-(part i).card)) ≤
        (∑ i, (quota i-(positionsFor retained owner i).card))+forbidden.card := by
  classical
  let room (i : I) := positionsFor (retained \ forbidden) owner i
  let old (i : I) := positionsFor retained owner i
  have hAlloc (i : I) : ∃ P : Finset G, P ⊆ room i ∧ P.card=min (room i).card (quota i) :=
    exists_subset_card_eq (min_le_left _ _)
  choose part hSub hCount using hAlloc
  have hCut (i : I) : room i = old i \ forbidden := by
    ext x
    simp only [room,old,positionsFor,mem_filter,mem_sdiff]
    tauto
  have hChange (i : I) : (old i).card ≤ (room i).card + (old i ∩ forbidden).card := by
    rw [hCut,card_sdiff_add_card_inter]
  have hLost : (∑ i, (old i ∩ forbidden).card) ≤ forbidden.card := by
    have hAt (i : I) : old i ∩ forbidden = (retained ∩ forbidden).filter (fun x => owner x=i) := by
      ext x
      simp only [old,positionsFor,mem_inter,mem_filter]
      tauto
    simp_rw [hAt,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simpa using card_le_card (inter_subset_right : retained ∩ forbidden ⊆ forbidden)
  refine ⟨part,fun i => ⟨hSub i,(hCount i).trans_le (min_le_right _ _)⟩,fun i j hne => ?_,?_⟩
  · refine disjoint_left.mpr (fun x hxi hxj => ?_)
    have hi := (mem_filter.mp (hSub i hxi)).2
    have hj := (mem_filter.mp (hSub j hxj)).2
    exact hne (hi.symm.trans hj)
  · calc
      _ ≤ ∑ i, ((quota i-(old i).card)+(old i ∩ forbidden).card) := by
        apply sum_le_sum
        intro i _
        have hA := hChange i
        rw [hCount i]
        omega
      _ = (∑ i, (quota i-(old i).card))+(∑ i, (old i ∩ forbidden).card) := by
        rw [sum_add_distrib]
      _ ≤ _ := Nat.add_le_add_left hLost _

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Layout -/

section

/-! Lift the ordered quota schedule to the cyclic group, including the zero-demand case. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]

structure StarLayout (d : I → ℕ) (shift : I → ZMod n) (U : ℕ) where
  owner : ZMod n → I
  π : ZMod n ≃ ZMod n
  bad : Finset (ZMod n)
  small : bad.card ≤ U
  move : ∀ x ∉ bad, π x = x + shift (owner x)
  quota : ∀ i, |((positionsFor univ owner i).card : ℝ) * ((∑ j, d j : ℕ) / (n:ℝ)) - d i| ≤ 1

private theorem round_estimate {a l t n : ℕ} (hn : 0 < n) (hl : l ≤ n)
    (h : |((a*l:ℕ):ℤ)-(n:ℤ)*t| < (l:ℤ)) :
    |(a:ℝ)*((l:ℝ)/n) - t| ≤ 1 := by
  have h' : |(a:ℝ)*l-(n:ℝ)*t| < (l:ℝ) := by exact_mod_cast h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_div_assoc,div_sub' (by positivity : (n:ℝ) ≠ 0),abs_div,abs_of_pos hn',div_le_one hn']
  exact h'.le.trans (by exact_mod_cast hl)

set_option maxHeartbeats 800000 in
theorem exists_star_layout (i₀ : I) (d : I → ℕ) (shift : I → ZMod n) (U : ℕ)
    (hd : (∑ i, d i) ≤ n) (hU : ∀ i, (shift i).val ≤ U) :
    Nonempty (StarLayout d shift U) := by
  classical
  by_cases h : (∑ i, d i) = 0
  · refine ⟨⟨fun _ => i₀,Equiv.addRight (shift i₀),∅,by simp,fun _ _ => rfl,?_⟩⟩
    intro i
    have hz : d i ≤ ∑ j, d j := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have hi : d i = 0 := by omega
    simp [h,hi]
  let k := Fintype.card I
  let val (i) := (shift i).val
  let e : Fin k ≃ I := RootedOrientation.increasingEnumeration val
  let z : Fin n ≃ ZMod n := ⟨fun i => i.val,fun x => ⟨x.val,x.val_lt⟩,
    fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt),fun x => ZMod.natCast_zmod_val x⟩
  have hs : (∑ i, d (e i)) = ∑ i, d i := Equiv.sum_comp e d
  obtain ⟨f,π,hRound,hMove,hBad⟩ := exists_star_quota_schedule n (fun i => d (e i))
    (hs.symm ▸ Nat.pos_of_ne_zero h) (val ∘ e) (RootedOrientation.increasingEnumeration_monotone val)
    U (fun i => hU _)
  let g (x : ZMod n) := e (f (z.symm x))
  let bad := univ.filter fun x : Fin n => n ≤ x.val + val (e (f x))
  refine ⟨⟨g,(z.symm.trans π).trans z,bad.map z.toEmbedding,(card_map _).trans_le hBad,?_,?_⟩⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := z.surjective x
    have hu : u.val+val (e (f u)) < n := by
      by_contra! he
      exact hx (mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
    change z (π (z.symm (z u))) = z u + shift (e (f (z.symm (z u))))
    rw [z.symm_apply_apply]
    change ((π u).val : ZMod n) = (u.val:ZMod n) + shift (e (f u))
    rw [hMove _ hu,Nat.cast_add,Function.comp_apply]
    exact congrArg (fun x : ZMod n => (u.val:ZMod n)+x) (ZMod.natCast_zmod_val _)
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have he : positionsFor univ g (e j) = (univ.filter fun x => f x = j).map z.toEmbedding := by
      ext x
      obtain ⟨u,rfl⟩ := z.surjective x
      simp [positionsFor,g,mem_map]
    rw [he,card_map]
    apply round_estimate (NeZero.pos n) hd
    simpa only [hs] using hRound j

end

end Lax902677Proofs.CompactDense

end
