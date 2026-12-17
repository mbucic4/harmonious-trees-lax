import Lax902677Proofs.Core.DenseLaneRepair
import Lax902677Proofs.Core.DensePathDistance
import Lax902677Proofs.Core.DensePathElimination
import Lax902677Proofs.Core.DensePathFill
import Lax902677Proofs.Core.DensePathInventory
import Lax902677Proofs.Core.DensePathUnpaired

/-! ## Dense Path Fill Repair -/

section

/-! Reinsert the exceptional six-edge paths, keeping both arrays injective. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

theorem PathPairInj.mono {Z U : Finset (ZMod n)} (h : PathPairInj Z) (hs : U ⊆ Z) :
    PathPairInj U := by
  apply Set.InjOn.mono _ h
  intro x hx
  exact mem_product.mpr ⟨hs (mem_product.mp hx).1,mem_univ _⟩

theorem pathPairs_mono {Z U : Finset (ZMod n)} (hs : U ⊆ Z) :
    pathColourPairSet U 2 ⊆ pathColourPairSet Z 2 := by
  apply image_mono
  intro x hx
  exact mem_product.mpr ⟨hs (mem_product.mp hx).1,mem_univ _⟩

theorem PathPairInj.remove {Z U : Finset (ZMod n)} (h : PathPairInj Z) (hs : U ⊆ Z) :
    Disjoint (pathColourPairSet U 2) (pathColourPairSet (Z \ U) 2) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,he⟩ := mem_image.mp hy
  obtain ⟨hq₁,hq₂⟩ := mem_sdiff.mp (mem_product.mp hq).1
  have hp₁ := (mem_product.mp hp).1
  have eq : q=p := h (mem_product.mpr ⟨hq₁,mem_univ _⟩) (mem_product.mpr ⟨hs hp₁,mem_univ _⟩) he
  exact hq₂ (eq.symm ▸ hp₁)

theorem exceptional_colour_row (q : PathCharge n) (t : ZMod n)
    (hPair : PathPairInj {t,t+q.phase}) (hne : q.first ≠ q.last)
    (hd : Disjoint {q.first,q.last} (pathColourPairSet {t,t+q.phase} 2)) :
    let v := exceptionalPathColors q.first q.last t q.phase 2
    Function.Injective v ∧ ∀ j, v j ∈ ({q.first,q.last} : Finset _) ∪ pathColourPairSet {t,t+q.phase} 2 := by
  intro v
  have hPhase : t ≠ t+q.phase := by
    intro h
    have hZero : q.phase=0 := by simpa using h.symm
    exact q.phase_nontrivial (by rw [hZero,smul_zero])
  have hEq : univ.image v = ({q.first,q.last} : Finset _) ∪ pathColourPairSet {t,t+q.phase} 2 := by
    ext z
    simp only [mem_union,mem_insert,mem_singleton,mem_image,mem_univ,true_and,
      pathColourPairSet,Prod.exists,mem_product,and_true,Fin.exists_fin_succ,
      Fin.exists_fin_zero,Bool.exists_bool]
    simp [v,exceptionalPathColors,or_and_right,exists_or,eq_comm]
    <;> tauto
  have hCard := (path_colour_pair_set_card {t,t+q.phase} 2 hPair).1
  have hCount : (univ.image v).card=(univ : Finset (Fin 6)).card := by
    rw [hEq,card_union_of_disjoint hd,hCard]
    simp [hne,hPhase]
  refine ⟨fun i _ h => (card_image_iff.mp hCount) (mem_univ _) (mem_univ _) h,?_⟩
  intro j
  rw [← hEq]
  exact mem_image_of_mem v (mem_univ j)

def pathChargeColours (qs : List (PathCharge n)) : List (ZMod n) :=
  qs.flatMap (fun q => [q.first,q.last])

theorem PathRepairSequence.fill {qs : List (PathCharge n)} {S A : CyclicParts n}
    (seq : PathRepairSequence qs S A) (hPair : PathPairInj (S 2))
    (hN : (pathChargeColours qs).Nodup)
    (hD : Disjoint (pathChargeColours qs).toFinset (pathColourPairSet (S 2) 2))
    (base : Nonempty (DensePathFill (A 0) (A 1) (pathColourPairSet (A 2) 2))) :
    Nonempty (DensePathFill (S 0) (S 1) ((pathChargeColours qs).toFinset ∪ pathColourPairSet (S 2) 2)) := by
  induction seq with
  | done S => simpa [pathChargeColours] using base
  | take q tail S A x t hx ht hte hDistinct hInside rest ih =>
    let W := (pathChargeColours tail).toFinset
    let Z := ({t,t+q.phase} : Finset (ZMod n))
    let C := ({q.first,q.last} : Finset (ZMod n))
    have hZS : Z ⊆ S 2 := by
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact ht
      · exact (mem_singleton.mp h).symm ▸ hte
    have hEq : (pathChargeColours (q::tail)).toFinset = C ∪ W := by
      ext z
      simp [C,W,pathChargeColours,or_assoc]
    have hNN : (q.first ≠ q.last ∧ q.first ∉ W) ∧ q.last ∉ W ∧ (pathChargeColours tail).Nodup := by
      simpa [pathChargeColours,W] using hN
    rw [hEq] at hD ⊢
    obtain ⟨hCS,hWS⟩ := disjoint_union_left.mp hD
    have hCW : Disjoint C W := by
      simp [C,disjoint_insert_left,hNN.1.2,hNN.2.1]
    have hNew := pathPairs_mono hZS
    have hOld := pathPairs_mono (show S 2 \ Z ⊆ S 2 from sdiff_subset)
    have hRest : Disjoint W (pathColourPairSet (S 2 \ Z) 2) := hWS.mono_right hOld
    obtain ⟨g⟩ := ih (hPair.mono sdiff_subset) hNN.2.2 hRest base
    let y := exceptionalPathLabels x q.first t q.phase 2
    let f := fun z => if z=x then y else g.value z
    have hf : f x=y := if_pos rfl
    have hg (z) (hz : z ≠ x) : f z=g.value z := if_neg hz
    have hCol : pathSums f x = exceptionalPathColors q.first q.last t q.phase 2 := by
      funext j
      rw [pathSums,hf]
      apply exceptionalPath_edge_sum
      convert q.phase_eq using 1
      norm_num [nsmul_eq_mul]
    obtain ⟨hInj,hMem⟩ := exceptional_colour_row q t (hPair.mono hZS) hNN.1.1 (hCS.mono_right hNew)
    have hFresh : Disjoint (C ∪ pathColourPairSet Z 2) (W ∪ pathColourPairSet (S 2 \ Z) 2) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hCW,hCS.mono_right hOld⟩,
        disjoint_union_right.mpr ⟨(hWS.mono_right hNew).symm,hPair.remove hZS⟩⟩
    have hIn : pathInner f x = exceptionalInterior x q.first t q.phase 2 := by
      funext j
      rw [pathInner,hf]
      rfl
    refine ⟨⟨f,?_,?_,?_,?_⟩⟩
    · intro z hz
      by_cases a : z=x
      · subst z; rw [hf]; rfl
      rw [hg z a]
      exact g.upper z (mem_erase.mpr ⟨a,hz⟩)
    · intro z hz
      by_cases a : z=x
      · subst z; rw [hf]; rfl
      rw [hg z a]
      exact g.lower z (mem_erase.mpr ⟨a,hz⟩)
    · apply PathRows.extend (x := x) g.inner sdiff_subset
      · intro z hz j; rw [pathInner,hg z hz]; rfl
      · rwa [hIn]
      · rw [hIn]; exact hInside
      · intro j
        rw [hIn]
        exact fun he => (mem_sdiff.mp he).2 (mem_image_of_mem _ (mem_univ j))
    · apply PathRows.extend (x := x) g.sums (union_subset_union subset_union_right hOld)
      · intro z hz j; rw [pathSums,hg z hz]; rfl
      · rwa [hCol]
      · intro j; rw [hCol]; exact union_subset_union subset_union_left hNew (hMem j)
      · intro j; rw [hCol]; exact disjoint_left.mp hFresh (hMem j)

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Charges -/

section

/-! Choose the phase for each bad colour pair so that all charges balance exactly. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

theorem exists_balanced_dense_path_charges (hn : 20<n) (W : Finset (ZMod n)) (hW : W.Nonempty)
    (hEven : W.card%2=0) (σ : ZMod n) (hSum : 2 • σ = (∑ w ∈ W,w)-(W.card : ZMod n)) :
    ∃ (I : Type) (_ : Fintype I) (pair : I × Bool ≃ W) (charge : I → PathCharge n),
      (∀ i, (charge i).first=(pair (i,false)).val ∧ (charge i).last=(pair (i,true)).val) ∧
      (∑ i, (charge i).amount)=σ := by
  obtain ⟨I,hI,pair,hParity⟩ := exists_parity_color_pairing W σ hEven hSum
  letI := hI
  let gap (i : I) : Prop := (pair (i,true)).val-(pair (i,false)).val ∉ ({2,6,10} : Finset (ZMod n))
  let flip (i : I) : Bool ≃ Bool := if gap i then Equiv.refl _ else Equiv.swap false true
  let order : I × Bool ≃ I × Bool :=
    ⟨fun x => (x.1,flip x.1 x.2),fun x => (x.1,(flip x.1).symm x.2),
      fun x => Prod.ext rfl ((flip x.1).symm_apply_apply x.2),
      fun x => Prod.ext rfl ((flip x.1).apply_symm_apply x.2)⟩
  let P := order.trans pair
  let γ (i : I) := (P (i,false)).val
  let η (i : I) := (P (i,true)).val
  have hGap (i : I) : η i-γ i ∉ ({2,6,10} : Finset (ZMod n)) := by
    by_cases h : gap i
    · simp only [η,γ,P,Equiv.trans_apply,order,Equiv.coe_fn_mk,flip,if_pos h,Equiv.refl_apply]
      exact h
    · have hr := (order_exceptional_pair hn (pair (i,false)).val (pair (i,true)).val).resolve_left h
      simpa [η,γ,P,order,flip,h] using hr
  have hPar (i : I) (h : n%2=0) : (γ i).val%2=(η i).val%2 := by
    by_cases h' : gap i
    · simpa [η,γ,P,order,flip,h'] using hParity i h
    · simpa [η,γ,P,order,flip,h'] using (hParity i h).symm
  let e (i : I) := (exceptional_path_phase_exists (γ i) (η i) (hPar i)).choose
  have he (i : I) : 2 • e i=η i-γ i-6 := (exceptional_path_phase_exists (γ i) (η i) (hPar i)).choose_spec
  let cost (i : I) := γ i+e i+2
  have hCost (i : I) : 2 • cost i=γ i+η i-2 := by
    have h := he i
    rw [two_nsmul] at h ⊢
    dsimp only [cost]
    linear_combination h
  have hSize : W.card=2*Fintype.card I := by
    have h := Fintype.card_congr P
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at h
    omega
  have hWsum : (∑ i, (γ i+η i))=∑ x ∈ W,x := by
    calc
      _ = ∑ q : I × Bool, (P q).val := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_bool, add_comm]
      _ = ∑ q : W, q.val := Fintype.sum_equiv P _ _ (fun _ => rfl)
      _ = _ := sum_attach W id
  have hDouble : 2 • (∑ i, cost i)=2 • σ := by
    rw [Finset.smul_sum]
    simp_rw [hCost]
    rw [sum_sub_distrib,hWsum,sum_const,card_univ,hSum,hSize]
    simp only [Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul]
    ring
  let diff := σ-(∑ i, cost i)
  have hDiff : 2 • diff=0 := by unfold diff; rw [nsmul_sub,hDouble,sub_self]
  obtain ⟨w,hw⟩ := hW
  let j := (P.symm ⟨w,hw⟩).1
  let e' (i : I) := e i+if i=j then diff else 0
  have he' (i : I) : 2 • e' i=η i-γ i-6 := by
    unfold e'
    rw [nsmul_add,he]
    by_cases h : i=j <;> simp [h,hDiff]
  let charge (i : I) : PathCharge n :=
    ⟨γ i,η i,e' i,he' i,(exceptional_phase_separates _ _ _ (hGap i) (he' i)).1,
      (exceptional_phase_separates _ _ _ (hGap i) (he' i)).2.1,
      (exceptional_phase_separates _ _ _ (hGap i) (he' i)).2.2⟩
  refine ⟨I,hI,P,charge,fun _ => ⟨rfl,rfl⟩,?_⟩
  have hAmount (i : I) : (charge i).amount=cost i+(if i=j then diff else 0) := by
    dsimp only [charge,PathCharge.amount,cost,e']
    abel
  simp_rw [hAmount,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,diff]
  abel

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Charge List -/

section

/-! Enumerate the chosen exceptional pairs without changing their total charge. -/

open Finset
open scoped Classical BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem nodup_of_card_length (l : List (ZMod n)) (h : l.toFinset.card = l.length) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons,List.length_cons] at h
    have ha : a ∉ l.toFinset := by
      intro he
      rw [insert_eq_of_mem he] at h
      have hc := List.toFinset_card_le (l := l)
      omega
    rw [card_insert_of_notMem ha] at h
    exact List.nodup_cons.mpr ⟨fun he => ha (List.mem_toFinset.mpr he),ih (by omega)⟩

theorem exists_dense_path_charge_list (hn : 20<n) (W : Finset (ZMod n)) (hW : W.Nonempty)
    (hEven : W.card%2=0) (σ : ZMod n) (hSum : 2 • σ = (∑ w ∈ W,w)-(W.card : ZMod n)) :
    ∃ qs : List (PathCharge n), (pathChargeColours qs).toFinset = W ∧
      (pathChargeColours qs).Nodup ∧ 2*qs.length=W.card ∧ (qs.map PathCharge.amount).sum=σ := by
  obtain ⟨I,hI,pair,charge,hEnds,hCost⟩ := exists_balanced_dense_path_charges hn W hW hEven σ hSum
  letI := hI
  let qs := (univ : Finset I).toList.map charge
  have hCount : 2*qs.length = W.card := by
    simpa [qs,mul_comm] using Fintype.card_congr pair
  have hSet : (pathChargeColours qs).toFinset = W := by
    ext z
    simp only [List.mem_toFinset,pathChargeColours,List.mem_flatMap,qs,List.mem_map,
      Finset.mem_toList,mem_univ,true_and,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨q,⟨i,rfl⟩,h⟩
      rw [(hEnds i).1,(hEnds i).2] at h
      rcases h with rfl | rfl <;> exact Subtype.property _
    · intro hz
      obtain ⟨⟨i,b⟩,he⟩ := pair.surjective ⟨z,hz⟩
      refine ⟨charge i,⟨i,rfl⟩,?_⟩
      cases b
      · exact .inl ((congrArg Subtype.val he).symm.trans (hEnds i).1.symm)
      · exact .inr ((congrArg Subtype.val he).symm.trans (hEnds i).2.symm)
  have hLen (l : List (PathCharge n)) : (pathChargeColours l).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (a.first::a.last::pathChargeColours l).length = 2*(a::l).length
      simp only [List.length_cons]; omega
  refine ⟨qs,hSet,nodup_of_card_length _ (by rw [hSet,hLen,hCount]),hCount,?_⟩
  unfold qs
  rw [List.map_map,Finset.sum_map_toList]
  exact hCost

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Full Close -/

section

/-! Finish all six-edge paths, including the unpaired colours.
The even positions reserved for ordinary paths stay inaccessible to the
exceptional repairs until their common matching is ready. -/

open Finset
open scoped Classical BigOperators symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

def protectedPathParts (K L Z : Finset (ZMod n)) : CyclicParts n :=
  pathRepairLeft K (L \ univ.image (densePathEven K)) Z

set_option maxHeartbeats 700000 in
theorem close_dense_paths_with_exceptions (hn : 20<n) (K L C Z W : Finset (ZMod n))
    (hSlots : Function.Injective (densePathSlot K)) (hInside : ∀ x, densePathEven K x ∈ L)
    (hDisj : Disjoint K L) (hL : L.card=5*K.card) (hC : C.card=6*K.card)
    (hZero : 0 ∉ K) (hZero' : 0 ∉ L) (hPair : PathPairInj Z)
    (hPairSub : pathColourPairSet Z 2 ⊆ C) (hW : W.Nonempty) (hRest : W=C \ pathColourPairSet Z 2)
    (hTotal : 2*Z.card+W.card=C.card)
    (hDecomp : (∑ z ∈ C,z)=2 • (∑ x ∈ Z,x)+Z.card • (2 : ZMod n)+∑ w ∈ W,w)
    (hSum : (∑ z ∈ C,z)=2 • ((∑ x ∈ K,x)+(∑ y ∈ L,y))+(3*K.card) • (2 : ZMod n))
    (raw : CyclicParts n)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hShiftZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j) (B : ℕ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*B+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ raw (signedMenuPart M i))
    (hBudget : (pathRepairBan raw (protectedPathParts K L Z)).card + 4*W.card ≤ B)
    (b e : ℝ) (hGood : DenseExactSampleGood (flipThird (expandedPathSample raw)) b)
    (hSize : ∀ i, |((expandedPathSample raw i).card : ℝ) - (3*K.card : ℕ)| ≤ e)
    (hSmall : 6*(B : ℝ)+e+3*W.card ≤ (n : ℝ)^(1-50*b)) :
    Nonempty (DensePathFill K L C) := by
  obtain ⟨hEven,hDouble⟩ := path_unpaired_charge_sum K L Z W C hC hTotal hDecomp hSum
  obtain ⟨qs,hSet,hN,hLen,hCharge⟩ :=
    exists_dense_path_charge_list hn W hW hEven (pathResidualSum K L Z) hDouble
  let S := protectedPathParts K L Z
  let P := univ.image (densePathEven K)
  have hP : P ⊆ L := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hInside j
  have hFree : Disjoint (S 1) P := by
    change Disjoint (L \ P) P
    exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hFull : S 1 ∪ P = L := sdiff_union_of_subset hP
  have hBudget' : (pathRepairBan raw S).card + 8*qs.length ≤ B := by
    change (pathRepairBan raw S).card + 4*W.card ≤ B at hBudget
    omega
  obtain ⟨A,hSeq,hLoss,hBal⟩ := eliminate_dense_path_charges raw shifts hShiftZero hShift B hSupply qs S hBudget'
  have hSum' : pathResidualSum (A 0) (A 1 ∪ P) (A 2)=0 :=
    hSeq.restored_sum P hFree hBal (by rw [hFull]; exact hCharge)
  have hr := hSeq.restore P hFree
  obtain ⟨hSub,hK,hL',hZ'⟩ := hr.remaining
  change (A 0).card + qs.length = K.card at hK
  change (A 1 ∪ P).card + 5*qs.length = (S 1 ∪ P).card at hL'
  rw [hFull] at hL'
  change (A 2).card + 2*qs.length = Z.card at hZ'
  have hKsub : A 0 ⊆ K := hSub 0
  have hLsub : A 1 ∪ P ⊆ L := hFull ▸ (show A 1 ∪ P ⊆ S 1 ∪ P from hSub 1)
  have hDisj' := hDisj.mono hKsub hLsub
  have hSlots' := densePathSlot_restrict hKsub hSlots
  have hProtected (x : A 0 × Fin 2) : densePathEven (A 0) x ∈ P :=
    mem_image.mpr ⟨(⟨x.1.val,hKsub x.1.property⟩,x.2),mem_univ _,rfl⟩
  have hEven' (x : A 0 × Fin 2) : densePathEven (A 0) x ∈ A 1 ∪ P :=
    mem_union_right _ (hProtected x)
  have hLSize : (A 1 ∪ P).card = 5*(A 0).card := by omega
  have hZSize : (A 2).card = 3*(A 0).card := by omega
  have hCount (i) : |((expandedPathSample raw i).card : ℝ) - (3*(A 0).card : ℕ)| ≤ e+3*W.card := by
    have h₁ : (A 0).card ≤ K.card := by omega
    have h₂ : K.card ≤ (A 0).card + W.card := by omega
    have h₁' : ((A 0).card : ℝ) ≤ K.card := by exact_mod_cast h₁
    have h₂' : (K.card : ℝ) ≤ (A 0).card + (W.card : ℝ) := by exact_mod_cast h₂
    obtain ⟨hl,hu⟩ := abs_le.mp (hSize i)
    push_cast at hl hu ⊢
    rw [abs_le]
    constructor <;> linarith
  have hDist := densePath_repair_distance raw A P (hFree.mono_left (hSeq.remaining.1 1))
    hProtected hDisj' hSlots' hLSize hZSize hCount
  have hBudgetR : ((pathRepairBan raw A).card : ℝ) ≤ B := by exact_mod_cast hLoss.trans hBudget'
  obtain ⟨slots,hValues,hSep,hMatch⟩ := ordinary_path_matching_of_residual (A 0) (A 1 ∪ P) (A 2)
    hSlots' hEven' hDisj' hLSize hZSize hSum' (fun h => hZero (hKsub h)) (fun h => hZero' (hLsub h))
    (expandedPathSample raw) b hGood (fun i => (hDist i).trans (by linarith only [hBudgetR,hSmall]))
  have hBase := densePathFill_of_matching _ _ _ hEven' (hPair.mono (hSub 2)) slots hValues hSep hMatch
  have hSep' : Disjoint (pathChargeColours qs).toFinset (pathColourPairSet Z 2) := by
    rw [hSet,hRest]
    exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hFill := hr.fill hPair hN hSep' hBase
  change Nonempty (DensePathFill K (S 1 ∪ P) ((pathChargeColours qs).toFinset ∪ pathColourPairSet Z 2)) at hFill
  rwa [hFull,hSet,hRest,sdiff_union_of_subset hPairSub] at hFill

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Graph Close -/

section

/-! Restore all the selected paths in a partial labelling of the original tree.
A count of the lost sites bounds the number of exceptional pairs. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I] {n : ℕ} [NeZero n]

set_option maxHeartbeats 700000 in
theorem rainbow_of_dense_path_residual (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (hn : 20<n) (hN : Fintype.card V=n) (path : I × Fin 7 ↪ V)
    (hPath : ∀ (i : I) (j : Fin 6), G.Adj (path (i,j.castSucc)) (path (i,j.succ)))
    (hInternal : ∀ (i : I) j, 0<j.val → j.val<6 → G.degree (path (i,j))=2)
    (K : Finset (ZMod n)) (start : I ≃ K) (f : V → ZMod n)
    (hUpper : ∀ i, f (path (i,0))=(start i).val)
    (hLower : ∀ i, f (path (i,6))=(start i).val+3 • (2 : ZMod n))
    (hSlots : Function.Injective (densePathSlot K))
    (hZero : 0 ∉ K) (raw : CyclicParts n) (hPair : PathPairInj (raw 2))
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hShiftZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j) (E : ℕ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*(12*(E+1))+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ raw (signedMenuPart M i))
    (b e : ℝ) (hGood : DenseExactSampleGood (flipThird (expandedPathSample raw)) b)
    (hSize : ∀ i, |((expandedPathSample raw i).card : ℝ) - (3*K.card : ℕ)| ≤ e)
    (hSmall : 78*((E : ℝ)+1)+e ≤ (n : ℝ)^(1-50*b)) :
    let S := (densePathInteriorVertices path)ᶜ
    let L := pathUnusedLabels path f
    let C := pathUnusedColours G path f
    DensePartial G S f → reservedColour G S 2 f ∉ denseUsedColours G S f →
    (∃ v ∈ S, f v=0) → (∀ x, densePathEven K x ∈ L) →
    (raw 0 \ K).card ≤ E → (raw 1 \ (L \ univ.image (densePathEven K))).card ≤ E →
    (pathColourPairSet (raw 2) 2 ∆ C).card ≤ E →
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  intro S L C hLabel hReserve hRoot hInside hKloss hLloss hCloss
  obtain ⟨D⟩ := split_dense_paths G path hPath hInternal
  obtain ⟨hL,hC,hSum⟩ := D.inventory hTree hN K start f hUpper hLower hLabel hReserve
  change L.card=5*K.card at hL
  change C.card=6*K.card at hC
  have hK : 0<K.card := by
    rw [← Fintype.card_coe,← Fintype.card_congr start]
    exact Fintype.card_pos
  have hCpos : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨Z,W,hZ,hZSub,hW,hRest,hLost,hWloss,hTotal,hDecomp⟩ :=
    retain_pairs_with_remainder (raw 2) C 2 hCpos hPair
  have hZloss : (raw 2 \ Z).card ≤ E+1 := by
    have hh : (pathColourPairSet (raw 2) 2 \ C).card ≤ E := by
      rw [symmDiff_def] at hCloss
      exact (card_le_card subset_union_left).trans hCloss
    omega
  have hBudget : (pathRepairBan raw (protectedPathParts K L Z)).card + 4*W.card ≤ 12*(E+1) := by
    let X := raw 0 \ K
    let Y := raw 1 \ (L \ univ.image (densePathEven K))
    let P := raw 2 \ Z
    change (X ∪ Y ∪ P).card + 4*W.card ≤ _
    have h₁ := card_union_le X Y
    have h₂ := card_union_le (X ∪ Y) P
    change X.card ≤ E at hKloss
    change Y.card ≤ E at hLloss
    change P.card ≤ E+1 at hZloss
    omega
  have hSmall' : 6*((12*(E+1) : ℕ) : ℝ)+e+3*W.card ≤ (n : ℝ)^(1-50*b) := by
    have hw : (W.card : ℝ) ≤ 2*E+2 := by exact_mod_cast (show W.card ≤ 2*E+2 by omega)
    push_cast
    linarith only [hSmall,hw]
  have hMark : K ⊆ S.image f := by
    intro x hx
    obtain ⟨i,hi⟩ := start.surjective ⟨x,hx⟩
    have h : path (i,0) ∈ S := by simp [S,densePathInterior_iff]
    exact mem_image.mpr ⟨_,h,(hUpper i).trans (congrArg Subtype.val hi)⟩
  have hDisj : Disjoint K L := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (hMark hx))
  have hNoZero : 0 ∉ L := fun h => (mem_sdiff.mp h).2 (mem_image.mpr hRoot)
  obtain ⟨fill⟩ := close_dense_paths_with_exceptions hn K L C Z W hSlots hInside hDisj hL hC hZero hNoZero
    (hPair.mono hZ) hZSub hW hRest hTotal hDecomp hSum raw shifts hShiftZero hShift _ hSupply hBudget
    b e hGood hSize hSmall'
  let old (v : D.old) := f (D.vertices (.inl v))
  have hOld : Function.Injective old := fun u v h =>
    Sum.inl.inj (D.vertices.injective (hLabel.1 (D.old_mem u) (D.old_mem v) h))
  have hOldU (i : I) : old (D.upper i)=(start i).val := by
    change f (D.vertices (densePathVertexIndex D.upper D.lower i 0)) = _
    rw [D.path_vertices,hUpper]
  have hOldL (i : I) : old (D.lower i)=(start i).val+3 • (2 : ZMod n) := by
    change f (D.vertices (densePathVertexIndex D.upper D.lower i 6)) = _
    rw [D.path_vertices,hLower]
  have hOldFresh (v : D.old) : old v ∉ L :=
    fun h => (mem_sdiff.mp h).2 (mem_image_of_mem f (D.old_mem v))
  have hEdge (a : D.oldEdge) :
      old (D.ends a).1+old (D.ends a).2=edgeSum f (D.edges (.inl a)).val := by
    rw [D.old_edges,edgeSum_mk]
  have hOldC : Function.Injective (fun a => old (D.ends a).1+old (D.ends a).2) := by
    intro a b' h
    have he := hLabel.2 (D.old_edge_mem a) (D.old_edge_mem b') ((hEdge a).symm.trans (h.trans (hEdge b')))
    exact Sum.inl.inj (D.edges.injective (Subtype.ext he))
  have hCFresh (a : D.oldEdge) : old (D.ends a).1+old (D.ends a).2 ∉ C := by
    rw [hEdge]
    exact fun h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (D.old_edge_mem a))
  obtain ⟨label,hRain,_⟩ := rainbow_from_dense_path_fill G hN D old hOld K L C start hOldU hOldL
    hOldFresh hOldC hCFresh fill
  exact ⟨label,hRain⟩

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Path State -/

section

/-! Read the three starts of each reserved path from its four already labelled positions. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open PathDraw

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {path : I × Fin 7 ↪ V} {A : Finset V}
  {n : ℕ} [NeZero n] {f : V → ZMod n} {d : ZMod n → PathCoin}

def pathEvenIndex (j : Fin 4) : Fin 7 := ⟨2*j.val,by omega⟩

def pathBase (path : I × Fin 7 ↪ V) := (densePathInteriorVertices path)ᶜ

def pathHeads (path : I × Fin 7 ↪ V) (f : V → ZMod n) := univ.image (fun i => f (path (i,0)))

structure PathState (T : SimpleGraph V) [DecidableRel T.Adj] (path : I × Fin 7 ↪ V)
    (A : Finset V) (d : ZMod n → PathCoin) (f : V → ZMod n) : Prop where
  labelled : DensePartial T A f
  reserved : reservedColour T A 2 f ∉ denseUsedColours T A f
  base : pathBase path ⊆ A
  even : ∀ i j, path (i,pathEvenIndex j) ∈ A
  shift : ∀ i j, f (path (i,pathEvenIndex j)) = f (path (i,0))+j.val • (2:ZMod n)
  good : ∀ i, f (path (i,0)) ∈ starts d ∪ Y d
  zero : ∃ r ∈ pathBase path, f r=0 ∧ ∀ i, path (i,0) ≠ r

namespace PathState

variable (H : PathState T path A d f)

include H

theorem head_inj : Function.Injective (fun i => f (path (i,0))) := by
  intro i j he
  have hi : path (i,0) ∈ A := H.even i 0
  have hj : path (j,0) ∈ A := H.even j 0
  exact congrArg Prod.fst (path.injective (H.labelled.1 hi hj he))

theorem head_count : (pathHeads path f).card = Fintype.card I := by
  rw [pathHeads,card_image_of_injective _ H.head_inj,card_univ]

def start : I ≃ pathHeads path f := Equiv.ofBijective
  (fun i => ⟨f (path (i,0)),mem_image_of_mem _ (mem_univ _)⟩)
  ⟨fun _ _ h => H.head_inj (congrArg Subtype.val h),fun ⟨_,hx⟩ => by
    obtain ⟨i,_,he⟩ := mem_image.mp hx
    exact ⟨i,Subtype.ext he⟩⟩

theorem nonzero : 0 ∉ pathHeads path f := by
  rintro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  obtain ⟨r,hr,h0,hne⟩ := H.zero
  exact hne i (H.labelled.1 (show path (i,0) ∈ A from H.even i 0) (H.base hr) (he.trans h0.symm))

theorem slots : Function.Injective (densePathSlot (pathHeads path f)) := by
  rintro ⟨x,j⟩ ⟨y,l⟩ he
  obtain ⟨i,rfl⟩ := H.start.surjective x
  obtain ⟨k,rfl⟩ := H.start.surjective y
  have hh : f (path (i,pathEvenIndex j.castSucc)) = f (path (k,pathEvenIndex l.castSucc)) := by
    rw [H.shift,H.shift]
    exact he
  have eq := path.injective (H.labelled.1 (H.even _ _) (H.even _ _) hh)
  have eq' : 2*j.val=2*l.val := congrArg (fun z : I × Fin 7 => z.2.val) eq
  exact Prod.ext (congrArg H.start (congrArg Prod.fst eq)) (Fin.ext (show j.val = l.val by omega))

theorem even_image (x : pathHeads path f × Fin 2) :
    densePathEven (pathHeads path f) x ∈ A.image f ∧
    densePathEven (pathHeads path f) x ∈ pathUnusedLabels path f := by
  obtain ⟨x,j⟩ := x
  obtain ⟨i,rfl⟩ := H.start.surjective x
  let t := j.succ.castSucc
  have he : f (path (i,pathEvenIndex t)) = densePathEven (pathHeads path f) (H.start i,j) := H.shift i t
  refine ⟨mem_image.mpr ⟨_,H.even i t,he⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro hh
  obtain ⟨w,hw,hf⟩ := mem_image.mp hh
  have eq := H.labelled.1 (H.base hw) (H.even i t) (hf.trans he.symm)
  apply (mem_compl.mp hw)
  rw [eq,densePathInterior_iff]
  simp only [pathEvenIndex,t,Fin.val_castSucc,Fin.val_succ]
  omega

theorem used_sub : denseUsedColours T (pathBase path) f ⊆ denseUsedColours T A f := by
  apply image_mono
  intro e he
  obtain ⟨h,h'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h,h'.trans H.base⟩

theorem restrict (hI : ∀ i j, 0 < j.val → j.val < 6 → T.degree (path (i,j)) = 2) :
    DensePartial T (pathBase path) f ∧
    reservedColour T (pathBase path) 2 f ∉ denseUsedColours T (pathBase path) f := by
  have hSub : denseUsedEdges T (pathBase path) ⊆ denseUsedEdges T A := by
    intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h,h'.trans H.base⟩
  have hC : reservedColour T (pathBase path) 2 f = reservedColour T A 2 f := by
    unfold reservedColour
    congr 1
    refine sum_subset H.base ?_
    intro v hv hn
    have hh : v ∈ densePathInteriorVertices path := by simpa [pathBase] using hn
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hh
    simp only [hI i j.succ.castSucc (by simp) (by simp; omega),sub_self,zero_mul]
  rw [hC]
  exact ⟨⟨H.labelled.1.mono (coe_subset.mpr H.base),H.labelled.2.mono (coe_subset.mpr hSub)⟩,
    fun h => H.reserved (H.used_sub h)⟩

end PathState

end

end Lax902677Proofs.CompactDense

end
