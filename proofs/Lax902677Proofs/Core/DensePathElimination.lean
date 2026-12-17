import Lax902677Proofs.Core.DensePathUnpaired
import Lax902677Proofs.Core.ExactPlacedBlocks
import Lax902677Proofs.Core.ExactWeightGeometry

/-! ## Dense Exceptional Repair -/

section

/-! The eight requests that place one exceptional path. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact Compact

noncomputable section

variable {n : ℕ} [NeZero n]

def exceptionalCoeff (j : Fin 8) : Fin 2 → ℤ :=
  ![![1,0],![0,1],![0,1],![-1,0],![1,1],![-1,0],![1,1],![-1,0]] j

def exceptionalOffset (γ e : ZMod n) (j : Fin 8) : ZMod n :=
  ![0,0,e,γ,-γ,γ+e,2-γ-e,γ+2 • e] j

def exceptionalPart (j : Fin 8) : Fin 3 := ![0,2,2,1,1,1,1,1] j

private theorem exceptional_forms_compatible (γ e : ZMod n)
    (hDouble : (2 : ℕ) • e ≠ 0) (hp : e ≠ 2) (hm : e ≠ -2)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (i j : Fin 8) (hne : i ≠ j) (hCoeff : exceptionalCoeff i = exceptionalCoeff j)
    (δ : ZMod n) (hδ : δ ∈ shifts (exceptionalPart i) (exceptionalPart j)) :
    exceptionalOffset γ e i-exceptionalOffset γ e j ≠ δ := by
  have he : e ≠ 0 := fun h => hDouble (by rw [h,smul_zero])
  have hz := hShift _ _ hδ
  fin_cases i <;> fin_cases j
  all_goals try exact (hne rfl).elim
  all_goals try
    have h0 := congrFun hCoeff (0 : Fin 2)
    simp [exceptionalCoeff] at h0
  all_goals try
    have h1 := congrFun hCoeff (1 : Fin 2)
    simp [exceptionalCoeff] at h1
  all_goals norm_num [exceptionalPart,blockPartShifts] at hz
  all_goals try simp only [if_neg (show (1 : Fin 3) ≠ 2 by decide), Finset.mem_singleton] at hz
  all_goals intro hEq
  case «1».«2» =>
    change 0-e=δ at hEq
    have hE : -e=δ := by linear_combination hEq
    rcases hz with h | h | h
    · exact he (by linear_combination -(hE.trans h))
    · exact hm (by linear_combination -(hE.trans h))
    · exact hp (by linear_combination -(hE.trans h))
  case «2».«1» =>
    change e-0=δ at hEq
    have hE : e=δ := by linear_combination hEq
    rcases hz with h | h | h
    · exact he (hE.trans h)
    · exact hp (hE.trans h)
    · exact hm (hE.trans h)
  case «3».«5» =>
    rw [hz] at hEq
    change γ-(γ+e)=0 at hEq
    exact he (by linear_combination -hEq)
  case «3».«7» =>
    rw [hz] at hEq
    change γ-(γ+2 • e)=0 at hEq
    exact hDouble (by linear_combination -hEq)
  case «4».«6» =>
    rw [hz] at hEq
    change -γ-(2-γ-e)=0 at hEq
    exact hp (by linear_combination hEq)
  case «5».«3» =>
    rw [hz] at hEq
    change γ+e-γ=0 at hEq
    exact he (by linear_combination hEq)
  case «5».«7» =>
    rw [hz] at hEq
    change γ+e-(γ+2 • e)=0 at hEq
    rw [two_nsmul] at hEq
    exact he (by linear_combination -hEq)
  case «6».«4» =>
    rw [hz] at hEq
    change 2-γ-e-(-γ)=0 at hEq
    exact hp (by linear_combination -hEq)
  case «7».«3» =>
    rw [hz] at hEq
    change γ+2 • e-γ=0 at hEq
    exact hDouble (by linear_combination hEq)
  case «7».«5» =>
    rw [hz] at hEq
    change γ+2 • e-(γ+e)=0 at hEq
    rw [two_nsmul] at hEq
    exact he (by linear_combination hEq)

private theorem exceptional_forms_nonempty (j : Fin 8) : (intFormSupport (exceptionalCoeff j)).Nonempty := by
  fin_cases j
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨1,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨1,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩
  · exact ⟨0,by simp [mem_intFormSupport,exceptionalCoeff]⟩

theorem place_exceptional_path_from_catalogue (available : Triple (ZMod n)) (forbidden : Finset (ZMod n))
    (γ e : ZMod n) (hDouble : (2 : ℕ) • e ≠ 0) (hp : e ≠ 2) (hm : e ≠ -2)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*forbidden.card+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ available (signedMenuPart M i)) :
    ∃ x t : ZMod n, x ∈ available 0 \ forbidden ∧
      t ∈ available 2 \ forbidden ∧ t+e ∈ available 2 \ forbidden ∧
      ∃ y : Fin 5 → ZMod n, Function.Injective y ∧ (∀ i, y i ∈ available 1 \ forbidden) ∧
        ∀ j : Fin 5, y j = exceptionalPathLabels x γ t e 2 j.succ.castSucc := by
  obtain ⟨a,hMem,hNo⟩ := repair_from_signed_catalogue available forbidden (univ : Finset (Fin 8))
    exceptionalCoeff (exceptionalOffset γ e) exceptionalPart shifts (fun j _ => exceptional_forms_nonempty j)
    (fun j _ i => by fin_cases j <;> fin_cases i <;> norm_num [exceptionalCoeff])
    (fun _ => (card_le_card (filter_subset _ _)).trans (by simp))
    (fun i _ j _ hne hc δ hd => exceptional_forms_compatible γ e hDouble hp hm shifts hShift i j hne hc δ hd)
    hSupply
  let x := a 0
  let t := a 1
  let g (j : Fin 8) := (intForm (exceptionalCoeff j) (exceptionalOffset γ e j)).eval a
  have hInjective : Function.Injective g := by
    intro i j he
    by_contra hne
    exact hNo i (mem_univ _) j (mem_univ _) hne 0 (hZero _ _) (sub_eq_zero.mpr he)
  have hValues (j : Fin 8) : g j =
      ![x,t,t+e,γ-x,t-(γ-x),γ-x+e,t+2-(γ-x)-e,γ-x+2 • e] j := by
    fin_cases j <;> simp [g,AffineForm.eval,intForm,exceptionalCoeff,exceptionalOffset,x,t,Fin.sum_univ_two] <;> abel
  let y (j : Fin 5) := g ⟨j.val+3,by have := j.isLt; omega⟩
  refine ⟨x,t,?_,?_,?_,y,?_ ,?_ ,?_⟩
  · have h := hMem 0 (mem_univ _)
    change g 0 ∈ _ ∧ g 0 ∉ _ at h
    rw [hValues] at h
    exact mem_sdiff.mpr h
  · have h := hMem 1 (mem_univ _)
    change g 1 ∈ _ ∧ g 1 ∉ _ at h
    rw [hValues] at h
    exact mem_sdiff.mpr h
  · have h := hMem 2 (mem_univ _)
    change g 2 ∈ _ ∧ g 2 ∉ _ at h
    rw [hValues] at h
    exact mem_sdiff.mpr h
  · intro j k he
    have h := congrArg Fin.val (hInjective he)
    apply Fin.ext
    change j.val+3=k.val+3 at h
    omega
  · intro i
    have h := hMem ⟨i.val+3,by have := i.isLt; omega⟩ (mem_univ _)
    fin_cases i <;> exact mem_sdiff.mpr h
  · intro j
    unfold y
    rw [hValues]
    fin_cases j <;> rfl

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Elimination -/

section

/-! Clear all exceptional colour pairs while recording the paths that were filled. -/

open Finset
open scoped BigOperators Classical

namespace Lax902677Proofs.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

structure PathCharge (n : ℕ) where
  first : ZMod n
  last : ZMod n
  phase : ZMod n
  phase_eq : 2 • phase=last-first-6
  phase_nontrivial : 2 • phase ≠ 0
  phase_ne_two : phase ≠ 2
  phase_ne_neg_two : phase ≠ -2

def PathCharge.amount (q : PathCharge n) : ZMod n := q.first+q.phase+2

def pathRepairLeft (K L Z : Finset (ZMod n)) : CyclicParts n := ![K,L,Z]

def pathRepairBan (raw current : CyclicParts n) : Finset (ZMod n) :=
  (raw 0 \ current 0) ∪ (raw 1 \ current 1) ∪ (raw 2 \ current 2)

inductive PathRepairSequence : List (PathCharge n) → CyclicParts n → CyclicParts n → Prop where
  | done (S : CyclicParts n) : PathRepairSequence [] S S
  | take (q : PathCharge n) (tail : List (PathCharge n)) (S next : CyclicParts n)
      (x t : ZMod n) (hx : x ∈ S 0) (ht : t ∈ S 2) (ht' : t+q.phase ∈ S 2)
      (hDistinct : Function.Injective (exceptionalInterior x q.first t q.phase 2))
      (hInside : ∀ j, exceptionalInterior x q.first t q.phase 2 j ∈ S 1)
      (rest : PathRepairSequence tail
        (pathRepairLeft ((S 0).erase x) (S 1 \ univ.image (exceptionalInterior x q.first t q.phase 2))
          (S 2 \ {t,t+q.phase})) next) : PathRepairSequence (q::tail) S next

private theorem ban_card_after_path (raw S : CyclicParts n) (x t : ZMod n) (q : PathCharge n) :
    (pathRepairBan raw (pathRepairLeft ((S 0).erase x)
      (S 1 \ univ.image (exceptionalInterior x q.first t q.phase 2)) (S 2 \ {t,t+q.phase}))).card ≤
    (pathRepairBan raw S).card+8 := by
  let newLabels := univ.image (exceptionalInterior x q.first t q.phase 2)
  have hL : newLabels.card ≤ 5 := card_image_le.trans_eq (by simp)
  have hZ : ({t,t+q.phase} : Finset (ZMod n)).card ≤ 2 := (card_insert_le _ _).trans_eq (by simp)
  have hSub : pathRepairBan raw (pathRepairLeft ((S 0).erase x) (S 1 \ newLabels) (S 2 \ {t,t+q.phase})) ⊆
      pathRepairBan raw S ∪ {x} ∪ newLabels ∪ {t,t+q.phase} := by
    intro y hy
    change y ∈ (raw 0 \ (S 0).erase x) ∪ (raw 1 \ (S 1 \ newLabels)) ∪ (raw 2 \ (S 2 \ {t,t+q.phase})) at hy
    simp only [pathRepairBan,mem_union,mem_sdiff,mem_erase,mem_singleton,mem_insert] at hy ⊢
    grind only
  refine (card_le_card hSub).trans ?_
  have h1 := card_union_le (pathRepairBan raw S) {x}
  have h2 := card_union_le (pathRepairBan raw S ∪ {x}) newLabels
  have h3 := card_union_le (pathRepairBan raw S ∪ {x} ∪ newLabels) {t,t+q.phase}
  rw [card_singleton] at h1
  omega

theorem eliminate_dense_path_charges (raw : CyclicParts n)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (hZero : ∀ i j, 0 ∈ shifts i j)
    (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j) (B : ℕ)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*B+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ raw (signedMenuPart M i))
    (charges : List (PathCharge n)) (start : CyclicParts n)
    (hBudget : (pathRepairBan raw start).card+8*charges.length ≤ B) :
    ∃ A : CyclicParts n, PathRepairSequence charges start A ∧
      (pathRepairBan raw A).card ≤ (pathRepairBan raw start).card+8*charges.length ∧
      pathResidualSum (A 0) (A 1) (A 2) = pathResidualSum (start 0) (start 1) (start 2)-(charges.map PathCharge.amount).sum := by
  induction charges generalizing start with
  | nil => exact ⟨start,PathRepairSequence.done start,by simp,by simp⟩
  | cons q tail ih =>
    let F := pathRepairBan raw start
    have hStart : F.card ≤ B := by simp only [F,List.length_cons] at hBudget ⊢; omega
    have hFresh (i : Fin 3) {z : ZMod n} (hz : z ∈ raw i \ F) : z ∈ start i := by
      fin_cases i <;> simp only [F,pathRepairBan,mem_sdiff,mem_union,not_or] at hz
      · by_contra h; exact hz.2.1.1 ⟨hz.1,h⟩
      · by_contra h; exact hz.2.1.2 ⟨hz.1,h⟩
      · by_contra h; exact hz.2.2 ⟨hz.1,h⟩
    obtain ⟨x,t,hx,ht,hte,y,hDistinct,hInside,hValue⟩ := place_exceptional_path_from_catalogue raw F
      q.first q.phase q.phase_nontrivial q.phase_ne_two q.phase_ne_neg_two shifts hZero hShift
      (fun M hM => by
        obtain ⟨choices,hCount,hVal⟩ := hSupply M hM
        exact ⟨choices,(Nat.add_le_add_right (Nat.mul_le_mul_left 10 hStart) _).trans_lt hCount,hVal⟩)
    have hY : Function.Injective (exceptionalInterior x q.first t q.phase 2) := by
      intro u v he
      apply hDistinct
      rw [hValue,hValue]
      exact he
    have hInner (j : Fin 5) : exceptionalInterior x q.first t q.phase 2 j ∈ start 1 := by
      rw [exceptionalInterior,← hValue]
      exact hFresh 1 (hInside j)
    let next := pathRepairLeft ((start 0).erase x) (start 1 \ univ.image (exceptionalInterior x q.first t q.phase 2))
      (start 2 \ {t,t+q.phase})
    have hStep : (pathRepairBan raw next).card ≤ F.card+8 := ban_card_after_path raw start x t q
    have hStepRoom : (pathRepairBan raw next).card+8*tail.length ≤ B := by
      simp only [List.length_cons] at hBudget
      change F.card+8*(tail.length+1) ≤ B at hBudget
      omega
    obtain ⟨A,hSeq,hBound,hResid⟩ := ih next hStepRoom
    have hPhase : q.phase ≠ 0 := fun h => q.phase_nontrivial (by rw [h,nsmul_zero])
    have hBalance : pathResidualSum (next 0) (next 1) (next 2)=
        pathResidualSum (start 0) (start 1) (start 2)-q.amount :=
      exceptional_path_residual_sum (start 0) (start 1) (start 2) x q.first t q.phase 2
        (hFresh 0 hx) (hFresh 2 ht) (hFresh 2 hte) hPhase hY hInner
    refine ⟨A,PathRepairSequence.take q tail start A x t (hFresh 0 hx) (hFresh 2 ht) (hFresh 2 hte) hY hInner hSeq,?_,?_⟩
    · simp only [List.length_cons]
      change (pathRepairBan raw A).card ≤ F.card+8*(tail.length+1)
      omega
    · rw [hResid,hBalance,List.map_cons,List.sum_cons]
      abel

end

end Lax902677Proofs.CompactDense

end
