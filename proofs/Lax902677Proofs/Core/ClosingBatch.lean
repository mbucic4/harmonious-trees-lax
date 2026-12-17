import Lax902677Proofs.Core.ArrowPatch
import Lax902677Proofs.Core.ClosingInterval
import Lax902677Proofs.Core.GraphClosingRound
import Lax902677Proofs.Core.OrdinaryCycles
import Lax902677Proofs.Core.PreparedClosing
import Lax902677Proofs.Core.RoundBounds
import Lax902677Proofs.Core.RoundPieces
import Lax902677Proofs.Core.StageRunner

/-! ## Least Extension -/

section

/-! Add one exposed child while preserving the least-label gap. -/

namespace Lax902677Proofs.Compact

structure LeastExtension (A B z upper p : ℤ) where
  child : ℤ
  least : ℤ
  arrows : List (ℤ × ℤ)
  moves : ∀ e ∈ arrows, e.2 = e.1+B ∨ e.2 = e.1-A
  moves_nonzero : ∀ e ∈ arrows, e.2-e.1 ≠ 0
  nodup : (child :: arrows.map Prod.fst).Nodup
  fresh : ∀ x ∈ child :: arrows.map Prod.fst, x < z ∨ upper < x
  lower : z-|p| ≤ least
  old_lower : least ≤ z
  new_bounds : ∀ x ∈ child :: arrows.map Prod.fst, least ≤ x ∧ x ≤ upper+|p|+A*B+1
  uses : (arrows.length : ℤ) ≤ |p|+A*B
  balance : (least :: (child+p) :: arrows.map Prod.snd).Perm (z :: child :: arrows.map Prod.fst)

theorem exists_least_extension {A B z upper p : ℤ} (hOrder : z ≤ upper)
    (hAB : 0 ≤ A*B)
    (hPath : ∀ r d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B r d)) :
    Nonempty (LeastExtension A B z upper p) := by
  classical
  by_cases hp : 0 < p
  · refine ⟨⟨z-p,z-p,[],by simp,by simp,by simp,?_,?_,by omega,?_,?_,?_⟩⟩
    · intro x hx
      have he : x = z-p := by simpa using hx
      exact Or.inl (by omega)
    · rw [abs_of_pos hp]
    · intro x hx
      have he : x = z-p := by simpa using hx
      rw [he,abs_of_pos hp]
      omega
    · simpa using add_nonneg (abs_nonneg p) hAB
    · change ([z-p,z-p+p] : List ℤ).Perm [z,z-p]
      rw [sub_add_cancel]
      exact List.Perm.swap _ _ _
  · let d := -p
    let r := upper+d+A*B+1
    have hD : 0 ≤ d := by dsimp [d]; omega
    obtain ⟨P⟩ := hPath r d hD
    have hBottom : upper < r-P.width := by
      have h := P.width_upper
      dsimp [r]
      omega
    have hr : upper < r := by dsimp [r]; omega
    have hpAbs : |p| = d := abs_of_nonpos (by omega)
    have hLast : P.vertices.dropLast ++ [r] = P.vertices :=
      List.dropLast_append_getLast? _ P.last
    have hLastNew : r ∉ P.vertices.dropLast := by
      have hN := P.nodup
      rw [← hLast,List.nodup_append] at hN
      exact fun hh => hN.2.2 r hh r (by simp) rfl
    refine ⟨⟨r,z,P.arrows,P.arrows_moves,P.arrow_nonzero,?_,?_,?_,le_rfl,?_,?_,?_⟩⟩
    · rw [P.rows]
      exact List.nodup_cons.mpr ⟨hLastNew,P.nodup.sublist (List.dropLast_sublist _)⟩
    · intro x hx
      rw [P.rows] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr hr
      · exact Or.inr (hBottom.trans_le (P.inside x (List.dropLast_sublist _ |>.subset hx)).1)
    · have := abs_nonneg p
      omega
    · intro x hx
      rw [P.rows] at hx
      have hL : upper < x ∧ x ≤ r := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hr,le_rfl⟩
        · have he := P.inside x (List.dropLast_sublist _ |>.subset hx)
          exact ⟨hBottom.trans_le he.1,he.2⟩
      exact ⟨hOrder.trans hL.1.le,hL.2.trans (by simp [r,hpAbs])⟩
    · rw [hpAbs]
      exact P.length_le.trans P.width_upper
    · have h := P.balance.symm.cons z
      simpa only [show r-d = r+p by dsimp [d]; ring] using h

theorem exists_least_extension_coprime {A B z upper p : ℤ} (hOrder : z ≤ upper)
    (hA : 0 < A) (hB : 0 < B) (hCop : IsCoprime A B) :
    Nonempty (LeastExtension A B z upper p) :=
  exists_least_extension hOrder (mul_nonneg hA.le hB.le)
    (fun _ _ h => interval_path hA hB hCop h)

theorem exists_least_extension_unit {z upper p : ℤ} (hOrder : z ≤ upper) :
    Nonempty (LeastExtension 0 1 z upper p) :=
  exists_least_extension hOrder (by simp) (fun _ _ h => unit_interval_path h)

theorem LeastExtension.apply_to_rows {A B z upper p : ℤ} (L : LeastExtension A B z upper p)
    {oldRows oldColours : List ℤ} (hN : oldRows.Nodup)
    (hOld : (z :: oldColours).Perm oldRows) (hRange : ∀ x ∈ oldRows, z ≤ x ∧ x ≤ upper) :
    (oldRows ++ L.child :: L.arrows.map Prod.fst).Nodup ∧
      (L.least :: oldColours ++ (L.child+p) :: L.arrows.map Prod.snd).Perm
        (oldRows ++ L.child :: L.arrows.map Prod.fst) := by
  constructor
  · refine List.nodup_append.mpr ⟨hN,L.nodup,?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨hLow,hHigh⟩ := hRange x hx
    exact (L.fresh x hy).elim (not_lt_of_ge hLow) (not_lt_of_ge hHigh)
  · have h := L.balance.append_left oldColours
    have hSwap : (L.least :: oldColours ++ (L.child+p) :: L.arrows.map Prod.snd).Perm
        (oldColours ++ L.least :: (L.child+p) :: L.arrows.map Prod.snd) := List.perm_middle.symm
    have hSwap' : (oldColours ++ z :: L.child :: L.arrows.map Prod.fst).Perm
        (z :: oldColours ++ L.child :: L.arrows.map Prod.fst) := List.perm_middle
    have hFinal := hOld.append_right (L.child :: L.arrows.map Prod.fst)
    exact hSwap.trans (h.trans (hSwap'.trans (by simpa only [List.cons_append] using hFinal)))

end Lax902677Proofs.Compact

end

/-! ## Hub Supply -/

section

/-! Draw the leaves for a bounded interval from the two available hub
quotas, then install the resulting arrow patch. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem exists_keys_for_two_shifts (shift : V → ℤ) (positives negatives : List V)
    (hKeys : (positives ++ negatives).Nodup) (wanted : List ℤ)
    {A B : ℤ} (hAB : B ≠ -A)
    (hPos : ∀ v ∈ positives, shift v = B) (hNeg : ∀ v ∈ negatives, shift v = -A)
    (hWanted : ∀ p ∈ wanted, p = B ∨ p = -A)
    (hPosSize : (wanted.filter (fun s => s == B)).length ≤ positives.length)
    (hNegSize : (wanted.filter (fun s => s == -A)).length ≤ negatives.length) :
    ∃ keys : List V, keys.Nodup ∧
      (∀ v ∈ keys, v ∈ positives ∨ v ∈ negatives) ∧
      (keys.map shift).Perm wanted := by
  let first := wanted.filter (fun s => s == B)
  let second := wanted.filter (fun s => s == -A)
  let keys := positives.take first.length ++ negatives.take second.length
  have hN := List.nodup_append.mp hKeys
  have hKey : keys.Nodup := List.nodup_append.mpr
    ⟨hN.1.take,hN.2.1.take,fun v hv w hw he => hN.2.2 v (List.mem_of_mem_take hv) w
      (List.mem_of_mem_take hw) he⟩
  have hP : (positives.take first.length).map shift = first := by
    apply List.ext_getElem
    · have h : first.length ≤ positives.length := hPosSize
      simp [h]
    · intro i hi hj
      have hp : i < (positives.take first.length).length := by simpa using hi
      simp only [List.getElem_map]
      have hP := hPos _ (List.mem_of_mem_take (List.getElem_mem hp))
      have hS : first[i] = B := beq_iff_eq.mp
        ((List.mem_filter.mp (List.getElem_mem hj)).2)
      exact hP.trans hS.symm
  have hN' : (negatives.take second.length).map shift = second := by
    apply List.ext_getElem
    · have h : second.length ≤ negatives.length := hNegSize
      simp [h]
    · intro i hi hj
      have hp : i < (negatives.take second.length).length := by simpa using hi
      simp only [List.getElem_map]
      have hN := hNeg _ (List.mem_of_mem_take (List.getElem_mem hp))
      have hS : second[i] = -A := beq_iff_eq.mp
        ((List.mem_filter.mp (List.getElem_mem hj)).2)
      exact hN.trans hS.symm
  have hSecond : wanted.filter (fun s => !(s == B)) = second := by
    apply List.filter_congr
    intro s hs
    rcases hWanted s hs with rfl | rfl
    · simp [hAB]
    · simp [hAB.symm]
  refine ⟨keys,hKey,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).imp List.mem_of_mem_take List.mem_of_mem_take
  · change ((positives.take first.length ++ negatives.take second.length).map shift).Perm wanted
    rw [List.map_append,hP,hN',← hSecond]
    exact List.filter_append_perm _ _

namespace PartialRows

theorem install_least_extension (P : PartialRows parent root) {A B z upper p : ℤ}
    (L : LeastExtension A B z upper p) (keys : List V) (hKeys : keys.Nodup)
    (hFresh : ∀ v ∈ keys, v ∉ P.used) (hParents : ∀ v ∈ keys, parent v ∈ P.used)
    (hShift : (keys.map (P.value ∘ parent)).Perm
      (p :: L.arrows.map (fun e => e.2-e.1)))
    (hOld : P.Balanced z) (hBounds : ∀ x ∈ P.rows.map Prod.snd, z ≤ x ∧ x ≤ upper) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst).Perm keys ∧
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced L.least ∧
      ∀ x ∈ Q.apply.rows.map Prod.snd, L.least ≤ x ∧ x ≤ upper+|p|+A*B+1 := by
  let arrows := (L.child,L.child+p) :: L.arrows
  have hShift' : (keys.map (P.value ∘ parent)).Perm (arrows.map (fun e => e.2-e.1)) := by
    simpa [arrows] using hShift
  have hVal : (arrows.map Prod.fst).Nodup := L.nodup
  have hF : ∀ x ∈ arrows.map Prod.fst, x ∉ P.rows.map Prod.snd := by
    intro x hx hOld
    have h := hBounds x hOld
    exact (L.fresh x hx).elim (not_lt_of_ge h.1) (not_lt_of_ge h.2)
  obtain ⟨Q,hK,hVals,hRestore,hTemp,hCols⟩ :=
    P.exists_arrow_patch keys hKeys hFresh hParents arrows hShift' hVal hF
  have hArrow : (L.least :: arrows.map Prod.snd).Perm (z :: arrows.map Prod.fst) := L.balance
  refine ⟨Q,hK,hRestore,hTemp,P.balance_arrow_patch hRestore _ hVals hCols hOld hArrow,?_⟩
  intro x hx
  rw [Q.values_append,hVals] at hx
  rcases List.mem_append.mp hx with h|h
  · have hOld := hBounds x h
    have hLB := L.old_lower
    have hUse := L.uses
    have hNat : (0:ℤ) ≤ L.arrows.length := by positivity
    exact ⟨hLB.trans hOld.1,by omega⟩
  · exact L.new_bounds x h

end PartialRows

end Lax902677Proofs.Compact

end

/-! ## Saved Extension -/

section

/-! Add one remaining descendant of the saved place, keeping a least
missing label and drawing only the necessary hub leaves. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem install_saved_descendant (P : PartialRows parent root) {v : V}
    (hv : v ∉ P.used) (hParent : parent v ∈ P.used)
    (positives negatives : List V) (hKeys : (v :: (positives ++ negatives)).Nodup)
    (hFresh : ∀ u ∈ positives ++ negatives, u ∉ P.used)
    (hParents : ∀ u ∈ positives ++ negatives, parent u ∈ P.used)
    {A B z upper : ℤ} (hAB : 0 ≤ A*B) (hDistinct : B ≠ -A)
    (hPath : ∀ r d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B r d))
    (hPos : ∀ u ∈ positives, P.value (parent u) = B)
    (hNeg : ∀ u ∈ negatives, P.value (parent u) = -A)
    (hPosSize : (|P.value (parent v)|+A*B).toNat ≤ positives.length)
    (hNegSize : A = 0 ∨ (|P.value (parent v)|+A*B).toNat ≤ negatives.length)
    (hSpan : z ≤ upper) (hP : P.Balanced z)
    (hBounds : ∀ a ∈ P.rows.map Prod.snd, z ≤ a ∧ a ≤ upper) :
    ∃ (leaves : List V) (Q : P.Patch) (least : ℤ),
      leaves.length ≤ (|P.value (parent v)|+A*B).toNat ∧
      (∀ u ∈ leaves, u ∈ positives ++ negatives) ∧
      (Q.newRows.map Prod.fst).Perm (v :: leaves) ∧
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced least ∧
      z-|P.value (parent v)| ≤ least ∧ least ≤ z ∧
      ∀ a ∈ Q.apply.rows.map Prod.snd, least ≤ a ∧ a ≤ upper+|P.value (parent v)|+A*B+1 := by
  let p := P.value (parent v)
  obtain ⟨L⟩ := exists_least_extension (p := p) hSpan hAB hPath
  let wanted := L.arrows.map (fun e => e.2-e.1)
  have hLen : wanted.length ≤ (|p|+A*B).toNat := by
    have hNonneg : 0 ≤ |p|+A*B := add_nonneg (abs_nonneg _) hAB
    have he : ((|p|+A*B).toNat:ℤ) = |p|+A*B := Int.toNat_of_nonneg hNonneg
    have h := L.uses
    rw [← he] at h
    simpa only [wanted,List.length_map,Int.ofNat_le] using h
  have hWanted (s : ℤ) (hs : s ∈ wanted) : s = B ∨ s = -A := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    rcases L.moves e he with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hNegDemand : (wanted.filter (fun s => s == -A)).length ≤ negatives.length := by
    rcases hNegSize with rfl|hneg
    · have he : wanted.filter (fun s => s == -0) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro s hs
        obtain ⟨hs',hVal⟩ := List.mem_filter.mp hs
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs'
        exact L.moves_nonzero _ he (by simpa using beq_iff_eq.mp hVal)
      rw [he]
      exact Nat.zero_le _
    · exact List.filter_sublist.length_le.trans (hLen.trans hneg)
  obtain ⟨leaves,hLeafN,hBelongs,hExact⟩ := exists_keys_for_two_shifts (P.value ∘ parent)
    positives negatives (List.nodup_cons.mp hKeys).2 wanted hDistinct hPos hNeg hWanted
    (List.filter_sublist.length_le.trans (hLen.trans hPosSize))
    hNegDemand
  have hIn (u : V) (hu : u ∈ leaves) : u ∈ positives ++ negatives := List.mem_append.mpr (hBelongs u hu)
  have hK : (v :: leaves).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hKeys).1 (hIn v h),hLeafN⟩
  have hN : ∀ u ∈ v :: leaves, u ∉ P.used := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hv
    · exact hFresh u (hIn u hu)
  have hParents' : ∀ u ∈ v :: leaves, parent u ∈ P.used := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hParent
    · exact hParents u (hIn u hu)
  obtain ⟨Q,hKy,hRestore,hTemp,hBal,hRange⟩ :=
    P.install_least_extension L (v :: leaves) hK hN hParents' (hExact.cons p) hP hBounds
  have hLeafLen : leaves.length = wanted.length := by
    simpa only [List.length_map] using hExact.length_eq
  exact ⟨leaves,Q,L.least,hLeafLen ▸ hLen,hIn,hKy,hRestore,hTemp,hBal,L.lower,L.old_lower,hRange⟩

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Saved Tail -/

section

/-! Complete the bounded forest left at the saved place without losing
the missing minimum. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def ParentsReady (parent : V → V) (assigned : List V) : List V → Prop
  | [] => True
  | v :: rest => parent v ∈ assigned ∧ ParentsReady parent (v :: assigned) rest

theorem ParentsReady.mono {assigned later order : List V}
    (h : ParentsReady parent assigned order) (hSup : ∀ v ∈ assigned, v ∈ later) :
    ParentsReady parent later order := by
  induction order generalizing assigned later with
  | nil => trivial
  | cons v rest ih =>
    exact ⟨hSup _ h.1,ih h.2 (fun u hu =>
      (List.mem_cons.mp hu).elim (fun he => List.mem_cons.mpr (Or.inl he))
        (fun hm => List.mem_cons_of_mem _ (hSup _ hm)))⟩

def savedTailCap (a : ℤ) (K : ℤ) : ℕ → ℤ
  | 0 => K
  | n+1 => savedTailCap a (2*K+a+1) n

def savedTailQuota (a : ℤ) (K : ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (K+a).toNat+savedTailQuota a (2*K+a+1) n

theorem exists_saved_tail (P : PartialRows parent root) (order : List V)
    (hOrder : order.Nodup) (hFresh : ∀ v ∈ order, v ∉ P.used)
    (hParents : ParentsReady parent P.used order)
    (positive negative : Finset V) (hDis : Disjoint positive negative)
    (hOrdLeaf : ∀ v ∈ order, v ∉ positive ∧ v ∉ negative)
    (hLeaves : ∀ v ∈ positive ∪ negative, v ∉ P.used ∧ parent v ∈ P.used)
    {A B : ℤ} (hAB : 0 ≤ A*B) (hDistinct : B ≠ -A)
    (hPath : ∀ r d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B r d))
    (hPos : ∀ v ∈ positive, P.value (parent v) = B)
    (hNeg : ∀ v ∈ negative, P.value (parent v) = -A)
    {least upper K : ℤ} (hK : 0 ≤ K) (hLeast : -K ≤ least)
    (hUpper : upper ≤ K) (hRange : least ≤ upper)
    (hP : P.Balanced least) (hBounds : ∀ x ∈ P.rows.map Prod.snd, least ≤ x ∧ x ≤ upper)
    (hPosQuota : savedTailQuota (A*B) K order.length ≤ positive.card)
    (hNegQuota : A = 0 ∨ savedTailQuota (A*B) K order.length ≤ negative.card) :
    ∃ (R : PartialRows parent root) (z : ℤ),
      R.Balanced z ∧ R.temporary = P.temporary ∧ RoundPiece.Keeps P R ∧
      (∀ v ∈ order, v ∈ R.used) ∧
      (∀ v ∈ R.used, v ∈ P.used ∨ v ∈ order ∨ v ∈ positive ∪ negative) ∧
      (∀ x ∈ R.rows.map Prod.snd, z ≤ x ∧ x ≤ savedTailCap (A*B) K order.length) ∧
      -savedTailCap (A*B) K order.length ≤ z := by
  classical
  induction order generalizing P positive negative least upper K with
  | nil =>
    exact ⟨P,least,hP,rfl,RoundPiece.Keeps.refl _,by simp,fun _ h => Or.inl h,
      fun _ h => ⟨(hBounds _ h).1,(hBounds _ h).2.trans hUpper⟩,hLeast⟩
  | cons v rest ih =>
    let p := P.value (parent v)
    let M := 2*K+A*B+1
    let need := (K+A*B).toNat
    let leftover := savedTailQuota (A*B) M rest.length
    have hPoolN : (v :: (positive.toList ++ negative.toList)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨positive.nodup_toList,negative.nodup_toList,?_⟩⟩
      · intro h
        exact (List.mem_append.mp h).elim
          (fun ha => (hOrdLeaf v List.mem_cons_self).1 (Finset.mem_toList.mp ha))
          (fun ha => (hOrdLeaf v List.mem_cons_self).2 (Finset.mem_toList.mp ha))
      · intro a ha b hb he
        subst b
        exact Finset.disjoint_left.mp hDis (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    have hAbs : |p| ≤ K := by
      obtain ⟨hL,hU⟩ := hBounds _ (P.value_mem_rows hParents.1)
      exact abs_le.mpr ⟨hLeast.trans hL,hU.trans hUpper⟩
    have hNeed : (|p|+A*B).toNat ≤ need := Int.toNat_le_toNat (add_le_add hAbs le_rfl)
    have hPool (a : V) (ha : a ∈ positive.toList ++ negative.toList) :
        a ∈ positive ∪ negative := by
      exact (List.mem_append.mp ha).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_toList.mp h))
        (fun h => Finset.mem_union_right _ (Finset.mem_toList.mp h))
    have hSize : need+leftover ≤ positive.card := hPosQuota
    have hSizeNeg : A = 0 ∨ need+leftover ≤ negative.card := hNegQuota
    obtain ⟨leaves,Q,z,hLen,hTaken,hKeys,hRestore,hTemp,hB,hLow,hLe,hValueBounds⟩ :=
      P.install_saved_descendant (hFresh v List.mem_cons_self) hParents.1 positive.toList negative.toList hPoolN
        (fun a ha => (hLeaves _ (hPool _ ha)).1) (fun a ha => (hLeaves _ (hPool _ ha)).2)
        hAB hDistinct hPath (fun a ha => hPos _ (Finset.mem_toList.mp ha))
        (fun a ha => hNeg _ (Finset.mem_toList.mp ha))
        (by simpa using hNeed.trans (show need ≤ positive.card by omega))
        (hSizeNeg.imp id (fun h => by simpa using hNeed.trans (show need ≤ negative.card by omega)))
        hRange hP hBounds
    let taken := leaves.toFinset
    let pos := positive \ taken
    let neg := negative \ taken
    have hCount : taken.card ≤ need := ((List.toFinset_card_le _).trans hLen).trans hNeed
    have hRemain (s : Finset V) (hs : need+leftover ≤ s.card) : leftover ≤ (s \ taken).card := by
      have hInter := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := taken))
      have hSum := Finset.card_sdiff_add_card_inter s taken
      omega
    have hIds (u : V) : u ∈ Q.apply.used ↔ u ∈ P.used ∨ u ∈ v :: leaves := by
      rw [Q.used_append,List.mem_append]
      exact or_congr_right (hKeys.mem_iff (a := u))
    have hKeeps : RoundPiece.Keeps P Q.apply := (RoundPiece.Keeps.refl P).extend Q
    change least-|p| ≤ z at hLow
    have hPabs := abs_nonneg p
    have hZ : -M ≤ z := by dsimp [M]; omega
    let upper' := upper+|p|+A*B+1
    have hUpper' : upper' ≤ M := by dsimp [upper',M]; omega
    have hRange' : z ≤ upper' := by dsimp [upper']; omega
    have hM : 0 ≤ M := by dsimp [M]; omega
    have hNewTm : Q.apply.temporary = P.temporary := by
      change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
      rw [hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
    have hPosSub : pos ⊆ positive := Finset.sdiff_subset
    have hNegSub : neg ⊆ negative := Finset.sdiff_subset
    have hFresh' (u : V) (hu : u ∈ rest) : u ∉ Q.apply.used := by
      rw [hIds]
      refine not_or_intro (hFresh _ (List.mem_cons_of_mem _ hu)) ?_
      rintro hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (List.nodup_cons.mp hOrder).1 hu
      · rcases Finset.mem_union.mp (hPool u (hTaken u hz)) with h|h
        · exact (hOrdLeaf u (List.mem_cons_of_mem _ hu)).1 h
        · exact (hOrdLeaf u (List.mem_cons_of_mem _ hu)).2 h
    have hParents' : ParentsReady parent Q.apply.used rest :=
      hParents.2.mono (fun u hu => (hIds u).mpr ((List.mem_cons.mp hu).elim
        (fun he => Or.inr (List.mem_cons.mpr (Or.inl he))) Or.inl))
    have hLeaves' (u : V) (hu : u ∈ pos ∪ neg) : u ∉ Q.apply.used ∧ parent u ∈ Q.apply.used := by
      have hu' := Finset.mem_union.mp hu
      have hOld := hLeaves u (hu'.imp (fun h => hPosSub h) (fun h => hNegSub h) |> Finset.mem_union.mpr)
      refine ⟨?_,(hKeeps _ hOld.2).1⟩
      rw [hIds]
      refine not_or_intro hOld.1 ?_
      rintro he
      rcases List.mem_cons.mp he with rfl|he
      · exact hu'.elim (fun h => (hOrdLeaf u List.mem_cons_self).1 (hPosSub h))
          (fun h => (hOrdLeaf u List.mem_cons_self).2 (hNegSub h))
      · have hNt := hu'.elim (fun h => (Finset.mem_sdiff.mp h).2) (fun h => (Finset.mem_sdiff.mp h).2)
        exact hNt (List.mem_toFinset.mpr he)
    obtain ⟨R,gap,hBal,hRT,hRK,hCovered,hDomain,hFinal,hMin⟩ :=
      ih Q.apply (List.nodup_cons.mp hOrder).2 hFresh' hParents' pos neg
        (Disjoint.mono hPosSub hNegSub hDis)
        (fun u hu => ⟨fun hh => (hOrdLeaf u (List.mem_cons_of_mem _ hu)).1 (hPosSub hh),
          fun hh => (hOrdLeaf u (List.mem_cons_of_mem _ hu)).2 (hNegSub hh)⟩) hLeaves'
        (fun u hu => (hKeeps _ (hLeaves _ (Finset.mem_union_left _ (hPosSub hu))).2).2.trans (hPos _ (hPosSub hu)))
        (fun u hu => (hKeeps _ (hLeaves _ (Finset.mem_union_right _ (hNegSub hu))).2).2.trans (hNeg _ (hNegSub hu)))
        hM hZ hUpper' hRange' hB hValueBounds (hRemain positive hSize) (hSizeNeg.imp id (hRemain negative))
    refine ⟨R,gap,hBal,hRT.trans hNewTm,RoundPiece.Keeps.trans hKeeps hRK,?_,?_,hFinal,hMin⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact (hRK _ ((hIds _).mpr (Or.inr List.mem_cons_self))).1
      · exact hCovered u hu
    · intro u hu
      rcases hDomain u hu with hu|hu|hu
      · rcases (hIds u).mp hu with hu|hu
        · exact Or.inl hu
        · rcases List.mem_cons.mp hu with rfl|hu
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inr (Or.inr (hPool u (hTaken u hu)))
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hu))
      · exact Or.inr (Or.inr (Finset.mem_union.mpr
          ((Finset.mem_union.mp hu).imp (fun h => hPosSub h) (fun h => hNegSub h))))

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Round Arrows -/

section

/-! A prescribed arrow chain on exposed graph vertices is a closing
round piece. -/

namespace Lax902677Proofs.Compact.RoundPiece

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def fromArrows (keys : List V) (arrows : List (ℤ × ℤ)) (input output : List ℤ) :
    RoundPiece V :=
  ⟨keys.toFinset,∅,(arrows.map Prod.fst).toFinset,input,output⟩

theorem fromArrows_installable (base : PartialRows parent root)
    (keys : List V) (arrows : List (ℤ × ℤ)) (input output : List ℤ)
    (hKeys : keys.Nodup) (hParent : ∀ v ∈ keys, parent v ∈ base.used)
    (hShift : (keys.map (base.value ∘ parent)).Perm (arrows.map (fun e => e.2-e.1)))
    (hRows : (arrows.map Prod.fst).Nodup)
    (hTransfer : (input ++ arrows.map Prod.snd).Perm (arrows.map Prod.fst ++ output))
    (ambient : Finset V) (reserved : Finset ℤ) (accept : ℤ → Prop)
    (hAccept : ∀ a ∈ arrows.map Prod.fst, accept a) :
    (fromArrows keys arrows input output).Installable base ambient reserved accept := by
  intro P hKeep _ hReady
  have hKept : keys.map (P.value ∘ parent) = keys.map (base.value ∘ parent) := by
    apply List.map_congr_left
    intro v hv
    exact (hKeep _ (hParent v hv)).2
  obtain ⟨Q,hKey,hVal,hRes,hTemp,hCols⟩ := P.exists_arrow_patch keys hKeys
    (fun v hv => hReady.1 v (List.mem_toFinset.mpr hv))
    (fun v hv => (hKeep _ (hParent v hv)).1) arrows (hKept.symm ▸ hShift)
    hRows (fun y hy => hReady.2.2 y (List.mem_toFinset.mpr hy))
  refine ⟨Q,⟨?_,hRes,hTemp,Q.arrow_transfer arrows hRes hVal hCols hTransfer,?_,?_⟩⟩
  · ext v
    simpa only [fromArrows,List.mem_toFinset] using hKey.mem_iff (a := v)
  · intro y hy
    exact Or.inl (List.mem_toFinset.mpr (hVal ▸ hy))
  · exact fun y hy => hAccept y (hVal ▸ hy)

end Lax902677Proofs.Compact.RoundPiece

end

/-! ## Install Round -/

section

/-! Place the exposed vertices, three actual graph pieces, and any hub
interval in one balanced finite round. -/

namespace Lax902677Proofs.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base P : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)
  {path : List ℤ} {S : Finset ℤ} {A B : ℤ}

def roundPlan (Q : IntegralClosing (fun i => (pieces i).group) path
      (fun i => (pieces i).negative) S A B)
    (cycles : List (ℤ × ℤ)) (exposed hubs : List V) : List (RoundPiece V) :=
  [RoundPiece.fromArrows exposed (shiftEdges (Q.coordinates 0) path ++ cycles)
      [Q.coordinates 0] [Q.input 0],
   (pieces 0).roundPiece (Q.input 0) (Q.parameters 0),
   RoundPiece.fromArrows hubs Q.interval.arrows [Q.coordinates 1-Q.deficit] [Q.coordinates 1],
   (pieces 1).roundPiece (Q.input 1) (Q.parameters 1),
   (pieces 2).roundPiece (Q.input 2) (Q.parameters 2)]

theorem install_round
    (Q : IntegralClosing (fun i => (pieces i).group) path
      (fun i => (pieces i).negative) S A B)
    (cycles : List (ℤ × ℤ)) (exposed hubs : List V)
    (hSafe : ∀ z ∈ P.rows.map Prod.snd, z ∈ S)
    (hCycleN : (cycles.map Prod.fst).Nodup)
    (hCycleNeutral : (cycles.map Prod.snd).Perm (cycles.map Prod.fst))
    (hCycleIn : ∀ z ∈ cycles.map Prod.fst, z ∈ S)
    (hCycleFresh : ∀ z ∈ cycles.map Prod.fst, z ∉ P.rows.map Prod.snd)
    (hPath : (labels Int.add 0 path).Nodup)
    (hExposedN : exposed.Nodup) (hHubsN : hubs.Nodup)
    (hExposeParents : ∀ v ∈ exposed, parent v ∈ P.used)
    (hHubParents : ∀ v ∈ hubs, parent v ∈ P.used)
    (hShift : (exposed.map (P.value ∘ parent)).Perm (path ++ stepShifts cycles))
    (hHubShift : (hubs.map (P.value ∘ parent)).Perm (stepShifts Q.interval.arrows))
    (hGraphI : (Q.roundPlan pieces cycles exposed hubs).Pairwise
      (fun m n => Disjoint m.keys n.keys ∧ Disjoint m.restore n.restore))
    (hGraphReady : ∀ m ∈ Q.roundPlan pieces cycles exposed hubs,
      (∀ v ∈ m.keys, v ∉ P.used) ∧ m.restore ⊆ P.temporary)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ m ∈ Q.roundPlan pieces cycles exposed hubs, m.keys ⊆ ambient)
    (K C missing : ℤ)
    (hStart : RoundPiece.Keeps base P) (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ K)
    (hSites : ∀ a ∈ Q.reserved, |a| ≤ C)
    (hCycSites : ∀ a ∈ cycles.map Prod.fst, |a| ≤ C)
    (hAux : ∀ i, auxiliaryClosingBound ambient.card
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset).card K (Q.input i) (Q.parameters i) ≤ C)
    (hBalanced : P.Balanced missing) :
    ∃ patch : P.Patch,
      (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).Realization P
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset) (fun a => |a| ≤ C) patch ∧
      patch.apply.Balanced missing := by
  let safe := Q.reserved ∪ (cycles.map Prod.fst).toFinset
  let fore (i : Fin 3) := (pieces i).roundPiece (Q.input i) (Q.parameters i)
  let arrows := shiftEdges (Q.coordinates 0) path ++ cycles
  let e := RoundPiece.fromArrows exposed arrows [Q.coordinates 0] [Q.input 0]
  let i := RoundPiece.fromArrows hubs Q.interval.arrows [Q.coordinates 1-Q.deficit] [Q.coordinates 1]
  let plan := Q.roundPlan pieces cycles exposed hubs
  have hPlan : plan = [e,fore 0,i,fore 1,fore 2] := rfl
  have hAR : arrows.map Prod.fst = Q.pathRows ++ cycles.map Prod.fst := by
    rw [List.map_append,shiftEdges_sources]
    rfl
  have hFront : (arrows.map Prod.fst).Nodup := by
    rw [hAR]
    exact List.nodup_append.mpr ⟨Q.pathRows_nodup hPath,hCycleN,fun a ha b hb he =>
      (Q.pathRows_fresh ha) (hCycleIn _ (he.symm ▸ hb))⟩
  have hShift' : (exposed.map (P.value ∘ parent)).Perm (stepShifts arrows) := by
    change (exposed.map (P.value ∘ parent)).Perm
      ((shiftEdges (Q.coordinates 0) path ++ cycles).map (fun e => e.2-e.1))
    rw [List.map_append,← stepShifts,stepShifts_shiftEdges,← stepShifts]
    exact hShift
  have hOrdTransfer : ([Q.coordinates 0] ++ arrows.map Prod.snd).Perm
      (arrows.map Prod.fst ++ [Q.input 0]) := by
    rw [List.map_append,shiftEdges_targets,hAR]
    have hEnd : output Int.add (Q.coordinates 0) path = Q.input 0 := by
      simpa only [add_zero,input,inputOffset,Matrix.cons_val_zero] using
        output_translate (Q.coordinates 0) 0 path
    have h := chain_balance Int.add (Q.coordinates 0) path
    rw [hEnd] at h
    apply List.perm_iff_count.mpr
    intro z
    have hh := congrArg (List.count z) h
    have hc := List.perm_iff_count.mp hCycleNeutral z
    simp only [List.count_append,List.count_cons,List.count_nil,pathRows] at hh ⊢
    omega
  have hForeI {j k : Fin 3} (hn : j ≠ k) : Disjoint (fore j).sites (fore k).sites := by
    apply Finset.disjoint_left.mpr
    intro z hj hk
    exact Q.groupRows_disjoint hn (List.mem_toFinset.mp hj) (List.mem_toFinset.mp hk)
  have hEI : Disjoint e.sites i.sites := by
    apply Finset.disjoint_left.mpr
    intro z he hi
    have he' : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp he
    have hi' : z ∈ Q.interval.arrows.map Prod.fst := List.mem_toFinset.mp hi
    rw [hAR,List.mem_append] at he'
    exact he'.elim (fun hp => Q.pathRows_ne_intervalRows hp hi')
      (fun hc => Q.intervalRows_fresh hi' (hCycleIn _ hc))
  have hEFore (j : Fin 3) : Disjoint e.sites (fore j).sites := by
    apply Finset.disjoint_left.mpr
    intro z he hj
    have he' : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp he
    have hj' : z ∈ Q.groupRows j := List.mem_toFinset.mp hj
    rw [hAR,List.mem_append] at he'
    exact he'.elim (fun hp => Q.pathRows_ne_groupRows hp hj')
      (fun hc => Q.groupRows_fresh hj' (hCycleIn _ hc))
  have hIFore (j : Fin 3) : Disjoint i.sites (fore j).sites := by
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact Q.intervalRows_ne_groupRows (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have hDisjoint : plan.Pairwise (fun m n => Disjoint m.sites n.sites) := by
    rw [hPlan]
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq,List.Pairwise.nil,and_true]
    exact ⟨⟨hEFore 0,hEI,hEFore 1,hEFore 2⟩,
      ⟨⟨(hIFore 0).symm,hForeI (by decide : (0:Fin 3) ≠ 1),hForeI (by decide : (0:Fin 3) ≠ 2)⟩,
        ⟨⟨hIFore 1,hIFore 2⟩,hForeI (by decide : (1:Fin 3) ≠ 2),fun _ h => h.elim⟩⟩⟩
  have hIndependent : plan.Pairwise RoundPiece.Independent :=
    (hGraphI.and hDisjoint).imp (fun h => ⟨h.1.1,h.1.2,h.2⟩)
  have hPathRes (z : ℤ) (hz : z ∈ Q.pathRows) : z ∈ Q.reserved := by
    obtain ⟨k,rfl⟩ := Q.pathRows_site hz
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (Q.axisIndex 0 k))
  have hIntervalRes (z : ℤ) (hz : z ∈ Q.interval.arrows.map Prod.fst) : z ∈ Q.reserved := by
    obtain ⟨k,rfl⟩ := Q.intervalRows_site hz
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (Q.axisIndex 1 k))
  have hAllProtected : ∀ m ∈ plan, m.sites ⊆ safe := by
    rw [hPlan]
    intro m hm z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · have ha : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp hz
      rw [hAR,List.mem_append] at ha
      exact ha.elim (fun h => Finset.mem_union_left _ (hPathRes z h))
        (fun h => Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    · exact Finset.mem_union_left _ (Q.groupRows_protected (List.mem_toFinset.mp hz))
    · exact Finset.mem_union_left _ (hIntervalRes _ (List.mem_toFinset.mp hz))
    · exact Finset.mem_union_left _ (Q.groupRows_protected (List.mem_toFinset.mp hz))
    · exact Finset.mem_union_left _ (Q.groupRows_protected (List.mem_toFinset.mp hz))
  have hSiteReady : ∀ m ∈ plan, ∀ z ∈ m.sites, z ∉ P.rows.map Prod.snd := by
    rw [hPlan]
    intro m hm z hz ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · have ha : z ∈ arrows.map Prod.fst := List.mem_toFinset.mp hz
      rw [hAR,List.mem_append] at ha
      exact ha.elim (fun h => Q.pathRows_fresh h (hSafe _ ho)) (fun h => hCycleFresh _ h ho)
    · exact Q.groupRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
    · exact Q.intervalRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
    · exact Q.groupRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
    · exact Q.groupRows_fresh (List.mem_toFinset.mp hz) (hSafe _ ho)
  let accept := fun z : ℤ => |z| ≤ C
  have hInstallFore (j : Fin 3) : (fore j).Installable P ambient safe accept :=
    (pieces j).roundPiece_installable _ _ K C ambient safe P hStart hBase (Q.groupRows_nodup j)
      (fun a ha => hSites _ (Q.groupRows_protected ha)) (hAux j)
  have hInstalled : ∀ m ∈ plan, m.Installable P ambient safe accept := by
    rw [hPlan]
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · exact RoundPiece.fromArrows_installable P exposed arrows [Q.coordinates 0] [Q.input 0]
        hExposedN hExposeParents
        hShift' hFront hOrdTransfer ambient safe accept (fun a ha => by
          rw [hAR,List.mem_append] at ha
          exact ha.elim (fun h => hSites _ (hPathRes _ h)) (hCycSites _))
    · exact hInstallFore 0
    · exact RoundPiece.fromArrows_installable P hubs Q.interval.arrows
        [Q.coordinates 1-Q.deficit] [Q.coordinates 1] hHubsN hHubParents
        hHubShift Q.interval.rows_nodup
        (Q.interval.balance.symm.trans (List.perm_append_singleton _ _).symm) ambient safe accept
        (fun a ha => hSites _ (hIntervalRes _ ha))
    · exact hInstallFore 1
    · exact hInstallFore 2
  have hCycle : (RoundPiece.glue plan).output.Perm (RoundPiece.glue plan).input := by
    rw [hPlan]
    have h₀ : evalRaw (Q.input 0) (Q.parameters 0) (pieces 0).group.terminal =
        Q.coordinates 1-Q.deficit := by
      simpa [input,outputOffset,sub_eq_add_neg] using Q.terminal 0
    have h₁ : evalRaw (Q.input 1) (Q.parameters 1) (pieces 1).group.terminal =
        Q.coordinates 2 := by
      simpa [input,outputOffset,show (1:Fin 3)+1 = 2 by decide] using Q.terminal 1
    have h₂ : evalRaw (Q.input 2) (Q.parameters 2) (pieces 2).group.terminal =
        Q.coordinates 0 := by
      simpa [input,outputOffset,show (2:Fin 3)+1 = 0 by decide] using Q.terminal 2
    have he₁ : Q.input 1 = Q.coordinates 1 := by simp [input,inputOffset]
    have he₂ : Q.input 2 = Q.coordinates 2 := by simp [input,inputOffset]
    change [Q.input 0,evalRaw (Q.input 0) (Q.parameters 0) (pieces 0).group.terminal,
      Q.coordinates 1,evalRaw (Q.input 1) (Q.parameters 1) (pieces 1).group.terminal,
      evalRaw (Q.input 2) (Q.parameters 2) (pieces 2).group.terminal].Perm
      [Q.coordinates 0,Q.input 0,Q.coordinates 1-Q.deficit,Q.input 1,Q.input 2]
    rw [h₀,h₁,h₂,he₁,he₂]
    exact List.perm_append_singleton (Q.coordinates 0)
      [Q.input 0,Q.coordinates 1-Q.deficit,Q.coordinates 1,Q.coordinates 2]
  exact RoundPiece.exists_balanced_round plan hIndependent P ambient hAmbient hDomain
    safe accept missing hAllProtected
    (fun j hj => ⟨(hGraphReady j hj).1,(hGraphReady j hj).2,hSiteReady j hj⟩)
    hInstalled hCycle hBalanced

end Lax902677Proofs.Compact.IntegralClosing

end

/-! ## Install Hub Round -/

section

/-! Realize the interval of a closing round using fresh leaves at the
two distinguished hubs. -/

namespace Lax902677Proofs.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base P : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)
  {path : List ℤ} {S : Finset ℤ} {A B : ℤ}

theorem install_round_with_supply
    (Q : IntegralClosing (fun i => (pieces i).group) path
      (fun i => (pieces i).negative) S A B)
    (cycles : List (ℤ × ℤ)) (exposed positives negatives : List V)
    (hSafe : ∀ z ∈ P.rows.map Prod.snd, z ∈ S)
    (hCycleN : (cycles.map Prod.fst).Nodup)
    (hCycleNeutral : (cycles.map Prod.snd).Perm (cycles.map Prod.fst))
    (hCycleIn : ∀ z ∈ cycles.map Prod.fst, z ∈ S)
    (hCycleFresh : ∀ z ∈ cycles.map Prod.fst, z ∉ P.rows.map Prod.snd)
    (hPath : (labels Int.add 0 path).Nodup)
    (hExposedN : exposed.Nodup) (hHubsN : (positives ++ negatives).Nodup)
    (hExposeParents : ∀ v ∈ exposed, parent v ∈ P.used)
    (hHubParents : ∀ v ∈ positives ++ negatives, parent v ∈ P.used)
    (hShift : (exposed.map (P.value ∘ parent)).Perm (path ++ stepShifts cycles))
    (hAB : B ≠ -A)
    (hPos : ∀ v ∈ positives, P.value (parent v) = B)
    (hNeg : ∀ v ∈ negatives, P.value (parent v) = -A)
    (hEnoughPos : Q.interval.arrows.length ≤ positives.length)
    (hEnoughNeg : A = 0 ∨ Q.interval.arrows.length ≤ negatives.length)
    (hGraphI : ∀ hubs : List V, (∀ v ∈ hubs, v ∈ positives ++ negatives) →
      (Q.roundPlan pieces cycles exposed hubs).Pairwise
        (fun m n => Disjoint m.keys n.keys ∧ Disjoint m.restore n.restore))
    (hGraphReady : ∀ hubs : List V, (∀ v ∈ hubs, v ∈ positives ++ negatives) →
      ∀ m ∈ Q.roundPlan pieces cycles exposed hubs,
        (∀ v ∈ m.keys, v ∉ P.used) ∧ m.restore ⊆ P.temporary)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ hubs : List V, (∀ v ∈ hubs, v ∈ positives ++ negatives) →
      ∀ m ∈ Q.roundPlan pieces cycles exposed hubs, m.keys ⊆ ambient)
    (K C missing : ℤ)
    (hStart : RoundPiece.Keeps base P) (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ K)
    (hSites : ∀ a ∈ Q.reserved, |a| ≤ C)
    (hCycSites : ∀ a ∈ cycles.map Prod.fst, |a| ≤ C)
    (hAux : ∀ i, auxiliaryClosingBound ambient.card
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset).card K (Q.input i) (Q.parameters i) ≤ C)
    (hBalanced : P.Balanced missing) :
    ∃ (hubs : List V) (patch : P.Patch),
      (∀ v ∈ hubs, v ∈ positives ++ negatives) ∧ hubs.length ≤ Q.capacity ∧
      (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).Realization P
        (Q.reserved ∪ (cycles.map Prod.fst).toFinset) (fun a => |a| ≤ C) patch ∧
      patch.apply.Balanced missing := by
  let wanted := stepShifts Q.interval.arrows
  have hLen : wanted.length ≤ Q.capacity := by
    have hl := Q.interval.length_le.trans Q.interval_width
    simpa only [wanted,stepShifts,List.length_map,Int.ofNat_le] using hl
  have hWanted (s : ℤ) (hs : s ∈ wanted) : s = B ∨ s = -A := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    rcases Q.interval.arrows_moves e he with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hNegDemand : (wanted.filter (fun s => s == -A)).length ≤ negatives.length := by
    rcases hEnoughNeg with rfl|hneg
    · have he : wanted.filter (fun s => s == -0) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro s hs
        obtain ⟨hs',hVal⟩ := List.mem_filter.mp hs
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs'
        exact Q.interval.arrow_nonzero _ he (by simpa using beq_iff_eq.mp hVal)
      rw [he]
      exact Nat.zero_le _
    · exact List.filter_sublist.length_le.trans (by simpa only [wanted,stepShifts,List.length_map] using hneg)
  obtain ⟨hubs,hHubs,hHubIn,hHubShift⟩ := exists_keys_for_two_shifts (P.value ∘ parent)
    positives negatives hHubsN wanted hAB hPos hNeg hWanted
    (List.filter_sublist.length_le.trans (by simpa only [wanted,stepShifts,List.length_map] using hEnoughPos))
    hNegDemand
  have hIn (v : V) (hv : v ∈ hubs) : v ∈ positives ++ negatives :=
    List.mem_append.mpr (hHubIn v hv)
  obtain ⟨patch,hPatch,hBal⟩ := Q.install_round pieces cycles exposed hubs hSafe hCycleN
    hCycleNeutral hCycleIn hCycleFresh hPath hExposedN hHubs hExposeParents
    (fun v hv => hHubParents v (hIn v hv)) hShift hHubShift (hGraphI hubs hIn)
    (hGraphReady hubs hIn) ambient hAmbient (hDomain hubs hIn) K C missing hStart
    hBase hSites hCycSites hAux hBalanced
  have hHubLen : hubs.length = wanted.length := by
    simpa only [List.length_map] using hHubShift.length_eq
  exact ⟨hubs,patch,hIn,hHubLen ▸ hLen,hPatch,hBal⟩

end Lax902677Proofs.Compact.IntegralClosing

end

/-! ## Closing Batch -/

section

/-! Forget the numerical parameters of a closing round to recover its
fixed vertices, possible hub leaves, and restored boundary edges. -/

namespace Lax902677Proofs.Compact.PreparedClosing

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (pieces : Fin 3 → PreparedClosing base)

def batch (exposed : List V) (pool : Finset V) : StageBatch V :=
  ⟨exposed.toFinset ∪ (pieces 0).keys ∪ (pieces 1).keys ∪ (pieces 2).keys,
    pool,(pieces 0).restore ∪ (pieces 1).restore ∪ (pieces 2).restore⟩

def shape (exposed : List V) (pool : Finset V) : List (Finset V × Finset V) :=
  [(exposed.toFinset,∅),((pieces 0).keys,(pieces 0).restore),(pool,∅),
   ((pieces 1).keys,(pieces 1).restore),((pieces 2).keys,(pieces 2).restore)]

def shapeDisjoint (a b : Finset V × Finset V) : Prop :=
  Disjoint a.1 b.1 ∧ Disjoint a.2 b.2

open RootedChains

variable {path : List ℤ} {S : Finset ℤ} {A B : ℤ}
  (Q : IntegralClosing (fun i => (pieces i).group) path (fun i => (pieces i).negative) S A B)
  (cycles : List (ℤ × ℤ)) (exposed hubs : List V)

theorem roundPlan_shape :
    (Q.roundPlan pieces cycles exposed hubs).map (fun a => (a.keys,a.restore)) =
      shape pieces exposed hubs.toFinset := rfl

theorem roundPlan_graph_disjoint {pool : Finset V} (hIn : hubs.toFinset ⊆ pool)
    (hShape : (shape pieces exposed pool).Pairwise shapeDisjoint) :
    (Q.roundPlan pieces cycles exposed hubs).Pairwise
      (fun a b => Disjoint a.keys b.keys ∧ Disjoint a.restore b.restore) := by
  change (Q.roundPlan pieces cycles exposed hubs).Pairwise
    (fun a b => shapeDisjoint (a.keys,a.restore) (b.keys,b.restore))
  rw [← List.pairwise_map,roundPlan_shape]
  simp only [shape,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true] at hShape ⊢
  obtain ⟨⟨h01,h0h,h02,h03⟩,⟨⟨h1h,h12,h13⟩,⟨⟨hh2,hh3⟩,hTail⟩⟩⟩ := hShape
  exact ⟨⟨h01,⟨Disjoint.mono_right hIn h0h.1,h0h.2⟩,h02,h03⟩,
    ⟨⟨⟨Disjoint.mono_right hIn h1h.1,h1h.2⟩,h12,h13⟩,
      ⟨⟨⟨Disjoint.mono_left hIn hh2.1,hh2.2⟩,⟨Disjoint.mono_left hIn hh3.1,hh3.2⟩⟩,hTail⟩⟩⟩

theorem batch_required_subset (pool : Finset V) :
    (batch pieces exposed pool).required ⊆ (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).keys := by
  change exposed.toFinset ∪ (pieces 0).keys ∪ (pieces 1).keys ∪ (pieces 2).keys ⊆
    exposed.toFinset ∪ ((pieces 0).keys ∪ (hubs.toFinset ∪
      ((pieces 1).keys ∪ ((pieces 2).keys ∪ ∅))))
  simp only [Finset.union_subset_iff,Finset.union_empty]
  exact ⟨⟨⟨Finset.subset_union_left,fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩,
    fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ h)))⟩,fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ h)))⟩

theorem batch_footprint_subset {pool : Finset V} (hIn : hubs.toFinset ⊆ pool) :
    (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).keys ⊆ (batch pieces exposed pool).footprint := by
  change exposed.toFinset ∪ ((pieces 0).keys ∪ (hubs.toFinset ∪
      ((pieces 1).keys ∪ ((pieces 2).keys ∪ ∅)))) ⊆
    exposed.toFinset ∪ (pieces 0).keys ∪ (pieces 1).keys ∪ (pieces 2).keys ∪ pool
  simp only [Finset.union_subset_iff,Finset.union_empty]
  exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ h))),fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h))),hIn.trans Finset.subset_union_right,
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)⟩

theorem batch_restore :
    (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).restore =
      (batch pieces exposed hubs.toFinset).restore := by
  change ∅ ∪ ((pieces 0).restore ∪ (∅ ∪ ((pieces 1).restore ∪ ((pieces 2).restore ∪ ∅)))) =
    (pieces 0).restore ∪ (pieces 1).restore ∪ (pieces 2).restore
  simp [Finset.union_assoc]

theorem piece_key_subset_glue {l : List (RoundPiece V)} {a : RoundPiece V} (ha : a ∈ l) :
    a.keys ⊆ (RoundPiece.glue l).keys := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b rest ih =>
    intro v hv
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (ih ha hv)

theorem piece_restore_subset_glue {l : List (RoundPiece V)} {a : RoundPiece V} (ha : a ∈ l) :
    a.restore ⊆ (RoundPiece.glue l).restore := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b rest ih =>
    intro v hv
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (ih ha hv)

theorem batch_piece_ready {P : PartialRows parent root} {pool : Finset V}
    (hReady : (batch pieces exposed pool).Ready P) (hIn : hubs.toFinset ⊆ pool)
    (a : RoundPiece V) (ha : a ∈ Q.roundPlan pieces cycles exposed hubs) :
    (∀ v ∈ a.keys, v ∉ P.used) ∧ a.restore ⊆ P.temporary := by
  refine ⟨fun v hv => hReady.1 v (batch_footprint_subset pieces Q cycles exposed hubs hIn
    (piece_key_subset_glue ha hv)),?_⟩
  intro v hv
  exact hReady.2 ((batch_restore pieces Q cycles exposed hubs) ▸ piece_restore_subset_glue ha hv)

theorem batch_plan_finished {P : PartialRows parent root} {pool : Finset V} (hIn : hubs.toFinset ⊆ pool)
    {C missing : ℤ} {reserved : Finset ℤ} {patch : P.Patch}
    (hRound : (RoundPiece.glue (Q.roundPlan pieces cycles exposed hubs)).Realization P reserved
      (fun a => |a| ≤ C) patch) (hB : patch.apply.Balanced missing) :
    (batch pieces exposed pool).Finished P C missing patch := by
  refine ⟨?_,?_,?_,hRound.no_temp,hB,hRound.bound⟩
  · rw [hRound.keys]
    exact batch_required_subset pieces Q cycles exposed hubs pool
  · rw [hRound.keys]
    exact batch_footprint_subset pieces Q cycles exposed hubs hIn
  · rw [hRound.restore,batch_restore pieces Q cycles exposed hubs]
    rfl

end Lax902677Proofs.Compact.PreparedClosing

end
