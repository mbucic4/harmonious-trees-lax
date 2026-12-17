import Lax902677Proofs.Core.FreePacket
import Lax902677Proofs.Core.HeldAllocation
import Lax902677Proofs.Core.PacketClaims
import Lax902677Proofs.Core.RestoreGap
import Lax902677Proofs.Core.RetainedBranch

/-! ## Packet Minimum -/

section

/-! The saved real or simulated zero-child packet supplies zero and makes
its spare child the strictly least missing label. -/

namespace Lax902677Proofs.Compact.FreePacket

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem packet_makes_missing_minimum {P : PartialRows parent root} (F : FreePacket P)
    {x K : ℤ} (hx : 0 < x) (hxK : K < x)
    (hOld : ∀ y ∈ P.rows.map Prod.snd, |y| ≤ K)
    (hOffsets : ∀ y ∈ F.rows.map Prod.snd, K+|y| < x)
    (hSpare : F.spare ∉ P.used) (hP : P.Balanced 0) :
    ∃ Q : P.Patch,
      Q.restore = ∅ ∧ Q.newTemporary = F.temporary ∧ Q.apply.Balanced (-x) ∧
      Q.apply.value F.head = x ∧ Q.apply.value F.spare = -x ∧
      Q.newRows.map Prod.fst = F.rows.map Prod.fst ++ [F.spare] ∧
      Q.newRows.map Prod.snd = (F.rows.map Prod.snd).map (x+·) ++ [-x] ∧
      ∀ v ∈ Q.apply.used, v ≠ F.spare → -x < Q.apply.value v := by
  let L := F.translated x
  let rows := L ++ [(F.spare,-x)]
  have hKeys : rows.map Prod.fst = F.rows.map Prod.fst ++ [F.spare] := by simp [rows,L]
  have hValues : rows.map Prod.snd = (F.rows.map Prod.snd).map (x+·) ++ [-x] := by simp [rows,L]
  have hK : 0 ≤ K := (abs_nonneg 0).trans (hOld 0 (by
    simpa only [P.root_value] using P.value_mem_rows P.root_used))
  have hNewHigh (o : ℤ) (ho : o ∈ F.rows.map Prod.snd) : K < x+o := by
    have hBound := hOffsets o ho
    have hAbs := (abs_le.mp (le_refl |o|)).1
    omega
  have hValN : (rows.map Prod.snd).Nodup := by
    rw [hValues]
    refine List.nodup_append.mpr ⟨F.offsets_nodup.map (fun _ _ => add_left_cancel),by simp,?_⟩
    intro v hv y hy he
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
    have hy' : y = -x := List.mem_singleton.mp hy
    have hHigh := hNewHigh o ho
    omega
  have hValFresh (y : ℤ) (hy : y ∈ rows.map Prod.snd) : y ∉ P.rows.map Prod.snd := by
    intro hUsed
    have hh := abs_le.mp (hOld y hUsed)
    rw [hValues] at hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      exact (not_lt_of_ge hh.2) (hNewHigh o ho)
    · have he : y = -x := List.mem_singleton.mp h
      omega
  have hHead : F.head ∈ F.rows.map Prod.fst := List.mem_map.mpr ⟨_,F.head_row,rfl⟩
  let Q : P.Patch :=
    ⟨rows,∅,F.temporary,
      hKeys.symm ▸ List.nodup_append.mpr
        ⟨F.keys_nodup,by simp,fun a ha b hb he => F.spare_unused
          ((he.trans (List.mem_singleton.mp hb)) ▸ ha)⟩,
      hValN,fun v hv => by
        rw [hKeys] at hv
        rcases List.mem_append.mp hv with ht|ht
        · exact F.fresh v ht
        · exact (List.mem_singleton.mp ht).symm ▸ hSpare,
      hValFresh,Finset.empty_subset _,
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun v hv => hKeys.symm ▸ List.mem_append_left _ (F.temporary_member v hv),
      fun v hv hn => by
        rw [hKeys] at hv ⊢
        rcases List.mem_append.mp hv with ht|ht
        · exact List.mem_append_left _ (F.parent_ready v ht hn)
        · rw [List.mem_singleton.mp ht,F.spare_parent]
          exact List.mem_append_right _ (List.mem_append_left _ hHead)⟩
  have hPacketRows : ∀ r ∈ F.translated x, r ∈ Q.newRows :=
    fun _ h => List.mem_append_left _ h
  have hNeutral := F.neutral_in_patch x Q hPacketRows (fun _ _ => Iff.rfl)
  have hHeadVal : Q.apply.value F.head = x :=
    Q.value_added _ _ (hPacketRows _ (F.translated_head x))
  have hSpareVal : Q.apply.value F.spare = -x :=
    Q.value_added _ _ (List.mem_append_right _ List.mem_cons_self)
  have hSpareTemp : F.spare ∉ Q.newTemporary :=
    fun h => F.spare_unused (F.temporary_member _ h)
  have hSpareColour : Q.apply.colour F.spare = 0 := by
    have hs : F.spare ∈ Q.newRows.map Prod.fst :=
      hKeys.symm ▸ List.mem_append_right _ List.mem_cons_self
    rw [Q.new_actual_colour hs hSpareTemp,F.spare_parent,hHeadVal,hSpareVal]
    omega
  have hRestore : Q.restoredChildren = [] := by simp [PartialRows.Patch.restoredChildren,Q]
  have hBalanced : Q.apply.Balanced (-x) := by
    apply Q.balance hP
    change (-x :: (Q.restoredChildren ++ rows.map Prod.fst).map Q.apply.colour).Perm
      (0 :: Q.restoredChildren.map P.colour ++ rows.map Prod.snd)
    simp only [hRestore,List.nil_append,List.map_nil,List.cons_append,hKeys,hValues,
      List.map_append,List.map_cons,hSpareColour]
    rw [← F.translated_labels]
    refine ((hNeutral.append_right [0]).cons (-x)).trans ?_
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_cons,List.count_append,List.count_nil]
    omega
  refine ⟨Q,rfl,rfl,hBalanced,hHeadVal,hSpareVal,hKeys,hValues,?_⟩
  intro v hv hNe
  change v ∈ (P.rows ++ rows).map Prod.fst at hv
  rw [List.map_append,hKeys] at hv
  rcases List.mem_append.mp hv with hUsed|hNew
  · rw [Q.value_kept v hUsed]
    have hLow := (abs_le.mp (hOld _ (P.value_mem_rows hUsed))).1
    omega
  · rcases List.mem_append.mp hNew with hFresh|hSpare
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp hFresh
      have hBound := hNewHigh a.2 (List.mem_map_of_mem ha)
      have hap : (v,x+a.2) ∈ F.translated x := List.mem_map.mpr ⟨a,ha,by simp [he]⟩
      rw [Q.value_added _ _ (hPacketRows _ hap)]
      omega
    · exact (hNe (List.mem_singleton.mp hSpare)).elim

theorem exists_packet_missing_minimum {P : PartialRows parent root} (F : FreePacket P)
    {K J : ℤ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hOld : ∀ y ∈ P.rows.map Prod.snd, |y| ≤ K)
    (hOff : ∀ y ∈ F.rows.map Prod.snd, |y| ≤ J)
    (hSpare : F.spare ∉ P.used) (hP : P.Balanced 0) :
    ∃ Q : P.Patch, Q.restore = ∅ ∧ Q.newTemporary = F.temporary ∧
      Q.apply.Balanced (-(K+J+1)) ∧ Q.newRows.map Prod.fst = F.rows.map Prod.fst ++ [F.spare] ∧
      ∀ a ∈ Q.apply.rows.map Prod.snd, -(K+J+1) ≤ a ∧ a ≤ K+2*J+1 := by
  let x := K+J+1
  have hx : 0 < x := by dsimp [x]; omega
  have hxK : K < x := by dsimp [x]; omega
  have hOffsets (y : ℤ) (hy : y ∈ F.rows.map Prod.snd) : K+|y| < x := by
    have := hOff y hy
    dsimp [x]
    omega
  obtain ⟨Q,hR,hT,hB,_,_,hKeys,hVals,_⟩ :=
    F.packet_makes_missing_minimum hx hxK hOld hOffsets hSpare hP
  refine ⟨Q,hR,hT,hB,hKeys,?_⟩
  intro a ha
  rw [Q.values_append,hVals] at ha
  rcases List.mem_append.mp ha with ha|ha
  · have h := abs_le.mp (hOld a ha)
    omega
  · rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
      have h := abs_le.mp (hOff o ho)
      dsimp [x]
      omega
    · rcases List.mem_singleton.mp ha with rfl
      dsimp [x]
      omega

end Lax902677Proofs.Compact.FreePacket

end

/-! ## Missing Bridge -/

section

/-! The saved path makes its lower central label the unique missing minimum. -/

namespace Lax902677Proofs.Compact

private theorem translated_options_card (base : ℤ) (N : ℕ) :
    (Finset.Icc (base+1) (base+(N:ℤ))).card = N := by
  rw [Int.card_Icc,show base+(N:ℤ)+1-(base+1) = N by ring,Int.toNat_natCast]

private theorem min_bridge_left_bound {p M w N Q v : ℤ}
    (hp : |p| ≤ Q) (h₁ : M+1 ≤ w) (h₂ : w ≤ M+N)
    (hM : 10*N+6*Q < M) (hv : v ∈ bridgeInternal p (2*M) w) :
    -2*M < v ∧ v ≤ 2*M+10*N+6*Q := by
  have hp' := abs_le.mp hp
  have hQ : 0 ≤ Q := (abs_nonneg p).trans hp
  let t := 2*w+p-2*M
  have ht₁ : -(2*N+Q) ≤ t := by dsimp [t]; linarith
  have ht₂ : t ≤ 2*N+Q := by dsimp [t]; linarith
  change v ∈ [2*t-p,-t,2*t,-w-2*t,w,2*M-w,t-p,t,-2*t,-w] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> linarith only [hp'.1,hp'.2,hQ,h₁,h₂,hM,ht₁,ht₂]

private theorem min_bridge_right_bound {q M w N Q v : ℤ}
    (hq : |q| ≤ Q) (h₁ : M+1 ≤ w) (h₂ : w ≤ M+N)
    (hM : 10*N+6*Q < M) (hv : v ∈ bridgeInternal (-2*M) q w) :
    -2*M < v ∧ v ≤ 2*M+10*N+6*Q := by
  have hq' := abs_le.mp hq
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  let t := 2*w+(-2*M)-q
  have ht₁ : -(2*N+Q) ≤ t := by dsimp [t]; linarith
  have ht₂ : t ≤ 2*N+Q := by dsimp [t]; linarith
  change v ∈ [2*t-(-2*M),-t,2*t,-w-2*t,w,q-w,t-(-2*M),t,-2*t,-w] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    constructor <;> linarith only [hq'.1,hq'.2,hQ,h₁,h₂,hM,ht₁,ht₂]

theorem missing_bridge_colours (p q a b : ℤ) (left right : List ℤ)
    (hLeft : NeutralGap p a left) (hRight : NeutralGap b q right) :
    (pathSums (p :: left ++ [a,b] ++ right ++ [q])).Perm
      (q :: a :: (left ++ right ++ [a+b])) := by
  have hBlock := pathSums_append_block (p :: left) [a,b] (right ++ [q])
    (a := a) (b := b) rfl rfl
  have hSplit : pathSums (p :: left ++ [a,b] ++ right ++ [q]) =
      pathSums (p :: left ++ [a]) ++ [a+b] ++ pathSums (b :: right ++ [q]) := by
    simpa only [List.cons_append,List.append_assoc,pathSums] using hBlock
  rw [hSplit]
  unfold NeutralGap at hLeft hRight
  apply ((hLeft.append (List.Perm.refl [a+b])).append hRight).trans
  apply List.perm_iff_count.mpr
  intro x
  simp only [List.count_cons,List.count_append,List.count_nil]
  omega

/-- The two eleven-edge bridges can avoid all earlier sites and stay
strictly above the prescribed missing label `-2*M`. -/
theorem exists_missing_bridge_components {p q M Q : ℤ} (S : Finset ℤ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q)
    (hM : 10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q < M) :
    ∃ left right : List ℤ, left.length = 10 ∧ right.length = 10 ∧
      (left ++ right).Nodup ∧
      (∀ v ∈ left ++ right, v ∉ insert (2*M) (insert (-2*M) S) ∧
        -2*M < v ∧ v ≤ 2*M+10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q) ∧
      NeutralGap p (2*M) left ∧ NeutralGap (-2*M) q right := by
  let T := insert (2*M) (insert (-2*M) S)
  let N := 20*(22+S.card)+1
  let choices := Finset.Icc (M+1) (M+(N:ℤ))
  have hChoices : choices.card = N := translated_options_card M N
  have hT : T.card ≤ S.card+2 := by
    have h₁ := Finset.card_insert_le (a := 2*M) (s := insert (-2*M) S)
    have h₂ := Finset.card_insert_le (a := -2*M) (s := S)
    change T.card ≤ _ at h₁
    omega
  have hMPos : 0 < M := by
    have hN : (0 : ℤ) ≤ (N:ℤ) := by positivity
    have hQ : 0 ≤ Q := (abs_nonneg p).trans hpQ
    change 10*(N:ℤ)+6*Q < M at hM
    linarith
  obtain ⟨w,hw,hL,hLFresh,hLGap⟩ := exists_neutral_bridge p (2*M) hp (by omega) T choices
    (by rw [hChoices]; dsimp [N]; omega)
  let left := bridgeInternal p (2*M) w
  let T' := T ∪ left.toFinset
  have hT' : T'.card ≤ S.card + 12 := by
    have h₁ : T'.card ≤ T.card + left.toFinset.card := Finset.card_union_le _ _
    have h₂ := List.toFinset_card_le left
    have h₃ : left.length = 10 := rfl
    omega
  obtain ⟨u,hu,hR,hRFresh,hRGap⟩ := exists_neutral_bridge (-2*M) q (by omega) hq T' choices
    (by rw [hChoices]; dsimp [N]; omega)
  let right := bridgeInternal (-2*M) q u
  have hw' := Finset.mem_Icc.mp hw
  have hu' := Finset.mem_Icc.mp hu
  refine ⟨left,right,rfl,rfl, List.nodup_append.mpr ⟨hL,hR,?_⟩,?_,hLGap,hRGap⟩
  · intro a ha b hb he
    subst b
    exact hRFresh a hb (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ⟨hLFresh v hv,min_bridge_left_bound hpQ hw'.1 hw'.2 hM hv⟩
    · exact ⟨fun ht => hRFresh v hv (Finset.mem_union_left _ ht),
        min_bridge_right_bound hqQ hu'.1 hu'.2 hM hv⟩

theorem exists_missing_bridge {p q M Q : ℤ} (S : Finset ℤ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q)
    (hM : 10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q < M) :
    ∃ left right : List ℤ, left.length = 10 ∧ right.length = 10 ∧
      (left ++ right).Nodup ∧
      (∀ v ∈ left ++ right, v ∉ insert (2*M) (insert (-2*M) S) ∧
        -2*M < v ∧ v ≤ 2*M+10*((20*(22+S.card)+1 : ℕ) : ℤ)+6*Q) ∧
      (pathSums (p :: left ++ [2*M,-2*M] ++ right ++ [q])).Perm
        (q :: 2*M :: (left ++ right ++ [0])) := by
  obtain ⟨left,right,hL,hR,hN,hFresh,hLGap,hRGap⟩ :=
    exists_missing_bridge_components S hp hq hpQ hqQ hM
  refine ⟨left,right,hL,hR,hN,hFresh,?_⟩
  have h := missing_bridge_colours p q (2*M) (-2*M) left right hLGap hRGap
  simpa only [show (2*M : ℤ)+(-2*M)=0 by ring] using h

end Lax902677Proofs.Compact

end

/-! ## Saved Path -/

section

/-! Finish the saved bare interval on its actual graph vertices. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def savedRadius (P : PartialRows parent root) (K : ℤ) :=
  10*((20*(22+(P.rows.map Prod.snd).toFinset.card)+1:ℕ):ℤ)+6*K+K+1

theorem exists_saved_path_data (P : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hNew : ∀ v ∈ [head,spare] ++ left ++ right, v ∉ P.used)
    (hp : p ∈ P.used) (hTemp : P.temporary = {q})
    (hp₀ : P.value p ≠ 0) (hq₀ : P.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a))
    {K : ℤ} (hK : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ K) (hP : P.Balanced 0) :
    ∃ R : PartialRows parent root, ∃ missing : ℤ, R.temporary = ∅ ∧ R.Balanced missing ∧
      (∀ v ∈ P.used, v ∈ R.used ∧ R.value v = P.value v) ∧ R.value spare = missing ∧
      (∀ v ∈ R.used, v ≠ spare → missing < R.value v) ∧
      R.used = P.used ++ ([head,spare] ++ left ++ right) ∧
      missing = -(2*P.savedRadius K) ∧
      ∀ a ∈ R.rows.map Prod.snd, missing ≤ a ∧ a ≤ 3*P.savedRadius K := by
  classical
  let S := (P.rows.map Prod.snd).toFinset
  let N := (20*(22+S.card)+1 : ℕ)
  let M := 10*(N:ℤ)+6*K+K+1
  let x := 2*M
  have hNegX : -x = -2*M := by dsimp [x]; ring
  have hN₀ : 0 ≤ (N:ℤ) := by positivity
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK _ (P.value_mem_rows hp))
  have hM : 10*(N:ℤ)+6*K < M := by dsimp [M]; omega
  have hx₀ : 0 < x := by dsimp [x,M]; omega
  have hxK : K < x := by dsimp [x,M]; omega
  have hqTemp : q ∈ P.temporary := hTemp.symm ▸ Finset.mem_singleton_self _
  have hq := (P.temporary_used q hqTemp).1
  have hHeadFresh : head ∉ P.used := hNew _ (by simp)
  have hSpareFresh : spare ∉ P.used := hNew _ (by simp)
  have hTwo := (List.nodup_append.mp (List.nodup_append.mp hKeys).1).1
  have hNe : spare ≠ head := by simpa [List.nodup_cons,ne_comm] using hTwo
  let F := FreePacket.real P head spare hHeadFresh hNe hEdge
  have hOff : ∀ o ∈ F.rows.map Prod.snd, K+|o| < x := by
    intro o ho
    have he : o = 0 := by simpa [F,FreePacket.real] using ho
    simpa [he] using hxK
  obtain ⟨Q₀,hQ₀R,hQ₀T,hB₀,hHead,hSpare,hKeys₀,hVals₀,hLeast₀⟩ :=
    F.packet_makes_missing_minimum hx₀ hxK hK hOff hSpareFresh hP
  change Q₀.apply.value head = x at hHead
  change Q₀.apply.value spare = -x at hSpare
  change Q₀.newRows.map Prod.fst = [head,spare] at hKeys₀
  have hVals₀' : Q₀.newRows.map Prod.snd = [x,-x] := by
    simpa [F,FreePacket.real] using hVals₀
  obtain ⟨ls,rs,hLs,hRs,hBothN,hSafe,hLGap,hRGap⟩ :=
    exists_missing_bridge_components S hp₀ hq₀ (hK _ (P.value_mem_rows hp))
      (hK _ (P.value_mem_rows hq)) hM
  have hQ₀Used : Q₀.apply.used = P.used ++ [head,spare] := by rw [Q₀.used_append,hKeys₀]
  have hQ₀Temp : Q₀.apply.temporary = {q,head} := by
    change (P.temporary \ Q₀.restore) ∪ Q₀.newTemporary = _
    rw [hTemp,hQ₀R,hQ₀T]
    simp [F,FreePacket.real]
  have hOldLeft (w : V) (hw : w ∈ left) : w ∉ Q₀.apply.used := by
    rw [hQ₀Used]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hNew w (List.mem_append_left _ (List.mem_append_right _ hw)) h
    · exact (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.2 w h w hw rfl
  have hFreshLeft (a : ℤ) (ha : a ∈ ls) : a ∉ Q₀.apply.rows.map Prod.snd := by
    rw [Q₀.values_append,hVals₀']
    intro h
    have hh := (hSafe a (List.mem_append_left _ ha)).1
    rcases List.mem_append.mp h with h|h
    · exact hh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact hh (Finset.mem_insert_self _ _)
      · exact hh (by rw [hNegX]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hpQ₀ : p ∈ Q₀.apply.used := by rw [hQ₀Used]; exact List.mem_append_left _ hp
  have hHeadTemp : head ∈ Q₀.apply.temporary := by rw [hQ₀Temp]; simp
  have hLGap' : NeutralGap (Q₀.apply.value p) (Q₀.apply.value head) ls := by
    rw [Q₀.value_kept p hp,hHead]
    exact hLGap
  obtain ⟨Q₁,hKeys₁,hVals₁,hQ₁R,hQ₁T,hB₁⟩ :=
    Q₀.apply.restore_neutral_path left (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.1
      hOldLeft hpQ₀ hHeadTemp hLeft (hLs.trans hLeftLen.symm) (List.nodup_append.mp hBothN).1
      hFreshLeft hLGap' hB₀
  have hQ₁Used : Q₁.apply.used = (P.used ++ [head,spare]) ++ left := by
    rw [Q₁.used_append,hQ₀Used,hKeys₁]
  have hqNe : q ≠ head := fun e => hHeadFresh (e ▸ hq)
  have hQ₁Temp : Q₁.apply.temporary = {q} := by
    change (Q₀.apply.temporary \ Q₁.restore) ∪ Q₁.newTemporary = _
    rw [hQ₀Temp,hQ₁R,hQ₁T]
    ext v
    simp only [Finset.union_empty,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2,fun e => ⟨Or.inl e,fun h => hqNe (e.symm.trans h)⟩⟩
  have hOldRight (w : V) (hw : w ∈ right) : w ∉ Q₁.apply.used := by
    rw [hQ₁Used]
    intro h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact hNew w (List.mem_append_right _ hw) h
      · exact (List.nodup_append.mp hKeys).2.2 w (List.mem_append_left _ h) w hw rfl
    · exact (List.nodup_append.mp hKeys).2.2 w (List.mem_append_right _ h) w hw rfl
  have hFreshRight (a : ℤ) (ha : a ∈ rs) : a ∉ Q₁.apply.rows.map Prod.snd := by
    rw [Q₁.values_append,hVals₁]
    intro h
    rcases List.mem_append.mp h with h|h
    · rw [Q₀.values_append,hVals₀'] at h
      have hh := (hSafe a (List.mem_append_right _ ha)).1
      rcases List.mem_append.mp h with h|h
      · exact hh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact hh (Finset.mem_insert_self _ _)
        · exact hh (by rw [hNegX]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact (List.nodup_append.mp hBothN).2.2 _ h _ ha rfl
  have hSpare₀ : spare ∈ Q₀.apply.used := by rw [hQ₀Used]; simp
  have hq₀Used : q ∈ Q₀.apply.used := by rw [hQ₀Used]; exact List.mem_append_left _ hq
  have hq₁Temp : q ∈ Q₁.apply.temporary := hQ₁Temp.symm ▸ Finset.mem_singleton_self _
  have hSpare₁ : spare ∈ Q₁.apply.used := by rw [hQ₁Used]; simp
  have hRGap' : NeutralGap (Q₁.apply.value spare) (Q₁.apply.value q) rs := by
    rw [Q₁.value_kept spare hSpare₀,hSpare,Q₁.value_kept q hq₀Used,Q₀.value_kept q hq,hNegX]
    exact hRGap
  obtain ⟨Q₂,hKeys₂,hVals₂,hQ₂R,hQ₂T,hB₂⟩ :=
    Q₁.apply.restore_neutral_path right (List.nodup_append.mp hKeys).2.1
      hOldRight hSpare₁ hq₁Temp hRight (hRs.trans hRightLen.symm)
      (List.nodup_append.mp hBothN).2.1 hFreshRight hRGap' hB₁
  have hUsed (v : V) (h : v ∈ P.used) : v ∈ Q₀.apply.used ∧ v ∈ Q₁.apply.used := by
    rw [hQ₀Used,hQ₁Used]
    exact ⟨List.mem_append_left _ h,List.mem_append_left _ (List.mem_append_left _ h)⟩
  have hTempFinal : Q₂.apply.temporary = ∅ := by
    change (Q₁.apply.temporary \ Q₂.restore) ∪ Q₂.newTemporary = _
    rw [hQ₁Temp,hQ₂R,hQ₂T,Finset.sdiff_self,Finset.union_empty]
  refine ⟨Q₂.apply,-x,hTempFinal,hB₂,?_,?_,?_,?_,rfl,?_⟩
  · intro v hv
    obtain ⟨h₀,h₁⟩ := hUsed v hv
    exact ⟨by rw [Q₂.used_append]; exact List.mem_append_left _ h₁,
      (Q₂.value_kept v h₁).trans ((Q₁.value_kept v h₀).trans (Q₀.value_kept v hv))⟩
  · rw [Q₂.value_kept spare hSpare₁,Q₁.value_kept spare hSpare₀,hSpare]
  · have hLeftLeast (a : ℤ) (ha : a ∈ Q₁.newRows.map Prod.snd) : -x < a :=
      by simpa only [hNegX] using (hSafe a (List.mem_append_left _ (hVals₁ ▸ ha))).2.1
    have hRightLeast (a : ℤ) (ha : a ∈ Q₂.newRows.map Prod.snd) : -x < a :=
      by simpa only [hNegX] using (hSafe a (List.mem_append_right _ (hVals₂ ▸ ha))).2.1
    exact Q₂.strict_minimum_kept (Q₁.strict_minimum_kept hLeast₀ hLeftLeast) hRightLeast

  · rw [Q₂.used_append,hQ₁Used,hKeys₂]
    simp only [List.append_assoc]
  · intro a ha
    change -x ≤ a ∧ a ≤ 3*M
    have hs (h : a ∈ ls ++ rs) : -x ≤ a ∧ a ≤ 3*M := by
      obtain ⟨_,hl,hr⟩ := hSafe a h
      change a ≤ 2*M+10*(N:ℤ)+6*K at hr
      dsimp only [x]
      omega
    rw [Q₂.values_append,hVals₂,Q₁.values_append,hVals₁,Q₀.values_append,hVals₀'] at ha
    rcases List.mem_append.mp ha with ha|ha
    · rcases List.mem_append.mp ha with ha|ha
      · rcases List.mem_append.mp ha with ha|ha
        · have := abs_le.mp (hK a ha)
          dsimp only [x] at *
          omega
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          dsimp only [x] at *
          omega
      · exact hs (List.mem_append_left _ ha)
    · exact hs (List.mem_append_right _ ha)

theorem exists_saved_path_minimum (P : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hNew : ∀ v ∈ [head,spare] ++ left ++ right, v ∉ P.used)
    (hp : p ∈ P.used) (hTemp : P.temporary = {q})
    (hp₀ : P.value p ≠ 0) (hq₀ : P.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a))
    {K : ℤ} (hK : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ K) (hP : P.Balanced 0) :
    ∃ R : PartialRows parent root, ∃ missing : ℤ, R.temporary = ∅ ∧ R.Balanced missing ∧
      (∀ v ∈ P.used, v ∈ R.used ∧ R.value v = P.value v) ∧ R.value spare = missing ∧
      ∀ v ∈ R.used, v ≠ spare → missing < R.value v := by
  obtain ⟨R,z,hT,hB,hU,hS,hMin,_⟩ := P.exists_saved_path_data left right hKeys hLeftLen hRightLen
    hNew hp hTemp hp₀ hq₀ hEdge hLeft hRight hK hP
  exact ⟨R,z,hT,hB,hU,hS,hMin⟩

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Branch Fields -/

section

/-! Use the descendants of the selected free packets as the held forest.
The saved region, if present, is disjoint from these closing assignments. -/

namespace Lax902677Proofs.Compact

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {T : SimpleGraph V} {D : ParentDepth V}

namespace RetainedBranch

theorem held_in_hull (B : RetainedBranch D) {P : PartialRows D.parent D.root}
    (F : FreePacket P) (hSub : F.taken ⊆ B.hull) :
    D.heldSet P.used.toFinset (F.rows.map Prod.fst).toFinset ⊆ B.hull := by
  intro v hv
  exact B.held_subset_hull _ (fun _ hw => hSub (Finset.mem_insert_of_mem hw))
    (ParentDepth.mem_heldSet.mp hv)

set_option maxHeartbeats 600000 in
theorem allocation (O : RootedOrientation T D.root)
    (hParent : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (hTmp : P.temporary = ∅)
    (target seeds : Finset V)
    (branch : J × Fin 3 → RetainedBranch D) (K : ℕ)
    (hPair : Pairwise (fun i j => Disjoint (branch i).hull (branch j).hull))
    (hSize : ∀ i, (branch i).hull.card ≤ K)
    (hIn : ∀ i, (branch i).hull ⊆ target)
    (hSaved : D.heldSet P.used.toFinset seeds ⊆ target)
    (hDis : ∀ i, Disjoint (D.heldSet P.used.toFinset seeds) (branch i).hull)
    (hReady : ∀ i, ∃ F : FreePacket P, F.temporary = ∅ ∧ F.spare ∉ P.used ∧
      F.taken ⊆ (branch i).hull ∧ ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd) :
    Nonempty (HeldAllocation J D P target (D.heldSet P.used.toFinset seeds) ∅ (K+2^K)) := by
  classical
  choose F hF hSpare hTaken hVal using hReady
  let starts (i) := ((F i).rows.map Prod.fst).toFinset
  let keys (i) := D.heldSet P.used.toFinset (starts i)
  have hKeys (i) : keys i ⊆ (branch i).hull := (branch i).held_in_hull (F i) (hTaken i)
  have hReuse (i) : ReusableClosing P (keys i) ∅ (K+2^K) :=
    (F i).held_closing O D rfl rfl hParent (hF i) (hSpare i) (hVal i) K
      ((Finset.card_le_card (hKeys i)).trans (hSize i))
  refine ⟨⟨seeds ∪ Finset.univ.biUnion starts,keys,fun _ => ∅,hReuse,
    fun {i j} h => Disjoint.mono (hKeys i) (hKeys j) (hPair h),by intro i j _; simp,
    fun i => (hKeys i).trans (hIn i),hSaved,fun i => Disjoint.mono_right (hKeys i) (hDis i),
    ?_,fun _ => Finset.empty_subset _,?_⟩⟩
  · intro v
    rw [D.heldRegion_union,Set.mem_union,D.heldRegion_biUnion]
    simp only [keys,ParentDepth.mem_heldSet,Finset.mem_univ,true_and]
  · intro v
    simp [hTmp]

end RetainedBranch

@[simp] theorem ParentDepth.heldSet_empty (D : ParentDepth V) (fixed : Finset V) :
    D.heldSet fixed ∅ = ∅ := by
  ext v
  simp [ParentDepth.heldRegion]

end Lax902677Proofs.Compact

end

/-! ## Branch Minimum -/

section

/-! Install the postponed packet after the matched leaf pairs, without
touching any further hub leaves. -/

namespace Lax902677Proofs.Compact.FreePacket

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)

theorem taken_in_held [Fintype V] {D : ParentDepth V} {P : PartialRows D.parent D.root}
    (G : FreePacket P) (hSpare : G.spare ∉ P.used) :
    G.taken ⊆ D.heldSet P.used.toFinset (G.rows.map Prod.fst).toFinset := by
  have hSeed (v) (hv : v ∈ G.rows.map Prod.fst) :
      v ∈ D.heldRegion P.used.toFinset (G.rows.map Prod.fst).toFinset :=
    D.held_not_fixed_start (List.mem_toFinset.mpr hv) (fun he => G.fresh _ hv (List.mem_toFinset.mp he))
  intro v hv
  rw [ParentDepth.mem_heldSet]
  rcases (G.taken_iff v).mp hv with rfl|hv
  · have hNe : G.spare ≠ D.root := fun he => hSpare (he.symm ▸ P.root_used)
    exact D.parent_held_of_not_fixed (fun h => hSpare (List.mem_toFinset.mp h))
      (Nat.pos_of_ne_zero (fun he => hNe (D.eq_root _ he)))
      (G.spare_parent.symm ▸ hSeed G.head (List.mem_map_of_mem G.head_row))
  · exact hSeed v hv

theorem finish_packet (P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (ambient target saved : Finset V) (hUse : ∀ v ∈ P.used, v ∈ ambient)
    (hCovers : ∀ v ∈ target, v ∉ saved → v ∈ P.used)
    (hAway : ∀ v ∈ saved, v ∉ P.used) (hSaved : saved ⊆ ambient)
    (hTemp : P.temporary = ∅) (hP : P.Balanced 0)
    (hF : F.temporary = ∅) (hTaken : F.taken ⊆ saved)
    (hOffsets : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    ∃ Q : PartialRows parent root,
      RoundPiece.Keeps P Q ∧ Q.temporary = ∅ ∧ Q.Balanced (-(H+H+1)) ∧
      (∀ x ∈ Q.rows.map Prod.snd, -(H+H+1) ≤ x ∧ x ≤ H+2*H+1) ∧
      (∀ v ∈ Q.used, v ∈ ambient) ∧ (target \ Q.used.toFinset) ⊆ saved := by
  let G := F.rebase P hKeep (fun v hv =>
    hAway _ (hTaken ((F.taken_iff v).mpr (.inr hv))))
  have hSpare : G.spare ∉ P.used := hAway _ (hTaken (Finset.mem_insert_self _ _))
  obtain ⟨Q,hR,hT,hBal,hKeys,hRange⟩ := G.exists_packet_missing_minimum hH hH hB
    (fun a ha => hB _ (hKeep.value_subset _ (hOffsets a ha))) hSpare hP
  have hk := (RoundPiece.Keeps.refl P).extend Q
  refine ⟨Q.apply,hk,?_,hBal,hRange,?_,?_⟩
  · change (P.temporary \ Q.restore) ∪ Q.newTemporary = _
    rw [hR,hT,show G.temporary = ∅ from hF,hTemp]
    simp
  · intro v hv
    rw [Q.used_append,hKeys,List.mem_append,List.mem_append,List.mem_singleton] at hv
    exact hv.elim (hUse v) (fun h => hSaved (hTaken ((F.taken_iff v).mpr h.symm)))
  · intro v hv
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    exact hn (List.mem_toFinset.mpr (hk _ (hCovers v ht h)).1)

end Lax902677Proofs.Compact.FreePacket

end
