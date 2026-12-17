import Lax902677Proofs.Core.FreePacket
import Lax902677Proofs.Core.SimulatedGraph
import Lax902677Proofs.Core.StageRunner

/-! ## Edge Repair -/

section

/-! Two children of zero repair a single prescribed edge request. -/

namespace Lax902677Proofs.Compact

def repairSite (A B : Finset ℤ) (Y z x : ℤ) :
    (insert Y A : Finset ℤ) ⊕ B → ℤ :=
  Sum.elim (fun a => x+a.val) (fun b => z-Y-x+b.val)

/-- In addition to the two chosen zero-child labels, their affine translates
for simulated returns and the label `Y+x` are all fresh. The fixed label
`Y` can be held in the protected set. -/
theorem exists_edge_repair_sites (S A B : Finset ℤ) {Y z : ℤ} :
    let n := (insert Y A).card + B.card
    ∃ x : ℤ, 0 < x ∧ x ≤ ((2*n*(n+S.card)+1 : ℕ) : ℤ) ∧
      Function.Injective (repairSite A B Y z x) ∧
      ∀ i, repairSite A B Y z x i ∉ S := by
  classical
  let Site := (insert Y A : Finset ℤ) ⊕ B
  let n := (insert Y A).card + B.card
  have hCard : Fintype.card Site = n := by simp [Site,n,Fintype.card_sum]
  let e : Site ≃ Fin n := (Fintype.equivFin Site).trans (finCongr hCard)
  let slope : Site → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  let offset : Site → ℤ := Sum.elim (fun a => a.val) (fun b => z-Y+b.val)
  have hSlope (i : Fin n) : slope (e.symm i) ≠ 0 := by
    cases h : e.symm i <;> simp [slope,h]
  have hDifferent : Function.Injective (fun i : Fin n => (slope (e.symm i),offset (e.symm i))) := by
    intro i j h
    apply e.symm.injective
    have hS := congrArg Prod.fst h
    have hO := congrArg Prod.snd h
    cases hi : e.symm i <;> cases hj : e.symm j
    · exact congrArg Sum.inl (Subtype.ext (by simpa [offset,hi,hj] using hO))
    · simp [slope,hi,hj] at hS
    · simp [slope,hi,hj] at hS
    · exact congrArg Sum.inr (Subtype.ext (by simpa [offset,hi,hj] using hO))
  obtain ⟨x,hx,hxCap,hInj,hFresh⟩ := exists_affine_list_avoiding
    (slope ∘ e.symm) (offset ∘ e.symm) hSlope hDifferent S
  have hValue (i : Site) : repairSite A B Y z x i = slope i*x+offset i := by
    cases i <;> simp [repairSite,slope,offset] <;> ring
  refine ⟨x,hx,hxCap,?_,?_⟩
  · intro i j hij
    apply e.injective
    apply hInj
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,← hValue] using hij
  · intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,← hValue] using hFresh (e i)

theorem repair_children_balanced {Y z x : ℤ} {baseLabels baseColours : List ℤ}
    (hBase : baseColours.Perm baseLabels) :
    (baseColours ++ [x+Y,(z-Y-x)+(Y+x)]).Perm (baseLabels ++ [Y+x,z]) := by
  have h₁ : x+Y = Y+x := add_comm _ _
  have h₂ : (z-Y-x)+(Y+x) = z := by ring
  rw [h₁,h₂]
  exact hBase.append_right _

theorem repair_replaces_label {Y z x : ℤ} {baseLabels baseColours : List ℤ}
    (hBase : baseColours.Perm baseLabels) :
    (Y :: (baseColours ++ [x+Y,(z-Y-x)+(Y+x)])).Perm
      (z :: (baseLabels ++ [Y,Y+x])) := by
  apply ((repair_children_balanced hBase).cons Y).trans
  apply List.perm_iff_count.mpr
  intro a
  simp only [List.count_cons,List.count_append,List.count_nil]
  omega

end Lax902677Proofs.Compact

end

/-! ## Packet Repair -/

section

/-! Repair a fixed edge using any combination of real and simulated
zero-child packets. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace FreePacket

variable {P : PartialRows parent root}

private theorem translated_fresh {F : FreePacket P} {S : Finset ℤ} {x : ℤ}
    (h : ∀ o ∈ F.rows.map Prod.snd, x+o ∉ S) :
    ∀ a ∈ (F.translated x).map Prod.snd, a ∉ S := by
  rw [F.translated_labels]
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact h v hv

private theorem translated_nodup (F : FreePacket P) (x : ℤ) :
    ((F.translated x).map Prod.snd).Nodup := by
  rw [F.translated_labels]
  exact F.offsets_nodup.map (fun _ _ h => add_left_cancel h)

def repairBound (P : PartialRows parent root) (F G : FreePacket P)
    (protect : Finset ℤ) (Y z : ℤ) : ℤ :=
  let A := (F.rows.map Prod.snd).toFinset
  let B := (G.rows.map Prod.snd).toFinset
  let n := (insert Y A).card+B.card
  let S := insert Y ((P.rows.map Prod.snd).toFinset ∪ protect)
  ((2*n*(n+S.card)+1 : ℕ) : ℤ) + |Y|+|z| +
    ((F.rows.map Prod.snd).map fun a => |a|).sum + ((G.rows.map Prod.snd).map fun a => |a|).sum

private theorem abs_le_sum_abs {a : ℤ} {l : List ℤ} (h : a ∈ l) :
    |a| ≤ (l.map fun b => |b|).sum := by
  have sum_nonneg : ∀ l : List ℤ, 0 ≤ (l.map fun b => |b|).sum := by
    intro l
    induction l with
    | nil => simp
    | cons b rest ih => exact add_nonneg (abs_nonneg b) ih
  induction l with
  | nil => simp at h
  | cons b rest ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_add_of_nonneg_right (sum_nonneg rest)
    · exact (ih h).trans (le_add_of_nonneg_left (abs_nonneg b))

set_option maxHeartbeats 800000 in
theorem exists_packet_repair_bundle (P : PartialRows parent root) (F G : FreePacket P)
    (restore : Finset V) (hReq : restore ⊆ P.temporary)
    (hReqParent : ∀ v ∈ restore, parent v ∈ P.used)
    (hSpares : F.spare ∉ P.used ∧ G.spare ∉ P.used)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (Y z : ℤ) (hColourFresh : Y ∉ P.rows.map Prod.snd)
    (hNoOffset : Y ∉ F.rows.map Prod.snd)
    (hReplace :
      let keys := P.children.filter (fun v => decide (v ∈ restore))
      (z :: keys.map (fun v => P.value v+P.value (parent v))).Perm (Y :: keys.map P.colour))
    (protect : Finset ℤ) {missing : ℤ} (hP : P.Balanced missing) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] ∧
      Q.restore = restore ∧ Q.newTemporary = F.temporary ∪ G.temporary ∧
      Q.apply.Balanced missing ∧
      (∀ y ∈ Q.newRows.map Prod.snd, y ≠ Y → y ∉ protect) ∧
      ∀ y ∈ Q.newRows.map Prod.snd, |y| ≤ repairBound P F G protect Y z := by
  classical
  let S := insert Y ((P.rows.map Prod.snd).toFinset ∪ protect)
  let A := (F.rows.map Prod.snd).toFinset
  let B := (G.rows.map Prod.snd).toFinset
  obtain ⟨x,hX,hXBound,hInj,hSites⟩ := exists_edge_repair_sites S A B (Y := Y) (z := z)
  let u := z-Y-x
  let L := F.translated x
  let R := G.translated u
  let both := L ++ R ++ [(F.spare,Y),(G.spare,Y+x)]
  let k₁ (v : ℤ) (hv : v ∈ F.rows.map Prod.snd) : (insert Y A : Finset ℤ) ⊕ B :=
    Sum.inl ⟨v,Finset.mem_insert_of_mem (List.mem_toFinset.mpr hv)⟩
  let k₂ (v : ℤ) (hv : v ∈ G.rows.map Prod.snd) : (insert Y A : Finset ℤ) ⊕ B :=
    Sum.inr ⟨v,List.mem_toFinset.mpr hv⟩
  let kY : (insert Y A : Finset ℤ) ⊕ B := Sum.inl ⟨Y,Finset.mem_insert_self _ _⟩
  have ev₁ (v : ℤ) (hv : v ∈ F.rows.map Prod.snd) : repairSite A B Y z x (k₁ v hv) = x+v := rfl
  have ev₂ (v : ℤ) (hv : v ∈ G.rows.map Prod.snd) : repairSite A B Y z x (k₂ v hv) = u+v := rfl
  have evY : repairSite A B Y z x kY = Y+x := add_comm _ _
  have hL (a : ℤ) (ha : a ∈ L.map Prod.snd) : a ∉ S :=
    translated_fresh (fun v hv => ev₁ v hv ▸ hSites (k₁ v hv)) a ha
  have hR (a : ℤ) (ha : a ∈ R.map Prod.snd) : a ∉ S :=
    translated_fresh (fun v hv => ev₂ v hv ▸ hSites (k₂ v hv)) a ha
  have hShift : Y+x ∉ S := evY ▸ hSites kY
  have hCross : ∀ a ∈ L.map Prod.snd, ∀ b ∈ R.map Prod.snd, a ≠ b := by
    intro a ha b hb he
    rw [F.translated_labels] at ha
    rw [G.translated_labels] at hb
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp hb
    have hk := hInj ((ev₁ d hd).trans (he.trans (ev₂ e he').symm))
    simp [k₁,k₂] at hk
  have hBeforeShift (v : ℤ) (hv : v ∈ L.map Prod.snd ++ R.map Prod.snd) : v ≠ Y+x := by
    intro he
    rcases List.mem_append.mp hv with hv | hv
    · rw [F.translated_labels] at hv
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hv
      have hk := hInj ((ev₁ e he').trans (he.trans evY.symm))
      have heq : e = Y := congrArg Subtype.val (Sum.inl.inj hk)
      apply hNoOffset
      change Y ∈ F.rows.map Prod.snd
      exact heq ▸ he'
    · rw [G.translated_labels] at hv
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hv
      have hk := hInj ((ev₂ e he').trans (he.trans evY.symm))
      simp [k₂,kY] at hk
  have hBeforeY (v : ℤ) (hv : v ∈ L.map Prod.snd ++ R.map Prod.snd) : v ≠ Y := by
    intro he
    subst v
    have hm : Y ∈ S := Finset.mem_insert_self _ _
    exact (List.mem_append.mp hv).elim (fun hv => hL Y hv hm) (fun hv => hR Y hv hm)
  have hValues : (both.map Prod.snd).Nodup := by
    simp only [both,List.map_append,List.map_cons,List.map_nil]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨translated_nodup F x,translated_nodup G u,hCross⟩,?_,?_⟩
    · have h : Y+x ≠ Y := fun h => hShift (h.symm ▸ Finset.mem_insert_self _ _)
      simp [h.symm]
    · intro a ha b hb he
      subst b
      rcases List.mem_cons.mp hb with hb|hb
      · exact hBeforeY a ha hb
      · exact hBeforeShift a ha (List.mem_singleton.mp hb)
  have hValuesNew : ∀ a ∈ both.map Prod.snd, a ∉ P.rows.map Prod.snd := by
    intro a ha hp
    have hs : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hp))
    simp only [both,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at ha
    rcases ha with (ha|ha)|ha|ha
    · exact hL a ha hs
    · exact hR a ha hs
    · apply hColourFresh
      change Y ∈ P.rows.map Prod.snd
      exact ha ▸ hp
    · exact hShift (ha ▸ hs)
  have hBothKeys : both.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] := by
    simp [both,L,R]
  have hOld : ∀ v ∈ both.map Prod.fst, v ∉ P.used := by
    rw [hBothKeys]
    intro v hv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with (hv|hv)|rfl|rfl
    · exact F.fresh v hv
    · exact G.fresh v hv
    · exact hSpares.1
    · exact hSpares.2
  have hAddLeft {v : V} (hv : v ∈ F.rows.map Prod.fst) : v ∈ both.map Prod.fst := by
    rw [hBothKeys]
    exact List.mem_append_left _ (List.mem_append_left _ hv)
  have hAddRight {v : V} (hv : v ∈ G.rows.map Prod.fst) : v ∈ both.map Prod.fst := by
    rw [hBothKeys]
    exact List.mem_append_left _ (List.mem_append_right _ hv)
  have hHeadF : F.head ∈ F.rows.map Prod.fst := List.mem_map.mpr ⟨_,F.head_row,rfl⟩
  have hHeadG : G.head ∈ G.rows.map Prod.fst := List.mem_map.mpr ⟨_,G.head_row,rfl⟩
  let Q : P.Patch := ⟨both,restore,F.temporary ∪ G.temporary,hBothKeys.symm ▸ hKeys,hValues,hOld,hValuesNew,
    hReq, fun v hv => List.mem_append_left _ (hReqParent v hv),
    fun v hv => (Finset.mem_union.mp hv).elim
      (fun h => hAddLeft (F.temporary_member v h)) (fun h => hAddRight (G.temporary_member v h)),
    fun v hv hn => by
      have hh := hv
      rw [hBothKeys] at hh
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with (hh|hh)|rfl|rfl
      · exact List.mem_append_left _ (F.parent_ready v hh (fun e => hn (Finset.mem_union_left _ e)))
      · exact List.mem_append_left _ (G.parent_ready v hh (fun e => hn (Finset.mem_union_right _ e)))
      · exact List.mem_append_right _ (F.spare_parent.symm ▸ hAddLeft hHeadF)
      · exact List.mem_append_right _ (G.spare_parent.symm ▸ hAddRight hHeadG)⟩
  have hDis : ∀ v ∈ F.rows.map Prod.fst, v ∉ G.rows.map Prod.fst := fun v hv hg =>
    (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.2 v hv v hg rfl
  have hLQ : ∀ a ∈ F.translated x, a ∈ Q.newRows :=
    fun _ ha => List.mem_append_left _ (List.mem_append_left _ ha)
  have hRQ : ∀ a ∈ G.translated u, a ∈ Q.newRows :=
    fun _ ha => List.mem_append_left _ (List.mem_append_right _ ha)
  have hLF : (F.rows.map Prod.fst |>.map Q.apply.colour).Perm (L.map Prod.snd) :=
    F.neutral_in_patch x Q hLQ (fun v hv => by
      simp only [Q,Finset.mem_union,or_iff_left_iff_imp]
      intro hh
      exact (hDis v hv (G.temporary_member v hh)).elim)
  have hRF : (G.rows.map Prod.fst |>.map Q.apply.colour).Perm (R.map Prod.snd) :=
    G.neutral_in_patch u Q hRQ (fun v hv => by
      simp only [Q,Finset.mem_union,or_iff_right_iff_imp]
      intro hh
      exact (hDis v (F.temporary_member v hh) hv).elim)
  have hNotTemp (v : V) (hv : v ∈ [F.spare,G.spare]) : v ∉ Q.newTemporary := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (List.nodup_append.mp hKeys).2.2 _ (List.mem_append_left _ (F.temporary_member v h)) _ hv rfl
    · exact (List.nodup_append.mp hKeys).2.2 _ (List.mem_append_right _ (G.temporary_member v h)) _ hv rfl
  have hC₁ : Q.apply.colour F.spare = x+Y := by
    rw [Q.new_actual_colour (by rw [hBothKeys]; simp) (hNotTemp _ (by simp)),F.spare_parent,
      Q.value_added _ _ (List.mem_append_right _ List.mem_cons_self),
      Q.value_added _ _ (hLQ _ (F.translated_head x)),add_comm]
  have hC₂ : Q.apply.colour G.spare = u+(Y+x) := by
    rw [Q.new_actual_colour (by rw [hBothKeys]; simp) (hNotTemp _ (by simp)),G.spare_parent,
      Q.value_added _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      Q.value_added _ _ (hRQ _ (G.translated_head u)),add_comm]
  have hNewColours : Q.restoredChildren.map Q.apply.colour =
      Q.restoredChildren.map (fun v => P.value v+P.value (parent v)) := by
    apply List.map_congr_left
    intro v hv
    have h := Q.mem_restoredChildren.mp hv
    rw [Q.restored_colour h,Q.value_kept _ (hReqParent v h)]
  have hExisting : (z :: Q.restoredChildren.map Q.apply.colour).Perm
      (Y :: Q.restoredChildren.map P.colour) := by rwa [hNewColours]
  refine ⟨Q,hBothKeys,rfl,rfl,Q.balance hP ?_,?_,?_⟩
  · have hRepair := repair_replaces_label (Y := Y) (z := z) (x := x) (hLF.append hRF)
    apply List.perm_iff_count.mpr
    intro a
    have h₁ := List.perm_iff_count.mp hExisting a
    have h₂ := List.perm_iff_count.mp hRepair a
    rw [List.map_append,show Q.newRows.map Prod.fst = _ from hBothKeys]
    simp only [show Q.newRows = both from rfl,both,List.map_append,List.map_cons,
      List.map_nil,List.cons_append,List.singleton_append,List.nil_append,hC₁,hC₂,u,
      List.count_append,List.count_cons,List.count_nil] at h₁ h₂ ⊢
    omega
  · intro y hy hY hForbidden
    change y ∈ both.map Prod.snd at hy
    have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _ hForbidden)
    simp only [both,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hy
    rcases hy with (hy|hy)|hy|hy
    · exact hL y hy hyS
    · exact hR y hy hyS
    · exact hY hy
    · exact hShift (hy ▸ hyS)
  · intro y hy
    change y ∈ both.map Prod.snd at hy
    simp only [both,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hy
    let cap : ℤ := ((2*((insert Y A).card+B.card)*((insert Y A).card+B.card+S.card)+1 : ℕ) : ℤ)
    have hx : |x| ≤ cap := (abs_of_pos hX).symm ▸ hXBound
    have hn : 0 ≤ cap := by dsimp only [cap]; positivity
    have hF : 0 ≤ ((F.rows.map Prod.snd).map fun a => |a|).sum :=
      List.sum_nonneg (fun a ha => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
    have hG : 0 ≤ ((G.rows.map Prod.snd).map fun a => |a|).sum :=
      List.sum_nonneg (fun a ha => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
    change |y| ≤ cap + |Y|+|z| + ((F.rows.map Prod.snd).map fun a => |a|).sum +
      ((G.rows.map Prod.snd).map fun a => |a|).sum
    rcases hy with (hy|hy)|rfl|rfl
    · rw [F.translated_labels] at hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have hb := abs_le_sum_abs ha
      have hh := abs_add_le x a
      linarith only [hh,hx,hb,hG,abs_nonneg Y,abs_nonneg z]
    · rw [G.translated_labels] at hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have hb := abs_le_sum_abs ha
      have hu : |u| ≤ |z|+|Y|+|x| := by
        rw [show u = z+(-Y)+(-x) by dsimp [u]; ring]
        have h₁ := abs_add_le (z+(-Y)) (-x)
        have h₂ := abs_add_le z (-Y)
        rw [abs_neg] at h₁ h₂
        linarith
      have hh := abs_add_le u a
      linarith only [hh,hu,hx,hb,hF]
    · linarith only [hn,hF,hG,abs_nonneg z]
    · have hh := abs_add_le Y x
      linarith only [hh,hx,hF,hG,abs_nonneg z]

theorem exists_packet_repair_protected (P : PartialRows parent root) (F G : FreePacket P)
    {request : V} (hReq : request ∈ P.temporary) (hReqParent : parent request ∈ P.used)
    (hSpares : F.spare ∉ P.used ∧ G.spare ∉ P.used)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (hColourFresh : P.value request+P.value (parent request) ∉ P.rows.map Prod.snd)
    (hNoOffset : P.value request+P.value (parent request) ∉ F.rows.map Prod.snd)
    (protect : Finset ℤ) {missing : ℤ} (hP : P.Balanced missing) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] ∧
      Q.restore = {request} ∧ Q.newTemporary = F.temporary ∪ G.temporary ∧
      Q.apply.Balanced missing ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ≠ P.value request+P.value (parent request) → y ∉ protect := by
  let singleton : P.Patch :=
    ⟨[],{request},∅,.nil,.nil,fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim,Finset.singleton_subset_iff.mpr hReq,
      fun v hv => List.mem_append_left _ ((Finset.mem_singleton.mp hv).symm ▸ hReqParent),
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun _ hv => (List.not_mem_nil hv).elim⟩
  have hSingle : P.children.filter (fun v => decide (v ∈ ({request} : Finset V))) = [request] :=
    singleton.restoredChildren_singleton rfl
  have hEq : (P.value request :: (P.children.filter (fun v => decide (v ∈ ({request} : Finset V)))).map
      (fun v => P.value v+P.value (parent v))).Perm
      ((P.value request+P.value (parent request)) ::
        (P.children.filter (fun v => decide (v ∈ ({request} : Finset V)))).map P.colour) := by
    rw [hSingle]
    simp only [List.map_cons,List.map_nil,PartialRows.colour,if_pos hReq]
    exact List.Perm.swap _ _ _
  obtain ⟨Q,hKey,hRest,hTemp,hBal,hSafe,_⟩ :=
    exists_packet_repair_bundle P F G {request} (Finset.singleton_subset_iff.mpr hReq)
    (fun v hv => (Finset.mem_singleton.mp hv).symm ▸ hReqParent)
    hSpares hKeys _ _ hColourFresh hNoOffset hEq protect hP
  exact ⟨Q,hKey,hRest,hTemp,hBal,hSafe⟩

theorem exists_packet_repair (P : PartialRows parent root) (F G : FreePacket P)
    {request : V} (hReq : request ∈ P.temporary) (hReqParent : parent request ∈ P.used)
    (hSpares : F.spare ∉ P.used ∧ G.spare ∉ P.used)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (hColourFresh : P.value request+P.value (parent request) ∉ P.rows.map Prod.snd)
    (hNoOffset : P.value request+P.value (parent request) ∉ F.rows.map Prod.snd)
    {missing : ℤ} (hP : P.Balanced missing) :
    ∃ Q : P.Patch, Q.newRows.map Prod.fst =
      F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare] ∧
      Q.restore = {request} ∧ Q.newTemporary = F.temporary ∪ G.temporary ∧
      Q.apply.Balanced missing := by
  obtain ⟨Q,hKeys,hR,hT,hB,_⟩ :=
    exists_packet_repair_protected P F G hReq hReqParent hSpares hKeys hColourFresh hNoOffset ∅ hP
  exact ⟨Q,hKeys,hR,hT,hB⟩

end FreePacket

end Lax902677Proofs.Compact

end

/-! ## Repair Schedule -/

section

/-! Run repair requests while protecting the distinct requested labels
until their own repairs are installed. -/

namespace Lax902677Proofs.Compact

structure RepairTask (V : Type*) where
  support : StageBatch V
  colour : ℤ

namespace RepairTask

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def Independent (A B : RepairTask V) : Prop :=
  A.support.Independent B.support ∧ A.colour ≠ B.colour

def Ready (A : RepairTask V) (P : PartialRows parent root) : Prop :=
  A.support.Ready P ∧ A.colour ∉ P.rows.map Prod.snd

def Installable (A : RepairTask V) (base : PartialRows parent root)
    (ambient : Finset V) (reserve : Finset ℤ) (C missing : ℤ) : Prop :=
  ∀ P : PartialRows parent root, RoundPiece.Keeps base P →
    (∀ v ∈ P.used, v ∈ ambient) → A.Ready P → P.Balanced missing →
    ∃ Q : P.Patch, A.support.Finished P C missing Q ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a = A.colour ∨ a ∉ reserve

theorem exists_repair_schedule (tasks : List (RepairTask V)) (hI : tasks.Pairwise Independent)
    (base P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient)
    (hDomain : ∀ A ∈ tasks, A.support.footprint ⊆ ambient)
    (reserve : Finset ℤ) (C missing : ℤ)
    (hReserve : ∀ A ∈ tasks, A.colour ∈ reserve)
    (hOld : P.Balanced missing) (hReady : ∀ A ∈ tasks, A.Ready P)
    (hInstall : ∀ A ∈ tasks, A.Installable base ambient reserve C missing) :
    ∃ Q : P.Patch, (StageBatch.merge (tasks.map RepairTask.support)).Finished P C missing Q ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a ∈ tasks.map RepairTask.colour ∨ a ∉ reserve := by
  induction tasks generalizing P with
  | nil =>
    obtain ⟨Q,hQ⟩ := StageBatch.exists_stage_patch [] List.Pairwise.nil base P hKeep ambient hAmbient
      (by simp) C missing hOld (by simp) (by simp)
    refine ⟨Q,hQ,?_⟩
    intro a ha
    have hh : (Q.newRows.map Prod.fst).toFinset ⊆ ∅ := hQ.footprint
    obtain ⟨entry,he,_⟩ := List.mem_map.mp ha
    exact (Finset.notMem_empty _ (hh (List.mem_toFinset.mpr (List.mem_map_of_mem he)))).elim
  | cons A rest ih =>
    obtain ⟨hCross,hTail⟩ := List.pairwise_cons.mp hI
    obtain ⟨Q,hQ,hQLabel⟩ := hInstall A List.mem_cons_self P hKeep hAmbient
      (hReady A List.mem_cons_self) hOld
    have hOldReady (B : RepairTask V) (hB : B ∈ rest) : B.Ready P :=
      hReady B (List.mem_cons_of_mem _ hB)
    have hInReserve (B : RepairTask V) (hB : B ∈ rest) : B.colour ∈ reserve :=
      hReserve B (List.mem_cons_of_mem _ hB)
    have hNewReady (B : RepairTask V) (hB : B ∈ rest) : B.Ready Q.apply := by
      refine ⟨(hOldReady B hB).1.after (hCross B hB).1 hQ,?_⟩
      rw [Q.values_append,List.mem_append]
      refine not_or_intro (hOldReady B hB).2 ?_
      intro ha
      exact (hQLabel _ ha).elim (fun e => (hCross B hB).2 e.symm) (fun he => he (hInReserve B hB))
    have hNewAmbient (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient := by
      rw [Q.used_append,List.mem_append] at hv
      exact hv.elim (hAmbient v)
        (fun hu => hDomain A List.mem_cons_self (hQ.footprint (List.mem_toFinset.mpr hu)))
    obtain ⟨R,hR,hRLabel⟩ := ih hTail Q.apply (hKeep.extend Q) hNewAmbient
      (fun B hB => hDomain B (List.mem_cons_of_mem _ hB)) hInReserve hQ.balanced hNewReady
      (fun B hB => hInstall B (List.mem_cons_of_mem _ hB))
    refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · change A.support.required ∪ (StageBatch.merge (rest.map RepairTask.support)).required ⊆
        ((Q.newRows ++ R.newRows).map Prod.fst).toFinset
      rw [List.map_append,List.toFinset_append]
      exact Finset.union_subset_union hQ.required hR.required
    · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset ⊆
        (StageBatch.merge (A.support :: rest.map RepairTask.support)).footprint
      rw [List.map_append,List.toFinset_append]
      have hh := Finset.union_subset_union hQ.footprint hR.footprint
      simpa only [StageBatch.merge,StageBatch.footprint,Finset.union_assoc,Finset.union_left_comm,
        Finset.union_comm] using hh
    · change Q.restore ∪ (R.restore ∩ P.temporary) = _
      have hBefore : (StageBatch.merge (rest.map RepairTask.support)).restore ⊆ P.temporary := by
        apply StageBatch.merge_restore_subset
        intro B hB
        obtain ⟨task,hTask,rfl⟩ := List.mem_map.mp hB
        exact (hOldReady task hTask).1.2
      rw [hQ.restore,hR.restore,Finset.inter_eq_left.mpr hBefore]
      rfl
    · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = _
      simp [hQ.no_temp,hR.no_temp]
    · rw [PartialRows.Patch.compose_apply]
      exact hR.balanced
    · intro a ha
      change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
      rw [List.map_append,List.mem_append] at ha
      exact ha.elim (hQ.magnitude a) (hR.magnitude a)
    · intro a ha
      change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
      rw [List.map_append,List.mem_append] at ha
      rcases ha with ha|ha
      · exact (hQLabel a ha).imp (fun h : a = A.colour => h.symm ▸ List.mem_cons_self) id
      · exact (hRLabel a ha).imp (List.mem_cons_of_mem _) id

end RepairTask

end Lax902677Proofs.Compact

end

/-! ## Prepared Repair -/

section

/-! Keep the fixed colour requests valid while unrelated repairs add
rows, then repair each request with two prepared branch packets. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure RepairClaim (base : PartialRows parent root) where
  edges : Finset V
  output : ℤ
  input : ℤ
  virtual : edges ⊆ base.temporary
  parents : ∀ v ∈ edges, parent v ∈ base.used
  replaces :
    let keys := base.children.filter (fun v => decide (v ∈ edges))
    (input :: keys.map (fun v => base.value v+base.value (parent v))).Perm
      (output :: keys.map base.colour)

namespace RepairClaim

variable {base : PartialRows parent root} (claim : RepairClaim base)

theorem replacement_kept (P : PartialRows parent root) (hKeep : RoundPiece.Keeps base P)
    (hTemp : claim.edges ⊆ P.temporary) :
    let keys := P.children.filter (fun v => decide (v ∈ claim.edges))
    (claim.input :: keys.map (fun v => P.value v+P.value (parent v))).Perm
      (claim.output :: keys.map P.colour) := by
  let baseKeys := base.children.filter (fun v => decide (v ∈ claim.edges))
  let keys := P.children.filter (fun v => decide (v ∈ claim.edges))
  have hChars (R : PartialRows parent root) (h : claim.edges ⊆ R.temporary) (v : V) :
      v ∈ R.children.filter (fun v => decide (v ∈ claim.edges)) ↔ v ∈ claim.edges := by
    constructor
    · intro hv
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    · intro hv
      obtain ⟨hUse,hNoRoot⟩ := R.temporary_used _ (h hv)
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hUse,decide_eq_true hNoRoot⟩,decide_eq_true hv⟩
  have hPerm : keys.Perm baseKeys := by
    apply (List.perm_ext_iff_of_nodup ((P.keys_nodup.filter _).filter _)
      ((base.keys_nodup.filter _).filter _)).mpr
    exact fun v => (hChars P hTemp v).trans (hChars base claim.virtual v).symm
  have hActual : baseKeys.map (fun v => P.value v+P.value (parent v)) =
      baseKeys.map (fun v => base.value v+base.value (parent v)) := by
    apply List.map_congr_left
    intro v hv
    have he := (hChars base claim.virtual v).mp hv
    rw [(hKeep _ (base.temporary_used _ (claim.virtual he)).1).2,(hKeep _ (claim.parents _ he)).2]
  have hVirtual : baseKeys.map P.colour = baseKeys.map base.colour := by
    apply List.map_congr_left
    intro v hv
    have he := (hChars base claim.virtual v).mp hv
    rw [PartialRows.colour,PartialRows.colour,if_pos (hTemp he),if_pos (claim.virtual he),
      (hKeep _ (base.temporary_used _ (claim.virtual he)).1).2]
  have hp := hPerm.map (fun v => P.value v+P.value (parent v))
  have hv := hPerm.map P.colour
  rw [hActual] at hp
  rw [hVirtual] at hv
  exact (hp.cons _).trans (claim.replaces.trans (hv.symm.cons _))

def branchTask (F G : FreePacket base) : RepairTask V :=
  ⟨⟨(F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).toFinset,∅,claim.edges⟩,claim.output⟩

theorem branchTask_installable (F G : FreePacket base)
    (hF : F.temporary = ∅) (hG : G.temporary = ∅)
    (hKeys : (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup)
    (hNoOffset : claim.output ∉ F.rows.map Prod.snd)
    (ambient : Finset V) (reserve : Finset ℤ) (C missing : ℤ)
    (hC :
      let k := (insert claim.output (F.rows.map Prod.snd).toFinset).card+(G.rows.map Prod.snd).toFinset.card
      ((2*k*(k+ambient.card+reserve.card+1)+1 : ℕ):ℤ)+|claim.output|+|claim.input|+
        ((F.rows.map Prod.snd).map fun a => |a|).sum+((G.rows.map Prod.snd).map fun a => |a|).sum ≤ C) :
    (claim.branchTask F G).Installable base ambient reserve C missing := by
  intro P hKeep hAmbient hReady hOld
  have hFresh (v : V) (hv : v ∈ F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]) :
      v ∉ P.used := hReady.1.1 _ (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  let R := F.rebase P hKeep (fun v hv => hFresh v (List.mem_append_left _ (List.mem_append_left _ hv)))
  let T := G.rebase P hKeep (fun v hv => hFresh v (List.mem_append_left _ (List.mem_append_right _ hv)))
  have hSpares : R.spare ∉ P.used ∧ T.spare ∉ P.used :=
    ⟨hFresh _ (by simp [R,FreePacket.rebase]),hFresh _ (by simp [T,FreePacket.rebase])⟩
  obtain ⟨Q,hQKeys,hQR,hQT,hB,hProtected,hQBound⟩ :=
    FreePacket.exists_packet_repair_bundle P R T claim.edges hReady.1.2
      (fun v hv => (hKeep _ (claim.parents _ hv)).1) hSpares hKeys claim.output claim.input
      hReady.2 hNoOffset (claim.replacement_kept P hKeep hReady.1.2) reserve hOld
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  have hTotal : (insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card ≤
      ambient.card+reserve.card+1 := by
    have a := Finset.card_insert_le claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)
    have b := Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve
    omega
  have hCap : FreePacket.repairBound P R T reserve claim.output claim.input ≤ C := by
    refine le_trans ?_ hC
    let k := (insert claim.output (F.rows.map Prod.snd).toFinset).card+(G.rows.map Prod.snd).toFinset.card
    change ((2*k*(k+(insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card)+1 : ℕ):ℤ)+
      |claim.output|+|claim.input|+((F.rows.map Prod.snd).map fun a => |a|).sum+
        ((G.rows.map Prod.snd).map fun a => |a|).sum ≤ _
    have he : ((2*k*(k+(insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card)+1 : ℕ):ℤ) ≤
        ((2*k*(k+ambient.card+reserve.card+1)+1 : ℕ):ℤ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left (2*k)
        (show k+(insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card ≤
          k+ambient.card+reserve.card+1 by omega)) 1
    exact add_le_add (add_le_add (add_le_add (add_le_add he le_rfl) le_rfl) le_rfl) le_rfl
  refine ⟨Q,⟨?_,?_,hQR,?_,hB,fun y hy => (hQBound y hy).trans hCap⟩,?_⟩
  · change (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).toFinset ⊆ _
    rw [hQKeys]
    exact fun _ h => h
  · change _ ⊆ (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).toFinset ∪ ∅
    rw [hQKeys,Finset.union_empty]
    exact fun _ h => h
  · change Q.newTemporary = ∅
    rw [hQT]
    change F.temporary ∪ G.temporary = _
    rw [hF,hG,Finset.empty_union]
  · intro y hy
    by_cases h : y = claim.output
    · exact Or.inl h
    · exact Or.inr (hProtected y hy h)

end RepairClaim

end Lax902677Proofs.Compact

end
