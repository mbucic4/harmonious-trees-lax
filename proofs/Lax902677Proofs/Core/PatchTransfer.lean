import Lax902677Proofs.Core.PartialRows

/-! ## Merge Patches -/

section

/-! Combine disjoint patches on the same old row table. Each patch keeps
its assigned labels and the colours of its new and restored edges. -/

namespace Lax902677Proofs.Compact.PartialRows.Patch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root}

structure Compatible (Q R : P.Patch) : Prop where
  keys : ∀ v ∈ Q.newRows.map Prod.fst, v ∉ R.newRows.map Prod.fst
  labels : ∀ x ∈ Q.newRows.map Prod.snd, x ∉ R.newRows.map Prod.snd
  restored : Disjoint Q.restore R.restore

theorem Compatible.symm {Q R : P.Patch} (H : Compatible Q R) : Compatible R Q :=
  ⟨fun v hv h => H.keys v h hv,fun x hx h => H.labels x h hx,H.restored.symm⟩

def merge (Q R : P.Patch) (H : Compatible Q R) : P.Patch where
  newRows := Q.newRows ++ R.newRows
  restore := Q.restore ∪ R.restore
  newTemporary := Q.newTemporary ∪ R.newTemporary
  new_keys_nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨Q.new_keys_nodup,R.new_keys_nodup,
      fun v hv _ hw he => H.keys v hv (he.symm ▸ hw)⟩
  new_values_nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨Q.new_values_nodup,R.new_values_nodup,
      fun v hv _ hw he => H.labels v hv (he.symm ▸ hw)⟩
  fresh_keys := by
    intro v h
    rw [List.map_append] at h
    rcases List.mem_append.mp h with h|h
    · exact Q.fresh_keys v h
    · exact R.fresh_keys v h
  fresh_values := by
    intro x h
    rw [List.map_append] at h
    rcases List.mem_append.mp h with h|h
    · exact Q.fresh_values x h
    · exact R.fresh_values x h
  restore_subset := Finset.union_subset Q.restore_subset R.restore_subset
  restored_parent := by
    intro v hv
    rw [List.map_append,← List.append_assoc]
    rcases Finset.mem_union.mp hv with h|h
    · exact List.mem_append_left _ (Q.restored_parent v h)
    · rcases List.mem_append.mp (R.restored_parent v h) with h|h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
  new_temp_used := by
    intro v hv
    rw [List.map_append]
    rcases Finset.mem_union.mp hv with h|h
    · exact List.mem_append_left _ (Q.new_temp_used v h)
    · exact List.mem_append_right _ (R.new_temp_used v h)
  new_parent_used := by
    intro v hv hn
    rw [List.map_append] at hv ⊢
    rw [← List.append_assoc]
    rcases List.mem_append.mp hv with h|h
    · exact List.mem_append_left _ (Q.new_parent_used v h (fun h => hn (Finset.mem_union_left _ h)))
    · have hh := R.new_parent_used v h (fun h => hn (Finset.mem_union_right _ h))
      rcases List.mem_append.mp hh with hh|hh
      · exact List.mem_append_left _ (List.mem_append_left _ hh)
      · exact List.mem_append_right _ hh

theorem merge_value_left (Q R : P.Patch) (H : Compatible Q R)
    (v : V) (h : v ∈ Q.apply.used) :
    (Q.merge R H).apply.value v = Q.apply.value v := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have hNew : r ∈ (Q.merge R H).apply.rows := by
    change r ∈ P.rows ++ (Q.newRows ++ R.newRows)
    rw [← List.append_assoc]
    exact List.mem_append_left _ hr
  exact (rowLabel_of_mem (Q.merge R H).apply.keys_nodup hNew).trans
    (rowLabel_of_mem Q.apply.keys_nodup hr).symm

theorem merge_value_right (Q R : P.Patch) (H : Compatible Q R)
    (v : V) (h : v ∈ R.apply.used) :
    (Q.merge R H).apply.value v = R.apply.value v := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  have hNew : r ∈ (Q.merge R H).apply.rows := by
    change r ∈ P.rows ++ (Q.newRows ++ R.newRows)
    rcases List.mem_append.mp hr with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  exact (rowLabel_of_mem (Q.merge R H).apply.keys_nodup hNew).trans
    (rowLabel_of_mem R.apply.keys_nodup hr).symm

theorem merge_new_colour_left (Q R : P.Patch) (H : Compatible Q R)
    (v : V) (hv : v ∈ Q.newRows.map Prod.fst) :
    (Q.merge R H).apply.colour v = Q.apply.colour v := by
  have hOld : v ∉ P.temporary := fun h => Q.fresh_keys v hv (P.temporary_used v h).1
  have hRight : v ∉ R.newTemporary := fun h => H.keys v hv (R.new_temp_used v h)
  have hTemp : v ∈ (Q.merge R H).apply.temporary ↔ v ∈ Q.apply.temporary := by
    simp [merge,apply,hOld,hRight]
  have hUse : v ∈ Q.apply.used := by
    change v ∈ (P.rows ++ Q.newRows).map Prod.fst
    rw [List.map_append]
    exact List.mem_append_right _ hv
  by_cases h : v ∈ Q.apply.temporary
  · rw [colour,colour,if_pos h,if_pos (hTemp.mpr h),Q.merge_value_left R H v hUse]
  · have hKey : v ≠ root := fun e => Q.root_not_new (e ▸ hv)
    rw [colour,colour,if_neg h,if_neg (fun he => h (hTemp.mp he)),
      Q.merge_value_left R H v hUse,
      Q.merge_value_left R H _ (Q.apply.parent_used v hUse hKey h)]

theorem merge_new_colour_right (Q R : P.Patch) (H : Compatible Q R)
    (v : V) (hv : v ∈ R.newRows.map Prod.fst) :
    (Q.merge R H).apply.colour v = R.apply.colour v := by
  have hOld : v ∉ P.temporary := fun h => R.fresh_keys v hv (P.temporary_used v h).1
  have hLeft : v ∉ Q.newTemporary := fun h => H.keys v (Q.new_temp_used v h) hv
  have hTemp : v ∈ (Q.merge R H).apply.temporary ↔ v ∈ R.apply.temporary := by
    simp [merge,apply,hOld,hLeft]
  have hUse : v ∈ R.apply.used := by
    change v ∈ (P.rows ++ R.newRows).map Prod.fst
    rw [List.map_append]
    exact List.mem_append_right _ hv
  by_cases h : v ∈ R.apply.temporary
  · rw [colour,colour,if_pos h,if_pos (hTemp.mpr h),Q.merge_value_right R H v hUse]
  · have hKey : v ≠ root := fun e => R.root_not_new (e ▸ hv)
    rw [colour,colour,if_neg h,if_neg (fun he => h (hTemp.mp he)),
      Q.merge_value_right R H v hUse,
      Q.merge_value_right R H _ (R.apply.parent_used v hUse hKey h)]

theorem merge_restored_colour_left (Q R : P.Patch) (H : Compatible Q R)
    (v : V) (hv : v ∈ Q.restore) :
    (Q.merge R H).apply.colour v = Q.apply.colour v := by
  have hPar : parent v ∈ Q.apply.used := by
    change parent v ∈ (P.rows ++ Q.newRows).map Prod.fst
    rw [List.map_append]
    exact Q.restored_parent v hv
  rw [(Q.merge R H).restored_colour (Finset.mem_union_left _ hv),Q.restored_colour hv,
    Q.merge_value_left R H _ hPar]

theorem merge_restored_colour_right (Q R : P.Patch) (H : Compatible Q R)
    (v : V) (hv : v ∈ R.restore) :
    (Q.merge R H).apply.colour v = R.apply.colour v := by
  have hPar : parent v ∈ R.apply.used := by
    change parent v ∈ (P.rows ++ R.newRows).map Prod.fst
    rw [List.map_append]
    exact R.restored_parent v hv
  rw [(Q.merge R H).restored_colour (Finset.mem_union_right _ hv),R.restored_colour hv,
    Q.merge_value_right R H _ hPar]

theorem merge_restored_children (Q R : P.Patch) (H : Compatible Q R) :
    (Q.restoredChildren ++ R.restoredChildren).Perm (Q.merge R H).restoredChildren := by
  let U := (Q.merge R H).restoredChildren
  have hQ : U.filter (fun v => decide (v ∈ Q.restore)) = Q.restoredChildren := by
    simp only [U,restoredChildren,merge,List.filter_filter]
    congr 1
    funext v
    by_cases h : v ∈ Q.restore <;> simp [h]
  have hR : U.filter (fun v => !(decide (v ∈ Q.restore))) = R.restoredChildren := by
    simp only [U,restoredChildren,merge,List.filter_filter]
    congr 1
    funext v
    by_cases h : v ∈ Q.restore
    · have hn : v ∉ R.restore := fun he => Finset.disjoint_left.mp H.restored h he
      simpa [h] using hn
    · simp [h]
  simpa only [hQ,hR] using (List.filter_append_perm (fun v => decide (v ∈ Q.restore)) U)

def support (Q : P.Patch) : List V := Q.restoredChildren ++ Q.newRows.map Prod.fst

theorem support_nodup (Q : P.Patch) : Q.support.Nodup := by
  refine List.nodup_append.mpr ⟨(P.keys_nodup.filter _).filter _,Q.new_keys_nodup,?_⟩
  intro v hv w hw e
  subst w
  have hc : v ∈ P.children := (List.mem_filter.mp hv).1
  exact Q.fresh_keys v hw (List.mem_filter.mp hc).1

theorem mem_restoredChildren (Q : P.Patch) {v : V} :
    v ∈ Q.restoredChildren ↔ v ∈ Q.restore := by
  constructor
  · exact fun hv => of_decide_eq_true (List.mem_filter.mp hv).2
  · intro hv
    obtain ⟨hu,hn⟩ := P.temporary_used v (Q.restore_subset hv)
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu,decide_eq_true hn⟩,decide_eq_true hv⟩

theorem mem_support (Q : P.Patch) {v : V} :
    v ∈ Q.support ↔ v ∈ Q.restore ∨ v ∈ Q.newRows.map Prod.fst := by
  rw [support,List.mem_append,Q.mem_restoredChildren]

theorem merge_support_colours (Q R : P.Patch) (H : Compatible Q R) :
    (((Q.merge R H).support.map (Q.merge R H).apply.colour)).Perm
      (Q.support.map Q.apply.colour ++ R.support.map R.apply.colour) := by
  have hKeys : (Q.merge R H).support.Perm (Q.support ++ R.support) := by
    unfold support
    simp only [merge,List.map_append]
    have hp := (Q.merge_restored_children R H).symm.append_right
      (Q.newRows.map Prod.fst ++ R.newRows.map Prod.fst)
    refine hp.trans ?_
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_append]
    omega
  have hLeft : Q.support.map (Q.merge R H).apply.colour = Q.support.map Q.apply.colour := by
    apply List.map_congr_left
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact Q.merge_restored_colour_left R H v (of_decide_eq_true (List.mem_filter.mp hv).2)
    · exact Q.merge_new_colour_left R H v hv
  have hRight : R.support.map (Q.merge R H).apply.colour = R.support.map R.apply.colour := by
    apply List.map_congr_left
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact Q.merge_restored_colour_right R H v (of_decide_eq_true (List.mem_filter.mp hv).2)
    · exact Q.merge_new_colour_right R H v hv
  simpa only [List.map_append,hLeft,hRight] using hKeys.map (Q.merge R H).apply.colour

end Lax902677Proofs.Compact.PartialRows.Patch

end

/-! ## Compose Patches -/

section

/-! Compose consecutive patches before checking their global colour
balance. A temporary edge introduced by one patch may be restored by the
next. -/

namespace Lax902677Proofs.Compact.PartialRows.Patch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root} (Q : P.Patch) (R : Q.apply.Patch)

theorem used_apply : Q.apply.used = P.used ++ Q.newRows.map Prod.fst := by
  simp [PartialRows.used,apply]

def compose : P.Patch where
  newRows := Q.newRows ++ R.newRows
  restore := Q.restore ∪ (R.restore ∩ P.temporary)
  newTemporary := (Q.newTemporary \ R.restore) ∪ R.newTemporary
  new_keys_nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨Q.new_keys_nodup,R.new_keys_nodup,?_⟩
    intro u hu v hv he
    subst v
    exact R.fresh_keys u hv (by rw [Q.used_apply]; exact List.mem_append_right _ hu)
  new_values_nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨Q.new_values_nodup,R.new_values_nodup,?_⟩
    intro u hu v hv he
    subst v
    exact R.fresh_values u hv (by
      change u ∈ (P.rows ++ Q.newRows).map Prod.snd
      rw [List.map_append]
      exact List.mem_append_right _ hu)
  fresh_keys := by
    intro v hv
    rw [List.map_append] at hv
    rcases List.mem_append.mp hv with h|h
    · exact Q.fresh_keys v h
    · intro he
      exact R.fresh_keys v h (by rw [Q.used_apply]; exact List.mem_append_left _ he)
  fresh_values := by
    intro y hy
    rw [List.map_append] at hy
    rcases List.mem_append.mp hy with h|h
    · exact Q.fresh_values y h
    · intro he
      apply R.fresh_values y h
      change y ∈ (P.rows ++ Q.newRows).map Prod.snd
      rw [List.map_append]
      exact List.mem_append_left _ he
  restore_subset := Finset.union_subset Q.restore_subset Finset.inter_subset_right
  restored_parent := by
    intro v hv
    rw [List.map_append,← List.append_assoc]
    rcases Finset.mem_union.mp hv with h|h
    · exact List.mem_append_left _ (Q.restored_parent v h)
    · simpa only [Q.used_apply] using R.restored_parent v (Finset.mem_inter.mp h).1
  new_temp_used := by
    intro v hv
    rw [List.map_append]
    rcases Finset.mem_union.mp hv with h|h
    · exact List.mem_append_left _ (Q.new_temp_used v (Finset.mem_sdiff.mp h).1)
    · exact List.mem_append_right _ (R.new_temp_used v h)
  new_parent_used := by
    intro v hv hn
    rw [List.map_append] at hv ⊢
    rw [← List.append_assoc]
    rcases List.mem_append.mp hv with hv|hv
    · by_cases hr : v ∈ R.restore
      · simpa only [Q.used_apply] using R.restored_parent v hr
      · have hQ : v ∉ Q.newTemporary := fun h => hn (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨h,hr⟩))
        exact List.mem_append_left _ (Q.new_parent_used v hv hQ)
    · have hR : v ∉ R.newTemporary := fun h => hn (Finset.mem_union_right _ h)
      simpa only [Q.used_apply] using R.new_parent_used v hv hR

theorem compose_rows : (Q.compose R).apply.rows = R.apply.rows := by
  change P.rows ++ (Q.newRows ++ R.newRows) = (P.rows ++ Q.newRows) ++ R.newRows
  exact (List.append_assoc _ _ _).symm

theorem compose_temporary : (Q.compose R).apply.temporary = R.apply.temporary := by
  ext v
  simp only [compose,apply,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem compose_apply : (Q.compose R).apply = R.apply := by
  have hRows := Q.compose_rows R
  have hTemp := Q.compose_temporary R
  cases h₁ : (Q.compose R).apply
  cases h₂ : R.apply
  rw [h₁,h₂] at hRows hTemp
  cases hRows
  cases hTemp
  rfl

end Lax902677Proofs.Compact.PartialRows.Patch

end

/-! ## Patch Transfer -/

section

/-! Keep track of open chain endpoints while several graph patches are
assembled into one neutral closing round. -/

namespace Lax902677Proofs.Compact.PartialRows.Patch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root}

def Transfer (Q : P.Patch) (input output : List ℤ) : Prop :=
  (input ++ Q.support.map Q.apply.colour).Perm
    (Q.restoredChildren.map P.colour ++ Q.newRows.map Prod.snd ++ output)

theorem transfer_merge {Q R : P.Patch} (H : Compatible Q R)
    {input₁ input₂ output₁ output₂ : List ℤ}
    (hQ : Q.Transfer input₁ output₁) (hR : R.Transfer input₂ output₂) :
    (Q.merge R H).Transfer (input₁ ++ input₂) (output₁ ++ output₂) := by
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hQ a
  have h₂ := List.perm_iff_count.mp hR a
  have hNew := List.perm_iff_count.mp (Q.merge_support_colours R H) a
  have hOld := List.perm_iff_count.mp ((Q.merge_restored_children R H).map P.colour) a
  simp only [List.count_append,List.map_append] at h₁ h₂ hNew hOld
  have hVal : (Q.merge R H).newRows.map Prod.snd =
      Q.newRows.map Prod.snd ++ R.newRows.map Prod.snd := List.map_append
  simp only [List.count_append,hVal]
  omega

theorem Transfer.balance {Q : P.Patch} {input output : List ℤ}
    (h : Q.Transfer input output) {missing missing' : ℤ} (hP : P.Balanced missing)
    (hEnds : (missing' :: output).Perm (missing :: input)) : Q.apply.Balanced missing' := by
  apply Q.balance hP
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp h a
  have h₂ := List.perm_iff_count.mp hEnds a
  simp only [List.count_append,List.count_cons,support] at h₁ h₂ ⊢
  omega

theorem transfer_from_lists {Q : P.Patch} {input output rows cols restored : List ℤ}
    (hRows : (Q.newRows.map Prod.snd).Perm rows)
    (hCols : (Q.support.map Q.apply.colour).Perm cols)
    (hRestore : (Q.restoredChildren.map P.colour).Perm restored)
    (hBalance : (input ++ cols).Perm (restored ++ rows ++ output)) :
    Q.Transfer input output :=
  (hCols.append_left input).trans (hBalance.trans ((hRestore.symm.append hRows.symm).append_right output))

theorem transfer_iff_global (Q : P.Patch) (input output : List ℤ) :
    Q.Transfer input output ↔
      (input ++ Q.apply.colours ++ P.rows.map Prod.snd).Perm
        (P.colours ++ Q.apply.rows.map Prod.snd ++ output) := by
  unfold Transfer
  simp only [List.perm_iff_count]
  constructor <;> intro h a
  all_goals
    have hOld := List.perm_iff_count.mp Q.old_colours_split a
    have hNew := List.perm_iff_count.mp Q.new_colours_split a
    have hH := h a
    simp only [List.count_append,Q.values_append,support] at hOld hNew hH ⊢
    omega

theorem transfer_compose {Q : P.Patch} {R : Q.apply.Patch}
    {input₁ input₂ output₁ output₂ : List ℤ}
    (hQ : Q.Transfer input₁ output₁) (hR : R.Transfer input₂ output₂) :
    (Q.compose R).Transfer (input₁ ++ input₂) (output₁ ++ output₂) := by
  rw [transfer_iff_global] at hQ hR ⊢
  rw [Q.compose_apply R]
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hQ a
  have h₂ := List.perm_iff_count.mp hR a
  simp only [List.count_append] at h₁ h₂ ⊢
  omega

theorem balanced_transfer {Q : P.Patch} {missing : ℤ}
    (h₁ : P.Balanced missing) (h₂ : Q.apply.Balanced missing) :
    Q.Transfer [] [] := by
  rw [transfer_iff_global]
  apply List.perm_iff_count.mpr
  intro a
  have h := List.perm_iff_count.mp h₁ a
  have h' := List.perm_iff_count.mp h₂ a
  simp only [List.count_append,List.count_cons,List.nil_append,List.append_nil] at h h' ⊢
  omega

end Lax902677Proofs.Compact.PartialRows.Patch

end
