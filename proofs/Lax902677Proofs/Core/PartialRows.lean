import Lax902677Proofs.RootedCertificates
import Lax902677Proofs.RootedOrientation
import Lax902677Proofs.RootedRowAssignment
import Mathlib.Tactic

/-! ## Parent Certificate -/

section

/-! An arithmetic parent-row certificate yields the exact integer graph
labelling needed before the final hub-leaf rotations. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [Finite V] {G : SimpleGraph V} {root : V}

theorem integer_of_parent_permutation (hG : G.IsTree) (O : RootedOrientation G root)
    (label : V → ℤ) (hZero : label root = 0) (vertices : List V)
    (children : List {v : V // v ≠ root}) (missing : ℤ)
    (hCover : ∀ v, v ∈ vertices) (hChildren : ∀ v, v ∈ children)
    (hNodup : (vertices.map label).Nodup)
    (hBalance : (missing :: children.map (fun v => label v.val+label (O.parent v))).Perm
      (vertices.map label)) :
    Function.Injective label ∧ IsRootedIntegerLabelling G root label ∧
      missing ∈ Set.range label ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {missing} := by
  let edges := children.map O.edgeFromChild
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    obtain ⟨v,hv⟩ := (O.edgeEquiv hG).surjective e
    exact List.mem_map.mpr ⟨v,hChildren v,hv⟩
  have hColours : edges.map (fun e => edgeSum label e.val) =
      children.map (fun v => label v.val+label (O.parent v)) := by
    rw [List.map_map]
    rfl
  have hPerm : (missing :: edges.map (fun e => edgeSum label e.val)).Perm
      (vertices.map label) := hColours ▸ hBalance
  obtain ⟨hInj,hLab,hMissing,hGap⟩ := rootedInteger_of_colour_permutation root label hZero
    vertices edges missing hCover hEdges hNodup hPerm
  refine ⟨hInj,hLab,hMissing,?_⟩
  ext x
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨?_,hGap e.val e.property⟩
    obtain ⟨v,_,he⟩ := List.mem_map.mp (hPerm.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hEdges e,rfl⟩)))
    exact ⟨v,he⟩
  · rintro ⟨⟨v,rfl⟩,hne⟩
    have hx := hPerm.mem_iff.mpr (List.mem_map.mpr ⟨v,hCover v,rfl⟩)
    have h := (List.mem_cons.mp hx).resolve_left hne
    obtain ⟨e,_,he⟩ := List.mem_map.mp h
    exact ⟨e,he⟩

end Lax902677Proofs.Compact

end

/-! ## Patch Balance -/

section

/-! Glue local repairs and restored temporary edges by counting their colours
with multiplicity. -/

namespace Lax902677Proofs.Compact

/-- A local patch replaces the colours on old edges in its support and
introduces new edges. The patch may also change the missing label. -/
theorem replace_colours_balance {A : Type*} [DecidableEq A] (miss oldMiss : A)
    (oldRows newRows unchanged oldColours patchColours : List A)
    (hOld : (oldMiss :: unchanged ++ oldColours).Perm oldRows)
    (hPatch : (miss :: patchColours).Perm (oldMiss :: oldColours ++ newRows)) :
    (miss :: unchanged ++ patchColours).Perm (oldRows ++ newRows) := by
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hOld a
  have h₂ := List.perm_iff_count.mp hPatch a
  simp only [List.count_cons,List.count_append] at h₁ h₂ ⊢
  omega

/-- Every current discrepancy can be handled by one repair. The original
labels and fixed-edge colours are given separately, with shared sites
listed among unchanged colours. -/
theorem repair_requests_balance {A : Type*} [DecidableEq A]
    (oldRows newRows unchanged requestRows requestColours repairColours : List A)
    (hRows : oldRows.Perm (unchanged ++ requestRows))
    (hRepairs : (requestColours ++ repairColours).Perm (requestRows ++ newRows)) :
    (unchanged ++ requestColours ++ repairColours).Perm (oldRows ++ newRows) := by
  exact (List.Perm.of_eq (List.append_assoc _ _ _)).trans
    ((hRepairs.append_left unchanged).trans
      ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans (hRows.symm.append_right _)))

end Lax902677Proofs.Compact

end

/-! ## Partial Rows -/

section

/-! A partial parent labelling can carry temporary edges to zero and
restore them as part of a fresh patch. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V]

structure PartialRows (parent : V → V) (root : V) where
  rows : List (V × ℤ)
  temporary : Finset V
  keys_nodup : (rows.map Prod.fst).Nodup
  values_nodup : (rows.map Prod.snd).Nodup
  root_row : (root,0) ∈ rows
  temporary_used : ∀ v ∈ temporary, v ∈ rows.map Prod.fst ∧ v ≠ root
  parent_used : ∀ v ∈ rows.map Prod.fst, v ≠ root → v ∉ temporary → parent v ∈ rows.map Prod.fst

namespace PartialRows

variable {parent : V → V} {root : V}

def used (P : PartialRows parent root) : List V := P.rows.map Prod.fst

def children (P : PartialRows parent root) : List V := P.used.filter (fun v => decide (v ≠ root))

def value (P : PartialRows parent root) (v : V) : ℤ := rowLabel P.rows v

def colour (P : PartialRows parent root) (v : V) : ℤ :=
  if v ∈ P.temporary then P.value v else P.value v + P.value (parent v)

def colours (P : PartialRows parent root) : List ℤ := P.children.map P.colour

def Balanced (P : PartialRows parent root) (missing : ℤ) : Prop :=
  (missing :: P.colours).Perm (P.rows.map Prod.snd)

theorem root_value (P : PartialRows parent root) : P.value root = 0 :=
  rowLabel_of_mem P.keys_nodup P.root_row

theorem root_used (P : PartialRows parent root) : root ∈ P.used :=
  List.mem_map.mpr ⟨(root,0),P.root_row,rfl⟩

theorem value_mem_rows (P : PartialRows parent root) {v : V} (h : v ∈ P.used) :
    P.value v ∈ P.rows.map Prod.snd := by
  rw [← map_rowLabel P.keys_nodup]
  exact List.mem_map_of_mem h

theorem value_injective_on_used (P : PartialRows parent root) {u v : V}
    (hu : u ∈ P.used) (hv : v ∈ P.used) (he : P.value u = P.value v) : u = v := by
  have h : (P.used.map P.value).Nodup := by
    change ((P.rows.map Prod.fst).map (rowLabel P.rows)).Nodup
    rw [map_rowLabel P.keys_nodup]
    exact P.values_nodup
  exact List.inj_on_of_nodup_map h hu hv he

theorem value_nonzero_of_ne_root (P : PartialRows parent root) {v : V}
    (hv : v ∈ P.used) (hNe : v ≠ root) : P.value v ≠ 0 := by
  rw [← P.root_value]
  exact fun he => hNe (P.value_injective_on_used hv P.root_used he)

/-- Initially regard every fixed nonroot vertex as a temporary child of the
root. Actual fixed edges can subsequently be restored by repair patches. -/
def start (parent : V → V) (root : V) (rows : List (V × ℤ))
    (hKeys : (rows.map Prod.fst).Nodup) (hVals : (rows.map Prod.snd).Nodup)
    (hRoot : (root,0) ∈ rows) : PartialRows parent root where
  rows := rows
  temporary := (rows.map Prod.fst).toFinset.erase root
  keys_nodup := hKeys
  values_nodup := hVals
  root_row := hRoot
  temporary_used := fun _ hv => ⟨List.mem_toFinset.mp (Finset.mem_erase.mp hv).2,
    (Finset.mem_erase.mp hv).1⟩
  parent_used := fun v hv hNe hNone =>
    (hNone (Finset.mem_erase.mpr ⟨hNe,List.mem_toFinset.mpr hv⟩)).elim

theorem start_balanced (parent : V → V) (root : V) (rows : List (V × ℤ))
    (hKeys : (rows.map Prod.fst).Nodup) (hVals : (rows.map Prod.snd).Nodup)
    (hRoot : (root,0) ∈ rows) : (start parent root rows hKeys hVals hRoot).Balanced 0 := by
  let P := start parent root rows hKeys hVals hRoot
  have hFiltered : P.used.filter (fun v => decide (v = root)) = [root] := by
    let filtered := P.used.filter (fun v => decide (v = root))
    have hSet : filtered.toFinset = {root} := by
      ext v
      simp only [filtered,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_singleton]
      exact ⟨And.right,fun e => ⟨e.symm ▸ P.root_used,e⟩⟩
    have hFilteredN : filtered.Nodup := P.keys_nodup.filter _
    have hLen : filtered.length = 1 := by
      rw [← List.toFinset_card_of_nodup hFilteredN,hSet,Finset.card_singleton]
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp hLen
    have hMem : v ∈ filtered.toFinset := List.mem_toFinset.mpr (by simp [hv])
    have hEq : v = root := Finset.mem_singleton.mp (hSet ▸ hMem)
    exact hv.trans (congrArg (fun x => [x]) hEq)
  have hOrder : (root :: P.children).Perm P.used := by
    have h := List.filter_append_perm (fun v => decide (v = root)) P.used
    simpa [hFiltered,children] using h
  have hColour : P.colours = P.children.map P.value := by
    unfold colours
    apply List.map_congr_left
    intro v hv
    obtain ⟨hu,hn⟩ := List.mem_filter.mp hv
    have hTemp : v ∈ P.temporary := Finset.mem_erase.mpr ⟨of_decide_eq_true hn,List.mem_toFinset.mpr hu⟩
    simp [colour,hTemp]
  have h := hOrder.map P.value
  rw [List.map_cons,P.root_value,← hColour] at h
  change (0 :: P.colours).Perm ((P.rows.map Prod.fst).map (rowLabel P.rows)) at h
  rw [map_rowLabel P.keys_nodup] at h
  exact h

structure Patch (P : PartialRows parent root) where
  newRows : List (V × ℤ)
  restore : Finset V
  newTemporary : Finset V
  new_keys_nodup : (newRows.map Prod.fst).Nodup
  new_values_nodup : (newRows.map Prod.snd).Nodup
  fresh_keys : ∀ v ∈ newRows.map Prod.fst, v ∉ P.used
  fresh_values : ∀ v ∈ newRows.map Prod.snd, v ∉ P.rows.map Prod.snd
  restore_subset : restore ⊆ P.temporary
  restored_parent : ∀ v ∈ restore, parent v ∈ P.used ++ newRows.map Prod.fst
  new_temp_used : ∀ v ∈ newTemporary, v ∈ newRows.map Prod.fst
  new_parent_used : ∀ v ∈ newRows.map Prod.fst, v ∉ newTemporary →
    parent v ∈ P.used ++ newRows.map Prod.fst

namespace Patch

variable {P : PartialRows parent root} (Q : P.Patch)

theorem root_not_new : root ∉ Q.newRows.map Prod.fst :=
  fun h => Q.fresh_keys _ h P.root_used

def apply : PartialRows parent root where
  rows := P.rows ++ Q.newRows
  temporary := (P.temporary \ Q.restore) ∪ Q.newTemporary
  keys_nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨P.keys_nodup,Q.new_keys_nodup,
      fun _ hu _ hv he => Q.fresh_keys _ hv (he ▸ hu)⟩
  values_nodup := by
    rw [List.map_append]
    exact List.nodup_append.mpr ⟨P.values_nodup,Q.new_values_nodup,
      fun _ hu _ hv he => Q.fresh_values _ hv (he ▸ hu)⟩
  root_row := List.mem_append_left _ P.root_row
  temporary_used := by
    intro v hv
    rw [List.map_append]
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨hm,hn⟩ := P.temporary_used v (Finset.mem_sdiff.mp h).1
      exact ⟨List.mem_append_left _ hm,hn⟩
    · have hn := Q.new_temp_used v h
      exact ⟨List.mem_append_right _ hn,fun h => Q.root_not_new (h ▸ hn)⟩
  parent_used := by
    intro v hv hn hTemp
    rw [List.map_append] at hv ⊢
    rcases List.mem_append.mp hv with hv | hv
    · by_cases h : v ∈ Q.restore
      · exact Q.restored_parent v h
      · have hOld : v ∉ P.temporary := fun h => hTemp (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨h,‹v ∉ Q.restore›⟩))
        exact List.mem_append_left _ (P.parent_used v hv hn hOld)
    · exact Q.new_parent_used v hv (fun h => hTemp (Finset.mem_union_right _ h))

theorem value_kept (v : V) (hv : v ∈ P.used) : Q.apply.value v = P.value v := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact (rowLabel_of_mem Q.apply.keys_nodup (List.mem_append_left Q.newRows hr)).trans
    (rowLabel_of_mem P.keys_nodup hr).symm

theorem value_added (v : V) (a : ℤ) (h : (v,a) ∈ Q.newRows) : Q.apply.value v = a :=
  rowLabel_of_mem Q.apply.keys_nodup (List.mem_append_right P.rows h)

theorem used_append : Q.apply.used = P.used ++ Q.newRows.map Prod.fst := by
  simp [used,apply]

theorem values_append :
    Q.apply.rows.map Prod.snd = P.rows.map Prod.snd ++ Q.newRows.map Prod.snd := by
  simp [apply]

theorem strict_minimum_kept {r : V} {m : ℤ}
    (hOld : ∀ v ∈ P.used, v ≠ r → m < P.value v)
    (hNew : ∀ y ∈ Q.newRows.map Prod.snd, m < y) :
    ∀ v ∈ Q.apply.used, v ≠ r → m < Q.apply.value v := by
  intro v hv hn
  rw [Q.used_append] at hv
  rcases List.mem_append.mp hv with hv|hv
  · rw [Q.value_kept v hv]
    exact hOld v hv hn
  · obtain ⟨⟨u,y⟩,hRow,he⟩ := List.mem_map.mp hv
    change u = v at he
    subst u
    rw [Q.value_added v y hRow]
    exact hNew y (List.mem_map.mpr ⟨_,hRow,rfl⟩)

theorem restored_colour {v : V} (hv : v ∈ Q.restore) :
    Q.apply.colour v = P.value v+Q.apply.value (parent v) := by
  have hUsed := (P.temporary_used v (Q.restore_subset hv)).1
  have hNewTemp : v ∉ Q.newTemporary := fun h => Q.fresh_keys v (Q.new_temp_used v h) hUsed
  have hTemp : v ∉ Q.apply.temporary := by simp [apply,hv,hNewTemp]
  rw [colour,if_neg hTemp,Q.value_kept v hUsed]

theorem new_actual_colour {v : V} (hv : v ∈ Q.newRows.map Prod.fst) (hn : v ∉ Q.newTemporary) :
    Q.apply.colour v = Q.apply.value v+Q.apply.value (parent v) := by
  have hOldTemp : v ∉ P.temporary :=
    fun h => Q.fresh_keys v hv (P.temporary_used v h).1
  simp [colour,apply,hOldTemp,hn]

theorem new_temporary_colour {v : V} (hv : v ∈ Q.newTemporary) :
    Q.apply.colour v = Q.apply.value v := by
  simp [colour,apply,hv]

theorem unchanged_colour {v : V} (hv : v ∈ P.children) (h : v ∉ Q.restore) :
    Q.apply.colour v = P.colour v := by
  obtain ⟨hUsed,hNe⟩ := List.mem_filter.mp hv
  have hNe' := of_decide_eq_true hNe
  have hNewTemp : v ∉ Q.newTemporary := fun e => Q.fresh_keys v (Q.new_temp_used v e) hUsed
  have hTemp : v ∈ Q.apply.temporary ↔ v ∈ P.temporary := by simp [apply,h,hNewTemp]
  by_cases hOld : v ∈ P.temporary
  · rw [colour,colour,if_pos (hTemp.mpr hOld),if_pos hOld,Q.value_kept v hUsed]
  · rw [colour,colour,if_neg (fun he => hOld (hTemp.mp he)),if_neg hOld,
      Q.value_kept v hUsed,Q.value_kept _ (P.parent_used v hUsed hNe' hOld)]

def keptChildren (Q : P.Patch) : List V := P.children.filter (fun v => decide (v ∉ Q.restore))
def restoredChildren (Q : P.Patch) : List V := P.children.filter (fun v => decide (v ∈ Q.restore))

theorem restoredChildren_singleton {v : V} (h : Q.restore = {v}) :
    Q.restoredChildren = [v] := by
  have hv := P.temporary_used v (Q.restore_subset (h.symm ▸ Finset.mem_singleton_self v))
  have hSet : Q.restoredChildren.toFinset = {v} := by
    ext w
    simp only [restoredChildren,children,List.mem_toFinset,List.mem_filter,
      h,Finset.mem_singleton,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun e => e.symm ▸ ⟨hv,rfl⟩⟩
  have hn : Q.restoredChildren.Nodup := (P.keys_nodup.filter _).filter _
  have hLen : Q.restoredChildren.length = 1 := by
    rw [← List.toFinset_card_of_nodup hn,hSet,Finset.card_singleton]
  obtain ⟨w,he⟩ := List.length_eq_one_iff.mp hLen
  have hw : w ∈ Q.restoredChildren.toFinset := List.mem_toFinset.mpr (by simp [he])
  exact he.trans (congrArg (fun x => [x]) (Finset.mem_singleton.mp (hSet ▸ hw)))

theorem children_split :
    (Q.keptChildren ++ Q.restoredChildren).Perm P.children := by
  simpa [keptChildren,restoredChildren] using
    (List.filter_append_perm (fun v => decide (v ∉ Q.restore)) P.children)

theorem added_children : Q.apply.children = P.children ++ Q.newRows.map Prod.fst := by
  simp only [children,used,apply,List.map_append,List.filter_append]
  congr 1
  apply List.filter_eq_self.mpr
  intro v hv
  exact decide_eq_true (fun e => Q.root_not_new (e ▸ hv))

theorem old_colours_split :
    ((Q.keptChildren.map P.colour) ++ Q.restoredChildren.map P.colour).Perm P.colours := by
  simpa only [List.map_append,colours] using Q.children_split.map P.colour

theorem new_colours_split :
    ((Q.keptChildren.map P.colour) ++
      ((Q.restoredChildren ++ Q.newRows.map Prod.fst).map Q.apply.colour)).Perm Q.apply.colours := by
  have h :
      Q.keptChildren.map Q.apply.colour = Q.keptChildren.map P.colour := by
    apply List.map_congr_left
    intro v hv
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hv
    exact Q.unchanged_colour hm (of_decide_eq_true hn)
  have hp := (Q.children_split.append_right (Q.newRows.map Prod.fst)).map Q.apply.colour
  simpa only [List.append_assoc,List.map_append,h,colours,Q.added_children] using hp

theorem balance {missing missing' : ℤ} (hP : P.Balanced missing)
    (hPatch : (missing' :: (Q.restoredChildren ++ Q.newRows.map Prod.fst).map Q.apply.colour).Perm
      (missing :: Q.restoredChildren.map P.colour ++ Q.newRows.map Prod.snd)) :
    Q.apply.Balanced missing' := by
  have hOld : (missing :: Q.keptChildren.map P.colour ++ Q.restoredChildren.map P.colour).Perm
      (P.rows.map Prod.snd) := (Q.old_colours_split.cons _).trans hP
  have h := replace_colours_balance missing' missing _ _ _ _ _ hOld hPatch
  have hFinal := (Q.new_colours_split.cons missing').symm.trans h
  simpa only [Balanced,apply,List.map_append] using hFinal

end Patch

theorem to_integer_labelling {G : SimpleGraph V} [Finite V] (hG : G.IsTree)
    (O : RootedOrientation G root) (P : PartialRows parent root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hFull : ∀ v, v ∈ P.used) (hTemp : P.temporary = ∅)
    {missing : ℤ} (hBalanced : P.Balanced missing) :
    Function.Injective P.value ∧ IsRootedIntegerLabelling G root P.value ∧
      missing ∈ Set.range P.value ∧
      Set.range (fun e : G.edgeSet => edgeSum P.value e.val) = Set.range P.value \ {missing} := by
  let nonroot (v : {v // v ∈ P.children}) : v.val ≠ root := by
    have hv : v.val ∈ P.used.filter (fun w : V => decide (w ≠ root)) := v.property
    exact of_decide_eq_true (List.mem_filter.mp hv).2
  let children : List {v : V // v ≠ root} :=
    P.children.attach.map (fun v => ⟨v.val, nonroot v⟩)
  have hChildAll (v : {v : V // v ≠ root}) : v ∈ children := by
    have hv : v.val ∈ P.children := List.mem_filter.mpr ⟨hFull v.val,decide_eq_true v.property⟩
    exact List.mem_map.mpr ⟨⟨v.val,hv⟩,List.mem_attach _ _,Subtype.ext rfl⟩
  have hColour : children.map (fun v => P.value v.val+P.value (O.parent v)) = P.colours := by
    have hMap : children.map Subtype.val = P.children := by simp [children,List.map_map]
    rw [colours,← hMap]
    conv_rhs => rw [List.map_map]
    apply List.map_congr_left
    intro v _
    simp [colour,hTemp,hParent]
  have hVal : P.used.map P.value = P.rows.map Prod.snd := map_rowLabel P.keys_nodup
  apply integer_of_parent_permutation hG O P.value P.root_value P.used children missing hFull hChildAll
  · rw [hVal]
    exact P.values_nodup
  · rw [hColour,hVal]
    exact hBalanced

end PartialRows

end Lax902677Proofs.Compact

end
