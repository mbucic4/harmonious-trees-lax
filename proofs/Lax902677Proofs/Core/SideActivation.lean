import Lax902677Proofs.Core.PatchTransfer
import Lax902677Proofs.Core.SideEndpoints

/-! ## Side Graph -/

section

/-! The neutral side-path assignment uses the real incoming edges of the
three path segments and their first internal vertices' children. -/

namespace Lax902677Proofs.Compact.SidePaths

variable {V : Type*}

structure Place (parent : V → V) (c : ℕ) where
  upper : Fin 3 → V
  first : Fin 3 → V
  children : Fin 3 → ℕ → V
  lower : Fin 3 → V
  first_parent : ∀ i, parent (first i) = upper i
  children_parent : ∀ i j, j < c → parent (children i j) = first i
  lower_parent : ∀ i, parent (lower i) = children i (c-1)

def Place.vertices {parent : V → V} {c : ℕ} (P : Place parent c) : List V :=
  threeLists (fun i => P.first i :: P.lower i :: (List.range c).map (P.children i))

theorem Place.colours_balanced {parent : V → V} {c : ℕ} (P : Place parent c)
    (hc : 0 < c) (label : V → ℤ) (a b x : ℤ)
    (hp : ∀ i, label (P.upper i) = p a b i) (hq : ∀ i, label (P.lower i) = q c a b i)
    (hu : ∀ i, label (P.first i) = u a b x i)
    (hy : ∀ i j, j < c → label (P.children i j) = y c a b x i (j+1)) :
    (threeLists (fun i =>
      [label (parent (P.first i))+label (P.first i)] ++
        (List.range c).map (fun j => label (parent (P.children i j))+label (P.children i j)) ++
        [label (parent (P.lower i))+label (P.lower i)])).Perm
      (P.vertices.map label) := by
  have hC : (c-1)+1 = c := by omega
  have he (i : Fin 3) :
      (List.range c).map (fun j => label (parent (P.children i j))+label (P.children i j)) =
        childColours c a b x i := by
    apply List.map_congr_left
    intro j hj
    rw [P.children_parent i j (List.mem_range.mp hj),hu,hy i j (List.mem_range.mp hj)]
  have hV (i : Fin 3) :
      ((List.range c).map (P.children i)).map label = childLabels c a b x i := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    exact hy i j (List.mem_range.mp hj)
  simp only [Place.vertices,threeLists,List.map_append,List.map_cons,List.map_nil,
    P.first_parent,P.lower_parent,hp,hq,hu,hy _ _ (by omega : c-1 < c),hC,he,hV]
  exact neutral c a b x

end Lax902677Proofs.Compact.SidePaths

end

/-! ## Side Activation -/

section

/-! Activate a triple of side paths as a neutral graph patch, restoring its
three temporary lower endpoints. -/

namespace Lax902677Proofs.Compact.SidePaths.Place

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {c : ℕ}

def newVertices (P : Place parent c) : List V :=
  threeLists (fun i => P.first i :: (List.range c).map (P.children i))

def lowerVertices (P : Place parent c) : List V := List.ofFn P.lower

def sideRows (P : Place parent c) (a b x : ℤ) : List (V × ℤ) :=
  threeLists (fun i => (P.first i,u a b x i) :: (List.range c).map (fun j =>
    (P.children i j,y c a b x i (j+1))))

def colourOrder (P : Place parent c) : List V :=
  threeLists (fun i => P.first i :: (List.range c).map (P.children i) ++ [P.lower i])

private theorem mem_threeLists {U : Type*} {L : Fin 3 → List U} {v : U} :
    v ∈ threeLists L ↔ ∃ i : Fin 3, v ∈ L i := by
  simp only [threeLists,List.mem_append]
  exact ⟨fun h => match h with
    | .inl (.inl h) => ⟨0,h⟩
    | .inl (.inr h) => ⟨1,h⟩
    | .inr h => ⟨2,h⟩, by rintro ⟨i,h⟩; fin_cases i <;> tauto⟩

private theorem colourOrder_perm (P : Place parent c) :
    P.colourOrder.Perm (P.lowerVertices ++ P.newVertices) := by
  apply List.perm_iff_count.mpr
  intro v
  simp only [colourOrder,lowerVertices,newVertices,threeLists,List.ofFn_succ,List.ofFn_zero,
    List.count_append,List.count_cons,List.count_nil,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  omega

private theorem vertices_perm (P : Place parent c) :
    P.vertices.Perm (P.lowerVertices ++ P.newVertices) := by
  apply List.perm_iff_count.mpr
  intro v
  simp only [Place.vertices,lowerVertices,newVertices,threeLists,List.ofFn_succ,List.ofFn_zero,
    List.count_append,List.count_cons,List.count_nil,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  omega

theorem row_keys (P : Place parent c) (a b x : ℤ) :
    (P.sideRows a b x).map Prod.fst = P.newVertices := by
  simp [sideRows,newVertices,threeLists,List.map_append,List.map_map,Function.comp_def]

theorem sideRows_child_mem (P : Place parent c) (a b x : ℤ) (i : Fin 3) (j : Fin c) :
    (P.children i j,y c a b x i (j.val+1)) ∈ P.sideRows a b x :=
  mem_threeLists.mpr
    ⟨i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr j.isLt,rfl⟩)⟩

theorem sideRows_first_mem (P : Place parent c) (a b x : ℤ) (i : Fin 3) :
    (P.first i,u a b x i) ∈ P.sideRows a b x :=
  mem_threeLists.mpr ⟨i,List.mem_cons_self⟩

theorem sideRows_classify (P : Place parent c) (a b x : ℤ) {r : V × ℤ}
    (h : r ∈ P.sideRows a b x) :
    (∃ i, r = (P.first i,u a b x i)) ∨
      (∃ i, ∃ j : Fin c, r = (P.children i j,y c a b x i (j.val+1))) := by
  obtain ⟨i,h⟩ := mem_threeLists.mp h
  rcases List.mem_cons.mp h with h|h
  · exact Or.inl ⟨i,h⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨i,⟨j,List.mem_range.mp hj⟩,rfl⟩

theorem activate (P : Place parent c) (old : PartialRows parent root)
    (hc : 0 < c) (a b x : ℤ)
    (hUp : ∀ i, P.upper i ∈ old.used ∧ old.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ old.temporary ∧ old.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup)
    (hKeyN : P.newVertices.Nodup) (hKeyFresh : ∀ v ∈ P.newVertices, v ∉ old.used)
    (hValN : ((P.sideRows a b x).map Prod.snd).Nodup)
    (hValFresh : ∀ y ∈ (P.sideRows a b x).map Prod.snd, y ∉ old.rows.map Prod.snd) :
    ∃ Q : old.Patch, Q.newRows = P.sideRows a b x ∧ Q.restore = P.lowerVertices.toFinset ∧
      Q.newTemporary = ∅ ∧ Q.Transfer [] [] := by
  classical
  let L := P.sideRows a b x
  have hKeys : L.map Prod.fst = P.newVertices := P.row_keys a b x
  have hChildUsed (i : Fin 3) {j : ℕ} (hj : j < c) : P.children i j ∈ P.newVertices :=
    mem_threeLists.mpr ⟨i,List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hj))⟩
  have hFirstUsed (i : Fin 3) : P.first i ∈ P.newVertices :=
    mem_threeLists.mpr ⟨i,List.mem_cons_self⟩
  have hLowUsed (i : Fin 3) : P.lower i ∈ P.lowerVertices := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hLast : c-1 < c := by omega
  let Q : old.Patch := ⟨L,P.lowerVertices.toFinset,∅,hKeys.symm ▸ hKeyN,hValN,
    fun v hv => hKeyFresh v (hKeys ▸ hv),hValFresh,
    fun v hv => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
      exact (hLow i).1,
    fun v hv => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
      rw [P.lower_parent,hKeys]
      exact List.mem_append_right _ (hChildUsed i hLast),
    fun v hv => (Finset.notMem_empty v hv).elim,
    fun v hv _ => by
      rw [hKeys] at hv ⊢
      obtain ⟨i,hi⟩ := mem_threeLists.mp hv
      rcases List.mem_cons.mp hi with rfl|hi
      · rw [P.first_parent]
        exact List.mem_append_left _ (hUp i).1
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
        rw [P.children_parent i j (List.mem_range.mp hj)]
        exact List.mem_append_right _ (hFirstUsed i)⟩
  have hLowerPerm : Q.restoredChildren.Perm P.lowerVertices := by
    apply (List.perm_ext_iff_of_nodup ((old.keys_nodup.filter _).filter _) hLowN).mpr
    intro v
    exact Q.mem_restoredChildren.trans List.mem_toFinset
  have hSup : Q.support.Perm P.colourOrder := by
    change (Q.restoredChildren ++ L.map Prod.fst).Perm P.colourOrder
    rw [hKeys]
    exact (hLowerPerm.append_right _).trans P.colourOrder_perm.symm
  have hNewValue (v : V) (y : ℤ) (h : (v,y) ∈ L) : Q.apply.value v = y :=
    Q.value_added v y h
  have hFirst (i : Fin 3) : Q.apply.value (P.first i) = u a b x i :=
    hNewValue _ _ (mem_threeLists.mpr ⟨i,List.mem_cons_self⟩)
  have hChild (i : Fin 3) (j : ℕ) (hj : j < c) :
      Q.apply.value (P.children i j) = y c a b x i (j+1) :=
    hNewValue _ _ (mem_threeLists.mpr
      ⟨i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)⟩)
  have hLower (i : Fin 3) : Q.apply.value (P.lower i) = q c a b i :=
    (Q.value_kept _ (old.temporary_used _ (hLow i).1).1).trans (hLow i).2
  have hUpper (i : Fin 3) : Q.apply.value (P.upper i) = p a b i :=
    (Q.value_kept _ (hUp i).1).trans (hUp i).2
  have hAct (v : V) (hv : v ∈ Q.support) : Q.apply.colour v =
      Q.apply.value (parent v)+Q.apply.value v := by
    rcases Q.mem_support.mp hv with hv|hv
    · rw [Q.restored_colour hv,Q.value_kept v (old.temporary_used v (Q.restore_subset hv)).1,add_comm]
    · rw [Q.new_actual_colour hv (Finset.notMem_empty _),add_comm]
  have hAct' : P.colourOrder.map Q.apply.colour =
      P.colourOrder.map (fun v => Q.apply.value (parent v)+Q.apply.value v) :=
    List.map_congr_left (fun v hv => hAct v (hSup.mem_iff.mpr hv))
  have hCols := P.colours_balanced hc Q.apply.value a b x hUpper hLower hFirst hChild
  have hCols' :
      (P.colourOrder.map (fun v => Q.apply.value (parent v)+Q.apply.value v)).Perm
        (P.vertices.map Q.apply.value) := by
    simpa [colourOrder,threeLists,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
      using hCols
  have hLCols : (Q.restoredChildren.map old.colour).Perm (P.lowerVertices.map Q.apply.value) := by
    have hKeep : Q.restoredChildren.map old.colour = Q.restoredChildren.map Q.apply.value := by
      apply List.map_congr_left
      intro v hv
      have ht := Q.restore_subset (Q.mem_restoredChildren.mp hv)
      rw [PartialRows.colour,if_pos ht,Q.value_kept v (old.temporary_used _ ht).1]
    rw [hKeep]
    exact hLowerPerm.map _
  have hR : (L.map Prod.fst).map Q.apply.value = L.map Prod.snd := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨v,y⟩ hv
    exact Q.value_added v y hv
  refine ⟨Q,rfl,rfl,rfl,?_⟩
  change ([] ++ Q.support.map Q.apply.colour).Perm
    (Q.restoredChildren.map old.colour ++ L.map Prod.snd ++ [])
  simp only [List.nil_append,List.append_nil]
  have hFinal := P.vertices_perm.map Q.apply.value
  rw [List.map_append,← hKeys,hR] at hFinal
  exact (hSup.map _).trans ((List.Perm.of_eq hAct').trans
    (hCols'.trans (hFinal.trans (hLCols.symm.append_right _))))

end Lax902677Proofs.Compact.SidePaths.Place

end
