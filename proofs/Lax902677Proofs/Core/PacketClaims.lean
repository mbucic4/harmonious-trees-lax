import Lax902677Proofs.Core.ArrowPatch
import Lax902677Proofs.Core.OrdinaryCycles
import Lax902677Proofs.Core.PartialRows
import Lax902677Proofs.Core.PreparedRepair
import Lax902677Proofs.RankedLabelling

/-! ## Heavy Request -/

section

/-! The unmatched heavy leaves form one forward chain and therefore need
only one repair request. -/

namespace Lax902677Proofs.Compact

open RootedChains

theorem positive_trace_strict (w : ℤ) (shifts : List ℤ)
    (hPos : ∀ d ∈ shifts, 0 < d) :
    (labels Int.add w shifts ++ [output Int.add w shifts]).Pairwise (· < ·) := by
  have hBound (start : ℤ) (ds : List ℤ) (hd : ∀ d ∈ ds, 0 < d) :
      ∀ a ∈ labels Int.add start ds ++ [output Int.add start ds], start ≤ a := by
    induction ds generalizing start with
    | nil => simp [labels,output]
    | cons d tail ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact le_rfl
      · have hb := ih (start+d) (fun e he => hd _ (List.mem_cons_of_mem _ he)) a ha
        have hD := hd d List.mem_cons_self
        omega
  induction shifts generalizing w with
  | nil => simp [labels,output]
  | cons d tail ih =>
    change (w :: (labels Int.add (w+d) tail ++ [output Int.add (w+d) tail])).Pairwise (· < ·)
    rw [List.pairwise_cons]
    have ht : ∀ e ∈ tail, 0 < e := fun e he => hPos _ (List.mem_cons_of_mem _ he)
    refine ⟨fun a ha => ?_,ih (w+d) ht⟩
    have hb := hBound (w+d) tail ht a ha
    have hd := hPos d List.mem_cons_self
    omega

theorem positive_forward_rows (w : ℤ) {shifts : List ℤ} (hPos : ∀ d ∈ shifts, 0 < d) :
    (labels Int.add w shifts).Nodup ∧
    (∀ y ∈ labels Int.add w shifts, w ≤ y ∧ y < output Int.add w shifts) := by
  have h := positive_trace_strict w shifts hPos
  obtain ⟨hRows,_,hCross⟩ := List.pairwise_append.mp h
  refine ⟨hRows.imp (fun h => ne_of_lt h),?_⟩
  intro y hy
  refine ⟨?_,hCross y hy _ (by simp)⟩
  cases shifts with
  | nil => simp [labels] at hy
  | cons d tail =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hRows).1 y hy).le

theorem integer_chain_output (w : ℤ) (steps : List ℤ) :
    output Int.add w steps = w+steps.sum := by
  induction steps generalizing w with
  | nil => simp [output]
  | cons d rest ih => simp [output,ih,add_assoc]

namespace PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem prepare_unmatched_heavy_chain (P : PartialRows parent root) (keys : List V)
    (hKeys : keys.Nodup) (hFresh : ∀ v ∈ keys, v ∉ P.used)
    (hParent : ∀ v ∈ keys, parent v ∈ P.used)
    (shifts : List ℤ) (hShifts : (keys.map (P.value ∘ parent)).Perm shifts)
    (hPos : ∀ d ∈ shifts, 0 < d) {upper missing : ℤ}
    (hUpper : ∀ y ∈ P.rows.map Prod.snd, y ≤ upper) (hP : P.Balanced missing) :
    let z := upper+1
    let Y := output Int.add z shifts
    ∃ Q : P.Patch, let R := Q.apply
      (Q.newRows.map Prod.fst).Perm keys ∧ Q.restore = ∅ ∧
      Q.newTemporary = keys.toFinset ∧ R.Balanced missing ∧
      (∀ v ∈ keys, parent v ∈ R.used) ∧
      (∀ a ∈ Q.newRows.map Prod.snd, z ≤ a ∧ a < Y) ∧
      let chain := R.children.filter (fun v => decide (v ∈ keys.toFinset))
      (z :: chain.map (fun v => R.value v+R.value (parent v))).Perm
        (Y :: chain.map R.colour) := by
  classical
  let z := upper+1
  let edges := shiftEdges z shifts
  have hEdgeShift : stepShifts edges = shifts := stepShifts_shiftEdges z shifts
  have hN := positive_forward_rows z hPos
  obtain ⟨Q,hOrder,hRows,hRestore,hTemp,hCols⟩ :=
    exists_arrow_patch P keys hKeys hFresh hParent edges
      (by change (keys.map (P.value ∘ parent)).Perm (stepShifts edges); rwa [hEdgeShift])
      ((shiftEdges_sources z shifts).symm ▸ hN.1)
      (fun a ha hOld => by
        have hh := (hN.2 a (shiftEdges_sources z shifts ▸ ha)).1
        have hh' := hUpper a hOld
        dsimp [z] at hh
        omega)
  have hKV : (Q.newRows.map Prod.fst).toFinset = keys.toFinset := by
    ext v
    simpa only [List.mem_toFinset] using hOrder.mem_iff (a := v)
  let QT : P.Patch := ⟨Q.newRows,∅,keys.toFinset,Q.new_keys_nodup,Q.new_values_nodup,
    Q.fresh_keys,Q.fresh_values,Finset.empty_subset _,
    fun _ h => (Finset.notMem_empty _ h).elim,
    fun v hv => List.mem_toFinset.mp (hKV.symm ▸ hv),
    fun v hv hn => (hn (hKV ▸ List.mem_toFinset.mpr hv)).elim⟩
  have hValues : QT.apply.rows = Q.apply.rows := rfl
  have hChild : (QT.apply.children.filter (fun v => decide (v ∈ keys.toFinset))).Perm
      (Q.newRows.map Prod.fst) := by
    apply (List.perm_ext_iff_of_nodup ((QT.apply.keys_nodup.filter _).filter _) Q.new_keys_nodup).mpr
    intro v
    constructor
    · intro h
      exact hOrder.mem_iff.mpr (List.mem_toFinset.mp (of_decide_eq_true (List.mem_filter.mp h).2))
    · intro h
      apply List.mem_filter.mpr
      refine ⟨List.mem_filter.mpr ⟨?_,decide_eq_true (fun e => Q.root_not_new (e ▸ h))⟩,?_⟩
      · change v ∈ QT.apply.used
        rw [QT.used_append]
        exact List.mem_append_right _ h
      · exact decide_eq_true (List.mem_toFinset.mpr (hOrder.mem_iff.mp h))
  have hVirtual (v : V) (hv : v ∈ Q.newRows.map Prod.fst) :
      QT.apply.colour v = QT.apply.value v := by
    apply QT.new_temporary_colour
    change v ∈ keys.toFinset
    rw [← hKV]
    exact List.mem_toFinset.mpr hv
  have hP₀ : QT.apply.Balanced missing := by
    apply QT.balance hP
    have hEmpty : QT.restoredChildren = [] := by simp [Patch.restoredChildren,QT]
    change (missing :: (QT.restoredChildren ++ Q.newRows.map Prod.fst).map QT.apply.colour).Perm
      (missing :: QT.restoredChildren.map P.colour ++ Q.newRows.map Prod.snd)
    simp only [hEmpty,List.nil_append,List.map_nil,List.cons_append]
    apply List.Perm.cons
    have h := List.map_congr_left hVirtual
    rw [h]
    exact List.Perm.of_eq (by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨v,y⟩ hv
      exact QT.value_added v y hv)
  refine ⟨QT,hOrder,rfl,rfl,hP₀,?_,?_,?_⟩
  · intro v hv
    rw [QT.used_append]
    exact List.mem_append_left _ (hParent v hv)
  · intro a ha
    exact hN.2 a ((hRows.trans (shiftEdges_sources z shifts)) ▸ ha)
  · have hActual :
      (Q.newRows.map Prod.fst).map (fun v => QT.apply.value v+QT.apply.value (parent v)) =
        edges.map Prod.snd := by
      rw [← hCols]
      apply List.map_congr_left
      intro v hv
      change Q.apply.value v+Q.apply.value (parent v) = Q.apply.colour v
      exact (Q.new_actual_colour hv (by rw [hTemp]; exact Finset.notMem_empty _)).symm
    have hTempCols : (Q.newRows.map Prod.fst).map QT.apply.colour = edges.map Prod.fst := by
      rw [← hRows,List.map_map]
      apply List.map_congr_left
      rintro ⟨v,y⟩ hv
      change QT.apply.colour v = y
      rw [hVirtual v (List.mem_map.mpr ⟨(v,y),hv,rfl⟩)]
      exact QT.value_added v y hv
    have hEqu := (chain_balance Int.add z shifts)
    have hPerm : (z :: edges.map Prod.snd).Perm
        (output Int.add z shifts :: edges.map Prod.fst) := by
      rw [shiftEdges_targets,shiftEdges_sources]
      exact (List.Perm.of_eq hEqu).trans (List.perm_append_singleton _ _)
    have hFirst := (hChild.map (fun v => QT.apply.value v+QT.apply.value (parent v))).cons z
    have hLast := (hChild.map QT.apply.colour).cons (output Int.add z shifts)
    rw [hActual] at hFirst
    rw [hTempCols] at hLast
    exact hFirst.trans (hPerm.trans hLast.symm)

end PartialRows

end Lax902677Proofs.Compact

end

/-! ## Fixed Rows -/

section

/-! Convert the fixed ranked labelling into a temporary row table and a
protected set of colours to be repaired. -/

namespace Lax902677Proofs.Compact

open RankedAffine

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet]
  {root : V} {child : T.edgeSet → V} {prescribed used : Finset V} {forbidden : Finset ℤ}

noncomputable def fixedRows (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) : PartialRows parent root := by
  classical
  let rows := used.toList.map (fun v => (v,R.label v))
  have hKey : rows.map Prod.fst = used.toList := by simp [rows,List.map_map,Function.comp_def]
  have hVal : rows.map Prod.snd = used.toList.map R.label := by
    simp [rows,List.map_map,Function.comp_def]
  have hInj : Set.InjOn R.label (used : Set V) := by
    intro a ha b hb he
    exact Sum.inl.inj (R.distinct (mem_key_left.mpr ha) (mem_key_left.mpr hb) he)
  have hNo : (rows.map Prod.snd).Nodup := by
    rw [hVal]
    exact List.Nodup.map_on (fun a ha b hb he => hInj (Finset.mem_toList.mp ha)
      (Finset.mem_toList.mp hb) he) used.nodup_toList
  exact PartialRows.start parent root rows (hKey.symm ▸ used.nodup_toList) hNo
    (List.mem_map.mpr ⟨root,Finset.mem_toList.mpr hRoot,by simp [R.zero]⟩)

theorem fixedRows_used (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) (v : V) :
    v ∈ (fixedRows R hRoot parent).used ↔ v ∈ used := by
  classical
  simp [fixedRows,PartialRows.start,PartialRows.used,List.map_map,Function.comp_def]

theorem fixedRows_value (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) {v : V} (hv : v ∈ used) :
    (fixedRows R hRoot parent).value v = R.label v := by
  apply rowLabel_of_mem (fixedRows R hRoot parent).keys_nodup
  exact List.mem_map.mpr ⟨v,Finset.mem_toList.mpr hv,rfl⟩

theorem fixedRows_balanced (R : RankedPartial root child prescribed used forbidden)
    (hRoot : root ∈ used) (parent : V → V) :
    (fixedRows R hRoot parent).Balanced 0 := by
  unfold fixedRows
  exact PartialRows.start_balanced _ _ _ _ _ _

noncomputable def fixedRequestColours (R : RankedPartial root child prescribed used forbidden) : Finset ℤ :=
  (rankedEdges T root used).image (fun e => edgeSum R.label e.val)

theorem fixed_request_not_label (R : RankedPartial root child prescribed used forbidden)
    {e : T.edgeSet} (he : e ∈ rankedEdges T root used) {v : V} (hv : v ∈ used) :
    edgeSum R.label e.val ≠ R.label v := by
  intro h
  have eq := R.distinct (mem_key_right.mpr he) (mem_key_left.mpr hv) h
  cases eq

theorem fixed_request_colour_injective (R : RankedPartial root child prescribed used forbidden) :
    Set.InjOn (fun e : T.edgeSet => edgeSum R.label e.val) (rankedEdges T root used : Set T.edgeSet) := by
  intro e he f hf h
  exact Sum.inr.inj (R.distinct (mem_key_right.mpr he) (mem_key_right.mpr hf) h)

theorem fixed_parent_edge_mem (O : RootedOrientation T root)
    (v : {v : V // v ≠ root}) (hv : v.val ∈ used) (hp : O.parent v ∈ used)
    (hn : O.parent v ≠ root) : O.edgeFromChild v ∈ rankedEdges T root used := by
  let e := O.edgeFromChild v
  have he : s(e.val.out.1,e.val.out.2) = s(v.val,O.parent v) := pair_eq_out e
  apply mem_rankedEdges.mpr
  rcases (Sym2.mk_eq_mk_iff (p := (e.val.out.1,e.val.out.2)) (q := (v.val,O.parent v))).mp he
    with h | h
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    rw [h₁,h₂]
    exact ⟨hv,hp,v.property,hn⟩
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    rw [h₁,h₂]
    exact ⟨hp,hv,hn,v.property⟩

end Lax902677Proofs.Compact

end

/-! ## Fixed Requests -/

section

/-! Turn the initial ranked edges and the unmatched heavy-leaf chain into
the repair claims that share the same protected colour table. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace RepairClaim

def single (P : PartialRows parent root) (v : V) (hv : v ∈ P.temporary)
    (hp : parent v ∈ P.used) : RepairClaim P where
  edges := {v}
  output := P.value v+P.value (parent v)
  input := P.value v
  virtual := fun _ he => (Finset.mem_singleton.mp he).symm ▸ hv
  parents := fun _ he => (Finset.mem_singleton.mp he).symm ▸ hp
  replaces := by
    have hKeys : P.children.filter (fun x => decide (x ∈ ({v} : Finset V))) = [v] := by
      let xs := P.children.filter (fun x => decide (x ∈ ({v} : Finset V)))
      have hPerm : xs.Perm [v] := by
        apply (List.perm_ext_iff_of_nodup ((P.keys_nodup.filter _).filter _) (by simp)).mpr
        intro x
        simp only [List.mem_filter,decide_eq_true_eq,Finset.mem_singleton,
          List.mem_singleton]
        have h := P.temporary_used v hv
        exact ⟨And.right,fun e => ⟨e.symm ▸ h,e⟩⟩
      have hLen : xs.length = 1 := by simpa using hPerm.length_eq
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hLen
      rw [hx] at hPerm
      change xs = [v]
      rw [hx,List.perm_singleton.mp hPerm]
    rw [hKeys]
    simp only [List.map_cons,List.map_nil,PartialRows.colour,if_pos hv]
    exact List.Perm.swap _ _ []

end RepairClaim

namespace FixedRepair

open RankedAffine

variable {G : SimpleGraph V} [Fintype G.edgeSet] {child : G.edgeSet → V}
  {hubs fixed : Finset V}

theorem fixedRows_temporary (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (v : V) :
    v ∈ (fixedRows R hRoot parent).temporary ↔ v ∈ fixed ∧ v ≠ root := by
  change v ∈ (fixedRows R hRoot parent).used.toFinset.erase root ↔ _
  rw [Finset.mem_erase,List.mem_toFinset,fixedRows_used]
  exact and_comm

def sites (parent : V → V) (root : V) (fixed : Finset V) : Finset V :=
  fixed.filter (fun v => v ≠ root ∧ parent v ∈ fixed ∧ parent v ≠ root)

noncomputable def claim (R : RankedPartial root child hubs fixed ∅) (hRoot : root ∈ fixed)
    (v : sites parent root fixed) : RepairClaim (fixedRows R hRoot parent) := by
  have hv := Finset.mem_filter.mp v.property
  exact RepairClaim.single _ v.val ((fixedRows_temporary R hRoot v.val).mpr ⟨hv.1,hv.2.1⟩)
    ((fixedRows_used R hRoot parent _).mpr hv.2.2.1)

theorem claim_output (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) (v : sites parent root fixed) :
    (claim (parent := parent) R hRoot v).output =
      edgeSum R.label (O.edgeFromChild ⟨v.val,((Finset.mem_filter.mp v.property).2).1⟩).val := by
  obtain ⟨hv,hn,hp,_⟩ := Finset.mem_filter.mp v.property
  change (fixedRows R hRoot parent).value v.val +
    (fixedRows R hRoot parent).value (parent v.val) = _
  rw [fixedRows_value _ _ _ hv,fixedRows_value _ _ _ hp]
  change R.label v.val+R.label (parent v.val) = R.label v.val+R.label (O.parent ⟨v.val,hn⟩)
  rw [hParent ⟨v.val,hn⟩]

theorem claim_ranked_edge (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) (v : sites parent root fixed) :
    O.edgeFromChild ⟨v.val,((Finset.mem_filter.mp v.property).2).1⟩ ∈ rankedEdges G root fixed := by
  obtain ⟨hv,hn,hp,hp₀⟩ := Finset.mem_filter.mp v.property
  exact fixed_parent_edge_mem O ⟨v.val,hn⟩ hv
    (hParent ⟨v.val,hn⟩ ▸ hp) (hParent ⟨v.val,hn⟩ ▸ hp₀)

theorem outputs_injective (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) :
    Function.Injective (fun v : sites parent root fixed => (claim (parent := parent) R hRoot v).output) := by
  intro v w h
  change (claim (parent := parent) R hRoot v).output = (claim (parent := parent) R hRoot w).output at h
  rw [claim_output R hRoot O hParent,claim_output R hRoot O hParent] at h
  have he := fixed_request_colour_injective R (claim_ranked_edge O hParent v)
    (claim_ranked_edge O hParent w) h
  exact Subtype.ext (congrArg (fun a : {v : V // v ≠ root} => a.val) (O.edgeFromChild_injective he))

theorem output_fresh (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v) (v : sites parent root fixed) :
    (claim (parent := parent) R hRoot v).output ∉ (fixedRows R hRoot parent).rows.map Prod.snd := by
  rw [claim_output R hRoot O hParent]
  rintro h
  rw [← map_rowLabel (fixedRows R hRoot parent).keys_nodup] at h
  obtain ⟨w,hw,hLabel⟩ := List.mem_map.mp h
  have hw' := (fixedRows_used R hRoot parent w).mp hw
  exact fixed_request_not_label R (claim_ranked_edge O hParent v) hw'
    (hLabel.symm.trans (fixedRows_value R hRoot parent hw'))

theorem output_bounds (R : RankedPartial root child hubs fixed ∅)
    (hRoot : root ∈ fixed) {C : ℤ} (hC : ∀ v ∈ fixed, |R.label v| ≤ C)
    (v : sites parent root fixed) :
    |(claim (parent := parent) R hRoot v).output| ≤ 2*C := by
  obtain ⟨hv,_,hp,_⟩ := Finset.mem_filter.mp v.property
  change |(fixedRows R hRoot parent).value v.val +
    (fixedRows R hRoot parent).value (parent v.val)| ≤ _
  rw [fixedRows_value _ _ _ hv,fixedRows_value _ _ _ hp]
  have hh := abs_add_le (R.label v.val) (R.label (parent v.val))
  linarith [hC v.val hv,hC (parent v.val) hp]

end FixedRepair
end Lax902677Proofs.Compact

end

/-! ## Fixed Claim Table -/

section

/-! Assemble the fixed-edge claims with the single positive chain of
unmatched heavy leaves. All claim outputs stay outside the initial rows. -/

namespace Lax902677Proofs.Compact.FixedRepair

open RankedAffine RootedChains

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {parent : V → V} {root : V} {child : G.edgeSet → V} {hubs fixed : Finset V}

structure Requests (P : PartialRows parent root) where
  claims : List (RepairClaim P)
  disjoint : claims.Pairwise (fun A B => Disjoint A.edges B.edges)
  distinct : (claims.map RepairClaim.output).Nodup
  fresh : ∀ A ∈ claims, A.output ∉ P.rows.map Prod.snd

def Requests.reserve {P : PartialRows parent root} (S : Requests P) : Finset ℤ :=
  (S.claims.map RepairClaim.output).toFinset

theorem Requests.mem_reserve {P : PartialRows parent root} (S : Requests P) (A : RepairClaim P)
    (hA : A ∈ S.claims) : A.output ∈ S.reserve :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hA)

noncomputable def liftClaim {base P : PartialRows parent root} (A : RepairClaim base)
    (hKeep : RoundPiece.Keeps base P) (hTemp : base.temporary ⊆ P.temporary) : RepairClaim P where
  edges := A.edges
  output := A.output
  input := A.input
  virtual := A.virtual.trans hTemp
  parents := fun v hv => (hKeep _ (A.parents v hv)).1
  replaces := A.replacement_kept P hKeep (A.virtual.trans hTemp)

theorem prepare_claims (R : RankedPartial root child hubs fixed ∅) (hRoot : root ∈ fixed)
    (O : RootedOrientation G root) (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (keys : List V) (hKeys : keys.Nodup) (hFresh : ∀ v ∈ keys, v ∉ fixed)
    (hKeyParent : ∀ v ∈ keys, parent v ∈ fixed)
    (hPositive : ∀ a ∈ keys.map (R.label ∘ parent), 0 < a)
    (C : ℤ) (hC : 0 ≤ C) (hBound : ∀ v ∈ fixed, |R.label v| ≤ C) :
    let old := fixedRows R hRoot parent
    let M := 2*C+1+(keys.map (R.label ∘ parent)).sum
    ∃ P : PartialRows parent root, ∃ S : Requests P,
      RoundPiece.Keeps old P ∧ P.Balanced 0 ∧
      (∀ v, v ∈ P.used ↔ v ∈ fixed ∨ v ∈ keys) ∧
      S.claims.length ≤ fixed.card+1 ∧
      (∀ v, (∃ A ∈ S.claims, v ∈ A.edges) ↔ v ∈ sites parent root fixed ∨ v ∈ keys) ∧
      (∀ A ∈ S.claims, |A.output| ≤ M ∧ |A.input| ≤ M) ∧
      (∀ a ∈ P.rows.map Prod.snd, |a| ≤ M) ∧
      P.temporary = fixed.erase root ∪ keys.toFinset := by
  classical
  intro old M
  let shifts := keys.map (R.label ∘ parent)
  have hShifts : keys.map (old.value ∘ parent) = shifts := by
    apply List.map_congr_left
    intro v hv
    exact fixedRows_value R hRoot parent (hKeyParent v hv)
  have hOldRow (a : ℤ) (ha : a ∈ old.rows.map Prod.snd) : |a| ≤ C := by
    rw [← map_rowLabel old.keys_nodup] at ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have hf := (fixedRows_used R hRoot parent v).mp hv
    change |old.value v| ≤ C
    rw [fixedRows_value R hRoot parent hf]
    exact hBound v hf
  obtain ⟨Q,hQKeys,hQR,hQT,hQBal,hQParent,hQRange,hQReq⟩ :=
    old.prepare_unmatched_heavy_chain keys hKeys (fun v hv h =>
      hFresh v hv ((fixedRows_used R hRoot parent v).mp h))
      (fun v hv => (fixedRows_used R hRoot parent _).mpr (hKeyParent v hv))
      shifts (List.Perm.of_eq hShifts) hPositive (upper := 2*C)
      (fun a ha => by have hh := le_abs_self a; linarith [hOldRow a ha])
      (fixedRows_balanced R hRoot parent)
  change ∀ a ∈ Q.newRows.map Prod.snd, 2*C+1 ≤ a ∧ a < output Int.add (2*C+1) shifts at hQRange
  rw [integer_chain_output] at hQRange hQReq
  let P := Q.apply
  have hKeep : RoundPiece.Keeps old P := (RoundPiece.Keeps.refl _).extend Q
  have hTemp : P.temporary = fixed.erase root ∪ keys.toFinset := by
    change (old.temporary \ Q.restore) ∪ Q.newTemporary = _
    have hEq : old.temporary = fixed.erase root := by
      ext v
      rw [fixedRows_temporary,Finset.mem_erase]
      exact and_comm
    rw [hQR,hQT,Finset.sdiff_empty,hEq]
  have hTempKept : old.temporary ⊆ P.temporary := by
    intro v hv
    rw [hTemp]
    obtain ⟨hV,hN⟩ := (fixedRows_temporary (parent := parent) R hRoot v).mp hv
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hN,hV⟩)
  let lifted (v : sites parent root fixed) := liftClaim (claim R hRoot v) hKeep hTempKept
  let fixedClaims := (sites parent root fixed).attach.toList.map lifted
  let heavyClaim : RepairClaim P := ⟨keys.toFinset,2*C+1+shifts.sum,2*C+1,
    fun _ hv => hTemp.symm ▸ Finset.mem_union_right _ hv,
    fun v hv => hQParent v (List.mem_toFinset.mp hv),hQReq⟩
  let extraClaims := if keys = [] then [] else [heavyClaim]
  let reqs := fixedClaims ++ extraClaims
  have hSum : 0 ≤ shifts.sum := List.sum_nonneg (fun a ha => (hPositive a ha).le)
  have hM : M = 2*C+1+shifts.sum := rfl
  have hB : C ≤ M := by rw [hM]; omega
  have hFixed (v : sites parent root fixed) : |(lifted v).output| ≤ 2*C :=
    output_bounds R hRoot hBound v
  have hFixedIn (v : sites parent root fixed) : |(lifted v).input| ≤ C := by
    have hv := (Finset.mem_filter.mp v.property).1
    change |old.value v.val| ≤ C
    rw [fixedRows_value _ _ _ hv]
    exact hBound _ hv
  have hEdges (v : sites parent root fixed) : (lifted v).edges = {v.val} := by
    rfl
  have hDistinct : Function.Injective (fun v => (lifted v).output) := outputs_injective R hRoot O hParent
  have hHeavyAway (v : sites parent root fixed) : Disjoint (lifted v).edges heavyClaim.edges := by
    rw [hEdges]
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have he := Finset.mem_singleton.mp ha
    subst a
    exact hFresh _ (List.mem_toFinset.mp hb) (Finset.mem_filter.mp v.property).1
  have hHeavyOutput (v : sites parent root fixed) : (lifted v).output ≠ heavyClaim.output := by
    have hF := (le_abs_self _).trans (hFixed v)
    change (lifted v).output ≠ 2*C+1+shifts.sum
    omega
  have hReqDis : reqs.Pairwise (fun A B => Disjoint A.edges B.edges) := by
    change (fixedClaims ++ extraClaims).Pairwise _
    rw [List.pairwise_append]
    refine ⟨?_,?_,?_⟩
    · change ((sites parent root fixed).attach.toList.map lifted).Pairwise _
      rw [List.pairwise_map]
      apply (sites parent root fixed).attach.nodup_toList.imp
      intro v w he
      rw [hEdges,hEdges]
      exact Finset.disjoint_singleton.mpr (fun hn => he (Subtype.ext hn))
    · by_cases he : keys = [] <;> simp [extraClaims,he]
    · intro A ha B hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      by_cases he : keys = []
      · simp [extraClaims,he] at hb
      · have he' : B = heavyClaim := by simpa [extraClaims,he] using hb
        exact he'.symm ▸ hHeavyAway v
  have hReqDistinct : (reqs.map RepairClaim.output).Nodup := by
    change ((fixedClaims ++ extraClaims).map RepairClaim.output).Nodup
    rw [List.map_append,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · change (((sites parent root fixed).attach.toList.map lifted).map RepairClaim.output).Nodup
      rw [List.map_map]
      exact (sites parent root fixed).attach.nodup_toList.map hDistinct
    · by_cases he : keys = [] <;> simp [extraClaims,he]
    · intro a ha b hb he
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hA
      by_cases hv : keys = []
      · simp [extraClaims,hv] at hb
      · have h : b = heavyClaim.output := by simpa [extraClaims,hv] using hb
        exact hHeavyOutput v (he.trans h)
  have hReqFresh (A : RepairClaim P) (hA : A ∈ reqs) : A.output ∉ P.rows.map Prod.snd := by
    intro hUsed
    change A.output ∈ Q.apply.rows.map Prod.snd at hUsed
    rw [Q.values_append,List.mem_append] at hUsed
    rcases List.mem_append.mp hA with hR|hR
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hR
      rcases hUsed with hold|hnew
      · exact output_fresh R hRoot O hParent v hold
      · have hsmall := (le_abs_self _).trans (hFixed v)
        have hlarge := (hQRange _ hnew).1
        omega
    · by_cases he : keys = []
      · simp [extraClaims,he] at hR
      · have h : A = heavyClaim := by simpa [extraClaims,he] using hR
        subst A
        rcases hUsed with hold|hnew
        · have hL := (le_abs_self _).trans (hOldRow _ hold)
          change 2*C+1+shifts.sum ≤ C at hL
          omega
        · have hL := (hQRange _ hnew).2
          change 2*C+1+shifts.sum < 2*C+1+shifts.sum at hL
          omega
  refine ⟨P,⟨reqs,hReqDis,hReqDistinct,hReqFresh⟩,hKeep,hQBal,?_,?_,?_,?_,?_,hTemp⟩
  · intro v
    change v ∈ Q.apply.used ↔ _
    rw [Q.used_append,List.mem_append,(fixedRows_used R hRoot parent v),hQKeys.mem_iff]
  · change (fixedClaims ++ extraClaims).length ≤ _
    rw [List.length_append]
    have hNum : fixedClaims.length ≤ fixed.card := by
      simp only [fixedClaims,List.length_map,Finset.length_toList,Finset.card_attach]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hExtra : extraClaims.length ≤ 1 := by
      by_cases h : keys = [] <;> simp [extraClaims,h]
    omega
  · intro v
    change (∃ A ∈ reqs, v ∈ A.edges) ↔ _
    constructor
    · rintro ⟨A,hA,hv⟩
      rcases List.mem_append.mp hA with hA|hA
      · obtain ⟨w,_,rfl⟩ := List.mem_map.mp hA
        rw [hEdges] at hv
        exact Or.inl ((Finset.mem_singleton.mp hv).symm ▸ w.property)
      · by_cases he : keys = []
        · simp [extraClaims,he] at hA
        · have h : A = heavyClaim := by simpa [extraClaims,he] using hA
          subst A
          exact Or.inr (List.mem_toFinset.mp hv)
    · rintro (hv|hv)
      · let v' : sites parent root fixed := ⟨v,hv⟩
        exact ⟨lifted v',List.mem_append_left _ (List.mem_map_of_mem (by simp)),by simp [hEdges,v']⟩
      · have he : keys ≠ [] := fun h => List.not_mem_nil (h ▸ hv)
        exact ⟨heavyClaim,List.mem_append_right _ (by simp [extraClaims,he]),List.mem_toFinset.mpr hv⟩
  · intro A hA
    rcases List.mem_append.mp hA with hA|hA
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hA
      exact ⟨(hFixed v).trans (by rw [hM]; omega),(hFixedIn v).trans hB⟩
    · by_cases he : keys = []
      · simp [extraClaims,he] at hA
      · have h : A = heavyClaim := by simpa [extraClaims,he] using hA
        subst A
        change |2*C+1+shifts.sum| ≤ M ∧ |2*C+1| ≤ M
        rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega),hM]
        omega
  · intro a ha
    change a ∈ Q.apply.rows.map Prod.snd at ha
    rw [Q.values_append,List.mem_append] at ha
    rcases ha with h|h
    · exact (hOldRow _ h).trans hB
    · obtain ⟨hL,hU⟩ := hQRange _ h
      rw [abs_of_nonneg (by omega),hM]
      exact hU.le

end Lax902677Proofs.Compact.FixedRepair

end

/-! ## Indexed Repairs -/

section

/-! Realize all fixed-edge requests on indexed sites, recording precisely
which new vertices appear and which temporary edges disappear. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace StageBatch

theorem merge_required_iff {batches : List (StageBatch V)} {v : V} :
    v ∈ (merge batches).required ↔ ∃ A ∈ batches, v ∈ A.required := by
  induction batches with
  | nil => simp [merge]
  | cons a l ih => simp [merge,ih]

theorem merge_restore_iff {batches : List (StageBatch V)} {v : V} :
    v ∈ (merge batches).restore ↔ ∃ A ∈ batches, v ∈ A.restore := by
  induction batches with
  | nil => simp [merge]
  | cons a l ih => simp [merge,ih]

theorem merge_optional_empty {batches : List (StageBatch V)}
    (h : ∀ A ∈ batches, A.optional = ∅) : (merge batches).optional = ∅ := by
  induction batches with
  | nil => rfl
  | cons a l ih =>
    rw [merge,h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem a hb)),Finset.union_empty]

end StageBatch

namespace FixedRepair.Requests

variable {base : PartialRows parent root} (S : Requests base)

theorem edges_disjoint {i j : Fin S.claims.length} (h : i < j) :
    Disjoint (S.claims.get i).edges (S.claims.get j).edges :=
  List.pairwise_iff_getElem.mp S.disjoint i j i.isLt j.isLt h

theorem outputs_ne {i j : Fin S.claims.length} (h : i < j) :
    (S.claims.get i).output ≠ (S.claims.get j).output := by
  have hd : S.claims.Pairwise (fun a b => a.output ≠ b.output) :=
    List.pairwise_map.mp S.distinct
  exact List.pairwise_iff_getElem.mp hd i j i.isLt j.isLt h

theorem perform (ready : PartialRows parent root) (ambient : Finset V) (C : ℤ)
    (task : Fin S.claims.length → RepairTask V)
    (hOld : ready.Balanced 0) (hUse : ∀ v ∈ ready.used, v ∈ ambient)
    (hColours : ∀ i, (task i).colour = (S.claims.get i).output)
    (hProtected : ∀ a ∈ ready.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ S.reserve)
    (hOptional : ∀ i, (task i).support.optional = ∅)
    (hSites : ∀ i, (task i).support.footprint ⊆ ambient)
    (hDis : ∀ ⦃i j⦄, i < j → (task i).support.Independent (task j).support)
    (hReady : ∀ i, (task i).support.Ready ready)
    (hInstall : ∀ i, (task i).Installable ready ambient S.reserve C 0) :
    ∃ P : PartialRows parent root, RoundPiece.Keeps ready P ∧ P.Balanced 0 ∧
      (∀ v, v ∈ P.used ↔ v ∈ ready.used ∨ ∃ i, v ∈ (task i).support.required) ∧
      (∀ v, v ∈ P.temporary ↔ v ∈ ready.temporary ∧ ¬ ∃ i, v ∈ (task i).support.restore) ∧
      ∀ a ∈ P.rows.map Prod.snd, a ∈ ready.rows.map Prod.snd ∨ |a| ≤ C := by
  let L := List.ofFn task
  have hI : L.Pairwise RepairTask.Independent := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    refine ⟨hDis hij,?_⟩
    rw [hColours,hColours]
    exact S.outputs_ne hij
  have hIn (A : RepairTask V) (hA : A ∈ L) : A.colour ∈ S.reserve := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    rw [hColours]
    exact S.mem_reserve _ (List.get_mem ..)
  obtain ⟨Q,hQ,_⟩ := RepairTask.exists_repair_schedule L hI ready ready (RoundPiece.Keeps.refl _)
    ambient hUse (by
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact hSites i) S.reserve C 0 hIn hOld (by
      intro A hA
      have h := hIn A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      refine ⟨hReady i,fun he => ?_⟩
      have ha := (hProtected _ he).resolve_right (fun hn => hn h)
      rw [hColours] at ha
      exact S.fresh _ (List.get_mem ..) ha) (by
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact hInstall i)
  have hNone : (StageBatch.merge (L.map RepairTask.support)).optional = ∅ := by
    apply StageBatch.merge_optional_empty
    intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    exact hOptional i
  have hKeys : (Q.newRows.map Prod.fst).toFinset =
      (StageBatch.merge (L.map RepairTask.support)).required := by
    apply Finset.Subset.antisymm _ hQ.required
    simpa only [StageBatch.footprint,hNone,Finset.union_empty] using hQ.footprint
  refine ⟨Q.apply,(RoundPiece.Keeps.refl _).extend Q,hQ.balanced,?_,?_,?_⟩
  · intro v
    rw [Q.used_append,List.mem_append,← List.mem_toFinset (l := Q.newRows.map Prod.fst),hKeys,
      StageBatch.merge_required_iff]
    simp [L,List.mem_ofFn]
  · intro v
    change v ∈ (ready.temporary \ Q.restore) ∪ Q.newTemporary ↔ _
    rw [hQ.no_temp,Finset.union_empty,Finset.mem_sdiff,hQ.restore,StageBatch.merge_restore_iff]
    simp [L,List.mem_ofFn]
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.imp id (hQ.magnitude a)

end FixedRepair.Requests
end Lax902677Proofs.Compact

end

/-! ## Packet Claims -/

section

/-! Uniform estimates for the indexed repairs using two branch packets.
The cost of all repairs is governed by the same initial row bound. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root}

namespace FreePacket

def taken (F : FreePacket base) : Finset V := insert F.spare (F.rows.map Prod.fst).toFinset

theorem taken_iff (F : FreePacket base) (v : V) :
    v ∈ F.taken ↔ v = F.spare ∨ v ∈ F.rows.map Prod.fst := by simp [taken]

theorem taken_fresh (F : FreePacket base) (h : F.spare ∉ base.used) (v : V) (hv : v ∈ F.taken) :
    v ∉ base.used := by
  rcases (F.taken_iff v).mp hv with rfl|h'
  · exact h
  · exact F.fresh v h'

theorem taken_card (F : FreePacket base) : F.taken.card = F.rows.length+1 := by
  rw [taken,Finset.card_insert_of_notMem (by simpa using F.spare_unused),
    List.toFinset_card_of_nodup F.keys_nodup,List.length_map]

theorem join_nodup (F G : FreePacket base) (h : Disjoint F.taken G.taken) :
    (F.rows.map Prod.fst ++ G.rows.map Prod.fst ++ [F.spare,G.spare]).Nodup := by
  have hNe : F.spare ≠ G.spare := by
    intro he
    exact Finset.disjoint_left.mp h (Finset.mem_insert_self _ _) (by rw [he]; exact Finset.mem_insert_self _ _)
  have hf (v) (hv : v ∈ F.rows.map Prod.fst) : v ∉ G.taken :=
    Finset.disjoint_left.mp h ((F.taken_iff _).mpr (.inr hv))
  have hg (v) (hv : v ∈ G.rows.map Prod.fst) : v ∉ F.taken :=
    Finset.disjoint_left.mp h.symm ((G.taken_iff _).mpr (.inr hv))
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨F.keys_nodup,G.keys_nodup,?_⟩,by simp [hNe],?_⟩
  · rintro v hv _ hw rfl
    exact hf v hv ((G.taken_iff _).mpr (.inr hw))
  · rintro v hv _ hw rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases List.mem_append.mp hv with hv|hv <;> rcases hw with rfl|rfl
    · exact F.spare_unused hv
    · exact hf _ hv (Finset.mem_insert_self _ _)
    · exact hg _ hv (Finset.mem_insert_self _ _)
    · exact G.spare_unused hv

theorem magnitude_sum (F : FreePacket base) (K : ℕ) (hK : F.taken.card ≤ K)
    (E : ℤ) (hE : 0 ≤ E) (h : ∀ a ∈ F.rows.map Prod.snd, |a| ≤ E) :
    ((F.rows.map Prod.snd).map fun a => |a|).sum ≤ (K:ℤ)*E := by
  have aux (l : List ℤ) (hl : ∀ a ∈ l, |a| ≤ E) :
      (l.map fun a => |a|).sum ≤ (l.length:ℤ)*E := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ E]
      exact add_le_add (hl a List.mem_cons_self) (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)))
  apply (aux _ h).trans
  rw [List.length_map]
  apply mul_le_mul_of_nonneg_right _ hE
  rw [taken_card] at hK
  exact_mod_cast (show F.rows.length ≤ K by omega)

end FreePacket

def packetRepairCost (K h r : ℕ) (E : ℤ) : ℤ :=
  let k := 1+2*K
  ((2*k*(k+h+r+1)+1 : ℕ):ℤ)+E+E+(K:ℤ)*E+(K:ℤ)*E

namespace RepairClaim

variable (A : RepairClaim base) (F G : FreePacket base)

theorem branch_required : (A.branchTask F G).support.required = F.taken ∪ G.taken := by
  ext
  simp [branchTask,FreePacket.taken]
  tauto

theorem branch_footprint : (A.branchTask F G).support.footprint = F.taken ∪ G.taken := by
  rw [StageBatch.footprint,branch_required]
  exact Finset.union_empty _

theorem install_packets (hF : F.temporary = ∅) (hG : G.temporary = ∅)
    (hDis : Disjoint F.taken G.taken) (hFresh : A.output ∉ base.rows.map Prod.snd)
    (ambient : Finset V) (reserve : Finset ℤ) (K : ℕ)
    (hKF : F.taken.card ≤ K) (hKG : G.taken.card ≤ K)
    (hOF : ∀ a ∈ F.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (hOG : ∀ a ∈ G.rows.map Prod.snd, a ∈ base.rows.map Prod.snd)
    (E : ℤ) (hE : 0 ≤ E) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ E)
    (hA : |A.output| ≤ E ∧ |A.input| ≤ E) :
    (A.branchTask F G).Installable base ambient reserve
      (packetRepairCost K ambient.card reserve.card E) 0 := by
  apply A.branchTask_installable F G hF hG (F.join_nodup G hDis) (fun h => hFresh (hOF _ h))
  intro k
  have hk : k ≤ 1+2*K := by
    have h := Finset.card_insert_le A.output (F.rows.map Prod.snd).toFinset
    rw [FreePacket.taken_card] at hKF hKG
    dsimp only [k]
    rw [List.toFinset_card_of_nodup G.offsets_nodup,List.length_map]
    rw [List.toFinset_card_of_nodup F.offsets_nodup,List.length_map] at h
    omega
  unfold packetRepairCost
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ hA.1) hA.2)
    (F.magnitude_sum K hKF E hE (fun a ha => hB a (hOF a ha))))
    (G.magnitude_sum K hKG E hE (fun a ha => hB a (hOG a ha)))
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hk ambient.card) reserve.card) 1)) 1

end RepairClaim

end Lax902677Proofs.Compact

end
