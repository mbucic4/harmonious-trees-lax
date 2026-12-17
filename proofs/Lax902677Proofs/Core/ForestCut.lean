import Lax902677Proofs.RootedOrientation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Packing full-depth paths and cutting off a bounded-height ordinary forest. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

structure ParentDepth (V : Type*) where
  parent : V → V
  root : V
  depth : V → ℕ
  root_depth : depth root = 0
  eq_root : ∀ v, depth v = 0 → v = root
  parent_depth : ∀ v, 0 < depth v → depth (parent v) + 1 = depth v

namespace ParentDepth

variable {V : Type*} (P : ParentDepth V)

noncomputable def ofTree {G : SimpleGraph V} (hG : G.IsTree) (root : V) : ParentDepth V := by
  classical
  let O := RootedOrientation.ofTree hG root
  refine ⟨fun v => if h : v ≠ root then O.parent ⟨v,h⟩ else root,root,
    fun v => G.dist v root, G.dist_self, fun _ h => hG.connected.dist_eq_zero_iff.mp h,?_⟩
  intro v hv
  have hne : v ≠ root := fun e => by simp [e] at hv
  simpa only [dif_pos hne] using O.parentDistance ⟨v,hne⟩

def ancestor (i : ℕ) (v : V) : V := (P.parent^[i]) v

@[simp] theorem ancestor_zero (v : V) : P.ancestor 0 v = v := rfl

theorem ancestor_succ (i : ℕ) (v : V) :
    P.ancestor (i+1) v = P.parent (P.ancestor i v) :=
  Function.iterate_succ_apply' _ _ _

theorem ancestor_parent (i : ℕ) (v : V) :
    P.ancestor i (P.parent v) = P.ancestor (i+1) v :=
  (Function.iterate_succ_apply _ _ _).symm

theorem depth_ancestor {v : V} {i : ℕ} (hi : i ≤ P.depth v) :
    P.depth (P.ancestor i v) = P.depth v-i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := ih (by omega)
    rw [P.ancestor_succ]
    have hp := P.parent_depth (P.ancestor i v) (by omega)
    omega

theorem ancestor_root (v : V) : P.ancestor (P.depth v) v = P.root := by
  apply P.eq_root
  simp [P.depth_ancestor]

variable [Fintype V] [DecidableEq V]

def segment (B : ℕ) (v : V) : Finset V :=
  (Finset.range (B+1)).image (fun i => P.ancestor i v)

theorem mem_segment {B : ℕ} {v u : V} :
    u ∈ P.segment B v ↔ ∃ i ≤ B, P.ancestor i v = u := by
  rw [segment,Finset.mem_image]
  simp only [Finset.mem_range,Nat.lt_succ_iff]

theorem segment_card {B : ℕ} {v : V} (hB : B ≤ P.depth v) : (P.segment B v).card = B+1 := by
  rw [segment,Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj e
  have hi' : i ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj' : j ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h := congrArg P.depth e
  rw [P.depth_ancestor (hi'.trans hB),P.depth_ancestor (hj'.trans hB)] at h
  omega

def admissibleEnds (B : ℕ) (ends : Finset V) : Prop :=
  (∀ v ∈ ends, B ≤ P.depth v) ∧
  ∀ v ∈ ends, ∀ w ∈ ends, v ≠ w → Disjoint (P.segment B v) (P.segment B w)

theorem exists_maximal_segments (B : ℕ) :
    ∃ ends : Finset V, P.admissibleEnds B ends ∧
      ∀ v, B ≤ P.depth v → ∃ w ∈ ends, ∃ u ∈ P.segment B v, u ∈ P.segment B w := by
  classical
  let families := (Finset.univ : Finset (Finset V)).filter (P.admissibleEnds B)
  have hEmpty : ∅ ∈ families := by simp [families,admissibleEnds]
  obtain ⟨ends,hEnds,hMax⟩ := Finset.exists_mem_eq_sup families ⟨∅,hEmpty⟩ Finset.card
  have hAd := (Finset.mem_filter.mp hEnds).2
  refine ⟨ends,hAd,?_⟩
  intro v hv
  by_cases hm : v ∈ ends
  · exact ⟨v,hm,v,P.mem_segment.mpr ⟨0,Nat.zero_le _,rfl⟩,
      P.mem_segment.mpr ⟨0,Nat.zero_le _,rfl⟩⟩
  · by_contra! hDis
    have hSeparate (w : V) (hw : w ∈ ends) : Disjoint (P.segment B v) (P.segment B w) :=
      Finset.disjoint_left.mpr (fun u hu => hDis w hw u hu)
    have hInsert : insert v ends ∈ families := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hv
        · exact hAd.1 u hu
      · intro u hu w hw he
        rcases Finset.mem_insert.mp hu with hEq | hu'
        · rw [hEq]
          rcases Finset.mem_insert.mp hw with hEq' | hw'
          · exact (he (hEq.trans hEq'.symm)).elim
          · exact hSeparate w hw'
        · rcases Finset.mem_insert.mp hw with hEq' | hw'
          · rw [hEq']
            exact (hSeparate u hu').symm
          · exact hAd.2 u hu' w hw' he
    have hLe := Finset.le_sup (f := Finset.card) hInsert
    rw [hMax,Finset.card_insert_of_notMem hm] at hLe
    omega

def trunk (H ends : Finset V) : Finset V :=
  (H ∪ ends).biUnion (fun v => P.segment (P.depth v) v)

theorem terminals_in_trunk {H ends : Finset V} : H ∪ ends ⊆ P.trunk H ends := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨v,hv,P.mem_segment.mpr ⟨0,Nat.zero_le _,rfl⟩⟩

theorem trunk_parent {H ends : Finset V} {v : V} (hv : v ∈ P.trunk H ends)
    (hDepth : 0 < P.depth v) : P.parent v ∈ P.trunk H ends := by
  obtain ⟨w,hw,hu⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨i,hi,rfl⟩ := P.mem_segment.mp hu
  have h := P.depth_ancestor hi
  exact Finset.mem_biUnion.mpr ⟨w,hw,P.mem_segment.mpr
    ⟨i+1,by omega,P.ancestor_succ i w⟩⟩

noncomputable def trunkLeaves (H ends : Finset V) : Finset V := by
  classical
  exact (P.trunk H ends).filter (fun v => ∀ u ∈ P.trunk H ends, 0 < P.depth u → P.parent u ≠ v)

theorem trunkLeaves_subset (H ends : Finset V) : P.trunkLeaves H ends ⊆ H ∪ ends := by
  classical
  intro v hv
  obtain ⟨hIn,hChild⟩ := Finset.mem_filter.mp hv
  obtain ⟨w,hw,hu⟩ := Finset.mem_biUnion.mp hIn
  obtain ⟨i,hi,rfl⟩ := P.mem_segment.mp hu
  cases i with
  | zero => exact hw
  | succ i =>
    have hMem : P.ancestor i w ∈ P.trunk H ends :=
      Finset.mem_biUnion.mpr ⟨w,hw,P.mem_segment.mpr ⟨i,by omega,rfl⟩⟩
    have hDep := P.depth_ancestor (by omega : i ≤ P.depth w)
    exact (hChild _ hMem (by omega) (P.ancestor_succ i w).symm).elim

theorem segments_subset_trunk {H ends : Finset V} {B : ℕ}
    (hEnds : P.admissibleEnds B ends) :
    (ends.biUnion (P.segment B)) ⊆ P.trunk H ends := by
  intro u hu
  obtain ⟨w,hw,hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨i,hi,he⟩ := P.mem_segment.mp hu
  exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_union_right _ hw,
    P.mem_segment.mpr ⟨i,hi.trans (hEnds.1 _ hw),he⟩⟩

/-- Ancestor closure with few leaves and a uniformly bounded distance to it
from every vertex. The distinguished vertices and the packed path endpoints
belong to the trunk. -/
theorem exists_ordinary_trunk (B : ℕ) (H : Finset V) (hg : P.root ∈ H) :
    ∃ ends : Finset V, P.admissibleEnds B ends ∧
      (P.trunkLeaves H ends).card ≤ H.card+ends.card ∧
      (B+1)*ends.card ≤ (P.trunk H ends).card ∧
      ∀ v, ∃ i ≤ B, P.ancestor i v ∈ P.trunk H ends := by
  obtain ⟨ends,hEnds,hMax⟩ := P.exists_maximal_segments B
  refine ⟨ends,hEnds,(Finset.card_le_card (P.trunkLeaves_subset H ends)).trans
    (Finset.card_union_le _ _),?_,?_⟩
  · have hCard := Finset.card_le_card (P.segments_subset_trunk (H := H) hEnds)
    rw [Finset.card_biUnion (by
      intro v hv w hw hn
      exact hEnds.2 v hv w hw hn)] at hCard
    have hSum : (∑ x ∈ ends, (P.segment B x).card) = (B+1)*ends.card := by
      rw [Finset.sum_congr rfl (fun v hv => P.segment_card (hEnds.1 v hv))]
      simp [Nat.mul_comm]
    rwa [hSum] at hCard
  · intro v
    by_cases hv : B ≤ P.depth v
    · obtain ⟨w,hw,u,hu,hu'⟩ := hMax v hv
      obtain ⟨i,hi,he⟩ := P.mem_segment.mp hu
      refine ⟨i,hi,?_⟩
      rw [he]
      exact P.segments_subset_trunk hEnds (Finset.mem_biUnion.mpr ⟨w,hw,hu'⟩)
    · refine ⟨P.depth v,by omega,?_⟩
      rw [P.ancestor_root]
      exact P.terminals_in_trunk (Finset.mem_union_left _ hg)

variable {D : Finset V}

theorem exists_ancestor_in (hRoot : P.root ∈ D) (v : V) :
    ∃ i : ℕ, P.ancestor i v ∈ D :=
  ⟨P.depth v, by rw [P.ancestor_root]; exact hRoot⟩

noncomputable def layer (hRoot : P.root ∈ D) (v : V) : ℕ := by
  classical
  exact Nat.find (P.exists_ancestor_in hRoot v)

theorem layer_spec (hRoot : P.root ∈ D) (v : V) :
    P.ancestor (P.layer hRoot v) v ∈ D := by
  classical
  exact Nat.find_spec (P.exists_ancestor_in hRoot v)

theorem layer_le (hRoot : P.root ∈ D) {v : V} {i : ℕ} (h : P.ancestor i v ∈ D) :
    P.layer hRoot v ≤ i := by
  classical
  exact Nat.find_min' (P.exists_ancestor_in hRoot v) h

theorem layer_zero_iff (hRoot : P.root ∈ D) (v : V) : P.layer hRoot v = 0 ↔ v ∈ D := by
  constructor
  · intro h
    simpa only [h,ancestor_zero] using P.layer_spec hRoot v
  · intro h
    exact Nat.eq_zero_of_le_zero (P.layer_le hRoot (i := 0) h)

theorem layer_parent (hRoot : P.root ∈ D) {v : V} (hv : v ∉ D) :
    P.layer hRoot (P.parent v)+1 = P.layer hRoot v := by
  have hP := P.layer_spec hRoot (P.parent v)
  rw [P.ancestor_parent] at hP
  have hUpper := P.layer_le hRoot hP
  have hNonzero : 0 < P.layer hRoot v :=
    Nat.pos_of_ne_zero (fun e => hv ((P.layer_zero_iff hRoot v).mp e))
  have hRewrite : P.layer hRoot v-1+1 = P.layer hRoot v := by omega
  have h : P.ancestor (P.layer hRoot v-1) (P.parent v) ∈ D := by
    rw [P.ancestor_parent,hRewrite]
    exact P.layer_spec hRoot v
  have hLower := P.layer_le hRoot h
  omega

theorem ancestor_closed {D : Finset V}
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v : V} (hv : v ∈ D) {n : ℕ} (hn : n ≤ P.depth v) : P.ancestor n v ∈ D := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [P.ancestor_succ]
    have hDepth := P.depth_ancestor (show n ≤ P.depth v by omega)
    exact hClosed _ (ih (by omega)) (by omega)

theorem layers_add (hRoot : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v : V} {n : ℕ} (hn : n ≤ P.depth v) (hOut : P.ancestor n v ∉ D) :
    P.layer hRoot v = P.layer hRoot (P.ancestor n v)+n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [← P.ancestor_parent] at hOut ⊢
    have hDepth := P.parent_depth v (by omega)
    have hn' : n ≤ P.depth (P.parent v) := by omega
    have hp : P.parent v ∉ D := fun hv => hOut (P.ancestor_closed hClosed hv hn')
    have hv : v ∉ D := fun hv => hp (hClosed v hv (by omega))
    have hStep := P.layer_parent hRoot hv
    have hRec := ih hn' hOut
    omega

noncomputable def descendantSet (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => v ∈ P.segment (P.depth u) u)

theorem pos_layer_branches_disjoint (hRoot : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v w : V} {i : ℕ} (hi : 0 < i)
    (hv : P.layer hRoot v = i) (hw : P.layer hRoot w = i) (hne : v ≠ w) :
    Disjoint (P.descendantSet v) (P.descendantSet w) := by
  classical
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨j,hj,h₁⟩ := P.mem_segment.mp (Finset.mem_filter.mp hs).2
  obtain ⟨k,hk,h₂⟩ := P.mem_segment.mp (Finset.mem_filter.mp ht).2
  have hvOut : v ∉ D := fun h => by
    have hZero := (P.layer_zero_iff hRoot v).mpr h
    omega
  have hwOut : w ∉ D := fun h => by
    have hZero := (P.layer_zero_iff hRoot w).mpr h
    omega
  have hJ := P.layers_add hRoot hClosed hj (by rw [h₁]; exact hvOut)
  have hK := P.layers_add hRoot hClosed hk (by rw [h₂]; exact hwOut)
  rw [h₁,hv] at hJ
  rw [h₂,hw] at hK
  have hEq : j = k := by omega
  rw [hEq] at h₁
  exact hne (h₁.symm.trans h₂)

end ParentDepth

end Lax902677Proofs.Compact
