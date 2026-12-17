import Lax902677Proofs.Core.BranchFromLayer
import Lax902677Proofs.Core.BranchStart
import Lax902677Proofs.Core.OrdinaryLightProfile
import Lax902677Proofs.Core.PartialRows
import Lax902677Proofs.Core.ProfileQuotas
import Lax902677Proofs.Core.RemainingCases
import Lax902677Proofs.Core.ReservoirEnvelope
import Lax902677Proofs.Core.ReservoirFinish
import Lax902677Proofs.Core.ReservoirTerminalGraph

/-! ## Induced Rows -/

section

/-! A fully restored partial table certifies the induced graph on its
assigned vertices, with the exact omitted integer colour. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] [Finite V] {T : SimpleGraph V} {root : V} {parent : V → V}

def retained (P : PartialRows parent root) : Set V := {v | v ∈ P.used}

theorem to_induced_integer_labelling (hT : T.IsTree) (O : RootedOrientation T root)
    (P : PartialRows parent root) (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : P.temporary = ∅) {missing : ℤ} (hBalanced : P.Balanced missing) :
    let label (v : P.retained) := P.value v.val
    Function.Injective label ∧ IsRootedIntegerLabelling (T.induce P.retained) ⟨root,P.root_used⟩ label ∧
      missing ∈ Set.range label ∧
      Set.range (fun e : (T.induce P.retained).edgeSet => edgeSum label e.val) =
        Set.range label \ {missing} := by
  classical
  let L (v : P.retained) := P.value v.val
  let H := T.induce P.retained
  let verts : List P.retained := P.used.attach.map (fun w => ⟨w.val,w.property⟩)
  let toVertex (v : {v : V // v ∈ P.children}) : P.retained := by
    have hv : v.val ∈ P.used.filter (fun w : V => decide (w ≠ root)) := v.property
    exact ⟨v.val,(List.mem_filter.mp hv).1⟩
  let toChild (v : {v : V // v ∈ P.children}) : {v : V // v ≠ root} := by
    have hv : v.val ∈ P.used.filter (fun w : V => decide (w ≠ root)) := v.property
    exact ⟨v.val,of_decide_eq_true (List.mem_filter.mp hv).2⟩
  let toParent (v : {v : V // v ∈ P.children}) : P.retained := by
    let child := toChild v
    have hu : child.val ∈ P.used := (toVertex v).property
    have hUse : parent child.val ∈ P.used :=
      P.parent_used _ hu child.property (by simp [hTemp])
    have hNeighbour : O.parent child ∈ P.retained := hParent child ▸ hUse
    exact ⟨O.parent child,hNeighbour⟩
  let toEdge (v : {v : V // v ∈ P.children}) : H.edgeSet :=
    ⟨s(toVertex v,toParent v),O.adjacent (toChild v)⟩
  let edges := P.children.attach.map toEdge
  have hVerts (v : P.retained) : v ∈ verts :=
    List.mem_map.mpr ⟨⟨v.val,v.property⟩,List.mem_attach _ _,Subtype.ext rfl⟩
  have hEdges (e : H.edgeSet) : e ∈ edges := by
    let embed := (SimpleGraph.Embedding.induce (G := T) P.retained).toHom.mapEdgeSet
    have go (a b : P.retained) (hab : H.Adj a b) : (⟨s(a,b),hab⟩ : H.edgeSet) ∈ edges := by
      obtain ⟨child,hEdge⟩ := (O.edgeEquiv hT).surjective (embed ⟨s(a,b),hab⟩)
      have hEq : s(child.val,O.parent child) = s(a.val,b.val) := congrArg Subtype.val hEdge
      rcases (Sym2.mk_eq_mk_iff (p := (child.val,O.parent child))
        (q := (a.val,b.val))).mp hEq with he | he
      · have hV : child.val = a.val := congrArg Prod.fst he
        have hP : O.parent child = b.val := congrArg Prod.snd he
        have hChild : child.val ∈ P.children :=
          List.mem_filter.mpr ⟨hV.symm ▸ a.property,decide_eq_true child.property⟩
        refine List.mem_map.mpr ⟨⟨child.val,hChild⟩,List.mem_attach _ _,?_⟩
        apply Subtype.ext
        change s(toVertex ⟨child.val,hChild⟩,toParent ⟨child.val,hChild⟩) = s(a,b)
        have hA : toVertex ⟨child.val,hChild⟩ = a := Subtype.ext hV
        have hB : toParent ⟨child.val,hChild⟩ = b := Subtype.ext hP
        rw [hA,hB]
      · have hV : child.val = b.val := congrArg Prod.fst he
        have hP : O.parent child = a.val := congrArg Prod.snd he
        have hChild : child.val ∈ P.children :=
          List.mem_filter.mpr ⟨hV.symm ▸ b.property,decide_eq_true child.property⟩
        refine List.mem_map.mpr ⟨⟨child.val,hChild⟩,List.mem_attach _ _,?_⟩
        apply Subtype.ext
        change s(toVertex ⟨child.val,hChild⟩,toParent ⟨child.val,hChild⟩) = s(a,b)
        have hA : toVertex ⟨child.val,hChild⟩ = b := Subtype.ext hV
        have hB : toParent ⟨child.val,hChild⟩ = a := Subtype.ext hP
        rw [hA,hB,Sym2.eq_swap]
    rcases e with ⟨e,he⟩
    revert he
    exact e.inductionOn fun a b he => go a b he
  have hLabels : verts.map L = P.rows.map Prod.snd := by
    simp only [verts,L,List.map_map,Function.comp_def]
    rw [List.attach_map_val]
    exact map_rowLabel P.keys_nodup
  have hGraphCols : edges.map (fun e => edgeSum L e.val) = P.colours := by
    rw [colours,← List.attach_map_subtype_val P.children]
    simp only [edges,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro v _
    have hv : v.val ∈ P.used.filter (fun w : V => decide (w ≠ root)) := v.property
    let w : {v : V // v ≠ root} := ⟨v.val,of_decide_eq_true (List.mem_filter.mp hv).2⟩
    change P.value v.val + P.value (O.parent w) = P.colour v.val
    rw [← hParent w]
    simp [colour,hTemp,w]
  have hPerm : (missing :: edges.map (fun e => edgeSum L e.val)).Perm (verts.map L) := by
    rwa [hLabels,hGraphCols]
  have hL : (verts.map L).Nodup := hLabels.symm ▸ P.values_nodup
  obtain ⟨hInj,hExact,hMissing,hNot⟩ := rootedInteger_of_colour_permutation
    (⟨root,P.root_used⟩ : P.retained) L P.root_value verts edges missing hVerts hEdges hL hPerm
  refine ⟨hInj,hExact,hMissing,?_⟩
  ext x
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨?_,hNot e.val e.property⟩
    obtain ⟨v,_,he⟩ := List.mem_map.mp (hPerm.mem_iff.mp
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,hEdges e,rfl⟩)))
    exact ⟨v,he⟩
  · rintro ⟨⟨v,rfl⟩,hne⟩
    have hx := hPerm.mem_iff.mpr (List.mem_map.mpr ⟨v,hVerts v,rfl⟩)
    obtain ⟨e,_,he⟩ := List.mem_map.mp ((List.mem_cons.mp hx).resolve_left hne)
    exact ⟨e,he⟩

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Ordinary Finish -/

section

/-! Convert the finished ordinary row table into the graph labelling
consumed by the one-hub and quota-rotation conclusions. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V} {root : V} {parent : V → V}

private theorem range_iso_label {W U : Type*} {G₀ : SimpleGraph W} {G₁ : SimpleGraph U}
    (f : G₀ ≃g G₁) (label : U → ℤ) : Set.range (label ∘ f) = Set.range label := by
  ext x
  exact ⟨fun ⟨v,h⟩ => ⟨f v,h⟩,fun ⟨v,h⟩ => ⟨f.symm v,by simpa only [Function.comp_apply,f.apply_symm_apply]⟩⟩

private theorem range_iso_edgeSum {W U : Type*} {G₀ : SimpleGraph W} {G₁ : SimpleGraph U}
    (f : G₀ ≃g G₁) (label : U → ℤ) :
    Set.range (fun e : G₀.edgeSet => edgeSum (label ∘ f) e.val) =
      Set.range (fun e : G₁.edgeSet => edgeSum label e.val) := by
  ext x
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨⟨Sym2.map f e.val,f.map_mem_edgeSet_iff.mpr e.property⟩,(edgeSum_comp _ _ _).symm⟩
  · rintro ⟨e,rfl⟩
    refine ⟨⟨Sym2.map f.symm e.val,f.symm.map_mem_edgeSet_iff.mpr e.property⟩,?_⟩
    change edgeSum (label ∘ f) (Sym2.map f.symm e.val) = edgeSum label e.val
    rw [edgeSum_comp]
    rcases e with ⟨e,he⟩
    revert he
    exact e.inductionOn (fun a b _ => by simp)

theorem finish_ordinary_one_hub {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (hT : G.IsTree) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (P : PartialRows parent root) (hTemp : P.temporary = ∅) (hBalanced : P.Balanced 0)
    (hLeaf : ∀ v, v ∉ P.used → IsLeafAt G v root)
    {lo hi : ℤ} (hBounds : ∀ x ∈ P.rows.map Prod.snd, x ∈ Set.Icc lo hi)
    (hSpan : hi-lo < (n:ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let zeroLeaves : Set V := P.retainedᶜ
  let hub : (zeroLeavesᶜ : Set V) := ⟨root,by simp [zeroLeaves,retained,P.root_used]⟩
  let f : G.induce zeroLeavesᶜ ≃g G.induce P.retained :=
    ⟨⟨fun v => ⟨v.val,by simpa [zeroLeaves] using v.property⟩,
      fun v => ⟨v.val,by simpa [zeroLeaves] using v.property⟩,
      fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩,Iff.rfl⟩
  let old : P.retained → ℤ := fun v => P.value v.val
  obtain ⟨hInj,hInteger,hZero,hBalance⟩ := P.to_induced_integer_labelling hT O hParent hTemp hBalanced
  have hDistinct := hInteger.2.2.2.1
  have hCovered : Set.MapsTo (edgeSum (old ∘ f)) (G.induce zeroLeavesᶜ).edgeSet
      (Set.range (old ∘ f)) := by
    intro e he
    rw [range_iso_label f old]
    have hR : edgeSum (old ∘ f) e ∈ Set.range
        (fun a : (G.induce zeroLeavesᶜ).edgeSet => edgeSum (old ∘ f) a.val) := ⟨⟨e,he⟩,rfl⟩
    rw [range_iso_edgeSum f old,hBalance] at hR
    exact hR.1
  have hWidth : hi + 1 - lo ≤ (n:ℤ) := by omega
  have hRange (v : (zeroLeavesᶜ : Set V)) : (old ∘ f) v ∈ Set.Icc lo hi :=
    hBounds _ (P.value_mem_rows (f v).property)
  have hWidth' (u v : (zeroLeavesᶜ : Set V)) : ((old ∘ f) u-(old ∘ f) v).natAbs < n :=
    int_span_of_Ico ⟨(hRange u).1,Int.lt_add_one_iff.mpr (hRange u).2⟩
      ⟨(hRange v).1,Int.lt_add_one_iff.mpr (hRange v).2⟩ hWidth
  obtain ⟨full,hFull,_⟩ := rainbow_of_one_hub_integer_partial G hCard zeroLeaves hub
    (fun v => hLeaf v.val v.property) (old ∘ f) P.root_value (hInj.comp f.injective)
    (hDistinct.comp_iso f) hCovered hWidth'
  exact ⟨full,hFull⟩

theorem finish_ordinary_multi_hub {n : ℕ} [NeZero n] (hCard : Nat.card V = n)
    (hT : G.IsTree) (O : RootedOrientation G root)
    (hParent : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (P : PartialRows parent root) (hTemp : P.temporary = ∅) {z hi : ℤ}
    (hBalanced : P.Balanced z) (hBounds : ∀ a ∈ P.rows.map Prod.snd, a ∈ Set.Icc z hi)
    (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V)) (hRoot : hub.val = root)
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (zeroLeavesᶜ : Set V))
    (hUse : ∀ v : (zeroLeavesᶜ : Set V), v ∉ pending ↔ v.val ∈ P.used)
    (hNoZero : ∀ v ∈ P.used, v ∉ zeroLeaves)
    (hHub : hub ∉ pending)
    (parentLeaf : pending → (pendingᶜ : Set (zeroLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce zeroLeavesᶜ) v.val (parentLeaf v).val)
    (keys : List pending) (hKeys : keys.Nodup) (hAll : ∀ v, v ∈ keys)
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas) (hQ : ∀ p ∈ quotas, 0 < p.1)
    (hShifts : (quotaShifts B qPos quotas).Perm (keys.map (fun v => P.value (parentLeaf v).val.val)))
    (hSum : 0 < (quotaShifts B qPos quotas).sum)
    (hHoles : hi-z+1-(P.rows.length:ℤ)+((B:ℤ)-1)*
      ((qPos-reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard:ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  let H := (G.induce zeroLeavesᶜ).induce pendingᶜ
  let f : H ≃g G.induce P.retained :=
    ⟨⟨fun v => ⟨v.val.val,(hUse v.val).mp v.property⟩,
      fun v => ⟨⟨v.val,hNoZero v.val v.property⟩,(hUse _).mpr v.property⟩,
      fun _ => Subtype.ext (Subtype.ext rfl),fun _ => Subtype.ext rfl⟩,Iff.rfl⟩
  let old : P.retained → ℤ := fun v => P.value v.val
  obtain ⟨hInj,hInteger,hZ,hBalance⟩ := P.to_induced_integer_labelling hT O hParent hTemp hBalanced
  have hDistinct := hInteger.2.2.2.1
  let X := (P.rows.map Prod.snd).toFinset
  have hX : Set.range old = (X : Set ℤ) := by
    ext a
    change (∃ v : P.retained, P.value v.val = a) ↔ a ∈ X
    rw [List.mem_toFinset]
    constructor
    · rintro ⟨v,rfl⟩
      exact P.value_mem_rows v.property
    · intro ha
      rw [← map_rowLabel P.keys_nodup] at ha
      obtain ⟨v,hv,hVal⟩ := List.mem_map.mp ha
      exact ⟨⟨v,hv⟩,hVal⟩
  have hZ' : z ∈ X := by
    change z ∈ (X : Set ℤ)
    rw [← hX]
    exact hZ
  have hOldSet : Set.range (old ∘ f) = (X : Set ℤ) := (range_iso_label f old).trans hX
  have hCols : Set.range (fun e : H.edgeSet => edgeSum (old ∘ f) e.val) = (X.erase z : Set ℤ) := by
    rw [range_iso_edgeSum f old,hBalance,hX]
    ext a
    simp [and_comm]
  have hL : ∀ a ∈ X, a ∈ Set.Icc z hi := fun a h => hBounds a (List.mem_toFinset.mp h)
  have hFall (j : ℕ) (hj : 0 < j) : z-(j:ℤ)*(B:ℤ) ∉ X := by
    intro hz
    have h := (hL _ hz).1
    have hp : 0 < (j:ℤ)*(B:ℤ) := by positivity
    change z ≤ z-(j:ℤ)*(B:ℤ) at h
    omega
  have hOldZero : (old ∘ f) ⟨hub,hHub⟩ = 0 := by
    change P.value hub.val = 0
    rw [hRoot,P.root_value]
  have hCount : X.card = P.rows.length := by
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
  exact rainbow_of_quota_rotations hCard zeroLeaves hub hZeroLeaves pending parentLeaf hLeaf hHub
    (old ∘ f) hOldZero (hInj.comp f.injective) (hDistinct.comp_iso f) keys hKeys hAll hZ' hOldSet hCols hL
    hB quotas hQ hFall hShifts (sub_lt_self _ hSum) (by simpa only [hCount] using hHoles)

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Ordinary Table Finish -/

section

/-! Finish a profile directly from its restored row tables. The count
spent at each hub is read from the table, so the exact residual quotas
agree with the asymptotic displacement calculation. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter
open scoped BigOperators Topology

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure OrdinaryIntegerTable (i : ℕ) (hT : (G i).IsTree) (L : MultiHubLabels p.limit) (C K : ℕ) where
  rows : PartialRows (ParentDepth.ofTree hT (p.hubs i L.root)).parent (p.hubs i L.root)
  least : ℤ
  upper : ℤ
  actual : rows.temporary = ∅
  balanced : rows.Balanced least
  covers : ∀ v ∈ p.offHubVertices i, v ∈ rows.used
  hubValues : ∀ j, rows.value (p.hubs i j) = L.label j
  range : ∀ x ∈ rows.rows.map Prod.snd, x ∈ Set.Icc least upper
  span : upper-least ≤ (C*(p.offHubVertices i).card : ℕ)
  draw : ∀ j, ((directLeavesFinset (G i) (p.hubs i j)) ∩ rows.used.toFinset).card ≤
    K*(p.offHubVertices i).card

namespace OrdinaryIntegerTable

variable {p} {i C K : ℕ} {hT : (G i).IsTree} {L : MultiHubLabels p.limit}
  (R : OrdinaryIntegerTable p i hT L C K)

noncomputable def drawn (j : Fin p.count) : ℕ :=
  ((directLeavesFinset (G i) (p.hubs i j)) ∩ R.rows.used.toFinset).card

noncomputable def unused (j : Fin p.count) : Finset (Fin (n i)) :=
  (directLeavesFinset (G i) (p.hubs i j)) \ R.rows.used.toFinset

theorem drawn_le (j : Fin p.count) :
    R.drawn j ≤ leafNeighbourCount (G i) (p.hubs i j) := by
  simpa [drawn,directLeavesFinset_card] using Finset.card_le_card
    (Finset.inter_subset_left (s₁ := directLeavesFinset (G i) (p.hubs i j))
      (s₂ := R.rows.used.toFinset))

theorem unused_card (j : Fin p.count) :
    (R.unused j).card = leafNeighbourCount (G i) (p.hubs i j)-R.drawn j := by
  rw [unused,Finset.card_sdiff,directLeavesFinset_card,drawn,Finset.inter_comm]

def usedSet : Set (Fin (n i)) := {v | v ∈ R.rows.used}

theorem unused_spec (j : Fin p.count) (v : Fin (n i)) :
    v ∈ R.unused j ↔ IsLeafAt (G i) v (p.hubs i j) ∧ v ∉ R.rows.used := by
  simp [unused]

theorem unused_disjoint {a b : Fin p.count} (h : a ≠ b) : Disjoint (R.unused a) (R.unused b) :=
  Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (directLeavesFinset_disjoint ((p.hubs i).injective.ne h))

theorem unused_iff (v : Fin (n i)) :
    v ∉ R.rows.used ↔ ∃ j, v ∈ R.unused j := by
  constructor
  · intro hv
    have he : v ∉ p.offHubVertices i := fun h => hv (R.covers v h)
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (by
      by_contra h
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
    exact ⟨j,(R.unused_spec j v).mpr ⟨mem_directLeavesFinset.mp hj,hv⟩⟩
  · rintro ⟨j,hj⟩
    exact ((R.unused_spec j v).mp hj).2

noncomputable def selected (L : MultiHubLabels p.limit) : List (Fin p.count) :=
  L.positive :: L.negativeIndices.toList

private theorem selected_nodup : (selected L).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,L.negativeIndices.nodup_toList⟩
  simp [L.mem_negativeIndices]

private theorem selected_mem (j : Fin p.count) : j ∈ selected L ↔ j ≠ L.root := by
  simp only [selected,List.mem_cons,Finset.mem_toList,L.mem_negativeIndices]
  exact ⟨fun h => h.elim (fun e => e.symm ▸ L.different) And.left,
    fun h => or_iff_not_imp_left.mpr (fun he => ⟨h,he⟩)⟩

noncomputable def pendingList : List (Fin (n i)) :=
  (selected L).flatMap (fun j => (R.unused j).toList)

theorem pendingList_nodup : R.pendingList.Nodup := by
  apply List.nodup_flatMap.mpr
  exact ⟨fun j _ => (R.unused j).nodup_toList, selected_nodup.imp (fun {a b} h =>
    List.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp (R.unused_disjoint h)
      (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)))⟩

theorem pendingList_mem (v : Fin (n i)) :
    v ∈ R.pendingList ↔ v ∉ R.unused L.root ∧ v ∉ R.rows.used := by
  rw [pendingList,List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,hv⟩
    have ht := Finset.mem_toList.mp hv
    exact ⟨fun h => Finset.disjoint_left.mp (R.unused_disjoint ((selected_mem j).mp hj)) ht h,
      (R.unused_spec j v).mp ht |>.2⟩
  · rintro ⟨hn,hu⟩
    obtain ⟨j,hj⟩ := (R.unused_iff v).mp hu
    have he : j ≠ L.root := fun h => hn (h ▸ hj)
    exact ⟨j,(selected_mem j).mpr he,Finset.mem_toList.mpr hj⟩

theorem quotaShifts_match (hHub : ∀ j, p.hubs i j ∈ skeletonVertices (G i)) :
    let q := fun j => leafNeighbourCount (G i) (p.hubs i j)-R.drawn j
    R.pendingList.map (R.rows.value ∘ (ParentDepth.ofTree hT (p.hubs i L.root)).parent) =
      quotaShifts L.B (q L.positive) (L.negativeQuotas q) := by
  classical
  intro q
  have hAt (j : Fin p.count) :
      (R.unused j).toList.map (R.rows.value ∘ (ParentDepth.ofTree hT (p.hubs i L.root)).parent) =
        List.replicate (q j) (L.label j) := by
    have he : ((R.unused j).toList.map (R.rows.value ∘ (ParentDepth.ofTree hT (p.hubs i L.root)).parent)) =
        (R.unused j).toList.map (fun _ => L.label j) := by
      apply List.map_congr_left
      intro v hv
      have hLeaf := ((R.unused_spec j v).mp (Finset.mem_toList.mp hv)).1
      change R.rows.value ((ParentDepth.ofTree hT (p.hubs i L.root)).parent v) = _
      rw [parent_of_direct_leaf i hT (hHub L.root) (mem_directLeavesFinset.mpr hLeaf),R.hubValues]
    rw [he]
    change List.map (Function.const _ (L.label j)) _ = _
    rw [List.map_const,Finset.length_toList,R.unused_card]
  rw [pendingList,selected,List.flatMap_cons,List.map_append,hAt,L.positiveShift,List.map_flatMap]
  simp only [quotaShifts,negativeShifts,MultiHubLabels.negativeQuotas,List.map_map]
  congr 1
  rw [← List.flatMap_def]
  apply List.flatMap_congr
  intro j hj
  rw [hAt]
  have hh := (L.mem_negativeIndices _).mp (Finset.mem_toList.mp hj)
  have hNeg := (L.negativeRange j hh.1 hh.2).2
  dsimp only [Function.comp_apply]
  rw [show -((L.label j).natAbs : ℤ) = L.label j by omega]

theorem finish (hHub : ∀ j, p.hubs i j ∈ skeletonVertices (G i)) :
    let q := fun j => leafNeighbourCount (G i) (p.hubs i j)-R.drawn j
    0 < (quotaShifts L.B (q L.positive) (L.negativeQuotas q)).sum →
    ((C*(p.offHubVertices i).card+1 : ℕ):ℤ)+((L.B:ℤ)-1)*
      ((q L.positive-reservedPos L.B (L.negativeQuotas q) : ℕ):ℤ) ≤ (q L.root:ℤ) →
    ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  intro q hSum hHoles
  let root := p.hubs i L.root
  let O := RootedOrientation.ofTree hT root
  let zeros := (R.unused L.root : Set (Fin (n i)))
  let excluded := R.usedSetᶜ
  have hRoot : root ∈ R.usedSet := R.rows.root_used
  have hSub : zeros ⊆ excluded := fun v hv => ((R.unused_spec L.root v).mp hv).2
  let hub : (excludedᶜ : Set (Fin (n i))) := ⟨root,not_not.mpr hRoot⟩
  have hRanges : (excludedᶜ : Set (Fin (n i))) = R.rows.retained := compl_compl R.usedSet
  let iso : (G i).induce excludedᶜ ≃g (G i).induce R.rows.retained :=
    ⟨Equiv.setCongr hRanges, Iff.rfl⟩
  let old : (excludedᶜ : Set (Fin (n i))) → ℤ := fun v => R.rows.value v.val
  have hOldEq : old = (fun v : R.rows.retained => R.rows.value v.val) ∘ iso := rfl
  obtain ⟨hInj,hTree,hMem,hBal⟩ := R.rows.to_induced_integer_labelling hT O
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R.actual R.balanced
  let residual := residualLeaves zeros excludedᶜ
  have hRaw (v : Fin (n i)) : v ∈ R.pendingList ↔ v ∉ zeros ∧ v ∉ (excludedᶜ : Set (Fin (n i))) := by
    rw [R.pendingList_mem]
    simp [excluded,zeros,usedSet]
  obtain ⟨keys,hKeys,hCover,hVal⟩ := residual_leaf_keys R.pendingList R.pendingList_nodup hRaw
  let toParent (v : residual) : (excludedᶜ : Set (Fin (n i))) := by
    have hV : v.val.val ∉ R.rows.used := fun h => v.property (not_not.mpr h)
    let j := ((R.unused_iff _).mp hV).choose
    exact ⟨p.hubs i j,not_not.mpr (R.covers _ (p.core_subset_offHub i ((p.core_mem_iff i _).mpr (hHub j))))⟩
  have hLeaf (v : residual) : IsLeafAt (G i) v.val.val (toParent v).val := by
    have hv : v.val.val ∉ R.rows.used := fun h => v.property (not_not.mpr h)
    exact ((R.unused_spec _ _).mp (((R.unused_iff _).mp hv).choose_spec)).1
  have hParentEq (v : residual) :
      (ParentDepth.ofTree hT root).parent v.val.val = (toParent v).val :=
    parent_of_direct_leaf i hT (hHub L.root) (mem_directLeavesFinset.mpr (hLeaf v))
  have hDraw :
      (quotaShifts L.B (q L.positive) (L.negativeQuotas q)).Perm (keys.map (old ∘ toParent)) := by
    apply List.Perm.of_eq
    rw [← R.quotaShifts_match hHub, ← hVal,List.map_map]
    apply List.map_congr_left
    intro v hv
    exact congrArg R.rows.value (hParentEq v)
  have hGraph : ((G i).induce excludedᶜ).IsTree :=
    induce_compl_leaves_isTree hT excluded ⟨root,hub.property⟩ (fun v hv => by
      obtain ⟨j,hj⟩ := (R.unused_iff v).mp hv
      exact ((R.unused_spec j v).mp hj).1.subsingleton_neighborSet)
  have hCols : Set.range (fun e : ((G i).induce excludedᶜ).edgeSet => edgeSum old e.val) =
      Set.range old \ {R.least} := by
    rw [hOldEq,iso.surjective.range_comp]
    have he (e : ((G i).induce excludedᶜ).edgeSet) :
        edgeSum ((fun v : R.rows.retained => R.rows.value v.val) ∘ iso) e.val =
          edgeSum (fun v : R.rows.retained => R.rows.value v.val) (iso.mapEdgeSet e).val :=
      edgeSum_comp _ _ _
    rw [show (fun e : ((G i).induce excludedᶜ).edgeSet =>
      edgeSum ((fun v : R.rows.retained => R.rows.value v.val) ∘ iso) e.val) =
        (fun e : ((G i).induce R.rows.retained).edgeSet =>
          edgeSum (fun v : R.rows.retained => R.rows.value v.val) e.val) ∘ iso.mapEdgeSet from funext he,
      iso.mapEdgeSet.surjective.range_comp]
    exact hBal
  have hZCount : zeros.ncard = q L.root := (Set.ncard_coe_finset _).trans (R.unused_card _)
  have hHoles' : R.upper-R.least+1-((Set.range old).ncard : ℤ)+((L.B:ℤ)-1)*
      ((q L.positive-reservedPos L.B (L.negativeQuotas q) : ℕ):ℤ) ≤ (zeros.ncard:ℤ) := by
    rw [hZCount]
    have hh := R.span
    push_cast at hHoles hh
    linarith [show (0:ℤ) ≤ (Set.range old).ncard by positivity]
  letI : NeZero (n i) := ⟨fun h => (p.hubs i L.root).isLt.not_ge (by omega)⟩
  refine rainbow_of_reservoir_exclusions (by simp) hSub hub
    (fun v => ((R.unused_spec L.root v.val).mp v.property).1)
    hGraph old R.rows.root_value (hInj.comp iso.injective) (hTree.2.2.2.1.comp_iso iso)
    (fun v => R.range _ (R.rows.value_mem_rows (not_not.mp v.property))) hCols
    toParent hLeaf keys hKeys hCover L.stepB_pos _ (L.quotas_bounds q).1 hDraw hSum hHoles'

end OrdinaryIntegerTable

theorem eventually_rainbow_of_ordinary_tables
    (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (L : MultiHubLabels p.limit) {C K : ℕ}
    (hTables : ∀ᶠ i in atTop, Nonempty (p.OrdinaryIntegerTable i (hTree i) L C K)) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let used i j := if h : Nonempty (p.OrdinaryIntegerTable i (hTree i) L C K)
    then (Classical.choice h).drawn j else 0
  have hCount : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card :=
    hTables.mono (fun i hi j => by simpa [used,hi,OrdinaryIntegerTable.drawn] using (Classical.choice hi).draw j)
  have hAvail : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j) :=
    hTables.mono (fun i hi j => by simpa [used,hi] using (Classical.choice hi).drawn_le j)
  filter_upwards [L.eventually_profile_quota_margin p hn used (C := C) hCount hAvail,
    p.eventually_hubs_in_skeleton hn,hTables] with i hi hHub hNonempty
  exact (Classical.choice hNonempty).finish hHub (by simpa [used,hNonempty] using hi.1)
    (by simpa [used,hNonempty] using hi.2)

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Ordinary Ends -/

section

/-! The ordinary branch only needs finite row constructions on the allocated
places. The profile limits supply the margins for the leaves and the modulus. -/

namespace Lax902677Proofs.Compact

open Filter
open scoped Topology Classical

namespace HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure OrdinarySingleTable (i : ℕ) (hT : (G i).IsTree) (j : Fin p.count) (C : ℕ) where
  rows : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)
  lo : ℤ
  hi : ℤ
  actual : rows.temporary = ∅
  balanced : rows.Balanced 0
  covers : ∀ v ∈ p.offHubVertices i, v ∈ rows.used
  range : ∀ x ∈ rows.rows.map Prod.snd, x ∈ Set.Icc lo hi
  span : hi-lo ≤ (C*(p.offHubVertices i).card : ℕ)

theorem OrdinarySingleTable.finish {p : HubProfile n G} {i : ℕ} {hT : (G i).IsTree}
    {j : Fin p.count} {C : ℕ} (R : p.OrdinarySingleTable i hT j C) (hk : p.count=1)
    (hSmall : C*(p.offHubVertices i).card < n i) :
    ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  letI : NeZero (n i) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (p.hubs i j).isLt)⟩
  have hLeaf (v) (hv : v ∉ R.rows.used) : IsLeafAt (G i) v (p.hubs i j) := by
    have he : v ∉ p.offHubVertices i := fun h => hv (R.covers v h)
    have hIn : v ∈ Finset.univ.biUnion (fun k => directLeavesFinset (G i) (p.hubs i k)) := by
      by_contra h
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨k,_,h⟩ := Finset.mem_biUnion.mp hIn
    have hkj : k=j := Fin.ext (by omega)
    subst k
    exact mem_directLeavesFinset.mp h
  have hs : R.hi-R.lo < (n i : ℤ) := R.span.trans_lt (by exact_mod_cast hSmall)
  exact PartialRows.finish_ordinary_one_hub (Nat.card_fin _) hT (RootedOrientation.ofTree hT (p.hubs i j))
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R.rows R.actual R.balanced hLeaf R.range hs

theorem eventually_ordinary_leaf_supply (hn : Tendsto n atTop atTop) (K : ℕ) :
    ∀ᶠ i in atTop, ∀ j : Fin p.count,
      K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j) := by
  rw [Filter.eventually_all]
  intro j
  filter_upwards [p.eventually_offHub_small hn (1/((K:ℝ)+1)) (by positivity) j] with i h
  have h' : ((p.offHubVertices i).card:ℝ) * (K+1) < leafNeighbourCount (G i) (p.hubs i j) := by
    rw [one_div,inv_mul_eq_div] at h
    exact (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp h
  have h'' : (K:ℝ)*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j) := by
    linarith [Nat.cast_nonneg (α := ℝ) (p.offHubVertices i).card]
  exact_mod_cast h''

end HubProfile

def OrdinarySingleConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G), p.count=1 →
    ∀ (j : Fin p.count) (L : ℕ), ∃ C M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      p.OrdinaryAllocated i L hT j (fun _ => 0) 0 0 M →
      Nonempty (p.OrdinarySingleTable i hT j C)

def OrdinaryMultiConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)
    (labels : MultiHubLabels p.limit) (L : ℕ), ∃ C K M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      (∀ j, K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.OrdinaryAllocated i L hT labels.root labels.label labels.B 1 M →
      Nonempty (p.OrdinaryIntegerTable i hT labels C K)

theorem ordinary_hub_branch_of_constructions (one : OrdinarySingleConstruction)
    (many : OrdinaryMultiConstruction) : HubBranch true := by
  intro n G hn hTree p _hStar hGrowing hFew
  change p.SmallHeavy at hFew
  by_cases hk : p.count=1
  · let j : Fin p.count := ⟨0,p.count_pos⟩
    obtain ⟨L,hL⟩ := p.eventually_ordinary_one_hub_allocated hn hTree hGrowing hFew hk j
    obtain ⟨C,M,hBuild⟩ := one p hk j L
    apply Filter.Eventually.frequently
    filter_upwards [hL M,p.eventually_reservoir_span_small hn C] with i hAlloc hSpan
    obtain ⟨table⟩ := hBuild i (hTree i) hAlloc
    exact table.finish hk hSpan
  · obtain ⟨labels⟩ := exists_multi_hub_labels p.limit p.positive_limit (by have := p.count_pos; omega)
    obtain ⟨L,hL⟩ := p.eventually_ordinary_multi_hub_allocated hn hTree hGrowing hFew labels
    obtain ⟨C,K,M,hBuild⟩ := many p labels L
    apply Filter.Eventually.frequently
    apply p.eventually_rainbow_of_ordinary_tables hn hTree labels (C := C) (K := K)
    filter_upwards [hL M,p.eventually_ordinary_leaf_supply hn K] with i hAlloc hSupply
    exact hBuild i (hTree i) hSupply hAlloc

end Lax902677Proofs.Compact

end

/-! ## Branch Single -/

section

/-! In the single-hub sibling case, all layers can be closed after
scaling by one common factorial per level. -/

namespace Lax902677Proofs.Compact.HubProfile.SiblingPlan

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def closingSize (K : ℕ) := 8*K+2^(8*K)

set_option maxHeartbeats 1400000 in
theorem single (L B K : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
      {p : HubProfile n G} {i} {hT : (G i).IsTree} {j : Fin p.count},
      p.SiblingPlan i L hT j (fun _ => 0) B K 0 → Nonempty (p.OrdinarySingleTable i hT j C) := by
  let c : ℤ := (closingSize K).factorial
  have hc : 0 < c := by dsimp only [c]; exact_mod_cast Nat.factorial_pos (closingSize K)
  obtain ⟨F,hF⟩ := InitialOrdinaryTable.branchFullHeight_linear K B (ordinaryCapacity 800 L)
    (ordinaryDepth+1) 1 B 0 1 c hc.le
  refine ⟨2*F,?_⟩
  intro n G p i hT j S
  obtain ⟨R⟩ := S.repair
  let D := ParentDepth.ofTree hT (p.hubs i j)
  let O := RootedOrientation.ofTree hT (p.hubs i j)
  let pool := TripleSupplies.single (Fin (ordinaryDepth+1) × Fin R.batches) R.P S.tab.active (closingSize K)
  have hTrunk (v) (hv : v ∈ S.trunk) : v ∈ R.P.used :=
    (R.kept _ ((S.tab.use _).mpr (.inl (S.trunkFixed hv)))).1
  obtain ⟨P,hPhase⟩ := RetainedBranch.finish_layers (D := D) O
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R.P R.actual S.tab.active ∅
    S.A R.branch (8*K) R.disjoint R.hull (by simp) (by simp) R.ready R.count pool
    S.trunk S.gTrunk hTrunk (fun _ hv => S.tab.active_parent S.hg hv) S.depth R.capacity R.domain
    (Finset.Subset.refl _) hc (by norm_num) (by norm_num) R.balanced S.height S.height_nonneg R.bound
  rw [ParentDepth.heldSet_empty] at hPhase
  have hPow : 0 < c^(ordinaryDepth+1) := pow_pos hc _
  obtain ⟨Q,_,hQ⟩ := S.tab.restore_pairs S.hg S.heavy_fixed R.P P R.kept S.tab.active ∅ ∅
    (c^(ordinaryDepth+1)) _ hPow (layerHeight_nonneg hc.le S.height_nonneg _) (by positivity)
    hPhase (fun _ hv ha => (Finset.mem_sdiff.mp ha).2 (List.mem_toFinset.mpr hv)) (Finset.empty_subset _)
  let h := (p.offHubVertices i).card
  have hLow := Finset.card_le_card S.tab.active_subset
  have hHeight := hF h S.tab.active.card S.tab.requests.reserve.card S.tab.active.card
    S.positive hLow S.reserve_size (by simpa using hLow)
  let upper := (F:ℤ)*h
  refine ⟨⟨Q,-upper,upper,hQ.temporary,hQ.balanced,
    fun v hv => hQ.covers v hv (Finset.notMem_empty _),?_,?_⟩⟩
  · intro x hx
    exact abs_le.mp ((hQ.bound x hx).trans hHeight)
  · change upper - -upper ≤ ((2*F*h : ℕ):ℤ)
    unfold upper
    push_cast
    linarith

end Lax902677Proofs.Compact.HubProfile.SiblingPlan

end
