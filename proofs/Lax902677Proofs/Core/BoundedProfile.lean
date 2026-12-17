import Lax902677Proofs.BoundedResidualInput
import Lax902677Proofs.Core.HubProfile
import Lax902677Proofs.Core.PaletteRouting
import Lax902677Proofs.Core.QuotaRotations
import Lax902677Proofs.Core.ReservoirFinish

/-! ## Core Shift Budget -/

section

/-! Route allocation changes the direct-leaf shift total by only a bounded amount. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

variable {V : Type*} [Finite V] {G : SimpleGraph V}

noncomputable def fullCoreShift (G : SimpleGraph V) (label : skeletonVertices G → ℤ) : ℤ := by
  classical
  let : Fintype (skeletonVertices G) := Fintype.ofFinite _
  exact ∑ c : skeletonVertices G, label c * leafNeighbourCount G c.val

theorem core_shift_budget (hG : G.Connected) (g : skeletonVertices G)
    {r : ℕ} (chosen : Fin r ↪ V)
    (hChosen : ∀ i, chosen i ∉ skeletonVertices G ∧ chosen i ∉ leafNeighbours G g.val)
    (label : skeletonVertices G → ℤ) (hZero : label g = 0) {B : ℤ}
    (hB : 0 ≤ B) (hMagnitude : ∀ c, |label c| ≤ B)
    (shifts : residualLeaves (leafNeighbours G g.val) (skeletonVertices G ∪ Set.range chosen) → ℤ)
    (hShifts : ∀ w, ∃ c : skeletonVertices G, IsLeafAt G w.val.val c.val ∧ shifts w = label c) :
    ∃ keys : List (residualLeaves (leafNeighbours G g.val) (skeletonVertices G ∪ Set.range chosen)),
      keys.Nodup ∧ (∀ w, w ∈ keys) ∧
      |fullCoreShift G label - (keys.map shifts).sum| ≤ B * (r : ℤ) := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let : Fintype (skeletonVertices G) := Fintype.ofFinite _
  let pending := residualLeaves (leafNeighbours G g.val) (skeletonVertices G ∪ Set.range chosen)
  let : Fintype pending := Fintype.ofFinite _
  let keys := (Finset.univ : Finset pending).toList
  have hExists (w : V) : ∃ c : skeletonVertices G, w ∉ skeletonVertices G → IsLeafAt G w c.val := by
    by_cases hw : w ∈ skeletonVertices G
    · exact ⟨g,fun h => (h hw).elim⟩
    · obtain ⟨c,hc,h⟩ := outside_skeleton_leaf_at_skeleton hG g.property hw
      exact ⟨⟨c,hc⟩,fun _ => h⟩
  choose owner hOwner using hExists
  let all : Finset V := Finset.univ.filter (fun w => w ∉ skeletonVertices G)
  let removed := (Finset.univ : Finset (Fin r)).map chosen
  let zero := directLeavesFinset G g.val
  let incl : pending ↪ V := ⟨fun w => w.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let carrier := (Finset.univ : Finset pending).map incl
  let val (w : V) := label (owner w)
  have hAll (c : skeletonVertices G) :
      all.filter (fun w => owner w = c) = directLeavesFinset G c.val := by
    ext w
    rw [Finset.mem_filter,mem_directLeavesFinset]
    constructor
    · rintro ⟨hw,rfl⟩
      exact hOwner w (Finset.mem_filter.mp hw).2
    · intro hw
      have hOut := leaf_outside_skeleton hw
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOut⟩,Subtype.ext (hw.2 _ (hOwner w hOut).1)⟩
  have hTotal : fullCoreShift G label = ∑ w ∈ all, val w := by
    change (∑ c : skeletonVertices G, label c * leafNeighbourCount G c.val) = _
    calc
      _ = ∑ c : skeletonVertices G, ∑ w ∈ all, if owner w = c then label c else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← Finset.sum_filter,hAll,Finset.sum_const,nsmul_eq_mul,directLeavesFinset_card]
        ac_rfl
      _ = ∑ w ∈ all, ∑ c : skeletonVertices G, if owner w = c then label c else 0 := Finset.sum_comm
      _ = _ := by simp [val,eq_comm]
  have hOldZero : ∀ w ∈ zero, val w = 0 := by
    intro w hw
    have hLeaf : IsLeafAt G w g.val := mem_directLeavesFinset.mp hw
    have he : owner w = g := Subtype.ext (hLeaf.2 _ (hOwner w (leaf_outside_skeleton hLeaf)).1)
    change label (owner w) = 0
    rw [he,hZero]
  have hCarrierOut {w} (hw : w ∈ carrier) : w ∉ skeletonVertices G ∪ Set.range chosen := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hw
    exact t.property
  have hCarrierNoZero {w} (hw : w ∈ carrier) : w ∉ leafNeighbours G g.val := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hw
    exact t.val.property
  have hDisj₁ : Disjoint carrier removed := by
    apply Finset.disjoint_left.mpr
    intro w hc hr
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hr
    exact hCarrierOut hc (Or.inr ⟨i,hi⟩)
  have hDisj₂ : Disjoint (carrier ∪ removed) zero := by
    apply Finset.disjoint_left.mpr
    intro w hcz hz
    have hz' : IsLeafAt G w g.val := mem_directLeavesFinset.mp hz
    rcases Finset.mem_union.mp hcz with hc | hr
    · exact hCarrierNoZero hc hz'
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
      exact (hChosen i).2 hz'
  have hPartition : all = (carrier ∪ removed) ∪ zero := by
    ext w
    constructor
    · intro h
      by_cases hAtZero : IsLeafAt G w g.val
      · exact Finset.mem_union_right _ (mem_directLeavesFinset.mpr hAtZero)
      by_cases hChosenW : w ∈ Set.range chosen
      · obtain ⟨i,hi⟩ := hChosenW
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩))
      have hOld := (Finset.mem_filter.mp h).2
      let t : pending := ⟨⟨w,hAtZero⟩,fun h => h.elim hOld hChosenW⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩))
    · intro h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with hc | hr
        · exact fun hc' => hCarrierOut hc (Or.inl hc')
        · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
          exact (hChosen i).1
      · exact leaf_outside_skeleton (mem_directLeavesFinset.mp h)
  have hCarrier : ∑ w ∈ carrier, val w = (keys.map shifts).sum := by
    simp only [carrier,Finset.sum_map,keys,Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro w _
    obtain ⟨c,hc,he⟩ := hShifts w
    have hen : IsLeafAt G w.val.val (owner w.val.val).val :=
      hOwner w.val.val (fun h => w.property (Or.inl h))
    have e : owner w.val.val = c := Subtype.ext (hc.2 _ hen.1)
    change val (incl w) = shifts w
    change label (owner w.val.val) = shifts w
    rw [e,he]
  have hDifference : fullCoreShift G label - (keys.map shifts).sum = ∑ w ∈ removed, val w := by
    have hSumZero : ∑ w ∈ zero, val w = 0 := Finset.sum_eq_zero hOldZero
    rw [hTotal,hPartition,Finset.sum_union hDisj₂,Finset.sum_union hDisj₁,hSumZero,add_zero,hCarrier]
    ring
  have hBound : |∑ w ∈ removed, val w| ≤ B * (r : ℤ) := calc
    _ ≤ ∑ w ∈ removed, |val w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ removed, B := Finset.sum_le_sum (fun w _ => hMagnitude (owner w))
    _ = _ := by simp [removed,mul_comm]
  exact ⟨keys,Finset.nodup_toList _,fun w => Finset.mem_toList.mpr (Finset.mem_univ w),
    by rwa [hDifference]⟩

end Lax902677Proofs.Compact

end

/-! ## Quota Grouping -/

section

/-! Group remaining leaves by their nonzero integer shifts. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

noncomputable def shiftQuotas (xs : List ℤ) : NegativeQuotas :=
  ((xs.toFinset.filter (· < 0)).toList.map (fun x => (x.natAbs,xs.count x)))

theorem shiftQuotas_positive (xs : List ℤ) : ∀ q ∈ shiftQuotas xs, 0 < q.1 := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  exact Int.natAbs_pos.mpr (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2.ne

theorem shiftQuotas_bounds {B : ℕ} (xs : List ℤ)
    (hShifts : ∀ x ∈ xs, x = (B : ℤ) ∨ (-(B : ℤ) < x ∧ x < 0)) :
    (∀ q ∈ shiftQuotas xs, q.1 ≤ B) ∧ (shiftQuotas xs).length ≤ B := by
  have hSub : xs.toFinset.filter (· < 0) ⊆ Finset.Ico (-(B : ℤ)) 0 := by
    intro x hx
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hx
    rcases hShifts x (List.mem_toFinset.mp hm) with rfl | ⟨h₁,h₂⟩
    · omega
    · exact Finset.mem_Ico.mpr ⟨h₁.le,h₂⟩
  refine ⟨?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp (hSub (Finset.mem_toList.mp hx))
    omega
  · have h := Finset.card_le_card hSub
    simp only [shiftQuotas,List.length_map,Finset.length_toList]
    exact h.trans (by rw [Int.card_Ico]; simp)

private theorem coe_negativeShifts (quotas : NegativeQuotas) :
    (negativeShifts quotas : Multiset ℤ) =
      (quotas.map (fun q => Multiset.replicate q.2 (-(q.1 : ℤ)))).sum := by
  induction quotas with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨a,j⟩ := q
    change ((List.replicate j (-(a : ℤ)) ++ negativeShifts qs : List ℤ) : Multiset ℤ) = _
    rw [← Multiset.coe_add,Multiset.coe_replicate,ih]
    rfl

theorem shiftQuotas_perm {B : ℕ} (hB : 0 < B) (xs : List ℤ)
    (hShifts : ∀ x ∈ xs, x = (B : ℤ) ∨ x < 0) :
    (quotaShifts B (xs.count (B : ℤ)) (shiftQuotas xs)).Perm xs := by
  classical
  let neg := xs.toFinset.filter (· < 0)
  have hN (x) (hx : x ∈ neg) : -(x.natAbs : ℤ) = x :=
    Int.eq_neg_natAbs_of_nonpos (Finset.mem_filter.mp hx).2.le |>.symm
  have hNeg : (negativeShifts (shiftQuotas xs) : Multiset ℤ) =
      ∑ x ∈ neg, Multiset.replicate (xs.count x) x := by
    rw [coe_negativeShifts]
    change ((neg.toList.map (fun x => (x.natAbs,xs.count x))).map
      (fun q => Multiset.replicate q.2 (-(q.1 : ℤ)))).sum = _
    rw [List.map_map,Finset.sum_map_toList]
    exact Finset.sum_congr rfl (fun x hx => by simp only [Function.comp_apply,hN x hx])
  have hNotB : (B : ℤ) ∉ neg := fun h => (not_lt_of_ge (by positivity)) (Finset.mem_filter.mp h).2
  have hSubset : xs.toFinset ⊆ insert (B : ℤ) neg := by
    intro x hx
    rcases hShifts x (List.mem_toFinset.mp hx) with rfl | hn
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,hn⟩)
  have hFull : ∑ x ∈ insert (B : ℤ) neg, Multiset.replicate (xs.count x) x = (xs : Multiset ℤ) := by
    rw [← Finset.sum_subset hSubset (fun x _ hx => ?_)]
    · simpa [Multiset.nsmul_singleton] using Multiset.toFinset_sum_count_nsmul_eq (xs : Multiset ℤ)
    · have hx' : x ∉ xs := fun h => hx (List.mem_toFinset.mpr h)
      rw [List.count_eq_zero_of_not_mem hx',Multiset.replicate_zero]
  apply Multiset.coe_eq_coe.mp
  change ((List.replicate (xs.count (B : ℤ)) (B : ℤ) ++ negativeShifts (shiftQuotas xs) :
    List ℤ) : Multiset ℤ) = _
  rw [← Multiset.coe_add,Multiset.coe_replicate,hNeg]
  rw [Finset.sum_insert hNotB] at hFull
  exact hFull

private theorem remainderNeg_budget (B : ℕ) (quotas : NegativeQuotas)
    (hB : 0 < B) (hBound : ∀ q ∈ quotas, q.1 ≤ B) :
    -((B : ℤ)^2) * (quotas.length : ℤ) ≤ (remainderNeg B quotas).sum := by
  induction quotas with
  | nil => simp [remainderNeg]
  | cons q qs ih =>
    obtain ⟨a,c⟩ := q
    have ha := hBound (a,c) List.mem_cons_self
    change a ≤ B at ha
    have hTail := ih (fun q hq => hBound _ (List.mem_cons_of_mem _ hq))
    have hHead : -((B : ℤ)^2) ≤ ((c%B : ℕ) : ℤ) * (-(a : ℤ)) := by
      have h₁ : (a : ℤ) ≤ B := by exact_mod_cast ha
      have h₂ : ((c%B : ℕ) : ℤ) ≤ B := by exact_mod_cast (Nat.mod_lt c hB).le
      have h₃ := mul_le_mul h₂ h₁ (by positivity : 0 ≤ (a : ℤ)) (by positivity : 0 ≤ (B : ℤ))
      nlinarith
    change _ ≤ (List.replicate (c % B) (-(a : ℤ)) ++ remainderNeg B qs).sum
    simp only [List.sum_append,List.sum_replicate,nsmul_eq_mul,List.length_cons,Nat.cast_succ]
    nlinarith

theorem quota_leftover_budget {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ q ∈ quotas, 0 < q.1) (hBound : ∀ q ∈ quotas, q.1 ≤ B)
    (hLength : quotas.length ≤ B) (hT : 0 < (quotaShifts B qPos quotas).sum) :
    (B : ℤ) * ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤
      (quotaShifts B qPos quotas).sum + (B : ℤ)^3 := by
  have hEq := quota_remainder_sum B qPos quotas
  have hNonpos := remainderNeg_sum_nonpos B quotas hQuotas
  have hRes : reservedPos B quotas ≤ qPos := by
    by_contra! h
    have h' := mul_neg_of_neg_of_pos (show (qPos : ℤ) - (reservedPos B quotas : ℤ) < 0 by omega)
      (show (0 : ℤ) < B by exact_mod_cast hB)
    linarith
  have hL := remainderNeg_budget B quotas hB hBound
  have hLength' : (quotas.length : ℤ) ≤ B := by exact_mod_cast hLength
  have hPower := mul_le_mul_of_nonneg_left hLength' (sq_nonneg (B : ℤ))
  rw [Nat.cast_sub hRes]
  nlinarith

end Lax902677Proofs.Compact

end

/-! ## Bounded Routing -/

section

/-! The finite, directly counted form of compact bounded-skeleton routing. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues IntegerRayRouting

noncomputable section

private theorem paletteRows_eq_range {W : Type*} {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
    (P : HubPalette s g u v weights) (e : W ≃ Vertex s) :
    (P.paletteRows : Set ℤ) = Set.range (P.label ∘ e) := by
  ext t
  rw [Finset.mem_coe,P.mem_paletteRows,Set.mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e.symm a,by simp⟩
  · rintro ⟨a,rfl⟩
    exact ⟨e a,rfl⟩

private theorem paletteColours_eq_range {W : Type*} {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
    (P : HubPalette s g u v weights) (H : SimpleGraph W) (e : W ≃ Vertex s) :
    (P.paletteColours (H.map e) : Set ℤ) =
      Set.range (fun a : H.edgeSet => edgeSum (P.label ∘ e) a.val) := by
  ext t
  rw [Finset.mem_coe,P.mem_paletteColours,Set.mem_range]
  constructor
  · rintro ⟨a,b,hab,hEval⟩
    have hab' := (SimpleGraph.Iso.map e H).symm.map_adj_iff.mpr hab
    refine ⟨⟨s(e.symm a,e.symm b),hab'⟩,?_⟩
    simpa only [edgeSum_mk,Function.comp_apply,Equiv.apply_symm_apply] using hEval
  · rintro ⟨⟨a,ha⟩,hEval⟩
    revert ha hEval
    refine a.inductionOn ?_
    intro a b hab hEval
    exact ⟨e a,e b,(SimpleGraph.Iso.map e H).map_adj_iff.mpr hab,hEval⟩

def HubPalette.rayWidth {s : ℕ} {g u v : ℝ} {weights : Fin s → ℝ}
    (P : HubPalette s g u v weights) : ℤ :=
  2 * P.parameters.B + P.parameters.A * P.parameters.B + 1 + 2 * P.parameters.A

/-- If the leaf quotas dominate the fixed routing interval and the total
displacement has the required margin, the compact core routes and rotations
give a rainbow bijection on the whole tree. -/
theorem rainbow_of_compact_coded_skeleton {V : Type} [Finite V] {G : SimpleGraph V}
    {s : ℕ} {g₀ u₀ v₀ : ℝ} {weights : Fin s → ℝ} (P : HubPalette s g₀ u₀ v₀ weights)
    (hTree : G.IsTree) (g u v : skeletonVertices G) (e : skeletonVertices G ≃ Vertex s)
    (heG : e g = .hub) (heU : e u = .u) (heV : e v = .v)
    (hCountU : P.rayWidth.toNat ≤ leafNeighbourCount G u.val)
    (hCountV : P.rayWidth.toNat ≤ leafNeighbourCount G v.val)
    (hShiftLow : 2 * P.parameters.A + P.parameters.B * P.rayWidth <
      fullCoreShift G (P.label ∘ e))
    (hMargin : P.parameters.B * P.rayWidth + (P.parameters.B - 1) *
        (fullCoreShift G (P.label ∘ e) + P.parameters.B * P.rayWidth + P.parameters.B ^ 3) ≤
      P.parameters.B * (leafNeighbourCount G g.val : ℤ)) :
    ∃ label : V → ZMod (Nat.card V), IsRainbowBijection G label := by
  classical
  let : Nonempty V := ⟨g.val⟩
  let : NeZero (Nat.card V) := ⟨Nat.ne_of_gt Nat.card_pos⟩
  let core := skeletonVertices G
  let H := (G.induce core).map e
  let before := P.label ∘ e
  let A := P.parameters.A
  let B := P.parameters.B
  let lo := -2 * A
  let cap := 2 * B + A * B
  let z := P.paletteGap H
  have hA : 0 < A := P.parameters.A_pos
  have hAB : A < B := P.parameters.B_gt
  have hB : 0 < B := hA.trans hAB
  have hWidth : P.rayWidth = cap + 1 - lo := by unfold HubPalette.rayWidth; dsimp [cap,lo,A,B]; ring
  have hWidthNonneg : 0 ≤ P.rayWidth := by
    rw [hWidth]
    dsimp [cap,lo]
    nlinarith [mul_nonneg hA.le hB.le]
  have hgu : g.val ≠ u.val := by
    intro h
    have hEq := congrArg e (Subtype.ext h : g = u)
    rw [heG,heU] at hEq
    cases hEq
  have hgv : g.val ≠ v.val := by
    intro h
    have hEq := congrArg e (Subtype.ext h : g = v)
    rw [heG,heV] at hEq
    cases hEq
  have huv : u.val ≠ v.val := by
    intro h
    have hEq := congrArg e (Subtype.ext h : u = v)
    rw [heU,heV] at hEq
    cases hEq
  have hH : H.IsTree := (SimpleGraph.Iso.map e _).isTree_iff.mp (skeleton_isTree hTree g.property)
  obtain ⟨R⟩ := P.palette_routing hH
  have hX := paletteRows_eq_range P e
  have hE := paletteColours_eq_range P (G.induce core) e
  have hS : (P.paletteStarts H : Set ℤ) =
      (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val) \ Set.range before := by
    rw [HubPalette.paletteStarts, Finset.coe_sdiff,hX,hE]
  have hT : (P.paletteTargets H : Set ℤ) =
      (Set.range before \
         (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val)) \ {z} := by
    rw [HubPalette.paletteTargets,Finset.coe_erase,Finset.coe_sdiff,hX,hE]
  have hz : z ∈ Set.range before \ (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val) := by
    rw [← hX,← hE,← Finset.coe_sdiff]
    exact P.paletteGap_mem H
  have hExc : Set.range before ∪ (Set.range fun a : (G.induce core).edgeSet => edgeSum before a.val) ⊆
      P.paletteForbidden H := by
    rw [← hX,← hE,← Finset.coe_union]
    exact Set.subset_union_left
  have hU : before u = -A := by simp [before,heU,A]
  have hV : before v = B := by simp [before,heV,B]
  have hOld := P.label_injective.comp e.injective
  have hOldColours : HasDistinctEdgeSums (G.induce core) before :=
    (P.palette_distinct_colours H).comp_iso (SimpleGraph.Iso.map e (G.induce core))
  obtain ⟨chosen,hChosen,⟨answer⟩⟩ := exists_routed_labels R hA hB core u v huv before z
    hU hV hOld hOldColours hS hT hz hExc (directLeavesFinset G u.val) (directLeavesFinset G v.val)
    (fun w hw => ⟨mem_directLeavesFinset.mp hw,leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩)
    (fun w hw => ⟨mem_directLeavesFinset.mp hw,leaf_outside_skeleton (mem_directLeavesFinset.mp hw)⟩)
    (by change (cap + 1 - lo).toNat ≤ _; rw [← hWidth,directLeavesFinset_card]; exact hCountU)
    (by change (cap + 1 - lo).toNat ≤ _; rw [← hWidth,directLeavesFinset_card]; exact hCountV)
  have hLeaves (i) : IsLeafAt G (chosen i) u.val ∨ IsLeafAt G (chosen i) v.val :=
    (hChosen i).elim (fun h => Or.inl (mem_directLeavesFinset.mp h)) (fun h => Or.inr (mem_directLeavesFinset.mp h))
  let used := core ∪ Set.range chosen
  let zeroLeaves := leafNeighbours G g.val
  have hUse : used ⊆ zeroLeavesᶜ := routed_vertices_avoid_hub_leaves hgu hgv hLeaves
  have hNotCore (i) : chosen i ∉ core := (hLeaves i).elim leaf_outside_skeleton leaf_outside_skeleton
  have hBetween (w : core) : before w ∈ Set.Icc lo cap := by
    have h := P.label_bounds (e w)
    have hh : 0 ≤ A * B := mul_nonneg hA.le hB.le
    change -A ≤ _ ∧ _ ≤ B at h
    change lo ≤ before w ∧ before w ≤ cap
    dsimp [before,lo,cap]
    omega
  have hAnswer (w : used) : answer.label w ∈ Set.Icc lo cap ∧
      answer.label w ∉ P.forbiddenBelow z := by
    refine ⟨answer.label_bounds hA hB lo cap le_rfl le_rfl hBetween w,?_⟩
    rcases w.property with hw | ⟨i,hi⟩
    · have h := answer.extends_core ⟨w.val,hw⟩
      rw [show answer.label w = before ⟨w.val,hw⟩ from h]
      intro hh
      exact (lt_irrefl _ (P.forbiddenBelow_lt_label H hh (e ⟨w.val,hw⟩)))
    · have hId : w = ⟨chosen i,Or.inr ⟨i,rfl⟩⟩ := Subtype.ext hi.symm
      rw [hId,answer.selected_rows]
      intro hb
      have hRow : (R.arrows.get i).1 ∈ R.arrows.map Prod.fst :=
        List.mem_map_of_mem (List.get_mem _ i)
      exact P.start_not_forbiddenBelow (R.forbidden_row_is_start hA hB hRow (Or.inr hb)) hb
  obtain ⟨values,hInj,hColour,hNoZ,hSet,hValues,hAgree⟩ :=
    answer.residual_input_forall hUse (fun x => x ∈ Set.Icc lo cap ∧ x ∉ P.forbiddenBelow z) hAnswer
  let pending := residualLeaves zeroLeaves used
  obtain ⟨parent,hOwner⟩ := exists_residual_leaf_parent hTree.connected g.property
    (show core ⊆ used from Set.subset_union_left) hUse
  let hub : (zeroLeavesᶜ : Set V) := ⟨g.val,hUse (Or.inl g.property)⟩
  have hHub : hub ∉ pending := fun hh => hh (Or.inl g.property)
  have hZero : values ⟨hub,hHub⟩ = 0 := by
    rw [hAgree _ g.property]
    change before g = 0
    simp [before,heG]
  let Bn := B.toNat
  have hBn : (Bn : ℤ) = B := Int.toNat_of_nonneg hB.le
  have hBnPos : 0 < Bn := by omega
  have hBeforeZero : before g = 0 := by simp [before,heG]
  have hMagnitude (c : core) : |before c| ≤ B := by
    have h := P.label_bounds (e c)
    change -A ≤ before c ∧ before c ≤ B at h
    exact abs_le.mpr ⟨by omega,h.2⟩
  obtain ⟨keys,hKeys,hCover,hError⟩ := core_shift_budget hTree.connected g chosen
    (fun i => ⟨hNotCore i, hUse (Or.inr ⟨i,rfl⟩)⟩) before hBeforeZero hB.le hMagnitude
    (values ∘ parent) (fun w => ⟨⟨(parent w).val.val,(hOwner w).1⟩,
      (hOwner w).2.1,hAgree _ (hOwner w).1⟩)
  let shifts := keys.map (values ∘ parent)
  have hShiftTypes : ∀ x ∈ shifts, x = (Bn : ℤ) ∨ (-(Bn : ℤ) < x ∧ x < 0) := by
    rintro x hx
    obtain ⟨w,-,rfl⟩ := List.mem_map.mp hx
    let c : core := ⟨(parent w).val.val,(hOwner w).1⟩
    have hValue : (values ∘ parent) w = P.label (e c) := hAgree _ (hOwner w).1
    have hNoHub : e c ≠ .hub := by
      intro hh
      have he : c = g := e.injective (hh.trans heG.symm)
      have he' : (parent w).val.val = g.val := congrArg Subtype.val he
      exact w.val.property (Eq.mp (congrArg (fun p : V => IsLeafAt G w.val.val p) he')
        (hOwner w).2.1)
    rw [hValue,hBn]
    cases he : e c with
    | hub => exact (hNoHub he).elim
    | v => exact Or.inl P.label_v
    | u =>
      rw [P.label_u]
      exact Or.inr ⟨by omega,by omega⟩
    | ordinary i =>
      rw [P.label_ordinary]
      exact Or.inr ⟨by have h := (P.ordinary_range i).1; change -A < _ at h; omega,(P.ordinary_range i).2⟩
  let qPos := shifts.count (Bn : ℤ)
  let quotas := shiftQuotas shifts
  have hPerm : (quotaShifts Bn qPos quotas).Perm shifts :=
    shiftQuotas_perm hBnPos shifts (fun x hx => (hShiftTypes x hx).imp id And.right)
  have hUsedCount : (R.arrows.length : ℤ) ≤ P.rayWidth := by
    have h := R.arrows_length_le hA hB
    change R.arrows.length ≤ (cap + 1 - lo).toNat at h
    rw [← hWidth] at h
    exact (Int.ofNat_le.mpr h).trans_eq (Int.toNat_of_nonneg hWidthNonneg)
  have hError' : |fullCoreShift G before - shifts.sum| ≤ B * P.rayWidth :=
    hError.trans (mul_le_mul_of_nonneg_left hUsedCount hB.le)
  obtain ⟨hErrLo,hErrUp⟩ := abs_le.mp hError'
  have hShiftLow' : 2*A + B*P.rayWidth < fullCoreShift G before := hShiftLow
  have hPos : 0 < (quotaShifts Bn qPos quotas).sum := by rw [hPerm.sum_eq]; linarith
  have hzTop := (P.paletteGap_bounds H).2
  change z ≤ 0 at hzTop
  have hGap : z - (quotaShifts Bn qPos quotas).sum < lo := by
    rw [hPerm.sum_eq]
    dsimp [lo]
    linarith
  have hQuotas := shiftQuotas_positive shifts
  obtain ⟨hMagQ,hLengthQ⟩ := shiftQuotas_bounds shifts hShiftTypes
  have hBbudget := quota_leftover_budget hBnPos quotas hQuotas hMagQ hLengthQ hPos
  let b := (qPos - reservedPos Bn quotas : ℤ)
  have hBbudget' : B * ((qPos - reservedPos Bn quotas : ℕ) : ℤ) ≤
      fullCoreShift G before + B * P.rayWidth + B ^ 3 := by
    rw [hBn,hPerm.sum_eq] at hBbudget
    linarith
  let : Fintype (pendingᶜ : Set (zeroLeavesᶜ : Set V)) := Fintype.ofFinite _
  let X := Finset.univ.image values
  have hLabelRange : Set.range values = (X : Set ℤ) := by ext x; simp [X]
  have hXBounds (x : ℤ) (hx : x ∈ X) : x ∈ Set.Icc lo cap := by
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp hx
    exact (hValues w).1
  have hzMem : z ∈ X := by
    change z ∈ (X : Set ℤ)
    rw [← hLabelRange,hSet]
    exact Or.inl rfl
  have hClr : Set.range (fun a : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet =>
      edgeSum values a.val) = (X.erase z : Set ℤ) := by
    ext x
    simp only [Finset.mem_coe,Finset.mem_erase]
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := hx
      exact ⟨hNoZ a,by
        rw [← Finset.mem_coe,← hLabelRange,hSet]
        exact Or.inr ⟨a,rfl⟩⟩
    · rintro ⟨hx,hxm⟩
      have hm : x ∈ Set.range values := hLabelRange.symm ▸ hxm
      exact ((hSet x).mp hm).resolve_left hx
  have hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ)*(Bn : ℤ) ∉ X := by
    intro j hj hMem
    obtain ⟨w,-,hw⟩ := Finset.mem_image.mp hMem
    exact (hValues w).2 ⟨j,hj,by rwa [hBn] at hw⟩
  have hMoney : cap - lo + 1 - (X.card : ℤ) + ((Bn : ℤ) - 1) *
      ((qPos - reservedPos Bn quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ) := by
    have hM : B * P.rayWidth + (B - 1) *
        (fullCoreShift G before + B * P.rayWidth + B ^ 3) ≤ B * (zeroLeaves.ncard : ℤ) := hMargin
    have hBudgetScaled := mul_le_mul_of_nonneg_left hBbudget' (show 0 ≤ B-1 by omega)
    have hMoney' : P.rayWidth + (B - 1) * ((qPos - reservedPos Bn quotas : ℕ) : ℤ) ≤
        (zeroLeaves.ncard : ℤ) := (mul_le_mul_iff_of_pos_left hB).mp (by nlinarith)
    rw [hBn]
    have hCards : 0 ≤ (X.card : ℤ) := by positivity
    linarith
  exact rainbow_of_quota_rotations rfl zeroLeaves hub (fun w => w.property) pending parent
    (fun w => (hOwner w).2.2) hHub values hZero hInj hColour keys hKeys hCover hzMem
    hLabelRange hClr hXBounds hBnPos quotas hQuotas hFall hPerm hGap hMoney

end

end Lax902677Proofs.Compact

end

/-! ## Bounded Routing Limits -/

section

/-! Pass from positive quota limits to the finite compact routing thresholds. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues Filter
open scoped BigOperators Topology

private theorem eventually_fixed_lt_of_ratio {ι : Type*} {l : Filter ι} {n f : ι → ℝ} {L : ℝ}
    (hn : Tendsto n l atTop) (hRatio : Tendsto (fun i => f i / n i) l (𝓝 L)) (hL : 0 < L)
    (C : ℝ) : ∀ᶠ i in l, C < f i := by
  have hRatio' := hRatio.eventually (Ioi_mem_nhds (show L / 2 < L by linarith))
  have hn' := hn.eventually_ge_atTop (max (1 : ℝ) (C / (L / 2)))
  filter_upwards [hRatio',hn'] with i hr hsize
  have hPos : 0 < n i := by have h := (le_max_left _ _).trans hsize; linarith
  have hScale : (L / 2) * n i < f i := (lt_div_iff₀ hPos).mp hr
  have hC := (div_le_iff₀ (show 0 < L/2 by positivity)).mp ((le_max_right _ _).trans hsize)
  linarith

private def vertexSplit (s : ℕ) : Vertex s ≃ Fin 3 ⊕ Fin s where
  toFun
    | .hub => .inl 0
    | .u => .inl 1
    | .v => .inl 2
    | .ordinary i => .inr i
  invFun
    | .inl i => if i = 0 then .hub else if i = 1 then .u else .v
    | .inr i => .ordinary i
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · rfl

private theorem sum_vertex_split {s : ℕ} (f : Vertex s → ℝ) :
    (∑ c, f c) = f .hub + f .u + f .v + ∑ i : Fin s, f (.ordinary i) := by
  have h := (Equiv.sum_comp (vertexSplit s).symm f).symm
  simpa [Fintype.sum_sum_type,Fin.sum_univ_three,vertexSplit] using h

/-- Bounded routing with a fixed coding of the nonleaves and three positive
quota limits. The limits of the other direct-leaf quotas may be zero. -/
theorem eventually_rainbow_of_compact_coded_limits {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) {s : ℕ}
    (e : ∀ i, skeletonVertices (G i) ≃ Vertex s)
    (hTree : ∀ i, (G i).IsTree) (hn : Tendsto n l atTop)
    (lim : Vertex s → ℝ) (hNonneg : ∀ c, 0 ≤ lim c)
    (hOrder₁ : lim .v ≤ lim .u) (hOrder₂ : lim .u ≤ lim .hub) (hPos : 0 < lim .v)
    (hLimits : ∀ c, Tendsto (fun i =>
      (leafNeighbourCount (G i) ((e i).symm c).val : ℝ) / (n i : ℝ)) l (𝓝 (lim c))) :
    ∀ᶠ i in l, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  obtain ⟨P⟩ := exists_hub_palette (fun i : Fin s => lim (.ordinary i)) hPos hOrder₁ hOrder₂
    (fun i => hNonneg (.ordinary i))
  let A := P.parameters.A
  let B := P.parameters.B
  let K := P.rayWidth
  let total (i : ι) := fullCoreShift (G i) (P.label ∘ e i)
  let W := (B : ℝ) * lim .v - (A : ℝ) * lim .u +
    ∑ c : Fin s, (P.ordinaryLabel c : ℝ) * lim (.ordinary c)
  let q (i : ι) (j : Vertex s) := leafNeighbourCount (G i) ((e i).symm j).val
  have hWpos : 0 < W := P.displacement.1
  have hWle : W ≤ lim .hub := P.displacement.2.1.trans P.displacement.2.2
  have hBreal : (1 : ℝ) ≤ B := by
    have h := P.parameters.A_pos.trans P.parameters.B_gt
    exact_mod_cast (show (1 : ℤ) ≤ B by dsimp [B]; omega)
  have hN : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hWlim : Tendsto (fun i => (total i : ℝ) / (n i : ℝ)) l (𝓝 W) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Vertex s))
      (fun j _ => (hLimits j).const_mul (P.label j : ℝ))
    have hLim : (∑ j, (P.label j : ℝ) * lim j) = W := by
      rw [sum_vertex_split,P.label_zero,P.label_u,P.label_v]
      simp only [Int.cast_zero,zero_mul,zero_add,Int.cast_neg,P.label_ordinary]
      dsimp [W,B,A]
      ring
    rw [← hLim]
    refine hsum.congr (fun i => ?_)
    let : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
    have hTotal : total i = ∑ j : Vertex s, P.label j * q i j := by
      have h := Equiv.sum_comp (e i) (fun j : Vertex s => P.label j * (q i j : ℤ))
      simpa [total,fullCoreShift,q,Function.comp_def] using h
    rw [hTotal]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc]
  let margin (i : ι) : ℝ := (B : ℝ) * (q i .hub : ℝ) - ((B : ℝ) - 1) * total i
  have hMarginRatio : Tendsto (fun i => margin i / (n i : ℝ)) l
      (𝓝 ((B : ℝ) * lim .hub - ((B : ℝ) - 1) * W)) := by
    apply (((hLimits .hub).const_mul (B : ℝ)).sub (hWlim.const_mul ((B : ℝ) - 1))).congr
    intro i
    simp only [margin,sub_div,mul_div_assoc,q]
  have hHubPos : 0 < lim .hub := hPos.trans_le (hOrder₁.trans hOrder₂)
  have hMarginPos : 0 < (B : ℝ) * lim .hub - ((B : ℝ) - 1) * W := by
    have h := mul_le_mul_of_nonneg_left hWle (show 0 ≤ (B : ℝ) - 1 by linarith)
    linarith
  have hU := eventually_fixed_lt_of_ratio hN (hLimits .u) (hPos.trans_le hOrder₁) (K.toNat : ℝ)
  have hV := eventually_fixed_lt_of_ratio hN (hLimits .v) hPos (K.toNat : ℝ)
  have hShift := eventually_fixed_lt_of_ratio hN hWlim hWpos
    ((2*A+B*K : ℤ) : ℝ)
  have hMargin := eventually_fixed_lt_of_ratio hN hMarginRatio hMarginPos
    ((B*K+(B-1)*(B*K+B^3) : ℤ) : ℝ)
  filter_upwards [hU,hV,hShift,hMargin] with i hu hv hShift' hMargin'
  let g := (e i).symm .hub
  let u := (e i).symm .u
  let v := (e i).symm .v
  have hu' : K.toNat ≤ leafNeighbourCount (G i) u.val := by exact_mod_cast hu.le
  have hv' : K.toNat ≤ leafNeighbourCount (G i) v.val := by exact_mod_cast hv.le
  have hShift'' : 2*A+B*K < total i := by exact_mod_cast hShift'
  have hMargin'' : B*K+(B-1)*(B*K+B^3) <
      B*(q i .hub : ℤ)-(B-1)*total i := by
    unfold margin at hMargin'
    exact_mod_cast hMargin'
  have hBudget : B*K+(B-1)*(total i+B*K+B^3) ≤ B*(q i .hub : ℤ) := by nlinarith
  have h := rainbow_of_compact_coded_skeleton P (hTree i) g u v (e i)
    ((e i).apply_symm_apply _) ((e i).apply_symm_apply _) ((e i).apply_symm_apply _)
    hu' hv' hShift'' hBudget
  have hNCard : Nat.card (Fin (n i)) = n i := by simp
  exact Eq.mp (congrArg (fun m : ℕ => ∃ label : Fin (n i) → ZMod m,
    IsRainbowBijection (G i) label) hNCard) h

end Lax902677Proofs.Compact

end

/-! ## Bounded Skeleton -/

section

/-! Extract the compact bounded-number-of-nonleaves branch without passing
any limit assumptions to the theorem caller. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues Filter
open scoped Topology

/-- The compact bounded-routing lemma. The three displayed vertices may
vary with the tree. Only their ordering and the uniform positive fraction
of leaves at the third are needed. -/
theorem eventually_rainbow_of_compact_bounded_skeleton
    {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (hTree : ∀ i, (G i).IsTree)
    (hn : Tendsto n atTop atTop) {K : ℕ}
    (hCard : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K)
    (g u v : ∀ i, Fin (n i))
    (hDistinct : ∀ᶠ i in atTop, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i)
    (hOrder : ∀ᶠ i in atTop, leafNeighbourCount (G i) (v i) ≤ leafNeighbourCount (G i) (u i) ∧
      leafNeighbourCount (G i) (u i) ≤ leafNeighbourCount (G i) (g i))
    {δ : ℝ} (hδ : 0 < δ)
    (hRich : ∀ᶠ i in atTop, δ * (n i : ℝ) ≤ (leafNeighbourCount (G i) (v i) : ℝ)) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let Good (i : ℕ) : Prop :=
    g i ∈ skeletonVertices (G i) ∧ u i ∈ skeletonVertices (G i) ∧ v i ∈ skeletonVertices (G i) ∧
    (g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i) ∧
    (leafNeighbourCount (G i) (v i) ≤ leafNeighbourCount (G i) (u i) ∧
      leafNeighbourCount (G i) (u i) ≤ leafNeighbourCount (G i) (g i)) ∧
    δ * (n i : ℝ) ≤ (leafNeighbourCount (G i) (v i) : ℝ) ∧
    Nat.card (skeletonVertices (G i)) ≤ K
  have hGood : ∀ᶠ i in atTop, Good i := by
    have hNreal : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    filter_upwards [hNreal.eventually_ge_atTop ((2 : ℝ)/δ), hDistinct,hOrder,hRich,hCard] with i hNI hd ho hr hc
    have h2 := (div_le_iff₀ hδ).mp hNI
    have hv' : 2 ≤ leafNeighbourCount (G i) (v i) := by
      have h : (2 : ℝ) ≤ (leafNeighbourCount (G i) (v i) : ℝ) := by nlinarith
      exact_mod_cast h
    have hu' := hv'.trans ho.1
    have hg' := hu'.trans ho.2
    refine ⟨hub_in_skeleton_of_two_direct_leaves ?_, hub_in_skeleton_of_two_direct_leaves ?_,
      hub_in_skeleton_of_two_direct_leaves ?_,hd,ho,hr,hc⟩ <;>
      rw [directLeavesFinset_card] <;> assumption
  let Bad (i : ℕ) : Prop := ¬ ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label
  by_contra h
  have hBadGood : ∃ᶠ i in atTop, Bad i ∧ Good i :=
    (not_eventually.mp h : ∃ᶠ i in atTop, Bad i).and_eventually hGood
  have hFixed : ∃ k : Fin (K + 1), ∃ᶠ i in atTop,
      (Bad i ∧ Good i) ∧ Nat.card (skeletonVertices (G i)) = k.val := by
    by_contra hNo
    have hEv (k : Fin (K + 1)) : ∀ᶠ i in atTop,
        ¬ ((Bad i ∧ Good i) ∧ Nat.card (skeletonVertices (G i)) = k.val) := by
      exact not_frequently.mp (fun h' => hNo ⟨k,h'⟩)
    have hAll : ∀ᶠ i in atTop, ∀ k : Fin (K + 1),
        ¬ ((Bad i ∧ Good i) ∧ Nat.card (skeletonVertices (G i)) = k.val) := by
      simpa only [Set.mem_univ, true_implies] using
        (Set.finite_univ : (Set.univ : Set (Fin (K+1))).Finite).eventually_all.mpr (fun k _ => hEv k)
    have hFalse : ∃ᶠ i : ℕ in atTop, False := (hBadGood.and_eventually hAll).mono fun i hi =>
      hi.2 ⟨Nat.card (skeletonVertices (G i)), Nat.lt_succ_of_le hi.1.2.2.2.2.2.2.2⟩ ⟨hi.1,rfl⟩
    simp at hFalse
  obtain ⟨k,hk⟩ := hFixed
  obtain ⟨φ,hφ,hφGood⟩ := extraction_of_frequently_atTop hk
  let H (i : ℕ) := G (φ i)
  let gn (i : ℕ) : skeletonVertices (H i) := ⟨g (φ i),(hφGood i).1.2.1⟩
  let un (i : ℕ) : skeletonVertices (H i) := ⟨u (φ i),(hφGood i).1.2.2.1⟩
  let vn (i : ℕ) : skeletonVertices (H i) := ⟨v (φ i),(hφGood i).1.2.2.2.1⟩
  have hDist (i : ℕ) : gn i ≠ un i ∧ gn i ≠ vn i ∧ un i ≠ vn i := by
    obtain ⟨a,b,c⟩ := (hφGood i).1.2.2.2.2.1
    exact ⟨fun h => a (congrArg Subtype.val h),fun h => b (congrArg Subtype.val h),
      fun h => c (congrArg Subtype.val h)⟩
  have hK3 : 3 ≤ k.val := by
    let f : Fin 3 → skeletonVertices (H 0) := Fin.cases (gn 0) (Fin.cases (un 0) (fun _ => vn 0))
    have hf : Function.Injective f := by
      intro a b he
      obtain ⟨hgu,hgv,huv⟩ := hDist 0
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact (hgu he).elim
        | exact (hgv he).elim
        | exact (huv he).elim
        | exact (hgu he.symm).elim
        | exact (hgv he.symm).elim
        | exact (huv he.symm).elim
    have h₁ := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin,show Nat.card (skeletonVertices (H 0)) = k.val from (hφGood 0).2] at h₁
    exact h₁
  let s := k.val - 3
  have hCoding (i : ℕ) :
      ∃ e : skeletonVertices (H i) ≃ Vertex s, e (gn i) = .hub ∧ e (un i) = .u ∧ e (vn i) = .v :=
    exists_vertex_coding (gn i) (un i) (vn i) (hDist i).1 (hDist i).2.1 (hDist i).2.2
      ((hφGood i).2.trans (by dsimp [s]; omega))
  choose e heG heU heV using hCoding
  let q (i : ℕ) (c : Vertex s) : ℝ :=
    (leafNeighbourCount (H i) ((e i).symm c).val : ℝ) / (n (φ i) : ℝ)
  have hNpos (i : ℕ) : 0 < (n (φ i) : ℝ) := by
    have hh := (g (φ i)).isLt
    exact_mod_cast (show 0 < n (φ i) by omega)
  have hRange (i : ℕ) : q i ∈ Set.pi Set.univ (fun _ : Vertex s => Set.Icc (0 : ℝ) 1) := by
    intro c _
    refine ⟨by dsimp [q]; positivity,?_⟩
    have h : leafNeighbourCount (H i) ((e i).symm c).val ≤ n (φ i) := by
      have h' := Set.ncard_le_ncard (Set.subset_univ (leafNeighbours (H i) ((e i).symm c).val))
      simpa [Set.ncard_univ,Nat.card_fin] using h'
    exact (div_le_one (hNpos i)).mpr (by exact_mod_cast h)
  obtain ⟨lim,hl,ψ,hψ,hConv⟩ := (isCompact_univ_pi (fun _ : Vertex s => isCompact_Icc)).isSeqCompact hRange
  have hlim (c : Vertex s) : Tendsto (fun i => q (ψ i) c) atTop (𝓝 (lim c)) :=
    tendsto_pi_nhds.mp hConv c
  have hNonneg (c : Vertex s) : 0 ≤ lim c := (Set.mem_pi.mp hl c (Set.mem_univ _)).1
  have hAtG (i) : (e i).symm .hub = gn i := (Equiv.symm_apply_eq _).mpr (heG i).symm
  have hAtU (i) : (e i).symm .u = un i := (Equiv.symm_apply_eq _).mpr (heU i).symm
  have hAtV (i) : (e i).symm .v = vn i := (Equiv.symm_apply_eq _).mpr (heV i).symm
  have hOrder₁ : lim .v ≤ lim .u := le_of_tendsto_of_tendsto' (hlim .v) (hlim .u) fun i => by
    have hh := (hφGood (ψ i)).1.2.2.2.2.2.1.1
    simp only [q,hAtV,hAtU]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (hNpos _).le
  have hOrder₂ : lim .u ≤ lim .hub := le_of_tendsto_of_tendsto' (hlim .u) (hlim .hub) fun i => by
    have hh := (hφGood (ψ i)).1.2.2.2.2.2.1.2
    simp only [q,hAtG,hAtU]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (hNpos _).le
  have hLimRich : δ ≤ lim .v := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim .v) fun i => by
    have hh := (hφGood (ψ i)).1.2.2.2.2.2.2.1
    simp only [q,hAtV]
    exact (le_div_iff₀ (hNpos _)).mpr hh
  have hEvent := eventually_rainbow_of_compact_coded_limits (fun i => H (ψ i)) (fun i => e (ψ i))
    (fun i => hTree _) (hn.comp (hφ.comp hψ).tendsto_atTop)
    lim hNonneg hOrder₁ hOrder₂ (hδ.trans_le hLimRich) hlim
  obtain ⟨i,hi⟩ := hEvent.exists
  exact (hφGood (ψ i)).1.1 hi

end Lax902677Proofs.Compact

end

/-! ## Bounded Profile -/

section

/-! Dispatch the bounded compact branch from a three-or-more hub profile. -/

namespace Lax902677Proofs.Compact

open SortedQuotas Filter
open scoped Topology

private theorem third_quota_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hub : Fin 3 ↪ Fin n)
    {T : ℝ} (hQuotas : ∀ j, T ≤ (leafNeighbourCount G (hub j) : ℝ)) :
    T ≤ (raw G 2 : ℝ) := by
  classical
  by_contra! h
  choose rank hRank using (fun j : Fin 3 => (orderedVertex_bijective G).2 (hub j))
  have hRankInj : Function.Injective rank := fun i j h => hub.injective <|
    (hRank i).symm.trans ((congrArg (orderedVertex G) h).trans (hRank j))
  have hSmall (j : Fin 3) : (rank j).val < 2 := by
    by_contra! hLarge
    have hLe : (raw G (rank j).val : ℝ) ≤ (raw G 2 : ℝ) := by
      exact_mod_cast raw_antitone G hLarge
    rw [raw_eq_vertex,hRank] at hLe
    exact (not_lt_of_ge ((hQuotas j).trans hLe)) h
  let e (j : Fin 3) : Fin 2 := ⟨(rank j).val,hSmall j⟩
  have he : Function.Injective e := fun i j h =>
    hRankInj (Fin.ext (congrArg (fun x : Fin 2 => x.val) h))
  have hCard := Fintype.card_le_of_injective e he
  simp at hCard

theorem eventually_rainbow_of_bounded_hub_profile
    {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (hn : Tendsto n atTop atTop)
    (hTree : ∀ i, (G i).IsTree) (profile : HubProfile n G) (hThree : 3 ≤ profile.count)
    {K : ℕ} (hCard : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  let p : Fin 3 ↪ Fin profile.count := Fin.castLEEmb hThree
  let δ := min (profile.limit (p 0)) (min (profile.limit (p 1)) (profile.limit (p 2))) / 2
  have hp0 := profile.positive_limit (p 0)
  have hp1 := profile.positive_limit (p 1)
  have hp2 := profile.positive_limit (p 2)
  have hδpos : 0 < δ := div_pos (lt_min hp0 (lt_min hp1 hp2)) (by norm_num)
  have hδlt (j : Fin 3) : δ < profile.limit (p j) := by
    have hδ : δ < min (profile.limit (p 0)) (min (profile.limit (p 1)) (profile.limit (p 2))) := by
      dsimp [δ]
      have h : 0 < min (profile.limit (p 0)) (min (profile.limit (p 1)) (profile.limit (p 2))) :=
        lt_min hp0 (lt_min hp1 hp2)
      linarith
    fin_cases j
    · exact hδ.trans_le (min_le_left _ _)
    · exact hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hN (i : ℕ) : 3 ≤ n i := by
    simpa using Fintype.card_le_of_embedding (p.trans (profile.hubs i))
  let index (i : ℕ) (j : Fin 3) : Fin (n i) := Fin.castLE (hN i) j
  let ordered (i : ℕ) (j : Fin 3) := orderedVertex (G i) (index i j)
  have hInj (i : ℕ) : Function.Injective (ordered i) :=
    (orderedVertex_bijective (G i)).1.comp (Fin.castLE_injective _)
  have hRichEach (j : Fin 3) : ∀ᶠ i in atTop, δ * (n i : ℝ) ≤
      (leafNeighbourCount (G i) (profile.hubs i (p j)) : ℝ) := by
    filter_upwards [(profile.quota_limit (p j)).eventually (Ioi_mem_nhds (hδlt j))] with i hi
    have hpos : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by have h:=hN i; omega)
    exact ((lt_div_iff₀ hpos).mp (show δ < _ from hi)).le
  have hRichAll : ∀ᶠ i in atTop, ∀ j : Fin 3, δ * (n i : ℝ) ≤
      (leafNeighbourCount (G i) (profile.hubs i (p j)) : ℝ) := by
    simpa only [Set.mem_univ,true_implies] using
      (Set.finite_univ : (Set.univ : Set (Fin 3)).Finite).eventually_all.mpr (fun j _ => hRichEach j)
  have hThird : ∀ᶠ i in atTop, δ * (n i : ℝ) ≤ (leafNeighbourCount (G i) (ordered i 2) : ℝ) := by
    filter_upwards [hRichAll] with i hi
    have h := third_quota_lower (G i) (p.trans (profile.hubs i)) hi
    simpa only [show raw (G i) 2 = leafNeighbourCount (G i) (ordered i 2) from raw_eq_vertex (G i) (index i 2)] using h
  have hDistinct : ∀ᶠ i in atTop, ordered i 0 ≠ ordered i 1 ∧ ordered i 0 ≠ ordered i 2 ∧
      ordered i 1 ≠ ordered i 2 := Eventually.of_forall (fun i =>
    ⟨(hInj i).ne (by decide), (hInj i).ne (by decide), (hInj i).ne (by decide)⟩)
  have hOrder : ∀ᶠ i in atTop, leafNeighbourCount (G i) (ordered i 2) ≤
      leafNeighbourCount (G i) (ordered i 1) ∧
      leafNeighbourCount (G i) (ordered i 1) ≤ leafNeighbourCount (G i) (ordered i 0) :=
    Eventually.of_forall (fun i => by
      rw [show leafNeighbourCount (G i) (ordered i 0) = raw (G i) 0 from (raw_eq_vertex (G i) (index i 0)).symm,
        show leafNeighbourCount (G i) (ordered i 1) = raw (G i) 1 from (raw_eq_vertex (G i) (index i 1)).symm,
        show leafNeighbourCount (G i) (ordered i 2) = raw (G i) 2 from (raw_eq_vertex (G i) (index i 2)).symm]
      exact ⟨raw_antitone (G i) (by decide),raw_antitone (G i) (by decide)⟩)
  exact eventually_rainbow_of_compact_bounded_skeleton G hTree hn hCard
    (fun i => ordered i 0) (fun i => ordered i 1) (fun i => ordered i 2) hDistinct hOrder hδpos hThird

end Lax902677Proofs.Compact

end
