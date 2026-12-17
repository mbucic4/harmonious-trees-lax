import Lax902677Proofs.Core.BranchFromLayer
import Lax902677Proofs.Core.BranchMinimum
import Lax902677Proofs.Core.BranchSingle
import Lax902677Proofs.Core.ClosingBatch
import Lax902677Proofs.Core.DenseLeafBranch
import Lax902677Proofs.Core.ForestCut
import Lax902677Proofs.Core.MarkedPalette
import Lax902677Proofs.Core.OrdinaryLightProfile
import Lax902677Proofs.Core.PartialRows
import Lax902677Proofs.Core.ProfileQuotas
import Lax902677Proofs.Core.RemainingCases
import Lax902677Proofs.Core.TripleSupplies
import Lax902677Proofs.Core.WindowCosts

/-! ## Hub Leaf Reserves -/

section

/-! Select currently unused direct leaves for the two permitted shifts.
There is no negative pool in the two-hub case. -/

namespace Lax902677Proofs.Compact

theorem MultiHubLabels.step_distinct {k : ℕ} {lim : Fin k → ℝ} (L : MultiHubLabels lim) :
    (L.B:ℤ) ≠ -(L.A:ℤ) := by have := L.stepB_pos; omega

namespace HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem fresh_hub_reserves (i : ℕ) (hT : (G i).IsTree) (labels : MultiHubLabels p.limit)
    (hg : p.hubs i labels.root ∈ skeletonVertices (G i))
    (P : PartialRows (ParentDepth.ofTree hT (p.hubs i labels.root)).parent (p.hubs i labels.root))
    (hHub : ∀ j, p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j)
    (wanted : ℕ)
    (hSupply : ∀ j, wanted + P.used.toFinset.card ≤ leafNeighbourCount (G i) (p.hubs i j)) :
    let D := ParentDepth.ofTree hT (p.hubs i labels.root)
    ∃ pos neg : Finset (Fin (n i)), pos.card = wanted ∧ neg.card ≤ wanted ∧
      ((labels.A:ℤ) = 0 ∨ wanted ≤ neg.card) ∧ Disjoint pos neg ∧
      Disjoint (pos ∪ neg) (p.offHubVertices i) ∧ (∀ v ∈ pos ∪ neg, v ∉ P.used) ∧
      (∀ v ∈ pos, D.parent v ∈ P.used ∧ P.value (D.parent v) = (labels.B:ℤ)) ∧
      (∀ v ∈ neg, D.parent v ∈ P.used ∧ P.value (D.parent v) = -(labels.A:ℤ)) := by
  classical
  intro D
  have pool (j : Fin p.count) :
      ∃ S : Finset (Fin (n i)), S.card = wanted ∧ ∀ v ∈ S, v ∉ p.offHubVertices i ∧ v ∉ P.used ∧
        D.parent v ∈ P.used ∧ P.value (D.parent v) = labels.label j := by
    let leaves := directLeavesFinset (G i) (p.hubs i j)
    have hSize : wanted + P.used.toFinset.card ≤ leaves.card := by
      simpa only [leaves,directLeavesFinset_card] using hSupply j
    have hDiff : wanted ≤ (leaves \ P.used.toFinset).card := by
      have ha := Finset.card_sdiff_add_card_inter leaves P.used.toFinset
      have hb : (leaves ∩ P.used.toFinset).card ≤ P.used.toFinset.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨S,hS,hCard⟩ := Finset.exists_subset_card_eq hDiff
    refine ⟨S,hCard,?_⟩
    intro v hv
    obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp (hS hv)
    have hp : D.parent v = p.hubs i j := parent_of_direct_leaf i hT hg hl
    rw [hp]
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hl⟩),
      fun h => hn (List.mem_toFinset.mpr h),hHub j⟩
  obtain ⟨pos,hPos,hp⟩ := pool labels.positive
  have hn : ∃ neg : Finset (Fin (n i)), neg.card ≤ wanted ∧ ((labels.A:ℤ) = 0 ∨ wanted ≤ neg.card) ∧
      ∀ v ∈ neg, v ∉ p.offHubVertices i ∧ v ∉ P.used ∧ D.parent v ∈ P.used ∧
        P.value (D.parent v) = -(labels.A:ℤ) := by
    rcases labels.negativeStep with ⟨_,hA,_⟩|⟨u,_,_,_,he⟩
    · exact ⟨∅,by simp,Or.inl (by simp [hA]),by simp⟩
    · obtain ⟨neg,hNeg,hn⟩ := pool u
      rw [he] at hn
      exact ⟨neg,hNeg.le,Or.inr hNeg.ge,hn⟩
  obtain ⟨neg,hNeg,hA,hn⟩ := hn
  rw [labels.positiveShift] at hp
  refine ⟨pos,neg,hPos,hNeg,hA,?_,?_,?_,fun v hv => (hp v hv).2.2,fun v hv => (hn v hv).2.2⟩
  · exact Finset.disjoint_left.mpr (fun v hv hu => labels.step_distinct
      ((hp v hv).2.2.2.symm.trans (hn v hu).2.2.2))
  · exact Finset.disjoint_left.mpr (fun v hv =>
      (Finset.mem_union.mp hv).elim (fun h => (hp v h).1) (fun h => (hn v h).1))
  · exact fun v hv => (Finset.mem_union.mp hv).elim (fun h => (hp v h).2.1) (fun h => (hn v h).2.1)

end HubProfile
end Lax902677Proofs.Compact

end

/-! ## Tail Order -/

section

/-! Order the bounded set of remaining vertices by ancestry. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [DecidableEq V] (D : ParentDepth V)

theorem tail_order (remaining : Finset V) (assigned : List V)
    (hRoot : D.root ∉ remaining)
    (hParent : ∀ v ∈ remaining, D.parent v ∈ assigned ∨ D.parent v ∈ remaining) :
    ∃ order : List V, order.Nodup ∧ order.toFinset = remaining ∧
      PartialRows.ParentsReady D.parent assigned order := by
  induction remaining using Finset.strongInductionOn generalizing assigned with
  | _ remaining ih =>
    by_cases h : remaining.Nonempty
    · obtain ⟨v,hv,hMin⟩ := Finset.exists_min_image remaining D.depth h
      have hPos : 0 < D.depth v := Nat.pos_of_ne_zero (fun he => hRoot (D.eq_root _ he ▸ hv))
      have hp := D.parent_depth v hPos
      have hV : D.parent v ∈ assigned := (hParent v hv).resolve_right (fun he => by
        have := hMin _ he
        omega)
      have hStep (w) (hw : w ∈ remaining.erase v) :
          D.parent w ∈ v :: assigned ∨ D.parent w ∈ remaining.erase v := by
        rcases hParent w (Finset.mem_of_mem_erase hw) with h'|h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · by_cases he : D.parent w = v
          · exact Or.inl (List.mem_cons.mpr (.inl he))
          · exact Or.inr (Finset.mem_erase.mpr ⟨he,h'⟩)
      obtain ⟨l,hn,he,hReady⟩ := ih (remaining.erase v) (Finset.erase_ssubset hv)
        (v :: assigned) (fun hu => hRoot (Finset.mem_of_mem_erase hu)) hStep
      refine ⟨v::l,List.nodup_cons.mpr ⟨?_,hn⟩,?_,hV,hReady⟩
      · intro hu
        have hh := List.mem_toFinset.mpr hu
        rw [he] at hh
        exact Finset.notMem_erase _ _ hh
      · rw [List.toFinset_cons,he,Finset.insert_erase hv]
    · exact ⟨[],List.nodup_nil,by simp [Finset.not_nonempty_iff_eq_empty.mp h],trivial⟩

theorem final_order (target : Finset V) (P : PartialRows D.parent D.root)
    (hParent : ∀ v ∈ target, v ∉ P.used → D.parent v ∈ target) :
    ∃ order : List V, order.Nodup ∧ (∀ v, v ∈ order ↔ v ∈ target ∧ v ∉ P.used) ∧
      PartialRows.ParentsReady D.parent P.used order ∧
      order.length = (target \ P.used.toFinset).card := by
  obtain ⟨l,hn,he,hr⟩ := D.tail_order (target \ P.used.toFinset) P.used
    (fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr P.root_used)) (by
      intro v hv
      obtain ⟨h,hu⟩ := Finset.mem_sdiff.mp hv
      by_cases hp : D.parent v ∈ P.used
      · exact Or.inl hp
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hParent v h (by simpa using hu),by simpa using hp⟩))
  exact ⟨l,hn,fun v => by rw [← List.mem_toFinset,he,Finset.mem_sdiff,List.mem_toFinset],
    hr,by rw [← he,List.toFinset_card_of_nodup hn]⟩

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Tail Bounds -/

section

/-! Bounds for the final bounded set of descendants, uniform in the
orders chosen for them and in the number of previously assigned rows. -/

namespace Lax902677Proofs.Compact.PartialRows

theorem saved_tail_linear (a : ℤ) (ha : 0 ≤ a) (N C : ℕ) :
    ∃ E : ℕ, ∀ (h m : ℕ) (K : ℤ), 0 < h → m ≤ N → 0 ≤ K → K ≤ (C:ℤ)*h →
      savedTailQuota a K m ≤ E*h ∧ savedTailCap a K m ≤ (E:ℤ)*h := by
  induction N generalizing C with
  | zero =>
    refine ⟨C,?_⟩
    intro h m K hh hm hK hi
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact ⟨Nat.zero_le _,hi⟩
  | succ n ih =>
    let D := 2*C+a.toNat+1
    obtain ⟨F,hF⟩ := ih D
    refine ⟨D+F,?_⟩
    intro h m K hh hm hK hi
    have hd : 2*K+a+1 ≤ (D:ℤ)*h := by
      have hMul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ h by omega) ha
      have h1 : (1:ℤ) ≤ h := by omega
      dsimp [D]
      push_cast
      rw [Int.toNat_of_nonneg ha]
      linarith
    have hD : ((D+F:ℕ):ℤ)*h = (D:ℤ)*h+(F:ℤ)*h := by rw [Nat.cast_add,add_mul]
    rw [hD,Nat.add_mul]
    cases m with
    | zero =>
      have : 0 ≤ (F:ℤ)*h := by positivity
      exact ⟨Nat.zero_le _,show K ≤ _ by omega⟩
    | succ m =>
      obtain ⟨hq,hc⟩ := hF h m (2*K+a+1) hh (by omega) (by omega) hd
      have hAdd : (K+a).toNat ≤ D*h := by
        have : K+a ≤ ((D*h:ℕ):ℤ) := by rw [Nat.cast_mul]; omega
        omega
      exact ⟨Nat.add_le_add hAdd hq,hc.trans (le_add_of_nonneg_left (by positivity))⟩

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Tail Finish -/

section

/-! Complete a bounded saved forest after making zero a colour. The
quota constant covers all old rows and all final interval leaves. -/

namespace Lax902677Proofs.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem offHub_parent (i : ℕ) (hT : (G i).IsTree) {g : Fin (n i)} (hg : g ∈ skeletonVertices (G i))
    (v : Fin (n i)) : (ParentDepth.ofTree hT g).parent v ∈ p.offHubVertices i := by
  apply p.core_subset_offHub
  by_cases h : v ∈ p.coreVertices i
  · exact (p.core_mem_iff i _).mpr (ParentDepth.ofTree_skeleton_closed hT hg _ ((p.core_mem_iff i _).mp h))
  · exact (p.parent_leaf i hT hg h).2

set_option maxHeartbeats 900000 in
theorem finish_saved_forest (labels : MultiHubLabels p.limit) (N C D : ℕ) :
    ∃ F K : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      p.hubs i labels.root ∈ skeletonVertices (G i) →
      (∀ a, K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i a)) →
      ∀ (P : PartialRows (ParentDepth.ofTree hT (p.hubs i labels.root)).parent (p.hubs i labels.root))
        (least upper : ℤ), P.temporary = ∅ → P.Balanced least →
        (∀ a, p.hubs i a ∈ P.used ∧ P.value (p.hubs i a) = labels.label a) →
        (∀ x ∈ P.rows.map Prod.snd, least ≤ x ∧ x ≤ upper) →
        -((C:ℤ)*(p.offHubVertices i).card) ≤ least → upper ≤ (C:ℤ)*(p.offHubVertices i).card →
        P.used.toFinset.card ≤ D*(p.offHubVertices i).card →
        (p.offHubVertices i \ P.used.toFinset).card ≤ N →
        Nonempty (p.OrdinaryIntegerTable i hT labels F K) := by
  classical
  have hab : 0 ≤ (labels.A:ℤ)*labels.B := by positivity
  obtain ⟨E,hE⟩ := PartialRows.saved_tail_linear _ hab N C
  refine ⟨2*E,D+2*E,?_⟩
  intro i hT hg hSupply P least upper hTemp hB hHub hBounds hLo hHi hSize hRest
  let h := (p.offHubVertices i).card
  have hh : 0 < h := Finset.card_pos.mpr ⟨_,p.core_subset_offHub i ((p.core_mem_iff _ _).mpr hg)⟩
  have hQuota (a) : E*h + P.used.toFinset.card ≤ leafNeighbourCount (G i) (p.hubs i a) := by
    apply le_trans _ (hSupply a)
    rw [Nat.add_mul,Nat.mul_assoc]
    change P.used.toFinset.card ≤ D*h at hSize
    change E*h + P.used.toFinset.card ≤ D*h+2*(E*h)
    omega
  obtain ⟨pos,neg,hp,hn,hNeg,hDis,hOut,hFresh,hP,hN⟩ :=
    p.fresh_hub_reserves i hT labels hg P hHub (E*h) hQuota
  let T := ParentDepth.ofTree hT (p.hubs i labels.root)
  obtain ⟨order,hOrder,hMem,hParents,hLen⟩ := T.final_order (p.offHubVertices i) P
    (fun v _ _ => p.offHub_parent i hT hg v)
  have hCap : 0 ≤ (C:ℤ)*h := by positivity
  obtain ⟨hPosQ,hCapQ⟩ := hE h order.length ((C:ℤ)*h) hh (hLen.le.trans hRest) hCap le_rfl
  have hRange : least ≤ upper := by
    have hx := hBounds _ (P.value_mem_rows P.root_used)
    exact hx.1.trans hx.2
  obtain ⟨R,z,hBal,hActual,hKeep,hDone,hUsed,hVals,hMin⟩ := PartialRows.exists_saved_tail P order
    hOrder (fun v hv => ((hMem v).mp hv).2) hParents pos neg hDis (by
      intro v hv
      have h := Finset.disjoint_left.mp hOut.symm ((hMem v).mp hv).1
      exact ⟨fun e => h (Finset.mem_union_left _ e),fun e => h (Finset.mem_union_right _ e)⟩)
    (fun v hv => ⟨hFresh v hv,(Finset.mem_union.mp hv).elim (fun a => (hP v a).1) (fun a => (hN v a).1)⟩)
    hab labels.step_distinct labels.interval (fun v hv => (hP v hv).2) (fun v hv => (hN v hv).2)
    hCap hLo hHi hRange hB hBounds (hPosQ.trans hp.ge) (hNeg.imp id (hPosQ.trans ·))
  refine ⟨⟨R,z,(E:ℤ)*h,hActual.trans hTemp,hBal,?_,?_,?_,?_,?_⟩⟩
  · intro v hv
    by_cases h : v ∈ P.used
    · exact (hKeep v h).1
    · exact hDone v ((hMem v).mpr ⟨hv,h⟩)
  · intro a
    exact (hKeep _ (hHub a).1).2.trans (hHub a).2
  · exact fun x hx => ⟨(hVals x hx).1,(hVals x hx).2.trans hCapQ⟩
  · change (E:ℤ)*h-z ≤ ((2*E*h:ℕ):ℤ)
    push_cast
    linarith
  · intro a
    have hSub : directLeavesFinset (G i) (p.hubs i a) ∩ R.used.toFinset ⊆
        P.used.toFinset ∪ (pos ∪ neg) := by
      intro v hv
      obtain ⟨hl,hu⟩ := Finset.mem_inter.mp hv
      rcases hUsed _ (List.mem_toFinset.mp hu) with hu|hu|hu
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hu)
      · exact ((Finset.mem_sdiff.mp ((hMem v).mp hu).1).2 (Finset.mem_biUnion.mpr
          ⟨a,Finset.mem_univ _,hl⟩)).elim
      · exact Finset.mem_union_right _ hu
    apply (Finset.card_le_card hSub).trans
    rw [Nat.add_mul,Nat.mul_assoc]
    apply (Finset.card_union_le _ _).trans
    exact Nat.add_le_add hSize ((Finset.card_union_le _ _).trans
      (show pos.card+neg.card ≤ 2*(E*h) by omega))

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Branch Supply -/

section

/-! Reserve linear-size pools for all ordinary triples. The ambient
vertex bound also controls the number of unused leaves to protect later. -/

namespace Lax902677Proofs.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

def poolBound (K : ℕ) (A B : ℤ) : ℕ := 1+2*tripleSupply K A B

theorem ordinary_pool (i : ℕ) (hT : (G i).IsTree) (labels : MultiHubLabels p.limit)
    (hg : p.hubs i labels.root ∈ skeletonVertices (G i))
    (P : PartialRows (ParentDepth.ofTree hT (p.hubs i labels.root)).parent (p.hubs i labels.root))
    (hHub : ∀ j, p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j)
    (target : Finset (Fin (n i))) (hUse : ∀ v ∈ P.used, v ∈ target) (hSub : target ⊆ p.offHubVertices i)
    (J : Type*) [Fintype J] (hJ : Fintype.card J ≤ (p.offHubVertices i).card)
    (K : ℕ)
    (hSupply : ∀ j, poolBound K labels.A labels.B*(p.offHubVertices i).card ≤
      leafNeighbourCount (G i) (p.hubs i j)) :
    ∃ ambient : Finset (Fin (n i)), target ⊆ ambient ∧
      ambient.card ≤ poolBound K labels.A labels.B*(p.offHubVertices i).card ∧
      (∀ v ∈ p.offHubVertices i, v ∈ ambient → v ∈ target) ∧
      Nonempty (TripleSupplies J P target ambient K labels.A labels.B 1) := by
  classical
  let h := (p.offHubVertices i).card
  let w := tripleSupply K labels.A labels.B
  have he : poolBound K labels.A labels.B*h = h+2*(w*h) := by
    unfold poolBound w
    ring
  have hCount : P.used.toFinset.card ≤ h := Finset.card_le_card (fun _ hv =>
    hSub (hUse _ (List.mem_toFinset.mp hv)))
  have hQuota (j) : w*h + P.used.toFinset.card ≤ leafNeighbourCount (G i) (p.hubs i j) := by
    apply le_trans _ (hSupply j)
    rw [he]
    omega
  obtain ⟨pos,neg,hp,hn,hN,hDis,hOut,_,hP,hNeg⟩ := p.fresh_hub_reserves i hT labels hg P hHub (w*h) hQuota
  have hW : Fintype.card J*w ≤ w*h := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hJ
  refine ⟨target ∪ (pos ∪ neg),Finset.subset_union_left,?_,?_,
    TripleSupplies.with_hubs J P target K _ _ labels.interval pos neg hP hNeg hDis
      (Disjoint.mono_right hSub hOut) (hW.trans hp.ge) (hN.imp id (hW.trans ·))⟩
  · apply (Finset.card_union_le _ _).trans
    rw [he]
    apply Nat.add_le_add (Finset.card_le_card hSub)
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro v hv hu
    exact (Finset.mem_union.mp hu).resolve_right (fun hh => Finset.disjoint_left.mp hOut hh hv)

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Branch Multi -/

section

/-! Complete the multi-hub sibling case. The last reserved packet makes
zero a colour and the remaining bounded forest preserves the missing minimum. -/

namespace Lax902677Proofs.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}

def OrdinaryIntegerTable.weaken {i C K C' K' : ℕ} {hT : (G i).IsTree} {labels : MultiHubLabels p.limit}
    (R : p.OrdinaryIntegerTable i hT labels C K) (hc : C ≤ C') (hk : K ≤ K') :
    p.OrdinaryIntegerTable i hT labels C' K' :=
  ⟨R.rows,R.least,R.upper,R.actual,R.balanced,R.covers,R.hubValues,R.range,
    R.span.trans (by exact_mod_cast Nat.mul_le_mul_right (p.offHubVertices i).card hc),
    fun j => (R.draw j).trans (Nat.mul_le_mul_right _ hk)⟩

namespace SiblingPlan

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem multiple (p : HubProfile n G) (labels : MultiHubLabels p.limit) (L B K : ℕ) :
    ∃ C Q : ℕ, ∀ {i} {hT : (G i).IsTree},
      (∀ j, Q*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.SiblingPlan i L hT labels.root labels.label B K 1 →
      Nonempty (p.OrdinaryIntegerTable i hT labels C Q) := by
  let a : ℤ := labels.A
  let b : ℤ := labels.B
  let D := poolBound (closingSize K) a b
  obtain ⟨E,hE⟩ := InitialOrdinaryTable.branchFullHeight_linear K B (ordinaryCapacity 800 L)
    (ordinaryDepth+1) D B a b 1 (by decide)
  obtain ⟨C,Q,hEnd⟩ := p.finish_saved_forest labels (8*K) (3*E+1) (D+1)
  refine ⟨C,max D Q,?_⟩
  intro i hT hSupply S
  obtain ⟨R⟩ := S.repair
  let P := R.P
  let T := ParentDepth.ofTree hT (p.hubs i labels.root)
  let O := RootedOrientation.ofTree hT (p.hubs i labels.root)
  let h := (p.offHubVertices i).card
  let J := Fin (ordinaryDepth+1) × Fin R.batches
  have hJ : Fintype.card J ≤ h := by simpa [J] using R.cost
  have hHub (j) : p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := R.kept _ ((S.tab.use _).mpr (.inl (S.hub_fixed j)))
    exact ⟨hu,he.trans (S.tab.hubValues j)⟩
  obtain ⟨ambient,hTarget,hCount,hOnly,⟨pool⟩⟩ := p.ordinary_pool i hT labels S.hg P hHub
    S.tab.active R.domain S.tab.active_subset J hJ (closingSize K)
    (fun j => (Nat.mul_le_mul_right h (le_max_left D Q)).trans (hSupply j))
  let last := S.A.last 0
  have hLast : last ∈ Set.range S.A.last := ⟨0,rfl⟩
  obtain ⟨F,hF,hSpare,hTaken,hOffset⟩ := R.ready last
    (fun he => Set.disjoint_left.mp S.A.repairs_disjoint_last he hLast)
  let starts := (F.rows.map Prod.fst).toFinset
  let held := T.heldSet P.used.toFinset starts
  have hSub : held ⊆ (R.branch last).hull := (R.branch last).held_in_hull F hTaken
  have hHeld : held ⊆ S.tab.active := hSub.trans (R.hull _).2
  have hSize : held.card ≤ 8*K := (Finset.card_le_card hSub).trans (R.hull _).1
  have hDis (j) (hj : j ∉ Set.range S.A.last) : Disjoint held (R.branch j).hull :=
    Disjoint.mono_left hSub (R.disjoint (fun he => hj (he ▸ hLast)))
  have hTrunk (v) (hv : v ∈ S.trunk) : v ∈ P.used :=
    (R.kept _ ((S.tab.use _).mpr (.inl (S.trunkFixed hv)))).1
  have hab : 0 ≤ a*b := by unfold a b; positivity
  obtain ⟨P₁,hPhase⟩ := RetainedBranch.finish_layers (D := T) O
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) P R.actual S.tab.active starts
    S.A R.branch (8*K) R.disjoint R.hull hHeld hDis R.ready R.count pool
    S.trunk S.gTrunk hTrunk (fun _ hv => S.tab.active_parent S.hg hv) S.depth R.capacity R.domain
    hTarget (by decide) hab labels.step_distinct R.balanced S.height S.height_nonneg R.bound
  have hAvoid (v) (hv : v ∈ S.tab.matched) : v ∉ ambient := fun he =>
    (Finset.mem_sdiff.mp (hOnly v (S.tab.matched_offHub hv) he)).2 (List.mem_toFinset.mpr hv)
  obtain ⟨P₂,hKeep₂,hPhase₂⟩ := S.tab.restore_pairs S.hg S.heavy_fixed P P₁ R.kept ambient held ∅
    (1^(ordinaryDepth+1)) _ (by rw [one_pow]; decide)
    (layerHeight_nonneg (by decide : (0:ℤ) ≤ 1) S.height_nonneg _) (by positivity) hPhase hAvoid hHeld
  have hE' := hE h S.tab.active.card S.tab.requests.reserve.card ambient.card S.positive
    (Finset.card_le_card S.tab.active_subset) S.reserve_size hCount
  have hB₂ (x) (hx : x ∈ P₂.rows.map Prod.snd) : |x| ≤ (E:ℤ)*h := (hPhase₂.bound x hx).trans hE'
  have hKeep : RoundPiece.Keeps P P₂ := by
    intro v hv
    obtain ⟨hu,he⟩ := hPhase.kept v hv
    rw [one_pow,one_mul] at he
    exact ⟨(hKeep₂ _ hu).1,(hKeep₂ _ hu).2.trans he⟩
  obtain ⟨P₃,hKeep₃,hAct₃,hBal₃,hBounds₃,hDomain₃,hRest⟩ := F.finish_packet P₂ hKeep
    (ambient ∪ p.offHubVertices i) (p.offHubVertices i) held hPhase₂.domain hPhase₂.covers
    hPhase₂.untouched (hHeld.trans (hTarget.trans Finset.subset_union_left))
    hPhase₂.temporary hPhase₂.balanced hF (FreePacket.taken_in_held (D := T) F hSpare)
    hOffset ((E:ℤ)*h) (by positivity) hB₂
  have hHub₃ (j) : p.hubs i j ∈ P₃.used ∧ P₃.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := (hKeep.trans hKeep₃) _ (hHub j).1
    exact ⟨hu,he.trans (hHub j).2⟩
  have hCard : P₃.used.toFinset.card ≤ (D+1)*h := by
    rw [Nat.add_mul,one_mul]
    exact (Finset.card_le_card (show P₃.used.toFinset ⊆ ambient ∪ p.offHubVertices i from
      fun _ hv => hDomain₃ _ (List.mem_toFinset.mp hv))).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hCount _))
  have hPos : 1 ≤ (h:ℤ) := by unfold h; exact_mod_cast S.positive
  obtain ⟨result⟩ := hEnd i hT S.hg (fun j =>
    (Nat.mul_le_mul_right h (le_max_right D Q)).trans (hSupply j))
    P₃ _ _ hAct₃ hBal₃ hHub₃ hBounds₃
    (by change -(((3*E+1:ℕ):ℤ)*(h:ℤ)) ≤ _; push_cast; nlinarith [show 0 ≤ (E:ℤ)*h by positivity])
    (by change _ ≤ ((3*E+1:ℕ):ℤ)*(h:ℤ); push_cast; linarith)
    hCard ((Finset.card_le_card hRest).trans hSize)
  exact ⟨result.weaken le_rfl (le_max_right _ _)⟩

end SiblingPlan
end Lax902677Proofs.Compact.HubProfile

end

/-! ## Window Ends -/

section

/-! The layer and sibling case has no remaining assumptions. In the
ordinary hub branch it now suffices to treat the path windows. -/

namespace Lax902677Proofs.Compact

attribute [local irreducible] ordinaryDepth ordinaryDenominator

namespace HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count}

def OrdinarySingleTable.weaken {C C' : ℕ} (R : p.OrdinarySingleTable i hT j C)
    (hc : C ≤ C') : p.OrdinarySingleTable i hT j C' :=
  ⟨R.rows,R.lo,R.hi,R.actual,R.balanced,R.covers,R.range,
    R.span.trans (by exact_mod_cast Nat.mul_le_mul_right (p.offHubVertices i).card hc)⟩

theorem WindowAllocated.mono {B saved M M' : ℕ} {shift : Fin p.count → ℤ}
    (h : p.WindowAllocated i L hT j shift B saved M) (hM : M' ≤ M) :
    p.WindowAllocated i L hT j shift B saved M' := by
  obtain ⟨hHub,H,ends,hH,hL,hCore,hLarge,hRest⟩ := h
  exact ⟨hHub,H,ends,hH,hL,hCore,hM.trans hLarge,hRest⟩

end HubProfile

open HubProfile

def WindowSingleConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G), p.count=1 →
    ∀ (j : Fin p.count) (L : ℕ), ∃ C M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      p.WindowAllocated i L hT j (fun _ => 0) (ordinaryMagnitudeBound p.count 0+0) 0 M →
      Nonempty (p.OrdinarySingleTable i hT j C)

def WindowMultiConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)
    (labels : MultiHubLabels p.limit) (L : ℕ), ∃ C K M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      (∀ j, K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.WindowAllocated i L hT labels.root labels.label (ordinaryMagnitudeBound p.count 0+labels.B) 1 M →
      Nonempty (p.OrdinaryIntegerTable i hT labels C K)

theorem ordinary_single_of_windows (one : WindowSingleConstruction) : OrdinarySingleConstruction := by
  intro n G p hk j L
  obtain ⟨C,M,hWindow⟩ := one p hk j L
  obtain ⟨F,hLayer⟩ := SiblingPlan.single L (ordinaryMagnitudeBound p.count 0+0) (ordinaryHullLimit L)
  refine ⟨max C F,max M (batchesDivisor ordinaryDepth 800),?_⟩
  intro i hT hAlloc
  rcases p.ordinary_split _ _ _ _ _ _ _ _ (le_max_right _ _) hAlloc with hw|hLayerCase
  · obtain ⟨R⟩ := hWindow i hT (hw.mono (le_max_left _ _))
    exact ⟨R.weaken (le_max_left _ _)⟩
  · obtain ⟨S⟩ := hLayerCase
    obtain ⟨R⟩ := hLayer S
    exact ⟨R.weaken (le_max_right _ _)⟩

theorem ordinary_multi_of_windows (many : WindowMultiConstruction) : OrdinaryMultiConstruction := by
  intro n G p labels L
  obtain ⟨C,K,M,hWindow⟩ := many p labels L
  obtain ⟨F,Q,hLayer⟩ := SiblingPlan.multiple p labels L
    (ordinaryMagnitudeBound p.count 0+labels.B) (ordinaryHullLimit L)
  refine ⟨max C F,max K Q,max M (batchesDivisor ordinaryDepth 800),?_⟩
  intro i hT hSupply hAlloc
  rcases p.ordinary_split _ _ _ _ _ _ _ _ (le_max_right _ _) hAlloc with hw|hLayerCase
  · obtain ⟨R⟩ := hWindow i hT
      (fun j => (Nat.mul_le_mul_right _ (le_max_left K Q)).trans (hSupply j)) (hw.mono (le_max_left _ _))
    exact ⟨R.weaken (le_max_left _ _) (le_max_left _ _)⟩
  · obtain ⟨S⟩ := hLayerCase
    obtain ⟨R⟩ := hLayer (fun j => (Nat.mul_le_mul_right _ (le_max_right K Q)).trans (hSupply j)) S
    exact ⟨R.weaken (le_max_right _ _) (le_max_right _ _)⟩

theorem finiteTrees_of_dense_and_windows (hDense : DenseCompletion)
    (one : WindowSingleConstruction) (many : WindowMultiConstruction) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_dense_and_ordinary hDense (ordinary_hub_branch_of_constructions
    (ordinary_single_of_windows one) (ordinary_multi_of_windows many))

end Lax902677Proofs.Compact

end

/-! ## Window Single -/

section

/-! In the one-hub trunk case no saved interval is needed. -/

namespace Lax902677Proofs.Compact.HubProfile.WindowRun

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxHeartbeats 1400000 in
theorem single (L B K : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
      {p : HubProfile n G} {i} {hT : (G i).IsTree} {j : Fin p.count},
      p.WindowRun i L hT j (fun _ => 0) B K 0 → Nonempty (p.OrdinarySingleTable i hT j C) := by
  let c : ℤ := (windowWidth K).factorial
  have hc : 0 < c := by dsimp only [c]; exact_mod_cast Nat.factorial_pos (windowWidth K)
  obtain ⟨F,hF⟩ := windowFullHeight_linear K B (ordinaryCapacity (windowRatio K) L)
    (ordinaryDepth+1) 1 B 0 1 c hc.le
  refine ⟨2*F,?_⟩
  intro n G p i hT j S
  let pool := TripleSupplies.single (Fin (ordinaryDepth+1) × Fin S.batches) S.P S.tab.active (windowWidth K)
  obtain ⟨P,hPhase⟩ := S.ready.groups.finish pool S.trunk S.gTrunk S.ready.cover
    (fun _ hv => S.tab.active_parent S.hg hv) S.depth S.capacity S.domain
    (Finset.Subset.refl _) hc (by norm_num) (by norm_num) S.balanced S.height S.height_nonneg S.bound
  rw [(S.ready.empty rfl).1,(S.ready.empty rfl).2] at hPhase
  have hPow : 0 < c^(ordinaryDepth+1) := pow_pos hc _
  obtain ⟨Q,_,hQ⟩ := S.tab.restore_pairs S.hg S.heavy_fixed S.P P S.kept S.tab.active ∅ ∅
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

end Lax902677Proofs.Compact.HubProfile.WindowRun

namespace Lax902677Proofs.Compact

attribute [local irreducible] ordinaryDepth ordinaryDenominator

open HubProfile

set_option maxRecDepth 8000 in
theorem window_single : WindowSingleConstruction := by
  intro n G p hk j L
  obtain ⟨C,hC⟩ := HubProfile.WindowRun.single L (ordinaryMagnitudeBound p.count 0+0) (ordinaryHullLimit L)
  refine ⟨C,batchesDivisor ordinaryDepth (windowRatio (ordinaryHullLimit L)),?_⟩
  intro i hT h
  obtain ⟨S⟩ := p.prepare_window_run h
  exact hC S

end Lax902677Proofs.Compact

end

/-! ## Window Minimum -/

section

/-! Reserve one complete interval for the minimum. Only its interior
is filled here. Its remaining off-path descendants are left for the
final bounded forest. -/

namespace Lax902677Proofs.Compact

def pathMinimumCost (D E : ℕ) := 3*(10*(20*(22+D)+1)+7*E+1)

private theorem cost_bounds (h n M E : ℕ) (hh : 0 < h) (hn : n ≤ M*h) :
    let r := 10*((20*(22+n)+1:ℕ):ℤ)+6*((E:ℤ)*h)+(E:ℤ)*h+1
    0 ≤ r ∧ 3*r ≤ ((pathMinimumCost M E:ℕ):ℤ)*h := by
  intro r
  have hh' : 1 ≤ (h:ℤ) := by omega
  have hCount' : (n:ℤ) ≤ (M:ℤ)*h := by exact_mod_cast hn
  constructor
  · unfold r
    positivity
  · unfold r pathMinimumCost
    push_cast
    linarith only [hCount',hh']

namespace WindowReady

variable {V J : Type*} [DecidableEq V] [Fintype V] {D : ParentDepth V}
  {P : PartialRows D.parent D.root} {target trunk : Finset V} {K : ℕ}
  (W : WindowReady J D P target trunk 1 K)

set_option maxHeartbeats 800000 in
theorem finish_path (Q : PartialRows D.parent D.root) (hKeep : RoundPiece.Keeps P Q)
    (ambient off : Finset V) (hUse : ∀ v ∈ Q.used, v ∈ ambient)
    (hCover : ∀ v ∈ off, v ∉ W.saved → v ∈ Q.used)
    (hAway : ∀ v ∈ W.saved, v ∉ Q.used) (hSaved : W.saved ⊆ ambient)
    (hTemp : Q.temporary = W.boundary) (hB : Q.Balanced 0)
    (h M E : ℕ) (hh : 0 < h) (hM : ambient.card ≤ M*h)
    (hE : ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ (E:ℤ)*h) :
    ∃ R : PartialRows D.parent D.root, ∃ lo hi : ℤ, RoundPiece.Keeps Q R ∧ R.temporary = ∅ ∧
      R.Balanced lo ∧ (∀ x ∈ R.rows.map Prod.snd, lo ≤ x ∧ x ≤ hi) ∧
      -((pathMinimumCost M E : ℕ):ℤ)*h ≤ lo ∧ hi ≤ ((pathMinimumCost M E:ℕ):ℤ)*h ∧
      R.used.toFinset.card ≤ M*h ∧ (off \ R.used.toFinset).card ≤ K := by
  obtain ⟨p,hK,hRest,hIn,hUp,hLow,hPos,hPos'⟩ := W.last rfl
  obtain ⟨hu,huv⟩ := hKeep _ hUp
  obtain ⟨hl,hlv⟩ := hKeep _ hLow
  obtain ⟨R,lo,hT,hBal,hKept,_,_,hUsed,he,hRange⟩ := Q.exists_saved_path_data
    (p.middleVertices 1) (p.middleVertices 13) p.bareInternal_nodup
    (by simp [PathPlace.middleVertices]) (by simp [PathPlace.middleVertices])
    (fun v hv => hAway v (hIn (List.mem_toFinset.mpr hv))) hu (hTemp.trans hRest)
    (huv.symm ▸ hPos.ne') (hlv.symm ▸ hPos'.ne') p.bare_middle_edge p.bare_first_gap
    p.bare_second_gap hE hB
  let r := Q.savedRadius ((E:ℤ)*h)
  have hCount : (Q.rows.map Prod.snd).toFinset.card ≤ M*h := by
    have hs : Q.used.toFinset ⊆ ambient := fun _ hv => hUse _ (List.mem_toFinset.mp hv)
    have ha := (Finset.card_le_card hs).trans hM
    rw [List.toFinset_card_of_nodup Q.values_nodup,List.length_map]
    rwa [PartialRows.used,List.toFinset_card_of_nodup Q.keys_nodup,List.length_map] at ha
  have hc : 0 ≤ r ∧ 3*r ≤ ((pathMinimumCost M E:ℕ):ℤ)*h := cost_bounds h _ M E hh hCount
  obtain ⟨hPosR,hCost⟩ := hc
  refine ⟨R,lo,3*r,hKept,hT,hBal,hRange,?_,hCost,?_,?_⟩
  · change lo = -(2*r) at he
    linarith only [hPosR,he,hCost]
  · apply le_trans _ hM
    apply Finset.card_le_card
    intro v hv
    rw [List.mem_toFinset,hUsed,List.mem_append] at hv
    exact hv.elim (hUse _) (fun hv => hSaved (hIn (List.mem_toFinset.mpr hv)))
  · apply le_trans _ hK
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hOff,hN⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    exact hN (List.mem_toFinset.mpr (hKept v (hCover v hOff h)).1)

end WindowReady
end Lax902677Proofs.Compact

end

/-! ## Window Multi -/

section

/-! Complete the multi-hub construction on a dominant trunk. -/

namespace Lax902677Proofs.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}

namespace WindowRun

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem multiple (p : HubProfile n G) (labels : MultiHubLabels p.limit) (L B K : ℕ) :
    ∃ C Q : ℕ, ∀ {i} {hT : (G i).IsTree},
      (∀ j, Q*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.WindowRun i L hT labels.root labels.label B K 1 →
      Nonempty (p.OrdinaryIntegerTable i hT labels C Q) := by
  let a : ℤ := labels.A
  let b : ℤ := labels.B
  let D := poolBound (windowWidth K) a b
  obtain ⟨E,hE⟩ := windowFullHeight_linear K B (ordinaryCapacity (windowRatio K) L)
    (ordinaryDepth+1) D B a b 1 (by decide)
  obtain ⟨C,Q,hEnd⟩ := p.finish_saved_forest labels K (pathMinimumCost (D+1) E) (D+1)
  refine ⟨C,max D Q,?_⟩
  intro i hT hSupply S
  let P := S.P
  let h := (p.offHubVertices i).card
  let J := Fin (ordinaryDepth+1) × Fin S.batches
  have hJ : Fintype.card J ≤ h := by simpa [J] using S.cost
  have hHub (j) : p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := S.kept _ ((S.tab.use _).mpr (.inl (S.hub_fixed j)))
    exact ⟨hu,he.trans (S.tab.hubValues j)⟩
  obtain ⟨ambient,hTarget,hCount,hOnly,⟨pool⟩⟩ := p.ordinary_pool i hT labels S.hg P hHub
    S.tab.active S.domain S.tab.active_subset J hJ (windowWidth K)
    (fun j => (Nat.mul_le_mul_right h (le_max_left D Q)).trans (hSupply j))
  let held := S.ready.saved
  have hHeld : held ⊆ S.tab.active := S.ready.groups.targetSaved
  have hab : 0 ≤ a*b := by unfold a b; positivity
  obtain ⟨P₁,hPhase⟩ := S.ready.groups.finish pool S.trunk S.gTrunk S.ready.cover
    (fun _ hv => S.tab.active_parent S.hg hv) S.depth S.capacity S.domain
    hTarget (by decide) hab labels.step_distinct S.balanced S.height S.height_nonneg S.bound
  have hAvoid (v) (hv : v ∈ S.tab.matched) : v ∉ ambient := fun he =>
    (Finset.mem_sdiff.mp (hOnly v (S.tab.matched_offHub hv) he)).2 (List.mem_toFinset.mpr hv)
  obtain ⟨P₂,hKeep₂,hPhase₂⟩ := S.tab.restore_pairs S.hg S.heavy_fixed P P₁ S.kept ambient held S.ready.boundary
    (1^(ordinaryDepth+1)) _ (by rw [one_pow]; decide)
    (layerHeight_nonneg (by decide : (0:ℤ) ≤ 1) S.height_nonneg _) (by positivity) hPhase hAvoid hHeld
  have hE' := hE h S.tab.active.card S.tab.requests.reserve.card ambient.card S.positive
    (Finset.card_le_card S.tab.active_subset) S.reserve_size hCount
  have hB₂ (x) (hx : x ∈ P₂.rows.map Prod.snd) : |x| ≤ (E:ℤ)*h := (hPhase₂.bound x hx).trans hE'
  have hKeep : RoundPiece.Keeps P P₂ := by
    intro v hv
    obtain ⟨hu,he⟩ := hPhase.kept v hv
    rw [one_pow,one_mul] at he
    exact ⟨(hKeep₂ _ hu).1,(hKeep₂ _ hu).2.trans he⟩
  have hCard : (ambient ∪ p.offHubVertices i).card ≤ (D+1)*h := by
    rw [Nat.add_mul,one_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right hCount _)
  obtain ⟨P₃,lo,hi,hKeep₃,hAct₃,hBal₃,hBounds₃,hLo,hHi,hSize,hRest⟩ := S.ready.finish_path P₂ hKeep
    (ambient ∪ p.offHubVertices i) (p.offHubVertices i) hPhase₂.domain hPhase₂.covers
    hPhase₂.untouched (hHeld.trans (hTarget.trans Finset.subset_union_left))
    hPhase₂.temporary hPhase₂.balanced h (D+1) E S.positive hCard hB₂
  have hHub₃ (j) : p.hubs i j ∈ P₃.used ∧ P₃.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := (hKeep.trans hKeep₃) _ (hHub j).1
    exact ⟨hu,he.trans (hHub j).2⟩
  obtain ⟨result⟩ := hEnd i hT S.hg (fun j =>
    (Nat.mul_le_mul_right h (le_max_right D Q)).trans (hSupply j))
    P₃ lo hi hAct₃ hBal₃ hHub₃ hBounds₃ (by simpa only [neg_mul] using hLo) hHi hSize hRest
  exact ⟨result.weaken le_rfl (le_max_right _ _)⟩

end WindowRun
end Lax902677Proofs.Compact.HubProfile

namespace Lax902677Proofs.Compact

open HubProfile

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxRecDepth 8000 in
theorem window_multi : WindowMultiConstruction := by
  intro n G p labels L
  obtain ⟨C,Q,hC⟩ := WindowRun.multiple p labels L
    (ordinaryMagnitudeBound p.count 0+labels.B) (ordinaryHullLimit L)
  refine ⟨C,Q,batchesDivisor ordinaryDepth (windowRatio (ordinaryHullLimit L)),?_⟩
  intro i hT hSupply h
  obtain ⟨S⟩ := p.prepare_window_run h
  exact hC hSupply S

theorem ordinary_hub_branch : HubBranch true :=
  ordinary_hub_branch_of_constructions (ordinary_single_of_windows window_single)
    (ordinary_multi_of_windows window_multi)

theorem finiteTrees_of_dense (hDense : DenseCompletion) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_dense_and_windows hDense window_single window_multi

end Lax902677Proofs.Compact

end

/-! ## Dense Last Case -/

section

/-! Reduction to dense trees with few distinct leaf parents. -/

open Finset
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

open Filter Compact

theorem eventually_dense_leaf_branch :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree →
      (n:ℝ)^(1-denseExponent) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      (n:ℝ)^(1-2*denseExponent) ≤ ((denseLeafParents T).card:ℝ) →
      ∃ label : Fin n → ZMod n, IsRainbowBijection T label :=
  eventually_dense_leaf_combine (a := denseExponent) (b₀ := 1/10000) (b₁ := 1/100000000)
    (by norm_num [denseExponent]) (by norm_num [denseExponent]) (by norm_num [denseExponent])
    le_rfl (by norm_num) eventually_dense_dispersed_mark_bound

def DensePathCompletion : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)], T.IsTree →
    (n:ℝ)^(1-denseExponent) ≤ (Fintype.card (skeletonVertices T):ℝ) →
    ((denseLeafParents T).card:ℝ) ≤ (n:ℝ)^(1-2*denseExponent) →
    ∃ label : Fin n → ZMod n, IsRainbowBijection T label

theorem dense_of_paths (paths : DensePathCompletion) : Compact.DenseCompletion := by
  unfold Compact.DenseCompletion
  apply eventually_atTop.1
  unfold DensePathCompletion at paths
  filter_upwards [eventually_dense_leaf_branch,paths,eventually_ge_atTop (2:ℕ)] with n hL hP hn
  intro T hT hI
  have : NeZero n := ⟨by omega⟩
  let : Fintype (skeletonVertices T) := Fintype.ofFinite _
  have hc : Fintype.card (skeletonVertices T) = (ActiveMass.nonleaves T).card := by
    rw [← Nat.card_eq_fintype_card, skeleton_eq_nonleaves T hT.connected hn]
    change Nat.card ↥(ActiveMass.nonleaves T) = _
    exact Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
  rw [← hc] at hI
  rcases le_total ((denseLeafParents T).card:ℝ) ((n:ℝ)^(1-2*denseExponent)) with h|h
  · exact hP T hT hI h
  · exact hL T hT hI h

theorem finiteTrees_of_paths (paths : DensePathCompletion) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_dense (dense_of_paths paths)

end

end Lax902677Proofs.CompactDense

end
