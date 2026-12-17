import Lax902677Proofs.Core.DenseLeafRepairBatch
import Lax902677Proofs.Core.DensePathElimination
import Lax902677Proofs.Core.DensePathFill
import Lax902677Proofs.Core.DenseVertexStep
import Lax902677Proofs.DenseMatching
import Lax902677Proofs.LeafMatching
import Lax902677Proofs.MissingColour
import Lax902677Proofs.TreeCounts
import Mathlib.Data.Finset.Card
import Mathlib.Order.SymmDiff
import Mathlib.Tactic

/-! ## Dense Leaf Finish -/

section

/-! Restore the pending leaves from a perfect sum matching on the three residual sets. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

open DenseExact

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]

theorem rainbow_from_dense_leaf_matching (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ZMod n) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old) (A : Triple (ZMod n))
    (mark : pending ≃ A 0) (hMark : ∀ v, old (parent v) = (mark v).val)
    (hUnused : (A 1 : Set (ZMod n)) = (Set.range old)ᶜ)
    (hDisjoint : ∀ z ∈ A 2, ∀ e : (G.induce pendingᶜ).edgeSet, z ≠ edgeSum old e.val)
    (hMatch : PerfectSumMatching A) :
    ∃ label : V → ZMod n, IsRainbowBijection G label ∧ ∀ v : (pendingᶜ : Set V), label v.val = old v := by
  obtain ⟨m₁,m₂,hSum⟩ := hMatch
  let rows (v : pending) := (m₁ (mark v)).val
  have hRows : Function.Injective rows := fun _ _ he =>
    mark.injective (m₁.injective (Subtype.ext he))
  have hFree (v : pending) : rows v ∉ Set.range old := by
    change rows v ∈ (Set.range old)ᶜ
    rw [← hUnused]
    exact (m₁ (mark v)).property
  have he (v : pending) : rows v + old (parent v) = (m₂ (mark v)).val := by
    rw [add_comm,hMark,← hSum]
  have hNew : Function.Injective (fun v : pending => rows v + old (parent v)) := by
    intro v w h
    dsimp only at h
    rw [he,he] at h
    exact mark.injective (m₂.injective (Subtype.ext h))
  obtain ⟨label,hI,hE,hKeep,hFill,_⟩ := extend_injective_leaf_labelling pending parent hLeaf old hInj
    hOld rows hRows hFree hNew (fun v e => by
      rw [he]
      exact hDisjoint _ (m₂ (mark v)).property e)
  refine ⟨label,⟨⟨hI,?_⟩,hE⟩,hKeep⟩
  intro x
  by_cases hx : x ∈ Set.range old
  · obtain ⟨v,rfl⟩ := hx
    exact ⟨v,hKeep v⟩
  have hx' : x ∈ (A 1 : Set (ZMod n)) := by rw [hUnused]; exact hx
  obtain ⟨i,hi⟩ := m₁.surjective ⟨x,hx'⟩
  obtain ⟨v,rfl⟩ := mark.surjective i
  exact ⟨v,(hFill v).trans (congrArg Subtype.val hi)⟩

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Close -/

section

/-! Close the dense leaf case from its partly labelled tree and robust sample. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

def leafCoreGraph (G : SimpleGraph V) (pending : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ pending ∧ v ∉ pending
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (pending : Finset V) :
    DecidableRel (leafCoreGraph G pending).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def denseLeafClosingParts (G : SimpleGraph V) [DecidableRel G.Adj] (pending : Finset V)
    (parent : pending → ↑(pendingᶜ : Finset V)) (f : V → ZMod n) : CyclicParts n :=
  ![univ.image (fun x : pending => f (parent x)), univ \ (pendingᶜ : Finset V).image f,
    univ.erase (reservedColour G pendingᶜ 1 f) \ (leafCoreGraph G pending).edgeFinset.image (edgeSum f)]

theorem rainbow_from_robust_leaf_sample (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (f : V → ZMod n) (hLabel : Set.InjOn f ((pendingᶜ : Finset V) : Set V))
    (hCore : HasDistinctEdgeSums (leafCoreGraph G pending) f)
    (hReserve : reservedColour G pendingᶜ 1 f ∉ (leafCoreGraph G pending).edgeFinset.image (edgeSum f))
    (hRoots : ∃ r ∈ (pendingᶜ : Finset V), f r=0)
    (hMarks : ∀ v : pending, f (parent v) ≠ 0)
    (raw : CyclicParts n) (b : ℝ) (hExact : DenseExactSampleGood (flipThird raw) b)
    (hClose : ∀ i, (denseLeafClosingParts G pending parent f i).card = pending.card →
      ((raw i ∆ denseLeafClosingParts G pending parent f i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label ∧ ∀ v ∉ pending, label v=f v := by
  let S : Finset V := pendingᶜ
  let Used := leafCoreGraph G pending
  let c := reservedColour G S 1 f
  let X := univ.image (fun x : pending => f (parent x))
  let Y := univ \ S.image f
  let Z := univ.erase c \ Used.edgeFinset.image (edgeSum f)
  let A := denseLeafClosingParts G pending parent f
  have hAX : A 0=X := rfl
  have hAY : A 1=Y := rfl
  have hAZ : A 2=Z := rfl
  have hPu (v : pending) : (parent v).val ∉ pending := mem_compl.mp (parent v).property
  have hParLabel : Function.Injective (fun x : pending => f (parent x)) := fun _ _ he =>
    hParent (Subtype.ext (hLabel (parent _).property (parent _).property he))
  have hX : X.card=pending.card := by rw [card_image_of_injective _ hParLabel,card_univ,Fintype.card_coe]
  have hY : Y.card=pending.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,card_image_of_injOn hLabel]
    change n-S.card=pending.card
    have hS : S.card+pending.card=Fintype.card V := card_compl_add_card pending
    omega
  let newEdge (v : pending) := s(v.val,(parent v).val)
  have hEdgeInj : Function.Injective newEdge := by
    intro v w he
    rcases (Sym2.mk_eq_mk_iff (p := (v.val,(parent v).val)) (q := (w.val,(parent w).val))).mp he with hp | hp
    · exact Subtype.ext (congrArg Prod.fst hp)
    · have h : v.val=(parent w).val := congrArg Prod.fst hp
      exact (hPu w (h ▸ v.property)).elim
  have hEdges : G.edgeFinset \ Used.edgeFinset = univ.image newEdge := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      constructor
      · intro he
        obtain ⟨huv,hNo⟩ := mem_sdiff.mp he
        have hAdj : G.Adj u v := G.mem_edgeFinset.mp huv
        by_cases hu : u ∈ pending
        · let x : pending := ⟨u,hu⟩
          have hEq := (hLeaf x).2 v hAdj
          exact mem_image.mpr ⟨x,mem_univ _,congrArg (fun w => s(u,w)) hEq.symm⟩
        by_cases hv : v ∈ pending
        · let x : pending := ⟨v,hv⟩
          have hEq := (hLeaf x).2 u hAdj.symm
          exact mem_image.mpr ⟨x,mem_univ _,(congrArg (fun w => s(v,w)) hEq.symm).trans Sym2.eq_swap⟩
        exact (hNo (Used.mem_edgeFinset.mpr ⟨hAdj,hu,hv⟩)).elim
      · rintro he
        obtain ⟨x,_,he⟩ := mem_image.mp he
        rw [← he]
        exact mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (hLeaf x).1,
          fun h => (Used.mem_edgeFinset.mp h).2.1 x.property⟩
  have hSub : Used.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v => exact G.mem_edgeFinset.mpr (Used.mem_edgeFinset.mp he).1
  have hUsedColours : Used.edgeFinset.image (edgeSum f) ⊆ (univ : Finset (ZMod n)).erase c := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => (show c ∉ Used.edgeFinset.image (edgeSum f) from hReserve) (he ▸ hx),mem_univ _⟩
  have hColorInj : Set.InjOn (edgeSum f) (Used.edgeFinset : Set (Sym2 V)) :=
    fun _ he _ hf hh => hCore (Used.mem_edgeFinset.mp he) (Used.mem_edgeFinset.mp hf) hh
  have hZ : Z.card=pending.card := by
    rw [card_sdiff_of_subset hUsedColours,card_image_of_injOn hColorInj,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    have hTreeCard : G.edgeFinset.card+1=n := by
      rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset]
      simpa only [Nat.card_eq_fintype_card,hN] using (tree_edge_count hTree)
    have hCount := congrArg card hEdges
    rw [card_sdiff_of_subset hSub,card_image_of_injective _ hEdgeInj,card_univ,Fintype.card_coe] at hCount
    omega
  let zeroExt (v : V) : ZMod n := if v ∈ pending then 0 else f v
  have hOldSum : (∑ e ∈ Used.edgeFinset,edgeSum zeroExt e) = ∑ e ∈ Used.edgeFinset,edgeSum f e := by
    apply sum_congr rfl
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨_,hu,hv⟩ := Used.mem_edgeFinset.mp he
      simp only [edgeSum_mk,zeroExt,if_neg hu,if_neg hv]
  have hNewSum : (∑ e ∈ G.edgeFinset \ Used.edgeFinset,edgeSum zeroExt e) = ∑ x ∈ X,x := by
    rw [hEdges,sum_image hEdgeInj.injOn,sum_image hParLabel.injOn]
    apply sum_congr rfl
    intro x _
    simp only [newEdge,edgeSum_mk,zeroExt,if_pos x.property,if_neg (hPu x),zero_add]
  have hDegrees : (∑ e ∈ G.edgeFinset,edgeSum zeroExt e) = ∑ v ∈ S, (G.degree v : ZMod n)*f v := by
    rw [sum_edgeSums_eq_sum_degree_mul]
    rw [show S = (univ : Finset V).filter (fun v => v ∉ pending) by ext v; simp [S],sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ pending <;> simp [zeroExt,hv]
  have hAll := sum_sdiff (f := edgeSum zeroExt) hSub
  rw [hNewSum,hOldSum,hDegrees] at hAll
  have hFree := sum_sdiff (f := id) (subset_univ (S.image f))
  rw [sum_image hLabel] at hFree
  have hFreeColours := sum_sdiff (f := id) hUsedColours
  rw [sum_image hColorInj] at hFreeColours
  have hErase := sum_erase_add (univ : Finset (ZMod n)) id (mem_univ c)
  have hColour : c = (∑ v ∈ S,f v)-(∑ v ∈ S,(G.degree v : ZMod n)*f v) := by
    simp only [c,reservedColour,Nat.cast_one,sub_self,zero_mul,zero_sub,sub_mul,one_mul,sum_sub_distrib]
    abel
  have hBalance : (∑ x ∈ X,x)+(∑ y ∈ Y,y)=∑ z ∈ Z,z := by
    change (∑ y ∈ Y,y)+(∑ v ∈ S,f v)=∑ x : ZMod n,x at hFree
    change (∑ z ∈ Z,z)+(∑ e ∈ Used.edgeFinset,edgeSum f e)=∑ a ∈ univ.erase c,a at hFreeColours
    change (∑ a ∈ univ.erase c,a)+c=∑ x : ZMod n,x at hErase
    linear_combination hAll+hFree-hFreeColours-hErase+hColour
  have hMatch : PerfectSumMatching A := by
    have hSize (i) : (A i).card = pending.card := by
      fin_cases i
      · exact hX
      · exact hY
      · exact hZ
    apply sum_matching_of_robust_sample hExact _ _ _ _ (fun i => hClose i (hSize i))
    · intro i
      fin_cases i
      · rfl
      · exact hY.trans hX.symm
      · exact hZ.trans hX.symm
    · exact hBalance
    · intro hz
      obtain ⟨x,_,he⟩ := mem_image.mp hz
      exact hMarks x he
    · obtain ⟨r,hr,hf⟩ := hRoots
      exact fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨r,hr,hf⟩)
  let P : Set V := pending
  let par (x : P) : (Pᶜ : Set V) := ⟨(parent x).val,hPu x⟩
  let old (v : (Pᶜ : Set V)) := f v
  have hOld : Function.Injective old := fun v w he => Subtype.ext (hLabel (mem_compl.mpr v.property) (mem_compl.mpr w.property) he)
  let mark : P ≃ A 0 := Equiv.ofBijective
    (fun v => ⟨f (parent v),mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ he => hParLabel (congrArg Subtype.val he),fun ⟨_,hz⟩ => by
      obtain ⟨v,_,he⟩ := mem_image.mp hz
      exact ⟨v,Subtype.ext he⟩⟩
  have hOldSum' : ∀ e : (G.induce Pᶜ).edgeSet, (e.val.map Subtype.val) ∈ Used.edgeFinset ∧
      edgeSum f (e.val.map Subtype.val)=edgeSum old e.val := by
    rintro ⟨e,he⟩
    revert he
    induction e using Sym2.inductionOn with
    | _ u v => exact fun h => ⟨Used.mem_edgeFinset.mpr ⟨h,u.property,v.property⟩,rfl⟩
  have hUsed : HasDistinctEdgeSums (G.induce Pᶜ) old := by
    intro e he e' he' hh
    have h₁ := hOldSum' ⟨e,he⟩
    have h₂ := hOldSum' ⟨e',he'⟩
    apply Sym2.map.injective Subtype.val_injective
    exact hColorInj h₁.1 h₂.1 (h₁.2.trans (hh.trans h₂.2.symm))
  have hUnused : (A 1 : Set (ZMod n))=(Set.range old)ᶜ := by
    ext x
    simp only [hAY,Y,mem_coe,mem_sdiff,mem_univ,true_and,Set.mem_compl_iff,Set.mem_range,mem_image,old]
    exact not_congr ⟨fun ⟨v,hv,h⟩ => ⟨⟨v,mem_compl.mp hv⟩,h⟩,fun ⟨v,h⟩ => ⟨v,mem_compl.mpr v.property,h⟩⟩
  obtain ⟨label,hLab,hExt⟩ := rainbow_from_dense_leaf_matching P par hLeaf old hOld hUsed A mark
    (fun _ => rfl) hUnused
    (fun k hk e h => (mem_sdiff.mp hk).2 (mem_image.mpr ⟨_,(hOldSum' e).1,(hOldSum' e).2.trans h.symm⟩)) hMatch
  exact ⟨label,hLab,fun v hv => hExt ⟨v,hv⟩⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Partial Close -/

section

/-! Close a leaf reserve directly from the preliminary forest state. -/

open Finset
open scoped Classical symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

theorem close_dense_leaf_partial (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (f : V → ZMod n) (hLabel : DensePartial T pendingᶜ f)
    (hReserve : reservedColour T pendingᶜ 1 f ∉ denseUsedColours T pendingᶜ f)
    (hRoots : ∃ r ∈ (pendingᶜ : Finset V), f r=0) (hMarks : ∀ v : pending, f (parent v) ≠ 0)
    (raw : CyclicParts n) (b : ℝ) (hExact : DenseExactSampleGood (flipThird raw) b)
    (hClose : ∀ i, (denseLeafClosingParts T pending parent f i).card = pending.card →
      ((raw i ∆ denseLeafClosingParts T pending parent f i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    ∃ label : V → ZMod n, IsRainbowBijection T label ∧ ∀ v ∉ pending, label v=f v := by
  have hEdges : (leafCoreGraph T pending).edgeFinset=denseUsedEdges T pendingᶜ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ v w =>
      rw [(leafCoreGraph T pending).mem_edgeFinset, SimpleGraph.mem_edgeSet, denseUsedEdges_mk]
      simp only [leafCoreGraph, mem_compl]
  have hColour : HasDistinctEdgeSums (leafCoreGraph T pending) f := by
    intro e he e' he' hh
    exact hLabel.2 (hEdges ▸ (leafCoreGraph T pending).mem_edgeFinset.mpr he)
      (hEdges ▸ (leafCoreGraph T pending).mem_edgeFinset.mpr he') hh
  have hUnused : reservedColour T pendingᶜ 1 f ∉ (leafCoreGraph T pending).edgeFinset.image (edgeSum f) := by
    rw [hEdges]
    exact hReserve
  exact rainbow_from_robust_leaf_sample T hTree hN pending parent hParent hLeaf f hLabel.1 hColour hUnused
    hRoots hMarks raw b hExact hClose

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Perturbation -/

section

/-! Bound final symmetric differences by the assignments outside a sampled set. -/

open Finset
open scoped Classical symmDiff

namespace Lax902677Proofs.CompactDense

variable {A : Type*} [DecidableEq A]

theorem set_difference_count_to_symmDiff (sample actual : Finset A) {m : ℕ} {B e : ℝ}
    (hSize : actual.card=m) (hSample : |(sample.card : ℝ)-m| ≤ e)
    (hChanges : ((actual \ sample).card : ℝ) ≤ B) : ((sample ∆ actual).card : ℝ) ≤ 2*B+e := by
  have h₁ := card_sdiff_add_card_inter sample actual
  have h₂ := card_sdiff_add_card_inter actual sample
  rw [inter_comm actual sample] at h₂
  have hA : (((sample \ actual).card : ℝ)+(sample ∩ actual).card) = sample.card := by exact_mod_cast h₁
  have hB : (((actual \ sample).card : ℝ)+(sample ∩ actual).card) = m := by rw [← hSize]; exact_mod_cast h₂
  have hCard : (sample ∆ actual).card = (sample \ actual).card+(actual \ sample).card := by
    rw [symmDiff_def]
    apply Finset.card_union_of_disjoint
    exact disjoint_left.mpr (fun x ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
  rw [hCard,Nat.cast_add]
  linarith [(abs_le.mp hSample).2]

theorem sampled_sites_consumed_to_symmDiff (sample actual : Finset A) {m : ℕ} {B e : ℝ}
    (hSize : actual.card=m) (hSample : |(sample.card : ℝ)-m| ≤ e)
    (hConsumed : ((sample \ actual).card : ℝ) ≤ B) : ((sample ∆ actual).card : ℝ) ≤ 2*B+e := by
  have h₁ := card_sdiff_add_card_inter sample actual
  have h₂ := card_sdiff_add_card_inter actual sample
  rw [inter_comm actual sample] at h₂
  have hA : (((sample \ actual).card : ℝ)+(sample ∩ actual).card) = sample.card := by exact_mod_cast h₁
  have hB : (((actual \ sample).card : ℝ)+(sample ∩ actual).card) = m := by rw [← hSize]; exact_mod_cast h₂
  have hCard : (sample ∆ actual).card = (sample \ actual).card+(actual \ sample).card := by
    rw [symmDiff_def]
    apply Finset.card_union_of_disjoint
    exact disjoint_left.mpr (fun x ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)
  rw [hCard,Nat.cast_add]
  linarith [(abs_le.mp hSample).1]

theorem card_symmDiff_le_add (L M R : Finset A) :
    (L ∆ R).card ≤ (L ∆ M).card+(M ∆ R).card :=
  (card_le_card (symmDiff_triangle L M R)).trans (card_union_le _ _)

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Residual -/

section

/-! The robust leaf matching tolerates missed marks and the sites consumed
by individual repairs. The forbidden set already contains the missing colour. -/

open Finset
open scoped Classical symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact HallPaige

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

def missedLeafMarks (marks : Finset V) (f : V → ZMod n) (draw : ZMod n → Fin 3) :=
  marks.filter (fun w => draw (f w) ≠ 1)

def denseLeafMarks (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V)) :=
  univ.image (fun x : pending => (parent x).val)

theorem close_dense_leaf_residual (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (f : V → ZMod n) (hLabel : DensePartial T pendingᶜ f)
    (hReserve : reservedColour T pendingᶜ 1 f ∉ denseUsedColours T pendingᶜ f)
    (hRoots : ∃ r ∈ (pendingᶜ : Finset V), f r=0) (hMarks : ∀ v : pending, f (parent v) ≠ 0)
    (draw : ZMod n → Fin 3) (b e : ℝ) (B : ℕ) (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-pending.card| ≤ e)
    (hSmall : 2*(B : ℝ)+e ≤ (n : ℝ)^(1-50*b))
    (hMiss : (missedLeafMarks (denseLeafMarks pending parent) f draw).card ≤ B)
    (hCost : (denseHeldBan T pendingᶜ f draw (reservedColour T pendingᶜ 1 f)).card ≤ B) :
    ∃ label : V → ZMod n, IsRainbowBijection T label ∧ ∀ v ∉ pending, label v=f v := by
  let S := (pendingᶜ : Finset V)
  let c := reservedColour T S 1 f
  let forbidden := denseHeldBan T S f draw c
  let A := denseLeafClosingParts T pending parent f
  have hX : ((A 0) \ leafModel draw 0).card ≤ B := by
    let M := missedLeafMarks (denseLeafMarks pending parent) f draw
    have hSub : (A 0) \ leafModel draw 0 ⊆ M.image f := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      change x ∈ univ.image (fun v : pending => f (parent v)) at h₁
      obtain ⟨v,_,rfl⟩ := mem_image.mp h₁
      exact mem_image.mpr ⟨(parent v).val,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ v),
        fun h => h₂ (by simpa [leafModel,sampledSet] using h)⟩,rfl⟩
    exact (card_le_card hSub).trans (card_image_le.trans hMiss)
  have hY : (leafModel draw 1 \ A 1).card ≤ B := by
    refine le_trans (card_le_card (show leafModel draw 1 \ A 1 ⊆ forbidden from ?_)) hCost
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    have h : x ∈ S.image f := by
      by_contra hn
      exact h₂ (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ h,by simpa [leafModel,sampledSet] using h₁⟩)
  have hZ : (leafModel draw 2 \ A 2).card ≤ B := by
    refine le_trans (card_le_card (show leafModel draw 2 \ A 2 ⊆ forbidden from ?_)) hCost
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    by_cases he : x=c
    · subst x; exact mem_insert_self _ _
    have hEdges : (leafCoreGraph T pending).edgeFinset=denseUsedEdges T S := by
      ext e
      induction e using Sym2.inductionOn with
      | _ v w =>
        rw [(leafCoreGraph T pending).mem_edgeFinset,SimpleGraph.mem_edgeSet,denseUsedEdges_mk]
        simp only [leafCoreGraph,S,mem_compl]
    have h : x ∈ denseUsedColours T S f := by
      unfold denseUsedColours
      rw [← hEdges]
      by_contra hn
      exact h₂ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,hn⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ h,by simpa [leafModel,sampledSet] using h₁⟩)
  refine close_dense_leaf_partial T hTree hN pending parent hParent hLeaf f hLabel hReserve
    hRoots hMarks (leafModel draw) b hExact ?_
  intro i hi
  refine le_trans ?_ hSmall
  fin_cases i
  · exact set_difference_count_to_symmDiff _ _ hi (hSize 0) (by exact_mod_cast hX)
  · exact sampled_sites_consumed_to_symmDiff _ _ hi (hSize 1) (by exact_mod_cast hY)
  · exact sampled_sites_consumed_to_symmDiff _ _ hi (hSize 2) (by exact_mod_cast hZ)

end
end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Remaining -/

section

/-! Keep the preassigned even slots separate during exceptional path repair.
They are restored to the label inventory before the final matching. -/

open Finset
open scoped Classical BigOperators

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {S A : CyclicParts n} {qs : List (PathCharge n)}

theorem PathRepairSequence.remaining (h : PathRepairSequence qs S A) :
    (∀ i, A i ⊆ S i) ∧
    (A 0).card + qs.length = (S 0).card ∧
    (A 1).card + 5 * qs.length = (S 1).card ∧
    (A 2).card + 2 * qs.length = (S 2).card := by
  induction h with
  | done S => simp
  | take q tail S A x t hx ht hte hDistinct hInside rest ih =>
    let Y := univ.image (exceptionalInterior x q.first t q.phase 2)
    let Z := ({t,t+q.phase} : Finset (ZMod n))
    have hY : Y ⊆ S 1 := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hInside j
    have hZ : Z ⊆ S 2 := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ht
      · exact (mem_singleton.mp hy).symm ▸ hte
    have hPhase : t ≠ t+q.phase := by
      intro he
      have hz : q.phase = 0 := add_left_cancel (he.symm.trans (add_zero t).symm)
      exact q.phase_nontrivial (by rw [hz,nsmul_zero])
    have hYC : Y.card = 5 := by unfold Y; rw [card_image_of_injective _ hDistinct]; simp
    have hZC : Z.card = 2 := by simp [Z,hPhase]
    obtain ⟨hSub,h₀,h₁,h₂⟩ := ih
    change (A 0).card + tail.length = ((S 0).erase x).card at h₀
    change (A 1).card + 5 * tail.length = (S 1 \ Y).card at h₁
    change (A 2).card + 2 * tail.length = (S 2 \ Z).card at h₂
    have hErase := card_erase_add_one hx
    have hRemY := card_sdiff_add_card_eq_card hY
    have hRemZ := card_sdiff_add_card_eq_card hZ
    simp only [List.length_cons]
    refine ⟨fun i => (hSub i).trans ?_, by omega, by omega, by omega⟩
    fin_cases i
    · exact erase_subset x _
    · exact sdiff_subset
    · exact sdiff_subset

def pathRestore (P : Finset (ZMod n)) (S : CyclicParts n) : CyclicParts n :=
  pathRepairLeft (S 0) (S 1 ∪ P) (S 2)

theorem PathRepairSequence.restore (h : PathRepairSequence qs S A)
    (P : Finset (ZMod n)) (hP : Disjoint (S 1) P) :
    PathRepairSequence qs (pathRestore P S) (pathRestore P A) := by
  induction h with
  | done S => exact .done _
  | take q tail S A x t hx ht hte hDistinct hInside rest ih =>
    let Y := univ.image (exceptionalInterior x q.first t q.phase 2)
    have hY : Y ⊆ S 1 := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hInside j
    have he : (S 1 ∪ P) \ Y = (S 1 \ Y) ∪ P := by
      ext y
      have hn (hp : y ∈ P) (hy : y ∈ Y) : False := disjoint_left.mp hP (hY hy) hp
      simp only [mem_sdiff,mem_union]
      tauto
    refine .take q tail (pathRestore P S) (pathRestore P A) x t hx ht hte hDistinct
      (fun j => mem_union_left _ (hInside j)) ?_
    change PathRepairSequence tail
      (pathRepairLeft ((S 0).erase x) ((S 1 ∪ P) \ Y) (S 2 \ {t,t+q.phase})) (pathRestore P A)
    rw [he]
    exact ih (hP.mono_left sdiff_subset)

theorem PathRepairSequence.restored_sum (h : PathRepairSequence qs S A)
    (P : Finset (ZMod n)) (hP : Disjoint (S 1) P)
    (hBalance : pathResidualSum (A 0) (A 1) (A 2) =
      pathResidualSum (S 0) (S 1) (S 2) - (qs.map PathCharge.amount).sum)
    (hPaid : (qs.map PathCharge.amount).sum = pathResidualSum (S 0) (S 1 ∪ P) (S 2)) :
    pathResidualSum (A 0) (A 1 ∪ P) (A 2) = 0 := by
  rw [hPaid] at hBalance
  unfold pathResidualSum at hBalance ⊢
  rw [sum_union hP] at hBalance
  rw [sum_union (hP.mono_left (h.remaining.1 1))]
  calc
    _ = ((∑ x ∈ A 0, x) + (∑ y ∈ A 1, y) - ∑ z ∈ A 2, z) + (∑ x ∈ P, x) := by abel
    _ = 0 := by rw [hBalance]; abel

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Path Distance -/

section

/-! Estimate the final change to each part of the ordinary-path matching. -/

open Finset
open scoped Classical BigOperators symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

def expandedPathSample (raw : CyclicParts n) : CyclicParts n :=
  ![univ.image (densePathSlot (raw 0)),raw 1,raw 2]

theorem densePathClosing_card (K L Z : Finset (ZMod n))
    (hSlots : Function.Injective (densePathSlot K))
    (hInside : ∀ x, densePathEven K x ∈ L) (hDisj : Disjoint K L)
    (hL : L.card=5*K.card) (hZ : Z.card=3*K.card) :
    ∀ i, (densePathClosingParts K L Z i).card = 3*K.card := by
  let X := univ.image (densePathSlot K)
  let E := univ.image (densePathEven K)
  have hSub : E ⊆ L := by intro x hx; obtain ⟨u,_,rfl⟩ := mem_image.mp hx; exact hInside u
  have hAway : Disjoint K E := hDisj.mono_right hSub
  have hLayout : X=K ∪ E := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_image.mp hy
      induction j using Fin.cases with
      | zero => exact mem_union_left _ (by simpa [densePathSlot] using u.property)
      | succ j => exact mem_union_right _ (mem_image_of_mem (densePathEven K) (mem_univ (u,j)))
    · intro hy
      rcases mem_union.mp hy with h | h
      · exact mem_image.mpr ⟨(⟨y,h⟩,0),mem_univ _,by simp [densePathSlot]⟩
      · obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem (densePathSlot K) (mem_univ (u,j.succ))
  have hRemove : L \ X=L \ E := by
    rw [hLayout]
    ext x
    simp only [mem_sdiff,mem_union,not_or]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨h,e⟩ => ⟨h,fun k => disjoint_left.mp hDisj k h,e⟩⟩
  have hXE : X.card=3*K.card := by
    rw [card_image_of_injective _ hSlots,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]
  have hEven : Function.Injective (densePathEven K) := by
    intro x y h
    have hEq := hSlots h
    exact Prod.ext (congrArg (fun q : K × Fin 3 => q.1) hEq)
      (Fin.succ_injective _ (congrArg (fun q : K × Fin 3 => q.2) hEq))
  have hE : E.card=2*K.card := by
    rw [card_image_of_injective _ hEven,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]
  have hRemain : (L \ X).card=3*K.card := by
    rw [hRemove,card_sdiff_of_subset hSub,hE,hL]
    omega
  intro i
  fin_cases i
  · exact hXE
  · exact hRemain
  · exact hZ

theorem densePathSlot_restrict {K U : Finset (ZMod n)} (hs : U ⊆ K)
    (hSlots : Function.Injective (densePathSlot K)) : Function.Injective (densePathSlot U) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have h := hSlots (a₁ := (⟨x.val,hs x.property⟩,i)) (a₂ := (⟨y.val,hs y.property⟩,j)) he
  exact Prod.ext (Subtype.ext (congrArg (fun z : K × Fin 3 => z.1.val) h)) (congrArg (fun z : K × Fin 3 => z.2) h)

theorem densePathSlot_loss (K U : Finset (ZMod n)) :
    (univ.image (densePathSlot K) \ univ.image (densePathSlot U)).card ≤ 3*(K \ U).card := by
  have hs : univ.image (densePathSlot K) \ univ.image (densePathSlot U) ⊆
      univ.image (densePathSlot (K \ U)) := by
    intro z hz
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hz
    obtain ⟨⟨x,j⟩,_,rfl⟩ := mem_image.mp hl
    have hn : x.val ∉ U := fun h => hr (mem_image.mpr ⟨(⟨x.val,h⟩,j),mem_univ _,rfl⟩)
    exact mem_image.mpr ⟨(⟨x.val,mem_sdiff.mpr ⟨x.property,hn⟩⟩,j),mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (by
    rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]))

theorem densePath_repair_distance (raw A : CyclicParts n) (P : Finset (ZMod n))
    (hP : Disjoint (A 1) P) (hEven : ∀ x, densePathEven (A 0) x ∈ P)
    (hDisj : Disjoint (A 0) (A 1 ∪ P)) (hSlots : Function.Injective (densePathSlot (A 0)))
    (hL : (A 1 ∪ P).card = 5*(A 0).card) (hZ : (A 2).card = 3*(A 0).card)
    {e : ℝ} (hCount : ∀ i, |((expandedPathSample raw i).card : ℝ) - (3*(A 0).card : ℕ)| ≤ e) :
    ∀ i, ((expandedPathSample raw i ∆ densePathClosingParts (A 0) (A 1 ∪ P) (A 2) i).card : ℝ)
      ≤ 2*(3*((pathRepairBan raw A).card : ℝ))+e := by
  intro i
  have hInside (x) : densePathEven (A 0) x ∈ A 1 ∪ P := mem_union_right _ (hEven x)
  refine sampled_sites_consumed_to_symmDiff _ _
    (densePathClosing_card _ _ _ hSlots hInside hDisj hL hZ i) (hCount i) ?_
  have hBan (j : Fin 3) : (raw j \ A j).card ≤ (pathRepairBan raw A).card := by
    apply card_le_card
    fin_cases j
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  have hSmall (j : Fin 3) : (raw j \ A j).card ≤ 3*(pathRepairBan raw A).card := by
    have := hBan j
    omega
  have hFree : A 1 ⊆ ((A 1 ∪ P) \ univ.image (densePathSlot (A 0))) := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_union_left _ hy,?_⟩
    rintro he
    obtain ⟨⟨x,j⟩,_,rfl⟩ := mem_image.mp he
    induction j using Fin.cases with
    | zero =>
      exact disjoint_left.mp hDisj (by simpa [densePathSlot] using x.property)
        (mem_union_left _ hy)
    | succ j => exact disjoint_left.mp hP hy (hEven (x,j))
  have h : (expandedPathSample raw i \ densePathClosingParts (A 0) (A 1 ∪ P) (A 2) i).card ≤
      3*(pathRepairBan raw A).card := by
    fin_cases i
    · exact (densePathSlot_loss _ _).trans (Nat.mul_le_mul_left 3 (hBan 0))
    · exact (card_le_card (sdiff_subset_sdiff (Subset.refl _) hFree)).trans (hSmall 1)
    · exact hSmall 2
  exact_mod_cast h

end
end Lax902677Proofs.CompactDense

end
