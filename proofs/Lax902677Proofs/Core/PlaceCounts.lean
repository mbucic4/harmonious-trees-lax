import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Counting bounded-size pieces and packing siblings of the same parent. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

theorem card_small_pieces_in {V W : Type*} [DecidableEq W]
    (places : Finset V) (piece : V → Finset W) (ambient : Finset W) (K : ℕ)
    (hDis : (places : Set V).PairwiseDisjoint piece)
    (hInside : ∀ v ∈ places, piece v ⊆ ambient)
    (hCount : 2*ambient.card ≤ (K+1)*places.card) :
    places.card ≤ 2*(places.filter (fun v => (piece v).card ≤ K)).card := by
  classical
  let bad := places.filter (fun v => K < (piece v).card)
  let good := places.filter (fun v => (piece v).card ≤ K)
  have hSub : bad ⊆ places := Finset.filter_subset _ _
  have hBound : (K+1)*bad.card ≤ ambient.card := by
    calc
      _ = ∑ v ∈ bad, (K+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ bad, (piece v).card := Finset.sum_le_sum fun v hv => by
        have h := (Finset.mem_filter.mp hv).2
        omega
      _ = (bad.biUnion piece).card := (Finset.card_biUnion (by
        intro a ha b hb hne
        exact hDis (hSub ha) (hSub hb) hne)).symm
      _ ≤ ambient.card := Finset.card_le_card (fun _ hv => by
        obtain ⟨v,hv,hm⟩ := Finset.mem_biUnion.mp hv
        exact hInside v (hSub hv) hm)
  have hBad : 2*bad.card ≤ places.card := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K+1)
    calc
      _ = 2*((K+1)*bad.card) := by ring
      _ ≤ 2*ambient.card := Nat.mul_le_mul_left _ hBound
      _ ≤ _ := hCount
  have hTotal : good.card+bad.card = places.card := by
    change (places.filter (fun v => (piece v).card ≤ K)).card +
      (places.filter (fun v => K < (piece v).card)).card = places.card
    simpa only [not_le] using
      Finset.card_filter_add_card_filter_not (s := places) (p := fun v => (piece v).card ≤ K)
  change places.card ≤ 2*good.card
  omega

theorem card_small_pieces {V W : Type*} [Fintype W] [DecidableEq W]
    (places : Finset V) (piece : V → Finset W) (K : ℕ)
    (hDis : (places : Set V).PairwiseDisjoint piece)
    (hCount : 2*Fintype.card W ≤ (K+1)*places.card) :
    places.card ≤ 2*(places.filter (fun v => (piece v).card ≤ K)).card :=
  card_small_pieces_in places piece Finset.univ K hDis (fun _ _ => Finset.subset_univ _) (by simpa)

structure SiblingBlocks {V W : Type*} [DecidableEq V] [DecidableEq W]
    (roots : Finset V) (key : V → W) (size : ℕ) where
  blocks : Finset (Finset V)
  size_eq : ∀ block ∈ blocks, block.card = size
  subset : ∀ block ∈ blocks, block ⊆ roots
  same_key : ∀ block ∈ blocks, ∀ v ∈ block, ∀ w ∈ block, key v = key w
  disjoint : (blocks : Set (Finset V)).PairwiseDisjoint id
  count : roots.card ≤ size*blocks.card+(size-1)*(roots.image key).card

/-- Pack full same-key blocks with fewer than `size` leftovers for each key. -/
theorem exists_sibling_blocks {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (roots : Finset V) (key : V → W) {size : ℕ} (hSize : 0 < size) :
    Nonempty (SiblingBlocks roots key size) := by
  classical
  let validBlock (s : Finset V) : Prop :=
    s.card = size ∧ s ⊆ roots ∧ ∀ v ∈ s, ∀ w ∈ s, key v = key w
  let admissible (sets : Finset (Finset V)) : Prop :=
    (∀ s ∈ sets, validBlock s) ∧ (sets : Set (Finset V)).PairwiseDisjoint id
  let families := (Finset.univ : Finset (Finset (Finset V))).filter admissible
  have hEmpty : ∅ ∈ families := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp,?_⟩
    intro s hs
    exact (Finset.notMem_empty s hs).elim
  obtain ⟨sets,hSets,hMax⟩ := Finset.exists_mem_eq_sup families ⟨∅,hEmpty⟩ Finset.card
  have hValid := (Finset.mem_filter.mp hSets).2
  have hUsed : sets.biUnion id ⊆ roots :=
    fun _ hu => by
      obtain ⟨s,hs,hm⟩ := Finset.mem_biUnion.mp hu
      exact (hValid.1 s hs).2.1 hm
  let rem := roots \ sets.biUnion id
  have hLeft (k : W) : (rem.filter (fun v => key v = k)).card ≤ size-1 := by
    by_contra! hBig
    have hEnough : size ≤ (rem.filter (fun v => key v = k)).card := by omega
    obtain ⟨s,hs,hCard⟩ := Finset.exists_subset_card_eq hEnough
    have hSeparate (t : Finset V) (ht : t ∈ sets) : Disjoint s t := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hs hv)).1)).2
        (Finset.mem_biUnion.mpr ⟨t,ht,hw⟩)
    have hNew : s ∉ sets := by
      intro ht
      have hn : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v,hv⟩ := hn
      exact Finset.disjoint_left.mp (hSeparate s ht) hv hv
    have hInsert : insert s sets ∈ families := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · refine ⟨hCard,fun _ hx => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hs hx)).1)).1,
            fun v hv w hw => ((Finset.mem_filter.mp (hs hv)).2).trans
              ((Finset.mem_filter.mp (hs hw)).2).symm⟩
        · exact hValid.1 _ ht
      · intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with he | hu'
        · rw [he]
          rcases Finset.mem_insert.mp hv with he' | hv'
          · exact (hne (he.trans he'.symm)).elim
          · exact hSeparate v hv'
        · rcases Finset.mem_insert.mp hv with he' | hv'
          · rw [he']
            exact (hSeparate u hu').symm
          · exact hValid.2 hu' hv' hne
    have hLe := Finset.le_sup (f := Finset.card) hInsert
    rw [hMax,Finset.card_insert_of_notMem hNew] at hLe
    omega
  refine ⟨⟨sets,fun s hs => (hValid.1 s hs).1,fun s hs => (hValid.1 s hs).2.1,
    fun s hs => (hValid.1 s hs).2.2,hValid.2,?_⟩⟩
  have hRem : rem.card ≤ (size-1)*(roots.image key).card := by
    calc
      _ = ∑ k ∈ roots.image key, (rem.filter (fun v => key v = k)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter rem (roots.image key) key]
        have hFilter : rem.filter (fun v => key v ∈ roots.image key) = rem := by
          ext v
          constructor
          · exact fun h => (Finset.mem_filter.mp h).1
          · intro hv
            have hm : v ∈ roots := (Finset.mem_sdiff.mp hv).1
            exact Finset.mem_filter.mpr ⟨hv,Finset.mem_image_of_mem key hm⟩
        rw [hFilter]
      _ ≤ ∑ _ ∈ roots.image key, (size-1) := Finset.sum_le_sum fun k _ => hLeft k
      _ = _ := by simp [Nat.mul_comm]
  have hCovered : (sets.biUnion id).card = size*sets.card := by
    rw [Finset.card_biUnion hValid.2]
    simp only [id_eq]
    rw [Finset.sum_congr rfl (fun s hs => (hValid.1 s hs).1)]
    simp [Nat.mul_comm]
  have hTotal := Finset.card_sdiff_add_card_eq_card hUsed
  change rem.card + (sets.biUnion id).card = roots.card at hTotal
  omega

end Lax902677Proofs.Compact
