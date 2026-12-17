import Lax902677Proofs.Core.PaletteExposure
import Lax902677Proofs.Core.PaletteFinish
import Lax902677Proofs.MissingColour
import Lax902677Proofs.TreeCounts

/-! The colour reserved by the degree identity makes the pending leaf quotas balance. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private def labelledGraph (T : SimpleGraph V) (sites : Finset V) : SimpleGraph V where
  Adj x y := x ∈ sites ∧ y ∈ sites ∧ T.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun x h => T.loopless.irrefl x h.2.2⟩

private instance (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) :
    DecidableRel (labelledGraph T sites).Adj :=
  fun x y => inferInstanceAs (Decidable (x ∈ sites ∧ y ∈ sites ∧ T.Adj x y))

private theorem labelledGraph_colours {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) (label : V → G) :
    (labelledGraph T sites).edgeFinset.image (edgeSum label) = batchOldColours T sites label := by
  ext c
  constructor
  · intro hc
    obtain ⟨e, he, rfl⟩ := mem_image.mp hc
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨hv, hw, hAdj⟩ := (labelledGraph T sites).mem_edgeFinset.mp he
      exact mem_image.mpr ⟨(v, w), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, hAdj⟩, rfl⟩
  · intro hc
    obtain ⟨⟨v, w⟩, hPair, rfl⟩ := mem_image.mp hc
    obtain ⟨hMem, hAdj⟩ := mem_filter.mp hPair
    obtain ⟨hv, hw⟩ := mem_product.mp hMem
    exact mem_image.mpr ⟨s(v, w), (labelledGraph T sites).mem_edgeFinset.mpr ⟨hv, hw, hAdj⟩, rfl⟩

variable {n : ℕ} [NeZero n]

theorem reservedColour_update_missing (T : SimpleGraph V) [DecidableRel T.Adj]
    (sites : Finset V) (label : V → ZMod n) {v : V} (hv : v ∉ sites) (z : ZMod n) :
    reservedColour T (insert v sites) 1 (Function.update label v z) =
      reservedColour T sites 1 label - ((T.degree v : ZMod n) - 1) * z := by
  unfold reservedColour
  rw [sum_insert hv, Function.update_self]
  simp only [Nat.cast_one]
  have he : (∑ x ∈ sites, ((T.degree x : ZMod n) - 1) * Function.update label v z x) =
      ∑ x ∈ sites, ((T.degree x : ZMod n) - 1) * label x := by
    apply sum_congr rfl
    intro x hx
    have hne : x ≠ v := fun he => hv (he ▸ hx)
    rw [Function.update_of_ne hne]
  rw [he]
  ring

theorem palette_unused_balance (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label) :
    let rows := univ \ sites.image label
    let columns := univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label
    (∑ y ∈ columns, y) - (∑ x ∈ rows, x) =
      ∑ v : sites, (Nat.card {x // parent x = v} : ZMod n) * label v.val := by
  classical
  let U := labelledGraph T sites
  have hSub : U ≤ T := fun _ _ h => h.2.2
  have hZero (x : V) (hx : x ∉ sites) : U.degree x = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have he : U.neighborFinset x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx (((U.mem_neighborFinset x y).mp hy).1)
    rw [he, card_empty]
  have hEdges : HasDistinctEdgeSums U label := by
    intro e he f hf hh
    induction e using Sym2.inductionOn with
    | _ a b =>
      induction f using Sym2.inductionOn with
      | _ c d =>
        obtain ⟨ha, hb, hab⟩ := (show U.Adj a b from he)
        obtain ⟨hc, hd, hcd⟩ := (show U.Adj c d from hf)
        exact hRainbow.2 ha hb hc hd hab hcd hh
  have hDegree (x : V) (hx : x ∈ sites) :
      T.degree x - U.degree x = Nat.card {v // parent v = (⟨x, hx⟩ : sites)} := by
    let neighbours := T.neighborFinset x \ U.neighborFinset x
    have hS : U.neighborFinset x ⊆ T.neighborFinset x := by
      intro y hy
      exact (T.mem_neighborFinset x y).mpr (hSub ((U.mem_neighborFinset x y).mp hy))
    have hNeigh (y : V) : y ∈ neighbours ↔ T.Adj x y ∧ y ∉ sites := by
      dsimp only [neighbours]
      rw [mem_sdiff, T.mem_neighborFinset, U.mem_neighborFinset]
      constructor
      · exact fun ⟨h, hn⟩ => ⟨h, fun hm => hn ⟨hx, hm, h⟩⟩
      · exact fun ⟨h, hn⟩ => ⟨h, fun hm => hn hm.2.1⟩
    let forward (y : neighbours) : {v // parent v = (⟨x, hx⟩ : sites)} :=
      ⟨⟨y.val, ((hNeigh y.val).mp y.property).2⟩, Subtype.ext
        ((hLeaf _).2 x ((hNeigh y.val).mp y.property).1.symm).symm⟩
    let backward (y : {v // parent v = (⟨x, hx⟩ : sites)}) : neighbours :=
      ⟨y.val.val, (hNeigh _).mpr ⟨by
        have he := (hLeaf y.val).1.symm
        rwa [y.property] at he, y.val.property⟩⟩
    let e : neighbours ≃ {v // parent v = (⟨x, hx⟩ : sites)} :=
      ⟨forward, backward, fun _ => rfl, fun _ => rfl⟩
    have hCard := Nat.card_congr e
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_sdiff_of_subset hS,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hCard
    exact hCard
  have hUsed : reservedColour T sites 1 label ∉ U.edgeFinset.image (edgeSum label) := by
    change reservedColour T sites 1 label ∉ (labelledGraph T sites).edgeFinset.image (edgeSum label)
    rw [labelledGraph_colours]
    exact hAvoid
  have h := balanceUnusedColours_of_injOn T U hSub sites 1 label hRainbow.1 hZero hEdges hUsed
  dsimp only at h ⊢
  change (∑ y ∈ univ.erase (reservedColour T sites 1 label) \
    (labelledGraph T sites).edgeFinset.image (edgeSum label), y) = _ at h
  rw [labelledGraph_colours] at h
  rw [h, Nat.cast_one, one_mul, add_sub_cancel_left]
  rw [← attach_eq_univ, ← sites.sum_attach (fun v => (↑(T.degree v - U.degree v) : ZMod n) * label v)]
  apply sum_congr rfl
  intro x _
  rw [hDegree x.val x.property]

theorem card_batchOldColours_add_one (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (sites : Finset V) (hSites : sites.Nonempty) (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val) :
    (batchOldColours T sites label).card + 1 = sites.card := by
  classical
  let U := T.induce (sites : Set V)
  let old : sites → ZMod n := label ∘ Subtype.val
  have hTree : U.IsTree := by
    have h := induce_compl_leaves_isTree hT ((sites : Set V)ᶜ) (by
      obtain ⟨v, hv⟩ := hSites
      exact ⟨v, by simpa using hv⟩) (fun v hv => (hLeaf ⟨v, hv⟩).subsingleton_neighborSet)
    have hCompl : (((sites : Set V)ᶜ)ᶜ : Set V) = sites := by ext x; simp
    change (T.induce (sites : Set V)).IsTree
    rw [← hCompl]
    exact h
  have hUse : (batchOldColours T sites label : Set (ZMod n)) = edgeSum old '' U.edgeSet := by
    ext c
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hPair, rfl⟩ := mem_image.mp h
      obtain ⟨hAb, hEdge⟩ := mem_filter.mp hPair
      obtain ⟨ha, hb⟩ := mem_product.mp hAb
      exact ⟨s((⟨a, ha⟩ : sites), (⟨b, hb⟩ : sites)), hEdge, rfl⟩
    · rintro ⟨e, he, rfl⟩
      induction e using Sym2.inductionOn with
      | _ a b =>
        exact mem_image.mpr ⟨(a.val, b.val), mem_filter.mpr ⟨mem_product.mpr ⟨a.property, b.property⟩, he⟩, rfl⟩
  have hCard := (tree_edge_count hTree)
  change U.edgeSet.ncard + 1 = Nat.card sites at hCard
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hCard
  have hUsed : (edgeSum old '' U.edgeSet).ncard = U.edgeSet.ncard := hRainbow.induced.2.ncard_image
  rw [← hUse, Set.ncard_coe_finset] at hUsed
  rwa [hUsed]

theorem palette_unused_balance_by_type {I : Type*} [Fintype I] (T : SimpleGraph V) [DecidableRel T.Adj]
    (sites : Finset V) (label : V → ZMod n) (hRainbow : RainbowOn T sites label)
    (parent : {v : V // v ∉ sites} → sites) (hLeaf : ∀ v, IsLeafAt T v.val (parent v).val)
    (shift : I → ZMod n) (type : {v : V // v ∉ sites} → I) (hType : ∀ v, shift (type v) = label (parent v).val)
    (hAvoid : reservedColour T sites 1 label ∉ batchOldColours T sites label) :
    let rows := univ \ sites.image label
    let columns := univ.erase (reservedColour T sites 1 label) \ batchOldColours T sites label
    (∑ y ∈ columns, y) - (∑ x ∈ rows, x) = ∑ i, Nat.card {v // type v = i} • shift i := by
  classical
  dsimp only
  rw [palette_unused_balance T sites label hRainbow parent hLeaf hAvoid]
  simp_rw [← nsmul_eq_mul, ← shift_sum_by_type, hType]

end Lax902677Proofs.Compact
