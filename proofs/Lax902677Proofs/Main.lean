import Lax902677Proofs.TreeCounts
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
The statements of the main theorem and its two principal inputs, together with the reduction steps.
Graphs and edges use Mathlib's `SimpleGraph` and `Sym2`.
-/

namespace Lax902677Proofs

variable {V A : Type*}

/-- The sum of the endpoint labels of an unordered edge. -/
def edgeSum [AddCommMagma A] (label : V → A) : Sym2 V → A :=
  Sym2.lift ⟨fun u v => label u + label v, fun u v => add_comm (label u) (label v)⟩

@[simp] theorem edgeSum_mk [AddCommMagma A] (label : V → A) (u v : V) :
    edgeSum label s(u, v) = label u + label v := rfl

def HasDistinctEdgeSums [AddCommMagma A] (G : SimpleGraph V) (label : V → A) : Prop :=
  Set.InjOn (edgeSum label) G.edgeSet

theorem hasDistinctEdgeSums_iff [AddCommMagma A] (G : SimpleGraph V) (label : V → A) :
    HasDistinctEdgeSums G label ↔
      ∀ ⦃u v x y : V⦄, G.Adj u v → G.Adj x y →
        label u + label v = label x + label y → s(u, v) = s(x, y) := by
  constructor
  · intro h u v x y huv hxy hsum
    exact h huv hxy hsum
  · intro h e he e' he' hsum
    induction e, e' using Sym2.inductionOn₂ with
    | _ u v x y => exact h he he' hsum

def IsHarmoniousLabelling [AddCommMagma A] (G : SimpleGraph V) (label : V → A) : Prop :=
  Function.Surjective label ∧ HasDistinctEdgeSums G label

def IsRainbowBijection [AddCommMagma A] (G : SimpleGraph V) (label : V → A) : Prop :=
  Function.Bijective label ∧ HasDistinctEdgeSums G label

/-- `leaf` has exactly one neighbour, namely `root`. -/
def IsLeafAt (G : SimpleGraph V) (leaf root : V) : Prop :=
  G.Adj leaf root ∧ ∀ v, G.Adj leaf v → v = root

def leafNeighbours (G : SimpleGraph V) (root : V) : Set V :=
  {leaf | IsLeafAt G leaf root}

noncomputable abbrev leafNeighbourCount (G : SimpleGraph V) (root : V) : ℕ :=
  (leafNeighbours G root).ncard

/-- The main statement, with the vertices enumerated by `Fin n`. -/
def MainTheorem : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
    ∃ label : Fin n → ZMod (n - 1), IsHarmoniousLabelling G label

/-- The manuscript's rainbow-bijection statement for trees away from a star. -/
def RainbowTheorem : Prop :=
  ∃ K N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.IsTree →
    (∀ root, K + 1 + leafNeighbourCount G root ≤ n) →
      ∃ label : Fin n → ZMod n, IsRainbowBijection G label

/-- The integer labelling of a rooted tree used in the case close to a star. -/
def IsRootedIntegerLabelling (G : SimpleGraph V) (root : V) (label : V → ℤ) : Prop :=
  label root = 0 ∧
  (∀ u v, label u = label v → u = v ∨ label u = 0) ∧
  (∀ u v, u ≠ root → v ≠ root → label u = 0 → label v = 0 → u = v) ∧
  HasDistinctEdgeSums G label ∧ Set.MapsTo (edgeSum label) G.edgeSet (Set.range label)

def RootedIntegerTheorem : Prop :=
  ∀ n, ∀ G : SimpleGraph (Fin n), G.IsTree → ∀ root,
    ∃ label, IsRootedIntegerLabelling G root label

theorem edgeSum_comp [AddCommMagma A] {W : Type*} (f : W → V) (label : V → A) (e : Sym2 W) :
    edgeSum (label ∘ f) e = edgeSum label (e.map f) := by
  refine e.inductionOn ?_
  intro a b
  rfl

theorem HasDistinctEdgeSums.comp_iso [AddCommMagma A] {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {label : W → A} (h : HasDistinctEdgeSums H label) (f : G ≃g H) :
    HasDistinctEdgeSums G (label ∘ f) := by
  intro a ha b hb hEq
  rw [edgeSum_comp, edgeSum_comp] at hEq
  exact (Sym2.map.injective f.injective) <|
    h (f.map_mem_edgeSet_iff.mpr ha) (f.map_mem_edgeSet_iff.mpr hb) hEq

/-- A tree on `n` vertices uses fewer than `n` distinct edge colours. -/
theorem exists_missingColour [Finite V] {n : ℕ} {G : SimpleGraph V} (hG : G.IsTree)
    (hCard : Nat.card V = n) (hn : 0 < n) {label : V → ZMod n} :
    ∃ c, ∀ e ∈ G.edgeSet, edgeSum label e ≠ c := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_contra! h
  have hSurj : Function.Surjective (fun e : G.edgeSet => edgeSum label e) := by
    intro c
    obtain ⟨e, he, hc⟩ := h c
    exact ⟨⟨e, he⟩, hc⟩
  have hLe := Nat.card_le_card_of_surjective _ hSurj
  have hSize : Nat.card (ZMod n) = n := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have hEdges := (tree_edge_count hG)
  change Nat.card G.edgeSet + 1 = Nat.card V at hEdges
  omega

/-- Restore a degree-one vertex using a colour absent from the induced tree. -/
theorem restoreLeafGraph {m : ℕ} {G : SimpleGraph V} {leaf root : V}
    (hLeaf : IsLeafAt G leaf root) (old : {v : V // v ≠ leaf} → ZMod m)
    (hCover : Function.Surjective old)
    (hDistinct : HasDistinctEdgeSums (G.induce {v | v ≠ leaf}) old)
    {missing : ZMod m}
    (hMissing : ∀ e ∈ (G.induce {v | v ≠ leaf}).edgeSet, edgeSum old e ≠ missing) :
    ∃ label : V → ZMod m, IsHarmoniousLabelling G label := by
  classical
  have hr : root ≠ leaf := hLeaf.1.ne.symm
  let label (v : V) : ZMod m := if h : v ≠ leaf then old ⟨v, h⟩ else missing - old ⟨root, hr⟩
  have hOld (v : V) (h : v ≠ leaf) : label v = old ⟨v, h⟩ := by simp [label, h]
  have hNew : label leaf + label root = missing := by
    simp [label, hr]
  have incident {a b : V} (hab : G.Adj a b) (h : a = leaf ∨ b = leaf) :
      s(a, b) = s(leaf, root) ∧ label a + label b = missing := by
    rcases h with rfl | rfl
    · obtain rfl := hLeaf.2 b hab
      exact ⟨rfl, hNew⟩
    · obtain rfl := hLeaf.2 a hab.symm
      exact ⟨Sym2.eq_swap, (add_comm _ _).trans hNew⟩
  have avoids {a b : V} (hab : G.Adj a b) (ha : a ≠ leaf) (hb : b ≠ leaf) :
      label a + label b ≠ missing := by
    rw [hOld a ha, hOld b hb]
    exact hMissing s(⟨a, ha⟩, ⟨b, hb⟩) hab
  refine ⟨label, ?_, (hasDistinctEdgeSums_iff G label).mpr ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := hCover x
    exact ⟨v, (hOld v v.property).trans hv⟩
  · intro a b c d hab hcd hEq
    by_cases hAB : a = leaf ∨ b = leaf
    · by_cases hCD : c = leaf ∨ d = leaf
      · exact (incident hab hAB).1.trans (incident hcd hCD).1.symm
      · push Not at hCD
        exact (avoids hcd hCD.1 hCD.2 (hEq.symm.trans (incident hab hAB).2)).elim
    · push Not at hAB
      by_cases hCD : c = leaf ∨ d = leaf
      · exact (avoids hab hAB.1 hAB.2 (hEq.trans (incident hcd hCD).2)).elim
      · push Not at hCD
        have hab' : (G.induce {v | v ≠ leaf}).Adj ⟨a, hAB.1⟩ ⟨b, hAB.2⟩ := hab
        have hcd' : (G.induce {v | v ≠ leaf}).Adj ⟨c, hCD.1⟩ ⟨d, hCD.2⟩ := hcd
        simp only [hOld a hAB.1, hOld b hAB.2, hOld c hCD.1, hOld d hCD.2] at hEq
        exact congrArg (Sym2.map Subtype.val)
          ((hasDistinctEdgeSums_iff _ _).mp hDistinct hab' hcd' hEq)

theorem IsLeafAt.ne {G : SimpleGraph V} {leaf root : V} (h : IsLeafAt G leaf root) :
    leaf ≠ root := h.1.ne

theorem IsLeafAt.subsingleton_neighborSet {G : SimpleGraph V} {leaf root : V}
    (h : IsLeafAt G leaf root) : (G.neighborSet leaf).Subsingleton := by
  intro u hu v hv
  exact (h.2 u hu).trans (h.2 v hv).symm

theorem leafNeighbours_ncard_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (root : V) : leafNeighbourCount G root = leafNeighbourCount H (f root) := by
  apply Nat.card_congr
  apply f.toEquiv.subtypeEquiv
  intro leaf
  change IsLeafAt G leaf root ↔ IsLeafAt H (f leaf) (f root)
  constructor
  · intro h
    refine ⟨f.map_adj_iff.mpr h.1, ?_⟩
    intro v hv
    obtain ⟨u, rfl⟩ := f.surjective v
    exact congrArg f (h.2 u (f.map_adj_iff.mp hv))
  · intro h
    exact ⟨f.map_adj_iff.mp h.1, fun u hu => f.injective (h.2 _ (f.map_adj_iff.mpr hu))⟩

theorem exists_leafAt [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ leaf root, IsLeafAt G leaf root := by
  classical
  obtain ⟨leaf, hDegree⟩ := hG.exists_vert_degree_one_of_nontrivial
  obtain ⟨root, hNeighbour⟩ := Finset.card_eq_one.mp hDegree
  have hOnly (v : V) : G.Adj leaf v ↔ v = root := by
    rw [← G.mem_neighborFinset, hNeighbour, Finset.mem_singleton]
  exact ⟨leaf, root, (hOnly root).mpr rfl, fun v hv => (hOnly v).mp hv⟩

/-- Removing degree-one vertices preserves the tree if a vertex remains. -/
theorem induce_compl_leaves_isTree {G : SimpleGraph V} (hG : G.IsTree) (S : Set V)
    (hRemain : Sᶜ.Nonempty) (hLeaves : ∀ v ∈ S, (G.neighborSet v).Subsingleton) :
    (G.induce Sᶜ).IsTree := by
  have hConnected : (G.induce Sᶜ).Connected := by
    let : Nonempty (Sᶜ : Set V) := hRemain.to_subtype
    refine ⟨hG.connected.preconnected.induce_of_degree_eq_one ?_⟩
    intro v hv
    exact hLeaves v (by simpa using hv)
  exact { hConnected with isAcyclic := hG.isAcyclic.induce _ }

/-- Deleting one leaf can increase any remaining vertex's leaf count by at most one. -/
theorem leafNeighbourCount_delete_le [Finite V] {G : SimpleGraph V} {leaf root : V}
    (hLeaf : IsLeafAt G leaf root) (u : {v : V // v ≠ leaf}) :
    leafNeighbourCount (G.induce {v | v ≠ leaf}) u ≤ leafNeighbourCount G u.val + 1 := by
  have hSubset : Subtype.val '' leafNeighbours (G.induce {v | v ≠ leaf}) u ⊆
      insert root (leafNeighbours G u.val) := by
    rintro v ⟨w, hw, rfl⟩
    by_cases h : w.val = root
    · exact Or.inl h
    · refine Or.inr ⟨hw.1, ?_⟩
      intro x hx
      have hx' : x ≠ leaf := by
        rintro rfl
        exact h (hLeaf.2 _ hx.symm)
      exact congrArg Subtype.val (hw.2 ⟨x, hx'⟩ hx)
  calc
    _ = (Subtype.val '' leafNeighbours (G.induce {v | v ≠ leaf}) u).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (insert root (leafNeighbours G u.val)).ncard := Set.ncard_le_ncard hSubset
    _ ≤ _ := Set.ncard_insert_le _ _

/-- The case in the introduction that deletes a single leaf. -/
theorem harmonious_of_rainbow_delete_leaf {n K : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hG : G.IsTree) (hQuotas : ∀ root, K + 3 + leafNeighbourCount G root ≤ n)
    (hRainbow : ∀ H : SimpleGraph (Fin (n - 1)), H.IsTree →
      (∀ root, K + 1 + leafNeighbourCount H root ≤ n - 1) →
      ∃ label : Fin (n - 1) → ZMod (n - 1), IsRainbowBijection H label) :
    ∃ label : Fin n → ZMod (n - 1), IsHarmoniousLabelling G label := by
  classical
  have hn' : 1 < n := by omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn')
  obtain ⟨leaf, root, hLeaf⟩ := exists_leafAt hG
  let oldGraph := G.induce {v | v ≠ leaf}
  have hOldTree : oldGraph.IsTree := by
    apply induce_compl_leaves_isTree hG ({leaf} : Set (Fin n))
    · exact ⟨root, hLeaf.ne.symm⟩
    · intro v hv
      have hv' : v = leaf := hv
      subst v
      exact hLeaf.subsingleton_neighborSet
  have hOldCard : Nat.card {v : Fin n // v ≠ leaf} = n - 1 := by
    change ({leaf} : Set (Fin n))ᶜ.ncard = n - 1
    rw [Set.ncard_compl, Nat.card_fin, Set.ncard_singleton]
  have hOldCardFin : Fintype.card {v : Fin n // v ≠ leaf} = n - 1 := by
    rwa [← Nat.card_eq_fintype_card]
  let f := oldGraph.overFinIso hOldCardFin
  have hOldQuotas (v : Fin (n - 1)) :
      K + 1 + leafNeighbourCount (oldGraph.overFin hOldCardFin) v ≤ n - 1 := by
    obtain ⟨u, rfl⟩ := f.surjective v
    rw [← leafNeighbours_ncard_iso f u]
    have hGain := leafNeighbourCount_delete_le hLeaf u
    have hBound := hQuotas u.val
    change leafNeighbourCount oldGraph u ≤ leafNeighbourCount G u.val + 1 at hGain
    omega
  obtain ⟨label, hLabel⟩ := hRainbow _ (f.isTree_iff.mp hOldTree) hOldQuotas
  obtain ⟨missing, hMissing⟩ := exists_missingColour hOldTree hOldCard (by omega)
    (label := label ∘ f)
  exact restoreLeafGraph hLeaf (label ∘ f) (hLabel.1.surjective.comp f.surjective)
    (hLabel.2.comp_iso f) hMissing

/-- Restore all removed leaves of one root, using exactly the unused colours. -/
theorem restoreLeavesAtRoot [Finite V] {m : ℕ} (hm : 0 < m) {G : SimpleGraph V}
    (hSize : Nat.card V = m + 1) (S : Set V) (root : (Sᶜ : Set V))
    (hLeaves : ∀ v ∈ S, IsLeafAt G v root.val) (hOldTree : (G.induce Sᶜ).IsTree)
    (old : (Sᶜ : Set V) → ZMod m) (hRoot : old root = 0)
    (hDistinct : HasDistinctEdgeSums (G.induce Sᶜ) old)
    (hCovered : Set.MapsTo (edgeSum old) (G.induce Sᶜ).edgeSet (Set.range old)) :
    ∃ label : V → ZMod m, IsHarmoniousLabelling G label := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let used := edgeSum old '' (G.induce Sᶜ).edgeSet
  have hUsed : used.ncard = (G.induce Sᶜ).edgeSet.ncard := hDistinct.ncard_image
  have hOldEdges := (tree_edge_count hOldTree)
  change (G.induce Sᶜ).edgeSet.ncard + 1 = (Sᶜ : Set V).ncard at hOldEdges
  have hParts := Set.ncard_add_ncard_compl S
  have hModCard : Nat.card (ZMod m) = m := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have hMissingCount : (usedᶜ : Set (ZMod m)).ncard = m - used.ncard := by
    rw [Set.ncard_compl, hModCard]
  have hLeafCount : Nat.card S = Nat.card (usedᶜ : Set (ZMod m)) := by
    change S.ncard = (usedᶜ : Set (ZMod m)).ncard
    omega
  let : Fintype S := Fintype.ofFinite _
  let : Fintype (usedᶜ : Set (ZMod m)) := Fintype.ofFinite _
  let assign : S ≃ (usedᶜ : Set (ZMod m)) := Fintype.equivOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using hLeafCount)
  let label (v : V) : ZMod m := if h : v ∈ S then (assign ⟨v, h⟩).val else old ⟨v, h⟩
  have hOld (v : (Sᶜ : Set V)) : label v.val = old v := by
    have hv : v.val ∉ S := v.property
    simp [label, hv]
  have hNew (v : S) : label v.val = (assign v).val := by simp [label, v.property]
  have incident {a b : V} (hab : G.Adj a b) (h : a ∈ S ∨ b ∈ S) :
      ∃ v : S, s(a, b) = s(v.val, root.val) ∧ label a + label b = (assign v).val := by
    rcases h with ha | hb
    · obtain rfl := (hLeaves a ha).2 b hab
      refine ⟨⟨a, ha⟩, rfl, ?_⟩
      rw [hOld root, hRoot, add_zero, hNew ⟨a, ha⟩]
    · obtain rfl := (hLeaves b hb).2 a hab.symm
      refine ⟨⟨b, hb⟩, Sym2.eq_swap, ?_⟩
      rw [hOld root, hRoot, zero_add, hNew ⟨b, hb⟩]
  have avoids {a b : V} (hab : G.Adj a b) (ha : a ∉ S) (hb : b ∉ S) (v : S) :
      label a + label b ≠ (assign v).val := by
    intro h
    apply (assign v).property
    refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, ?_⟩
    simpa only [edgeSum_mk, ← hOld ⟨a, ha⟩, ← hOld ⟨b, hb⟩] using h
  refine ⟨label, ?_, (hasDistinctEdgeSums_iff G label).mpr ?_⟩
  · intro colour
    by_cases hc : ∃ v, old v = colour
    · obtain ⟨v, hv⟩ := hc
      exact ⟨v, (hOld v).trans hv⟩
    · have hAvailable : colour ∉ used := by
        rintro ⟨e, he, rfl⟩
        exact hc (hCovered he)
      obtain ⟨v, hv⟩ := assign.surjective ⟨colour, hAvailable⟩
      exact ⟨v, (hNew v).trans (congrArg Subtype.val hv)⟩
  · intro a b c d hab hcd hEq
    by_cases hAB : a ∈ S ∨ b ∈ S
    · obtain ⟨u, hu, hcu⟩ := incident hab hAB
      by_cases hCD : c ∈ S ∨ d ∈ S
      · obtain ⟨v, hv, hcv⟩ := incident hcd hCD
        obtain rfl : u = v := assign.injective (Subtype.ext (hcu.symm.trans (hEq.trans hcv)))
        exact hu.trans hv.symm
      · push Not at hCD
        exact (avoids hcd hCD.1 hCD.2 u (hEq.symm.trans hcu)).elim
    · push Not at hAB
      by_cases hCD : c ∈ S ∨ d ∈ S
      · obtain ⟨v, _, hcv⟩ := incident hcd hCD
        exact (avoids hab hAB.1 hAB.2 v (hEq.trans hcv)).elim
      · push Not at hCD
        have hab' : (G.induce Sᶜ).Adj ⟨a, hAB.1⟩ ⟨b, hAB.2⟩ := hab
        have hcd' : (G.induce Sᶜ).Adj ⟨c, hCD.1⟩ ⟨d, hCD.2⟩ := hcd
        simp only [hOld ⟨a, hAB.1⟩, hOld ⟨b, hAB.2⟩, hOld ⟨c, hCD.1⟩,
          hOld ⟨d, hCD.2⟩] at hEq
        exact congrArg (Sym2.map Subtype.val)
          ((hasDistinctEdgeSums_iff _ _).mp hDistinct hab' hcd' hEq)

private theorem cast_edgeSum {m : ℕ} (label : V → ℤ) (e : Sym2 V) :
    edgeSum (fun v => (label v : ZMod m)) e = (↑(edgeSum label e : ℤ) : ZMod m) := by
  refine e.inductionOn ?_
  intro u v
  simp

/-- Reduction modulo a number greater than the span preserves all old colours. -/
theorem IsRootedIntegerLabelling.reduce {m : ℕ} {G : SimpleGraph V} {root : V}
    {label : V → ℤ} (hLabel : IsRootedIntegerLabelling G root label)
    (hSpan : ∀ u v, (label u - label v).natAbs < m) :
    let reduced := fun v => (label v : ZMod m)
    reduced root = 0 ∧ HasDistinctEdgeSums G reduced ∧
      Set.MapsTo (edgeSum reduced) G.edgeSet (Set.range reduced) := by
  obtain ⟨hRoot, _, _, hDistinct, hCovered⟩ := hLabel
  refine ⟨by simp [hRoot], ?_, ?_⟩
  · intro a ha b hb hEq
    simp only [cast_edgeSum] at hEq
    have hDvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp hEq
    obtain ⟨u, hu⟩ := hCovered ha
    obtain ⟨v, hv⟩ := hCovered hb
    have hBound : (edgeSum label b - edgeSum label a).natAbs < (m : ℤ).natAbs := by
      simpa [← hu, ← hv] using hSpan v u
    exact hDistinct ha hb (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hDvd hBound)).symm
  · intro e he
    obtain ⟨v, hv⟩ := hCovered he
    exact ⟨v, by simp [cast_edgeSum, hv]⟩

private theorem exists_span_bound [Finite V] (label : V → ℤ) :
    ∃ B : ℕ, ∀ u v, (label u - label v).natAbs < B := by
  classical
  let : Fintype (V × V) := Fintype.ofFinite _
  let gap (p : V × V) := (label p.1 - label p.2).natAbs
  exact ⟨Finset.univ.sup gap + 1, fun u v =>
    Nat.lt_succ_of_le (Finset.le_sup (f := gap) (Finset.mem_univ (u, v)))⟩

/-- A bounded-size rooted core has a uniform modulus threshold. -/
theorem uniform_modular_rooted (hRooted : RootedIntegerTheorem) (K : ℕ) :
    ∃ B : ℕ, ∀ n ≤ K, ∀ G : SimpleGraph (Fin n), G.IsTree → ∀ root m, B ≤ m →
      ∃ label : Fin n → ZMod m, label root = 0 ∧ HasDistinctEdgeSums G label ∧
        Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) := by
  classical
  let Family := Σ n : Fin (K + 1), {G : SimpleGraph (Fin n.val) // G.IsTree} × Fin n.val
  let : Fintype Family := Fintype.ofFinite _
  have hChoose (d : Family) : ∃ label, IsRootedIntegerLabelling d.2.1.val d.2.2 label :=
    hRooted d.1.val d.2.1.val d.2.1.property d.2.2
  choose label hLabel using hChoose
  choose B hB using fun d : Family => exists_span_bound (label d)
  refine ⟨Finset.univ.sup B, ?_⟩
  intro n hn G hG root m hm
  let d : Family := ⟨⟨n, Nat.lt_succ_of_le hn⟩, ⟨G, hG⟩, root⟩
  have hLe : B d ≤ m := (Finset.le_sup (Finset.mem_univ d)).trans hm
  exact ⟨fun v => (label d v : ZMod m), (hLabel d).reduce fun u v => (hB d u v).trans_le hLe⟩

/-- The main reduction in the introduction, with the two subordinate results as hypotheses. -/
theorem main_of_rainbow_and_rooted (hRainbow : RainbowTheorem) (hRooted : RootedIntegerTheorem) :
    MainTheorem := by
  classical
  obtain ⟨K, N, hRainbow⟩ := hRainbow
  obtain ⟨B, hB⟩ := uniform_modular_rooted hRooted (K + 2)
  refine ⟨max 2 (max (N + 1) (B + 1)), by omega, ?_⟩
  intro n hn G hG
  by_cases hQuotas : ∀ root, K + 3 + leafNeighbourCount G root ≤ n
  · exact harmonious_of_rainbow_delete_leaf (by omega) G hG hQuotas (hRainbow (n - 1) (by omega))
  · push Not at hQuotas
    obtain ⟨root, hQuota⟩ := hQuotas
    let S := leafNeighbours G root
    have hRoot : root ∉ S := fun h => h.ne rfl
    let oldGraph := G.induce Sᶜ
    have hOldTree : oldGraph.IsTree :=
      induce_compl_leaves_isTree hG S ⟨root, hRoot⟩ fun _ hv => hv.subsingleton_neighborSet
    have hOldSize : Nat.card (Sᶜ : Set (Fin n)) ≤ K + 2 := by
      change (Sᶜ : Set (Fin n)).ncard ≤ K + 2
      rw [Set.ncard_compl, Nat.card_fin]
      change n < K + 3 + S.ncard at hQuota
      omega
    let : Fintype (Sᶜ : Set (Fin n)) := Fintype.ofFinite _
    have hCardFin : Fintype.card (Sᶜ : Set (Fin n)) = Nat.card (Sᶜ : Set (Fin n)) :=
      Nat.card_eq_fintype_card.symm
    let f := oldGraph.overFinIso hCardFin
    let r : (Sᶜ : Set (Fin n)) := ⟨root, hRoot⟩
    obtain ⟨label, hZero, hDistinct, hColours⟩ :=
      hB _ hOldSize _ (f.isTree_iff.mp hOldTree) (f r) (n - 1) (by omega)
    apply restoreLeavesAtRoot (by omega) (by rw [Nat.card_fin]; omega) S r
      (fun _ hv => hv) hOldTree (label ∘ f) hZero (hDistinct.comp_iso f)
    intro e he
    rw [edgeSum_comp]
    obtain ⟨v, hv⟩ := hColours (f.map_mem_edgeSet_iff.mpr he)
    refine ⟨f.symm v, ?_⟩
    change label (f (f.symm v)) = _
    rw [f.apply_symm_apply]
    exact hv

end Lax902677Proofs
