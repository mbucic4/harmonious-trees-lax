import Lax902677Proofs.NeighborCount
import Lax902677Proofs.Core.MissingVertex
import Lax902677Proofs.Core.PaletteBudgets
import Lax902677Proofs.Main
import Lax902677Proofs.TreeCounts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! ## Forest Marking -/

section

/-! Closing the marked set of a rooted forest under parents with two marked children. -/

namespace Lax902677Proofs.Compact

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def markedChildren (parent : V → Option V) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => parent w = some v)

private def internalChildren (parent : V → Option V) (S : Finset V) : Finset V :=
  S.filter (fun w => ∃ v ∈ S, parent w = some v)

omit [Fintype V] in
private theorem internalChildren_grows (parent : V → Option V) (S : Finset V) {v : V} (hv : v ∉ S) :
    (internalChildren parent S).card + (markedChildren parent S v).card ≤
      (internalChildren parent (insert v S)).card := by
  have hDisjoint : Disjoint (internalChildren parent S) (markedChildren parent S v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hwv
    obtain ⟨_, u, hu, hpu⟩ := mem_filter.mp hw
    have hpv := (mem_filter.mp hwv).2
    have he : u = v := Option.some.inj (hpu.symm.trans hpv)
    exact hv (he ▸ hu)
  rw [← card_union_of_disjoint hDisjoint]
  apply card_le_card
  intro w hw
  rcases mem_union.mp hw with hOld | hChild
  · obtain ⟨hwS, u, hu, hpu⟩ := mem_filter.mp hOld
    exact mem_filter.mpr ⟨mem_insert_of_mem hwS, u, mem_insert_of_mem hu, hpu⟩
  · obtain ⟨hwS, hpv⟩ := mem_filter.mp hChild
    exact mem_filter.mpr ⟨mem_insert_of_mem hwS, v, mem_insert_self _ _, hpv⟩

/-- Every outside vertex with a marked child can be assigned a different
such child. This estimate does not depend on the shape of the forest. -/
theorem card_outside_parents_le_marks (parent : V → Option V) (S : Finset V) :
    ((univ \ S).filter fun v => (markedChildren parent S v).Nonempty).card ≤ S.card := by
  classical
  let owners := (univ \ S).filter fun v => (markedChildren parent S v).Nonempty
  have hChild (v : V) (hv : v ∈ owners) : ∃ w ∈ S, parent w = some v := by
    obtain ⟨w, hw⟩ := (mem_filter.mp hv).2
    exact ⟨w, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
  let chooseChild (v : owners) : S :=
    ⟨(hChild v.val v.property).choose, (hChild v.val v.property).choose_spec.1⟩
  have hInj : Function.Injective chooseChild := by
    intro u v he
    have h₁ : parent (chooseChild u).val = some u.val := (hChild u.val u.property).choose_spec.2
    have h₂ : parent (chooseChild v).val = some v.val := (hChild v.val v.property).choose_spec.2
    rw [he, h₂] at h₁
    exact Subtype.ext (Option.some.inj h₁).symm
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective chooseChild hInj

/-- Adding a parent of two earlier marked children increases the count of
internal children by at least two. Thus the closure costs at most one
additional mark per initial mark. -/
theorem exists_closed_marks (parent : V → Option V) (H : Finset V) :
    ∃ S : Finset V, H ⊆ S ∧ S.card ≤ 2 * H.card ∧
      (∀ v ∉ S, (markedChildren parent S v).card ≤ 1) ∧
      ((univ \ S).filter fun v => (markedChildren parent S v).Nonempty).card ≤ S.card := by
  classical
  let admissible := (univ : Finset (Finset V)).filter fun S =>
    H ⊆ S ∧ 2 * (S.card - H.card) ≤ (internalChildren parent S).card
  have hH : H ∈ admissible := mem_filter.mpr ⟨mem_univ _, le_rfl, by simp⟩
  obtain ⟨S, hS, hMax⟩ := Finset.exists_mem_eq_sup admissible ⟨H, hH⟩ Finset.card
  obtain ⟨_, hSub, hBudget⟩ := mem_filter.mp hS
  have hInt : (internalChildren parent S).card ≤ S.card := card_le_card (filter_subset _ _)
  refine ⟨S, hSub, by omega, ?_, card_outside_parents_le_marks parent S⟩
  intro v hv
  by_contra ht
  have hV : 2 ≤ (markedChildren parent S v).card := by omega
  have hNew : insert v S ∈ admissible := by
    refine mem_filter.mpr ⟨mem_univ _, fun x hx => mem_insert_of_mem (hSub hx), ?_⟩
    have hGrow := internalChildren_grows parent S hv
    have hSH : H.card ≤ S.card := card_le_card hSub
    rw [card_insert_of_notMem hv]
    omega
  have hLe : (insert v S).card ≤ S.card := hMax ▸ Finset.le_sup (f := Finset.card) hNew
  rw [card_insert_of_notMem hv] at hLe
  omega

omit [DecidableEq V] in
private theorem exists_small_depth_class (depth : V → ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ r : Fin M, (univ.filter (fun v => depth v % M = r.val)).card ≤ Fintype.card V / M := by
  let : NeZero M := ⟨hM.ne'⟩
  let bucket (v : V) : Fin M := ⟨depth v % M, Nat.mod_lt _ hM⟩
  let size (r : Fin M) := ((univ : Finset V).filter (fun v => bucket v = r)).card
  obtain ⟨r, _, hMin⟩ := Finset.exists_min_image (univ : Finset (Fin M)) size univ_nonempty
  have hTotal : Fintype.card V = ∑ t, size t := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hMain : size r * M ≤ Fintype.card V := by
    rw [hTotal, show size r * M = ∑ _t : Fin M, size r by simp [mul_comm]]
    exact sum_le_sum (fun t ht => hMin t ht)
  refine ⟨r, ?_⟩
  have hEq : (univ.filter (fun v => depth v % M = r.val)) =
      univ.filter (fun v => bucket v = r) := by
    ext v
    simp [bucket, Fin.ext_iff]
  rw [hEq]
  exact (Nat.le_div_iff_mul_le hM).mpr hMain

private theorem depth_class_hits {M : ℕ} (r : Fin M) (d : ℕ) :
    ∃ j : Fin M, (d + j.val) % M = r.val := by
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  have hd : d % M < M := Nat.mod_lt _ hM
  by_cases h : d % M ≤ r.val
  · let k := r.val - d % M
    have hk : k < M := lt_of_le_of_lt (Nat.sub_le _ _) r.isLt
    have hSum : d % M + k = r.val := by dsimp [k]; omega
    refine ⟨⟨k, hk⟩, ?_⟩
    change (d + k) % M = r.val
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk, hSum, Nat.mod_eq_of_lt r.isLt]
  · let k := M + r.val - d % M
    have hk : k < M := by dsimp [k]; omega
    have hSum : d % M + k = M + r.val := by dsimp [k]; omega
    refine ⟨⟨k, hk⟩, ?_⟩
    change (d + k) % M = r.val
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk, hSum, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt r.isLt]

/-- Choosing the smallest depth class also hits every run of consecutive
depths of length M, at the required cost. -/
theorem exists_closed_marks_with_depth_cut (parent : V → Option V) (depth : V → ℕ)
    (H : Finset V) {M : ℕ} (hM : 0 < M) :
    ∃ S : Finset V, H ⊆ S ∧ S.card ≤ 2 * (H.card + Fintype.card V / M) ∧
      (∀ v ∉ S, (markedChildren parent S v).card ≤ 1) ∧
      ((univ \ S).filter fun v => (markedChildren parent S v).Nonempty).card ≤ S.card ∧
      ∀ (d : ℕ) (path : Fin M → V), (∀ j, depth (path j) = d + j.val) → ∃ j, path j ∈ S := by
  obtain ⟨r, hSmall⟩ := exists_small_depth_class depth hM
  let C := univ.filter (fun v => depth v % M = r.val)
  obtain ⟨S, hSub, hCard, hClosed, hParents⟩ := exists_closed_marks parent (H ∪ C)
  have hUnion : (H ∪ C).card ≤ H.card + Fintype.card V / M := (card_union_le _ _).trans (by
    change C.card ≤ _ at hSmall
    omega)
  refine ⟨S, Finset.subset_union_left.trans hSub, hCard.trans (Nat.mul_le_mul_left _ hUnion), hClosed, hParents, ?_⟩
  intro d path hDepth
  obtain ⟨j, hj⟩ := depth_class_hits r d
  refine ⟨j, hSub (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩))⟩
  rw [hDepth j]
  exact hj

end Lax902677Proofs.Compact

end

/-! ## Palette Groups -/

section

/-! Selecting the independent four-parent groups of the compact palette. -/

namespace Lax902677Proofs.Compact

open Finset
open scoped BigOperators

theorem palette_group_count (p D : ℕ) (hD : 0 < D) (hp : 64 * D ≤ p) :
    8 * (4 * D * (p / (32 * D))) ≤ p ∧ p ≤ 16 * (4 * D * (p / (32 * D))) := by
  let b := 32 * D
  let M := p / b
  have hb : 0 < b := by dsimp [b]; positivity
  have hP : 2 * b ≤ p := by dsimp [b]; linarith
  have hDiv : b * M + p % b = p := Nat.div_add_mod p b
  have hRem : p % b < b := Nat.mod_lt p hb
  have hM : 1 ≤ M := by
    exact (Nat.le_div_iff_mul_le hb).mpr (by simp only [one_mul]; omega)
  have hMul : b ≤ b * M := by simpa only [mul_one] using Nat.mul_le_mul_left b hM
  have h₁ : 8 * (4 * D * (p / (32 * D))) = b * M := by dsimp [b, M]; ring
  have h₂ : 16 * (4 * D * (p / (32 * D))) = b * M + b * M := by dsimp [b, M]; ring
  rw [h₁, h₂]
  omega

/-- In the marked forest, the first p parents (with the distinguished
vertex omitted) supply all required low-degree independent groups. -/
theorem exists_palette_type_groups {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (candidates : Finset V) {p D : ℕ}
    (hD : 0 < D) (hp : 64 * D ≤ p) (hCard : Fintype.card V ≤ 2 * p) (hCandidates : p ≤ candidates.card + 1) :
    ∃ group : (Fin D × Fin (p / (32 * D)) × Fin 4) ↪ V,
      (∀ j, group j ∈ candidates ∧ G.degree (group j) ≤ 8) ∧
      ∀ i j, ¬ G.Adj (group i) (group j) := by
  classical
  have hP : 4 ≤ p := by omega
  have hNE : candidates.Nonempty := card_pos.mp (by omega)
  let : Nonempty V := ⟨hNE.choose⟩
  have hEdgeCount : G.edgeFinset.card ≤ Fintype.card V := by
    have hForest := forest_edge_bound hG
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← Nat.card_eq_fintype_card]
    omega
  have hDegree : ∑ x, G.degree x ≤ 4 * p := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  let good := candidates.filter fun x => G.degree x ≤ 8
  let bad := candidates.filter fun x => 8 < G.degree x
  have hCount : good.card + bad.card = candidates.card := by
    simpa only [good, bad, not_le] using card_filter_add_card_filter_not (s := candidates) (fun x => G.degree x ≤ 8)
  have hBad : 9 * bad.card ≤ 4 * p := by
    calc
      _ = ∑ _x ∈ bad, 9 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ bad, G.degree x := sum_le_sum fun x hx => (mem_filter.mp hx).2
      _ ≤ ∑ x, G.degree x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hDegree
  let colouring := hG.coloringTwo
  let L := good.filter (fun x => colouring x = 0)
  let R := good.filter (fun x => colouring x ≠ 0)
  have hSplit : L.card + R.card = good.card :=
    card_filter_add_card_filter_not (s := good) (fun x => colouring x = 0)
  have hValue {x : V} (hx : x ∈ R) : colouring x = 1 := by
    have hne := (mem_filter.mp hx).2
    have hNot : (colouring x).val ≠ 0 := fun he => hne (Fin.ext he)
    have hTwo := (colouring x).isLt
    apply Fin.ext
    change (colouring x).val = 1
    omega
  let large := if L.card ≤ R.card then R else L
  have hLarge : 4 * D * (p / (32 * D)) ≤ large.card := by
    have h := (palette_group_count p D hD hp).1
    unfold large
    split_ifs <;> omega
  have hLargeGood : large ⊆ good := by
    unfold large
    split_ifs <;> exact filter_subset _ _
  have hIndependent (x y : V) (hx : x ∈ large) (hy : y ∈ large) : ¬ G.Adj x y := by
    intro hxy
    have hne := colouring.valid hxy
    by_cases h : L.card ≤ R.card
    · exact hne ((hValue (by simpa only [large, if_pos h] using hx)).trans
        (hValue (by simpa only [large, if_pos h] using hy)).symm)
    · have hx' : x ∈ L := by simpa only [large, if_neg h] using hx
      have hy' : y ∈ L := by simpa only [large, if_neg h] using hy
      exact hne ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
  obtain ⟨chosen, hSub, hChosen⟩ := exists_subset_card_eq hLarge
  have hIndices : Fintype.card (Fin D × Fin (p / (32 * D)) × Fin 4) = Fintype.card chosen := by
    rw [Fintype.card_coe, hChosen]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  let e := Fintype.equivOfCardEq hIndices
  let group := e.toEmbedding.trans (Function.Embedding.subtype fun x => x ∈ chosen)
  have hMember (i : Fin D × Fin (p / (32 * D)) × Fin 4) : group i ∈ large := hSub (e i).property
  exact ⟨group, fun i => mem_filter.mp (hLargeGood (hMember i)), fun i j => hIndependent _ _ (hMember i) (hMember j)⟩

end Lax902677Proofs.Compact

end

/-! ## Marked Palette -/

section

/-! The closed marked forest provides all four-parent groups at once. -/

namespace Lax902677Proofs.Compact

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_marked_palette_groups (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (parent : V → Option V) (H : Finset V) {p D : ℕ}
    (hD : 0 < D) (hp : 64 * D ≤ p) (hLow : p ≤ H.card + 1) (hHigh : H.card ≤ p) :
    ∃ S : Finset V, ∃ group : (Fin D × Fin (p / (32 * D)) × Fin 4) ↪ S,
      H ⊆ S ∧ S.card ≤ 2 * p ∧
      (∀ v ∉ S, (markedChildren parent S v).card ≤ 1) ∧
      (∀ j, (group j).val ∈ H ∧ (T.induce (S : Set V)).degree (group j) ≤ 8) ∧
      ∀ i j, ¬ T.Adj (group i).val (group j).val := by
  classical
  obtain ⟨S, hMark, hCard, hClosed, _⟩ := exists_closed_marks parent H
  let C := (univ : Finset S).filter (fun s => s.val ∈ H)
  have hC : (C.image Subtype.val : Finset V) = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hs).2
    · intro hx
      exact mem_image.mpr ⟨⟨x, hMark hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have hCC : C.card = H.card := ((card_image_of_injective C Subtype.val_injective).symm).trans
    (congrArg Finset.card hC)
  have hS : Fintype.card S ≤ 2 * p := by
    rw [Fintype.card_coe]
    exact hCard.trans (Nat.mul_le_mul_left _ hHigh)
  obtain ⟨group, hGroup, hIndep⟩ :=
    exists_palette_type_groups (hT.induce (S : Set V)) C hD hp hS (by rwa [hCC])
  refine ⟨S, group, hMark, by simpa only [Fintype.card_coe] using hS, hClosed, ?_, hIndep⟩
  intro j
  exact ⟨(mem_filter.mp (hGroup j).1).2, (hGroup j).2⟩

theorem skeleton_eq_nonleaves {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.Connected) (hn : 2 ≤ n) : skeletonVertices T = (ActiveMass.nonleaves T : Set (Fin n)) := by
  ext x
  change ¬ (T.neighborSet x).Subsingleton ↔ x ∈ ActiveMass.nonleaves T
  rw [ActiveMass.mem_nonleaves_iff_degree_ge_two T hT hn, ← Set.ncard_le_one_iff_subsingleton,
    neighbor_count T]
  omega

theorem exists_first_palette_parents {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    (hT : T.Connected) (hn : 3 ≤ n) {w : ℝ} (hw : 1 ≤ w)
    (hSparse : ((ActiveMass.nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j : ℕ} (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j) :
    ∃ parent : Fin (j + 1) ↪ skeletonVertices T, ∀ i,
      w ^ 64 ≤ (leafNeighbourCount T (parent i).val : ℝ) ∧
      (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * leafNeighbourCount T (parent i).val := by
  classical
  obtain ⟨hP, hActive⟩ := prefix_paletteActive T hT hn hw hSparse hFlat
  have hCut : j + 1 ≤ n := hP.trans (by simpa using card_le_univ (ActiveMass.nonleaves T))
  let index : Fin (j + 1) ↪ Fin n := Fin.castLEEmb hCut
  let v (i : Fin (j + 1)) := SortedQuotas.orderedVertex T (index i)
  have hv (i : Fin (j + 1)) : SortedQuotas.raw T i.val = leafNeighbourCount T (v i) :=
    SortedQuotas.raw_eq_vertex T (index i)
  have hLarge (i : Fin (j + 1)) : w ^ 64 ≤ (leafNeighbourCount T (v i) : ℝ) := by
    rw [← hv i]
    exact (mem_filter.mp (hActive (mem_range.mpr i.isLt))).2
  have hSkel (i : Fin (j + 1)) : v i ∈ skeletonVertices T := by
    have hPositive : 0 < (leafNeighbourCount T (v i) : ℝ) :=
      (pow_pos (zero_lt_one.trans_le hw) 64).trans_le (hLarge i)
    have hParent : v i ∈ ActiveMass.parents T := mem_filter.mpr ⟨mem_univ _, by exact_mod_cast hPositive⟩
    rw [skeleton_eq_nonleaves T hT (by omega)]
    exact ActiveMass.parents_subset_nonleaves T hT hn hParent
  let parent : Fin (j + 1) ↪ skeletonVertices T := ⟨fun i => ⟨v i, hSkel i⟩,
    fun _ _ h => index.injective ((SortedQuotas.orderedVertex_bijective T).1 (congrArg Subtype.val h))⟩
  refine ⟨parent, fun i => ⟨hLarge i, hFlat.trans ?_⟩⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (SortedQuotas.raw T j : ℝ) ≤ (leafNeighbourCount T (v i) : ℝ)
  rw [← hv i]
  exact_mod_cast SortedQuotas.raw_antitone T (Nat.le_of_lt_succ i.isLt)

end Lax902677Proofs.Compact

end
