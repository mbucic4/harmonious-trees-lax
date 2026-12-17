import Lax902677Proofs.RootedCertificates
import Lax902677Proofs.RootedOrientation
import Lax902677Proofs.RootedReduction

/-! ## Shallow Graph -/

section

/-!
The graph-level base case of the shallow-branch argument: the only nontrivial
branch is a star with centre `p`. Trivial branches at the root may be restored
using the checked integer leaf-extension lemma.
-/

namespace Lax902677Proofs

variable {V : Type*} [Finite V]

theorem rootedInteger_of_single_star_branch {G : SimpleGraph V} {g p : V} (hgp : G.Adj g p)
    (hRoot : ∀ v, G.Adj g v → v = p)
    (hLeaves : ∀ v, v ≠ g → v ≠ p → IsLeafAt G v p) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label := by
  classical
  let S := {v : V // v ≠ g ∧ v ≠ p}
  let : Fintype S := Fintype.ofFinite _
  let rank := Fintype.equivFin S
  let label (v : V) : ℤ :=
    if hg : v = g then 0 else if hp : v = p then 1 else -((rank ⟨v, hg, hp⟩).val : ℤ) - 1
  have hGLabel : label g = 0 := by simp [label]
  have hPLabel : label p = 1 := by simp [label, hgp.ne.symm]
  have hLeafLabel (v : S) : label v.val = -((rank v).val : ℤ) - 1 := by
    have hg : v.val ≠ g := v.property.1
    have hp : v.val ≠ p := v.property.2
    simp [label, hg, hp]
  have hLeafNegative (v : S) : label v.val < 0 := by rw [hLeafLabel]; omega
  have hIfZero {v : V} (h : label v = 0) : v = g := by
    by_contra hg
    by_cases hp : v = p
    · rw [hp, hPLabel] at h
      omega
    · have hNeg := hLeafNegative ⟨v, hg, hp⟩
      change label v < 0 at hNeg
      omega
  have hIfOne {v : V} (h : label v = 1) : v = p := by
    by_contra hp
    by_cases hg : v = g
    · rw [hg, hGLabel] at h
      omega
    · have hNeg := hLeafNegative ⟨v, hg, hp⟩
      change label v < 0 at hNeg
      omega
  have hLabelInj : Function.Injective label := by
    intro u v h
    by_cases hug : u = g
    · exact hug.trans (hIfZero (h.symm.trans (hug ▸ hGLabel))).symm
    by_cases hup : u = p
    · exact hup.trans (hIfOne (h.symm.trans (hup ▸ hPLabel))).symm
    have hvg : v ≠ g := fun hv => hug (hIfZero (h.trans (hv ▸ hGLabel)))
    have hvp : v ≠ p := fun hv => hup (hIfOne (h.trans (hv ▸ hPLabel)))
    rw [hLeafLabel ⟨u, hug, hup⟩, hLeafLabel ⟨v, hvg, hvp⟩] at h
    have hRank : (rank ⟨u, hug, hup⟩).val = (rank ⟨v, hvg, hvp⟩).val := by omega
    exact congrArg Subtype.val (rank.injective (Fin.ext hRank))
  have hLeafColour (v : S) : label v.val + label p = -((rank v).val : ℤ) := by
    rw [hLeafLabel, hPLabel]
    omega
  have classify {u v : V} (hAdj : G.Adj u v) :
      (s(u, v) = s(g, p) ∧ label u + label v = 1) ∨
        ∃ w : S, s(u, v) = s(w.val, p) ∧ label u + label v = -((rank w).val : ℤ) := by
    by_cases hug : u = g
    · subst u
      obtain rfl := hRoot v hAdj
      exact Or.inl ⟨rfl, by rw [hGLabel, hPLabel, zero_add]⟩
    · by_cases hup : u = p
      · subst u
        by_cases hvg : v = g
        · subst v
          exact Or.inl ⟨Sym2.eq_swap, by rw [hGLabel, hPLabel, add_zero]⟩
        · exact Or.inr ⟨⟨v, hvg, hAdj.ne.symm⟩, Sym2.eq_swap,
            (add_comm _ _).trans (hLeafColour ⟨v, hvg, hAdj.ne.symm⟩)⟩
      · obtain rfl := (hLeaves u hug hup).2 v hAdj
        exact Or.inr ⟨⟨u, hug, hup⟩, rfl, hLeafColour ⟨u, hug, hup⟩⟩
  refine ⟨label, hLabelInj, hGLabel, fun _ _ h => Or.inl (hLabelInj h),
    fun _ _ _ _ hu hv => hLabelInj (hu.trans hv.symm), ?_, ?_⟩
  · apply (hasDistinctEdgeSums_iff G label).mpr
    intro u v a b huv hab hEq
    rcases classify huv with ⟨huv', hOne⟩ | ⟨i, huv', hi⟩
    · rcases classify hab with ⟨hab', _⟩ | ⟨j, _, hj⟩
      · exact huv'.trans hab'.symm
      · rw [hOne, hj] at hEq
        omega
    · rcases classify hab with ⟨_, hOne⟩ | ⟨j, hab', hj⟩
      · rw [hOne, hi] at hEq
        omega
      · rw [hi, hj] at hEq
        have he : i = j := rank.injective (Fin.ext (by omega))
        subst j
        exact huv'.trans hab'.symm
  · intro e he
    revert he
    refine e.inductionOn ?_
    intro u v he
    rcases classify he with ⟨_, hOne⟩ | ⟨i, _, hi⟩
    · exact ⟨p, by rw [hPLabel, edgeSum_mk, hOne]⟩
    · by_cases hZero : (rank i).val = 0
      · exact ⟨g, by rw [hGLabel, edgeSum_mk, hi, hZero]; simp⟩
      · let j : Fin (Fintype.card S) := ⟨(rank i).val - 1, (Nat.sub_le _ _).trans_lt (rank i).isLt⟩
        refine ⟨(rank.symm j).val, ?_⟩
        rw [hLeafLabel (rank.symm j), edgeSum_mk, hi, Equiv.apply_symm_apply]
        change -(((rank i).val - 1 : ℕ) : ℤ) - 1 = -((rank i).val : ℤ)
        omega

theorem rootedInteger_of_two_adjacent_centres {G : SimpleGraph V} {g p : V} (hgp : G.Adj g p)
    (hLeaves : ∀ v, v ≠ g → v ≠ p → IsLeafAt G v g ∨ IsLeafAt G v p) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  let S : Set V := {v | IsLeafAt G v g ∧ v ≠ p}
  have hgOld : g ∉ S := fun h => h.1.ne rfl
  have hpOld : p ∉ S := fun h => h.2 rfl
  let gOld : (Sᶜ : Set V) := ⟨g, hgOld⟩
  let pOld : (Sᶜ : Set V) := ⟨p, hpOld⟩
  let H := G.induce Sᶜ
  have hgAdj : H.Adj gOld pOld := hgp
  have hgUnique (v : (Sᶜ : Set V)) (hv : H.Adj gOld v) : v = pOld := by
    have hv' : G.Adj g v.val := hv
    apply Subtype.ext
    by_contra hne
    rcases hLeaves v.val hv'.ne.symm hne with h | h
    · exact v.property ⟨h, hne⟩
    · exact hgp.ne (h.2 _ hv'.symm)
  have hOtherLeaves (v : (Sᶜ : Set V)) (hg : v ≠ gOld) (hp : v ≠ pOld) :
      IsLeafAt H v pOld := by
    have hvG : v.val ≠ g := fun h => hg (Subtype.ext h)
    have hvP : v.val ≠ p := fun h => hp (Subtype.ext h)
    rcases hLeaves v.val hvG hvP with h | h
    · exact (v.property ⟨h, hvP⟩).elim
    · exact ⟨h.1, fun u hu => Subtype.ext (h.2 _ hu)⟩
  obtain ⟨old, _, hOld⟩ := rootedInteger_of_single_star_branch hgAdj hgUnique hOtherLeaves
  obtain ⟨label, hLabel, _⟩ := restoreIntegerLeavesAtRoot S gOld (fun _ hv => hv.1) old hOld
  exact ⟨label, hLabel⟩

/-- A leaf at the zero-labelled root can carry a second zero if colour zero is absent. -/
theorem rootedInteger_adjoin_second_zero {G : SimpleGraph V} {g p : V} (hLeaf : IsLeafAt G g p)
    (old : {v : V // v ≠ g} → ℤ) (hOldInj : Function.Injective old)
    (hOld : IsRootedIntegerLabelling (G.induce {v | v ≠ g}) ⟨p, hLeaf.ne.symm⟩ old)
    (hNZ : ∀ e ∈ (G.induce {v | v ≠ g}).edgeSet, edgeSum old e ≠ 0) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  classical
  let label (v : V) : ℤ := if hv : v ≠ g then old ⟨v, hv⟩ else 0
  have hRoot : label g = 0 := by simp [label]
  have agree (v : V) (hv : v ≠ g) : label v = old ⟨v, hv⟩ := by simp [label, hv]
  have hParent : label p = 0 := (agree p hLeaf.ne.symm).trans hOld.1
  have newEdge {u v : V} (he : G.Adj u v) (h : u = g ∨ v = g) :
      s(u, v) = s(g, p) ∧ label u + label v = 0 := by
    rcases h with rfl | rfl
    · obtain rfl := hLeaf.2 _ he
      exact ⟨rfl, by rw [hRoot, hParent, add_zero]⟩
    · obtain rfl := hLeaf.2 _ he.symm
      exact ⟨Sym2.eq_swap, by rw [hRoot, hParent, add_zero]⟩
  have oldNonzero {u v : V} (he : G.Adj u v) (hu : u ≠ g) (hv : v ≠ g) :
      label u + label v ≠ 0 := by
    rw [agree u hu, agree v hv]
    exact hNZ s(⟨u, hu⟩, ⟨v, hv⟩) he
  refine ⟨label, hRoot, ?_, ?_, ?_, ?_⟩
  · intro u v hEq
    by_cases hu : u = g
    · exact Or.inr (hu ▸ hRoot)
    · by_cases hv : v = g
      · exact Or.inr (hEq.trans (hv ▸ hRoot))
      · exact Or.inl (congrArg Subtype.val (hOldInj (by simpa only [agree u hu, agree v hv] using hEq)))
  · intro u v hu hv hU hV
    exact congrArg Subtype.val (hOldInj (by simpa only [agree u hu, agree v hv] using hU.trans hV.symm))
  · apply (hasDistinctEdgeSums_iff G label).mpr
    intro a b c d hab hcd hEq
    by_cases hAB : a = g ∨ b = g
    · obtain ⟨hABedge, hZero⟩ := newEdge hab hAB
      by_cases hCD : c = g ∨ d = g
      · exact hABedge.trans (newEdge hcd hCD).1.symm
      · push Not at hCD
        exact (oldNonzero hcd hCD.1 hCD.2 (hEq.symm.trans hZero)).elim
    · push Not at hAB
      by_cases hCD : c = g ∨ d = g
      · exact (oldNonzero hab hAB.1 hAB.2 (hEq.trans (newEdge hcd hCD).2)).elim
      · push Not at hCD
        have hab' : (G.induce {v | v ≠ g}).Adj ⟨a, hAB.1⟩ ⟨b, hAB.2⟩ := hab
        have hcd' : (G.induce {v | v ≠ g}).Adj ⟨c, hCD.1⟩ ⟨d, hCD.2⟩ := hcd
        rw [agree a hAB.1, agree b hAB.2, agree c hCD.1, agree d hCD.2] at hEq
        exact congrArg (Sym2.map Subtype.val)
          ((hasDistinctEdgeSums_iff _ _).mp hOld.2.2.2.1 hab' hcd' hEq)
  · intro e
    refine e.inductionOn ?_
    intro u v hAdj
    by_cases h : u = g ∨ v = g
    · exact ⟨g, hRoot.trans (newEdge hAdj h).2.symm⟩
    · push Not at h
      have he : s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ (G.induce {x | x ≠ g}).edgeSet := hAdj
      have hCover := hOld.2.2.2.2
      obtain ⟨⟨w, hwNot⟩, hw⟩ := hCover he
      exact ⟨w, by simpa only [agree w hwNot, agree u h.1, agree v h.2, edgeSum_mk] using hw⟩

/-- Repeat zero at the root when its only branch has at least three nontrivial subbranches. -/
theorem rootedInteger_of_one_branch_before_many {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (hMany : 3 ≤ ({v : {u : V // u ≠ g} | (G.induce {u | u ≠ g}).Adj v ⟨p, hLeaf.ne.symm⟩ ∧
      ¬ IsLeafAt (G.induce {u | u ≠ g}) v ⟨p, hLeaf.ne.symm⟩} : Set {u : V // u ≠ g}).ncard) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  have hOldTree : (G.induce {u | u ≠ g}).IsTree := by
    apply induce_compl_leaves_isTree hG ({g} : Set V)
    · exact ⟨p, hLeaf.ne.symm⟩
    · intro v hv
      have hv' : v = g := hv
      subst v
      exact hLeaf.subsingleton_neighborSet
  obtain ⟨old, hOldInj, hOld, hNZ⟩ := rootedInteger_of_many_nonleaf_neighbours hOldTree _ hMany
  exact rootedInteger_adjoin_second_zero hLeaf old hOldInj hOld hNZ

end Lax902677Proofs

end

/-! ## Single Branch Reduction -/

section

/-!
In a rooted core with exactly one branch, split on the number of nontrivial
branches at its first vertex. The zero and at-least-three cases are fully
discharged on Mathlib graphs here.
-/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V}

def belowLeaf (G : SimpleGraph V) (g : V) : SimpleGraph {v : V // v ≠ g} :=
  G.induce {v | v ≠ g}

def belowLeafRoot {g p : V} (hLeaf : IsLeafAt G g p) : {v : V // v ≠ g} :=
  ⟨p, hLeaf.ne.symm⟩

theorem belowLeaf_isTree (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p) :
    (belowLeaf G g).IsTree := by
  apply induce_compl_leaves_isTree hG ({g} : Set V)
  · exact ⟨p, hLeaf.ne.symm⟩
  · intro v hv
    have hv' : v = g := hv
    subst v
    exact hLeaf.subsingleton_neighborSet

theorem exists_leafAt_of_one_neighbour [Finite V] (g : V) (hOne : (G.neighborSet g).ncard = 1) :
    ∃ p, IsLeafAt G g p := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hOne
  have hAdj : p ∈ G.neighborSet g := by rw [hp]; simp
  refine ⟨p, hAdj, ?_⟩
  intro v hAdj
  have hMem : v ∈ G.neighborSet g := hAdj
  rwa [hp] at hMem

theorem rootedInteger_of_zero_nontrivial_below_leaf [Finite V] (hG : G.IsTree) {g p : V}
    (hLeaf : IsLeafAt G g p)
    (hZero : (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)).ncard = 0) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  have hNone := (Set.ncard_eq_zero (s := nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf))).mp hZero
  have hBelow := belowLeaf_isTree hG hLeaf
  have hBelowLeaves := all_leafAt_of_no_nontrivial_branch hBelow.connected (belowLeafRoot hLeaf) hNone
  obtain ⟨label, _, hLabel⟩ := rootedInteger_of_single_star_branch hLeaf.1 hLeaf.2 (by
    intro v hvG hvP
    have hv : (⟨v, hvG⟩ : {v : V // v ≠ g}) ≠ belowLeafRoot hLeaf :=
      fun he => hvP (congrArg Subtype.val he)
    have h := hBelowLeaves ⟨v, hvG⟩ hv
    refine ⟨h.1, ?_⟩
    intro w hw
    have hwG : w ≠ g := by
      intro he
      subst w
      exact hvP (hLeaf.2 _ hw.symm)
    exact congrArg Subtype.val (h.2 ⟨w, hwG⟩ hw))
  exact ⟨label, hLabel⟩

/-- A first vertex below the root with the specified number of nontrivial subbranches. -/
def RootedBelowLeafCompletion (count : ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ g p (h : IsLeafAt G g p),
    (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot h)).ncard = count →
      ∃ label : V → ℤ, IsRootedIntegerLabelling G g label

theorem single_branch_core_of_two_remaining_degrees (hOne : RootedBelowLeafCompletion 1)
    (hTwo : RootedBelowLeafCompletion 2) : RootedCoreCompletion 1 := by
  intro V _ G hG g _ hCount
  obtain ⟨p, hLeaf⟩ := exists_leafAt_of_one_neighbour g hCount
  let k := (nontrivialBranchRoots (belowLeaf G g) (belowLeafRoot hLeaf)).ncard
  by_cases hMany : 3 ≤ k
  · exact rootedInteger_of_one_branch_before_many hG hLeaf hMany
  · by_cases hZero : k = 0
    · exact rootedInteger_of_zero_nontrivial_below_leaf hG hLeaf hZero
    · by_cases h : k = 1
      · exact hOne V G hG g p hLeaf h
      · exact hTwo V G hG g p hLeaf (by omega)

end Lax902677Proofs

end

/-! ## Rooted Row Assignment -/

section

/-! Build an actual vertex labelling from a table of rows in a rooted construction. -/

namespace Lax902677Proofs

variable {V : Type*} {G : SimpleGraph V}

theorem lookup_row_of_mem [BEq V] [LawfulBEq V] {A : Type*} (rows : List (V × A))
    (hKeys : (rows.map Prod.fst).Nodup) {v : V} {a : A} (hRow : (v, a) ∈ rows) :
    rows.lookup v = some a := by
  induction rows with
  | nil => simp at hRow
  | cons r rs ih =>
    obtain ⟨x, b⟩ := r
    obtain ⟨hAbsent, hTail⟩ := List.nodup_cons.mp hKeys
    rcases List.mem_cons.mp hRow with h | h
    · cases h
      exact List.lookup_cons_self
    · have he : v ≠ x := by
        intro he
        subst x
        exact hAbsent (List.mem_map.mpr ⟨(v, a), h, rfl⟩)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, ih hTail h]

/-- The value from the unique row for the requested vertex. -/
def rowLabel [BEq V] (rows : List (V × ℤ)) (v : V) : ℤ := (rows.lookup v).getD 0

theorem rowLabel_of_mem [BEq V] [LawfulBEq V] {rows : List (V × ℤ)}
    (hKeys : (rows.map Prod.fst).Nodup) {v : V} {a : ℤ} (hRow : (v, a) ∈ rows) :
    rowLabel rows v = a := by
  rw [rowLabel, lookup_row_of_mem rows hKeys hRow]
  rfl

theorem map_rowLabel [BEq V] [LawfulBEq V] {rows : List (V × ℤ)}
    (hKeys : (rows.map Prod.fst).Nodup) : (rows.map Prod.fst).map (rowLabel rows) = rows.map Prod.snd := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r hr
  exact rowLabel_of_mem hKeys (show (r.1, r.2) ∈ rows by simpa using hr)

/-- To certify an integer labelling with a leaf root, enumerate incoming colours below its
neighbour and include the colour of the edge at the root. -/
theorem rootedInteger_of_belowLeaf_parent_certificate [Finite V] (hG : G.IsTree)
    {g p : V} (hLeaf : IsLeafAt G g p) (label : V → ℤ) (hRoot : label g = 0)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (vertices : List V) (hVertices : ∀ v, v ∈ vertices)
    (order : List {v : {x : V // x ≠ g} // v ≠ belowLeafRoot hLeaf})
    (hOrder : ∀ v, v ∈ order) (missing : ℤ) (hNodup : (vertices.map label).Nodup)
    (hPerm : (missing :: label p :: order.map (fun v => label v.val.val + label (O.parent v).val)).Perm
      (vertices.map label)) : IsRootedIntegerLabelling G g label := by
  let embed := (SimpleGraph.Embedding.induce (G := G) {v | v ≠ g}).toHom.mapEdgeSet
  let first : G.edgeSet := ⟨s(g, p), hLeaf.1⟩
  let edges := first :: order.map (fun v => embed (O.edgeFromChild v))
  have hEdges (e : G.edgeSet) : e ∈ edges := by
    have hGo {a c : V} (he : G.Adj a c) : (⟨s(a, c), he⟩ : G.edgeSet) ∈ edges := by
      by_cases ha : a = g
      · subst a
        obtain rfl := hLeaf.2 _ he
        exact List.mem_cons_self
      by_cases hc : c = g
      · subst c
        obtain rfl := hLeaf.2 _ he.symm
        exact List.mem_cons.mpr (Or.inl (Subtype.ext Sym2.eq_swap))
      let oldEdge : (belowLeaf G g).edgeSet := ⟨s(⟨a, ha⟩, ⟨c, hc⟩), he⟩
      obtain ⟨v, hv, _⟩ := O.edge_is_parent_edge (belowLeaf_isTree hG hLeaf) oldEdge
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hOrder v, by rw [hv]; rfl⟩)
    rcases e with ⟨e, he⟩
    revert he
    exact e.inductionOn (fun a c he => hGo he)
  have hColours : edges.map (fun e => edgeSum label e.val) =
      label p :: order.map (fun v => label v.val.val + label (O.parent v).val) := by
    have hFirst : edgeSum label first.val = label p := by
      change label g + label p = _
      rw [hRoot, zero_add]
    simp only [edges, List.map_cons, hFirst, List.map_map]
    rfl
  exact (rootedInteger_of_colour_permutation g label hRoot vertices edges missing hVertices hEdges
    hNodup (by simpa only [hColours] using hPerm)).2.1

end Lax902677Proofs

end
