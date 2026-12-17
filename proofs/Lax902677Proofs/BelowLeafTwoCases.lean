import Lax902677Proofs.BranchSchedule
import Lax902677Proofs.RemainingGraphCertificates
import Lax902677Proofs.RootedCertificates
import Lax902677Proofs.RootedReduction
import Lax902677Proofs.RootedRowAssignment
import Lax902677Proofs.ShallowBranches
import Lax902677Proofs.SpinePartition
import Lax902677Proofs.TwoBranchCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! ## Shallow One Adapter -/

section

/-!
The alternating-extreme construction on an actual rooted tree with one
nontrivial child at the vertex below the root.
-/

namespace Lax902677Proofs

open RootedOrientation ShallowBranches RootedChains

private theorem ofFn_getD_eq {A : Type*} {n : ℕ} (rows : List A) (hLength : rows.length = n)
    (fallback : A) : (List.ofFn fun i : Fin n => rows[i.val]?.getD fallback) = rows := by
  apply List.ext_getElem
  · simp [hLength]
  · intro i _ hi
    rw [List.getElem_ofFn, List.getElem?_eq_getElem hi]
    rfl

/-- Assemble the verified extreme labelling on a branch and extra children of `p`. -/
theorem rootedInteger_of_shallow_one_chart {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (b : O.Branch) {n : ℕ} (hn : 0 < n) (C : O.IndexedBranch b n)
    (hOutside : ∀ v : {x : V // x ≠ g}, ∀ h : v ≠ belowLeafRoot hLeaf,
      O.branchOf ⟨v, h⟩ ≠ b → O.parent ⟨v, h⟩ = belowLeafRoot hLeaf) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  classical
  let W := {x : V // x ≠ g}
  let pOld := belowLeafRoot hLeaf
  let OldChildren := {x : W // x ≠ pOld}
  let Other := {v : OldChildren // O.branchOf v ≠ b}
  let : Fintype Other := Fintype.ofFinite _
  let rankOther := Fintype.equivFin Other
  let m := Fintype.card Other
  let slots := relativeSlots 1 C.indices
  have hSlots : ValidSlots 1 slots := relativeSlots_valid C.indices_valid
  have hLength : slots.length = n := by simp [slots, IndexedBranch.indices]
  let run := extremeRun 0 1 [-1] slots
  let centre := run.high + 1
  let branchRows := (-1 : ℤ) :: run.rows
  let otherRows := negativeLeaves centre run.depth m
  let branchValue (i : Fin (n + 1)) := branchRows[i.val]?.getD 0
  let otherValue (i : Fin m) := otherRows[i.val]?.getD 0
  let oldLabel (v : W) : ℤ := if hpv : v ≠ pOld then
    if hb : O.branchOf ⟨v, hpv⟩ = b then branchValue (C.vertex.symm ⟨⟨v, hpv⟩, hb⟩)
    else otherValue (rankOther ⟨⟨v, hpv⟩, hb⟩)
    else centre
  let label (v : V) : ℤ := if hv : v ≠ g then oldLabel ⟨v, hv⟩ else 0
  have hRoot : label g = 0 := by simp [label]
  have hCentre : label p = centre := by
    have hp : p ≠ g := hLeaf.ne.symm
    have he : (⟨p, hp⟩ : W) = pOld := rfl
    simp [label, oldLabel, hp, he]
  let bv (i : Fin (n + 1)) : W := (C.vertex i).val.val
  let ov (i : Fin m) : W := (rankOther.symm i).val.val
  have hBranchLab (i : Fin (n + 1)) : label (bv i).val = branchValue i := by
    unfold label
    rw [dif_pos (bv i).property]
    change oldLabel (bv i) = _
    unfold oldLabel
    rw [dif_pos (C.vertex i).val.property, dif_pos (C.vertex i).property]
    change branchValue (C.vertex.symm (C.vertex i)) = _
    rw [Equiv.symm_apply_apply]
  have hOtherLab (i : Fin m) : label (ov i).val = otherValue i := by
    unfold label
    rw [dif_pos (ov i).property]
    change oldLabel (ov i) = _
    unfold oldLabel
    rw [dif_pos (rankOther.symm i).val.property, dif_neg (rankOther.symm i).property]
    change otherValue (rankOther (rankOther.symm i)) = _
    rw [Equiv.apply_symm_apply]
  let embed := (SimpleGraph.Embedding.induce (G := G) {v | v ≠ g}).toHom.mapEdgeSet
  let branchEdge (i : Fin (n + 1)) := embed (O.edgeFromChild (C.vertex i).val)
  let otherEdge (i : Fin m) := embed (O.edgeFromChild (rankOther.symm i).val)
  let firstEdge : G.edgeSet := ⟨s(g, p), hLeaf.1⟩
  let vertices := g :: p :: ((List.ofFn fun i => (bv i).val) ++ List.ofFn fun i => (ov i).val)
  let edges := firstEdge :: (List.ofFn branchEdge ++ List.ofFn otherEdge)
  have hVertices : ∀ v, v ∈ vertices := by
    intro v
    by_cases hvg : v = g
    · simp [vertices, hvg]
    by_cases hvp : (⟨v, hvg⟩ : W) = pOld
    · have h : v = p := congrArg Subtype.val hvp
      simp [vertices, h]
    let w : OldChildren := ⟨⟨v, hvg⟩, hvp⟩
    by_cases hb : O.branchOf w = b
    · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨w, hb⟩
      have he : (bv i).val = v := congrArg (fun a : O.BranchVertex b => a.val.val.val) hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, he⟩))))
    · have he : ⟨w, hb⟩ ∈ Set.range rankOther.symm := by exact ⟨rankOther ⟨w, hb⟩, by simp⟩
      obtain ⟨i, hi⟩ := he
      have hv : (ov i).val = v := congrArg (fun a : Other => a.val.val.val) hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, hv⟩))))
  have hEdges : ∀ e : G.edgeSet, e ∈ edges := by
    intro e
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
      obtain ⟨w, hw, _⟩ := O.edge_is_parent_edge (belowLeaf_isTree hG hLeaf) oldEdge
      have hEmb : embed oldEdge = (⟨s(a, c), he⟩ : G.edgeSet) := rfl
      rw [← hEmb, ← hw]
      apply List.mem_cons_of_mem
      by_cases hb : O.branchOf w = b
      · obtain ⟨i, hi⟩ := C.vertex.surjective ⟨w, hb⟩
        exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, by
          change embed (O.edgeFromChild (C.vertex i).val) = _
          rw [hi]⟩))
      · let u : Other := ⟨w, hb⟩
        exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨rankOther u, by
          change embed (O.edgeFromChild (rankOther.symm (rankOther u)).val) = _
          rw [Equiv.symm_apply_apply]⟩))
    rcases e with ⟨e, he⟩
    revert he
    refine e.inductionOn ?_
    intro a c he
    exact hGo he
  have hBranchLength : branchRows.length = n + 1 := by simp [branchRows, run, hLength]
  have hOtherLength : otherRows.length = m := negativeLeaves_length _ _ _
  have hVertexRows : vertices.map label = 0 :: centre :: (branchRows ++ otherRows) := by
    simp only [vertices, List.map_cons, List.map_append, hRoot, hCentre]
    have hvB : (List.ofFn fun i => (bv i).val).map label = branchRows := by
      rw [List.map_ofFn]
      change (List.ofFn fun i => label (bv i).val) = _
      simp_rw [hBranchLab]
      exact ofFn_getD_eq _ hBranchLength 0
    have hvL : (List.ofFn fun i => (ov i).val).map label = otherRows := by
      rw [List.map_ofFn]
      change (List.ofFn fun i => label (ov i).val) = _
      simp_rw [hOtherLab]
      exact ofFn_getD_eq _ hOtherLength 0
    rw [hvB, hvL]
  have hFirstEdge : edgeSum label firstEdge.val = centre := by
    change label g + label p = centre
    rw [hRoot, hCentre, zero_add]
  have hBranchRootColour : edgeSum label (branchEdge 0).val = run.high := by
    have hp : O.parent (C.vertex 0).val = pOld := by rw [C.first]; exact b.property
    change label (bv 0).val + label (O.parent (C.vertex 0).val).val = _
    rw [hBranchLab, hp]
    change branchValue 0 + label p = _
    rw [hCentre]
    change (-1 : ℤ) + (run.high + 1) = run.high
    omega
  have hBranchProper (i : Fin n) : edgeSum label (branchEdge i.succ).val =
      branchValue i.succ + branchValue (C.parentIndex i) := by
    change label (bv i.succ).val + label (O.parent (C.vertex i.succ).val).val = _
    rw [← C.parentVertex i, hBranchLab, hBranchLab]
  have hBranchColours : (List.ofFn branchEdge).map (fun e => edgeSum label e.val) =
      run.high :: run.colours := by
    rw [List.map_ofFn, List.ofFn_succ]
    change edgeSum label (branchEdge 0).val :: List.ofFn (fun i : Fin n => edgeSum label (branchEdge i.succ).val) = _
    rw [hBranchRootColour]
    congr 1
    simp only [hBranchProper]
    have hCalc := extremeRun_chronological_edges 0 1 ([-1] : List Int) C.indices_valid
    change run.colours = run.rows.zipWith (· + ·) (C.indices.map fun i => branchRows[i]?.getD 0) at hCalc
    rw [hCalc]
    apply List.ext_getElem
    · simp [run, hLength, IndexedBranch.indices]
    · intro i hi _
      have hi' : i < n := by simpa using hi
      rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
        List.getElem?_zipWith, List.getElem?_map]
      have hRow : i < run.rows.length := by simpa [run, hLength] using hi'
      simp [branchValue, branchRows, IndexedBranch.indices, hi', List.getElem?_eq_getElem hRow]
  have hOtherColours : (List.ofFn otherEdge).map (fun e => edgeSum label e.val) =
      negativeColours centre run.depth m := by
    rw [negative_colours_are_edge_sums, List.map_ofFn]
    have heq (i : Fin m) : edgeSum label (otherEdge i).val = otherValue i + centre := by
      change label (ov i).val + label (O.parent (rankOther.symm i).val).val = _
      rw [hOutside _ _ (rankOther.symm i).property, hOtherLab]
      exact congrArg (otherValue i + ·) hCentre
    change List.ofFn (fun i => edgeSum label (otherEdge i).val) = otherRows.map (· + centre)
    simp only [heq]
    change List.ofFn ((· + centre) ∘ otherValue) = _
    rw [← List.map_ofFn, ofFn_getD_eq _ hOtherLength 0]
  have hEdgeRows : edges.map (fun e => edgeSum label e.val) =
      centre :: run.high :: (run.colours ++ negativeColours centre run.depth m) := by
    simp only [edges, List.map_cons, hFirstEdge, List.map_append, hBranchColours, hOtherColours,
      List.cons_append]
  have hAlgo : (0 :: centre :: (branchRows ++ otherRows)).Nodup ∧
      (-(run.depth + (m : ℤ) * centre) :: centre :: run.high ::
        (run.colours ++ negativeColours centre run.depth m)).Perm (0 :: centre :: (branchRows ++ otherRows)) := by
    cases hs : slots with
    | nil => have := hLength; rw [hs] at this; simp at this; omega
    | cons s ss =>
      have ht : ValidSlots 1 (s :: ss) := hs ▸ hSlots
      simpa only [run, centre, branchRows, otherRows, hs, List.cons_append] using shallow_one_nonleaf s ss m ht
  rw [← hVertexRows, ← hEdgeRows] at hAlgo
  obtain ⟨_, hLab, _, _⟩ := rootedInteger_of_colour_permutation g label hRoot vertices edges
    (-(run.depth + (m : ℤ) * centre)) hVertices hEdges hAlgo.1 hAlgo.2
  exact ⟨label, hLab⟩

/-- The graph-level shallow case with one nontrivial branch at the first vertex. -/
theorem rootedBelowLeaf_one : RootedBelowLeafCompletion 1 := by
  classical
  intro V _ G hG g p hLeaf hCount
  let H := belowLeaf G g
  let r := belowLeafRoot hLeaf
  have hTree := belowLeaf_isTree hG hLeaf
  let O := RootedOrientation.ofTree hTree r
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hCount
  have hMem : u ∈ nontrivialBranchRoots H r := by rw [hu]; simp
  let u' : {v // v ≠ r} := ⟨u, (show H.Adj u r from hMem.1).ne⟩
  let b : O.Branch := ⟨u', O.parent_eq_root_of_adj u' hMem.1⟩
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  have hSize : 1 < Fintype.card (O.BranchVertex b) := Fintype.one_lt_card_iff_nontrivial.mpr
    (branch_nontrivial_of_nonleaf hTree O b hMem.2)
  let n := Fintype.card (O.BranchVertex b) - 1
  have hn : 0 < n := by dsimp [n]; omega
  let C := O.indexedBranch b n (by dsimp [n]; omega)
  apply rootedInteger_of_shallow_one_chart hG hLeaf O b hn C
  intro v hv hOutside
  let w : {x // x ≠ r} := ⟨v, hv⟩
  let bb := O.branchOf w
  have hbAdj : H.Adj bb.val.val r := by
    simpa [bb.property] using O.adjacent bb.val
  have hbLeaf : IsLeafAt H bb.val.val r := by
    by_contra hNot
    have hIn : bb.val.val ∈ nontrivialBranchRoots H r := ⟨hbAdj, hNot⟩
    have he : bb.val.val = u := by rw [hu] at hIn; exact hIn
    exact hOutside (Subtype.ext (Subtype.ext he))
  have hEq := O.branch_vertex_eq_of_leafRoot bb hbLeaf (⟨w, rfl⟩ : O.BranchVertex bb)
  have hw : w = bb.val := congrArg (fun v : O.BranchVertex bb => v.val) hEq
  exact (congrArg O.parent hw).trans bb.property

/-- The only unhandled rooted cores have two branches at the root or just below it. -/
theorem rootedInteger_of_two_core_cases (hCoreTwo : RootedCoreCompletion 2)
    (hBelowTwo : RootedBelowLeafCompletion 2) : RootedIntegerTheorem :=
  rootedInteger_of_single_and_two_branch_cores
    (single_branch_core_of_two_remaining_degrees rootedBelowLeaf_one hBelowTwo) hCoreTwo

end Lax902677Proofs

end

/-! ## Shallow Two Blocks -/

section

/-! Read the individual vertex and colour blocks of the shallow two-child schedule. -/

namespace Lax902677Proofs.ShallowBranches

open RootedChains

theorem trace_eq_labels_append_output (input : Coeff) (shifts : List Coeff) :
    trace input shifts = labels plus input shifts ++ [output plus input shifts] := by
  induction shifts generalizing input with
  | nil => rfl
  | cons a rest _ => simp [trace, labels, output]

private theorem colours_replicate_add (x shift : ℤ) (n : ℕ) :
    colours Int.add x (List.replicate n shift) =
      (labels Int.add x (List.replicate n shift)).map (· + shift) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, colours, labels, ih]

theorem shallow_two_vertex_blocks (base : ℤ) (vs : List Coeff) (b k : ℕ) (atP : Bool) :
    let s := output plus start vs
    let val := evaluatePair base
    (0 :: (shallowTwoForms vs b k atP).map val) =
      [0, val (shallowP s), val (shallowZ s)] ++
        ((root :: labels plus start vs).map (val ∘ asLinear) ++
          ([val (asLinear s)] ++ ((shallowZRows s b).map val ++
            (shallowLastRows s b k atP).map val))) := by
  simp [shallowTwoForms, trace_eq_labels_append_output, List.map_append, List.map_map, List.append_assoc]

theorem shallow_two_colour_blocks (base : ℤ) (vs : List Coeff) (b k : ℕ) (atP : Bool) :
    let s := output plus start vs
    let val := evaluatePair base
    let p := val (shallowP s)
    let z := val (shallowZ s)
    let u := val (asLinear s)
    let t := val (asLinear root)
    let d := val (shallowShift s atP)
    shallowTwoColours base vs b k atP = [p, p + u, p + t, u + z] ++
      ((shallowLastRows s b k atP).map (fun v => val v + d) ++
        ((shallowZRows s b).map (fun v => val v + z) ++
          (colours plus start vs).map (val ∘ asLinear))) := by
  let s := output plus start vs
  let val := evaluatePair base
  have hPreOut (target shift : LinearCoeff) (m : ℕ) :
      output Int.add (val (prependRow target shift m)) (List.replicate m (val shift)) = val target := by
    have h := map_chain_output addPair Int.add val (evaluate_pair_add base)
      (prependRow target shift m) (List.replicate m shift)
    rwa [List.map_replicate, prepend_chain_output] at h
  have hPreColours (target shift : LinearCoeff) (m : ℕ) :
      colours Int.add (val (prependRow target shift m)) (List.replicate m (val shift)) =
        (prependRows target shift m).map (fun v => val v + val shift) := by
    have h := map_chain_labels addPair Int.add val (evaluate_pair_add base)
      (prependRow target shift m) (List.replicate m shift)
    rw [List.map_replicate, prepend_chain_labels] at h
    rw [colours_replicate_add, h, List.map_map]
    rfl
  have hMap : ∀ u v, (val ∘ asLinear) (plus u v) = (val ∘ asLinear) u + (val ∘ asLinear) v :=
    fun u v => by simpa [Function.comp_apply, as_linear_add_pair] using
      evaluate_pair_add base (asLinear u) (asLinear v)
  have hProper := map_chain_colours plus Int.add (val ∘ asLinear) hMap start vs
  change colours Int.add (val (asLinear start)) (vs.map (evaluatePair base ∘ asLinear)) =
    (colours plus start vs).map (evaluatePair base ∘ asLinear) at hProper
  simp only [shallowTwoColours]
  change [val (shallowP s), _, _, _] ++ _ = [val (shallowP s), _, _, _] ++ _
  rw [chain_colours_append, hPreOut, hPreColours]
  change _ ++ (_ ++ colours Int.add (val (prependRow (asLinear start) (shallowZ s) b)) _) = _
  rw [chain_colours_append, hPreOut, hPreColours, hProper]
  simp only [prependRows, shallowLastRows, shallowZRows, last_insertion_formula, z_insertion_formula]
  rfl

@[simp] theorem shallowZRows_length (s : Coeff) (b : ℕ) : (shallowZRows s b).length = b := by
  simp [shallowZRows]

@[simp] theorem shallowLastRows_length (s : Coeff) (b k : ℕ) (atP : Bool) :
    (shallowLastRows s b k atP).length = k := by
  simp [shallowLastRows]

@[simp] theorem shallowP_add_u (base : ℤ) (s : Coeff) :
    evaluatePair base (shallowP s) + evaluatePair base (asLinear s) = 0 := by
  simp [evaluatePair, evaluate, shallowP, asLinear]
  ring

theorem shallow_shift_value (base : ℤ) (s : Coeff) (atP : Bool) :
    evaluatePair base (shallowShift s atP) =
      if atP then evaluatePair base (shallowP s) else evaluatePair base (asLinear s) := by
  cases atP <;> rfl

end Lax902677Proofs.ShallowBranches

end

/-! ## Shallow Two Adapter -/

section

/-! Transfer the shallow two-child schedule to the corresponding graph incidences. -/

namespace Lax902677Proofs.RootedOrientation

open RootedChains ShallowBranches

variable {W : Type*} {H : SimpleGraph W} {p : W}

structure ShallowTwoChart (O : RootedOrientation H p) where
  u : {x : W // x ≠ p}
  z : {x : W // x ≠ p}
  parent_u : O.parent u = p
  parent_z : O.parent z = u.val
  branch : O.Branch
  n : ℕ
  positive : 0 < n
  C : O.IndexedBranch branch n
  b : ℕ
  k : ℕ
  m : ℕ
  atP : Bool
  zLeaf : Fin b → {x : W // x ≠ p}
  extraLeaf : Fin k → {x : W // x ≠ p}
  pairedP : Fin m → {x : W // x ≠ p}
  pairedU : Fin m → {x : W // x ≠ p}
  parent_zLeaf : ∀ i, O.parent (zLeaf i) = z.val
  parent_extra : ∀ i, O.parent (extraLeaf i) = if atP then p else u.val
  parent_pairedP : ∀ i, O.parent (pairedP i) = p
  parent_pairedU : ∀ i, O.parent (pairedU i) = u.val

namespace ShallowTwoChart

variable {O : RootedOrientation H p} (S : O.ShallowTwoChart)

def v (i : Fin (S.n + 1)) : {x : W // x ≠ p} := (S.C.vertex i).val

theorem parent_v0 : O.parent (S.v 0) = p := by
  unfold v
  rw [S.C.first]
  exact S.branch.property

theorem parent_v (i : Fin S.n) : O.parent (S.v i.succ) = (S.v (S.C.parentIndex i)).val :=
  (S.C.parentVertex i).symm

def pairOrder : List {x : W // x ≠ p} :=
  (List.ofFn fun i => [S.pairedP i, S.pairedU i]).flatten

def vertexOrder : List {x : W // x ≠ p} :=
  S.z :: (List.ofFn S.v ++ S.u :: (List.ofFn S.zLeaf ++ List.ofFn S.extraLeaf ++ S.pairOrder))

def colourOrder : List {x : W // x ≠ p} :=
  [S.u, S.v 0, S.z] ++
    (List.ofFn S.extraLeaf ++ List.ofFn S.zLeaf ++ List.ofFn (fun i : Fin S.n => S.v i.succ) ++ S.pairOrder)

theorem mem_colourOrder_iff (x : {x : W // x ≠ p}) : x ∈ S.colourOrder ↔ x ∈ S.vertexOrder := by
  simp only [vertexOrder, colourOrder, List.ofFn_succ (f := S.v), List.cons_append, List.nil_append,
    List.mem_cons, List.mem_append]
  tauto

end ShallowTwoChart

end Lax902677Proofs.RootedOrientation

namespace Lax902677Proofs

open RootedChains RootedOrientation ShallowBranches

private theorem ofFn_rows {A : Type*} {n : ℕ} (rows : List A) (hLength : rows.length = n)
    (fallback : A) : (List.ofFn fun i : Fin n => rows[i.val]?.getD fallback) = rows := by
  apply List.ext_getElem
  · simp [hLength]
  · intro i _ hi
    rw [List.getElem_ofFn, List.getElem?_eq_getElem hi]
    rfl

private theorem strippedVertex_injective {V : Type*} {g : V} {p : {x : V // x ≠ g}} :
    Function.Injective (fun v : {x : {x : V // x ≠ g} // x ≠ p} => v.val.val) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- The shallow two-child construction on an actual tree with a leaf root. -/
theorem rootedInteger_of_shallow_two_chart {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (S : O.ShallowTwoChart)
    (hCover : ∀ v, v ∈ S.vertexOrder) (hUnique : S.vertexOrder.Nodup) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  classical
  let tape := S.C.shifts
  obtain ⟨first, rest, htape⟩ := List.exists_cons_of_ne_nil (l := tape) (by
    intro hNil
    have hLen : tape.length = S.n := S.C.shifts_length
    rw [hNil, List.length_nil] at hLen
    exact (Nat.ne_of_gt S.positive) hLen.symm)
  have hEarlier := S.C.shifts_earlier
  change EarlierParents [root] start tape at hEarlier
  rw [htape] at hEarlier
  obtain ⟨base, starts, hStarts, hSchedule⟩ :=
    shallow_two_nonleaf first rest S.b S.k S.m S.atP hEarlier
  rw [← htape] at hSchedule
  let s := output plus start tape
  let val := evaluatePair base
  let vp := val (shallowP s)
  let vz := val (shallowZ s)
  let vu := val (asLinear s)
  let vt := val (asLinear root)
  let delta := val (shallowShift s S.atP)
  let missing := val (prependRow (shallowR s S.b) (shallowShift s S.atP) S.k)
  let zValues := (shallowZRows s S.b).map val
  let extraValues := (shallowLastRows s S.b S.k S.atP).map val
  let zval (i : Fin S.b) := zValues[i.val]?.getD 0
  let eval (i : Fin S.k) := extraValues[i.val]?.getD 0
  let pairVal (i : Fin S.m) := starts[i.val]?.getD 0
  let vval (i : Fin (S.n + 1)) := val (asLinear (S.C.coeffAt i))
  let A := List.ofFn fun i => ((S.v i).val.val, vval i)
  let B := List.ofFn fun i => ((S.zLeaf i).val.val, zval i)
  let C := List.ofFn fun i => ((S.extraLeaf i).val.val, eval i)
  let P := (List.ofFn fun i => [((S.pairedP i).val.val, pairVal i),
    ((S.pairedU i).val.val, pairVal i + vp)]).flatten
  let rows := (g, 0) :: (p, vp) :: (S.z.val.val, vz) :: (A ++ (S.u.val.val, vu) :: (B ++ C ++ P))
  let label := rowLabel rows
  let vertices := rows.map Prod.fst
  have hVertexKeys : vertices = g :: p :: S.vertexOrder.map (fun v => v.val.val) := by
    simp [vertices, rows, ShallowTwoChart.vertexOrder, ShallowTwoChart.pairOrder, A, B, C, P,
      List.map_ofFn, List.map_flatten, Function.comp_def]
  have hKeys : vertices.Nodup := by
    rw [hVertexKeys]
    have hTail := hUnique.map strippedVertex_injective
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hTail⟩⟩
    · intro h
      rcases List.mem_cons.mp h with hp | h
      · exact hLeaf.ne hp
      · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
        exact v.val.property hv
    · intro h
      obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      exact v.property (Subtype.ext hv)
  have hVertices (x : V) : x ∈ vertices := by
    rw [hVertexKeys]
    by_cases hx : x = g
    · simp [hx]
    by_cases hp : x = p
    · simp [hp]
    have hx' : (⟨x, hx⟩ : {x : V // x ≠ g}) ≠ belowLeafRoot hLeaf :=
      fun h => hp (congrArg Subtype.val h)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨⟨x, hx⟩, hx'⟩, hCover _, rfl⟩))
  have hRow {x : V} {a : ℤ} (h : (x, a) ∈ rows) : label x = a := rowLabel_of_mem hKeys h
  have hg : label g = 0 := hRow (by simp [rows])
  have hp : label p = vp := hRow (by simp [rows])
  have hz : label S.z.val.val = vz := hRow (by simp [rows])
  have hu : label S.u.val.val = vu := hRow (by simp [rows])
  have hV (i : Fin (S.n + 1)) : label (S.v i).val.val = vval i := hRow (by
    simp only [rows, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))))
  have hZ (i : Fin S.b) : label (S.zLeaf i).val.val = zval i := hRow (by
    simp only [rows, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))))))))
  have hExtra (i : Fin S.k) : label (S.extraLeaf i).val.val = eval i := hRow (by
    simp only [rows, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))))))))
  have hPairMem (i : Fin S.m) {entry : V × ℤ} (he : entry ∈
      [((S.pairedP i).val.val, pairVal i), ((S.pairedU i).val.val, pairVal i + vp)]) : entry ∈ rows := by
    have hP : entry ∈ P := List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, he⟩
    simp [rows, hP]
  have hPairP (i : Fin S.m) : label (S.pairedP i).val.val = pairVal i := hRow (hPairMem i (by simp))
  have hPairU (i : Fin S.m) : label (S.pairedU i).val.val = pairVal i + vp := hRow (hPairMem i (by simp))
  have hZValues : List.ofFn zval = zValues := ofFn_rows _ (by simp [zValues]) 0
  have hExtraValues : List.ofFn eval = extraValues := ofFn_rows _ (by simp [extraValues]) 0
  have hStartsList : List.ofFn pairVal = starts := ofFn_rows _ hStarts 0
  have hVValues : List.ofFn vval = (root :: labels plus start tape).map (val ∘ asLinear) := by
    change (List.ofFn ((val ∘ asLinear) ∘ S.C.coeffAt)) = _
    rw [← List.map_ofFn, S.C.coefficients_in_order]
    rfl
  have hRows : vertices.map label = (0 :: (shallowTwoForms tape S.b S.k S.atP).map val) ++ oppositeRows vp starts := by
    rw [map_rowLabel hKeys, shallow_two_vertex_blocks]
    have hPairValues : P.map Prod.snd = oppositeRows vp starts := by
      rw [← hStartsList]
      simp [P, oppositeRows, List.map_flatten, List.flatMap_def, List.map_ofFn, Function.comp_def]
    have hA : A.map Prod.snd = List.ofFn vval := by simp [A, List.map_ofFn, Function.comp_def]
    have hB : B.map Prod.snd = List.ofFn zval := by simp [B, List.map_ofFn, Function.comp_def]
    have hC : C.map Prod.snd = List.ofFn eval := by simp [C, List.map_ofFn, Function.comp_def]
    simp only [rows, List.map_cons, List.map_append, hA, hB, hC, hPairValues, hVValues,
      hZValues, hExtraValues, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  let colour (v : {x : {x : V // x ≠ g} // x ≠ belowLeafRoot hLeaf}) :=
    label v.val.val + label (O.parent v).val
  have hP0 : colour S.u = vp + vu := by
    simp only [colour, S.parent_u, hu]
    change vu + label p = _
    rw [hp, add_comm]
  have hT0 : colour (S.v 0) = vp + vt := by
    simp only [colour, S.parent_v0, hV, vval, IndexedBranch.coeffAt_root]
    change vt + label p = _
    rw [hp, add_comm]
  have hZ0 : colour S.z = vu + vz := by simp [colour, S.parent_z, hz, hu, add_comm]
  have hZColour (i : Fin S.b) : colour (S.zLeaf i) = zval i + vz := by
    simp [colour, S.parent_zLeaf, hZ, hz]
  have hExtraColour (i : Fin S.k) : colour (S.extraLeaf i) = eval i + delta := by
    have hDelta : delta = (if S.atP then vp else vu) := shallow_shift_value base s S.atP
    simp only [colour, S.parent_extra, hExtra, hDelta]
    cases he : S.atP
    · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (eval i + ·) hu
    · have hp' : label (belowLeafRoot hLeaf).val = vp := hp
      simpa only [↓reduceIte] using congrArg (eval i + ·) hp'
  have hProperColour : (List.ofFn fun i : Fin S.n => S.v i.succ).map colour =
      (colours plus start tape).map (val ∘ asLinear) := by
    change _ = (colours plus start S.C.shifts).map (val ∘ asLinear)
    rw [S.C.properColours_in_order]
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply, as_linear_add_pair, colour, S.parent_v, hV, vval]
    exact (evaluate_pair_add base _ _).symm
  have hPairColour : S.pairOrder.map colour = oppositeColours vp starts := by
    have hu' : vu = -vp := by
      have h := shallowP_add_u base s
      change vp + vu = 0 at h
      omega
    have hOne (i : Fin S.m) : colour (S.pairedP i) = pairVal i + vp := by
      simp only [colour, S.parent_pairedP, hPairP]
      change pairVal i + label p = _
      rw [hp]
    have hTwo (i : Fin S.m) : colour (S.pairedU i) = pairVal i + vp + (-vp) := by
      simp [colour, S.parent_pairedU, hPairU, hu, hu']
    rw [← hStartsList]
    simp [ShallowTwoChart.pairOrder, oppositeColours, List.map_flatten, List.flatMap_def,
      List.map_ofFn, Function.comp_def, hOne, hTwo]
  have hAllColours : label p :: S.colourOrder.map colour =
      shallowTwoColours base tape S.b S.k S.atP ++ oppositeColours vp starts := by
    rw [shallow_two_colour_blocks, hp]
    simp only [ShallowTwoChart.colourOrder, List.map_append, List.map_cons,
      hP0, hT0, hZ0, hPairColour, hProperColour, List.cons_append, List.nil_append, List.append_assoc]
    have hOne : (List.ofFn S.extraLeaf).map colour = extraValues.map (· + delta) := by
      rw [← hExtraValues, List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext hExtraColour)
    have hTwo : (List.ofFn S.zLeaf).map colour = zValues.map (· + vz) := by
      rw [← hZValues, List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext hZColour)
    rw [hOne, hTwo]
    simp only [extraValues, zValues, List.map_map, Function.comp_def]
    rfl
  refine ⟨label, rootedInteger_of_belowLeaf_parent_certificate hG hLeaf label hg O vertices hVertices
    S.colourOrder (fun v => (S.mem_colourOrder_iff v).mpr (hCover v)) missing ?_ ?_⟩
  · rw [hRows]
    exact hSchedule.1
  · change (missing :: label p :: S.colourOrder.map colour).Perm (vertices.map label)
    rw [show missing :: label p :: S.colourOrder.map colour = missing :: (label p :: S.colourOrder.map colour) by rfl,
      hAllColours, hRows]
    exact hSchedule.2

end Lax902677Proofs

end

/-! ## Opposite Leaves -/

section

/-! Match as many leaves as possible across two parents with opposite labels. -/

namespace Lax902677Proofs

theorem ofFn_get_as {A : Type*} {n : ℕ} (xs : List A) (h : xs.length = n) :
    (List.ofFn fun i : Fin n => xs.get (Fin.cast h.symm i)) = xs := by
  subst n
  exact List.ofFn_get xs

theorem interleaved_pairs_perm {A : Type*} {n : ℕ} (left right : Fin n → A) :
    ((List.ofFn fun i => [left i, right i]).flatten).Perm (List.ofFn left ++ List.ofFn right) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
    apply List.Perm.cons
    refine ((ih (fun i => left i.succ) (fun i => right i.succ)).cons (right 0)).trans ?_
    exact List.perm_middle.symm

structure OppositeLeafOrder {A : Type*} (left right : List A) where
  m : ℕ
  k : ℕ
  leftExtra : Bool
  pairLeft : Fin m → A
  pairRight : Fin m → A
  extra : Fin k → A
  pairLeft_mem : ∀ i, pairLeft i ∈ left
  pairRight_mem : ∀ i, pairRight i ∈ right
  extra_mem : ∀ i, extra i ∈ if leftExtra then left else right
  perm : (List.ofFn extra ++ (List.ofFn fun i => [pairLeft i, pairRight i]).flatten).Perm (left ++ right)

/-- The paired rows and the one-sided remainder exhaust the original leaf lists. -/
def oppositeLeafOrder {A : Type*} (left right : List A) : OppositeLeafOrder left right := by
  let m := min left.length right.length
  let atLeft : Bool := decide (right.length ≤ left.length)
  let rem := if atLeft then left.drop m else right.drop m
  have hLeftLength : (left.take m).length = m := by simp [m]
  have hRightLength : (right.take m).length = m := by simp [m]
  let pL (i : Fin m) := (left.take m).get (Fin.cast hLeftLength.symm i)
  let pR (i : Fin m) := (right.take m).get (Fin.cast hRightLength.symm i)
  refine ⟨m, rem.length, atLeft, pL, pR, rem.get, ?_, ?_, ?_, ?_⟩
  · intro i
    exact List.mem_of_mem_take (List.get_mem _ _)
  · intro i
    exact List.mem_of_mem_take (List.get_mem _ _)
  · intro i
    have hr : (if atLeft then left else right).drop m = rem := by
      unfold rem
      split <;> rfl
    have hI : rem.get i ∈ (if atLeft then left else right).drop m := by
      rw [hr]
      exact List.get_mem rem i
    exact List.mem_of_mem_drop hI
  · have hpL : List.ofFn pL = left.take m := ofFn_get_as _ hLeftLength
    have hpR : List.ofFn pR = right.take m := ofFn_get_as _ hRightLength
    refine (List.Perm.append_left _ (interleaved_pairs_perm pL pR)).trans ?_
    rw [List.ofFn_get, hpL, hpR]
    by_cases h : right.length ≤ left.length
    · have hm : m = right.length := Nat.min_eq_right h
      have hRem : rem = left.drop m := by simp [rem, atLeft, h]
      rw [hRem, show right.take m = right by rw [hm, List.take_length]]
      exact (List.perm_append_comm_assoc _ _ _).trans (by simp [← List.append_assoc, List.take_append_drop])
    · have hm : m = left.length := Nat.min_eq_left (Nat.le_of_not_ge h)
      have hRem : rem = right.drop m := by simp [rem, atLeft, h]
      rw [hRem, show left.take m = left by rw [hm, List.take_length]]
      refine (List.perm_append_comm_assoc _ _ _).trans ((List.Perm.append_left left List.perm_append_comm).trans ?_)
      simp [List.take_append_drop]

end Lax902677Proofs

end

/-! ## Shallow Two Graph -/

section

/-! Construct the shallow two-child chart from the actual branches of a finite tree. -/

namespace Lax902677Proofs.RootedOrientation

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W}

theorem shallow_two_outside_parent (hTree : H.IsTree) (O : RootedOrientation H p)
    (u v : O.Branch) (z : {x : W // x ≠ p})
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬ O.Internal b.val.val)
    (hU : ∀ x : {x : W // x ≠ p}, O.parent x = u.val.val → x ≠ z → ¬O.Internal x.val)
    (hZ : ∀ x : {x : W // x ≠ p}, O.parent x = z.val → ¬O.Internal x.val)
    (w : {x : W // x ≠ p}) (hOutside : O.branchOf w ≠ v) :
    O.parent w = p ∨ O.parent w = u.val.val ∨ O.parent w = z.val := by
  classical
  have descend (d : ℕ) : ∀ w : {x : W // x ≠ p}, H.dist w.val p = d → O.branchOf w = u →
      O.parent w = p ∨ O.parent w = u.val.val ∨ O.parent w = z.val := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hd hUW
      by_cases hp : O.parent w = p
      · exact Or.inl hp
      let q : {x : W // x ≠ p} := ⟨O.parent w, hp⟩
      have hqBranch : O.branchOf q = u := (O.branchOf_parent w hp).trans hUW
      have hqDepth : H.dist q.val p < d := by
        have hd' := O.parentDistance w
        rw [hd] at hd'
        exact Nat.lt_of_succ_le hd'.le
      rcases ih (H.dist q.val p) hqDepth q rfl hqBranch with hq | hq | hq
      · let b : O.Branch := ⟨q, hq⟩
        have h : b = u := (O.branchOf_child b).symm.trans hqBranch
        exact Or.inr (Or.inl (congrArg (fun b : O.Branch => b.val.val) h))
      · by_cases he : q = z
        · exact Or.inr (Or.inr (congrArg Subtype.val he))
        · exact (hU q hq he ⟨w, rfl⟩).elim
      · exact (hZ q hq ⟨w, rfl⟩).elim
  by_cases hUW : O.branchOf w = u
  · exact descend _ w rfl hUW
  · let b := O.branchOf w
    have hLeaf : IsLeafAt H b.val.val p := by
      by_contra hNot
      apply hOther b hUW hOutside
      exact (O.internal_iff_not_leafAt_parent hTree b.val).mpr (by rwa [b.property])
    have he := congrArg Subtype.val (O.branch_vertex_eq_of_leafRoot b hLeaf ⟨w, rfl⟩)
    exact Or.inl ((congrArg O.parent he).trans b.property)

/-- Given a shallow branch at `u` and one other nontrivial branch at `v`, build the
chronological branch, the leaf lists, and their opposite-parent pairing. -/
theorem exists_shallowTwoChart (hTree : H.IsTree) (O : RootedOrientation H p)
    (u v : O.Branch) (huv : u ≠ v) (z : {x : W // x ≠ p}) (hz : O.parent z = u.val.val)
    (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val)
    (hU : ∀ x : {x : W // x ≠ p}, O.parent x = u.val.val → x ≠ z → ¬O.Internal x.val)
    (hZ : ∀ x : {x : W // x ≠ p}, O.parent x = z.val → ¬O.Internal x.val) :
    ∃ S : O.ShallowTwoChart, (∀ x, x ∈ S.vertexOrder) ∧ S.vertexOrder.Nodup := by
  classical
  let X := {x : W // x ≠ p}
  let : Fintype X := Fintype.ofFinite _
  let : Fintype (O.BranchVertex v) := Fintype.ofFinite _
  have hzU : z ≠ u.val := by
    have hAdj : H.Adj z.val u.val.val := by simpa only [hz] using O.adjacent z
    exact fun he => hAdj.ne (congrArg Subtype.val he)
  have hpU : p ≠ u.val.val := u.val.property.symm
  have hpZ : p ≠ z.val := z.property.symm
  have huZ : u.val.val ≠ z.val := fun he => hzU (Subtype.ext he.symm)
  have hzBranch : O.branchOf z = u := by
    have hn : O.parent z ≠ p := fun he => u.val.property (hz.symm.trans he)
    exact (O.branchOf_parent z hn).symm.trans (by
      have he : (⟨O.parent z, hn⟩ : X) = u.val := Subtype.ext hz
      rw [he, O.branchOf_child])
  have hSize : 1 < Fintype.card (O.BranchVertex v) := by
    obtain ⟨w, hw⟩ := hv
    have hwParent : O.parent w ≠ p := fun h => v.val.property (hw.symm.trans h)
    have hwBranch : O.branchOf w = v := (O.branchOf_parent w hwParent).symm.trans (by
      have he : (⟨O.parent w, hwParent⟩ : X) = v.val := Subtype.ext hw
      rw [he, O.branchOf_child])
    have hwNe : w ≠ v.val := fun h => hwParent ((congrArg O.parent h).trans v.property)
    exact Fintype.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨w, hwBranch⟩, O.branchRoot v, fun h => hwNe (congrArg Subtype.val h)⟩⟩
  let n := Fintype.card (O.BranchVertex v) - 1
  have hn : 0 < n := by dsimp [n]; omega
  let C := O.indexedBranch v n (by dsimp [n]; omega)
  let allowed (x : X) := x ≠ u.val ∧ x ≠ z ∧ O.branchOf x ≠ v
  let set (q : W) := Finset.univ.filter (fun x : X => allowed x ∧ O.parent x = q)
  let leaves (q : W) := (set q).toList
  have hMem (q : W) (x : X) : x ∈ leaves q ↔ allowed x ∧ O.parent x = q := by
    simp [leaves, set]
  let pairs := oppositeLeafOrder (leaves p) (leaves u.val.val)
  let S : O.ShallowTwoChart :=
    { u := u.val, z := z, parent_u := u.property, parent_z := hz
      branch := v, n := n, positive := hn, C := C,
      b := (leaves z.val).length, k := pairs.k, m := pairs.m, atP := pairs.leftExtra,
      zLeaf := (leaves z.val).get, extraLeaf := pairs.extra,
      pairedP := pairs.pairLeft, pairedU := pairs.pairRight,
      parent_zLeaf := fun i => ((hMem _ _).mp (List.get_mem _ i)).2,
      parent_pairedP := fun i => ((hMem _ _).mp (pairs.pairLeft_mem i)).2,
      parent_pairedU := fun i => ((hMem _ _).mp (pairs.pairRight_mem i)).2,
      parent_extra := by
        intro i
        have hm := pairs.extra_mem i
        cases he : pairs.leftExtra
        · have hh : pairs.extra i ∈ leaves u.val.val := by simpa [he] using hm
          simpa only [he, Bool.false_eq_true, ↓reduceIte] using ((hMem _ _).mp hh).2
        · have hh : pairs.extra i ∈ leaves p := by simpa [he] using hm
          simpa only [he, ↓reduceIte] using ((hMem _ _).mp hh).2 }
  let VList := List.ofFn S.v
  let LeafList := leaves z.val ++ (leaves p ++ leaves u.val.val)
  let order := z :: (VList ++ u.val :: LeafList)
  have hPerm : S.vertexOrder.Perm order := by
    have hTail : (List.ofFn S.extraLeaf ++ S.pairOrder).Perm (leaves p ++ leaves u.val.val) := pairs.perm
    have h := List.Perm.append_left (leaves z.val) hTail
    have hZList : List.ofFn S.zLeaf = leaves z.val := List.ofFn_get _
    apply List.Perm.cons
    apply List.Perm.append_left
    apply List.Perm.cons
    simpa only [List.append_assoc, hZList, LeafList] using h
  have hVList (x : X) : x ∈ VList ↔ O.branchOf x = v := by
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact (C.vertex i).property
    · intro hx
      obtain ⟨i, hi⟩ := C.vertex.surjective ⟨x, hx⟩
      exact List.mem_ofFn.mpr ⟨i, congrArg Subtype.val hi⟩
  have hLeafList (x : X) : x ∈ LeafList ↔ allowed x ∧
      (O.parent x = p ∨ O.parent x = u.val.val ∨ O.parent x = z.val) := by
    simp only [LeafList, List.mem_append, hMem]
    tauto
  have hCover (x : X) : x ∈ order := by
    by_cases hzX : x = z
    · simp [order, hzX]
    by_cases huX : x = u.val
    · simp [order, huX]
    by_cases hvX : O.branchOf x = v
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((hVList x).mpr hvX))
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
      ((hLeafList x).mpr ⟨⟨huX, hzX, hvX⟩, shallow_two_outside_parent hTree O u v z hOther hU hZ x hvX⟩)))
  have hVNo : VList.Nodup := List.nodup_ofFn_ofInjective fun i j he =>
    C.vertex.injective (Subtype.ext he)
  have hLeafNo : LeafList.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
      rintro x hx _ hy rfl
      exact hpU (((hMem _ _).mp hx).2.symm.trans ((hMem _ _).mp hy).2)
    · rintro x hx _ hy rfl
      have hParent := ((hMem _ _).mp hx).2
      rcases List.mem_append.mp hy with h | h
      · exact hpZ (((hMem _ _).mp h).2.symm.trans hParent)
      · exact huZ (((hMem _ _).mp h).2.symm.trans hParent)
  have hOrderNo : order.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_append.mpr ⟨hVNo, ?_, ?_⟩⟩
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact huv (hzBranch.symm.trans ((hVList z).mp h))
      · rcases List.mem_cons.mp h with he | he
        · exact hzU he
        · exact ((hLeafList z).mp he).1.2.1 rfl
    · exact List.nodup_cons.mpr ⟨fun h => ((hLeafList u.val).mp h).1.1 rfl, hLeafNo⟩
    · rintro x hx _ hy rfl
      have hb := (hVList x).mp hx
      rcases List.mem_cons.mp hy with h | h
      · rw [h, O.branchOf_child] at hb
        exact huv hb
      · exact ((hLeafList x).mp h).1.2.2 hb
  exact ⟨S, fun x => hPerm.mem_iff.mpr (hCover x), hPerm.nodup_iff.mpr hOrderNo⟩

end Lax902677Proofs.RootedOrientation

namespace Lax902677Proofs

open RootedOrientation

/-- The shallow case with two nontrivial branches at the neighbour of a leaf root. -/
theorem rootedInteger_of_shallow_two {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v : O.Branch) (huv : u ≠ v) (z : {x // x ≠ belowLeafRoot hLeaf})
    (hz : O.parent z = u.val.val) (hv : O.Internal v.val.val)
    (hOther : ∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val)
    (hU : ∀ x, O.parent x = u.val.val → x ≠ z → ¬O.Internal x.val)
    (hZ : ∀ x, O.parent x = z.val → ¬O.Internal x.val) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  obtain ⟨S, hCover, hNo⟩ := O.exists_shallowTwoChart (belowLeaf_isTree hG hLeaf) u v huv z hz hv hOther hU hZ
  exact rootedInteger_of_shallow_two_chart hG hLeaf O S hCover hNo

/-- The sole outstanding rooted branch count is two immediately below a leaf root. -/
theorem rootedInteger_of_belowLeaf_two (hBelow : RootedBelowLeafCompletion 2) : RootedIntegerTheorem :=
  rootedInteger_of_two_core_cases rootedCoreCompletion_two hBelow

end Lax902677Proofs

end

/-! ## Root Pairing -/

section

/-!
The pair selection when the second zero is put at `p` in the rooted integer
labelling (manuscript lines 4285–4298).
-/

namespace Lax902677Proofs

variable {V : Type*} [DecidableEq V]

structure ChildPairs (left right : Finset V) (internal : V → Prop) where
  leftFirst : V
  leftSecond : V
  rightFirst : V
  rightSecond : V
  leftFirst_mem : leftFirst ∈ left
  leftSecond_mem : leftSecond ∈ left
  rightFirst_mem : rightFirst ∈ right
  rightSecond_mem : rightSecond ∈ right
  left_distinct : leftFirst ≠ leftSecond
  right_distinct : rightFirst ≠ rightSecond
  first_nontrivial : internal leftFirst ∨ internal rightFirst
  second_nontrivial : internal leftSecond ∨ internal rightSecond

def ChildPairs.HasStrictWitness {left right : Finset V} {internal : V → Prop}
    (pairs : ChildPairs left right internal) : Prop :=
  (internal pairs.leftFirst ∧ internal pairs.rightFirst) ∨
  (internal pairs.leftSecond ∧ internal pairs.rightSecond) ∨
  (∃ u ∈ left, u ≠ pairs.leftFirst ∧ u ≠ pairs.leftSecond) ∨
  (∃ u ∈ right, u ≠ pairs.rightFirst ∧ u ≠ pairs.rightSecond)

private theorem exists_other {S : Finset V} {x : V} (h : 2 ≤ S.card) :
    ∃ y ∈ S, y ≠ x := by
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x}) (t := S) (by simp <;> omega)
  exact ⟨y, hy, by simpa using hne⟩

private theorem exists_unused {S : Finset V} {x y : V} (hxy : x ≠ y) (h : 2 < S.card) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, hz, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x, y}) (t := S) (by simpa [hxy] using h)
  exact ⟨z, hz, by simpa using hne⟩

/-- Outside the two-by-two exception, two valid cross-parent groups can have a strict witness. -/
theorem exists_two_child_pairs (left right : Finset V) (internal : V → Prop) [DecidablePred internal]
    (hLeft : 2 ≤ left.card) (hRight : 2 ≤ right.card)
    (hNonleafLeft : ∃ u ∈ left, internal u) (hNonleafRight : ∃ v ∈ right, internal v) :
    ∃ pair : ChildPairs left right internal,
      (2 < left.card ∨ 2 < right.card ∨ 1 < (left.filter internal).card ∨
        1 < (right.filter internal).card) → pair.HasStrictWitness := by
  obtain ⟨u, hu, hU⟩ := hNonleafLeft
  obtain ⟨v, hv, hV⟩ := hNonleafRight
  obtain ⟨u', hu', huu'⟩ := exists_other (x := u) hLeft
  obtain ⟨v', hv', hvv'⟩ := exists_other (x := v) hRight
  by_cases hL : 1 < (left.filter internal).card
  · obtain ⟨u₂, hu₂, hNe⟩ := exists_other (x := u) (S := left.filter internal) hL
    obtain ⟨hu₂, hU₂⟩ := Finset.mem_filter.mp hu₂
    exact ⟨⟨u, u₂, v, v', hu, hu₂, hv, hv', hNe.symm, hvv'.symm, Or.inl hU, Or.inl hU₂⟩,
      fun _ => Or.inl ⟨hU, hV⟩⟩
  by_cases hR : 1 < (right.filter internal).card
  · obtain ⟨v₂, hv₂, hNe⟩ := exists_other (x := v) (S := right.filter internal) hR
    obtain ⟨hv₂, hV₂⟩ := Finset.mem_filter.mp hv₂
    exact ⟨⟨u, u', v, v₂, hu, hu', hv, hv₂, huu'.symm, hNe.symm, Or.inl hU, Or.inr hV₂⟩,
      fun _ => Or.inl ⟨hU, hV⟩⟩
  refine ⟨⟨u, u', v', v, hu, hu', hv', hv, huu'.symm, hvv', Or.inl hU, Or.inr hV⟩, ?_⟩
  rintro (h | h | h | h)
  · exact Or.inr (Or.inr (Or.inl (exists_unused huu'.symm h)))
  · exact Or.inr (Or.inr (Or.inr (exists_unused hvv' h)))
  · exact (hL h).elim
  · exact (hR h).elim

end Lax902677Proofs

end

/-! ## Below Leaf Two Cases -/

section

/-! Isolate the nonshallow cases in the last outstanding rooted branch configuration. -/

namespace Lax902677Proofs.RootedOrientation

variable {W : Type*} [Finite W] {H : SimpleGraph W} {p : W}

/-- A child of a branch root can be singled out so that its children and its siblings are leaves. -/
def ShallowAt (O : RootedOrientation H p) (u : W) : Prop :=
  ∃ z : {x : W // x ≠ p}, O.parent z = u ∧
    (∀ x : {x : W // x ≠ p}, O.parent x = u → x ≠ z → ¬O.Internal x.val) ∧
    ∀ x : {x : W // x ≠ p}, O.parent x = z.val → ¬O.Internal x.val

theorem exists_nonleaf_child_of_not_shallow (O : RootedOrientation H p) {u : W}
    (hu : O.Internal u) (hShallow : ¬ O.ShallowAt u) :
    ∃ z : {x : W // x ≠ p}, O.parent z = u ∧ O.Internal z.val := by
  classical
  by_contra h
  obtain ⟨z, hz⟩ := hu
  have hzLeaf : ¬ O.Internal z.val := fun hzInt => h ⟨z, hz, hzInt⟩
  exact hShallow ⟨z, hz, fun x hx _ hxInt => h ⟨x, hx, hxInt⟩,
    fun x hx _ => hzLeaf ⟨x, hx⟩⟩

theorem exists_deeper_nonleaf_of_not_shallow (O : RootedOrientation H p) {u : W}
    (hShallow : ¬ O.ShallowAt u) (z : {x : W // x ≠ p}) (hz : O.parent z = u)
    (hOnly : ∀ x : {x : W // x ≠ p}, O.parent x = u → x ≠ z → ¬O.Internal x.val) :
    ∃ x : {x : W // x ≠ p}, O.parent x = z.val ∧ O.Internal x.val := by
  classical
  by_contra h
  exact hShallow ⟨z, hz, hOnly, fun x hx hxInt => h ⟨x, hx, hxInt⟩⟩

theorem exists_two_internal_branches (hT : H.IsTree) (O : RootedOrientation H p)
    (hCount : (nontrivialBranchRoots H p).ncard = 2) :
    ∃ u v : O.Branch, u ≠ v ∧ O.Internal u.val.val ∧ O.Internal v.val.val ∧
      ∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val := by
  obtain ⟨u, v, huv, hSet⟩ := Set.ncard_eq_two.mp hCount
  have hu : u ∈ nontrivialBranchRoots H p := by rw [hSet]; simp
  have hv : v ∈ nontrivialBranchRoots H p := by rw [hSet]; simp
  let u' : {x : W // x ≠ p} := ⟨u, (show H.Adj u p from hu.1).ne⟩
  let v' : {x : W // x ≠ p} := ⟨v, (show H.Adj v p from hv.1).ne⟩
  let U : O.Branch := ⟨u', O.parent_eq_root_of_adj u' hu.1⟩
  let V : O.Branch := ⟨v', O.parent_eq_root_of_adj v' hv.1⟩
  refine ⟨U, V, fun he => huv (congrArg (fun a : O.Branch => a.val.val) he), ?_, ?_, ?_⟩
  · apply (O.internal_iff_not_leafAt_parent hT U.val).mpr
    rw [U.property]
    exact hu.2
  · apply (O.internal_iff_not_leafAt_parent hT V.val).mpr
    rw [V.property]
    exact hv.2
  · intro b hbU hbV hI
    have hAdj := O.adjacent b.val
    have hLeaf := (O.internal_iff_not_leafAt_parent hT b.val).mp hI
    rw [b.property] at hAdj hLeaf
    have hm : b.val.val ∈ nontrivialBranchRoots H p := ⟨hAdj, hLeaf⟩
    rw [hSet] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact hm.elim (fun h => hbU (Subtype.ext (Subtype.ext h))) (fun h => hbV (Subtype.ext (Subtype.ext h)))

end Lax902677Proofs.RootedOrientation

namespace Lax902677Proofs

open RootedOrientation

/-- It suffices to handle two nonshallow branches at the neighbour of the root leaf. -/
theorem rootedBelowLeaf_two_of_nonshallow
    (hDeep : ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsTree → ∀ g p (h : IsLeafAt G g p),
      ∀ (O : RootedOrientation (belowLeaf G g) (belowLeafRoot h)) (u v : O.Branch),
      u ≠ v → O.Internal u.val.val → O.Internal v.val.val →
      (∀ b : O.Branch, b ≠ u → b ≠ v → ¬O.Internal b.val.val) →
      ¬O.ShallowAt u.val.val → ¬O.ShallowAt v.val.val →
      ∃ label : V → ℤ, IsRootedIntegerLabelling G g label) : RootedBelowLeafCompletion 2 := by
  classical
  intro V _ G hG g p hLeaf hCount
  have hBelow := belowLeaf_isTree hG hLeaf
  let O := RootedOrientation.ofTree hBelow (belowLeafRoot hLeaf)
  obtain ⟨u, v, huv, hu, hv, hOther⟩ := O.exists_two_internal_branches hBelow hCount
  by_cases hzU : O.ShallowAt u.val.val
  · obtain ⟨z, hz, hU, hZ⟩ := hzU
    exact rootedInteger_of_shallow_two hG hLeaf O u v huv z hz hv hOther hU hZ
  by_cases hzV : O.ShallowAt v.val.val
  · obtain ⟨z, hz, hV, hZ⟩ := hzV
    exact rootedInteger_of_shallow_two hG hLeaf O v u huv.symm z hz hu
      (fun b hbV hbU => hOther b hbU hbV) hV hZ
  exact hDeep V G hG g p hLeaf O u v huv hu hv hOther hzU hzV

end Lax902677Proofs

end
