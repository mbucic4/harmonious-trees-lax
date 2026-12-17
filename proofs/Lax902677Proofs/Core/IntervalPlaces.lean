import Lax902677Proofs.Core.ForestCut
import Mathlib.Tactic

/-! ## Trunk Splits -/

section

/-! The number of split points on the ordinary trunk is controlled by its
leaves and the distinguished vertices. -/

namespace Lax902677Proofs.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

def trunkChildren (D : Finset V) (v : V) : Finset V :=
  (D.erase P.root).filter (fun u => P.parent u = v)

def terminalVertices (D : Finset V) : Finset V :=
  D.filter (fun v => (P.trunkChildren D v).card = 0)

def branchingVertices (D : Finset V) : Finset V :=
  D.filter (fun v => 2 ≤ (P.trunkChildren D v).card)

def splitVertices (D H : Finset V) : Finset V :=
  H ∪ P.terminalVertices D ∪ P.branchingVertices D

theorem terminalVertices_trunk (H ends : Finset V) :
    P.terminalVertices (P.trunk H ends) = P.trunkLeaves H ends := by
  classical
  ext v
  simp only [terminalVertices,trunkLeaves,Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h u hu hd he
    have hne : u ≠ P.root := fun e => by simp [e,P.root_depth] at hd
    have hMem : u ∈ P.trunkChildren (P.trunk H ends) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hu⟩,he⟩
    exact (Finset.notMem_empty u) ((Finset.card_eq_zero.mp h) ▸ hMem)
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hIn,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨hne,hIn'⟩ := Finset.mem_erase.mp hIn
    have hd : 0 < P.depth u := Nat.pos_of_ne_zero (fun h => hne (P.eq_root u h))
    exact h u hIn' hd he

theorem trunkChildren_count (D : Finset V) (hg : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (∑ v ∈ D,(P.trunkChildren D v).card) + 1 = D.card := by
  simp only [trunkChildren]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hEq : (D.erase P.root).filter (fun v => P.parent v ∈ D) = D.erase P.root := by
    ext v
    refine Finset.mem_filter.trans (and_iff_left_of_imp (fun hv => ?_))
    obtain ⟨hne,hv'⟩ := Finset.mem_erase.mp hv
    exact hClosed v hv' (Nat.pos_of_ne_zero (fun h => hne (P.eq_root v h)))
  rw [hEq]
  exact Finset.card_erase_add_one hg

theorem branching_le_terminal (D : Finset V) (hg : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (P.branchingVertices D).card+1 ≤ (P.terminalVertices D).card := by
  classical
  let deg (v : V) := (P.trunkChildren D v).card
  let nonterminal := D.filter (fun v => 0 < deg v)
  let branching := D.filter (fun v => 2 ≤ deg v)
  have hCount : nonterminal.card+branching.card ≤ ∑ v ∈ D,deg v := calc
    _ = ∑ v ∈ D, ((if 0 < deg v then (1:ℕ) else 0)+(if 2 ≤ deg v then (1:ℕ) else 0)) := by
      simp [Finset.sum_add_distrib, nonterminal, branching]
    _ ≤ _ := Finset.sum_le_sum (by
      intro v _
      split_ifs <;> omega)
  have hPartition : nonterminal.card+(P.terminalVertices D).card = D.card := by
    simpa only [nonterminal,terminalVertices,deg,not_lt,Nat.le_zero] using
      Finset.card_filter_add_card_filter_not (s := D) (p := fun v => 0 < deg v)
  have hDeg := P.trunkChildren_count D hg hClosed
  change (∑ v ∈ D,deg v)+1 = D.card at hDeg
  change branching.card+1 ≤ _
  omega

theorem splitVertices_card (D H : Finset V) (hg : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (P.splitVertices D H).card ≤ H.card+2*(P.terminalVertices D).card := by
  have hBranch := P.branching_le_terminal D hg hClosed
  have h₁ := Finset.card_union_le H (P.terminalVertices D)
  have h₂ := Finset.card_union_le (H ∪ P.terminalVertices D) (P.branchingVertices D)
  unfold splitVertices
  omega

theorem single_trunk_child_of_not_split {D H : Finset V} {v : V} (hv : v ∈ D)
    (h : v ∉ P.splitVertices D H) : (P.trunkChildren D v).card = 1 := by
  have hTerminal : (P.trunkChildren D v).card ≠ 0 := fun he =>
    h (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,he⟩)))
  have hBranch : ¬ 2 ≤ (P.trunkChildren D v).card := fun he =>
    h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,he⟩))
  omega

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Trunk Runs -/

section

/-! Split an ancestor-closed trunk into maximal linear paths. The sets in
the partition represent edges by their child endpoints. -/

namespace Lax902677Proofs.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {D H : Finset V}

theorem depth_lt_card (v : V) : P.depth v < Fintype.card V := by
  have h := Finset.card_le_univ (P.segment (P.depth v) v)
  rw [P.segment_card le_rfl] at h
  omega

noncomputable def runLength (hRoot : P.root ∈ P.splitVertices D H) (v : V) : ℕ :=
  P.layer hRoot (P.parent v)+1

noncomputable def run (hRoot : P.root ∈ P.splitVertices D H) (v : V) : Finset V :=
  (Finset.range (P.runLength hRoot v)).image (fun j => P.ancestor j v)

theorem runLength_le_depth (hRoot : P.root ∈ P.splitVertices D H) {v : V}
    (hDepth : 0 < P.depth v) : P.runLength hRoot v ≤ P.depth v := by
  have hLast : P.ancestor (P.depth (P.parent v)) (P.parent v) ∈ P.splitVertices D H := by
    rw [P.ancestor_root]
    exact hRoot
  have hLe := P.layer_le hRoot hLast
  have hParent := P.parent_depth v hDepth
  unfold runLength
  omega

theorem run_last_split (hRoot : P.root ∈ P.splitVertices D H) (v : V) :
    P.ancestor (P.runLength hRoot v) v ∈ P.splitVertices D H := by
  rw [runLength,← P.ancestor_parent]
  exact P.layer_spec hRoot (P.parent v)

theorem run_interior_not_split (hRoot : P.root ∈ P.splitVertices D H) {v : V} {j : ℕ}
    (hj : j < P.runLength hRoot v) (hPos : 0 < j) :
    P.ancestor j v ∉ P.splitVertices D H := by
  intro he
  have heq : j-1+1 = j := by omega
  have h : P.ancestor (j-1) (P.parent v) ∈ P.splitVertices D H := by
    rw [P.ancestor_parent,heq]
    exact he
  have hLe := P.layer_le hRoot h
  unfold runLength at hj
  omega

theorem run_subset (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v : V} (hv : v ∈ D.erase P.root) : P.run hRoot v ⊆ D.erase P.root := by
  obtain ⟨hne,hvD⟩ := Finset.mem_erase.mp hv
  have hDepth := Nat.pos_of_ne_zero (fun h => hne (P.eq_root v h))
  have hBound := P.runLength_le_depth hRoot hDepth
  intro u hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
  have hj' := Finset.mem_range.mp hj
  have hDep := P.depth_ancestor (show j ≤ P.depth v by omega)
  refine Finset.mem_erase.mpr ⟨?_,P.ancestor_closed hClosed hvD (by omega)⟩
  intro he
  rw [he,P.root_depth] at hDep
  omega

theorem run_card (hRoot : P.root ∈ P.splitVertices D H) {v : V} (hv : 0 < P.depth v) :
    (P.run hRoot v).card = P.runLength hRoot v := by
  have hb := P.runLength_le_depth hRoot hv
  rw [run,Finset.card_image_of_injOn,Finset.card_range]
  intro j hj k hk he
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  have h := congrArg P.depth he
  rw [P.depth_ancestor (show j ≤ P.depth v by omega),P.depth_ancestor (show k ≤ P.depth v by omega)] at h
  omega

private theorem run_same_endpoint (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v w : V} (hv : v ∈ D.erase P.root) (hw : w ∈ D.erase P.root)
    (hvS : v ∈ P.splitVertices D H) (hwS : w ∈ P.splitVertices D H)
    {j k : ℕ} (hj : j < P.runLength hRoot v) (hk : k < P.runLength hRoot w)
    (he : P.ancestor j v = P.ancestor k w) : v = w := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact he
    | succ k =>
      exact (P.run_interior_not_split hRoot hk (by omega) (he ▸ hvS)).elim
  | succ j ih =>
    cases k with
    | zero =>
      exact (P.run_interior_not_split hRoot hj (by omega) (he.symm ▸ hwS)).elim
    | succ k =>
      have hLeft : P.ancestor j v ∈ D.erase P.root :=
        P.run_subset hRoot hClosed hv (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
      have hRight : P.ancestor k w ∈ D.erase P.root :=
        P.run_subset hRoot hClosed hw (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩)
      have hMid : P.ancestor (j+1) v ∈ D :=
        Finset.mem_of_mem_erase (P.run_subset hRoot hClosed hv
          (Finset.mem_image.mpr ⟨j+1,Finset.mem_range.mpr hj,rfl⟩))
      have hUnique := P.single_trunk_child_of_not_split hMid
        (P.run_interior_not_split hRoot hj (by omega))
      have hL : P.ancestor j v ∈ P.trunkChildren D (P.ancestor (j+1) v) :=
        Finset.mem_filter.mpr ⟨hLeft,(P.ancestor_succ j v).symm⟩
      have hR : P.ancestor k w ∈ P.trunkChildren D (P.ancestor (j+1) v) :=
        Finset.mem_filter.mpr ⟨hRight,(P.ancestor_succ k w).symm.trans he.symm⟩
      exact ih (by omega) (by omega) (Finset.card_le_one.mp (by omega : _) _ hL _ hR)

theorem run_covers (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v : V} (hv : v ∈ D.erase P.root) :
    ∃ w ∈ D.erase P.root, w ∈ P.splitVertices D H ∧ v ∈ P.run hRoot w := by
  classical
  by_cases hs : v ∈ P.splitVertices D H
  · exact ⟨v,hv,hs,Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by simp [runLength]),rfl⟩⟩
  · have hUnique := P.single_trunk_child_of_not_split (Finset.mem_of_mem_erase hv) hs
    obtain ⟨child,hChild⟩ := Finset.card_pos.mp (by omega : 0 < (P.trunkChildren D v).card)
    obtain ⟨hIn,hPar⟩ := Finset.mem_filter.mp hChild
    obtain ⟨w,hw,hSplit,hPath⟩ := run_covers hRoot hClosed hIn
    obtain ⟨i,hi,hStep⟩ := Finset.mem_image.mp hPath
    have hi' := Finset.mem_range.mp hi
    have he : P.ancestor (i+1) w = v := (P.ancestor_succ i w).trans ((congrArg P.parent hStep).trans hPar)
    have hlt : i+1 < P.runLength hRoot w := by
      by_contra! hge
      have hEq : i+1 = P.runLength hRoot w := by omega
      exact hs ((hEq ▸ he) ▸ P.run_last_split hRoot w)
    exact ⟨w,hw,hSplit,Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr hlt,he⟩⟩
termination_by Fintype.card V-P.depth v
decreasing_by
  have hDepth := P.parent_depth child
    (Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hIn).1 (P.eq_root child h)))
  have h := P.depth_lt_card child
  rw [hPar] at hDepth
  omega

theorem run_partition (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    let ends := (D.erase P.root).filter (fun v => v ∈ P.splitVertices D H)
    ends.biUnion (P.run hRoot) = D.erase P.root ∧
      (ends : Set V).PairwiseDisjoint (P.run hRoot) := by
  intro ends
  constructor
  · ext v
    constructor
    · intro hv
      obtain ⟨w,hw,hv'⟩ := Finset.mem_biUnion.mp hv
      exact P.run_subset hRoot hClosed (Finset.mem_filter.mp hw).1 hv'
    · intro hv
      obtain ⟨w,hw,hs,hr⟩ := P.run_covers hRoot hClosed hv
      exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hs⟩,hr⟩
  · intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hu
    obtain ⟨k,hk,he'⟩ := Finset.mem_image.mp hu'
    obtain ⟨hv',hvS⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw',hwS⟩ := Finset.mem_filter.mp hw
    exact hne (P.run_same_endpoint hRoot hClosed hv' hw' hvS hwS
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) (he.trans he'.symm))

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Path Places -/

section

/-! Locate twenty-four-edge places on the long split paths. -/

namespace Lax902677Proofs.Compact

def placeStart (i : ℕ) : ℕ := 54+150*i

def placeEnd (i : ℕ) : ℕ := placeStart i+24

theorem place_bounds {r i : ℕ} (hi : i < r/150) :
    54 ≤ placeStart i ∧ placeEnd i = placeStart i+24 ∧ placeEnd i+54 ≤ r := by
  have h := Nat.div_mul_le_self r 150
  refine ⟨?_,rfl,?_⟩ <;> simp only [placeEnd,placeStart] <;> omega

theorem place_gap {i j : ℕ} (h : i < j) : placeEnd i+54 ≤ placeStart j := by
  simp only [placeEnd,placeStart]
  omega

private theorem one_path_budget (r : ℕ) : r ≤ 150*(r/150)+149 := by
  have hd := Nat.mod_add_div r 150
  have hm := Nat.mod_lt r (by decide : 0 < 150)
  omega

theorem long_path_places_count (lengths : List ℕ) :
    lengths.sum ≤ 150*(lengths.map (· / 150)).sum+149*lengths.length := by
  induction lengths with
  | nil => simp
  | cons r rs ih =>
    have hr := one_path_budget r
    simp only [List.sum_cons,List.map_cons,List.length_cons]
    omega

theorem short_path_edges_count (lengths : List ℕ) :
    (lengths.filter (· < 54)).sum ≤ 53*lengths.length := by
  induction lengths with
  | nil => simp
  | cons r rest ih =>
    by_cases h : r < 54 <;> simp [h] <;> omega

end Lax902677Proofs.Compact

end

/-! ## Window Cuts -/

section

/-! On one long trunk path, measure distance upwards from its lower
split vertex. Each gap runs from zero or a window's upper endpoint
to the next window's lower endpoint or to the upper split vertex. -/

namespace Lax902677Proofs.Compact

structure WindowCuts (r : ℕ) where
  cuts : Finset (ℕ × ℕ)
  large : 54 ≤ r
  bounds : ∀ s ∈ cuts, 54 ≤ s.1 ∧ s.1 < s.2 ∧ s.2+54 ≤ r
  separated : ∀ s ∈ cuts, ∀ t ∈ cuts, s ≠ t → s.2+54 ≤ t.1 ∨ t.2+54 ≤ s.1

namespace WindowCuts

variable {r : ℕ} (W : WindowCuts r)

def lower := insert 0 (W.cuts.image Prod.snd)
def upper := insert r (W.cuts.image Prod.fst)
def options (l : ℕ) := W.upper.filter (l < ·)

theorem mem_lower {l : ℕ} : l ∈ W.lower ↔ l = 0 ∨ ∃ s ∈ W.cuts, s.2 = l := by
  simp only [lower,Finset.mem_insert,Finset.mem_image]

theorem mem_upper {u : ℕ} : u ∈ W.upper ↔ u = r ∨ ∃ s ∈ W.cuts, s.1 = u := by
  simp only [upper,Finset.mem_insert,Finset.mem_image]

theorem lower_bound {l : ℕ} (h : l ∈ W.lower) : l+54 ≤ r := by
  rcases W.mem_lower.mp h with rfl|⟨s,hs,rfl⟩
  · exact W.large
  · exact (W.bounds s hs).2.2

theorem nonempty (l : W.lower) : (W.options l.val).Nonempty :=
  ⟨r,Finset.mem_filter.mpr ⟨W.mem_upper.mpr (.inl rfl),by have := W.lower_bound l.property; omega⟩⟩

def next (l : W.lower) := (W.options l.val).min' (W.nonempty l)

theorem next_mem (l : W.lower) : W.next l ∈ W.upper ∧ l.val < W.next l :=
  Finset.mem_filter.mp (Finset.min'_mem _ (W.nonempty l))

theorem next_le (l : W.lower) {u} (hu : u ∈ W.upper) (hlt : l.val < u) : W.next l ≤ u :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu,hlt⟩)

theorem next_bounds (l : W.lower) : l.val+54 ≤ W.next l ∧ W.next l ≤ r := by
  obtain ⟨hu,hlt⟩ := W.next_mem l
  refine ⟨?_,W.next_le l (W.mem_upper.mpr (.inl rfl)) (by have := W.lower_bound l.property; omega)⟩
  rcases W.mem_upper.mp hu with he|⟨s,hs,he⟩
  · rw [he]; exact W.lower_bound l.property
  have h := W.bounds s hs
  rcases W.mem_lower.mp l.property with hl|⟨t,ht,hl⟩
  · omega
  have h' := W.bounds t ht
  have hn : s ≠ t := by intro e; subst t; omega
  have := W.separated s hs t ht hn
  omega

theorem outside (l : W.lower) {s} (hs : s ∈ W.cuts) :
    s.2 ≤ l.val ∨ W.next l ≤ s.1 := by
  by_cases h : l.val < s.1
  · exact .inr (W.next_le l (W.mem_upper.mpr (.inr ⟨s,hs,rfl⟩)) h)
  have hb := W.bounds s hs
  rcases W.mem_lower.mp l.property with hl|⟨t,ht,hl⟩
  · omega
  by_cases he : s = t
  · subst t; omega
  have ht' := W.bounds t ht
  have := W.separated s hs t ht he
  omega

theorem ordered {l m : W.lower} (h : l.val < m.val) : W.next l < m.val := by
  rcases W.mem_lower.mp m.property with hm|⟨s,hs,hm⟩
  · omega
  have := W.outside l hs
  have := W.bounds s hs
  omega

theorem gap_avoids (l : W.lower) {i} (h : l.val < i) (h' : i < W.next l) :
    ∀ s ∈ W.cuts, i ∉ Finset.Icc s.1 s.2 := by
  intro s hs hi
  have := Finset.mem_Icc.mp hi
  have := W.outside l hs
  omega

theorem covers {i} (hi : i < r) :
    (∃ s ∈ W.cuts, i ∈ Finset.Icc s.1 s.2) ∨ ∃ l : W.lower, l.val ≤ i ∧ i < W.next l := by
  classical
  by_cases h : ∃ s ∈ W.cuts, i ∈ Finset.Icc s.1 s.2
  · exact Or.inl h
  let S := W.lower.filter (· ≤ i)
  have hS : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨W.mem_lower.mpr (.inl rfl),Nat.zero_le _⟩⟩
  obtain ⟨hl,hli⟩ := Finset.mem_filter.mp (show S.max' hS ∈ W.lower.filter (· ≤ i) from Finset.max'_mem S hS)
  let l : W.lower := ⟨S.max' hS,hl⟩
  refine Or.inr ⟨l,hli,?_⟩
  by_contra! he
  obtain ⟨hU,hlt⟩ := W.next_mem l
  rcases W.mem_upper.mp hU with hu|⟨s,hs,hu⟩
  · omega
  have hb := W.bounds s hs
  have hSi : s.2 < i := by
    by_contra! hn
    exact h ⟨s,hs,Finset.mem_Icc.mpr ⟨by omega,hn⟩⟩
  have hsm : s.2 ∈ S := Finset.mem_filter.mpr ⟨W.mem_lower.mpr (.inr ⟨s,hs,rfl⟩),hSi.le⟩
  have hMax : s.2 ≤ l.val := Finset.le_max' _ _ hsm
  omega

end WindowCuts
end Lax902677Proofs.Compact

end

/-! ## Trunk Places -/

section

/-! Turn the numerical place budget into disjoint paths in the trunk. -/

namespace Lax902677Proofs.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {D H : Finset V}

def runEnds (D H : Finset V) : Finset V :=
  (D.erase P.root).filter (fun v => v ∈ P.splitVertices D H)

noncomputable def pathPlaces (hRoot : P.root ∈ P.splitVertices D H) : Finset (V × ℕ) :=
  Finset.univ.product (Finset.range (Fintype.card V)) |>.filter (fun s =>
    s.1 ∈ P.runEnds D H ∧ s.2 < P.runLength hRoot s.1/150)

def placeVertices (s : V × ℕ) : Finset V :=
  (Finset.Icc (placeStart s.2) (placeEnd s.2)).image (fun i => P.ancestor i s.1)

theorem place_mem_run (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : P.placeVertices s ⊆ P.run hRoot s.1 := by
  have hi := (Finset.mem_filter.mp hs).2.2
  have hEnd := (place_bounds hi).2.2
  intro v hv
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by
    have h := (Finset.mem_Icc.mp hj).2
    omega),he⟩

theorem place_has_25_vertices (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : (P.placeVertices s).card = 25 := by
  have hEndPoint := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
  have hDepth : 0 < P.depth s.1 :=
    Nat.pos_of_ne_zero (fun e => (Finset.mem_erase.mp hEndPoint).1 (P.eq_root s.1 e))
  have hBound := P.runLength_le_depth hRoot hDepth
  have hEnd := (place_bounds (Finset.mem_filter.mp hs).2.2).2.2
  rw [placeVertices,Finset.card_image_of_injOn,Nat.card_Icc]
  · have he : placeEnd s.2 = placeStart s.2+24 := rfl
    omega
  · intro i hi j hj he
    have hi' := (Finset.mem_Icc.mp hi).2
    have hj' := (Finset.mem_Icc.mp hj).2
    have h := congrArg P.depth he
    rw [P.depth_ancestor (show i ≤ P.depth s.1 by omega),
      P.depth_ancestor (show j ≤ P.depth s.1 by omega)] at h
    omega

theorem place_disjoint_of_ne (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (P.pathPlaces hRoot : Set (V × ℕ)).PairwiseDisjoint P.placeVertices := by
  rintro ⟨v,i⟩ hs ⟨w,j⟩ ht he
  by_cases hvw : v = w
  · subst w
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hEndPoint := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
    have hDepth : 0 < P.depth v :=
      Nat.pos_of_ne_zero (fun e => (Finset.mem_erase.mp hEndPoint).1 (P.eq_root v e))
    have hBound := P.runLength_le_depth hRoot hDepth
    have hUpperI : placeEnd i+54 ≤ P.runLength hRoot v :=
      (place_bounds (Finset.mem_filter.mp hs).2.2).2.2
    have hUpperJ : placeEnd j+54 ≤ P.runLength hRoot v :=
      (place_bounds (Finset.mem_filter.mp ht).2.2).2.2
    obtain ⟨k,hk,hk'⟩ := Finset.mem_image.mp hu
    obtain ⟨l,hl,hl'⟩ := Finset.mem_image.mp hv
    have hkRange : placeStart i ≤ k ∧ k ≤ placeEnd i := Finset.mem_Icc.mp hk
    have hlRange : placeStart j ≤ l ∧ l ≤ placeEnd j := Finset.mem_Icc.mp hl
    change P.ancestor k v = u at hk'
    change P.ancestor l v = u at hl'
    have hDepthEq := congrArg P.depth (hk'.trans hl'.symm)
    rw [P.depth_ancestor (show k ≤ P.depth v by omega),
      P.depth_ancestor (show l ≤ P.depth v by omega)] at hDepthEq
    have hkl : k = l := by omega
    subst l
    have hi : i ≠ j := fun h => he (by subst j; rfl)
    rcases lt_or_gt_of_ne hi with h | h
    · have := place_gap h
      omega
    · have := place_gap h
      omega
  · have hPartition := (P.run_partition hRoot hClosed).2
    exact Disjoint.mono (P.place_mem_run hRoot hs) (P.place_mem_run hRoot ht)
      (hPartition (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1 hvw)

theorem place_avoids_split (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : Disjoint (P.placeVertices s) (P.splitVertices D H) := by
  apply Finset.disjoint_left.mpr
  intro v hv hh
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have hi := (Finset.mem_filter.mp hs).2.2
  have hEnd := (place_bounds hi).2.2
  have hPos := (place_bounds hi).1
  have hJ := Finset.mem_Icc.mp hj
  exact P.run_interior_not_split hRoot (by omega) (by omega) hh

theorem pathPlaces_count (hRoot : P.root ∈ P.splitVertices D H) :
    (P.pathPlaces hRoot).card =
      ∑ v ∈ P.runEnds D H, P.runLength hRoot v/150 := by
  have hFilter : (P.pathPlaces hRoot).filter (fun s => s.1 ∈ P.runEnds D H) =
      P.pathPlaces hRoot := by
    ext s
    exact Finset.mem_filter.trans (and_iff_left_of_imp fun hs => (Finset.mem_filter.mp hs).2.1)
  rw [← hFilter,← Finset.sum_card_fiberwise_eq_card_filter
    (P.pathPlaces hRoot) (P.runEnds D H) Prod.fst]
  apply Finset.sum_congr rfl
  intro v hv
  have hDepth : 0 < P.depth v := Nat.pos_of_ne_zero fun e =>
    (Finset.mem_erase.mp ((Finset.mem_filter.mp hv).1)).1 (P.eq_root v e)
  have hLen := P.runLength_le_depth hRoot hDepth
  have hMax := P.depth_lt_card v
  have hFibre :
      (P.pathPlaces hRoot).filter (fun s => s.1 = v) =
        {v} ×ˢ Finset.range (P.runLength hRoot v/150) := by
    ext ⟨w,i⟩
    simp only [pathPlaces,Finset.mem_filter,Finset.mem_product,
      Finset.mem_singleton,Finset.mem_range]
    constructor
    · rintro ⟨⟨_,_,hi⟩,rfl⟩
      exact ⟨rfl,hi⟩
    · rintro ⟨he,hi⟩
      subst w
      have hHalf := Nat.div_le_self (P.runLength hRoot v) 150
      have hiCard : i < Fintype.card V := by omega
      refine ⟨⟨?_,hv,hi⟩,rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hiCard⟩
  rw [hFibre,Finset.card_product,Finset.card_singleton,Finset.card_range,one_mul]

theorem pathPlaces_cover_count (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (D.erase P.root).card ≤
      150*(P.pathPlaces hRoot).card+149*(P.runEnds D H).card := by
  have ⟨hCover,hDisjoint⟩ := P.run_partition hRoot hClosed
  change ((P.runEnds D H).biUnion (P.run hRoot)) = D.erase P.root at hCover
  change (P.runEnds D H : Set V).PairwiseDisjoint (P.run hRoot) at hDisjoint
  rw [← hCover,Finset.card_biUnion hDisjoint,P.pathPlaces_count hRoot]
  calc
    _ = ∑ v ∈ P.runEnds D H, P.runLength hRoot v := by
      apply Finset.sum_congr rfl
      intro v hv
      exact P.run_card hRoot (Nat.pos_of_ne_zero fun e =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 (P.eq_root v e))
    _ ≤ ∑ v ∈ P.runEnds D H, (150*(P.runLength hRoot v/150)+149) := by
      apply Finset.sum_le_sum
      intro v _
      have h := long_path_places_count [P.runLength hRoot v]
      simpa using h
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp [Nat.mul_comm]

def orderedPlace (s : V × ℕ) : List V :=
  List.ofFn (fun j : Fin 25 => P.ancestor (placeEnd s.2-j.val) s.1)

@[simp] theorem orderedPlace_length (s : V × ℕ) : (P.orderedPlace s).length = 25 := by
  simp [orderedPlace]

theorem orderedPlace_chain (s : V × ℕ) :
    (P.orderedPlace s).IsChain (fun u v => P.parent v = u) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [orderedPlace,List.getElem_ofFn]
  have hEnd : placeEnd s.2 = placeStart s.2+24 := rfl
  have hi' : i+1 < 25 := by simpa using hi
  have he : placeEnd s.2-(i+1)+1 = placeEnd s.2-i := by omega
  rw [← P.ancestor_succ,he]

theorem orderedPlace_mem {s : V × ℕ} {v : V} :
    v ∈ P.orderedPlace s ↔ v ∈ P.placeVertices s := by
  rw [orderedPlace,placeVertices,List.mem_ofFn,Finset.mem_image]
  have hEnd : placeEnd s.2 = placeStart s.2+24 := rfl
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨placeEnd s.2-j.val,Finset.mem_Icc.mpr ⟨by have := j.isLt; omega,by omega⟩,hj⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hLo,hHi⟩ := Finset.mem_Icc.mp hk
    let j : Fin 25 := ⟨placeEnd s.2-k,by omega⟩
    refine ⟨j,?_⟩
    have he : placeEnd s.2-j.val = k := by dsimp [j]; omega
    rw [he]

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Interval Places -/

section

/-! A chosen 24-edge place is either bare in its interior or supplies a
three-edge segment with a side branch. -/

namespace Lax902677Proofs.Compact

variable {V : Type*}

structure PathPlace (parent : V → V) where
  vertex : Fin 25 → V
  injective : Function.Injective vertex
  step : ∀ i : Fin 24, parent (vertex i.succ) = vertex i.castSucc

namespace PathPlace

variable {parent : V → V} (P : PathPlace parent)

def atPos (i : ℕ) : V := P.vertex ⟨i % 25,Nat.mod_lt i (by decide)⟩

theorem adjacent_positions {i : ℕ} (h : i+1 < 25) :
    parent (P.atPos (i+1)) = P.atPos i := by
  have hi : i < 24 := by omega
  have hP := P.step ⟨i,hi⟩
  change parent (P.vertex ⟨i+1,h⟩) = P.vertex ⟨i,by omega⟩ at hP
  simpa only [atPos,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show i < 25 by omega)] using hP

structure Bare where
  no_side_child : ∀ i, 2 ≤ i → i ≤ 23 → ∀ w, parent w = P.atPos i → w = P.atPos (i+1)

structure Side where
  second : ℕ
  lower_bound : 2 ≤ second
  upper_bound : second ≤ 23
  witness : V
  witness_parent : parent witness = P.atPos second
  witness_off : witness ≠ P.atPos (second+1)

theorem bare_or_side : Nonempty P.Bare ∨ Nonempty P.Side := by
  classical
  by_cases h : ∀ i, 2 ≤ i → i ≤ 23 → ∀ w, parent w = P.atPos i → w = P.atPos (i+1)
  · exact Or.inl ⟨⟨h⟩⟩
  · push Not at h
    obtain ⟨i,hi,h'i,w,hw,h'w⟩ := h
    exact Or.inr ⟨⟨i,hi,h'i,w,hw,h'w⟩⟩

theorem Side.segment {P : PathPlace parent} (S : P.Side) :
    parent (P.atPos (S.second-1)) = P.atPos (S.second-2) ∧
    parent (P.atPos S.second) = P.atPos (S.second-1) ∧
    parent (P.atPos (S.second+1)) = P.atPos S.second := by
  have hLo := S.lower_bound
  have hHi := S.upper_bound
  refine ⟨?_,?_,P.adjacent_positions (by omega)⟩
  · have h := P.adjacent_positions (i := S.second-2) (by omega)
    rwa [show S.second-2+1 = S.second-1 by omega] at h
  · have h := P.adjacent_positions (i := S.second-1) (by omega)
    rwa [show S.second-1+1 = S.second by omega] at h

def middleVertices (start : ℕ) : List V :=
  (List.range 10).map (fun i => P.atPos (start+i+1))

theorem middleVertices_chain {start : ℕ} (hEnd : start+11 < 25) :
    (P.atPos start :: P.middleVertices start ++ [P.atPos (start+11)]).IsChain
      (fun a b => parent b = a) := by
  have hList : P.atPos start :: P.middleVertices start ++ [P.atPos (start+11)] =
      (List.range 12).map (fun i => P.atPos (start+i)) := by
    unfold middleVertices
    have hR : List.range 12 = 0 :: (List.range 10).map (fun i => i+1) ++ [11] := by decide
    rw [hR]
    simp [List.map_map,Function.comp_def,Nat.add_assoc]
  rw [hList,List.isChain_iff_getElem]
  intro i hi
  have hi' : i+1 < 12 := by simpa using hi
  simp only [List.getElem_map,List.getElem_range]
  rw [← Nat.add_assoc]
  exact P.adjacent_positions (by omega)

theorem bare_middle_edge : parent (P.atPos 13) = P.atPos 12 := P.adjacent_positions (by decide)

theorem bare_first_gap :
    (P.atPos 1 :: P.middleVertices 1 ++ [P.atPos 12]).IsChain
      (fun a b => parent b = a) := P.middleVertices_chain (by decide)

theorem bare_second_gap :
    (P.atPos 13 :: P.middleVertices 13 ++ [P.atPos 24]).IsChain
      (fun a b => parent b = a) := P.middleVertices_chain (by decide)

end PathPlace

namespace ParentDepth

variable [Fintype V] [DecidableEq V] (P : ParentDepth V) {D H : Finset V}

noncomputable def concretePlace (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : PathPlace P.parent := by
  let vertex (j : Fin 25) := P.ancestor (placeEnd s.2-j.val) s.1
  have hEndPoint := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
  have hDepth : 0 < P.depth s.1 :=
    Nat.pos_of_ne_zero (fun e => (Finset.mem_erase.mp hEndPoint).1 (P.eq_root s.1 e))
  have hBound := P.runLength_le_depth hRoot hDepth
  have hEnd := (place_bounds (Finset.mem_filter.mp hs).2.2).2.2
  have hGap : placeEnd s.2 = placeStart s.2+24 := rfl
  refine ⟨vertex,?_,?_⟩
  · intro i j h
    have hI : placeEnd s.2-i.val ≤ P.depth s.1 := by omega
    have hJ : placeEnd s.2-j.val ≤ P.depth s.1 := by omega
    have he := congrArg P.depth h
    change P.depth (P.ancestor _ _) = P.depth (P.ancestor _ _) at he
    rw [P.depth_ancestor hI,P.depth_ancestor hJ] at he
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  · intro i
    change P.parent (P.ancestor (placeEnd s.2-(i.val+1)) s.1) =
      P.ancestor (placeEnd s.2-i.val) s.1
    have hi := i.isLt
    rw [← P.ancestor_succ,show placeEnd s.2-(i.val+1)+1 = placeEnd s.2-i.val by omega]

end ParentDepth

end Lax902677Proofs.Compact

end
