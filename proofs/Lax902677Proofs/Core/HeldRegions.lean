import Lax902677Proofs.Core.ForestCut

/-! Held forests stop at a previously assigned boundary vertex. Their
complement can be processed one layer at a time. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

def heldRegion (fixed starts : Finset V) : Set V :=
  {v | ∃ j ≤ P.depth v, P.ancestor j v ∈ starts ∧ ∀ i ≤ j, P.ancestor i v ∉ fixed}

theorem held_avoids_fixed {fixed starts : Finset V} {v : V}
    (hv : v ∈ P.heldRegion fixed starts) : v ∉ fixed := by
  obtain ⟨j,hj,hs,hn⟩ := hv
  exact hn 0 (Nat.zero_le j)

theorem held_not_fixed_start {fixed starts : Finset V} {v : V}
    (hs : v ∈ starts) (hf : v ∉ fixed) : v ∈ P.heldRegion fixed starts :=
  ⟨0,Nat.zero_le _,hs,by rintro i hi; obtain rfl := Nat.eq_zero_of_le_zero hi; exact hf⟩

theorem held_parent_or_start {fixed starts : Finset V} {v : V}
    (hv : v ∈ P.heldRegion fixed starts) :
    v ∈ starts ∨ P.parent v ∈ P.heldRegion fixed starts := by
  obtain ⟨j,hj,hs,hn⟩ := hv
  cases j with
  | zero => exact Or.inl hs
  | succ j =>
    have hPos : 0 < P.depth v := by omega
    have hD := P.parent_depth v hPos
    refine Or.inr ⟨j,by omega,?_,?_⟩
    · rw [P.ancestor_parent]
      exact hs
    · intro i hi
      rw [P.ancestor_parent]
      exact hn _ (by omega)

theorem parent_held_of_not_fixed {fixed starts : Finset V} {v : V}
    (hv : v ∉ fixed) (hPos : 0 < P.depth v) (hp : P.parent v ∈ P.heldRegion fixed starts) :
    v ∈ P.heldRegion fixed starts := by
  obtain ⟨j,hj,hs,hn⟩ := hp
  have hDepth := P.parent_depth v hPos
  refine ⟨j+1,by omega,P.ancestor_parent j v ▸ hs,?_⟩
  intro i hi
  cases i with
  | zero => exact hv
  | succ i =>
    rw [← P.ancestor_parent]
    exact hn i (by omega)

theorem not_held_parent {fixed starts : Finset V} {v : V}
    (hv : v ∉ fixed) (hPos : 0 < P.depth v) (h : v ∉ P.heldRegion fixed starts) :
    P.parent v ∉ P.heldRegion fixed starts :=
  fun hp => h (P.parent_held_of_not_fixed hv hPos hp)

theorem heldRegion_subset {fixed starts : Finset V} {region : Set V}
    (hStarts : ∀ v ∈ starts, v ∈ region)
    (hStop : ∀ v, 0 < P.depth v → v ∉ fixed → P.parent v ∈ region → v ∈ region) :
    P.heldRegion fixed starts ⊆ region := by
  intro v hv
  obtain ⟨j,hj,hs,hn⟩ := hv
  induction j generalizing v with
  | zero => exact hStarts v hs
  | succ j ih =>
    have hPos : 0 < P.depth v := by omega
    have hD := P.parent_depth v hPos
    apply hStop v hPos (hn 0 (Nat.zero_le _))
    apply ih (by omega)
    · rwa [P.ancestor_parent]
    · intro i hi
      rw [P.ancestor_parent]
      exact hn _ (by omega)

theorem heldRegions_disjoint {fixed startsA startsB : Finset V} {A B : Set V}
    (hAB : Disjoint A B)
    (hA : ∀ v ∈ startsA, v ∈ A)
    (hB : ∀ v ∈ startsB, v ∈ B)
    (hStopA : ∀ v, 0 < P.depth v → v ∉ fixed → P.parent v ∈ A → v ∈ A)
    (hStopB : ∀ v, 0 < P.depth v → v ∉ fixed → P.parent v ∈ B → v ∈ B) :
    Disjoint (P.heldRegion fixed startsA) (P.heldRegion fixed startsB) :=
  hAB.mono (P.heldRegion_subset hA hStopA) (P.heldRegion_subset hB hStopB)

theorem heldRegion_union (fixed A B : Finset V) :
    P.heldRegion fixed (A ∪ B) = P.heldRegion fixed A ∪ P.heldRegion fixed B := by
  ext v
  constructor
  · rintro ⟨j,hj,hs,hn⟩
    exact (Finset.mem_union.mp hs).imp (fun h => ⟨j,hj,h,hn⟩) (fun h => ⟨j,hj,h,hn⟩)
  · rintro (⟨j,hj,hs,hn⟩ | ⟨j,hj,hs,hn⟩)
    · exact ⟨j,hj,Finset.mem_union_left _ hs,hn⟩
    · exact ⟨j,hj,Finset.mem_union_right _ hs,hn⟩

theorem heldRegion_fixed_extend {fixed next starts : Finset V}
    (hFixed : fixed ⊆ next)
    (hFresh : ∀ v ∈ P.heldRegion fixed starts, v ∉ next) :
    P.heldRegion next starts = P.heldRegion fixed starts := by
  ext v
  constructor
  · rintro ⟨j,hj,hS,hN⟩
    exact ⟨j,hj,hS,fun i hi h => hN i hi (hFixed h)⟩
  · rintro ⟨j,hj,hS,hN⟩
    have hCompose (i k : ℕ) : P.ancestor k (P.ancestor i v) = P.ancestor (i+k) v := by
      induction k with
      | zero => simp
      | succ k ih => rw [P.ancestor_succ,ih,Nat.add_succ,P.ancestor_succ]
    refine ⟨j,hj,hS,fun i hi => hFresh _ ?_⟩
    refine ⟨j-i,?_,?_,?_⟩
    · rw [P.depth_ancestor (hi.trans hj)]
      omega
    · rw [hCompose,show i+(j-i) = j by omega]
      exact hS
    · intro k hk
      rw [hCompose]
      exact hN _ (by omega)

theorem heldRegion_biUnion {ι : Type*} (fixed : Finset V) (pieces : Finset ι)
    (starts : ι → Finset V) {v : V} :
    v ∈ P.heldRegion fixed (pieces.biUnion starts) ↔
      ∃ a ∈ pieces, v ∈ P.heldRegion fixed (starts a) := by
  constructor
  · rintro ⟨j,hj,hS,hN⟩
    obtain ⟨a,ha,hA⟩ := Finset.mem_biUnion.mp hS
    exact ⟨a,ha,j,hj,hA,hN⟩
  · rintro ⟨a,ha,j,hj,hS,hN⟩
    exact ⟨j,hj,Finset.mem_biUnion.mpr ⟨a,ha,hS⟩,hN⟩

theorem ordinary_parent_earlier {D fixed starts : Finset V}
    (hg : P.root ∈ D) (hTrunkFixed : ∀ v ∈ D, v ∉ P.heldRegion fixed starts → v ∈ fixed)
    {v : V} (hv : v ∉ fixed) (hOrdinary : v ∉ P.heldRegion fixed starts) :
    P.parent v ∈ fixed ∨
      (P.parent v ∉ P.heldRegion fixed starts ∧ P.layer hg (P.parent v)+1 = P.layer hg v) := by
  by_cases hp : P.parent v ∈ fixed
  · exact Or.inl hp
  · have hTrunk : v ∉ D := fun h => hv (hTrunkFixed v h hOrdinary)
    have hPos : 0 < P.depth v := Nat.pos_of_ne_zero (fun h =>
      hTrunk ((P.eq_root v h).symm ▸ hg))
    exact Or.inr ⟨P.not_held_parent hv hPos hOrdinary,P.layer_parent hg hTrunk⟩

end Lax902677Proofs.Compact.ParentDepth
