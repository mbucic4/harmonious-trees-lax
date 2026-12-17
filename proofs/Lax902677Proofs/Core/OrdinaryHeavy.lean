import Lax902677Proofs.BoundedSkeletonGraph
import Lax902677Proofs.Core.ForestCut
import Lax902677Proofs.Core.HubProfile
import Lax902677Proofs.Core.OrdinaryBudget

/-! ## Layer Counts -/

section

/-! A dominant layer expressed directly in terms of the vertices of a
finite parent-depth trunk. -/

namespace Lax902677Proofs.Compact

open scoped BigOperators

theorem dominant_fibre {V : Type*} [Fintype V] (B seed layers : ℕ)
    (depth : V → ℕ) (hDepth : ∀ v, depth v < layers)
    (hSize : (B+1)^layers*seed < seed+Fintype.card V) :
    ∃ i < layers,
      B*(seed+(Finset.univ.filter (fun v => depth v < i)).card) ≤
        (Finset.univ.filter (fun v => depth v = i)).card := by
  classical
  let priorCount (i : ℕ) := (Finset.univ.filter fun v => depth v < i).card
  let fibre (i : ℕ) := (Finset.univ.filter fun v => depth v = i).card
  have hUpper : priorCount layers = Fintype.card V := by simp [priorCount,hDepth]
  have hZero : priorCount 0 = 0 := by simp [priorCount]
  have hStep (i : ℕ) : priorCount (i+1) = priorCount i+fibre i := by
    let lower := (Finset.univ : Finset V).filter (fun v => depth v < i)
    let equal := (Finset.univ : Finset V).filter (fun v => depth v = i)
    have hEq : (Finset.univ : Finset V).filter (fun v => depth v < i+1) = lower ∪ equal := by
      ext v
      simp only [lower,equal,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
      omega
    have hDis : Disjoint lower equal :=
      Finset.disjoint_left.mpr fun v h₁ h₂ =>
        (Finset.mem_filter.mp h₁).2.ne ((Finset.mem_filter.mp h₂).2)
    change ((Finset.univ : Finset V).filter _).card = lower.card+equal.card
    rw [hEq,Finset.card_union_of_disjoint hDis]
  by_contra! hNone
  have hNone' (i : ℕ) (hi : i < layers) : fibre i ≤ B*(seed+priorCount i) := (hNone i hi).le
  have hBound (i : ℕ) (hi : i ≤ layers) : seed+priorCount i ≤ (B+1)^i*seed := by
    induction i with
    | zero => simp [hZero]
    | succ i ih =>
      have hBound := ih (by omega)
      have hF := hNone' i (by omega)
      rw [hStep,pow_succ]
      calc
        _ ≤ B*(seed+priorCount i)+(seed+priorCount i) := by omega
        _ = (B+1)*(seed+priorCount i) := by ring
        _ ≤ (B+1)*((B+1)^i*seed) := Nat.mul_le_mul_left _ hBound
        _ = _ := by ring
  have h := hBound layers le_rfl
  rw [hUpper] at h
  exact (not_le_of_gt hSize) h

theorem exists_dominant_trunk_layer {V : Type*} [Fintype V] [DecidableEq V]
    (P : ParentDepth V) (B seed : ℕ) (H : Finset V) (hg : P.root ∈ H)
    (hSize : (B+1)^(B+1)*seed < seed+Fintype.card V) :
    ∃ (ends : Finset V) (i : ℕ), i ≤ B ∧
      (P.trunkLeaves H ends).card ≤ H.card+ends.card ∧
      (B+1)*ends.card ≤ (P.trunk H ends).card ∧
      let D := P.trunk H ends
      let hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
      (∀ v, P.layer hD v ≤ B) ∧
      B*(seed+(Finset.univ.filter (fun v => P.layer hD v < i)).card) ≤
        (Finset.univ.filter (fun v => P.layer hD v = i)).card := by
  obtain ⟨ends,_,hLeaves,hSizeTrunk,hPast⟩ := P.exists_ordinary_trunk B H hg
  let D := P.trunk H ends
  have hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
  have hDepth : ∀ v : V, P.layer hD v < B+1 := by
    intro v
    obtain ⟨i,hi,hm⟩ := hPast v
    exact Nat.lt_succ_of_le ((P.layer_le hD hm).trans hi)
  obtain ⟨i,hi,hL⟩ := dominant_fibre B seed (B+1) (P.layer hD) hDepth hSize
  exact ⟨ends,i,by omega,hLeaves,hSizeTrunk,fun v => Nat.le_of_lt_succ (hDepth v),hL⟩

end Lax902677Proofs.Compact

end

/-! ## Ordinary Seed -/

section

/-! Turn the failure of the reservoir's heavy-parent condition into
the seed size for the dominant ordinary layer. -/

namespace Lax902677Proofs.Compact

private theorem ordinaryDepth_ge_one : 1 ≤ ordinaryDepth := by decide

attribute [local irreducible] ordinaryDepth

def ordinaryDenominator : ℕ := (ordinaryDepth+1)^(ordinaryDepth+3)

theorem ordinaryDenominator_pos : 0 < ordinaryDenominator := by
  unfold ordinaryDenominator
  positivity

private theorem denominator_growth {D : ℕ} (hD : 1 ≤ D) :
    2*(D+1)^(D+1) ≤ (D+1)^(D+3) := by
  have h : 2 ≤ (D+1)^2 := by nlinarith
  calc
    _ = (D+1)^(D+1)*2 := Nat.mul_comm _ _
    _ ≤ (D+1)^(D+1)*(D+1)^2 := Nat.mul_le_mul_left _ h
    _ = (D+1)^((D+1)+2) := (pow_add _ _ _).symm
    _ = _ := by congr 2 <;> omega

theorem ordinaryDenominator_growth :
    2*(ordinaryDepth+1)^(ordinaryDepth+1) ≤ ordinaryDenominator :=
  denominator_growth (D := ordinaryDepth) ordinaryDepth_ge_one

theorem ordinary_seed_bounds {core heavy hubs distinguished : ℕ}
    (hCore : 2*ordinaryDenominator ≤ core)
    (hHeavy : 2*ordinaryDenominator*heavy < core)
    (hHubs : 2*ordinaryDenominator*hubs ≤ core)
    (hD : distinguished ≤ heavy+hubs) :
    let seed := core/ordinaryDenominator
    distinguished ≤ seed ∧
      (ordinaryDepth+1)^(ordinaryDepth+1)*seed < seed+core ∧
      core ≤ 2*ordinaryDenominator*seed := by
  intro seed
  let D := ordinaryDenominator
  have hPos : 0 < D := ordinaryDenominator_pos
  have hSeed : D*seed ≤ core := Nat.mul_div_le core D
  have hRem := Nat.mod_add_div core D
  have hMod := Nat.mod_lt core hPos
  have hCore' : 2*D ≤ core := hCore
  have hOrd : 2*(ordinaryDepth+1)^(ordinaryDepth+1) ≤ D := ordinaryDenominator_growth
  have hHeavy' : 2*D*heavy < core := hHeavy
  have hHubs' : 2*D*hubs ≤ core := hHubs
  have hD' : D*distinguished ≤ core := by
    have hM := Nat.mul_le_mul_left D hD
    rw [Nat.mul_add] at hM
    have hY : 2*D*heavy = 2*(D*heavy) := by ring
    have hZ : 2*D*hubs = 2*(D*hubs) := by ring
    rw [hY] at hHeavy'
    rw [hZ] at hHubs'
    omega
  refine ⟨?_,?_,?_⟩
  · change distinguished ≤ core/D
    apply (Nat.le_div_iff_mul_le hPos).mpr
    simpa [Nat.mul_comm] using hD'
  · have hP := (Nat.mul_le_mul_right seed hOrd).trans hSeed
    rw [Nat.mul_assoc] at hP
    have hCorePos : 0 < core := by omega
    have hLt : (ordinaryDepth+1)^(ordinaryDepth+1)*seed < core := by omega
    exact hLt.trans_le (Nat.le_add_left _ _)
  · change core ≤ 2*D*seed
    have hSeedPos : 1 ≤ seed := by
      change 1 ≤ core/D
      apply (Nat.le_div_iff_mul_le hPos).mpr
      omega
    have hLe := Nat.mul_le_mul_left D hSeedPos
    change D*1 ≤ D*seed at hLe
    rw [Nat.mul_one] at hLe
    change core % D + D*seed = core at hRem
    rw [Nat.mul_assoc]
    omega

theorem large_dominant_trunk_layer {V : Type*} [Fintype V] [DecidableEq V]
    (P : ParentDepth V) (H : Finset V) (hg : P.root ∈ H) {heavy hubs : ℕ}
    (hCore : 2*ordinaryDenominator ≤ Fintype.card V)
    (hHeavy : 2*ordinaryDenominator*heavy < Fintype.card V)
    (hHubs : 2*ordinaryDenominator*hubs ≤ Fintype.card V)
    (hD : H.card ≤ heavy+hubs) :
    ∃ (ends : Finset V) (i : ℕ), i ≤ ordinaryDepth ∧
      (P.trunkLeaves H ends).card ≤ H.card+ends.card ∧
      (ordinaryDepth+1)*ends.card ≤ (P.trunk H ends).card ∧
      let D := P.trunk H ends
      let hD : P.root ∈ D := P.terminals_in_trunk (Finset.mem_union_left _ hg)
      let t := (Finset.univ.filter (fun v => P.layer hD v = i)).card
      (∀ v, P.layer hD v ≤ ordinaryDepth) ∧
      ordinaryDepth*(H.card+(Finset.univ.filter (fun v => P.layer hD v < i)).card) ≤ t ∧
      Fintype.card V ≤ 2*ordinaryDenominator*t := by
  let seed := Fintype.card V/ordinaryDenominator
  obtain ⟨hSeed,hSize,hLarge⟩ := ordinary_seed_bounds hCore hHeavy hHubs hD
  obtain ⟨ends,i,hi,hLeaves,hTrunk,hRadius,hDom⟩ :=
    exists_dominant_trunk_layer P ordinaryDepth seed H hg hSize
  refine ⟨ends,i,hi,hLeaves,hTrunk,hRadius,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hSeed _)).trans hDom
  · have hSeed' := (Nat.mul_le_mul_right seed ordinaryDepth_ge_one).trans
      (le_trans (Nat.mul_le_mul_left ordinaryDepth (Nat.le_add_right _ _)) hDom)
    rw [Nat.one_mul] at hSeed'
    exact hLarge.trans (Nat.mul_le_mul_left _ hSeed')

end Lax902677Proofs.Compact

end

/-! ## Ordinary Heavy -/

section

/-! The complementary heavy-parent conditions in the ordinary and
reservoir branches. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (profile : HubProfile n G)

noncomputable def hubVertices (i : ℕ) : Finset (Fin (n i)) :=
  Finset.univ.map (profile.hubs i)

noncomputable def coreVertices (_profile : HubProfile n G) (i : ℕ) : Finset (Fin (n i)) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ skeletonVertices (G i))

noncomputable def nonhubParents (i : ℕ) : Finset (Fin (n i)) :=
  profile.coreVertices i \ profile.hubVertices i

noncomputable def heavy (i L : ℕ) : Finset (Fin (n i)) :=
  (profile.nonhubParents i).filter (fun v => L < leafNeighbourCount (G i) v)

def SmallHeavy (profile : HubProfile n G) : Prop :=
  ∃ L : ℕ, ∀ᶠ i in atTop,
    2*ordinaryDenominator*(profile.heavy i L).card < (profile.nonhubParents i).card

theorem heavy_below_reservoir_density (i L : ℕ) :
    ((profile.heavy i L).card : ℝ) <
        (1/((2*ordinaryDenominator : ℕ) : ℝ)) * (profile.nonhubParents i).card ↔
      2*ordinaryDenominator*(profile.heavy i L).card < (profile.nonhubParents i).card := by
  have hD : 0 < ((2*ordinaryDenominator : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) ordinaryDenominator_pos
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ hD,mul_comm]
  exact_mod_cast Iff.rfl

theorem not_smallHeavy_frequent_density (h : ¬profile.SmallHeavy) (L : ℕ) :
    ∃ᶠ i in atTop, (1/((2*ordinaryDenominator : ℕ) : ℝ)) * (profile.nonhubParents i).card ≤
      ((profile.heavy i L).card : ℝ) := by
  change ¬∀ᶠ i in atTop, ¬((1/((2*ordinaryDenominator : ℕ) : ℝ)) * (profile.nonhubParents i).card ≤
      ((profile.heavy i L).card : ℝ))
  intro hEventual
  exact h ⟨L,hEventual.mono (fun i hi => (profile.heavy_below_reservoir_density i L).mp
    (lt_of_not_ge hi))⟩

end Lax902677Proofs.Compact.HubProfile

end
