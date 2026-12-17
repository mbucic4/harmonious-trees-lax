import Lax902677Proofs.Core.ClosingBudget
import Lax902677Proofs.Core.HeldRegions
import Lax902677Proofs.Core.OrdinaryOrientation
import Lax902677Proofs.Core.PacketClaims
import Lax902677Proofs.Core.TripleSupplies
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! ## Closing Linear -/

section

/-! The common bound for a layer is linear in the occupied-vertex count
and the bound carried forward from earlier layers. -/

namespace Lax902677Proofs.Compact

private def GrowthBound (f : ℕ → ℤ → ℤ) : Prop :=
  ∃ K : ℤ, 0 ≤ K ∧ ∀ n H, 0 ≤ H → f n H ≤ K*((n:ℤ)+H+1)

private theorem growth_const (a : ℤ) : GrowthBound (fun _ _ => a) := by
  refine ⟨|a|,abs_nonneg _,fun n H h => (le_abs_self _).trans ?_⟩
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [show 0 ≤ (n:ℤ) by positivity])

private theorem growth_count : GrowthBound (fun n _ => (n:ℤ)) :=
  ⟨1,by decide,fun n H h => by rw [one_mul]; linarith⟩

private theorem growth_height : GrowthBound (fun _ H => H) :=
  ⟨1,by decide,fun n H h => by rw [one_mul]; linarith [show 0 ≤ (n:ℤ) by positivity]⟩

private theorem growth_add {f g : ℕ → ℤ → ℤ} (hf : GrowthBound f) (hg : GrowthBound g) :
    GrowthBound (fun n H => f n H+g n H) := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  exact ⟨K+L,add_nonneg hK hL,fun n H h =>
    (add_le_add (hf n H h) (hg n H h)).trans_eq (add_mul _ _ _).symm⟩

private theorem growth_mul {f : ℕ → ℤ → ℤ} (a : ℤ) (ha : 0 ≤ a) (hf : GrowthBound f) :
    GrowthBound (fun n H => a*f n H) := by
  obtain ⟨K,hK,hf⟩ := hf
  exact ⟨a*K,mul_nonneg ha hK,fun n H h =>
    (mul_le_mul_of_nonneg_left (hf n H h) ha).trans_eq (mul_assoc _ _ _).symm⟩

private theorem growth_max {f g : ℕ → ℤ → ℤ} (hf : GrowthBound f) (hg : GrowthBound g) :
    GrowthBound (fun n H => max (f n H) (g n H)) := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨max K L,hK.trans (le_max_left _ _),fun n H h => ?_⟩
  have hN : 0 ≤ (n:ℤ)+H+1 := by positivity
  exact max_le ((hf n H h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN))
    ((hg n H h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN))

theorem closingLayerCap_linear (M : ℕ) :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ n H, 0 ≤ H → closingLayerCap n M H ≤ K*((n:ℤ)+H+1) := by
  let m : ℤ := M
  let C := fun n H => IntegralClosing.uniformCoordinateCap M H (n+M)
  let W := fun n H => C n H+m*H
  let X := fun n H => C n H+m+m*W n H+H
  have hm : 0 ≤ m := by positivity
  have hC : GrowthBound C := by
    have hAffine : GrowthBound (fun n _ => 2*m*(m+((n:ℤ)+m))+1) :=
      growth_add (growth_mul _ (by positivity) (growth_add (growth_const _)
        (growth_add growth_count (growth_const _)))) (growth_const _)
    have hBoth := growth_add (growth_mul (m+2) (by positivity) growth_height)
      (growth_mul (m^3) (by positivity) hAffine)
    simpa only [C,IntegralClosing.uniformCoordinateCap,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat,m] using hBoth
  have hW : GrowthBound W := growth_add hC (growth_mul m hm growth_height)
  have hX : GrowthBound X :=
    growth_add (growth_add (growth_add hC (growth_const m)) (growth_mul m hm hW)) growth_height
  have hSigned := growth_max
    (growth_add (growth_add (growth_mul m hm hW) (growth_mul m hm hX)) growth_height)
    (growth_max (growth_add hC (growth_max (growth_mul m hm growth_height) (growth_const m)))
      (growth_add growth_height hX))
  have hCycles := growth_add (growth_add (growth_mul m hm (growth_add growth_count (growth_const m)))
    (growth_const 1)) (growth_mul m hm growth_height)
  have hAux := growth_add (growth_mul 5 (by decide) (growth_add
    (growth_mul 20 (by decide) (growth_add (growth_add (growth_add (growth_const 10) growth_count)
      (growth_const 24)) (growth_const (2*m)))) (growth_const 1)))
    (growth_mul 6 (by decide) (growth_add (growth_add (growth_mul 2 (by decide) growth_height) hX) hW))
  have h := growth_max hSigned (growth_max hCycles hAux)
  unfold GrowthBound at h
  simpa only [closingLayerCap,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,C,W,X,m] using h

end Lax902677Proofs.Compact

end

/-! ## Layer Growth -/

section

/-! Iterating the common layer bound a fixed number of times still
gives a bound linear in the number of off-hub vertices. -/

namespace Lax902677Proofs.Compact

def layerHeight (n K M : ℕ) (A B c initial : ℤ) : ℕ → ℤ
  | 0 => initial
  | j+1 => layerCost n K M A B c (layerHeight n K M A B c initial j)

theorem layerHeight_nonneg {n K M : ℕ} {A B c initial : ℤ} (hc : 0 ≤ c) (h0 : 0 ≤ initial)
    (j : ℕ) : 0 ≤ layerHeight n K M A B c initial j := by
  induction j with
  | zero => exact h0
  | succ j ih => exact le_max_of_le_left (mul_nonneg hc ih)

theorem layerHeight_linear (K M D C : ℕ) (A B c : ℤ) (hc : 0 ≤ c) (j : ℕ) :
    ∃ E : ℕ, ∀ (h n : ℕ) (initial : ℤ), 0 < h → n ≤ D*h →
      0 ≤ initial → initial ≤ (C:ℤ)*h →
      layerHeight n K M A B c initial j ≤ (E:ℤ)*h := by
  induction j with
  | zero => exact ⟨C,fun _ _ _ _ _ _ h => h⟩
  | succ j ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨L,hL,hCap⟩ := closingLayerCap_linear (tripleSites K M A B)
    let T : ℤ := c*F
    let U : ℤ := L*((D:ℤ)+((K:ℤ)+1)*T+1)
    refine ⟨(max T U).toNat,?_⟩
    intro h n initial hh hn h0 hi
    let H := layerHeight n K M A B c initial j
    have hH : 0 ≤ H := layerHeight_nonneg hc h0 j
    have hF' : c*H ≤ T*h := by
      dsimp only [T]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hF h n initial hh hn h0 hi) hc
    have hTriple : tripleHeight K (c*H) ≤ ((K:ℤ)+1)*T*h := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hF' (by positivity)
    have hTotal : (n:ℤ)+tripleHeight K (c*H)+1 ≤ ((D:ℤ)+((K:ℤ)+1)*T+1)*h := by
      have hN : (n:ℤ) ≤ (D:ℤ)*h := by exact_mod_cast hn
      rw [add_mul,add_mul,one_mul]
      exact add_le_add (add_le_add hN hTriple) (by omega)
    have hT : 0 ≤ tripleHeight K (c*H) := by unfold tripleHeight; positivity
    have hU : closingLayerCap n (tripleSites K M A B) (tripleHeight K (c*H)) ≤ U*h := by
      dsimp only [U]
      rw [mul_assoc]
      exact (hCap n _ hT).trans (mul_le_mul_of_nonneg_left hTotal hL)
    rw [layerHeight,layerCost]
    exact max_le
      (hF'.trans (mul_le_mul_of_nonneg_right ((le_max_left T U).trans (by omega)) (by positivity)))
      (hU.trans (mul_le_mul_of_nonneg_right ((le_max_right T U).trans (by omega)) (by positivity)))

end Lax902677Proofs.Compact

end

/-! ## Layer Allocation -/

section

/-! Allocate disjoint closing groups to layers and assign the ordinary
vertices of each layer to bounded batches. -/

namespace Lax902677Proofs.Compact

theorem exists_layer_allocation {V G : Type*} [Fintype V] [Fintype G]
    {levels batches capacity : ℕ} (level : V → Fin levels)
    (hSupply : levels*batches ≤ Fintype.card G)
    (hQuota : ∀ i, Fintype.card {v : V // level v = i} ≤ batches*capacity) :
    ∃ (reserve : (Fin levels × Fin batches) ↪ G) (owner : V → Fin batches),
      ∀ i j, Fintype.card {v : V // level v = i ∧ owner v = j} ≤ capacity := by
  classical
  obtain ⟨reserve⟩ : Nonempty ((Fin levels × Fin batches) ↪ G) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hSupply)
  let pack (i : Fin levels) : {v : V // level v = i} ↪ Fin batches × Fin capacity :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hQuota i))
  let owner (v : V) : Fin batches := (pack (level v) ⟨v,rfl⟩).1
  have hOwner (i : Fin levels) (v : {v : V // level v = i}) :
      owner v.val = (pack i v).1 := by
    rcases v with ⟨v,hv⟩
    subst i
    rfl
  refine ⟨reserve,owner,fun i j => ?_⟩
  let encode (v : {v : V // level v = i ∧ owner v = j}) : Fin capacity :=
    (pack i ⟨v.val,v.property.1⟩).2
  have hInj : Function.Injective encode := by
    intro u v h
    apply Subtype.ext
    have hBoth : pack i ⟨u.val,u.property.1⟩ = pack i ⟨v.val,v.property.1⟩ := by
      apply Prod.ext _ h
      rw [← hOwner i ⟨u.val,u.property.1⟩,← hOwner i ⟨v.val,v.property.1⟩,
        u.property.2,v.property.2]
    exact congrArg (fun a : {v : V // level v = i} => a.val) ((pack i).injective hBoth)
  simpa using Fintype.card_le_of_injective encode hInj

end Lax902677Proofs.Compact

end

/-! ## Ordinary Layers -/

section

/-! Take B+1 layers of exposed vertices outside the assigned trunk.
An exposed parent is fixed or lies in a strictly earlier batch layer. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

theorem full_layer_bound {core : Set V} [Fintype core]
    (hRoot : P.root ∈ core) (hClosed : ∀ v ∈ core, P.parent v ∈ core)
    (hLeaf : ∀ v, v ∉ core → P.parent v ∈ core)
    (trunk : Finset core) (hTrunk : (P.restrict core hRoot hClosed).root ∈ trunk) {B : ℕ}
    (hBound : ∀ v : core, (P.restrict core hRoot hClosed).layer hTrunk v ≤ B) :
    let D := trunk.image Subtype.val
    let hD : P.root ∈ D := Finset.mem_image_of_mem Subtype.val hTrunk
    (∀ v ∈ core, P.layer hD v ≤ B) ∧ ∀ v, P.layer hD v ≤ B+1 := by
  intro D hD
  have hCoreLayer (v : V) (hv : v ∈ core) : P.layer hD v ≤ B := by
    rw [P.restrict_layer core hRoot hClosed trunk hTrunk ⟨v,hv⟩]
    exact hBound ⟨v,hv⟩
  refine ⟨hCoreLayer,fun v => ?_⟩
  by_cases h : v ∈ core
  · exact (hCoreLayer v h).trans (Nat.le_succ _)
  · have hOut : v ∉ D := by
      intro hv
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
      exact h w.property
    rw [← P.layer_parent hD hOut]
    exact Nat.add_le_add_right (hCoreLayer _ (hLeaf _ h)) _

noncomputable def ordinaryRemaining (ambient fixed starts : Finset V) : Finset V := by
  classical
  exact (ambient \ fixed).filter (fun v => v ∉ P.heldRegion fixed starts)

theorem mem_ordinaryRemaining {ambient fixed starts : Finset V} {v : V} :
    v ∈ P.ordinaryRemaining ambient fixed starts ↔
      v ∈ ambient ∧ v ∉ fixed ∧ v ∉ P.heldRegion fixed starts := by
  classical
  simp [ordinaryRemaining,and_assoc]

theorem ordinaryRemaining_layer_pos {ambient fixed starts D : Finset V}
    (hg : P.root ∈ D)
    (hTrunk : ∀ v ∈ D, v ∉ P.heldRegion fixed starts → v ∈ fixed)
    {v : V} (hv : v ∈ P.ordinaryRemaining ambient fixed starts) :
    0 < P.layer hg v := by
  obtain ⟨_,hFix,hHeld⟩ := P.mem_ordinaryRemaining.mp hv
  exact Nat.pos_of_ne_zero (fun he => hFix (hTrunk _ ((P.layer_zero_iff hg v).mp he) hHeld))

theorem ordinaryRemaining_parent {ambient fixed starts D : Finset V}
    (hg : P.root ∈ D)
    (hTrunk : ∀ v ∈ D, v ∉ P.heldRegion fixed starts → v ∈ fixed)
    (hParent : ∀ v ∈ ambient, P.parent v ∈ ambient ∨ P.parent v ∈ fixed)
    {v : V} (hv : v ∈ P.ordinaryRemaining ambient fixed starts) :
    P.parent v ∈ fixed ∨
      (P.parent v ∈ P.ordinaryRemaining ambient fixed starts ∧ P.layer hg (P.parent v) < P.layer hg v) := by
  obtain ⟨ha,hFix,hHeld⟩ := P.mem_ordinaryRemaining.mp hv
  rcases P.ordinary_parent_earlier hg hTrunk hFix hHeld with h|⟨hP,hL⟩
  · exact Or.inl h
  by_cases hPf : P.parent v ∈ fixed
  · exact Or.inl hPf
  · exact Or.inr ⟨P.mem_ordinaryRemaining.mpr ⟨(hParent v ha).resolve_right hPf,hPf,hP⟩,by omega⟩

noncomputable def ordinaryLevel {ambient fixed starts D : Finset V} {B : ℕ}
    (hg : P.root ∈ D) (hBound : ∀ v, P.layer hg v ≤ B+1)
    (v : P.ordinaryRemaining ambient fixed starts) : Fin (B+1) :=
  ⟨P.layer hg v.val-1,by have := hBound v.val; omega⟩

theorem ordinaryLevel_before {ambient fixed starts D : Finset V} {B : ℕ}
    (hg : P.root ∈ D) (hTrunk : ∀ v ∈ D, v ∉ P.heldRegion fixed starts → v ∈ fixed)
    (hBound : ∀ v, P.layer hg v ≤ B+1)
    {w v : P.ordinaryRemaining ambient fixed starts} (he : P.layer hg w.val < P.layer hg v.val) :
    P.ordinaryLevel hg hBound w < P.ordinaryLevel hg hBound v := by
  have hw := P.ordinaryRemaining_layer_pos hg hTrunk w.property
  change P.layer hg w.val-1 < P.layer hg v.val-1
  omega

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Exposed Packing -/

section

/-! Pack the exposed vertices into a bounded number of positions per
triple. Each parent belongs to the initial table or an earlier layer. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [Fintype V] [DecidableEq V]

structure ExposedPacking (parent : V → V) (fixed U : Finset V) (levels batches M : ℕ) where
  chunk : Fin levels × Fin batches → Finset V
  domain : ∀ j, chunk j ⊆ U
  complete : ∀ v ∈ U, ∃ j, v ∈ chunk j
  disjoint : Pairwise (fun a b => Disjoint (chunk a) (chunk b))
  size : ∀ j, (chunk j).card ≤ M
  before : ∀ j v, v ∈ chunk j → parent v ∈ fixed ∨
    ∃ i : Fin levels × Fin batches, i.1 < j.1 ∧ parent v ∈ chunk i

theorem exists_exposed_packing (parent : V → V) (fixed U : Finset V) {levels batches M : ℕ}
    (level : U → Fin levels)
    (hBefore : ∀ v : U, parent v.val ∈ fixed ∨ ∃ w : U, w.val = parent v.val ∧ level w < level v)
    (hSize : U.card ≤ batches*M) : Nonempty (ExposedPacking parent fixed U levels batches M) := by
  classical
  obtain ⟨e⟩ : Nonempty (U ↪ Fin batches × Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hSize)
  let owner (v : U) := (level v,(e v).1)
  let chunk (j) := (U.attach.filter (fun v => owner v = j)).image Subtype.val
  have hMem (v : V) (j) : v ∈ chunk j ↔ ∃ w : U, owner w = j ∧ w.val = v := by
    simp [chunk]
  refine ⟨⟨chunk,?_,?_,?_,?_,?_⟩⟩
  · intro j v hv
    obtain ⟨w,_,rfl⟩ := (hMem v j).mp hv
    exact w.property
  · intro v hv
    exact ⟨_,(hMem v _).mpr ⟨⟨v,hv⟩,rfl,rfl⟩⟩
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨w,hwa,hv⟩ := (hMem v a).mp ha
    obtain ⟨u,hub,hu⟩ := (hMem v b).mp hb
    have hw : w = u := Subtype.ext (hv.trans hu.symm)
    exact hab (hwa.symm.trans ((congrArg owner hw).trans hub))
  · intro j
    let X := U.attach.filter (fun v => owner v = j)
    have hI : Set.InjOn (fun v => (e v).2) X := by
      intro v hv w hw he
      have h1 := congrArg Prod.snd ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)
      exact e.injective (Prod.ext h1 he)
    apply Finset.card_image_le.trans
    have h := Finset.card_le_univ (X.image fun v => (e v).2)
    rw [Finset.card_image_of_injOn hI,Fintype.card_fin] at h
    exact h
  · intro j v hv
    obtain ⟨u,rfl,rfl⟩ := (hMem v j).mp hv
    rcases hBefore u with h|⟨w,he,hlt⟩
    · exact Or.inl h
    · exact Or.inr ⟨owner w,hlt,(hMem _ _).mpr ⟨w,rfl,he⟩⟩

theorem ParentDepth.exposed_packing (D : ParentDepth V)
    (ambient fixed starts trunk : Finset V) (hg : D.root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, v ∉ D.heldRegion fixed starts → v ∈ fixed)
    (hParent : ∀ v ∈ ambient, D.parent v ∈ ambient ∨ D.parent v ∈ fixed)
    {B batches M : ℕ} (hBound : ∀ v, D.layer hg v ≤ B+1)
    (hSize : (D.ordinaryRemaining ambient fixed starts).card ≤ batches*M) :
    Nonempty (ExposedPacking D.parent fixed (D.ordinaryRemaining ambient fixed starts) (B+1) batches M) := by
  refine exists_exposed_packing _ _ _ (D.ordinaryLevel hg hBound) ?_ hSize
  intro v
  rcases D.ordinaryRemaining_parent hg hTrunk hParent v.property with h|⟨h,hL⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨_,h⟩,rfl,D.ordinaryLevel_before hg hTrunk hBound (w := ⟨_,h⟩) (v := v) hL⟩

end Lax902677Proofs.Compact

end

/-! ## Triple Stages -/

section

/-! Execute a rectangular allocation of triples. The induction records
the exact integer scale and the graph vertices touched before each level. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {levels batches : ℕ}

namespace StageBatch

theorem merge_footprint_iff {batches : List (StageBatch V)} {v : V} :
    v ∈ (merge batches).footprint ↔ ∃ A ∈ batches, v ∈ A.footprint := by
  induction batches with
  | nil => simp [merge,footprint]
  | cons a l ih =>
    have he : (merge (a::l)).footprint = a.footprint ∪ (merge l).footprint := by
      simp [merge,footprint,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]
    rw [he,Finset.mem_union,ih]
    simp

end StageBatch

structure TripleSchedule (base : PartialRows parent root)
    (t : Fin levels × Fin batches → OrdinaryTriple V)
    (ambient : Finset V) (K M : ℕ) (A B c : ℤ) : Prop where
  prepared : ∀ j, (t j).Prepared base K M
  mode : ∀ j, LayerMode K A B c (t j)
  domain : ∀ j, (t j).stage.footprint ⊆ ambient
  independent : Pairwise (fun i j => (t i).stage.Independent (t j).stage)
  ready : ∀ j, (t j).stage.Ready base
  parents : ∀ j v, v ∈ (t j).exposed → parent v ∈ base.used ∨
    ∃ i : Fin levels × Fin batches, i.1 < j.1 ∧ parent v ∈ (t i).stage.required
  positive : ∀ j v, v ∈ (t j).pos → parent v ∈ base.used ∧ base.value (parent v) = B
  negative : ∀ j v, v ∈ (t j).neg → parent v ∈ base.used ∧ base.value (parent v) = -A

structure TriplePrefix (base P : PartialRows parent root)
    (t : Fin levels × Fin batches → OrdinaryTriple V) (k : ℕ) (c H : ℤ) : Prop where
  kept : ∀ v ∈ base.used, v ∈ P.used ∧ P.value v = c^k*base.value v
  assigned : ∀ i : Fin levels × Fin batches, i.1.val < k → ∀ v ∈ (t i).stage.required, v ∈ P.used
  used : ∀ v ∈ P.used, v ∈ base.used ∨ ∃ i : Fin levels × Fin batches, i.1.val < k ∧ v ∈ (t i).stage.footprint
  temporary : ∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∧
    ¬ ∃ i : Fin levels × Fin batches, i.1.val < k ∧ v ∈ (t i).stage.restore
  balanced : P.Balanced 0
  bound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H

namespace TripleSchedule

variable {base P : PartialRows parent root}
  {t : Fin levels × Fin batches → OrdinaryTriple V} {ambient : Finset V}
  {K M k : ℕ} {A B c H : ℤ}
  (S : TripleSchedule base t ambient K M A B c)
  (h : TriplePrefix base P t k c H)

include S h in
theorem current_ready (j : Fin levels × Fin batches) (hj : j.1.val = k) :
    (t j).stage.Ready P := by
  have hDis (i : Fin levels × Fin batches) (hi : i.1.val < k) :=
    S.independent (show i ≠ j by intro he; subst i; omega)
  constructor
  · intro v hv hu
    rcases h.used _ hu with hb|⟨i,hi,he⟩
    · exact (S.ready j).1 v hv hb
    · exact Finset.disjoint_left.mp (hDis i hi).1 he hv
  · intro v hv
    refine (h.temporary _).mpr ⟨(S.ready j).2 hv,?_⟩
    rintro ⟨i,hi,he⟩
    exact Finset.disjoint_left.mp (hDis i hi).2 he hv

include S h in
theorem current_inputs (j : Fin levels × Fin batches) (hj : j.1.val = k) :
    (t j).Inputs P A B := by
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · rcases S.parents j v hv with hv|⟨i,hi,hv⟩
      · exact (h.kept _ hv).1
      · exact h.assigned i (hj ▸ (show i.1.val < j.1.val from hi)) _ hv
    · rcases List.mem_append.mp hv with hv|hv
      · exact (h.kept _ (S.positive j _ hv).1).1
      · exact (h.kept _ (S.negative j _ hv).1).1
  · rcases S.mode j with ⟨hc,_⟩|⟨_,_,hp,hn,_⟩
    · constructor
      · intro v hv
        obtain ⟨hu,he⟩ := S.positive j _ hv
        rw [(h.kept _ hu).2,hc,one_pow,one_mul,he]
      · intro v hv
        obtain ⟨hu,he⟩ := S.negative j _ hv
        rw [(h.kept _ hu).2,hc,one_pow,one_mul,he]
    · simp [hp,hn]

end TripleSchedule

end Lax902677Proofs.Compact

end

/-! ## Triple Formation -/

section

/-! Combine the three disjoint closing assignments, a chunk of ordinary
vertices and the assigned direct hub leaves. -/

namespace Lax902677Proofs.Compact

variable {V J : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} {target ambient U : Finset V}
  {K M levels batches : ℕ} {A B c : ℤ}

namespace OrdinaryTriple

theorem mem_required (t : OrdinaryTriple V) (v : V) :
    v ∈ t.stage.required ↔ v ∈ t.exposed ∨ ∃ i, v ∈ t.keys i := by
  simp only [stage,Finset.mem_union,List.mem_toFinset,Fin.exists_fin_succ]
  simp
  tauto

theorem mem_restore (t : OrdinaryTriple V) (v : V) :
    v ∈ t.stage.restore ↔ ∃ i, v ∈ t.restore i := by
  simp only [stage,Finset.mem_union,Fin.exists_fin_succ]
  simp
  tauto

theorem shape_valid (t : OrdinaryTriple V)
    (hK : Pairwise (fun i j => Disjoint (t.keys i) (t.keys j)))
    (hR : Pairwise (fun i j => Disjoint (t.restore i) (t.restore j)))
    (hExp : ∀ i, Disjoint t.exposed.toFinset (t.keys i))
    (hPool : ∀ i, Disjoint t.pool (t.keys i))
    (hCross : Disjoint t.exposed.toFinset t.pool) :
    t.shape.Pairwise PreparedClosing.shapeDisjoint := by
  simp only [shape,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,List.Pairwise.nil,and_true]
  exact ⟨⟨⟨hExp _,by simp⟩,⟨hCross,by simp⟩,⟨hExp _,by simp⟩,⟨hExp _,by simp⟩⟩,
    ⟨⟨(hPool _).symm,by simp⟩,⟨hK (by decide),hR (by decide)⟩,⟨hK (by decide),hR (by decide)⟩⟩,
    ⟨⟨hPool _,by simp⟩,⟨hPool _,by simp⟩⟩,⟨⟨hK (by decide),hR (by decide)⟩,by simp⟩⟩

end OrdinaryTriple

structure ClosingFields (J : Type*) (base : PartialRows parent root) (target U : Finset V) (K : ℕ) where
  keys : J × Fin 3 → Finset V
  restore : J × Fin 3 → Finset V
  prepared : ∀ i, ReusableClosing base (keys i) (restore i) K
  keysDisjoint : Pairwise (fun i j => Disjoint (keys i) (keys j))
  restoreDisjoint : Pairwise (fun i j => Disjoint (restore i) (restore j))
  targetKeys : ∀ i, keys i ⊆ target
  fresh : ∀ i v, v ∈ keys i → v ∉ base.used
  temporary : ∀ i, restore i ⊆ base.temporary
  exposed : ∀ i, Disjoint U (keys i)
  targetExposed : U ⊆ target
  free : ∀ v ∈ U, v ∉ base.used

namespace ClosingFields

variable (F : ClosingFields (Fin levels × Fin batches) base target U K)
  (X : ExposedPacking parent base.used.toFinset U levels batches M)
  (L : TripleSupplies (Fin levels × Fin batches) base target ambient K A B c)

noncomputable def task (j : Fin levels × Fin batches) : OrdinaryTriple V where
  exposed := (X.chunk j).toList
  pos := L.pos j
  neg := L.neg j
  keys i := F.keys (j,i)
  restore i := F.restore (j,i)

theorem required_iff (j) (v : V) :
    v ∈ (F.task X L j).stage.required ↔ v ∈ X.chunk j ∨ ∃ i, v ∈ F.keys (j,i) := by
  rw [OrdinaryTriple.mem_required]
  simp only [task,Finset.mem_toList]

theorem restore_iff (j) (v : V) :
    v ∈ (F.task X L j).stage.restore ↔ ∃ i, v ∈ F.restore (j,i) :=
  OrdinaryTriple.mem_restore _ _

theorem sub_target (j) : (F.task X L j).stage.required ⊆ target := by
  intro v hv
  rcases (F.required_iff X L j v).mp hv with h|⟨i,h⟩
  · exact F.targetExposed (X.domain j h)
  · exact F.targetKeys _ h

theorem optional_outside (j) : (F.task X L j).stage.optional ⊆ ambient \ target := L.subset j

theorem task_prepared (j) : (F.task X L j).Prepared base K M := by
  have hEx : (F.task X L j).exposed.toFinset ⊆ U := by
    simpa only [task,Finset.toList_toFinset] using X.domain j
  have hOut : Disjoint (F.task X L j).pool target := by
    exact Finset.disjoint_left.mpr (fun _ hv => (Finset.mem_sdiff.mp (L.subset j hv)).2)
  refine ⟨fun i => F.prepared (j,i),by simpa only [task,Finset.length_toList] using X.size j,
    OrdinaryTriple.shape_valid _ ?_ ?_ ?_ ?_ ?_,Finset.nodup_toList _,L.nodup j⟩
  · exact fun {_ _} h => F.keysDisjoint (fun he => h (congrArg Prod.snd he))
  · exact fun {_ _} h => F.restoreDisjoint (fun he => h (congrArg Prod.snd he))
  · exact fun i => Disjoint.mono_left hEx (F.exposed (j,i))
  · exact fun i => Disjoint.mono_right (F.targetKeys (j,i)) hOut
  · exact Disjoint.mono_left (hEx.trans F.targetExposed) hOut.symm

theorem independent : Pairwise (fun i j => (F.task X L i).stage.Independent (F.task X L j).stage) := by
  intro i j hij
  have hFoot : Disjoint (F.task X L i).stage.required (F.task X L j).stage.required := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    rcases (F.required_iff X L i v).mp hi with hi|⟨a,hi⟩ <;>
      rcases (F.required_iff X L j v).mp hj with hj|⟨b,hj⟩
    · exact Finset.disjoint_left.mp (X.disjoint hij) hi hj
    · exact Finset.disjoint_left.mp (F.exposed _) (X.domain i hi) hj
    · exact Finset.disjoint_left.mp (F.exposed _) (X.domain j hj) hi
    · exact Finset.disjoint_left.mp (F.keysDisjoint (show (i,a) ≠ (j,b) from
        fun he => hij (congrArg Prod.fst he))) hi hj
  constructor
  · rw [StageBatch.footprint,StageBatch.footprint,Finset.disjoint_union_left,
      Finset.disjoint_union_right,Finset.disjoint_union_right]
    refine ⟨⟨hFoot,?_⟩,?_,L.disjoint hij⟩
    · exact Finset.disjoint_left.mpr (fun _ hv hu =>
        (Finset.mem_sdiff.mp (L.subset j hu)).2 (F.sub_target X L i hv))
    · exact Finset.disjoint_left.mpr (fun _ hv hu =>
        (Finset.mem_sdiff.mp (L.subset i hv)).2 (F.sub_target X L j hu))
  · apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,ha⟩ := (F.restore_iff X L i v).mp hi
    obtain ⟨b,hb⟩ := (F.restore_iff X L j v).mp hj
    exact Finset.disjoint_left.mp (F.restoreDisjoint (show (i,a) ≠ (j,b) from
      fun he => hij (congrArg Prod.fst he))) ha hb

end ClosingFields
end Lax902677Proofs.Compact

end

/-! ## Triple Execute -/

section

/-! Induct over levels in the ordinary construction. -/

namespace Lax902677Proofs.Compact.TripleSchedule

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {levels batches : ℕ} {base : PartialRows parent root}
  {t : Fin levels × Fin batches → OrdinaryTriple V} {ambient : Finset V}
  {K M : ℕ} {A B c : ℤ} (S : TripleSchedule base t ambient K M A B c)

def layer (t : Fin levels × Fin batches → OrdinaryTriple V) (k : Fin levels) :=
  List.ofFn (fun j => t (k,j))

theorem mem_layer {k : Fin levels} {a : OrdinaryTriple V} :
    a ∈ layer t k ↔ ∃ j, t (k,j) = a := List.mem_ofFn

def stageAt (t : Fin levels × Fin batches → OrdinaryTriple V) (k : Fin levels) :=
  StageBatch.merge ((layer t k).map OrdinaryTriple.stage)

theorem required_at {k : Fin levels} {v : V} :
    v ∈ (stageAt t k).required ↔ ∃ j, v ∈ (t (k,j)).stage.required := by
  rw [stageAt,StageBatch.merge_required_iff]
  simp [mem_layer]

theorem footprint_at {k : Fin levels} {v : V} :
    v ∈ (stageAt t k).footprint ↔ ∃ j, v ∈ (t (k,j)).stage.footprint := by
  rw [stageAt,StageBatch.merge_footprint_iff]
  simp [mem_layer]

theorem restore_at {k : Fin levels} {v : V} :
    v ∈ (stageAt t k).restore ↔ ∃ j, v ∈ (t (k,j)).stage.restore := by
  rw [stageAt,StageBatch.merge_restore_iff]
  simp [mem_layer]

theorem before_succ {k : ℕ} (hk : k < levels) (p : Fin levels × Fin batches → Prop) :
    (∃ i : Fin levels × Fin batches, i.1.val < k+1 ∧ p i) ↔
    (∃ i : Fin levels × Fin batches, i.1.val < k ∧ p i) ∨ ∃ j, p (⟨k,hk⟩,j) := by
  constructor
  · rintro ⟨⟨i,j⟩,hi,h⟩
    change i.val < k+1 at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact Or.inl ⟨(i,j),h',h⟩
    · have he : i = ⟨k,hk⟩ := Fin.ext h'
      exact Or.inr ⟨j,he ▸ h⟩
  · rintro (⟨i,hi,h⟩|⟨j,h⟩)
    · exact ⟨i,Nat.lt_succ_of_lt hi,h⟩
    · exact ⟨(⟨k,hk⟩,j),Nat.lt_succ_self _,h⟩

theorem next_prefix {k : ℕ} (hk : k < levels)
    {P R : PartialRows parent root} {H H' : ℤ}
    (h : TriplePrefix base P t k c H)
    (step : (stageAt t ⟨k,hk⟩).LayerStep P R 0 H')
    (hScale : ∀ v ∈ P.used, R.value v = c*P.value v) :
    TriplePrefix base R t (k+1) c H' := by
  refine ⟨?_,?_,?_,?_,step.balanced,step.magnitude⟩
  · intro v hv
    obtain ⟨hu,he⟩ := h.kept v hv
    exact ⟨step.keep v hu,by rw [hScale v hu,he,pow_succ',mul_assoc]⟩
  · rintro ⟨i,j⟩ hi v hv
    change i.val < k+1 at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact step.keep _ (h.assigned (i,j) h' v hv)
    · have he : i = ⟨k,hk⟩ := Fin.ext h'
      apply step.assigned
      rw [required_at]
      exact ⟨j,he ▸ hv⟩
  · intro v hv
    rw [before_succ hk (fun i => v ∈ (t i).stage.footprint)]
    rcases step.fresh v hv with hv|hv
    · exact (h.used v hv).imp id Or.inl
    · exact Or.inr (Or.inr (footprint_at.mp hv))
  · intro v
    rw [step.temporary,Finset.mem_sdiff,h.temporary,restore_at,
      before_succ hk (fun i => v ∈ (t i).stage.restore)]
    rw [not_or,and_assoc]

include S in
set_option maxHeartbeats 850000 in
theorem execute (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hOld : base.Balanced 0)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H) :
    ∃ P : PartialRows parent root, TriplePrefix base P t levels c
      (layerHeight ambient.card K M A B c H levels) := by
  have run (k) (hk : k ≤ levels) : ∃ P : PartialRows parent root, TriplePrefix base P t k c
      (layerHeight ambient.card K M A B c H k) := by
    induction k with
    | zero =>
      exact ⟨base,⟨fun v hv => ⟨hv,by simp⟩,by simp,fun _ hv => Or.inl hv,by simp,hOld,hB⟩⟩
    | succ k ih =>
      obtain ⟨P,h⟩ := ih (by omega)
      let x : Fin levels := ⟨k,hk⟩
      have hKeep : RoundPiece.Keeps (base.scaleRows (c^k) (pow_ne_zero _ hc.ne')) P := by
        intro v hv
        rw [PartialRows.scaleRows_used] at hv
        exact ⟨(h.kept _ hv).1,by rw [(h.kept _ hv).2,base.scaleRows_value _ hv]⟩
      have hUse' (v) (hv : v ∈ P.used) : v ∈ ambient := by
        rcases h.used _ hv with hv|⟨i,_,hi⟩
        · exact hUse v hv
        · exact S.domain i hi
      have hInd : ((layer t x).map OrdinaryTriple.stage).Pairwise StageBatch.Independent := by
        rw [List.pairwise_map]
        apply List.pairwise_ofFn.mpr
        intro a b hab
        exact S.independent (show (x,a) ≠ (x,b) from fun he => hab.ne (congrArg Prod.snd he))
      obtain ⟨R,hR,hScale⟩ := run_triple_layer (base := base) (layer t x) K M A B c hc hAB hMoves
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.prepared _)
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.mode _) hInd ambient
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.domain _)
        P (c^k) (pow_ne_zero _ hc.ne') hKeep hUse' h.balanced _
        (layerHeight_nonneg hc.le hH k) h.bound
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.current_ready h (x,j) rfl)
        (by intro a ha; obtain ⟨j,rfl⟩ := mem_layer.mp ha; exact S.current_inputs h (x,j) rfl)
      exact ⟨R,next_prefix hk h hR hScale⟩
  exact run levels le_rfl

end Lax902677Proofs.Compact.TripleSchedule

end

/-! ## Triple Finish -/

section

/-! Report the last layer on the original graph, separating unassigned
vertices and the boundary edges held for the final place. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure RowPhase (start P : PartialRows parent root) (ambient target saved restore : Finset V)
    (scale H : ℤ) : Prop where
  kept : ∀ v ∈ start.used, v ∈ P.used ∧ P.value v = scale*start.value v
  domain : ∀ v ∈ P.used, v ∈ ambient
  covers : ∀ v ∈ target, v ∉ saved → v ∈ P.used
  untouched : ∀ v ∈ saved, v ∉ P.used
  temporary : P.temporary = restore
  balanced : P.Balanced 0
  bound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H

namespace TripleSchedule

variable {levels batches : ℕ} {base : PartialRows parent root}
  {t : Fin levels × Fin batches → OrdinaryTriple V} {ambient : Finset V}
  {K M : ℕ} {A B c : ℤ} (S : TripleSchedule base t ambient K M A B c)

include S in
theorem finish (hc : 0 < c) (hAB : 0 ≤ A*B) (hMoves : B ≠ -A)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hOld : base.Balanced 0)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ H)
    (target saved restore : Finset V)
    (hCover : ∀ v ∈ target, v ∉ saved → v ∈ base.used ∨ ∃ i, v ∈ (t i).stage.required)
    (hAway : ∀ v ∈ saved, v ∉ base.used ∧ ∀ i, v ∉ (t i).stage.footprint)
    (hRestore : ∀ v, v ∈ restore ↔ v ∈ base.temporary ∧ ¬ ∃ i, v ∈ (t i).stage.restore) :
    ∃ P : PartialRows parent root, RowPhase base P ambient target saved restore (c^levels)
      (layerHeight ambient.card K M A B c H levels) := by
  obtain ⟨P,h⟩ := S.execute hc hAB hMoves hUse hOld H hH hB
  refine ⟨P,h.kept,?_,?_,?_,?_,h.balanced,h.bound⟩
  · intro v hv
    rcases h.used _ hv with hv|⟨i,_,hi⟩
    · exact hUse _ hv
    · exact S.domain i hi
  · intro v hv hs
    rcases hCover _ hv hs with hv|⟨i,hi⟩
    · exact (h.kept _ hv).1
    · exact h.assigned i i.1.isLt v hi
  · intro v hv hu
    rcases h.used _ hu with hb|⟨i,_,hi⟩
    · exact (hAway v hv).1 hb
    · exact (hAway v hv).2 i hi
  · ext v
    rw [h.temporary,hRestore]
    simp

end TripleSchedule
end Lax902677Proofs.Compact

end
