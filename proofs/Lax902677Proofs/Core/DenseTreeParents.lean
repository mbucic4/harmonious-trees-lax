import Lax902677Proofs.Core.DenseStarLayout
import Lax902677Proofs.Core.MissingVertex
import Lax902677Proofs.RootedOrientation
import Lax902677Proofs.TreeCounts
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! ## Dense Marking -/

section

/-! Close a prescribed set under vertices with two marked children. -/

open Finset

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def internalMarkedChildren (parent : V → Option V) (S : Finset V) : Finset V :=
  S.filter (fun v => ∃ u ∈ S, parent v=some u)

def markedChildren (parent : V → Option V) (S : Finset V) (u : V) : Finset V :=
  S.filter (fun v => parent v=some u)

theorem exists_closed_marking (parent : V → Option V) (H : Finset V) :
    ∃ S : Finset V, H ⊆ S ∧ S.card ≤ 2*H.card ∧
      (∀ u ∉ S, (markedChildren parent S u).card ≤ 1) := by
  classical
  let admissible := (univ : Finset (Finset V)).filter
    (fun S => H ⊆ S ∧ 2*S.card ≤ 2*H.card+(internalMarkedChildren parent S).card)
  have hH : H ∈ admissible := mem_filter.mpr ⟨mem_univ _,Subset.rfl,by omega⟩
  obtain ⟨S,hS,hMax⟩ := admissible.exists_max_image card ⟨H,hH⟩
  obtain ⟨hSub,hCount⟩ := (mem_filter.mp hS).2
  have hInternal := card_le_card (filter_subset (fun v => ∃ u ∈ S, parent v=some u) S)
  refine ⟨S,hSub,by dsimp only [internalMarkedChildren] at hCount; omega,?_⟩
  intro u hu
  by_contra! h
  let next := insert u S
  let C := markedChildren parent S u
  let A := internalMarkedChildren parent S
  have hDisj : Disjoint C A := by
    refine disjoint_left.mpr (fun v hv hv' => ?_)
    obtain ⟨t,ht,he⟩ := (mem_filter.mp hv').2
    have hEq : u=t := Option.some.inj ((mem_filter.mp hv).2.symm.trans he)
    exact hu (hEq.symm ▸ ht)
  have hNew : C ∪ A ⊆ internalMarkedChildren parent next := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨hv,he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_insert_of_mem hv,⟨u,mem_insert_self _ _,he⟩⟩
    · obtain ⟨hv,t,ht,he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_insert_of_mem hv,⟨t,mem_insert_of_mem ht,he⟩⟩
  have hInc := card_le_card hNew
  rw [card_union_of_disjoint hDisj] at hInc
  have hNext : next.card = S.card+1 := card_insert_of_notMem hu
  have hh : next ∈ admissible := by
    refine mem_filter.mpr ⟨mem_univ _,fun v hv => mem_insert_of_mem (hSub hv),?_⟩
    change 1 < C.card at h
    change 2*S.card ≤ 2*H.card+A.card at hCount
    omega
  have hMax' := hMax next hh
  omega

theorem marked_exceptional_card_le (parent : V → Option V) (S : Finset V) :
    ((univ : Finset V).filter (fun u => u ∉ S ∧ (markedChildren parent S u).Nonempty)).card ≤ S.card := by
  classical
  let E := (univ : Finset V).filter (fun u => u ∉ S ∧ (markedChildren parent S u).Nonempty)
  let child (u : E) := (mem_filter.mp u.property).2.2.choose
  have hChild (u : E) : child u ∈ S ∧ parent (child u) = some u.val :=
    mem_filter.mp (mem_filter.mp u.property).2.2.choose_spec
  let f (u : E) : S := ⟨child u,(hChild u).1⟩
  have hInj : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    exact Option.some.inj ((hChild u).2.symm.trans ((congrArg parent (congrArg Subtype.val he)).trans (hChild v).2))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hInj

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Levels -/

section

/-! Add one depth residue class to bound the length of every unmarked segment. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_small_depth_class (depth : V → ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ r : Fin M, ((univ : Finset V).filter (fun v => depth v % M=r.val)).card ≤ Fintype.card V / M := by
  classical
  let r₀ : Fin M := ⟨0,hM⟩
  let depthClass (v : V) : Fin M := ⟨depth v % M,Nat.mod_lt _ hM⟩
  let size (r : Fin M) := ((univ : Finset V).filter (fun v => depthClass v=r)).card
  obtain ⟨r,_,hMin⟩ := (univ : Finset (Fin M)).exists_min_image size ⟨r₀,mem_univ _⟩
  have hSize : ∑ r, size r = Fintype.card V := by
    simp only [size,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simp
  have hCount : size r*M ≤ Fintype.card V := by
    have h := sum_le_sum (fun s (hs : s ∈ (univ : Finset (Fin M))) => hMin s hs)
    rw [hSize,sum_const,card_univ,Fintype.card_fin] at h
    change M*size r ≤ _ at h
    rwa [Nat.mul_comm] at h
  refine ⟨r,?_⟩
  have hSet : (univ : Finset V).filter (fun v => depth v % M=r.val) =
      (univ : Finset V).filter (fun v => depthClass v=r) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,Fin.ext_iff]
    rfl
  rw [hSet]
  exact (Nat.le_div_iff_mul_le hM).mpr hCount

theorem exists_marking_with_short_segments (parent : V → Option V) (depth : V → ℕ)
    (H : Finset V) {M : ℕ} (hM : 0 < M) :
    ∃ (S : Finset V) (r : Fin M), H ⊆ S ∧ S.card ≤ 2*(H.card+Fintype.card V/M) ∧
      (∀ u ∉ S, (markedChildren parent S u).card ≤ 1) ∧
      ∀ v ∉ S, depth v % M ≠ r.val := by
  obtain ⟨r,hr⟩ := exists_small_depth_class depth hM
  let D := (univ : Finset V).filter (fun v => depth v % M=r.val)
  obtain ⟨S,hS,hCount,hClose⟩ := exists_closed_marking parent (H ∪ D)
  refine ⟨S,r,fun x hx => hS (mem_union_left _ hx),?_,hClose,?_⟩
  · exact hCount.trans (Nat.mul_le_mul_left 2 ((card_union_le _ _).trans (Nat.add_le_add_left hr _)))
  · exact fun v hv hd => hv (hS (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd⟩)))

theorem consecutive_depths_hit_class {M : ℕ} (start : ℕ) (r : Fin M) :
    ∃ j : Fin M, (start+j.val)%M=r.val := by
  let hit := start % M
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  have hHit : hit < M := Nat.mod_lt start hM
  have hr : r.val < M := r.isLt
  by_cases h : hit ≤ r.val
  · let j : Fin M := ⟨r.val-hit,by omega⟩
    have hJ : j.val%M=j.val := Nat.mod_eq_of_lt j.isLt
    refine ⟨j,?_⟩
    rw [Nat.add_mod,hJ,show start%M+j.val = r.val by dsimp only [j]; change hit+(r.val-hit)=r.val; omega,
      Nat.mod_eq_of_lt hr]
  · let j : Fin M := ⟨M+r.val-hit,by omega⟩
    have hJ : j.val%M=j.val := Nat.mod_eq_of_lt j.isLt
    refine ⟨j,?_⟩
    rw [Nat.add_mod,hJ,show start%M+j.val=r.val+M by dsimp only [j]; change hit+(M+r.val-hit)=r.val+M; omega]
    simp [Nat.mod_eq_of_lt hr]

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Forest Levels -/

section

/-! Order the unmarked forest in boundedly many levels below the marked set. -/

namespace Lax902677Proofs.CompactDense

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [DecidableEq V]

def levelBelowMark (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V) : V → ℕ :=
  (measure depth).wf.fix fun v earlier =>
    if v ∈ marks then 0 else
      if h : ∃ u, parent v=some u then
        earlier h.choose (show depth h.choose < depth v by rw [← hDepth _ _ h.choose_spec]; omega)+1
      else 0

theorem levelBelowMark_eq (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V) (v : V) :
    levelBelowMark parent depth hDepth marks v =
      if v ∈ marks then 0 else (parent v).elim 0 (fun u => levelBelowMark parent depth hDepth marks u+1) := by
  nth_rw 1 [levelBelowMark]
  rw [WellFounded.fix_eq]
  by_cases h : v ∈ marks
  · simp [h]
  · by_cases hp : ∃ u, parent v=some u
    · rw [if_neg h,dif_pos hp,if_neg h]
      exact (congrArg (fun p : Option V => p.elim 0 (fun u => levelBelowMark parent depth hDepth marks u+1))
        hp.choose_spec).symm
    · have hNone : parent v=none := by
        cases hP : parent v with
        | none => rfl
        | some u => exact (hp ⟨u,hP⟩).elim
      rw [if_neg h,dif_neg hp,if_neg h,hNone]
      rfl

theorem levelBelowMark_parent (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V)
    {v u : V} (hv : v ∉ marks) (hu : parent v=some u) :
    levelBelowMark parent depth hDepth marks v = levelBelowMark parent depth hDepth marks u+1 := by
  rw [levelBelowMark_eq,if_neg hv,hu]
  rfl

theorem levelBelowMark_trace (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V) :
    let level := levelBelowMark parent depth hDepth marks
    ∀ k : ℕ, ∀ v : V, k < level v →
      ∃ u, depth u+k=depth v ∧ level u+k=level v ∧ u ∉ marks := by
  intro level k
  induction k with
  | zero =>
    intro v hv
    have hNot : v ∉ marks := by
      intro h
      have hh : level v=0 := by dsimp only [level]; rw [levelBelowMark_eq,if_pos h]
      omega
    exact ⟨v,by simp,by simp,hNot⟩
  | succ k ih =>
    intro v hv
    have hNot : v ∉ marks := by
      intro h
      have hh : level v=0 := by dsimp only [level]; rw [levelBelowMark_eq,if_pos h]
      omega
    cases h : parent v with
    | none =>
      have hh : level v=0 := by
        dsimp only [level]
        rw [levelBelowMark_eq,if_neg hNot,h]
        rfl
      omega
    | some u =>
      have hStep : level v=level u+1 := levelBelowMark_parent parent depth hDepth marks hNot h
      have hDu := hDepth v u h
      obtain ⟨w,hD,hLevel,hW⟩ := ih u (by omega)
      exact ⟨w,by omega,by omega,hW⟩

theorem levelBelowMark_lt_modulus (parent : V → Option V) (depth : V → ℕ)
    (hDepth : ∀ v u, parent v=some u → depth u+1=depth v) (marks : Finset V)
    {M : ℕ} (r : Fin M) (hMarks : ∀ v, depth v % M=r.val → v ∈ marks) :
    ∀ v, levelBelowMark parent depth hDepth marks v < M := by
  let level := levelBelowMark parent depth hDepth marks
  intro v
  by_contra! h
  change M ≤ level v at h
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  obtain ⟨w,hDw,_,_⟩ := levelBelowMark_trace parent depth hDepth marks (M-1) v
    (by change M-1 < level v; omega)
  obtain ⟨j,hj⟩ := consecutive_depths_hit_class (depth v-(M-1)) r
  let k := M-1-j.val
  have hjLt := j.isLt
  obtain ⟨u,hDu,_,hNot⟩ := levelBelowMark_trace parent depth hDepth marks k v
    (by change k < level v; dsimp only [k]; omega)
  have hCompute : depth u = depth v-(M-1)+j.val := by dsimp only [k] at hDu; omega
  exact hNot (hMarks u (hCompute ▸ hj))

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Lay Out -/

section

/-! A depth coordinate and the bounded levels for a parent-oriented forest. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def forestDepth (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) : V → ℕ :=
  (measure rank).wf.fix fun v before =>
    if h : ∃ u, parent v=some u then before h.choose (hRank v _ h.choose_spec)+1 else 0

theorem forestDepth_root (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) {v : V} (hv : parent v=none) :
    forestDepth parent rank hRank v=0 := by
  rw [forestDepth,WellFounded.fix_eq]
  have h : ¬∃ u, parent v=some u := by simp [hv]
  rw [dif_neg h]

theorem forestDepth_child (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) {v u : V} (hv : parent v=some u) :
    forestDepth parent rank hRank v=forestDepth parent rank hRank u+1 := by
  nth_rw 1 [forestDepth]
  rw [WellFounded.fix_eq]
  let h : ∃ x, parent v=some x := ⟨u,hv⟩
  rw [dif_pos h]
  exact congrArg (fun x => forestDepth parent rank hRank x+1) (Option.some.inj (h.choose_spec.symm.trans hv))

theorem exists_dense_forest_layers (parent : V → Option V) (rank : V → ℕ)
    (hRank : ∀ v u, parent v=some u → rank u < rank v) (high : Finset V) {M : ℕ} (hM : 0 < M) :
    let roots := (univ : Finset V).filter (fun v => parent v=none)
    ∃ (S : Finset V) (level : V → ℕ), high ∪ roots ⊆ S ∧ S.card ≤ 2*(high.card+roots.card+Fintype.card V/M) ∧
      (∀ v, level v < M) ∧ (∀ v, level v=0 ↔ v ∈ S) ∧
      (∀ v u, v ∉ S → parent v=some u → level v=level u+1) ∧
      (∀ u ∉ S, (markedChildren parent S u).card ≤ 1) ∧
      ((univ : Finset V).filter (fun u => u ∉ S ∧ (markedChildren parent S u).Nonempty)).card ≤ S.card := by
  intro roots
  let depth := forestDepth parent rank hRank
  have hDepth (v u : V) (h : parent v=some u) : depth u+1=depth v := (forestDepth_child parent rank hRank h).symm
  obtain ⟨S,r,hBase,hCount,hClosed,hResidue⟩ := exists_marking_with_short_segments parent depth (high ∪ roots) hM
  let level := levelBelowMark parent depth hDepth S
  have hLevel (v : V) : level v < M := levelBelowMark_lt_modulus parent depth hDepth S r
    (fun w h => not_not.mp fun hn => hResidue w hn h) v
  have hZero (v : V) : level v=0 ↔ v ∈ S := by
    rw [show level v = levelBelowMark parent depth hDepth S v from rfl,levelBelowMark_eq]
    by_cases h : v ∈ S
    · simp [h]
    · have hParent : parent v ≠ none := fun hp => h (hBase (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp⟩)))
      cases hp : parent v with
      | none => exact (hParent hp).elim
      | some u => simp [h]
  exact ⟨S,level,hBase,hCount.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (card_union_le high roots) _)),
    hLevel,hZero,(fun _ _ => levelBelowMark_parent parent depth hDepth S),hClosed,marked_exceptional_card_le parent S⟩

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Forest Geometry -/

section

/-! Restrict a rooted tree to the retained vertices and insert temporary parent links for paths. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {r : V}

def denseForestParent (O : RootedOrientation T r) (S : Finset V) (temporary : S → Option S) (v : S) : Option S :=
  if hv : v.val ≠ r then
    if ht : O.parent ⟨v.val,hv⟩ ∈ S then some ⟨O.parent ⟨v.val,hv⟩,ht⟩ else temporary v
  else none

theorem denseForestParent_edge (O : RootedOrientation T r) (hT : T.IsTree)
    (S : Finset V) (temporary : S → Option S) (u v : S) (h : T.Adj u.val v.val) :
    denseForestParent O S temporary u=some v ∨ denseForestParent O S temporary v=some u := by
  obtain ⟨w,he,_⟩ := O.edge_is_parent_edge hT (⟨s(u.val,v.val),h⟩ : T.edgeSet)
  have hE : s(w.val,O.parent w)=s(u.val,v.val) := congrArg Subtype.val he
  rcases (Sym2.mk_eq_mk_iff (p := (w.val,O.parent w)) (q := (u.val,v.val))).mp hE with hPair | hPair
  · have h₁ : w.val=u.val := congrArg Prod.fst hPair
    have h₂ : O.parent w=v.val := congrArg Prod.snd hPair
    have hr : u.val ≠ r := h₁ ▸ w.property
    have hw : (⟨u.val,hr⟩ : {w : V // w ≠ r})=w := Subtype.ext h₁.symm
    have hMem : O.parent ⟨u.val,hr⟩ ∈ S := by rw [hw,h₂]; exact v.property
    left
    rw [denseForestParent,dif_pos hr,dif_pos hMem]
    congr 1
    exact Subtype.ext ((congrArg O.parent hw).trans h₂)
  · have h₁ : w.val=v.val := congrArg Prod.fst hPair
    have h₂ : O.parent w=u.val := congrArg Prod.snd hPair
    have hr : v.val ≠ r := h₁ ▸ w.property
    have hw : (⟨v.val,hr⟩ : {w : V // w ≠ r})=w := Subtype.ext h₁.symm
    have hMem : O.parent ⟨v.val,hr⟩ ∈ S := by rw [hw,h₂]; exact u.property
    right
    rw [denseForestParent,dif_pos hr,dif_pos hMem]
    congr 1
    exact Subtype.ext ((congrArg O.parent hw).trans h₂)

theorem denseForestParent_rank (O : RootedOrientation T r) (S : Finset V) (temporary : S → Option S)
    (hTemporary : ∀ u v, temporary v=some u → T.dist u.val r < T.dist v.val r) :
    ∀ v u, denseForestParent O S temporary v=some u → T.dist u.val r < T.dist v.val r := by
  intro v u h
  by_cases hv : v.val=r
  · simp [denseForestParent,hv] at h
  · rw [denseForestParent,dif_pos hv] at h
    by_cases ht : O.parent ⟨v.val,hv⟩ ∈ S
    · rw [dif_pos ht] at h
      have he : O.parent ⟨v.val,hv⟩=u.val := congrArg Subtype.val (Option.some.inj h)
      have hh := O.parentDistance ⟨v.val,hv⟩
      rw [he] at hh
      change T.dist u.val r+1=T.dist v.val r at hh
      omega
    · rw [dif_neg ht] at h
      exact hTemporary u v h

theorem denseForestParent_withheld_vertex_roots (O : RootedOrientation T r) (S : Finset V) (held : V)
    (hOld : ∀ v : S, ∀ hv : v.val ≠ r, O.parent ⟨v.val,hv⟩ ∉ S → O.parent ⟨v.val,hv⟩=held)
    (hChild : ((univ : Finset S).filter (fun v => ∃ hv : v.val ≠ r, O.parent ⟨v.val,hv⟩=held)).card ≤ 1) :
    ((univ : Finset S).filter (fun v => denseForestParent O S (fun _ => none) v=none)).card ≤ 2 := by
  let atRoot := (univ : Finset S).filter (fun v => v.val=r)
  let atHeld := (univ : Finset S).filter (fun v => ∃ hv : v.val ≠ r, O.parent ⟨v.val,hv⟩=held)
  have hRoot : atRoot.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro u v hu hv
    exact Subtype.ext (((mem_filter.mp hu).2).trans (mem_filter.mp hv).2.symm)
  have hCover : (univ : Finset S).filter (fun v => denseForestParent O S (fun _ => none) v=none) ⊆ atRoot ∪ atHeld := by
    intro v hv
    by_cases h : v.val=r
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · have hp : O.parent ⟨v.val,h⟩ ∉ S := by
        intro ht
        have hh := (mem_filter.mp hv).2
        rw [denseForestParent,dif_pos h,dif_pos ht] at hh
        cases hh
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨h,hOld v h hp⟩⟩)
  exact (card_le_card hCover).trans ((card_union_le _ _).trans (Nat.add_le_add hRoot hChild))

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Level Edges -/

section

/-! Ordinary vertices have one earlier actual edge, and exceptions have at most two. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dense_level_earlier_neighbours (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (S : Finset V) (level : V → ℕ)
    (hParent : ∀ u v, T.Adj u v → parent u=some v ∨ parent v=some u)
    (hLevel : ∀ u v, u ∉ S → parent u=some v → level u=level v+1)
    (v a : V) (hv : v ∉ S) (ha : parent v=some a) :
    ((T.neighborFinset v).filter (fun w => w ∈ S ∨ level w ≤ level v)) ⊆
      insert a (markedChildren parent S v) := by
  intro w hw
  obtain ⟨hAdj,hEarlier⟩ := mem_filter.mp hw
  rcases hParent v w ((T.mem_neighborFinset v w).mp hAdj) with h | h
  · have hEq : w=a := Option.some.inj (h.symm.trans ha)
    exact mem_insert.mpr (Or.inl hEq)
  · have hS : w ∈ S := by
      by_contra hNot
      have hRank := hLevel w v hNot h
      have hEarlier := hEarlier.resolve_left hNot
      omega
    exact mem_insert_of_mem (mem_filter.mpr ⟨hS,h⟩)

theorem dense_level_at_most_two_earlier (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (S : Finset V) (level : V → ℕ)
    (hParent : ∀ u v, T.Adj u v → parent u=some v ∨ parent v=some u)
    (hLevel : ∀ u v, u ∉ S → parent u=some v → level u=level v+1)
    (hClosed : ∀ v ∉ S, (markedChildren parent S v).card ≤ 1)
    (v a : V) (hv : v ∉ S) (ha : parent v=some a) :
    ((T.neighborFinset v).filter (fun w => w ∈ S ∨ level w ≤ level v)).card ≤ 2 := by
  exact (card_le_card (dense_level_earlier_neighbours T parent S level hParent hLevel v a hv ha)).trans
    ((card_insert_le _ _).trans (by have := hClosed v hv; omega))

theorem dense_ordinary_level_only_parent (T : SimpleGraph V) [DecidableRel T.Adj]
    (parent : V → Option V) (S : Finset V) (level : V → ℕ)
    (hParent : ∀ u v, T.Adj u v → parent u=some v ∨ parent v=some u)
    (hLevel : ∀ u v, u ∉ S → parent u=some v → level u=level v+1)
    (v a : V) (hv : v ∉ S) (ha : parent v=some a) (hOrd : markedChildren parent S v=∅) :
    ∀ w, T.Adj v w → (w ∈ S ∨ level w ≤ level v) → w=a := by
  intro w hAdj hBefore
  have h := dense_level_earlier_neighbours T parent S level hParent hLevel v a hv ha
    (mem_filter.mpr ⟨(T.mem_neighborFinset v w).mpr hAdj,hBefore⟩)
  simpa only [hOrd,insert_empty_eq,mem_singleton] using h

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Star Room -/

section

/-! One child of every nonleaf gives the room outside the stars. -/

open Finset

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dense_star_room (parent : V → Option V) (nonleaves high stars : Finset V)
    (child : nonleaves → V) (hChild : ∀ v, parent (child v) = some v.val)
    (hStar : ∀ x ∈ stars, ∃ a ∈ high, parent x = some a) :
    stars.card+nonleaves.card ≤ Fintype.card V+2*high.card := by
  classical
  have hInj : Function.Injective child := by
    intro v w he
    exact Subtype.ext (Option.some.inj ((hChild v).symm.trans ((congrArg parent he).trans (hChild w))))
  let badParent := (univ : Finset nonleaves).filter (fun v => v.val ∈ high)
  let badChild := (univ : Finset nonleaves).filter (fun v => child v ∈ high)
  let good := (univ : Finset nonleaves) \ (badParent ∪ badChild)
  let W := good.image child
  have hParent : badParent.card ≤ high.card := by
    exact card_le_card_of_injOn Subtype.val (fun v hv => (mem_filter.mp hv).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have hBadChild : badChild.card ≤ high.card :=
    card_le_card_of_injOn child (fun v hv => (mem_filter.mp hv).2) hInj.injOn
  have hGood : nonleaves.card ≤ W.card+2*high.card := by
    have h := card_le_card_sdiff_add_card (s := (univ : Finset nonleaves))
      (t := badParent ∪ badChild)
    rw [card_univ,Fintype.card_coe] at h
    have hB := (card_union_le badParent badChild).trans (Nat.add_le_add hParent hBadChild)
    have hW : W.card=good.card := card_image_of_injective _ hInj
    change nonleaves.card ≤ good.card+(badParent ∪ badChild).card at h
    omega
  have hDisj : Disjoint stars W := by
    refine disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
    obtain ⟨a,ha,he⟩ := hStar (child v) hx
    have hEq : v.val=a := Option.some.inj ((hChild v).symm.trans he)
    have hd := (mem_sdiff.mp hv).2
    exact hd (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hEq.symm ▸ ha⟩))
  have hUnion := card_le_card (subset_univ (stars ∪ W))
  rw [card_union_of_disjoint hDisj,card_univ] at hUnion
  omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Tree Layers -/

section

/-! Layer the full tree before dropping the withheld vertices. Including their retained neighbours in the core keeps every required parent available. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ}

def highDegree (T : SimpleGraph V) [DecidableRel T.Adj] (M : ℕ) :=
  univ.filter fun v => M < T.degree v

theorem highDegree_bound (hT : T.IsTree) (M : ℕ) :
    (highDegree T M).card*M ≤ 2*Fintype.card V := by
  letI : Nonempty V := hT.connected.nonempty
  have hCard : T.edgeFinset.card ≤ Fintype.card V := by
    have h := forest_edge_bound hT.isAcyclic
    rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset,← Nat.card_eq_fintype_card]
    omega
  calc
    _ = ∑ _ ∈ highDegree T M, M := by simp
    _ ≤ ∑ v ∈ highDegree T M, T.degree v := sum_le_sum fun _ h => (mem_filter.mp h).2.le
    _ ≤ ∑ v, T.degree v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := T.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ hCard

structure TreeLayers (T : SimpleGraph V) [DecidableRel T.Adj] (r : V) (M : ℕ) where
  parent : V → Option V
  root : parent r = none
  parent_exists : ∀ v, v ≠ r → ∃ u, parent v = some u
  adjacent : ∀ v u, parent v = some u → T.Adj v u
  distance : ∀ v u, parent v = some u → T.dist u r + 1 = T.dist v r
  edges : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u
  core : Finset V
  marked : highDegree T M ⊆ core
  root_mem : r ∈ core
  level : V → ℕ
  bound : ∀ v, level v < M
  zero : ∀ v, level v = 0 ↔ v ∈ core
  succ : ∀ v u, v ∉ core → parent v = some u → level v = level u+1
  closed : ∀ u ∉ core, (markedChildren parent core u).card ≤ 1

set_option maxHeartbeats 600000 in
theorem build_tree_layers (hT : T.IsTree) (r : V) (forced : Finset V) (hM : 0 < M) :
    ∃ L : TreeLayers T r M, forced ⊆ L.core ∧
      L.core.card ≤ 2*((highDegree T M).card + forced.card + 1 + Fintype.card V/M) := by
  let O := RootedOrientation.ofTree hT r
  let parent (v : V) := if h : v ≠ r then some (O.parent ⟨v,h⟩) else none
  have hRoot : parent r = none := by simp [parent]
  have hSome (v) (hv : v ≠ r) : parent v = some (O.parent ⟨v,hv⟩) := by simp [parent,hv]
  have hp (v u) (he : parent v = some u) : T.Adj v u ∧ T.dist u r + 1 = T.dist v r := by
    have hv : v ≠ r := by rintro rfl; rw [hRoot] at he; contradiction
    have hu := Option.some.inj ((hSome _ hv).symm.trans he)
    rw [← hu]
    exact ⟨O.adjacent ⟨v,hv⟩,O.parentDistance ⟨v,hv⟩⟩
  have hE (u v) (he : T.Adj u v) : parent u = some v ∨ parent v = some u := by
    obtain ⟨w,hw,_⟩ := O.edge_is_parent_edge hT (⟨s(u,v),he⟩ : T.edgeSet)
    have h : s(w.val,O.parent w) = s(u,v) := congrArg Subtype.val hw
    rcases (Sym2.mk_eq_mk_iff (p := (w.val,O.parent w)) (q := (u,v))).mp h with h|h
    · have hx : w.val = u := congrArg Prod.fst h
      have hy : O.parent w = v := congrArg Prod.snd h
      rw [← hx,← hy]
      exact .inl (hSome w.val w.property)
    · have hx : w.val = v := congrArg Prod.fst h
      have hy : O.parent w = u := congrArg Prod.snd h
      rw [← hx,← hy]
      exact .inr (hSome w.val w.property)
  have hrank (v u : V) (he : parent v = some u) : T.dist u r < T.dist v r := (hp v u he).2.le
  let roots := univ.filter fun v => parent v = none
  have hr : r ∈ roots := mem_filter.mpr ⟨mem_univ _,hRoot⟩
  have hOne : roots.card ≤ 1 := by
    have hSub : roots ⊆ {r} := by
      intro v hv
      rw [mem_singleton]
      by_contra h
      have he := (mem_filter.mp hv).2
      rw [hSome v h] at he
      contradiction
    exact (card_le_card hSub).trans_eq (card_singleton _)
  obtain ⟨S,level,hBase,hSize,hL,hZ,hSucc,hClose,_⟩ :=
    exists_dense_forest_layers parent (fun v => T.dist v r) hrank (highDegree T M ∪ forced) hM
  refine ⟨⟨parent,hRoot,fun v hv => ⟨_,hSome v hv⟩,fun v u h => (hp v u h).1,
    fun v u h => (hp v u h).2,hE,S,fun _ h => hBase (mem_union_left _ (mem_union_left _ h)),
    hBase (mem_union_right _ hr),level,hL,hZ,hSucc,hClose⟩,
    fun _ h => hBase (mem_union_left _ (mem_union_right _ h)),?_⟩
  exact hSize.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
    (Nat.add_le_add (card_union_le _ _) hOne) _))

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Tree Parents -/

section

/-! Elementary tree facts for the high-degree stars, the initial labelled set and the pending leaves. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

namespace TreeLayers

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {r : V} {M : ℕ} (L : TreeLayers T r M)

def exceptional := univ.filter fun v => v ∉ L.core ∧ (markedChildren L.parent L.core v).Nonempty

theorem exceptional_card : L.exceptional.card ≤ L.core.card := marked_exceptional_card_le _ _

theorem clean {v} (hv : v ∉ L.core) (h : v ∉ L.exceptional) : markedChildren L.parent L.core v = ∅ :=
  not_nonempty_iff_eq_empty.mp (fun he => h (mem_filter.mpr ⟨mem_univ _,hv,he⟩))

theorem parent_of_outside {v} (hv : v ∉ L.core) : ∃ u, L.parent v = some u :=
  L.parent_exists v (fun he => hv (he.symm ▸ L.root_mem))

theorem levels_distinct {u v} (hu : u ∉ L.core) (hv : v ∉ L.core)
    (h : L.level u = L.level v) : ¬ T.Adj u v := by
  intro ha
  rcases L.edges u v ha with h'|h'
  · have := L.succ _ _ hu h'
    omega
  · have := L.succ _ _ hv h'
    omega

theorem single_earlier {v a} (hv : v ∉ L.core) (hp : L.parent v = some a)
    (h : v ∉ L.exceptional) (w) (had : T.Adj v w) (he : L.level w ≤ L.level v) : w = a :=
  dense_ordinary_level_only_parent T L.parent L.core L.level L.edges L.succ
    v a hv hp (L.clean hv h) w had (.inr he)

theorem two_earlier {v} (hv : v ∉ L.core) {S : Finset V}
    (h : ∀ w ∈ S, T.Adj v w → L.level w ≤ L.level v) : (S ∩ T.neighborFinset v).card ≤ 2 := by
  obtain ⟨u,hu⟩ := L.parent_of_outside hv
  apply le_trans _ (dense_level_at_most_two_earlier T L.parent L.core L.level L.edges L.succ
    L.closed v u hv hu)
  apply card_le_card
  intro w hw
  obtain ⟨hs,ha⟩ := mem_inter.mp hw
  exact mem_filter.mpr ⟨ha,.inr (h w hs ((T.mem_neighborFinset _ _).mp ha))⟩

theorem parent_not_leaf (hr : r ∈ skeletonVertices T)
    {v u} (hp : L.parent v = some u) : u ∈ skeletonVertices T := by
  by_cases he : u = r
  · exact he.symm ▸ hr
  obtain ⟨w,hw⟩ := L.parent_exists u he
  intro h
  have eq : v = w := h (L.adjacent _ _ hp).symm (L.adjacent _ _ hw)
  subst w
  have := L.distance _ _ hp
  have := L.distance _ _ hw
  omega

theorem child_of_nonleaf (v : skeletonVertices T) : ∃ w, L.parent w = some v.val := by
  by_contra h
  have hp {w} (hw : T.Adj v.val w) : L.parent v.val = some w :=
    (L.edges _ _ hw).resolve_right (fun he => h ⟨w,he⟩)
  exact v.property (fun _ ha _ hb => Option.some.inj ((hp ha).symm.trans (hp hb)))

theorem room [Fintype (skeletonVertices T)] (stars : Finset V)
    (hStars : ∀ x ∈ stars, ∃ a ∈ highDegree T M, L.parent x = some a) :
    stars.card + Fintype.card (skeletonVertices T) ≤ Fintype.card V + 2*(highDegree T M).card := by
  let nonleaves := (univ : Finset (skeletonVertices T)).image Subtype.val
  have hSub (v : nonleaves) : v.val ∈ skeletonVertices T := by
    obtain ⟨x,_,hx⟩ := mem_image.mp v.property
    exact hx ▸ x.property
  choose child hChild using fun v : nonleaves => L.child_of_nonleaf ⟨v.val,hSub v⟩
  have hr := dense_star_room L.parent nonleaves _ stars child hChild hStars
  rwa [show nonleaves.card = Fintype.card (skeletonVertices T) by
    unfold nonleaves
    rw [card_image_of_injective _ Subtype.val_injective,card_univ]] at hr

theorem label_start {n : ℕ} [NeZero n] (U : Finset V) (hr : r ∈ U) (hN : 2*L.core.card ≤ n) :
    ∃ f : V → ZMod n, DensePartial T (U ∩ L.core) f ∧ f r = 0 ∧
      ∀ v ∈ U ∩ L.core, (f v).val < 2*(U ∩ L.core).card :=
  label_dense_small_core T _ r (mem_inter.mpr ⟨hr,L.root_mem⟩) L.parent (fun v => T.dist v r)
    L.root (fun v w he => (L.distance v w he).le) (fun v w _ _ => L.edges v w)
    ((Nat.mul_le_mul_left _ (card_le_card inter_subset_right)).trans hN)

end TreeLayers

end

end Lax902677Proofs.CompactDense

end
