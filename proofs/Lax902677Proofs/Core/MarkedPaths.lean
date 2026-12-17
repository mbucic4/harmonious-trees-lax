import Lax902677Proofs.Core.ArrowPatch
import Lax902677Proofs.Core.GraphClosingRound
import Lax902677Proofs.Core.IntervalPlaces
import Lax902677Proofs.Core.PacketClaims
import Lax902677Proofs.Core.RestoreGap
import Lax902677Proofs.Core.StageRunner
import Lax902677Proofs.Core.TrunkGeometry
import Lax902677Proofs.Core.WindowHull

/-! ## Trunk Gaps -/

section

/-! Enumerate every unassigned interior vertex between two marked
positions of a split trunk path. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

def gapMiddle (endpoint : V) (lower upper : ℕ) : List V :=
  (List.range (upper-lower-1)).map (fun i => P.ancestor (upper-1-i) endpoint)

@[simp] theorem gapMiddle_length (endpoint : V) (lower upper : ℕ) :
    (P.gapMiddle endpoint lower upper).length = upper-lower-1 := by simp [gapMiddle]

theorem gapMiddle_mem {endpoint v : V} {lower upper : ℕ} :
    v ∈ P.gapMiddle endpoint lower upper ↔
      ∃ i, lower < i ∧ i < upper ∧ P.ancestor i endpoint = v := by
  simp only [gapMiddle,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨upper-1-i,by omega,by omega,rfl⟩
  · rintro ⟨i,hi,hj,rfl⟩
    refine ⟨upper-1-i,by omega,?_⟩
    rw [show upper-1-(upper-1-i) = i by omega]

theorem gapMiddle_nodup {endpoint : V} {lower upper : ℕ} (hd : upper ≤ P.depth endpoint) :
    (P.gapMiddle endpoint lower upper).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have he := congrArg P.depth h
  rw [P.depth_ancestor (by omega),P.depth_ancestor (by omega)] at he
  omega

theorem gapMiddle_chain {endpoint : V} {lower upper : ℕ} (hlu : lower < upper) :
    (P.ancestor upper endpoint :: P.gapMiddle endpoint lower upper ++ [P.ancestor lower endpoint]).IsChain
      (fun a b => P.parent b = a) := by
  let len := upper-lower
  let idx := fun i => P.ancestor (upper-i) endpoint
  have hCentre : P.gapMiddle endpoint lower upper =
      (List.range (len-1)).map (fun i => idx (i+1)) := by
    apply List.map_congr_left
    intro i hi
    simp only [idx]
    rw [show upper-1-i = upper-(i+1) by omega]
  have h₂ : (List.range (len+1)).map idx =
      P.ancestor upper endpoint :: P.gapMiddle endpoint lower upper ++
        [P.ancestor lower endpoint] := by
    have hLen : len-1+1 = len := by dsimp [len]; omega
    have hPrefix : List.range len = 0 :: (List.range (len-1)).map (fun i => i+1) := by
      conv_lhs => rw [← hLen]
      exact List.range_succ_eq_map
    conv_lhs => rw [List.range_succ,List.map_append,hPrefix]
    simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rw [hCentre]
    simp only [idx,Nat.sub_zero,List.cons_append]
    rw [show upper-len = lower by dsimp [len]; omega]
  rw [← h₂,List.isChain_iff_getElem]
  intro i hi
  have hI : i+1 < len+1 := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,idx]
  rw [← P.ancestor_succ,show upper-(i+1)+1 = upper-i by dsimp [len] at *; omega]

theorem gapMiddle_disjoint {endpoint : V} {l₁ u₁ l₂ u₂ : ℕ}
    (hBefore : u₁ ≤ l₂) (hDepth : u₂ ≤ P.depth endpoint) :
    (P.gapMiddle endpoint l₁ u₁).Disjoint (P.gapMiddle endpoint l₂ u₂) := by
  intro v hv hw
  obtain ⟨i,hil,hiu,hi⟩ := P.gapMiddle_mem.mp hv
  obtain ⟨j,hjl,hju,hj⟩ := P.gapMiddle_mem.mp hw
  have he := congrArg P.depth (hi.trans hj.symm)
  rw [P.depth_ancestor (by omega),P.depth_ancestor (by omega)] at he
  omega

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Run Atlas -/

section

/-! Coordinates of a chosen subpath of each retained window. They are
counted downwards on a path and upwards in a trunk run. -/

namespace Lax902677Proofs.Compact

structure PathSlice where
  first : ℕ
  last : ℕ
  lt : first < last
  bound : last ≤ 24

namespace PathSlice

def long : PathSlice := ⟨1,24,by decide,by decide⟩

def short {V : Type*} {parent : V → V} {P : PathPlace parent} (S : P.Side) : PathSlice :=
  ⟨S.second-2,S.second+1,by omega,by have := S.upper_bound; omega⟩

def cut (s : PathSlice) (i : ℕ) : ℕ × ℕ := (placeEnd i-s.last,placeEnd i-s.first)

theorem bounds (s : PathSlice) (i : ℕ) :
    placeStart i ≤ (s.cut i).1 ∧ (s.cut i).1 < (s.cut i).2 ∧ (s.cut i).2 ≤ placeEnd i := by
  have h := s.bound
  have h' := s.lt
  have he : placeEnd i = placeStart i+24 := rfl
  unfold cut
  dsimp only
  omega

end PathSlice

namespace ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V} {D H : Finset V}

structure RunAtlas (Q : ParentDepth V) (D H : Finset V) where
  split : Q.root ∈ Q.splitVertices D H
  closed : ∀ v ∈ D, 0 < Q.depth v → Q.parent v ∈ D
  selected : Finset (V × ℕ)
  valid : selected ⊆ Q.pathPlaces split
  slice : V × ℕ → PathSlice

namespace RunAtlas

variable (A : RunAtlas Q D H)

noncomputable def longEnds := (Q.runEnds D H).filter (fun v => 54 ≤ Q.runLength A.split v)

def interval (s : V × ℕ) : ℕ × ℕ := (A.slice s).cut s.2

def lower (s : V × ℕ) := Q.ancestor (A.interval s).1 s.1
def upper (s : V × ℕ) := Q.ancestor (A.interval s).2 s.1

def inside (s : V × ℕ) := (Finset.Ioo (A.interval s).1 (A.interval s).2).image
  (fun i => Q.ancestor i s.1)

theorem selected_bounds {s} (hs : s ∈ A.selected) :
    54 ≤ (A.interval s).1 ∧ (A.interval s).1 < (A.interval s).2 ∧
      (A.interval s).2+54 ≤ Q.runLength A.split s.1 := by
  obtain ⟨h₁,_,h₂⟩ := place_bounds (Finset.mem_filter.mp (A.valid hs)).2.2
  have hc := (A.slice s).bounds s.2
  unfold interval
  omega

theorem selected_end {s} (hs : s ∈ A.selected) : s.1 ∈ A.longEnds := by
  have h := A.selected_bounds hs
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (A.valid hs)).2.1,by omega⟩

theorem separated {s t : V × ℕ} (hst : s.1 = t.1) (hne : s ≠ t) :
    (A.interval s).2+54 ≤ (A.interval t).1 ∨ (A.interval t).2+54 ≤ (A.interval s).1 := by
  have hs := (A.slice s).bounds s.2
  have ht := (A.slice t).bounds t.2
  have h : s.2 ≠ t.2 := fun e => hne (Prod.ext hst e)
  unfold interval
  rcases lt_or_gt_of_ne h with h|h
  · have := place_gap h; omega
  · have := place_gap h; omega

theorem end_depth {v} (hv : v ∈ A.longEnds) : Q.runLength A.split v ≤ Q.depth v :=
  Q.runLength_le_depth A.split (Nat.pos_of_ne_zero (fun e =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1 (Q.eq_root _ e)))

def cuts (v : V) := (A.selected.filter (fun s => s.1 = v)).image A.interval

theorem cut_iff {v : V} {e} :
    e ∈ A.cuts v ↔ ∃ s ∈ A.selected, s.1 = v ∧ A.interval s = e := by
  simp [cuts,and_assoc]

noncomputable def windows (v : A.longEnds) : WindowCuts (Q.runLength A.split v.val) where
  cuts := A.cuts v.val
  large := (Finset.mem_filter.mp v.property).2
  bounds := by
    intro e he
    obtain ⟨s,hs,hEnd,rfl⟩ := A.cut_iff.mp he
    obtain ⟨h₁,h₂,h₃⟩ := A.selected_bounds hs
    exact ⟨h₁,h₂,h₃.trans_eq (congrArg (Q.runLength A.split) hEnd)⟩
  separated := by
    intro e he f hf h
    obtain ⟨s,_,hs,rfl⟩ := A.cut_iff.mp he
    obtain ⟨t,_,ht,rfl⟩ := A.cut_iff.mp hf
    exact A.separated (hs.trans ht.symm) (fun eq => h (congrArg A.interval eq))

theorem run_unique {u v : V} (hu : u ∈ A.longEnds) (hv : v ∈ A.longEnds)
    {i j : ℕ} (hi : i < Q.runLength A.split u) (hj : j < Q.runLength A.split v)
    (he : Q.ancestor i u = Q.ancestor j v) : u = v ∧ i = j := by
  have huv : u = v := by
    by_contra h
    have hd := (Q.run_partition A.split A.closed).2
      (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 h
    exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)
      (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,he.symm⟩)
  subst v
  have hd := congrArg Q.depth he
  rw [Q.depth_ancestor (hi.le.trans (A.end_depth hu)),Q.depth_ancestor (hj.le.trans (A.end_depth hu))] at hd
  have := A.end_depth hu
  exact ⟨rfl,by omega⟩

end RunAtlas
end ParentDepth
end Lax902677Proofs.Compact

end

/-! ## Run Fixed -/

section

/-! A nonroot fixed vertex lacks a fixed parent exactly at the
lower split vertex of a long run. -/

namespace Lax902677Proofs.Compact.ParentDepth.RunAtlas

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V}
  {D H : Finset V} (A : RunAtlas Q D H)

theorem interior_avoids_fixed {v} (hv : v ∈ A.longEnds) {i}
    (hi : i < Q.runLength A.split v) (hPos : 0 < i) :
    Q.ancestor i v ∉ Q.fixedShort A.split := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact Q.run_interior_not_split A.split hi hPos h
  obtain ⟨w,hw,hr⟩ := Finset.mem_biUnion.mp h
  obtain ⟨hu,hLong⟩ := Finset.mem_filter.mp hv
  obtain ⟨ht,hShort⟩ := Finset.mem_filter.mp hw
  have hNe : v ≠ w := by intro he; subst w; omega
  exact Finset.disjoint_left.mp ((Q.run_partition A.split A.closed).2 hu ht hNe)
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) hr

theorem longEnd_fixed {v} (hv : v ∈ A.longEnds) : v ∈ Q.fixedShort A.split :=
  Finset.mem_union_left _ (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2

theorem longEnd_nonroot {v} (hv : v ∈ A.longEnds) : v ≠ Q.root :=
  (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).1

theorem short_parent {v w} (hv : v ∈ Q.run A.split w) (hw : w ∈ Q.runEnds D H)
    (hShort : Q.runLength A.split w < 54) : Q.parent v ∈ Q.fixedShort A.split := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  have hi' := Finset.mem_range.mp hi
  rw [← Q.ancestor_succ]
  by_cases h : i+1 = Q.runLength A.split w
  · rw [h]
    exact Finset.mem_union_left _ (Q.run_last_split A.split w)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w,Finset.mem_filter.mpr ⟨hw,hShort⟩,Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩⟩)

theorem fixed_boundary (hH : H ⊆ D) (v : V) :
    v ∈ A.longEnds ↔ v ∈ Q.fixedShort A.split ∧ v ≠ Q.root ∧ Q.parent v ∉ Q.fixedShort A.split := by
  constructor
  · intro hv
    have hr := (Finset.mem_filter.mp hv).2
    exact ⟨A.longEnd_fixed hv,A.longEnd_nonroot hv,
      A.interior_avoids_fixed hv (show 1 < Q.runLength A.split v by omega) (by decide)⟩
  · rintro ⟨hv,hne,hp⟩
    rcases Finset.mem_union.mp hv with h|h
    · have hD : v ∈ D := by
        rcases Finset.mem_union.mp h with h|h
        · rcases Finset.mem_union.mp h with h|h
          · exact hH h
          · exact (Finset.mem_filter.mp h).1
        · exact (Finset.mem_filter.mp h).1
      have hEnd : v ∈ Q.runEnds D H := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hD⟩,h⟩
      apply Finset.mem_filter.mpr
      refine ⟨hEnd,le_of_not_gt (fun hs => hp (A.short_parent ?_ hEnd hs))⟩
      exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by simp [runLength]),rfl⟩
    · obtain ⟨w,hw,hv⟩ := Finset.mem_biUnion.mp h
      obtain ⟨he,hs⟩ := Finset.mem_filter.mp hw
      exact (hp (A.short_parent hv he hs)).elim

theorem long_covers {x : V} (hx : x ∈ D) (hf : x ∉ Q.fixedShort A.split) :
    ∃ v ∈ A.longEnds, ∃ i, i < Q.runLength A.split v ∧ Q.ancestor i v = x := by
  have hne : x ≠ Q.root := fun he => hf (Finset.mem_union_left _ (he.symm ▸ A.split))
  obtain ⟨w,hw,hs,hr⟩ := Q.run_covers A.split A.closed (Finset.mem_erase.mpr ⟨hne,hx⟩)
  have he : w ∈ Q.runEnds D H := Finset.mem_filter.mpr ⟨hw,hs⟩
  have hl : 54 ≤ Q.runLength A.split w :=
    le_of_not_gt (fun h => hf (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨he,h⟩,hr⟩)))
  obtain ⟨i,hi,h⟩ := Finset.mem_image.mp hr
  exact ⟨w,Finset.mem_filter.mpr ⟨he,hl⟩,i,Finset.mem_range.mp hi,h⟩

end Lax902677Proofs.Compact.ParentDepth.RunAtlas

end

/-! ## Trunk Fill -/

section

/-! A long trunk gap is ready for the same bounded stage runner as
the closing rounds. -/

namespace Lax902677Proofs.Compact.StageBatch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def longGap (middle : List V) (lower : V) : StageBatch V :=
  ⟨middle.toFinset,∅,{lower}⟩

theorem longGap_installable (base : PartialRows parent root)
    {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hP : p ∈ base.used) (hQ : q ∈ base.used)
    (hP₀ : base.value p ≠ 0) (hQ₀ : base.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hLen : 53 ≤ middle.length+1) (ambient : Finset V) (hInside : middle.toFinset ⊆ ambient)
    (C missing : ℤ)
    (hC : 140000*((2*ambient.card+2 : ℕ) : ℤ)+6*(|base.value p|+|base.value q|) ≤ C) :
    (longGap middle q).Installable base ambient C missing := by
  intro P hKeep hAmbient hReady hOld
  have hPv := hKeep p hP
  have hQv := hKeep q hQ
  have hQTemp : q ∈ P.temporary := hReady.2 (Finset.mem_singleton_self _)
  have hFresh (v : V) (hv : v ∈ middle) : v ∉ P.used :=
    hReady.1 v (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  obtain ⟨Q,hKeys,hRestore,hNewTemp,hB,hBound⟩ := P.exists_restore_gap middle hMiddle hFresh hPv.1 hQTemp
    (hPv.2.symm ▸ hP₀) (hQv.2.symm ▸ hQ₀) hPath hLen hOld
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  have hMiddleCount : middle.length ≤ ambient.card := by
    simpa only [List.toFinset_card_of_nodup hMiddle] using Finset.card_le_card hInside
  refine ⟨Q,⟨?_,?_,hRestore,hNewTemp,hB,?_⟩⟩
  · change middle.toFinset ⊆ _
    rw [hKeys]
  · change _ ⊆ middle.toFinset ∪ ∅
    simp [hKeys]
  · intro a ha
    have h := hBound a ha
    rw [hPv.2,hQv.2] at h
    refine h.trans (le_trans ?_ hC)
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by decide)
    exact_mod_cast (show (P.rows.map Prod.snd).toFinset.card+middle.length+1+1 ≤
      2*ambient.card+2 by omega)

theorem longGap_from_root_installable (base : PartialRows parent root)
    {first q : V} (middle : List V) (hMiddle : (first :: middle).Nodup)
    (hQ : q ∈ base.used) (hQ₀ : base.value q ≠ 0) (hFirst : parent first = root)
    (hPath : (first :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hLen : 53 ≤ middle.length+1) (ambient : Finset V)
    (hInside : (first :: middle).toFinset ⊆ ambient) (C missing : ℤ)
    (hC : 140000*((2*ambient.card+2 : ℕ) : ℤ)+
      6*(((ambient.card+1 : ℕ):ℤ)+|base.value q|) ≤ C) :
    (longGap (first :: middle) q).Installable base ambient C missing := by
  intro P hKeep hAmbient hReady hOld
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  obtain ⟨x,hX,hXBound,hFreshX⟩ := exists_fresh_positive (P.rows.map Prod.snd).toFinset
    (N := ambient.card+1) (by omega)
  have hFresh : first ∉ P.used := hReady.1 _ (Finset.mem_union_left _
    (List.mem_toFinset.mpr List.mem_cons_self))
  obtain ⟨Q,hKeys,hRows,hRestore,hTemp,hCols⟩ := P.exists_arrow_patch [first] (by simp)
    (by simpa using hFresh) (by simpa [hFirst] using P.root_used) [(x,x)]
    (by simp [hFirst,P.root_value]) (by simp) (by simpa only [List.map_cons,List.map_nil,List.mem_singleton,
      forall_eq,List.mem_toFinset] using hFreshX)
  have hForward : Q.Transfer [] [] := Q.arrow_transfer [(x,x)] hRestore hRows hCols (by simp)
  have hActualKeys : Q.newRows.map Prod.fst = [first] := List.perm_singleton.mp hKeys
  have hxValue : Q.apply.value first = x := by
    have hxKey : first ∈ Q.newRows.map Prod.fst := hActualKeys.symm ▸ List.mem_cons_self
    obtain ⟨⟨u,a⟩,ha,hU⟩ := List.mem_map.mp hxKey
    have hA : a ∈ Q.newRows.map Prod.snd := List.mem_map_of_mem ha
    change Q.newRows.map Prod.snd = [x] at hRows
    rw [hRows] at hA
    have he : a = x := List.mem_singleton.mp hA
    subst a
    change u = first at hU
    subst u
    exact Q.value_added _ _ ha
  have hUse : Q.apply.used = P.used ++ [first] := by rw [Q.used_append,hActualKeys]
  have hNewAmbient (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient := by
    rw [hUse,List.mem_append] at hv
    rcases hv with hv|hv
    · exact hAmbient v hv
    · exact hInside (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hv))))
  have hqP := (hKeep q hQ).1
  have hqQ : q ∈ Q.apply.used := by rw [hUse]; exact List.mem_append_left _ hqP
  have hqVal := (Q.value_kept q hqP).trans (hKeep q hQ).2
  have hFirstUsed : first ∈ Q.apply.used := by rw [hUse]; simp
  have hLimit : 140000*((2*ambient.card+2 : ℕ) : ℤ)+
      6*(|Q.apply.value first|+|Q.apply.value q|) ≤ C := by
    rw [hxValue,hqVal,abs_of_pos hX]
    linarith
  have hMid : middle.toFinset ⊆ ambient := fun v hv => hInside
    (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv)))
  have hJob := longGap_installable Q.apply middle (List.nodup_cons.mp hMiddle).2 hFirstUsed hqQ
    (hxValue.symm ▸ hX.ne') (hqVal.symm ▸ hQ₀) hPath hLen ambient hMid C missing hLimit
  have hReady' : (longGap middle q).Ready Q.apply := by
    refine ⟨?_,?_⟩
    · intro v hv
      have hV : v ∈ middle := List.mem_toFinset.mp (by simpa [longGap,footprint] using hv)
      rw [hUse,List.mem_append]
      refine not_or_intro (hReady.1 v (Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hV)))) ?_
      rintro hv
      exact (List.nodup_cons.mp hMiddle).1 ((List.mem_singleton.mp hv) ▸ hV)
    · intro v hv
      change v ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary
      rw [hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
      exact hReady.2 hv
  obtain ⟨R,hR⟩ := hJob Q.apply (RoundPiece.Keeps.refl _) hNewAmbient hReady'
    (hForward.balance hOld (by rfl))
  refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · change (first::middle).toFinset ⊆ ((Q.newRows ++ R.newRows).map Prod.fst).toFinset
    rw [List.map_append,List.toFinset_append,hActualKeys]
    intro v hv
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|hv
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self)
    · exact Finset.mem_union_right _ (hR.required (List.mem_toFinset.mpr hv))
  · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset ⊆ (first::middle).toFinset ∪ ∅
    rw [List.map_append,List.toFinset_append,hActualKeys,Finset.union_empty]
    have h := hR.footprint
    simp only [longGap,footprint,Finset.union_empty] at h
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · rcases List.mem_singleton.mp (List.mem_toFinset.mp hv) with rfl
      exact List.mem_toFinset.mpr List.mem_cons_self
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (h hv)))
  · change Q.restore ∪ (R.restore ∩ P.temporary) = {q}
    rw [hRestore,hR.restore,Finset.empty_union]
    exact Finset.inter_eq_left.mpr hReady.2
  · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = ∅
    simp [hTemp,hR.no_temp]
  · rw [PartialRows.Patch.compose_apply]
    exact hR.balanced
  · intro a ha
    change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
    rw [List.map_append,List.mem_append] at ha
    rcases ha with ha|ha
    · change Q.newRows.map Prod.snd = [x] at hRows
      rw [hRows] at ha
      rcases List.mem_singleton.mp ha with rfl
      rw [abs_of_pos hX]
      linarith [abs_nonneg (base.value q),show 0 ≤ ((2*ambient.card+2 : ℕ):ℤ) by positivity]
    · exact hR.magnitude a ha

end Lax902677Proofs.Compact.StageBatch

end

/-! ## Gap Jobs -/

section

/-! Restore a family of long gaps between labelled endpoints. Each
interior has disjoint keys and each gap restores its lower boundary. -/

namespace Lax902677Proofs.Compact

variable {V J : Type*} [DecidableEq V] {parent : V → V} {root : V}

structure TrunkGap (parent : V → V) where
  top : V
  bottom : V
  middle : List V
  chain : (top :: middle ++ [bottom]).IsChain (fun u v => parent v = u)
  nodup : middle.Nodup
  long : 54 ≤ middle.length+1

namespace TrunkGap

def job (g : TrunkGap parent) := StageBatch.longGap g.middle g.bottom

def height (n : ℕ) (H : ℤ) : ℤ :=
  140000*((2*n+2 : ℕ):ℤ)+6*(((n+1 : ℕ):ℤ)+2*H)

theorem install (g : TrunkGap parent) (P : PartialRows parent root) (ambient : Finset V)
    (hTop : g.top ∈ P.used) (hBottom : g.bottom ∈ P.temporary)
    (hInside : g.middle.toFinset ⊆ ambient)
    (H : ℤ) (hH : 0 ≤ H) (hBound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    g.job.Installable P ambient (height ambient.card H) 0 := by
  obtain ⟨hq,hq₀⟩ := P.temporary_used _ hBottom
  have hq' := P.value_nonzero_of_ne_root hq hq₀
  have hA := hBound _ (P.value_mem_rows hTop)
  have hB := hBound _ (P.value_mem_rows hq)
  have hLen := g.long
  have hPath := g.chain
  by_cases he : g.top = root
  · have hN := g.nodup
    unfold job
    cases hm : g.middle with
    | nil => simp [hm] at hLen
    | cons v l =>
      rw [hm,List.length_cons] at hLen
      rw [hm] at hN hPath hInside
      have hs := List.isChain_cons_cons.mp hPath
      exact StageBatch.longGap_from_root_installable P l hN hq hq' (hs.1.trans he) hs.2
        (by omega) ambient hInside _ _ (by unfold height; omega)
  · exact StageBatch.longGap_installable P g.middle g.nodup hTop hq (P.value_nonzero_of_ne_root hTop he)
      hq' hPath (by omega) ambient hInside _ _ (by unfold height; omega)

set_option maxHeartbeats 600000 in
theorem run [Fintype J] (g : J → TrunkGap parent)
    (hDis : Pairwise (fun i j => Disjoint (g i).middle.toFinset (g j).middle.toFinset))
    (hInj : Function.Injective (fun i => (g i).bottom))
    (P : PartialRows parent root) (hP : P.Balanced 0)
    (ambient : Finset V) (hUse : ∀ v ∈ P.used, v ∈ ambient)
    (hTop : ∀ i, (g i).top ∈ P.used) (hBottom : ∀ i, (g i).bottom ∈ P.temporary)
    (hInside : ∀ i, (g i).middle.toFinset ⊆ ambient)
    (hFree : ∀ i v, v ∈ (g i).middle → v ∉ P.used)
    (H : ℤ) (hH : 0 ≤ H) (hBound : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ H) :
    ∃ Q : PartialRows parent root, RoundPiece.Keeps P Q ∧ Q.Balanced 0 ∧
      (∀ v, v ∈ Q.used ↔ v ∈ P.used ∨ ∃ i, v ∈ (g i).middle) ∧
      (∀ v, v ∈ Q.temporary ↔ v ∈ P.temporary ∧ ¬ ∃ i, (g i).bottom = v) ∧
      ∀ a ∈ Q.rows.map Prod.snd, |a| ≤ height ambient.card H := by
  classical
  let jobs := (Finset.univ : Finset J).toList.map (fun i => (g i).job)
  have hFoot (i) : (g i).job.footprint = (g i).middle.toFinset := Finset.union_empty _
  have hMem (A) : A ∈ jobs ↔ ∃ i, (g i).job = A := by simp [jobs]
  have hI : jobs.Pairwise StageBatch.Independent := by
    unfold jobs
    rw [List.pairwise_map]
    apply (Finset.univ : Finset J).nodup_toList.imp
    intro i j h
    constructor
    · rw [hFoot,hFoot]
      exact hDis h
    · change Disjoint {(g i).bottom} {(g j).bottom}
      exact Finset.disjoint_singleton.mpr (hInj.ne h)
  obtain ⟨R,hR⟩ := StageBatch.exists_stage_patch jobs hI P P (RoundPiece.Keeps.refl _) ambient hUse
    (by
      intro A hA
      obtain ⟨i,rfl⟩ := (hMem A).mp hA
      rw [hFoot]
      exact hInside i) (height ambient.card H) 0 hP (by
      intro A hA
      obtain ⟨i,rfl⟩ := (hMem A).mp hA
      refine ⟨?_,Finset.singleton_subset_iff.mpr (hBottom i)⟩
      rw [hFoot]
      exact fun v hv => hFree i v (List.mem_toFinset.mp hv)) (by
      intro A hA
      obtain ⟨i,rfl⟩ := (hMem A).mp hA
      exact (g i).install P ambient (hTop i) (hBottom i) (hInside i) H hH hBound)
  have hNone := StageBatch.merge_optional_empty (batches := jobs) (by
    intro A hA
    obtain ⟨i,rfl⟩ := (hMem A).mp hA
    rfl)
  have hKeys : (R.newRows.map Prod.fst).toFinset = (StageBatch.merge jobs).required := by
    apply Finset.Subset.antisymm _ hR.required
    simpa only [StageBatch.footprint,hNone,Finset.union_empty] using hR.footprint
  refine ⟨R.apply,(RoundPiece.Keeps.refl _).extend R,hR.balanced,?_,?_,?_⟩
  · intro v
    rw [R.used_append,List.mem_append,← List.mem_toFinset (l := R.newRows.map Prod.fst),hKeys,
      StageBatch.merge_required_iff]
    simp [jobs,job,StageBatch.longGap]
  · intro v
    change v ∈ (P.temporary \ R.restore) ∪ R.newTemporary ↔ _
    rw [hR.no_temp,Finset.union_empty,Finset.mem_sdiff,hR.restore,StageBatch.merge_restore_iff]
    simp [jobs,job,StageBatch.longGap,eq_comm]
  · intro a ha
    rw [R.values_append,List.mem_append] at ha
    exact ha.elim (fun h => (hBound _ h).trans (by unfold height; omega)) (hR.magnitude a)

end TrunkGap
end Lax902677Proofs.Compact

end

/-! ## Run Gaps -/

section

/-! Enumerate the long gaps on all split runs and locate their ends. -/

namespace Lax902677Proofs.Compact.ParentDepth.RunAtlas

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V}
  {D H : Finset V} (A : RunAtlas Q D H)

abbrev GapIndex := Σ v : A.longEnds, (A.windows v).lower

noncomputable def gap (j : A.GapIndex) : TrunkGap Q.parent where
  top := Q.ancestor ((A.windows j.1).next j.2) j.1.val
  bottom := Q.ancestor j.2.val j.1.val
  middle := Q.gapMiddle j.1.val j.2.val ((A.windows j.1).next j.2)
  chain := Q.gapMiddle_chain ((A.windows j.1).next_mem j.2).2
  nodup := Q.gapMiddle_nodup (((A.windows j.1).next_bounds j.2).2.trans (A.end_depth j.1.property))
  long := by
    rw [gapMiddle_length]
    have := ((A.windows j.1).next_bounds j.2).1
    omega

theorem gap_bottom_injective : Function.Injective (fun i => (A.gap i).bottom) := by
  rintro ⟨v,l⟩ ⟨w,m⟩ he
  have hv := (A.windows v).lower_bound l.property
  have hw := (A.windows w).lower_bound m.property
  obtain ⟨h,h'⟩ := A.run_unique v.property w.property
    (show l.val < Q.runLength A.split v by omega) (show m.val < Q.runLength A.split w by omega) he
  have heq : v = w := Subtype.ext h
  subst w
  exact congrArg (fun i => Sigma.mk v i : (A.windows v).lower → A.GapIndex) (Subtype.ext h')

theorem gap_disjoint : Pairwise (fun i j => Disjoint (A.gap i).middle.toFinset (A.gap j).middle.toFinset) := by
  rintro ⟨v,l⟩ ⟨w,m⟩ hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hi',he⟩ := Q.gapMiddle_mem.mp (List.mem_toFinset.mp hx)
  obtain ⟨j,hj,hj',he'⟩ := Q.gapMiddle_mem.mp (List.mem_toFinset.mp hy)
  change l.val < i at hi
  change i < (A.windows v).next l at hi'
  change m.val < j at hj
  change j < (A.windows w).next m at hj'
  obtain ⟨h,hij⟩ := A.run_unique v.property w.property
    (hi'.trans_le ((A.windows v).next_bounds l).2)
    (hj'.trans_le ((A.windows w).next_bounds m).2) (he.trans he'.symm)
  have heq : v = w := Subtype.ext h
  subst w
  rcases lt_trichotomy l.val m.val with h|h|h
  · have := (A.windows v).ordered h
    omega
  · have h' : l = m := Subtype.ext h
    subst m
    exact hne rfl
  · have := (A.windows v).ordered h
    omega

theorem gap_top (i : A.GapIndex) : (A.gap i).top ∈ Q.fixedShort A.split ∨
    ∃ s ∈ A.selected, A.lower s = (A.gap i).top := by
  change Q.ancestor ((A.windows i.1).next i.2) i.1.val ∈ _ ∨ _
  rcases (A.windows i.1).mem_upper.mp ((A.windows i.1).next_mem i.2).1 with he|⟨e,he,hu⟩
  · rw [he]
    exact Or.inl (Finset.mem_union_left _ (Q.run_last_split A.split _))
  obtain ⟨s,hs,hv,rfl⟩ := A.cut_iff.mp he
  exact Or.inr ⟨s,hs,congrArg₂ Q.ancestor hu hv⟩

theorem gap_bottom_iff (x : V) : (∃ i, (A.gap i).bottom = x) ↔
    x ∈ A.longEnds ∨ ∃ s ∈ A.selected, A.upper s = x := by
  constructor
  · rintro ⟨⟨v,l⟩,rfl⟩
    change Q.ancestor l.val v.val ∈ _ ∨ ∃ s ∈ A.selected, A.upper s = Q.ancestor l.val v.val
    rcases (A.windows v).mem_lower.mp l.property with hl|⟨e,he,hu⟩
    · rw [hl]
      exact Or.inl v.property
    · obtain ⟨s,hs,hv,rfl⟩ := A.cut_iff.mp he
      exact Or.inr ⟨s,hs,congrArg₂ Q.ancestor hu hv⟩
  · rintro (h|⟨s,hs,rfl⟩)
    · let v : A.longEnds := ⟨x,h⟩
      exact ⟨⟨v,⟨0,(A.windows v).mem_lower.mpr (.inl rfl)⟩⟩,rfl⟩
    · let v : A.longEnds := ⟨s.1,A.selected_end hs⟩
      have he : A.interval s ∈ (A.windows v).cuts := A.cut_iff.mpr ⟨s,hs,rfl,rfl⟩
      exact ⟨⟨v,⟨(A.interval s).2,(A.windows v).mem_lower.mpr (.inr ⟨_,he,rfl⟩)⟩⟩,rfl⟩

end Lax902677Proofs.Compact.ParentDepth.RunAtlas

end

/-! ## Run Coverage -/

section

/-! Every trunk vertex lies in the fixed part, one of the marked
subpaths, or the interior of one of the long gaps. -/

namespace Lax902677Proofs.Compact.ParentDepth.RunAtlas

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : ParentDepth V}
  {D H : Finset V} (A : RunAtlas Q D H)

def marked (s : V × ℕ) := insert (A.upper s) (insert (A.lower s) (A.inside s))

theorem marked_iff {s : V × ℕ} {x : V} :
    x ∈ A.marked s ↔ ∃ i ∈ Finset.Icc (A.interval s).1 (A.interval s).2, Q.ancestor i s.1 = x := by
  have h := (A.slice s).bounds s.2
  change placeStart s.2 ≤ (A.interval s).1 ∧ (A.interval s).1 < (A.interval s).2 ∧ _ at h
  simp only [marked,Finset.mem_insert,upper,lower,inside,Finset.mem_image,Finset.mem_Ioo,Finset.mem_Icc]
  constructor
  · rintro (rfl|rfl|⟨i,hi,he⟩)
    · exact ⟨_,⟨h.2.1.le,le_rfl⟩,rfl⟩
    · exact ⟨_,⟨le_rfl,h.2.1.le⟩,rfl⟩
    · exact ⟨i,⟨hi.1.le,hi.2.le⟩,he⟩
  · rintro ⟨i,hi,rfl⟩
    rcases hi.2.eq_or_lt with he|he
    · exact Or.inl (congrArg (fun j => Q.ancestor j s.1) he)
    rcases hi.1.eq_or_lt with hl|hl
    · exact Or.inr (Or.inl (congrArg (fun j => Q.ancestor j s.1) hl.symm))
    exact Or.inr (Or.inr ⟨i,⟨hl,he⟩,rfl⟩)

theorem marked_subset (s) : A.marked s ⊆ Q.placeVertices s := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := A.marked_iff.mp hx
  have hi' := Finset.mem_Icc.mp hi
  have hh := (A.slice s).bounds s.2
  change placeStart s.2 ≤ (A.interval s).1 ∧ _ ∧ (A.interval s).2 ≤ placeEnd s.2 at hh
  exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr ⟨hh.1.trans hi'.1,hi'.2.trans hh.2.2⟩,rfl⟩

theorem gap_inside (j : A.GapIndex) {x} (h : x ∈ (A.gap j).middle) :
    x ∈ D ∧ x ∉ Q.fixedShort A.split ∧ ∀ s ∈ A.selected, x ∉ A.marked s := by
  obtain ⟨i,hi,hi',rfl⟩ := Q.gapMiddle_mem.mp h
  have hLess := hi'.trans_le ((A.windows j.1).next_bounds j.2).2
  have hEnd := j.1.property
  have hD := Q.run_subset A.split A.closed
    (Finset.mem_filter.mp (Finset.mem_filter.mp hEnd).1).1
  refine ⟨Finset.mem_of_mem_erase (hD (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hLess,rfl⟩)),
    A.interior_avoids_fixed hEnd hLess (Nat.zero_lt_of_lt hi),?_⟩
  intro s hs he
  obtain ⟨m,hm,hEq⟩ := A.marked_iff.mp he
  have hUp := (Finset.mem_Icc.mp hm).2
  have hb := (A.selected_bounds hs).2.2
  have hlt : m < Q.runLength A.split s.1 := by omega
  obtain ⟨hv,rfl⟩ := A.run_unique (A.selected_end hs) hEnd hlt hLess hEq
  exact (A.windows j.1).gap_avoids j.2 hi hi' (A.interval s) (A.cut_iff.mpr ⟨s,hs,hv,rfl⟩) hm

theorem covers {x : V} (hx : x ∈ D) :
    x ∈ Q.fixedShort A.split ∨ (∃ s ∈ A.selected, x ∈ A.marked s) ∨ ∃ j, x ∈ (A.gap j).middle := by
  by_cases hf : x ∈ Q.fixedShort A.split
  · exact Or.inl hf
  obtain ⟨v,hv,i,hi,rfl⟩ := A.long_covers hx hf
  let w : A.longEnds := ⟨v,hv⟩
  rcases (A.windows w).covers hi with ⟨e,he,hin⟩|⟨l,hl,hu⟩
  · obtain ⟨s,hs,hv',rfl⟩ := A.cut_iff.mp he
    exact Or.inr (Or.inl ⟨s,hs,A.marked_iff.mpr ⟨i,hin,congrArg (Q.ancestor i) hv'⟩⟩)
  rcases hl.eq_or_lt with h|h
  · have he : ∃ j, (A.gap j).bottom = Q.ancestor i v :=
      ⟨⟨w,l⟩,congrArg (fun m => Q.ancestor m v) h⟩
    rcases (A.gap_bottom_iff _).mp he with hEnd|⟨s,hs,he'⟩
    · exact Or.inl (A.longEnd_fixed hEnd)
    · exact Or.inr (Or.inl ⟨s,hs,Finset.mem_insert.mpr (Or.inl he'.symm)⟩)
  · exact Or.inr (Or.inr ⟨⟨w,l⟩,Q.gapMiddle_mem.mpr ⟨i,h,hu,rfl⟩⟩)

end Lax902677Proofs.Compact.ParentDepth.RunAtlas

end

/-! ## Run Lift -/

section

/-! Lift the gap partition and the marked path coordinates from the
nonleaf skeleton to the ambient tree. -/

namespace Lax902677Proofs.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core} (A : RunAtlas (P.restrict core hRoot hClosed) D H)

def liftGap (g : TrunkGap (P.restrict core hRoot hClosed).parent) : TrunkGap P.parent where
  top := g.top.val
  bottom := g.bottom.val
  middle := g.middle.map Subtype.val
  chain := by
    have h : ((g.top :: g.middle ++ [g.bottom]).map Subtype.val).IsChain (fun a b => P.parent b = a) := by
      rw [List.isChain_map]
      exact g.chain.imp (fun {_ _} he => congrArg Subtype.val he)
    simpa using h
  nodup := g.nodup.map Subtype.val_injective
  long := by rw [List.length_map]; exact g.long

noncomputable def originalGap (i : A.GapIndex) := P.liftGap hRoot hClosed (A.gap i)

theorem originalGap_disjoint :
    Pairwise (fun i j => Disjoint (P.originalGap hRoot hClosed A i).middle.toFinset
      (P.originalGap hRoot hClosed A j).middle.toFinset) := by
  intro i j hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨y,hy,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have e : y = x := Subtype.ext he
  subst y
  exact Finset.disjoint_left.mp (A.gap_disjoint hne) (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)

theorem originalGap_inj :
    Function.Injective (fun i => (P.originalGap hRoot hClosed A i).bottom) :=
  fun _ _ he => A.gap_bottom_injective (Subtype.ext he)

noncomputable def atlasPath (s : A.selected) : PathPlace P.parent :=
  P.fullPathPlace hRoot hClosed A.split (A.valid s.property)

theorem atlasPath_pos (s : A.selected) {j : ℕ} (hj : j ≤ 24) :
    (P.atlasPath hRoot hClosed A s).atPos j =
      ((P.restrict core hRoot hClosed).ancestor (placeEnd s.val.2-j) s.val.1).val := by
  change ((P.restrict core hRoot hClosed).ancestor (placeEnd s.val.2-j%25) s.val.1).val = _
  rw [Nat.mod_eq_of_lt (show j < 25 by omega)]

theorem atlas_upper (s : A.selected) : (A.upper s.val).val =
    (P.atlasPath hRoot hClosed A s).atPos (A.slice s.val).first :=
  (P.atlasPath_pos hRoot hClosed A s ((A.slice s.val).lt.le.trans (A.slice s.val).bound)).symm

theorem atlas_lower (s : A.selected) : (A.lower s.val).val =
    (P.atlasPath hRoot hClosed A s).atPos (A.slice s.val).last :=
  (P.atlasPath_pos hRoot hClosed A s (A.slice s.val).bound).symm

theorem atlas_inside_iff (s : A.selected) (x : V) :
    x ∈ (A.inside s.val).image Subtype.val ↔
      ∃ j, (A.slice s.val).first < j ∧ j < (A.slice s.val).last ∧
        (P.atlasPath hRoot hClosed A s).atPos j = x := by
  let e := placeEnd s.val.2
  let l := (A.slice s.val).first
  let r := (A.slice s.val).last
  have hb : r ≤ 24 := (A.slice s.val).bound
  have he : 24 ≤ e := Nat.le_add_left _ _
  let Q := P.restrict core hRoot hClosed
  change x ∈ ((Finset.Ioo (e-r) (e-l)).image (fun i => Q.ancestor i s.val.1)).image Subtype.val ↔
    ∃ j, l < j ∧ j < r ∧ (P.atlasPath hRoot hClosed A s).atPos j = x
  constructor
  · intro hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha,hb'⟩ := Finset.mem_Ioo.mp hi
    refine ⟨e-i,by omega,by omega,?_⟩
    rw [P.atlasPath_pos hRoot hClosed A s (by omega)]
    change (Q.ancestor (e-(e-i)) s.val.1).val = _
    rw [show e-(e-i) = i by omega]
  · rintro ⟨j,hj,hj',rfl⟩
    rw [P.atlasPath_pos hRoot hClosed A s (by omega)]
    exact Finset.mem_image_of_mem Subtype.val (Finset.mem_image.mpr
      ⟨e-j,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,rfl⟩)

end Lax902677Proofs.Compact.ParentDepth

end

/-! ## Marked Paths -/

section

/-! A marked subpath has two assigned boundary vertices. Its internal
vertices are left for repair, closing, or the last saved place. -/

namespace Lax902677Proofs.Compact

variable {V I J : Type*} [DecidableEq V] {parent : V → V}

structure MarkedPath (parent : V → V) where
  path : PathPlace parent
  slice : PathSlice

namespace MarkedPath

variable (s : MarkedPath parent)

def upper := s.path.atPos s.slice.first
def lower := s.path.atPos s.slice.last
def inside := (Finset.Ioo s.slice.first s.slice.last).image s.path.atPos
def endpoints : Finset V := {s.upper,s.lower}
def span := s.endpoints ∪ s.inside

theorem inside_iff {v : V} : v ∈ s.inside ↔
    ∃ j, s.slice.first < j ∧ j < s.slice.last ∧ s.path.atPos j = v := by
  simp [inside,and_assoc]

theorem upper_ne_lower : s.upper ≠ s.lower :=
  s.path.atPos_ne (by have := s.slice.lt; have := s.slice.bound; omega)
    (by have := s.slice.bound; omega) s.slice.lt.ne

theorem inside_away : Disjoint s.inside s.endpoints := by
  apply Finset.disjoint_left.mpr
  intro v hv he
  obtain ⟨j,hj,hj',rfl⟩ := s.inside_iff.mp hv
  have hb := s.slice.bound
  rcases Finset.mem_insert.mp he with he|he
  · exact s.path.atPos_ne (by omega) (by omega) hj.ne' he
  · exact s.path.atPos_ne (by omega) (by omega) hj'.ne (Finset.mem_singleton.mp he)

theorem span_subset : s.span ⊆ s.path.windowSites := by
  intro v hv
  rcases Finset.mem_union.mp hv with h|h
  · rcases Finset.mem_insert.mp h with rfl|h
    · exact s.path.atPos_mem _
    · exact (Finset.mem_singleton.mp h).symm ▸ s.path.atPos_mem _
  · obtain ⟨j,_,_,rfl⟩ := s.inside_iff.mp h
    exact s.path.atPos_mem _

theorem upper_mem : s.upper ∈ s.span := Finset.mem_union_left _ (Finset.mem_insert_self _ _)

theorem lower_mem : s.lower ∈ s.span := Finset.mem_union_left _ (by simp [endpoints])

theorem inside_subset : s.inside ⊆ s.span := Finset.subset_union_right

end MarkedPath

structure TrunkPartition (D : ParentDepth V) (fixed trunk : Finset V)
    (mark : I → MarkedPath D.parent) (gap : J → TrunkGap D.parent) : Prop where
  windows : Pairwise (fun a b => Disjoint (mark a).path.windowSites (mark b).path.windowSites)
  spanFixed : ∀ i, Disjoint (mark i).span fixed
  spanTrunk : ∀ i, (mark i).span ⊆ trunk
  gapDisjoint : Pairwise (fun a b => Disjoint (gap a).middle.toFinset (gap b).middle.toFinset)
  unique : Function.Injective (fun a => (gap a).bottom)
  top : ∀ j, (gap j).top ∈ fixed ∨ ∃ i, (mark i).lower = (gap j).top
  bottom : ∀ v, (∃ j, (gap j).bottom = v) ↔
    (v ∈ fixed ∧ v ≠ D.root ∧ D.parent v ∉ fixed) ∨ ∃ i, (mark i).upper = v
  middle : ∀ j v, v ∈ (gap j).middle → v ∈ trunk ∧ v ∉ fixed ∧ ∀ i, v ∉ (mark i).span
  cover : ∀ v ∈ trunk, v ∈ fixed ∨ (∃ i, v ∈ (mark i).span) ∨ ∃ j, v ∈ (gap j).middle

namespace ParentDepth

variable [Fintype V] (P : ParentDepth V) {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core)
  {D H : Finset core} (A : RunAtlas (P.restrict core hRoot hClosed) D H)

noncomputable def atlasMark (s : A.selected) : MarkedPath P.parent :=
  ⟨P.atlasPath hRoot hClosed A s,A.slice s.val⟩

theorem atlasMark_span (s : A.selected) :
    (P.atlasMark hRoot hClosed A s).span = (A.marked s.val).image Subtype.val := by
  have he : (P.atlasMark hRoot hClosed A s).inside = (A.inside s.val).image Subtype.val := by
    ext x
    rw [MarkedPath.inside_iff,P.atlas_inside_iff]
    rfl
  rw [MarkedPath.span,he,RunAtlas.marked,Finset.image_insert,Finset.image_insert,
    P.atlas_upper,P.atlas_lower]
  simp [MarkedPath.endpoints,MarkedPath.upper,MarkedPath.lower,atlasMark]

end ParentDepth
end Lax902677Proofs.Compact

end
