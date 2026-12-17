import Lax902677Proofs.IntegerRayRouting

/-! ## Interval -/

section

/-! The bounded overshoot in the compact manuscript's interval construction. -/

namespace Lax902677Proofs.Compact

open IntegerRayRouting

structure IntervalPath (A B r d : ℤ) where
  width : ℤ
  vertices : List ℤ
  width_lower : d ≤ width
  width_upper : width ≤ d + A * B
  width_zero : d = 0 → width = 0
  nodup : vertices.Nodup
  first : vertices.head? = some (r - d)
  last : vertices.getLast? = some r
  inside : ∀ x ∈ vertices, x ∈ Set.Icc (r - width) r
  moves : vertices.IsChain (fun x y => y = x + B ∨ y = x - A)

theorem interval_path {A B r d : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hAB : IsCoprime A B) (hd : 0 ≤ d) : Nonempty (IntervalPath A B r d) := by
  classical
  by_cases hd₀ : d = 0
  · subst d
    refine ⟨⟨0,[r],by simp, by positivity, fun _ => rfl, by simp, by simp, by simp, ?_, by simp⟩⟩
    simp
  let s : ℤ := d - r
  let t : ℤ := -r
  have hst : t ≤ s := by dsimp [s,t]; omega
  obtain ⟨m, -, hm, hs, ht⟩ :=
    coprime_ray_meeting (s := s) (t := t) (lo := s) hB hA hAB.symm le_rfl hst
  obtain ⟨P, hStart, hFinish, hMeeting, -, -⟩ :=
    least_meeting (A := B) (B := A) (lo := s) (cap := m) hA {s} {t}
      (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
      (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ le_rfl)
      (by intro a ha b hb; obtain rfl := Finset.mem_singleton.mp ha
          obtain rfl := Finset.mem_singleton.mp hb
          exact ⟨m,le_rfl,hs,ht⟩)
      (by intro x hx y hy hne; exact (hne ((Finset.mem_singleton.mp hx).trans
          (Finset.mem_singleton.mp hy).symm)).elim)
      (by intro x hx y hy hne; exact (hne ((Finset.mem_singleton.mp hx).trans
          (Finset.mem_singleton.mp hy).symm)).elim)
  have hS : P.start = s := Finset.mem_singleton.mp hStart
  have hT : P.finish = t := Finset.mem_singleton.mp hFinish
  have hLow : s ≤ P.meeting := hS ▸ start_le_of_mem hA.le P.meeting_right
  let width : ℤ := P.meeting + r
  refine ⟨⟨width,P.vertices.map Neg.neg,?_,?_, (fun h => (hd₀ h).elim),
    (P.vertices_nodup hB hA).map neg_injective,?_,?_,?_,?_⟩⟩
  · dsimp [s,width] at *
    omega
  · have hUpper := hMeeting.trans_lt hm
    dsimp [s,width] at *
    rw [mul_comm B A] at hUpper
    omega
  · rw [List.head?_map, P.vertices_head, hS]
    simp only [Option.map_some, Option.some.injEq, s]
    omega
  · rw [List.getLast?_map, P.vertices_last, hT]
    simp [t]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hy₁, hy₂⟩ := (P.vertices_mem hB hA y).mp hy
    have hFloor : t ≤ y := by
      rcases hy₁ with h | h
      · exact hst.trans <| hS ▸ start_le_of_mem hA.le h
      · exact hT ▸ start_le_of_mem hB.le h
    change y ≤ P.meeting at hy₂
    change r - width ≤ -y ∧ -y ≤ r
    dsimp [t,width] at *
    omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < P.vertices.length := by simpa using hi
    have hh := List.isChain_iff_getElem.mp P.vertices_steps i hi'
    simp only [List.getElem_map]
    rcases hh with h | h
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem unit_interval_path {r d : ℤ} (hd : 0 ≤ d) : Nonempty (IntervalPath 0 1 r d) := by
  let vertices := (List.range (d.toNat + 1)).map (fun i : ℕ => r - d + (i : ℤ))
  have hiNat := Int.toNat_of_nonneg hd
  refine ⟨⟨d, vertices, le_rfl, by simp, id,?_,?_,?_,?_,?_⟩⟩
  · exact List.nodup_range.map (fun i j h => by
      have he : (i : ℤ) = j := by omega
      exact_mod_cast he)
  · simp [vertices, List.head?_eq_getElem?]
  · rw [show vertices = ((List.range d.toNat).map (fun i : ℕ => r - d + (i : ℤ))) ++ [r] by
      change ((List.range (d.toNat + 1)).map (fun i : ℕ => r - d + (i : ℤ))) = _
      rw [List.range_succ, List.map_append]
      simp [hiNat]]
    simp
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    change r - d ≤ r - d + (i : ℤ) ∧ r - d + (i : ℤ) ≤ r
    omega
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [vertices, List.getElem_map, List.getElem_range, Nat.cast_add, Nat.cast_one]
    exact Or.inl (by omega)

namespace IntervalPath

variable {A B r d : ℤ} (P : IntervalPath A B r d)

def arrows : List (ℤ × ℤ) := P.vertices.dropLast.zip P.vertices.tail

theorem rows : P.arrows.map Prod.fst = P.vertices.dropLast :=
  List.map_fst_zip (by simp)

theorem colours : P.arrows.map Prod.snd = P.vertices.tail :=
  List.map_snd_zip (by simp)

theorem rows_nodup : (P.arrows.map Prod.fst).Nodup := by
  rw [P.rows]
  exact P.nodup.sublist (List.dropLast_sublist _)

theorem colours_nodup : (P.arrows.map Prod.snd).Nodup := by
  rw [P.colours]
  exact P.nodup.sublist (List.tail_sublist _)

theorem arrows_moves (e : ℤ × ℤ) (he : e ∈ P.arrows) :
    e.2 = e.1 + B ∨ e.2 = e.1 - A := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i + 1 < P.vertices.length := by
    simp only [arrows, List.length_zip, List.length_dropLast, List.length_tail, min_self] at hi
    omega
  have h := List.isChain_iff_getElem.mp P.moves i hi'
  simpa only [arrows, List.getElem_zip, List.getElem_dropLast, List.getElem_tail] using h

theorem arrow_nonzero (e : ℤ × ℤ) (he : e ∈ P.arrows) : e.2-e.1 ≠ 0 := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
  have hI : i+1 < P.vertices.length := by
    simp only [arrows,List.length_zip,List.length_dropLast,List.length_tail,min_self] at hi
    omega
  simp only [arrows,List.getElem_zip,List.getElem_dropLast,List.getElem_tail]
  intro h
  have he : P.vertices[i+1] = P.vertices[i] := sub_eq_zero.mp h
  have hj : i+1 = i := P.nodup.getElem_inj_iff.mp he
  omega

theorem length_le : (P.arrows.length : ℤ) ≤ P.width := by
  have hWidth := P.width_lower
  have hSubset : P.vertices.toFinset ⊆ Finset.Icc (r - P.width) r := by
    intro x hx
    exact Finset.mem_Icc.mpr (P.inside x (List.mem_toFinset.mp hx))
  have hCard := Finset.card_le_card hSubset
  have hNodup := List.toFinset_card_of_nodup P.nodup
  have hWidth0 : 0 ≤ P.width := by
    have hr := List.mem_of_getLast? P.last
    have h := (P.inside r hr).1
    change r - P.width ≤ r at h
    omega
  have hSize := Int.card_Icc_of_le (a := r - P.width) (b := r) (by omega)
  rw [hNodup] at hCard
  have hLE : (P.vertices.length : ℤ) ≤ P.width + 1 := by
    have h' : (P.vertices.length : ℤ) ≤ ((Finset.Icc (r - P.width) r).card : ℤ) := by exact_mod_cast hCard
    omega
  have hpos : 0 < P.vertices.length := List.length_pos_iff.mpr <| by
    intro h
    simpa [h] using P.first
  simp only [arrows, List.length_zip, List.length_dropLast, List.length_tail, min_self]
  omega

theorem balance :
    (r :: (P.arrows.map Prod.fst)).Perm ((r - d) :: (P.arrows.map Prod.snd)) := by
  rw [P.rows, P.colours]
  have hHead : (r - d) :: P.vertices.tail = P.vertices := by
    cases h : P.vertices with
    | nil => have h' := P.first; simp [h] at h'
    | cons v vs =>
      have he := P.first
      simp only [h, List.head?_cons, Option.some.injEq] at he
      simp [he]
  have hTail : P.vertices.dropLast ++ [r] = P.vertices :=
    List.dropLast_append_getLast? _ (by simp [P.last])
  rw [hHead]
  exact (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq hTail)

end IntervalPath

end Lax902677Proofs.Compact

end

/-! ## Closing Interval -/

section

/-! Reserve exact integer offsets at the second input of a closing triple. -/

namespace Lax902677Proofs.Compact

def reservedOffsets (L : ℕ) : List ℤ :=
  (List.range L).map (fun i => -((i+1 : ℕ) : ℤ))

theorem reservedOffsets_nodup (L : ℕ) : (reservedOffsets L).Nodup :=
  List.nodup_range.map (by
    intro a b h
    have : -((a+1 : ℕ) : ℤ) = -((b+1 : ℕ) : ℤ) := h
    omega)

theorem mem_reservedOffsets {L : ℕ} {v : ℤ} :
    v ∈ reservedOffsets L ↔ -(L : ℤ) ≤ v ∧ v < 0 := by
  rw [reservedOffsets,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have := List.mem_range.mp hi
    omega
  · intro h
    let i := (-v-1).toNat
    have hi : (i : ℤ) = -v-1 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,List.mem_range.mpr (by omega),by push_cast; omega⟩

theorem interval_rows_inside_offsets {A B s d : ℤ} (P : IntervalPath A B s d) {L : ℕ}
    (hL : P.width ≤ (L : ℤ)) {r : ℤ} (hr : r ∈ P.arrows.map Prod.fst) :
    r-s ∈ reservedOffsets L := by
  rw [P.rows] at hr
  have hInside := P.inside r ((List.dropLast_sublist _).subset hr)
  have hLast : P.vertices.dropLast ++ [s] = P.vertices :=
    List.dropLast_append_getLast? _ P.last
  have hNo : s ∉ P.vertices.dropLast := by
    have h := List.nodup_append.mp (hLast ▸ P.nodup)
    exact fun hs => h.2.2 _ hs _ (by simp) rfl
  have hNe : r ≠ s := fun h => hNo (h ▸ hr)
  apply mem_reservedOffsets.mpr
  change s-P.width ≤ r ∧ r ≤ s at hInside
  omega

end Lax902677Proofs.Compact

end
