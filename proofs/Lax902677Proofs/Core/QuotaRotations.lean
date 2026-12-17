import Lax902677Proofs.ResidualLeafRoutes
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.Replicate

/-! ## Rotation Blocks -/

section

/-! Exact interval rotations and tightly placed integral zero-sum cycles. -/

namespace Lax902677Proofs.Compact

open IntegerRoutes

structure BalancedBlock (origin width : ℤ) (shifts : List ℤ) where
  arrows : List (ℤ × ℤ)
  shifts_perm : (arrows.map (fun e => e.2 - e.1)).Perm shifts
  rows_nodup : (arrows.map Prod.fst).Nodup
  columns_nodup : (arrows.map Prod.snd).Nodup
  balanced : (arrows.map Prod.fst).Perm (arrows.map Prod.snd)
  inside : ∀ e ∈ arrows, e.1 ∈ Set.Ico origin (origin + width) ∧
    e.2 ∈ Set.Ico origin (origin + width)

namespace BalancedBlock

def empty (origin : ℤ) : BalancedBlock origin 0 [] :=
  ⟨[], .nil, .nil, .nil, .nil, fun _ h => (List.not_mem_nil h).elim⟩

def append {origin first second : ℤ} {xs ys : List ℤ}
    (X : BalancedBlock origin first xs) (Y : BalancedBlock (origin + first) second ys)
    (hFirst : 0 ≤ first) (hSecond : 0 ≤ second) :
    BalancedBlock origin (first + second) (xs ++ ys) := by
  have disjoint {pick : ℤ × ℤ → ℤ}
      (h₁ : (X.arrows.map pick).Nodup) (h₂ : (Y.arrows.map pick).Nodup)
      (hp : ∀ (a : ℤ × ℤ), pick a = a.1 ∨ pick a = a.2) :
      ((X.arrows ++ Y.arrows).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨h₁,h₂,?_⟩
    rintro _ hu _ hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    have ha' := X.inside a ha
    have hb' := Y.inside b hb
    have ha'' : pick a < origin + first :=
      (hp a).elim (fun h => h.symm ▸ ha'.1.2) (fun h => h.symm ▸ ha'.2.2)
    have hb'' : origin + first ≤ pick b :=
      (hp b).elim (fun h => h.symm ▸ hb'.1.1) (fun h => h.symm ▸ hb'.2.1)
    exact ne_of_lt (ha''.trans_le hb'')
  refine ⟨X.arrows ++ Y.arrows, ?_, disjoint X.rows_nodup Y.rows_nodup (fun _ => Or.inl rfl),
    disjoint X.columns_nodup Y.columns_nodup (fun _ => Or.inr rfl), ?_, ?_⟩
  · rw [List.map_append]
    exact X.shifts_perm.append Y.shifts_perm
  · rw [List.map_append, List.map_append]
    exact X.balanced.append Y.balanced
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := X.inside e h
      change (_ ≤ _ ∧ _ < _) ∧ (_ ≤ _ ∧ _ < _)
      omega
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := Y.inside e h
      change (_ ≤ _ ∧ _ < _) ∧ (_ ≤ _ ∧ _ < _)
      omega

end BalancedBlock

def rotationShifts (a B : ℕ) : List ℤ :=
  List.replicate a (B : ℤ) ++ List.replicate B (-(a : ℤ))

def run (origin : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun i : ℕ => origin + (i : ℤ))

private theorem mem_run {origin x : ℤ} {n : ℕ} :
    x ∈ run origin n ↔ x ∈ Set.Ico origin (origin + (n : ℤ)) := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hi' := (List.mem_range.mp hi)
    change origin ≤ origin + (i : ℤ) ∧ origin + (i : ℤ) < origin + n
    omega
  · rintro ⟨hx₁,hx₂⟩
    refine List.mem_map.mpr ⟨(x - origin).toNat,List.mem_range.mpr ?_,?_⟩
    · omega
    · omega

private theorem run_nodup (origin : ℤ) (n : ℕ) : (run origin n).Nodup :=
  List.nodup_range.map (fun i j h => by
    have he : (i : ℤ) = j := add_left_cancel h
    exact_mod_cast he)

theorem run_append_nodup (origin : ℤ) (a b : ℕ) :
    (run origin a ++ run (origin + a) b).Nodup := by
  refine List.nodup_append.mpr ⟨run_nodup _ _,run_nodup _ _,?_⟩
  intro x hx y hy
  exact ne_of_lt ((mem_run.mp hx).2.trans_le (mem_run.mp hy).1)

theorem run_append_mem {origin x : ℤ} {a b : ℕ} :
    x ∈ run origin a ++ run (origin + a) b ↔ x ∈ Set.Ico origin (origin + a + b) := by
  simp only [List.mem_append, mem_run]
  change (origin ≤ x ∧ x < origin + a) ∨ (origin + a ≤ x ∧ x < origin + a + b) ↔
    origin ≤ x ∧ x < origin + a + b
  omega

/-- An entire block of B copies of -a and a copies of B rotates a full interval. -/
def exact_rotation (origin : ℤ) (a B : ℕ) :
    BalancedBlock origin ((a : ℤ) + B) (rotationShifts a B) := by
  let first := (List.range a).map (fun i : ℕ => (origin+(i : ℤ), origin+B+(i : ℤ)))
  let second := (List.range B).map (fun i : ℕ => (origin+a+(i : ℤ), origin+(i : ℤ)))
  have hRows : ((first ++ second).map Prod.fst) = run origin a ++ run (origin + a) B := by
    simp [first, second, run, Function.comp_def]
  have hCols : ((first ++ second).map Prod.snd) = run (origin + B) a ++ run origin B := by
    simp [first, second, run, Function.comp_def]
  refine ⟨first ++ second, ?_, hRows ▸ run_append_nodup _ _ _, ?_, ?_, ?_⟩
  · have h₁ : first.map (fun e => e.2 - e.1) = List.replicate a (B : ℤ) := by
      simp only [first, List.map_map, Function.comp_def, show ∀ i : ℕ, origin + B + (i : ℤ) -
        (origin + i) = B by intro i; ring, List.map_const', List.length_range]
    have h₂ : second.map (fun e => e.2 - e.1) = List.replicate B (-(a : ℤ)) := by
      simp only [second, List.map_map, Function.comp_def, show ∀ i : ℕ, origin + (i : ℤ) -
        (origin + a + i) = -(a : ℤ) by intro i; ring, List.map_const', List.length_range]
    rw [List.map_append,h₁,h₂,rotationShifts]
  · rw [hCols]
    exact List.nodup_append_comm.mp (run_append_nodup origin B a)
  · rw [hRows,hCols]
    refine ((List.perm_ext_iff_of_nodup (run_append_nodup origin a B)
      (run_append_nodup origin B a)).mpr ?_).trans (List.perm_append_comm)
    intro x
    simp only [run_append_mem]
    have he : origin + (a : ℤ) + B = origin + (B : ℤ) + a := by ring
    rw [he]
  · intro e he
    have hR : e.1 ∈ (first ++ second).map Prod.fst := List.mem_map.mpr ⟨e,he,rfl⟩
    have hC : e.2 ∈ (first ++ second).map Prod.snd := List.mem_map.mpr ⟨e,he,rfl⟩
    rw [hRows] at hR
    rw [hCols] at hC
    have hC' : e.2 ∈ run origin B ++ run (origin + B) a :=
      List.mem_append.mpr (List.mem_append.mp hC).symm
    refine ⟨?_, ?_⟩
    · simpa only [← add_assoc] using (run_append_mem.mp hR)
    · simpa only [← add_assoc, show origin + (B : ℤ) + a = origin + (a : ℤ) + B by ring]
        using (run_append_mem.mp hC')

def positiveMass (xs : List ℤ) : ℤ := (xs.map (fun v => max v 0)).sum

theorem positiveMass_nonnegative (xs : List ℤ) : 0 ≤ positiveMass xs := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨v,-,rfl⟩ := List.mem_map.mp hz
  exact le_max_right _ _

theorem positiveMass_append (xs ys : List ℤ) :
    positiveMass (xs ++ ys) = positiveMass xs + positiveMass ys := by simp [positiveMass]

theorem positiveMass_perm {xs ys : List ℤ} (h : xs.Perm ys) :
    positiveMass xs = positiveMass ys := (h.map _).sum_eq

theorem prefix_le_positiveMass (xs : List ℤ) (i : ℕ) : prefixSum xs i ≤ positiveMass xs := by
  induction xs generalizing i with
  | nil => simp [prefixSum,positiveMass]
  | cons x xs ih =>
    cases i with
    | zero => simpa [prefixSum] using positiveMass_nonnegative (x :: xs)
    | succ i =>
      change x + prefixSum xs i ≤ max x 0 + positiveMass xs
      exact add_le_add (le_max_left _ _) (ih i)

theorem positiveMass_eq_count {B : ℤ} (hB : 0 < B) (xs : List ℤ)
    (hShifts : ∀ x ∈ xs, x = B ∨ x < 0) :
    positiveMass xs = (xs.count B : ℤ) * B := by
  induction xs with
  | nil => simp [positiveMass]
  | cons x xs ih =>
    rw [show positiveMass (x :: xs) = max x 0 + positiveMass xs from rfl,
      ih (fun x hx => hShifts x (List.mem_cons_of_mem _ hx))]
    rcases hShifts x List.mem_cons_self with rfl | hx
    · simp [max_eq_left hB.le, Nat.cast_add, add_mul]
      ring
    · have hne : x ≠ B := by omega
      simp [max_eq_right hx.le,hne]

def positiveFirst (xs : List ℤ) : List ℤ :=
  xs.filter (fun x => decide (0 < x)) ++ xs.filter (fun x => !(decide (0 < x)))

theorem positiveFirst_perm (xs : List ℤ) : (positiveFirst xs).Perm xs := List.filter_append_perm _ _

theorem prefix_nonnegative_of_ordered (pos neg : List ℤ)
    (hPos : ∀ x ∈ pos, 0 ≤ x) (hNeg : ∀ x ∈ neg, x ≤ 0)
    (hTotal : 0 ≤ (pos ++ neg).sum) (i : ℕ) : 0 ≤ prefixSum (pos ++ neg) i := by
  by_cases h : i ≤ pos.length
  · rw [prefixSum,List.take_append_of_le_length h]
    exact List.sum_nonneg (fun x hx => hPos x (List.mem_of_mem_take hx))
  · have hDrop : ((pos ++ neg).drop i).sum ≤ 0 := by
      have sum_nonpos (xs : List ℤ) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          exact add_nonpos (h _ List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
      apply sum_nonpos
      rw [List.drop_append,List.drop_eq_nil_of_le (le_of_not_ge h),List.nil_append]
      exact fun x hx => hNeg x (List.mem_of_mem_drop hx)
    have hSplit := congrArg List.sum (List.take_append_drop i (pos ++ neg))
    rw [List.sum_append] at hSplit
    unfold prefixSum
    omega

theorem prefix_positiveFirst_nonnegative (xs : List ℤ) (h : 0 ≤ xs.sum) (i : ℕ) :
    0 ≤ prefixSum (positiveFirst xs) i := by
  apply prefix_nonnegative_of_ordered _ _ _ _ ((positiveFirst_perm xs).sum_eq.symm ▸ h)
  · intro x hx
    exact (of_decide_eq_true (List.mem_filter.mp hx).2).le
  · intro x hx
    have hn := (List.mem_filter.mp hx).2
    change (!decide (0 < x)) = true at hn
    by_contra! h
    simp [h] at hn

theorem positive_count_strict {B : ℤ} (hB : 0 < B) (xs : List ℤ)
    (hxNonempty : xs ≠ []) (hxSum : xs.sum = 0) (hShifts : ∀ x ∈ xs, x = B ∨ x < 0) :
    xs.count B < xs.length := by
  have hb : ∃ a ∈ xs, a ≠ B := by
    by_contra h
    have hs : ∀ x ∈ xs, x = B := fun x hx => Classical.byContradiction fun hn => h ⟨x,hx,hn⟩
    obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil hxNonempty
    have hp : 0 < x := hs x List.mem_cons_self ▸ hB
    have hy : 0 ≤ ys.sum :=
      List.sum_nonneg (fun y hy => hs y (List.mem_cons_of_mem _ hy) ▸ hB.le)
    rw [List.sum_cons] at hxSum
    omega
  exact List.count_lt_length_iff.mpr hb

/-- Move a minimal zero-sum block into exactly its positive displacement plus
one consecutive sites, which is the tight span estimate needed for rotations. -/
def tight_cycle (origin : ℤ) (xs : List ℤ) (hMin : IsMinimalZeroSum (xs : Multiset ℤ)) :
    BalancedBlock origin (positiveMass xs + 1) xs := by
  let path := positiveFirst xs
  let endpoint := origin + positiveMass xs
  have hPerm := positiveFirst_perm xs
  have hSum : xs.sum = 0 := hMin.2.1
  have hMin' : IsMinimalZeroSum (path : Multiset ℤ) :=
    (Multiset.coe_eq_coe.mpr hPerm).symm ▸ hMin
  obtain ⟨hr,hc,hp⟩ := cycle endpoint path hMin'
  refine ⟨arrows endpoint path, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arrowShifts]
    exact hPerm
  · simpa only [arrowRows] using hr
  · simpa only [arrowColumns] using hc
  · simpa only [arrowRows,arrowColumns] using hp
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    have hpos (j : ℕ) : 0 ≤ prefixSum path j :=
      prefix_positiveFirst_nonnegative xs (by omega : 0 ≤ xs.sum) j
    have htop (j : ℕ) : prefixSum path j ≤ positiveMass xs :=
      (prefix_le_positiveMass path j).trans_eq (positiveMass_perm hPerm)
    change (origin ≤ endpoint - prefixSum path (i.val+1) ∧ endpoint - prefixSum path (i.val+1) < _) ∧
      (origin ≤ endpoint - prefixSum path i.val ∧ endpoint - prefixSum path i.val < _)
    dsimp [endpoint]
    exact ⟨⟨by have h := htop (i.val+1); omega, by have h := hpos (i.val+1); omega⟩,
      ⟨by have h := htop i.val; omega, by have h := hpos i.val; omega⟩⟩

def cycleSiteCount (cycles : List (List ℤ)) : ℤ :=
  (cycles.map (fun xs => positiveMass xs + 1)).sum

theorem cycleSiteCount_nonnegative (cycles : List (List ℤ)) : 0 ≤ cycleSiteCount cycles := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨ys,-,rfl⟩ := List.mem_map.mp hx
  have h := positiveMass_nonnegative ys
  omega

def tight_cycles (origin : ℤ) (cycles : List (List ℤ))
    (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ)) :
    BalancedBlock origin (cycleSiteCount cycles) cycles.flatten := by
  induction cycles generalizing origin with
  | nil => exact BalancedBlock.empty origin
  | cons xs cycles ih =>
    have hx : 0 ≤ positiveMass xs + 1 := by have h := positiveMass_nonnegative xs; omega
    exact (tight_cycle origin xs (hMin xs List.mem_cons_self)).append
      (ih (origin + (positiveMass xs + 1)) (fun ys hy => hMin ys (List.mem_cons_of_mem _ hy)))
      hx (cycleSiteCount_nonnegative cycles)

theorem cycleSiteCount_le {B : ℤ} (hB : 0 < B) (cycles : List (List ℤ))
    (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ))
    (hShifts : ∀ x ∈ cycles.flatten, x = B ∨ x < 0) :
    cycleSiteCount cycles ≤ (cycles.flatten.length : ℤ) +
      (B - 1) * (cycles.flatten.count B : ℤ) := by
  induction cycles with
  | nil => simp [cycleSiteCount]
  | cons xs cycles ih =>
    have hxs := fun x hx => hShifts x (List.mem_flatten.mpr ⟨xs,List.mem_cons_self,hx⟩)
    have hMinXs := hMin xs List.mem_cons_self
    have hCount := positive_count_strict hB xs (fun h => hMinXs.1 (by simp [h]))
      (show xs.sum = 0 from hMinXs.2.1) hxs
    have hc : (xs.count B : ℤ) + 1 ≤ xs.length := by omega
    have hTail := ih (fun y hy => hMin y (List.mem_cons_of_mem _ hy))
      (fun x hx => hShifts x (by simp only [List.flatten_cons,List.mem_append]; exact Or.inr hx))
    simp only [cycleSiteCount,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,
      List.count_append,Nat.cast_add] at hTail ⊢
    rw [positiveMass_eq_count hB xs hxs]
    nlinarith

end Lax902677Proofs.Compact

end

/-! ## Residual Rotations -/

section

/-! Exact residual-shift packing with no extra hole cost for a repeated site. -/

namespace Lax902677Proofs.Compact

open IntegerRoutes

/-- A packing of the nonzero quota shifts coupled to the old missing colour. -/
structure ResidualRotation (X : Finset ℤ) (z lo hi : ℤ) (shifts : List ℤ) where
  arrows : List (ℤ × ℤ)
  below : ℤ
  above : ℤ
  below_nonnegative : 0 ≤ below
  above_nonnegative : 0 ≤ above
  shifts_perm : (arrows.map (fun e => e.2 - e.1)).Perm shifts
  rows_nodup : (arrows.map Prod.fst).Nodup
  columns_nodup : (arrows.map Prod.snd).Nodup
  rows_fresh : ∀ e ∈ arrows, e.1 ∉ X
  columns_fresh : ∀ e ∈ arrows, e.2 ∉ X.erase z
  balanced : ((z - shifts.sum) :: arrows.map Prod.snd).Perm (z :: arrows.map Prod.fst)
  inside : ∀ e ∈ arrows, e.1 ∈ Set.Icc (lo - below) (hi + above) ∧
    e.2 ∈ Set.Icc (lo - below) (hi + above)

private theorem flatten_parts (parts : List (Multiset ℤ)) :
    ((((parts.map Multiset.toList).flatten : List ℤ) : Multiset ℤ)) = parts.sum := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    change (p.toList : Multiset ℤ) + (((ps.map Multiset.toList).flatten : List ℤ) : Multiset ℤ) = p + ps.sum
    rw [Multiset.coe_toList,ih]

private theorem sum_eq_mul_count (xs : List ℤ) (B : ℤ) (h : ∀ x ∈ xs, x = B) :
    xs.sum = (xs.length : ℤ) * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.cast_succ]
    ring

private theorem list_sum_nonpos (xs : List ℤ) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_nonpos (h _ List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem prefix_position_fresh {X : Finset ℤ} {z lo B : ℤ} {xs : List ℤ}
    (hShifts : ∀ x ∈ xs, x = B ∨ x < 0)
    (hGap : z - xs.sum < lo) (hX : ∀ x ∈ X, lo ≤ x)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * B ∉ X)
    {i : ℕ} (hi : 0 < i) : z - prefixSum (positiveFirst xs) i ∉ X := by
  let pos := xs.filter (fun x => decide (0 < x))
  let neg := xs.filter (fun x => !(decide (0 < x)))
  change z - prefixSum (pos ++ neg) i ∉ X
  by_cases h : i ≤ pos.length
  · rw [prefixSum,List.take_append_of_le_length h,sum_eq_mul_count _ B (fun x hx => ?_),
      List.length_take,Nat.min_eq_left h]
    · exact hFall i hi
    · obtain ⟨hMem,hp⟩ := List.mem_filter.mp (List.mem_of_mem_take hx : x ∈ pos)
      exact (hShifts x hMem).resolve_right (not_lt_of_ge (of_decide_eq_true hp).le)
  · have hDrop : ((pos ++ neg).drop i).sum ≤ 0 := by
      rw [List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_ge h),List.nil_append]
      apply list_sum_nonpos
      intro x hx
      have hn := (List.mem_filter.mp (List.mem_of_mem_drop hx : x ∈ neg)).2
      change (!decide (0 < x)) = true at hn
      by_contra! h'
      simp [h'] at hn
    have hSum : (pos ++ neg).sum = xs.sum := (positiveFirst_perm xs).sum_eq
    have hSplit := congrArg List.sum (List.take_append_drop i (pos ++ neg))
    rw [List.sum_append,hSum] at hSplit
    intro hx
    have hlo := hX _ hx
    unfold prefixSum at hlo
    omega

/-- The residual walk may return to a new site. Split those cycles off,
place them above the old labels, and charge the same (B-1) per fall. -/
theorem residual_rotations {X : Finset ℤ} {z lo hi B : ℤ} (hB : 0 < B) (hz : z ∈ X)
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * B ∉ X)
    (xs : List ℤ) (hShifts : ∀ x ∈ xs, x = B ∨ x < 0)
    (hGap : z - xs.sum < lo) :
    ∃ P : ResidualRotation X z lo hi xs,
      P.below + P.above ≤ (xs.length : ℤ) + (B - 1) * (xs.count B : ℤ) := by
  classical
  obtain ⟨parts,rest,hPart,hParts,hRest⟩ := factor_into_cycles (xs : Multiset ℤ)
  let cycles := parts.map Multiset.toList
  let path := positiveFirst rest.toList
  have hRestPath : (path : Multiset ℤ) = rest :=
    (Multiset.coe_eq_coe.mpr (positiveFirst_perm _)).trans (Multiset.coe_toList _)
  have hAll : (cycles.flatten ++ path).Perm xs := by
    apply Multiset.coe_eq_coe.mp
    change (cycles.flatten : Multiset ℤ) + (path : Multiset ℤ) = _
    rw [show (cycles.flatten : Multiset ℤ) = parts.sum from flatten_parts parts,hRestPath,hPart]
  have hPathSum : path.sum = xs.sum := by
    have h := cycle_factor_preserves_sum parts rest (xs : Multiset ℤ) hPart hParts
    rw [← hRestPath] at h
    exact h
  have hPathFree : HasNoZeroSubmultiset (path : Multiset ℤ) := hRestPath ▸ hRest
  have hRestAllowed : ∀ x ∈ rest.toList, x = B ∨ x < 0 := by
    intro x hx
    have hx' := (positiveFirst_perm rest.toList).mem_iff.mpr hx
    exact hShifts x (hAll.mem_iff.mp (List.mem_append.mpr (Or.inr hx')))
  have hPathAllowed : ∀ x ∈ path, x = B ∨ x < 0 := by
    intro x hx
    exact hShifts x (hAll.mem_iff.mp (List.mem_append.mpr (Or.inr hx)))
  have hCycleAllowed : ∀ x ∈ cycles.flatten, x = B ∨ x < 0 := by
    intro x hx
    exact hShifts x (hAll.mem_iff.mp (List.mem_append.mpr (Or.inl hx)))
  have hCycles : ∀ ys ∈ cycles, IsMinimalZeroSum (ys : Multiset ℤ) := by
    intro ys hy
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    rw [Multiset.coe_toList]
    exact hParts s hs
  let loops := tight_cycles (hi + 1) cycles hCycles
  let chain := arrows z path
  let below := positiveMass path
  let above := cycleSiteCount cycles
  have hBelow : 0 ≤ below := positiveMass_nonnegative _
  have hAbove : 0 ≤ above := cycleSiteCount_nonnegative _
  have hzBounds := hBounds z hz
  have hTotal : 0 < xs.sum := by
    have h := hzBounds.1
    change lo ≤ z at h
    omega
  have hRestSum : rest.toList.sum = xs.sum := (positiveFirst_perm _).sum_eq.symm.trans hPathSum
  have hPrefix (i : ℕ) : 0 ≤ prefixSum path i ∧ prefixSum path i ≤ below :=
    ⟨prefix_positiveFirst_nonnegative _ (hRestSum.symm ▸ hTotal.le) i, prefix_le_positiveMass _ _⟩
  have hFresh (i : ℕ) (hi' : 0 < i) : z - prefixSum path i ∉ X :=
    prefix_position_fresh hRestAllowed (hRestSum.symm ▸ hGap)
      (fun x hx => (hBounds x hx).1) hFall hi'
  have hChain (e : ℤ × ℤ) (he : e ∈ chain) :
      e.1 ∉ X ∧ e.2 ∉ X.erase z ∧ e.1 ∈ Set.Icc (lo-below) hi ∧ e.2 ∈ Set.Icc (lo-below) hi := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    have hRow := hPrefix (i.val+1)
    have hCol := hPrefix i.val
    have hLo := hzBounds.1
    have hHi := hzBounds.2
    change lo ≤ z at hLo
    change z ≤ hi at hHi
    refine ⟨hFresh _ (Nat.succ_pos _),?_,?_,?_⟩
    · intro h
      have hErase := Finset.mem_erase.mp h
      by_cases hzero : i.val = 0
      · exact hErase.1 (by change z - prefixSum path i.val = z; simp [hzero,prefixSum])
      · exact hFresh _ (Nat.pos_of_ne_zero hzero) hErase.2
    · change lo-below ≤ z - prefixSum path (i.val+1) ∧ z - prefixSum path (i.val+1) ≤ hi
      omega
    · change lo-below ≤ z - prefixSum path i.val ∧ z - prefixSum path i.val ≤ hi
      omega
  have hLoopOutside (e : ℤ × ℤ) (he : e ∈ loops.arrows) :
      hi < e.1 ∧ hi < e.2 := by
    have hh := loops.inside e he
    exact ⟨(Int.lt_add_one_iff.mpr le_rfl).trans_le hh.1.1,
      (Int.lt_add_one_iff.mpr le_rfl).trans_le hh.2.1⟩
  have nodup {pick : ℤ × ℤ → ℤ} (hL : (loops.arrows.map pick).Nodup)
      (hC : (chain.map pick).Nodup) (hP : ∀ e, pick e = e.1 ∨ pick e = e.2) :
      ((loops.arrows ++ chain).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hL,hC,?_⟩
    intro a ha b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    have he' := hLoopOutside e he
    have hf' := (hChain f hf).2.2
    have hBig : hi < pick e := (hP e).elim (fun h => h.symm ▸ he'.1) (fun h => h.symm ▸ he'.2)
    have hSmall : pick f ≤ hi := (hP f).elim (fun h => h.symm ▸ hf'.1.2) (fun h => h.symm ▸ hf'.2.2)
    exact ne_of_gt (hSmall.trans_lt hBig)
  let P : ResidualRotation X z lo hi xs :=
    { arrows := loops.arrows ++ chain
      below := below
      above := above
      below_nonnegative := hBelow
      above_nonnegative := hAbove
      shifts_perm := by
        rw [List.map_append,show chain.map (fun e => e.2 - e.1) = path from arrowShifts _ _]
        exact (loops.shifts_perm.append_right path).trans hAll
      rows_nodup := nodup loops.rows_nodup (pathRows_nodup _ _ hPathFree) (fun _ => Or.inl rfl)
      columns_nodup := nodup loops.columns_nodup (pathColumns_nodup _ _ hPathFree) (fun _ => Or.inr rfl)
      rows_fresh := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact fun hm => (not_lt_of_ge ((hBounds _ hm).2)) (hLoopOutside e h).1
        · exact (hChain e h).1
      columns_fresh := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · exact fun hm => (not_lt_of_ge ((hBounds _ (Finset.mem_erase.mp hm).2).2)) (hLoopOutside e h).2
        · exact (hChain e h).2.1
      balanced := by
        have h := (loops.balanced.symm.append (path_endpoints z path))
        simp only [List.map_append,← hPathSum,chain,arrowRows,arrowColumns]
        exact List.perm_middle.symm.trans (h.trans List.perm_middle)
      inside := by
        intro e he
        rcases List.mem_append.mp he with h | h
        · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := loops.inside e h
          have hL := hzBounds.1
          have hR := hzBounds.2
          change lo ≤ z at hL
          change z ≤ hi at hR
          change (lo-below ≤ e.1 ∧ e.1 ≤ hi+above) ∧ (lo-below ≤ e.2 ∧ e.2 ≤ hi+above)
          change hi+1 ≤ e.1 at h₁
          change e.1 < hi+1+above at h₂
          change hi+1 ≤ e.2 at h₃
          change e.2 < hi+1+above at h₄
          omega
        · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := (hChain e h).2.2
          exact ⟨⟨h₁,h₂.trans (by omega)⟩,⟨h₃,h₄.trans (by omega)⟩⟩ }
  refine ⟨P,?_⟩
  have hLoopBudget := cycleSiteCount_le hB cycles hCycles hCycleAllowed
  have hPathBudget : below ≤ (path.length : ℤ) + (B-1) * (path.count B : ℤ) := by
    rw [show below = positiveMass path from rfl,positiveMass_eq_count hB path hPathAllowed]
    have hc : (path.count B : ℤ) ≤ path.length := by exact_mod_cast List.count_le_length
    nlinarith
  have hCombinedL := hAll.length_eq
  have hCombinedC := hAll.count_eq B
  simp only [List.length_append,List.count_append] at hCombinedL hCombinedC
  have hCL : (cycles.flatten.length : ℤ) + (path.length : ℤ) = xs.length := by
    exact_mod_cast hCombinedL
  have hCC : (cycles.flatten.count B : ℤ) + (path.count B : ℤ) = xs.count B := by
    exact_mod_cast hCombinedC
  change below + cycleSiteCount cycles ≤ _
  nlinarith

end Lax902677Proofs.Compact

end

/-! ## Quota Rotations -/

section

/-! Split the exact leaf quotas into full rotations and residual shifts. -/

namespace Lax902677Proofs.Compact

open IntegerRoutes

def rotationBlockShifts (B : ℕ) (blocks : List ℕ) : List ℤ :=
  (blocks.map (fun a => rotationShifts a B)).flatten

theorem rotationBlockShifts_append (B : ℕ) (as bs : List ℕ) :
    rotationBlockShifts B (as ++ bs) = rotationBlockShifts B as ++ rotationBlockShifts B bs := by
  simp [rotationBlockShifts]

def full_rotation_blocks (origin : ℤ) (B : ℕ) (blocks : List ℕ) :
    BalancedBlock origin ((rotationBlockShifts B blocks).length : ℤ) (rotationBlockShifts B blocks) := by
  induction blocks generalizing origin with
  | nil => exact BalancedBlock.empty origin
  | cons a tail ih =>
    have hLen : ((rotationShifts a B).length : ℤ) = (a : ℤ) + B := by simp [rotationShifts]
    have hRest := ih (origin + ((a : ℤ) + B))
    have hShifts : rotationBlockShifts B (a :: tail) =
        rotationShifts a B ++ rotationBlockShifts B tail := rfl
    rw [hShifts,List.length_append,Nat.cast_add,hLen]
    exact (exact_rotation origin a B).append hRest (by positivity) (by positivity)

theorem rotationBlockShifts_sum (B : ℕ) (blocks : List ℕ) :
    (rotationBlockShifts B blocks).sum = 0 := by
  induction blocks with
  | nil => rfl
  | cons a blocks ih =>
    change (rotationShifts a B ++ rotationBlockShifts B blocks).sum = _
    simp [rotationShifts,ih]
    ring

namespace ResidualRotation

variable {X : Finset ℤ} {z lo hi : ℤ} {xs ys : List ℤ}

def permuteShifts (P : ResidualRotation X z lo hi xs) (h : xs.Perm ys) :
    ResidualRotation X z lo hi ys :=
  { arrows := P.arrows
    below := P.below
    above := P.above
    below_nonnegative := P.below_nonnegative
    above_nonnegative := P.above_nonnegative
    shifts_perm := P.shifts_perm.trans h
    rows_nodup := P.rows_nodup
    columns_nodup := P.columns_nodup
    rows_fresh := P.rows_fresh
    columns_fresh := P.columns_fresh
    balanced := h.sum_eq ▸ P.balanced
    inside := P.inside }

def appendBalanced (P : ResidualRotation X z lo hi xs)
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (hlo : lo ≤ hi) (hys : ys.sum = 0) {width : ℤ}
    (Y : BalancedBlock (hi + P.above + 1) width ys) (hWidth : 0 ≤ width) :
    ResidualRotation X z lo hi (xs ++ ys) := by
  have nodup {pick : ℤ × ℤ → ℤ} (hP : (P.arrows.map pick).Nodup) (hY : (Y.arrows.map pick).Nodup)
      (hp : ∀ e, pick e = e.1 ∨ pick e = e.2) :
      ((P.arrows ++ Y.arrows).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hP,hY,?_⟩
    intro a ha b hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    have hE := P.inside e he
    have hF := Y.inside f hf
    have h1 : pick e ≤ hi+P.above := (hp e).elim (fun h => h.symm ▸ hE.1.2) (fun h => h.symm ▸ hE.2.2)
    have h2 : hi+P.above+1 ≤ pick f := (hp f).elim (fun h => h.symm ▸ hF.1.1) (fun h => h.symm ▸ hF.2.1)
    exact ne_of_lt (by omega)
  have hBelow := P.below_nonnegative
  have hAbove := P.above_nonnegative
  refine ⟨P.arrows ++ Y.arrows,P.below,P.above+width,hBelow,by omega, ?_,
    nodup P.rows_nodup Y.rows_nodup (fun _ => Or.inl rfl),
    nodup P.columns_nodup Y.columns_nodup (fun _ => Or.inr rfl),?_,?_,?_,?_⟩
  · rw [List.map_append]
    exact P.shifts_perm.append Y.shifts_perm
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact P.rows_fresh e h
    · intro hm
      have h₁ := (Y.inside e h).1.1
      have h₂ := (hBounds e.1 hm).2
      change hi+P.above+1 ≤ e.1 at h₁
      change e.1 ≤ hi at h₂
      omega
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact P.columns_fresh e h
    · intro hm
      have h₁ := (Y.inside e h).2.1
      have h₂ := (hBounds e.2 (Finset.mem_erase.mp hm).2).2
      change hi+P.above+1 ≤ e.2 at h₁
      change e.2 ≤ hi at h₂
      omega
  · rw [List.sum_append,hys,add_zero,List.map_append,List.map_append,← List.cons_append,← List.cons_append]
    exact P.balanced.append Y.balanced.symm
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := P.inside e h
      exact ⟨⟨h₁,h₂.trans (by omega)⟩,⟨h₃,h₄.trans (by omega)⟩⟩
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := Y.inside e h
      change hi+P.above+1 ≤ e.1 at h₁
      change e.1 < hi+P.above+1+width at h₂
      change hi+P.above+1 ≤ e.2 at h₃
      change e.2 < hi+P.above+1+width at h₄
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
      omega

end ResidualRotation

abbrev NegativeQuotas := List (ℕ × ℕ)

def fullBlocks (B : ℕ) (quotas : NegativeQuotas) : List ℕ :=
  (quotas.map (fun (a,q) => List.replicate (q / B) a)).flatten

def reservedPos (B : ℕ) (quotas : NegativeQuotas) : ℕ :=
  (quotas.map (fun (a,q) => (q / B) * a)).sum

def negativeShifts (quotas : NegativeQuotas) : List ℤ :=
  (quotas.map (fun (a,q) => List.replicate q (-(a : ℤ)))).flatten

def remainderNeg (B : ℕ) (quotas : NegativeQuotas) : List ℤ :=
  (quotas.map (fun (a,q) => List.replicate (q % B) (-(a : ℤ)))).flatten

def quotaShifts (B qPos : ℕ) (quotas : NegativeQuotas) : List ℤ :=
  List.replicate qPos (B : ℤ) ++ negativeShifts quotas

private theorem full_per_type (B a c : ℕ) :
    (rotationBlockShifts B (List.replicate c a) : Multiset ℤ) =
      Multiset.replicate (c*a) (B : ℤ) + Multiset.replicate (c*B) (-(a : ℤ)) := by
  induction c with
  | zero => simp [rotationBlockShifts]
  | succ c ih =>
    change ((rotationShifts a B ++ rotationBlockShifts B (List.replicate c a) : List ℤ) : Multiset ℤ) = _
    rw [← Multiset.coe_add, ih]
    simp only [rotationShifts,← Multiset.coe_add,Multiset.coe_replicate,Nat.succ_mul,Multiset.replicate_add]
    ac_rfl

private theorem quota_split (B : ℕ) (quotas : NegativeQuotas) :
    (rotationBlockShifts B (fullBlocks B quotas) : Multiset ℤ) + (remainderNeg B quotas : Multiset ℤ) =
      Multiset.replicate (reservedPos B quotas) (B : ℤ) + (negativeShifts quotas : Multiset ℤ) := by
  induction quotas with
  | nil => simp [rotationBlockShifts,fullBlocks,reservedPos,negativeShifts,remainderNeg]
  | cons h quotas ih =>
    obtain ⟨a,q⟩ := h
    have hFull : fullBlocks B ((a,q) :: quotas) = List.replicate (q/B) a ++ fullBlocks B quotas := rfl
    have hNeg : negativeShifts ((a,q) :: quotas) = List.replicate q (-(a : ℤ)) ++ negativeShifts quotas := rfl
    have hRem : remainderNeg B ((a,q) :: quotas) = List.replicate (q%B) (-(a : ℤ)) ++ remainderNeg B quotas := rfl
    have hPos : reservedPos B ((a,q) :: quotas) = q/B*a + reservedPos B quotas := rfl
    have hq : q/B*B + q%B = q := by
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div q B
    rw [hFull,rotationBlockShifts_append,hNeg,hRem,hPos]
    simp only [← Multiset.coe_add,full_per_type,Multiset.coe_replicate]
    have hq' : Multiset.replicate q (-(a : ℤ)) =
        Multiset.replicate (q/B*B) (-(a : ℤ)) + Multiset.replicate (q%B) (-(a : ℤ)) := by
      rw [← Multiset.replicate_add,hq]
    rw [Multiset.replicate_add (q/B*a),hq']
    calc
      _ = Multiset.replicate (q / B * a) (B : ℤ) +
          Multiset.replicate (q / B * B) (-(a : ℤ)) + Multiset.replicate (q % B) (-(a : ℤ)) +
          ((rotationBlockShifts B (fullBlocks B quotas) : Multiset ℤ) + (remainderNeg B quotas : Multiset ℤ)) := by
        ac_rfl
      _ = _ := by rw [ih]; ac_rfl

private theorem remainder_property (B : ℕ) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) : ∀ x ∈ remainderNeg B quotas, x < 0 := by
  intro x hx
  obtain ⟨part,hPart,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨⟨a,q⟩,hp,rfl⟩ := List.mem_map.mp hPart
  have h := List.eq_of_mem_replicate hx
  have ha := hQuotas (a,q) hp
  change 0 < a at ha
  rw [h]
  exact neg_neg_of_pos (by exact_mod_cast ha)

theorem quota_remainder_sum (B qPos : ℕ) (quotas : NegativeQuotas) :
    (quotaShifts B qPos quotas).sum = ((qPos : ℤ) - (reservedPos B quotas : ℤ)) * (B : ℤ) +
      (remainderNeg B quotas).sum := by
  have h := congrArg Multiset.sum (quota_split B quotas)
  rw [Multiset.sum_add,Multiset.sum_add,← Multiset.coe_replicate] at h
  change (rotationBlockShifts B (fullBlocks B quotas)).sum + (remainderNeg B quotas).sum =
    (List.replicate (reservedPos B quotas) (B : ℤ)).sum + (negativeShifts quotas).sum at h
  rw [rotationBlockShifts_sum _ _,zero_add,List.sum_replicate,nsmul_eq_mul] at h
  simp only [quotaShifts,List.sum_append,List.sum_replicate,nsmul_eq_mul]
  linarith [sub_mul (qPos : ℤ) (reservedPos B quotas : ℤ) (B : ℤ)]

theorem remainderNeg_sum_nonpos (B : ℕ) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1) : (remainderNeg B quotas).sum ≤ 0 := by
  have helper (ys : List ℤ) (h : ∀ x ∈ ys, x ≤ 0) : ys.sum ≤ 0 := by
    induction ys with
    | nil => simp
    | cons x ys ih => exact add_nonpos (h _ List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
  exact helper _ (fun x hx => (remainder_property B quotas hQuotas _ hx).le)

/-- The quota form of integer rotation completion, with the exact loss
of at most B-1 holes for each of the b leftover positive shifts. -/
theorem quota_rotations {X : Finset ℤ} {z lo hi : ℤ} {B qPos : ℕ}
    (hB : 0 < B) (hz : z ∈ X) (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * (B : ℤ) ∉ X)
    (quotas : NegativeQuotas) (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hGap : z - (quotaShifts B qPos quotas).sum < lo) :
    ∃ P : ResidualRotation X z lo hi (quotaShifts B qPos quotas),
      P.below + P.above ≤ ((quotaShifts B qPos quotas).length : ℤ) +
        ((B : ℤ) - 1) * ((qPos - reservedPos B quotas : ℕ) : ℤ) := by
  let full := rotationBlockShifts B (fullBlocks B quotas)
  let neg := remainderNeg B quotas
  let b := qPos - reservedPos B quotas
  let xs := List.replicate b (B : ℤ) ++ neg
  have hReserveSum := quota_remainder_sum B qPos quotas
  have hNeg := remainderNeg_sum_nonpos B quotas hQuotas
  have hLo := (hBounds z hz).1
  change lo ≤ z at hLo
  have hEnough : reservedPos B quotas ≤ qPos := by
    by_contra! hShort
    have hLt : (qPos : ℤ) < reservedPos B quotas := by exact_mod_cast hShort
    have hLess := mul_neg_of_neg_of_pos (show (qPos : ℤ) - (reservedPos B quotas : ℤ) < 0 by omega)
      (show (0 : ℤ) < B by exact_mod_cast hB)
    linarith
  have hPerm : (xs ++ full).Perm (quotaShifts B qPos quotas) := by
    apply Multiset.coe_eq_coe.mp
    change (Multiset.replicate b (B : ℤ) + (neg : Multiset ℤ)) + (full : Multiset ℤ) =
      Multiset.replicate qPos (B : ℤ) + (negativeShifts quotas : Multiset ℤ)
    calc
      _ = Multiset.replicate b (B : ℤ) + ((full : Multiset ℤ) + (neg : Multiset ℤ)) := by ac_rfl
      _ = _ := by
        rw [quota_split B quotas,← add_assoc,← Multiset.replicate_add]
        have h := Nat.sub_add_cancel hEnough
        change b + reservedPos B quotas = qPos at h
        rw [h]
  have hSum : xs.sum = (quotaShifts B qPos quotas).sum := by
    have h := hPerm.sum_eq
    rw [List.sum_append,show full.sum = 0 from rotationBlockShifts_sum _ _,add_zero] at h
    exact h
  have hxs : ∀ x ∈ xs, x = (B : ℤ) ∨ x < 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (remainder_property B quotas hQuotas _ h)
  obtain ⟨R,hBudget⟩ := residual_rotations (show (0 : ℤ) < B by exact_mod_cast hB) hz hBounds hFall
    xs hxs (hSum.symm ▸ hGap)
  let blocks := full_rotation_blocks (hi + R.above + 1) B (fullBlocks B quotas)
  have hhi := (hBounds z hz).2
  change z ≤ hi at hhi
  let combined := R.appendBalanced hBounds (hLo.trans hhi) (rotationBlockShifts_sum B (fullBlocks B quotas))
    blocks (show 0 ≤ (full.length : ℤ) by positivity)
  let P := combined.permuteShifts hPerm
  refine ⟨P,?_⟩
  change R.below + (R.above + (full.length : ℤ)) ≤ _
  have hCount : xs.count (B : ℤ) = b := by
    simp only [xs,List.count_append,List.count_replicate_self]
    have h : (B : ℤ) ∉ neg := fun hm => (not_lt_of_ge (by positivity)) (remainder_property B quotas hQuotas _ hm)
    rw [List.count_eq_zero_of_not_mem h,add_zero]
  rw [hCount] at hBudget
  have hLength := hPerm.length_eq
  rw [List.length_append] at hLength
  have hLength' : (xs.length : ℤ) + (full.length : ℤ) = ((quotaShifts B qPos quotas).length : ℤ) := by
    exact_mod_cast hLength
  change _ ≤ _ + ((B : ℤ) - 1) * (b : ℤ)
  linarith

/-- All quotas and endpoints here satisfy the rotation hypotheses. The
unmodified residual walk nevertheless revisits its first new site. -/
theorem compact_written_walk_repeats :
    let X : Finset ℤ := {-2,-1,0,1,3}
    let shifts := quotaShifts 3 2 [(1,1),(2,1)]
    (-2 : ℤ) ∈ X ∧ (∀ j : ℕ, 0 < j → (-2 : ℤ) - (j : ℤ)*3 ∉ X) ∧
    (-2 : ℤ) - shifts.sum < -2 ∧
    (3 : ℤ) - (-2) + 1 - (X.card : ℤ) + (3 - 1) *
      ((2 - reservedPos 3 [(1,1),(2,1)] : ℕ) : ℤ) ≤ 5 ∧
    ¬ ((List.range (shifts.length+1)).map (fun i => -2 - prefixSum shifts i)).Nodup := by
  dsimp only
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  intro j hj hMem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hMem
  omega

end Lax902677Proofs.Compact

end
