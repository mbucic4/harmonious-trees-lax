import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Chain
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-!
Disjoint integer paths obtained by repeatedly choosing the least intersection
between a ray of each family.
-/

namespace Lax902677Proofs.IntegerRayRouting

def ray (step start : ℤ) : Set ℤ :=
  {x | ∃ n : ℕ, x = start + (n : ℤ) * step}

theorem mem_ray_of_dvd {step start x : ℤ} (hStep : 0 < step) (hStart : start ≤ x)
    (hDvd : step ∣ x - start) : x ∈ ray step start := by
  obtain ⟨q, hq⟩ := hDvd
  have hqNonneg : 0 ≤ q := by
    by_contra! hn
    have hNeg := mul_neg_of_pos_of_neg hStep hn
    omega
  refine ⟨q.toNat, ?_⟩
  rw [Int.toNat_of_nonneg hqNonneg, mul_comm q step]
  omega

theorem start_le_of_mem {step start x : ℤ} (hStep : 0 ≤ step) (hx : x ∈ ray step start) :
    start ≤ x := by
  obtain ⟨q, rfl⟩ := hx
  have h := mul_nonneg (show (0 : ℤ) ≤ q by omega) hStep
  omega

theorem mod_eq_of_ray {step start x : ℤ} (hx : x ∈ ray step start) :
    x % step = start % step := by
  obtain ⟨n, rfl⟩ := hx
  exact Int.add_mul_emod_self_right _ _ _

theorem ray_disjoint_of_mod_ne {step s t : ℤ} (h : s % step ≠ t % step) :
    Disjoint (ray step s) (ray step t) := by
  apply Set.disjoint_left.mpr
  intro z hz₁ hz₂
  exact h ((mod_eq_of_ray hz₁).symm.trans (mod_eq_of_ray hz₂))

/-- Each coprime pair meets in the first common-period interval above the
chosen lower bound. -/
theorem coprime_ray_meeting {A B s t lo : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hCoprime : IsCoprime A B) (hs : s ≤ lo) (ht : t ≤ lo) :
    ∃ z : ℤ, lo ≤ z ∧ z < lo + A * B ∧ z ∈ ray B s ∧ z ∈ ray A t := by
  obtain ⟨a, b, hab⟩ := hCoprime
  let x := s + b * B * (t - s)
  let period := A * B
  let z := lo + (x - lo) % period
  have hPeriod : 0 < period := mul_pos hA hB
  have hLe : lo ≤ z := by have h := Int.emod_nonneg (x - lo) hPeriod.ne'; dsimp [z]; omega
  have hLt : z < lo + period := by have h := Int.emod_lt_of_pos (x - lo) hPeriod; dsimp [z]; omega
  have hMod : z - x = period * (-( (x - lo) / period)) := by
    have h := Int.emod_add_ediv_mul (x - lo) period
    rw [mul_comm ((x - lo) / period) period] at h
    dsimp [z]
    rw [mul_neg]
    omega
  have hBdiv : B ∣ z - s := by
    refine ⟨b * (t - s) - A * ((x - lo) / period), ?_⟩
    calc
      z - s = (z - x) + (x - s) := by omega
      _ = B * (b * (t - s) - A * ((x - lo) / period)) := by
        rw [hMod]
        unfold x period
        ring
  have hAdiff : x - t = A * (-(a * (t - s))) := by
    calc
      x - t = (a * A + b * B - 1) * (t - s) + A * (-(a * (t - s))) := by
        unfold x
        ring
      _ = A * (-(a * (t - s))) := by rw [hab, sub_self, zero_mul, zero_add]
  have hAdiv : A ∣ z - t := by
    refine ⟨-(a * (t - s)) - B * ((x - lo) / period), ?_⟩
    calc
      z - t = (z - x) + (x - t) := by omega
      _ = A * (-(a * (t - s)) - B * ((x - lo) / period)) := by
        rw [hMod, hAdiff]
        unfold period
        ring
  exact ⟨z, hLe, hLt, mem_ray_of_dvd hB (hs.trans hLe) hBdiv, mem_ray_of_dvd hA (ht.trans hLe) hAdiv⟩

theorem scheme_coprime (A : ℤ) : IsCoprime A (4 * A + 1) := by
  exact ⟨-4, 1, by ring⟩

structure Path (A B : ℤ) where
  start : ℤ
  finish : ℤ
  rightSteps : ℕ
  leftSteps : ℕ
  meeting_eq : start + (rightSteps : ℤ) * B = finish + (leftSteps : ℤ) * A
  first_meeting : ∀ z : ℤ, z ∈ ray B start → z ∈ ray A finish →
    start + (rightSteps : ℤ) * B ≤ z

namespace Path

variable {A B : ℤ}

def meeting (P : Path A B) : ℤ := P.start + (P.rightSteps : ℤ) * B

theorem meeting_right (P : Path A B) : P.meeting ∈ ray B P.start := ⟨P.rightSteps, rfl⟩

theorem meeting_left (P : Path A B) : P.meeting ∈ ray A P.finish := ⟨P.leftSteps, P.meeting_eq⟩

/-- The rightward segment and the reversed leftward segment, sharing only the meeting. -/
def sites (P : Path A B) : Set ℤ :=
  (ray B P.start ∪ ray A P.finish) ∩ Set.Iic P.meeting

def vertices (P : Path A B) : List ℤ :=
  (List.range P.rightSteps).map (fun i : ℕ => P.start + (i : ℤ) * B) ++
    P.meeting :: ((List.range P.leftSteps).map (fun i : ℕ => P.finish + (i : ℤ) * A)).reverse

theorem vertices_mem (P : Path A B) (hA : 0 < A) (hB : 0 < B) (z : ℤ) :
    z ∈ P.vertices ↔ z ∈ P.sites := by
  rw [vertices, List.mem_append, List.mem_cons, List.mem_reverse]
  constructor
  · rintro (h | rfl | h)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hStep := mul_lt_mul_of_pos_right (show (i : ℤ) < P.rightSteps by
        exact_mod_cast List.mem_range.mp hi) hB
      exact ⟨Or.inl ⟨i, rfl⟩, by change _ ≤ P.meeting; unfold meeting; omega⟩
    · exact ⟨Or.inl P.meeting_right, Set.mem_Iic.mpr le_rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hStep := mul_lt_mul_of_pos_right (show (i : ℤ) < P.leftSteps by
        exact_mod_cast List.mem_range.mp hi) hA
      exact ⟨Or.inr ⟨i, rfl⟩, by change _ ≤ P.meeting; rw [meeting, P.meeting_eq]; omega⟩
  · rintro ⟨h | h, hLe⟩
    · obtain ⟨i, rfl⟩ := h
      have hi : i ≤ P.rightSteps := by
        by_contra! hn
        have hStep := mul_lt_mul_of_pos_right (show (P.rightSteps : ℤ) < i by exact_mod_cast hn) hB
        change _ ≤ P.meeting at hLe
        unfold meeting at hLe
        omega
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    · obtain ⟨i, rfl⟩ := h
      have hi : i ≤ P.leftSteps := by
        by_contra! hn
        have hStep := mul_lt_mul_of_pos_right (show (P.leftSteps : ℤ) < i by exact_mod_cast hn) hA
        change _ ≤ P.meeting at hLe
        rw [meeting, P.meeting_eq] at hLe
        omega
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact Or.inr (Or.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hlt, rfl⟩))
      · exact Or.inr (Or.inl P.meeting_eq.symm)

private theorem progression_injective (start : ℤ) {step : ℤ} (hStep : 0 < step) :
    Function.Injective (fun i : ℕ => start + (i : ℤ) * step) := by
  intro i j h
  have he : (i : ℤ) * step = (j : ℤ) * step := add_left_cancel h
  exact_mod_cast mul_right_cancel₀ hStep.ne' he

theorem vertices_nodup (P : Path A B) (hA : 0 < A) (hB : 0 < B) : P.vertices.Nodup := by
  rw [vertices, List.nodup_append, List.nodup_cons]
  refine ⟨List.nodup_range.map (progression_injective _ hB), ⟨?_, ?_⟩, ?_⟩
  · intro h
    rw [List.mem_reverse] at h
    obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    have hlt := mul_lt_mul_of_pos_right (show (i : ℤ) < P.leftSteps by exact_mod_cast List.mem_range.mp hi) hA
    rw [meeting, P.meeting_eq] at he
    omega
  · exact List.nodup_reverse.mpr (List.nodup_range.map (progression_injective _ hA))
  · intro z hz w hw he
    subst w
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    have hlt := mul_lt_mul_of_pos_right (show (i : ℤ) < P.rightSteps by exact_mod_cast List.mem_range.mp hi) hB
    rcases List.mem_cons.mp hw with h | h
    · unfold meeting at h
      omega
    · obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.mem_reverse.mp h)
      have hMin := P.first_meeting _ ⟨i, rfl⟩ ⟨j, hj.symm⟩
      omega

theorem start_site (P : Path A B) (hB : 0 ≤ B) : P.start ∈ P.sites :=
  ⟨Or.inl ⟨0, by simp⟩, Set.mem_Iic.mpr (start_le_of_mem hB P.meeting_right)⟩

theorem finish_site (P : Path A B) (hA : 0 ≤ A) : P.finish ∈ P.sites :=
  ⟨Or.inr ⟨0, by simp⟩, Set.mem_Iic.mpr (start_le_of_mem hA P.meeting_left)⟩

private theorem progression_chain (start step : ℤ) (n : ℕ) :
    ((List.range n).map (fun i : ℕ => start + (i : ℤ) * step)).IsChain
      (fun a b => b = a + step) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_map, List.getElem_range, Nat.cast_add, Nat.cast_one]
  ring

theorem vertices_steps (P : Path A B) :
    P.vertices.IsChain (fun x y => y = x + B ∨ y = x - A) := by
  let predicate := fun (x y : ℤ) => y = x + B ∨ y = x - A
  let right := (List.range P.rightSteps).map (fun i : ℕ => P.start + (i : ℤ) * B)
  let left := (List.range P.leftSteps).map (fun i : ℕ => P.finish + (i : ℤ) * A)
  have hRight : (right ++ [P.meeting]).IsChain predicate := by
    have h := (progression_chain P.start B (P.rightSteps + 1)).imp
      (S := predicate) (fun _ _ h => Or.inl h)
    simpa only [List.range_succ, List.map_append, List.map_cons, List.map_nil, right, meeting] using h
  have hLeft : ([P.meeting] ++ left.reverse).IsChain predicate := by
    have h := (progression_chain P.finish A (P.leftSteps + 1)).imp
      (S := fun x y => predicate y x) (fun x y h => Or.inr (by omega))
    have h' := List.isChain_reverse.mpr h
    simpa only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_singleton, left, meeting, P.meeting_eq] using h'
  simpa only [vertices, right, left, List.append_assoc, List.singleton_append] using
    hRight.append_overlap hLeft (by simp)

private theorem progression_head (start step : ℤ) (n : ℕ) :
    (((List.range n).map (fun i : ℕ => start + (i : ℤ) * step)) ++ [start + (n : ℤ) * step]).head? =
      some start := by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.head?_append, List.head?_map, List.head?_eq_getElem?, List.getElem?_range]
    simp
    omega

theorem vertices_head (P : Path A B) : P.vertices.head? = some P.start := by
  have h := progression_head P.start B P.rightSteps
  rw [show P.vertices = ((List.range P.rightSteps).map (fun i : ℕ => P.start + (i : ℤ) * B) ++
      [P.meeting]) ++ ((List.range P.leftSteps).map (fun i : ℕ => P.finish + (i : ℤ) * A)).reverse by
    simp only [vertices, List.append_assoc, List.singleton_append], List.head?_append]
  change (((List.range P.rightSteps).map (fun i : ℕ => P.start + (i : ℤ) * B) ++
      [P.start + (P.rightSteps : ℤ) * B]).head?).or _ = _
  rw [h]
  rfl

theorem vertices_last (P : Path A B) : P.vertices.getLast? = some P.finish := by
  rw [List.getLast?_eq_head?_reverse]
  have h := progression_head P.finish A P.leftSteps
  rw [show P.vertices.reverse = ((List.range P.leftSteps).map (fun i : ℕ =>
      P.finish + (i : ℤ) * A) ++ [P.meeting]) ++
      ((List.range P.rightSteps).map (fun i : ℕ => P.start + (i : ℤ) * B)).reverse by
    simp only [vertices, List.reverse_append, List.reverse_cons, List.reverse_reverse, List.append_assoc],
    List.head?_append, meeting, P.meeting_eq, h]
  rfl

theorem vertices_cons (P : Path A B) : P.start :: P.vertices.tail = P.vertices := by
  cases h : P.vertices with
  | nil => have h' := P.vertices_head; simp [h] at h'
  | cons x xs =>
    have h' := P.vertices_head
    simp only [h, List.head?_cons, Option.some.injEq] at h'
    simp [h']

theorem vertices_snoc (P : Path A B) : P.vertices.dropLast ++ [P.finish] = P.vertices :=
  List.dropLast_append_getLast? _ (by simp [vertices_last])

/-- Each step uses its outgoing position as a row and its incoming position as
a column. -/
def arrows (P : Path A B) : List (ℤ × ℤ) := P.vertices.dropLast.zip P.vertices.tail

theorem arrow_rows (P : Path A B) : P.arrows.map Prod.fst = P.vertices.dropLast :=
  List.map_fst_zip (by simp)

theorem arrow_columns (P : Path A B) : P.arrows.map Prod.snd = P.vertices.tail :=
  List.map_snd_zip (by simp)

theorem arrows_moves (P : Path A B) (edge : ℤ × ℤ) (he : edge ∈ P.arrows) :
    edge.2 = edge.1 + B ∨ edge.2 = edge.1 - A := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i + 1 < P.vertices.length := by
    simp only [arrows, List.length_zip, List.length_dropLast, List.length_tail, min_self] at hi
    omega
  have h := List.isChain_iff_getElem.mp P.vertices_steps i hi'
  simpa only [arrows, List.getElem_zip, List.getElem_dropLast, List.getElem_tail] using h

theorem arrows_balance (P : Path A B) :
    (P.finish :: P.arrows.map Prod.fst).Perm (P.start :: P.arrows.map Prod.snd) := by
  rw [P.arrow_rows, P.arrow_columns, P.vertices_cons]
  exact (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq P.vertices_snoc)

theorem finish_not_row (P : Path A B) (hA : 0 < A) (hB : 0 < B) :
    P.finish ∉ P.arrows.map Prod.fst := by
  rw [P.arrow_rows]
  have h := P.vertices_nodup hA hB
  rw [← P.vertices_snoc] at h
  intro hm
  exact (List.nodup_append.mp h).2.2 _ hm _ List.mem_cons_self rfl

theorem start_not_column (P : Path A B) (hA : 0 < A) (hB : 0 < B) :
    P.start ∉ P.arrows.map Prod.snd := by
  rw [P.arrow_columns]
  have h : (P.start :: P.vertices.tail).Nodup := P.vertices_cons.symm ▸ P.vertices_nodup hA hB
  exact (List.nodup_cons.mp h).1

end Path

structure Routing (A B : ℤ) (S T : Finset ℤ) (lo cap : ℤ) (excluded : Set ℤ) where
  paths : List (Path A B)
  starts : (paths.map Path.start).Perm S.toList
  finishes : (paths.map Path.finish).Perm T.toList
  disjoint : paths.Pairwise (fun P Q => Disjoint P.sites Q.sites)
  bounds : ∀ P ∈ paths, ∀ z ∈ P.sites, z ∈ Set.Icc lo cap
  avoids : ∀ P ∈ paths, ∀ z ∈ P.sites, z ∈ excluded → z = P.start ∨ z = P.finish

private theorem cons_erase_perm (S : Finset ℤ) {s : ℤ} (hs : s ∈ S) :
    (s :: (S.erase s).toList).Perm S.toList := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr
    ⟨by simp, Finset.nodup_toList _⟩) (Finset.nodup_toList _)).mpr
  intro z
  simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
  exact ⟨fun h => h.elim (fun he => he.symm ▸ hs) And.right, fun hz =>
    Classical.em (z = s) |>.elim Or.inl (fun he => Or.inr ⟨he, hz⟩)⟩

/-- The globally least available meeting gives one path disjoint from every
ray that has yet to be paired. -/
theorem least_meeting {A B lo cap : ℤ} (hB : 0 < B) (S T : Finset ℤ)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hLowerS : ∀ s ∈ S, lo ≤ s)
    (hMeet : ∀ s ∈ S, ∀ t ∈ T, ∃ z ≤ cap, z ∈ ray B s ∧ z ∈ ray A t)
    (hRight : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (ray B s) (ray B t))
    (hLeft : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (ray A s) (ray A t)) :
    ∃ P : Path A B, P.start ∈ S ∧ P.finish ∈ T ∧ P.meeting ≤ cap ∧
      (∀ s ∈ S.erase P.start, Disjoint P.sites (ray B s)) ∧
      (∀ t ∈ T.erase P.finish, Disjoint P.sites (ray A t)) := by
  classical
  let candidates := (Finset.Icc lo cap).filter
    (fun z => ∃ s ∈ S, ∃ t ∈ T, z ∈ ray B s ∧ z ∈ ray A t)
  have hCand : candidates.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    obtain ⟨t, ht⟩ := hT
    obtain ⟨z, hz, hR, hL⟩ := hMeet s hs t ht
    have hzLow := (hLowerS s hs).trans (start_le_of_mem hB.le hR)
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzLow, hz⟩, s, hs, t, ht, hR, hL⟩⟩
  let z := candidates.min' hCand
  obtain ⟨hz, s, hs, t, ht, ⟨i, hzi⟩, ⟨j, hzj⟩⟩ :=
    Finset.mem_filter.mp (candidates.min'_mem hCand)
  have hzCap := (Finset.mem_Icc.mp hz).2
  have hLeast {x a b : ℤ} (ha : a ∈ S) (hb : b ∈ T) (hRA : x ∈ ray B a) (hLB : x ∈ ray A b) :
      z ≤ x := by
    by_cases hx : x ≤ cap
    · have hxLo := (hLowerS a ha).trans (start_le_of_mem hB.le hRA)
      exact candidates.min'_le _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hxLo, hx⟩, a, ha, b, hb, hRA, hLB⟩)
    · exact hzCap.trans (le_of_lt (lt_of_not_ge hx))
  let P : Path A B := ⟨s, t, i, j, hzi.symm.trans hzj, fun _ hR hL => hzi ▸ hLeast hs ht hR hL⟩
  have hEq : P.meeting = z := hzi.symm
  refine ⟨P, hs, ht, hEq.symm ▸ hzCap, ?_, ?_⟩
  · intro w hw
    obtain ⟨hne, hwS⟩ := Finset.mem_erase.mp hw
    apply Set.disjoint_left.mpr
    rintro x ⟨hR | hL, hLo⟩ hRw
    · exact Set.disjoint_left.mp (hRight s hs w hwS hne.symm) hR hRw
    · have hEq' : x = P.meeting := le_antisymm hLo (hEq.symm ▸ hLeast hwS ht hRw hL)
      exact Set.disjoint_left.mp (hRight s hs w hwS hne.symm) P.meeting_right (hEq' ▸ hRw)
  · intro w hw
    obtain ⟨hne, hwT⟩ := Finset.mem_erase.mp hw
    apply Set.disjoint_left.mpr
    rintro x ⟨hR | hL, hLo⟩ hLw
    · have hEq' : x = P.meeting := le_antisymm hLo (hEq.symm ▸ hLeast hs hwT hR hLw)
      exact Set.disjoint_left.mp (hLeft t ht w hwT hne.symm) P.meeting_left (hEq' ▸ hLw)
    · exact Set.disjoint_left.mp (hLeft t ht w hwT hne.symm) hL hLw

/-- Pair equal finite families by their least remaining meeting, keeping every
point of the chosen paths distinct from all previously chosen paths. -/
theorem disjoint_ray_pairing {A B lo cap : ℤ} (hA : 0 < A) (hB : 0 < B)
    (S T : Finset ℤ) (excluded : Set ℤ)
    (hCard : S.card = T.card)
    (hLowerS : ∀ s ∈ S, lo ≤ s) (hLowerT : ∀ t ∈ T, lo ≤ t)
    (hMeet : ∀ s ∈ S, ∀ t ∈ T, ∃ z ≤ cap, z ∈ ray B s ∧ z ∈ ray A t)
    (hRight : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (ray B s) (ray B t))
    (hLeft : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (ray A s) (ray A t))
    (hAvoidS : ∀ s ∈ S, ∀ z ∈ ray B s, z ∈ excluded → z = s)
    (hAvoidT : ∀ t ∈ T, ∀ z ∈ ray A t, z ∈ excluded → z = t) :
    Nonempty (Routing A B S T lo cap excluded) := by
  classical
  revert T hCard hLowerS hLowerT hMeet hRight hLeft hAvoidS hAvoidT
  refine Finset.eraseInduction (p := fun S => ∀ (T : Finset ℤ),
    S.card = T.card → (∀ s ∈ S, lo ≤ s) → (∀ t ∈ T, lo ≤ t) →
    (∀ s ∈ S, ∀ t ∈ T, ∃ z ≤ cap, z ∈ ray B s ∧ z ∈ ray A t) →
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (ray B s) (ray B t)) →
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (ray A s) (ray A t)) →
    (∀ s ∈ S, ∀ z ∈ ray B s, z ∈ excluded → z = s) →
    (∀ t ∈ T, ∀ z ∈ ray A t, z ∈ excluded → z = t) →
    Nonempty (Routing A B S T lo cap excluded)) ?_ S
  intro S ih T hCard hLowerS hLowerT hMeet hRight hLeft hAvoidS hAvoidT
  by_cases hEmpty : S = ∅
  · subst S
    have hTEmpty : T = ∅ := Finset.card_eq_zero.mp (by simpa using hCard.symm)
    subst T
    exact ⟨⟨[], by simp, by simp, List.Pairwise.nil, by simp, by simp⟩⟩
  have hS := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hT : T.Nonempty := Finset.card_pos.mp (hCard ▸ hS.card_pos)
  obtain ⟨P, hs, ht, hCap, hDisS, hDisT⟩ :=
    least_meeting hB S T hS hT hLowerS hMeet hRight hLeft
  have hCard' : (S.erase P.start).card = (T.erase P.finish).card := by
    rw [Finset.card_erase_of_mem hs, Finset.card_erase_of_mem ht, hCard]
  obtain ⟨R⟩ := ih P.start hs (T.erase P.finish) hCard'
    (fun s hs' => hLowerS s (Finset.mem_of_mem_erase hs'))
    (fun t ht' => hLowerT t (Finset.mem_of_mem_erase ht'))
    (fun s hs' t ht' => hMeet s (Finset.mem_of_mem_erase hs') t (Finset.mem_of_mem_erase ht'))
    (fun s hs' t ht' => hRight s (Finset.mem_of_mem_erase hs') t (Finset.mem_of_mem_erase ht'))
    (fun s hs' t ht' => hLeft s (Finset.mem_of_mem_erase hs') t (Finset.mem_of_mem_erase ht'))
    (fun s hs' => hAvoidS s (Finset.mem_of_mem_erase hs'))
    (fun t ht' => hAvoidT t (Finset.mem_of_mem_erase ht'))
  refine ⟨⟨P :: R.paths, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (R.starts.cons _).trans (cons_erase_perm S hs)
  · exact (R.finishes.cons _).trans (cons_erase_perm T ht)
  · refine List.pairwise_cons.mpr ⟨?_, R.disjoint⟩
    intro Q hQ
    apply Set.disjoint_left.mpr
    intro z hz hzQ
    have hsQ : Q.start ∈ S.erase P.start := Finset.mem_toList.mp
      (R.starts.mem_iff.mp (List.mem_map_of_mem (f := Path.start) hQ))
    have htQ : Q.finish ∈ T.erase P.finish := Finset.mem_toList.mp
      (R.finishes.mem_iff.mp (List.mem_map_of_mem (f := Path.finish) hQ))
    exact hzQ.1.elim (Set.disjoint_left.mp (hDisS _ hsQ) hz) (Set.disjoint_left.mp (hDisT _ htQ) hz)
  · intro Q hQ z hz
    rcases List.mem_cons.mp hQ with rfl | hQ
    · refine ⟨?_, le_trans hz.2 hCap⟩
      exact hz.1.elim (fun hzR => (hLowerS _ hs).trans (start_le_of_mem hB.le hzR))
        (fun hzL => (hLowerT _ ht).trans (start_le_of_mem hA.le hzL))
    · exact R.bounds Q hQ z hz
  · intro Q hQ z hz hExcluded
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact hz.1.elim (fun hzR => Or.inl (hAvoidS _ hs _ hzR hExcluded))
        (fun hzL => Or.inr (hAvoidT _ ht _ hzL hExcluded))
    · exact R.avoids Q hQ z hz hExcluded

/-- The integer pairing used in bounded routing, with a common upper bound one
period after a bound for all starts and finishes. -/
theorem coprime_disjoint_ray_pairing {A B lo pivot : ℤ} (hA : 0 < A) (hB : 0 < B)
    (hCoprime : IsCoprime A B) (S T : Finset ℤ) (excluded : Set ℤ)
    (hCard : S.card = T.card)
    (hBoundsS : ∀ s ∈ S, lo ≤ s ∧ s ≤ pivot) (hBoundsT : ∀ t ∈ T, lo ≤ t ∧ t ≤ pivot)
    (hRight : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (ray B s) (ray B t))
    (hLeft : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (ray A s) (ray A t))
    (hAvoidS : ∀ s ∈ S, ∀ z ∈ ray B s, z ∈ excluded → z = s)
    (hAvoidT : ∀ t ∈ T, ∀ z ∈ ray A t, z ∈ excluded → z = t) :
    Nonempty (Routing A B S T lo (pivot + A * B) excluded) := by
  apply disjoint_ray_pairing hA hB _ _ _ hCard (fun s hs => (hBoundsS s hs).1)
    (fun t ht => (hBoundsT t ht).1) _ hRight hLeft hAvoidS hAvoidT
  intro s hs t ht
  obtain ⟨z, _, hz, hR, hL⟩ :=
    coprime_ray_meeting hA hB hCoprime (hBoundsS s hs).2 (hBoundsT t ht).2
  exact ⟨z, hz.le, hR, hL⟩

theorem bounded_disjoint_ray_pairing {A : ℤ} (hA : 0 < A) (S T : Finset ℤ) (excluded : Set ℤ)
    (hCard : S.card = T.card)
    (hBoundsS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ 8 * A) (hBoundsT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 8 * A)
    (hResS : Set.InjOn (fun z : ℤ => z % (4 * A + 1)) S)
    (hResT : Set.InjOn (fun z : ℤ => z % A) T)
    (hBelowS : ∀ s ∈ S, ∀ z ∈ excluded, z % (4 * A + 1) = s % (4 * A + 1) → z ≤ s)
    (hBelowT : ∀ t ∈ T, ∀ z ∈ excluded, z % A = t % A → z ≤ t) :
    Nonempty (Routing A (4 * A + 1) S T 0 (8 * A + A * (4 * A + 1)) excluded) := by
  have hB : 0 < 4 * A + 1 := by omega
  apply coprime_disjoint_ray_pairing hA hB (scheme_coprime A) S T excluded hCard hBoundsS hBoundsT
  · intro s hs t ht hNe
    exact ray_disjoint_of_mod_ne (fun h => hNe (hResS hs ht h))
  · intro s hs t ht hNe
    exact ray_disjoint_of_mod_ne (fun h => hNe (hResT hs ht h))
  · intro s hs z hz hEx
    exact le_antisymm (hBelowS s hs z hEx (mod_eq_of_ray hz)) (start_le_of_mem hB.le hz)
  · intro t ht z hz hEx
    exact le_antisymm (hBelowT t ht z hEx (mod_eq_of_ray hz)) (start_le_of_mem hA.le hz)

namespace Routing

variable {A B lo cap : ℤ} {S T : Finset ℤ} {excluded : Set ℤ}

def arrows (R : Routing A B S T lo cap excluded) : List (ℤ × ℤ) :=
  R.paths.flatMap Path.arrows

theorem arrows_moves (R : Routing A B S T lo cap excluded) (arrow : ℤ × ℤ) (h : arrow ∈ R.arrows) :
    arrow.2 = arrow.1 + B ∨ arrow.2 = arrow.1 - A := by
  obtain ⟨P, _, hP⟩ := List.mem_flatMap.mp h
  exact P.arrows_moves arrow hP

theorem vertices_nodup (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B) :
    (R.paths.flatMap Path.vertices).Nodup := by
  rw [List.flatMap_def, List.nodup_flatten]
  refine ⟨?_, List.pairwise_map.mpr (R.disjoint.imp ?_)⟩
  · intro l hl
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp hl
    exact P.vertices_nodup hA hB
  · intro P Q hPQ
    apply List.disjoint_left.mpr
    intro z hzP hzQ
    exact Set.disjoint_left.mp hPQ ((P.vertices_mem hA hB z).mp hzP) ((Q.vertices_mem hA hB z).mp hzQ)

private theorem flatMap_sublist {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ a, List.Sublist (f a) (g a)) : List.Sublist (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a as ih => exact (h a).append ih

theorem arrows_rows_nodup (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B) :
    (R.arrows.map Prod.fst).Nodup := by
  rw [arrows, List.map_flatMap]
  simp only [Path.arrow_rows]
  exact (flatMap_sublist _ _ _ (fun P : Path A B => List.dropLast_sublist P.vertices)).nodup
    (R.vertices_nodup hA hB)

theorem arrows_columns_nodup (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B) :
    (R.arrows.map Prod.snd).Nodup := by
  rw [arrows, List.map_flatMap]
  simp only [Path.arrow_columns]
  exact (flatMap_sublist _ _ _ (fun P : Path A B => List.tail_sublist P.vertices)).nodup
    (R.vertices_nodup hA hB)

theorem arrows_rows_bounds (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B)
    {z : ℤ} (hz : z ∈ R.arrows.map Prod.fst) : z ∈ Set.Icc lo cap := by
  rw [arrows, List.map_flatMap, List.mem_flatMap] at hz
  obtain ⟨P, hP, hzP⟩ := hz
  rw [P.arrow_rows] at hzP
  exact R.bounds P hP z ((P.vertices_mem hA hB z).mp (List.dropLast_sublist P.vertices |>.subset hzP))

theorem arrows_length_le (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B) :
    R.arrows.length ≤ (cap + 1 - lo).toNat := by
  have hSub : (R.arrows.map Prod.fst).toFinset ⊆ Finset.Icc lo cap := by
    intro z hz
    exact Finset.mem_Icc.mpr (R.arrows_rows_bounds hA hB (List.mem_toFinset.mp hz))
  have h := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup (R.arrows_rows_nodup hA hB), List.length_map, Int.card_Icc] at h
  exact h

theorem forbidden_row_is_start (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B)
    {z : ℤ} (hz : z ∈ R.arrows.map Prod.fst) (hEx : z ∈ excluded) : z ∈ S := by
  rw [arrows, List.map_flatMap, List.mem_flatMap] at hz
  obtain ⟨P, hP, hzP⟩ := hz
  have hVert : z ∈ P.vertices := by
    rw [P.arrow_rows] at hzP
    exact (List.dropLast_sublist P.vertices).subset hzP
  rcases R.avoids P hP z ((P.vertices_mem hA hB z).mp hVert) hEx with h | h
  · exact Finset.mem_toList.mp (R.starts.mem_iff.mp (List.mem_map.mpr ⟨P, hP, h.symm⟩))
  · exact (P.finish_not_row hA hB (h ▸ hzP)).elim

theorem forbidden_column_is_finish (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B)
    {z : ℤ} (hz : z ∈ R.arrows.map Prod.snd) (hEx : z ∈ excluded) : z ∈ T := by
  rw [arrows, List.map_flatMap, List.mem_flatMap] at hz
  obtain ⟨P, hP, hzP⟩ := hz
  have hVert : z ∈ P.vertices := by
    rw [P.arrow_columns] at hzP
    exact (List.tail_sublist P.vertices).subset hzP
  rcases R.avoids P hP z ((P.vertices_mem hA hB z).mp hVert) hEx with h | h
  · exact (P.start_not_column hA hB (h ▸ hzP)).elim
  · exact Finset.mem_toList.mp (R.finishes.mem_iff.mp (List.mem_map.mpr ⟨P, hP, h.symm⟩))

private theorem list_balance (paths : List (Path A B)) :
    (paths.map Path.finish ++ (paths.flatMap Path.arrows).map Prod.fst).Perm
      (paths.map Path.start ++ (paths.flatMap Path.arrows).map Prod.snd) := by
  induction paths with
  | nil => simp
  | cons P ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.cons_append]
    let rows := (ps.flatMap Path.arrows).map Prod.fst
    let columns := (ps.flatMap Path.arrows).map Prod.snd
    have h₁ := (List.perm_append_comm_assoc (ps.map Path.finish) (P.arrows.map Prod.fst) rows).cons P.finish
    have h₂ := P.arrows_balance.append ih
    have h₃ := (List.perm_append_comm_assoc (P.arrows.map Prod.snd) (ps.map Path.start) columns).cons P.start
    exact h₁.trans (h₂.trans h₃)

theorem arrows_balance (R : Routing A B S T lo cap excluded) :
    (T.toList ++ R.arrows.map Prod.fst).Perm (S.toList ++ R.arrows.map Prod.snd) :=
  (R.finishes.symm.append_right _).trans ((list_balance R.paths).trans (R.starts.append_right _))

end Routing

end Lax902677Proofs.IntegerRayRouting
