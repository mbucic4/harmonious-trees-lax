import Mathlib.Tactic

/-! ## Cube Transfers -/

section

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CubeTransfers

noncomputable section

theorem bounded_sum_exists {α : Type*} [DecidableEq α]
    (s : Finset α) (capacity : α → ℤ) (hCapacity : ∀ i ∈ s, 0 ≤ capacity i)
    (k : ℤ) (hk : 0 ≤ k) (hTotal : k ≤ ∑ i ∈ s, capacity i) :
    ∃ amount : α → ℤ, (∀ i ∈ s, 0 ≤ amount i ∧ amount i ≤ capacity i) ∧
      (∑ i ∈ s, amount i) = k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty] at hTotal
    exact ⟨0, by simp, by simpa using (le_antisymm hTotal hk).symm⟩
  | @insert a s ha ih =>
    let i := min k (capacity a)
    have hi : 0 ≤ i := le_min hk (hCapacity a (mem_insert_self a s))
    have hk' : 0 ≤ k - i := sub_nonneg.2 (min_le_left _ _)
    have hSub (x : α) (hx : x ∈ s) : 0 ≤ capacity x := hCapacity x (mem_insert_of_mem hx)
    rw [sum_insert ha] at hTotal
    have hBound : k - i ≤ ∑ x ∈ s, capacity x := by
      dsimp only [i]
      rcases le_total k (capacity a) with h | h
      · rw [min_eq_left h, sub_self]
        exact sum_nonneg hSub
      · rw [min_eq_right h]
        omega
    obtain ⟨amount, hAmount, hSum⟩ := ih hSub (k - i) hk' hBound
    refine ⟨Function.update amount a i, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simpa only [Function.update_self] using And.intro hi (min_le_right k (capacity x))
      · have hxa : x ≠ a := fun he => ha (he ▸ hx)
        simpa only [Function.update_of_ne hxa] using hAmount x hx
    · rw [sum_insert ha, Function.update_self]
      have hSame : (∑ x ∈ s, Function.update amount a i x) = ∑ x ∈ s, amount x := by
        apply sum_congr rfl
        intro x hx
        have hxa : x ≠ a := fun he => ha (he ▸ hx)
        exact Function.update_of_ne hxa _ _
      rw [hSame, hSum]
      omega

private theorem cut_nonnegative {α : Type*} [Fintype α]
    (a b : α → ℤ) {A : ℤ} (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A)
    (hTotal : (∑ i, a i) + (∑ i, b i) = 0) (haTotal : 0 ≤ ∑ i, a i) :
    ∃ t : α → ℤ, (∑ i, t i) = ∑ i, a i ∧
      ∀ i, |t i| ≤ A ∧ |a i - t i| ≤ A ∧ |b i + t i| ≤ A := by
  classical
  let cap i := min A (min (A + a i) (A - b i))
  have hCap (i : α) : 0 ≤ cap i := by
    obtain ⟨ha₁, _⟩ := abs_le.1 (ha i)
    obtain ⟨_, hb₂⟩ := abs_le.1 (hb i)
    exact le_min hA (le_min (by omega) (by omega))
  have hCapDouble (i : α) : a i - b i ≤ 2 * cap i := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.1 (ha i)
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 (hb i)
    dsimp only [cap]
    omega
  have hDouble : (∑ i, a i) - (∑ i, b i) ≤ 2 * ∑ i, cap i := by
    rw [← sum_sub_distrib, mul_sum]
    exact sum_le_sum (fun i _ => hCapDouble i)
  obtain ⟨t, ht, hSum⟩ := bounded_sum_exists univ cap (fun i _ => hCap i)
    (∑ i, a i) haTotal (by omega)
  refine ⟨t, hSum, fun i => ?_⟩
  obtain ⟨ht₁, ht₂⟩ := ht i (mem_univ i)
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 (ha i)
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 (hb i)
  dsimp only [cap] at ht₂
  exact ⟨abs_le.2 ⟨by omega, by omega⟩,
    abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

private theorem cut_transfer {α : Type*} [Fintype α]
    (a b : α → ℤ) {A : ℤ} (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ A)
    (hTotal : (∑ i, a i) + (∑ i, b i) = 0) :
    ∃ t : α → ℤ, (∑ i, t i) = ∑ i, a i ∧
      ∀ i, |t i| ≤ A ∧ |a i - t i| ≤ A ∧ |b i + t i| ≤ A := by
  by_cases h : 0 ≤ ∑ i, a i
  · exact cut_nonnegative a b hA ha hb hTotal h
  · have hTotal' : (∑ i, b i) + (∑ i, a i) = 0 := by omega
    obtain ⟨t, ht, hBounds⟩ := cut_nonnegative b a hA hb ha hTotal' (by omega)
    refine ⟨fun i => -t i, ?_, fun i => ?_⟩
    · rw [sum_neg_distrib, ht]
      omega
    · obtain ⟨h₁, h₂, h₃⟩ := hBounds i
      rw [abs_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      exact ⟨h₁, h₃, h₂⟩

/-- Vertices of the recursively presented Boolean cube. -/
abbrev Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

instance cubeFintype : ∀ n, Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd Bool (Cube n) inferInstance (cubeFintype n)

/-- Adjacency in the Boolean cube, given by changing one coordinate. -/
def Adj : (n : ℕ) → Cube n → Cube n → Prop
  | 0, _, _ => False
  | n + 1, (a, x), (b, y) => (a = b ∧ Adj n x y) ∨ (a ≠ b ∧ x = y)

theorem adj_symmetric (n : ℕ) (x y : Cube n) : Adj n x y ↔ Adj n y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a, x⟩
    rcases y with ⟨b, y⟩
    change ((a = b ∧ Adj n x y) ∨ (a ≠ b ∧ x = y)) ↔
      ((b = a ∧ Adj n y x) ∨ (b ≠ a ∧ y = x))
    constructor
    · rintro (⟨he, hAdj⟩ | ⟨hne, hxy⟩)
      · exact Or.inl ⟨he.symm, (ih x y).1 hAdj⟩
      · exact Or.inr ⟨Ne.symm hne, hxy.symm⟩
    · rintro (⟨he, hAdj⟩ | ⟨hne, hxy⟩)
      · exact Or.inl ⟨he.symm, (ih x y).2 hAdj⟩
      · exact Or.inr ⟨Ne.symm hne, hxy.symm⟩

noncomputable def neighbours (n : ℕ) (x : Cube n) : Finset (Cube n) := by
  classical
  exact univ.filter (Adj n x)

@[simp] theorem mem_neighbours (n : ℕ) (x y : Cube n) : y ∈ neighbours n x ↔ Adj n x y := by
  classical
  simp [neighbours]

@[simp] theorem card_neighbours (n : ℕ) (x : Cube n) : (neighbours n x).card = n := by
  classical
  induction n with
  | zero =>
    have h : neighbours 0 x = ∅ := by
      ext y
      rw [mem_neighbours 0 x y]
      simp [Adj]
    rw [h, card_empty]
  | succ n ih =>
    rcases x with ⟨a, x⟩
    let inside : Finset (Cube (n + 1)) := (neighbours n x).image (fun y => (a, y))
    let across : Cube (n + 1) := (!a, x)
    have hSet : neighbours (n + 1) (a, x) = insert across inside := by
      ext ⟨b, y⟩
      rw [mem_neighbours (n + 1) (a, x) (b, y)]
      cases a <;> cases b <;> simp [Adj, inside, across, eq_comm (a := x)]
    have hNo : across ∉ inside := by cases a <;> simp [inside, across]
    have hCard : inside.card = n :=
      (card_image_of_injective _ (fun y z h => congrArg Prod.snd h)).trans (ih x)
    rw [hSet, card_insert_of_notMem hNo, hCard]

/-- With a fixed number of copies per oriented edge, each representative is
charged once at each incident edge endpoint. -/
theorem oriented_exchange_load (n copies : ℕ) (load : Cube n → ℕ) :
    copies * (∑ x, ∑ y ∈ neighbours n x, (load x + load y)) =
      2 * copies * n * ∑ x, load x := by
  classical
  have hFirst : (∑ x, ∑ _y ∈ neighbours n x, load x) = n * ∑ x, load x := by
    simp [sum_const, mul_sum]
  have hSwap :
      (∑ x, ∑ y ∈ neighbours n x, load y) = ∑ x, ∑ _y ∈ neighbours n x, load x := by
    simp only [neighbours, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases h : Adj n x y
    · simp [h, (adj_symmetric n x y).1 h]
    · have h' : ¬ Adj n y x := fun h' => h ((adj_symmetric n x y).2 h')
      simp [h, h']
  simp only [sum_add_distrib, hSwap, hFirst]
  ring

private def splitFlow {α : Type*} [DecidableEq α] (left right : α → α → ℤ)
    (across : α → ℤ) : (Bool × α) → (Bool × α) → ℤ
  | (false, x), (false, y) => left x y
  | (true, x), (true, y) => right x y
  | (false, x), (true, y) => if x = y then across x else 0
  | (true, x), (false, y) => if x = y then -across x else 0

/-- An integral antisymmetric flow on the cube with prescribed vertex
weights and edge load at most the stated cap. Each arc's signed flow yields
that many unit transfers in its indicated direction. -/
theorem cube_transfers (n : ℕ) (weight : Cube n → ℤ) {A : ℤ} (hA : 0 ≤ A)
    (hWeight : ∀ x, |weight x| ≤ A) (hTotal : (∑ x, weight x) = 0) :
    ∃ flow : Cube n → Cube n → ℤ,
      (∀ x y, flow x y = -flow y x) ∧ (∀ x y, ¬ Adj n x y → flow x y = 0) ∧
      (∀ x y, |flow x y| ≤ A) ∧ (∀ x, (∑ y, flow x y) = weight x) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0, by simp, by simp, fun _ _ => by simpa using hA, fun x => ?_⟩
    change (∑ y : Unit, weight y) = 0 at hTotal
    change Unit at x
    cases x
    rw [sum_const_zero]
    exact hTotal.symm.trans (Fintype.sum_unique weight)
  | succ n ih =>
    let a : Cube n → ℤ := fun x => weight (false, x)
    let b : Cube n → ℤ := fun x => weight (true, x)
    have hTotal' : (∑ i, a i) + (∑ i, b i) = 0 := by
      change (∑ x : Bool × Cube n, weight x) = 0 at hTotal
      rw [Fintype.sum_prod_type, Fintype.sum_bool] at hTotal
      simpa only [a, b, add_comm] using hTotal
    obtain ⟨t, ht, hShift⟩ := cut_transfer a b hA (fun x => hWeight (false, x))
      (fun x => hWeight (true, x)) hTotal'
    obtain ⟨L, hLanti, hLAdj, hLcap, hLdiv⟩ := ih (fun x => a x - t x)
      (fun x => (hShift x).2.1) (by rw [sum_sub_distrib, ht, sub_self])
    obtain ⟨R, hRanti, hRAdj, hRcap, hRdiv⟩ := ih (fun x => b x + t x)
      (fun x => (hShift x).2.2) (by rw [sum_add_distrib, ht]; omega)
    refine ⟨splitFlow L R t, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      cases x₁ <;> cases y₁
      · exact hLanti x₂ y₂
      · by_cases he : x₂ = y₂
        · subst y₂
          simp [splitFlow]
        · simp [splitFlow, he, Ne.symm he]
      · by_cases he : x₂ = y₂
        · subst y₂
          simp [splitFlow]
        · simp [splitFlow, he, Ne.symm he]
      · exact hRanti x₂ y₂
    · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
      cases x₁ <;> cases y₁
      · exact hLAdj x₂ y₂ (fun he => h (Or.inl ⟨rfl, he⟩))
      · have he : x₂ ≠ y₂ := fun he => h (Or.inr ⟨by decide, he⟩)
        simp [splitFlow, he]
      · have he : x₂ ≠ y₂ := fun he => h (Or.inr ⟨by decide, he⟩)
        simp [splitFlow, he]
      · exact hRAdj x₂ y₂ (fun he => h (Or.inl ⟨rfl, he⟩))
    · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      cases x₁ <;> cases y₁
      · exact hLcap x₂ y₂
      · by_cases he : x₂ = y₂
        · simpa [splitFlow, he] using (hShift y₂).1
        · simpa [splitFlow, he] using hA
      · by_cases he : x₂ = y₂
        · simpa [splitFlow, he] using (hShift y₂).1
        · simpa [splitFlow, he] using hA
      · exact hRcap x₂ y₂
    · rintro ⟨x₁, x₂⟩
      change (∑ y : Bool × Cube n, splitFlow L R t (x₁, x₂) y) = weight (x₁, x₂)
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases x₁
      · simp [splitFlow, hLdiv, a]
      · simp [splitFlow, hRdiv, b]

/-- Coefficients on oriented edges express any bounded zero-total combination
of vertex representatives by bounded exchanges. -/
theorem cube_exchange (n : ℕ) (weight : Cube n → ℤ) {A : ℤ} (hA : 0 ≤ A)
    (hWeight : ∀ x, |weight x| ≤ A) (hTotal : (∑ x, weight x) = 0) :
    ∃ amount : Cube n → Cube n → ℤ,
      (∀ x y, 0 ≤ amount x y ∧ amount x y ≤ A) ∧
      (∀ x y, ¬ Adj n x y → amount x y = 0) ∧
      (∀ x y, amount x y = 0 ∨ amount y x = 0) ∧
      ∀ representative : Cube n → ℤ,
        (∑ x, ∑ y, amount x y * (representative x - representative y)) =
          ∑ x, weight x * representative x := by
  obtain ⟨f, hAnti, hAdj, hCap, hDiv⟩ := cube_transfers n weight hA hWeight hTotal
  let amount (x y : Cube n) := max 0 (f x y)
  have hDifference (x y : Cube n) : amount x y - amount y x = f x y := by
    dsimp [amount]
    have h := hAnti x y
    omega
  refine ⟨amount, ?_, ?_, ?_, fun R => ?_⟩
  · intro x y
    exact ⟨le_max_left _ _, max_le hA (abs_le.1 (hCap x y)).2⟩
  · intro x y h
    simp [amount, hAdj x y h]
  · intro x y
    dsimp [amount]
    have h := hAnti x y
    omega
  calc
    _ = (∑ x, ∑ y, amount x y * R x) - ∑ x, ∑ y, amount x y * R y := by
      simp only [mul_sub, sum_sub_distrib]
    _ = (∑ x, ∑ y, amount x y * R x) - ∑ x, ∑ y, amount y x * R x := by
      congr 1
      exact sum_comm
    _ = ∑ x, ∑ y, f x y * R x := by
      simp only [← sum_sub_distrib, ← sub_mul, hDifference]
    _ = _ := by simp only [← sum_mul, hDiv]

end

end Lax902677Proofs.CubeTransfers

end

/-! ## Reserve Marking -/

section

open Finset
open scoped BigOperators

namespace Lax902677Proofs.ReserveMarking

/-- A finite supply can be marked with disjoint classes of prescribed sizes
whenever the total demand fits in the supply. -/
theorem exists_marks {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (demand : ι → ℕ) (hTotal : (∑ i, demand i) ≤ Fintype.card V) :
    ∃ mark : V → Option ι, ∀ i, (univ.filter fun v => mark v = some i).card = demand i := by
  classical
  let Slots := Σ i, Fin (demand i)
  have hSlots : Fintype.card Slots ≤ Fintype.card V := by
    simpa only [Slots, Fintype.card_sigma, Fintype.card_fin] using hTotal
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le hSlots
  let mark (v : V) : Option ι :=
    if hv : ∃ slot, place slot = v then some hv.choose.1 else none
  have hMarkPlace (i : ι) (j : Fin (demand i)) : mark (place ⟨i, j⟩) = some i := by
    have hFound : ∃ slot, place slot = place ⟨i, j⟩ := ⟨⟨i, j⟩, rfl⟩
    simp only [mark, dif_pos hFound]
    rw [place.injective hFound.choose_spec]
  refine ⟨mark, fun i => ?_⟩
  let placeClass : Fin (demand i) ↪ V :=
    ⟨fun j => place ⟨i, j⟩, fun j k he =>
      Fin.ext (congrArg (fun slot : Slots => slot.2.val) (place.injective he))⟩
  have hFibre : (univ.filter fun v => mark v = some i) = univ.map placeClass := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hMark
      by_cases hFound : ∃ slot, place slot = v
      · let slot := hFound.choose
        have hPlace : place slot = v := hFound.choose_spec
        have hIndex : slot.1 = i := by
          simpa only [mark, dif_pos hFound, Option.some.injEq] using hMark
        rcases slot with ⟨a, j⟩
        change a = i at hIndex
        subst a
        exact ⟨j, hPlace⟩
      · simp [mark, hFound] at hMark
    · rintro ⟨j, rfl⟩
      exact hMarkPlace i j
  rw [hFibre, card_map, card_univ, Fintype.card_fin]

theorem card_cube (dimension : ℕ) : Fintype.card (CubeTransfers.Cube dimension) = 2 ^ dimension := by
  induction dimension with
  | zero => simp [CubeTransfers.Cube]
  | succ n ih =>
    change Fintype.card (Bool × CubeTransfers.Cube n) = 2 ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ']

theorem exists_marks_for_signed_load {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (load : ι → ℤ) (hTotal : (∑ i, (load i).natAbs) ≤ Fintype.card V) :
    ∃ mark : V → Option ι, ∀ i, |load i| = ((univ.filter fun v => mark v = some i).card : ℤ) := by
  obtain ⟨mark, hCount⟩ := exists_marks (V := V) (fun i => (load i).natAbs) hTotal
  refine ⟨mark, fun i => ?_⟩
  rw [hCount]
  exact (Int.natCast_natAbs (load i)).symm

end Lax902677Proofs.ReserveMarking

end
