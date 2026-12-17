import Mathlib.Tactic

/-!
Binary skeleton labels in the bounded-routing argument of the manuscript.
The parameter n counts ordinary vertices, so the manuscript's k is n + 2.
-/

namespace Lax902677Proofs.BoundedSkeletonResidues

@[ext] structure PairIndex (n : ℕ) where
  lower : Fin n
  upper : Fin n
  increasing : lower < upper

inductive BinaryCode (n : ℕ)
  | single (i : Fin n)
  | pair (ij : PairIndex n)

def PairIndex.value {n : ℕ} (ij : PairIndex n) : ℕ :=
  2 ^ ij.lower.val + 2 ^ ij.upper.val

def BinaryCode.value {n : ℕ} : BinaryCode n → ℕ
  | .single i => 2 ^ i.val
  | .pair ij => ij.value

def BinaryCode.evaluate {n : ℕ} (label : Fin n → ℤ) : BinaryCode n → ℤ
  | .single i => label i
  | .pair ij => label ij.lower + label ij.upper

private theorem two_pow_mono : StrictMono (fun i : ℕ => (2 : ℕ) ^ i) :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide) h

theorem PairIndex.between {n : ℕ} (ij : PairIndex n) :
    2 ^ ij.upper.val < ij.value ∧ ij.value < 2 ^ (ij.upper.val + 1) := by
  have hLo : 0 < 2 ^ ij.lower.val := Nat.two_pow_pos _
  have hLt : 2 ^ ij.lower.val < 2 ^ ij.upper.val := two_pow_mono ij.increasing
  have hNext : (2 : ℕ) ^ (ij.upper.val + 1) = 2 ^ ij.upper.val + 2 ^ ij.upper.val := by
    rw [pow_succ, Nat.mul_two]
  rw [hNext, PairIndex.value]
  omega

theorem PairIndex.value_injective (n : ℕ) : Function.Injective (PairIndex.value (n := n)) := by
  intro a b he
  have ha := a.between
  have hb := b.between
  have hUpper : a.upper.val = b.upper.val := by
    by_contra hNe
    rcases lt_or_gt_of_ne hNe with hLt | hLt
    · have hPow : (2 : ℕ) ^ (a.upper.val + 1) ≤ 2 ^ b.upper.val :=
        two_pow_mono.monotone (Nat.succ_le_of_lt hLt)
      omega
    · have hPow : (2 : ℕ) ^ (b.upper.val + 1) ≤ 2 ^ a.upper.val :=
        two_pow_mono.monotone (Nat.succ_le_of_lt hLt)
      omega
  have hLower : a.lower.val = b.lower.val := by
    apply two_pow_mono.injective
    unfold PairIndex.value at he
    rw [hUpper] at he
    exact Nat.add_right_cancel he
  exact PairIndex.ext (Fin.ext hLower) (Fin.ext hUpper)

theorem PairIndex.ne_power {n : ℕ} (ij : PairIndex n) (i : ℕ) : ij.value ≠ 2 ^ i := by
  have hBounds := ij.between
  intro he
  by_cases h : i ≤ ij.upper.val
  · have hPow : (2 : ℕ) ^ i ≤ 2 ^ ij.upper.val := two_pow_mono.monotone h
    omega
  · have hPow : (2 : ℕ) ^ (ij.upper.val + 1) ≤ 2 ^ i :=
      two_pow_mono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
    omega

theorem BinaryCode.value_injective (n : ℕ) : Function.Injective (BinaryCode.value (n := n)) := by
  rintro (i | ij) (j | kl) he
  · exact congrArg BinaryCode.single (Fin.ext (two_pow_mono.injective he))
  · exact (kl.ne_power i.val he.symm).elim
  · exact (ij.ne_power j.val he).elim
  · exact congrArg BinaryCode.pair (PairIndex.value_injective _ he)

theorem BinaryCode.bounds {n : ℕ} (c : BinaryCode n) : 0 < c.value ∧ c.value < 2 ^ n := by
  rcases c with i | ij
  · exact ⟨Nat.two_pow_pos _, two_pow_mono i.isLt⟩
  · obtain ⟨hLower, hUpper⟩ := ij.between
    exact ⟨(Nat.two_pow_pos _).trans hLower,
      hUpper.trans_le (two_pow_mono.monotone (Nat.succ_le_of_lt ij.upper.isLt))⟩

def modA (n : ℕ) : ℤ := 2 ^ (n + 4)

def modB (n : ℕ) : ℤ := 4 * modA n + 1

inductive Vertex (n : ℕ)
  | hub | u | v | ordinary (i : Fin n)
  deriving DecidableEq

def Vertex.label (n : ℕ) : Vertex n → ℤ
  | .hub => 0
  | .u => -modA n
  | .v => modB n
  | .ordinary i => modA n + 2 ^ (i.val + 1)

def aVertex {n : ℕ} : Fin (n + 1) → Vertex n :=
  Fin.cases .v .ordinary

def bVertex {n : ℕ} : Fin (n + 1) → Vertex n :=
  Fin.cases .u .ordinary

theorem modA_gt_one (n : ℕ) : 1 < modA n := by
  unfold modA
  simpa only [pow_zero] using (pow_lt_pow_right₀ (a := (2 : ℤ)) (by decide) (show 0 < n + 4 by omega))

theorem modB_pos (n : ℕ) : 0 < modB n := by
  have h := modA_gt_one n
  unfold modB
  omega

private theorem pow_bound_a (n i : ℕ) (hi : i < n + 4) : (2 : ℤ) ^ i < modA n :=
  pow_lt_pow_right₀ (by decide) hi

private theorem a_label_residue {n : ℕ} (i : Fin (n + 1)) :
    Vertex.label n (aVertex i) % modA n = 2 ^ i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change (4 * modA n + 1) % modA n = 2 ^ (0 : ℕ)
    rw [add_comm, Int.add_mul_emod_self_right, pow_zero]
    exact Int.emod_eq_of_lt (by decide) (modA_gt_one n)
  · change (modA n + 2 ^ (j.val + 1)) % modA n = 2 ^ (j.val + 1)
    rw [Int.add_emod_left]
    exact Int.emod_eq_of_lt (pow_nonneg (by decide) _) (pow_bound_a n _ (by have := j.isLt; omega))

private theorem natCode_cast {n : ℕ} (c : BinaryCode n) :
    c.evaluate (fun i => (2 : ℤ) ^ i.val) = (c.value : ℤ) := by
  cases c <;> simp [BinaryCode.evaluate, BinaryCode.value, PairIndex.value]

private theorem evaluate_emod_eq {n : ℕ} {f g : Fin n → ℤ} {m : ℤ}
    (h : ∀ i, f i % m = g i % m) (c : BinaryCode n) :
    c.evaluate f % m = c.evaluate g % m := by
  cases c with
  | single i => exact h i
  | pair ij =>
    change (f ij.lower + f ij.upper) % m = (g ij.lower + g ij.upper) % m
    rw [Int.add_emod (f ij.lower), h, h, ← Int.add_emod]

theorem modA_residue {n : ℕ} (c : BinaryCode (n + 1)) :
    c.evaluate (Vertex.label n ∘ aVertex) % modA n = (c.value : ℤ) := by
  have hBound : (c.value : ℤ) < modA n := by
    have hNat : c.value < 2 ^ (n + 4) :=
      c.bounds.2.trans (two_pow_mono (by omega : n + 1 < n + 4))
    unfold modA
    exact_mod_cast hNat
  have hResid (i : Fin (n + 1)) :
      (Vertex.label n ∘ aVertex) i % modA n = (2 ^ i.val : ℤ) % modA n := by
    change Vertex.label n (aVertex i) % modA n = (2 ^ i.val : ℤ) % modA n
    rw [a_label_residue, Int.emod_eq_of_lt (pow_nonneg (by decide) _)]
    exact pow_bound_a n _ (by have := i.isLt; omega)
  rw [evaluate_emod_eq hResid, natCode_cast]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) hBound

theorem modA_distinct_residues (n : ℕ) :
    Function.Injective (fun c : BinaryCode (n + 1) =>
      c.evaluate (Vertex.label n ∘ aVertex) % modA n) := by
  intro a b he
  change a.evaluate (Vertex.label n ∘ aVertex) % modA n =
    b.evaluate (Vertex.label n ∘ aVertex) % modA n at he
  rw [modA_residue, modA_residue] at he
  exact BinaryCode.value_injective _ (Int.ofNat_inj.mp he)

theorem modA_residue_nonzero {n : ℕ} (c : BinaryCode (n + 1)) :
    c.evaluate (Vertex.label n ∘ aVertex) % modA n ≠ 0 := by
  rw [modA_residue]
  exact (Int.natCast_pos.mpr c.bounds.1).ne'

@[simp] theorem u_modA (n : ℕ) : Vertex.label n .u % modA n = 0 := Int.neg_emod_self _

@[simp] theorem v_modB (n : ℕ) : Vertex.label n .v % modB n = 0 := Int.emod_self

def PairIndex.succ {n : ℕ} (ij : PairIndex n) : PairIndex (n + 1) :=
  ⟨ij.lower.succ, ij.upper.succ, Fin.succ_lt_succ_iff.mpr ij.increasing⟩

theorem PairIndex.succ_injective (n : ℕ) : Function.Injective (PairIndex.succ (n := n)) := by
  intro a b he
  apply PairIndex.ext
  · exact Fin.succ_injective _ (congrArg PairIndex.lower he)
  · exact Fin.succ_injective _ (congrArg PairIndex.upper he)

inductive BCode (n : ℕ)
  | u
  | ordinary (i : Fin n)
  | uOrdinary (i : Fin n)
  | twoOrdinary (ij : PairIndex n)

def BCode.binary {n : ℕ} : BCode n → BinaryCode (n + 1)
  | .u => .single 0
  | .ordinary i => .single i.succ
  | .uOrdinary i => .pair ⟨0, i.succ, Nat.zero_lt_succ _⟩
  | .twoOrdinary ij => .pair ij.succ

private theorem fin_succ_witness {n : ℕ} (i : Fin (n + 1)) (hi : i ≠ 0) :
    ∃ j : Fin n, j.succ = i := by
  revert hi
  refine Fin.cases ?_ (fun j _ => ⟨j, rfl⟩) i
  intro hn
  exact (hn rfl).elim

theorem BCode.binary_surjective (n : ℕ) : Function.Surjective (BCode.binary (n := n)) := by
  intro c
  rcases c with i | ij
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨.u, rfl⟩
    · exact ⟨.ordinary j, rfl⟩
  · have hUpper : ij.upper ≠ 0 := by
      intro he
      have hl : ij.lower.val < ij.upper.val := ij.increasing
      rw [he, Fin.val_zero] at hl
      omega
    obtain ⟨j, hj⟩ := fin_succ_witness ij.upper hUpper
    by_cases hLower : ij.lower = 0
    · exact ⟨.uOrdinary j, congrArg BinaryCode.pair (PairIndex.ext hLower.symm hj)⟩
    · obtain ⟨i, hi⟩ := fin_succ_witness ij.lower hLower
      have hLt : i < j := Fin.succ_lt_succ_iff.mp (by simpa only [hi, hj] using ij.increasing)
      exact ⟨.twoOrdinary ⟨i, j, hLt⟩, congrArg BinaryCode.pair (PairIndex.ext hi hj)⟩

def BCode.representative {n : ℕ} : BCode n → ℤ
  | .u => 3 * modA n + 1
  | .ordinary i => modA n + 2 ^ (i.val + 1)
  | .uOrdinary i => 2 ^ (i.val + 1)
  | .twoOrdinary ij => 2 * modA n + (ij.succ.value : ℤ)

private def BCode.band {n : ℕ} : BCode n → ℤ
  | .u => 3
  | .ordinary _ => 1
  | .uOrdinary _ => 0
  | .twoOrdinary _ => 2

private theorem BCode.band_bounds {n : ℕ} (c : BCode n) :
    c.band * modA n < c.representative ∧ c.representative < (c.band + 1) * modA n := by
  have hA := modA_gt_one n
  cases c with
  | u =>
    simp only [BCode.band, BCode.representative]
    constructor <;> omega
  | ordinary i =>
    have hLt := pow_bound_a n (i.val + 1) (by have := i.isLt; omega)
    have hPos : 0 < (2 : ℤ) ^ (i.val + 1) := pow_pos (by decide) _
    simp only [BCode.band, BCode.representative]
    constructor <;> omega
  | uOrdinary i =>
    have hLt := pow_bound_a n (i.val + 1) (by have := i.isLt; omega)
    have hPos : 0 < (2 : ℤ) ^ (i.val + 1) := pow_pos (by decide) _
    simp only [BCode.band, BCode.representative]
    constructor <;> omega
  | twoOrdinary ij =>
    have hData := (BinaryCode.pair ij.succ).bounds
    have hPos : (0 : ℤ) < ij.succ.value := by exact_mod_cast hData.1
    have hBound : (ij.succ.value : ℤ) < (2 : ℤ) ^ (n + 1) := by exact_mod_cast hData.2
    have hLt := hBound.trans (pow_bound_a n (n + 1) (by omega))
    simp only [BCode.band, BCode.representative]
    constructor <;> omega

theorem BCode.bounds {n : ℕ} (c : BCode n) :
    0 < c.representative ∧ c.representative < modB n := by
  have hBand := c.band_bounds
  have hA := modA_gt_one n
  unfold modB
  cases c <;> simp only [BCode.band] at hBand <;> constructor <;> omega

theorem BCode.representative_injective (n : ℕ) : Function.Injective (BCode.representative (n := n)) := by
  intro a b he
  have ha := a.band_bounds
  have hb := b.band_bounds
  have hA := modA_gt_one n
  cases a <;> cases b <;> simp only [BCode.band] at ha hb <;> try omega
  · rfl
  · rename_i i j
    apply congrArg BCode.ordinary
    apply Fin.ext
    have hEq : (2 : ℤ) ^ (i.val + 1) = (2 : ℤ) ^ (j.val + 1) := by
      simp only [BCode.representative] at he
      exact add_left_cancel he
    exact Nat.add_right_cancel ((pow_right_strictMono₀ (a := (2 : ℤ)) (by decide)).injective hEq)
  · apply congrArg BCode.uOrdinary
    apply Fin.ext
    exact Nat.add_right_cancel ((pow_right_strictMono₀ (a := (2 : ℤ)) (by decide)).injective he)
  · apply congrArg BCode.twoOrdinary
    apply PairIndex.succ_injective
    apply PairIndex.value_injective
    simp only [BCode.representative] at he
    exact Int.ofNat_inj.mp (add_left_cancel he)

theorem BCode.residue {n : ℕ} (c : BCode n) :
    c.binary.evaluate (Vertex.label n ∘ bVertex) % modB n = c.representative := by
  suffices he : c.binary.evaluate (Vertex.label n ∘ bVertex) % modB n = c.representative % modB n by
    rw [he, Int.emod_eq_of_lt c.bounds.1.le c.bounds.2]
  cases c with
  | u =>
    change (-modA n) % modB n = (3 * modA n + 1) % modB n
    rw [show -modA n = (3 * modA n + 1) + (-1) * modB n by simp only [modB]; ring,
      Int.add_mul_emod_self_right]
  | ordinary i => rfl
  | uOrdinary i =>
    change (-modA n + (modA n + 2 ^ (i.val + 1))) % modB n = (2 ^ (i.val + 1) : ℤ) % modB n
    rw [← add_assoc, neg_add_cancel, zero_add]
  | twoOrdinary ij =>
    change ((modA n + 2 ^ (ij.lower.val + 1)) + (modA n + 2 ^ (ij.upper.val + 1))) % modB n =
      (2 * modA n + (ij.succ.value : ℤ)) % modB n
    simp only [PairIndex.succ, PairIndex.value, Fin.val_succ, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat]
    congr 1
    ring

theorem modB_distinct_residues (n : ℕ) :
    Function.Injective (fun c : BinaryCode (n + 1) =>
      c.evaluate (Vertex.label n ∘ bVertex) % modB n) := by
  intro a b he
  obtain ⟨a', rfl⟩ := BCode.binary_surjective n a
  obtain ⟨b', rfl⟩ := BCode.binary_surjective n b
  change a'.binary.evaluate (Vertex.label n ∘ bVertex) % modB n =
    b'.binary.evaluate (Vertex.label n ∘ bVertex) % modB n at he
  rw [BCode.residue, BCode.residue] at he
  exact congrArg BCode.binary (BCode.representative_injective _ he)

theorem modB_residue_nonzero {n : ℕ} (c : BinaryCode (n + 1)) :
    c.evaluate (Vertex.label n ∘ bVertex) % modB n ≠ 0 := by
  obtain ⟨tag, rfl⟩ := BCode.binary_surjective n c
  rw [BCode.residue]
  exact tag.bounds.1.ne'

/-- Equality of undirected endpoint pairs. -/
def SameEndpoints {α : Type*} (a b : α × α) : Prop :=
  (a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1)

namespace SameEndpoints

theorem symm {α : Type*} {a b : α × α} (h : SameEndpoints a b) :
    SameEndpoints b a := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁.symm, h₂.symm⟩
  · exact Or.inr ⟨h₂.symm, h₁.symm⟩

theorem trans {α : Type*} {a b c : α × α} (h₁ : SameEndpoints a b) (h₂ : SameEndpoints b c) :
    SameEndpoints a c := by
  rcases h₁ with ⟨haa, hab⟩ | ⟨haa, hab⟩ <;> rcases h₂ with ⟨hba, hbb⟩ | ⟨hba, hbb⟩
  · exact Or.inl ⟨haa.trans hba, hab.trans hbb⟩
  · exact Or.inr ⟨haa.trans hba, hab.trans hbb⟩
  · exact Or.inr ⟨haa.trans hbb, hab.trans hba⟩
  · exact Or.inl ⟨haa.trans hbb, hab.trans hba⟩

theorem sum_eq {α : Type*} {a b : α × α} (f : α → ℤ) (h : SameEndpoints a b) :
    f a.1 + f a.2 = f b.1 + f b.2 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, add_comm]

end SameEndpoints

def BinaryCode.endpoints {α : Type*} {m : ℕ} (zero : α) (index : Fin m → α) :
    BinaryCode m → α × α
  | .single i => (zero, index i)
  | .pair ij => (index ij.lower, index ij.upper)

private theorem edge_has_code {α : Type*} {m : ℕ} {hub zero x y : α} {index : Fin m → α}
    (hExhaust : ∀ w, w = hub ∨ w = zero ∨ ∃ i, index i = w)
    (hx : x ≠ hub) (hy : y ≠ hub) (hne : x ≠ y) :
    ∃ c : BinaryCode m, SameEndpoints (x, y) (c.endpoints zero index) := by
  rcases (hExhaust x).resolve_left hx with hX | ⟨i, hi⟩
  · rcases (hExhaust y).resolve_left hy with hY | ⟨j, hj⟩
    · exact (hne (hX.trans hY.symm)).elim
    · exact ⟨.single j, Or.inl ⟨hX, hj.symm⟩⟩
  · rcases (hExhaust y).resolve_left hy with hY | ⟨j, hj⟩
    · exact ⟨.single i, Or.inr ⟨hi.symm, hY⟩⟩
    · have hij : i ≠ j := fun he => hne (hi.symm.trans ((congrArg index he).trans hj))
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨.pair ⟨i, j, hlt⟩, Or.inl ⟨hi.symm, hj.symm⟩⟩
      · exact ⟨.pair ⟨j, i, hgt⟩, Or.inr ⟨hi.symm, hj.symm⟩⟩

private theorem BinaryCode.endpoints_residue {α : Type*} {m : ℕ} (f : α → ℤ) (zero : α)
    (index : Fin m → α) (modulus : ℤ) (hz : f zero % modulus = 0) (c : BinaryCode m) :
    (f (c.endpoints zero index).1 + f (c.endpoints zero index).2) % modulus =
      c.evaluate (f ∘ index) % modulus := by
  cases c with
  | single i =>
    change (f zero + f (index i)) % modulus = f (index i) % modulus
    rw [Int.add_emod, hz, zero_add, Int.emod_emod]
  | pair ij => rfl

private theorem aVertex_exhaust {n : ℕ} (w : Vertex n) :
    w = .hub ∨ w = .u ∨ ∃ i, aVertex i = w := by
  cases w with
  | hub => exact Or.inl rfl
  | u => exact Or.inr (Or.inl rfl)
  | v => exact Or.inr (Or.inr ⟨0, rfl⟩)
  | ordinary i => exact Or.inr (Or.inr ⟨i.succ, rfl⟩)

private theorem bVertex_exhaust {n : ℕ} (w : Vertex n) :
    w = .hub ∨ w = .v ∨ ∃ i, bVertex i = w := by
  cases w with
  | hub => exact Or.inl rfl
  | u => exact Or.inr (Or.inr ⟨0, rfl⟩)
  | v => exact Or.inr (Or.inl rfl)
  | ordinary i => exact Or.inr (Or.inr ⟨i.succ, rfl⟩)

private theorem off_edge_residue_ne_zero {α : Type*} {m : ℕ} {hub zero x y : α}
    {index : Fin m → α} {f : α → ℤ} {modulus : ℤ}
    (hExhaust : ∀ w, w = hub ∨ w = zero ∨ ∃ i, index i = w) (hz : f zero % modulus = 0)
    (hCode : ∀ c : BinaryCode m, c.evaluate (f ∘ index) % modulus ≠ 0)
    (hx : x ≠ hub) (hy : y ≠ hub) (hne : x ≠ y) :
    (f x + f y) % modulus ≠ 0 := by
  obtain ⟨c, hc⟩ := edge_has_code hExhaust hx hy hne
  have hSum := hc.sum_eq f
  change f x + f y = f (c.endpoints zero index).1 + f (c.endpoints zero index).2 at hSum
  rw [hSum, c.endpoints_residue f zero index modulus hz]
  exact hCode c

theorem off_hub_modA_nonzero {n : ℕ} {x y : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y) :
    (Vertex.label n x + Vertex.label n y) % modA n ≠ 0 :=
  off_edge_residue_ne_zero aVertex_exhaust (u_modA n) modA_residue_nonzero hx hy hne

theorem off_hub_modB_nonzero {n : ℕ} {x y : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y) :
    (Vertex.label n x + Vertex.label n y) % modB n ≠ 0 :=
  off_edge_residue_ne_zero bVertex_exhaust (v_modB n) modB_residue_nonzero hx hy hne

private theorem edge_residue_matches {α : Type*} {m : ℕ} {zero x y : α}
    {index : Fin m → α} {f : α → ℤ} {modulus : ℤ} {c : BinaryCode m}
    (hz : f zero % modulus = 0) (hc : SameEndpoints (x, y) (c.endpoints zero index)) :
    (f x + f y) % modulus = c.evaluate (f ∘ index) % modulus := by
  exact (congrArg (· % modulus) (hc.sum_eq f)).trans (c.endpoints_residue f zero index modulus hz)

/-- The edge columns away from the main hub are distinct even modulo B. -/
theorem off_hub_modB_distinguishes_edges {n : ℕ} {x y x' y' : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y)
    (hx' : x' ≠ .hub) (hy' : y' ≠ .hub) (hne' : x' ≠ y')
    (hResid : (Vertex.label n x + Vertex.label n y) % modB n =
      (Vertex.label n x' + Vertex.label n y') % modB n) :
    SameEndpoints (x, y) (x', y') := by
  obtain ⟨c, hc⟩ := edge_has_code bVertex_exhaust hx hy hne
  obtain ⟨c', hc'⟩ := edge_has_code bVertex_exhaust hx' hy' hne'
  have h₁ := edge_residue_matches (v_modB n) hc
  have h₂ := edge_residue_matches (v_modB n) hc'
  have he := modB_distinct_residues n (h₁.symm.trans (hResid.trans h₂))
  subst c'
  exact hc.trans hc'.symm

private theorem off_edge_row_match {α : Type*} {m : ℕ} {hub zero x y row : α}
    {index : Fin m → α} {f : α → ℤ} {modulus : ℤ}
    (hExhaust : ∀ w, w = hub ∨ w = zero ∨ ∃ i, index i = w)
    (hh : f hub % modulus = 0) (hz : f zero % modulus = 0)
    (hCode : ∀ c : BinaryCode m, c.evaluate (f ∘ index) % modulus ≠ 0)
    (hCodeInj : Function.Injective (fun c : BinaryCode m => c.evaluate (f ∘ index) % modulus))
    (hx : x ≠ hub) (hy : y ≠ hub) (hne : x ≠ y)
    (hResid : (f x + f y) % modulus = f row % modulus) : SameEndpoints (x, y) (zero, row) := by
  obtain ⟨c, hc⟩ := edge_has_code hExhaust hx hy hne
  have hEval := (edge_residue_matches hz hc).symm.trans hResid
  rcases hExhaust row with hRow | hRow | ⟨i, hi⟩
  · exact (hCode c (hEval.trans (hRow.symm ▸ hh))).elim
  · exact (hCode c (hEval.trans (hRow.symm ▸ hz))).elim
  · have hSingle : (BinaryCode.single i).evaluate (f ∘ index) % modulus = f row % modulus :=
      congrArg (fun w => f w % modulus) hi
    have hEq : c = BinaryCode.single i := hCodeInj (hEval.trans hSingle.symm)
    simpa only [hEq, BinaryCode.endpoints, hi] using hc

theorem off_hub_modA_row_match {n : ℕ} {x y row : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y)
    (hResid : (Vertex.label n x + Vertex.label n y) % modA n = Vertex.label n row % modA n) :
    SameEndpoints (x, y) (.u, row) :=
  off_edge_row_match aVertex_exhaust (Int.zero_emod _) (u_modA n)
    modA_residue_nonzero (modA_distinct_residues n) hx hy hne hResid

theorem off_hub_modB_row_match {n : ℕ} {x y row : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y)
    (hResid : (Vertex.label n x + Vertex.label n y) % modB n = Vertex.label n row % modB n) :
    SameEndpoints (x, y) (.v, row) :=
  off_edge_row_match bVertex_exhaust (Int.zero_emod _) (v_modB n)
    modB_residue_nonzero (modB_distinct_residues n) hx hy hne hResid

/-- If an off-hub edge column shares its residue modulo A with a row, the
column lies exactly A below that row. -/
theorem off_hub_modA_row_offset {n : ℕ} {x y row : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y)
    (hResid : (Vertex.label n x + Vertex.label n y) % modA n = Vertex.label n row % modA n) :
    Vertex.label n x + Vertex.label n y = Vertex.label n row - modA n := by
  have he := (off_hub_modA_row_match hx hy hne hResid).sum_eq (Vertex.label n)
  simpa [Vertex.label, sub_eq_add_neg, add_comm] using he

/-- If an off-hub edge column shares its residue modulo B with a row, the
column lies exactly B above that row. -/
theorem off_hub_modB_row_offset {n : ℕ} {x y row : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y)
    (hResid : (Vertex.label n x + Vertex.label n y) % modB n = Vertex.label n row % modB n) :
    Vertex.label n x + Vertex.label n y = Vertex.label n row + modB n := by
  have he := (off_hub_modB_row_match hx hy hne hResid).sum_eq (Vertex.label n)
  simpa [Vertex.label, add_comm] using he

theorem off_hub_column_ne_row {n : ℕ} {x y row : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y) :
    Vertex.label n x + Vertex.label n y ≠ Vertex.label n row := by
  intro he
  have hOffset := off_hub_modB_row_offset hx hy hne (congrArg (· % modB n) he)
  have hB := modB_pos n
  omega

private theorem row_residues_excluding {α : Type*} {m : ℕ} {hub zero x y : α}
    {index : Fin m → α} {f : α → ℤ} {modulus : ℤ}
    (hExhaust : ∀ w, w = hub ∨ w = zero ∨ ∃ i, index i = w) (hh : f hub % modulus = 0)
    (hCode : ∀ c : BinaryCode m, c.evaluate (f ∘ index) % modulus ≠ 0)
    (hCodeInj : Function.Injective (fun c : BinaryCode m => c.evaluate (f ∘ index) % modulus))
    (hx : x ≠ zero) (hy : y ≠ zero) (he : f x % modulus = f y % modulus) : x = y := by
  rcases hExhaust x with rfl | hX | ⟨i, rfl⟩
  · rcases hExhaust y with rfl | hY | ⟨j, rfl⟩
    · rfl
    · exact (hy hY).elim
    · exact (hCode (.single j) (he.symm.trans hh)).elim
  · exact (hx hX).elim
  · rcases hExhaust y with rfl | hY | ⟨j, rfl⟩
    · exact (hCode (.single i) (he.trans hh)).elim
    · exact (hy hY).elim
    · have h : BinaryCode.single i = BinaryCode.single j := hCodeInj he
      exact congrArg index (BinaryCode.single.inj h)

theorem modA_rows_distinct_away_u {n : ℕ} {x y : Vertex n}
    (hx : x ≠ .u) (hy : y ≠ .u)
    (he : Vertex.label n x % modA n = Vertex.label n y % modA n) : x = y :=
  row_residues_excluding aVertex_exhaust (Int.zero_emod _)
    modA_residue_nonzero (modA_distinct_residues n) hx hy he

theorem modB_rows_distinct_away_v {n : ℕ} {x y : Vertex n}
    (hx : x ≠ .v) (hy : y ≠ .v)
    (he : Vertex.label n x % modB n = Vertex.label n y % modB n) : x = y :=
  row_residues_excluding bVertex_exhaust (Int.zero_emod _)
    modB_residue_nonzero (modB_distinct_residues n) hx hy he

theorem labels_injective (n : ℕ) : Function.Injective (Vertex.label n) := by
  intro x y he
  have hUV : Vertex.label n .u ≠ Vertex.label n .v := by
    have hA := modA_gt_one n
    have hB := modB_pos n
    change -modA n ≠ modB n
    omega
  by_cases hx : x = .u
  · subst x
    by_cases hy : y = .v
    · subst y
      exact (hUV he).elim
    · exact modB_rows_distinct_away_v (by intro h; cases h) hy (congrArg (· % modB n) he)
  · by_cases hy : y = .u
    · subst y
      by_cases hx' : x = .v
      · subst x
        exact (hUV he.symm).elim
      · exact modB_rows_distinct_away_v hx' (by intro h; cases h) (congrArg (· % modB n) he)
    · exact modA_rows_distinct_away_u hx hy (congrArg (· % modA n) he)

private theorem label_nonneg_away_u {n : ℕ} {x : Vertex n} (hx : x ≠ .u) :
    0 ≤ Vertex.label n x := by
  have hA := modA_gt_one n
  cases x with
  | hub => exact le_rfl
  | u => exact (hx rfl).elim
  | v => exact (modB_pos n).le
  | ordinary i =>
    have hPow : 0 ≤ (2 : ℤ) ^ (i.val + 1) := by positivity
    change 0 ≤ modA n + 2 ^ (i.val + 1)
    omega

private theorem label_le_twoA_away_v {n : ℕ} {x : Vertex n} (hx : x ≠ .v) :
    Vertex.label n x ≤ 2 * modA n := by
  have hA := modA_gt_one n
  cases x with
  | hub => change 0 ≤ 2 * modA n; omega
  | u => change -modA n ≤ 2 * modA n; omega
  | v => exact (hx rfl).elim
  | ordinary i =>
    have hPow := pow_bound_a n (i.val + 1) (by have := i.isLt; omega)
    change modA n + 2 ^ (i.val + 1) ≤ 2 * modA n
    omega

private theorem label_ge_A_away_hub_u {n : ℕ} {x : Vertex n} (hx : x ≠ .hub) (hu : x ≠ .u) :
    modA n ≤ Vertex.label n x := by
  have hA := modA_gt_one n
  cases x with
  | hub => exact (hx rfl).elim
  | u => exact (hu rfl).elim
  | v => change modA n ≤ 4 * modA n + 1; omega
  | ordinary i =>
    have hPow : 0 ≤ (2 : ℤ) ^ (i.val + 1) := by positivity
    change modA n ≤ modA n + 2 ^ (i.val + 1)
    omega

theorem endpoint_row_bounds {n : ℕ} {x : Vertex n} (hx : x ≠ .u) :
    0 ≤ Vertex.label n x ∧ Vertex.label n x ≤ 8 * modA n := by
  refine ⟨label_nonneg_away_u hx, ?_⟩
  have hA := modA_gt_one n
  by_cases he : x = .v
  · subst x
    change 4 * modA n + 1 ≤ 8 * modA n
    omega
  · have h := label_le_twoA_away_v he
    omega

theorem off_hub_column_bounds {n : ℕ} {x y : Vertex n}
    (hx : x ≠ .hub) (hy : y ≠ .hub) (hne : x ≠ y) :
    0 ≤ Vertex.label n x + Vertex.label n y ∧ Vertex.label n x + Vertex.label n y ≤ 8 * modA n := by
  constructor
  · by_cases hX : x = .u
    · subst x
      have h := label_ge_A_away_hub_u hy hne.symm
      change 0 ≤ -modA n + Vertex.label n y
      omega
    · by_cases hY : y = .u
      · subst y
        have h := label_ge_A_away_hub_u hx hne
        change 0 ≤ Vertex.label n x + -modA n
        omega
      · exact add_nonneg (label_nonneg_away_u hX) (label_nonneg_away_u hY)
  · have hA := modA_gt_one n
    by_cases hX : x = .v
    · subst x
      have h := label_le_twoA_away_v hne.symm
      change 4 * modA n + 1 + Vertex.label n y ≤ 8 * modA n
      omega
    · by_cases hY : y = .v
      · subst y
        have h := label_le_twoA_away_v hne
        change Vertex.label n x + (4 * modA n + 1) ≤ 8 * modA n
        omega
      · have hu := label_le_twoA_away_v hX
        have hv := label_le_twoA_away_v hY
        omega

end Lax902677Proofs.BoundedSkeletonResidues
