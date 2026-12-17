import Lax902677Proofs.Core.ClosingInterval
import Lax902677Proofs.Core.ProfileRankSeed
import Lax902677Proofs.Core.ReservoirFinish

/-! Compute the exact displacement of the remaining hub leaves and pass
the profile margin to the finite rotation theorem. -/

namespace Lax902677Proofs.Compact.MultiHubLabels

open Filter
open scoped Topology BigOperators

variable {k : ℕ} {lim : Fin k → ℝ} (L : MultiHubLabels lim)

def negativeIndices : Finset (Fin k) :=
  (Finset.univ.erase L.root).erase L.positive

@[simp] theorem mem_negativeIndices (j : Fin k) :
    j ∈ L.negativeIndices ↔ j ≠ L.root ∧ j ≠ L.positive := by
  simp [negativeIndices,and_comm]

theorem negativeIndices_card : L.negativeIndices.card = k-2 := by
  have hRoot : L.root ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  have hPos : L.positive ∈ (Finset.univ : Finset (Fin k)).erase L.root :=
    Finset.mem_erase.mpr ⟨L.different,Finset.mem_univ _⟩
  rw [negativeIndices,Finset.card_erase_of_mem hPos,Finset.card_erase_of_mem hRoot,Finset.card_univ,Fintype.card_fin]
  omega

theorem interval (s d : ℤ) (hd : 0 ≤ d) : Nonempty (IntervalPath (L.A:ℤ) (L.B:ℤ) s d) := by
  rcases L.negativeStep with ⟨_,hA,hB⟩|⟨u,_,hU,hV,hLabel⟩
  · simpa only [hA,hB,Nat.cast_zero,Nat.cast_one] using unit_interval_path (r := s) hd
  · have hNeg := (L.negativeRange u hU hV).2
    rw [hLabel] at hNeg
    have hA : 0 < (L.A:ℤ) := by omega
    have hB : 0 < (L.B:ℤ) := by exact_mod_cast L.stepB_pos
    have h : IsCoprime (L.A:ℤ) (L.B:ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa using L.step_coprime
    exact interval_path hA hB h hd

noncomputable def negativeQuotas (q : Fin k → ℕ) : NegativeQuotas :=
  L.negativeIndices.toList.map (fun j => ((L.label j).natAbs,q j))

theorem quotas_bounds (q : Fin k → ℕ) :
    (∀ p ∈ L.negativeQuotas q, 0 < p.1) ∧
    (∀ p ∈ L.negativeQuotas q, p.1 ≤ L.B) ∧
    (L.negativeQuotas q).length ≤ L.B := by
  have hPair (p : ℕ × ℕ) (hp : p ∈ L.negativeQuotas q) : 0 < p.1 ∧ p.1 ≤ L.B := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have hb := (L.mem_negativeIndices j).mp (Finset.mem_toList.mp hj)
    have hn := L.negativeRange j hb.1 hb.2
    omega
  exact ⟨fun p h => (hPair p h).1,fun p h => (hPair p h).2,
    by simpa [negativeQuotas,negativeIndices_card] using L.negativeCount⟩

theorem quota_displacement (q : Fin k → ℕ) :
    (quotaShifts L.B (q L.positive) (L.negativeQuotas q)).sum =
      ∑ j, L.label j * (q j : ℤ) := by
  let indices := L.negativeIndices.toList
  have hNeg (keys : List (Fin k)) (hKeys : ∀ j ∈ keys, L.label j < 0) :
      (negativeShifts (keys.map fun j => ((L.label j).natAbs,q j))).sum =
        (keys.map fun j => L.label j * (q j : ℤ)).sum := by
    induction keys with
    | nil => rfl
    | cons j rest ih =>
      have hj := hKeys j List.mem_cons_self
      have hEq : -((L.label j).natAbs : ℤ) = L.label j := by omega
      simp only [List.map_cons,negativeShifts,List.flatten_cons,List.sum_append,List.sum_replicate,
        nsmul_eq_mul,List.sum_cons,hEq]
      change (q j:ℤ)*L.label j+(negativeShifts (rest.map fun j => ((L.label j).natAbs,q j))).sum =
        L.label j*(q j:ℤ)+(rest.map fun j => L.label j*(q j:ℤ)).sum
      rw [ih (fun j h => hKeys j (List.mem_cons_of_mem _ h)),mul_comm (q j : ℤ)]
  have hShifts :
      (negativeShifts (L.negativeQuotas q)).sum = ∑ j ∈ L.negativeIndices, L.label j*(q j:ℤ) := by
    rw [negativeQuotas,hNeg]
    · exact Finset.sum_map_toList _ _
    · intro j hj
      obtain ⟨ha,hb⟩ := (L.mem_negativeIndices _).mp (Finset.mem_toList.mp hj)
      exact (L.negativeRange _ ha hb).2
  have hMem : L.positive ∈ (Finset.univ : Finset (Fin k)).erase L.root :=
    Finset.mem_erase.mpr ⟨L.different,Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ L.root), ← Finset.sum_erase_add _ _ hMem, L.zero,L.positiveShift]
  simp only [zero_mul,add_zero,quotaShifts,List.sum_append,List.sum_replicate,nsmul_eq_mul]
  rw [hShifts]
  change (q L.positive:ℤ)*(L.B:ℤ)+_ = _ + (L.B:ℤ)*(q L.positive:ℤ)
  rw [negativeIndices]
  ring

theorem quota_margin_finish (q : Fin k → ℕ) {width : ℤ}
    (hPositive : 0 < ∑ j, L.label j * (q j : ℤ))
    (hMargin : (L.B:ℤ)*width+((L.B:ℤ)-1)*
      ((∑ j, L.label j * (q j:ℤ))+(L.B:ℤ)^3) ≤ (L.B:ℤ)*(q L.root:ℤ)) :
    0 < (quotaShifts L.B (q L.positive) (L.negativeQuotas q)).sum ∧
    width+((L.B:ℤ)-1)*((q L.positive-reservedPos L.B (L.negativeQuotas q) : ℕ):ℤ) ≤ (q L.root:ℤ) := by
  rw [← L.quota_displacement q] at hPositive hMargin
  obtain ⟨hQ,hUpper,hCount⟩ := L.quotas_bounds q
  exact ⟨hPositive, reservoir_quota_holes_of_margin L.stepB_pos _ hQ hUpper hCount hPositive hMargin⟩

theorem eventually_profile_quota_margin {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (p : HubProfile n G) (L : MultiHubLabels p.limit)
    (hn : Tendsto n atTop atTop) (used : ℕ → Fin p.count → ℕ) {K C : ℕ}
    (hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card)
    (hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j)) :
    let q (i : ℕ) (j : Fin p.count) := leafNeighbourCount (G i) (p.hubs i j)-used i j
    ∀ᶠ i in atTop,
      0 < (quotaShifts L.B (q i L.positive) (L.negativeQuotas (q i))).sum ∧
      ((C*(p.offHubVertices i).card+1 : ℕ):ℤ)+((L.B:ℤ)-1)*
        ((q i L.positive-reservedPos L.B (L.negativeQuotas (q i)) : ℕ):ℤ) ≤ (q i L.root:ℤ) := by
  intro q
  filter_upwards [p.eventual_remaining_rotation_budget hn used L.label L.root L.B L.stepB_pos
    (C := C) hUsed hAvailable L.displacement L.margin] with i hi
  exact L.quota_margin_finish (q i) hi.1 hi.2

end Lax902677Proofs.Compact.MultiHubLabels
