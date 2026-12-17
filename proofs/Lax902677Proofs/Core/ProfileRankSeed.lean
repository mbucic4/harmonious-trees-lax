import Lax902677Proofs.BoundedSkeletonApply
import Lax902677Proofs.Core.OrdinaryProfile
import Lax902677Proofs.Core.PaletteRouting
import Lax902677Proofs.RankedGraphSchedule

/-! ## Ordinary Quotas -/

section

/-! Using only a linear number of hub leaves below the ordinary layer
construction preserves the positive quota and rotation margins. -/

namespace Lax902677Proofs.Compact.HubProfile

open Filter Finset
open scoped BigOperators Topology

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

theorem offHub_normalized_zero (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => ((p.offHubVertices i).card:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
  let j : Fin p.count := ⟨0,p.count_pos⟩
  have hOff := p.off_hub_little_o j
  have hProduct := hOff.mul (p.quota_limit j)
  rw [zero_mul] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [p.eventually_quota_ge_const hn 1] with i h
  have hq : (leafNeighbourCount (G i) (p.hubs i j) : ℝ) ≠ 0 := by
    exact_mod_cast (show leafNeighbourCount (G i) (p.hubs i j) ≠ 0 by have := h j; omega)
  simp only [← p.offHubVertices_card i]
  rw [div_mul_div_cancel₀ hq]

theorem used_quota_normalized_zero (hn : Tendsto n atTop atTop) (used : ℕ → ℕ) {K : ℕ}
    (hUsed : ∀ᶠ i in atTop, used i ≤ K*(p.offHubVertices i).card) :
    Tendsto (fun i => (used i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
  have hUpper := (p.offHub_normalized_zero hn).const_mul (K:ℝ)
  rw [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ => by positivity)) ?_
  filter_upwards [hUsed] with i hi
  have h : (used i:ℝ) ≤ (K:ℝ)*((p.offHubVertices i).card:ℝ) := by exact_mod_cast hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem remaining_quota_limits (hn : Tendsto n atTop atTop) (used : ℕ → Fin p.count → ℕ)
    {K : ℕ} (hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card)
    (hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j)) :
    ∀ j, Tendsto (fun i => ((leafNeighbourCount (G i) (p.hubs i j)-used i j : ℕ):ℝ)/(n i:ℝ))
      atTop (𝓝 (p.limit j)) := by
  intro j
  have hSmall := p.used_quota_normalized_zero hn (fun i => used i j) (hUsed.mono (fun i hi => hi j))
  have hDiff := (p.quota_limit j).sub hSmall
  rw [sub_zero] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [hAvailable] with i hi
  rw [Nat.cast_sub (hi j),sub_div]

theorem remaining_displacement_limit (hn : Tendsto n atTop atTop)
    (used : ℕ → Fin p.count → ℕ) (shift : Fin p.count → ℤ)
    {K : ℕ}
    (hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card)
    (hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j)) :
    let balance (i : ℕ) := ∑ j, shift j * ((leafNeighbourCount (G i) (p.hubs i j)-used i j : ℕ):ℤ)
    Tendsto (fun i => (balance i:ℝ)/(n i:ℝ)) atTop
      (𝓝 (∑ j, (shift j:ℝ)*p.limit j)) := by
  intro balance
  refine (tendsto_finsetSum (Finset.univ : Finset (Fin p.count)) (fun j _ =>
    (p.remaining_quota_limits hn used hUsed hAvailable j).const_mul (shift j:ℝ))).congr ?_
  intro i
  unfold balance
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => (mul_div_assoc _ _ _).symm)

theorem eventual_remaining_rotation_budget (hn : Tendsto n atTop atTop)
    (used : ℕ → Fin p.count → ℕ) (shift : Fin p.count → ℤ)
    (rootIndex : Fin p.count) (B : ℕ) (hB : 0 < B) {K C : ℕ}
    (hUsed : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card)
    (hAvailable : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j))
    (hPos : 0 < ∑ j, (shift j:ℝ)*p.limit j)
    (hLimitMargin : 0 < (B:ℝ)*p.limit rootIndex -
      ((B:ℝ)-1)*(∑ j, (shift j:ℝ)*p.limit j)) :
    let balance (i : ℕ) := ∑ j, shift j * ((leafNeighbourCount (G i) (p.hubs i j)-used i j : ℕ):ℤ)
    let q (i : ℕ) := leafNeighbourCount (G i) (p.hubs i rootIndex)-used i rootIndex
    ∀ᶠ i in atTop,
      0 < balance i ∧
      (B:ℤ)*((C*(p.offHubVertices i).card+1 : ℕ):ℤ) +
        ((B:ℤ)-1)*(balance i+(B:ℤ)^3) ≤ (B:ℤ)*(q i:ℤ) := by
  intro balance q
  let W := ∑ j, (shift j:ℝ)*p.limit j
  let U := (B:ℝ)*p.limit rootIndex-((B:ℝ)-1)*W
  let margin (i : ℕ) : ℝ := (B:ℝ)*(q i:ℝ)-((B:ℝ)-1)*(balance i:ℝ)
  have hU : 0 < U := hLimitMargin
  have hB0 : 0 < (B:ℝ) := by exact_mod_cast hB
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hnR : Tendsto (fun i => (n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hBlim : Tendsto (fun i => (balance i:ℝ)/(n i:ℝ)) atTop (𝓝 W) :=
    p.remaining_displacement_limit hn used shift hUsed hAvailable
  have hMargin : Tendsto (fun i => margin i/(n i:ℝ)) atTop (𝓝 U) := by
    apply (((p.remaining_quota_limits hn used hUsed hAvailable rootIndex).const_mul (B:ℝ)).sub
      (hBlim.const_mul ((B:ℝ)-1))).congr
    intro i
    simp only [margin,sub_div,mul_div_assoc,q]
  have hCut := (p.offHub_normalized_zero hn).const_mul ((B:ℝ)*C)
  rw [mul_zero] at hCut
  let constant := (B:ℝ)+((B:ℝ)-1)*(B:ℝ)^3
  have hConstant : 0 ≤ constant := by dsimp [constant]; positivity
  filter_upwards [hBlim.eventually (Ioi_mem_nhds hPos),
    hMargin.eventually (Ioi_mem_nhds (show U/2 < U by linarith)),
    hCut.eventually (Iio_mem_nhds (show 0 < U/4 by positivity)),
    hnR.eventually_ge_atTop (1+4*constant/U)] with i hP hM hE hN
  have hnPos : 0 < (n i:ℝ) := by
    have hFrac : 0 ≤ 4*constant/U := by positivity
    linarith
  have hBal : (0:ℝ) < (balance i:ℝ) := by
    have h : 0 < (balance i:ℝ)/(n i:ℝ) := hP
    exact (div_pos_iff_of_pos_right hnPos).mp h
  have hM' : (U/2)*(n i:ℝ) < margin i := (lt_div_iff₀ hnPos).mp hM
  have hE' : (B:ℝ)*C*((p.offHubVertices i).card:ℝ) < (U/4)*(n i:ℝ) := by
    change (B:ℝ)*C*(((p.offHubVertices i).card:ℝ)/(n i:ℝ)) < U/4 at hE
    rw [← mul_div_assoc] at hE
    exact (div_lt_iff₀ hnPos).mp hE
  have hN' : constant ≤ (U/4)*(n i:ℝ) := by
    have h := (div_le_iff₀ hU).mp (show 4*constant/U ≤ (n i:ℝ) by linarith)
    nlinarith
  refine ⟨by exact_mod_cast hBal,?_⟩
  have hMain : (B:ℝ)*((C:ℝ)*(p.offHubVertices i).card+1)+
      ((B:ℝ)-1)*((balance i:ℝ)+(B:ℝ)^3) ≤ (B:ℝ)*(q i:ℝ) := by
    dsimp [margin] at hM'
    dsimp [constant] at hN'
    nlinarith
  exact_mod_cast hMain

end Lax902677Proofs.Compact.HubProfile

end

/-! ## Profile Labels -/

section

/-! Choose one integer hub palette for a growing profile. The palette
depends only on the limits and works in both compact hub constructions. -/

namespace Lax902677Proofs.Compact

open BoundedSkeletonResidues
open scoped BigOperators

structure MultiHubLabels {k : ℕ} (lim : Fin k → ℝ) where
  root : Fin k
  positive : Fin k
  different : positive ≠ root
  label : Fin k → ℤ
  zero : label root = 0
  A : ℕ
  B : ℕ
  positiveShift : label positive = B
  stepB_pos : 0 < B
  stepA_lt : A < B
  step_coprime : Nat.Coprime A B
  negativeHub : Option (Fin k)
  negativeStep :
    (negativeHub = none ∧ A = 0 ∧ B = 1) ∨
    ∃ u, negativeHub = some u ∧ u ≠ root ∧ u ≠ positive ∧ label u = -(A:ℤ)
  negativeRange : ∀ j, j ≠ root → j ≠ positive → -(B:ℤ) < label j ∧ label j < 0
  negativeCount : k-2 ≤ B
  injective : Function.Injective label
  sumAvoids : ∀ {a b}, a ≠ root → b ≠ root → a ≠ b → ∀ c, label a+label b ≠ label c
  sumDistinct : ∀ {a b c d}, a ≠ root → b ≠ root → c ≠ root → d ≠ root → a ≠ b → c ≠ d →
    label a+label b = label c+label d → SameEndpoints (a,b) (c,d)
  displacement : 0 < ∑ j, (label j : ℝ)*lim j
  margin : 0 < (B:ℝ)*lim root-((B:ℝ)-1)*∑ j, (label j : ℝ)*lim j

private def splitVertex (s : ℕ) : Vertex s ≃ Fin 3 ⊕ Fin s where
  toFun
    | .hub => .inl 0
    | .u => .inl 1
    | .v => .inl 2
    | .ordinary i => .inr i
  invFun
    | .inl i => if i = 0 then .hub else if i = 1 then .u else .v
    | .inr i => .ordinary i
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · rfl

private theorem sum_vertex {s : ℕ} (f : Vertex s → ℝ) :
    (∑ c, f c) = f .hub + f .u + f .v + ∑ i : Fin s, f (.ordinary i) := by
  have h := (Equiv.sum_comp (splitVertex s).symm f).symm
  simpa [Fintype.sum_sum_type,Fin.sum_univ_three,splitVertex] using h

private theorem enough_negative_places (s : ℕ) : s+1 ≤ 2^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ]; omega

theorem exists_multi_hub_labels {k : ℕ} (lim : Fin k → ℝ) (hPos : ∀ j, 0 < lim j) (hk : 2 ≤ k) :
    Nonempty (MultiHubLabels lim) := by
  classical
  rcases (show k = 2 ∨ 3 ≤ k by omega) with hTwo|hThree
  · subst k
    let f : Fin 2 → ℤ := fun j => if j = 0 then 0 else 1
    refine ⟨⟨0,1,by decide,f,by simp [f],0,1,by simp [f],by decide,by decide,by decide,
      none,Or.inl ⟨rfl,rfl,rfl⟩,?_,by decide,?_,?_,?_,?_,?_⟩⟩
    · intro j h₀ h₁
      fin_cases j <;> contradiction
    · intro a b he
      fin_cases a <;> fin_cases b <;> first | rfl | (simp [f] at he)
    · intro a b ha hb hab c
      fin_cases a <;> fin_cases b <;> contradiction
    · intro a b c d ha hb hc hd hab hcd he
      fin_cases a <;> fin_cases b <;> contradiction
    · simpa [f,Fin.sum_univ_two] using hPos (1 : Fin 2)
    · simpa using hPos (0 : Fin 2)
  · let T : Finset (Fin k) := Finset.univ
    obtain ⟨g,hg,hMax⟩ := T.exists_max_image lim
      (Finset.card_pos.mp (by simpa [T] using (show 0 < k by omega)))
    have hErase : (T.erase g).card = k-1 := by simp [T]
    obtain ⟨u,hu,hMaxU⟩ := (T.erase g).exists_max_image lim
      (Finset.card_pos.mp (by rw [hErase]; omega))
    have hErase₂ : ((T.erase g).erase u).card = k-2 := by
      rw [Finset.card_erase_of_mem hu,hErase]
      omega
    obtain ⟨v,hv,_⟩ := ((T.erase g).erase u).exists_max_image lim
      (Finset.card_pos.mp (by rw [hErase₂]; omega))
    have hUG := (Finset.mem_erase.mp hu).1
    have hVU := (Finset.mem_erase.mp hv).1
    have hVG := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    obtain ⟨e,heG,heU,heV⟩ := exists_vertex_coding (n := k-3) g u v hUG.symm hVG.symm hVU.symm
      (by rw [Nat.card_fin]; omega)
    let weights (i : Fin (k-3)) := lim (e.symm (.ordinary i))
    obtain ⟨P⟩ := exists_hub_palette weights (hPos v)
      (hMaxU v (Finset.mem_erase.mp hv).2) (hMax u (Finset.mem_univ _)) (fun i => (hPos _).le)
    let f := P.label ∘ e
    let A := P.parameters.A.toNat
    let B := P.parameters.B.toNat
    have hA : (A:ℤ) = P.parameters.A := Int.toNat_of_nonneg P.parameters.A_pos.le
    have hB₀ := P.parameters.A_pos.trans P.parameters.B_gt
    have hB : (B:ℤ) = P.parameters.B := Int.toNat_of_nonneg hB₀.le
    have hBpos : 0 < B := by exact_mod_cast (hB.symm ▸ hB₀)
    have hh : A < B := by exact_mod_cast (show (A:ℤ) < (B:ℤ) by rw [hA,hB]; exact P.parameters.B_gt)
    have hCoprime : Nat.Coprime A B := by
      simpa [← hA,← hB] using Int.isCoprime_iff_nat_coprime.mp P.parameters.coprime
    have hF : Function.Injective f := P.label_injective.comp e.injective
    have hN₁ : k-2 ≤ B := by
      have hT : (1:ℤ) ≤ P.parameters.t := by have := P.parameters.t_pos; omega
      have hSmall := P.parameters.small
      have hStep := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ ((2^(k-3):ℕ):ℤ))
      rw [mul_one] at hStep
      have hZ := (hStep.trans_lt hSmall).trans P.parameters.B_gt
      rw [← hB] at hZ
      have hNat : 2^(k-3) ≤ B := by exact_mod_cast hZ.le
      have hTwo := enough_negative_places (k-3)
      omega
    have hSum : (∑ j, (f j:ℝ)*lim j) =
        (P.parameters.B:ℝ)*lim v-(P.parameters.A:ℝ)*lim u+
          ∑ i : Fin (k-3), (P.ordinaryLabel i:ℝ)*weights i := by
      rw [← Equiv.sum_comp e.symm]
      simp only [f,Function.comp_apply,e.apply_symm_apply]
      rw [sum_vertex,P.label_zero,P.label_u,P.label_v]
      have eg : e.symm .hub = g := e.symm_apply_eq.mpr heG.symm
      have eu : e.symm .u = u := e.symm_apply_eq.mpr heU.symm
      have ev : e.symm .v = v := e.symm_apply_eq.mpr heV.symm
      simp only [eg,eu,ev,Int.cast_zero,zero_mul,zero_add,Int.cast_neg,P.label_ordinary,weights]
      ring
    have hPosSum : 0 < ∑ j, (f j:ℝ)*lim j := hSum.symm ▸ P.displacement.1
    have hUpper : (∑ j, (f j:ℝ)*lim j) ≤ lim g :=
      hSum.symm ▸ (P.displacement.2.1.trans P.displacement.2.2)
    have hMargin : 0 < (B:ℝ)*lim g-((B:ℝ)-1)*∑ j, (f j:ℝ)*lim j := by
      have hFac : 0 ≤ (B:ℝ)-1 := by exact_mod_cast (show (0:ℤ) ≤ (B:ℤ)-1 by omega)
      linarith [mul_le_mul_of_nonneg_left hUpper hFac,hPos g]
    refine ⟨⟨g,v,hVG,f,by simp [f,heG],A,B,by simp [f,heV,hB],hBpos,hh,hCoprime,
      some u,Or.inr ⟨u,rfl,hUG,hVU.symm,by simp [f,heU,hA]⟩,?_,hN₁,hF,?_,?_,hPosSum,hMargin⟩⟩
    · intro j hjg hjv
      cases he : e j with
      | hub => exact (hjg (e.injective (he.trans heG.symm))).elim
      | u =>
        change -(B:ℤ) < P.label (e j) ∧ P.label (e j) < 0
        rw [he,P.label_u,hB]
        exact ⟨by linarith [P.parameters.B_gt], by linarith [P.parameters.A_pos]⟩
      | v => exact (hjv (e.injective (he.trans heV.symm))).elim
      | ordinary i =>
        change -(B:ℤ) < P.label (e j) ∧ P.label (e j) < 0
        rw [he,P.label_ordinary,hB]
        exact ⟨by linarith [(P.ordinary_range i).1,P.parameters.B_gt],(P.ordinary_range i).2⟩
    · intro a b ha hb hab c
      exact P.off_hub_sum_avoids_labels (fun h => ha (e.injective (h.trans heG.symm)))
        (fun h => hb (e.injective (h.trans heG.symm))) (e.injective.ne hab) _
    · intro a b c d ha hb hc hd hab hcd h
      rcases P.pair_sums_distinct (e.injective.ne hab) (e.injective.ne hcd) h with h|h
      · exact Or.inl ⟨e.injective h.1,e.injective h.2⟩
      · exact Or.inr ⟨e.injective h.1,e.injective h.2⟩

end Lax902677Proofs.Compact

end

/-! ## Profile Rank Seed -/

section

/-! Extend the fixed hub palette to an initial ranked forest table. -/

namespace Lax902677Proofs.Compact

open RankedAffine BoundedSkeletonResidues

variable {I V : Type*} [Fintype I] [DecidableEq V]

noncomputable def embeddedHubLabel (e : I ↪ V) (shift : I → ℤ) (v : V) : ℤ := by
  classical
  exact if h : ∃ i, e i = v then shift h.choose else 0

@[simp] theorem embeddedHubLabel_apply (e : I ↪ V) (shift : I → ℤ) (i : I) :
    embeddedHubLabel e shift (e i) = shift i := by
  unfold embeddedHubLabel
  split
  · rename_i h
    exact congrArg shift (e.injective h.choose_spec)
  · rename_i h
    exact (h ⟨i,rfl⟩).elim

theorem embeddedHubKeyValues_injective {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : I ↪ V) (shift : I → ℤ) (g : I) (hLabel : Function.Injective shift)
    (hAvoid : ∀ {a b}, a ≠ g → b ≠ g → a ≠ b → ∀ c, shift a+shift b ≠ shift c)
    (hPair : ∀ {a b c d}, a ≠ g → b ≠ g → c ≠ g → d ≠ g → a ≠ b → c ≠ d →
      shift a+shift b = shift c+shift d → SameEndpoints (a,b) (c,d)) :
    let hubs := Finset.univ.map e
    Set.InjOn (keyValue (G := G) (embeddedHubLabel e shift))
      (keys hubs (rankedEdges G (e g) hubs) : Set (V ⊕ G.edgeSet)) := by
  classical
  intro hubs x hx y hy h
  have hHub (v : V) (hv : v ∈ hubs) : ∃ i : I, e i = v := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hv
    exact ⟨i,hi⟩
  have hRanked (t : G.edgeSet) (ht : t ∈ rankedEdges G (e g) hubs) :
      ∃ a b : I, t.val = s(e a,e b) ∧ a ≠ g ∧ b ≠ g ∧ a ≠ b := by
    obtain ⟨h₁,h₂,ha,hb⟩ := mem_rankedEdges.mp ht
    obtain ⟨a,ea⟩ := hHub _ h₁
    obtain ⟨b,eb⟩ := hHub _ h₂
    have htEq : t.val = s(e a,e b) := by rw [ea,eb,pair_eq_out]
    refine ⟨a,b,htEq,fun h => ha (ea.symm.trans (congrArg e h)),
      fun h => hb (eb.symm.trans (congrArg e h)),?_⟩
    rintro rfl
    have hh : s(e a,e a) ∈ G.edgeSet := htEq ▸ t.property
    change G.Adj (e a) (e a) at hh
    exact hh.ne rfl
  rcases x with x|x <;> rcases y with y|y
  · obtain ⟨a,rfl⟩ := hHub x (mem_key_left.mp hx)
    obtain ⟨b,rfl⟩ := hHub y (mem_key_left.mp hy)
    change embeddedHubLabel e shift (e a) = embeddedHubLabel e shift (e b) at h
    simp only [embeddedHubLabel_apply] at h
    rw [hLabel h]
  · obtain ⟨a,rfl⟩ := hHub x (mem_key_left.mp hx)
    obtain ⟨b,c,he,hb,hc,hbc⟩ := hRanked y (mem_key_right.mp hy)
    change embeddedHubLabel e shift (e a) = edgeSum (embeddedHubLabel e shift) y.val at h
    rw [he,edgeSum_mk,embeddedHubLabel_apply,embeddedHubLabel_apply,embeddedHubLabel_apply] at h
    exact (hAvoid hb hc hbc a h.symm).elim
  · obtain ⟨a,b,he,ha,hb,hab⟩ := hRanked x (mem_key_right.mp hx)
    obtain ⟨c,rfl⟩ := hHub y (mem_key_left.mp hy)
    change edgeSum (embeddedHubLabel e shift) x.val = embeddedHubLabel e shift (e c) at h
    rw [he,edgeSum_mk,embeddedHubLabel_apply,embeddedHubLabel_apply,embeddedHubLabel_apply] at h
    exact (hAvoid ha hb hab c h).elim
  · obtain ⟨a,b,hxEq,ha,hb,hab⟩ := hRanked x (mem_key_right.mp hx)
    obtain ⟨c,d,hyEq,hc,hd,hcd⟩ := hRanked y (mem_key_right.mp hy)
    change edgeSum (embeddedHubLabel e shift) x.val = edgeSum (embeddedHubLabel e shift) y.val at h
    simp only [hxEq,hyEq,edgeSum_mk,embeddedHubLabel_apply] at h
    apply congrArg Sum.inr
    apply Subtype.ext
    rw [hxEq,hyEq]
    rcases hPair ha hb hc hd hab hcd h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Sym2.eq_swap

noncomputable def MultiHubLabels.rankedSeed {k : ℕ} {lim : Fin k → ℝ}
    (L : MultiHubLabels lim) {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : Fin k ↪ V) (child : G.edgeSet → V) :
    RankedPartial (e L.root) child (Finset.univ.map e) (Finset.univ.map e) ∅ :=
  RankedPartial.prescribe _ _ _ _ (embeddedHubLabel e L.label)
    ((embeddedHubLabel_apply e L.label L.root).trans L.zero)
    (embeddedHubKeyValues_injective e L.label L.root L.injective L.sumAvoids L.sumDistinct)

noncomputable def oneHubRankedSeed {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : Fin 1 ↪ V) (child : G.edgeSet → V) :
    RankedPartial (e 0) child (Finset.univ.map e) (Finset.univ.map e) ∅ :=
  RankedPartial.prescribe _ _ _ _ (embeddedHubLabel e (fun _ => 0))
    (embeddedHubLabel_apply e _ 0)
    (embeddedHubKeyValues_injective e (fun _ => 0) 0 (fun _ _ _ => Subsingleton.elim _ _)
      (fun {a _b} ha _ _ _ => (ha (Subsingleton.elim a 0)).elim)
      (fun {a _b _c _d} ha _ _ _ _ _ _ => (ha (Subsingleton.elim a 0)).elim))

end Lax902677Proofs.Compact

end
