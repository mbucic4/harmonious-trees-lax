import Lax902677Proofs.Core.DenseBranchScales
import Lax902677Proofs.Core.DenseLeafStages
import Lax902677Proofs.Core.DenseStarCost
import Lax902677Proofs.Core.MenuScales
import Lax902677Proofs.Core.StarCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.SymmDiff
import Mathlib.Tactic

/-! ## Dense Quota Partition -/

section

/-! Turn disjoint random classes into blocks of their exact requested sizes. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {G J : Type*} [DecidableEq G] [DecidableEq J]

theorem exists_disjoint_quota_blocks (S : Finset J) (base : Finset G) (quota : J → ℕ)
    (hQuota : ∑ j ∈ S, quota j ≤ base.card) :
    ∃ part : J → Finset G, (∀ j ∈ S, part j ⊆ base ∧ (part j).card=quota j) ∧
      Set.PairwiseDisjoint (S : Set J) part := by
  classical
  induction S using Finset.induction_on generalizing base with
  | empty => exact ⟨fun _ => ∅,by simp,by simp [Set.PairwiseDisjoint,Set.Pairwise]⟩
  | @insert j prev hj ih =>
    rw [sum_insert hj] at hQuota
    obtain ⟨B,hB,hCount⟩ := exists_subset_card_eq (show quota j ≤ base.card by omega)
    have hSize : ∑ l ∈ prev, quota l ≤ (base \ B).card := by
      rw [card_sdiff_of_subset hB,hCount]
      omega
    obtain ⟨old,hOld,hDisj⟩ := ih (base \ B) hSize
    let part := Function.update old j B
    have hAt : part j=B := Function.update_self j B old
    have hBefore (k : J) (hk : k ∈ prev) : part k=old k :=
      Function.update_of_ne (fun h : k=j => hj (h ▸ hk)) _ _
    have hAway (k : J) (hk : k ∈ prev) : Disjoint B (old k) :=
      disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp ((hOld k hk).1 hx')).2 hx)
    refine ⟨part,fun k hk => ?_,fun k hk l hl hne => ?_⟩
    · rcases mem_insert.mp hk with rfl | hk
      · rw [hAt]
        exact ⟨hB,hCount⟩
      · rw [hBefore k hk]
        exact ⟨(hOld k hk).1.trans sdiff_subset,(hOld k hk).2⟩
    · change Disjoint (part k) (part l)
      rcases mem_insert.mp hk with hk' | hk' <;> rcases mem_insert.mp hl with hl' | hl'
      · exact (hne (hk'.trans hl'.symm)).elim
      · rw [hk',hAt,hBefore l hl']
        exact hAway l hl'
      · rw [hl',hAt,hBefore k hk']
        exact (hAway k hk').symm
      · rw [hBefore k hk',hBefore l hl']
        exact hDisj hk' hl' hne

theorem adjust_disjoint_quota_blocks (S : Finset J) (base : Finset G) (old : J → Finset G)
    (hOld : ∀ j ∈ S, old j ⊆ base) (hDisj : Set.PairwiseDisjoint (S : Set J) old)
    (quota : J → ℕ) (hQuota : ∑ j ∈ S, quota j ≤ base.card) :
    ∃ part : J → Finset G, (∀ j ∈ S, part j ⊆ base ∧ (part j).card=quota j) ∧
      Set.PairwiseDisjoint (S : Set J) part ∧
      ∀ j ∈ S, (part j ∆ old j).card ≤ ((old j).card-quota j)+(quota j-(old j).card) := by
  classical
  have hKept (j : J) : ∃ B : Finset G, B ⊆ old j ∧ B.card=min (old j).card (quota j) :=
    exists_subset_card_eq (min_le_left _ _)
  choose core hCore hCoreCard using hKept
  let used := S.biUnion core
  let left := base \ used
  let deficit (j : J) := quota j-(core j).card
  have hCoreDisj : Set.PairwiseDisjoint (S : Set J) core := fun i hi j hj hne =>
    (hDisj hi hj hne).mono (hCore i) (hCore j)
  have hUsed : used ⊆ base := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact hOld j hj (hCore j hx)
  have hCountUsed : used.card = ∑ j ∈ S, (core j).card := card_biUnion hCoreDisj
  have hDef : (∑ j ∈ S, deficit j)+(∑ j ∈ S, (core j).card) = ∑ j ∈ S, quota j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel ((hCoreCard j).trans_le (min_le_right _ _))
  have hFit : ∑ j ∈ S, deficit j ≤ left.card := by
    rw [card_sdiff_of_subset hUsed,hCountUsed]
    omega
  obtain ⟨additions,hAdd,hSep⟩ := exists_disjoint_quota_blocks S left deficit hFit
  let part (j : J) := core j ∪ additions j
  have hFresh (i j : J) (hi : i ∈ S) (hj : j ∈ S) : Disjoint (core i) (additions j) :=
    disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp ((hAdd j hj).1 hx')).2 (mem_biUnion.mpr ⟨i,hi,hx⟩))
  refine ⟨part,fun j hj => ⟨?_ ,?_⟩,fun i hi j hj hne => ?_,fun j hj => ?_⟩
  · exact union_subset ((hCore j).trans (hOld j hj)) ((hAdd j hj).1.trans sdiff_subset)
  · change (core j ∪ additions j).card = _
    rw [card_union_of_disjoint (hFresh j j hj hj),(hAdd j hj).2]
    have hh := (hCoreCard j).trans_le (min_le_right _ _)
    dsimp only [deficit]
    omega
  · apply disjoint_left.mpr
    intro x hx hx'
    rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hx' with h2 | h2
    · exact disjoint_left.mp (hCoreDisj hi hj hne) h1 h2
    · exact disjoint_left.mp (hFresh i j hi hj) h1 h2
    · exact disjoint_left.mp ((hFresh j i hj hi).symm) h1 h2
    · exact disjoint_left.mp (hSep hi hj hne) h1 h2
  · have hChange : (part j ∆ old j) ⊆ (old j \ core j) ∪ additions j := by
      intro x hx
      rcases mem_symmDiff.mp hx with ⟨hx,hn⟩ | ⟨hx,hn⟩
      · rcases mem_union.mp hx with hc | ha
        · exact (hn (hCore j hc)).elim
        · exact mem_union_right _ ha
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,fun hc => hn (mem_union_left _ hc)⟩)
    refine (card_le_card hChange).trans ((card_union_le _ _).trans_eq ?_)
    rw [card_sdiff_of_subset (hCore j),(hAdd j hj).2]
    dsimp only [deficit]
    rw [hCoreCard]
    omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Fourier Partition -/

section

/-! Partition a Fourier-uniform set into blocks of prescribed sizes. -/

open Finset
open scoped BigOperators Classical ZMod symmDiff

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n]

def setFourier (S : Finset (ZMod n)) (k : ZMod n) : ℂ :=
  𝓕 (fun x => (indicator S x : ℂ)) k

theorem set_fourier_dist_le_symmDiff (A B : Finset (ZMod n)) (k : ZMod n) :
    ‖setFourier A k-setFourier B k‖ ≤ ((A ∆ B).card : ℝ) := by
  let char (x : ZMod n) : ℂ := ZMod.stdAddChar (-(x*k))
  have h : setFourier A k-setFourier B k =
      ∑ x, char x*((indicator A x : ℂ)-(indicator B x : ℂ)) := by
    rw [setFourier,setFourier,ZMod.dft_apply,ZMod.dft_apply,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    exact (mul_sub _ _ _).symm
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  have hTerm (x : ZMod n) : ‖char x*((indicator A x : ℂ)-(indicator B x : ℂ))‖ = indicator (A ∆ B) x := by
    rw [norm_mul,show ‖char x‖=1 by simp only [char,ZMod.stdAddChar_apply,Circle.norm_coe],one_mul]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> norm_num [indicator,mem_symmDiff,ha,hb]
  simp_rw [hTerm,indicator,← sum_filter]
  simp

variable {J : Type*} [Fintype J] [DecidableEq J]

private def quotaLaw (base : Finset (ZMod n)) (quota : J → ℕ) (hQuota : ∑ j, quota j ≤ base.card)
    (hBase : base.Nonempty) : FiniteLaw (Option J) := by
  let p (j : J) : ℝ := (quota j : ℝ)/base.card
  have hPos : 0 < (base.card : ℝ) := by exact_mod_cast card_pos.mpr hBase
  have hSum : ∑ j, p j ≤ 1 := by
    simp only [p,← sum_div]
    exact (div_le_one hPos).mpr (by exact_mod_cast hQuota)
  refine ⟨fun j => j.elim (1-∑ j, p j) p,?_,?_⟩
  · rintro (_ | j)
    · exact sub_nonneg.mpr hSum
    · exact div_nonneg (by positivity) hPos.le
  · rw [Fintype.sum_option]
    change (1-∑ j, p j)+(∑ j, p j)=1
    ring

private theorem cast_quota_error (a b : ℕ) :
    ((a-b+(b-a) : ℕ) : ℝ)=|(a : ℝ)-b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]

theorem exists_fourier_quota_blocks (base : Finset (ZMod n)) (hBase : base.Nonempty)
    (quota : J → ℕ) (hQuota : ∑ j, quota j ≤ base.card)
    {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hFailure : (Fintype.card J : ℝ)*(1+n)*(4*Real.exp (-(t*d)+(n : ℝ)*t^2)) < 1) :
    ∃ part : J → Finset (ZMod n), (∀ j, part j ⊆ base ∧ (part j).card=quota j) ∧
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      ∀ j k, ‖setFourier (part j) k‖ ≤ (quota j : ℝ)/base.card*‖setFourier base k‖+3*d := by
  let p (j : J) : ℝ := (quota j : ℝ)/base.card
  let μ := quotaLaw base quota hQuota hBase
  let laws (_ : ZMod n) := μ
  let law := FiniteLaw.product laws
  let block (j : J) (draw : ZMod n → Option J) := base.filter (fun x => draw x=some j)
  let tail := Real.exp (-(t*d)+(n : ℝ)*t^2)
  have hPos : 0 < (base.card : ℝ) := by exact_mod_cast card_pos.mpr hBase
  have hP (j : J) : 0 ≤ p j := div_nonneg (by positivity) hPos.le
  have hDensity (j : J) (x : ZMod n) : productSiteDensity laws (block j) x = p j*indicator base x := by
    unfold productSiteDensity
    by_cases hx : x ∈ base
    · have hEq : (fun draw => x ∈ block j draw) = (fun draw => draw x=some j) :=
        funext fun _ => propext (by simp [block,hx])
      rw [hEq,product_coordinate_atom]
      simp only [laws,μ,quotaLaw,Option.elim_some,indicator,hx,ite_true,mul_one,p]
    · have hEq : (fun draw => x ∈ block j draw) = (fun _ => False) :=
        funext fun _ => propext (by simp [block,hx])
      rw [hEq]
      simp [FiniteLaw.probability,indicator,hx]
  have hD₀ (j : J) : (∑ x, productSiteDensity laws (block j) x) = quota j := by
    simp_rw [hDensity,← mul_sum,indicator,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    dsimp only [p]
    field_simp
  have hDFT (j : J) (k : ZMod n) :
      𝓕 (fun x => (productSiteDensity laws (block j) x : ℂ)) k = (p j : ℂ)*setFourier base k := by
    rw [setFourier,ZMod.dft_apply,ZMod.dft_apply,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [hDensity,Complex.ofReal_mul]
    ring
  let sites (x : ZMod n) : Finset (ZMod n) := {x}
  have hLoc (j : J) (x : ZMod n) (a b : ZMod n → Option J) (h : ∀ s ∈ sites x, a s=b s) :
      x ∈ block j a ↔ x ∈ block j b := by
    simp only [block,mem_filter,h x (mem_singleton_self _)]
  have hUses (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ 1 := by
    have hSet : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x))={s} := by ext x; simp [sites,eq_comm]
    rw [hSet,card_singleton]
  let Bad := J × (Option (ZMod n))
  let event (u : Bad) (draw : ZMod n → Option J) : Prop := u.2.elim
    (d ≤ |((block u.1 draw).card : ℝ)-quota u.1|)
    (fun k => 2*d ≤ ‖setFourier (block u.1 draw) k-(p u.1 : ℂ)*setFourier base k‖)
  have ht₁ : t*(1 : ℕ) ≤ 1 := by simpa using ht'
  have hBound (u : Bad) : law.probability (event u) ≤ 4*tail := by
    rcases u with ⟨j,_|k⟩
    · have h := local_product_card_tail laws (block j) sites 1 (by decide) (hLoc j) hUses ht ht₁ d
      simp only [hD₀,Nat.cast_one,mul_one] at h
      exact h.trans (by dsimp only [tail]; linarith [Real.exp_nonneg (-(t*d)+(n : ℝ)*t^2)])
    · have h := local_product_fourier_tail laws (block j) sites 1 (by decide) (hLoc j) hUses k ht ht₁ d
      simpa only [hDFT,Nat.cast_one,mul_one,event,Option.elim_some,setFourier,tail] using h
  have hNo : law.probability (fun draw => ∃ u, event u draw) < 1 := by
    refine (law.probability_exists_le_sum event).trans_lt ((sum_le_sum (fun u _ => hBound u)).trans_lt ?_)
    simpa only [sum_const,nsmul_eq_mul,card_univ,Bad,Fintype.card_prod,Fintype.card_option,ZMod.card,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_comm (n : ℝ) 1,tail,mul_assoc] using hFailure
  have hEmpty : law.probability (fun _ => False) = 0 := by
    unfold FiniteLaw.probability
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (fun h => h)
  obtain ⟨draw,hDraw,_⟩ := law.exists_outside_two_events (fun draw => ∃ u, event u draw) (fun _ => False)
    (by rw [hEmpty,add_zero]; exact hNo)
  have hSize (j : J) : |((block j draw).card : ℝ)-quota j| < d :=
    not_le.mp (fun h => hDraw ⟨(j,none),h⟩)
  have hFreq (j : J) (k : ZMod n) :
      ‖setFourier (block j draw) k-(p j : ℂ)*setFourier base k‖ < 2*d :=
    not_le.mp (fun h => hDraw ⟨(j,some k),h⟩)
  have hDisj : Set.PairwiseDisjoint ((univ : Finset J) : Set J) (fun j => block j draw) := by
    intro i _ j _ hne
    exact disjoint_left.mpr (fun x hi hj => hne (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)))
  obtain ⟨part,hPart,hSep,hChange⟩ := adjust_disjoint_quota_blocks univ base (fun j => block j draw)
    (fun _ _ => filter_subset _ _) hDisj quota hQuota
  refine ⟨part,fun j => hPart j (mem_univ _),fun i j h => hSep (mem_univ i) (mem_univ j) h,fun j k => ?_⟩
  have hDiff := (set_fourier_dist_le_symmDiff (part j) (block j draw) k).trans
    (show (((part j ∆ block j draw).card : ℕ) : ℝ) ≤ (((block j draw).card-quota j+(quota j-(block j draw).card) : ℕ) : ℝ)
      by exact_mod_cast hChange j (mem_univ _))
  rw [cast_quota_error] at hDiff
  have hM : ‖(p j : ℂ)*setFourier base k‖ = p j*‖setFourier base k‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hP j)]
  calc
    _ = ‖(setFourier (part j) k-setFourier (block j draw) k)+
        ((setFourier (block j draw) k-(p j : ℂ)*setFourier base k)+(p j : ℂ)*setFourier base k)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hDiff (norm_add_le _ _)).trans (by
      rw [hM]
      linarith [hSize j,hFreq j k]))

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Stage Scales -/

section

/-! Compare the sizes used by the preliminary batches and the final matching. -/

open Filter
open scoped Topology

namespace Lax902677Proofs.CompactDense

noncomputable section

theorem eventually_dense_stage_scales {b C : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let N : ℝ := n
      let δ := 100*b
      let M := (denseDegreeCutoff n δ : ℝ)
      let E := N^(1-δ)
      (1 ≤ M ∧ M ≤ N^(1-50*δ)) ∧ 2*M*(N/M^2) ≤ E ∧
        5*N^(1/2+b) ≤ N^(1/2+δ) ∧ C*E ≤ N^(1-50*b) ∧ C*E ≤ N^(1-20*b) := by
  filter_upwards [eventually_dense_power_gap 2 (show 300*b < 1-50*(100*b) by linarith),
    eventually_dense_power_gap 2 (show 1-300*b < 1-100*b by linarith),
    eventually_dense_power_gap 5 (show 1/2+b < 1/2+100*b by linarith),
    eventually_dense_power_gap C (show 1-100*b < 1-50*b by linarith),
    eventually_dense_power_gap C (show 1-100*b < 1-20*b by linarith),
    eventually_ge_atTop (1 : ℕ)] with n hGrow hSmall hFour hClose hRepair hn
  intro N δ M E
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have hBase : N^(300*b) ≤ M := by
    change N^(300*b) ≤ (⌈N^(3*δ)⌉₊ : ℝ)
    rw [show 300*b=3*δ by dsimp only [δ]; ring]
    exact Nat.le_ceil _
  have hCeil : M < N^(300*b)+1 := by
    change (⌈N^(3*δ)⌉₊ : ℝ) < N^(300*b)+1
    rw [show 300*b=3*δ by dsimp only [δ]; ring]
    exact Nat.ceil_lt_add_one (by positivity)
  have hBase₁ : 1 ≤ N^(300*b) := Real.one_le_rpow hN₁ (by positivity)
  have hM : 1 ≤ M := hBase₁.trans hBase
  have hM₀ : 0 < M := by linarith
  have hBig : M ≤ N^(1-50*δ) := by
    refine (show M ≤ 2*N^(300*b) by linarith).trans ?_
    exact hGrow
  have hS : 2*M*(N/M^2) ≤ E := by
    have hEq : 2*M*(N/M^2)=2*N/M := by field_simp <;> ring
    rw [hEq]
    have hBound : 2*N/N^(300*b) ≤ E := by
      rw [mul_div_assoc]
      change 2*N^(1-300*b) ≤ E at hSmall
      rw [Real.rpow_sub hN, Real.rpow_one] at hSmall
      exact hSmall
    exact (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN _) hBase).trans hBound
  exact ⟨⟨hM,hBig⟩,hS,hFour,hClose,hRepair⟩

theorem eventually_dense_dispersed_mark_bound :
    ∀ᶠ n : ℕ in atTop,
      2*(denseFinalSize n (1/10000 : ℝ) : ℝ) ≤ (n : ℝ)^(1-50*(100*(1/100000000 : ℝ))) := by
  filter_upwards [eventually_dense_final_size (b := 1/10000) (by norm_num) (by norm_num),
    eventually_dense_power_gap 2 (show 1-(1/10000 : ℝ)<1-50*(100*(1/100000000 : ℝ)) by norm_num)] with n hM hGap
  exact (mul_le_mul_of_nonneg_left hM.2.1 (by norm_num)).trans hGap

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Split Supply -/

section

/-! Uniform partition estimates for every stage of either dense construction. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n]

def FourierBound (S : Finset (ZMod n)) (B : ℝ) : Prop :=
  ∀ k ≠ 0, ‖setFourier S k‖ ≤ B

def CanPartition (n : ℕ) [NeZero n] (b : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J], Fintype.card J ≤ 2*n →
    ∀ (base : Finset (ZMod n)) (q : J → ℕ), (∑ j, q j) ≤ base.card →
      FourierBound base (2*(n : ℝ)^(1/2+b)) →
      ∃ part : J → Finset (ZMod n), (∀ j, part j ⊆ base ∧ (part j).card = q j ∧
          FourierBound (part j) ((n : ℝ)^(1/2+100*b))) ∧
        ∀ i j, i ≠ j → Disjoint (part i) (part j)

set_option maxHeartbeats 650000 in
theorem eventually_canPartition {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], CanPartition n b := by
  filter_upwards [eventually_polynomial_exp_small 2 (show 0 < 2*b by positivity)
      (show (0:ℝ) < 1/4 by norm_num) (show (0:ℝ) < 1/16 by norm_num),
    eventually_dense_stage_scales hb hb' (show (0:ℝ) ≤ 0 by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hTail hScale hn
  intro hnz J inst hJ base q hq hF
  let N : ℝ := n
  let d := N^(1/2+b)
  let t := d/(2*N)
  have hN₁ : 1 ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN : 0 < N := by linarith
  have ht : 0 ≤ t := by unfold t d; positivity
  have hd : d ≤ N := by
    unfold d
    nth_rw 2 [← Real.rpow_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 2*N)).mpr (by linarith)
  have hExp : -(t*d)+N*t^2 = -(1/4)*N^(2*b) := by
    have hs : d^2=N*N^(2*b) := by
      dsimp only [d]
      rw [← Real.rpow_natCast (N^(1/2+b)) (2 : ℕ),← Real.rpow_mul hN.le,
        show (1/2+b)*(↑(2:ℕ) : ℝ)=1+2*b by push_cast; ring,Real.rpow_add hN,Real.rpow_one]
    unfold t
    field_simp
    nlinarith only [hs]
  have hFail : (Fintype.card J : ℝ)*(1+N)*(4*Real.exp (-(t*d)+N*t^2)) < 1 := by
    rw [hExp]
    have hj : (Fintype.card J : ℝ) ≤ 2*N := by unfold N; exact_mod_cast hJ
    have h₁ := mul_le_mul hj (show 1+N ≤ 2*N by linarith) (by positivity) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ 4*Real.exp (-(1/4)*N^(2*b)) by positivity)
    change N^2*Real.exp (-(1/4)*N^(2*b)) < 1/16 at hTail
    linarith only [h₂,hTail]
  have hqj (j : J) : q j ≤ base.card :=
    (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hq
  rcases base.eq_empty_or_nonempty with he|hne
  · subst base
    refine ⟨fun _ => ∅,?_,by simp⟩
    intro j
    have hj : q j = 0 := Nat.eq_zero_of_le_zero (by simpa using hqj j)
    refine ⟨Subset.refl _,by simp [hj],?_⟩
    intro k _
    simp [setFourier,ZMod.dft_apply,indicator]
    <;> positivity
  obtain ⟨part,hPart,hDis,hFreq⟩ := exists_fourier_quota_blocks base hne q hq ht ht' hFail
  refine ⟨part,fun j => ⟨(hPart j).1,(hPart j).2,?_⟩,hDis⟩
  intro k hk
  have hp : (0:ℝ) < base.card := by exact_mod_cast card_pos.mpr hne
  have hRatio : (q j : ℝ)/base.card ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hqj j)
  have hf : ‖setFourier base k‖ ≤ 2*d := hF k hk
  have he : 5*d ≤ N^(1/2+100*b) := hScale.2.2.1
  refine (hFreq j k).trans ?_
  have hMul := mul_le_mul_of_nonneg_right hRatio (norm_nonneg (setFourier base k))
  change _ ≤ N^(1/2+100*b)
  linarith only [hMul,hf,he]

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Trim -/

section

/-! Trim the two types of label demands, then trim their total to the colour supply. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {J : Type*} [Fintype J]

def taggedDemand (tag : J → Bool) (d : J → ℕ) (b : Bool) (j : J) : ℕ :=
  if tag j = b then d j else 0

theorem tagged_sum (tag : J → Bool) (d : J → ℕ) :
    (∑ j, taggedDemand tag d true j) + (∑ j, taggedDemand tag d false j) = ∑ j, d j := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  cases h : tag j <;> simp [taggedDemand,h]

theorem trim_demand (d : J → ℕ) (k : ℕ) :
    ∃ q : J → ℕ, (∀ j, q j ≤ d j) ∧ ∑ j, q j = min k (∑ j, d j) := by
  suffices ∀ (S : Finset J) (a : ℕ), a ≤ ∑ j ∈ S, d j →
      ∃ q : J → ℕ, (∀ j, q j ≤ d j) ∧ ∑ j ∈ S, q j = a by
    exact this _ _ (min_le_right _ _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro a ha
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp_all⟩
  | @insert i S hi ih =>
    intro a ha
    rw [sum_insert hi] at ha
    obtain ⟨q,hq,hs⟩ := ih (a-d i) (by omega)
    refine ⟨fun j => if j = i then min (d i) a else q j,?_,?_⟩
    · intro j
      dsimp only
      split
      · subst j
        exact min_le_left _ _
      · exact hq _
    · rw [sum_insert hi,if_pos rfl]
      have he : ∑ j ∈ S, (if j = i then min (d i) a else q j) = ∑ j ∈ S, q j :=
        sum_congr rfl (fun j hj => if_neg (fun h : j = i => hi (h ▸ hj)))
      rw [he,hs]
      omega

theorem trim_three_pools (tag : J → Bool) (d : J → ℕ) (x v u : ℕ) :
    ∃ q : J → ℕ, (∀ j, q j ≤ d j) ∧
      (∑ j, taggedDemand tag q true j) ≤ x ∧ (∑ j, taggedDemand tag q false j) ≤ v ∧
      (∑ j, q j) ≤ u ∧
      (∑ j, d j) ≤ (∑ j, q j) + ((∑ j, taggedDemand tag d true j) - x) +
        ((∑ j, taggedDemand tag d false j) - v) + ((∑ j, d j) - u) := by
  obtain ⟨a,ha,hs⟩ := trim_demand (taggedDemand tag d true) x
  obtain ⟨b,hb,ht⟩ := trim_demand (taggedDemand tag d false) v
  obtain ⟨q,hq,hSum⟩ := trim_demand (fun j => a j+b j) u
  rw [sum_add_distrib] at hSum
  have hp (j) : q j ≤ d j ∧ taggedDemand tag q true j ≤ a j ∧ taggedDemand tag q false j ≤ b j := by
    have h₁ := ha j
    have h₂ := hb j
    have h₃ := hq j
    cases he : tag j <;> simp [taggedDemand,he] at h₁ h₂ ⊢ <;> omega
  refine ⟨q,fun j => (hp j).1,?_,?_,?_,?_⟩
  · exact (sum_le_sum (fun j _ => (hp j).2.1)).trans (hs.trans_le (min_le_left _ _))
  · exact (sum_le_sum (fun j _ => (hp j).2.2)).trans (ht.trans_le (min_le_left _ _))
  · exact hSum.trans_le (min_le_left _ _)
  · have := tagged_sum tag d
    omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Pool Blocks -/

section

/-! Simultaneously partition the marked labels, ordinary labels and incoming colours. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n] {b : ℝ} {J : Type} [Fintype J]

structure StagePools (n : ℕ) [NeZero n] (b : ℝ) where
  marked : Finset (ZMod n)
  ordinary : Finset (ZMod n)
  incoming : Finset (ZMod n)
  separate : Disjoint marked ordinary
  markBound : FourierBound marked (2*(n : ℝ)^(1/2+b))
  ordinaryBound : FourierBound ordinary (2*(n : ℝ)^(1/2+b))
  incomingBound : FourierBound incoming (2*(n : ℝ)^(1/2+b))

namespace StagePools

variable (P : StagePools n b) (tag : J → Bool) (d : J → ℕ)

def deficit : ℕ :=
  ((∑ j, taggedDemand tag d true j) - P.marked.card) +
  ((∑ j, taggedDemand tag d false j) - P.ordinary.card) + ((∑ j, d j) - P.incoming.card)

def labels (a : Bool) := if a then P.marked else P.ordinary

structure Blocks where
  q : J → ℕ
  X : J → Finset (ZMod n)
  Y : J → Finset (ZMod n)
  le : ∀ j, q j ≤ d j
  size : ∑ j, q j ≤ n
  short : (∑ j, d j) ≤ (∑ j, q j) + P.deficit tag d
  labelSub : ∀ j, X j ⊆ P.labels (tag j)
  colourSub : ∀ j, Y j ⊆ P.incoming
  labelDisjoint : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  colourDisjoint : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)
  labelCard : ∀ j, (X j).card = q j
  colourCard : ∀ j, (Y j).card = q j
  labelFreq : ∀ j, FourierBound (X j) ((n : ℝ)^(1/2+100*b))
  colourFreq : ∀ j, FourierBound (Y j) ((n : ℝ)^(1/2+100*b))

set_option maxHeartbeats 650000 in
theorem blocks (h : CanPartition n b) (hJ : Fintype.card J ≤ 2*n) :
    Nonempty (P.Blocks tag d) := by
  obtain ⟨q,hq,hX,hV,hU,hTotal⟩ := trim_three_pools tag d P.marked.card P.ordinary.card P.incoming.card
  obtain ⟨X,hx,hxd⟩ := h hJ P.marked _ hX P.markBound
  obtain ⟨V,hv,hvd⟩ := h hJ P.ordinary _ hV P.ordinaryBound
  obtain ⟨U,hu,hud⟩ := h hJ P.incoming _ hU P.incomingBound
  let L (j : J) := if tag j then X j else V j
  have hs (j) : L j ⊆ P.labels (tag j) ∧ (L j).card = q j ∧
      FourierBound (L j) ((n : ℝ)^(1/2+100*b)) := by
    cases he : tag j
    · simpa only [L,labels,taggedDemand,he,Bool.false_eq_true,↓reduceIte] using hv j
    · simpa only [L,labels,taggedDemand,he,↓reduceIte] using hx j
  refine ⟨⟨q,L,U,hq,hU.trans ((card_le_univ _).trans_eq (ZMod.card n)),?_,
    fun j => (hs j).1,fun j => (hu j).1,?_,hud,fun j => (hs j).2.1,fun j => (hu j).2.1,
    fun j => (hs j).2.2,fun j => (hu j).2.2⟩⟩
  · unfold deficit
    simpa only [Nat.add_assoc] using hTotal
  · intro i j hij
    cases hi : tag i <;> cases hj : tag j <;> simp [L,hi,hj]
    · exact hvd i j hij
    · exact Disjoint.mono (hv i).1 (hx j).1 P.separate.symm
    · exact Disjoint.mono (hx i).1 (hv j).1 P.separate
    · exact hxd i j hij

end StagePools

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Stage Plan -/

section

/-! The total shortfall is at most the excluded vertices, three pool deficits and two rounding allowances. -/

open Finset Filter
open scoped BigOperators Classical ZMod

namespace Lax902677Proofs.CompactDense

noncomputable section

def denseSlack (n : ℕ) (b : ℝ) := ⌈(n : ℝ)^(1-100*b)⌉₊

def denseM (n : ℕ) (b : ℝ) := denseDegreeCutoff n (100*b)

def slot {A : Type*} [Inhabited A] {N : ℕ} (g : Fin N → A) (j : ℕ) :=
  if hj : j < N then g ⟨j,hj⟩ else default

@[simp] theorem slot_at {A : Type*} [Inhabited A] {N : ℕ} (g : Fin N → A) (j : Fin N) :
    slot g j.val = g j := by simp [slot,j.isLt]

theorem sum_slot {N : ℕ} (g : Fin N → ℕ) : ∑ j ∈ range N, slot g j = ∑ j, g j := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [slot_at]

variable {n N : ℕ} [NeZero n] {b : ℝ}

structure StageBounds (n : ℕ) [NeZero n] (b : ℝ) : Prop where
  parts : CanPartition n b
  positive : 0 < denseM n b
  small : denseM n b ≤ n
  low : (denseM n b : ℝ) ≤ (n : ℝ)^(1-50*(100*b))
  cost : 2*(denseM n b:ℝ)*((n:ℝ)/(denseM n b:ℝ)^2) ≤ (denseSlack n b:ℝ)
  residual : (n:ℝ)*(n:ℝ)^(-(100*b)) ≤ (denseSlack n b:ℝ)
  matchPairs : ∀ {s r : ℕ} (w : Fin s → ZMod n) (X Y : Finset (ZMod n)),
    X.card = s → Y.card = s → (n : ℝ)/(denseM n b:ℝ)^2 ≤ s →
    1 ≤ r → (r : ℝ) ≤ (n : ℝ)^(1-50*(100*b)) → (∀ x, multiplicity w x ≤ r) →
    FourierBound X ((n : ℝ)^(1/2+100*b)) → FourierBound Y ((n : ℝ)^(1/2+100*b)) →
    ∃ P : Finset (Fin s × ZMod n), PairMatching w X Y P ∧
      ((s-P.card : ℕ) : ℝ) ≤ (s : ℝ)*(n : ℝ)^(-(100*b))

theorem eventually_stageBounds {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n], StageBounds n b := by
  filter_upwards [eventually_canPartition hb hb',eventually_dense_stage_scales hb hb'
    (show (0:ℝ) ≤ 0 by norm_num),eventually_denseApprox (show 0 < 100*b by positivity)
      (by linarith),eventually_ge_atTop (1:ℕ)] with n hPart hScale hMatch hn
  intro inst
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : 0 < (n:ℝ) := by linarith
  have hE : (n:ℝ)^(1-100*b) ≤ (denseSlack n b:ℝ) := Nat.le_ceil _
  have hM : 1 ≤ (denseM n b:ℝ) := hScale.1.1
  refine ⟨hPart,by exact_mod_cast hM,?_,hScale.1.2,hScale.2.1.trans hE,?_,?_⟩
  · have hL : (denseM n b:ℝ) ≤ (n:ℝ) := hScale.1.2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN (show 1-50*(100*b) ≤ 1 by linarith)).trans_eq
        (Real.rpow_one _))
    exact_mod_cast hL
  · rw [sub_eq_add_neg,Real.rpow_add h,Real.rpow_one] at hE
    exact hE
  · intro s r w X Y
    exact hMatch w X Y

namespace StagePools.Blocks

variable {P : StagePools n b} {tag : Fin N → Bool} {d : Fin N → ℕ}
  (A : P.Blocks tag d)

def loss (count : Fin N → ℕ) (i : Fin N) := denseStageShortfall n (count i) (A.q i) (100*b)

set_option maxHeartbeats 500000 in
theorem total (h : StageBounds n b) (hN : N ≤ 2*denseM n b)
    (count : Fin N → ℕ) (hd : ∀ i, d i ≤ count i) :
    (∑ i, A.loss count i) ≤ ((∑ i, count i) - (∑ i, d i)) + P.deficit tag d + 2*denseSlack n b := by
  let left := fun i => count i - A.q i
  have he : (∑ i, left i) + (∑ i, A.q i) = ∑ i, count i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel ((A.le i).trans (hd i)))
  have hS := dense_total_shortfall n N (slot count) (slot A.q) (100*b)
    (by rw [sum_slot]; exact A.size)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hS
  simp only [slot_at] at hS
  have hCut : (N:ℝ)*((n:ℝ)/(denseM n b:ℝ)^2) ≤ (denseSlack n b:ℝ) :=
    (mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ 2*(denseM n b:ℝ) by exact_mod_cast hN)
      (by positivity)).trans h.cost
  have hT : (∑ i, A.loss count i) ≤ (∑ i, left i)+denseSlack n b+denseSlack n b := by
    have hu := hS.trans (add_le_add (add_le_add le_rfl hCut) h.residual)
    exact_mod_cast hu
  have := A.short
  omega

end StagePools.Blocks

end

end Lax902677Proofs.CompactDense

end
