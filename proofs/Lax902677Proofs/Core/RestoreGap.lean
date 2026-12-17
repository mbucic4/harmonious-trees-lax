import Lax902677Proofs.Core.BridgeChain
import Lax902677Proofs.Core.PartialRows
import Lax902677Proofs.Core.PatchTransfer
import Lax902677Proofs.RootedRowAssignment

/-! ## Bridge Lengths -/

section

/-! The length adjustment for neutral bridges by two opposite halving paths. -/

namespace Lax902677Proofs.Compact

theorem bridge_length_decomposition {r : ℕ} (hr : 53 ≤ r) :
    ∃ m j : ℕ, 3 ≤ m ∧ j ≤ 10 ∧ r = 11*m + 2*j := by
  let j := (6*r) % 11
  have hDiv := Nat.mod_add_div (6*r) 11
  have hj : j ≤ 10 := by
    have h := Nat.mod_lt (6*r) (by decide : 0 < 11)
    omega
  have hPar : (r - 2*j) % 11 = 0 := by
    have h := hDiv
    change j + 11*((6*r)/11) = 6*r at h
    omega
  let m := (r - 2*j)/11
  have hm := Nat.mod_add_div (r-2*j) 11
  rw [hPar,zero_add] at hm
  change 11*m = r-2*j at hm
  exact ⟨m,j,by omega,hj,by omega⟩

def halvingPath (x : ℤ) : ℕ → List ℤ
  | 0 => [x]
  | j+1 => ((-2 : ℤ)^(j+1)*x) :: halvingPath x j

@[simp] theorem halvingPath_length (x : ℤ) (j : ℕ) :
    (halvingPath x j).length = j+1 := by induction j <;> simp [halvingPath, *]

@[simp] theorem halvingPath_head (x : ℤ) (j : ℕ) :
    (halvingPath x j).head? = some ((-2 : ℤ)^j*x) := by cases j <;> simp [halvingPath]

@[simp] theorem halvingPath_last (x : ℤ) (j : ℕ) :
    (halvingPath x j).getLast? = some x := by
  induction j with
  | zero => rfl
  | succ j ih => simp [halvingPath, List.getLast?_cons, ih]

theorem halvingPath_cons_tail (x : ℤ) (j : ℕ) :
    ((-2 : ℤ)^j*x) :: (halvingPath x j).tail = halvingPath x j := by
  cases j <;> simp [halvingPath]

theorem halvingPath_snoc (x : ℤ) (j : ℕ) :
    (halvingPath x j).dropLast ++ [x] = halvingPath x j :=
  List.dropLast_append_getLast? _ (by simp)

theorem halvingPath_map_neg (x : ℤ) (j : ℕ) :
    (halvingPath x j).map Neg.neg = halvingPath (-x) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [halvingPath,ih,mul_neg]

theorem halvingPath_colours (x : ℤ) (j : ℕ) :
    pathSums (halvingPath x j) = (halvingPath (-x) j).tail := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hx := halvingPath_cons_tail x j
    rw [halvingPath,← hx]
    simp only [pathSums]
    rw [hx, ih]
    change _ = halvingPath (-x) j
    calc
      _ = ((-2 : ℤ)^j * (-x)) :: (halvingPath (-x) j).tail := by
        congr 1
        rw [pow_succ]
        ring
      _ = _ := halvingPath_cons_tail (-x) j

def scaleCoeffs (j : ℕ) : Finset ℤ :=
  ((Finset.range (j+1)).image (fun k => (-2 : ℤ)^k)) ∪
    ((Finset.range (j+1)).image (fun k => -((-2 : ℤ)^k)))

theorem scaleCoeffs_nonzero (j : ℕ) : 0 ∉ scaleCoeffs j := by
  rw [scaleCoeffs,Finset.mem_union]
  simp

theorem scaleCoeffs_card (j : ℕ) : (scaleCoeffs j).card ≤ 2 * (j+1) := by
  apply (Finset.card_union_le _ _).trans
  have hA := Finset.card_image_le (s := Finset.range (j+1)) (f := fun k => (-2 : ℤ)^k)
  have hB := Finset.card_image_le (s := Finset.range (j+1)) (f := fun k => -((-2 : ℤ)^k))
  rw [Finset.card_range] at hA hB
  omega

theorem halvingPath_vals (x : ℤ) (j : ℕ) :
    ∀ y ∈ halvingPath x j, ∃ k ≤ j, (-2 : ℤ)^k * x = y := by
  induction j with
  | zero => simp [halvingPath]
  | succ j ih =>
    intro y hy
    rcases List.mem_cons.mp hy with hh | hh
    · exact ⟨j+1,le_rfl,hh.symm⟩
    · obtain ⟨k, hk,he⟩ := ih y hh
      exact ⟨k,by omega,he⟩

theorem mem_halvingPath_iff {x y : ℤ} {j : ℕ} :
    y ∈ halvingPath x j ↔ ∃ k ≤ j, (-2 : ℤ)^k*x = y := by
  refine ⟨halvingPath_vals x j y,?_⟩
  rintro ⟨k,hk,rfl⟩
  induction j with
  | zero =>
    have hk' : k = 0 := by omega
    subst k
    simp [halvingPath]
  | succ j ih =>
    by_cases he : k = j+1
    · subst k
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem halvingPath_nodup {x : ℤ} (hx : x ≠ 0) (j : ℕ) : (halvingPath x j).Nodup := by
  induction j with
  | zero => simp [halvingPath]
  | succ j ih =>
    rw [halvingPath,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨k,hk,he⟩ := halvingPath_vals x j _ h
    have he' : (-2 : ℤ)^k = (-2 : ℤ)^(j+1) := mul_right_cancel₀ hx he
    have hAbs := congrArg abs he'
    simp only [abs_pow,abs_neg,show |(2 : ℤ)| = 2 by norm_num] at hAbs
    have hLess : (2 : ℤ)^k < 2^(j+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    exact hLess.ne hAbs

theorem opposite_halvingPaths_disjoint {x : ℤ} (hx : x ≠ 0) (j : ℕ) :
    ∀ a ∈ halvingPath x j, ∀ b ∈ halvingPath (-x) j, a ≠ b := by
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := halvingPath_vals x j a ha
  obtain ⟨k,hk,rfl⟩ := halvingPath_vals (-x) j b hb
  rw [mul_neg,← neg_mul] at hab
  have hCanc := mul_right_cancel₀ hx hab
  have hAbs := congrArg abs hCanc
  simp only [abs_neg,abs_pow,abs_neg,show |(2 : ℤ)| = 2 by norm_num] at hAbs
  have hid : i = k := (pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 2)).injective hAbs
  subst k
  have hNe : (-2 : ℤ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  omega

theorem exists_fresh_scale (coeff forbidden : Finset ℤ) (hCoeff : 0 ∉ coeff) :
    ∃ x : ℤ, 1 ≤ x ∧ x ≤ ((coeff.card * forbidden.card + 1 : ℕ) : ℤ) ∧
      ∀ a ∈ coeff, a*x ∉ forbidden := by
  classical
  let options := Finset.Icc 1 ((coeff.card * forbidden.card + 1 : ℕ) : ℤ)
  let excluded := coeff.biUnion (fun a => options.filter (fun x => a*x ∈ forbidden))
  have hOne (a : ℤ) (ha : a ∈ coeff) :
      (options.filter (fun x => a*x ∈ forbidden)).card ≤ forbidden.card := by
    apply Finset.card_le_card_of_injOn (a*·)
    · exact fun x hx => (Finset.mem_filter.mp hx).2
    · exact fun _ _ _ _ h => mul_left_cancel₀ (fun he => hCoeff (he ▸ ha)) h
  have hCount : excluded.card ≤ coeff.card * forbidden.card :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum hOne).trans_eq (by simp))
  have hSize : options.card = coeff.card * forbidden.card + 1 := by
    change (Finset.Icc 1 ((coeff.card * forbidden.card + 1 : ℕ) : ℤ)).card = _
    rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]
  obtain ⟨x,hx,he⟩ : ∃ x ∈ options, x ∉ excluded := by
    by_contra! hNone
    have h := Finset.card_le_card hNone
    omega
  refine ⟨x,(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,?_⟩
  intro a ha h
  exact he (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hx,h⟩⟩)

/-- The two inserted paths are disjoint, all their positions are fresh,
and their colours exchange their noninitial labels. -/
theorem exists_opposite_halving_paths (j : ℕ) (forbidden : Finset ℤ) :
    ∃ x : ℤ, 0 < x ∧ x ≤ ((2*(j+1)*forbidden.card+1 : ℕ) : ℤ) ∧
      (halvingPath x j ++ halvingPath (-x) j).Nodup ∧
      (∀ y ∈ halvingPath x j ++ halvingPath (-x) j, y ∉ forbidden) ∧
      (pathSums (halvingPath x j) ++ pathSums (halvingPath (-x) j)).Perm
        ((halvingPath x j).tail ++ (halvingPath (-x) j).tail) := by
  obtain ⟨x,hx,hBound,hFresh⟩ := exists_fresh_scale (scaleCoeffs j) forbidden (scaleCoeffs_nonzero j)
  have hx' : 0 < x := by omega
  refine ⟨x,hx',hBound.trans ?_,List.nodup_append.mpr ⟨halvingPath_nodup hx'.ne' j,
      halvingPath_nodup (neg_ne_zero.mpr hx'.ne') j,opposite_halvingPaths_disjoint hx'.ne' j⟩,?_,?_⟩
  · exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right forbidden.card (scaleCoeffs_card j)) 1
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨k,hk,rfl⟩ := halvingPath_vals x j _ h
      exact hFresh _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    · obtain ⟨k,hk,rfl⟩ := halvingPath_vals (-x) j _ h
      rw [mul_neg,← neg_mul]
      exact hFresh _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  · rw [halvingPath_colours,halvingPath_colours,neg_neg]
    exact List.perm_append_comm

end Lax902677Proofs.Compact

end

/-! ## Long Gap -/

section

/-! The paired length adjustment in the compact neutral gap construction. -/

namespace Lax902677Proofs.Compact

theorem pathSums_append_block {A : Type*} [Add A] (left block right : List A) {a b : A}
    (hStart : block.head? = some a) (hEnd : block.getLast? = some b) :
    pathSums (left ++ block ++ right) =
      pathSums (left ++ [a]) ++ pathSums block ++ pathSums (b :: right) := by
  have h₁ : pathSums (left ++ block ++ right) =
      pathSums (left ++ [a]) ++ pathSums (block ++ right) := by
    cases block with
    | nil => simp at hStart
    | cons x tail =>
      have hx : x = a := by simpa using hStart
      subst x
      simpa only [List.append_assoc, List.cons_append] using
        pathSums_append_overlap left a (tail ++ right)
  have hLast : block.dropLast ++ [b] = block := List.dropLast_append_getLast? _ hEnd
  have h₂ : pathSums (block ++ right) =
      pathSums block ++ pathSums (b :: right) := by
    conv_lhs => rw [← hLast, List.append_assoc, List.singleton_append]
    rw [pathSums_append_overlap, hLast]
  rw [h₁, h₂, List.append_assoc]

/-- The two opposite halving paths exchange their noninitial labels as colours. -/
theorem neutral_gap_with_opposite_halves (p q x : ℤ) (j : ℕ) (left middle right : List ℤ)
    (hLeft : NeutralGap p ((-2 : ℤ)^j*x) left)
    (hMiddle : NeutralGap x ((-2 : ℤ)^j*(-x)) middle)
    (hRight : NeutralGap (-x) q right) :
    NeutralGap p q (left ++ halvingPath x j ++ middle ++ halvingPath (-x) j ++ right) := by
  classical
  let U := halvingPath x j
  let W := halvingPath (-x) j
  let u := (-2 : ℤ)^j*x
  let w := (-2 : ℤ)^j*(-x)
  have hU := pathSums_append_block (p :: left) U (middle ++ W ++ right ++ [q])
    (halvingPath_head x j) (halvingPath_last x j)
  have hW := pathSums_append_block (x :: middle) W (right ++ [q])
    (halvingPath_head (-x) j) (halvingPath_last (-x) j)
  have hColours : pathSums (p :: (left ++ U ++ middle ++ W ++ right) ++ [q]) =
      pathSums (p :: left ++ [u]) ++ pathSums U ++
        pathSums (x :: middle ++ [w]) ++ pathSums W ++ pathSums (-x :: right ++ [q]) := by
    have h₁ : pathSums (p :: (left ++ U ++ middle ++ W ++ right) ++ [q]) =
        pathSums (p :: left ++ [u]) ++ pathSums U ++
          pathSums (x :: (middle ++ W ++ right ++ [q])) := by
      simpa only [List.append_assoc, List.cons_append] using hU
    have h₂ : pathSums (x :: (middle ++ W ++ right ++ [q])) =
        pathSums (x :: middle ++ [w]) ++ pathSums W ++ pathSums (-x :: right ++ [q]) := by
      simpa only [List.append_assoc, List.cons_append] using hW
    rw [h₁,h₂]
    simp only [List.append_assoc]
  unfold NeutralGap at hLeft hMiddle hRight ⊢
  change (pathSums (p :: left ++ [u])).Perm (u :: left) at hLeft
  change (pathSums (x :: middle ++ [w])).Perm (w :: middle) at hMiddle
  have huC : pathSums U = W.tail := halvingPath_colours x j
  have hwC : pathSums W = U.tail := by
    simpa [U,W] using halvingPath_colours (-x) j
  change (pathSums (p :: (left ++ U ++ middle ++ W ++ right) ++ [q])).Perm
    (q :: (left ++ U ++ middle ++ W ++ right))
  rw [hColours, huC, hwC]
  apply (((hLeft.append (List.Perm.refl W.tail)).append hMiddle).append (List.Perm.refl U.tail)).append hRight |>.trans
  have hu : u :: U.tail = U := halvingPath_cons_tail x j
  have hw : w :: W.tail = W := halvingPath_cons_tail (-x) j
  apply List.perm_iff_count.mpr
  intro a
  have hCntU := congrArg (List.count a) hu
  have hCntW := congrArg (List.count a) hw
  simp only [List.count_append, List.count_cons] at hCntU hCntW ⊢
  omega

private theorem extend_protected_sites (S : Finset ℤ) (used new : List ℤ)
    (hu : used.Nodup) (hn : new.Nodup)
    (hUsed : ∀ v ∈ used, v ∉ S)
    (hNew : ∀ v ∈ new, v ∉ S ∪ used.toFinset) :
    (used ++ new).Nodup ∧ ∀ v ∈ used ++ new, v ∉ S := by
  refine ⟨List.nodup_append.mpr ⟨hu,hn,?_⟩,?_⟩
  · intro a ha b hb e
    subst b
    exact hNew a hb (Finset.mem_union_right _ (List.mem_toFinset.mpr ha))
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hUsed a h
    · exact fun haS => hNew a h (Finset.mem_union_left _ haS)

private theorem enlarge_protected_card (S : Finset ℤ) (used : List ℤ) :
    (S ∪ used.toFinset).card ≤ S.card + used.length :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)

private theorem halvingPath_abs_le {x y : ℤ} {j : ℕ} (hj : j ≤ 10)
    (hy : y ∈ halvingPath x j) : |y| ≤ 1024*|x| := by
  obtain ⟨k,hk,rfl⟩ := halvingPath_vals x j _ hy
  rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
  calc
    (2 : ℤ)^k ≤ 2^10 := pow_le_pow_right₀ (by norm_num) (hk.trans hj)
    _ = _ := by norm_num

/-- An arbitrary gap of at least 53 edges can be filled while protecting all
previously used sites. The bound is linear in the protected count, number of
edges, and endpoint magnitudes. -/
theorem exists_long_neutral_gap {r : ℕ} {p q : ℤ} (S : Finset ℤ)
    (hr : 53 ≤ r) (hZero : 0 ∈ S) (hpS : p ∈ S) (hqS : q ∈ S)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ inside : List ℤ, inside.length + 1 = r ∧ inside.Nodup ∧
      (∀ v ∈ inside, v ∉ S ∧
        |v| ≤ 140000 * ((S.card+r+1 : ℕ) : ℤ) + 6*(|p|+|q|)) ∧ NeutralGap p q inside := by
  let cap := S.card + r
  let Q := 23000 * ((cap+1 : ℕ) : ℤ) + |p| + |q|
  let WBound := 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q
  have hQ : ((cap+1 : ℕ) : ℤ) ≤ Q := by
    dsimp [Q]
    have h₁ := abs_nonneg p
    have h₂ := abs_nonneg q
    have h₃ : (0:ℤ) ≤ (↑(cap+1) : ℤ) := by positivity
    linarith
  have hpQ : |p| ≤ Q := by
    dsimp [Q]
    have h₁ := abs_nonneg q
    have h₂ : (0:ℤ) ≤ (↑(cap+1) : ℤ) := by positivity
    linarith
  have hqQ : |q| ≤ Q := by
    dsimp [Q]
    have h₁ := abs_nonneg p
    have h₂ : (0:ℤ) ≤ (↑(cap+1) : ℤ) := by positivity
    linarith
  have hBig : Q ≤ WBound := by
    dsimp [WBound]
    have h₁ : (0:ℤ) ≤ Q := (by positivity : (0:ℤ) ≤ (↑(cap+1) : ℤ)).trans hQ
    have h₂ : (0:ℤ) ≤ ((20*(10+cap)+1 : ℕ) : ℤ) := by positivity
    linarith
  have hFinal : WBound ≤ 140000 * ((S.card+r+1 : ℕ) : ℤ) + 6*(|p|+|q|) := by
    dsimp [WBound, Q, cap]
    have h₁ : 0 ≤ (S.card : ℤ) := by positivity
    have h₂ : 0 ≤ (r : ℤ) := by positivity
    linarith
  obtain ⟨m,j,hm,hj,hLen⟩ := bridge_length_decomposition hr
  obtain ⟨x,hx,hxBound,hPaths,hFresh,_⟩ := exists_opposite_halving_paths j S
  let U := halvingPath x j
  let V := halvingPath (-x) j
  let u := (-2 : ℤ)^j*x
  let v := (-2 : ℤ)^j*(-x)
  have hUm : u ∈ U := mem_halvingPath_iff.mpr ⟨j,le_rfl,rfl⟩
  have hVm : v ∈ V := mem_halvingPath_iff.mpr ⟨j,le_rfl,rfl⟩
  have hxU : x ∈ U := mem_halvingPath_iff.mpr ⟨0,Nat.zero_le _,by simp⟩
  have hxV : -x ∈ V := mem_halvingPath_iff.mpr ⟨0,Nat.zero_le _,by simp⟩
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hx.ne'
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (neg_ne_zero.mpr hx.ne')
  have hCoeff : 2*(j+1)*S.card+1 ≤ 22*S.card+1 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  have hSizeX : 1024*|x| ≤ Q := by
    rw [abs_of_pos hx]
    have hh : x ≤ (22*(S.card : ℤ)+1) := hxBound.trans (by exact_mod_cast hCoeff)
    dsimp [Q, cap]
    linarith only [hh, abs_nonneg p, abs_nonneg q, show (0:ℤ) ≤ r by positivity,
      show (0:ℤ) ≤ S.card by positivity]
  have hPathSize : ∀ y ∈ U ++ V, |y| ≤ Q := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (halvingPath_abs_le hj hy).trans hSizeX
    · exact (halvingPath_abs_le hj hy).trans (by simpa only [abs_neg] using hSizeX)
  let S₀ := S ∪ (U ++ V).toFinset
  have hS₀ : S ⊆ S₀ := Finset.subset_union_left
  have hAdd₀ : ∀ y ∈ U ++ V, y ∈ S₀ := fun y hy =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr hy)
  have hC₀ : S₀.card ≤ S.card + 2*j+2 := by
    have h := enlarge_protected_card S (U ++ V)
    simp only [U,V,List.length_append,halvingPath_length] at h
    change S₀.card ≤ _ at h
    omega
  obtain ⟨left,hLeftLen,hLeftN,hLeftF,hLeftGap⟩ := exists_neutral_bridge_chain (m := 1)
    (cap := cap) (Q := Q) S₀ (by decide) (by dsimp [cap]; omega) (hS₀ hZero)
      (hS₀ hpS) (hAdd₀ u (List.mem_append_left _ hUm)) hp hu0 hpQ
      (hPathSize u (List.mem_append_left _ hUm)) hQ
  let S₁ := S ∪ ((U ++ V) ++ left).toFinset
  have hS₁ : S ⊆ S₁ := Finset.subset_union_left
  have hAdd₁ : ∀ y ∈ U ++ V, y ∈ S₁ := fun y hy =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ hy))
  have hC₁ : S₁.card ≤ S.card + 2*j+12 := by
    have h : S₁.card ≤ S.card + ((U ++ V) ++ left).length := enlarge_protected_card _ _
    simp only [U,V,List.length_append,halvingPath_length] at h
    omega
  obtain ⟨middle,hMiddleLen,hMiddleN,hMiddleF,hMiddleGap⟩ := exists_neutral_bridge_chain (m := 1)
    (cap := cap) (Q := Q) S₁ (by decide) (by dsimp [cap]; omega) (hS₁ hZero)
      (hAdd₁ x (List.mem_append_left _ hxU)) (hAdd₁ v (List.mem_append_right _ hVm))
      hx.ne' hv0 (hPathSize x (List.mem_append_left _ hxU))
      (hPathSize v (List.mem_append_right _ hVm)) hQ
  let S₂ := S ∪ (((U ++ V) ++ left) ++ middle).toFinset
  have hS₂ : S ⊆ S₂ := Finset.subset_union_left
  have hAdd₂ : ∀ y ∈ U ++ V, y ∈ S₂ := fun y hy =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ hy)))
  have hC₂ : S₂.card ≤ S.card + 2*j+22 := by
    have h : S₂.card ≤ S.card + (((U ++ V) ++ left) ++ middle).length :=
      enlarge_protected_card _ _
    simp only [U,V,List.length_append,halvingPath_length] at h
    omega
  obtain ⟨right,hRightLen,hRightN,hRightF,hRightGap⟩ := exists_neutral_bridge_chain (m := m-2)
    (cap := cap) (Q := Q) S₂ (by omega) (by dsimp [cap]; omega) (hS₂ hZero)
      (hAdd₂ (-x) (List.mem_append_right _ hxV)) (hS₂ hqS)
      (neg_ne_zero.mpr hx.ne') hq (hPathSize (-x) (List.mem_append_right _ hxV)) hqQ hQ
  have hFirst := extend_protected_sites S (U ++ V) left hPaths hLeftN hFresh
    (fun y hy => (hLeftF y hy).1)
  have hSecond := extend_protected_sites S ((U ++ V) ++ left) middle hFirst.1 hMiddleN hFirst.2
    (fun y hy => (hMiddleF y hy).1)
  have hThird := extend_protected_sites S (((U ++ V) ++ left) ++ middle) right
    hSecond.1 hRightN hSecond.2 (fun y hy => (hRightF y hy).1)
  have hPerm : (left ++ U ++ middle ++ V ++ right).Perm ((((U ++ V) ++ left) ++ middle) ++ right) := by
    classical
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_append]
    omega
  refine ⟨left ++ U ++ middle ++ V ++ right, ?_, hPerm.nodup_iff.mpr hThird.1, ?_, ?_⟩
  · simp only [U,V,List.length_append,halvingPath_length]
    omega
  · intro y hy
    refine ⟨hThird.2 y (hPerm.mem_iff.mp hy), le_trans ?_ hFinal⟩
    simp only [List.mem_append] at hy
    rcases hy with (((hl|hu)|hmiddle)|hv)|hright
    · exact (hLeftF y hl).2
    · exact (hPathSize y (List.mem_append_left _ hu)).trans hBig
    · exact (hMiddleF y hmiddle).2
    · exact (hPathSize y (List.mem_append_right _ hv)).trans hBig
    · exact (hRightF y hright).2
  · exact neutral_gap_with_opposite_halves p q x j left middle right hLeftGap hMiddleGap hRightGap

end Lax902677Proofs.Compact

end

/-! ## Path Rows -/

section

/-! Place the rows of an integer neutral path in an actual vertex table. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V]

private theorem nodup_append_zip_fst (old : List (V × ℤ)) (middle : List V) (xs : List ℤ)
    (hOld : (old.map Prod.fst).Nodup) (hMiddle : middle.Nodup) (hLen : xs.length = middle.length)
    (hDisjoint : ∀ v ∈ middle, v ∉ old.map Prod.fst) :
    ((old ++ middle.zip xs).map Prod.fst).Nodup := by
  rw [List.map_append,List.map_fst_zip hLen.ge]
  exact List.nodup_append.mpr ⟨hOld,hMiddle,fun u hu v hv he => hDisjoint v hv (he ▸ hu)⟩

theorem append_path_rows (old : List (V × ℤ)) (p q : V) (middle : List V) (xs : List ℤ)
    (hOld : (old.map Prod.fst).Nodup) (hMiddle : middle.Nodup) (hLen : xs.length = middle.length)
    (hDisjoint : ∀ v ∈ middle, v ∉ old.map Prod.fst)
    (hP : p ∈ old.map Prod.fst) (hQ : q ∈ old.map Prod.fst)
    (hGap : NeutralGap (rowLabel old p) (rowLabel old q) xs) :
    let rows := old ++ middle.zip xs
    ((rows.map Prod.fst).Nodup) ∧
      (∀ v ∈ old.map Prod.fst, rowLabel rows v = rowLabel old v) ∧
      (middle.map (rowLabel rows) = xs) ∧
      (pathSums ((p :: middle ++ [q]).map (rowLabel rows))).Perm
        (rowLabel old q :: xs) := by
  let rows := old ++ middle.zip xs
  have hRows : (rows.map Prod.fst).Nodup := nodup_append_zip_fst old middle xs hOld hMiddle hLen hDisjoint
  have hKeep (v : V) (hv : v ∈ old.map Prod.fst) : rowLabel rows v = rowLabel old v := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    rw [rowLabel_of_mem hRows (List.mem_append_left _ ht),rowLabel_of_mem hOld ht]
  have hMiddleRows : (middle.zip xs).map Prod.fst = middle := List.map_fst_zip hLen.ge
  have hMiddleVals : (middle.zip xs).map Prod.snd = xs := List.map_snd_zip hLen.le
  have hNew : middle.map (rowLabel rows) = xs := by
    calc
      _ = ((middle.zip xs).map Prod.fst).map (rowLabel rows) :=
        congrArg (List.map (rowLabel rows)) hMiddleRows.symm
      _ = (middle.zip xs).map Prod.snd := by
        rw [List.map_map]
        apply List.map_congr_left
        intro r hr
        exact rowLabel_of_mem hRows (List.mem_append_right _ hr)
      _ = xs := hMiddleVals
  refine ⟨hRows,hKeep,hNew,?_⟩
  change (pathSums ((p :: middle ++ [q]).map (rowLabel rows))).Perm (rowLabel old q :: xs)
  simpa only [List.map_cons,List.map_append,List.map_nil,hKeep p hP,hKeep q hQ,hNew]
    using (show (pathSums (rowLabel old p :: xs ++ [rowLabel old q])).Perm
      (rowLabel old q :: xs) from hGap)

theorem pathSums_actual_parents (parent : V → V) (label : V → ℤ) (path : List V)
    (hPath : path.IsChain (fun u v => parent v = u)) :
    pathSums (path.map label) = path.tail.map (fun v => label (parent v)+label v) := by
  induction path with
  | nil => rfl
  | cons u tail ih =>
    cases tail with
    | nil => rfl
    | cons v tail =>
      have h := List.isChain_cons_cons.mp hPath
      simp only [List.map_cons,List.tail_cons,pathSums,h.1]
      exact congrArg (List.cons (label u+label v)) (ih h.2)

end Lax902677Proofs.Compact

end

/-! ## Restore Gap -/

section

/-! Restore a temporary lower endpoint by filling the actual path above it. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

private theorem parent_mem_path (path : List V) (h : path.IsChain (fun u v => parent v = u))
    {v : V} (hv : v ∈ path.tail) : parent v ∈ path := by
  induction path with
  | nil => simp at hv
  | cons a tail ih =>
    cases tail with
    | nil => simp at hv
    | cons b tail =>
      obtain ⟨hab,hNext⟩ := List.isChain_cons_cons.mp h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons.mpr (Or.inl hab)
      · exact List.mem_cons_of_mem _ (ih hNext hv)

namespace PartialRows

variable (P : PartialRows parent root)

theorem restore_neutral_path_transfer {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    {inside : List ℤ} (hLen : inside.length = middle.length) (hInsideN : inside.Nodup)
    (hInside : ∀ y ∈ inside, y ∉ P.rows.map Prod.snd)
    (hGap : NeutralGap (P.value p) (P.value q) inside) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.newRows.map Prod.snd = inside) ∧
      (Q.restore = {q}) ∧ (Q.newTemporary = ∅) ∧ Q.Transfer [] [] := by
  classical
  have hQInfo := P.temporary_used q hQ
  let L := middle.zip inside
  have hLKey : L.map Prod.fst = middle := List.map_fst_zip hLen.ge
  have hLVals : L.map Prod.snd = inside := List.map_snd_zip hLen.le
  have hPath' : (p :: (middle ++ [q])).IsChain (fun u v => parent v = u) := by
    simpa only [List.cons_append] using hPath
  have hParent {v : V} (hv : v ∈ middle ++ [q]) :
      parent v ∈ P.used ++ middle := by
    have h := parent_mem_path (p :: (middle ++ [q])) hPath'
      (by simpa only [List.tail_cons] using hv)
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · exact List.mem_append_left _ (h.symm ▸ hP)
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (h.symm ▸ hQInfo.1)
  let Q : P.Patch :=
    ⟨L,{q},∅,hLKey.symm ▸ hMiddle,hLVals.symm ▸ hInsideN,
      fun v hv => hFresh v (hLKey ▸ hv),
      fun y hy => hInside y (hLVals ▸ hy),
      Finset.singleton_subset_iff.mpr hQ,
      fun v hv => by
        rw [hLKey]
        exact hParent (List.mem_append_right _ (by simpa using hv)),
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun v hv _ => by
        rw [hLKey]
        exact hParent (List.mem_append_left _ (hLKey ▸ hv))⟩
  have hRestore : Q.restoredChildren = [q] := Q.restoredChildren_singleton rfl
  have hqColour : P.colour q = P.value q := by simp [colour,hQ]
  obtain ⟨_,_,_,hPathColour⟩ := append_path_rows P.rows p q middle inside
    P.keys_nodup hMiddle hLen hFresh hP hQInfo.1 hGap
  change (pathSums ((p :: middle ++ [q]).map Q.apply.value)).Perm
    (P.value q :: inside) at hPathColour
  rw [pathSums_actual_parents _ _ _ hPath] at hPathColour
  simp only [List.cons_append,List.tail_cons] at hPathColour
  have hNow (v : V) (hv : v ∈ q :: middle) :
      Q.apply.colour v = Q.apply.value (parent v)+Q.apply.value v := by
    have hT : v ∉ Q.apply.temporary := by
      rcases List.mem_cons.mp hv with rfl|hv
      · simp [Q,Patch.apply]
      · have hOld := hFresh v hv
        have hTmp : v ∉ P.temporary := fun h => hOld (P.temporary_used v h).1
        simp [Q,Patch.apply,hTmp]
    simp [colour,hT,add_comm]
  have hCols :
      ((q :: middle).map Q.apply.colour).Perm (P.value q :: inside) := by
    have he : (q :: middle).map Q.apply.colour =
      (q :: middle).map (fun v => Q.apply.value (parent v)+Q.apply.value v) :=
      List.map_congr_left hNow
    rw [he]
    exact ((List.perm_append_singleton q middle).symm.map _).trans hPathColour
  have hBalance : Q.Transfer [] [] := by
    simpa only [Patch.Transfer,Patch.support,hRestore,Q,hLKey,hLVals,hqColour,List.cons_append,
      List.nil_append,List.append_nil,List.singleton_append,List.map_cons,List.map_nil]
      using hCols
  exact ⟨Q,hLKey,hLVals,rfl,rfl,hBalance⟩

theorem restore_neutral_path {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    {inside : List ℤ} (hLen : inside.length = middle.length) (hInsideN : inside.Nodup)
    (hInside : ∀ y ∈ inside, y ∉ P.rows.map Prod.snd)
    (hGap : NeutralGap (P.value p) (P.value q) inside)
    {missing : ℤ} (hBalanced : P.Balanced missing) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.newRows.map Prod.snd = inside) ∧
      (Q.restore = {q}) ∧ (Q.newTemporary = ∅) ∧ Q.apply.Balanced missing := by
  obtain ⟨Q,hKeys,hValues,hRestore,hTemp,h⟩ :=
    P.restore_neutral_path_transfer middle hMiddle hFresh hP hQ hPath hLen hInsideN hInside hGap
  exact ⟨Q,hKeys,hValues,hRestore,hTemp,h.balance hBalanced (by rfl)⟩

theorem exists_restore_gap {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hNonzeroP : P.value p ≠ 0) (hNonzeroQ : P.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hLong : 53 ≤ middle.length+1) {missing : ℤ} (hBalanced : P.Balanced missing) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧
      (Q.restore = {q}) ∧ (Q.newTemporary = ∅) ∧ Q.apply.Balanced missing ∧
      ∀ y ∈ Q.newRows.map Prod.snd,
        |y| ≤ 140000 *
          ((((P.rows.map Prod.snd).toFinset.card+middle.length+1+1) : ℕ) : ℤ) +
          6*(|P.value p|+|P.value q|) := by
  let S := (P.rows.map Prod.snd).toFinset
  have hQInfo := P.temporary_used q hQ
  have hZero : 0 ∈ S := List.mem_toFinset.mpr (by
    simpa only [P.root_value] using P.value_mem_rows P.root_used)
  obtain ⟨inside,hLength,hInsideN,hInside,hGap⟩ := exists_long_neutral_gap S hLong hZero
    (List.mem_toFinset.mpr (P.value_mem_rows hP))
    (List.mem_toFinset.mpr (P.value_mem_rows hQInfo.1)) hNonzeroP hNonzeroQ
  have hLen : inside.length = middle.length := by omega
  obtain ⟨Q,hKey,hVal,hRestore,hTemp,hB⟩ :=
    P.restore_neutral_path middle hMiddle hFresh hP hQ hPath hLen hInsideN
      (fun y hy h => (hInside y hy).1 (List.mem_toFinset.mpr h)) hGap hBalanced
  exact ⟨Q,hKey,hRestore,hTemp,hB,fun y hy => (hInside y (hVal ▸ hy)).2⟩

theorem exists_restore_short_gap_transfer {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hNonzeroP : P.value p ≠ 0) (hNonzeroQ : P.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hShort : middle.length = 10) (protect : Finset ℤ) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.restore = {q}) ∧
      (Q.newTemporary = ∅) ∧ Q.Transfer [] [] ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ∉ protect ∧
        |y| ≤ 5*((20*(10+(P.rows.map Prod.snd).toFinset.card+protect.card)+1 : ℕ) : ℤ) +
          6*(|P.value p|+|P.value q|) := by
  let S := (P.rows.map Prod.snd).toFinset ∪ protect
  let N := 20*(10+(P.rows.map Prod.snd).toFinset.card+protect.card)+1
  have hS : S.card ≤ (P.rows.map Prod.snd).toFinset.card+protect.card := Finset.card_union_le _ _
  let choices := Finset.Icc 1 (N:ℤ)
  have hCard : choices.card = N := positive_interval_card _
  obtain ⟨w,hw,hN,hSafe,hGap⟩ := exists_neutral_bridge (P.value p) (P.value q) hNonzeroP hNonzeroQ
    S choices (by rw [hCard]; dsimp [N]; omega)
  have hW : |w| ≤ (N:ℤ) := by
    have hh := Finset.mem_Icc.mp hw
    rw [abs_of_pos (by omega : 0 < w)]
    exact hh.2
  have hPBound : |P.value p| ≤ |P.value p|+|P.value q| := le_add_of_nonneg_right (abs_nonneg _)
  have hQBound : |P.value q| ≤ |P.value p|+|P.value q| := le_add_of_nonneg_left (abs_nonneg _)
  have hBridge : (bridgeInternal (P.value p) (P.value q) w).length = middle.length := hShort.symm
  obtain ⟨Q,hKey,hVal,hRestore,hTemp,hB⟩ :=
    P.restore_neutral_path_transfer middle hMiddle hFresh hP hQ hPath hBridge hN
      (fun y hy h => hSafe y hy (Finset.mem_union_left _ (List.mem_toFinset.mpr h))) hGap
  exact ⟨Q,hKey,hRestore,hTemp,hB,fun y hy =>
    ⟨fun h => hSafe y (hVal ▸ hy) (Finset.mem_union_right _ h),
      bridge_internal_abs_le hPBound hQBound hW (hVal ▸ hy)⟩⟩

theorem exists_restore_short_gap {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hNonzeroP : P.value p ≠ 0) (hNonzeroQ : P.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hShort : middle.length = 10) (protect : Finset ℤ)
    {missing : ℤ} (hBalanced : P.Balanced missing) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.restore = {q}) ∧
      (Q.newTemporary = ∅) ∧ Q.apply.Balanced missing ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ∉ protect ∧
        |y| ≤ 5*((20*(10+(P.rows.map Prod.snd).toFinset.card+protect.card)+1 : ℕ) : ℤ) +
          6*(|P.value p|+|P.value q|) := by
  obtain ⟨Q,hKeys,hRestore,hTemp,h,hBounds⟩ := P.exists_restore_short_gap_transfer middle
    hMiddle hFresh hP hQ hNonzeroP hNonzeroQ hPath hShort protect
  exact ⟨Q,hKeys,hRestore,hTemp,h.balance hBalanced (by rfl),hBounds⟩

end PartialRows

end Lax902677Proofs.Compact

end
