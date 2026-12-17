import Lax902677Proofs.Core.AffineChoices
import Lax902677Proofs.Core.BridgeChain

/-! ## Side Paths -/

section

/-! The neutral gadget on three paths whose first internal vertices have the
same positive number of children. -/

namespace Lax902677Proofs.Compact

namespace SidePaths

def r (a b : ℤ) : Fin 3 → ℤ := ![a,b,-a-b]

def p (a b : ℤ) (i : Fin 3) : ℤ := r a b (i+1)-2*r a b i

def q (c : ℕ) (a b : ℤ) (i : Fin 3) : ℤ := (c : ℤ)*r a b i

def u (a b x : ℤ) : Fin 3 → ℤ := ![-x,-x+p a b 0,-x+p a b 0+p a b 1]

def y (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) : ℤ :=
  q c a b i-(j : ℤ)*u a b x i

theorem u_advance (a b x : ℤ) (i : Fin 3) :
    u a b x i+p a b i = u a b x (i+1) := by
  fin_cases i <;> simp [u,p,r] <;> ring

theorem y_child_colour (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) :
    u a b x i+y c a b x i (j+1) = y c a b x i j := by
  simp only [y,Nat.cast_add,Nat.cast_one]
  ring

@[simp] theorem y_zero (c : ℕ) (a b x : ℤ) (i : Fin 3) :
    y c a b x i 0 = q c a b i := by simp [y]

theorem y_last_colour (c : ℕ) (a b x : ℤ) (i : Fin 3) :
    y c a b x i c+q c a b i = y c a b x (i+1) c := by
  simp only [y,q,← u_advance,p]
  ring

theorem u_affine (a b x : ℤ) (i : Fin 3) :
    u a b x i = -x+u a b 0 i := by
  fin_cases i <;> simp [u] <;> ring

theorem y_affine (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) :
    y c a b x i j = (j : ℤ)*x+y c a b 0 i j := by
  rw [y,u_affine,y]
  ring

theorem y_offset_difference (c : ℕ) (a b x : ℤ) (i : Fin 3) (j : ℕ) :
    y c a b x (i+1) j-y c a b x i j =
      ((c : ℤ)-j)*r a b (i+1)+(2*(j : ℤ)-c)*r a b i := by
  simp only [y,q,← u_advance,p]
  ring

def childLabels (c : ℕ) (a b x : ℤ) (i : Fin 3) : List ℤ :=
  (List.range c).map (fun j => y c a b x i (j+1))

def childColours (c : ℕ) (a b x : ℤ) (i : Fin 3) : List ℤ :=
  (List.range c).map (fun j => u a b x i+y c a b x i (j+1))

private theorem child_balance (c : ℕ) (a b x : ℤ) (i : Fin 3) :
    childColours c a b x i ++ [y c a b x i c] =
      q c a b i :: childLabels c a b x i := by
  simp only [childColours,childLabels,y_child_colour]
  change (List.range c).map (y c a b x i) ++ [c].map (y c a b x i) =
    q c a b i :: (List.range c).map (fun j => y c a b x i (j+1))
  rw [← List.map_append,← List.range_succ]
  rw [List.range_succ_eq_map]
  simp [Function.comp_def]

def threeLists {A : Type*} (L : Fin 3 → List A) : List A := L 0 ++ L 1 ++ L 2

/-- The incoming colours replace all three temporary lower-end colours and
otherwise permute the new labels on the paths and their immediate children. -/
theorem neutral (c : ℕ) (a b x : ℤ) :
    (threeLists (fun i => [p a b i+u a b x i] ++ childColours c a b x i ++
        [y c a b x i c+q c a b i])).Perm
      (threeLists (fun i => u a b x i :: q c a b i :: childLabels c a b x i)) := by
  classical
  apply List.perm_iff_count.mpr
  intro z
  have h (i : Fin 3) := congrArg (List.count z) (child_balance c a b x i)
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [threeLists,add_comm (p a b _),u_advance,y_last_colour,List.count_append,
    List.count_cons,List.count_nil] at h₀ h₁ h₂ ⊢
  have n₀ : (0 : Fin 3)+1 = 1 := by decide
  have n₁ : (1 : Fin 3)+1 = 2 := by decide
  have n₂ : (2 : Fin 3)+1 = 0 := by decide
  simp only [n₀,n₁,n₂] at h₀ h₁ h₂ ⊢
  omega

end SidePaths

end Lax902677Proofs.Compact

end

/-! ## Side Endpoints -/

section

/-! Choose the six endpoints of a side-path gadget and separate equal
slopes before the closing parameter is selected. -/

namespace Lax902677Proofs.Compact.SidePaths

open scoped BigOperators

def endpointCoeffs (c : ℕ) : Fin 6 → ℤ × ℤ :=
  ![(-2,1),(-1,-3),(3,2),((c:ℤ),0),(0,(c:ℤ)),(-(c:ℤ),-(c:ℤ))]

def endpoint (c : ℕ) (i : Fin 6) : AffineForm (Fin 2) ℤ :=
  ⟨![(endpointCoeffs c i).1,(endpointCoeffs c i).2],0⟩

theorem endpoint_injective {c : ℕ} (hc : 0 < c) : Function.Injective (endpoint c) := by
  intro i j h
  have hx := congrArg (fun f : AffineForm (Fin 2) ℤ => f.coeff 0) h
  have hy := congrArg (fun f : AffineForm (Fin 2) ℤ => f.coeff 1) h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals exfalso
  all_goals norm_num [endpoint,endpointCoeffs] at hx <;> norm_num [endpoint,endpointCoeffs] at hy
  all_goals omega

theorem endpoint_nonconstant {c : ℕ} (hc : 0 < c) (i : Fin 6) :
    (endpoint c i).coeff ≠ fun _ => 0 := by
  intro h
  have hx := congrFun h 0
  have hy := congrFun h 1
  fin_cases i <;> norm_num [endpoint,endpointCoeffs] at hx <;> norm_num [endpoint,endpointCoeffs] at hy
  all_goals omega

def endpoints (c : ℕ) (a b : ℤ) : Fin 6 → ℤ :=
  ![p a b 0,p a b 1,p a b 2,q c a b 0,q c a b 1,q c a b 2]

theorem endpoint_eval (c : ℕ) (i : Fin 6) (a b : ℤ) :
    (endpoint c i).eval ![a,b] = endpoints c a b i := by
  fin_cases i <;> simp [endpoint,endpointCoeffs,endpoints,AffineForm.eval,Fin.sum_univ_two,p,q,r] <;> ring

def offsetTest (c : ℕ) (i : Fin 3) (j : ℕ) (a b : ℤ) : ℤ :=
  ((c:ℤ)-j)*r a b (i+1)+(2*(j:ℤ)-c)*r a b i

def offsetForm (c : ℕ) (i : Fin 3) (j : ℕ) : AffineForm (Fin 2) ℤ :=
  ⟨![offsetTest c i j 1 0,offsetTest c i j 0 1],0⟩

theorem offsetForm_eval (c : ℕ) (i : Fin 3) (j : ℕ) (a b : ℤ) :
    (offsetForm c i j).eval ![a,b] = offsetTest c i j a b := by
  fin_cases i <;> simp [offsetForm,offsetTest,AffineForm.eval,Fin.sum_univ_two,r] <;> ring

theorem offsetForm_nonconstant {c j : ℕ} (i : Fin 3) (hj : 0 < j) :
    (offsetForm c i j).coeff ≠ fun _ => 0 := by
  intro h
  have hx := congrFun h 0
  have hy := congrFun h 1
  fin_cases i <;> simp [offsetForm,offsetTest,r] at hx hy
  all_goals omega

/-- Protect old sites and avoid every collision between labels which share
their slope in the later forest parameter. -/
theorem exists_side_endpoints {c : ℕ} (hc : 0 < c) (S : Finset ℤ) :
    let N := 37+6*S.card+3*c
    ∃ a b : ℤ, 0 < a ∧ a ≤ (N:ℤ) ∧ 0 < b ∧ b ≤ (N:ℤ) ∧
      Function.Injective (endpoints c a b) ∧ (∀ i, endpoints c a b i ∉ S) ∧
      ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j := by
  classical
  let N := 37+6*S.card+3*c
  let Tests := (Fin 6 × Fin 6) ⊕ ((Fin 6 × S) ⊕ (Fin 3 × Fin c))
  let proper : Tests → Prop := Sum.elim (fun t => t.1 ≠ t.2) (fun _ => True)
  let tests : Finset Tests := Finset.univ.filter proper
  let const (x : ℤ) : AffineForm (Fin 2) ℤ := ⟨fun _ => 0,x⟩
  let L : Tests → AffineForm (Fin 2) ℤ :=
    Sum.elim (fun t => endpoint c t.1)
      (Sum.elim (fun t => endpoint c t.1) (fun t => offsetForm c t.1 (t.2.val+1)))
  let R : Tests → AffineForm (Fin 2) ℤ :=
    Sum.elim (fun t => endpoint c t.2)
      (Sum.elim (fun t => const t.2.val) (fun _ => const 0))
  have hCard : tests.card < N := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset Tests)) proper
    simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Tests] at h
    dsimp [tests,N] at *
    omega
  have hDifferent : ∀ test ∈ tests, L test ≠ R test := by
    rintro (⟨i,j⟩|⟨i,z⟩|⟨i,j⟩) hTest e
    · exact (Finset.mem_filter.mp hTest).2 (endpoint_injective hc e)
    · exact endpoint_nonconstant hc i (congrArg AffineForm.coeff e)
    · exact offsetForm_nonconstant i (by omega : 0 < j.val+1) (congrArg AffineForm.coeff e)
  obtain ⟨v,hBounds,hDistinct⟩ := exists_avoiding_affine_equalities tests
    (fun _ => Finset.Icc 1 (N:ℤ)) L R hDifferent (fun x => by
      rw [positive_interval_card]
      exact (Finset.card_filter_le _ _).trans_lt hCard)
  let a := v 0
  let b := v 1
  have hV : v = ![a,b] := by funext i; fin_cases i <;> rfl
  have ha := Finset.mem_Icc.mp (hBounds 0)
  have hb := Finset.mem_Icc.mp (hBounds 1)
  refine ⟨a,b,by dsimp [a]; omega,ha.2,by dsimp [b]; omega,hb.2,?_,?_,?_⟩
  · intro i j he
    by_contra hne
    have ht : Sum.inl (i,j) ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
    have h := hDistinct _ ht
    change (endpoint c i).eval v ≠ (endpoint c j).eval v at h
    rw [hV,endpoint_eval,endpoint_eval] at h
    exact h he
  · intro i hz
    let test : Tests := Sum.inr (Sum.inl (i,⟨endpoints c a b i,hz⟩))
    have h := hDistinct test (Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial⟩)
    apply h
    change (endpoint c i).eval v = (const (endpoints c a b i)).eval v
    rw [hV,endpoint_eval]
    simp [const,AffineForm.eval]
  · intro i j hJ hc' he
    let k : Fin c := ⟨j-1,by omega⟩
    let test : Tests := Sum.inr (Sum.inr (i,k))
    have h := hDistinct test (Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial⟩)
    apply h
    change (offsetForm c i (k.val+1)).eval v = (const 0).eval v
    have hk : k.val+1 = j := by dsimp [k]; omega
    rw [hk,hV,offsetForm_eval]
    have hDiff := y_offset_difference c a b 0 i j
    rw [he,sub_self] at hDiff
    simpa [const,AffineForm.eval,offsetTest] using hDiff.symm

end Lax902677Proofs.Compact.SidePaths

end
