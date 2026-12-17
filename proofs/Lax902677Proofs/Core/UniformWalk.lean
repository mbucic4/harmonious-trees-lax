import Lax902677Proofs.Core.BalancedWeights
import Lax902677Proofs.FiniteExpectations

/-! ## Path Conditioning -/

section

/-! Conditioning two uniform-endpoint paths to meet and stay in the live graph. -/

namespace Lax902677Proofs.Compact

open DenseExact Finset
open scoped BigOperators

variable {A B V : Type*} [Fintype A] [Fintype B] [DecidableEq V]

theorem restricted_expect_formula (μ : FiniteLaw A) (E : A → Prop) [DecidablePred E]
    (hE : 0 < μ.probability E) (f : A → ℝ) :
    (μ.restrict E hE).expect (fun a => f a.val) =
      μ.expect (fun a => if E a then f a else 0) / μ.probability E := by
  unfold FiniteLaw.expect
  simp only [FiniteLaw.restrict, div_mul_eq_mul_div, ← sum_div, mul_ite, mul_zero, ← sum_filter]
  exact congrArg (fun x : ℝ => x / μ.probability E)
    (sum_subtype (univ.filter E) (fun a => by simp) (fun a => μ.weight a * f a)).symm

private theorem paired_restrict_expect_le (μ : FiniteLaw A) (ν : FiniteLaw B)
    (E : A × B → Prop) [DecidablePred E] (hE : 0 < (μ.pair ν).probability E)
    (F : A × B → Prop) [DecidablePred F] (hEF : ∀ a, E a → F a)
    (f : A × B → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ((μ.pair ν).restrict E hE).expect (fun a => f a.val) ≤
      (μ.pair ν).expect (fun a => if F a then f a else 0) / (μ.pair ν).probability E := by
  rw [restricted_expect_formula]
  apply div_le_div_of_nonneg_right _ hE.le
  apply FiniteLaw.expect_le
  intro a
  by_cases h : E a
  · simp [h, hEF a h]
  · split_ifs <;> simp_all

omit [DecidableEq V] in
private theorem pair_event_with_uniform_right (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (P : A → Prop) (c : ℝ)
    (hUniform : ∀ z, ν.probability (fun b => v b = z) = c) :
    (μ.pair ν).probability (fun p => u p.1 = v p.2 ∧ P p.1) = c * μ.probability P := by
  classical
  rw [FiniteLaw.pair_probability, FiniteLaw.probability, mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases ha : P a
  · have hPr : ν.probability (fun b => u a = v b ∧ P a) = c := by
      simpa only [ha, and_true, eq_comm] using hUniform (u a)
    rw [hPr, if_pos ha, mul_comm]
  · have hPr : ν.probability (fun b => u a = v b ∧ P a) = 0 := by
      simp [FiniteLaw.probability, ha]
    simp only [hPr, if_neg ha, mul_zero]

private theorem pair_expect_with_uniform_right (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (f : A → ℝ) (c : ℝ)
    (hUniform : ∀ z, ν.probability (fun b => v b = z) = c) :
    (μ.pair ν).expect (fun p => if u p.1 = v p.2 then f p.1 else 0) = c * μ.expect f := by
  classical
  rw [FiniteLaw.expect_pair, show μ.expect f = ∑ a, μ.weight a * f a from rfl, mul_sum]
  apply sum_congr rfl
  intro a _
  have hInner : ν.expect (fun b => if u a = v b then f a else 0) =
      ν.probability (fun b => v b = u a) * f a := by
    rw [FiniteLaw.expect, FiniteLaw.probability, sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases h : v b = u a
    · simp only [if_pos h, if_pos h.symm]
    · simp only [if_neg h, if_neg (Ne.symm h), mul_zero, zero_mul]
  change μ.weight a * ν.expect (fun b => if u a = v b then f a else 0) = _
  rw [hInner, hUniform]
  ring

private theorem pair_expect_swap (μ : FiniteLaw A) (ν : FiniteLaw B) (f : A × B → ℝ) :
    (μ.pair ν).expect f = (ν.pair μ).expect (fun p => f (p.2, p.1)) := by
  rw [μ.expect_pair ν f, ν.expect_pair μ (fun p => f (p.2, p.1))]
  simp only [FiniteLaw.expect, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun b _ => sum_congr rfl (fun a _ => by ring))

def JoinedPaths (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop) (p : A × B) : Prop :=
  u p.1 = v p.2 ∧ liveA p.1 ∧ liveB p.2

instance (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop)
    [DecidablePred liveA] [DecidablePred liveB] : DecidablePred (JoinedPaths u v liveA liveB) :=
  fun p => inferInstanceAs (Decidable (u p.1 = v p.2 ∧ liveA p.1 ∧ liveB p.2))

omit [DecidableEq V] in
private theorem joined_paths_probability_ge (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop)
    {c : ℝ} (hc : 0 ≤ c)
    (hUniformA : ∀ z, μ.probability (fun a => u a = z) = c)
    (hUniformB : ∀ z, ν.probability (fun b => v b = z) = c)
    (hBadA : μ.probability (fun a => ¬liveA a) ≤ 1 / 4)
    (hBadB : ν.probability (fun b => ¬liveB b) ≤ 1 / 4) :
    c / 2 ≤ (μ.pair ν).probability (JoinedPaths u v liveA liveB) := by
  let meet (p : A × B) := u p.1 = v p.2
  let good := JoinedPaths u v liveA liveB
  let badA (p : A × B) := meet p ∧ ¬liveA p.1
  let badB (p : A × B) := meet p ∧ ¬liveB p.2
  let pair := μ.pair ν
  have hMeet : pair.probability meet = c := by
    simpa only [and_true, FiniteLaw.probability_true, mul_one] using
      pair_event_with_uniform_right μ ν u v (fun _ => True) c hUniformB
  have h₁ : pair.probability badA = c * μ.probability (fun a => ¬liveA a) :=
    pair_event_with_uniform_right μ ν u v (fun a => ¬liveA a) c hUniformB
  have h₂ : pair.probability badB = c * ν.probability (fun b => ¬liveB b) := by
    change (μ.pair ν).probability badB = _
    rw [FiniteLaw.pair_swap_probability μ ν]
    have hf : (fun x : B × A => badB x.swap) = fun x => v x.1 = u x.2 ∧ ¬liveB x.1 := by
      funext x
      exact propext (and_congr_left (fun _ => eq_comm))
    rw [hf]
    exact pair_event_with_uniform_right ν μ v u (fun b => ¬liveB b) c hUniformA
  have hCover : pair.probability meet ≤ pair.probability good + pair.probability badA + pair.probability badB := by
    calc
      _ ≤ pair.probability (fun p => (good p ∨ badA p) ∨ badB p) := by
        apply FiniteLaw.probability_mono
        intro p hp
        by_cases ha : liveA p.1
        · by_cases hb : liveB p.2
          · exact Or.inl (Or.inl ⟨hp, ha, hb⟩)
          · exact Or.inr ⟨hp, hb⟩
        · exact Or.inl (Or.inr ⟨hp, ha⟩)
      _ ≤ _ := (pair.probability_or_le (fun p => good p ∨ badA p) badB).trans
        (add_le_add (pair.probability_or_le good badA) le_rfl)
  rw [hMeet, h₁, h₂] at hCover
  change c / 2 ≤ pair.probability good
  have ha := mul_le_mul_of_nonneg_left hBadA hc
  have hb := mul_le_mul_of_nonneg_left hBadB hc
  linarith

/-- A pair of independent paths with uniform endpoints can be conditioned to
meet and avoid deletions, at a factor of at most two in each marginal load. -/
theorem exists_joined_path_law (μ : FiniteLaw A) (ν : FiniteLaw B)
    (u : A → V) (v : B → V) (liveA : A → Prop) (liveB : B → Prop)
    [DecidablePred liveA] [DecidablePred liveB]
    {c : ℝ} (hc : 0 < c)
    (hUniformA : ∀ z, μ.probability (fun a => u a = z) = c)
    (hUniformB : ∀ z, ν.probability (fun b => v b = z) = c)
    (hBadA : μ.probability (fun a => ¬liveA a) ≤ 1 / 4)
    (hBadB : ν.probability (fun b => ¬liveB b) ≤ 1 / 4) :
    ∃ law : FiniteLaw {p // JoinedPaths u v liveA liveB p},
      (∀ f : A → ℝ, (∀ a, 0 ≤ f a) → law.expect (fun p => f p.val.1) ≤ 2 * μ.expect f) ∧
      (∀ g : B → ℝ, (∀ b, 0 ≤ g b) → law.expect (fun p => g p.val.2) ≤ 2 * ν.expect g) := by
  let meet (p : A × B) := u p.1 = v p.2
  let good := JoinedPaths u v liveA liveB
  let pair := μ.pair ν
  have hGood : c / 2 ≤ pair.probability good :=
    joined_paths_probability_ge μ ν u v liveA liveB hc.le hUniformA hUniformB hBadA hBadB
  have hPos : 0 < pair.probability good := (half_pos hc).trans_le hGood
  have hDivide (x : ℝ) (hx : 0 ≤ x) : c * x / pair.probability good ≤ 2 * x := by
    apply (div_le_iff₀ hPos).mpr
    have h := mul_le_mul_of_nonneg_right hGood (show 0 ≤ 2 * x by positivity)
    linarith
  let law := pair.restrict good hPos
  refine ⟨law, ?_, ?_⟩
  · intro f hf
    have hBound := paired_restrict_expect_le μ ν good hPos meet (fun p hp => hp.1) (fun p => f p.1)
      (fun p => hf p.1)
    have hMass := pair_expect_with_uniform_right μ ν u v f c hUniformB
    change pair.expect (fun p => if meet p then f p.1 else 0) = _ at hMass
    rw [hMass] at hBound
    exact hBound.trans (hDivide _ (by simpa using μ.expect_le hf))
  · intro g hg
    have hBound := paired_restrict_expect_le μ ν good hPos meet (fun p hp => hp.1) (fun p => g p.2)
      (fun p => hg p.2)
    have hMass : pair.expect (fun p => if meet p then g p.2 else 0) = c * ν.expect g := by
      change (μ.pair ν).expect _ = _
      rw [pair_expect_swap μ ν]
      have hf : (fun x : B × A => if meet (x.2, x.1) then g x.1 else 0) =
          (fun x : B × A => if v x.1 = u x.2 then g x.1 else 0) := by
        funext x
        change (if u x.2 = v x.1 then _ else _) = _
        by_cases hx : u x.2 = v x.1
        · simp only [if_pos hx, if_pos hx.symm]
        · simp only [if_neg hx, if_neg (Ne.symm hx)]
      rw [hf]
      exact pair_expect_with_uniform_right ν μ v u g c hUniformA
    rw [hMass] at hBound
    exact hBound.trans (hDivide _ (by simpa using ν.expect_le hg))

end Lax902677Proofs.Compact

end

/-! ## Joined Walk -/

section

/-! Joining two raw palette walks while retaining their expected load bounds. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles DenseExact

variable {G I : Type*}

def reverseEdge : Edge I G → Edge I G
  | .positive i x y => .negative i x y
  | .negative i x y => .positive i x y

def reverseWalk (path : List (Edge I G)) : List (Edge I G) := path.reverse.map reverseEdge

@[simp] theorem reverseEdge_source (e : Edge I G) : (reverseEdge e).source = e.target := by
  cases e <;> rfl

@[simp] theorem reverseEdge_target (e : Edge I G) : (reverseEdge e).target = e.source := by
  cases e <;> rfl

theorem reverseWalk_traces (path : List (Edge I G)) {start finish : Sum G G}
    (hPath : Traces Edge.source Edge.target path start finish) :
    Traces Edge.source Edge.target (reverseWalk path) finish start := by
  induction path generalizing start with
  | nil => exact hPath.symm
  | cons e es ih =>
    change start = e.source ∧ Traces Edge.source Edge.target es e.target finish at hPath
    have hStep : Traces Edge.source Edge.target [reverseEdge e] e.target start := by
      change e.target = (reverseEdge e).source ∧ (reverseEdge e).target = start
      simp [hPath.1]
    simp only [reverseWalk, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact (tracesAppend _ _ _ _ _ _).mpr ⟨e.target, ih hPath.2, hStep⟩

theorem reverseEdge_valid [AddCommGroup G] (shift : I → G) (e : Edge I G) :
    (reverseEdge e).valid shift ↔ e.valid shift := by
  cases e <;> rfl

theorem reverseEdge_live (rows columns : Finset G) (e : Edge I G) :
    isLiveEdge rows columns (reverseEdge e) ↔ isLiveEdge rows columns e := by
  cases e <;> rfl

variable [DecidableEq G] [DecidableEq I]

theorem pathLoad_append (a b : List (Edge I G)) (i : I) (x : G) :
    pathLoad (a ++ b) i x = pathLoad a i x + pathLoad b i x := by
  simp only [pathLoad, List.map_append, List.sum_append]

theorem pathLoad_reverseWalk (a : List (Edge I G)) (i : I) (x : G) :
    pathLoad (reverseWalk a) i x = pathLoad a i x := by
  have hEdge (e : Edge I G) : |edgeContribution i x (reverseEdge e)| = |edgeContribution i x e| := by
    cases e <;> simp only [reverseEdge, edgeContribution] <;> split_ifs <;> norm_num
  simp only [pathLoad, reverseWalk, List.map_map, Function.comp_def, hEdge]
  rw [List.map_reverse, List.sum_reverse]

theorem pathLoad_nonneg (a : List (Edge I G)) (i : I) (x : G) : 0 ≤ pathLoad a i x := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
  exact abs_nonneg _

section Join

variable [AddCommGroup G]
variable {A B : Type*} [Fintype A] [Fintype B]

def joinWalk (a : A → List (Edge I G)) (b : B → List (Edge I G)) (p : A × B) : List (Edge I G) :=
  a p.1 ++ reverseWalk (b p.2)

theorem exists_joined_live_walk (shift : I → G) (rows columns : Finset G)
    (a : A → List (Edge I G)) (b : B → List (Edge I G)) (start target : Sum G G)
    (side : G → Sum G G) (u : A → G) (v : B → G) (μ : FiniteLaw A) (ν : FiniteLaw B)
    (hATrace : ∀ p, Traces Edge.source Edge.target (a p) start (side (u p)))
    (hBTrace : ∀ p, Traces Edge.source Edge.target (b p) target (side (v p)))
    (hAValid : ∀ p e, e ∈ a p → e.valid shift) (hBValid : ∀ p e, e ∈ b p → e.valid shift)
    {lenA lenB : ℕ} (hALen : ∀ p, (a p).length ≤ lenA) (hBLen : ∀ p, (b p).length ≤ lenB)
    {c : ℝ} (hc : 0 < c)
    (hUniformA : ∀ z, μ.probability (fun p => u p = z) = c)
    (hUniformB : ∀ z, ν.probability (fun p => v p = z) = c)
    (hBadA : μ.probability (fun p => ¬ ∀ e ∈ a p, isLiveEdge rows columns e) ≤ 1 / 4)
    (hBadB : ν.probability (fun p => ¬ ∀ e ∈ b p, isLiveEdge rows columns e) ≤ 1 / 4) :
    let liveA (p : A) := ∀ e ∈ a p, isLiveEdge rows columns e
    let liveB (p : B) := ∀ e ∈ b p, isLiveEdge rows columns e
    let Samples := {p // JoinedPaths u v liveA liveB p}
    ∃ (samplesFinite : Fintype Samples) (law : @FiniteLaw Samples samplesFinite),
      (∀ p : Samples, Traces Edge.source Edge.target (joinWalk a b p.val) start target ∧
        (∀ e ∈ joinWalk a b p.val, e.valid shift ∧ isLiveEdge rows columns e) ∧
        (joinWalk a b p.val).length ≤ lenA + lenB) ∧
      ∀ i x, @FiniteLaw.expect Samples samplesFinite law (fun p => pathLoad (joinWalk a b p.val) i x) ≤
        2 * (μ.expect (fun p => pathLoad (a p) i x) + ν.expect (fun p => pathLoad (b p) i x)) := by
  classical
  let liveA (p : A) := ∀ e ∈ a p, isLiveEdge rows columns e
  let liveB (p : B) := ∀ e ∈ b p, isLiveEdge rows columns e
  let Samples := {p // JoinedPaths u v liveA liveB p}
  change ∃ (samplesFinite : Fintype Samples) (law : @FiniteLaw Samples samplesFinite), _
  obtain ⟨law, hLeft, hRight⟩ := exists_joined_path_law μ ν u v liveA liveB hc hUniformA hUniformB hBadA hBadB
  refine ⟨_, law, ?_, ?_⟩
  · intro p
    have hLeftPath := hATrace p.val.1
    have hRightPath := reverseWalk_traces _ (hBTrace p.val.2)
    refine ⟨(tracesAppend _ _ _ _ _ _).mpr ⟨side (u p.val.1), hLeftPath, ?_⟩, ?_, ?_⟩
    · rw [p.property.1]
      exact hRightPath
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact ⟨hAValid _ _ he, p.property.2.1 e he⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
        have hf' : f ∈ b p.val.2 := List.mem_reverse.mp hf
        exact ⟨(reverseEdge_valid shift f).mpr (hBValid p.val.2 f hf'),
          (reverseEdge_live rows columns f).mpr (p.property.2.2 f hf')⟩
    · simp only [joinWalk, List.length_append, reverseWalk, List.length_map, List.length_reverse]
      exact Nat.add_le_add (hALen _) (hBLen _)
  · intro i x
    simp_rw [joinWalk, pathLoad_append, pathLoad_reverseWalk]
    rw [FiniteLaw.expect_add]
    have ha := hLeft (fun p => pathLoad (a p) i x) (fun _ => pathLoad_nonneg _ _ _)
    have hb := hRight (fun p => pathLoad (b p) i x) (fun _ => pathLoad_nonneg _ _ _)
    linarith

end Join

end Lax902677Proofs.Compact

end

/-! ## Path Mixture -/

section

/-! First choose a live destination, then sample a pair of walks that meet. -/

namespace Lax902677Proofs.Compact

open Finset DenseExact

variable {V : Type*} [Fintype V] {Outcome : V → Type*} [∀ v, Fintype (Outcome v)]

noncomputable def dependentLaw (dest : FiniteLaw V) (choose : ∀ v, FiniteLaw (Outcome v)) :
    FiniteLaw (Σ v, Outcome v) where
  weight p := dest.weight p.1 * (choose p.1).weight p.2
  nonnegative p := mul_nonneg (dest.nonnegative p.1) ((choose p.1).nonnegative p.2)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum]
    calc
      _ = ∑ v, dest.weight v := sum_congr rfl (fun v _ => by rw [(choose v).total, mul_one])
      _ = _ := dest.total

theorem expect_dependentLaw (dest : FiniteLaw V) (choose : ∀ v, FiniteLaw (Outcome v))
    (f : (Σ v, Outcome v) → ℝ) :
    (dependentLaw dest choose).expect f = dest.expect (fun v => (choose v).expect (fun p => f ⟨v, p⟩)) := by
  unfold FiniteLaw.expect
  rw [Fintype.sum_sigma]
  simp only [dependentLaw, mul_sum, mul_assoc]

theorem probability_dependentLaw_destination (dest : FiniteLaw V) (choose : ∀ v, FiniteLaw (Outcome v))
    (test : V → Prop) : (dependentLaw dest choose).probability (fun p => test p.1) = dest.probability test := by
  classical
  unfold FiniteLaw.probability
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro v _
  by_cases h : test v
  · simp only [h, ite_true, dependentLaw, ← mul_sum]
    rw [(choose v).total, mul_one]
  · simp only [h, ite_false, sum_const_zero]

/-- Uniform mixing preserves the per-start forward cost and assigns the mean
of the reverse costs to that start. -/
theorem uniform_destination_cost_le [Nonempty V] (choose : ∀ v, FiniteLaw (Outcome v))
    (f : (Σ v, Outcome v) → ℝ) (forward : ℝ) (reverse : V → ℝ)
    (hCost : ∀ v, (choose v).expect (fun p => f ⟨v, p⟩) ≤ 2 * (forward + reverse v)) :
    (dependentLaw (FiniteLaw.uniform V) choose).expect f ≤
      2 * (forward + (∑ v, reverse v) / (Fintype.card V : ℝ)) := by
  rw [expect_dependentLaw]
  apply ((FiniteLaw.uniform V).expect_le hCost).trans_eq
  rw [FiniteLaw.expect_mul_left, FiniteLaw.expect_add, FiniteLaw.expect_const]
  have h : (FiniteLaw.uniform V).expect reverse = (∑ v, reverse v) / (Fintype.card V : ℝ) := by
    simp only [FiniteLaw.expect, FiniteLaw.uniform, div_eq_mul_inv, mul_comm, sum_mul]
  rw [h]

variable {U : Type*} [Fintype U]

/-- Summing the joined costs against arbitrary source masses charges the
reverse costs against the source mass spread uniformly over the live side. -/
theorem joined_cost_with_source_mass (mass forward joinedCost : U → ℝ) (reverse : V → ℝ)
    (hMass : ∀ x, 0 ≤ mass x)
    (hCost : ∀ x, joinedCost x ≤ 2 * (forward x + (∑ v, reverse v) / (Fintype.card V : ℝ))) :
    (∑ x, mass x * joinedCost x) ≤
      2 * ((∑ x, mass x * forward x) + ((∑ x, mass x) / (Fintype.card V : ℝ)) * ∑ v, reverse v) := by
  have hPoint (x : U) := mul_le_mul_of_nonneg_left (hCost x) (hMass x)
  apply (sum_le_sum (fun x (_ : x ∈ univ) => hPoint x)).trans_eq
  simp only [mul_left_comm (mass _), mul_add, ← mul_sum, sum_add_distrib, ← sum_mul]
  ring

end Lax902677Proofs.Compact

end

/-! ## Uniform Walk -/

section

/-! A walk from a live start to a uniform live destination on the same side. -/

namespace Lax902677Proofs.Compact

open Finset CycleTrades WalkCycles DenseExact

universe u v w

variable {G : Type*} {I : Type*} {V : Type u}
variable [AddCommGroup G] [DecidableEq G] [DecidableEq I] [Fintype V]

structure UniformLiveWalk (shift : I → G) (rows columns : Finset G)
    (start : V → Sum G G) (s : V) (lengthBound : ℕ) where
  Sample : Type w
  finite : Fintype Sample
  law : @FiniteLaw Sample finite
  dest : Sample → V
  path : Sample → List (Edge I G)
  traces : ∀ p, Traces Edge.source Edge.target (path p) (start s) (start (dest p))
  valid : ∀ p e, e ∈ path p → e.valid shift ∧ isLiveEdge rows columns e
  length : ∀ p, (path p).length ≤ lengthBound
  destination : ∀ t, @FiniteLaw.probability Sample finite law (fun p => dest p = t) =
    1 / (Fintype.card V : ℝ)

variable {A : Type v} [Fintype A]

theorem exists_uniform_live_walk [Nonempty V] (shift : I → G) (rows columns : Finset G)
    (start : V → Sum G G) (side : G → Sum G G) (s : V)
    (raw : V → A → List (Edge I G)) (finish : V → A → G) (law : V → FiniteLaw A)
    (hTrace : ∀ v p, Traces Edge.source Edge.target (raw v p) (start v) (side (finish v p)))
    (hValid : ∀ v p e, e ∈ raw v p → e.valid shift)
    {len : ℕ} (hLen : ∀ v p, (raw v p).length ≤ len) {c : ℝ} (hc : 0 < c)
    (hUniform : ∀ v x, (law v).probability (fun p => finish v p = x) = c)
    (hBad : ∀ v, (law v).probability (fun p => ¬ ∀ e ∈ raw v p, isLiveEdge rows columns e) ≤ 1 / 4) :
    ∃ P : UniformLiveWalk.{u, max u v} shift rows columns start s (len + len),
      ∀ i x, @FiniteLaw.expect P.Sample P.finite P.law (fun p => pathLoad (P.path p) i x) ≤
        2 * ((law s).expect (fun p => pathLoad (raw s p) i x) +
          (∑ t, (law t).expect (fun p => pathLoad (raw t p) i x)) / (Fintype.card V : ℝ)) := by
  classical
  let live (v : V) (p : A) := ∀ e ∈ raw v p, isLiveEdge rows columns e
  let Outcome (t : V) := {p // JoinedPaths (finish s) (finish t) (live s) (live t) p}
  have hJoin (t : V) := exists_joined_live_walk shift rows columns (raw s) (raw t) (start s) (start t)
    side (finish s) (finish t) (law s) (law t) (hTrace s) (hTrace t) (hValid s) (hValid t)
    (hLen s) (hLen t) hc (hUniform s) (hUniform t) (hBad s) (hBad t)
  choose outcomeFinite chooseWalk hWalk hLoad using hJoin
  let _ (t : V) : Fintype (Outcome t) := outcomeFinite t
  let sampler := dependentLaw (FiniteLaw.uniform V) chooseWalk
  let path (p : Σ t, Outcome t) := joinWalk (raw s) (raw p.1) p.2.val
  let P : UniformLiveWalk shift rows columns start s (len + len) := {
    Sample := Σ t, Outcome t
    finite := inferInstance
    law := sampler
    dest := Sigma.fst
    path := path
    traces := fun p => (hWalk p.1 p.2).1
    valid := fun p => (hWalk p.1 p.2).2.1
    length := fun p => (hWalk p.1 p.2).2.2
    destination := by
      intro t
      unfold sampler
      rw [probability_dependentLaw_destination (FiniteLaw.uniform V) chooseWalk (fun x : V => x = t),
        FiniteLaw.probability_atom]
      simp [FiniteLaw.uniform, one_div] }
  refine ⟨P, ?_⟩
  intro i x
  exact uniform_destination_cost_le chooseWalk (fun p => pathLoad (path p) i x)
    ((law s).expect (fun p => pathLoad (raw s p) i x))
    (fun t => (law t).expect (fun p => pathLoad (raw t p) i x)) (fun t => hLoad t i x)

end Lax902677Proofs.Compact

end
