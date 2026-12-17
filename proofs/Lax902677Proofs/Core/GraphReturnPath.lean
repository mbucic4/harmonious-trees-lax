import Lax902677Proofs.Core.CoreForms
import Lax902677Proofs.Core.LeafRoutes
import Lax902677Proofs.Core.ProviderExtensions
import Lax902677Proofs.Core.ProviderSlots
import Lax902677Proofs.Core.ReservoirWalk

/-! ## Earlier Layout -/

section

/-! The extra endpoints are distinct from the actual core's labels and colours,
and the physical walk sites occupy a separate numerical range. -/

namespace Lax902677Proofs.Compact

open RankedAffine

theorem AffineForm.eq_of_eval_eq {Batch : Type*} [DecidableEq Batch] [Fintype Batch]
    {a b : AffineForm Batch ℤ} (h : ∀ values : Batch → ℤ, a.eval values = b.eval values) : a = b := by
  have hConstant : a.constant = b.constant := by simpa [AffineForm.eval] using h (fun _ => 0)
  refine AffineForm.ext (funext fun x => ?_) hConstant
  have hx := h (fun y => if y = x then 1 else 0)
  simp [AffineForm.eval, mul_ite, hConstant] at hx
  exact hx

theorem keyed_layout_forms_injective {Batch Req Old : Type*} [DecidableEq Batch]
    {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q) (hDigits : ∀ b, 3 * Q ≤ |digit b|)
    (old : Old → EarlierSite Batch) (hOld : Function.Injective old) (hValid : ∀ i, (old i).valid Q)
    (site : Req → AffineForm Batch ℤ) (index : Req ↪ Old)
    (hKey : ∀ r, site r = (old (index r)).form digit) : Function.Injective site := by
  intro a b h
  rw [hKey, hKey] at h
  exact index.injective (hOld (EarlierSite.form_injective_on hQ hDigits (hValid _) (hValid _) h))

inductive ExtraSite (Exception Provider Walk : Type*) where
  | exception (x : Exception)
  | provider (x : Provider) (finish : Bool)
  | walk (x : Walk)

def ExtraSite.equiv (Exception Provider Walk : Type*) :
    ExtraSite Exception Provider Walk ≃ Exception ⊕ ((Provider × Bool) ⊕ Walk) where
  toFun
    | .exception x => .inl x
    | .provider x side => .inr (.inl (x, side))
    | .walk x => .inr (.inr x)
  invFun
    | .inl x => .exception x
    | .inr (.inl (x, side)) => .provider x side
    | .inr (.inr x) => .walk x
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | (⟨x, side⟩ | x) <;> rfl

instance {Exception Provider Walk : Type*} [Fintype Exception] [Fintype Provider] [Fintype Walk] :
    Fintype (ExtraSite Exception Provider Walk) := Fintype.ofEquiv _ (ExtraSite.equiv _ _ _).symm

def extraEarlierForm {Batch Exception Provider Walk : Type*} (Q : ℤ) (exceptionLabel : Exception → ℤ)
    (tag : ProviderTags Provider Batch) (parentLabel : Provider → ℤ) (walkSite : Walk → ℤ) :
    ExtraSite Exception Provider Walk → EarlierSite Batch
  | .exception x => .constant (exceptionLabel x - Q)
  | .provider x finish => .provider (tag.batch x) (2 * tag.sign x) (tag.shifted x) (if finish then parentLabel x else 0)
  | .walk x => .constant (walkSite x)

theorem extraEarlier_support {Batch Exception Provider Walk : Type*}
    [DecidableEq Batch] [Fintype Batch] [Fintype Exception] [Fintype Provider] [Fintype Walk]
    (Q : ℤ) (exceptionLabel : Exception → ℤ) (tag : ProviderTags Provider Batch)
    (parentLabel : Provider → ℤ) (walkSite : Walk → ℤ) (digit : Batch → ℤ) (b : Batch) :
    ((Finset.univ : Finset (ExtraSite Exception Provider Walk)).filter
        (fun k => b ∈ ((extraEarlierForm Q exceptionLabel tag parentLabel walkSite k).form digit).support)).card ≤
      2 * (Finset.univ.filter (fun x => tag.batch x = b)).card := by
  classical
  let holders := Finset.univ.filter (fun x => tag.batch x = b)
  let embed : Provider × Bool ↪ ExtraSite Exception Provider Walk :=
    ⟨fun z => .provider z.1 z.2, fun _ _ h => Prod.ext (ExtraSite.provider.inj h).1 (ExtraSite.provider.inj h).2⟩
  let all := (holders ×ˢ (Finset.univ : Finset Bool)).map embed
  have hSub : ((Finset.univ : Finset (ExtraSite Exception Provider Walk)).filter
      (fun k => b ∈ ((extraEarlierForm Q exceptionLabel tag parentLabel walkSite k).form digit).support)) ⊆ all := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    cases k with
    | exception x => simp [extraEarlierForm, EarlierSite.form, AffineForm.mem_support] at h
    | walk x => simp [extraEarlierForm, EarlierSite.form, AffineForm.mem_support] at h
    | provider x s =>
      have hb : b = tag.batch x := by
        by_contra hn
        simp [extraEarlierForm, EarlierSite.form, AffineForm.mem_support, providerForm, singleAxis, hn] at h
      exact Finset.mem_map.mpr ⟨(x, s), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm⟩,
        Finset.mem_univ _⟩, rfl⟩
  have hCard := Finset.card_le_card hSub
  simpa [all, holders, Finset.card_product, Nat.mul_comm] using hCard

theorem old_and_extra_forms {Batch Old Exception Provider Walk : Type*} {Q : ℤ} (hQ : 0 < Q)
    (old : Old → EarlierSite Batch) (hOldInj : Function.Injective old) (hOldValid : ∀ x, (old x).valid Q)
    (hOldConstant : ∀ x z, old x = .constant z → -2 * Q ≤ 10 * z)
    (hOldProvider : ∀ x b s t n, old x = .provider b s t n → s = 1 ∨ s = -1)
    (exceptionLabel : Exception → ℤ) (hExcInj : Function.Injective exceptionLabel)
    (hExc : ∀ x, |10 * exceptionLabel x| ≤ Q ∧ exceptionLabel x ≠ 0)
    (tag : ProviderTags Provider Batch) (hTag : Function.Injective tag.signature)
    (hSign : ∀ x, tag.sign x = 1 ∨ tag.sign x = -1)
    (parentLabel : Provider → ℤ) (hParent : ∀ x, |10 * parentLabel x| ≤ Q ∧ parentLabel x ≠ 0)
    (walkSite : Walk → ℤ) (hWalkInj : Function.Injective walkSite)
    (hWalk : ∀ x, walkSite x ≤ -2 * Q ∨ walkSite x = -Q) :
    let all := Sum.elim old (extraEarlierForm Q exceptionLabel tag parentLabel walkSite)
    Function.Injective all ∧ ∀ x, (all x).valid Q := by
  let extra := extraEarlierForm Q exceptionLabel tag parentLabel walkSite
  have hExtraWalk (x : Exception) (y : Walk) : exceptionLabel x - Q ≠ walkSite y := by
    have h := abs_le.mp (hExc x).1
    have hn := (hExc x).2
    rcases hWalk y with hw | hw <;> omega
  have hExtraInj : Function.Injective extra := by
    intro a b he
    cases a with
    | exception x =>
      cases b with
      | exception y =>
        have h : exceptionLabel x - Q = exceptionLabel y - Q := EarlierSite.constant.inj he
        exact congrArg ExtraSite.exception (hExcInj (by omega))
      | provider y finish => cases he
      | walk y => exact (hExtraWalk x y (EarlierSite.constant.inj he)).elim
    | provider x d =>
      cases b with
      | exception y => cases he
      | provider y e =>
        obtain ⟨hb, hs, ht, hn⟩ := EarlierSite.provider.inj he
        have hSignEq : tag.sign x = tag.sign y := by omega
        have h := hTag (Prod.ext hb (Prod.ext hSignEq ht))
        subst y
        apply congrArg (ExtraSite.provider x)
        have hNZ := (hParent x).2
        cases d <;> cases e
        · rfl
        · exact (hNZ (by simpa using hn.symm)).elim
        · exact (hNZ (by simpa using hn)).elim
        · rfl
      | walk y => cases he
    | walk x =>
      cases b with
      | exception y => exact (hExtraWalk y x (EarlierSite.constant.inj he.symm)).elim
      | provider y finish => cases he
      | walk y => exact congrArg ExtraSite.walk (hWalkInj (EarlierSite.constant.inj he))
  have hCross (x : Old) (y : ExtraSite Exception Provider Walk) : old x ≠ extra y := by
    intro he
    cases y with
    | exception w =>
      have h := hOldConstant x _ he
      change -2 * Q ≤ 10 * (exceptionLabel w - Q) at h
      have hs := (abs_le.mp (hExc w).1).2
      omega
    | provider w finish =>
      have h := hOldProvider x _ _ _ _ he
      change 2 * tag.sign w = 1 ∨ 2 * tag.sign w = -1 at h
      have hs := hSign w
      omega
    | walk w =>
      have h := hOldConstant x _ he
      change -2 * Q ≤ 10 * walkSite w at h
      rcases hWalk w with hs | hs <;> omega
  constructor
  · rintro (x | x) (y | y) he
    · exact congrArg Sum.inl (hOldInj he)
    · exact (hCross x y he).elim
    · exact (hCross y x he.symm).elim
    · exact congrArg Sum.inr (hExtraInj he)
  · rintro (x | x)
    · exact hOldValid x
    · cases x with
      | exception x => trivial
      | provider x finish =>
        change (2 * tag.sign x = 1 ∨ 2 * tag.sign x = -1 ∨ 2 * tag.sign x = 2 ∨ 2 * tag.sign x = -2) ∧
          |10 * (if finish then parentLabel x else 0)| ≤ Q
        have hs := hSign x
        refine ⟨by omega, ?_⟩
        cases finish
        · simpa only [Bool.false_eq_true, ite_false, mul_zero, abs_zero] using hQ.le
        · exact (hParent x).1
      | walk x => trivial

variable {V Batch : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

theorem coreEarlierSite_constant_lower {g q : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) {Q : ℤ} (hQ : 0 < Q) (hHigh : old.label q = Q)
    (hSmall : ∀ v ∈ used, v ≠ q → |10 * old.label v| ≤ Q)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    (z : ℤ) (hz : coreEarlierSite providers tag old.label k = .constant z) : -2 * Q ≤ 10 * z := by
  have hLower (v : V) (hv : v ∈ used) : -Q ≤ 10 * old.label v := by
    by_cases h : v = q
    · rw [h, hHigh]; omega
    · exact (abs_le.mp (hSmall v hv h)).1
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨hKey, he⟩ | ⟨u, hu, v, hv, he, hRole⟩
  · have hval : z = keyValue old.label k := EarlierSite.constant.inj (hz.symm.trans he)
    rw [hval]
    rcases k with v | e
    · have hh := hLower v (mem_key_left.mp hKey)
      change -2 * Q ≤ 10 * old.label v
      omega
    · obtain ⟨hFirst, hSecond, _, _⟩ := mem_rankedEdges.mp (mem_key_right.mp hKey)
      have h₁ := hLower _ hFirst
      have h₂ := hLower _ hSecond
      change -2 * Q ≤ 10 * edgeSum old.label e.val
      rw [← pair_eq_out e, edgeSum_mk]
      omega
  · simp [hz, ProviderTags.site] at he

theorem coreEarlierSite_constant_bound {g q : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) {Q : ℤ} (hQ : 0 < Q) (hHigh : old.label q = Q)
    (hSmall : ∀ v ∈ used, v ≠ q → |10 * old.label v| ≤ Q)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    (z : ℤ) (hz : coreEarlierSite providers tag old.label k = .constant z) : |z| ≤ 2 * Q := by
  have hBound (v : V) (hv : v ∈ used) : |old.label v| ≤ Q := by
    by_cases h : v = q
    · rw [h, hHigh, abs_of_pos hQ]
    · have hV := abs_le.mp (hSmall v hv h)
      exact abs_le.mpr ⟨by omega, by omega⟩
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨hKey, he⟩ | ⟨u, hu, v, hv, he, hRole⟩
  · have hval : z = keyValue old.label k := EarlierSite.constant.inj (hz.symm.trans he)
    rw [hval]
    rcases k with v | e
    · exact (hBound v (mem_key_left.mp hKey)).trans (by omega)
    · obtain ⟨hFirst, hSecond, _, _⟩ := mem_rankedEdges.mp (mem_key_right.mp hKey)
      change |edgeSum old.label e.val| ≤ 2 * Q
      rw [← pair_eq_out e, edgeSum_mk]
      exact (abs_add_le ..).trans (by have := hBound _ hFirst; have := hBound _ hSecond; omega)
  · simp [hz, ProviderTags.site] at he

theorem coreEarlierSite_provider_unit {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch) (hSign : ∀ v ∈ providers, tag.sign v = 1 ∨ tag.sign v = -1)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    (b : Batch) (s : ℤ) (t : Bool) (n : ℤ) (he : coreEarlierSite providers tag old.label k = .provider b s t n) :
    s = 1 ∨ s = -1 := by
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨_, h⟩ | ⟨u, hu, v, hv, h, hRole⟩
  · simp [he] at h
  · have hEq : s = tag.sign u := (EarlierSite.provider.inj (he.symm.trans h)).2.1
    rw [hEq]
    exact hSign u hu

theorem coreEarlierSite_provider_neighbour {g : V} {child : G.edgeSet → V} {used providers prescribed : Finset V}
    {forbidden : Finset ℤ} (old : RankedPartial g child prescribed used forbidden)
    (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v)
    (tag : ProviderTags V Batch)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ} (he : coreEarlierSite providers tag old.label k = .provider b s t n) :
    ∃ v ∈ providers, ∃ w ∈ used, tag.batch v = b ∧ old.label w = n ∧ (w = g ∨ G.Adj v w) := by
  rcases core_site_cases old hg hDisj hIndependent tag k hk with ⟨_, h⟩ | ⟨v, hv, w, hw, h, hRole⟩
  · simp [he] at h
  · obtain ⟨hB, _, _, hN⟩ := EarlierSite.provider.inj (h.symm.trans he)
    refine ⟨v, hv, w, hw, hB, hN, ?_⟩
    rcases hRole with ⟨hRoot, _⟩ | ⟨_, e, _, hEdge⟩
    · exact Or.inl hRoot
    · exact Or.inr (show s(v, w) ∈ G.edgeSet from hEdge ▸ e.property)

theorem constant_child_avoids_provider_form {g : V} {child : G.edgeSet → V}
    {used providers prescribed : Finset V} {forbidden : Finset ℤ}
    (old : RankedPartial g child prescribed used forbidden) (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v) (tag : ProviderTags V Batch)
    {x : V} (hx : x ∈ used) (hxg : x ≠ g) {b : Batch}
    (hAvoid : ∀ v ∈ providers, G.Adj v x → tag.batch v ≠ b)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    {s : ℤ} {t : Bool} {n : ℤ} (he : coreEarlierSite providers tag old.label k = .provider b s t n) :
    old.label x ≠ n := by
  intro h
  obtain ⟨v, hv, w, hw, hvb, hwn, hOwner⟩ := coreEarlierSite_provider_neighbour old hg hDisj hIndependent tag k hk he
  have hEq : x = w := Sum.inl.inj (old.distinct (mem_key_left.mpr hx) (mem_key_left.mpr hw) (h.trans hwn.symm))
  rcases hOwner with hZero | hAdj
  · exact hxg (hEq.trans hZero)
  · exact hAvoid v hv (hEq.symm ▸ hAdj) hvb

theorem constant_colour_avoids_provider_form {g : V} {child : G.edgeSet → V}
    {used providers prescribed : Finset V} {forbidden : Finset ℤ}
    (old : RankedPartial g child prescribed used forbidden) (hg : g ∈ used) (hDisj : Disjoint used providers)
    (hIndependent : ∀ u ∈ providers, ∀ v ∈ providers, ¬G.Adj u v) (tag : ProviderTags V Batch)
    (e : G.edgeSet) (he : e ∈ rankedEdges G g used)
    (k : V ⊕ G.edgeSet) (hk : k ∈ keys (used ∪ providers) (rankedEdges G g (used ∪ providers)))
    {b : Batch} {s : ℤ} {t : Bool} {n : ℤ} (h : coreEarlierSite providers tag old.label k = .provider b s t n) :
    edgeSum old.label e.val ≠ n := by
  intro heq
  obtain ⟨_, _, w, hw, _, hwn, _⟩ := coreEarlierSite_provider_neighbour old hg hDisj hIndependent tag k hk h
  have hEq := old.distinct (mem_key_right.mpr he) (mem_key_left.mpr hw) (heq.trans hwn.symm)
  contradiction

end Lax902677Proofs.Compact

end

/-! ## Endpoint Extensions -/

section

/-! An exceptional child adds a leaf at `Q`. A provider child adds
one leaf at each of its opposite parents and doubles its affine slope. -/

namespace Lax902677Proofs.Compact

variable {Batch : Type*} [Fintype Batch] [DecidableEq Batch] {digit : Batch → ℤ}

namespace TwoDigitPath

variable (path : TwoDigitPath digit) (values : Batch → ℤ)

def exceptionalReturn (label : ℤ) : LeafRoute :=
  (path.leafRoute values).join (LeafRoute.direct (path.start.eval values) label)

@[simp] theorem exceptionalReturn_roles (label : ℤ) :
    (path.exceptionalReturn values label).source = path.finish.eval values ∧
    (path.exceptionalReturn values label).target = label ∧
    (path.exceptionalReturn values label).interior = (path.leafRoute values).interior ++ [path.start.eval values] :=
  ⟨rfl, rfl, rfl⟩

theorem exceptionalReturn_arrows (label : ℤ) :
    (path.exceptionalReturn values label).arrows =
      (path.leafRoute values).arrows ++ [(path.start.eval values, label)] := by
  exact LeafRoute.join_arrows _ _ rfl

theorem exceptionalReturn_shifts {Q label : ℤ} (hStart : path.start.eval values = label - Q) :
    ((path.exceptionalReturn values label).arrows.map (fun a => a.2 - a.1)) =
      ((path.leafRoute values).arrows.map (fun a => a.2 - a.1)) ++ [Q] := by
  rw [exceptionalReturn_arrows, List.map_append]
  have hEnd : label - path.start.eval values = Q := by omega
  simp [hEnd]

def providerReturn (label colour : ℤ) : LeafRoute :=
  ((LeafRoute.direct colour (path.finish.eval values)).join (path.leafRoute values)).join
    (LeafRoute.direct (path.start.eval values) label)

@[simp] theorem providerReturn_roles (label colour : ℤ) :
    (path.providerReturn values label colour).source = colour ∧
    (path.providerReturn values label colour).target = label ∧
    (path.providerReturn values label colour).interior =
      (path.finish.eval values) :: ((path.leafRoute values).interior ++ [path.start.eval values]) :=
  ⟨rfl, rfl, rfl⟩

theorem providerReturn_arrows (label colour : ℤ) :
    (path.providerReturn values label colour).arrows =
      (colour, path.finish.eval values) :: (path.leafRoute values).arrows ++ [(path.start.eval values, label)] := by
  rw [providerReturn, LeafRoute.join_arrows _ _ rfl, LeafRoute.join_arrows _ _ rfl]
  rfl

theorem providerReturn_shifts {label colour : ℤ} (hStart : path.start.eval values = 2 * label)
    (hFinish : path.finish.eval values = colour + label) :
    ((path.providerReturn values label colour).arrows.map (fun a => a.2 - a.1)) =
      label :: ((path.leafRoute values).arrows.map (fun a => a.2 - a.1)) ++ [-label] := by
  simp only [providerReturn_arrows, List.map_append, List.map_cons]
  have hA : path.finish.eval values - colour = label := by omega
  have hB : label - path.start.eval values = -label := by omega
  simp [hA, hB]

end TwoDigitPath

theorem double_providerForm_eval (b : Batch) (s : ℤ) (shifted : Bool) (neighbour : ℤ)
    (digit values : Batch → ℤ) :
    (providerForm digit b (2 * s) shifted neighbour).eval values =
      2 * (providerForm digit b s shifted 0).eval values + neighbour := by
  cases shifted <;> simp [providerForm, AffineForm.eval, singleAxis] <;> ring

omit [Fintype Batch] in
theorem double_providerForm_coeff_even (b x : Batch) (s : ℤ) (shifted : Bool) (neighbour : ℤ)
    (digit : Batch → ℤ) : (providerForm digit b (2 * s) shifted neighbour).coeff x % 2 = 0 := by
  by_cases h : x = b <;> simp [providerForm, singleAxis, h]

omit [Fintype Batch] in
theorem double_providerForm_coeff_zero (b x : Batch) (s : ℤ) (shifted : Bool) (neighbour : ℤ)
    (digit : Batch → ℤ) (h : x ≠ b) : (providerForm digit b (2 * s) shifted neighbour).coeff x = 0 := by
  simp [providerForm, singleAxis, h]

end Lax902677Proofs.Compact

end

/-! ## Allocated Paths -/

section

/-! Instantiate the return paths using the actual allocated digit batches,
with either a fixed starting site or an excluded provider's doubled site. -/

namespace Lax902677Proofs.Compact

inductive ReturnStart (Batch : Type*) where
  | fixed (value : ℤ)
  | doubled (batch : Batch) (sign : ℤ) (shifted : Bool)

namespace ReturnStart

variable {Batch : Type*} [DecidableEq Batch]

def form (digit : Batch → ℤ) : ReturnStart Batch → AffineForm Batch ℤ
  | .fixed z => ⟨0, z⟩
  | .doubled b s t => providerForm digit b (2 * s) t 0

abbrev avoids (start : ReturnStart Batch) (batch : Batch) : Prop :=
  match start with
  | .fixed _ => True
  | .doubled b _ _ => batch ≠ b

theorem coeff_even (start : ReturnStart Batch) (digit : Batch → ℤ) (b : Batch) :
    (start.form digit).coeff b % 2 = 0 := by
  cases start with
  | fixed _ => rfl
  | doubled b s t => exact double_providerForm_coeff_even b _ s t 0 digit

theorem coeff_zero (start : ReturnStart Batch) (digit : Batch → ℤ) {b : Batch}
    (h : start.avoids b) : (start.form digit).coeff b = 0 := by
  cases start with
  | fixed _ => rfl
  | doubled _ s t => exact double_providerForm_coeff_zero _ b s t 0 digit h

end ReturnStart

namespace ProviderAllocation

variable {R V P : Type*} [DecidableEq R] [DecidableEq V] [DecidableEq P]
variable {requests : Finset R} {shift : R → ℕ} {B Q M : ℕ}
variable {providers : Finset P} {starts : R → Finset V} {exclude : V → Finset P}
variable (allocation : ProviderAllocation requests shift B Q M providers starts exclude)

noncomputable def returnPath {m : ℕ} (r : requests) (start : ReturnStart (allocation.Batch m))
    (orientation : ℤ) (hUnit : orientation = 1 ∨ orientation = -1)
    (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q)
    (hFirst : start.avoids (allocation.batchFor r true))
    (hSecond : start.avoids (allocation.batchFor r false)) : TwoDigitPath (allocation.batchDigit (m := m)) where
  start := start.form allocation.batchDigit
  orientation := orientation
  orientation_unit := hUnit
  first := allocation.batchFor r true
  second := allocation.batchFor r false
  first_pos := by
    rw [allocation.batchFor_eq_digit]
    have h := (digit_bounds hM hMQ hShift).1
    change 0 < positiveDigit Q M (shift r.val)
    omega
  second_neg := by
    rw [allocation.batchFor_eq_digit]
    have h := (digit_bounds hM hMQ hShift).2.2.2
    change negativeDigit Q M (shift r.val) < 0
    omega
  start_even := start.coeff_even _
  start_first_zero := start.coeff_zero _ hFirst
  start_second_zero := start.coeff_zero _ hSecond

theorem returnPath_finish {m : ℕ} (r : requests) (start : ReturnStart (allocation.Batch m))
    (orientation : ℤ) (hUnit : orientation = 1 ∨ orientation = -1)
    (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q)
    (hFirst : start.avoids (allocation.batchFor r true))
    (hSecond : start.avoids (allocation.batchFor r false)) :
    (allocation.returnPath r start orientation hUnit hM hMQ hShift hFirst hSecond).finish =
      ⟨(start.form allocation.batchDigit).coeff, (start.form allocation.batchDigit).constant + orientation * (shift r.val : ℤ)⟩ := by
  simp only [returnPath, TwoDigitPath.finish, batchFor_eq_digit]
  have hEq : digitOccurrence Q M shift (r.val, true) + digitOccurrence Q M shift (r.val, false) =
      (shift r.val : ℤ) := by simp [digitOccurrence, negativeDigit]
  rw [hEq]

theorem returnPath_fixed_finish {m : ℕ} (r : requests) (start : ℤ) (orientation : ℤ)
    (hUnit : orientation = 1 ∨ orientation = -1) (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q) :
    (allocation.returnPath (m := m) r (.fixed start) orientation hUnit hM hMQ hShift trivial trivial).finish =
      ((EarlierSite.constant (start + orientation * (shift r.val : ℤ))).form allocation.batchDigit) := by
  rw [returnPath_finish]
  rfl

theorem returnPath_doubled_finish {m : ℕ} (r : requests) (b : allocation.Batch m) (sign : ℤ) (shifted : Bool)
    (orientation : ℤ) (hUnit : orientation = 1 ∨ orientation = -1)
    (hM : 0 < M) (hMQ : M ≤ Q) (hShift : shift r.val ≤ 2 * Q)
    (hFirst : allocation.batchFor r true ≠ b) (hSecond : allocation.batchFor r false ≠ b) :
    (allocation.returnPath r (.doubled b sign shifted) orientation hUnit hM hMQ hShift hFirst hSecond).finish =
      (EarlierSite.provider b (2 * sign) shifted (orientation * (shift r.val : ℤ))).form allocation.batchDigit := by
  rw [returnPath_finish]
  apply AffineForm.ext
  · rfl
  · cases shifted <;> simp [ReturnStart.form, EarlierSite.form, providerForm, singleAxis] <;> ring

theorem CompleteSlots.doubled_avoids {m : ℕ} (slots : allocation.CompleteSlots m)
    (r : requests) (side : Bool) {x : V} (hx : x ∈ starts r.val) (p : providers)
    (hp : p.val ∈ exclude x) (sign : ℤ) :
    (ReturnStart.doubled (slots.pairAt.symm p).1 sign (slots.pairAt.symm p).2).avoids
      (allocation.batchFor r side) :=
  (CompleteSlots.batch_ne_of_excluded allocation slots r side hx p hp).symm

end ProviderAllocation

end Lax902677Proofs.Compact

end

/-! ## Adjusted Shifts -/

section

/-! Extending an exceptional-child arrow adds `Q` to its displacement. The
total number of such extensions controls the extra auxiliary-walk cost. -/

namespace Lax902677Proofs.Compact

def adjustedShift (Q : ℤ) (arrow : ℤ × Bool) : ℤ :=
  arrow.1 + if arrow.2 then Q else 0

theorem adjustedShift_bounds {Q guard p : ℤ} (hQ : 0 < Q) (hGuard : 0 < guard)
    (hMagnitude : |p| ≤ Q) (hAllowed : AllowedShift guard p) (extended : Bool)
    (hExt : extended = true → -Q < p) :
    AllowedShift guard (adjustedShift Q (p, extended)) ∧ |adjustedShift Q (p, extended)| ≤ 2 * Q := by
  obtain ⟨hn, hLower⟩ := hAllowed
  obtain ⟨hLo, hHi⟩ := abs_le.mp hMagnitude
  cases extended with
  | false =>
    simpa only [adjustedShift, Bool.false_eq_true, ite_false, add_zero] using
      (show AllowedShift guard p ∧ |p| ≤ 2 * Q from ⟨⟨hn, hLower⟩, hMagnitude.trans (by omega)⟩)
  | true =>
    have hStrict := hExt rfl
    simp only [adjustedShift, ite_true, AllowedShift, abs_le]
    omega

theorem adjustedShift_sum (Q : ℤ) (arrows : List (ℤ × Bool)) :
    (arrows.map (adjustedShift Q)).sum = (arrows.map Prod.fst).sum + Q * (arrows.countP Prod.snd : ℕ) := by
  induction arrows with
  | nil => simp
  | cons arrow arrows ih =>
    obtain ⟨p, flag⟩ := arrow
    cases flag <;> simp [adjustedShift, ih, Nat.cast_add] <;> ring

theorem adjustedShift_sum_le {Q before : ℤ} (hQ : 0 ≤ Q) {B : ℕ} (arrows : List (ℤ × Bool))
    (hSum : (arrows.map Prod.fst).sum ≤ before) (hExceptions : arrows.countP Prod.snd ≤ 3 * B) :
    (arrows.map (adjustedShift Q)).sum ≤ before + Q * (3 * B : ℕ) := by
  rw [adjustedShift_sum]
  exact add_le_add hSum (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hExceptions) hQ)

end Lax902677Proofs.Compact

end

/-! ## Graph Return Path -/

section

/-! Give each core arrow its actual four-step path, with its graph labels as
endpoints and with the exceptional or provider correction where required. -/

namespace Lax902677Proofs.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

namespace ProviderLayout

variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}
variable (layout : core.ProviderLayout requests shift M starts)

abbrev Batch := layout.allocation.Batch (12 * (I / B))

theorem batch_nonempty (hMass : 0 < I / B) : Nonempty (Batch core layout) := by
  have hProviders : core.providers.Nonempty := Finset.card_pos.mp (by rw [core.providerCount]; omega)
  obtain ⟨v, hv⟩ := hProviders
  exact ⟨(vertexSlots core layout ⟨v, hv⟩).1.1⟩

noncomputable def integerLabel (values : Batch core layout → ℤ) (v : V) : ℤ :=
  if hv : v ∈ core.providers then
    let pos := vertexSlots core layout ⟨v, hv⟩
    (if pos.2 then -1 else 1) * (values pos.1.1 - if pos.1.2 then layout.allocation.batchDigit pos.1.1 else 0)
  else core.fixed.label v

theorem integerLabel_eq_coreLabel [Nonempty (Batch core layout)] (values : Batch core layout → ℤ) :
    integerLabel core layout values = coreLabel core.providers (ProviderTags.fromSlots (vertexSlots core layout))
      core.fixed.label layout.allocation.batchDigit values := by
  funext v
  by_cases hv : v ∈ core.providers
  · rw [ProviderTags.fromSlots_label_of_mem _ hv, integerLabel, dif_pos hv]
  · simp [integerLabel, coreLabel, hv]

theorem fixedLabel_abs_le (v : V) (hv : v ∉ core.providers) : |core.fixed.label v| ≤ (Q : ℤ) := by
  by_cases h : v = core.high
  · rw [h, core.highValue, abs_of_nonneg (Int.natCast_nonneg _)]
  · have hB := abs_le.mp (core.fixedSmall v hv h)
    exact abs_le.mpr ⟨by omega, by omega⟩

theorem integerLabel_abs_le (values : Batch core layout → ℤ) (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) (v : V) :
    |integerLabel core layout values v| ≤ 13 * (Q : ℤ) := by
  by_cases hv : v ∈ core.providers
  · let pos := vertexSlots core layout ⟨v, hv⟩
    let b := pos.1.1
    have hBound := provider_magnitude_range (show (0 : ℤ) < Q by omega)
      (layout.allocation.batchDigit_interval hM hMQ hShift b) (hValues b) pos.1.2
    have hNonneg : 0 ≤ values b - if pos.1.2 then layout.allocation.batchDigit b else 0 := by
      have h := hBound.1
      omega
    rw [integerLabel, dif_pos hv, abs_mul, abs_of_nonneg hNonneg]
    change |(if pos.2 then (-1 : ℤ) else 1)| * (values b - if pos.1.2 then layout.allocation.batchDigit b else 0) ≤ _
    have hSign : |(if pos.2 then (-1 : ℤ) else 1)| = 1 := by cases pos.2 <;> norm_num
    rw [hSign, one_mul]
    exact hBound.2
  · rw [integerLabel, dif_neg hv]
    exact (fixedLabel_abs_le core v hv).trans (by omega)

noncomputable def childDisplacement (v : {w : V // w ≠ g}) (exceptional : Bool) : ℤ :=
  adjustedShift (Q : ℤ) (core.fixed.label (O.parent v), exceptional)

theorem fixed_parent_displacement (hg : g ∈ hubs) (hQ : 0 < Q)
    (v : {w : V // w ≠ g}) (hParent : O.parent v ∉ core.providers) (hAway : O.parent v ≠ g)
    (exceptional : Bool) :
    childDisplacement core v exceptional ≠ 0 ∧ (childDisplacement core v exceptional).natAbs ≤ 2 * Q ∧
      (exceptional = true → 0 < childDisplacement core v exceptional) := by
  have hRoot : g ∉ core.providers := fun h => Finset.disjoint_left.mp core.hubsDisjoint hg h
  have hV : O.parent v ∈ (Finset.univ : Finset V) \ core.providers :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hParent⟩
  have hgV : g ∈ (Finset.univ : Finset V) \ core.providers := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hRoot⟩
  have hNonzero : core.fixed.label (O.parent v) ≠ 0 := by
    intro he
    exact hAway (Sum.inl.inj (core.fixed.distinct (RankedAffine.mem_key_left.mpr hV) (RankedAffine.mem_key_left.mpr hgV)
      (he.trans core.fixed.zero.symm)))
  have hStrict : -(Q : ℤ) < core.fixed.label (O.parent v) := by
    by_cases he : O.parent v = core.high
    · rw [he, core.highValue]; omega
    · have h := (abs_le.mp (core.fixedSmall _ hParent he)).1
      omega
  have hBound := abs_le.mp (fixedLabel_abs_le core (O.parent v) hParent)
  cases exceptional
  · simp only [childDisplacement, adjustedShift, Bool.false_eq_true, ite_false, add_zero]
    exact ⟨hNonzero, by omega, by simp⟩
  · simp only [childDisplacement, adjustedShift, ite_true]
    exact ⟨by omega, by omega, fun _ => by omega⟩

theorem exists_core_child_return (r : requests) (v : {w : V // w ≠ g}) (exceptional : Bool)
    (hException : exceptional = true → v.val ∉ core.providers)
    (hStarts : exceptional = false → v.val ∈ starts r.val)
    (hParent : O.parent v ∉ core.providers) (hNonzero : childDisplacement core v exceptional ≠ 0)
    (hM : 0 < M) (hMQ : M ≤ Q) (hBound : shift r.val ≤ 2 * Q)
    (hMagnitude : shift r.val = (childDisplacement core v exceptional).natAbs) :
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor r true ∧ path.second = layout.allocation.batchFor r false ∧
      path.orientation = (childDisplacement core v exceptional).sign ∧
      ∀ values : Batch core layout → ℤ,
        let x := integerLabel core layout values v.val
        let y := x + integerLabel core layout values (O.parent v)
        path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
        path.finish.eval values = (if v.val ∈ core.providers then y + x else y) := by
  classical
  let a := layout.allocation
  let displacement := childDisplacement core v exceptional
  let s := displacement.sign
  have hUnit : s = 1 ∨ s = -1 := by
    by_cases h : 0 < displacement
    · exact Or.inl (Int.sign_eq_one_of_pos h)
    · exact Or.inr (Int.sign_eq_neg_one_of_neg (by have : displacement ≠ 0 := hNonzero; omega))
  have hs : s * (shift r.val : ℤ) = displacement := by
    rw [hMagnitude]
    exact Int.sign_mul_natAbs _
  have hDigits : a.batchDigit (a.batchFor (m := 12 * (I / B)) r true) +
      a.batchDigit (a.batchFor (m := 12 * (I / B)) r false) = (shift r.val : ℤ) := by
    rw [a.batchFor_eq_digit, a.batchFor_eq_digit]
    simp [digitOccurrence, negativeDigit]
  have hEnd (p : TwoDigitPath (a.batchDigit (m := 12 * (I / B))))
      (hF : p.first = a.batchFor r true) (hL : p.second = a.batchFor r false) (hO : p.orientation = s)
      (values : Batch core layout → ℤ) : p.finish.eval values = p.start.eval values + displacement := by
    rw [p.eval_finish, hF, hL, hO, hDigits, hs]
  have hParentLabel (values : Batch core layout → ℤ) :
      integerLabel core layout values (O.parent v) = core.fixed.label (O.parent v) := by simp [integerLabel, hParent]
  by_cases hv : v.val ∈ core.providers
  · have hFalse : exceptional = false := by
      cases h : exceptional with
      | false => rfl
      | true => exact (hException h hv).elim
    let pos := vertexSlots core layout ⟨v.val, hv⟩
    let sign : ℤ := if pos.2 then -1 else 1
    let start : ReturnStart (Batch core layout) := .doubled pos.1.1 sign pos.1.2
    have hAvoid (side : Bool) : start.avoids (a.batchFor r side) :=
      (vertexSlots_excludes_start core layout r side (hStarts hFalse) ⟨v.val, hv⟩ (Or.inl rfl)).symm
    let path := a.returnPath r start s hUnit hM hMQ hBound (hAvoid true) (hAvoid false)
    refine ⟨path, rfl, rfl, rfl, fun values => ?_⟩
    let x := integerLabel core layout values v.val
    have hStart : path.start.eval values = 2 * x := by
      change (providerForm a.batchDigit pos.1.1 (2 * sign) pos.1.2 0).eval values = 2 * x
      have hX : x = sign * (values pos.1.1 - if pos.1.2 then a.batchDigit pos.1.1 else 0) := by
        change integerLabel core layout values v.val = _
        rw [integerLabel, dif_pos hv] <;> rfl
      rw [providerForm_eval, hX]
      ring
    have hRaw : displacement = core.fixed.label (O.parent v) := by simp [displacement, childDisplacement, adjustedShift, hFalse]
    simp only [hv, ite_true]
    refine ⟨hStart, ?_⟩
    rw [hEnd path rfl rfl rfl values, hStart, hRaw, hParentLabel]
    change 2 * x + core.fixed.label (O.parent v) = x + core.fixed.label (O.parent v) + x
    omega
  · let x₀ := core.fixed.label v.val - ((if exceptional then Q else 0 : ℕ) : ℤ)
    let path := a.returnPath (m := 12 * (I / B)) r (.fixed x₀) s hUnit hM hMQ hBound trivial trivial
    refine ⟨path, rfl, rfl, rfl, fun values => ?_⟩
    have hStart : path.start.eval values = x₀ := by simp [path, ProviderAllocation.returnPath, ReturnStart.form, AffineForm.eval]
    have hChild (values : Batch core layout → ℤ) : integerLabel core layout values v.val = core.fixed.label v.val := by
      simp [integerLabel, hv]
    simp only [hv, ite_false, hChild, hParentLabel]
    refine ⟨hStart, ?_⟩
    rw [hEnd path rfl rfl rfl values, hStart]
    have hCast : ((if exceptional then Q else 0 : ℕ) : ℤ) = (if exceptional then (Q : ℤ) else 0) := by
      cases exceptional <;> rfl
    simp [x₀, hCast, displacement, childDisplacement, adjustedShift] <;> ring

theorem exists_auxiliary_step_return (r : requests) {guard current displacement : ℤ}
    (hGuard : 0 < guard) (hShift : AllowedShift guard displacement)
    (hM : 0 < M) (hMQ : M ≤ Q) (hBound : shift r.val ≤ 2 * Q)
    (hMagnitude : shift r.val = displacement.natAbs) :
    let block := walkBlock guard current displacement
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor r true ∧ path.second = layout.allocation.batchFor r false ∧
      path.orientation = -displacement.sign ∧
      ∀ values : Batch core layout → ℤ,
        path.start.eval values = block.source ∧ path.finish.eval values = block.target := by
  let a := layout.allocation
  let block := walkBlock guard current displacement
  have hUnit : -displacement.sign = 1 ∨ -displacement.sign = -1 := by
    by_cases h : 0 < displacement
    · right; rw [Int.sign_eq_one_of_pos h]
    · left; rw [Int.sign_eq_neg_one_of_neg (by have := hShift.1; omega)] <;> norm_num
  let path := a.returnPath (m := 12 * (I / B)) r (.fixed block.source) (-displacement.sign)
    hUnit hM hMQ hBound trivial trivial
  have hSigned : -displacement.sign * (shift r.val : ℤ) = -displacement := by
    rw [hMagnitude, neg_mul, Int.sign_mul_natAbs]
  refine ⟨path, rfl, rfl, rfl, fun values => ?_⟩
  have hFirst : path.start.eval values = block.source := by simp [path, ProviderAllocation.returnPath, ReturnStart.form, AffineForm.eval]
  have hLast : path.finish = (EarlierSite.constant (block.source + -displacement.sign * (shift r.val : ℤ))).form a.batchDigit :=
    a.returnPath_fixed_finish r block.source _ hUnit hM hMQ hBound
  have hDelta := (walkBlock_spec (current := current) hGuard hShift).1
  rw [hSigned] at hLast
  refine ⟨hFirst, ?_⟩
  rw [hLast]
  simp [EarlierSite.form, AffineForm.eval]
  change block.target - block.source = -displacement at hDelta
  change block.source - displacement = block.target
  omega

noncomputable def earlierCoreEndpoint (v : {w : V // w ≠ g}) (exceptional finish : Bool) :
    EarlierSite (Batch core layout) :=
  if hv : v.val ∈ core.providers then
    let pos := vertexSlots core layout ⟨v.val, hv⟩
    .provider pos.1.1 (2 * (if pos.2 then -1 else 1)) pos.1.2 (if finish then core.fixed.label (O.parent v) else 0)
  else .constant (core.fixed.label v.val +
    if finish then core.fixed.label (O.parent v) else -((if exceptional then Q else 0 : ℕ) : ℤ))

theorem core_child_endpoint_forms (v : {w : V // w ≠ g}) (exceptional : Bool)
    (hParent : O.parent v ∉ core.providers) (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))))
    (hEval : ∀ values : Batch core layout → ℤ,
      let x := integerLabel core layout values v.val
      let y := x + integerLabel core layout values (O.parent v)
      path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y)) :
    path.start = (earlierCoreEndpoint core layout v exceptional false).form layout.allocation.batchDigit ∧
      path.finish = (earlierCoreEndpoint core layout v exceptional true).form layout.allocation.batchDigit := by
  constructor <;> apply AffineForm.eq_of_eval_eq <;> intro values
  · rw [(hEval values).1]
    by_cases hv : v.val ∈ core.providers
    · let pos := vertexSlots core layout ⟨v.val, hv⟩
      let sign : ℤ := if pos.2 then -1 else 1
      let magnitude := values pos.1.1 - if pos.1.2 then layout.allocation.batchDigit pos.1.1 else 0
      rw [if_pos hv, earlierCoreEndpoint, dif_pos hv, integerLabel, dif_pos hv]
      change 2 * (sign * magnitude) = (providerForm layout.allocation.batchDigit pos.1.1 (2 * sign) pos.1.2 0).eval values
      rw [providerForm_eval, add_zero]
      exact (mul_assoc 2 sign magnitude).symm
    · simp [earlierCoreEndpoint, integerLabel, hv, EarlierSite.form, AffineForm.eval, sub_eq_add_neg]
  · rw [(hEval values).2]
    by_cases hv : v.val ∈ core.providers
    · let pos := vertexSlots core layout ⟨v.val, hv⟩
      let sign : ℤ := if pos.2 then -1 else 1
      let magnitude := values pos.1.1 - if pos.1.2 then layout.allocation.batchDigit pos.1.1 else 0
      rw [if_pos hv, earlierCoreEndpoint, dif_pos hv]
      simp only [integerLabel, dif_pos hv, dif_neg hParent]
      change sign * magnitude + core.fixed.label (O.parent v) + sign * magnitude =
        (providerForm layout.allocation.batchDigit pos.1.1 (2 * sign) pos.1.2 (core.fixed.label (O.parent v))).eval values
      rw [providerForm_eval]
      change sign * magnitude + core.fixed.label (O.parent v) + sign * magnitude = 2 * sign * magnitude + core.fixed.label (O.parent v)
      ring
    · simp [earlierCoreEndpoint, integerLabel, hv, hParent, EarlierSite.form, AffineForm.eval]

noncomputable def coreChildRoute (v : {w : V // w ≠ g}) (exceptional : Bool)
    (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B)))) (values : Batch core layout → ℤ) : LeafRoute :=
  let x := integerLabel core layout values v.val
  let y := x + integerLabel core layout values (O.parent v)
  if v.val ∈ core.providers then path.providerReturn values x y
  else if exceptional then path.exceptionalReturn values x else path.leafRoute values

theorem coreChildRoute_inventory (v : {w : V // w ≠ g}) (exceptional : Bool)
    (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B)))) (values : Batch core layout → ℤ)
    (hEval : let x := integerLabel core layout values v.val
      let y := x + integerLabel core layout values (O.parent v)
      path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y)) :
    let x := integerLabel core layout values v.val
    let y := x + integerLabel core layout values (O.parent v)
    let route := coreChildRoute core layout v exceptional path values
    let extraSites := if v.val ∈ core.providers then [path.finish.eval values, path.start.eval values]
      else if exceptional then [path.start.eval values] else []
    let extraShifts := if v.val ∈ core.providers then [x, -x] else if exceptional then [(Q : ℤ)] else []
    route.source = y ∧ route.target = x ∧ route.interior.Perm ((path.leafRoute values).interior ++ extraSites) ∧
      (route.arrows.map (fun a => a.2 - a.1)).Perm
        ((path.leafRoute values).arrows.map (fun a => a.2 - a.1) ++ extraShifts) := by
  classical
  let x := integerLabel core layout values v.val
  let y := x + integerLabel core layout values (O.parent v)
  by_cases hv : v.val ∈ core.providers
  · have hStart : path.start.eval values = 2 * x := by simpa [hv, x] using hEval.1
    have hFinish : path.finish.eval values = y + x := by simpa [hv, y, x] using hEval.2
    simp only [coreChildRoute, hv, ite_true]
    obtain ⟨hSource, hTarget, hSites⟩ := path.providerReturn_roles values x y
    refine ⟨hSource, hTarget, ?_, ?_⟩
    · rw [hSites]
      exact List.perm_middle.symm
    · rw [path.providerReturn_shifts values hStart hFinish]
      exact List.perm_middle.symm
  · cases exceptional
    · have hSource : path.finish.eval values = y := by simpa [hv, y, x] using hEval.2
      have hTarget : path.start.eval values = x := by simpa [hv, x] using hEval.1
      simp only [coreChildRoute, hv, ite_false, Bool.false_eq_true]
      exact ⟨hSource, hTarget, by simp, by simp⟩
    · have hStart : path.start.eval values = x - Q := by simpa [hv, x] using hEval.1
      have hSource : path.finish.eval values = y := by simpa [hv, y, x] using hEval.2
      simp only [coreChildRoute, hv, ite_false, ite_true]
      obtain ⟨hS, hT, hI⟩ := path.exceptionalReturn_roles values x
      exact ⟨hS.trans hSource, hT, List.Perm.of_eq hI, List.Perm.of_eq (path.exceptionalReturn_shifts values hStart)⟩

end ProviderLayout

end Lax902677Proofs.Compact.ReservoirCoreSetup

end
