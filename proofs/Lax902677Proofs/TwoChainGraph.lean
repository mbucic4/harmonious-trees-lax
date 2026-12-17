import Lax902677Proofs.BoundaryOrderedForest
import Lax902677Proofs.RemainingGraphCertificates
import Lax902677Proofs.TwoRootedChains

/-! ## Two Chain Blocks -/

section

/-! Split the closed chain into the colours supplied by its two forests and four possible trees. -/

namespace Lax902677Proofs.TwoRootedChains

open RootedChains

theorem GroupPlan.raw_chain_colours (plan : GroupPlan) (side : Bool) :
    colours rawAdd (rawFirst start) (plan.rawShifts side) =
      (colours plus start plan.first).map rawFirst ++
        (colours plus start plan.second).map (rawSecond plan.x (plan.epsilon side)) := by
  have hFirst := map_chain_colours plus rawAdd rawFirst raw_first_add start plan.first
  have hOut := map_chain_output plus rawAdd rawFirst raw_first_add start plan.first
  have hSecond := map_chain_colours plus rawAdd (rawSecond plan.x (plan.epsilon side))
    (raw_second_add plan.x (plan.epsilon side)) start plan.second
  rw [raw_second_input] at hSecond
  rw [GroupPlan.rawShifts, chain_colours_append, hFirst, hOut,
    ← show plan.x = output plus start plan.first from rfl, hSecond]

def GroupPlan.blockColours (plan : GroupPlan) (side : Bool) (f : RawRow → ForkForm) : List ForkForm :=
  (colours plus start plan.first).map (f ∘ rawFirst) ++
    (colours plus start plan.second).map (f ∘ rawSecond plan.x (plan.epsilon side))

def GroupPlan.rootColours (plan : GroupPlan) (side : Bool) (S : Int) (f : RawRow → ForkForm) : List ForkForm :=
  List.zipWith forkAdd ((plan.roots side).map f) ((plan.rootShifts side).map (axisForm S))

theorem TwoChainPlan.colours_by_block (plan : TwoChainPlan) :
    plan.colours = plan.firstGroup.rootColours true plan.scale plan.firstForm ++
      (plan.secondGroup.rootColours false plan.scale plan.secondForm ++
        ((RootedChains.colours plus start plan.eForest.shifts).map (forestForm true plan.scale) ++
          (plan.firstGroup.blockColours true plan.firstForm ++
            ((RootedChains.colours plus start plan.fForest.shifts).map (forestForm false plan.scale) ++
              plan.secondGroup.blockColours false plan.secondForm)))) := by
  have hE := map_chain_output plus forkAdd (forestForm true plan.scale) (forest_form_add true plan.scale)
    start plan.eForest.shifts
  have hF := map_chain_output plus forkAdd (forestForm false plan.scale) (forest_form_add false plan.scale)
    start plan.fForest.shifts
  change output forkAdd plan.input (plan.eForest.shifts.map (forestForm true plan.scale)) =
    forestForm true plan.scale plan.eForest.terminal at hE
  change _ = forestForm false plan.scale plan.fForest.terminal at hF
  have cE := map_chain_colours plus forkAdd (forestForm true plan.scale) (forest_form_add true plan.scale)
    start plan.eForest.shifts
  have cF := map_chain_colours plus forkAdd (forestForm false plan.scale) (forest_form_add false plan.scale)
    start plan.fForest.shifts
  change RootedChains.colours forkAdd plan.input (plan.eForest.shifts.map (forestForm true plan.scale)) = _ at cE
  dsimp only [TwoChainPlan.colours, TwoChainPlan.chainShifts, GroupPlan.rootColours]
  rw [chain_colours_append, cE, hE, ← plan.first_form_input, chain_colours_append,
    plan.first_chain_output, chain_colours_append, cF, hF, ← plan.second_form_input,
    map_chain_colours rawAdd forkAdd _ plan.first_form_add, GroupPlan.raw_chain_colours,
    map_chain_colours rawAdd forkAdd _ plan.second_form_add, GroupPlan.raw_chain_colours]
  simp only [GroupPlan.blockColours, List.map_append, List.map_map]

end Lax902677Proofs.TwoRootedChains

end

/-! ## Two Chain Entries -/

section

/-! Attach the forms of each signed forest and each one- or two-tree group to its vertices. -/

namespace Lax902677Proofs.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W} {O : RootedOrientation H p}

private theorem values_of_zip {A B : Type*} (xs : List A) (ys : List B) (hlen : xs.length = ys.length)
    (value : A → B) (h : ∀ r ∈ xs.zip ys, value r.1 = r.2) : xs.map value = ys := by
  have hs : ((xs.zip ys).map Prod.fst).map value = (xs.zip ys).map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left h
  rwa [List.map_fst_zip hlen.le, List.map_snd_zip hlen.ge] at hs

/-- A forest with its earlier boundary vertices labelled by positive magnitudes of one sign. -/
structure SignedForest (O : RootedOrientation H p) where
  seeds : List W
  order : List {x : W // x ≠ p}
  parentOrder : O.BoundaryOrderedForest seeds order
  multiples : List ℕ
  length_eq : multiples.length = seeds.length
  positive : ∀ m ∈ multiples, 0 < m

namespace SignedForest

variable (F : O.SignedForest)

def plan : ForestPlan where
  multiples := F.multiples
  shifts := scheduleShifts (forestParents F.multiples) start F.parentOrder.parents
  positive := F.positive
  valid := scheduleShifts_earlier (by simpa [forestParents, F.length_eq] using F.parentOrder.parents_valid) (fun _ h => h)

@[simp] theorem shifts_length : F.plan.shifts.length = F.order.length := by
  simp [plan, scheduleShifts_length, BoundaryOrderedForest.parents]

def entries (side : Bool) (scale : ℤ) : List ({x : W // x ≠ p} × ForkForm) :=
  F.order.zip (F.plan.rows.map (forestForm side scale))

@[simp] theorem entries_keys (side : Bool) (scale : ℤ) : (F.entries side scale).map Prod.fst = F.order :=
  List.map_fst_zip (by simp [ForestPlan.rows])

theorem values (side : Bool) (scale : ℤ) (value : W → ForkForm)
    (hEntries : ∀ r ∈ F.entries side scale, value r.1.val = r.2) :
    F.order.map (value ∘ Subtype.val) = F.plan.rows.map (forestForm side scale) :=
  values_of_zip _ _ (by simp [ForestPlan.rows]) _ hEntries

theorem edge_values (side : Bool) (scale : ℤ) (value : W → ForkForm)
    (hSeeds : F.seeds.map value = (forestParents F.multiples).map (forestForm side scale))
    (hEntries : ∀ r ∈ F.entries side scale, value r.1.val = r.2) :
    F.order.map (fun v => forkAdd (value v.val) (value (O.parent v))) =
      (colours plus start F.plan.shifts).map (forestForm side scale) :=
  F.parentOrder.mapped_chain_colours value forkAdd _ (forest_form_add side scale) start _ hSeeds
    (F.values side scale value hEntries)

end SignedForest

/-- A subtree ordered after its own root. -/
structure ChainTree (O : RootedOrientation H p) where
  center : {x : W // x ≠ p}
  order : List {x : W // x ≠ p}
  parentOrder : O.OrderedForest [center] order

namespace ChainTree

variable (T : O.ChainTree)

def shifts : List Coeff := scheduleShifts [root] start T.parentOrder.parents

theorem shifts_valid : EarlierParents [root] start T.shifts :=
  scheduleShifts_earlier T.parentOrder.parents_valid (fun _ h => h)

@[simp] theorem shifts_length : T.shifts.length = T.order.length := by
  simp [shifts, scheduleShifts_length, OrderedForest.parents]

def entries (f : Coeff → ForkForm) : List ({x : W // x ≠ p} × ForkForm) :=
  T.order.zip ((labels plus start T.shifts).map f)

@[simp] theorem entries_keys (f : Coeff → ForkForm) : (T.entries f).map Prod.fst = T.order :=
  List.map_fst_zip (by simp)

theorem values (f : Coeff → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.entries f, value r.1.val = r.2) :
    T.order.map (value ∘ Subtype.val) = (labels plus start T.shifts).map f :=
  values_of_zip _ _ (by simp) _ hEntries

theorem edge_values (f : Coeff → ForkForm) (hAdd : ∀ u v, f (plus u v) = forkAdd (f u) (f v))
    (value : W → ForkForm) (hCenter : value T.center.val = f root)
    (hEntries : ∀ r ∈ T.entries f, value r.1.val = r.2) :
    T.order.map (fun v => forkAdd (value v.val) (value (O.parent v))) = (colours plus start T.shifts).map f :=
  T.parentOrder.mapped_chain_colours value forkAdd f hAdd start [root] (by simp [hCenter]) (T.values f value hEntries)

end ChainTree

/-- A group has a first tree and may have a second tree. At least one has a proper descendant. -/
structure ChainGroup (O : RootedOrientation H p) where
  first : O.ChainTree
  second : Option O.ChainTree
  nontrivial : first.order ++ (second.map ChainTree.order).getD [] ≠ []

namespace ChainGroup

variable (T : O.ChainGroup)

def plan : GroupPlan where
  two := T.second.isSome
  first := T.first.shifts
  second := (T.second.map ChainTree.shifts).getD []
  firstValid := T.first.shifts_valid
  secondValid := by cases h : T.second with | none => trivial | some b => exact b.shifts_valid
  oneTree := by cases h : T.second <;> simp
  nonempty := by
    intro h
    apply T.nontrivial
    have h₀ := congrArg List.length h
    cases h₂ : T.second with
    | none => simpa [h₂, ← List.length_eq_zero_iff] using h₀
    | some b => simpa [h₂, ← List.length_eq_zero_iff] using h₀

def roots : List {x : W // x ≠ p} := T.first.center :: (T.second.toList.map ChainTree.center)

def proper : List {x : W // x ≠ p} := T.first.order ++ (T.second.map ChainTree.order).getD []

def firstForm (f : RawRow → ForkForm) : Coeff → ForkForm := f ∘ rawFirst

def secondForm (side : Bool) (f : RawRow → ForkForm) : Coeff → ForkForm :=
  f ∘ rawSecond T.plan.x (T.plan.epsilon side)

def rootEntries (side : Bool) (f : RawRow → ForkForm) : List ({x : W // x ≠ p} × ForkForm) :=
  (T.first.center, firstForm f root) :: T.second.toList.map (fun b => (b.center, T.secondForm side f root))

def properEntries (side : Bool) (f : RawRow → ForkForm) : List ({x : W // x ≠ p} × ForkForm) :=
  T.first.entries (firstForm f) ++ (T.second.map (fun b => b.entries (T.secondForm side f))).getD []

@[simp] theorem rootEntries_keys (side : Bool) (f : RawRow → ForkForm) :
    (T.rootEntries side f).map Prod.fst = T.roots := by
  cases h : T.second <;> simp [rootEntries, roots, h]

@[simp] theorem properEntries_keys (side : Bool) (f : RawRow → ForkForm) :
    (T.properEntries side f).map Prod.fst = T.proper := by
  cases h : T.second <;> simp [properEntries, proper, h]

theorem root_values (side : Bool) (f : RawRow → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.rootEntries side f, value r.1.val = r.2) :
    T.roots.map (value ∘ Subtype.val) = (T.plan.roots side).map f := by
  have hF : value T.first.center.val = firstForm f root :=
    hEntries (T.first.center, firstForm f root) List.mem_cons_self
  cases h : T.second with
  | none => simp [roots, GroupPlan.roots, plan, h, hF, firstForm]
  | some b =>
    have hS : value b.center.val = T.secondForm side f root :=
      hEntries (b.center, T.secondForm side f root) (by simp [rootEntries, h])
    simp [roots, GroupPlan.roots, plan, h, hF, hS, firstForm, secondForm]

theorem proper_values (side : Bool) (f : RawRow → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.properEntries side f, value r.1.val = r.2) :
    T.proper.map (value ∘ Subtype.val) = (T.plan.chainRows side).map f := by
  have hFirst := T.first.values (firstForm f) value
    (fun r hr => hEntries r (List.mem_append_left _ hr))
  cases h : T.second with
  | none => simpa [proper, GroupPlan.chainRows, plan, h, firstForm, labels] using hFirst
  | some b =>
    have hSecond := b.values (T.secondForm side f) value (fun r hr =>
      hEntries r (List.mem_append_right _ (by simpa [h] using hr)))
    simpa [proper, GroupPlan.chainRows, plan, h, firstForm, secondForm] using congrArg₂ List.append hFirst hSecond

theorem root_edge_values (side : Bool) (scale : ℤ) (f : RawRow → ForkForm) (value : W → ForkForm)
    (hEntries : ∀ r ∈ T.rootEntries side f, value r.1.val = r.2)
    (hParentValues : T.roots.map (value ∘ O.parent) = (T.plan.rootShifts side).map (axisForm scale)) :
    T.roots.map (fun w => forkAdd (value w.val) (value (O.parent w))) = T.plan.rootColours side scale f := by
  rw [map_endpoint_sums]
  exact congrArg₂ (List.zipWith forkAdd) (T.root_values side f value hEntries) hParentValues

theorem proper_edge_values (side : Bool) (f : RawRow → ForkForm)
    (hAdd : ∀ u v, f (rawAdd u v) = forkAdd (f u) (f v)) (value : W → ForkForm)
    (hRoots : ∀ r ∈ T.rootEntries side f, value r.1.val = r.2)
    (hEntries : ∀ r ∈ T.properEntries side f, value r.1.val = r.2) :
    T.proper.map (fun w => forkAdd (value w.val) (value (O.parent w))) = T.plan.blockColours side f := by
  have hF : value T.first.center.val = firstForm f root :=
    hRoots (T.first.center, firstForm f root) List.mem_cons_self
  have hFirst := T.first.edge_values (firstForm f) (fun u v => by rw [firstForm, Function.comp_apply, raw_first_add]; exact hAdd _ _)
    value hF (fun r hr => hEntries r (List.mem_append_left _ hr))
  cases h : T.second with
  | none => simpa [proper, GroupPlan.blockColours, plan, h, firstForm, colours] using hFirst
  | some b =>
    have hS : value b.center.val = T.secondForm side f root :=
      hRoots (b.center, T.secondForm side f root) (by simp [rootEntries, h])
    have hSecond := b.edge_values (T.secondForm side f) (fun u v => by
      rw [secondForm, Function.comp_apply, raw_second_add]
      exact hAdd _ _) value hS (fun r hr => hEntries r (List.mem_append_right _ (by simpa [h] using hr)))
    simpa [proper, GroupPlan.blockColours, plan, h, firstForm, secondForm] using
      congrArg₂ List.append hFirst hSecond

end ChainGroup

end Lax902677Proofs.RootedOrientation

end

/-! ## Two Chain Graph Certificate -/

section

/-! Specialize the two-chain forms after their incoming edges have been identified. -/

namespace Lax902677Proofs

open RootedOrientation RootedChains TwoRootedChains

/-- A pair of closed chains extends a finite partial rooted labelling, once the forms are
attached to the actual vertices and their original parent incidences. -/
theorem rootedInteger_of_two_chain_forms {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (plan : TwoChainPlan) (multiples : List ℤ) (hMultiples : multiples.Nodup)
    (form : {x : V // x ≠ g} → ForkForm)
    (old new : List {x : {x : V // x ≠ g} // x ≠ belowLeafRoot hLeaf})
    (hCover : ∀ w, w ∈ old ++ new)
    (hOldLabels : (form (belowLeafRoot hLeaf) :: old.map (fun w => form w.val)) =
      multiples.map (axisForm plan.scale))
    (hOldColours : (form (belowLeafRoot hLeaf) :: old.map (fun w => forkAdd (form w.val) (form (O.parent w)))).Perm
      (form (belowLeafRoot hLeaf) :: old.map (fun w => form w.val)))
    (hNewLabels : (new.map (fun w => form w.val)).Perm plan.forms)
    (hNewColours : (new.map (fun w => forkAdd (form w.val) (form (O.parent w)))).Perm plan.colours) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧
      ∀ w : {x : V // x ≠ g}, ∀ m : ℤ, form w = axisForm plan.scale m →
        m = 0 → label w.val = 0 := by
  classical
  obtain ⟨base, hPositive, hRowsNodup, hExclude, hNewPerm⟩ := two_closing_chains plan multiples
  let ev := evaluateFork base
  let a := ev (axisForm plan.scale 1)
  let label (w : V) := if hw : w ≠ g then ev (form ⟨w, hw⟩) else 0
  let vertices := belowLeafRoot hLeaf :: (old ++ new).map Subtype.val
  have hLabel (w : {x : V // x ≠ g}) : label w.val = ev (form w) := by
    simp [label, w.property]
  have hg : label g = 0 := by simp [label]
  have hP : label p = ev (form (belowLeafRoot hLeaf)) := hLabel (belowLeafRoot hLeaf)
  have hAllVertices (w : {x : V // x ≠ g}) : w ∈ vertices := by
    by_cases hw : w = belowLeafRoot hLeaf
    · exact List.mem_cons.mpr (Or.inl hw)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hCover ⟨w, hw⟩))
  have hOldValues : (label p :: old.map (fun w => label w.val.val)) = multiples.map (· * a) := by
    have h := congrArg (List.map ev) hOldLabels
    simp only [List.map_cons, List.map_map, Function.comp_def] at h
    simp only [hP, hLabel]
    rw [h]
    exact List.map_congr_left fun m _ => evaluate_axis_multiple base plan.scale m
  have hOldNo : (multiples.map (· * a)).Nodup := hMultiples.map <|
    fun _ _ h => mul_right_cancel₀ (ne_of_gt hPositive) h
  have hNewValues : (new.map (fun w => label w.val.val)).Perm (plan.forms.map ev) := by
    simpa only [hLabel, List.map_map, Function.comp_def] using hNewLabels.map ev
  have hNumericLabels : (vertices.map (fun w => label w.val)) =
      (label p :: old.map (fun w => label w.val.val)) ++ new.map (fun w => label w.val.val) := by
    simp only [vertices, List.map_cons, List.map_map, List.map_append, List.cons_append]
    rfl
  have hDistinctLabels : (vertices.map (fun w => label w.val)).Nodup := by
    rw [hNumericLabels, hOldValues]
    apply ((hNewValues.append_left _).nodup_iff).mpr
    refine List.nodup_append.mpr ⟨hOldNo, hRowsNodup, ?_⟩
    intro x hx y hy he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact hExclude m hm (he.symm ▸ hy)
  have hOldNumeric : (label p :: old.map (fun w => label w.val.val + label (O.parent w).val)).Perm
      (label p :: old.map (fun w => label w.val.val)) := by
    simpa only [hP, hLabel, List.map_cons, List.map_map, Function.comp_def,
      evaluate_fork_add, ev] using hOldColours.map ev
  have hNewNumeric : (new.map (fun w => label w.val.val + label (O.parent w).val)).Perm
      (new.map (fun w => label w.val.val)) := by
    have he : (new.map (fun w => label w.val.val + label (O.parent w).val)).Perm (plan.colours.map ev) := by
      simpa only [hLabel, List.map_map, Function.comp_def, evaluate_fork_add, ev] using hNewColours.map ev
    exact he.trans (hNewPerm.trans hNewValues.symm)
  refine ⟨label, rootedInteger_of_belowLeaf_repeated_zero hG hLeaf label hg O vertices hAllVertices
    (old ++ new) hCover hDistinctLabels ?_, ?_⟩
  · rw [hNumericLabels, List.map_append, ← List.cons_append]
    exact hOldNumeric.append hNewNumeric
  · intro w m hw hm
    subst m
    rw [hLabel, hw]
    simp [ev, evaluateFork, evaluate, axisForm]

end Lax902677Proofs

end

/-! ## Two Chain Graph -/

section

/-! Complete a partially labelled rooted tree by the two signed forests and two groups. -/

namespace Lax902677Proofs.RootedOrientation

open RootedChains TwoRootedChains

variable {W : Type*} {H : SimpleGraph W} {p : W}

structure TwoChainGraph (O : RootedOrientation H p) where
  e : O.SignedForest
  f : O.SignedForest
  first : O.ChainGroup
  second : O.ChainGroup
  strict : e.order ≠ [] ∨ f.order ≠ [] ∨
    (first.first.order ≠ [] ∧ (first.second.map ChainTree.order).getD [] ≠ []) ∨
    (second.first.order ≠ [] ∧ (second.second.map ChainTree.order).getD [] ≠ [])

namespace TwoChainGraph

variable {O : RootedOrientation H p} (S : O.TwoChainGraph)

def plan : TwoChainPlan where
  eForest := S.e.plan
  fForest := S.f.plan
  firstGroup := S.first.plan
  secondGroup := S.second.plan
  strict := by
    rcases S.strict with h | h | ⟨hX, hY⟩ | ⟨hX, hY⟩
    · exact Or.inl fun hNil => h (List.length_eq_zero_iff.mp (S.e.shifts_length.symm.trans (congrArg List.length hNil)))
    · exact Or.inr (Or.inl fun hNil => h (List.length_eq_zero_iff.mp (S.f.shifts_length.symm.trans (congrArg List.length hNil))))
    · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
      · exact fun h => hX (List.length_eq_zero_iff.mp (S.first.first.shifts_length.symm.trans (congrArg List.length h)))
      · cases hs : S.first.second with
        | none => exact False.elim (hY (by simp [hs]))
        | some b =>
          intro h
          have hb : b.shifts = [] := by simpa [ChainGroup.plan, hs] using h
          exact hY (by simpa [hs] using List.length_eq_zero_iff.mp (b.shifts_length.symm.trans (congrArg List.length hb)))
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · exact fun h => hX (List.length_eq_zero_iff.mp (S.second.first.shifts_length.symm.trans (congrArg List.length h)))
      · cases hs : S.second.second with
        | none => exact False.elim (hY (by simp [hs]))
        | some b =>
          intro h
          have hb : b.shifts = [] := by simpa [ChainGroup.plan, hs] using h
          exact hY (by simpa [hs] using List.length_eq_zero_iff.mp (b.shifts_length.symm.trans (congrArg List.length hb)))

def order : List {x : W // x ≠ p} :=
  S.first.roots ++ (S.second.roots ++ (S.e.order ++ (S.first.proper ++ (S.f.order ++ S.second.proper))))

def entries : List ({x : W // x ≠ p} × ForkForm) :=
  S.first.rootEntries true S.plan.firstForm ++ (S.second.rootEntries false S.plan.secondForm ++
    (S.e.entries true S.plan.scale ++ (S.first.properEntries true S.plan.firstForm ++
      (S.f.entries false S.plan.scale ++ S.second.properEntries false S.plan.secondForm))))

@[simp] theorem entries_keys : S.entries.map Prod.fst = S.order := by
  simp [entries, order]

theorem values_perm (value : W → ForkForm) (hEntry : ∀ r ∈ S.entries, value r.1.val = r.2) :
    (S.order.map (value ∘ Subtype.val)).Perm S.plan.forms := by
  have hR₁ := S.first.root_values true S.plan.firstForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hR₂ := S.second.root_values false S.plan.secondForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hE := S.e.values true S.plan.scale value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hG₁ := S.first.proper_values true S.plan.firstForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hF := S.f.values false S.plan.scale value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hG₂ := S.second.proper_values false S.plan.secondForm value fun r hr => by
    apply hEntry r
    simp [entries, hr]
  simp only [order, List.map_append, hR₁, hR₂, hE, hF, hG₁, hG₂, TwoChainPlan.forms, GroupPlan.rows]
  simpa only [List.append_assoc, plan] using interleave_group_roots
    ((S.plan.firstGroup.roots true).map S.plan.firstForm) ((S.plan.secondGroup.roots false).map S.plan.secondForm)
    (S.e.plan.rows.map (forestForm true S.plan.scale)) (S.f.plan.rows.map (forestForm false S.plan.scale))
    ((S.plan.firstGroup.chainRows true).map S.plan.firstForm)
    ((S.plan.secondGroup.chainRows false).map S.plan.secondForm)

theorem edge_values (value : W → ForkForm) (hEntry : ∀ r ∈ S.entries, value r.1.val = r.2)
    (hESeeds : S.e.seeds.map value = (forestParents S.e.multiples).map (forestForm true S.plan.scale))
    (hFSeeds : S.f.seeds.map value = (forestParents S.f.multiples).map (forestForm false S.plan.scale))
    (hR₁ : S.first.roots.map (value ∘ O.parent) = (S.first.plan.rootShifts true).map (axisForm S.plan.scale))
    (hR₂ : S.second.roots.map (value ∘ O.parent) = (S.second.plan.rootShifts false).map (axisForm S.plan.scale)) :
    S.order.map (fun w => forkAdd (value w.val) (value (O.parent w))) = S.plan.colours := by
  have hE := S.e.edge_values true S.plan.scale value hESeeds fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have hF := S.f.edge_values false S.plan.scale value hFSeeds fun r hr => by
    apply hEntry r
    simp [entries, hr]
  have h₁ := S.first.root_edge_values true S.plan.scale S.plan.firstForm value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) hR₁
  have h₂ := S.second.root_edge_values false S.plan.scale S.plan.secondForm value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) hR₂
  have hG₁ := S.first.proper_edge_values true S.plan.firstForm S.plan.first_form_add value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) (fun r hr => by
    apply hEntry r
    simp [entries, hr])
  have hG₂ := S.second.proper_edge_values false S.plan.secondForm S.plan.second_form_add value (fun r hr => by
    apply hEntry r
    simp [entries, hr]) (fun r hr => by
    apply hEntry r
    simp [entries, hr])
  simp only [order, List.map_append, hE, hF, h₁, h₂, hG₁, hG₂, S.plan.colours_by_block]
  rfl

end TwoChainGraph

end Lax902677Proofs.RootedOrientation

namespace Lax902677Proofs

open RootedOrientation RootedChains TwoRootedChains

private theorem axisForm_add (scale a b : ℤ) :
    axisForm scale (a + b) = forkAdd (axisForm scale a) (axisForm scale b) := by
  simp [axisForm, forkAdd, mul_add]

/-- Complete a partially assigned graph when the two forests and two groups have been
partitioned and the prescribed signs at their boundary parents hold. -/
theorem rootedInteger_of_graph_two_chains {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (S : O.TwoChainGraph)
    (old : List {x : {x : V // x ≠ g} // x ≠ belowLeafRoot hLeaf})
    (initial : {x : V // x ≠ g} → ℤ)
    (hCover : ∀ w, w ∈ old ++ S.order) (hUnique : (old ++ S.order).Nodup)
    (hOldNoDup : (initial (belowLeafRoot hLeaf) :: old.map (initial ∘ Subtype.val)).Nodup)
    (hOldColours : (initial (belowLeafRoot hLeaf) :: old.map (fun w => initial w.val + initial (O.parent w))).Perm
      (initial (belowLeafRoot hLeaf) :: old.map (initial ∘ Subtype.val)))
    (hOldParents : ∀ w ∈ old ++ S.first.roots ++ S.second.roots,
      O.parent w = belowLeafRoot hLeaf ∨ ∃ q ∈ old, q.val = O.parent w)
    (hFixedSeeds : ∀ w ∈ S.e.seeds ++ S.f.seeds,
      w = belowLeafRoot hLeaf ∨ ∃ q ∈ old, q.val = w)
    (hE : S.e.seeds.map initial = S.e.multiples.map (fun m : ℕ => -(m : ℤ)))
    (hF : S.f.seeds.map initial = S.f.multiples.map (fun m : ℕ => (m : ℤ)))
    (hFirst : S.first.roots.map (initial ∘ O.parent) = S.first.plan.rootShifts true)
    (hSecond : S.second.roots.map (initial ∘ O.parent) = S.second.plan.rootShifts false) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧
      ∀ w : {x : V // x ≠ g}, (w = belowLeafRoot hLeaf ∨ ∃ q ∈ old, q.val = w) →
        initial w = 0 → label w.val = 0 := by
  classical
  let r := belowLeafRoot hLeaf
  let ax := axisForm S.plan.scale
  let newRows := S.entries.map (fun w => (w.1.val, w.2))
  let data := (r, ax (initial r)) :: (old.map (fun w => (w.val, ax (initial w.val))) ++ newRows)
  let value (w : {x : V // x ≠ g}) := (data.lookup w).getD (ax 0)
  have hDataKeys : data.map Prod.fst = r :: (old ++ S.order).map Subtype.val := by
    have hNewKeys : newRows.map Prod.fst = S.order.map Subtype.val := by
      rw [← S.entries_keys]
      simp only [newRows, List.map_map]
      rfl
    simp [data, hNewKeys, Function.comp_def]
  have hDataNo : (data.map Prod.fst).Nodup := by
    rw [hDataKeys]
    refine List.nodup_cons.mpr ⟨?_, hUnique.map Subtype.val_injective⟩
    intro h
    obtain ⟨w, _, hw⟩ := List.mem_map.mp h
    exact w.property hw
  have hData {w : {x : V // x ≠ g}} {x : ForkForm} (h : (w, x) ∈ data) : value w = x := by
    change (data.lookup w).getD (ax 0) = x
    rw [lookup_row_of_mem _ hDataNo h]
    rfl
  have hAtRoot : value r = ax (initial r) := hData (by simp [data])
  have hOnOld (w) (hw : w ∈ old) : value w.val = ax (initial w.val) := hData (by
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hw)))
  have hSetup (w) (hw : w = r ∨ ∃ q ∈ old, q.val = w) : value w = ax (initial w) := by
    rcases hw with rfl | ⟨q, hq, rfl⟩
    · exact hAtRoot
    · exact hOnOld q hq
  have hKnownParent (w) (hw : w ∈ old ++ S.first.roots ++ S.second.roots) :
      value (O.parent w) = ax (initial (O.parent w)) := hSetup _ (hOldParents w hw)
  have hNew (w : _ × ForkForm) (hw : w ∈ S.entries) : value w.1.val = w.2 := hData (by
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hw)))
  have hOldLabelValues : (value r :: old.map (fun w => value w.val)) =
      (initial r :: old.map (initial ∘ Subtype.val)).map ax := by
    simp only [hAtRoot, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (_ :: ·) (List.map_congr_left hOnOld)
  have hOldNumericColours : (value r :: old.map (fun w => forkAdd (value w.val) (value (O.parent w)))).Perm
      (value r :: old.map (fun w => value w.val)) := by
    have he : old.map (fun w => forkAdd (value w.val) (value (O.parent w))) =
        old.map (fun w => ax (initial w.val + initial (O.parent w))) := by
      apply List.map_congr_left
      intro w hw
      rw [hOnOld w hw, hKnownParent w (by simp [hw])]
      exact (axisForm_add _ _ _).symm
    rw [he, hAtRoot]
    have hRest : old.map (fun w => value w.val) = old.map (fun w => ax (initial w.val)) :=
      List.map_congr_left hOnOld
    rw [hRest]
    simpa only [r, List.map_cons, List.map_map, Function.comp_def] using hOldColours.map ax
  have hESeeds : S.e.seeds.map value = (forestParents S.e.multiples).map (forestForm true S.plan.scale) := by
    have hMap : S.e.seeds.map value = S.e.seeds.map (ax ∘ initial) :=
      List.map_congr_left (fun w hw => hSetup _ (hFixedSeeds _ (List.mem_append_left _ hw)))
    rw [hMap, ← List.map_map, hE]
    simp [ax, forestParents, forestForm, axisForm, List.map_map, Function.comp_def]
  have hFSeeds : S.f.seeds.map value = (forestParents S.f.multiples).map (forestForm false S.plan.scale) := by
    have hMap : S.f.seeds.map value = S.f.seeds.map (ax ∘ initial) :=
      List.map_congr_left (fun w hw => hSetup _ (hFixedSeeds _ (List.mem_append_right _ hw)))
    rw [hMap, ← List.map_map, hF]
    simp [ax, forestParents, forestForm, axisForm, List.map_map, Function.comp_def]
  have hR₁ : S.first.roots.map (value ∘ O.parent) = (S.first.plan.rootShifts true).map ax := by
    have hMap : S.first.roots.map (value ∘ O.parent) = S.first.roots.map (ax ∘ initial ∘ O.parent) :=
      List.map_congr_left (fun w hw => hKnownParent w (by simp [hw]))
    rw [hMap, ← List.map_map, hFirst]
  have hR₂ : S.second.roots.map (value ∘ O.parent) = (S.second.plan.rootShifts false).map ax := by
    have hMap : S.second.roots.map (value ∘ O.parent) = S.second.roots.map (ax ∘ initial ∘ O.parent) :=
      List.map_congr_left (fun w hw => hKnownParent w (by simp [hw]))
    rw [hMap, ← List.map_map, hSecond]
  have hNewLabels : (S.order.map (fun w => value w.val)).Perm S.plan.forms := S.values_perm value hNew
  have hNewColours := S.edge_values value hNew hESeeds hFSeeds hR₁ hR₂
  obtain ⟨label, hLabel, hZero⟩ := rootedInteger_of_two_chain_forms hG hLeaf O S.plan _ hOldNoDup
    value old S.order hCover hOldLabelValues hOldNumericColours hNewLabels (List.Perm.of_eq hNewColours)
  exact ⟨label, hLabel, fun w hw hwZero => hZero w (initial w) (hSetup w hw) hwZero⟩

end Lax902677Proofs

end
