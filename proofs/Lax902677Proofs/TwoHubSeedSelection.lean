import Lax902677Proofs.Main
import Lax902677Proofs.TwoHubSeeds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! ## Two Hub Selected Graph -/

section

/-! The induced subtree used by a two-hub seed consists exactly of the hub
path and the initial segment of the chosen attached branch. -/

namespace Lax902677Proofs.TwoShift

variable {V : Type*} {G : SimpleGraph V} {g b a t : V}

def seedVertices (p : G.Walk g b) (q : G.Walk a t) : Set V :=
  {w | w ∈ p.support ++ q.support.tail}

theorem hub_mem_seedVertices_left (p : G.Walk g b) (q : G.Walk a t) : g ∈ seedVertices p q :=
  List.mem_append_left _ p.start_mem_support

theorem hub_mem_seedVertices_right (p : G.Walk g b) (q : G.Walk a t) : b ∈ seedVertices p q :=
  List.mem_append_left _ p.end_mem_support

theorem branch_support_subset_seedVertices (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support)
    {w : V} (hw : w ∈ q.support) : w ∈ seedVertices p q := by
  rw [← q.cons_tail_support] at hw
  exact (List.mem_cons.mp hw).elim (fun he => List.mem_append_left _ (he.symm ▸ ha))
    (List.mem_append_right _)

private theorem seed_tour_support [DecidableEq V] (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support) :
    {w | w ∈ (p.append (p.reverse.append ((p.takeUntil a ha).append q))).support} =
      seedVertices p q := by
  ext w
  change w ∈ _ ↔ w ∈ p.support ++ q.support.tail
  simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse, List.mem_append]
  constructor
  · rintro (hp | hp | hpre | hq)
    · exact Or.inl hp
    · exact Or.inl hp
    · exact Or.inl (p.support_takeUntil_subset_support ha hpre)
    · exact List.mem_append.mp (branch_support_subset_seedVertices p q ha hq)
  · rintro (hp | hq)
    · exact Or.inl hp
    · exact Or.inr (Or.inr (Or.inr (List.tail_subset _ hq)))

theorem seedVertices_isTree (hG : G.IsAcyclic)
    (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support) :
    (G.induce (seedVertices p q)).IsTree := by
  classical
  let tour := p.append (p.reverse.append ((p.takeUntil a ha).append q))
  have hConn : (G.induce (seedVertices p q)).Connected :=
    seed_tour_support p q ha ▸ tour.connected_induce_support
  exact { hConn with isAcyclic := hG.induce _ }

/-- Acyclicity forbids any additional edges once the selected path and branch
together connect every selected vertex. -/
theorem seedVertices_adj_iff (hG : G.IsAcyclic)
    (p : G.Walk g b) (q : G.Walk a t) (ha : a ∈ p.support) (u v : seedVertices p q) :
    (G.induce (seedVertices p q)).Adj u v ↔ s(u.val, v.val) ∈ p.edges ++ q.edges := by
  classical
  let edges : Set (Sym2 V) := {e | e ∈ p.edges ++ q.edges}
  let H := SimpleGraph.fromEdgeSet edges
  have hEdges : edges ⊆ G.edgeSet := by
    intro e he
    exact (List.mem_append.mp he).elim (fun hp => p.edges_subset_edgeSet hp)
      (fun hq => q.edges_subset_edgeSet hq)
  have hLe : H ≤ G :=
    (SimpleGraph.fromEdgeSet_le (G := G) (s := edges)).mpr (Set.sdiff_subset.trans hEdges)
  let approach := p.takeUntil a ha
  let tour := p.append (p.reverse.append (approach.append q))
  have hTourEdges (e : Sym2 V) (he : e ∈ tour.edges) : e ∈ H.edgeSet := by
    simp only [tour, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    have hIn : e ∈ edges := by
      rcases he with hp | hp | hpre | hq
      · exact List.mem_append_left _ hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_left _ (p.edges_takeUntil_subset_edges ha hpre)
      · exact List.mem_append_right _ hq
    change e ∈ (SimpleGraph.fromEdgeSet edges).edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hIn, G.not_isDiag_of_mem_edgeSet (hEdges hIn)⟩
  have hTourSites : {w | w ∈ tour.support} = seedVertices p q := seed_tour_support p q ha
  let covered := tour.transfer H hTourEdges
  have hCovered : {w | w ∈ covered.support} = seedVertices p q := by
    simpa only [covered, SimpleGraph.Walk.support_transfer] using hTourSites
  have hConn : (H.induce (seedVertices p q)).Connected := hCovered ▸ covered.connected_induce_support
  have hLe' : H.induce (seedVertices p q) ≤ G.induce (seedVertices p q) := by
    intro x y h
    exact hLe h
  have hTree : (G.induce (seedVertices p q)).IsTree :=
    { hConn.mono hLe' with isAcyclic := hG.induce _ }
  have hEq : H.induce (seedVertices p q) = G.induce (seedVertices p q) :=
    (SimpleGraph.isTree_iff_minimal_connected.mp hTree).eq_of_le hConn hLe'
  rw [← hEq]
  change H.Adj u.val v.val ↔ _
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun he => he.1, fun h => ⟨h, (G.mem_edgeSet.mp (hEdges h)).ne⟩⟩

end Lax902677Proofs.TwoShift

end

/-! ## Two Hub Graph Seed -/

section

/-! Transfer the integer hub-path seeds to the actual induced graph selected
by the hub path and its optional branch. -/

namespace Lax902677Proofs.TwoShift

variable {V : Type*} {G : SimpleGraph V} {g b a t : V}

structure GraphHubSeed (G : SimpleGraph V) (g b : V) (used : Set V) (radius : ℤ) where
  first_mem : g ∈ used
  second_mem : b ∈ used
  label : used → ℤ
  label_injective : Function.Injective label
  colour_injective : HasDistinctEdgeSums (G.induce used) label
  first_zero : label ⟨g, first_mem⟩ = 0
  second_one : label ⟨b, second_mem⟩ = 1
  radius_pos : 0 < radius
  direction : ℤ → Bool
  flow : BoundedIntegerFlow radius (Set.range label)
    (Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val)) direction

private theorem exists_map_of_nodup (xs : List V) (ys : List ℤ)
    (hl : xs.length = ys.length) (hx : xs.Nodup) :
    ∃ f : V → ℤ, xs.map f = ys := by
  classical
  let f (w : V) := ys[xs.idxOf w]?.getD 0
  refine ⟨f, List.ext_getElem (by simpa) ?_⟩
  intro i hi hi'
  have hix : i < xs.length := by simpa using hi
  rw [List.getElem_map]
  change ys[xs.idxOf (xs[i]'hix)]?.getD 0 = _
  rw [hx.idxOf_getElem, List.getElem?_eq_getElem hi']
  rfl

private theorem walk_map_edgeSum (p : G.Walk g b) (label : V → ℤ) :
    p.edges.map (edgeSum label) = pathColours (p.support.map label) := by
  induction p with
  | nil => rfl
  | @cons w v _ h q ih =>
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, List.map_cons, List.map_cons,
      edgeSum_mk, ih, ← q.cons_tail_support]
    rfl

/-- Realize a hub-path seed when the attachment vertex is given its
prescribed row and the chosen branch has the prescribed column list. -/
theorem graphSeed_of_path_and_branch {k : ℕ} {extraRows extraCols : List ℤ}
    (seed : HubPathSeed k extraRows extraCols)
    (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath) (q : G.Walk a t) (hq : q.IsPath)
    (hDisj : p.support.Disjoint q.support.tail)
    (hOrder : p.support.length = k) (hExtraLength : q.support.tail.length = extraRows.length)
    (i : ℕ) (attachLabel : ℤ)
    (hAt : p.support[i]? = some a)
    (hAttach : (0 :: seed.second :: seed.tail)[i]? = some attachLabel)
    (hCols : pathColours (attachLabel :: extraRows) = extraCols) :
    Nonempty (GraphHubSeed G g b (seedVertices p q) seed.radius) := by
  let pathRows := 0 :: seed.second :: seed.tail
  let rows := pathRows ++ extraRows
  let verts := p.support ++ q.support.tail
  have hPLen : p.support.length = pathRows.length := by
    rw [hOrder, ← seed.order_eq]
    simp [pathRows]
  have hLength : verts.length = rows.length := by
    simp [verts, rows, hPLen, hExtraLength]
  have hVNodup : verts.Nodup :=
    List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail,
      fun u hu v hv he => hDisj hu (he.symm ▸ hv)⟩
  obtain ⟨f, hf⟩ := exists_map_of_nodup verts rows hLength hVNodup
  have hSplit : p.support.map f ++ q.support.tail.map f = pathRows ++ extraRows := by
    simpa only [verts, rows, List.map_append] using hf
  have hMapP : p.support.map f = pathRows :=
    List.append_inj_left hSplit (by simpa only [List.length_map] using hPLen)
  have hMapT : q.support.tail.map f = extraRows :=
    List.append_inj_right hSplit (by simpa only [List.length_map] using hPLen)
  have hA : a ∈ p.support := List.mem_iff_getElem?.mpr ⟨i, hAt⟩
  have hFA : f a = attachLabel := by
    have h := congrArg (fun l : List ℤ => l[i]?) hMapP
    rw [List.getElem?_map, hAt] at h
    exact Option.some.inj (h.trans hAttach)
  have hMapQ : q.support.map f = attachLabel :: extraRows := by
    rw [← q.cons_tail_support, List.map_cons, hFA, hMapT]
  have hZero : f g = 0 := by
    have hHead : p.support.head? = some g := by rw [← p.cons_tail_support]; rfl
    have h := congrArg List.head? hMapP
    rw [List.head?_map, hHead] at h
    exact Option.some.inj h
  have hOne : f b = 1 := by
    have hLast : p.support.getLast? = some b := by
      rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
    have h := congrArg List.getLast? hMapP
    rw [List.getLast?_map, hLast] at h
    apply Option.some.inj
    exact h.trans (by simpa only [pathRows, List.getLast?_cons, Option.getD_some] using seed.endpoint)
  let val (w : seedVertices p q) := f w.val
  have hInj : Function.Injective val := by
    intro u v h
    apply Subtype.ext
    exact List.inj_on_of_nodup_map (show (verts.map f).Nodup by rw [hf]; exact seed.rows_nodup)
      u.property v.property h
  have hMapEdges :
      (p.edges ++ q.edges).map (edgeSum f) = pathColours pathRows ++ extraCols := by
    rw [List.map_append, walk_map_edgeSum p f, walk_map_edgeSum q f, hMapP, hMapQ, hCols]
  let liftEdge := (SimpleGraph.Embedding.induce (G := G) (seedVertices p q)).toHom.mapEdgeSet
  have hColour (e : (G.induce (seedVertices p q)).edgeSet) :
      edgeSum val e.val = edgeSum f (liftEdge e).val :=
    edgeSum_comp Subtype.val f e.val
  have hLift (e : (G.induce (seedVertices p q)).edgeSet) : (liftEdge e).val ∈ p.edges ++ q.edges := by
    rcases e with ⟨e, he⟩
    revert he
    refine e.inductionOn ?_
    intro u v he
    exact (seedVertices_adj_iff hG p q hA u v).mp he
  have hDistinct : HasDistinctEdgeSums (G.induce (seedVertices p q)) val := by
    intro e he f' hf' h
    have hLiftEq := List.inj_on_of_nodup_map (show ((p.edges ++ q.edges).map (edgeSum f)).Nodup by
      rw [hMapEdges]; exact seed.cols_nodup) (hLift ⟨e, he⟩) (hLift ⟨f', hf'⟩)
      ((hColour ⟨e, he⟩).symm.trans (h.trans (hColour ⟨f', hf'⟩)))
    exact Sym2.map.injective Subtype.val_injective hLiftEq
  have hRowRange : Set.range val = {x | x ∈ rows} := by
    ext z
    change (∃ w : seedVertices p q, f w.val = z) ↔ z ∈ rows
    rw [← hf, List.mem_map]
    constructor
    · rintro ⟨w, he⟩
      exact ⟨w.val, w.property, he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨⟨w, hw⟩, he⟩
  have hCover (e : Sym2 V) (he : e ∈ p.edges ++ q.edges) :
      ∃ old : (G.induce (seedVertices p q)).edgeSet, (liftEdge old).val = e := by
    revert he
    refine e.inductionOn ?_
    intro u v he
    have hEnds (w : V) (hw : w ∈ s(u, v)) : w ∈ seedVertices p q := by
      rcases List.mem_append.mp he with hp' | hq'
      · exact List.mem_append_left _ (p.mem_support_of_mem_edges hp' hw)
      · exact branch_support_subset_seedVertices p q hA (q.mem_support_of_mem_edges hq' hw)
    let u' : seedVertices p q := ⟨u, hEnds u (by simp)⟩
    let v' : seedVertices p q := ⟨v, hEnds v (by simp)⟩
    exact ⟨⟨s(u', v'), (seedVertices_adj_iff hG p q hA u' v').mpr he⟩, rfl⟩
  have hColRange :
      Set.range (fun e : (G.induce (seedVertices p q)).edgeSet => edgeSum val e.val) =
        {x | x ∈ pathColours pathRows ++ extraCols} := by
    ext z
    change (∃ e : (G.induce (seedVertices p q)).edgeSet, edgeSum val e.val = z) ↔
      z ∈ pathColours pathRows ++ extraCols
    rw [← hMapEdges, List.mem_map]
    constructor
    · rintro ⟨f', hf'⟩
      exact ⟨(liftEdge f').val, hLift f', (hColour f').symm.trans hf'⟩
    · rintro ⟨f', hf', he⟩
      obtain ⟨old, hold⟩ := hCover f' hf'
      exact ⟨old, (hColour old).trans (hold.symm ▸ he)⟩
  refine ⟨⟨hub_mem_seedVertices_left p q, hub_mem_seedVertices_right p q, val, hInj, hDistinct,
    hZero, hOne, seed.radius_pos, seed.direction, ?_⟩⟩
  rw [hRowRange, hColRange]
  exact seed.flow

end Lax902677Proofs.TwoShift

end

/-! ## Two Hub Branch Witness -/

section

/-! If a nonleaf lies outside a spine, some spine vertex starts a two-edge
branch whose two following vertices lie outside that spine. -/

namespace Lax902677Proofs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem two_edge_walk_isPath {a x t : V} (hax : G.Adj a x) (hxt : G.Adj x t)
    (hat : a ≠ t) : (Walk.cons hax (Walk.cons hxt .nil)).IsPath := by
  simp [Walk.isPath_def, hax.ne, hxt.ne, hat]

private theorem eq_of_two_spine_neighbors (hG : G.IsAcyclic) {g b w a c : V}
    (p : G.Walk g b) (hw : w ∉ p.support) (ha : a ∈ p.support) (hc : c ∈ p.support)
    (haw : G.Adj a w) (hwc : G.Adj w c) : a = c := by
  classical
  by_contra hac
  obtain ⟨r, hr⟩ := p.connected_induce_support.exists_isPath ⟨a, ha⟩ ⟨c, hc⟩
  let forget : G.induce {v | v ∈ p.support} →g G :=
    ⟨Subtype.val, fun h => h⟩
  have hrUp : (r.map forget).IsPath := hr.map (f := forget) Subtype.val_injective
  let viaW : G.Walk a c := .cons haw (.cons hwc .nil)
  have hViaW : viaW.IsPath := two_edge_walk_isPath haw hwc hac
  have hEq : viaW = r.map forget :=
    congrArg Subtype.val ((hG.subsingleton_path a c).elim ⟨viaW, hViaW⟩ ⟨_, hrUp⟩)
  have hwViaW : w ∈ viaW.support := by simp [viaW]
  have hwUp : w ∈ (r.map forget).support := hEq ▸ hwViaW
  rw [Walk.support_map] at hwUp
  obtain ⟨v, -, hv⟩ := List.mem_map.mp hwUp
  exact hw (hv ▸ v.property)

private theorem walk_toward_spine {g b w : V} (p : G.Walk g b) (r : G.Walk w g)
    (hw : w ∉ p.support) :
    (∃ a ∈ p.support, G.Adj a w) ∨
      ∃ a ∈ p.support, ∃ x t, x ∉ p.support ∧ t ∉ p.support ∧ G.Adj a x ∧ G.Adj x t := by
  classical
  induction r with
  | nil => exact (hw p.start_mem_support).elim
  | @cons u v _ huv _ ih =>
      by_cases hv : v ∈ p.support
      · exact Or.inl ⟨v, hv, huv.symm⟩
      · rcases ih p hv with ⟨a, ha, hav⟩ | hBranch
        · exact Or.inr ⟨a, ha, v, u, hv, hw, hav, huv.symm⟩
        · exact Or.inr hBranch

theorem exists_off_spine_two_edge_branch (hTree : G.IsTree) {g b : V} (p : G.Walk g b)
    (hNonleaf : ∃ w ∉ p.support, ¬ (G.neighborSet w).Subsingleton) :
    ∃ i ≤ p.length, ∃ x t, x ∉ p.support ∧ t ∉ p.support ∧
      G.Adj (p.getVert i) x ∧ G.Adj x t := by
  classical
  have hBranch : ∃ a ∈ p.support, ∃ x t,
      x ∉ p.support ∧ t ∉ p.support ∧ G.Adj a x ∧ G.Adj x t := by
    obtain ⟨w, hw, hNonleaf⟩ := hNonleaf
    obtain ⟨r⟩ := hTree.connected w g
    rcases walk_toward_spine p r hw with ⟨a, ha, haw⟩ | hBranch
    · obtain ⟨v, hv, z, hz, hvz⟩ := Set.not_subsingleton_iff.mp hNonleaf
      have ht : ∃ t, G.Adj w t ∧ t ≠ a := by
        by_cases hva : v = a
        · exact ⟨z, hz, fun hza => hvz (hva.trans hza.symm)⟩
        · exact ⟨v, hv, hva⟩
      obtain ⟨t, hwt, hta⟩ := ht
      have htOutside : t ∉ p.support :=
        fun ht => hta (eq_of_two_spine_neighbors hTree.isAcyclic p hw ha ht haw hwt).symm
      exact ⟨a, ha, w, t, hw, htOutside, haw, hwt⟩
    · exact hBranch
  obtain ⟨a, ha, x, t, hx, ht, hax, hxt⟩ := hBranch
  obtain ⟨i, hi, hib⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  exact ⟨i, hib, x, t, hx, ht, hi ▸ hax, hxt⟩

theorem exists_off_spine_two_edge_path (hTree : G.IsTree) {g b : V} (p : G.Walk g b)
    (hNonleaf : ∃ w ∉ p.support, ¬ (G.neighborSet w).Subsingleton) :
    ∃ i ≤ p.length, ∃ t, ∃ q : G.Walk (p.getVert i) t,
      q.length = 2 ∧ q.IsPath ∧ ∀ v ∈ q.support.tail, v ∉ p.support := by
  obtain ⟨i, hi, x, t, hx, ht, hix, hxt⟩ := exists_off_spine_two_edge_branch hTree p hNonleaf
  have hit : p.getVert i ≠ t := by
    rintro rfl
    exact ht (p.getVert_mem_support i)
  refine ⟨i, hi, t, .cons hix (.cons hxt .nil), rfl, two_edge_walk_isPath hix hxt hit, ?_⟩
  intro v hv
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact hx
  · exact ht

end Lax902677Proofs

end

/-! ## Two Hub Seed Selection -/

section

/-! Select and orient the actual graph path and branch for each bounded
two-hub seed in the manuscript. -/

namespace Lax902677Proofs.TwoShift

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {g b a t : V}

structure HubSeedSubtree (G : SimpleGraph V) (g b : V) (bound : ℤ) where
  used : Set V
  radius : ℤ
  radius_le : radius ≤ bound
  tree : (G.induce used).IsTree
  seed : GraphHubSeed G g b used radius

private def HubPathSeed.reindex {k j : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) (h : k = j) : HubPathSeed j rows cols := h ▸ seed

private theorem HubPathSeed.reindex_radius {k j : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) (h : k = j) :
    (seed.reindex h).radius = seed.radius := by cases h; rfl

private theorem HubPathSeed.lengthen_radius {k : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) : seed.lengthen.radius = 4 * seed.radius := rfl

private theorem HubPathSeed.exists_lengthened {k : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) (j : ℕ) :
    ∃ result : HubPathSeed (k + 2 * j) rows cols, result.radius = 4 ^ j * seed.radius := by
  induction j with
  | zero =>
    exact ⟨seed.reindex (by omega), by simp [HubPathSeed.reindex_radius]⟩
  | succ j ih =>
    obtain ⟨prior, hPrior⟩ := ih
    refine ⟨prior.lengthen.reindex (by omega), ?_⟩
    rw [HubPathSeed.reindex_radius, HubPathSeed.lengthen_radius, hPrior, pow_succ]
    ring

private theorem pow_radius_bound {base : ℤ} {j length : ℕ}
    (hBase : base ≤ 4) (hj : j ≤ length) : 4 ^ j * base ≤ (4 : ℤ) ^ (length + 1) := by
  calc
    _ ≤ (4 : ℤ) ^ j * 4 := mul_le_mul_of_nonneg_left hBase (by positivity)
    _ = (4 : ℤ) ^ (j + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)

private theorem subtree_of_seed {k : ℕ} {rows cols : List ℤ}
    (seed : HubPathSeed k rows cols) {bound : ℤ} (hBound : seed.radius ≤ bound)
    (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath) (q : G.Walk a t) (hq : q.IsPath)
    (hDisj : p.support.Disjoint q.support.tail)
    (hOrder : p.length + 1 = k) (hExtra : q.length = rows.length)
    (i : ℕ) (attachLabel : ℤ) (hi : i ≤ p.length) (hA : p.getVert i = a)
    (hAttach : (0 :: seed.second :: seed.tail)[i]? = some attachLabel)
    (hCols : pathColours (attachLabel :: rows) = cols) :
    Nonempty (HubSeedSubtree G g b bound) := by
  have hAt : p.support[i]? = some a := by rw [← p.getVert_eq_support_getElem? hi, hA]
  have ha : a ∈ p.support := List.mem_iff_getElem?.mpr ⟨i, hAt⟩
  have hOrder' := p.length_support.trans hOrder
  have hLength' : q.support.tail.length = rows.length := by
    rw [List.length_tail, q.length_support]
    omega
  obtain ⟨result⟩ := graphSeed_of_path_and_branch seed hG p hp q hq hDisj hOrder' hLength'
    i attachLabel hAt hAttach hCols
  exact ⟨⟨seedVertices p q, seed.radius, hBound, seedVertices_isTree hG p q ha, result⟩⟩

private theorem subtree_of_bare_path {k : ℕ} (seed : HubPathSeed k [] [])
    (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath)
    (hOrder : p.length + 1 = k) (hBound : seed.radius ≤ (4 : ℤ) ^ (p.length + 1)) :
    Nonempty (HubSeedSubtree G g b ((4 : ℤ) ^ (p.length + 1))) :=
  subtree_of_seed seed hBound hG p hp (SimpleGraph.Walk.nil : G.Walk g g)
    SimpleGraph.Walk.IsPath.nil (by simp [SimpleGraph.Walk.support]) hOrder rfl 0 0
    (Nat.zero_le _) p.getVert_zero rfl rfl

private theorem short_subtree_on_oriented_path (hG : G.IsAcyclic) (p : G.Walk g b) (hp : p.IsPath)
    (hm : p.length = 2 ∨ p.length = 4) (i : ℕ) (hi : i ≤ p.length) (hi' : p.length ≤ 2 * i)
    {x t : V} (hx : x ∉ p.support) (ht : t ∉ p.support)
    (hix : G.Adj (p.getVert i) x) (hxt : G.Adj x t) :
    Nonempty (HubSeedSubtree G g b ((4 : ℤ) ^ (p.length + 1))) := by
  let q : G.Walk (p.getVert i) t := .cons hix (.cons hxt .nil)
  have hNot : p.getVert i ≠ t := fun he => ht (he ▸ p.getVert_mem_support i)
  have hq : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp [q, SimpleGraph.Walk.support_cons, hix.ne, hxt.ne, hNot]
  have hDisj : p.support.Disjoint q.support.tail := by
    intro w hw hqmem
    change w ∈ [x, t] at hqmem
    simpa [hx, ht] using List.mem_cons.mp hqmem |>.elim
      (fun h => hx (h ▸ hw)) (fun h => ht ((List.mem_singleton.mp h) ▸ hw))
  rcases hm with hm | hm
  · have hiCases : i = 1 ∨ i = 2 := by omega
    rcases hiCases with rfl | rfl
    · exact subtree_of_seed midpoint_two_edge_seed (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 1 2 hi rfl rfl rfl
    · exact subtree_of_seed endpoint_two_edge_seed (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 2 1 hi rfl rfl rfl
  · have hiCases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hiCases with rfl | rfl | rfl
    · have hDisj' : p.support.Disjoint hix.toWalk.support.tail := by
        intro w hw hm
        rw [hix.support_toWalk] at hm
        have he : w = x := List.mem_singleton.mp hm
        exact hx (he ▸ hw)
      exact subtree_of_seed midpoint_four_edge_seed (by rw [hm]; decide) hG p hp hix.toWalk
        hix.isPath_toWalk hDisj' (by omega) rfl 2 (-2) hi rfl rfl rfl
    · exact subtree_of_seed midpoint_two_edge_seed.lengthen (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 3 2 hi rfl rfl rfl
    · exact subtree_of_seed endpoint_two_edge_seed.lengthen (by rw [hm]; decide) hG p hp q hq hDisj
        (by omega) rfl 4 1 hi rfl rfl rfl

/-- Pick the appropriate bare path or short-branch seed. Reversing the path
places the selected branch in the half nearer the second hub. -/
theorem exists_hub_seed_subtree (hTree : G.IsTree) (p : G.Walk g b) (hp : p.IsPath) (hgb : g ≠ b)
    (hNonleaf : ∃ w ∉ p.support, ¬ (G.neighborSet w).Subsingleton) :
    Nonempty (HubSeedSubtree G g b ((4 : ℤ) ^ (p.length + 1))) ∨
      Nonempty (HubSeedSubtree G b g ((4 : ℤ) ^ (p.length + 1))) := by
  have hPositive : 0 < p.length := p.not_nil_iff_lt_length.mp (p.not_nil_of_ne hgb)
  by_cases hOdd : p.length % 2 = 1
  · let j := (p.length - 1) / 2
    have hOrder : p.length + 1 = 2 + 2 * j := by dsimp [j]; omega
    obtain ⟨seed, hRadius⟩ := edge_seed.exists_lengthened j
    exact Or.inl (subtree_of_bare_path seed hTree.isAcyclic p hp hOrder
      (hRadius ▸ pow_radius_bound (by decide) (by dsimp [j]; omega)))
  · by_cases hLarge : 6 ≤ p.length
    · let j := (p.length - 6) / 2
      have hOrder : p.length + 1 = 7 + 2 * j := by dsimp [j]; omega
      obtain ⟨seed, hRadius⟩ := six_edge_seed.exists_lengthened j
      exact Or.inl (subtree_of_bare_path seed hTree.isAcyclic p hp hOrder
        (hRadius ▸ pow_radius_bound (by decide) (by dsimp [j]; omega)))
    · have hm : p.length = 2 ∨ p.length = 4 := by omega
      obtain ⟨i, hi, x, t, hx, ht, hix, hxt⟩ := exists_off_spine_two_edge_branch hTree p hNonleaf
      by_cases hi' : p.length ≤ 2 * i
      · exact Or.inl (short_subtree_on_oriented_path hTree.isAcyclic p hp hm i hi hi' hx ht hix hxt)
      · let j := p.length - i
        have hj : j ≤ p.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
        have hj' : p.reverse.length ≤ 2 * j := by rw [SimpleGraph.Walk.length_reverse]; dsimp [j]; omega
        have hm' : p.reverse.length = 2 ∨ p.reverse.length = 4 := by simpa using hm
        have ha : p.reverse.getVert j = p.getVert i := by
          rw [SimpleGraph.Walk.getVert_reverse, show p.length - j = i by dsimp [j]; omega]
        have hOpp := short_subtree_on_oriented_path hTree.isAcyclic p.reverse hp.reverse hm' j hj hj'
          (by simpa using hx) (by simpa using ht) (ha.symm ▸ hix) hxt
        exact Or.inr (by simpa using hOpp)

end Lax902677Proofs.TwoShift

end
