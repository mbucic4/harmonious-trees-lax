import Lax902677Proofs.Core.DenseLeafJointSample
import Lax902677Proofs.Core.DenseVertexStep
import Lax902677Proofs.MissingColour

/-! ## Dense Missing Colour -/

section

/-! The held vertices control the missing color through explicit affine updates. -/

open Finset
open scoped BigOperators

namespace Lax902677Proofs.CompactDense

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

theorem reservedColour_insert_label (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) (hv : v ∉ S) (r : ℕ) (old : V → ZMod n) (x : ZMod n) :
    reservedColour G (insert v S) r (Function.update old v x) =
      reservedColour G S r old - ((G.degree v : ZMod n)-(r : ZMod n))*x := by
  have hSum : (∑ w ∈ S, ((G.degree w : ZMod n)-(r : ZMod n))*Function.update old v x w) =
      ∑ w ∈ S, ((G.degree w : ZMod n)-(r : ZMod n))*old w := by
    apply sum_congr rfl
    intro w hw
    rw [Function.update_of_ne (fun h : w=v => hv (h ▸ hw))]
  rw [reservedColour,reservedColour,sum_insert hv,Function.update_self,hSum]
  ring

theorem reservedColour_insert_two_leaves (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v w : V) (hv : v ∉ S) (hw : w ∉ S) (hne : w ≠ v)
    (hV : G.degree v=1) (hW : G.degree w=1) (old : V → ZMod n) (x y : ZMod n) :
    reservedColour G (insert w (insert v S)) 2 (Function.update (Function.update old v x) w y) =
      reservedColour G S 2 old+x+y := by
  have hAway : w ∉ insert v S := fun h => (mem_insert.mp h).elim hne hw
  rw [reservedColour_insert_label G _ w hAway 2,reservedColour_insert_label G S v hv 2,hV,hW]
  push_cast
  ring

end Lax902677Proofs.CompactDense

end

/-! ## Dense Held Step -/

section

/-! Insert the held nonleaf while keeping the colour it determines unused. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem insert_dense_held_nonleaf (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V)
    (f : V → ZMod n) (hPart : DensePartial T S f) (v : V) (hv : v ∉ S)
    (d : Fin K) (hDegree : T.degree v=d.val+2)
    (a b : ZMod n) (hAdjacent : ∀ w ∈ S, T.Adj v w → f w=a ∨ f w=b)
    {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (forbidden : Finset (ZMod n))
    (hLabels : ∀ w ∈ S.image f, draw w=2 → w ∈ forbidden)
    (hColours : ∀ w ∈ denseUsedColours T S f, draw w=2 → w ∈ forbidden)
    (hRoom : ((forbidden.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) :
    ∃ x : ZMod n, let g := Function.update f v x
      draw x=2 ∧ DensePartial T (insert v S) g ∧
      reservedColour T (insert v S) 1 g ∉ denseUsedColours T (insert v S) g ∧
      draw (reservedColour T (insert v S) 1 g)=2 ∧
      (∀ w ∈ S, T.Adj v w → draw (x+f w)=2) ∧
      (insert v S).image g=insert x (S.image f) ∧
      denseUsedColours T (insert v S) g=denseUsedColours T S f ∪
        (S ∩ T.neighborFinset v).image (fun w => x+f w) := by
  let c₀ := reservedColour T S 1 f
  obtain ⟨x,hx,hA,hB,hSpare,hAne,hBne⟩ := held_leaf_repair draw hDraw a b c₀ d forbidden hRoom
  let g := Function.update f v x
  let c := reservedColour T (insert v S) 1 g
  have hC : c=c₀-((d.val : ZMod n)+1)*x := by
    rw [show c = reservedColour T (insert v S) 1 (Function.update f v x) from rfl,
      reservedColour_insert_label T S v hv 1 f x,hDegree]
    push_cast
    ring
  have hFresh (w : V) (hw : w ∈ S) (h : T.Adj v w) : x+f w ∉ denseUsedColours T S f := by
    intro hc
    rcases hAdjacent w hw h with he | he
    · rw [he] at hc
      exact hA.2 (hColours _ hc hA.1)
    · rw [he] at hc
      exact hB.2 (hColours _ hc hB.1)
  obtain ⟨hNext,hRows,hSet⟩ := dense_vertex_extension T S f hPart v hv x (fun h => hx.2 (hLabels _ h hx.1)) hFresh
  refine ⟨x,hx.1,hNext,?_,?_,?_,hRows,hSet⟩
  · change c ∉ denseUsedColours T (insert v S) g
    rw [hSet]
    intro hc
    rcases mem_union.mp hc with he | he
    · exact hSpare.2 (hColours _ (hC ▸ he) hSpare.1)
    · obtain ⟨w,hw,he⟩ := mem_image.mp he
      obtain ⟨hS,hAdj⟩ := mem_inter.mp hw
      rcases hAdjacent w hS ((T.mem_neighborFinset _ _).mp hAdj) with h | h
      · exact hAne (hC.symm.trans (he.symm.trans (congrArg (x+·) h)))
      · exact hBne (hC.symm.trans (he.symm.trans (congrArg (x+·) h)))
  · change draw c=2
    rw [hC]
    exact hSpare.1
  · intro w hw h
    rcases hAdjacent w hw h with he | he
    · rw [he]
      exact hA.1
    · rw [he]
      exact hB.1

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Held Leaves -/

section

/-! Attach the held leaves individually while preserving the selected missing colour. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

def denseHeldBan (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → ZMod n)
    (draw : ZMod n → Fin 3) (c : ZMod n) :=
  insert c ((S.image f ∪ denseUsedColours T S f).filter (fun w => draw w=2))

theorem attach_dense_held_leaves (T : SimpleGraph V) [DecidableRel T.Adj] {r : V} {p : ℝ}
    (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (leaves : Finset V) (hLeaf : ∀ v ∈ leaves, IsLeafAt T v r) (S : Finset V) (f : V → ZMod n)
    (hr : r ∈ S) (hAway : Disjoint leaves S) (hPart : DensePartial T S f) (c : ZMod n)
    (hc : c=reservedColour T S 1 f) (hC : c ∉ denseUsedColours T S f)
    (hBudget : (denseHeldBan T S f draw c).card+2*leaves.card ≤ B) :
    ∃ g : V → ZMod n, DensePartial T (leaves ∪ S) g ∧ c=reservedColour T (leaves ∪ S) 1 g ∧
      c ∉ denseUsedColours T (leaves ∪ S) g ∧ (∀ w ∈ S, g w=f w) ∧
      (denseHeldBan T (leaves ∪ S) g draw c).card ≤ (denseHeldBan T S f draw c).card+2*leaves.card := by
  induction leaves using Finset.induction_on generalizing S f with
  | empty => exact ⟨f,by simpa using hPart,by simpa using hc,by simpa using hC,fun _ _ => rfl,by simp⟩
  | @insert v rest hvRest ih =>
    have hv : v ∉ S := fun h => disjoint_left.mp hAway (mem_insert_self _ _) h
    let newS := insert v S
    let F := denseHeldBan T S f draw c
    have hF : F.card ≤ B := by change F.card+2*(insert v rest).card ≤ B at hBudget; omega
    have hAllowance : ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 :=
      (show ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ ((B*(3+K)+2*(1+K) : ℕ) : ℝ) by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ hF) _).trans hRoom
    obtain ⟨x,hx,hXA,_,_,_,_⟩ := held_leaf_repair draw hDraw (f r) (f r) 0 ⟨0,hK⟩ F hAllowance
    let next := Function.update f v x
    let color := x+f r
    have hNonLabel : x ∉ S.image f := fun h => hx.2 (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_union_left _ h,hx.1⟩))
    have hEdge := hLeaf v (mem_insert_self _ _)
    have hFresh (w : V) (_ : w ∈ S) (h : T.Adj v w) : x+f w ∉ denseUsedColours T S f := by
      rw [hEdge.2 w h]
      exact fun h => hXA.2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ h,hXA.1⟩))
    obtain ⟨hNext,hRows,hCols⟩ := dense_vertex_extension T S f hPart v hv x hNonLabel hFresh
    have hNeighbours : S ∩ T.neighborFinset v = {r} := by
      ext w
      simp only [mem_inter,mem_singleton,T.mem_neighborFinset]
      exact ⟨fun h => hEdge.2 w h.2,fun h => h.symm ▸ ⟨hr,hEdge.1⟩⟩
    rw [hNeighbours,image_singleton] at hCols
    change denseUsedColours T newS next=denseUsedColours T S f ∪ {color} at hCols
    have hC' : c ∉ denseUsedColours T newS next := by
      rw [hCols]
      intro h
      rcases mem_union.mp h with h | h
      · exact hC h
      · apply hXA.2
        change color ∈ F
        rw [← mem_singleton.mp h]
        exact mem_insert_self _ _
    have hc' : c=reservedColour T newS 1 next := by
      have hDeg : T.degree v=1 := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mpr ⟨r,hEdge.1,hEdge.2⟩
      change c=reservedColour T (insert v S) 1 (Function.update f v x)
      rw [reservedColour_insert_label T S v hv 1 f x,hDeg]
      simpa using hc
    have hBan : (denseHeldBan T newS next draw c).card ≤ F.card+2 := by
      have hSub : denseHeldBan T newS next draw c ⊆ insert x (insert color F) := by
        intro w hw
        rw [denseHeldBan,hRows,hCols] at hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · obtain ⟨ha,hb⟩ := mem_filter.mp hw
          rcases mem_union.mp ha with ha | ha
          · rcases mem_insert.mp ha with rfl | ha
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ ha,hb⟩)))
          · rcases mem_union.mp ha with ha | ha
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ ha,hb⟩)))
            · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp ha)))
      exact (card_le_card hSub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
    have hAway' : Disjoint rest newS := disjoint_left.mpr fun w hw hs =>
      (mem_insert.mp hs).elim (fun h => hvRest (h ▸ hw)) (fun h => disjoint_left.mp hAway (mem_insert_of_mem hw) h)
    have hBudget' : (denseHeldBan T newS next draw c).card+2*rest.card ≤ B := by
      rw [card_insert_of_notMem hvRest] at hBudget
      change F.card+2*(rest.card+1) ≤ B at hBudget
      omega
    obtain ⟨g,hFull,hBalance,hColor,hExt,hCount⟩ := ih (fun w hw => hLeaf w (mem_insert_of_mem hw))
      newS next (mem_insert_of_mem hr) hAway' hNext hc' hC' hBudget'
    have hSet : rest ∪ newS=insert v rest ∪ S := by ext w; simp [newS]
    rw [hSet] at hFull hBalance hColor hCount
    refine ⟨g,hFull,hBalance,hColor,fun w hw => ?_,?_⟩
    · exact (hExt w (mem_insert_of_mem hw)).trans (Function.update_of_ne (fun h : w=v => hv (h ▸ hw)) _ _)
    · rw [card_insert_of_notMem hvRest]
      change (denseHeldBan T (insert v rest ∪ S) g draw c).card ≤ F.card+2*(rest.card+1)
      omega

end

end Lax902677Proofs.CompactDense

end

/-! ## Dense Leaf Repair Batch -/

section

/-! Repair a collection of unrelated vertices with at most two earlier neighbours. -/

open Finset
open scoped Classical

namespace Lax902677Proofs.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n K : ℕ} [NeZero n]

theorem two_values_cover {A : Type*} [DecidableEq A] [Nonempty A] (s : Finset A) (h : s.card ≤ 2) :
    ∃ a b, ∀ w ∈ s, w=a ∨ w=b := by
  by_cases hS : s.Nonempty
  · obtain ⟨a,ha⟩ := hS
    let rest := s.erase a
    have hs : rest.card ≤ 1 := by rw [card_erase_of_mem ha]; omega
    by_cases hR : rest.Nonempty
    · obtain ⟨b,hb⟩ := hR
      exact ⟨a,b,fun w hw => by
        by_cases he : w=a
        · exact Or.inl he
        · exact Or.inr (card_le_one_iff.mp hs (mem_erase.mpr ⟨he,hw⟩) hb)⟩
    · exact ⟨a,a,fun w hw => Or.inl (by by_contra h; exact hR ⟨w,mem_erase.mpr ⟨h,hw⟩⟩)⟩
  · exact ⟨Classical.choice ‹Nonempty A›,Classical.choice ‹Nonempty A›,fun w hw => (hS ⟨w,hw⟩).elim⟩

theorem repair_dense_leaf_vertex (T : SimpleGraph V) [DecidableRel T.Adj] (draw : ZMod n → Fin 3)
    {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (S : Finset V) (f : V → ZMod n) (hPart : DensePartial T S f) (c : ZMod n)
    (v : V) (hv : v ∉ S) (hEarlier : (S ∩ T.neighborFinset v).card ≤ 2)
    (hRoom : ((((denseHeldBan T S f draw c).card*(3+K)+2*(1+K) : ℕ)) : ℝ) ≤ (n : ℝ)*p^4/2) :
    ∃ x, let g := Function.update f v x
      DensePartial T (insert v S) g ∧ draw x=2 ∧
      (∀ w ∈ S, T.Adj v w → draw (x+f w)=2 ∧ x+f w ≠ c) ∧
      (c ∉ denseUsedColours T S f → c ∉ denseUsedColours T (insert v S) g) ∧
      (∀ y ∈ denseUsedColours T (insert v S) g, draw y ≠ 2 → y ∈ denseUsedColours T S f) ∧
      (denseHeldBan T (insert v S) g draw c).card ≤ (denseHeldBan T S f draw c).card+3 := by
  let W := S ∩ T.neighborFinset v
  let F := denseHeldBan T S f draw c
  obtain ⟨a,b,hCover⟩ := two_values_cover (W.image f) (card_image_le.trans hEarlier)
  obtain ⟨x,hx,ha,hb,_,_,_⟩ := held_leaf_repair draw hDraw a b 0 ⟨0,hK⟩ F hRoom
  let g := Function.update f v x
  have hValues (w : V) (hw : w ∈ S) (h : T.Adj v w) : draw (x+f w)=2 ∧ x+f w ∉ F := by
    have hh := hCover (f w) (mem_image_of_mem _ (mem_inter.mpr ⟨hw,(T.mem_neighborFinset v w).mpr h⟩))
    exact hh.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  have hLabel : x ∉ S.image f := fun he => hx.2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ he,hx.1⟩))
  have hColour (w : V) (hw : w ∈ S) (h : T.Adj v w) : x+f w ∉ denseUsedColours T S f := fun hc =>
    (hValues w hw h).2 (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hc,(hValues w hw h).1⟩))
  obtain ⟨hG,hLabels,hColours⟩ := dense_vertex_extension T S f hPart v hv x hLabel hColour
  have hC (w : V) (hw : w ∈ S) (h : T.Adj v w) : x+f w ≠ c :=
    fun he => (hValues w hw h).2 (he.symm ▸ mem_insert_self _ _)
  refine ⟨x,hG,hx.1,fun w hw h => ⟨(hValues w hw h).1,hC w hw h⟩,?_,?_,?_⟩
  · intro h
    rw [hColours]
    intro hz
    rcases mem_union.mp hz with hz | hz
    · exact h hz
    · obtain ⟨w,hw,hz⟩ := mem_image.mp hz
      exact hC w (mem_inter.mp hw).1 ((T.mem_neighborFinset _ _).mp (mem_inter.mp hw).2) hz
  · intro y hy hn
    rw [hColours] at hy
    rcases mem_union.mp hy with hy | hy
    · exact hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (hn (hValues w (mem_inter.mp hw).1 ((T.mem_neighborFinset _ _).mp (mem_inter.mp hw).2)).1).elim
  · let new := W.image (fun w => x+f w)
    have hSub : denseHeldBan T (insert v S) g draw c ⊆ insert x (F ∪ new) := by
      intro z hz
      rw [denseHeldBan,hLabels,hColours] at hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_insert_of_mem (mem_union_left _ (mem_insert_self _ _))
      · obtain ⟨hm,hz⟩ := mem_filter.mp hz
        rcases mem_union.mp hm with hm | hm
        · rcases mem_insert.mp hm with rfl | hm
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ hm,hz⟩)))
        · rcases mem_union.mp hm with hm | hm
          · exact mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ hm,hz⟩)))
          · exact mem_insert_of_mem (mem_union_right _ hm)
    have hNew : new.card ≤ 2 := card_image_le.trans hEarlier
    exact (card_le_card hSub).trans ((card_insert_le _ _).trans (by
      have h := card_union_le F new
      change (F ∪ new).card+1 ≤ F.card+3
      omega))

theorem repair_dense_leaf_independent (T : SimpleGraph V) [DecidableRel T.Adj] (draw : ZMod n → Fin 3)
    {p : ℝ} (hDraw : HeldLeafSuccess (K := K) p draw) (hK : 0 < K)
    (B : ℕ) (hRoom : ((B*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2)
    (R S : Finset V) (hDisj : Disjoint R S) (hIndependent : ∀ v ∈ R, ∀ w ∈ R, ¬T.Adj v w)
    (hEarlier : ∀ v ∈ R, (S ∩ T.neighborFinset v).card ≤ 2) (f : V → ZMod n) (hPart : DensePartial T S f)
    (c : ZMod n) (hBudget : (denseHeldBan T S f draw c).card+3*R.card ≤ B) :
    ∃ g : V → ZMod n, DensePartial T (R ∪ S) g ∧ (∀ w ∈ S, g w=f w) ∧ (∀ v ∈ R, draw (g v)=2) ∧
      (∀ y ∈ denseUsedColours T (R ∪ S) g, draw y ≠ 2 → y ∈ denseUsedColours T S f) ∧
      (denseHeldBan T (R ∪ S) g draw c).card ≤ (denseHeldBan T S f draw c).card+3*R.card := by
  induction R using Finset.induction_on generalizing S f with
  | empty => exact ⟨f,by simpa using hPart,fun _ _ => rfl,by simp,by rw [empty_union]; exact fun _ hy _ => hy,by simp⟩
  | @insert v rest hvRest ih =>
    have hv : v ∉ S := fun h => disjoint_left.mp hDisj (mem_insert_self _ _) h
    let F := denseHeldBan T S f draw c
    have hF : F.card ≤ B := by change F.card+3*(insert v rest).card ≤ B at hBudget; omega
    have hAllowance : ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2 :=
      (show ((F.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ ((B*(3+K)+2*(1+K) : ℕ) : ℝ) by
        exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right _ hF) _).trans hRoom
    obtain ⟨x,hNext,hX,_,_,hColours,hF'⟩ := repair_dense_leaf_vertex T draw hDraw hK S f hPart c v hv
      (hEarlier v (mem_insert_self _ _)) hAllowance
    let next := Function.update f v x
    let newS := insert v S
    have hAway : Disjoint rest newS := disjoint_left.mpr fun w hw hs =>
      (mem_insert.mp hs).elim (fun h => hvRest (h ▸ hw)) (fun h => disjoint_left.mp hDisj (mem_insert_of_mem hw) h)
    have hSetEarlier (w : V) (hw : w ∈ rest) : newS ∩ T.neighborFinset w=S ∩ T.neighborFinset w := by
      ext z
      simp only [newS,mem_inter,mem_insert]
      refine ⟨fun ⟨h,hz⟩ => ⟨h.resolve_left (fun hz' => ?_),hz⟩,fun h => ⟨Or.inr h.1,h.2⟩⟩
      have he := (T.mem_neighborFinset w z).mp hz
      exact hIndependent w (mem_insert_of_mem hw) v (mem_insert_self _ _) (hz' ▸ he)
    have hBudget' : (denseHeldBan T newS next draw c).card+3*rest.card ≤ B := by
      rw [card_insert_of_notMem hvRest] at hBudget
      change F.card+3*(rest.card+1) ≤ B at hBudget
      change (denseHeldBan T newS next draw c).card ≤ F.card+3 at hF'
      omega
    obtain ⟨g,hFull,hExt,hDrawNew,hPres,hBan⟩ := ih newS hAway
      (fun w hw u hu => hIndependent w (mem_insert_of_mem hw) u (mem_insert_of_mem hu))
      (fun w hw => by rw [hSetEarlier w hw]; exact hEarlier w (mem_insert_of_mem hw)) next hNext hBudget'
    have hSet : rest ∪ newS=insert v rest ∪ S := by ext w; simp [newS]
    rw [hSet] at hFull hPres hBan
    refine ⟨g,hFull,fun w hw => ?_,fun w hw => ?_,fun y hy hn => hColours y (hPres y hy hn) hn,?_⟩
    · exact (hExt w (mem_insert_of_mem hw)).trans (Function.update_of_ne (fun h : w=v => hv (h ▸ hw)) _ _)
    · rcases mem_insert.mp hw with rfl | hw
      · rw [hExt w (mem_insert_self _ _)]
        simpa [next] using hX
      · exact hDrawNew w hw
    · rw [card_insert_of_notMem hvRest]
      change (denseHeldBan T (insert v rest ∪ S) g draw c).card ≤ F.card+3*(rest.card+1)
      change (denseHeldBan T newS next draw c).card ≤ F.card+3 at hF'
      omega

end

end Lax902677Proofs.CompactDense

end
