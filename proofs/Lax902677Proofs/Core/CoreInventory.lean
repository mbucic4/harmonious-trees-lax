import Lax902677Proofs.Core.CoreForms
import Lax902677Proofs.RootedOrientation

/-! Partition the labels and colours of a rooted core into the shared
values at zero and the open arrows on the remaining edges. -/

namespace Lax902677Proofs.RootedOrientation

open RankedAffine

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] {g : V}

noncomputable def rootChildren (O : Lax902677Proofs.RootedOrientation G g) : List {v : V // v ≠ g} :=
  (Finset.univ.filter fun v => O.parent v = g).toList

noncomputable def otherChildren (O : Lax902677Proofs.RootedOrientation G g) : List {v : V // v ≠ g} :=
  (Finset.univ.filter fun v => O.parent v ≠ g).toList

theorem otherChildren_length_add_one (O : Lax902677Proofs.RootedOrientation G g) :
    O.otherChildren.length + 1 ≤ Fintype.card V := by
  have hCount : Nat.card {v : V // v ≠ g} + 1 = Nat.card V := by
    have h := Set.ncard_compl_add_ncard ({g} : Set V)
    rw [Set.ncard_singleton] at h
    exact h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hCount
  have hKids : O.otherChildren.length ≤ Fintype.card {v : V // v ≠ g} := by
    rw [otherChildren, Finset.length_toList, ← Finset.card_univ]
    exact Finset.card_filter_le _ _
  omega

theorem child_in_rankedEdges (O : Lax902677Proofs.RootedOrientation G g) {v : {v : V // v ≠ g}}
    (hv : O.parent v ≠ g) : O.edgeFromChild v ∈ rankedEdges G g Finset.univ := by
  rw [mem_rankedEdges]
  refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, ?_⟩
  · have h : (O.edgeFromChild v).val.out.1 ∈ s(v.val, O.parent v) := Sym2.out_fst_mem _
    exact (Sym2.mem_iff.mp h).elim (fun he => he ▸ v.property) (fun he => he ▸ hv)
  · have h : (O.edgeFromChild v).val.out.2 ∈ s(v.val, O.parent v) := Sym2.out_snd_mem _
    exact (Sym2.mem_iff.mp h).elim (fun he => he ▸ v.property) (fun he => he ▸ hv)

private theorem child_lists_disjoint (O : Lax902677Proofs.RootedOrientation G g) :
    (O.rootChildren ++ O.otherChildren).Nodup := by
  classical
  refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
  intro a ha b hb h
  subst b
  simp only [rootChildren, otherChildren, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hb
  exact hb ha

def childColour (O : Lax902677Proofs.RootedOrientation G g) (label : V → ℤ)
    (v : {v : V // v ≠ g}) : ℤ := label v.val + label (O.parent v)

theorem core_inventory (O : Lax902677Proofs.RootedOrientation G g) (hG : G.IsTree)
    (label : V → ℤ) (hZero : label g = 0)
    (hDistinct : Set.InjOn (keyValue label)
      (keys Finset.univ (rankedEdges G g Finset.univ) : Set (V ⊕ G.edgeSet))) :
    let shared := O.rootChildren.map (label ∘ Subtype.val)
    let sources := O.otherChildren.map (label ∘ Subtype.val)
    let targets := O.otherChildren.map (O.childColour label)
    Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      Set.range label = {x | x ∈ 0 :: shared ++ sources} ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = {x | x ∈ shared ++ targets} ∧
      (0 :: shared ++ (sources ++ targets)).Nodup := by
  classical
  let shared := O.rootChildren.map (label ∘ Subtype.val)
  let sources := O.otherChildren.map (label ∘ Subtype.val)
  let targets := O.otherChildren.map (O.childColour label)
  have hInj : Function.Injective label := fun u v h => Sum.inl.inj (hDistinct
    (mem_key_left.mpr (Finset.mem_univ u)) (mem_key_left.mpr (Finset.mem_univ v)) h)
  have hRow (v : {v : V // v ≠ g}) (hv : O.parent v = g) : O.childColour label v = label v.val :=
    by simp [childColour, hv, hZero]
  have hTarget (a b : {v : V // v ≠ g}) (ha : O.parent a ≠ g) (hb : O.parent b ≠ g)
      (he : O.childColour label a = O.childColour label b) : a = b := by
    apply O.edgeFromChild_injective
    apply Sum.inr.inj
    exact hDistinct (mem_key_right.mpr (O.child_in_rankedEdges ha)) (mem_key_right.mpr (O.child_in_rankedEdges hb)) he
  have hSep (a : V) (b : {v : V // v ≠ g}) (hb : O.parent b ≠ g) : label a ≠ O.childColour label b := by
    intro he
    have h := hDistinct (mem_key_left.mpr (Finset.mem_univ a))
      (mem_key_right.mpr (O.child_in_rankedEdges hb)) he
    contradiction
  have hChild (v : {v : V // v ≠ g}) : v ∈ O.rootChildren ↔ O.parent v = g := by simp [rootChildren]
  have hOther (v : {v : V // v ≠ g}) : v ∈ O.otherChildren ↔ O.parent v ≠ g := by simp [otherChildren]
  refine ⟨hInj, ?_, ?_, ?_, ?_⟩
  · intro e he f hf h
    obtain ⟨a, hae⟩ := (O.edgeEquiv hG).surjective ⟨e, he⟩
    obtain ⟨b, hbe⟩ := (O.edgeEquiv hG).surjective ⟨f, hf⟩
    have ha' : (O.edgeFromChild a).val = e := congrArg Subtype.val hae
    have hb' : (O.edgeFromChild b).val = f := congrArg Subtype.val hbe
    rw [← ha', ← hb'] at h ⊢
    change O.childColour label a = O.childColour label b at h
    by_cases ha : O.parent a = g <;> by_cases hb : O.parent b = g
    · rw [hRow a ha, hRow b hb] at h
      have hab : a = b := Subtype.ext (hInj h)
      rw [hab]
    · rw [hRow a ha] at h
      exact (hSep _ b hb h).elim
    · rw [hRow b hb] at h
      exact (hSep _ a ha h.symm).elim
    · rw [hTarget a b ha hb h]
  · ext x
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v = g
      · simp [hv, hZero]
      · let w : {v : V // v ≠ g} := ⟨v, hv⟩
        by_cases hw : O.parent w = g
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ((hChild w).mpr hw)))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ((hOther w).mpr hw)))
    · intro hx
      rcases List.mem_cons.mp hx with he | h
      · exact ⟨g, hZero.trans he.symm⟩
      · rcases List.mem_append.mp h with h | h <;>
          obtain ⟨v, _, hEq⟩ := List.mem_map.mp h <;> exact ⟨v.val, hEq⟩
  · ext x
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨v, rfl⟩ := (O.edgeEquiv hG).surjective e
      change O.childColour label v ∈ shared ++ targets
      by_cases h : O.parent v = g
      · rw [hRow v h]
        exact List.mem_append_left _ (List.mem_map_of_mem ((hChild v).mpr h))
      · exact List.mem_append_right _ (List.mem_map_of_mem ((hOther v).mpr h))
    · intro hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨v, hv, he⟩ := List.mem_map.mp h
        exact ⟨O.edgeFromChild v, (hRow v ((hChild v).mp hv)).trans he⟩
      · obtain ⟨v, _, he⟩ := List.mem_map.mp h
        exact ⟨O.edgeFromChild v, he⟩
  · have hKids : (shared ++ sources).Nodup := by
      rw [show shared ++ sources = (O.rootChildren ++ O.otherChildren).map (label ∘ Subtype.val) by simp [shared, sources]]
      exact (child_lists_disjoint O).map (hInj.comp Subtype.val_injective)
    suffices h : ((0 :: (shared ++ sources)) ++ targets).Nodup by
      simpa only [List.cons_append, List.append_assoc] using h
    refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨?_, hKids⟩, ?_, ?_⟩
    · intro h
      rcases List.mem_append.mp h with h | h <;>
        obtain ⟨v, _, he⟩ := List.mem_map.mp h <;> exact v.property (hInj (he.trans hZero.symm))
    · apply (List.nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr
      exact fun _ ha _ hb he => hTarget _ _ ((hOther _).mp ha) ((hOther _).mp hb) he
    · intro a ha b hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ha with rfl | hm
      · rw [← hZero]
        exact hSep g v ((hOther v).mp hv)
      · rcases List.mem_append.mp hm with hm | hm <;>
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm <;> exact hSep w.val v ((hOther v).mp hv)

end Lax902677Proofs.RootedOrientation
