import Lax902677Proofs.Core.OrdinaryBudget
import Lax902677Proofs.Core.PlaceCounts

/-! Allocate the reserved repairs, the last missing-minimum site, and
the remaining bounded classes of closing places. -/

namespace Lax902677Proofs.Compact

variable {A : Type*} [DecidableEq A]

structure ReservedPlaces (sites : Finset A) (requests saved : ℕ) where
  repairs : (Fin requests × Fin 2) ↪ sites
  last : Fin saved ↪ sites
  remaining : Finset A
  repairs_disjoint_last : Disjoint (Set.range repairs) (Set.range last)
  remaining_spec : ∀ v, v ∈ remaining ↔ ∃ h : v ∈ sites,
    (⟨v,h⟩ : sites) ∉ Set.range repairs ∧ (⟨v,h⟩ : sites) ∉ Set.range last
  remaining_card : remaining.card = sites.card-(2*requests+saved)

theorem exists_reserved_places (sites : Finset A) (requests saved : ℕ)
    (h : 2*requests+saved ≤ sites.card) :
    Nonempty (ReservedPlaces sites requests saved) := by
  classical
  let T := (Fin requests × Fin 2) ⊕ Fin saved
  have hCard : Fintype.card T = 2*requests+saved := by
    simp [T,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
  obtain ⟨e⟩ : Nonempty (T ↪ sites) :=
    Function.Embedding.nonempty_of_card_le (by rw [hCard]; simpa)
  let repairs : (Fin requests × Fin 2) ↪ sites := ⟨fun t => e (Sum.inl t),
    fun _ _ he => Sum.inl.inj (e.injective he)⟩
  let last : Fin saved ↪ sites := ⟨fun t => e (Sum.inr t),
    fun _ _ he => Sum.inr.inj (e.injective he)⟩
  let used : Finset A := Finset.univ.image (fun t : T => (e t).val)
  have hUsed : used ⊆ sites := by
    intro v hv
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hv
    exact (e t).property
  have hUsedCard : used.card = 2*requests+saved := by
    rw [Finset.card_image_of_injective _ (fun a b he => e.injective (Subtype.ext he)),
      Finset.card_univ,hCard]
  refine ⟨⟨repairs,last,sites \ used,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact Sum.inr_ne_inl (e.injective hb)
  · intro v
    rw [Finset.mem_sdiff]
    constructor
    · rintro ⟨hv,hn⟩
      refine ⟨hv,?_,?_⟩
      · rintro ⟨t,ht⟩
        exact hn (Finset.mem_image.mpr ⟨Sum.inl t,Finset.mem_univ _,congrArg Subtype.val ht⟩)
      · rintro ⟨t,ht⟩
        exact hn (Finset.mem_image.mpr ⟨Sum.inr t,Finset.mem_univ _,congrArg Subtype.val ht⟩)
    · rintro ⟨hv,hR,hL⟩
      refine ⟨hv,?_⟩
      rintro hm
      obtain ⟨t,_,he⟩ := Finset.mem_image.mp hm
      rcases t with a|b
      · exact hR ⟨a,Subtype.ext he⟩
      · exact hL ⟨b,Subtype.ext he⟩
  · rw [Finset.card_sdiff_of_subset hUsed,hUsedCard]

theorem closing_places_after_repairs (sites : Finset A) {t fixed : ℕ}
    (hLarge : 10000 ≤ t) (hFixed : ordinaryDepth*fixed ≤ 300*t)
    (hSites : t ≤ 400*sites.card) {requests saved : ℕ}
    (hRequests : requests ≤ fixed+1) (hSaved : saved ≤ 1) :
    ∃ R : ReservedPlaces sites requests saved, t ≤ 800*R.remaining.card := by
  have hb := enough_after_repairs hLarge hFixed hSites
  have h : 2*requests+saved ≤ sites.card := by omega
  obtain ⟨R⟩ := exists_reserved_places sites requests saved h
  refine ⟨R,?_⟩
  rw [R.remaining_card]
  omega

theorem closing_blocks_by_class [Fintype A] {classes : ℕ} (sites : Finset A) (key : A → Fin classes) :
    ∃ blocks : SiblingBlocks sites key 9, sites.card ≤ 9*blocks.blocks.card+8*classes := by
  obtain ⟨blocks⟩ := exists_sibling_blocks sites key (by decide : 0 < 9)
  have h := Finset.card_le_univ (sites.image key)
  rw [Fintype.card_fin] at h
  exact ⟨blocks,by have := blocks.count; omega⟩

end Lax902677Proofs.Compact
