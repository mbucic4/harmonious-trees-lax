import Mathlib.Tactic

/-! Arithmetic of the ordinary-case place and repair counts. -/

namespace Lax902677Proofs.Compact

def ordinaryDepth : ℕ := 1000000

theorem enough_after_repairs {t fixed places : ℕ}
    (hLarge : 10000 ≤ t) (hFixed : ordinaryDepth*fixed ≤ 300*t)
    (hPlaces : t ≤ 400*places) :
    let repairs := 2*(fixed+1)+1
    repairs < places ∧ t ≤ 800*(places-repairs) := by
  simp only [ordinaryDepth] at hFixed
  dsimp
  omega

theorem enough_trunk_places {t split places : ℕ}
    (hLarge : 1000 ≤ t) (hSplit : ordinaryDepth*split ≤ 5*t)
    (hCover : t-1 ≤ 150*places+149*split) :
    t ≤ 200*places := by
  simp only [ordinaryDepth] at hSplit
  omega

theorem short_edges_budget {t split short : ℕ}
    (hSplit : ordinaryDepth*split ≤ 5*t)
    (hShort : short ≤ 53*split) :
    ordinaryDepth*short ≤ 265*t := by
  simp only [ordinaryDepth] at *
  omega

theorem enough_sibling_places {t predecessors retained blocks : ℕ}
    (hDominant : ordinaryDepth*predecessors ≤ t) (hRetained : t ≤ 2*retained)
    (hBlocks : retained ≤ 8*blocks+7*predecessors) :
    t ≤ 400*blocks := by
  simp only [ordinaryDepth] at hDominant
  omega

end Lax902677Proofs.Compact
