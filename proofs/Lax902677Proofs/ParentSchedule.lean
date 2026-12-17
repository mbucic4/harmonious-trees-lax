import Lax902677Proofs.RootedChains

/-!
Connecting actual parent indices in a tree enumeration to the abstract chain
calculus of the rooted integer labelling argument.
-/

namespace Lax902677Proofs.RootedChains

/-- Each new vertex's parent is one of the vertices already assigned. -/
def ValidParents (assigned : Nat) : List Nat → Prop
  | [] => True
  | p :: rest => p < assigned ∧ ValidParents (assigned + 1) rest

/-- Read each parent coefficient from the growing list of assigned labels. -/
def scheduleShifts (prior : List Coeff) (input : Coeff) : List Nat → List Coeff
  | [] => []
  | p :: rest =>
    let shift := prior[p]?.getD root
    shift :: scheduleShifts (prior ++ [input]) (plus input shift) rest

theorem scheduleShifts_length (prior : List Coeff) (input : Coeff) (parents : List Nat) :
    (scheduleShifts prior input parents).length = parents.length := by
  induction parents generalizing prior input with
  | nil => rfl
  | cons p rest ih => simp [scheduleShifts, ih]

@[simp] theorem chain_labels_length {α : Type} (add : α → α → α) (input : α) (shifts : List α) :
    (labels add input shifts).length = shifts.length := by
  induction shifts generalizing input with
  | nil => rfl
  | cons _ _ ih => simp [labels, ih]

@[simp] theorem chain_colours_length {α : Type} (add : α → α → α) (input : α) (shifts : List α) :
    (colours add input shifts).length = shifts.length := by
  induction shifts generalizing input with
  | nil => rfl
  | cons _ _ ih => simp [colours, ih]

theorem validParents_ofFn {n : Nat} (prior : Nat) (parent : Fin n → Nat)
    (h : ∀ i, parent i < prior + i.val) : ValidParents prior (List.ofFn parent) := by
  induction n generalizing prior with
  | zero => simp [ValidParents]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using h 0, ih (prior + 1) (fun i => parent i.succ) ?_⟩
    intro i
    have hi := h i.succ
    simp only [Fin.val_succ] at hi
    omega

theorem scheduleShifts_earlier {prior assigned : List Coeff} {input : Coeff} {parents : List Nat}
    (h : ValidParents prior.length parents) (hPrior : ∀ p ∈ prior, p ∈ assigned) :
    EarlierParents assigned input (scheduleShifts prior input parents) := by
  induction parents generalizing prior assigned input with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨hp, hRest⟩ := h
    have hFound : prior[p]?.getD root ∈ prior := by
      rw [List.getElem?_eq_getElem hp]
      exact List.getElem_mem _
    refine ⟨hPrior _ hFound, ih (by simpa using hRest) ?_⟩
    intro q hq
    rcases List.mem_append.mp hq with hIn | hLast
    · exact List.mem_cons_of_mem _ (hPrior _ hIn)
    · simpa using Or.inl (List.mem_singleton.mp hLast)

/-- Looking up parent shifts in the final label list gives the same recorded shifts. -/
theorem scheduleShifts_eq_final_lookup {prior : List Coeff} {input : Coeff} {parents : List Nat}
    (h : ValidParents prior.length parents) :
    let shifts := scheduleShifts prior input parents
    let final := prior ++ labels plus input shifts
    shifts = parents.map (fun i => final[i]?.getD root) := by
  induction parents generalizing prior input with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hp, hRest⟩ := h
    let shift := prior[p]?.getD root
    let tail := scheduleShifts (prior ++ [input]) (plus input shift) rest
    change shift :: tail = (p :: rest).map
      (fun i => (prior ++ (input :: labels plus (plus input shift) tail))[i]?.getD root)
    congr 1
    · exact (congrArg (fun x => x.getD root) (List.getElem?_append_left hp)).symm
    · have hTail := ih (prior := prior ++ [input]) (input := plus input shift) (by simpa using hRest)
      simpa [List.append_assoc, tail] using hTail

private theorem colours_eq_zipWith {α : Type} (add : α → α → α) (input : α) (shifts : List α) :
    colours add input shifts = List.zipWith add (labels add input shifts) shifts := by
  induction shifts generalizing input with
  | nil => rfl
  | cons shift rest ih => simp [colours, labels, ih]

/-- The chain colours are actual incoming edge sums with the indexed parents. -/
theorem scheduled_colours_eq_edge_sums {prior : List Coeff} {input : Coeff} {parents : List Nat}
    (h : ValidParents prior.length parents) :
    let shifts := scheduleShifts prior input parents
    let rows := labels plus input shifts
    let final := prior ++ rows
    colours plus input shifts = rows.zipWith plus (parents.map fun i => final[i]?.getD root) := by
  dsimp only
  rw [colours_eq_zipWith, ← scheduleShifts_eq_final_lookup h]

end Lax902677Proofs.RootedChains
