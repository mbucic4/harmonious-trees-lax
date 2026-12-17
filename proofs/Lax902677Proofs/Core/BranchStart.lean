import Lax902677Proofs.Core.BranchMinimum
import Lax902677Proofs.Core.LightBranches
import Lax902677Proofs.Core.OrdinaryDomain
import Lax902677Proofs.Core.OrdinaryHeavy
import Lax902677Proofs.Core.PacketClaims
import Lax902677Proofs.Core.PlaceCounts
import Lax902677Proofs.Core.PlaceSchedule
import Lax902677Proofs.Core.PreparedRepair
import Lax902677Proofs.Core.ReservoirTerminalGraph
import Lax902677Proofs.Core.RetainedBranch
import Lax902677Proofs.Core.TripleFinish

/-! ## Branch Sizes -/

section

/-! Choose the number of batches and the uniform number of ordinary
positions per batch from the dominant level size. -/

namespace Lax902677Proofs.Compact

def batchesDivisor (depth q : ℕ) := (depth+1)*3*q

def ordinaryBatchCapacity (depth q R : ℕ) := 2*batchesDivisor depth q*R

theorem choose_batch_count {d places q R : ℕ} (depth : ℕ)
    (hq : 0 < q) (hd : batchesDivisor depth q ≤ d) (hMany : d ≤ q*places) :
    ∃ b : ℕ, (depth+1)*b*3 ≤ places ∧ (depth+1)*b ≤ d ∧ R*d ≤ b*ordinaryBatchCapacity depth q R := by
  let m := batchesDivisor depth q
  let b := d/m
  have hm : 0 < m := by unfold m batchesDivisor; positivity
  have hb : 0 < b := Nat.div_pos hd hm
  have hLo : b*m ≤ d := Nat.div_mul_le_self d m
  have hHi : d ≤ 2*b*m := by
    have h := Nat.mod_lt d hm
    have he := Nat.mod_add_div d m
    rw [Nat.mul_comm m (d/m)] at he
    have hBM : m ≤ b*m := Nat.le_mul_of_pos_left _ hb
    rw [Nat.mul_assoc]
    change d % m + b*m = d at he
    omega
  have hEq : q*((depth+1)*b*3) = b*m := by unfold m batchesDivisor; ring
  refine ⟨b,Nat.le_of_mul_le_mul_left ((hEq.le.trans hLo).trans hMany) hq,?_,?_⟩
  · have h := Nat.le_mul_of_pos_left ((depth+1)*b*3) hq
    omega
  · apply (Nat.mul_le_mul_left R hHi).trans_eq
    unfold ordinaryBatchCapacity m
    ring

namespace HubProfile

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def ordinaryCapacity (q L : ℕ) : ℕ :=
  ordinaryBatchCapacity ordinaryDepth q ((L+1)*(2*ordinaryDenominator))

namespace InitialOrdinaryTable

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

theorem unassigned_bound (hg : p.hubs i j ∈ skeletonVertices (G i))
    {P : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)}
    (hKeep : RoundPiece.Keeps tab.rows P) {d : ℕ}
    (hCore : (p.coreVertices i).card ≤ 2*ordinaryDenominator*d) :
    (tab.active \ P.used.toFinset).card ≤ (L+1)*(2*ordinaryDenominator)*d := by
  have hSub : tab.active \ P.used.toFinset ⊆ p.lightAmbient i L (g := p.hubs i j) hT := by
    intro v hv
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hv
    exact (tab.active_mem hg ha).resolve_right (fun h =>
      hn (List.mem_toFinset.mpr (hKeep _ ((tab.use v).mpr (.inr h))).1))
  rw [Nat.mul_assoc]
  exact (Finset.card_le_card hSub).trans
    ((p.lightAmbient_card i L hT hg).trans (Nat.mul_le_mul_left _ hCore))

end InitialOrdinaryTable

end HubProfile
end Lax902677Proofs.Compact

end

/-! ## Branch Schedule Setup -/

section

/-! Schedule the branch preliminaries across the selected disjoint
sibling blocks and retain the prepared packets for the repair stage. -/

namespace Lax902677Proofs.Compact.RetainedBranch

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {D : ParentDepth V}

def setup (B : RetainedBranch D) (reserve : Finset ℤ) : SetupJob D.parent D.root :=
  if h : B.site = D.root then SetupJob.glue [] else B.geometry.setupJob reserve

theorem setup_keys_in_hull (B : RetainedBranch D) (reserve : Finset ℤ) :
    (B.setup reserve).keys ⊆ B.hull := by
  unfold setup
  split
  · exact Finset.empty_subset _
  · exact (B.geometry.setupJob reserve).keys_guard.trans (B.setup_guard_subset reserve)

theorem setup_guard_in_hull (B : RetainedBranch D) (reserve : Finset ℤ) :
    (B.setup reserve).guard ⊆ B.hull := by
  unfold setup
  split
  · exact Finset.empty_subset _
  · exact B.setup_guard_subset reserve

theorem setup_no_temp (B : RetainedBranch D) (reserve : Finset ℤ) :
    (B.setup reserve).temporary = ∅ := by
  unfold setup
  split <;> rfl

theorem setup_predicate (B : RetainedBranch D) (reserve : Finset ℤ)
    (P : PartialRows D.parent D.root) (h : (B.setup reserve).predicate P) :
    B.site = D.root ∨ (B.geometry.setupJob reserve).predicate P := by
  unfold setup at h
  split at h
  · exact Or.inl ‹B.site = D.root›
  · exact Or.inr h

theorem setup_installable (B : RetainedBranch D) (base : PartialRows D.parent D.root)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ) (hSite : B.site ∈ base.used)
    (hC : 2*((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ)+5*|base.value B.site| ≤ C) :
    (B.setup reserve).Installable base ambient reserve C := by
  unfold setup
  split
  · intro P hK hA _
    exact SetupJob.exists_setup_schedule [] .nil base P hK ambient reserve C hA (by simp) (by simp) (by simp)
  · exact B.geometry.setupJob_installable base ambient reserve C hSite
      (base.value_nonzero_of_ne_root hSite ‹B.site ≠ D.root›) hC

theorem preliminary_free (B : RetainedBranch D) (reserve : Finset ℤ) (i : Fin 3) :
    B.geometry.free i ∉ (B.setup reserve).keys := by
  unfold setup
  split
  · exact Finset.notMem_empty _
  · rintro h
    obtain ⟨j,he⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
    exact B.geometry.free_ne_preliminary i j he.symm

theorem preliminary_spare (B : RetainedBranch D) (reserve : Finset ℤ) :
    B.geometry.below 7 ∉ (B.setup reserve).keys := by
  unfold setup
  split
  · exact Finset.notMem_empty _
  · rintro h
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp h)
    fin_cases j <;> simp [SimulatedPlace.preliminary] at hj
    all_goals first | exact B.geometry.disjoint _ _ hj
                    | exact (by decide : (_ : Fin 8) ≠ 7) (B.geometry.below_injective hj)

theorem exists_all_branch_setups (branch : J → RetainedBranch D)
    (hDis : Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull))
    (base : PartialRows D.parent D.root) (hB : base.Balanced 0)
    (ambient : Finset V) (reserve : Finset ℤ) (C : ℤ)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hHull : ∀ j, (branch j).hull ⊆ ambient)
    (hFresh : ∀ j v, v ∈ (branch j).hull → v ∉ base.used)
    (hSite : ∀ j, (branch j).site ∈ base.used)
    (hC : ∀ j, 2*((22*(11+ambient.card+reserve.card)+1 : ℕ):ℤ)+5*|base.value (branch j).site| ≤ C) :
    ∃ ready : PartialRows D.parent D.root,
      RoundPiece.Keeps base ready ∧ ready.Balanced 0 ∧ ready.temporary = base.temporary ∧
      (∀ a ∈ ready.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ reserve ∧ |a| ≤ C) ∧
      (∀ v, v ∈ ready.used ↔ v ∈ base.used ∨ ∃ j, v ∈ ((branch j).setup reserve).keys) ∧
      ∀ j, ∃ F : FreePacket ready,
        F.temporary = ∅ ∧ F.head = (branch j).geometry.children 7 ∧ F.spare = (branch j).geometry.below 7 ∧
        F.spare ∉ ready.used ∧ F.spare ∈ (branch j).hull ∧
        (∀ v ∈ F.rows.map Prod.fst, v ∈ (branch j).hull) ∧
        (∀ x ∈ F.rows.map Prod.snd, x ∈ ready.rows.map Prod.snd) ∧
        (∀ x ∈ F.rows.map Prod.snd, x = 0 ∨ x = ready.value (branch j).site ∨ x ∉ reserve) := by
  classical
  let jobs := (Finset.univ : Finset J).toList.map (fun j => (branch j).setup reserve)
  have hJobs : jobs.Pairwise (fun A B => Disjoint A.keys B.guard) := by
    rw [List.pairwise_map]
    exact (Finset.univ : Finset J).nodup_toList.imp (fun {a b} h => Disjoint.mono
      ((branch a).setup_keys_in_hull reserve) ((branch b).setup_guard_in_hull reserve) (hDis h))
  obtain ⟨Q,hQ⟩ := SetupJob.exists_setup_schedule jobs hJobs base base (RoundPiece.Keeps.refl _)
    ambient reserve C hUse
    (fun A hA => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
      exact ((branch j).setup_keys_in_hull reserve).trans (hHull j))
    (fun A hA v hV => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
      exact hFresh j v ((branch j).setup_guard_in_hull reserve hV))
    (fun A hA => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
      exact (branch j).setup_installable _ _ _ _ (hSite j) (hC j))
  have hDomain (v : V) : v ∈ Q.apply.used ↔ v ∈ base.used ∨ ∃ j, v ∈ ((branch j).setup reserve).keys := by
    rw [hQ.used_iff,SetupJob.glue_keys_iff]
    constructor
    · rintro (hv|⟨A,hA,hv⟩)
      · exact Or.inl hv
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
        exact Or.inr ⟨j,hv⟩
    · rintro (hv|⟨j,hj⟩)
      · exact Or.inl hv
      · exact Or.inr ⟨_,List.mem_map_of_mem (by simp),hj⟩
  refine ⟨Q.apply,(RoundPiece.Keeps.refl _).extend Q,hQ.balanced.balance hB (by simp),?_,?_,hDomain,?_⟩
  · ext v
    rw [hQ.temporary_iff,SetupJob.glue_temporary_iff]
    refine ⟨fun h => h.elim id ?_,Or.inl⟩
    rintro ⟨A,hA,hv⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hA
    exact (Finset.notMem_empty _ ((branch j).setup_no_temp reserve ▸ hv)).elim
  · intro a ha
    rw [Q.values_append,List.mem_append] at ha
    exact ha.imp id (hQ.bounds a)
  · intro j
    have hJob : (branch j).setup reserve ∈ jobs := List.mem_map_of_mem (by simp)
    have hPrepared := (branch j).setup_predicate reserve Q.apply (SetupJob.glue_predicate hQ.prepared hJob)
    have hKeptFresh (v : V) (hv : v ∈ (branch j).hull) (hn : v ∉ ((branch j).setup reserve).keys) :
        v ∉ Q.apply.used := by
      intro he
      rcases (hDomain v).mp he with he|⟨k,hk⟩
      · exact hFresh j v hv he
      · by_cases h : k = j
        · exact hn (h ▸ hk)
        · exact Finset.disjoint_left.mp (hDis h) ((branch k).setup_keys_in_hull reserve hk) hv
    exact (branch j).exists_packet Q.apply reserve hPrepared
      (fun i => hKeptFresh _ ((branch j).free_mem_hull i) ((branch j).preliminary_free reserve i))
      (hKeptFresh _ ((branch j).below_mem_hull 7) ((branch j).preliminary_spare reserve))

end Lax902677Proofs.Compact.RetainedBranch

end

/-! ## Branch Packet Schedule -/

section

/-! Run the repair on every pair of assigned branch packets. -/

namespace Lax902677Proofs.Compact.FixedRepair.Requests

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (S : Requests base)

set_option maxHeartbeats 800000 in
theorem repair_branches (ready : PartialRows parent root)
    (hKeep : RoundPiece.Keeps base ready) (hTemp : ready.temporary = base.temporary)
    (hOld : ready.Balanced 0)
    (hProtected : ∀ a ∈ ready.rows.map Prod.snd, a ∈ base.rows.map Prod.snd ∨ a ∉ S.reserve)
    (ambient : Finset V) (hUse : ∀ v ∈ ready.used, v ∈ ambient)
    (F : Fin S.claims.length × Fin 2 → FreePacket ready)
    (hDis : Pairwise (fun i j => Disjoint (F i).taken (F j).taken))
    (hFree : ∀ i, (F i).temporary = ∅)
    (hF : ∀ i, (F i).taken ⊆ ambient)
    (hSpare : ∀ i, (F i).spare ∉ ready.used)
    (hO : ∀ i a, a ∈ (F i).rows.map Prod.snd → a ∈ ready.rows.map Prod.snd)
    (K : ℕ) (hK : ∀ i, (F i).taken.card ≤ K)
    (E : ℤ) (hE : 0 ≤ E) (hB : ∀ a ∈ ready.rows.map Prod.snd, |a| ≤ E)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ E ∧ |A.input| ≤ E) :
    ∃ P : PartialRows parent root, RoundPiece.Keeps ready P ∧ P.Balanced 0 ∧
      (∀ v, v ∈ P.used ↔ v ∈ ready.used ∨ ∃ i, v ∈ (F i).taken) ∧
      (∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∧ ¬ ∃ A ∈ S.claims, v ∈ A.edges) ∧
      ∀ a ∈ P.rows.map Prod.snd, a ∈ ready.rows.map Prod.snd ∨
        |a| ≤ packetRepairCost K ambient.card S.reserve.card E := by
  let claim (i : Fin S.claims.length) := liftClaim (S.claims.get i) hKeep hTemp.symm.subset
  let task (i : Fin S.claims.length) := (claim i).branchTask (F (i,0)) (F (i,1))
  have hFoot (i) : (task i).support.footprint = (F (i,0)).taken ∪ (F (i,1)).taken :=
    (claim i).branch_footprint _ _
  have hReady (i) : (task i).support.Ready ready := by
    refine ⟨?_,(claim i).virtual⟩
    rw [hFoot]
    intro v hv
    exact (Finset.mem_union.mp hv).elim ((F (i,0)).taken_fresh (hSpare _) v)
      ((F (i,1)).taken_fresh (hSpare _) v)
  have hInd ⦃i j⦄ (h : i < j) : (task i).support.Independent (task j).support := by
    refine ⟨?_,S.edges_disjoint h⟩
    rw [hFoot,hFoot,Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
    have hD (a b : Fin 2) : Disjoint (F (i,a)).taken (F (j,b)).taken :=
      hDis (fun he => h.ne (congrArg Prod.fst he))
    exact ⟨⟨hD _ _,hD _ _⟩,hD _ _,hD _ _⟩
  have hInstall (i) : (task i).Installable ready ambient S.reserve
      (packetRepairCost K ambient.card S.reserve.card E) 0 := by
    have hf : (claim i).output ∉ ready.rows.map Prod.snd := by
      intro he
      exact (hProtected _ he).elim (S.fresh _ (List.get_mem S.claims i))
        (fun hn => hn (S.mem_reserve _ (List.get_mem S.claims i)))
    exact (claim i).install_packets (F (i,0)) (F (i,1)) (hFree _) (hFree _)
      (hDis (fun he => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he))) hf
      ambient _ K (hK _) (hK _) (hO _) (hO _) E hE hB (hA _ (List.get_mem S.claims i))
  obtain ⟨P,hKept,hB',hUsed,hTmp,hBounds⟩ := S.perform ready ambient _ task hOld hUse
    (fun _ => rfl) hProtected (fun _ => rfl)
    (fun i => by rw [hFoot]; exact Finset.union_subset (hF _) (hF _)) hInd hReady hInstall
  refine ⟨P,hKept,hB',?_,?_,hBounds⟩
  · intro v
    rw [hUsed]
    apply or_congr_right
    constructor
    · rintro ⟨i,hi⟩
      rw [show (task i).support.required = _ from (claim i).branch_required (F (i,0)) (F (i,1))] at hi
      exact (Finset.mem_union.mp hi).elim (fun h => ⟨(i,0),h⟩) (fun h => ⟨(i,1),h⟩)
    · rintro ⟨⟨i,j⟩,hi⟩
      refine ⟨i,?_⟩
      rw [show (task i).support.required = _ from (claim i).branch_required (F (i,0)) (F (i,1))]
      fin_cases j
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ hi
  · intro v
    rw [hTmp,hTemp]
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨_,List.get_mem S.claims i,hi⟩
    · rintro ⟨A,hA,hv⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hA
      exact ⟨i,hv⟩

end Lax902677Proofs.Compact.FixedRepair.Requests

end

/-! ## Branch Preparation -/

section

/-! Use the disjoint sibling blocks both for repairing fixed edges and
for obtaining the free packets of the remaining and saved places. -/

namespace Lax902677Proofs.Compact.RetainedBranch

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
  {D : ParentDepth V}

set_option maxHeartbeats 900000 in
theorem prepare_all (branch : J → RetainedBranch D)
    (hDis : Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull))
    (base : PartialRows D.parent D.root) (hB : base.Balanced 0)
    (S : FixedRepair.Requests base) (repairs : (Fin S.claims.length × Fin 2) ↪ J)
    (ambient : Finset V) (K : ℕ) (E : ℤ) (hE : 0 ≤ E)
    (hUse : ∀ v ∈ base.used, v ∈ ambient) (hHull : ∀ j, (branch j).hull ⊆ ambient)
    (hFresh : ∀ j v, v ∈ (branch j).hull → v ∉ base.used)
    (hSite : ∀ j, (branch j).site ∈ base.used)
    (hSize : ∀ j, (branch j).hull.card ≤ K)
    (hOld : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ E)
    (hA : ∀ A ∈ S.claims, |A.output| ≤ E ∧ |A.input| ≤ E)
    (hC : ∀ j, 2*((22*(11+ambient.card+S.reserve.card)+1 : ℕ):ℤ)+5*|base.value (branch j).site| ≤ E) :
    ∃ P : PartialRows D.parent D.root, RoundPiece.Keeps base P ∧ P.Balanced 0 ∧
      (∀ v ∈ P.used, v ∈ ambient) ∧
      (∀ v, v ∈ P.temporary ↔ v ∈ base.temporary ∧ ¬ ∃ A ∈ S.claims, v ∈ A.edges) ∧
      (∀ a ∈ P.rows.map Prod.snd, |a| ≤ max E (packetRepairCost K ambient.card S.reserve.card E)) ∧
      ∀ j, j ∉ Set.range repairs → ∃ F : FreePacket P,
        F.temporary = ∅ ∧ F.spare ∉ P.used ∧ F.taken ⊆ (branch j).hull ∧
        ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd := by
  classical
  obtain ⟨R,hKeep,hBal,hTmp,hRes,hKeys,hPackets⟩ :=
    exists_all_branch_setups branch hDis base hB ambient S.reserve E hUse hHull hFresh hSite hC
  choose F hF using hPackets
  have hSub (j : J) : (F j).taken ⊆ (branch j).hull := by
    intro v hv
    rcases ((F j).taken_iff v).mp hv with rfl|h
    · exact (hF j).2.2.2.2.1
    · exact (hF j).2.2.2.2.2.1 v h
  have hVal (j : J) := (hF j).2.2.2.2.2.2.1
  have hRB (a) (ha : a ∈ R.rows.map Prod.snd) : |a| ≤ E :=
    (hRes a ha).elim (hOld a) And.right
  have hRU (v) (hv : v ∈ R.used) : v ∈ ambient := by
    rcases (hKeys v).mp hv with h|⟨j,hj⟩
    · exact hUse v h
    · exact hHull j ((branch j).setup_keys_in_hull _ hj)
  have hPair : Pairwise (fun a b => Disjoint (F a).taken (F b).taken) :=
    fun {i j} h => Disjoint.mono (hSub i) (hSub j) (hDis h)
  obtain ⟨P,hKeep',hBal',hKeys',hTmp',hBounds⟩ := S.repair_branches R hKeep hTmp hBal
    (fun a ha => (hRes a ha).imp id And.left) ambient hRU (fun i => F (repairs i))
    (fun {_ _} h => hPair (repairs.injective.ne h)) (fun i => (hF _).1)
    (fun i => (hSub _).trans (hHull _)) (fun i => (hF _).2.2.2.1) (fun _ => hVal _)
    K (fun _ => (Finset.card_le_card (hSub _)).trans (hSize _)) E hE hRB hA
  refine ⟨P,hKeep.trans hKeep',hBal',?_,hTmp',?_,?_⟩
  · intro v hv
    rcases (hKeys' v).mp hv with h|⟨i,hi⟩
    · exact hRU _ h
    · exact hHull _ (hSub _ hi)
  · intro a ha
    exact (hBounds a ha).elim (fun h => le_max_of_le_left (hRB a h)) le_max_of_le_right
  · intro j hj
    have hFresh' (v) (hv : v ∈ (F j).taken) : v ∉ P.used := by
      intro hu
      rcases (hKeys' v).mp hu with h|⟨i,hi⟩
      · exact (F j).taken_fresh (hF j).2.2.2.1 v hv h
      · exact Finset.disjoint_left.mp (hPair (fun e => hj ⟨i,e⟩)) hi hv
    let G := (F j).rebase P hKeep' (fun v hv => hFresh' v (((F j).taken_iff v).mpr (.inr hv)))
    refine ⟨G,(hF j).1,hFresh' _ (Finset.mem_insert_self _ _),hSub j,?_⟩
    intro a ha
    have hR := hVal j a ha
    rw [← map_rowLabel R.keys_nodup] at hR
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hR
    change R.value v ∈ P.rows.map Prod.snd
    rw [← (hKeep' v hv).2]
    exact P.value_mem_rows (hKeep' v hv).1

end Lax902677Proofs.Compact.RetainedBranch

end

/-! ## Branch Family -/

section

/-! Turn each retained block of siblings into a disjoint bounded region
whose parent belongs to the labelled part of the tree. -/

namespace Lax902677Proofs.Compact

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {g : V}

theorem SiblingBlocks.branch_family (hT : T.IsTree) (g : V)
    (retained fixed light : Finset V) (K : ℕ)
    (blocks : SiblingBlocks retained (ParentDepth.ofTree hT g).parent 8)
    (hg : g ∈ fixed) (hClosed : ∀ v ∈ fixed, 0 < (ParentDepth.ofTree hT g).depth v →
      (ParentDepth.ofTree hT g).parent v ∈ fixed)
    (hRet : ∀ v ∈ retained, v ∈ skeletonVertices T ∧ v ∉ fixed ∧
      (ParentDepth.ofTree hT g).parent v ∈ fixed ∧
      ((ParentDepth.ofTree hT g).descendantSet v).card ≤ K ∧
      (ParentDepth.ofTree hT g).descendantSet v ⊆ light)
    (hDis : (retained : Set V).PairwiseDisjoint (ParentDepth.ofTree hT g).descendantSet) :
    ∃ branch : blocks.blocks → RetainedBranch (ParentDepth.ofTree hT g),
      Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull) ∧
      ∀ j, (branch j).site ∈ fixed ∧ (branch j).hull.card ≤ 8*K ∧ (branch j).hull ⊆ light \ fixed := by
  classical
  let P := ParentDepth.ofTree hT g
  have hBranch (j : blocks.blocks) : ∃ B : RetainedBranch P, B.roots = j.val ∧ B.site ∈ fixed := by
    have hCard := blocks.size_eq j.val j.property
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < j.val.card by omega)
    have hSub := blocks.subset j.val j.property
    obtain ⟨B,hRoot,hSite⟩ := exists_retained_branch (g := g) hT j.val (P.parent v)
      (fun w hw he => (hRet w (hSub hw)).2.1 (he.symm ▸ hg)) hCard
      (fun w hw => (hRet w (hSub hw)).1)
      (fun w hw => blocks.same_key _ j.property w hw v hv)
    exact ⟨B,hRoot,hSite.symm ▸ (hRet v (hSub hv)).2.2.1⟩
  choose branch hRoot hSite using hBranch
  have hSub (j : blocks.blocks) : (branch j).roots ⊆ retained := by
    rw [hRoot]
    exact blocks.subset _ j.property
  refine ⟨branch,?_,?_⟩
  · intro a b hab
    apply RetainedBranch.hull_disjoint
    · rw [hRoot,hRoot]
      exact blocks.disjoint a.property b.property (fun he => hab (Subtype.ext he))
    · have h : (branch a).roots ∪ (branch b).roots ⊆ retained := Finset.union_subset (hSub _) (hSub _)
      exact fun _ hu _ hv hne => hDis (h hu) (h hv) hne
  · intro j
    refine ⟨hSite j,(branch j).hull_card K ?_ (fun v hv => (hRet v (hSub j hv)).2.2.2.1),?_⟩
    · rw [hRoot,blocks.size_eq _ j.property]
    · intro w hw
      obtain ⟨v,hv,hw⟩ := Finset.mem_biUnion.mp hw
      have h := hRet v (hSub j hv)
      exact Finset.mem_sdiff.mpr ⟨h.2.2.2.2 hw,P.descendant_avoids_trunk hClosed h.2.1 hw⟩

end Lax902677Proofs.Compact

end

/-! ## Genuine Rows -/

section

/-! A temporary edge whose actual parent already has value zero is genuine.
Clearing all such flags preserves both the labels and the colour multiset. -/

namespace Lax902677Proofs.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def genuine (P : PartialRows parent root) (h : ∀ v ∈ P.temporary, parent v = root) :
    PartialRows parent root where
  rows := P.rows
  temporary := ∅
  keys_nodup := P.keys_nodup
  values_nodup := P.values_nodup
  root_row := P.root_row
  temporary_used := by simp
  parent_used := by
    intro v hv hn _
    by_cases ht : v ∈ P.temporary
    · rw [h v ht]
      exact P.root_used
    · exact P.parent_used v hv hn ht

theorem genuine_balance (P : PartialRows parent root) (h : ∀ v ∈ P.temporary, parent v = root)
    {z : ℤ} (hb : P.Balanced z) : (P.genuine h).Balanced z := by
  have he : (P.genuine h).colour = P.colour := by
    funext v
    change (if v ∈ (∅ : Finset V) then P.value v else P.value v + P.value (parent v)) = _
    by_cases hv : v ∈ P.temporary
    · simp [colour,hv,h _ hv,P.root_value]
    · simp [colour,hv]
  unfold Balanced colours
  rw [he]
  exact hb

end Lax902677Proofs.Compact.PartialRows

end

/-! ## Branch Repaired -/

section

/-! Finish the repair phase of the positive-layer case on the original
tree. All virtual edges are restored and every unused packet remains
available in its own bounded descendant set. -/

namespace Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

open scoped Classical

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count} {fixed : Finset (Fin (n i))}
  {shift : Fin p.count → ℤ} {C E : ℤ}
  (tab : p.InitialOrdinaryTable i L hT j fixed shift C E)

def branchCost (K h r : ℕ) (C : ℤ) : ℤ :=
  let E := 2*((22*(11+h+r)+1 : ℕ):ℤ)+5*C
  max E (packetRepairCost (8*K) h r E)

set_option maxHeartbeats 1200000 in
theorem repair_siblings (hg : p.hubs i j ∈ skeletonVertices (G i))
    (hRoot : p.hubs i j ∈ fixed) (hFixed : fixed ⊆ p.coreVertices i)
    (hClosed : ∀ v ∈ fixed, v ≠ p.hubs i j →
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed)
    (retained : Finset (Fin (n i))) (K saved : ℕ)
    (blocks : SiblingBlocks retained (ParentDepth.ofTree hT (p.hubs i j)).parent 8)
    (A : ReservedPlaces blocks.blocks tab.requests.claims.length saved)
    (hRet : ∀ v ∈ retained, v ∈ skeletonVertices (G i) ∧ v ∉ fixed ∧
      (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed ∧
      ((ParentDepth.ofTree hT (p.hubs i j)).descendantSet v).card ≤ K ∧
      (ParentDepth.ofTree hT (p.hubs i j)).descendantSet v ⊆ p.lightAmbient i L (g := p.hubs i j) hT)
    (hDis : (retained : Set (Fin (n i))).PairwiseDisjoint
      (ParentDepth.ofTree hT (p.hubs i j)).descendantSet) :
    let D := ParentDepth.ofTree hT (p.hubs i j)
    ∃ branch : blocks.blocks → RetainedBranch D,
    ∃ P : PartialRows D.parent D.root, RoundPiece.Keeps tab.rows P ∧ P.Balanced 0 ∧
      (∀ v ∈ P.used, v ∈ tab.active) ∧ P.temporary = ∅ ∧
      (∀ a ∈ P.rows.map Prod.snd, |a| ≤ branchCost K tab.active.card tab.requests.reserve.card C) ∧
      Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull) ∧
      (∀ b, (branch b).hull.card ≤ 8*K ∧ (branch b).hull ⊆ tab.active) ∧
      ∀ b, b ∉ Set.range A.repairs → ∃ F : FreePacket P,
        F.temporary = ∅ ∧ F.spare ∉ P.used ∧ F.taken ⊆ (branch b).hull ∧
        ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd := by
  intro D
  have hDepth (v) (hv : v ∈ fixed) (h : 0 < D.depth v) : D.parent v ∈ fixed := by
    apply hClosed v hv
    intro he
    change v = D.root at he
    rw [he,D.root_depth] at h
    omega
  obtain ⟨branch,hPair,hBranch⟩ := SiblingBlocks.branch_family hT _ retained fixed _ K blocks
    hRoot hDepth hRet hDis
  have hIn (b) : (branch b).hull ⊆ tab.active :=
    (hBranch b).2.2.trans (Finset.sdiff_subset.trans (tab.light_active hg))
  have hSite (b) := (tab.use _).mpr (Or.inl (hBranch b).1)
  let e := 2*((22*(11+tab.active.card+tab.requests.reserve.card)+1 : ℕ):ℤ)+5*C
  have hc : 0 ≤ C := (abs_nonneg _).trans (tab.rowMagnitude _ (tab.rows.value_mem_rows tab.rows.root_used))
  have hCe : C ≤ e := by
    dsimp only [e]
    omega
  have hSum (b) : 2*((22*(11+tab.active.card+tab.requests.reserve.card)+1 : ℕ):ℤ)+
      5*|tab.rows.value (branch b).site| ≤ e :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (tab.rowMagnitude _ (tab.rows.value_mem_rows (hSite b))) (by decide))
  obtain ⟨P,hKeep,hBal,hUse,hTmp,hBound,hReady⟩ := RetainedBranch.prepare_all branch hPair
    tab.rows tab.balanced tab.requests A.repairs tab.active (8*K) e (hc.trans hCe)
    (tab.rows_active hg hFixed) hIn (fun b _ hv => tab.fresh_in_light hg ((hBranch b).2.2 hv))
    hSite (fun b => (hBranch b).2.1) (fun a ha => (tab.rowMagnitude a ha).trans hCe)
    (fun a ha => ⟨(tab.repairMagnitude a ha).1.trans hCe,(tab.repairMagnitude a ha).2.trans hCe⟩) hSum
  have hActual (v) (hv : v ∈ P.temporary) : D.parent v = D.root :=
    tab.unrepaired_parent hClosed ((hTmp v).mp hv)
  let R := P.genuine hActual
  refine ⟨branch,R,hKeep,P.genuine_balance hActual hBal,hUse,rfl,hBound,hPair,
    fun b => ⟨(hBranch b).2.1,hIn b⟩,?_⟩
  intro b hb
  obtain ⟨F,hF,hSpare,hSub,hO⟩ := hReady b hb
  exact ⟨F.rebase R (fun _ hv => ⟨hv,rfl⟩) F.fresh,hF,hSpare,hSub,hO⟩

end Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

end

/-! ## Branch Costs -/

section

/-! The repaired table and each fixed number of layers have uniform
linear height in the off-hub vertex count. -/

namespace Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

theorem branchCost_nonneg (K h r : ℕ) {C : ℤ} (hc : 0 ≤ C) : 0 ≤ branchCost K h r C := by
  unfold branchCost
  apply le_max_of_le_left
  positivity

theorem branchCost_linear (K B : ℕ) :
    ∃ E : ℕ, ∀ h n r : ℕ, 0 < h → n ≤ h → r ≤ h+1 →
      branchCost K n r (((5*B)*h+1 : ℕ):ℤ) ≤ (E:ℤ)*h := by
  let b := 2*(22*14+1)+5*(5*B+1)
  let k := 1+2*(8*K)
  let a := 2*k*(k+4)+1
  refine ⟨b+(a+b+b+8*K*b+8*K*b),?_⟩
  intro h n r hh hn hr
  let e := 2*((22*(11+n+r)+1 : ℕ):ℤ)+5*(((5*B)*h+1 : ℕ):ℤ)
  have he : e ≤ (b:ℤ)*h := by
    dsimp [e,b]
    push_cast
    have h₁ : 1 ≤ (h:ℤ) := by omega
    have h₂ : (n:ℤ) ≤ h := by omega
    have h₃ : (r:ℤ) ≤ (h:ℤ)+1 := by omega
    linarith
  have ha : 2*k*(k+n+r+1)+1 ≤ a*h := by
    have h₁ : k+n+r+1 ≤ (k+4)*h := by
      have hk : k ≤ k*h := Nat.le_mul_of_pos_right k hh
      rw [Nat.add_mul]
      omega
    dsimp [a]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc (2*k)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) hh
  have ha' : ((2*k*(k+n+r+1)+1 : ℕ):ℤ) ≤ (a:ℤ)*h := by exact_mod_cast ha
  have hk := mul_le_mul_of_nonneg_left he (show (0:ℤ) ≤ (↑(8*K : ℕ):ℤ) by positivity)
  change max e (((2*k*(k+n+r+1)+1 : ℕ):ℤ)+e+e+((8*K:ℕ):ℤ)*e+((8*K:ℕ):ℤ)*e) ≤ _
  have h0 : (0:ℤ) ≤ (b:ℤ)*h := by positivity
  have h1 : (0:ℤ) ≤ (a:ℤ)*h := by positivity
  have h2 : (0:ℤ) ≤ (↑(8*K:ℕ):ℤ)*((b:ℤ)*h) := by positivity
  push_cast at hk h2 ⊢
  apply max_le <;> linarith

theorem branchFullHeight_linear (K B M levels D E : ℕ) (A Z c : ℤ) (hc : 0 ≤ c) :
    ∃ F : ℕ, ∀ (h n r m : ℕ), 0 < h → n ≤ h → r ≤ h+1 → m ≤ D*h →
      let H := branchCost K n r (((5*B)*h+1 : ℕ):ℤ)
      let L := layerHeight m (8*K+2^(8*K)) M A Z c H levels
      L+((2*(m+h) : ℕ):ℤ)+c^levels*((E*h:ℕ):ℤ) ≤ (F:ℤ)*h := by
  obtain ⟨C,hC⟩ := branchCost_linear K B
  obtain ⟨G,hG⟩ := layerHeight_linear (8*K+2^(8*K)) M D C A Z c hc levels
  refine ⟨G+2*(D+1)+c.toNat^levels*E,?_⟩
  intro h n r m hh hn hr hm H L
  have hL : L ≤ (G:ℤ)*h := hG h m H hh hm (branchCost_nonneg _ _ _ (by positivity)) (hC h n r hh hn hr)
  have hm' : (m:ℤ) ≤ (D:ℤ)*h := by exact_mod_cast hm
  push_cast
  rw [Int.toNat_of_nonneg hc]
  linarith

end Lax902677Proofs.Compact.HubProfile.InitialOrdinaryTable

end

/-! ## Branch Finish -/

section

/-! Pack complete triples of the unused branches, leaving aside the
optional last place, and execute the ordinary layers over the tree. -/

namespace Lax902677Proofs.Compact

variable {V W J : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
  {T : SimpleGraph V} {D : ParentDepth V}

theorem ReservedPlaces.pick_remaining [Fintype J] {sites : Finset W} {r saved : ℕ}
    (A : ReservedPlaces sites r saved) (h : Fintype.card J ≤ A.remaining.card) :
    ∃ pick : J ↪ sites, ∀ j, pick j ∉ Set.range A.repairs ∧ pick j ∉ Set.range A.last := by
  obtain ⟨e⟩ : Nonempty (J ↪ A.remaining) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hIn (j) := (A.remaining_spec _).mp (e j).property
  choose hSites hFree using hIn
  let pick : J ↪ sites := ⟨fun j => ⟨(e j).val,hSites j⟩,fun i j he =>
    e.injective (Subtype.ext (congrArg (fun v : sites => v.val) he))⟩
  exact ⟨pick,hFree⟩

namespace RetainedBranch

set_option maxHeartbeats 850000 in
theorem finish_layers (O : RootedOrientation T D.root)
    (hParent : ∀ v : {v : V // v ≠ D.root}, D.parent v.val = O.parent v)
    (P : PartialRows D.parent D.root) (hTmp : P.temporary = ∅)
    (target seeds : Finset V)
    {sites : Finset W} {r saved : ℕ} (A : ReservedPlaces sites r saved)
    (branch : sites → RetainedBranch D) (K : ℕ)
    (hPair : Pairwise (fun i j => Disjoint (branch i).hull (branch j).hull))
    (hHull : ∀ i, (branch i).hull.card ≤ K ∧ (branch i).hull ⊆ target)
    (hSaved : D.heldSet P.used.toFinset seeds ⊆ target)
    (hDis : ∀ i, i ∉ Set.range A.last → Disjoint (D.heldSet P.used.toFinset seeds) (branch i).hull)
    (hReady : ∀ i, i ∉ Set.range A.repairs → ∃ F : FreePacket P, F.temporary = ∅ ∧ F.spare ∉ P.used ∧
      F.taken ⊆ (branch i).hull ∧ ∀ a ∈ F.rows.map Prod.snd, a ∈ P.rows.map Prod.snd)
    {levels batches M : ℕ} (hCount : (levels+1)*batches*3 ≤ A.remaining.card)
    {a b c : ℤ} {ambient : Finset V}
    (L : TripleSupplies (Fin (levels+1) × Fin batches) P target ambient (K+2^K) a b c)
    (trunk : Finset V) (hg : D.root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, v ∈ P.used) (hPar : ∀ v ∈ target, D.parent v ∈ target)
    (hBound : ∀ v, D.layer hg v ≤ levels+1)
    (hSize : (target \ P.used.toFinset).card ≤ batches*M)
    (hUse : ∀ v ∈ P.used, v ∈ target) (hAmbient : target ⊆ ambient)
    (hc : 0 < c) (hab : 0 ≤ a*b) (hMoves : b ≠ -a)
    (hOld : P.Balanced 0) (H : ℤ) (hH : 0 ≤ H)
    (hB : ∀ x ∈ P.rows.map Prod.snd, |x| ≤ H) :
    ∃ R : PartialRows D.parent D.root,
      RowPhase P R ambient target (D.heldSet P.used.toFinset seeds) ∅ (c^(levels+1))
        (layerHeight ambient.card (K+2^K) M a b c H (levels+1)) := by
  let J := Fin (levels+1) × Fin batches
  have hh : Fintype.card (J × Fin 3) ≤ A.remaining.card := by simpa [J] using hCount
  obtain ⟨pick,hPick⟩ := A.pick_remaining hh
  obtain ⟨R⟩ := allocation O hParent P hTmp target seeds (fun j => branch (pick j)) K
    (fun {_ _} h => hPair (pick.injective.ne h)) (fun i => (hHull _).1)
    (fun i => (hHull _).2) hSaved (fun i => hDis _ (hPick i).2) (fun i => hReady _ (hPick i).1)
  exact R.finish L trunk hg (fun v hv _ => hTrunk v hv) hPar hBound hSize hUse hAmbient
    hc hab hMoves hOld H hH hB

end RetainedBranch
end Lax902677Proofs.Compact

end

/-! ## Branch Start -/

section

/-! The finite sibling-block case, with a common interface to its
single-hub and multi-hub conclusions. -/

namespace Lax902677Proofs.Compact.HubProfile

open scoped Classical

attribute [local irreducible] ordinaryDepth ordinaryDenominator

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure SiblingPlan (i L : ℕ) (hT : (G i).IsTree) (j : Fin p.count)
    (shift : Fin p.count → ℤ) (B K saved : ℕ) where
  hg : p.hubs i j ∈ skeletonVertices (G i)
  fixed : Finset (Fin (n i))
  trunk : Finset (Fin (n i))
  gTrunk : p.hubs i j ∈ trunk
  trunkFixed : trunk ⊆ fixed
  inCore : fixed ⊆ p.coreVertices i
  contains : p.distinguished i L ⊆ fixed
  closed : ∀ v ∈ fixed, v ≠ p.hubs i j → (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed
  depth : ∀ v, (ParentDepth.ofTree hT (p.hubs i j)).layer gTrunk v ≤ ordinaryDepth+1
  tab : p.InitialOrdinaryTable i L hT j fixed shift
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ) ((B*(p.offHubVertices i).card : ℕ):ℤ)
  retained : Finset (Fin (n i))
  blocks : SiblingBlocks retained (ParentDepth.ofTree hT (p.hubs i j)).parent 8
  A : ReservedPlaces blocks.blocks tab.requests.claims.length saved
  eligible : ∀ v ∈ retained, v ∈ skeletonVertices (G i) ∧ v ∉ fixed ∧
    (ParentDepth.ofTree hT (p.hubs i j)).parent v ∈ fixed ∧
    ((ParentDepth.ofTree hT (p.hubs i j)).descendantSet v).card ≤ K ∧
    (ParentDepth.ofTree hT (p.hubs i j)).descendantSet v ⊆ p.lightAmbient i L (g := p.hubs i j) hT
  disjoint : (retained : Set (Fin (n i))).PairwiseDisjoint (ParentDepth.ofTree hT (p.hubs i j)).descendantSet
  d : ℕ
  many : d ≤ 800*A.remaining.card
  large : batchesDivisor ordinaryDepth 800 ≤ d
  core : (p.coreVertices i).card ≤ 2*ordinaryDenominator*d
  small : d ≤ (p.offHubVertices i).card

namespace SiblingPlan

variable {p} {i L B K saved : ℕ} {hT : (G i).IsTree} {j : Fin p.count}
  {shift : Fin p.count → ℤ} (S : p.SiblingPlan i L hT j shift B K saved)

noncomputable def height : ℤ :=
  InitialOrdinaryTable.branchCost K S.tab.active.card S.tab.requests.reserve.card
    (((5*B)*(p.offHubVertices i).card+1 : ℕ):ℤ)

theorem height_nonneg : 0 ≤ S.height := InitialOrdinaryTable.branchCost_nonneg _ _ _ (by positivity)

include S in
theorem positive : 0 < (p.offHubVertices i).card :=
  Finset.card_pos.mpr ⟨_,p.core_subset_offHub i (S.inCore (S.trunkFixed S.gTrunk))⟩

theorem reserve_size : S.tab.requests.reserve.card ≤ (p.offHubVertices i).card+1 :=
  S.tab.reserve_card.trans (Nat.add_le_add_right
    (Finset.card_le_card (S.inCore.trans (p.core_subset_offHub i))) 1)

theorem heavy_fixed : p.heavy i L ⊆ S.fixed := fun _ hv => S.contains (Finset.mem_union_right _ hv)

theorem hub_fixed (a : Fin p.count) : p.hubs i a ∈ S.fixed :=
  S.contains (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩))

structure Repaired where
  branch : S.blocks.blocks → RetainedBranch (ParentDepth.ofTree hT (p.hubs i j))
  P : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)
  kept : RoundPiece.Keeps S.tab.rows P
  balanced : P.Balanced 0
  domain : ∀ v ∈ P.used, v ∈ S.tab.active
  actual : P.temporary = ∅
  bound : ∀ x ∈ P.rows.map Prod.snd, |x| ≤ S.height
  disjoint : Pairwise (fun a b => Disjoint (branch a).hull (branch b).hull)
  hull : ∀ a, (branch a).hull.card ≤ 8*K ∧ (branch a).hull ⊆ S.tab.active
  ready : ∀ a, a ∉ Set.range S.A.repairs → ∃ F : FreePacket P,
    F.temporary = ∅ ∧ F.spare ∉ P.used ∧ F.taken ⊆ (branch a).hull ∧
    ∀ x ∈ F.rows.map Prod.snd, x ∈ P.rows.map Prod.snd
  batches : ℕ
  count : (ordinaryDepth+1)*batches*3 ≤ S.A.remaining.card
  cost : (ordinaryDepth+1)*batches ≤ (p.offHubVertices i).card
  capacity : (S.tab.active \ P.used.toFinset).card ≤ batches*ordinaryCapacity 800 L

theorem repair : Nonempty S.Repaired := by
  obtain ⟨br,P,hKeep,hBal,hUse,hTemp,hBound,hPair,hHull,hReady⟩ := S.tab.repair_siblings S.hg
    (S.trunkFixed S.gTrunk) S.inCore S.closed S.retained K saved S.blocks S.A S.eligible S.disjoint
  obtain ⟨b,hCount,hCost,hCap⟩ := choose_batch_count (R := (L+1)*(2*ordinaryDenominator))
    ordinaryDepth (by decide : 0 < 800) S.large S.many
  exact ⟨⟨br,P,hKeep,hBal,hUse,hTemp,hBound,hPair,hHull,hReady,b,hCount,hCost.trans S.small,
    (S.tab.unassigned_bound S.hg hKeep S.core).trans hCap⟩⟩

end SiblingPlan
end Lax902677Proofs.Compact.HubProfile

end
