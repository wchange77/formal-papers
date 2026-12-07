module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhuti Das, "Universal Rendezvous of
   Anonymous Agents with Footprints", arXiv:2608.08981, https://arxiv.org/abs/2608.08981.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08981.TapeSemantics

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Non-Symmetric Bases: Counterexample and Sharp Repair of Lemma 2.1

Formalizes the analysis of Lemma 2.1 (`\label{th:nonsym}`, `main.tex:263-265`):

1. **Counterexample to the literal critical-segment bound** (`lemma_nonsym_counterexample`):
   On the 3-vertex path `P₃` (`0—1` via ports `(0, 0)`, `0—2` via ports `(1, 0)`) with non-symmetric
   bases `b_A = 0` (`deg 0 = 2`) and `b_B = 1` (`deg 1 = 1`), we have `k = 1`, `D = 1`, and for
   both agents the critical path is `π₁¹ = [(0, 0)]` at index `0`. Consequently both agents execute
   identical copies of `T₃(enc [(0, 0)])` in lockstep during their critical segments and cross each
   other on edge `{0, 1}` without meeting by round `startRound (|T₃(enc [(0, 0)])| + 1)`, for every
   path encoding `enc : PortPath → List Bool`.
2. **Sharp repair** (`lemma_nonsym_repaired`, `lemma_nonsym_repaired_canonical`):
   With any injective `1`-prefixed path encoding `enc` (such as `injectivePathEncode`),
   `algorithmFootprint enc` achieves rendezvous on every connected instance with non-symmetric
   bases, using an off-diagonal copy `(σ', π')` in block `B_α` (`α = max k D`) where `σ'` is valid
   from one base and invalid from the other while `π'` reaches the other base at step `D`.

## Main definitions

- `Instance.swap`: swaps agents `A` and `B` in a rendezvous instance.
- `path3PortGraph`, `path3Instance`: the 3-vertex path `P₃` with bases `0` and `1`.

## Main results

- `lemma_nonsym_counterexample`: disproof of the literal critical-segment bound of Lemma 2.1
  for every path encoding `enc`.
- `lemma_nonsym_repaired`: sharp repaired version of Lemma 2.1 under any injective `1`-prefixed
  encoding `enc`.
- `lemma_nonsym_repaired_canonical`: specialization of `lemma_nonsym_repaired` to
  `injectivePathEncode`.
- `nonvacuity_nonsymmetric`: non-degenerate witness on `P₃`.
-/

public section

namespace Papers.arxiv_2608_08981

/-! ### Symmetry swapping of agents `A` and `B` -/

/-- Swap the roles of `baseA` and `baseB` in a rendezvous instance. -/
def Instance.swap {V : Type*} (inst : Instance V) : Instance V where
  graph := inst.graph
  countable := inst.countable
  connected := inst.connected
  baseA := inst.baseB
  baseB := inst.baseA
  base_ne := inst.base_ne.symm

/-- Swapping `baseA` and `baseB` swaps `(posA, histA)` with `(posB, histB)` and preserves `marked`
at every round `t`. -/
theorem runState_swap {V : Type*} (inst : Instance V) (alg : Algorithm) (t : ℕ) :
    (inst.swap.runState alg t).posA = (inst.runState alg t).posB ∧
    (inst.swap.runState alg t).posB = (inst.runState alg t).posA ∧
    (inst.swap.runState alg t).histA = (inst.runState alg t).histB ∧
    (inst.swap.runState alg t).histB = (inst.runState alg t).histA ∧
    (inst.swap.runState alg t).marked = (inst.runState alg t).marked := by
  induction t with
  | zero =>
      simp only [Instance.runState_zero, execInit_posA, execInit_posB, execInit_histA,
        execInit_histB, execInit_marked, Instance.swap]
      exact ⟨trivial, trivial, trivial, trivial, Set.pair_comm inst.baseB inst.baseA⟩
  | succ t ih =>
      rcases ih with ⟨hpA, hpB, hhA, hhB, hM⟩
      simp only [Instance.runState_succ, execStep_posA, execStep_posB, execStep_histA,
        execStep_histB, execStep_marked]
      rw [hpA, hpB, hhA, hhB, hM]
      exact ⟨rfl, rfl, rfl, rfl,
        congrArg ((inst.runState alg t).marked ∪ ·) (Set.pair_comm _ _)⟩

/-- Achieving rendezvous is invariant under swapping `baseA` and `baseB`. -/
theorem achievesRendezvous_swap {V : Type*} (inst : Instance V) (alg : Algorithm) :
    inst.swap.AchievesRendezvous alg ↔ inst.AchievesRendezvous alg := by
  simp only [Instance.achievesRendezvous_iff]
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
  · have h := runState_swap inst alg t
    rw [h.1, h.2.1] at ht
    exact ht.symm
  · have h := runState_swap inst alg t
    rw [h.1, h.2.1]
    exact ht.symm

/-! ### Counterexample to literal Lemma 2.1 on the 3-vertex path `P₃` -/

/-- Underlying simple graph of the 3-vertex path `P₃` with edges `{0, 1}` and `{0, 2}`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩

/-- Degree function of `P₃`: vertex `0` has degree `2`, vertices `1` and `2` have degree `1`. -/
def path3Deg (v : Fin 3) : ℕ :=
  if v = 0 then 2 else 1

/-- Port numbering of `P₃`: edge `{0, 1}` has ports `(0, 0)` and edge `{0, 2}` has `(1, 0)`. -/
def path3PortEquiv (v : Fin 3) : path3Graph.neighborSet v ≃ Fin (path3Deg v) :=
  match v with
  | 0 =>
      { toFun := fun x ↦ if x.1 = 1 then ⟨0, by simp [path3Deg]⟩ else ⟨1, by simp [path3Deg]⟩
        invFun := fun p ↦
          if p.val = 0 then ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
          else ⟨2, Or.inl ⟨rfl, Or.inr rfl⟩⟩
        left_inv := by
          rintro ⟨u, hu⟩
          change (0 = 0 ∧ (u = 1 ∨ u = 2)) ∨ ((0 = 1 ∨ 0 = 2) ∧ u = 0) at hu
          fin_cases u <;> simp at hu ⊢
        right_inv := by
          intro p
          fin_cases p <;> rfl }
  | 1 =>
      { toFun := fun _ ↦ ⟨0, by simp [path3Deg]⟩
        invFun := fun _ ↦ ⟨0, Or.inr ⟨Or.inl rfl, rfl⟩⟩
        left_inv := by
          rintro ⟨u, hu⟩
          change (1 = 0 ∧ (u = 1 ∨ u = 2)) ∨ ((1 = 1 ∨ 1 = 2) ∧ u = 0) at hu
          fin_cases u <;> simp at hu ⊢
        right_inv := by
          intro p
          fin_cases p
          rfl }
  | 2 =>
      { toFun := fun _ ↦ ⟨0, by simp [path3Deg]⟩
        invFun := fun _ ↦ ⟨0, Or.inr ⟨Or.inr rfl, rfl⟩⟩
        left_inv := by
          rintro ⟨u, hu⟩
          change (2 = 0 ∧ (u = 1 ∨ u = 2)) ∨ ((2 = 1 ∨ 2 = 2) ∧ u = 0) at hu
          fin_cases u <;> simp at hu ⊢
        right_inv := by
          intro p
          fin_cases p
          rfl }

/-- Port-labeled 3-vertex path `P₃`. -/
def path3PortGraph : PortGraph (Fin 3) where
  graph := path3Graph
  deg := path3Deg
  portEquiv := path3PortEquiv

/-- Rendezvous instance on `P₃` with non-symmetric bases `baseA = 0` and `baseB = 1`. -/
def path3Instance : Instance (Fin 3) where
  graph := path3PortGraph
  countable := inferInstance
  connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 3, path3Graph.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Or.inr rfl⟩)
    exact (h0 u).symm.trans (h0 v)
  baseA := 0
  baseB := 1
  base_ne := by decide

/-- Degree evaluations on `path3PortGraph`. -/
private theorem path3_deg_vals :
    path3PortGraph.deg 0 = 2 ∧ path3PortGraph.deg 1 = 1 ∧ path3PortGraph.deg 2 = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Neighbor and entering-port evaluations on `path3PortGraph`. -/
private theorem path3_port_vals :
    path3PortGraph.neighbor 0 ⟨0, by decide⟩ = 1 ∧
    (path3PortGraph.enterPort 0 ⟨0, by decide⟩).val = 0 ∧
    path3PortGraph.neighbor 0 ⟨1, by decide⟩ = 2 ∧
    (path3PortGraph.enterPort 0 ⟨1, by decide⟩).val = 0 ∧
    path3PortGraph.neighbor 1 ⟨0, by decide⟩ = 0 ∧
    (path3PortGraph.enterPort 1 ⟨0, by decide⟩).val = 0 := by
  have hn00 : path3PortGraph.neighbor 0 ⟨0, by decide⟩ = 1 := by
    rw [PortGraph.neighbor_eq_symm_val]; rfl
  have hn01 : path3PortGraph.neighbor 0 ⟨1, by decide⟩ = 2 := by
    rw [PortGraph.neighbor_eq_symm_val]; rfl
  have hn10 : path3PortGraph.neighbor 1 ⟨0, by decide⟩ = 0 := by
    rw [PortGraph.neighbor_eq_symm_val]; rfl
  refine ⟨hn00, ?_, hn01, ?_, hn10, ?_⟩
  · have hlt : (path3PortGraph.enterPort 0 ⟨0, by decide⟩).val <
        path3PortGraph.deg (path3PortGraph.neighbor 0 ⟨0, by decide⟩) :=
      (path3PortGraph.enterPort 0 ⟨0, by decide⟩).isLt
    have hdeg : path3PortGraph.deg (path3PortGraph.neighbor 0 ⟨0, by decide⟩) = 1 := by
      rw [hn00]; rfl
    omega
  · have hlt : (path3PortGraph.enterPort 0 ⟨1, by decide⟩).val <
        path3PortGraph.deg (path3PortGraph.neighbor 0 ⟨1, by decide⟩) :=
      (path3PortGraph.enterPort 0 ⟨1, by decide⟩).isLt
    have hdeg : path3PortGraph.deg (path3PortGraph.neighbor 0 ⟨1, by decide⟩) = 1 := by
      rw [hn01]; rfl
    omega
  · rw [PortGraph.enterPort_eq_portEquiv]
    have hport : ∀ (w : Fin 3) (hw : w = 0)
        (hmem : (1 : Fin 3) ∈ path3PortGraph.graph.neighborSet w),
        (path3PortGraph.portEquiv w ⟨1, hmem⟩).val = 0 := by
      rintro w rfl hmem; rfl
    exact hport _ hn10 _

/-- Vertices `0` and `1` in `P₃` are non-symmetric (`deg 0 = 2 ≠ 1 = deg 1`). -/
theorem path3_not_symmetric : ¬ path3PortGraph.Symmetric 0 1 := by
  intro hsym
  have hd := path3PortGraph.deg_eq_of_symmetric hsym
  rw [path3_deg_vals.1, path3_deg_vals.2.1] at hd
  omega

/-- Length-1 paths from `0` and `1` in `P₃`: both start with `[(0, 0)]` at index `0`. -/
theorem path3_pathsOfLength_one :
    path3PortGraph.pathsOfLength 0 1 = [[(0, 0)], [(1, 0)]] ∧
    path3PortGraph.pathsOfLength 1 1 = [[(0, 0)]] := by
  have hpv := path3_port_vals
  constructor
  · rw [PortGraph.pathsOfLength_succ]
    simp only [PortGraph.pathsOfLength_zero, List.map_cons, List.map_nil]
    have hfr : List.finRange (path3PortGraph.deg 0) = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
    rw [hfr, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil]
    simp [hpv.2.1, hpv.2.2.2.1]
  · rw [PortGraph.pathsOfLength_succ]
    simp only [PortGraph.pathsOfLength_zero, List.map_cons, List.map_nil]
    have hfr : List.finRange (path3PortGraph.deg 1) = [⟨0, by decide⟩] := rfl
    rw [hfr, List.flatMap_cons, List.flatMap_nil]
    simp [hpv.2.2.2.2.2]

/-- Distance between `0` and `1` in `P₃` is `1`. -/
theorem path3_dist : path3PortGraph.graph.dist 0 1 = 1 := by
  have hle : path3PortGraph.graph.dist 0 1 ≤ 1 := by
    have hadj : path3PortGraph.graph.Adj 0 1 := Or.inl ⟨rfl, Or.inl rfl⟩
    exact SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
  have hpos : 0 < path3PortGraph.graph.dist 0 1 := path3Instance.dist_pos
  omega

/-- Every round `t ≤ startRound (1 + L)` (`L ≥ 1`) falls inside some bit period `m < L` at an
offset `d ≤ periodLen (1 + m)`. -/
private theorem exists_bit_offset_le {L : ℕ} (hL : 1 ≤ L) {t : ℕ} (ht : t ≤ startRound (1 + L)) :
    ∃ m < L, ∃ d ≤ periodLen (1 + m), t = startRound (1 + m) + d := by
  induction L with
  | zero => omega
  | succ L ih =>
      rcases L with _ | L'
      · refine ⟨0, Nat.zero_lt_one, t, ?_, by simp [startRound_one]⟩
        have hsr : startRound (1 + 1) = startRound 1 + periodLen 1 := startRound_succ le_rfl
        rw [hsr, startRound_one, Nat.zero_add] at ht
        simpa using ht
      · by_cases hle : t ≤ startRound (1 + (L' + 1))
        · rcases ih (by omega) hle with ⟨m, hm, d, hd, rfl⟩
          exact ⟨m, Nat.lt_succ_of_lt hm, d, hd, rfl⟩
        · refine ⟨L' + 1, Nat.lt_succ_self _, t - startRound (1 + (L' + 1)), ?_, by omega⟩
          have hsr : startRound (1 + (L' + 1 + 1)) =
              startRound (1 + (L' + 1)) + periodLen (1 + (L' + 1)) := by
            rw [show 1 + (L' + 1 + 1) = (1 + (L' + 1)) + 1 by omega, startRound_succ (by omega)]
          omega

/-- **Counterexample to the literal critical-segment bound of Lemma 2.1** (`\label{th:nonsym}`,
`main.tex:263-265`):
On the connected non-symmetric instance `path3Instance` (`P₃`, `baseA = 0`, `baseB = 1`), we have
`k = 1`, `D = 1`, and for both agents the unique critical path is `[(0, 0)]` at index `0` of
`pathsOfLength _ 1`. For EVERY path encoding `enc : PortPath → List Bool`, both agents execute
identical critical segments `T₃(enc [(0, 0)])` in lockstep during rounds
`0 .. startRound (|T₃(enc [(0, 0)])| + 1)` and never occupy the same vertex at any round in that
interval. -/
theorem lemma_nonsym_counterexample (enc : PortPath → List Bool) :
    ¬ path3Instance.graph.Symmetric path3Instance.baseA path3Instance.baseB ∧
    path3Instance.graph.graph.dist path3Instance.baseA path3Instance.baseB = 1 ∧
    path3Instance.graph.pathsOfLength path3Instance.baseA 1 = [[(0, 0)], [(1, 0)]] ∧
    path3Instance.graph.pathsOfLength path3Instance.baseB 1 = [[(0, 0)]] ∧
    ∀ t ≤ startRound ((T3 (enc [(0, 0)])).length + 1),
      (path3Instance.runState (algorithmFootprint enc) t).posA ≠
        (path3Instance.runState (algorithmFootprint enc) t).posB := by
  refine ⟨by simpa [path3Instance] using path3_not_symmetric,
    by simpa [path3Instance] using path3_dist,
    by simpa [path3Instance] using path3_pathsOfLength_one.1,
    by simpa [path3Instance] using path3_pathsOfLength_one.2, ?_⟩
  let markedAt : ℕ → Set (Fin 3) :=
    fun r ↦ (path3Instance.runState (algorithmFootprint enc) r).marked
  have hp0A : 0 < (path3PortGraph.pathsOfLength 0 1).length := by
    rw [path3_pathsOfLength_one.1]; decide
  have hp0B : 0 < (path3PortGraph.pathsOfLength 1 1).length := by
    rw [path3_pathsOfLength_one.2]; decide
  have hstartA :
      let outPaths := (path3PortGraph.pathsOfLength 0 1).map (List.map Prod.fst)
      let st0 : FootprintState :=
        { level := 1, bitIdx := 1, prevW := [], outPaths := outPaths,
          stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun path3PortGraph enc markedAt 0 (startRound 1) =
        (0, (startCurrentBit st0 ⟨path3PortGraph.deg 0, none, true⟩).1,
          (startCurrentBit st0 ⟨path3PortGraph.deg 0, none, true⟩).2) := by
    rw [startRound_one]
    exact singleRun_zero_eq_startCurrentBit path3PortGraph enc markedAt 0 (by decide)
  have hstartB :
      let outPaths := (path3PortGraph.pathsOfLength 1 1).map (List.map Prod.fst)
      let st0 : FootprintState :=
        { level := 1, bitIdx := 1, prevW := [], outPaths := outPaths,
          stage := .explore 0 0 [] [] [] [], currOutP := [], recording := false,
          recorded := none, phase := .waitBase 0 }
      singleRun path3PortGraph enc markedAt 1 (startRound 1) =
        (1, (startCurrentBit st0 ⟨path3PortGraph.deg 1, none, true⟩).1,
          (startCurrentBit st0 ⟨path3PortGraph.deg 1, none, true⟩).2) := by
    rw [startRound_one]
    exact singleRun_zero_eq_startCurrentBit path3PortGraph enc markedAt 1 (by decide)
  rcases run_explore_copy path3PortGraph enc markedAt 0 1 le_rfl [] 0 hp0A 1 le_rfl []
      (fun h ↦ by omega) [] [] [] hstartA with ⟨_, _, hSpecA, _⟩
  rcases run_explore_copy path3PortGraph enc markedAt 1 1 le_rfl [] 0 hp0B 1 le_rfl []
      (fun h ↦ by omega) [] [] [] hstartB with ⟨_, _, hSpecB, _⟩
  have hπ0A : (path3PortGraph.pathsOfLength 0 1)[0]'hp0A = [(0, 0)] := by
    simp [path3_pathsOfLength_one.1]
  have hπ0B : (path3PortGraph.pathsOfLength 1 1)[0]'hp0B = [(0, 0)] := by
    simp [path3_pathsOfLength_one.2]
  have hnodeA : path3PortGraph.pathNodeAt 0 [(0, 0)] 1 = 1 := by
    apply path3PortGraph.pathNodeAt_of_followPath
    simp only [List.take_succ_cons, List.take_zero]
    rw [PortGraph.followPath_cons]
    simp [path3_deg_vals.1, path3_port_vals.1, path3_port_vals.2.1]
  have hnodeB : path3PortGraph.pathNodeAt 1 [(0, 0)] 1 = 0 := by
    apply path3PortGraph.pathNodeAt_of_followPath
    simp only [List.take_succ_cons, List.take_zero]
    rw [PortGraph.followPath_cons]
    simp [path3_deg_vals.2.1, path3_port_vals.2.2.2.2.1, path3_port_vals.2.2.2.2.2]
  intro t ht
  have hL : 1 ≤ (T3 (enc [(0, 0)])).length := by simp [T3_length]
  have ht' : t ≤ startRound (1 + (T3 (enc [(0, 0)])).length) := by
    simpa [Nat.add_comm] using ht
  rcases exists_bit_offset_le hL ht' with ⟨m, hm, d, hd, rfl⟩
  have hA := hSpecA m (by simpa [hπ0A] using hm)
  have hB := hSpecB m (by simpa [hπ0B] using hm)
  simp only [hπ0A] at hA
  simp only [hπ0B] at hB
  have hrunA : (path3Instance.runState (algorithmFootprint enc) (startRound (1 + m) + d)).posA =
      (singleRun path3PortGraph enc markedAt 0 (startRound (1 + m) + d)).1 :=
    (runState_eq_singleRun_A path3Instance enc _).1
  have hrunB : (path3Instance.runState (algorithmFootprint enc) (startRound (1 + m) + d)).posB =
      (singleRun path3PortGraph enc markedAt 1 (startRound (1 + m) + d)).1 :=
    (runState_eq_singleRun_B path3Instance enc _).1
  rw [hrunA, hrunB]
  cases hb : (T3 (enc [(0, 0)]))[m]'hm with
  | false =>
      have hposA := hA.passive_pos hb d hd
      have hposB := hB.passive_pos hb d hd
      rw [hposA, hposB]
      decide
  | true =>
      by_cases hd0 : d = 0 ∨ 1 * (3 * (1 + m) ^ 2) ≤ d
      · have hposA := hA.active_base hb d hd0 hd
        have hposB := hB.active_base hb d hd0 hd
        rw [hposA, hposB]
        decide
      · have hd1 : 1 ≤ d := by omega
        have hd2 : d ≤ 3 * (1 + m) ^ 2 - 1 := by omega
        have hposA := hA.active_wait hb 1 le_rfl le_rfl d hd1 hd2
        have hposB := hB.active_wait hb 1 le_rfl le_rfl d hd1 hd2
        simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at hposA hposB
        rw [hposA, hposB, hnodeA, hnodeB]
        decide

/-! ### Sharp repair of Lemma 2.1 -/

/-- One-sided non-symmetric rendezvous theorem: if some `PortPath` `σ` is valid from `baseA` and
invalid from `baseB`, then `algorithmFootprint enc` achieves rendezvous under any injective
`1`-prefixed path encoding `enc`. -/
private theorem rendezvous_of_exists_valid_not_valid {V : Type*} (inst : Instance V)
    (σ : PortPath) (hA : inst.graph.IsValidPath inst.baseA σ)
    (hnotB : ¬ inst.graph.IsValidPath inst.baseB σ)
    (enc : PortPath → List Bool)
    (hhead : ∀ π : PortPath, (enc π).head? = some true)
    (hinj : Function.Injective enc) :
    inst.AchievesRendezvous (algorithmFootprint enc) := by
  let G := inst.graph
  let markedAt : ℕ → Set V := fun r ↦ (inst.runState (algorithmFootprint enc) r).marked
  have hσPos : 1 ≤ σ.length := by
    cases σ with
    | nil =>
        exfalso
        exact hnotB ((G.isValidPath_iff_exists inst.baseB []).2 ⟨inst.baseB, G.followPath_nil _⟩)
    | cons _ _ => simp
  let D := G.graph.dist inst.baseA inst.baseB
  have hD1 : 1 ≤ D := inst.dist_pos
  let α := max σ.length D
  have hα1 : 1 ≤ α := le_trans hD1 (Nat.le_max_right _ _)
  -- Extend `σ` to length `α` (still valid from `baseA` and invalid from `baseB`)
  obtain ⟨wσ, hwσ⟩ := (G.isValidPath_iff_exists inst.baseA σ).1 hA
  rcases G.exists_extend_path inst.one_le_deg hwσ (α - σ.length) with ⟨σ', hσ'len, hσ'pre, hσ'val⟩
  have hσ'lenEq : σ'.length = α := by omega
  have hσ'mem : σ' ∈ G.pathsOfLength inst.baseA α :=
    (G.mem_pathsOfLength inst.baseA α σ').2 ⟨hσ'lenEq, hσ'val⟩
  have hσ'notB : ¬ G.IsValidPath inst.baseB σ' :=
    fun hvalB ↦ hnotB (G.isValidPath_of_prefix hσ'pre hvalB)
  -- Extend a shortest path `π₀` from `baseA` to `baseB` to length `α`
  rcases inst.exists_shortest_portPath with ⟨π₀, hπ₀len, hπ₀fol⟩
  have hπ₀lenD : π₀.length = D := hπ₀len
  rcases G.exists_extend_path inst.one_le_deg hπ₀fol (α - D) with ⟨π', hπ'len, hπ'pre, hπ'val⟩
  have hπ'lenEq : π'.length = α := by omega
  have hπ'mem : π' ∈ G.pathsOfLength inst.baseA α :=
    (G.mem_pathsOfLength inst.baseA α π').2 ⟨hπ'lenEq, hπ'val⟩
  have hπ'node : G.pathNodeAt inst.baseA π' D = inst.baseB := by
    rcases hπ'pre with ⟨suf, rfl⟩
    rw [G.pathNodeAt_append_left inst.baseA π₀ suf (by omega), ← hπ₀lenD]
    exact G.pathNodeAt_length hπ₀fol
  -- Extract `tpA` through level `α` and locate the off-diagonal copy `(σ', π')` in `B_α`
  rcases run_tape_prefix G enc markedAt inst.baseA inst.one_le_deg α with
    ⟨tpA, _, _, _, hSpecA, hLocA⟩
  rcases hLocA α hα1 le_rfl σ' hσ'mem π' hπ'mem with ⟨preA, sufA, _, hleA, hgetA⟩
  set off := (preA.flatMap TapeChunk.bits).length
  set K_B := off + (T3 (enc σ')).length
  -- Extract `tpB` long enough to cover the entire copy `off .. off + |T₃(enc σ')| - 1`
  rcases run_tape_prefix G enc markedAt inst.baseB inst.one_le_deg K_B with
    ⟨tpB, hBitsB, hLenB, hValidB, hSpecB, _⟩
  set bitsB := tpB.chunks.flatMap TapeChunk.bits
  have hbitsBLen : bitsB.length = tpB.entries.length := by
    rw [← hBitsB, List.length_map]
  have hleB : off + (T3 (enc σ')).length ≤ tpB.entries.length := by
    have : K_B ≤ 11 * K_B := by omega
    omega
  have hT3Len : 7 ≤ (T3 (enc σ')).length := by simp [T3_length]
  -- Helper: any index `m < (T3 (enc σ')).length` with `(T3 (enc σ'))[m] = true` and
  -- `bitsB[off + m] = false` yields rendezvous via `rendezvous_of_active_passive_bit`.
  have hmeet_of_idx : ∀ m (hm : m < (T3 (enc σ')).length),
      (T3 (enc σ'))[m] = true → bitsB[off + m]'(by omega) = false →
      inst.AchievesRendezvous (algorithmFootprint enc) := by
    intro m hm hA1 hB0
    have hEA := hSpecA (off + m) (by omega)
    rw [hgetA m hm] at hEA
    have hEB := hSpecB (off + m) (by omega)
    have hEBbit : (tpB.entries[off + m]'(by omega)).bit = false := by
      have hgetBit : (tpB.entries.map TapeEntry.bit)[off + m]'(by rw [List.length_map]; omega) =
          (tpB.entries[off + m]'(by omega)).bit := List.getElem_map TapeEntry.bit
      rw [← hgetBit]
      have heq : (tpB.entries.map TapeEntry.bit)[off + m]'(by rw [List.length_map]; omega) =
          bitsB[off + m]'(by omega) := by
        congr 1
      rw [heq, hB0]
    exact rendezvous_of_active_passive_bit inst enc hD1 (Nat.le_max_right _ _) hEA.level_le hπ'node
      (hEA.active_wait hA1 D hD1 (Nat.le_max_right _ _)) (hEB.passive_pos hEBbit)
  -- Case split on whether `bitsB` has `111` at `off + 1`
  by_cases h111 : HasThreeOnesAt bitsB (off + 1)
  · -- Case 2: `bitsB` starts a `c`-chunk `T₃(L')` at the exact same offset `off`
    have hwfB : ∀ ch ∈ tpB.chunks, ch.WellFormed := by
      intro ch hch
      cases ch with
      | f W => simp
      | c L =>
          rcases hValidB L hch with ⟨τ, _, rfl⟩
          simp [hhead τ]
    rcases (chunkList_three_ones_iff tpB.chunks hwfB (off + 1)).1 h111 with
      ⟨preB, L', sufB, hchB, hoffB⟩
    have hpreBLen : (preB.flatMap TapeChunk.bits).length = off := by omega
    have hL'mem : TapeChunk.c L' ∈ tpB.chunks := by rw [hchB]; simp
    rcases hValidB L' hL'mem with ⟨τ, hτval, hL'eq⟩
    have hne : enc σ' ≠ L' := by
      intro heq
      have hστ : σ' = τ := hinj (heq.trans hL'eq)
      exact hσ'notB (hστ ▸ hτval)
    rcases T3_exists_one_zero_of_ne hne with ⟨m, hm1, hm2, hT3A, hT3B⟩
    have hB0 : bitsB[off + m]'(by omega) = false := by
      have hbitsEq :
          bitsB = preB.flatMap TapeChunk.bits ++ T3 L' ++ sufB.flatMap TapeChunk.bits := by
        simp only [bitsB, hchB, List.flatMap_append, List.flatMap_cons, TapeChunk.bits_c,
          List.append_assoc]
      have hltLeft : off + m < (preB.flatMap TapeChunk.bits ++ T3 L').length := by
        rw [List.length_append, hpreBLen]; omega
      have hget : bitsB[off + m]'(by omega) =
          (preB.flatMap TapeChunk.bits ++ T3 L' ++ sufB.flatMap TapeChunk.bits)[off + m]'(by
            rw [← hbitsEq]; omega) := by
        congr 1
      rw [hget, List.getElem_append_left hltLeft, List.getElem_append_right (by omega)]
      simp only [hpreBLen, Nat.add_sub_cancel_left]
      exact hT3B
    exact hmeet_of_idx m hm1 hT3A hB0
  · -- Case 1: `bitsB` has no `111` at `off + 1`, so one of `off + 1, off + 2, off + 3` is `0`
    have hA111 : HasThreeOnesAt (T3 (enc σ')) 1 := (T3_three_ones_iff (hhead σ') 1).2 rfl
    rcases (hasThreeOnesAt_iff (T3 (enc σ')) 1).1 hA111 with ⟨ha1, ha2, ha3, hb1, hb2, hb3⟩
    by_cases h1 : bitsB[off + 1]'(by omega) = false
    · exact hmeet_of_idx 1 ha1 hb1 h1
    · by_cases h2 : bitsB[off + 2]'(by omega) = false
      · exact hmeet_of_idx 2 ha2 hb2 h2
      · by_cases h3 : bitsB[off + 3]'(by omega) = false
        · exact hmeet_of_idx 3 ha3 hb3 h3
        · exfalso
          exact h111 ((hasThreeOnesAt_iff bitsB (off + 1)).2
            ⟨by omega, by omega, by omega,
              Bool.eq_true_of_not_eq_false h1,
              Bool.eq_true_of_not_eq_false h2,
              Bool.eq_true_of_not_eq_false h3⟩)

/-- **Sharp repaired Lemma 2.1** (`\label{th:nonsym}`, `main.tex:263-265`):
For any connected instance with non-symmetric bases and any injective `1`-prefixed path encoding
`enc : PortPath → List Bool`, `algorithmFootprint enc` achieves rendezvous. -/
theorem lemma_nonsym_repaired {V : Type*} (inst : Instance V)
    (hns : ¬ inst.graph.Symmetric inst.baseA inst.baseB)
    (enc : PortPath → List Bool)
    (hhead : ∀ π : PortPath, (enc π).head? = some true)
    (hinj : Function.Injective enc) :
    inst.AchievesRendezvous (algorithmFootprint enc) := by
  rw [PortGraph.symmetric_iff] at hns
  push Not at hns
  rcases hns with ⟨σ, ⟨hA, hnotB⟩ | ⟨hnotA, hB⟩⟩
  · exact rendezvous_of_exists_valid_not_valid inst σ hA hnotB enc hhead hinj
  · exact (achievesRendezvous_swap inst (algorithmFootprint enc)).1
      (rendezvous_of_exists_valid_not_valid inst.swap σ hB hnotA enc hhead hinj)

/-- Specialization of `lemma_nonsym_repaired` to the canonical encoding `injectivePathEncode`. -/
theorem lemma_nonsym_repaired_canonical {V : Type*} (inst : Instance V)
    (hns : ¬ inst.graph.Symmetric inst.baseA inst.baseB) :
    inst.AchievesRendezvous (algorithmFootprint injectivePathEncode) :=
  lemma_nonsym_repaired inst hns injectivePathEncode
    injectivePathEncode_head injectivePathEncode_injective

/-- Joint non-vacuity witness for `lemma_nonsym_repaired_canonical` on the non-degenerate 3-vertex
path `P₃`. -/
theorem nonvacuity_nonsymmetric :
    ∃ (inst : Instance (Fin 3)),
      ¬ inst.graph.Symmetric inst.baseA inst.baseB ∧
      inst.AchievesRendezvous (algorithmFootprint injectivePathEncode) := by
  have hns : ¬ path3Instance.graph.Symmetric path3Instance.baseA path3Instance.baseB := by
    simpa [path3Instance] using path3_not_symmetric
  exact ⟨path3Instance, hns, lemma_nonsym_repaired_canonical path3Instance hns⟩

end Papers.arxiv_2608_08981
