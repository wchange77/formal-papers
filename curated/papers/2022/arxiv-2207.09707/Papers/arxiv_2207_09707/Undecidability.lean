module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.CounterAutomata
public import Papers.arxiv_2207_09707.Defs
public import Papers.arxiv_2207_09707.UndecidabilityProp2
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Papers.arxiv_2207_09707.CounterAutomataUndec

/-!
# Undecidability of Careful Cooperative Rational Synthesis (Section 3.2, Theorem 3)

Defines the concrete `Primcodable` finite decision problem `Careful2P2RReachable` for serial
2-player, 2-resource careful cooperative rational synthesis with reachability LTL objectives,
gives a primitive recursive reduction `twoCounterTo2P2R` from `TwoCounterReachable` whose arena is
isomorphic to `G_{Γ, t}` (`UndecidabilityProp2.lean`), and proves **Theorem 3**
(`not_computablePred_carefulSynthesis_2P2RReach`, `main.tex:1018-1020`).

## Main definitions

* `Papers.arxiv_2207_09707.Careful2P2RReachInstance`, `Careful2P2RReachable`: `Primcodable`
  concrete instances of serial 2-player, 2-resource careful cooperative rational synthesis with
  LTL reachability objectives.

## Main results

* `Papers.arxiv_2207_09707.not_computablePred_carefulSynthesis_2P2RReach`: **Theorem 3**
  (`main.tex:1018-1020`), undecidability of careful cooperative rational synthesis even with two
  players, two resources, serial finite arenas, and reachability LTL objectives.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
-/

public section

namespace Papers.arxiv_2207_09707

/-- A concrete finite instance of 2-player, 2-resource careful cooperative rational synthesis with
reachability LTL objectives (`◇target₁` for Player 1 and the global objective, `◇target₂` for
Player 2). -/
@[ext]
structure Careful2P2RReachInstance where
  /-- Maximum state index (states are `Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Initial state index `s₀`. -/
  init : ℕ
  /-- Player ownership per state (`false` = Player 1, `true` = Player 2). -/
  owners : List Bool
  /-- Directed edges with 2-resource integer costs `((src, dst), (c0, c1))`. -/
  edges : List ((ℕ × ℕ) × (ℤ × ℤ))
  /-- Target state indices for Player 1's reachability objective (and global objective `Obj`). -/
  target1 : List ℕ
  /-- Target state indices for Player 2's reachability objective. -/
  target2 : List ℕ
  deriving DecidableEq, Repr

/-- Equivalence encoding `Careful2P2RReachInstance` as nested products of `Primcodable` types. -/
def careful2P2RReachEquiv :
    Careful2P2RReachInstance ≃
      (ℕ × ℕ × List Bool) × (List ((ℕ × ℕ) × (ℤ × ℤ)) × List ℕ × List ℕ) where
  toFun inst := ((inst.numStates, inst.init, inst.owners), (inst.edges, inst.target1, inst.target2))
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv inst := by cases inst; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl

instance : Primcodable Careful2P2RReachInstance :=
  Primcodable.ofEquiv _ careful2P2RReachEquiv

/-- Semantic 2-player turn-based arena of a `Careful2P2RReachInstance`, with two atomic
propositions `0` (Player 1 / global target) and `1` (Player 2 target). -/
def Careful2P2RReachInstance.toArena (inst : Careful2P2RReachInstance) :
    Arena (Fin (inst.numStates + 1)) (Fin 2) (Fin 2) where
  owner s := if inst.owners.getD s.val false then 1 else 0
  init := ⟨inst.init % (inst.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  edges s s' := ∃ c : ℤ × ℤ, ((s.val, s'.val), c) ∈ inst.edges
  label s := { p : Fin 2 | (p = 0 ∧ s.val ∈ inst.target1) ∨ (p = 1 ∧ s.val ∈ inst.target2) }

/-- Semantic 2-resource cost function of a `Careful2P2RReachInstance`. -/
def Careful2P2RReachInstance.toCost (inst : Careful2P2RReachInstance)
    (s s' : Fin (inst.numStates + 1)) (r : Fin 2) : ℤ :=
  match inst.edges.find? (fun e => decide (e.1 = (s.val, s'.val))) with
  | some (_, (c0, c1)) => if r = 0 then c0 else c1
  | none => 0

/-- Player reachability LTL objectives `◇0` (Player 1) and `◇1` (Player 2). -/
def Careful2P2RReachInstance.toPlayerObj (inst : Careful2P2RReachInstance) (i : Fin 2) :
    Arena.Objective (Fin (inst.numStates + 1)) :=
  (LTLFormula.eventually (.atom i)).objective inst.toArena

/-- Global system reachability LTL objective `◇0`. -/
def Careful2P2RReachInstance.toGlobalObj (inst : Careful2P2RReachInstance) :
    Arena.Objective (Fin (inst.numStates + 1)) :=
  inst.toPlayerObj 0

/-- Decision problem predicate: serial 2-player, 2-resource careful cooperative rational synthesis
with reachability LTL objectives (`main.tex:1018-1020`). -/
def Careful2P2RReachable (inst : Careful2P2RReachInstance) : Prop :=
  inst.toArena.IsSerial ∧
  inst.toArena.HasCarefulSolution inst.toCost inst.toPlayerObj inst.toGlobalObj

theorem Careful2P2RReachInstance.toArena_init (inst : Careful2P2RReachInstance) :
    inst.toArena.init = ⟨inst.init % (inst.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  rfl

theorem Careful2P2RReachInstance.toArena_owner (inst : Careful2P2RReachInstance)
    (s : Fin (inst.numStates + 1)) :
    inst.toArena.owner s = if inst.owners.getD s.val false then 1 else 0 := by
  rfl

theorem Careful2P2RReachInstance.toArena_edges (inst : Careful2P2RReachInstance)
    (s s' : Fin (inst.numStates + 1)) :
    inst.toArena.edges s s' ↔ ∃ c : ℤ × ℤ, ((s.val, s'.val), c) ∈ inst.edges := by
  rfl

theorem Careful2P2RReachInstance.toArena_label (inst : Careful2P2RReachInstance)
    (s : Fin (inst.numStates + 1)) (p : Fin 2) :
    p ∈ inst.toArena.label s ↔
      (p = 0 ∧ s.val ∈ inst.target1) ∨ (p = 1 ∧ s.val ∈ inst.target2) := by
  rfl

theorem Careful2P2RReachInstance.toCost_apply (inst : Careful2P2RReachInstance)
    (s s' : Fin (inst.numStates + 1)) (r : Fin 2) :
    inst.toCost s s' r =
      match inst.edges.find? (fun e => decide (e.1 = (s.val, s'.val))) with
      | some (_, (c0, c1)) => if r = 0 then c0 else c1
      | none => 0 := by
  rfl

theorem Careful2P2RReachInstance.toPlayerObj_eq (inst : Careful2P2RReachInstance) (i : Fin 2) :
    inst.toPlayerObj i = (LTLFormula.eventually (.atom i)).objective inst.toArena := by
  rfl

theorem Careful2P2RReachInstance.toGlobalObj_eq (inst : Careful2P2RReachInstance) :
    inst.toGlobalObj = inst.toPlayerObj 0 := by
  rfl

theorem careful2P2RReachable_iff (inst : Careful2P2RReachInstance) :
    Careful2P2RReachable inst ↔
      inst.toArena.IsSerial ∧
      inst.toArena.HasCarefulSolution inst.toCost inst.toPlayerObj inst.toGlobalObj := by
  rfl

section Theorem3Proof

private theorem map_prefixOf {A B : Type*} (f : A → B) (π : ℕ → A) (k : ℕ) :
    (Arena.prefixOf π k).map f = Arena.prefixOf (fun n => f (π n)) k := by
  apply List.ext_getElem
  · simp [Arena.length_prefixOf]
  · intro j hj₁ hj₂
    rw [List.getElem_map, Arena.getElem_prefixOf, Arena.getElem_prefixOf]

/-- Transport `HasCarefulSolution` across a state-space isomorphism `e : S₁ ≃ S₂` preserving
init, owner, edges, edge costs, and objectives. -/
private theorem hasCarefulSolution_iff_of_equiv {S₁ S₂ P AP₁ AP₂ : Type*} [DecidableEq P] {d : ℕ}
    {G₁ : Arena S₁ P AP₁} {G₂ : Arena S₂ P AP₂}
    {cost₁ : S₁ → S₁ → Fin d → ℤ} {cost₂ : S₂ → S₂ → Fin d → ℤ}
    {obj₁ : P → Arena.Objective S₁} {obj₂ : P → Arena.Objective S₂}
    {gobj₁ : Arena.Objective S₁} {gobj₂ : Arena.Objective S₂}
    (e : S₁ ≃ S₂)
    (hinit : e G₁.init = G₂.init)
    (hown : ∀ s, G₂.owner (e s) = G₁.owner s)
    (hedge : ∀ s s', G₂.edges (e s) (e s') ↔ G₁.edges s s')
    (hcost : ∀ s s' r, G₁.edges s s' → cost₂ (e s) (e s') r = cost₁ s s' r)
    (hobj : ∀ i π, (fun n => e (π n)) ∈ obj₂ i ↔ π ∈ obj₁ i)
    (hgobj : ∀ π, (fun n => e (π n)) ∈ gobj₂ ↔ π ∈ gobj₁) :
    G₁.HasCarefulSolution cost₁ obj₁ gobj₁ ↔ G₂.HasCarefulSolution cost₂ obj₂ gobj₂ := by
  have mapPlay_iff : ∀ π : ℕ → S₁, (fun n => e (π n)) ∈ G₂.Plays ↔ π ∈ G₁.Plays := by
    intro π
    rw [G₁.mem_Plays_iff, G₂.mem_Plays_iff]
    constructor
    · rintro ⟨h0, he⟩
      exact ⟨e.injective (h0.trans hinit.symm), fun n => (hedge _ _).mp (he n)⟩
    · rintro ⟨h0, he⟩
      exact ⟨by rw [h0, hinit], fun n => (hedge _ _).mpr (he n)⟩
  have mapCost_eq : ∀ {π : ℕ → S₁}, π ∈ G₁.Plays → ∀ k r,
      Arena.playMultiCost cost₂ (fun n => e (π n)) k r = Arena.playMultiCost cost₁ π k r := by
    intro π hπ k r
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Arena.playMultiCost_succ, Arena.playMultiCost_succ, ih,
        hcost _ _ _ (G₁.mem_Plays_edge hπ k)]
  have mapEn_iff : ∀ π : ℕ → S₁,
      (fun n => e (π n)) ∈ G₂.multiEnergyObjective cost₂ ↔ π ∈ G₁.multiEnergyObjective cost₁ := by
    intro π
    rw [G₁.mem_multiEnergyObjective_iff, G₂.mem_multiEnergyObjective_iff, mapPlay_iff]
    constructor
    · rintro ⟨hp, hc⟩; exact ⟨hp, fun k r => by simpa [mapCost_eq hp] using hc k r⟩
    · rintro ⟨hp, hc⟩; exact ⟨hp, fun k r => by simpa [mapCost_eq hp] using hc k r⟩
  have mapHist_iff : ∀ h : List S₁, h.map e ∈ G₂.Hist ↔ h ∈ G₁.Hist := by
    intro h
    rw [G₁.mem_Hist_iff, G₂.mem_Hist_iff]
    constructor
    · rintro ⟨π₂, hπ₂, k, hpre⟩
      let π₁ : ℕ → S₁ := fun n => e.symm (π₂ n)
      have hπ₁ : π₁ ∈ G₁.Plays := (mapPlay_iff π₁).mp (by simpa [π₁] using hπ₂)
      refine ⟨π₁, hπ₁, k, ?_⟩
      apply List.map_injective_iff.mpr e.injective
      rw [hpre, map_prefixOf e π₁ k]
      simp [π₁]
    · rintro ⟨π₁, hπ₁, k, rfl⟩
      exact ⟨fun n => e (π₁ n), (mapPlay_iff π₁).mpr hπ₁, k, map_prefixOf e π₁ k⟩
  have mapHistOf_iff : ∀ i (h : List S₁), h.map e ∈ G₂.HistOf i ↔ h ∈ G₁.HistOf i := by
    intro i h
    rw [G₁.mem_HistOf_iff, G₂.mem_HistOf_iff]
    constructor
    · rintro ⟨hh, ho⟩
      have hh₁ : h ∈ G₁.Hist := (mapHist_iff h).mp hh
      refine ⟨hh₁, ?_⟩
      rw [G₂.histLast_eq_getLast] at ho
      rw [G₁.histLast_eq_getLast]
      have hgl : (h.map e).getLast (G₂.hist_ne_nil hh) =
          e (h.getLast (G₁.hist_ne_nil hh₁)) := by simp
      rw [hgl, hown] at ho
      exact ho
    · rintro ⟨hh, ho⟩
      have hh₂ : h.map e ∈ G₂.Hist := (mapHist_iff h).mpr hh
      refine ⟨hh₂, ?_⟩
      rw [G₁.histLast_eq_getLast] at ho
      rw [G₂.histLast_eq_getLast]
      have hgl : (h.map e).getLast (G₂.hist_ne_nil hh₂) =
          e (h.getLast (G₁.hist_ne_nil hh)) := by simp
      rw [hgl, hown]
      exact ho
  have map_symm_map : ∀ h : List S₂, (h.map e.symm).map e = h := by
    intro h; simp [List.map_map]
  let fwdStrat : ∀ {i}, G₁.Strategy i → G₂.Strategy i := fun {i} σ =>
    { move := fun h hh =>
        e (σ.move (h.map e.symm) ((mapHistOf_iff i (h.map e.symm)).mp (by rwa [map_symm_map])))
      valid := fun h hh => by
        have hh' : h.map e.symm ∈ G₁.HistOf i :=
          (mapHistOf_iff i (h.map e.symm)).mp (by rwa [map_symm_map])
        have hv := σ.valid (h.map e.symm) hh'
        have hgl : G₂.histLast (G₂.mem_Hist_of_mem_HistOf hh) =
            e (G₁.histLast (G₁.mem_Hist_of_mem_HistOf hh')) := by
          rw [G₁.histLast_eq_getLast, G₂.histLast_eq_getLast]
          simp
        rw [hgl, hedge]
        exact hv }
  let bwdStrat : ∀ {i}, G₂.Strategy i → G₁.Strategy i := fun {i} σ =>
    { move := fun h hh => e.symm (σ.move (h.map e) ((mapHistOf_iff i h).mpr hh))
      valid := fun h hh => by
        have hv := σ.valid (h.map e) ((mapHistOf_iff i h).mpr hh)
        have hgl : G₂.histLast (G₂.mem_Hist_of_mem_HistOf ((mapHistOf_iff i h).mpr hh)) =
            e (G₁.histLast (G₁.mem_Hist_of_mem_HistOf hh)) := by
          rw [G₁.histLast_eq_getLast, G₂.histLast_eq_getLast]
          simp
        rw [hgl] at hv
        rw [← hedge, Equiv.apply_symm_apply]
        exact hv }
  have hcomp_fwd : ∀ {i} (σ : G₁.Strategy i) (π : ℕ → S₁),
      G₂.Compatible (fwdStrat σ) (fun n => e (π n)) ↔ G₁.Compatible σ π := by
    intro i σ π
    rw [G₁.compatible_iff, G₂.compatible_iff, mapPlay_iff]
    refine and_congr_right fun hπ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
    · have hk₂ : Arena.prefixOf (fun n => e (π n)) k ∈ G₂.HistOf i := by
        rw [← map_prefixOf e π k]; exact (mapHistOf_iff i _).mpr hk
      have hs := h k hk₂
      dsimp only [fwdStrat] at hs
      have hback : (Arena.prefixOf (fun n => e (π n)) k).map e.symm = Arena.prefixOf π k := by
        rw [map_prefixOf e.symm (fun n => e (π n)) k]; simp
      have hmeq : ∀ (h₁ h₂ : List S₁) (_ : h₁ = h₂) (p₁ : h₁ ∈ G₁.HistOf i)
          (p₂ : h₂ ∈ G₁.HistOf i), σ.move h₁ p₁ = σ.move h₂ p₂ := by rintro _ _ rfl _ _; rfl
      exact e.injective (hmeq _ _ hback _ hk ▸ hs)
    · have hback : (Arena.prefixOf (fun n => e (π n)) k).map e.symm = Arena.prefixOf π k := by
        rw [map_prefixOf e.symm (fun n => e (π n)) k]; simp
      have hk₁ : Arena.prefixOf π k ∈ G₁.HistOf i := by
        rw [← hback]
        exact (mapHistOf_iff i _).mp (by rwa [map_symm_map])
      dsimp only [fwdStrat]
      have hmeq : ∀ (h₁ h₂ : List S₁) (_ : h₁ = h₂) (p₁ : h₁ ∈ G₁.HistOf i)
          (p₂ : h₂ ∈ G₁.HistOf i), σ.move h₁ p₁ = σ.move h₂ p₂ := by rintro _ _ rfl _ _; rfl
      rw [hmeq _ _ hback _ hk₁, h k hk₁]
  have hcomp_bwd : ∀ {i} (σ : G₂.Strategy i) (π : ℕ → S₁),
      G₁.Compatible (bwdStrat σ) π ↔ G₂.Compatible σ (fun n => e (π n)) := by
    intro i σ π
    rw [G₁.compatible_iff, G₂.compatible_iff, mapPlay_iff]
    refine and_congr_right fun hπ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
    · have hmap : (Arena.prefixOf π k).map e = Arena.prefixOf (fun n => e (π n)) k :=
        map_prefixOf e π k
      have hk₁ : Arena.prefixOf π k ∈ G₁.HistOf i := (mapHistOf_iff i _).mp (hmap.symm ▸ hk)
      have hs := h k hk₁
      dsimp only [bwdStrat] at hs
      have hmeq : ∀ (h₁ h₂ : List S₂) (_ : h₁ = h₂) (p₁ : h₁ ∈ G₂.HistOf i)
          (p₂ : h₂ ∈ G₂.HistOf i), σ.move h₁ p₁ = σ.move h₂ p₂ := by rintro _ _ rfl _ _; rfl
      have hs' := congrArg e hs
      rw [Equiv.apply_symm_apply] at hs'
      exact (hmeq _ _ hmap _ hk).symm.trans hs'
    · have hmap : (Arena.prefixOf π k).map e = Arena.prefixOf (fun n => e (π n)) k :=
        map_prefixOf e π k
      have hk₂ : Arena.prefixOf (fun n => e (π n)) k ∈ G₂.HistOf i :=
        hmap ▸ (mapHistOf_iff i _).mpr hk
      dsimp only [bwdStrat]
      have hmeq : ∀ (h₁ h₂ : List S₂) (_ : h₁ = h₂) (p₁ : h₁ ∈ G₂.HistOf i)
          (p₂ : h₂ ∈ G₂.HistOf i), σ.move h₁ p₁ = σ.move h₂ p₂ := by rintro _ _ rfl _ _; rfl
      rw [hmeq _ _ hmap _ hk₂, h k hk₂, Equiv.symm_apply_apply]
  rw [G₁.hasCarefulSolution_iff, G₂.hasCarefulSolution_iff]
  constructor
  · rintro ⟨σ, hsol⟩
    rw [G₁.isCarefulSolution_iff] at hsol
    rcases hsol with ⟨π, hπ_out, hπ_en, hπ_g, hne⟩
    refine ⟨fun i => fwdStrat (σ i), (G₂.isCarefulSolution_iff _ _ _ _).mpr
      ⟨fun n => e (π n), ?_, (mapEn_iff π).mpr hπ_en, (hgobj π).mpr hπ_g,
        fun i σ' π' hπ'_out hπ'_obj hπ'_en => ?_⟩⟩
    · rw [G₂.isOutcome_iff_compatible]
      exact ⟨(mapPlay_iff π).mpr hπ_out.mem_Plays, fun i => (hcomp_fwd (σ i) π).mpr
        (hπ_out.compatible i)⟩
    · let π₁ : ℕ → S₁ := fun n => e.symm (π' n)
      have hπ'_eq : (fun n => e (π₁ n)) = π' := funext fun n => e.apply_symm_apply (π' n)
      have hπ₁_out : G₁.IsOutcome (G₁.updateProfile σ i (bwdStrat σ')) π₁ := by
        rw [G₁.isOutcome_iff_compatible]
        refine ⟨(mapPlay_iff π₁).mp (hπ'_eq ▸ hπ'_out.mem_Plays), fun j => ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [G₁.updateProfile_same, hcomp_bwd, hπ'_eq]
          have := hπ'_out.compatible j
          rwa [G₂.updateProfile_same] at this
        · rw [G₁.updateProfile_ne _ hji, ← hcomp_fwd, hπ'_eq]
          have := hπ'_out.compatible j
          rwa [G₂.updateProfile_ne _ hji] at this
      exact (hobj i π).mpr (hne i (bwdStrat σ') π₁ hπ₁_out
        ((hobj i π₁).mp (hπ'_eq ▸ hπ'_obj)) ((mapEn_iff π₁).mp (hπ'_eq ▸ hπ'_en)))
  · rintro ⟨σ, hsol⟩
    rw [G₂.isCarefulSolution_iff] at hsol
    rcases hsol with ⟨π₂, hπ₂_out, hπ₂_en, hπ₂_g, hne⟩
    let π : ℕ → S₁ := fun n => e.symm (π₂ n)
    have hπ₂_eq : (fun n => e (π n)) = π₂ := funext fun n => e.apply_symm_apply (π₂ n)
    refine ⟨fun i => bwdStrat (σ i), (G₁.isCarefulSolution_iff _ _ _ _).mpr
      ⟨π, ?_, (mapEn_iff π).mp (hπ₂_eq ▸ hπ₂_en), (hgobj π).mp (hπ₂_eq ▸ hπ₂_g),
        fun i σ' π' hπ'_out hπ'_obj hπ'_en => ?_⟩⟩
    · rw [G₁.isOutcome_iff_compatible]
      exact ⟨(mapPlay_iff π).mp (hπ₂_eq ▸ hπ₂_out.mem_Plays), fun i => (hcomp_bwd (σ i) π).mpr
        (hπ₂_eq ▸ hπ₂_out.compatible i)⟩
    · have hπ₂'_out : G₂.IsOutcome (G₂.updateProfile σ i (fwdStrat σ')) (fun n => e (π' n)) := by
        rw [G₂.isOutcome_iff_compatible]
        refine ⟨(mapPlay_iff π').mpr hπ'_out.mem_Plays, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [G₂.updateProfile_same, hcomp_fwd]
          have := hπ'_out.compatible j
          rwa [G₁.updateProfile_same] at this
        · rw [G₂.updateProfile_ne _ hji, ← hcomp_bwd]
          have := hπ'_out.compatible j
          rwa [G₁.updateProfile_ne _ hji] at this
      exact (hobj i π).mp (hπ₂_eq ▸ hne i (fwdStrat σ') (fun n => e (π' n)) hπ₂'_out
        ((hobj i π').mpr hπ'_obj) ((mapEn_iff π').mpr hπ'_en))

private def dedupList {α : Type*} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

private theorem mem_dedupList {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    x ∈ dedupList l ↔ x ∈ l := by
  have haux : ∀ (l acc : List α),
      x ∈ l.foldl (fun acc y => if y ∈ acc then acc else acc ++ [y]) acc ↔ x ∈ acc ∨ x ∈ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y l ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      split_ifs with hy
      · constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem y h)
        · rintro (h | h)
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl | hl
            · exact Or.inl hy
            · exact Or.inr hl
      · simp only [List.mem_append, List.mem_cons]
        tauto
  simpa [dedupList] using haux l []

private theorem nodup_dedupList {α : Type*} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  have haux : ∀ (l acc : List α), acc.Nodup →
      (l.foldl (fun acc y => if y ∈ acc then acc else acc ++ [y]) acc).Nodup := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons y l ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      split_ifs with hy
      · exact ih acc hacc
      · exact ih (acc ++ [y]) (List.nodup_append.mpr ⟨hacc, List.nodup_singleton y,
          fun a ha b hb => by rw [List.mem_singleton.mp hb]; intro heq; subst heq; exact hy ha⟩)
  exact haux l [] List.nodup_nil

private def transGadgetEdges (N idx : ℕ) (t : TwoCounterTrans) : List ((ℕ × ℕ) × (ℤ × ℤ)) :=
  let gt := N + 4 + 2 * idx
  let lt := N + 4 + 2 * idx + 1
  let win2 := N + 2
  let win2' := N + 3
  let base : List ((ℕ × ℕ) × (ℤ × ℤ)) :=
    [ ((t.src, gt), (0, 0)),
      ((gt, lt), (-(t.g0.lo : ℤ), -(t.g1.lo : ℤ))),
      ((lt, t.dst), ((t.g0.lo : ℤ) + t.w0, (t.g1.lo : ℤ) + t.w1)) ]
  let e0 : List ((ℕ × ℕ) × (ℤ × ℤ)) :=
    match t.g0.up with
    | some u => [((gt, win2), (-((u : ℤ) + 1), 0))]
    | none => []
  let e1 : List ((ℕ × ℕ) × (ℤ × ℤ)) :=
    match t.g1.up with
    | some u => [((gt, win2'), (0, -((u : ℤ) + 1)))]
    | none => []
  base ++ e0 ++ e1

private def twoCounterTo2P2R (inst : TwoCounterInstance) : Careful2P2RReachInstance :=
  let N := inst.numLocs + 1
  let ts := dedupList inst.trans
  let M := ts.length
  let numStates := N + 3 + 2 * M
  let owners := List.replicate N false ++ [true, false, true, true] ++ List.replicate (2 * M) true
  let coreEdges : List ((ℕ × ℕ) × (ℤ × ℤ)) :=
    [ ((inst.target, N), (0, 0)),
      ((N, N + 1), (0, 0)),
      ((N, N + 2), (-1, 0)),
      ((N, N + 3), (0, -1)),
      ((N + 1, N + 1), (0, 0)),
      ((N + 2, N + 2), (0, 0)),
      ((N + 3, N + 3), (0, 0)) ]
  let trEdges := (ts.foldl (fun (acc : ℕ × List ((ℕ × ℕ) × (ℤ × ℤ))) t =>
    (acc.1 + 1, acc.2 ++ transGadgetEdges N acc.1 t)) (0, [])).2
  ⟨numStates, inst.init, owners, coreEdges ++ trEdges, [N + 1], [N + 2, N + 3]⟩

private theorem primrec_int_ofNat' : Primrec (fun n : ℕ => (n : ℤ)) := by
  refine Primrec.encode_iff.mp ?_
  refine (Primrec.nat_mul.comp (Primrec.const 2) .id).of_eq fun _ => rfl

private theorem primrec_int_neg : Primrec (fun z : ℤ => -z) := by
  refine Primrec.encode_iff.mp ?_
  have hnat : Primrec fun n : ℕ =>
      if n = 0 then 0 else if n % 2 = 0 then n - 1 else n + 1 := by
    have hdiv : Primrec (fun n : ℕ => n % 2) :=
      Primrec.nat_mod.comp .id (Primrec.const 2)
    exact Primrec.ite (Primrec.eq.comp .id (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp hdiv (Primrec.const 0))
        (Primrec.pred.comp .id) (Primrec.succ.comp .id))
  refine (hnat.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m =>
      have hne : 2 * (m + 1) ≠ 0 := by omega
      have hmod : (2 * (m + 1)) % 2 = 0 := by omega
      change (if 2 * (m + 1) = 0 then 0 else if 2 * (m + 1) % 2 = 0 then 2 * (m + 1) - 1
        else 2 * (m + 1) + 1) = 2 * m + 1
      simp [hne, hmod]; omega
  | negSucc m =>
    have hne : 2 * m + 1 ≠ 0 := by omega
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    change (if 2 * m + 1 = 0 then 0 else if (2 * m + 1) % 2 = 0 then 2 * m + 1 - 1
      else 2 * m + 1 + 1) = 2 * (m + 1)
    simp only [hne, hmod, ↓reduceIte]; omega

private theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hpair : Primrec (fun p : ℕ × ℕ => Encodable.encode
      (Equiv.intEquivNat.symm p.1 + Equiv.intEquivNat.symm p.2)) := by
    let f : ℕ × ℕ → ℕ := fun p =>
      let a := p.1 / 2
      let b := p.2 / 2
      if p.1 % 2 = 0 then
        if p.2 % 2 = 0 then 2 * (a + b)
        else if b + 1 ≤ a then 2 * (a - (b + 1))
        else 2 * (b - a) + 1
      else
        if p.2 % 2 = 0 then
          if a + 1 ≤ b then 2 * (b - (a + 1))
          else 2 * (a - b) + 1
        else 2 * (a + b + 1) + 1
    have hf : Primrec f := by
      have ha : Primrec (fun p : ℕ × ℕ => p.1 / 2) :=
        Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
      have hb : Primrec (fun p : ℕ × ℕ => p.2 / 2) :=
        Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
      have hp1 : PrimrecPred (fun p : ℕ × ℕ => p.1 % 2 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)
      have hp2 : PrimrecPred (fun p : ℕ × ℕ => p.2 % 2 = 0) :=
        Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
      have hba : PrimrecPred (fun p : ℕ × ℕ => p.2 / 2 + 1 ≤ p.1 / 2) :=
        Primrec.nat_le.comp (Primrec.succ.comp hb) ha
      have hab : PrimrecPred (fun p : ℕ × ℕ => p.1 / 2 + 1 ≤ p.2 / 2) :=
        Primrec.nat_le.comp (Primrec.succ.comp ha) hb
      refine Primrec.ite hp1
        (Primrec.ite hp2
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp ha hb))
          (Primrec.ite hba
            (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.nat_sub.comp ha (Primrec.succ.comp hb)))
            (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.nat_sub.comp hb ha)))))
        (Primrec.ite hp2
          (Primrec.ite hab
            (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.nat_sub.comp hb (Primrec.succ.comp ha)))
            (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
              (Primrec.nat_sub.comp ha hb))))
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.succ.comp (Primrec.nat_add.comp ha hb)))))
    refine hf.of_eq fun ⟨m, n⟩ => ?_
    have hm := Equiv.intEquivNat.apply_symm_apply m
    have hn := Equiv.intEquivNat.apply_symm_apply n
    cases hz₁ : Equiv.intEquivNat.symm m with
    | ofNat a =>
      have hm' : m = 2 * a := by rw [← hm, hz₁]; rfl
      cases hz₂ : Equiv.intEquivNat.symm n with
      | ofNat b =>
        have hn' : n = 2 * b := by rw [← hn, hz₂]; rfl
        subst hm'; subst hn'
        have hdiv1 : (2 * a) / 2 = a := by omega
        have hdiv2 : (2 * b) / 2 = b := by omega
        simp only [f, Nat.mul_mod_right, ↓reduceIte, hdiv1, hdiv2]
        rfl
      | negSucc b =>
        have hn' : n = 2 * b + 1 := by rw [← hn, hz₂]; rfl
        subst hm'; subst hn'
        have hmod2 : (2 * b + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (2 * a) / 2 = a := by omega
        have hdiv2 : (2 * b + 1) / 2 = b := by omega
        simp only [f, Nat.mul_mod_right, ↓reduceIte, hmod2, hdiv1, hdiv2]
        by_cases hle : b + 1 ≤ a
        · simp only [hle, ↓reduceIte]
          have hsum : (Int.ofNat a + Int.negSucc b) = Int.ofNat (a - (b + 1)) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hsum]; rfl
        · simp only [hle, ↓reduceIte]
          have hsum : (Int.ofNat a + Int.negSucc b) = Int.negSucc (b - a) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hsum]; rfl
    | negSucc a =>
      have hm' : m = 2 * a + 1 := by rw [← hm, hz₁]; rfl
      cases hz₂ : Equiv.intEquivNat.symm n with
      | ofNat b =>
        have hn' : n = 2 * b := by rw [← hn, hz₂]; rfl
        subst hm'; subst hn'
        have hmod1 : (2 * a + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (2 * a + 1) / 2 = a := by omega
        have hdiv2 : (2 * b) / 2 = b := by omega
        simp only [f, hmod1, ↓reduceIte, Nat.mul_mod_right, hdiv1, hdiv2]
        by_cases hle : a + 1 ≤ b
        · simp only [hle, ↓reduceIte]
          have hsum : (Int.negSucc a + Int.ofNat b) = Int.ofNat (b - (a + 1)) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hsum]; rfl
        · simp only [hle, ↓reduceIte]
          have hsum : (Int.negSucc a + Int.ofNat b) = Int.negSucc (a - b) := by
            simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
          rw [hsum]; rfl
      | negSucc b =>
        have hn' : n = 2 * b + 1 := by rw [← hn, hz₂]; rfl
        subst hm'; subst hn'
        have hmod1 : (2 * a + 1) % 2 ≠ 0 := by omega
        have hmod2 : (2 * b + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (2 * a + 1) / 2 = a := by omega
        have hdiv2 : (2 * b + 1) / 2 = b := by omega
        simp only [f, hmod1, hmod2, ↓reduceIte, hdiv1, hdiv2]
        have hsum : (Int.negSucc a + Int.negSucc b) = Int.negSucc (a + b + 1) := by
          simp only [Int.negSucc_eq]; omega
        rw [hsum]; rfl
  refine Primrec.encode_iff.mp ?_
  refine (hpair.comp (Primrec.pair (Primrec.encode.comp Primrec.fst)
    (Primrec.encode.comp Primrec.snd))).of_eq fun p => ?_
  simp [Encodable.encode]

private theorem primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec₂ (@List.replicate α) := by
  have h := Primrec.nat_iterate Primrec.fst (Primrec.const ([] : List α))
    (Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  refine h.of_eq fun ⟨n, a⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', List.replicate_succ, ih]

private theorem primrec_list_mem {α : Type*} [Primcodable α] :
    PrimrecRel (fun (x : α) (l : List α) => x ∈ l) := by
  classical
  have hb : Primrec (fun p : α × List α =>
      p.2.foldl (fun b y => if b = true then true else if p.1 = y then true else false) false) :=
    Primrec.list_foldl Primrec.snd (Primrec.const false)
      (Primrec.to₂ (Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const true)
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
          (Primrec.const true) (Primrec.const false))))
  have hpred : PrimrecPred (fun p : α × List α =>
      p.2.foldl (fun b y => if b = true then true else if p.1 = y then true else false)
        false = true) :=
    Primrec.eq.comp hb (Primrec.const true)
  refine hpred.of_eq fun p => ?_
  have haux : ∀ (l : List α) (b : Bool),
      l.foldl (fun acc y => if acc = true then true else if p.1 = y then true else false) b =
        (b || decide (p.1 ∈ l)) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons y l ih =>
      intro b
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases b <;> by_cases hxy : p.1 = y <;> by_cases hmem : p.1 ∈ l <;> simp [hxy, hmem]
  simpa using congrArg (· = true) (haux p.2 false)

private theorem primrec_gadgetBase :
    Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans =>
      ([((p.2.src, p.1.1 + 4 + 2 * p.1.2), ((0 : ℤ), (0 : ℤ))),
        ((p.1.1 + 4 + 2 * p.1.2, p.1.1 + 4 + 2 * p.1.2 + 1),
          (-(p.2.g0.lo : ℤ), -(p.2.g1.lo : ℤ))),
        ((p.1.1 + 4 + 2 * p.1.2 + 1, p.2.dst),
          ((p.2.g0.lo : ℤ) + p.2.w0, (p.2.g1.lo : ℤ) + p.2.w1))] :
        List ((ℕ × ℕ) × (ℤ × ℤ)))) := by
  have h_trE : Primrec twoCounterTransEquiv := Primrec.of_equiv
  have h_gE : Primrec counterGuardEquiv := Primrec.of_equiv
  have h_tr_src : Primrec (fun t : TwoCounterTrans => t.src) :=
    ((Primrec.fst.comp Primrec.fst).comp h_trE).of_eq fun t => by rw [twoCounterTransEquiv_apply]
  have h_tr_w0 : Primrec (fun t : TwoCounterTrans => t.w0) :=
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).comp h_trE).of_eq fun t => by
      rw [twoCounterTransEquiv_apply]
  have h_tr_w1 : Primrec (fun t : TwoCounterTrans => t.w1) :=
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).comp h_trE).of_eq fun t => by
      rw [twoCounterTransEquiv_apply]
  have h_tr_g0 : Primrec (fun t : TwoCounterTrans => t.g0) :=
    ((Primrec.fst.comp Primrec.snd).comp h_trE).of_eq fun t => by rw [twoCounterTransEquiv_apply]
  have h_tr_g1 : Primrec (fun t : TwoCounterTrans => t.g1) :=
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp h_trE).of_eq fun t => by
      rw [twoCounterTransEquiv_apply]
  have h_tr_dst : Primrec (fun t : TwoCounterTrans => t.dst) :=
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp h_trE).of_eq fun t => by
      rw [twoCounterTransEquiv_apply]
  have h_glo : Primrec (fun g : CounterGuard => g.lo) :=
    (Primrec.fst.comp h_gE).of_eq fun g => by rw [counterGuardEquiv_apply]
  have hpN : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1) := Primrec.fst.comp Primrec.fst
  have hpIdx : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hpT : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.2) := Primrec.snd
  have hgt : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1 + 4 + 2 * p.1.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hpN (Primrec.const 4))
      (Primrec.nat_mul.comp (Primrec.const 2) hpIdx)
  have hlt : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1 + 4 + 2 * p.1.2 + 1) :=
    Primrec.succ.comp hgt
  have hg0lo : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => (p.2.g0.lo : ℤ)) :=
    primrec_int_ofNat'.comp (h_glo.comp (h_tr_g0.comp hpT))
  have hg1lo : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => (p.2.g1.lo : ℤ)) :=
    primrec_int_ofNat'.comp (h_glo.comp (h_tr_g1.comp hpT))
  exact Primrec.list_cons.comp
    (Primrec.pair (Primrec.pair (h_tr_src.comp hpT) hgt) (Primrec.const ((0 : ℤ), (0 : ℤ))))
    (Primrec.list_cons.comp
      (Primrec.pair (Primrec.pair hgt hlt)
        (Primrec.pair (primrec_int_neg.comp hg0lo) (primrec_int_neg.comp hg1lo)))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hlt (h_tr_dst.comp hpT))
          (Primrec.pair (primrec_int_add.comp hg0lo (h_tr_w0.comp hpT))
            (primrec_int_add.comp hg1lo (h_tr_w1.comp hpT))))
        (Primrec.const [])))

private theorem primrec_optEdge0 :
    Primrec (fun p : (ℕ × ℕ) × Option ℕ =>
      match p.2 with
      | some u => [((p.1.1, p.1.2), (-((u : ℤ) + 1), (0 : ℤ)))]
      | none => ([] : List ((ℕ × ℕ) × (ℤ × ℤ)))) := by
  have hneg : Primrec (fun u : ℕ => -((u : ℤ) + 1)) :=
    primrec_int_neg.comp (primrec_int_add.comp primrec_int_ofNat' (Primrec.const (1 : ℤ)))
  have hsome : Primrec (fun q : ((ℕ × ℕ) × Option ℕ) × ℕ =>
      ([((q.1.1.1, q.1.1.2), (-((q.2 : ℤ) + 1), (0 : ℤ)))] : List ((ℕ × ℕ) × (ℤ × ℤ)))) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (hneg.comp Primrec.snd) (Primrec.const (0 : ℤ))))
      (Primrec.const [])
  exact (Primrec.option_casesOn Primrec.snd (Primrec.const []) (Primrec.to₂ hsome)).of_eq
    fun p => by cases p.2 <;> rfl

private theorem primrec_optEdge1 :
    Primrec (fun p : (ℕ × ℕ) × Option ℕ =>
      match p.2 with
      | some u => [((p.1.1, p.1.2), ((0 : ℤ), -((u : ℤ) + 1)))]
      | none => ([] : List ((ℕ × ℕ) × (ℤ × ℤ)))) := by
  have hneg : Primrec (fun u : ℕ => -((u : ℤ) + 1)) :=
    primrec_int_neg.comp (primrec_int_add.comp primrec_int_ofNat' (Primrec.const (1 : ℤ)))
  have hsome : Primrec (fun q : ((ℕ × ℕ) × Option ℕ) × ℕ =>
      ([((q.1.1.1, q.1.1.2), ((0 : ℤ), -((q.2 : ℤ) + 1)))] : List ((ℕ × ℕ) × (ℤ × ℤ)))) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.const (0 : ℤ)) (hneg.comp Primrec.snd)))
      (Primrec.const [])
  exact (Primrec.option_casesOn Primrec.snd (Primrec.const []) (Primrec.to₂ hsome)).of_eq
    fun p => by cases p.2 <;> rfl

private theorem primrec_gadgetE0 :
    Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans =>
      match p.2.g0.up with
      | some u => [((p.1.1 + 4 + 2 * p.1.2, p.1.1 + 2), (-((u : ℤ) + 1), (0 : ℤ)))]
      | none => ([] : List ((ℕ × ℕ) × (ℤ × ℤ)))) := by
  have h_trE : Primrec twoCounterTransEquiv := Primrec.of_equiv
  have h_gE : Primrec counterGuardEquiv := Primrec.of_equiv
  have h_tr_g0 : Primrec (fun t : TwoCounterTrans => t.g0) :=
    ((Primrec.fst.comp Primrec.snd).comp h_trE).of_eq fun t => by rw [twoCounterTransEquiv_apply]
  have h_gup : Primrec (fun g : CounterGuard => g.up) :=
    (Primrec.snd.comp h_gE).of_eq fun g => by rw [counterGuardEquiv_apply]
  have hpN : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1) := Primrec.fst.comp Primrec.fst
  have hpIdx : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hgt : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1 + 4 + 2 * p.1.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hpN (Primrec.const 4))
      (Primrec.nat_mul.comp (Primrec.const 2) hpIdx)
  have hw2 : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1 + 2) :=
    Primrec.nat_add.comp hpN (Primrec.const 2)
  exact primrec_optEdge0.comp (Primrec.pair (Primrec.pair hgt hw2)
    (h_gup.comp (h_tr_g0.comp Primrec.snd)))

private theorem primrec_gadgetE1 :
    Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans =>
      match p.2.g1.up with
      | some u => [((p.1.1 + 4 + 2 * p.1.2, p.1.1 + 3), ((0 : ℤ), -((u : ℤ) + 1)))]
      | none => ([] : List ((ℕ × ℕ) × (ℤ × ℤ)))) := by
  have h_trE : Primrec twoCounterTransEquiv := Primrec.of_equiv
  have h_gE : Primrec counterGuardEquiv := Primrec.of_equiv
  have h_tr_g1 : Primrec (fun t : TwoCounterTrans => t.g1) :=
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp h_trE).of_eq fun t => by
      rw [twoCounterTransEquiv_apply]
  have h_gup : Primrec (fun g : CounterGuard => g.up) :=
    (Primrec.snd.comp h_gE).of_eq fun g => by rw [counterGuardEquiv_apply]
  have hpN : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1) := Primrec.fst.comp Primrec.fst
  have hpIdx : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hgt : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1 + 4 + 2 * p.1.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hpN (Primrec.const 4))
      (Primrec.nat_mul.comp (Primrec.const 2) hpIdx)
  have hw2' : Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => p.1.1 + 3) :=
    Primrec.nat_add.comp hpN (Primrec.const 3)
  exact primrec_optEdge1.comp (Primrec.pair (Primrec.pair hgt hw2')
    (h_gup.comp (h_tr_g1.comp Primrec.snd)))

private theorem primrec_transGadgetEdges :
    Primrec (fun p : (ℕ × ℕ) × TwoCounterTrans => transGadgetEdges p.1.1 p.1.2 p.2) :=
  Primrec.list_append.comp (Primrec.list_append.comp primrec_gadgetBase primrec_gadgetE0)
    primrec_gadgetE1

private theorem primrec_twoCounterTo2P2R : Primrec twoCounterTo2P2R := by
  have h_dedup : Primrec (dedupList (α := TwoCounterTrans)) :=
    Primrec.list_foldl .id (Primrec.const [])
      (Primrec.to₂ <| Primrec.ite
        (primrec_list_mem.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)
        (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))
  have h_iE : Primrec twoCounterInstanceEquiv := Primrec.of_equiv
  have h_inst_num : Primrec (fun i : TwoCounterInstance => i.numLocs) :=
    ((Primrec.fst.comp Primrec.fst).comp h_iE).of_eq fun i => by
      rw [twoCounterInstanceEquiv_apply]
  have h_inst_init : Primrec (fun i : TwoCounterInstance => i.init) :=
    ((Primrec.snd.comp Primrec.fst).comp h_iE).of_eq fun i => by
      rw [twoCounterInstanceEquiv_apply]
  have h_inst_tgt : Primrec (fun i : TwoCounterInstance => i.target) :=
    ((Primrec.fst.comp Primrec.snd).comp h_iE).of_eq fun i => by
      rw [twoCounterInstanceEquiv_apply]
  have h_inst_tr : Primrec (fun i : TwoCounterInstance => i.trans) :=
    ((Primrec.snd.comp Primrec.snd).comp h_iE).of_eq fun i => by
      rw [twoCounterInstanceEquiv_apply]
  have h_gadget := primrec_transGadgetEdges
  have hN : Primrec (fun inst : TwoCounterInstance => inst.numLocs + 1) :=
    Primrec.succ.comp h_inst_num
  have hts : Primrec (fun inst : TwoCounterInstance => dedupList inst.trans) :=
    h_dedup.comp h_inst_tr
  have hM : Primrec (fun inst : TwoCounterInstance => (dedupList inst.trans).length) :=
    Primrec.list_length.comp hts
  have hnumS : Primrec (fun inst : TwoCounterInstance =>
      inst.numLocs + 1 + 3 + 2 * (dedupList inst.trans).length) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hN (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) hM)
  have howners : Primrec (fun inst : TwoCounterInstance =>
      List.replicate (inst.numLocs + 1) false ++ [true, false, true, true] ++
      List.replicate (2 * (dedupList inst.trans).length) true) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (primrec_list_replicate.comp hN (Primrec.const false))
        (Primrec.const [true, false, true, true]))
      (primrec_list_replicate.comp (Primrec.nat_mul.comp (Primrec.const 2) hM) (Primrec.const true))
  have hcore : Primrec (fun inst : TwoCounterInstance =>
      ([ ((inst.target, inst.numLocs + 1), ((0 : ℤ), (0 : ℤ))),
         ((inst.numLocs + 1, inst.numLocs + 1 + 1), (0, 0)),
         ((inst.numLocs + 1, inst.numLocs + 1 + 2), (-1, 0)),
         ((inst.numLocs + 1, inst.numLocs + 1 + 3), (0, -1)),
         ((inst.numLocs + 1 + 1, inst.numLocs + 1 + 1), (0, 0)),
         ((inst.numLocs + 1 + 2, inst.numLocs + 1 + 2), (0, 0)),
         ((inst.numLocs + 1 + 3, inst.numLocs + 1 + 3), (0, 0)) ] :
        List ((ℕ × ℕ) × (ℤ × ℤ)))) := by
    have hN1 : Primrec (fun i : TwoCounterInstance => i.numLocs + 1 + 1) := Primrec.succ.comp hN
    have hN2 : Primrec (fun i : TwoCounterInstance => i.numLocs + 1 + 2) :=
      Primrec.nat_add.comp hN (Primrec.const 2)
    have hN3 : Primrec (fun i : TwoCounterInstance => i.numLocs + 1 + 3) :=
      Primrec.nat_add.comp hN (Primrec.const 3)
    exact Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair h_inst_tgt hN) (Primrec.const ((0 : ℤ), (0 : ℤ)))) <|
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hN hN1) (Primrec.const ((0 : ℤ), (0 : ℤ)))) <|
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hN hN2) (Primrec.const ((-1 : ℤ), (0 : ℤ)))) <|
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hN hN3) (Primrec.const ((0 : ℤ), (-1 : ℤ)))) <|
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hN1 hN1) (Primrec.const ((0 : ℤ), (0 : ℤ)))) <|
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hN2 hN2) (Primrec.const ((0 : ℤ), (0 : ℤ)))) <|
      Primrec.list_cons.comp
        (Primrec.pair (Primrec.pair hN3 hN3) (Primrec.const ((0 : ℤ), (0 : ℤ)))) <|
      Primrec.const []
  have htrEdges : Primrec (fun inst : TwoCounterInstance =>
      ((dedupList inst.trans).foldl (fun (acc : ℕ × List ((ℕ × ℕ) × (ℤ × ℤ))) t =>
        (acc.1 + 1, acc.2 ++ transGadgetEdges (inst.numLocs + 1) acc.1 t)) (0, [])).2) :=
    Primrec.snd.comp (Primrec.list_foldl hts (Primrec.const (0, []))
      (Primrec.to₂ (Primrec.pair
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (h_gadget.comp (Primrec.pair
            (Primrec.pair (hN.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.snd.comp Primrec.snd)))))))
  have ht1 : Primrec (fun inst : TwoCounterInstance => [inst.numLocs + 1 + 1]) :=
    Primrec.list_cons.comp (Primrec.succ.comp hN) (Primrec.const [])
  have ht2 : Primrec (fun inst : TwoCounterInstance =>
      [inst.numLocs + 1 + 2, inst.numLocs + 1 + 3]) :=
    Primrec.list_cons.comp (Primrec.nat_add.comp hN (Primrec.const 2))
      (Primrec.list_cons.comp (Primrec.nat_add.comp hN (Primrec.const 3)) (Primrec.const []))
  refine (Primrec.of_equiv_iff careful2P2RReachEquiv).mp ?_
  exact Primrec.pair
    (Primrec.pair hnumS (Primrec.pair h_inst_init howners))
    (Primrec.pair (Primrec.list_append.comp hcore htrEdges) (Primrec.pair ht1 ht2))

private theorem trEdges_foldl_eq (N : ℕ) (ts : List TwoCounterTrans) :
    ∀ k acc,
      (ts.foldl (fun (p : ℕ × List ((ℕ × ℕ) × (ℤ × ℤ))) t =>
        (p.1 + 1, p.2 ++ transGadgetEdges N p.1 t)) (k, acc)).2 =
      acc ++ (List.range ts.length).flatMap (fun i =>
        match ts[i]? with
        | some t => transGadgetEdges N (k + i) t
        | none => []) := by
  induction ts with
  | nil => intro k acc; simp
  | cons t ts ih =>
    intro k acc
    simp only [List.foldl_cons, ih (k + 1) (acc ++ transGadgetEdges N k t),
      List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      Nat.add_zero, List.getElem?_cons_zero, List.append_assoc]
    congr 2
    apply List.flatMap_congr
    intro i _
    simp [Nat.add_assoc, Nat.add_comm 1 i]

/-- Characterization of edge-list membership in `twoCounterTo2P2R inst`. -/
private theorem mem_twoCounterTo2P2R_edges_iff (inst : TwoCounterInstance) (a b : ℕ) (w : ℤ × ℤ) :
    ((a, b), w) ∈ (twoCounterTo2P2R inst).edges ↔
      (a = inst.target ∧ b = inst.numLocs + 1 ∧ w = (0, 0)) ∨
      (a = inst.numLocs + 1 ∧ b = inst.numLocs + 2 ∧ w = (0, 0)) ∨
      (a = inst.numLocs + 1 ∧ b = inst.numLocs + 3 ∧ w = (-1, 0)) ∨
      (a = inst.numLocs + 1 ∧ b = inst.numLocs + 4 ∧ w = (0, -1)) ∨
      (a = inst.numLocs + 2 ∧ b = inst.numLocs + 2 ∧ w = (0, 0)) ∨
      (a = inst.numLocs + 3 ∧ b = inst.numLocs + 3 ∧ w = (0, 0)) ∨
      (a = inst.numLocs + 4 ∧ b = inst.numLocs + 4 ∧ w = (0, 0)) ∨
      ∃ (i : Fin (dedupList inst.trans).length),
        let t := (dedupList inst.trans)[i.val]
        let N := inst.numLocs + 1
        (a = t.src ∧ b = N + 4 + 2 * i.val ∧ w = (0, 0)) ∨
        (a = N + 4 + 2 * i.val ∧ b = N + 4 + 2 * i.val + 1 ∧
          w = (-(t.g0.lo : ℤ), -(t.g1.lo : ℤ))) ∨
        (a = N + 4 + 2 * i.val + 1 ∧ b = t.dst ∧
          w = ((t.g0.lo : ℤ) + t.w0, (t.g1.lo : ℤ) + t.w1)) ∨
        (a = N + 4 + 2 * i.val ∧ b = N + 2 ∧
          ∃ u, t.g0.up = some u ∧ w = (-((u : ℤ) + 1), 0)) ∨
        (a = N + 4 + 2 * i.val ∧ b = N + 3 ∧
          ∃ u, t.g1.up = some u ∧ w = (0, -((u : ℤ) + 1))) := by
  let N := inst.numLocs + 1
  let ts := dedupList inst.trans
  have hmem_gad : ∀ (i : ℕ) (t : TwoCounterTrans),
      ((a, b), w) ∈ transGadgetEdges N i t ↔
        (a = t.src ∧ b = N + 4 + 2 * i ∧ w = (0, 0)) ∨
        (a = N + 4 + 2 * i ∧ b = N + 4 + 2 * i + 1 ∧ w = (-(t.g0.lo : ℤ), -(t.g1.lo : ℤ))) ∨
        (a = N + 4 + 2 * i + 1 ∧ b = t.dst ∧
          w = ((t.g0.lo : ℤ) + t.w0, (t.g1.lo : ℤ) + t.w1)) ∨
        (a = N + 4 + 2 * i ∧ b = N + 2 ∧ ∃ u, t.g0.up = some u ∧ w = (-((u : ℤ) + 1), 0)) ∨
        (a = N + 4 + 2 * i ∧ b = N + 3 ∧ ∃ u, t.g1.up = some u ∧ w = (0, -((u : ℤ) + 1))) := by
    intro i t
    dsimp only [transGadgetEdges]
    cases hg0 : t.g0.up <;> cases hg1 : t.g1.up <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
        Prod.mk.injEq, Option.some.injEq, reduceCtorEq, false_and, exists_false, and_false,
        exists_eq_left', or_assoc, and_assoc]
  dsimp only [twoCounterTo2P2R]
  rw [trEdges_foldl_eq (inst.numLocs + 1) ts 0 [], List.nil_append, List.mem_append,
    List.mem_flatMap]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.mem_range,
    Nat.zero_add]
  have hfin : (∃ i, i < ts.length ∧ ((a, b), w) ∈ match ts[i]? with
      | some t => transGadgetEdges N i t | none => []) ↔
      ∃ i : Fin ts.length, ((a, b), w) ∈ transGadgetEdges N i.val ts[i.val] := by
    constructor
    · rintro ⟨i, hi, hm⟩
      rw [List.getElem?_eq_getElem hi] at hm
      exact ⟨⟨i, hi⟩, hm⟩
    · rintro ⟨⟨i, hi⟩, hm⟩
      refine ⟨i, hi, ?_⟩
      rwa [List.getElem?_eq_getElem hi]
  rw [hfin]
  simp only [hmem_gad, N, ts, or_assoc, and_assoc, Nat.add_assoc]

/-- For every well-formed 2-counter instance whose non-target locations have outgoing transitions,
`twoCounterTo2P2R inst` is isomorphic to `G_{inst.toAutomaton, inst.targetLoc}` and serial. -/
private theorem twoCounterTo2P2R_correct (inst : TwoCounterInstance)
    (hwf : inst.WellFormed)
    (hser : ∀ l : Fin (inst.numLocs + 1), l ≠ inst.targetLoc →
      ∃ tr ∈ inst.toAutomaton.trans, tr.src = l) :
    Careful2P2RReachable (twoCounterTo2P2R inst) ↔ TwoCounterReachable inst := by
  classical
  have hwf' := (TwoCounterInstance.wellFormed_iff inst).mp hwf
  let N := inst.numLocs + 1
  let ts := dedupList inst.trans
  let M := ts.length
  let Γ := inst.toAutomaton
  let tgt := inst.targetLoc
  let G₂ := (twoCounterTo2P2R inst).toArena
  have hnodup : ts.Nodup := nodup_dedupList inst.trans
  have hts_wf : ∀ t ∈ ts, t.src < N ∧ t.dst < N := by
    intro t ht
    have h := hwf'.2.2 t ((mem_dedupList inst.trans t).mp ht)
    omega
  -- Bijection between Γ.trans and Fin M
  let htoTrans : Fin M → Γ.trans := fun i =>
    let t := ts[i.val]
    let ht := hts_wf t (List.getElem_mem i.isLt)
    ⟨⟨⟨t.src, ht.1⟩, ![t.w0, t.w1], ![t.g0, t.g1], ⟨t.dst, ht.2⟩⟩,
      (TwoCounterInstance.mem_toAutomaton_trans_iff inst _).mpr
        ⟨t, (mem_dedupList inst.trans t).mp (List.getElem_mem i.isLt),
          rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have htoTrans_inj : Function.Injective htoTrans := by
    intro i j hij
    have hval : (htoTrans i).1 = (htoTrans j).1 := congrArg Subtype.val hij
    have hsrc : ts[i.val].src = ts[j.val].src := congrArg (fun x => x.src.val) hval
    have hdst : ts[i.val].dst = ts[j.val].dst := congrArg (fun x => x.dst.val) hval
    have hw0 : ts[i.val].w0 = ts[j.val].w0 := congrArg (fun x => x.weight 0) hval
    have hw1 : ts[i.val].w1 = ts[j.val].w1 := congrArg (fun x => x.weight 1) hval
    have hg0 : ts[i.val].g0 = ts[j.val].g0 := congrArg (fun x => x.guard 0) hval
    have hg1 : ts[i.val].g1 = ts[j.val].g1 := congrArg (fun x => x.guard 1) hval
    have hteq : ts[i.val] = ts[j.val] := by
      cases hti : ts[i.val]; cases htj : ts[j.val]; simp_all
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hteq)
  have htoTrans_surj : Function.Surjective htoTrans := by
    rintro ⟨tr, htr⟩
    rcases (TwoCounterInstance.mem_toAutomaton_trans_iff inst tr).mp htr with
      ⟨t, ht, hsrc, hdst, hw0, hw1, hg0, hg1⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((mem_dedupList inst.trans t).mpr ht)
    refine ⟨⟨idx, hidx⟩, Subtype.ext ?_⟩
    apply CounterTransition.ext
    · exact Fin.ext (by dsimp only [htoTrans]; rw [hget, hsrc])
    · funext r; fin_cases r
      · change ts[idx].w0 = tr.weight 0; rw [hget, hw0]
      · change ts[idx].w1 = tr.weight 1; rw [hget, hw1]
    · funext r; fin_cases r
      · change ts[idx].g0 = tr.guard 0; rw [hget, hg0]
      · change ts[idx].g1 = tr.guard 1; rw [hget, hg1]
    · exact Fin.ext (by dsimp only [htoTrans]; rw [hget, hdst])
  let eTr : Γ.trans ≃ Fin M := (Equiv.ofBijective htoTrans ⟨htoTrans_inj, htoTrans_surj⟩).symm
  have heTr_spec : ∀ (tr : Γ.trans),
      let t := ts[(eTr tr).val]
      tr.1.src.val = t.src ∧ tr.1.dst.val = t.dst ∧
      tr.1.weight 0 = t.w0 ∧ tr.1.weight 1 = t.w1 ∧
      tr.1.guard 0 = t.g0 ∧ tr.1.guard 1 = t.g1 := by
    intro tr
    have h : htoTrans (eTr tr) = tr :=
      (Equiv.ofBijective htoTrans ⟨htoTrans_inj, htoTrans_surj⟩).apply_symm_apply tr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (conv_lhs => rw [← h]) <;> rfl
  have hnum_eq : (twoCounterTo2P2R inst).numStates + 1 = N + 4 + 2 * M := by
    dsimp only [twoCounterTo2P2R, N, M, ts]; omega
  let toFin : RedState Γ → Fin ((twoCounterTo2P2R inst).numStates + 1)
    | .loc l => ⟨l.val, by omega⟩
    | .targetTest => ⟨N, by omega⟩
    | .win1 => ⟨N + 1, by omega⟩
    | .win2 => ⟨N + 2, by omega⟩
    | .win2' => ⟨N + 3, by omega⟩
    | .transGt tr => ⟨N + 4 + 2 * (eTr tr).val, by have := (eTr tr).isLt; omega⟩
    | .transLt tr => ⟨N + 4 + 2 * (eTr tr).val + 1, by have := (eTr tr).isLt; omega⟩
  let fromFin : Fin ((twoCounterTo2P2R inst).numStates + 1) → RedState Γ := fun s =>
    if h0 : s.val < N then .loc ⟨s.val, h0⟩
    else if _ : s.val = N then .targetTest
    else if _ : s.val = N + 1 then .win1
    else if _ : s.val = N + 2 then .win2
    else if _ : s.val = N + 3 then .win2'
    else if (s.val - (N + 4)) % 2 = 0 then
      .transGt (eTr.symm ⟨(s.val - (N + 4)) / 2, by
        have : s.val < N + 4 + 2 * M := hnum_eq ▸ s.isLt; omega⟩)
    else
      .transLt (eTr.symm ⟨(s.val - (N + 4)) / 2, by
        have : s.val < N + 4 + 2 * M := hnum_eq ▸ s.isLt; omega⟩)
  let e : RedState Γ ≃ Fin ((twoCounterTo2P2R inst).numStates + 1) :=
    { toFun := toFin
      invFun := fromFin
      left_inv := fun s => by
        cases s with
        | loc l =>
          have hl : l.val < N := l.isLt
          simp only [toFin, fromFin, hl, ↓reduceDIte]
        | targetTest => simp [toFin, fromFin]
        | win1 => simp [toFin, fromFin]
        | win2 => simp [toFin, fromFin]
        | win2' => simp [toFin, fromFin]
        | transGt tr =>
          have h1 : ¬ (N + 4 + 2 * (eTr tr).val < N) := by omega
          have h2 : N + 4 + 2 * (eTr tr).val ≠ N := by omega
          have h3 : N + 4 + 2 * (eTr tr).val ≠ N + 1 := by omega
          have h4 : N + 4 + 2 * (eTr tr).val ≠ N + 2 := by omega
          have h5 : N + 4 + 2 * (eTr tr).val ≠ N + 3 := by omega
          have hmod : (N + 4 + 2 * (eTr tr).val - (N + 4)) % 2 = 0 := by omega
          have hdiv : (N + 4 + 2 * (eTr tr).val - (N + 4)) / 2 = (eTr tr).val := by omega
          simp only [toFin, fromFin, h1, h2, h3, h4, h5, hmod, ↓reduceDIte, ↓reduceIte]
          have hfin : (⟨(N + 4 + 2 * (eTr tr).val - (N + 4)) / 2, by
              have := (eTr tr).isLt; omega⟩ : Fin M) = eTr tr := Fin.ext hdiv
          rw [hfin, Equiv.symm_apply_apply]
        | transLt tr =>
          have h1 : ¬ (N + 4 + 2 * (eTr tr).val + 1 < N) := by omega
          have h2 : N + 4 + 2 * (eTr tr).val + 1 ≠ N := by omega
          have h3 : N + 4 + 2 * (eTr tr).val + 1 ≠ N + 1 := by omega
          have h4 : N + 4 + 2 * (eTr tr).val + 1 ≠ N + 2 := by omega
          have h5 : N + 4 + 2 * (eTr tr).val + 1 ≠ N + 3 := by omega
          have hmod : (N + 4 + 2 * (eTr tr).val + 1 - (N + 4)) % 2 ≠ 0 := by omega
          have hdiv : (N + 4 + 2 * (eTr tr).val + 1 - (N + 4)) / 2 = (eTr tr).val := by omega
          simp only [toFin, fromFin, h1, h2, h3, h4, h5, hmod, ↓reduceDIte, ↓reduceIte]
          have hfin : (⟨(N + 4 + 2 * (eTr tr).val + 1 - (N + 4)) / 2, by
              have := (eTr tr).isLt; omega⟩ : Fin M) = eTr tr := Fin.ext hdiv
          rw [hfin, Equiv.symm_apply_apply]
      right_inv := fun s => by
        apply Fin.ext
        dsimp only [fromFin]
        split_ifs with h0 h1 h2 h3 h4 h5
        · rfl
        · exact h1.symm
        · exact h2.symm
        · exact h3.symm
        · exact h4.symm
        · simp only [toFin, Equiv.apply_symm_apply]; omega
        · simp only [toFin, Equiv.apply_symm_apply]; omega }
  have htgt_lt : inst.target < N := Nat.lt_succ_of_le hwf'.2.1
  have htgt_eq : tgt.val = inst.target :=
    (TwoCounterInstance.targetLoc_val inst).trans (Nat.mod_eq_of_lt htgt_lt)
  -- Helper decoders from `(e s).val` back to `s`
  have hval_lt : ∀ (s : RedState Γ) {k : ℕ} (hk : k < N), (e s).val = k → s = .loc ⟨k, hk⟩ := by
    intro s k hk h
    cases s with
    | loc l => congr 1; exact Fin.ext h
    | targetTest | win1 | win2 | win2' | transGt _ | transLt _ =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
  have hval_N : ∀ s : RedState Γ, (e s).val = N → s = .targetTest := fun s h => by
    cases s with
    | targetTest => rfl
    | loc l => have := l.isLt; simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
    | win1 | win2 | win2' | transGt _ | transLt _ =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
  have hval_N1 : ∀ s : RedState Γ, (e s).val = N + 1 → s = .win1 := fun s h => by
    cases s with
    | win1 => rfl
    | loc l => have := l.isLt; simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
    | targetTest | win2 | win2' | transGt _ | transLt _ =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
  have hval_N2 : ∀ s : RedState Γ, (e s).val = N + 2 → s = .win2 := fun s h => by
    cases s with
    | win2 => rfl
    | loc l => have := l.isLt; simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
    | targetTest | win1 | win2' | transGt _ | transLt _ =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
  have hval_N3 : ∀ s : RedState Γ, (e s).val = N + 3 → s = .win2' := fun s h => by
    cases s with
    | win2' => rfl
    | loc l => have := l.isLt; simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
    | targetTest | win1 | win2 | transGt _ | transLt _ =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
  have hval_gt : ∀ (s : RedState Γ) (i : Fin M),
      (e s).val = N + 4 + 2 * i.val → s = .transGt (eTr.symm i) := fun s i h => by
    cases s with
    | transGt tr =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h
      have hi : eTr tr = i := Fin.ext (by omega)
      rw [← hi, Equiv.symm_apply_apply]
    | loc l => have := l.isLt; simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
    | targetTest | win1 | win2 | win2' | transLt _ =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
  have hval_ltTr : ∀ (s : RedState Γ) (i : Fin M),
      (e s).val = N + 4 + 2 * i.val + 1 → s = .transLt (eTr.symm i) := fun s i h => by
    cases s with
    | transLt tr =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h
      have hi : eTr tr = i := Fin.ext (by omega)
      rw [← hi, Equiv.symm_apply_apply]
    | loc l => have := l.isLt; simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
    | targetTest | win1 | win2 | win2' | transGt _ =>
      simp only [e, Equiv.coe_fn_mk, toFin] at h; omega
  -- Compact 12-case edge & cost correspondence across e
  have hedge_pair : ∀ (s s' : RedState Γ) (c : ℤ × ℤ),
      (((e s).val, (e s').val), c) ∈ (twoCounterTo2P2R inst).edges ↔
        (reductionArena Γ tgt).edges s s' ∧
        c = (reductionCost Γ s s' 0, reductionCost Γ s s' 1) := by
    intro s s' c
    rw [mem_twoCounterTo2P2R_edges_iff, reductionArena_edges_iff, reductionCost_eq,
      reductionCost_eq]
    constructor
    · rintro (⟨ha, hb, hw⟩ | ⟨ha, hb, hw⟩ | ⟨ha, hb, hw⟩ | ⟨ha, hb, hw⟩ | ⟨ha, hb, hw⟩ |
        ⟨ha, hb, hw⟩ | ⟨ha, hb, hw⟩ |
        ⟨i, ⟨ha, hb, hw⟩ | ⟨ha, hb, hw⟩ | ⟨ha, hb, hw⟩ | ⟨ha, hb, u, hu, hw⟩ |
          ⟨ha, hb, u, hu, hw⟩⟩)
      · obtain rfl := hval_lt s htgt_lt ha
        obtain rfl := hval_N s' hb
        exact ⟨Fin.ext htgt_eq.symm, hw⟩
      · obtain rfl := hval_N s ha; obtain rfl := hval_N1 s' hb; exact ⟨trivial, hw⟩
      · obtain rfl := hval_N s ha; obtain rfl := hval_N2 s' hb; exact ⟨trivial, hw⟩
      · obtain rfl := hval_N s ha; obtain rfl := hval_N3 s' hb; exact ⟨trivial, hw⟩
      · obtain rfl := hval_N1 s ha; obtain rfl := hval_N1 s' hb; exact ⟨trivial, hw⟩
      · obtain rfl := hval_N2 s ha; obtain rfl := hval_N2 s' hb; exact ⟨trivial, hw⟩
      · obtain rfl := hval_N3 s ha; obtain rfl := hval_N3 s' hb; exact ⟨trivial, hw⟩
      · have hwf_i := hts_wf ts[i.val] (List.getElem_mem i.isLt)
        have hs := hval_lt s hwf_i.1 ha
        have hs' := hval_gt s' i hb
        rw [hs, hs']
        have hsp := heTr_spec (eTr.symm i)
        simp only [Equiv.apply_symm_apply] at hsp
        exact ⟨Fin.ext hsp.1, hw⟩
      · have hs := hval_gt s i ha
        have hs' := hval_ltTr s' i hb
        rw [hs, hs']
        have hsp := heTr_spec (eTr.symm i)
        simp only [Equiv.apply_symm_apply] at hsp
        dsimp only
        exact ⟨rfl, by rw [hw, hsp.2.2.2.2.1, hsp.2.2.2.2.2]⟩
      · have hwf_i := hts_wf ts[i.val] (List.getElem_mem i.isLt)
        have hs := hval_ltTr s i ha
        have hs' := hval_lt s' hwf_i.2 hb
        rw [hs, hs']
        have hsp := heTr_spec (eTr.symm i)
        simp only [Equiv.apply_symm_apply] at hsp
        dsimp only
        exact ⟨Fin.ext hsp.2.1,
          by rw [hw, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2]⟩
      · have hs := hval_gt s i ha
        have hs' := hval_N2 s' hb
        rw [hs, hs']
        have hsp := heTr_spec (eTr.symm i)
        simp only [Equiv.apply_symm_apply] at hsp
        have hu' : ((eTr.symm i).1.guard 0).up = some u := by rw [hsp.2.2.2.2.1, hu]
        simp [hu', hw]
      · have hs := hval_gt s i ha
        have hs' := hval_N3 s' hb
        rw [hs, hs']
        have hsp := heTr_spec (eTr.symm i)
        simp only [Equiv.apply_symm_apply] at hsp
        have hu' : ((eTr.symm i).1.guard 1).up = some u := by rw [hsp.2.2.2.2.2, hu]
        simp [hu', hw]
    · rintro ⟨he, rfl⟩
      cases s <;> cases s' <;> try exact he.elim
      · rename_i l tr
        have hsp := heTr_spec tr
        dsimp only [e, Equiv.coe_fn_mk, toFin]
        right; right; right; right; right; right; right
        exact ⟨eTr tr, Or.inl ⟨by rw [← he, hsp.1], rfl, rfl⟩⟩
      · rename_i l
        dsimp only [e, Equiv.coe_fn_mk, toFin]
        left; exact ⟨by rw [he, htgt_eq], rfl, rfl⟩
      · rename_i tr tr'
        cases he
        have hsp := heTr_spec tr
        dsimp only [e, Equiv.coe_fn_mk, toFin]
        right; right; right; right; right; right; right
        exact ⟨eTr tr, Or.inr (Or.inl ⟨rfl, rfl, by rw [hsp.2.2.2.2.1, hsp.2.2.2.2.2]⟩)⟩
      · rename_i tr
        have hsp := heTr_spec tr
        rcases Option.isSome_iff_exists.mp he with ⟨u, hu⟩
        dsimp only [e, Equiv.coe_fn_mk, toFin]
        right; right; right; right; right; right; right
        exact ⟨eTr tr, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, u,
          by rw [← hsp.2.2.2.2.1, hu], by simp [hu]⟩)))⟩
      · rename_i tr
        have hsp := heTr_spec tr
        rcases Option.isSome_iff_exists.mp he with ⟨u, hu⟩
        dsimp only [e, Equiv.coe_fn_mk, toFin]
        right; right; right; right; right; right; right
        exact ⟨eTr tr, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, u,
          by rw [← hsp.2.2.2.2.2, hu], by simp [hu]⟩)))⟩
      · rename_i tr l'
        have hsp := heTr_spec tr
        dsimp only [e, Equiv.coe_fn_mk, toFin]
        right; right; right; right; right; right; right
        exact ⟨eTr tr, Or.inr (Or.inr (Or.inl ⟨rfl, by rw [← he, hsp.2.1],
          by rw [hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2]⟩))⟩
      · right; left; exact ⟨rfl, rfl, rfl⟩
      · right; right; left; exact ⟨rfl, rfl, rfl⟩
      · right; right; right; left; exact ⟨rfl, rfl, rfl⟩
      · right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
      · right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
      · right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
  -- Deduce init, owner, edge, cost, and objective preservation
  have hinit : e (reductionArena Γ tgt).init = G₂.init := by
    rw [reductionArena_init]
    apply Fin.ext
    change Γ.init.val = inst.init % ((twoCounterTo2P2R inst).numStates + 1)
    rw [TwoCounterInstance.toAutomaton_init_val]
    have hlt1 : inst.init < inst.numLocs + 1 := Nat.lt_succ_of_le hwf'.1
    have hlt2 : inst.init < (twoCounterTo2P2R inst).numStates + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  have hown : ∀ s, G₂.owner (e s) = (reductionArena Γ tgt).owner s := by
    intro s
    rw [reductionArena_owner_eq]
    have hget : ∀ k, (List.replicate N false ++ [true, false, true, true] ++
        List.replicate (2 * M) true).getD k false =
        if k < N then false
        else if k = N then true
        else if k = N + 1 then false
        else if k < N + 4 + 2 * M then true
        else false := by
      intro k
      by_cases h1 : k < N
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp [h1]), List.getElem?_replicate]
        simp [h1]
      · by_cases h2 : k < N + 4
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega)]
          have hsub : k - N = 0 ∨ k - N = 1 ∨ k - N = 2 ∨ k - N = 3 := by omega
          rcases hsub with hs | hs | hs | hs <;> simp [hs] <;> omega
        · by_cases h3 : k < N + 4 + 2 * M
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
              List.getElem?_replicate]
            have hlt : k - (N + 4) < 2 * M := by omega
            have hne1 : k ≠ N := by omega
            have hne2 : k ≠ N + 1 := by omega
            simp [List.length_append, h1, hne1, hne2, h3, hlt]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
            have hne1 : k ≠ N := by omega
            have hne2 : k ≠ N + 1 := by omega
            simp [h1, hne1, hne2, h3]
    change (if (List.replicate N false ++ [true, false, true, true] ++
        List.replicate (2 * M) true).getD (e s).val false then 1 else 0) = _
    rw [hget]
    cases s with
    | loc l =>
      have hl : l.val < N := l.isLt
      simp only [e, Equiv.coe_fn_mk, toFin, hl, ↓reduceIte]; rfl
    | targetTest => simp [e, toFin]
    | win1 => simp [e, toFin]
    | win2 =>
      have h1 : ¬ (N + 2 < N) := by omega
      have h2 : N + 2 ≠ N := by omega
      have h3 : N + 2 ≠ N + 1 := by omega
      have h4 : N + 2 < N + 4 + 2 * M := by omega
      simp only [e, Equiv.coe_fn_mk, toFin, h1, h2, h3, h4, ↓reduceIte]
    | win2' =>
      have h1 : ¬ (N + 3 < N) := by omega
      have h2 : N + 3 ≠ N := by omega
      have h3 : N + 3 ≠ N + 1 := by omega
      have h4 : N + 3 < N + 4 + 2 * M := by omega
      simp only [e, Equiv.coe_fn_mk, toFin, h1, h2, h3, h4, ↓reduceIte]
    | transGt tr =>
      have hlt := (eTr tr).isLt
      have h1 : ¬ (N + 4 + 2 * (eTr tr).val < N) := by omega
      have h2 : N + 4 + 2 * (eTr tr).val ≠ N := by omega
      have h3 : N + 4 + 2 * (eTr tr).val ≠ N + 1 := by omega
      have h4 : N + 4 + 2 * (eTr tr).val < N + 4 + 2 * M := by omega
      simp only [e, Equiv.coe_fn_mk, toFin, h1, h2, h3, h4, ↓reduceIte]
    | transLt tr =>
      have hlt := (eTr tr).isLt
      have h1 : ¬ (N + 4 + 2 * (eTr tr).val + 1 < N) := by omega
      have h2 : N + 4 + 2 * (eTr tr).val + 1 ≠ N := by omega
      have h3 : N + 4 + 2 * (eTr tr).val + 1 ≠ N + 1 := by omega
      have h4 : N + 4 + 2 * (eTr tr).val + 1 < N + 4 + 2 * M := by omega
      simp only [e, Equiv.coe_fn_mk, toFin, h1, h2, h3, h4, ↓reduceIte]
  have hedge : ∀ s s', G₂.edges (e s) (e s') ↔ (reductionArena Γ tgt).edges s s' := by
    intro s s'
    change (∃ c, (((e s).val, (e s').val), c) ∈ (twoCounterTo2P2R inst).edges) ↔ _
    constructor
    · rintro ⟨c, hc⟩; exact ((hedge_pair s s' c).mp hc).1
    · intro h; exact ⟨(reductionCost Γ s s' 0, reductionCost Γ s s' 1),
        (hedge_pair s s' _).mpr ⟨h, rfl⟩⟩
  have hcost : ∀ s s' r, (reductionArena Γ tgt).edges s s' →
      (twoCounterTo2P2R inst).toCost (e s) (e s') r = reductionCost Γ s s' r := by
    intro s s' r he
    dsimp only [Careful2P2RReachInstance.toCost]
    cases hfind : (twoCounterTo2P2R inst).edges.find?
        (fun x => decide (x.1 = ((e s).val, (e s').val))) with
    | some entry =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      rcases entry with ⟨⟨a, b⟩, ⟨c0, c1⟩⟩
      simp only [decide_eq_true_eq, Prod.mk.injEq] at hpred
      rcases hpred with ⟨rfl, rfl⟩
      have hpair := ((hedge_pair s s' (c0, c1)).mp hmem).2
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      fin_cases r <;> rfl
    | none =>
      exfalso
      have hmem := (hedge_pair s s' (reductionCost Γ s s' 0, reductionCost Γ s s' 1)).mpr ⟨he, rfl⟩
      have := List.find?_eq_none.mp hfind _ hmem
      simp at this
  have hobj : ∀ i π, (fun n => e (π n)) ∈ (twoCounterTo2P2R inst).toPlayerObj i ↔
      π ∈ reductionPlayerObj Γ tgt i := by
    intro i π
    fin_cases i
    · change (fun n => e (π n)) ∈ (twoCounterTo2P2R inst).toPlayerObj 0 ↔
        π ∈ reductionPlayerObj Γ tgt 0
      rw [mem_reductionPlayerObj_zero_iff]
      dsimp only [Careful2P2RReachInstance.toPlayerObj]
      rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually]
      simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        Careful2P2RReachInstance.toArena, Set.mem_ofPred_eq, twoCounterTo2P2R, List.mem_singleton]
      constructor
      · rintro ⟨k, ⟨_, hk⟩ | ⟨h01, _⟩⟩
        · exact ⟨k, e.injective (Fin.ext hk)⟩
        · cases h01
      · rintro ⟨k, hk⟩
        exact ⟨k, Or.inl ⟨trivial, by rw [hk]; rfl⟩⟩
    · change (fun n => e (π n)) ∈ (twoCounterTo2P2R inst).toPlayerObj 1 ↔
        π ∈ reductionPlayerObj Γ tgt 1
      rw [mem_reductionPlayerObj_one_iff]
      dsimp only [Careful2P2RReachInstance.toPlayerObj]
      rw [LTLFormula.mem_objective_iff, LTLFormula.eval_eventually]
      simp only [LTLFormula.eval_atom, LTLFormula.shift_apply, Nat.add_zero,
        Careful2P2RReachInstance.toArena, Set.mem_ofPred_eq, twoCounterTo2P2R,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨k, ⟨h10, _⟩ | ⟨_, hk | hk⟩⟩
        · cases h10
        · exact ⟨k, Or.inl (e.injective (Fin.ext hk))⟩
        · exact ⟨k, Or.inr (e.injective (Fin.ext hk))⟩
      · rintro ⟨k, hk | hk⟩
        · exact ⟨k, Or.inr ⟨trivial, Or.inl (by rw [hk]; rfl)⟩⟩
        · exact ⟨k, Or.inr ⟨trivial, Or.inr (by rw [hk]; rfl)⟩⟩
  have hG2_ser : G₂.IsSerial := by
    rw [Arena.isSerial_iff]
    intro s
    obtain ⟨t', ht'⟩ := (reductionArena_isSerial Γ tgt hser).exists_edge (e.symm s)
    exact ⟨e t', by simpa using (hedge (e.symm s) t').mpr ht'⟩
  rw [Careful2P2RReachable, and_iff_right hG2_ser, twoCounterReachable_iff, and_iff_right hwf,
    reachable_iff_hasCarefulSolution Γ tgt, reductionGlobalObj_eq]
  exact (hasCarefulSolution_iff_of_equiv e hinit hown hedge hcost hobj (hobj 0)).symm

end Theorem3Proof

/-- **Theorem 3** (`main.tex:1018-1020`): The careful cooperative rational synthesis problem is
undecidable, even restricted to serial 2-player, 2-resource games with reachability LTL
objectives. -/
theorem not_computablePred_carefulSynthesis_2P2RReach : ¬ ComputablePred Careful2P2RReachable := by
  intro hcomp
  obtain ⟨f, hf, hwf, hser, hiff⟩ := exists_primrec_reduction_to_twoCounterReachable
  rcases hcomp with ⟨inst, hdec⟩
  have hred : ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom := by
    have h1 : ComputablePred fun c : Nat.Partrec.Code =>
        Careful2P2RReachable (twoCounterTo2P2R (f (Encodable.encode c))) :=
      ⟨fun c => inst (twoCounterTo2P2R (f (Encodable.encode c))),
        hdec.comp ((primrec_twoCounterTo2P2R.comp hf).to_comp.comp Computable.encode)⟩
    refine h1.of_eq fun c => ?_
    rw [twoCounterTo2P2R_correct (f (Encodable.encode c)) (hwf _) (hser _),
      hiff (Encodable.encode c), Denumerable.ofNat_encode]
  exact ComputablePred.halting_problem 0 hred

end Papers.arxiv_2207_09707
