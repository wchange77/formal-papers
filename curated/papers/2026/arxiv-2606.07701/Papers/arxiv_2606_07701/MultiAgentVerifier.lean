module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuize Zhang, "A remark on diagnosability
   verification", arXiv:2606.07701 (v1), https://arxiv.org/abs/2606.07701. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07701.VerifierCounterexamples
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Multi-Agent Verifier Parallel Composition and Exponential State-Space Blowup

This module formalizes under standard Lean axioms the multi-agent parallel composition verifier
`G_{N,1} || ... || G_{N,m} || G_F` of Moreira, Jesus, and Basilio (2011, Step 4) for `m`
decentralized agents (`arXiv:2606.07701v1`, lines 459–463) and proves Kuize Zhang's exponential
state-space blowup observation (`arXiv:2606.07701v1`, lines 653–654): even on a two-state,
deterministic, deadlock-free, and divergence-free labeled finite-state automaton, the reachable
state space of the multi-agent verifier grows exponentially (`≥ 2 ^ m`) in the number of agents `m`.

## Main declarations

- **Multi-agent verifier parallel composition**: `multiAgentVerifier`, `multiAgentVerifier_init`,
  `mem_multiAgentVerifier_step_none`, `mem_multiAgentVerifier_step_some`,
  `mem_multiAgentVerifier_step_some_of_forall_none`, `mem_multiAgentVerifier_step_some_async`,
  `mem_multiAgentVerifier_step_some_sync`, `MultiAgentVerifierReachable`, and
  `MultiAgentVerifierReachable.step`.
- **Single-agent specialization and product state-space cardinality**: `multiAgentOneStateEquiv`,
  `multiAgentVerifier_one_step_iff`, `multiAgentVerifier_one_isPath_iff`,
  `multiAgentVerifier_one_reachable_iff`, `verifierReachable_iff_multiAgentVerifierReachable_one`,
  `NormalReachableState`, `FaultReachableState`, `multiAgentVerifier_stateSpace_card`,
  `multiAgentVerifier_stateSpace_natCard`, `multiAgentVerifier_reachable_stateSpace_card`, and
  `multiAgentVerifier_reachable_natCard_le`.
- **Two-state exponential blowup LFSA (`expBlowupLFSA`)**: `expBlowupLFSA`,
  `expBlowupFaultEvents`, `expBlowupObs`, `expBlowupLFSA_isDeterministic`,
  `expBlowupLFSA_isDeadlockFree`, `expBlowupLFSA_not_isDeadlockFree_zero`,
  `expBlowupLFSA_isDivergenceFree`, `expBlowupLFSA_normal_reachable_card`,
  `expBlowupLFSA_fault_reachable_card`, `expBlowupParity`,
  `expBlowupLFSA_reachable_verifier_parity`, `expBlowupLFSA_reachable_verifier_parity_fault`,
  `expBlowupLFSA_reachable_verifier_all_of_two_le`, `expBlowupLFSA_reachable_verifier_card_ge`,
  `expBlowupLFSA_reachable_verifier_card_ge_two_pow_succ`,
  `expBlowupLFSA_reachable_verifier_card_ge_four_mul`, and
  `expBlowupLFSA_reachable_verifier_card_eq_of_two_le`.
- **Per-agent unobservably divergence-free variant (`expBlowupDivFreeLFSA`)**:
  `expBlowupDivFreeLFSA`, `expBlowupDivFreeFaultEvents`, `expBlowupDivFreeObs`,
  `expBlowupDivFreeLFSA_isDeterministic`, `expBlowupDivFreeLFSA_isDeadlockFree`,
  `expBlowupDivFreeLFSA_isDivergenceFree_agent`, `expBlowupDivFreeLFSA_isDivergenceFree_global`,
  `expBlowupDivFreeLFSA_normal_reachable_card`, `expBlowupDivFreeLFSA_fault_reachable_card`, and
  `expBlowupDivFreeLFSA_reachable_verifier_card_ge`.

## Source correspondence

- `ArXiv.tex` (`arXiv:2606.07701v1`):
  - Multi-agent parallel composition `G_{N,1} || G_{N,2} || G_F` (Moreira et al. 2011, Step 4,
    lines 459–463): `multiAgentVerifier`, `MultiAgentVerifierReachable`,
    `multiAgentVerifier_one_reachable_iff`, `NormalReachableState`, `FaultReachableState`,
    `multiAgentVerifier_stateSpace_card`.
  - Exponential complexity of the Moreira–Jesus–Basilio multi-agent verifier algorithm
    (lines 653–654): `expBlowupLFSA`, `expBlowupFaultEvents`, `expBlowupObs`,
    `expBlowupLFSA_isDeterministic`, `expBlowupLFSA_isDeadlockFree`,
    `expBlowupLFSA_isDivergenceFree`, `expBlowupLFSA_normal_reachable_card`,
    `expBlowupLFSA_fault_reachable_card`, `expBlowupLFSA_reachable_verifier_card_ge`,
    `expBlowupLFSA_reachable_verifier_card_eq_of_two_le`, and the per-agent divergence-free
    variant `expBlowupDivFreeLFSA`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_07701

open Diagnosability

/-! ### Multi-Agent Verifier Parallel Composition -/

/-- Multi-agent parallel composition verifier `G_{N,1} || ... || G_{N,m} || G_F` of Moreira,
Jesus, and Basilio (2011, Step 4) for `m` decentralized observation agents with observation maps
`obs : Fin m → E → Option O`. Silent (`none`) transitions and locally unobservable transitions
(`some e` with `obs i e = none`) can execute asynchronously in a single normal component
`G_{N,i}` (while `G_F` is in an `F`-co-reachable state); when `G_F` executes `some e`, every agent
`i` that observes `e` (`obs i e ≠ none`) synchronizes on `e` while agents with `obs i e = none`
remain fixed. -/
def multiAgentVerifier {E O X : Type*} {m : ℕ} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : Fin m → E → Option O) : EpsLFSA E ((Fin m → X × VerTag) × (X × VerTag)) where
  init := (fun _ ↦ (G.init, .N), (G.init, .N))
  step q o :=
    match o with
    | none =>
      {q' | (∃ i : Fin m,
              q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) none ∧
              (∀ j : Fin m, j ≠ i → q'.1 j = q.1 j) ∧
              q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
            (q'.1 = q.1 ∧ q'.2 ∈ (faultAutomaton G faultEvents).step q.2 none ∧
              CanReachFTag G faultEvents q'.2)}
    | some e =>
      {q' | (∃ i : Fin m,
              obs i e = none ∧
              q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) (some e) ∧
              (∀ j : Fin m, j ≠ i → q'.1 j = q.1 j) ∧
              q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
            (q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e) ∧
              CanReachFTag G faultEvents q'.2 ∧
              ∀ i : Fin m,
                match obs i e with
                | none => q'.1 i = q.1 i
                | some _ => q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) (some e))}

/-- Definitional unfolding of `multiAgentVerifier`. -/
lemma multiAgentVerifier_def {E O X : Type*} {m : ℕ} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : Fin m → E → Option O) :
    (multiAgentVerifier G faultEvents obs).init = (fun _ ↦ (G.init, .N), (G.init, .N)) := rfl

@[simp]
lemma multiAgentVerifier_init {E O X : Type*} {m : ℕ} (G : EpsLFSA E X) (faultEvents : Set E)
    (obs : Fin m → E → Option O) :
    (multiAgentVerifier G faultEvents obs).init = (fun _ ↦ (G.init, .N), (G.init, .N)) := rfl

@[simp]
lemma mem_multiAgentVerifier_step_none {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin m → E → Option O)
    (q q' : (Fin m → X × VerTag) × (X × VerTag)) :
    q' ∈ (multiAgentVerifier G faultEvents obs).step q none ↔
      (∃ i : Fin m,
        q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) none ∧
        (∀ j : Fin m, j ≠ i → q'.1 j = q.1 j) ∧
        q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
      (q'.1 = q.1 ∧ q'.2 ∈ (faultAutomaton G faultEvents).step q.2 none ∧
        CanReachFTag G faultEvents q'.2) := Iff.rfl

@[simp]
lemma mem_multiAgentVerifier_step_some {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin m → E → Option O)
    (q q' : (Fin m → X × VerTag) × (X × VerTag)) (e : E) :
    q' ∈ (multiAgentVerifier G faultEvents obs).step q (some e) ↔
      (∃ i : Fin m,
        obs i e = none ∧
        q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) (some e) ∧
        (∀ j : Fin m, j ≠ i → q'.1 j = q.1 j) ∧
        q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
      (q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e) ∧
        CanReachFTag G faultEvents q'.2 ∧
        ∀ i : Fin m,
          match obs i e with
          | none => q'.1 i = q.1 i
          | some _ => q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) (some e)) := Iff.rfl

/-- Characterization of `multiAgentVerifier` transitions on a globally unobservable event
(`∀ i, obs i e = none`). -/
lemma mem_multiAgentVerifier_step_some_of_forall_none {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) {obs : Fin m → E → Option O} {e : E}
    (hobs : ∀ i : Fin m, obs i e = none) (q q' : (Fin m → X × VerTag) × (X × VerTag)) :
    q' ∈ (multiAgentVerifier G faultEvents obs).step q (some e) ↔
      (∃ i : Fin m,
        q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) (some e) ∧
        (∀ j : Fin m, j ≠ i → q'.1 j = q.1 j) ∧
        q'.2 = q.2 ∧ CanReachFTag G faultEvents q.2) ∨
      (q'.1 = q.1 ∧ q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e) ∧
        CanReachFTag G faultEvents q'.2) := by
  rw [mem_multiAgentVerifier_step_some]
  constructor
  · rintro (⟨i, _, hN, hfix, h2, hcan⟩ | ⟨hF, hcan, hsync⟩)
    · exact Or.inl ⟨i, hN, hfix, h2, hcan⟩
    · refine Or.inr ⟨funext fun i ↦ ?_, hF, hcan⟩
      have hi := hsync i; rw [hobs i] at hi; exact hi
  · rintro (⟨i, hN, hfix, h2, hcan⟩ | ⟨h1, hF, hcan⟩)
    · exact Or.inl ⟨i, hobs i, hN, hfix, h2, hcan⟩
    · refine Or.inr ⟨hF, hcan, fun i ↦ ?_⟩
      rw [hobs i]; exact congrFun h1 i

/-- An individual agent `i` with `obs i e = none` can step asynchronously in `normalAutomaton`
while `G_F` (in an `F`-co-reachable state) and all other agents remain fixed. -/
lemma mem_multiAgentVerifier_step_some_async {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) {obs : Fin m → E → Option O} {e : E} (i : Fin m)
    (hobs : obs i e = none) {q q' : (Fin m → X × VerTag) × (X × VerTag)}
    (hN : q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) (some e))
    (hfix : ∀ j : Fin m, j ≠ i → q'.1 j = q.1 j) (h2 : q'.2 = q.2)
    (hcan : CanReachFTag G faultEvents q.2) :
    q' ∈ (multiAgentVerifier G faultEvents obs).step q (some e) :=
  (mem_multiAgentVerifier_step_some G faultEvents obs q q' e).mpr
    (Or.inl ⟨i, hobs, hN, hfix, h2, hcan⟩)

/-- Synchronized transition of `G_F` with all agents observing `e` while non-observing agents
remain fixed. -/
lemma mem_multiAgentVerifier_step_some_sync {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) {obs : Fin m → E → Option O} {e : E}
    {q q' : (Fin m → X × VerTag) × (X × VerTag)}
    (hF : q'.2 ∈ (faultAutomaton G faultEvents).step q.2 (some e))
    (hcan : CanReachFTag G faultEvents q'.2)
    (hsync : ∀ i : Fin m,
      match obs i e with
      | none => q'.1 i = q.1 i
      | some _ => q'.1 i ∈ (normalAutomaton G faultEvents).step (q.1 i) (some e)) :
    q' ∈ (multiAgentVerifier G faultEvents obs).step q (some e) :=
  (mem_multiAgentVerifier_step_some G faultEvents obs q q' e).mpr (Or.inr ⟨hF, hcan, hsync⟩)

/-- Reachability of a state in `multiAgentVerifier G faultEvents obs` from its initial state. -/
def MultiAgentVerifierReachable {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin m → E → Option O)
    (q : (Fin m → X × VerTag) × (X × VerTag)) : Prop :=
  IsEpsReachable (multiAgentVerifier G faultEvents obs) q

/-- Definitional unfolding of `MultiAgentVerifierReachable`. -/
lemma multiAgentVerifierReachable_def {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin m → E → Option O)
    (q : (Fin m → X × VerTag) × (X × VerTag)) :
    MultiAgentVerifierReachable G faultEvents obs q =
      IsEpsReachable (multiAgentVerifier G faultEvents obs) q := rfl

@[simp]
lemma multiAgentVerifierReachable_init {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin m → E → Option O) :
    MultiAgentVerifierReachable G faultEvents obs (fun _ ↦ (G.init, .N), (G.init, .N)) :=
  isEpsReachable_init (multiAgentVerifier G faultEvents obs)

lemma MultiAgentVerifierReachable.step {E O X : Type*} {m : ℕ} {G : EpsLFSA E X}
    {faultEvents : Set E} {obs : Fin m → E → Option O}
    {q q' : (Fin m → X × VerTag) × (X × VerTag)} {o : Option E}
    (hq : MultiAgentVerifierReachable G faultEvents obs q)
    (hstep : q' ∈ (multiAgentVerifier G faultEvents obs).step q o) :
    MultiAgentVerifierReachable G faultEvents obs q' :=
  IsEpsReachable.step hq hstep

/-! ### Single-Agent Specialization (`m = 1`) and State-Space Cardinality -/

/-- Canonical equivalence between the single-agent (`m = 1`) multi-agent verifier state space and
the binary product state space of `verifierParallelComp`. -/
def multiAgentOneStateEquiv (X : Type*) :
    ((Fin 1 → X × VerTag) × (X × VerTag)) ≃ ((X × VerTag) × (X × VerTag)) where
  toFun q := (q.1 0, q.2)
  invFun s := (fun _ ↦ s.1, s.2)
  left_inv q := by
    rcases q with ⟨qN, qF⟩
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · rfl
  right_inv _ := rfl

@[simp]
lemma multiAgentOneStateEquiv_apply (X : Type*) (q : (Fin 1 → X × VerTag) × (X × VerTag)) :
    multiAgentOneStateEquiv X q = (q.1 0, q.2) := rfl

@[simp]
lemma multiAgentOneStateEquiv_symm_apply (X : Type*) (s : (X × VerTag) × (X × VerTag)) :
    (multiAgentOneStateEquiv X).symm s = (fun _ ↦ s.1, s.2) := rfl

/-- For `m = 1`, single-step transitions of `multiAgentVerifier` coincide with those of
`verifierParallelComp`. -/
theorem multiAgentVerifier_one_step_iff {E O X : Type*} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin 1 → E → Option O)
    (q q' : (Fin 1 → X × VerTag) × (X × VerTag)) (o : Option E) :
    q' ∈ (multiAgentVerifier G faultEvents obs).step q o ↔
      multiAgentOneStateEquiv X q' ∈
        (verifierParallelComp G faultEvents (obs 0)).step (multiAgentOneStateEquiv X q) o := by
  cases o with
  | none =>
    rw [mem_multiAgentVerifier_step_none, mem_verifierParallelComp_step_none,
      multiAgentOneStateEquiv_apply, multiAgentOneStateEquiv_apply]
    constructor
    · rintro (⟨i, hN, _, h2, hcan⟩ | ⟨h1, hF, hcan⟩)
      · rw [Fin.eq_zero i] at hN; exact Or.inl ⟨hN, h2, hcan⟩
      · exact Or.inr ⟨congrFun h1 0, hF, hcan⟩
    · rintro (⟨hN, h2, hcan⟩ | ⟨h1, hF, hcan⟩)
      · exact Or.inl ⟨0, hN, fun j hj ↦ absurd (Fin.eq_zero j) hj, h2, hcan⟩
      · refine Or.inr ⟨funext fun j ↦ ?_, hF, hcan⟩
        rw [Fin.eq_zero j]; exact h1
  | some e =>
    rw [mem_multiAgentVerifier_step_some]
    cases hobs : obs 0 e with
    | none =>
      rw [mem_verifierParallelComp_step_some_none G faultEvents hobs,
        multiAgentOneStateEquiv_apply, multiAgentOneStateEquiv_apply]
      constructor
      · rintro (⟨i, _, hN, _, h2, hcan⟩ | ⟨hF, hcan, hsync⟩)
        · rw [Fin.eq_zero i] at hN; exact Or.inl ⟨hN, h2, hcan⟩
        · have h0 := hsync 0; rw [hobs] at h0; exact Or.inr ⟨h0, hF, hcan⟩
      · rintro (⟨hN, h2, hcan⟩ | ⟨h1, hF, hcan⟩)
        · exact Or.inl ⟨0, hobs, hN, fun j hj ↦ absurd (Fin.eq_zero j) hj, h2, hcan⟩
        · refine Or.inr ⟨hF, hcan, fun j ↦ ?_⟩
          rw [Fin.eq_zero j, hobs]; exact h1
    | some y =>
      rw [mem_verifierParallelComp_step_some_some G faultEvents hobs,
        multiAgentOneStateEquiv_apply, multiAgentOneStateEquiv_apply]
      constructor
      · rintro (⟨i, hi, _⟩ | ⟨hF, hcan, hsync⟩)
        · rw [Fin.eq_zero i, hobs] at hi; cases hi
        · have h0 := hsync 0; rw [hobs] at h0; exact ⟨h0, hF, hcan⟩
      · rintro ⟨hN, hF, hcan⟩
        refine Or.inr ⟨hF, hcan, fun j ↦ ?_⟩
        rw [Fin.eq_zero j, hobs]; exact hN

/-- For `m = 1`, paths in `multiAgentVerifier` correspond bijectively to paths in
`verifierParallelComp`. -/
theorem multiAgentVerifier_one_isPath_iff {E O X : Type*} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin 1 → E → Option O)
    (q₁ q₂ : (Fin 1 → X × VerTag) × (X × VerTag)) (tr : List (Option E)) :
    (multiAgentVerifier G faultEvents obs).toEpsNFA.IsPath q₁ q₂ tr ↔
      (verifierParallelComp G faultEvents (obs 0)).toEpsNFA.IsPath
        (multiAgentOneStateEquiv X q₁) (multiAgentOneStateEquiv X q₂) tr := by
  constructor
  · intro hp
    induction hp with
    | nil q => exact εNFA.IsPath.nil (multiAgentOneStateEquiv X q)
    | cons t s u o tr' hts _ ih =>
      refine εNFA.IsPath.cons (multiAgentOneStateEquiv X t) (multiAgentOneStateEquiv X s)
        (multiAgentOneStateEquiv X u) o tr' ?_ ih
      rw [EpsLFSA.toEpsNFA_step, ← multiAgentVerifier_one_step_iff]
      exact hts
  · intro hp
    generalize hs₁ : multiAgentOneStateEquiv X q₁ = s₁ at hp
    generalize hs₂ : multiAgentOneStateEquiv X q₂ = s₂ at hp
    induction hp generalizing q₁ q₂ with
    | nil s =>
      rw [← hs₁] at hs₂
      rw [(multiAgentOneStateEquiv X).injective hs₂]
      exact εNFA.IsPath.nil (M := (multiAgentVerifier G faultEvents obs).toEpsNFA) q₁
    | cons t s u o tr' hts _ ih =>
      subst hs₁ hs₂
      refine εNFA.IsPath.cons ((multiAgentOneStateEquiv X).symm t) q₁ q₂ o tr' ?_
        (ih ((multiAgentOneStateEquiv X).symm t) q₂ (by simp) rfl)
      rw [EpsLFSA.toEpsNFA_step, multiAgentVerifier_one_step_iff, Equiv.apply_symm_apply]
      exact hts

/-- For `m = 1`, reachability in `multiAgentVerifier` coincides with `VerifierReachable`. -/
theorem multiAgentVerifier_one_reachable_iff {E O X : Type*} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin 1 → E → Option O)
    (q : (Fin 1 → X × VerTag) × (X × VerTag)) :
    MultiAgentVerifierReachable G faultEvents obs q ↔
      VerifierReachable G faultEvents (obs 0) (multiAgentOneStateEquiv X q) := by
  rw [multiAgentVerifierReachable_def, verifierReachable_def, isEpsReachable_def,
    isEpsReachable_def, multiAgentVerifier_init, verifierParallelComp_init]
  constructor
  · rintro ⟨tr, hp⟩; exact ⟨tr, (multiAgentVerifier_one_isPath_iff G faultEvents obs _ q tr).mp hp⟩
  · rintro ⟨tr, hp⟩
    refine ⟨tr, (multiAgentVerifier_one_isPath_iff G faultEvents obs _ q tr).mpr ?_⟩
    simpa [multiAgentOneStateEquiv] using hp

/-- Reachability in `verifierParallelComp` corresponds directly to reachability in
`multiAgentVerifier` with `m = 1`. -/
theorem verifierReachable_iff_multiAgentVerifierReachable_one {E O X : Type*}
    (G : EpsLFSA E X) (faultEvents : Set E) (obs₀ : E → Option O)
    (s : (X × VerTag) × (X × VerTag)) :
    VerifierReachable G faultEvents obs₀ s ↔
      MultiAgentVerifierReachable G faultEvents (fun _ : Fin 1 ↦ obs₀) (fun _ ↦ s.1, s.2) := by
  rw [multiAgentVerifier_one_reachable_iff]; rfl

/-- Subtype of reachable states of the normal-behavior subautomaton
`normalAutomaton G faultEvents`. -/
abbrev NormalReachableState {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :=
  {q : X × VerTag // IsEpsReachable (normalAutomaton G faultEvents) q}

/-- Subtype of reachable and `F`-co-reachable states of the fault-tracking automaton
`faultAutomaton G faultEvents`. -/
abbrev FaultReachableState {E X : Type*} (G : EpsLFSA E X) (faultEvents : Set E) :=
  {q : X × VerTag //
    IsEpsReachable (faultAutomaton G faultEvents) q ∧ CanReachFTag G faultEvents q}

private lemma pruned_isPath_of_fault_isPath {E X : Type*} (G : EpsLFSA E X)
    (faultEvents : Set E) {q₁ q₂ : X × VerTag} {tr : List (Option E)}
    (hpath : (faultAutomaton G faultEvents).toEpsNFA.IsPath q₁ q₂ tr)
    (hcan : CanReachFTag G faultEvents q₂) :
    (prunedFaultAutomaton G faultEvents).toEpsNFA.IsPath q₁ q₂ tr := by
  induction hpath with
  | nil q => exact εNFA.IsPath.nil q
  | cons t s u o tr' hts _ ih =>
    have hpruned_tu : (prunedFaultAutomaton G faultEvents).toEpsNFA.IsPath t u tr' := ih hcan
    have hcan_t : CanReachFTag G faultEvents t := by
      cases hpruned_tu with
      | nil _ => exact hcan
      | cons t' _ _ o' _ hts' _ =>
        rw [EpsLFSA.toEpsNFA_step, mem_prunedFaultAutomaton_step] at hts'
        exact CanReachFTag.of_step hts'.1 hts'.2
    refine εNFA.IsPath.cons t s u o tr' ?_ hpruned_tu
    rw [EpsLFSA.toEpsNFA_step, mem_prunedFaultAutomaton_step]
    exact ⟨hts, hcan_t⟩

/-- When `(G.init, .N)` can reach an `F`-tagged state, the reachable `F`-co-reachable states of
`faultAutomaton` coincide with the reachable states of `prunedFaultAutomaton`. -/
lemma isEpsReachable_faultAutomaton_and_canReachFTag_iff_pruned {E X : Type*}
    (G : EpsLFSA E X) (faultEvents : Set E)
    (hinit : CanReachFTag G faultEvents (G.init, .N)) (q : X × VerTag) :
    (IsEpsReachable (faultAutomaton G faultEvents) q ∧ CanReachFTag G faultEvents q) ↔
      IsEpsReachable (prunedFaultAutomaton G faultEvents) q := by
  constructor
  · rintro ⟨⟨tr, hpath⟩, hcan⟩
    rw [faultAutomaton_init] at hpath
    rw [isEpsReachable_def, prunedFaultAutomaton_init]
    exact ⟨tr, pruned_isPath_of_fault_isPath G faultEvents hpath hcan⟩
  · apply IsEpsReachable.induction (prunedFaultAutomaton G faultEvents)
      (P := fun s ↦
        IsEpsReachable (faultAutomaton G faultEvents) s ∧ CanReachFTag G faultEvents s)
    · rw [prunedFaultAutomaton_init]
      exact ⟨faultAutomaton_init G faultEvents ▸ isEpsReachable_init _, hinit⟩
    · intro s s' o ih hstep
      rw [mem_prunedFaultAutomaton_step] at hstep
      exact ⟨ih.1.step hstep.1, hstep.2⟩

/-- Every reachable state of `multiAgentVerifier` projects into `NormalReachableState` on each
agent coordinate and into `FaultReachableState` on the fault coordinate (assuming `(G.init, .N)` is
`F`-co-reachable). -/
lemma multiAgentVerifierReachable_mem_components {E O X : Type*} {m : ℕ} (G : EpsLFSA E X)
    (faultEvents : Set E) (obs : Fin m → E → Option O)
    (hinit : CanReachFTag G faultEvents (G.init, .N))
    {q : (Fin m → X × VerTag) × (X × VerTag)}
    (hq : MultiAgentVerifierReachable G faultEvents obs q) :
    (∀ i : Fin m, IsEpsReachable (normalAutomaton G faultEvents) (q.1 i)) ∧
      (IsEpsReachable (faultAutomaton G faultEvents) q.2 ∧ CanReachFTag G faultEvents q.2) := by
  revert hq
  apply IsEpsReachable.induction (multiAgentVerifier G faultEvents obs)
    (P := fun s ↦
      (∀ i : Fin m, IsEpsReachable (normalAutomaton G faultEvents) (s.1 i)) ∧
        (IsEpsReachable (faultAutomaton G faultEvents) s.2 ∧ CanReachFTag G faultEvents s.2))
  · rw [multiAgentVerifier_init]
    refine ⟨fun _ ↦ normalAutomaton_init G faultEvents ▸ isEpsReachable_init _, ?_⟩
    exact ⟨faultAutomaton_init G faultEvents ▸ isEpsReachable_init _, hinit⟩
  · intro s s' o ih hstep
    cases o with
    | none =>
      rw [mem_multiAgentVerifier_step_none] at hstep
      rcases hstep with ⟨i, hN, hfix, h2, hcan⟩ | ⟨h1, hF, hcan⟩
      · refine ⟨fun k ↦ ?_, h2 ▸ ih.2⟩
        by_cases hki : k = i
        · subst hki; exact (ih.1 k).step hN
        · rw [hfix k hki]; exact ih.1 k
      · exact ⟨fun k ↦ congrFun h1 k ▸ ih.1 k, ih.2.1.step hF, hcan⟩
    | some e =>
      rw [mem_multiAgentVerifier_step_some] at hstep
      rcases hstep with ⟨i, _, hN, hfix, h2, hcan⟩ | ⟨hF, hcan, hsync⟩
      · refine ⟨fun k ↦ ?_, h2 ▸ ih.2⟩
        by_cases hki : k = i
        · subst hki; exact (ih.1 k).step hN
        · rw [hfix k hki]; exact ih.1 k
      · refine ⟨fun k ↦ ?_, ih.2.1.step hF, hcan⟩
        have hk := hsync k
        cases hobs : obs k e with
        | none => rw [hobs] at hk; rw [hk]; exact ih.1 k
        | some y => rw [hobs] at hk; exact (ih.1 k).step hk

/-- Exact product cardinality formula for the multi-agent verifier state space
`(Fin m → NormalState) × FaultState`. -/
theorem multiAgentVerifier_stateSpace_card {m : ℕ} {NormalState FaultState : Type*}
    [Fintype NormalState] [Fintype FaultState] :
    Fintype.card ((Fin m → NormalState) × FaultState) =
      (Fintype.card NormalState) ^ m * Fintype.card FaultState := by
  simp [Fintype.card_prod, Fintype.card_pi]

/-- `Nat.card` version of the product state-space cardinality formula for the multi-agent
verifier. -/
theorem multiAgentVerifier_stateSpace_natCard {m : ℕ} {NormalState FaultState : Type*} :
    Nat.card ((Fin m → NormalState) × FaultState) =
      (Nat.card NormalState) ^ m * Nat.card FaultState := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]

/-- Specialization of `multiAgentVerifier_stateSpace_card` to `NormalReachableState` and
`FaultReachableState`. -/
theorem multiAgentVerifier_reachable_stateSpace_card {E X : Type*} (m : ℕ) (G : EpsLFSA E X)
    (faultEvents : Set E) [Fintype (NormalReachableState G faultEvents)]
    [Fintype (FaultReachableState G faultEvents)] :
    Fintype.card ((Fin m → NormalReachableState G faultEvents) ×
      FaultReachableState G faultEvents) =
      (Fintype.card (NormalReachableState G faultEvents)) ^ m *
        Fintype.card (FaultReachableState G faultEvents) :=
  multiAgentVerifier_stateSpace_card

private def verTagEquivBool : VerTag ≃ Bool where
  toFun | .N => false | .F => true
  invFun | false => .N | true => .F
  left_inv t := by cases t <;> rfl
  right_inv b := by cases b <;> rfl

/-- The number of reachable states of `multiAgentVerifier` is bounded above by
`(Nat.card (NormalReachableState G faultEvents)) ^ m * Nat.card (FaultReachableState G faultEvents)`
whenever `(G.init, .N)` is `F`-co-reachable and `X` is finite. -/
theorem multiAgentVerifier_reachable_natCard_le {E O X : Type*} {m : ℕ} [Finite X]
    (G : EpsLFSA E X) (faultEvents : Set E) (obs : Fin m → E → Option O)
    (hinit : CanReachFTag G faultEvents (G.init, .N)) :
    Nat.card {q // MultiAgentVerifierReachable G faultEvents obs q} ≤
      (Nat.card (NormalReachableState G faultEvents)) ^ m *
        Nat.card (FaultReachableState G faultEvents) := by
  have : Finite VerTag := Finite.of_equiv Bool verTagEquivBool.symm
  let embed : {q // MultiAgentVerifierReachable G faultEvents obs q} →
      (Fin m → NormalReachableState G faultEvents) × FaultReachableState G faultEvents :=
    fun s ↦
      ((fun i ↦
        ⟨s.1.1 i, (multiAgentVerifierReachable_mem_components G faultEvents obs hinit s.2).1 i⟩),
       ⟨s.1.2, (multiAgentVerifierReachable_mem_components G faultEvents obs hinit s.2).2⟩)
  have hinj : Function.Injective embed := by
    intro s₁ s₂ h
    apply Subtype.ext; apply Prod.ext
    · funext i; exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
    · exact congrArg Subtype.val (congrArg Prod.snd h)
  calc
    Nat.card {q // MultiAgentVerifierReachable G faultEvents obs q}
      ≤ Nat.card ((Fin m → NormalReachableState G faultEvents) ×
          FaultReachableState G faultEvents) :=
        Nat.card_le_card_of_injective embed hinj
    _ = (Nat.card (NormalReachableState G faultEvents)) ^ m *
          Nat.card (FaultReachableState G faultEvents) :=
        multiAgentVerifier_stateSpace_natCard

/-! ### Shared Boolean-Vector Helpers -/

private lemma nfa_evalFrom_empty {E X : Type*} (M : NFA E X) (w : List E) :
    M.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hemp : M.stepSet ∅ a = ∅ := by ext x; simp
    rw [NFA.evalFrom_cons, hemp, ih]

private lemma nfa_evalFrom_mono {E X : Type*} (M : NFA E X) {S₁ S₂ : Set X} (hS : S₁ ⊆ S₂)
    (w : List E) : M.evalFrom S₁ w ⊆ M.evalFrom S₂ w := by
  induction w generalizing S₁ S₂ with
  | nil => simpa using hS
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    apply ih
    intro y hy
    rw [NFA.mem_stepSet] at hy ⊢
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hS hx, hxy⟩

private lemma forall_eq_false_of_filter_card_eq_zero {m : ℕ} (v : Fin m → Bool)
    (hk : (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card = 0) :
    (fun i : Fin m ↦ (v i, VerTag.N)) = fun _ ↦ (false, .N) := by
  funext i
  have hv : v i = false := by
    by_contra hne
    have htrue : v i = true := by cases hvi : v i <;> simp_all
    have hpos : 0 < (Finset.univ.filter (fun j : Fin m ↦ v j = true)).card :=
      Finset.card_pos.mpr ⟨i, by simp [htrue]⟩
    omega
  rw [hv]

private lemma filter_update_false_of_true {m : ℕ} (v : Fin m → Bool) (j : Fin m)
    (hj : v j = true) :
    Finset.univ.filter (fun i : Fin m ↦ Function.update v j false i = true) =
      (Finset.univ.filter (fun i : Fin m ↦ v i = true)).erase j := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Function.update_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma card_filter_update_false_of_true {m : ℕ} (v : Fin m → Bool) (j : Fin m)
    (hj : v j = true) :
    (Finset.univ.filter (fun i : Fin m ↦ Function.update v j false i = true)).card + 1 =
      (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card := by
  rw [filter_update_false_of_true v j hj]
  exact Finset.card_erase_add_one (by simp [hj])

private lemma exists_update_true_of_filter_card_eq_succ {m k : ℕ} (v : Fin m → Bool)
    (hk : (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card = k + 1) :
    ∃ j : Fin m, v j = true ∧
      (Finset.univ.filter (fun i : Fin m ↦ Function.update v j false i = true)).card = k := by
  have hne : (Finset.univ.filter (fun i : Fin m ↦ v i = true)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hne
  have hvj : v j = true := (Finset.mem_filter.mp hj).2
  have hcard := card_filter_update_false_of_true v j hvj
  exact ⟨j, hvj, by omega⟩

private lemma exists_ne_of_two_le {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    ∃ j' : Fin m, j' ≠ j := by
  have hjlt := j.isLt
  by_cases hj0 : j.val = 0
  · exact ⟨⟨1, hm⟩, Fin.ne_of_val_ne (by simp [hj0])⟩
  · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by simp; omega)⟩

/-! ### Exponential Reachable Verifier State-Space Lower Bound (`expBlowupLFSA`) -/

/-- Two-state deterministic LFSA over event alphabet `Unit ⊕ Fin m`:
`.inl ()` is a globally unobservable fault transition `false → true`, while `.inr j` (`j : Fin m`)
toggles `false ↔ true` and is observed exclusively by agent `j`. -/
def expBlowupLFSA (m : ℕ) : LFSA (Unit ⊕ Fin m) Bool where
  init := false
  step b e :=
    match e with
    | .inl () => if b = false then {true} else ∅
    | .inr _ => {!b}

/-- Fault event set `{.inl ()}` of `expBlowupLFSA m`. -/
def expBlowupFaultEvents (m : ℕ) : Set (Unit ⊕ Fin m) := {.inl ()}

/-- Partial observation map of agent `i : Fin m` on `expBlowupLFSA m`: agent `i` observes only
its own event `.inr i` (`some ()`) and erases `.inl ()` and `.inr j` (`j ≠ i`). -/
def expBlowupObs (m : ℕ) (i : Fin m) : Unit ⊕ Fin m → Option Unit
  | .inl () => none
  | .inr j => if j = i then some () else none

@[simp]
lemma expBlowupLFSA_init (m : ℕ) : (expBlowupLFSA m).init = false := rfl

@[simp]
lemma expBlowupLFSA_step_inl (m : ℕ) (b : Bool) :
    (expBlowupLFSA m).step b (.inl ()) = if b = false then {true} else ∅ := rfl

@[simp]
lemma expBlowupLFSA_step_inr (m : ℕ) (b : Bool) (j : Fin m) :
    (expBlowupLFSA m).step b (.inr j) = {!b} := rfl

@[simp]
lemma mem_expBlowupFaultEvents_iff (m : ℕ) (e : Unit ⊕ Fin m) :
    e ∈ expBlowupFaultEvents m ↔ e = .inl () := Iff.rfl

@[simp]
lemma expBlowupObs_inl (m : ℕ) (i : Fin m) : expBlowupObs m i (.inl ()) = none := rfl

@[simp]
lemma expBlowupObs_inr (m : ℕ) (i j : Fin m) :
    expBlowupObs m i (.inr j) = if j = i then some () else none := rfl

lemma expBlowupObs_inr_self (m : ℕ) (i : Fin m) :
    expBlowupObs m i (.inr i) = some () := by simp

lemma expBlowupObs_inr_of_ne (m : ℕ) {i j : Fin m} (h : j ≠ i) :
    expBlowupObs m i (.inr j) = none := by simp [h]

/-- `expBlowupLFSA m` is deterministic for every `m : ℕ`. -/
theorem expBlowupLFSA_isDeterministic (m : ℕ) : (expBlowupLFSA m).IsDeterministic := by
  rw [LFSA.isDeterministic_iff]
  intro b e y₁ y₂ h₁ h₂
  cases e with
  | inl u =>
    cases u
    cases b <;> simp only [expBlowupLFSA_step_inl, Bool.true_eq_false, ↓reduceIte,
      Set.mem_singleton_iff, Set.mem_empty_iff_false] at h₁ h₂
    · rw [h₁, h₂]
  | inr j =>
    simp only [expBlowupLFSA_step_inr, Set.mem_singleton_iff] at h₁ h₂
    rw [h₁, h₂]

/-- `expBlowupLFSA m` is deadlock-free (live) whenever there is at least one agent (`0 < m`). -/
theorem expBlowupLFSA_isDeadlockFree (m : ℕ) (hm : 0 < m) : (expBlowupLFSA m).IsDeadlockFree := by
  rw [LFSA.isDeadlockFree_iff]
  intro w b _
  cases b with
  | false => exact ⟨.inl (), true, by simp⟩
  | true => exact ⟨.inr ⟨0, hm⟩, false, by simp⟩

/-- At `m = 0`, state `true` has no outgoing transitions, showing `0 < m` is sharp for
deadlock-freeness of `expBlowupLFSA m`. -/
theorem expBlowupLFSA_not_isDeadlockFree_zero : ¬ (expBlowupLFSA 0).IsDeadlockFree := by
  intro hdf
  have hreach : true ∈ (expBlowupLFSA 0).toNFA.eval [.inl ()] := by
    rw [NFA.eval_singleton, LFSA.toNFA_start, expBlowupLFSA_init, NFA.stepSet_singleton,
      LFSA.toNFA_step, expBlowupLFSA_step_inl]
    simp only [↓reduceIte, Set.mem_singleton_iff]
  apply hdf true ⟨[.inl ()], hreach⟩
  rw [LFSA.isDeadState_iff]
  intro e
  rcases e with u | j
  · cases u; simp
  · exact Fin.elim0 j

/-- `expBlowupLFSA m` is divergence-free with respect to globally unobservable events
`{e | ∀ i : Fin m, expBlowupObs m i e = none}` for every `m : ℕ`. -/
theorem expBlowupLFSA_isDivergenceFree (m : ℕ) :
    (expBlowupLFSA m).IsDivergenceFree {e | ∀ i : Fin m, expBlowupObs m i e = none} := by
  rw [LFSA.isDivergenceFree_def]
  intro b _ u hu hunobs hloop
  cases u with
  | nil => exact hu rfl
  | cons e u' =>
    have he : e = .inl () := by
      cases e with
      | inl u₀ => cases u₀; rfl
      | inr j => have hj := hunobs (.inr j) (List.mem_cons_self ..) j; simp at hj
    subst he
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, LFSA.toNFA_step, expBlowupLFSA_step_inl] at hloop
    cases b with
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, nfa_evalFrom_empty] at hloop
      exact hloop
    | false =>
      simp only [↓reduceIte] at hloop
      cases u' with
      | nil =>
        rw [NFA.evalFrom_nil, Set.mem_singleton_iff] at hloop; cases hloop
      | cons e₂ u'' =>
        have he₂ : e₂ = .inl () := by
          cases e₂ with
          | inl u₀ => cases u₀; rfl
          | inr j =>
            have hj := hunobs (.inr j) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) j
            simp at hj
        subst he₂
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, LFSA.toNFA_step,
          expBlowupLFSA_step_inl] at hloop
        simp only [Bool.true_eq_false, ↓reduceIte, nfa_evalFrom_empty] at hloop
        exact hloop

private lemma expBlowup_normal_reachable_iff (m : ℕ) (hm : 0 < m) (q : Bool × VerTag) :
    IsEpsReachable (normalAutomaton (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)) q ↔
      q.2 = .N := by
  constructor
  · apply IsEpsReachable.induction
      (normalAutomaton (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m))
      (P := fun s : Bool × VerTag ↦ s.2 = .N)
    · rw [normalAutomaton_init]
    · intro s s' o hs hstep
      rcases s with ⟨b, _ | _⟩
      · rw [mem_normalAutomaton_step_N] at hstep; exact hstep.1
      · rw [normalAutomaton_step_F] at hstep; exact absurd hstep (Set.notMem_empty _)
  · intro htag
    rcases q with ⟨b, _ | _⟩
    · have hinit : IsEpsReachable
          (normalAutomaton (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)) (false, .N) := by
        rw [← expBlowupLFSA_init m, ← LFSA.toEpsLFSA_init, ← normalAutomaton_init]
        exact isEpsReachable_init _
      cases b with
      | false => exact hinit
      | true =>
        refine hinit.step (o := some (.inr ⟨0, hm⟩)) ?_
        rw [mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step, Option.casesOn'_some,
          expBlowupLFSA_step_inr]
        refine ⟨rfl, by simp, ?_⟩
        intro e he; injection he with he'; subst he'; simp
    · cases htag

/-- For `0 < m`, `NormalReachableState` on `expBlowupLFSA m` has cardinality `2`
(`(false, .N)` and `(true, .N)`). -/
theorem expBlowupLFSA_normal_reachable_card (m : ℕ) (hm : 0 < m) :
    Nat.card (NormalReachableState (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)) = 2 := by
  let e : NormalReachableState (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m) ≃ Bool :=
    { toFun := fun s ↦ s.1.1
      invFun := fun b ↦ ⟨(b, .N), (expBlowup_normal_reachable_iff m hm (b, .N)).mpr rfl⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; rcases s with ⟨⟨b, t⟩, hs⟩
        have ht : t = .N := (expBlowup_normal_reachable_iff m hm (b, t)).mp hs
        subst ht; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma expBlowup_canReachFTag (m : ℕ) (hm : 0 < m) (q : Bool × VerTag) :
    CanReachFTag (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m) q := by
  rcases q with ⟨b, _ | _⟩
  · cases b with
    | false =>
      refine ⟨true, [some (.inl ())], ?_⟩
      apply εNFA.IsPath.singleton
      rw [EpsLFSA.toEpsNFA_step, mem_faultAutomaton_step_N_F]
      refine ⟨.inl (), rfl, ?_, by simp⟩
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inl]; simp
    | true =>
      refine ⟨true, [some (.inr ⟨0, hm⟩), some (.inl ())], ?_⟩
      refine εNFA.IsPath.cons (false, .N) _ _ _ _ ?_ ?_
      · rw [EpsLFSA.toEpsNFA_step, mem_faultAutomaton_step_N_N]
        refine ⟨?_, ?_⟩
        · rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inr]; simp
        · intro e he; injection he with he'; subst he'; simp
      · apply εNFA.IsPath.singleton
        rw [EpsLFSA.toEpsNFA_step, mem_faultAutomaton_step_N_F]
        refine ⟨.inl (), rfl, ?_, by simp⟩
        rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inl]; simp
  · exact canReachFTag_F _ _ b

private lemma expBlowup_fault_reachable (m : ℕ) (hm : 0 < m) (q : Bool × VerTag) :
    IsEpsReachable (faultAutomaton (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)) q ∧
      CanReachFTag (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m) q := by
  refine ⟨?_, expBlowup_canReachFTag m hm q⟩
  have h0N : IsEpsReachable
      (faultAutomaton (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)) (false, .N) := by
    rw [← expBlowupLFSA_init m, ← LFSA.toEpsLFSA_init, ← faultAutomaton_init]
    exact isEpsReachable_init _
  have h1F : IsEpsReachable
      (faultAutomaton (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)) (true, .F) := by
    refine h0N.step (o := some (.inl ())) ?_
    rw [mem_faultAutomaton_step_N_F]
    refine ⟨.inl (), rfl, ?_, by simp⟩
    rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inl]; simp
  rcases q with ⟨b, t⟩
  cases b <;> cases t
  · exact h0N
  · refine h1F.step (o := some (.inr ⟨0, hm⟩)) ?_
    rw [mem_faultAutomaton_step_F]
    refine ⟨rfl, ?_⟩
    rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inr]; simp
  · refine h0N.step (o := some (.inr ⟨0, hm⟩)) ?_
    rw [mem_faultAutomaton_step_N_N]
    refine ⟨?_, ?_⟩
    · rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inr]; simp
    · intro e he; injection he with he'; subst he'; simp
  · exact h1F

/-- For `0 < m`, `FaultReachableState` on `expBlowupLFSA m` has cardinality `4`
(`(false, .N)`, `(true, .N)`, `(false, .F)`, and `(true, .F)`). -/
theorem expBlowupLFSA_fault_reachable_card (m : ℕ) (hm : 0 < m) :
    Nat.card (FaultReachableState (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)) = 4 := by
  let e : FaultReachableState (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m) ≃ Bool × Bool :=
    { toFun := fun s ↦ (s.1.1, verTagEquivBool s.1.2)
      invFun := fun p ↦ ⟨(p.1, verTagEquivBool.symm p.2), expBlowup_fault_reachable m hm _⟩
      left_inv := fun s ↦ by apply Subtype.ext; rcases s with ⟨⟨b, t⟩, _⟩; simp
      right_inv := fun p ↦ by rcases p with ⟨b, t⟩; simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Parity of the number of `true` entries in `v : Fin m → Bool`. -/
def expBlowupParity {m : ℕ} (v : Fin m → Bool) : Bool :=
  decide (Odd (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card)

private lemma decide_odd_succ (n : ℕ) : decide (Odd (n + 1)) = !decide (Odd n) := by
  by_cases h : Odd n
  · rw [decide_eq_false (Nat.not_odd_iff_even.mpr h.add_one), decide_eq_true h]; rfl
  · rw [decide_eq_true ((Nat.not_odd_iff_even.mp h).add_one), decide_eq_false h]; rfl

private lemma expBlowupParity_update_not {m : ℕ} (v : Fin m → Bool) (j : Fin m) :
    expBlowupParity (Function.update v j (!v j)) = !expBlowupParity v := by
  dsimp only [expBlowupParity]
  cases hj : v j with
  | false =>
    have hupd : Function.update (Function.update v j true) j false = v := by
      ext i; by_cases hij : i = j
      · subst hij; simp [hj]
      · simp [hij]
    have hcard := card_filter_update_false_of_true (Function.update v j true) j (by simp)
    rw [hupd] at hcard
    rw [Bool.not_false, ← hcard, decide_odd_succ]
  | true =>
    have hcard := card_filter_update_false_of_true v j hj
    rw [Bool.not_true, ← hcard, decide_odd_succ, Bool.not_not]

private lemma expBlowupLFSA_reachable_verifier_aux (m : ℕ) :
    ∀ (k : ℕ) (v : Fin m → Bool),
      (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card = k →
      MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)
        (expBlowupObs m) (fun i ↦ (v i, .N), (expBlowupParity v, .N))
  | 0, v, hk => by
    rw [forall_eq_false_of_filter_card_eq_zero v hk]
    have hpar : expBlowupParity v = false := by simp [expBlowupParity, hk]
    rw [hpar]
    exact multiAgentVerifierReachable_init _ _ _
  | k + 1, v, hk => by
    obtain ⟨j, hvj, hk₀⟩ := exists_update_true_of_filter_card_eq_succ v hk
    let v₀ : Fin m → Bool := Function.update v j false
    have hreach₀ := expBlowupLFSA_reachable_verifier_aux m k v₀ hk₀
    have hv_eq : v = Function.update v₀ j (!v₀ j) := by
      ext i; by_cases hij : i = j
      · subst hij; simp [v₀, hvj]
      · simp [v₀, hij]
    have hpar_eq : expBlowupParity v = !expBlowupParity v₀ := by
      rw [hv_eq, expBlowupParity_update_not]
    refine hreach₀.step (o := some (.inr j)) ?_
    refine mem_multiAgentVerifier_step_some_sync _ _ ?_
      (expBlowup_canReachFTag m (Fin.pos j) _) ?_
    · rw [mem_faultAutomaton_step_N_N]
      refine ⟨?_, ?_⟩
      · rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inr, hpar_eq]; simp
      · intro e he; injection he with he'; subst he'; simp
    · intro i
      by_cases hij : i = j
      · subst hij
        rw [expBlowupObs_inr_self, mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step,
          Option.casesOn'_some, expBlowupLFSA_step_inr]
        refine ⟨rfl, by simp [v₀, hvj], ?_⟩
        intro e he; injection he with he'; subst he'; simp
      · rw [expBlowupObs_inr_of_ne m (Ne.symm hij)]; simp [v₀, hij]

/-- Exponential reachable state-space theorem: for every Boolean configuration `v : Fin m → Bool`,
the verifier state `(fun i ↦ (v i, .N), (expBlowupParity v, .N))` is reachable in
`multiAgentVerifier` on `expBlowupLFSA m`. -/
theorem expBlowupLFSA_reachable_verifier_parity (m : ℕ) (v : Fin m → Bool) :
    MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)
      (expBlowupObs m) (fun i ↦ (v i, .N), (expBlowupParity v, .N)) :=
  expBlowupLFSA_reachable_verifier_aux m _ v rfl

/-- For every `v : Fin m → Bool`, the companion fault-tagged verifier state
`(fun i ↦ (v i, .N), (!expBlowupParity v, .F))` is also reachable in `multiAgentVerifier` on
`expBlowupLFSA m`. -/
theorem expBlowupLFSA_reachable_verifier_parity_fault (m : ℕ) (v : Fin m → Bool) :
    MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)
      (expBlowupObs m) (fun i ↦ (v i, .N), (!expBlowupParity v, .F)) := by
  cases hp : expBlowupParity v with
  | false =>
    have hreach := expBlowupLFSA_reachable_verifier_parity m v
    rw [hp] at hreach
    refine hreach.step (o := some (.inl ())) ?_
    rw [mem_multiAgentVerifier_step_some_of_forall_none _ _ (fun _ ↦ rfl)]
    refine Or.inr ⟨rfl, ?_, canReachFTag_F _ _ true⟩
    rw [mem_faultAutomaton_step_N_F]
    refine ⟨.inl (), rfl, ?_, by simp⟩
    rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inl]; simp
  | true =>
    have hne : (Finset.univ.filter (fun i : Fin m ↦ v i = true)).Nonempty := by
      rw [← Finset.card_pos]
      by_contra hzero
      have hcard0 : (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card = 0 := by omega
      simp [expBlowupParity, hcard0] at hp
    obtain ⟨j, _⟩ := hne
    let v' : Fin m → Bool := Function.update v j (!v j)
    have hp' : expBlowupParity v' = false := by
      dsimp only [v']; rw [expBlowupParity_update_not, hp]; rfl
    have hreach' := expBlowupLFSA_reachable_verifier_parity m v'
    rw [hp'] at hreach'
    have hreachF : MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
        (expBlowupFaultEvents m) (expBlowupObs m) (fun i ↦ (v' i, .N), (true, .F)) := by
      refine hreach'.step (o := some (.inl ())) ?_
      rw [mem_multiAgentVerifier_step_some_of_forall_none _ _ (fun _ ↦ rfl)]
      refine Or.inr ⟨rfl, ?_, canReachFTag_F _ _ true⟩
      rw [mem_faultAutomaton_step_N_F]
      refine ⟨.inl (), rfl, ?_, by simp⟩
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inl]; simp
    refine hreachF.step (o := some (.inr j)) ?_
    refine mem_multiAgentVerifier_step_some_sync _ _ ?_ (canReachFTag_F _ _ false) ?_
    · rw [mem_faultAutomaton_step_F]
      refine ⟨rfl, ?_⟩
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inr]; simp
    · intro i
      by_cases hij : i = j
      · subst hij
        rw [expBlowupObs_inr_self, mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step,
          Option.casesOn'_some, expBlowupLFSA_step_inr]
        refine ⟨rfl, by simp [v'], ?_⟩
        intro e he; injection he with he'; subst he'; simp
      · rw [expBlowupObs_inr_of_ne m (Ne.symm hij)]; simp [v', hij]

private lemma expBlowupLFSA_reachable_verifier_false_of_two_le_aux (m : ℕ) (hm : 2 ≤ m) :
    ∀ (k : ℕ) (v : Fin m → Bool),
      (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card = k →
      MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)
        (expBlowupObs m) (fun i ↦ (v i, .N), (false, .N))
  | 0, v, hk => by
    rw [forall_eq_false_of_filter_card_eq_zero v hk]
    exact multiAgentVerifierReachable_init _ _ _
  | k + 1, v, hk => by
    obtain ⟨j, hvj, hk₀⟩ := exists_update_true_of_filter_card_eq_succ v hk
    let v₀ : Fin m → Bool := Function.update v j false
    have hreach₀ := expBlowupLFSA_reachable_verifier_false_of_two_le_aux m hm k v₀ hk₀
    obtain ⟨j', hj'⟩ := exists_ne_of_two_le hm j
    refine hreach₀.step (o := some (.inr j')) ?_
    refine mem_multiAgentVerifier_step_some_async _ _ j (expBlowupObs_inr_of_ne m hj') ?_ ?_ rfl
      (expBlowup_canReachFTag m (by omega) (false, .N))
    · rw [mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step, Option.casesOn'_some,
        expBlowupLFSA_step_inr]
      refine ⟨rfl, by simp [v₀, hvj], ?_⟩
      intro e he; injection he with he'; subst he'; simp
    · intro i hij; simp [v₀, hij]

/-- For `2 ≤ m`, every state `(fun i ↦ (v i, .N), qF)` with `v : Fin m → Bool` and
`qF : Bool × VerTag` is reachable in `multiAgentVerifier` on `expBlowupLFSA m`. -/
theorem expBlowupLFSA_reachable_verifier_all_of_two_le (m : ℕ) (hm : 2 ≤ m)
    (v : Fin m → Bool) (qF : Bool × VerTag) :
    MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)
      (expBlowupObs m) (fun i ↦ (v i, .N), qF) := by
  have hfalse : ∀ u : Fin m → Bool,
      MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)
        (expBlowupObs m) (fun i ↦ (u i, .N), (false, .N)) :=
    fun u ↦ expBlowupLFSA_reachable_verifier_false_of_two_le_aux m hm _ u rfl
  have htrueF : ∀ u : Fin m → Bool,
      MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA (expBlowupFaultEvents m)
        (expBlowupObs m) (fun i ↦ (u i, .N), (true, .F)) := by
    intro u
    refine (hfalse u).step (o := some (.inl ())) ?_
    rw [mem_multiAgentVerifier_step_some_of_forall_none _ _ (fun _ ↦ rfl)]
    refine Or.inr ⟨rfl, ?_, canReachFTag_F _ _ true⟩
    rw [mem_faultAutomaton_step_N_F]
    refine ⟨.inl (), rfl, ?_, by simp⟩
    rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inl]; simp
  let j₀ : Fin m := ⟨0, by omega⟩
  let v' : Fin m → Bool := Function.update v j₀ (!v j₀)
  rcases qF with ⟨b, t⟩
  cases b <;> cases t
  · exact hfalse v
  · refine (htrueF v').step (o := some (.inr j₀)) ?_
    refine mem_multiAgentVerifier_step_some_sync _ _ ?_ (canReachFTag_F _ _ false) ?_
    · rw [mem_faultAutomaton_step_F]
      refine ⟨rfl, ?_⟩
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inr]; simp
    · intro i
      by_cases hij : i = j₀
      · subst hij
        rw [expBlowupObs_inr_self, mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step,
          Option.casesOn'_some, expBlowupLFSA_step_inr]
        refine ⟨rfl, by simp [v'], ?_⟩
        intro e he; injection he with he'; subst he'; simp
      · rw [expBlowupObs_inr_of_ne m (Ne.symm hij)]; simp [v', hij]
  · refine (hfalse v').step (o := some (.inr j₀)) ?_
    refine mem_multiAgentVerifier_step_some_sync _ _ ?_
      (expBlowup_canReachFTag m (by omega) (true, .N)) ?_
    · rw [mem_faultAutomaton_step_N_N]
      refine ⟨?_, ?_⟩
      · rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupLFSA_step_inr]; simp
      · intro e he; injection he with he'; subst he'; simp
    · intro i
      by_cases hij : i = j₀
      · subst hij
        rw [expBlowupObs_inr_self, mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step,
          Option.casesOn'_some, expBlowupLFSA_step_inr]
        refine ⟨rfl, by simp [v'], ?_⟩
        intro e he; injection he with he'; subst he'; simp
      · rw [expBlowupObs_inr_of_ne m (Ne.symm hij)]; simp [v', hij]
  · exact htrueF v

/-- For every `m : ℕ`, `multiAgentVerifier` on `expBlowupLFSA m` has at least `2 ^ (m + 1)`
reachable states. -/
theorem expBlowupLFSA_reachable_verifier_card_ge_two_pow_succ (m : ℕ) :
    2 ^ (m + 1) ≤
      Nat.card {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
        (expBlowupFaultEvents m) (expBlowupObs m) s} := by
  have : Finite VerTag := Finite.of_equiv Bool verTagEquivBool.symm
  let embed : (Fin m → Bool) × Bool →
      {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
        (expBlowupFaultEvents m) (expBlowupObs m) s} :=
    fun p ↦
      if hb : p.2 = false then
        ⟨(fun i ↦ (p.1 i, .N), (expBlowupParity p.1, .N)),
          expBlowupLFSA_reachable_verifier_parity m p.1⟩
      else
        ⟨(fun i ↦ (p.1 i, .N), (!expBlowupParity p.1, .F)),
          expBlowupLFSA_reachable_verifier_parity_fault m p.1⟩
  have hinj : Function.Injective embed := by
    intro p₁ p₂ h
    rcases p₁ with ⟨v₁, _ | _⟩ <;> rcases p₂ with ⟨v₂, _ | _⟩
    · simp only [embed, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
      refine Prod.ext ?_ rfl
      funext i; exact congrArg Prod.fst (congrFun h.1 i)
    · simp only [embed, ↓reduceDIte, Bool.true_eq_false, Subtype.mk.injEq, Prod.mk.injEq] at h
      cases h.2.2
    · simp only [embed, Bool.true_eq_false, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
      cases h.2.2
    · simp only [embed, Bool.true_eq_false, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h
      refine Prod.ext ?_ rfl
      funext i; exact congrArg Prod.fst (congrFun h.1 i)
  have hcard : Nat.card ((Fin m → Bool) × Bool) = 2 ^ (m + 1) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool,
      pow_succ]
  rw [← hcard]
  exact Nat.card_le_card_of_injective embed hinj

/-- Exponential reachable verifier state-space lower bound: for every `m : ℕ`,
`multiAgentVerifier` on the two-state LFSA `expBlowupLFSA m` has at least `2 ^ m` reachable
states. -/
theorem expBlowupLFSA_reachable_verifier_card_ge (m : ℕ) :
    2 ^ m ≤
      Nat.card {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
        (expBlowupFaultEvents m) (expBlowupObs m) s} :=
  le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
    (expBlowupLFSA_reachable_verifier_card_ge_two_pow_succ m)

/-- For `2 ≤ m`, `multiAgentVerifier` on `expBlowupLFSA m` reaches all `2 ^ m * 4` states of
`(Fin m → NormalReachableState) × FaultReachableState`. -/
theorem expBlowupLFSA_reachable_verifier_card_eq_of_two_le (m : ℕ) (hm : 2 ≤ m) :
    Nat.card {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
      (expBlowupFaultEvents m) (expBlowupObs m) s} = 2 ^ m * 4 := by
  have : Finite VerTag := Finite.of_equiv Bool verTagEquivBool.symm
  have hle : Nat.card {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
      (expBlowupFaultEvents m) (expBlowupObs m) s} ≤ 2 ^ m * 4 := by
    have hupper := multiAgentVerifier_reachable_natCard_le (expBlowupLFSA m).toEpsLFSA
      (expBlowupFaultEvents m) (expBlowupObs m)
      (expBlowup_canReachFTag m (by omega) ((expBlowupLFSA m).toEpsLFSA.init, .N))
    rwa [expBlowupLFSA_normal_reachable_card m (by omega),
      expBlowupLFSA_fault_reachable_card m (by omega)] at hupper
  have hge : 2 ^ m * 4 ≤ Nat.card {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
      (expBlowupFaultEvents m) (expBlowupObs m) s} := by
    let embed : (Fin m → Bool) × (Bool × Bool) →
        {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
          (expBlowupFaultEvents m) (expBlowupObs m) s} :=
      fun p ↦
        ⟨(fun i ↦ (p.1 i, .N), (p.2.1, verTagEquivBool.symm p.2.2)),
          expBlowupLFSA_reachable_verifier_all_of_two_le m hm p.1
            (p.2.1, verTagEquivBool.symm p.2.2)⟩
    have hinj : Function.Injective embed := by
      intro p₁ p₂ h
      simp only [embed, Subtype.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2a, h2b⟩
      apply Prod.ext
      · funext i; exact congrArg Prod.fst (congrFun h1 i)
      · exact Prod.ext h2a (verTagEquivBool.symm.injective h2b)
    have hcard : Nat.card ((Fin m → Bool) × (Bool × Bool)) = 2 ^ m * 4 := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
        Fintype.card_bool]
    rw [← hcard]
    exact Nat.card_le_card_of_injective embed hinj
  exact Nat.le_antisymm hle hge

/-- For `2 ≤ m`, `multiAgentVerifier` on `expBlowupLFSA m` has at least `2 ^ m * 4` reachable
states. -/
theorem expBlowupLFSA_reachable_verifier_card_ge_four_mul (m : ℕ) (hm : 2 ≤ m) :
    2 ^ m * 4 ≤
      Nat.card {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
        (expBlowupFaultEvents m) (expBlowupObs m) s} :=
  le_of_eq (expBlowupLFSA_reachable_verifier_card_eq_of_two_le m hm).symm

/-! ### Per-Agent Unobservably Divergence-Free Variant (`expBlowupDivFreeLFSA`) -/

/-- Two-state deterministic LFSA over `(Unit ⊕ Unit) ⊕ Fin m` that is deadlock-free for all
`m : ℕ` and divergence-free with respect to every individual agent `i`'s unobservable events:
`.inl (.inl ())` is an unobservable fault transition `false → true`, `.inl (.inr ())` is a
globally observable reset transition `true → false`, and `.inr j` (`j : Fin m`) is a transition
`false → true` observed exclusively by agent `j`. -/
def expBlowupDivFreeLFSA (m : ℕ) : LFSA ((Unit ⊕ Unit) ⊕ Fin m) Bool where
  init := false
  step b e :=
    match e with
    | .inl (.inl ()) => if b = false then {true} else ∅
    | .inl (.inr ()) => if b = true then {false} else ∅
    | .inr _ => if b = false then {true} else ∅

/-- Fault event set `{.inl (.inl ())}` of `expBlowupDivFreeLFSA m`. -/
def expBlowupDivFreeFaultEvents (m : ℕ) : Set ((Unit ⊕ Unit) ⊕ Fin m) := {.inl (.inl ())}

/-- Partial observation map of agent `i : Fin m` on `expBlowupDivFreeLFSA m`: the reset event
`.inl (.inr ())` is observed by all agents (`some (.inr ())`), `.inr j` is observed only by agent
`j = i` (`some (.inl ())`), and `.inl (.inl ())` is unobservable to all agents. -/
def expBlowupDivFreeObs (m : ℕ) (i : Fin m) : (Unit ⊕ Unit) ⊕ Fin m → Option (Unit ⊕ Unit)
  | .inl (.inl ()) => none
  | .inl (.inr ()) => some (.inr ())
  | .inr j => if j = i then some (.inl ()) else none

@[simp]
lemma expBlowupDivFreeLFSA_init (m : ℕ) : (expBlowupDivFreeLFSA m).init = false := rfl

@[simp]
lemma expBlowupDivFreeLFSA_step_fault (m : ℕ) (b : Bool) :
    (expBlowupDivFreeLFSA m).step b (.inl (.inl ())) = if b = false then {true} else ∅ := rfl

@[simp]
lemma expBlowupDivFreeLFSA_step_reset (m : ℕ) (b : Bool) :
    (expBlowupDivFreeLFSA m).step b (.inl (.inr ())) = if b = true then {false} else ∅ := rfl

@[simp]
lemma expBlowupDivFreeLFSA_step_agent (m : ℕ) (b : Bool) (j : Fin m) :
    (expBlowupDivFreeLFSA m).step b (.inr j) = if b = false then {true} else ∅ := rfl

@[simp]
lemma expBlowupDivFreeObs_fault (m : ℕ) (i : Fin m) :
    expBlowupDivFreeObs m i (.inl (.inl ())) = none := rfl

@[simp]
lemma expBlowupDivFreeObs_reset (m : ℕ) (i : Fin m) :
    expBlowupDivFreeObs m i (.inl (.inr ())) = some (.inr ()) := rfl

@[simp]
lemma expBlowupDivFreeObs_agent (m : ℕ) (i j : Fin m) :
    expBlowupDivFreeObs m i (.inr j) = if j = i then some (.inl ()) else none := rfl

/-- `expBlowupDivFreeLFSA m` is deterministic for every `m : ℕ`. -/
theorem expBlowupDivFreeLFSA_isDeterministic (m : ℕ) :
    (expBlowupDivFreeLFSA m).IsDeterministic := by
  rw [LFSA.isDeterministic_iff]
  intro b e y₁ y₂ h₁ h₂
  rcases e with (u | u) | j
  · cases u
    cases b <;> simp only [expBlowupDivFreeLFSA_step_fault, Bool.true_eq_false, ↓reduceIte,
      Set.mem_singleton_iff, Set.mem_empty_iff_false] at h₁ h₂
    · rw [h₁, h₂]
  · cases u
    cases b <;> simp only [expBlowupDivFreeLFSA_step_reset, Bool.false_eq_true, ↓reduceIte,
      Set.mem_singleton_iff, Set.mem_empty_iff_false] at h₁ h₂
    · rw [h₁, h₂]
  · cases b <;> simp only [expBlowupDivFreeLFSA_step_agent, Bool.true_eq_false, ↓reduceIte,
      Set.mem_singleton_iff, Set.mem_empty_iff_false] at h₁ h₂
    · rw [h₁, h₂]

/-- `expBlowupDivFreeLFSA m` is deadlock-free (live) for every `m : ℕ`. -/
theorem expBlowupDivFreeLFSA_isDeadlockFree (m : ℕ) :
    (expBlowupDivFreeLFSA m).IsDeadlockFree := by
  rw [LFSA.isDeadlockFree_iff]
  intro w b _
  cases b with
  | false => exact ⟨.inl (.inl ()), true, by simp⟩
  | true => exact ⟨.inl (.inr ()), false, by simp⟩

/-- `expBlowupDivFreeLFSA m` is divergence-free with respect to every individual agent `i`'s
unobservable events `{e | expBlowupDivFreeObs m i e = none}`. -/
theorem expBlowupDivFreeLFSA_isDivergenceFree_agent (m : ℕ) (i : Fin m) :
    (expBlowupDivFreeLFSA m).IsDivergenceFree {e | expBlowupDivFreeObs m i e = none} := by
  rw [LFSA.isDivergenceFree_def]
  intro b _ u hu hunobs hloop
  have hstep_true : ∀ e : (Unit ⊕ Unit) ⊕ Fin m,
      expBlowupDivFreeObs m i e = none → (expBlowupDivFreeLFSA m).step true e = ∅ := by
    intro e he
    rcases e with (u₀ | u₀) | j
    · cases u₀; simp
    · cases u₀; simp at he
    · simp
  cases u with
  | nil => exact hu rfl
  | cons e u' =>
    have he : expBlowupDivFreeObs m i e = none := hunobs e (List.mem_cons_self ..)
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, LFSA.toNFA_step] at hloop
    cases b with
    | true =>
      rw [hstep_true e he, nfa_evalFrom_empty] at hloop; exact hloop
    | false =>
      have hfalse_sub : (expBlowupDivFreeLFSA m).step false e ⊆ {true} := by
        rcases e with (u₀ | u₀) | j
        · cases u₀; simp
        · cases u₀; simp
        · simp
      have hloop' := nfa_evalFrom_mono (expBlowupDivFreeLFSA m).toNFA hfalse_sub u' hloop
      cases u' with
      | nil =>
        rw [NFA.evalFrom_nil, Set.mem_singleton_iff] at hloop'; cases hloop'
      | cons e₂ u'' =>
        have he₂ : expBlowupDivFreeObs m i e₂ = none :=
          hunobs e₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [NFA.evalFrom_cons, NFA.stepSet_singleton, LFSA.toNFA_step, hstep_true e₂ he₂,
          nfa_evalFrom_empty] at hloop'
        exact hloop'

/-- `expBlowupDivFreeLFSA m` is also divergence-free with respect to globally unobservable events
`{e | ∀ i : Fin m, expBlowupDivFreeObs m i e = none}` whenever `0 < m`. -/
theorem expBlowupDivFreeLFSA_isDivergenceFree_global (m : ℕ) (hm : 0 < m) :
    (expBlowupDivFreeLFSA m).IsDivergenceFree
      {e | ∀ i : Fin m, expBlowupDivFreeObs m i e = none} := by
  intro b hb u hu hunobs hloop
  exact expBlowupDivFreeLFSA_isDivergenceFree_agent m ⟨0, hm⟩ b hb u hu
    (fun e he ↦ hunobs e he ⟨0, hm⟩) hloop

private lemma expBlowupDivFree_normal_reachable_iff (m : ℕ) (hm : 0 < m) (q : Bool × VerTag) :
    IsEpsReachable
      (normalAutomaton (expBlowupDivFreeLFSA m).toEpsLFSA (expBlowupDivFreeFaultEvents m)) q ↔
      q.2 = .N := by
  constructor
  · apply IsEpsReachable.induction
      (normalAutomaton (expBlowupDivFreeLFSA m).toEpsLFSA (expBlowupDivFreeFaultEvents m))
      (P := fun s : Bool × VerTag ↦ s.2 = .N)
    · rw [normalAutomaton_init]
    · intro s s' o hs hstep
      rcases s with ⟨b, _ | _⟩
      · rw [mem_normalAutomaton_step_N] at hstep; exact hstep.1
      · rw [normalAutomaton_step_F] at hstep; exact absurd hstep (Set.notMem_empty _)
  · intro htag
    rcases q with ⟨b, _ | _⟩
    · have hinit : IsEpsReachable
          (normalAutomaton (expBlowupDivFreeLFSA m).toEpsLFSA
            (expBlowupDivFreeFaultEvents m)) (false, .N) := by
        rw [← expBlowupDivFreeLFSA_init m, ← LFSA.toEpsLFSA_init, ← normalAutomaton_init]
        exact isEpsReachable_init _
      cases b with
      | false => exact hinit
      | true =>
        refine hinit.step (o := some (.inr ⟨0, hm⟩)) ?_
        rw [mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step, Option.casesOn'_some,
          expBlowupDivFreeLFSA_step_agent]
        refine ⟨rfl, by simp, ?_⟩
        intro e he; injection he with he'; subst he'; simp [expBlowupDivFreeFaultEvents]
    · cases htag

/-- For `0 < m`, `NormalReachableState` on `expBlowupDivFreeLFSA m` has cardinality `2`. -/
theorem expBlowupDivFreeLFSA_normal_reachable_card (m : ℕ) (hm : 0 < m) :
    Nat.card (NormalReachableState (expBlowupDivFreeLFSA m).toEpsLFSA
      (expBlowupDivFreeFaultEvents m)) = 2 := by
  let e : NormalReachableState (expBlowupDivFreeLFSA m).toEpsLFSA
      (expBlowupDivFreeFaultEvents m) ≃ Bool :=
    { toFun := fun s ↦ s.1.1
      invFun := fun b ↦ ⟨(b, .N), (expBlowupDivFree_normal_reachable_iff m hm (b, .N)).mpr rfl⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; rcases s with ⟨⟨b, t⟩, hs⟩
        have ht : t = .N := (expBlowupDivFree_normal_reachable_iff m hm (b, t)).mp hs
        subst ht; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma expBlowupDivFree_canReachFTag (m : ℕ) (q : Bool × VerTag) :
    CanReachFTag (expBlowupDivFreeLFSA m).toEpsLFSA (expBlowupDivFreeFaultEvents m) q := by
  rcases q with ⟨b, _ | _⟩
  · cases b with
    | false =>
      refine ⟨true, [some (.inl (.inl ()))], ?_⟩
      apply εNFA.IsPath.singleton
      rw [EpsLFSA.toEpsNFA_step, mem_faultAutomaton_step_N_F]
      refine ⟨.inl (.inl ()), rfl, ?_, by simp [expBlowupDivFreeFaultEvents]⟩
      rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_fault]; simp
    | true =>
      refine ⟨true, [some (.inl (.inr ())), some (.inl (.inl ()))], ?_⟩
      refine εNFA.IsPath.cons (false, .N) _ _ _ _ ?_ ?_
      · rw [EpsLFSA.toEpsNFA_step, mem_faultAutomaton_step_N_N]
        refine ⟨?_, ?_⟩
        · rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_reset]; simp
        · intro e he; injection he with he'; subst he'; simp [expBlowupDivFreeFaultEvents]
      · apply εNFA.IsPath.singleton
        rw [EpsLFSA.toEpsNFA_step, mem_faultAutomaton_step_N_F]
        refine ⟨.inl (.inl ()), rfl, ?_, by simp [expBlowupDivFreeFaultEvents]⟩
        rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_fault]; simp
  · exact canReachFTag_F _ _ b

private lemma expBlowupDivFree_fault_reachable (m : ℕ) (hm : 0 < m) (q : Bool × VerTag) :
    IsEpsReachable
      (faultAutomaton (expBlowupDivFreeLFSA m).toEpsLFSA (expBlowupDivFreeFaultEvents m)) q ∧
      CanReachFTag (expBlowupDivFreeLFSA m).toEpsLFSA (expBlowupDivFreeFaultEvents m) q := by
  refine ⟨?_, expBlowupDivFree_canReachFTag m q⟩
  have h0N : IsEpsReachable
      (faultAutomaton (expBlowupDivFreeLFSA m).toEpsLFSA (expBlowupDivFreeFaultEvents m))
      (false, .N) := by
    rw [← expBlowupDivFreeLFSA_init m, ← LFSA.toEpsLFSA_init, ← faultAutomaton_init]
    exact isEpsReachable_init _
  have h1F : IsEpsReachable
      (faultAutomaton (expBlowupDivFreeLFSA m).toEpsLFSA (expBlowupDivFreeFaultEvents m))
      (true, .F) := by
    refine h0N.step (o := some (.inl (.inl ()))) ?_
    rw [mem_faultAutomaton_step_N_F]
    refine ⟨.inl (.inl ()), rfl, ?_, by simp [expBlowupDivFreeFaultEvents]⟩
    rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_fault]; simp
  rcases q with ⟨b, t⟩
  cases b <;> cases t
  · exact h0N
  · refine h1F.step (o := some (.inl (.inr ()))) ?_
    rw [mem_faultAutomaton_step_F]
    refine ⟨rfl, ?_⟩
    rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_reset]; simp
  · refine h0N.step (o := some (.inr ⟨0, hm⟩)) ?_
    rw [mem_faultAutomaton_step_N_N]
    refine ⟨?_, ?_⟩
    · rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_agent]; simp
    · intro e he; injection he with he'; subst he'; simp [expBlowupDivFreeFaultEvents]
  · exact h1F

/-- For `0 < m`, `FaultReachableState` on `expBlowupDivFreeLFSA m` has cardinality `4`. -/
theorem expBlowupDivFreeLFSA_fault_reachable_card (m : ℕ) (hm : 0 < m) :
    Nat.card (FaultReachableState (expBlowupDivFreeLFSA m).toEpsLFSA
      (expBlowupDivFreeFaultEvents m)) = 4 := by
  let e : FaultReachableState (expBlowupDivFreeLFSA m).toEpsLFSA
      (expBlowupDivFreeFaultEvents m) ≃ Bool × Bool :=
    { toFun := fun s ↦ (s.1.1, verTagEquivBool s.1.2)
      invFun := fun p ↦ ⟨(p.1, verTagEquivBool.symm p.2), expBlowupDivFree_fault_reachable m hm _⟩
      left_inv := fun s ↦ by apply Subtype.ext; rcases s with ⟨⟨b, t⟩, _⟩; simp
      right_inv := fun p ↦ by rcases p with ⟨b, t⟩; simp }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma expBlowupDivFreeLFSA_reachable_verifier_false_aux (m : ℕ) (hm : 2 ≤ m) :
    ∀ (k : ℕ) (v : Fin m → Bool),
      (Finset.univ.filter (fun i : Fin m ↦ v i = true)).card = k →
      MultiAgentVerifierReachable (expBlowupDivFreeLFSA m).toEpsLFSA
        (expBlowupDivFreeFaultEvents m) (expBlowupDivFreeObs m)
        (fun i ↦ (v i, .N), (false, .N))
  | 0, v, hk => by
    rw [forall_eq_false_of_filter_card_eq_zero v hk]
    exact multiAgentVerifierReachable_init _ _ _
  | k + 1, v, hk => by
    obtain ⟨j, hvj, hk₀⟩ := exists_update_true_of_filter_card_eq_succ v hk
    let v₀ : Fin m → Bool := Function.update v j false
    have hreach₀ := expBlowupDivFreeLFSA_reachable_verifier_false_aux m hm k v₀ hk₀
    obtain ⟨j', hj'⟩ := exists_ne_of_two_le hm j
    refine hreach₀.step (o := some (.inr j')) ?_
    refine mem_multiAgentVerifier_step_some_async _ _ j (by simp [expBlowupDivFreeObs, hj'])
      ?_ ?_ rfl (expBlowupDivFree_canReachFTag m (false, .N))
    · rw [mem_normalAutomaton_step_N, LFSA.toEpsLFSA_step, Option.casesOn'_some,
        expBlowupDivFreeLFSA_step_agent]
      refine ⟨rfl, by simp [v₀, hvj], ?_⟩
      intro e he; injection he with he'; subst he'; simp [expBlowupDivFreeFaultEvents]
    · intro i hij; simp [v₀, hij]

/-- Exponential reachable verifier state-space lower bound for the per-agent unobservably
divergence-free LFSA `expBlowupDivFreeLFSA m`: for every `m : ℕ`, `multiAgentVerifier` has at
least `2 ^ m` reachable states. -/
theorem expBlowupDivFreeLFSA_reachable_verifier_card_ge (m : ℕ) :
    2 ^ m ≤
      Nat.card {s // MultiAgentVerifierReachable (expBlowupDivFreeLFSA m).toEpsLFSA
        (expBlowupDivFreeFaultEvents m) (expBlowupDivFreeObs m) s} := by
  have : Finite VerTag := Finite.of_equiv Bool verTagEquivBool.symm
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · have hm_eq : m = 0 := by omega
    subst hm_eq
    have : Nonempty {s // MultiAgentVerifierReachable (expBlowupDivFreeLFSA 0).toEpsLFSA
        (expBlowupDivFreeFaultEvents 0) (expBlowupDivFreeObs 0) s} :=
      ⟨⟨_, multiAgentVerifierReachable_init _ _ _⟩⟩
    exact Nat.card_pos
  · let embed : Bool →
        {s // MultiAgentVerifierReachable (expBlowupDivFreeLFSA 1).toEpsLFSA
          (expBlowupDivFreeFaultEvents 1) (expBlowupDivFreeObs 1) s} :=
      fun b ↦
        if hb : b = false then
          ⟨(fun _ ↦ (false, .N), (false, .N)), multiAgentVerifierReachable_init _ _ _⟩
        else
          ⟨(fun _ ↦ (true, .N), (true, .N)), by
            refine (multiAgentVerifierReachable_init (expBlowupDivFreeLFSA 1).toEpsLFSA
              (expBlowupDivFreeFaultEvents 1) (expBlowupDivFreeObs 1)).step
              (o := some (.inr 0)) ?_
            refine mem_multiAgentVerifier_step_some_sync _ _ ?_
              (expBlowupDivFree_canReachFTag 1 (true, .N)) ?_
            · rw [mem_faultAutomaton_step_N_N]
              refine ⟨?_, ?_⟩
              · rw [LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_agent]
                simp
              · intro e he; injection he with he'; subst he'; simp [expBlowupDivFreeFaultEvents]
            · intro i
              rw [Fin.eq_zero i, expBlowupDivFreeObs_agent, mem_normalAutomaton_step_N,
                LFSA.toEpsLFSA_step, Option.casesOn'_some, expBlowupDivFreeLFSA_step_agent]
              simp only [↓reduceIte, true_and]
              refine ⟨rfl, ?_⟩
              intro e he; injection he with he'; subst he'; simp [expBlowupDivFreeFaultEvents]⟩
    have hinj : Function.Injective embed := by
      intro b₁ b₂ h
      cases b₁ <;> cases b₂
      · rfl
      · simp only [embed, ↓reduceDIte, Bool.true_eq_false] at h
        have h0 := congrArg (fun s ↦ (s.1.1 ⟨0, Nat.zero_lt_one⟩).1) h
        cases h0
      · simp only [embed, Bool.true_eq_false, ↓reduceDIte] at h
        have h0 := congrArg (fun s ↦ (s.1.1 ⟨0, Nat.zero_lt_one⟩).1) h
        cases h0
      · rfl
    have hcard : Nat.card Bool = 2 ^ 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_bool, pow_one]
    rw [← hcard]
    exact Nat.card_le_card_of_injective embed hinj
  · have hm : 2 ≤ m := by omega
    let embed : (Fin m → Bool) →
        {s // MultiAgentVerifierReachable (expBlowupDivFreeLFSA m).toEpsLFSA
          (expBlowupDivFreeFaultEvents m) (expBlowupDivFreeObs m) s} :=
      fun v ↦
        ⟨(fun i ↦ (v i, .N), (false, .N)),
          expBlowupDivFreeLFSA_reachable_verifier_false_aux m hm _ v rfl⟩
    have hinj : Function.Injective embed := by
      intro v₁ v₂ h
      simp only [embed, Subtype.mk.injEq, Prod.mk.injEq] at h
      funext i; exact congrArg Prod.fst (congrFun h.1 i)
    have hcard : Nat.card (Fin m → Bool) = 2 ^ m := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [← hcard]
    exact Nat.card_le_card_of_injective embed hinj

end Papers.arxiv_2606_07701
