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
public import Papers.arxiv_2606_07701.MultiAgentVerifier
public import PaperLib.Computability.Automata.Diagnosability.PSPACEHardness

/-!
# Main Results of *A Remark on Diagnosability Verification* (`arXiv:2606.07701v1`)

This module unifies the main mathematical results formalized from Kuize Zhang, *A remark on
diagnosability verification* (`arXiv:2606.07701v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Failure of Verifier-Based Diagnosability Without Deadlock- and Divergence-Freeness**
   (`remark1_verifier_fails_without_deadlock_and_divergence_freeness`):
   Refutes Quote `(A)` of Moreira, Jesus, and Basilio (2011) by exhibiting the three-state
   deterministic LFSA `fig1LFSA` (Figure 1), which is neither deadlock-free nor divergence-free,
   is `{f}`-diagnosable and single-agent co-diagnosable, yet produces a verifier parallel
   composition `G_N || G_F` (Figure 3) satisfying Condition `(C)`.
2. **Failure of Dead-State Unobservable Self-Loop Completions and Qiu–Kumar Co-Diagnosability**
   (`remark2_unobservable_event_self_loop_alters_diagnosability`,
   `remark2_silent_eps_self_loop_preserves_diagnosability_but_verifier_still_fails`,
   `remark2_qiu_kumar_comparison`):
   Refutes Quote `(B)` by proving that adding an unobservable event self-loop `u` at the dead
   state `x₁` yields a deadlock-free LFSA `fig1WithUnobsLoop` that is no longer `{f}`-diagnosable,
   whereas adding a silent `ε`-self-loop (`fig1WithEpsLoop`, Figures 4 and 5) preserves
   `{f}`-diagnosability while `G_N || G_F'` still satisfies Condition `(C)`. Also proves that
   Qiu–Kumar (2006) co-diagnosability is strictly stronger than Moreira–Jesus–Basilio
   co-diagnosability and is invariant under adding unobservable non-fault self-loops at dead
   states.
3. **Exponential Multi-Agent Verifier State Space and $\mathrm{PSPACE}$-Hardness**
   (`remark3_multiAgent_verifier_exponential_lower_bound`,
   `remark3_coDiagnosability_isUniversalPSPACEHard`,
   `remark3_no_polytime_coDiagnosability_unless_PEqPSPACE`):
   Establishes a `≥ 2 ^ m` reachable state lower bound for the `m`-agent verifier
   `G_{N,1} || ... || G_{N,m} || G_F` on deterministic, deadlock-free, and divergence-free
   two-state LFSAs, proves universal $\mathrm{PSPACE}$-hardness of decentralized co-diagnosability
   (even restricted to deadlock-free and divergence-free LFSAs), and deduces that no
   polynomial-time verification algorithm exists unless $\mathrm{P} = \mathrm{PSPACE}$.

## Main declarations

- `remark1_single_agent_coDiagnosability_reduces_to_diagnosability`
- `remark1_verifier_fails_without_deadlock_and_divergence_freeness`
- `remark2_unobservable_event_self_loop_alters_diagnosability`
- `remark2_silent_eps_self_loop_preserves_diagnosability_but_verifier_still_fails`
- `remark2_qiu_kumar_comparison`
- `remark3_multiAgent_verifier_exponential_lower_bound`
- `remark3_coDiagnosability_isUniversalPSPACEHard`
- `remark3_no_polytime_coDiagnosability_unless_PEqPSPACE`
- `zhang_2026_remark_on_diagnosability_verification`

## Source correspondence

- `ArXiv.tex` (`arXiv:2606.07701v1`):
  - Abstract item 1, Equations `(A)` and `(C)`, and Figures 1–3 (`lines 387–388`, `400–411`,
    `447–581`):
    `remark1_single_agent_coDiagnosability_reduces_to_diagnosability`,
    `remark1_verifier_fails_without_deadlock_and_divergence_freeness`.
  - Abstract item 2, Equation `(B)`, Figures 4–5, and
    Qiu–Kumar comparison (`lines 388–389`, `414–426`, `583–650`):
    `remark2_unobservable_event_self_loop_alters_diagnosability`,
    `remark2_silent_eps_self_loop_preserves_diagnosability_but_verifier_still_fails`,
    `remark2_qiu_kumar_comparison`.
  - Abstract item 3, multi-agent parallel composition `G_{N,1} || G_{N,2} || G_F`, and
    $\mathrm{PSPACE}$-hardness (`lines 389–390`, `459–463`, `653–657`):
    `remark3_multiAgent_verifier_exponential_lower_bound`,
    `remark3_coDiagnosability_isUniversalPSPACEHard`,
    `remark3_no_polytime_coDiagnosability_unless_PEqPSPACE`.
  - Full paper summary: `zhang_2026_remark_on_diagnosability_verification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_07701

open Diagnosability

/-! ### Remark 1: Failure of Verifier-Based Verification Without Liveness or Divergence-Freeness -/

/-- Diagnosability is the single-agent (`m = 1`, `Σ_{o1} = Σ_o`) specialization of decentralized
co-diagnosability (`arXiv:2606.07701v1`, lines 388 and 482–483). -/
theorem remark1_single_agent_coDiagnosability_reduces_to_diagnosability
    {E O : Type*} (L : Set (List E)) (faultEvents : Set E) (obs : E → Option O) :
    IsCoDiagnosable (m := 1) L faultEvents (fun _ ↦ obs) ↔
      IsDiagnosable L faultEvents obs :=
  isCoDiagnosable_one_iff L faultEvents (fun _ ↦ obs)

/-- **Remark 1 (Refutation of Quote `(A)`)**:
There exists a deterministic labeled finite-state automaton (`fig1LFSA`, Figure 1) that is neither
deadlock-free nor divergence-free, is `{f}`-diagnosable and single-agent co-diagnosable, yet
whose Moreira–Jesus–Basilio verifier `G_N || G_F` (Figure 3) satisfies Condition `(C)`.
Consequently, Condition `(C)` does not characterize non-(co-)diagnosability when deadlock-freeness
or divergence-freeness fails. -/
theorem remark1_verifier_fails_without_deadlock_and_divergence_freeness :
    ∃ (E O X : Type) (_ : Fintype E) (_ : Fintype X)
      (G : LFSA E X) (faultEvents : Set E) (obs : E → Option O),
      G.IsDeterministic ∧
      ¬ G.IsDeadlockFree ∧
      ¬ G.IsDivergenceFree {e | obs e = none} ∧
      IsDiagnosable G.language faultEvents obs ∧
      IsCoDiagnosable (m := 1) G.language faultEvents (fun _ ↦ obs) ∧
      satisfiesConditionC G.toEpsLFSA faultEvents obs :=
  ⟨Fig1Event, Unit, Fin 3,
    Fintype.ofEquiv Bool
      ⟨fun b ↦ if b then .f else .u, fun e ↦ match e with | .f => true | .u => false,
        fun b ↦ by cases b <;> rfl, fun e ↦ by cases e <;> rfl⟩,
    inferInstance,
    fig1LFSA, fig1FaultEvents, fig1Obs,
    fig1LFSA_isDeterministic,
    fig1LFSA_not_deadlockFree,
    fig1LFSA_not_divergenceFree_unobs,
    fig1LFSA_isDiagnosable,
    fig1LFSA_isCoDiagnosable_one,
    fig1_satisfiesConditionC⟩

/-! ### Remark 2: Failure of Dead-State Self-Loop Completions and Qiu–Kumar Co-Diagnosability -/

/-- **Remark 2a (Refutation of Quote `(B)`)**:
Adding an unobservable event self-loop `u` at the dead state `x₁` of `fig1LFSA` yields a
deadlock-free LFSA `fig1WithUnobsLoop` that is no longer `{f}`-diagnosable or single-agent
co-diagnosable, demonstrating that dead-state unobservable event self-loops do not preserve
diagnosability. -/
theorem remark2_unobservable_event_self_loop_alters_diagnosability :
    IsDiagnosable fig1LFSA.language fig1FaultEvents fig1Obs ∧
    fig1WithUnobsLoop.IsDeadlockFree ∧
    ¬ IsDiagnosable fig1WithUnobsLoop.language fig1FaultEvents fig1Obs ∧
    ¬ IsCoDiagnosable (m := 1) fig1WithUnobsLoop.language fig1FaultEvents (fun _ ↦ fig1Obs) :=
  ⟨fig1LFSA_isDiagnosable,
    fig1WithUnobsLoop_isDeadlockFree,
    fig1WithUnobsLoop_not_isDiagnosable,
    fig1WithUnobsLoop_not_isCoDiagnosable_one⟩

/-- **Remark 2b (Silent `ε`-Self-Loop Variant, Figures 4 and 5, lines 639–643)**:
Adding a silent empty-string self-loop `none` (`ε`) at the dead state `x₁` (`fig1WithEpsLoop`)
preserves the trace language and `{f}`-diagnosability (and single-agent co-diagnosability), yet
the verifier parallel composition `G_N || G_F'` (Figure 5) still satisfies Condition `(C)`. -/
theorem remark2_silent_eps_self_loop_preserves_diagnosability_but_verifier_still_fails :
    fig1WithEpsLoop.language = fig1LFSA.language ∧
    IsDiagnosable fig1WithEpsLoop.language fig1FaultEvents fig1Obs ∧
    IsCoDiagnosable (m := 1) fig1WithEpsLoop.language fig1FaultEvents (fun _ ↦ fig1Obs) ∧
    satisfiesConditionC fig1WithEpsLoop fig1FaultEvents fig1Obs :=
  ⟨fig1WithEpsLoop_language_eq,
    fig1WithEpsLoop_isDiagnosable,
    fig1WithEpsLoop_isCoDiagnosable_one,
    fig1WithEpsLoop_satisfiesConditionC⟩

/-- **Remark 2c (Comparison with Qiu–Kumar Co-Diagnosability, lines 646–650)**:
Qiu–Kumar (2006) co-diagnosability is strictly stronger than Moreira–Jesus–Basilio
co-diagnosability (being violated on `fig1LFSA` at its dead state `x₁`) and is invariant under
adding unobservable non-fault self-loops at every dead state. -/
theorem remark2_qiu_kumar_comparison :
    (∀ {E O X : Type*} {m : ℕ} (G : LFSA E X) (faultEvents : Set E)
        (obs : Fin m → E → Option O),
      IsQiuKumarCoDiagnosable G faultEvents obs →
        IsCoDiagnosable G.language faultEvents obs) ∧
    (IsCoDiagnosable (m := 1) fig1LFSA.language fig1FaultEvents (fun _ ↦ fig1Obs) ∧
      ¬ IsQiuKumarCoDiagnosable (m := 1) fig1LFSA fig1FaultEvents (fun _ ↦ fig1Obs)) ∧
    (∀ {E O X : Type*} {m : ℕ} (G : LFSA E X) (faultEvents : Set E)
        (obs : Fin m → E → Option O) (u : E),
      u ∉ faultEvents → (∀ i : Fin m, obs i u = none) →
        (IsQiuKumarCoDiagnosable (G.addDeadStateLoops u) faultEvents obs ↔
          IsQiuKumarCoDiagnosable G faultEvents obs)) :=
  ⟨fun _ _ _ h ↦ h.isCoDiagnosable,
    exists_isCoDiagnosable_not_isQiuKumarCoDiagnosable,
    fun G faultEvents obs u hu_fault hu_obs ↦
      isQiuKumarCoDiagnosable_addDeadStateLoops_iff G faultEvents obs u hu_fault hu_obs⟩

/-! ### Remark 3: Exponential Multi-Agent Verifier Blowup and PSPACE-Hardness -/

/-- **Remark 3a (Exponential Reachable State Space of `G_{N,1} || ... || G_{N,m} || G_F`)**:
For every positive number of agents `m : ℕ`, there exist deterministic, deadlock-free, and
divergence-free two-state LFSAs (`expBlowupLFSA m` and the per-agent unobservably divergence-free
family `expBlowupDivFreeLFSA m`) whose `m`-agent verifier parallel composition has at least
`2 ^ m` reachable states. -/
theorem remark3_multiAgent_verifier_exponential_lower_bound (m : ℕ) (hm : 0 < m) :
    (expBlowupLFSA m).IsDeterministic ∧
    (expBlowupLFSA m).IsDeadlockFree ∧
    (expBlowupLFSA m).IsDivergenceFree {e | ∀ i : Fin m, expBlowupObs m i e = none} ∧
    2 ^ m ≤ Nat.card {s // MultiAgentVerifierReachable (expBlowupLFSA m).toEpsLFSA
      (expBlowupFaultEvents m) (expBlowupObs m) s} ∧
    (expBlowupDivFreeLFSA m).IsDeterministic ∧
    (expBlowupDivFreeLFSA m).IsDeadlockFree ∧
    (expBlowupDivFreeLFSA m).IsDivergenceFree
      {e | ∀ i : Fin m, expBlowupDivFreeObs m i e = none} ∧
    (∀ i : Fin m,
      (expBlowupDivFreeLFSA m).IsDivergenceFree {e | expBlowupDivFreeObs m i e = none}) ∧
    2 ^ m ≤ Nat.card {s // MultiAgentVerifierReachable (expBlowupDivFreeLFSA m).toEpsLFSA
      (expBlowupDivFreeFaultEvents m) (expBlowupDivFreeObs m) s} :=
  ⟨expBlowupLFSA_isDeterministic m,
    expBlowupLFSA_isDeadlockFree m hm,
    expBlowupLFSA_isDivergenceFree m,
    expBlowupLFSA_reachable_verifier_card_ge m,
    expBlowupDivFreeLFSA_isDeterministic m,
    expBlowupDivFreeLFSA_isDeadlockFree m,
    expBlowupDivFreeLFSA_isDivergenceFree_global m hm,
    fun i ↦ expBlowupDivFreeLFSA_isDivergenceFree_agent m i,
    expBlowupDivFreeLFSA_reachable_verifier_card_ge m⟩

/-- **Remark 3b (Universal $\mathrm{PSPACE}$-Hardness of Decentralized Co-Diagnosability)**:
Both deadlock-free, divergence-free decentralized co-diagnosability
(`deadlockDivergenceFreeCoDiagnosableLanguage`) and general decentralized co-diagnosability
(`coDiagnosableLanguage`) are universally $\mathrm{PSPACE}$-hard across all finite-alphabet
encodings. -/
theorem remark3_coDiagnosability_isUniversalPSPACEHard :
    Computability.IsUniversalPSPACEHard FinCoDiagInstance.encode
      deadlockDivergenceFreeCoDiagnosableLanguage ∧
    Computability.IsUniversalPSPACEHard FinCoDiagInstance.encode coDiagnosableLanguage :=
  ⟨isUniversalPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage,
    isUniversalPSPACEHard_coDiagnosableLanguage⟩

/-- **Remark 3c (No Polynomial-Time Verification Unless $\mathrm{P} = \mathrm{PSPACE}$)**:
Assuming $\mathrm{P} \neq \mathrm{PSPACE}$ (`¬ Computability.PEqPSPACE`), neither deadlock-free,
divergence-free decentralized co-diagnosability nor general decentralized co-diagnosability is
decidable in deterministic polynomial time. -/
theorem remark3_no_polytime_coDiagnosability_unless_PEqPSPACE
    (h : ¬ Computability.PEqPSPACE) :
    ¬ Computability.InP FinCoDiagInstance.encode deadlockDivergenceFreeCoDiagnosableLanguage ∧
    ¬ Computability.InP FinCoDiagInstance.encode coDiagnosableLanguage :=
  ⟨not_inP_deadlockDivergenceFreeCoDiagnosableLanguage_of_not_pEqPSPACE h,
    not_inP_coDiagnosableLanguage_of_not_pEqPSPACE h⟩

/-! ### Unified Summary of `arXiv:2606.07701v1` -/

/-- Complete synthesis of the three remarks in Kuize Zhang, *A remark on diagnosability
verification* (`arXiv:2606.07701v1`):
1. Verifier-based (co-)diagnosability verification fails without deadlock-freeness and
   divergence-freeness (refuting Quote `(A)`).
2. Adding an unobservable event self-loop at dead states can destroy diagnosability (refuting
   Quote `(B)`), while adding a silent `ε`-self-loop preserves diagnosability yet leaves Condition
   `(C)` satisfied, and Qiu–Kumar co-diagnosability is strictly stronger and invariant under
   dead-state unobservable self-loops.
3. The multi-agent verifier `G_{N,1} || ... || G_{N,m} || G_F` has at least `2 ^ m` reachable
   states on two-state deterministic, deadlock-free, divergence-free LFSAs, and decentralized
   co-diagnosability is universally $\mathrm{PSPACE}$-hard (hence outside $\mathrm{P}$ unless
   $\mathrm{P} = \mathrm{PSPACE}$). -/
theorem zhang_2026_remark_on_diagnosability_verification :
    (IsDiagnosable fig1LFSA.language fig1FaultEvents fig1Obs ∧
      IsCoDiagnosable (m := 1) fig1LFSA.language fig1FaultEvents (fun _ ↦ fig1Obs) ∧
      satisfiesConditionC fig1LFSA.toEpsLFSA fig1FaultEvents fig1Obs) ∧
    (IsDiagnosable fig1LFSA.language fig1FaultEvents fig1Obs ∧
      fig1WithUnobsLoop.IsDeadlockFree ∧
      ¬ IsDiagnosable fig1WithUnobsLoop.language fig1FaultEvents fig1Obs) ∧
    (∀ m : ℕ, 0 < m →
      (expBlowupDivFreeLFSA m).IsDeterministic ∧
      (expBlowupDivFreeLFSA m).IsDeadlockFree ∧
      (expBlowupDivFreeLFSA m).IsDivergenceFree
        {e | ∀ i : Fin m, expBlowupDivFreeObs m i e = none} ∧
      (∀ i : Fin m,
        (expBlowupDivFreeLFSA m).IsDivergenceFree {e | expBlowupDivFreeObs m i e = none}) ∧
      2 ^ m ≤ Nat.card {s // MultiAgentVerifierReachable
        (expBlowupDivFreeLFSA m).toEpsLFSA
        (expBlowupDivFreeFaultEvents m) (expBlowupDivFreeObs m) s}) ∧
    Computability.IsUniversalPSPACEHard FinCoDiagInstance.encode
      deadlockDivergenceFreeCoDiagnosableLanguage ∧
    Computability.IsUniversalPSPACEHard FinCoDiagInstance.encode coDiagnosableLanguage :=
  ⟨fig1_refutes_quoteA,
    fig1_refutes_quoteB,
    fun m hm ↦ ⟨expBlowupDivFreeLFSA_isDeterministic m, expBlowupDivFreeLFSA_isDeadlockFree m,
      expBlowupDivFreeLFSA_isDivergenceFree_global m hm,
      fun i ↦ expBlowupDivFreeLFSA_isDivergenceFree_agent m i,
      expBlowupDivFreeLFSA_reachable_verifier_card_ge m⟩,
    isUniversalPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage,
    isUniversalPSPACEHard_coDiagnosableLanguage⟩

end Papers.arxiv_2606_07701
