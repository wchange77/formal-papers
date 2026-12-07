module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Huang, "Directed Information
   $γ$-covering: An Information-Theoretic Framework for Context Engineering", arXiv:2510.00079
   (v1), https://arxiv.org/abs/2510.00079v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pointwise Mutual Information, Directed Information, and Coupling Bounds

Formalizes Section 3.1 and Appendix A.1 of Hai Huang, *"Directed Information $\gamma$-covering:
An Information-Theoretic Framework for Context Engineering"* (`arXiv:2510.00079v1`):

- **Definition 3.1 (Task-conditioned PMI)**: `pmiPointwise` (realization-level log-ratio
  $\log \frac{p^\star(q \mid c)}{p^\star(q)}$) and `taskPMI` (the reference mutual information
  $\mathrm{PMI}^\star(q; C) = I^\star(q; C)$ on discrete random variables), together with the
  expectation bridge `taskPMI_eq_sum_pmiPointwise` and chain-rule decomposition.
- **Definition 3.2 (Directed Information, Massey 1990)**: prefix projections `tokenAt`,
  `tokenStrictPrefix`, `tokenCausalPrefix`, causal directed information `directedInfo`
  ($\mathrm{DI}_{i \to j} = \sum_{t=1}^{T_j} I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t})$),
  strictly causal directed information `strictDirectedInfo`, Massey's causal decomposition
  `massey_causal_decomposition` and `taskPMI_le_directedInfo_add_directedInfo`, and the
  residual conditional-entropy bound `condEntropy_le_shannonEntropy_sub_directedInfo`
  ($H^\star(C_j \mid C_i) \le H^\star(C_j) - \mathrm{DI}_{i \to j}$).
- **Lemma 3.1 (`thm:coupling`, PMI coupling bounds)** and Appendix A.1 proof:
  `taskPMI_sub_condEntropy_le`, `taskPMI_le_add_condEntropy`, and `taskPMI_coupling_bounds`.
- **Corollary 3.1.1 (`cor:prune`, Pruning rule)**: `taskPMI_le_add_of_directedInfo_ge`.
- **Corollary 3.1.2 (`cor:promote`, Promotion rule)**: `sub_le_taskPMI_of_directedInfo_ge`,
  `sub_le_taskPMI_of_reverse_directedInfo_ge`, and counterexample
  `exists_counterexample_promote_swapped_indices` (see `Papers/arxiv_2510_00079/README.md`,
  `## Formalization Notes`).
- **Directional asymmetry and non-vacuity witnesses**: `exists_directedInfo_asymmetric` and
  `exists_nontrivial_coupling_and_pruning`.

## Main declarations

- `Papers.arxiv_2510_00079.pmiPointwise`, `Papers.arxiv_2510_00079.taskPMI`
- `Papers.arxiv_2510_00079.tokenAt`, `Papers.arxiv_2510_00079.tokenStrictPrefix`,
  `Papers.arxiv_2510_00079.tokenCausalPrefix`
- `Papers.arxiv_2510_00079.directedInfo`, `Papers.arxiv_2510_00079.strictDirectedInfo`
- `Papers.arxiv_2510_00079.directedInfo_le_taskPMI`,
  `Papers.arxiv_2510_00079.condEntropy_le_shannonEntropy_sub_directedInfo`,
  `Papers.arxiv_2510_00079.massey_causal_decomposition`
- `Papers.arxiv_2510_00079.taskPMI_coupling_bounds`,
  `Papers.arxiv_2510_00079.taskPMI_le_add_of_directedInfo_ge`,
  `Papers.arxiv_2510_00079.sub_le_taskPMI_of_directedInfo_ge`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_00079

/-! ### 1. Definition 3.1: Task-Conditioned Pointwise Mutual Information -/

section TaskPMIDefs

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- Pointwise mutual information log-ratio $\log \frac{P(Q = q, C = c)}{P(Q = q) P(C = c)} =
\log \frac{P(Q = q \mid C = c)}{P(Q = q)}$ at realizations `(q, c)`. -/
@[expose] def pmiPointwise (Q : Ω → α) (C : Ω → β) (P : Measure Ω) (q : α) (c : β) : ℝ :=
  Real.log ((P.map fun ω ↦ (Q ω, C ω)).real {(q, c)} /
    ((P.map Q).real {q} * (P.map C).real {c}))

/-- Definitional unfolding of `pmiPointwise`. -/
theorem pmiPointwise_def (Q : Ω → α) (C : Ω → β) (P : Measure Ω) (q : α) (c : β) :
    pmiPointwise Q C P q c =
      Real.log ((P.map fun ω ↦ (Q ω, C ω)).real {(q, c)} /
        ((P.map Q).real {q} * (P.map C).real {c})) := rfl

/-- Conditional-probability form $\log \frac{p^\star(q \mid c)}{p^\star(q)}$ of `pmiPointwise`. -/
theorem pmiPointwise_eq_log_cond_div (Q : Ω → α) (C : Ω → β) (P : Measure Ω) (q : α) (c : β) :
    pmiPointwise Q C P q c =
      Real.log (((P.map fun ω ↦ (Q ω, C ω)).real {(q, c)} / (P.map C).real {c}) /
        (P.map Q).real {q}) := by
  rw [pmiPointwise_def, div_div, mul_comm ((P.map C).real {c})]

/-- **Definition 3.1 (Task-conditioned PMI)**: $\mathrm{PMI}^\star(q; C) = I^\star(q; C)$,
represented on random variables `Q : Ω → α` and `C : Ω → β` under the reference measure `P`
as `(mutualInfoRV Q C P).toReal`. -/
@[expose] def taskPMI (Q : Ω → α) (C : Ω → β) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Q C P).toReal

/-- Definitional unfolding of `taskPMI`. -/
theorem taskPMI_def (Q : Ω → α) (C : Ω → β) (P : Measure Ω) :
    taskPMI Q C P = (mutualInfoRV Q C P).toReal := rfl

/-- `taskPMI` is nonnegative. -/
theorem taskPMI_nonneg (Q : Ω → α) (C : Ω → β) (P : Measure Ω) :
    0 ≤ taskPMI Q C P :=
  ENNReal.toReal_nonneg

/-- Symmetry $\mathrm{PMI}^\star(q; C) = \mathrm{PMI}^\star(C; q)$. -/
theorem taskPMI_comm {Q : Ω → α} {C : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (hC : AEMeasurable C P) :
    taskPMI Q C P = taskPMI C Q P := by
  rw [taskPMI_def, taskPMI_def, mutualInfoRV_comm hQ hC]

end TaskPMIDefs

section TaskPMIProperties

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- Joint-entropy expansion $\mathrm{PMI}^\star(q; C) = H^\star(q) + H^\star(C) - H^\star(q, C)$. -/
theorem taskPMI_eq_add_sub_joint [Fintype α] [Fintype β] {Q : Ω → α} {C : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hQ : AEMeasurable Q P) (hC : AEMeasurable C P) :
    taskPMI Q C P = shannonEntropyRVReal Q P + shannonEntropyRVReal C P -
      shannonEntropyRVReal (fun ω ↦ (Q ω, C ω)) P :=
  toReal_mutualInfoRV_eq_add_sub_joint hQ hC

/-- Entropy-reduction identity $\mathrm{PMI}^\star(q; C) = H^\star(q) - H^\star(q \mid C)$. -/
theorem taskPMI_eq_sub_condEntropy [Fintype α] [Fintype β] {Q : Ω → α} {C : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hQ : AEMeasurable Q P) (hC : AEMeasurable C P) :
    taskPMI Q C P = shannonEntropyRVReal Q P - condEntropyRVReal Q C P :=
  toReal_mutualInfoRV_eq_sub_condEntropyRVReal hQ hC

/-- Swapped entropy-reduction identity
$\mathrm{PMI}^\star(q; C) = H^\star(C) - H^\star(C \mid q)$. -/
theorem taskPMI_eq_right_sub_condEntropy [Fintype α] [Fintype β] {Q : Ω → α} {C : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hQ : AEMeasurable Q P) (hC : AEMeasurable C P) :
    taskPMI Q C P = shannonEntropyRVReal C P - condEntropyRVReal C Q P := by
  rw [taskPMI_comm hQ hC, taskPMI_eq_sub_condEntropy hC hQ]

/-- **Expectation bridge for Definition 3.1**: the expected value of the pointwise log-ratio
`pmiPointwise Q C P q c` under the joint distribution of `(Q, C)` equals `taskPMI Q C P`. -/
theorem taskPMI_eq_sum_pmiPointwise [Fintype α] [Fintype β] {Q : Ω → α} {C : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hQ : AEMeasurable Q P) (hC : AEMeasurable C P) :
    taskPMI Q C P = ∑ q : α, ∑ c : β,
      (P.map fun ω ↦ (Q ω, C ω)).real {(q, c)} * pmiPointwise Q C P q c := by
  set ρ := P.map fun ω ↦ (Q ω, C ω)
  have hfst : ρ.fst = P.map Q := Measure.fst_map_prodMk₀ hQ hC
  have hsnd : ρ.snd = P.map C := Measure.snd_map_prodMk₀ hQ hC
  have hac := (klDiv_ne_top_iff.1 (mutualInfo_def ρ ▸ mutualInfo_ne_top_of_fintype ρ)).1
  rw [taskPMI_def, mutualInfoRV_def, mutualInfo_def, toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr ρ (ρ.fst.prod ρ.snd)) (μ := ρ) Integrable.of_finite,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [smul_eq_mul, pmiPointwise_def, ← hfst, ← hsnd]
  by_cases hqc : ρ.real {(q, c)} = 0
  · simp [hqc]
  · have hqc_pos : 0 < ρ.real {(q, c)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hqc)
    have hq_pos : 0 < ρ.fst.real {q} := by
      have hle : ρ.real {(q, c)} ≤ ρ.fst.real {q} := by
        rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton q)]
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.singleton_subset_iff.2 rfl))
      exact lt_of_lt_of_le hqc_pos hle
    have hc_pos : 0 < ρ.snd.real {c} := by
      have hle : ρ.real {(q, c)} ≤ ρ.snd.real {c} := by
        rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton c)]
        exact ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono (Set.singleton_subset_iff.2 rfl))
      exact lt_of_lt_of_le hqc_pos hle
    have hprod_real : (ρ.fst.prod ρ.snd).real {(q, c)} = ρ.fst.real {q} * ρ.snd.real {c} := by
      rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        Measure.real, Measure.real]
    have hprod_ne : (ρ.fst.prod ρ.snd) {(q, c)} ≠ 0 := fun h0 ↦ by
      have hp0 : (ρ.fst.prod ρ.snd).real {(q, c)} = 0 := by simp [Measure.real, h0]
      linarith [mul_pos hq_pos hc_pos]
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (q, c) hprod_ne (measure_ne_top _ _),
      hprod_real]

/-- **Chain rule for task-conditioned PMI**:
$\mathrm{PMI}^\star(q; (C_i, C_j)) = \mathrm{PMI}^\star(q; C_i) + I^\star(q; C_j \mid C_i)$. -/
theorem taskPMI_prod_right_eq_add_condMutualInfo [Fintype α] [Fintype β] [Fintype γ]
    {Q : Ω → α} {C₁ : Ω → β} {C₂ : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI Q (fun ω ↦ (C₁ ω, C₂ ω)) P =
      taskPMI Q C₁ P + condMutualInfoRVReal Q C₂ C₁ P := by
  have hswap : condEntropyRVReal Q (fun ω ↦ (C₁ ω, C₂ ω)) P =
      condEntropyRVReal Q (fun ω ↦ (C₂ ω, C₁ ω)) P := by
    change condEntropyRVReal Q (MeasurableEquiv.prodComm ∘ fun ω ↦ (C₂ ω, C₁ ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hQ (h₂.prodMk h₁)
  rw [taskPMI_eq_sub_condEntropy hQ (h₁.prodMk h₂), taskPMI_eq_sub_condEntropy hQ h₁,
    condMutualInfoRVReal_eq_cond_sub hQ h₂ h₁, hswap]
  ring

/-- **Chain-rule difference identity for mutual information** (Appendix A.1):
$I(q; C_j) = I(q; C_i) + I(q; C_j \mid C_i) - I(q; C_i \mid C_j)$. -/
theorem taskPMI_eq_add_condMutualInfo_sub [Fintype α] [Fintype β] [Fintype γ]
    {Q : Ω → α} {C₁ : Ω → β} {C₂ : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI Q C₂ P =
      taskPMI Q C₁ P + condMutualInfoRVReal Q C₂ C₁ P - condMutualInfoRVReal Q C₁ C₂ P := by
  have hjoint : taskPMI Q (fun ω ↦ (C₁ ω, C₂ ω)) P =
      taskPMI Q (fun ω ↦ (C₂ ω, C₁ ω)) P := by
    rw [taskPMI_eq_sub_condEntropy hQ (h₁.prodMk h₂),
      taskPMI_eq_sub_condEntropy hQ (h₂.prodMk h₁)]
    congr 1
    change condEntropyRVReal Q (MeasurableEquiv.prodComm ∘ fun ω ↦ (C₂ ω, C₁ ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hQ (h₂.prodMk h₁)
  linarith [taskPMI_prod_right_eq_add_condMutualInfo hQ h₁ h₂,
    taskPMI_prod_right_eq_add_condMutualInfo hQ h₂ h₁]

/-- Conditional mutual information is bounded above by the conditional entropy of the second
variable: $I^\star(q; C_j \mid C_i) \le H^\star(C_j \mid C_i)$ (Appendix A.1). -/
theorem condMutualInfoRVReal_le_condEntropy_right [Fintype α] [Fintype β] [Fintype γ]
    {Q : Ω → α} {C₁ : Ω → β} {C₂ : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    condMutualInfoRVReal Q C₂ C₁ P ≤ condEntropyRVReal C₂ C₁ P := by
  rw [condMutualInfoRVReal_comm hQ h₂ h₁, condMutualInfoRVReal_eq_cond_sub h₂ hQ h₁]
  linarith [condEntropyRVReal_nonneg C₂ (fun ω ↦ (Q ω, C₁ ω)) P]

end TaskPMIProperties

/-! ### 2. Definition 3.2: Directed Information and Massey's Decomposition -/

section TokenProjections

variable {Ω V₁ V₂ : Type*}

/-- The $t$-th token random variable $y_{j,t}$ of a chunk sequence `C : Ω → (Fin T → V)`. -/
@[expose] def tokenAt {T : ℕ} (C : Ω → (Fin T → V₂)) (t : Fin T) (ω : Ω) : V₂ :=
  C ω t

/-- Definitional unfolding of `tokenAt`. -/
@[grind =] theorem tokenAt_apply {T : ℕ} (C : Ω → (Fin T → V₂)) (t : Fin T) (ω : Ω) :
    tokenAt C t ω = C ω t := rfl

/-- The strict token prefix $y_{j,<t} = (y_{j,s})_{s < t}$ of a chunk sequence
`C : Ω → (Fin T → V)` before index `t`. -/
@[expose] def tokenStrictPrefix {T : ℕ} (C : Ω → (Fin T → V₂)) (t : Fin T) (ω : Ω)
    (s : Fin t.val) : V₂ :=
  C ω ⟨s.val, s.isLt.trans t.isLt⟩

/-- Definitional unfolding of `tokenStrictPrefix`. -/
@[grind =] theorem tokenStrictPrefix_apply {T : ℕ} (C : Ω → (Fin T → V₂)) (t : Fin T)
    (ω : Ω) (s : Fin t.val) :
    tokenStrictPrefix C t ω s = C ω ⟨s.val, s.isLt.trans t.isLt⟩ := rfl

/-- The causal token prefix $C_i^{\le t} = (x_{i,s})_{s \le t}$ of a source chunk sequence
`C : Ω → (Fin T₁ → V₁)` up to time step `t : ℕ`. -/
@[expose] def tokenCausalPrefix {T₁ : ℕ} (C : Ω → (Fin T₁ → V₁)) (t : ℕ) (ω : Ω)
    (s : {s : Fin T₁ // s.val ≤ t}) : V₁ :=
  C ω s.1

/-- Definitional unfolding of `tokenCausalPrefix`. -/
@[grind =] theorem tokenCausalPrefix_apply {T₁ : ℕ} (C : Ω → (Fin T₁ → V₁)) (t : ℕ)
    (ω : Ω) (s : {s : Fin T₁ // s.val ≤ t}) :
    tokenCausalPrefix C t ω s = C ω s.1 := rfl

/-- The strictly causal token prefix $C_i^{< t} = (x_{i,s})_{s < t}$ of a source chunk sequence
`C : Ω → (Fin T₁ → V₁)` before time step `t : ℕ`. -/
@[expose] def tokenStrictlyCausalPrefix {T₁ : ℕ} (C : Ω → (Fin T₁ → V₁)) (t : ℕ) (ω : Ω)
    (s : {s : Fin T₁ // s.val < t}) : V₁ :=
  C ω s.1

/-- Definitional unfolding of `tokenStrictlyCausalPrefix`. -/
@[grind =] theorem tokenStrictlyCausalPrefix_apply {T₁ : ℕ} (C : Ω → (Fin T₁ → V₁)) (t : ℕ)
    (ω : Ω) (s : {s : Fin T₁ // s.val < t}) :
    tokenStrictlyCausalPrefix C t ω s = C ω s.1 := rfl

private lemma aemeasurable_tokenAt [MeasurableSpace Ω] [MeasurableSpace V₂]
    {T : ℕ} {C : Ω → (Fin T → V₂)} {P : Measure Ω}
    (hC : AEMeasurable C P) (t : Fin T) :
    AEMeasurable (tokenAt C t) P :=
  (measurable_pi_apply t).comp_aemeasurable hC

private lemma aemeasurable_tokenStrictPrefix [MeasurableSpace Ω] [MeasurableSpace V₂]
    {T : ℕ} {C : Ω → (Fin T → V₂)} {P : Measure Ω}
    (hC : AEMeasurable C P) (t : Fin T) :
    AEMeasurable (tokenStrictPrefix C t) P :=
  AEMeasurable.of_eval fun s ↦
    (measurable_pi_apply (⟨s.val, s.isLt.trans t.isLt⟩ : Fin T)).comp_aemeasurable hC

private lemma aemeasurable_tokenCausalPrefix [MeasurableSpace Ω] [MeasurableSpace V₁]
    {T₁ : ℕ} {C : Ω → (Fin T₁ → V₁)} {P : Measure Ω}
    (hC : AEMeasurable C P) (t : ℕ) :
    AEMeasurable (tokenCausalPrefix C t) P :=
  AEMeasurable.of_eval fun s ↦ (measurable_pi_apply s.1).comp_aemeasurable hC

private lemma aemeasurable_tokenStrictlyCausalPrefix [MeasurableSpace Ω] [MeasurableSpace V₁]
    {T₁ : ℕ} {C : Ω → (Fin T₁ → V₁)} {P : Measure Ω}
    (hC : AEMeasurable C P) (t : ℕ) :
    AEMeasurable (tokenStrictlyCausalPrefix C t) P :=
  AEMeasurable.of_eval fun s ↦ (measurable_pi_apply s.1).comp_aemeasurable hC

end TokenProjections

section DirectedInfoDefs

variable {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
  [Fintype V₁] [Fintype V₂] [MeasurableSpace V₁] [MeasurableSpace V₂]

/-- **Definition 3.2 (Directed Information, Massey 1990)**:
for token sequences $C_i$ of length $T_i$ and $C_j = (y_{j,1}, \dots, y_{j,T_j})$ of length $T_j$,
$$\mathrm{DI}_{i \to j} = \sum_{t=1}^{T_j} I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t}).$$ -/
@[expose] def directedInfo {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) : ℝ :=
  ∑ t : Fin T₂,
    condMutualInfoRVReal (tokenCausalPrefix C₁ t.val) (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P

/-- Definitional unfolding of `directedInfo`. -/
theorem directedInfo_def {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) :
    directedInfo C₁ C₂ P =
      ∑ t : Fin T₂, condMutualInfoRVReal
        (tokenCausalPrefix C₁ t.val) (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P := rfl

/-- Strictly causal directed information
$\mathrm{DI}^{\mathrm{strict}}_{i \to j} =
\sum_{t=1}^{T_j} I^\star(C_i^{<t}; y_{j,t} \mid y_{j,<t})$
appearing in Massey's causal conservation law. -/
@[expose] def strictDirectedInfo {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) : ℝ :=
  ∑ t : Fin T₂, condMutualInfoRVReal
    (tokenStrictlyCausalPrefix C₁ t.val) (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P

/-- Definitional unfolding of `strictDirectedInfo`. -/
theorem strictDirectedInfo_def {T₁ T₂ : ℕ} (C₁ : Ω → (Fin T₁ → V₁)) (C₂ : Ω → (Fin T₂ → V₂))
    (P : Measure Ω) :
    strictDirectedInfo C₁ C₂ P =
      ∑ t : Fin T₂, condMutualInfoRVReal
        (tokenStrictlyCausalPrefix C₁ t.val) (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P := rfl

/-- Directed information into an empty token sequence ($T_2 = 0$) vanishes. -/
@[simp, grind =] theorem directedInfo_zero_right {T₁ : ℕ} (C₁ : Ω → (Fin T₁ → V₁))
    (C₂ : Ω → (Fin 0 → V₂)) (P : Measure Ω) :
    directedInfo C₁ C₂ P = 0 := by
  simp [directedInfo_def]

end DirectedInfoDefs

section DirectedInformation

variable {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
  [Fintype V₁] [Fintype V₂]
  [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
  [MeasurableSpace V₂] [MeasurableSingletonClass V₂]

/-- Directed information is always nonnegative: $0 \le \mathrm{DI}_{i \to j}$. -/
theorem directedInfo_nonneg {T₁ T₂ : ℕ} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    0 ≤ directedInfo C₁ C₂ P := by
  rw [directedInfo_def]
  exact Finset.sum_nonneg fun t _ ↦
    condMutualInfoRVReal_nonneg (aemeasurable_tokenCausalPrefix h₁ t.val)
      (aemeasurable_tokenAt h₂ t) (aemeasurable_tokenStrictPrefix h₂ t)

/-- Conditional chain rule for a finite token sequence conditioned on an external random variable
`W : Ω → α`:
$H(C_j \mid W) = \sum_{t=1}^{T_j} H(y_{j,t} \mid y_{j,<t}, W)$. -/
theorem condEntropyRVReal_pi_fin {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : ℕ} {C : Ω → (Fin T → V₂)} {W : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hC : AEMeasurable C P) (hW : AEMeasurable W P) :
    condEntropyRVReal C W P =
      ∑ t : Fin T, condEntropyRVReal (tokenAt C t)
        (fun ω ↦ (tokenStrictPrefix C t ω, W ω)) P := by
  induction T with
  | zero =>
    have huniq : Unique (Fin 0 → V₂) := inferInstance
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      show C = fun _ : Ω ↦ (default : Fin 0 → V₂) by ext ω x; exact Fin.elim0 x,
      condEntropyRVReal_const_left _ hW]
  | succ m ih =>
    let e : (Fin (m + 1) → V₂) ≃ᵐ V₂ × (Fin m → V₂) :=
      ⟨(Fin.snocEquiv (fun _ : Fin (m + 1) ↦ V₂)).symm,
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hce : condEntropyRVReal C W P =
        condEntropyRVReal (fun ω ↦ (tokenAt C (Fin.last m) ω, fun j : Fin m ↦ C ω j.castSucc))
          W P := by
      have hcomp : (fun ω ↦ (tokenAt C (Fin.last m) ω, fun j : Fin m ↦ C ω j.castSucc)) =
          e ∘ C := by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]
      rw [hcomp]
      exact (condEntropyRVReal_comp_equiv_left e hC hW).symm
    have hinit : AEMeasurable (fun ω (j : Fin m) ↦ C ω j.castSucc) P :=
      AEMeasurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp_aemeasurable hC
    rw [hce, condEntropyRVReal_prod_left (aemeasurable_tokenAt hC (Fin.last m))
      hinit hW, ih hinit, Fin.sum_univ_castSucc]
    rfl

/-- **Causal data-processing bound for directed information**:
for arbitrary sequence lengths $T_1, T_2$, directed information never exceeds full mutual
information: $\mathrm{DI}_{i \to j} \le \mathrm{PMI}^\star(C_i; C_j) = I^\star(C_i; C_j)$. -/
theorem directedInfo_le_taskPMI {T₁ T₂ : ℕ} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    directedInfo C₁ C₂ P ≤ taskPMI C₁ C₂ P := by
  rw [directedInfo_def, taskPMI_eq_right_sub_condEntropy h₁ h₂,
    show shannonEntropyRVReal C₂ P =
      ∑ t : Fin T₂, condEntropyRVReal (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt h₂ t,
    condEntropyRVReal_pi_fin h₂ h₁, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix h₁ t.val)
    (aemeasurable_tokenAt h₂ t) (aemeasurable_tokenStrictPrefix h₂ t),
    condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h₂ t)
      (aemeasurable_tokenCausalPrefix h₁ t.val) (aemeasurable_tokenStrictPrefix h₂ t)]
  have hproj : (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) =
      (fun p : (Fin t.val → V₂) × (Fin T₁ → V₁) ↦
        (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ p.2 s.1, p.1)) ∘
      (fun ω ↦ (tokenStrictPrefix C₂ t ω, C₁ ω)) := rfl
  have hle : condEntropyRVReal (tokenAt C₂ t) (fun ω ↦ (tokenStrictPrefix C₂ t ω, C₁ ω)) P ≤
      condEntropyRVReal (tokenAt C₂ t)
        (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) P := by
    rw [hproj]
    exact condEntropyRVReal_le_comp_right (aemeasurable_tokenAt h₂ t)
      ((aemeasurable_tokenStrictPrefix h₂ t).prodMk h₁) Measurable.of_discrete
  linarith

/-- **Residual conditional-entropy bound** (`main.tex` line 140):
$H^\star(C_j \mid C_i) \le H^\star(C_j) - \mathrm{DI}_{i \to j}$. -/
theorem condEntropy_le_shannonEntropy_sub_directedInfo {T₁ T₂ : ℕ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    condEntropyRVReal C₂ C₁ P ≤ shannonEntropyRVReal C₂ P - directedInfo C₁ C₂ P := by
  linarith [directedInfo_le_taskPMI h₁ h₂, taskPMI_eq_right_sub_condEntropy h₁ h₂]

/-- Self-directed information of a chunk equals its Shannon entropy:
$\mathrm{DI}_{j \to j} = H^\star(C_j)$. -/
theorem directedInfo_self {T : ℕ} {C : Ω → (Fin T → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] (hC : AEMeasurable C P) :
    directedInfo C C P = shannonEntropyRVReal C P := by
  rw [directedInfo_def,
    show shannonEntropyRVReal C P =
      ∑ t : Fin T, condEntropyRVReal (tokenAt C t) (tokenStrictPrefix C t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt hC t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix hC t.val)
    (aemeasurable_tokenAt hC t) (aemeasurable_tokenStrictPrefix hC t),
    condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt hC t)
      (aemeasurable_tokenCausalPrefix hC t.val) (aemeasurable_tokenStrictPrefix hC t)]
  have hvanish : condEntropyRVReal (tokenAt C t)
      (fun ω ↦ (tokenCausalPrefix C t.val ω, tokenStrictPrefix C t ω)) P = 0 := by
    have hcomp : tokenAt C t =
        (fun p : ({s : Fin T // s.val ≤ t.val} → V₂) × (Fin t.val → V₂) ↦ p.1 ⟨t, le_rfl⟩) ∘
        (fun ω ↦ (tokenCausalPrefix C t.val ω, tokenStrictPrefix C t ω)) := rfl
    rw [hcomp]
    exact condEntropyRVReal_comp_self Measurable.of_discrete
      ((aemeasurable_tokenCausalPrefix hC t.val).prodMk (aemeasurable_tokenStrictPrefix hC t))
  linarith

/-- For single-token chunks ($T_1 = T_2 = 1$), directed information coincides with mutual
information: $\mathrm{DI}_{i \to j} = \mathrm{PMI}^\star(C_i; C_j) = I^\star(C_i; C_j)$. -/
theorem directedInfo_one {C₁ : Ω → (Fin 1 → V₁)} {C₂ : Ω → (Fin 1 → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    directedInfo C₁ C₂ P = taskPMI C₁ C₂ P := by
  apply le_antisymm (directedInfo_le_taskPMI h₁ h₂)
  rw [directedInfo_def, Fin.sum_univ_one, taskPMI_eq_right_sub_condEntropy h₁ h₂,
    show shannonEntropyRVReal C₂ P =
      ∑ t : Fin 1, condEntropyRVReal (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt h₂ t,
    condEntropyRVReal_pi_fin h₂ h₁, Fin.sum_univ_one, Fin.sum_univ_one,
    condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix h₁ (0 : Fin 1).val)
      (aemeasurable_tokenAt h₂ 0) (aemeasurable_tokenStrictPrefix h₂ 0),
    condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h₂ 0)
      (aemeasurable_tokenCausalPrefix h₁ (0 : Fin 1).val) (aemeasurable_tokenStrictPrefix h₂ 0)]
  have hle : condEntropyRVReal (tokenAt C₂ 0)
      (fun ω ↦ (tokenCausalPrefix C₁ (0 : Fin 1).val ω, tokenStrictPrefix C₂ 0 ω)) P ≤
      condEntropyRVReal (tokenAt C₂ 0) (fun ω ↦ (tokenStrictPrefix C₂ 0 ω, C₁ ω)) P := by
    have hcomp : (fun ω ↦ (tokenStrictPrefix C₂ 0 ω, C₁ ω)) =
        (fun p : ({s : Fin 1 // s.val ≤ 0} → V₁) × (Fin 0 → V₂) ↦
          (p.2, fun i : Fin 1 ↦ p.1 ⟨i, Nat.le_zero.2 (Fin.ext_iff.1 (Subsingleton.elim i 0))⟩)) ∘
        (fun ω ↦ (tokenCausalPrefix C₁ (0 : Fin 1).val ω, tokenStrictPrefix C₂ 0 ω)) := by
      funext ω; ext1
      · rfl
      · funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right (aemeasurable_tokenAt h₂ 0)
      ((aemeasurable_tokenCausalPrefix h₁ (0 : Fin 1).val).prodMk
        (aemeasurable_tokenStrictPrefix h₂ 0)) Measurable.of_discrete
  linarith

/-- Strictly causal directed information is bounded by causal directed information:
$\mathrm{DI}^{\mathrm{strict}}_{j \to i} \le \mathrm{DI}_{j \to i}$. -/
theorem strictDirectedInfo_le_directedInfo {T₁ T₂ : ℕ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    strictDirectedInfo C₁ C₂ P ≤ directedInfo C₁ C₂ P := by
  rw [strictDirectedInfo_def, directedInfo_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [condMutualInfoRVReal_comm (aemeasurable_tokenStrictlyCausalPrefix h₁ t.val)
    (aemeasurable_tokenAt h₂ t) (aemeasurable_tokenStrictPrefix h₂ t),
    condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h₂ t)
      (aemeasurable_tokenStrictlyCausalPrefix h₁ t.val) (aemeasurable_tokenStrictPrefix h₂ t),
    condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix h₁ t.val)
      (aemeasurable_tokenAt h₂ t) (aemeasurable_tokenStrictPrefix h₂ t),
    condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h₂ t)
      (aemeasurable_tokenCausalPrefix h₁ t.val) (aemeasurable_tokenStrictPrefix h₂ t)]
  have hcomp : (fun ω ↦ (tokenStrictlyCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) =
      (fun p : ({s : Fin T₁ // s.val ≤ t.val} → V₁) × (Fin t.val → V₂) ↦
        (fun s : {s : Fin T₁ // s.val < t.val} ↦ p.1 ⟨s.1, s.2.le⟩, p.2)) ∘
      (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) := rfl
  have hle : condEntropyRVReal (tokenAt C₂ t)
      (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) P ≤
      condEntropyRVReal (tokenAt C₂ t)
        (fun ω ↦ (tokenStrictlyCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) P := by
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right (aemeasurable_tokenAt h₂ t)
      ((aemeasurable_tokenCausalPrefix h₁ t.val).prodMk (aemeasurable_tokenStrictPrefix h₂ t))
      Measurable.of_discrete
  linarith

/-- **Massey's causal decomposition** (Massey 1990, Kim 2008) for equal-length sequences
$C_1 : \Omega \to (\mathrm{Fin}\, T \to V_1)$ and $C_2 : \Omega \to (\mathrm{Fin}\, T \to V_2)$:
$I^\star(C_1; C_2) = \mathrm{DI}_{1 \to 2} + \mathrm{DI}^{\mathrm{strict}}_{2 \to 1}$. -/
theorem massey_causal_decomposition {T : ℕ}
    {C₁ : Ω → (Fin T → V₁)} {C₂ : Ω → (Fin T → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI C₁ C₂ P = directedInfo C₁ C₂ P + strictDirectedInfo C₂ C₁ P := by
  let Z : Ω → (Fin T → V₁ × V₂) := fun ω t ↦ (C₁ ω t, C₂ ω t)
  have hZ : AEMeasurable Z P :=
    AEMeasurable.of_eval fun t ↦
      ((measurable_pi_apply t).comp_aemeasurable h₁).prodMk
        ((measurable_pi_apply t).comp_aemeasurable h₂)
  have hjoint : shannonEntropyRVReal (fun ω ↦ (C₁ ω, C₂ ω)) P = shannonEntropyRVReal Z P := by
    let e : ((Fin T → V₁) × (Fin T → V₂)) ≃ᵐ (Fin T → V₁ × V₂) :=
      ⟨{ toFun := fun p t ↦ (p.1 t, p.2 t)
         invFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl },
       Measurable.of_discrete, Measurable.of_discrete⟩
    exact (shannonEntropyRVReal_comp_equiv e (h₁.prodMk h₂)).symm
  have hZ_sum : shannonEntropyRVReal Z P =
      ∑ t : Fin T, (condEntropyRVReal (tokenAt C₁ t)
        (fun ω ↦ (tokenStrictlyCausalPrefix C₂ t.val ω, tokenStrictPrefix C₁ t ω)) P +
        condEntropyRVReal (tokenAt C₂ t)
          (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) P) := by
    rw [show shannonEntropyRVReal Z P =
      ∑ t : Fin T, condEntropyRVReal (tokenAt Z t) (tokenStrictPrefix Z t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt hZ t]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : condEntropyRVReal (tokenAt Z t) (tokenStrictPrefix Z t) P =
        condEntropyRVReal (tokenAt C₁ t) (tokenStrictPrefix Z t) P +
        condEntropyRVReal (tokenAt C₂ t) (fun ω ↦ (tokenAt C₁ t ω, tokenStrictPrefix Z t ω)) P := by
      have hswapZ : condEntropyRVReal (tokenAt Z t) (tokenStrictPrefix Z t) P =
          condEntropyRVReal (fun ω ↦ (tokenAt C₂ t ω, tokenAt C₁ t ω))
            (tokenStrictPrefix Z t) P := by
        change condEntropyRVReal (tokenAt Z t) (tokenStrictPrefix Z t) P =
          condEntropyRVReal (MeasurableEquiv.prodComm ∘ tokenAt Z t) (tokenStrictPrefix Z t) P
        exact (condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
          (aemeasurable_tokenAt hZ t) (aemeasurable_tokenStrictPrefix hZ t)).symm
      rw [hswapZ, condEntropyRVReal_prod_left (aemeasurable_tokenAt h₂ t)
        (aemeasurable_tokenAt h₁ t) (aemeasurable_tokenStrictPrefix hZ t)]
    have h2 : condEntropyRVReal (tokenAt C₁ t) (tokenStrictPrefix Z t) P =
        condEntropyRVReal (tokenAt C₁ t)
          (fun ω ↦ (tokenStrictlyCausalPrefix C₂ t.val ω, tokenStrictPrefix C₁ t ω)) P := by
      let e₁ : (Fin t.val → V₁ × V₂) ≃ᵐ
          ({s : Fin T // s.val < t.val} → V₂) × (Fin t.val → V₁) :=
        ⟨{ toFun := fun f ↦ (fun s ↦ (f ⟨s.1.val, s.2⟩).2, fun s ↦ (f s).1)
           invFun := fun p s ↦ (p.2 s, p.1 ⟨⟨s.val, s.isLt.trans t.isLt⟩, s.isLt⟩)
           left_inv := fun f ↦ by ext s <;> rfl
           right_inv := fun ⟨a, b⟩ ↦ by ext s <;> rfl },
         Measurable.of_discrete, Measurable.of_discrete⟩
      exact (condEntropyRVReal_comp_equiv_right e₁ (aemeasurable_tokenAt h₁ t)
        (aemeasurable_tokenStrictPrefix hZ t)).symm
    have h3 : condEntropyRVReal (tokenAt C₂ t)
        (fun ω ↦ (tokenAt C₁ t ω, tokenStrictPrefix Z t ω)) P =
        condEntropyRVReal (tokenAt C₂ t)
          (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) P := by
      let e₂ : (V₁ × (Fin t.val → V₁ × V₂)) ≃ᵐ
          (({s : Fin T // s.val ≤ t.val} → V₁) × (Fin t.val → V₂)) :=
        ⟨{ toFun := fun ⟨v, f⟩ ↦
             (fun s ↦ if h : s.1.val < t.val then (f ⟨s.1.val, h⟩).1 else v,
              fun s ↦ (f s).2)
           invFun := fun ⟨g, h⟩ ↦
             (g ⟨t, le_rfl⟩,
              fun s ↦ (g ⟨⟨s.val, s.isLt.trans t.isLt⟩, s.isLt.le⟩, h s))
           left_inv := fun ⟨v, f⟩ ↦ by
             ext1
             · dsimp
               rw [dite_eq_right (lt_irrefl t.val)]
             · ext s <;> [exact dite_eq_left s.isLt; rfl]
           right_inv := fun ⟨g, h⟩ ↦ by
             ext1
             · funext ⟨s, hs⟩
               dsimp
               split_ifs with hlt
               · rfl
               · have heq : s = t := Fin.ext (le_antisymm hs (not_lt.1 hlt))
                 subst heq; rfl
             · rfl },
         Measurable.of_discrete, Measurable.of_discrete⟩
      have hcomp : (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) =
          e₂ ∘ (fun ω ↦ (tokenAt C₁ t ω, tokenStrictPrefix Z t ω)) := by
        funext ω; ext1
        · funext ⟨s, hs⟩
          dsimp [e₂, tokenCausalPrefix, tokenStrictPrefix, tokenAt, Z]
          split_ifs with hlt
          · rfl
          · have heq : s = t := Fin.ext (le_antisymm hs (not_lt.1 hlt))
            subst heq; rfl
        · rfl
      rw [hcomp]
      exact (condEntropyRVReal_comp_equiv_right e₂ (aemeasurable_tokenAt h₂ t)
        ((aemeasurable_tokenAt h₁ t).prodMk (aemeasurable_tokenStrictPrefix hZ t))).symm
    rw [h1, h2, h3]
  rw [taskPMI_eq_add_sub_joint h₁ h₂, hjoint,
    show shannonEntropyRVReal C₁ P =
      ∑ t : Fin T, condEntropyRVReal (tokenAt C₁ t) (tokenStrictPrefix C₁ t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt h₁ t,
    show shannonEntropyRVReal C₂ P =
      ∑ t : Fin T, condEntropyRVReal (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt h₂ t,
    hZ_sum, directedInfo_def, strictDirectedInfo_def]
  have h1 : ∀ t : Fin T,
      condMutualInfoRVReal (tokenCausalPrefix C₁ t.val) (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P =
        condEntropyRVReal (tokenAt C₂ t) (tokenStrictPrefix C₂ t) P -
        condEntropyRVReal (tokenAt C₂ t)
          (fun ω ↦ (tokenCausalPrefix C₁ t.val ω, tokenStrictPrefix C₂ t ω)) P := fun t ↦ by
    rw [condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix h₁ t.val)
      (aemeasurable_tokenAt h₂ t) (aemeasurable_tokenStrictPrefix h₂ t),
      condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h₂ t)
        (aemeasurable_tokenCausalPrefix h₁ t.val) (aemeasurable_tokenStrictPrefix h₂ t)]
  have h2 : ∀ t : Fin T,
      condMutualInfoRVReal (tokenStrictlyCausalPrefix C₂ t.val) (tokenAt C₁ t)
        (tokenStrictPrefix C₁ t) P =
        condEntropyRVReal (tokenAt C₁ t) (tokenStrictPrefix C₁ t) P -
        condEntropyRVReal (tokenAt C₁ t)
          (fun ω ↦ (tokenStrictlyCausalPrefix C₂ t.val ω, tokenStrictPrefix C₁ t ω)) P := fun t ↦ by
    rw [condMutualInfoRVReal_comm (aemeasurable_tokenStrictlyCausalPrefix h₂ t.val)
      (aemeasurable_tokenAt h₁ t) (aemeasurable_tokenStrictPrefix h₁ t),
      condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h₁ t)
        (aemeasurable_tokenStrictlyCausalPrefix h₂ t.val) (aemeasurable_tokenStrictPrefix h₁ t)]
  simp_rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Two-sided causal directed information upper-bounds mutual information for equal-length
sequences: $I^\star(C_1; C_2) \le \mathrm{DI}_{1 \to 2} + \mathrm{DI}_{2 \to 1}$. -/
theorem taskPMI_le_directedInfo_add_directedInfo {T : ℕ}
    {C₁ : Ω → (Fin T → V₁)} {C₂ : Ω → (Fin T → V₂)} {P : Measure Ω}
    [IsProbabilityMeasure P] (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI C₁ C₂ P ≤ directedInfo C₁ C₂ P + directedInfo C₂ C₁ P := by
  linarith [massey_causal_decomposition h₁ h₂, strictDirectedInfo_le_directedInfo h₂ h₁]

end DirectedInformation

/-! ### 3. Lemma 3.1 (`thm:coupling`) and Corollaries 3.1.1–3.1.2 (`cor:prune`, `cor:promote`) -/

section CouplingAndPruning

variable {Ω α β₁ β₂ V₁ V₂ : Type*} [MeasurableSpace Ω]
  [Finite α] [Fintype β₁] [Fintype β₂] [Fintype V₁] [Fintype V₂]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
  [MeasurableSpace β₂] [MeasurableSingletonClass β₂]
  [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
  [MeasurableSpace V₂] [MeasurableSingletonClass V₂]

/-- **Lemma 3.1 (Lower PMI coupling bound, `thm:coupling`)**:
$\mathrm{PMI}^\star(q; C_i) - H^\star(C_i \mid C_j) \le \mathrm{PMI}^\star(q; C_j)$. -/
theorem taskPMI_sub_condEntropy_le {Q : Ω → α} {C₁ : Ω → β₁} {C₂ : Ω → β₂}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI Q C₁ P - condEntropyRVReal C₁ C₂ P ≤ taskPMI Q C₂ P := by
  let _ : Fintype α := Fintype.ofFinite α
  linarith [taskPMI_eq_add_condMutualInfo_sub hQ h₁ h₂,
    condMutualInfoRVReal_nonneg hQ h₂ h₁,
    condMutualInfoRVReal_le_condEntropy_right hQ h₂ h₁]

/-- **Lemma 3.1 (Upper PMI coupling bound, `thm:coupling`)**:
$\mathrm{PMI}^\star(q; C_j) \le \mathrm{PMI}^\star(q; C_i) + H^\star(C_j \mid C_i)$. -/
theorem taskPMI_le_add_condEntropy {Q : Ω → α} {C₁ : Ω → β₁} {C₂ : Ω → β₂}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI Q C₂ P ≤ taskPMI Q C₁ P + condEntropyRVReal C₂ C₁ P := by
  let _ : Fintype α := Fintype.ofFinite α
  linarith [taskPMI_eq_add_condMutualInfo_sub hQ h₁ h₂,
    condMutualInfoRVReal_nonneg hQ h₁ h₂,
    condMutualInfoRVReal_le_condEntropy_right hQ h₁ h₂]

/-- **Lemma 3.1 (`thm:coupling`, Two-sided PMI coupling bounds)**:
$\mathrm{PMI}^\star(q; C_i) - H^\star(C_i \mid C_j) \le \mathrm{PMI}^\star(q; C_j) \le
\mathrm{PMI}^\star(q; C_i) + H^\star(C_j \mid C_i)$. -/
theorem taskPMI_coupling_bounds {Q : Ω → α} {C₁ : Ω → β₁} {C₂ : Ω → β₂}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI Q C₁ P - condEntropyRVReal C₁ C₂ P ≤ taskPMI Q C₂ P ∧
      taskPMI Q C₂ P ≤ taskPMI Q C₁ P + condEntropyRVReal C₂ C₁ P :=
  ⟨taskPMI_sub_condEntropy_le hQ h₁ h₂, taskPMI_le_add_condEntropy hQ h₁ h₂⟩

/-- Upper PMI coupling bound in terms of directed information:
$\mathrm{PMI}^\star(q; C_j) \le
\mathrm{PMI}^\star(q; C_i) + H^\star(C_j) - \mathrm{DI}_{i \to j}$. -/
theorem taskPMI_le_add_shannonEntropy_sub_directedInfo {T₁ T₂ : ℕ}
    {Q : Ω → α} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI Q C₂ P ≤
      taskPMI Q C₁ P + shannonEntropyRVReal C₂ P - directedInfo C₁ C₂ P := by
  linarith [taskPMI_le_add_condEntropy hQ h₁ h₂,
    condEntropy_le_shannonEntropy_sub_directedInfo h₁ h₂]

/-- Lower PMI coupling bound in terms of directed information:
$\mathrm{PMI}^\star(q; C_i) - H^\star(C_i) + \mathrm{DI}_{j \to i} \le
\mathrm{PMI}^\star(q; C_j)$. -/
theorem taskPMI_sub_shannonEntropy_add_directedInfo_le {T₁ T₂ : ℕ}
    {Q : Ω → α} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    taskPMI Q C₁ P - shannonEntropyRVReal C₁ P + directedInfo C₂ C₁ P ≤
      taskPMI Q C₂ P := by
  linarith [taskPMI_sub_condEntropy_le hQ h₁ h₂,
    condEntropy_le_shannonEntropy_sub_directedInfo h₂ h₁]

/-- **Corollary 3.1.1 (`cor:prune`, Pruning rule)**:
if $\mathrm{PMI}^\star(q; C_i) \le \tau$ and $\mathrm{DI}_{i \to j} \ge H^\star(C_j) - \gamma$,
then $\mathrm{PMI}^\star(q; C_j) \le \tau + \gamma$. -/
theorem taskPMI_le_add_of_directedInfo_ge {T₁ T₂ : ℕ}
    {Q : Ω → α} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ γ : ℝ}
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    (hPMI : taskPMI Q C₁ P ≤ τ)
    (hDI : shannonEntropyRVReal C₂ P - γ ≤ directedInfo C₁ C₂ P) :
    taskPMI Q C₂ P ≤ τ + γ := by
  linarith [taskPMI_le_add_shannonEntropy_sub_directedInfo hQ h₁ h₂]

/-- **Corollary 3.1.2 (`cor:promote`, Promotion rule — repaired index orientation)**:
if $\mathrm{PMI}^\star(q; C_j) \ge \tau$ and $\mathrm{DI}_{i \to j} \ge H^\star(C_j) - \gamma$
(i.e. $C_i$ $\gamma$-covers $C_j$, so $C_i$ can replace $C_j$), then
$\mathrm{PMI}^\star(q; C_i) \ge \tau - \gamma$ (see `Papers/arxiv_2510_00079/README.md`,
`## Formalization Notes`). -/
theorem sub_le_taskPMI_of_directedInfo_ge {T₁ T₂ : ℕ}
    {Q : Ω → α} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ γ : ℝ}
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    (hPMI : τ ≤ taskPMI Q C₂ P)
    (hDI : shannonEntropyRVReal C₂ P - γ ≤ directedInfo C₁ C₂ P) :
    τ - γ ≤ taskPMI Q C₁ P := by
  linarith [taskPMI_le_add_shannonEntropy_sub_directedInfo hQ h₁ h₂]

/-- Symmetric promotion bound under the reverse hypothesis
$\mathrm{DI}_{j \to i} \ge H^\star(C_i) - \gamma$: if $\mathrm{PMI}^\star(q; C_i) \ge \tau$ and
$\mathrm{DI}_{j \to i} \ge H^\star(C_i) - \gamma$, then
$\mathrm{PMI}^\star(q; C_j) \ge \tau - \gamma$. -/
theorem sub_le_taskPMI_of_reverse_directedInfo_ge {T₁ T₂ : ℕ}
    {Q : Ω → α} {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ γ : ℝ}
    (hQ : AEMeasurable Q P) (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    (hPMI : τ ≤ taskPMI Q C₁ P)
    (hDI : shannonEntropyRVReal C₁ P - γ ≤ directedInfo C₂ C₁ P) :
    τ - γ ≤ taskPMI Q C₂ P := by
  linarith [taskPMI_sub_shannonEntropy_add_directedInfo_le hQ h₁ h₂]

end CouplingAndPruning

/-! ### 4. Directional Asymmetry, Counterexamples, and Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- A 2-token chunk emitting a random bit `ω` at time $t = 0$ and `false` at time $t = 1$. -/
@[expose] def earlyBitChunk (ω : Bool) (t : Fin 2) : Bool :=
  if t.val = 0 then ω else false

/-- A 2-token chunk emitting `false` at time $t = 0$ and a random bit `ω` at time $t = 1$. -/
@[expose] def delayedBitChunk (ω : Bool) (t : Fin 2) : Bool :=
  if t.val = 0 then false else ω

/-- Under the uniform distribution on `Bool`, the identity random variable has Shannon entropy
$\log 2$. -/
theorem shannonEntropyRVReal_id_uniformBool :
    shannonEntropyRVReal (id : Bool → Bool) (PMF.uniformFintype Bool).toMeasure = Real.log 2 := by
  have hid : ((PMF.uniformFintype Bool).toMeasure.map (id : Bool → Bool)) =
      (PMF.uniformFintype Bool).toMeasure := Measure.map_id
  rw [shannonEntropyRVReal_def, hid, shannonEntropyReal_toMeasure]
  have hlog := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl
  simpa using hlog

/-- Under the uniform distribution on `Bool`, `earlyBitChunk` has Shannon entropy $\log 2$. -/
theorem shannonEntropyRVReal_earlyBitChunk :
    shannonEntropyRVReal earlyBitChunk (PMF.uniformFintype Bool).toMeasure = Real.log 2 := by
  set P := (PMF.uniformFintype Bool).toMeasure
  have hC : AEMeasurable earlyBitChunk P := Measurable.of_discrete.aemeasurable
  rw [show shannonEntropyRVReal earlyBitChunk P =
      ∑ t : Fin 2, condEntropyRVReal (tokenAt earlyBitChunk t)
        (tokenStrictPrefix earlyBitChunk t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt hC t,
    Fin.sum_univ_two]
  have h0 : condEntropyRVReal (tokenAt earlyBitChunk 0) (tokenStrictPrefix earlyBitChunk 0) P =
      Real.log 2 := by
    have hconst : tokenStrictPrefix earlyBitChunk 0 =
        fun _ : Bool ↦ (default : Fin 0 → Bool) := by
      ext ω s; exact Fin.elim0 s
    have htok0 : tokenAt earlyBitChunk 0 = (id : Bool → Bool) := rfl
    rw [hconst, htok0, condEntropyRVReal_const_right _ aemeasurable_id,
      shannonEntropyRVReal_id_uniformBool]
  have h1 : condEntropyRVReal (tokenAt earlyBitChunk 1) (tokenStrictPrefix earlyBitChunk 1) P =
      0 := by
    have htok1 : tokenAt earlyBitChunk 1 = fun _ : Bool ↦ false := rfl
    rw [htok1]
    exact condEntropyRVReal_const_left false (aemeasurable_tokenStrictPrefix hC 1)
  linarith

/-- Under the uniform distribution on `Bool`, `delayedBitChunk` has Shannon entropy $\log 2$. -/
theorem shannonEntropyRVReal_delayedBitChunk :
    shannonEntropyRVReal delayedBitChunk (PMF.uniformFintype Bool).toMeasure = Real.log 2 := by
  set P := (PMF.uniformFintype Bool).toMeasure
  have hC : AEMeasurable delayedBitChunk P := Measurable.of_discrete.aemeasurable
  rw [show shannonEntropyRVReal delayedBitChunk P =
      ∑ t : Fin 2, condEntropyRVReal (tokenAt delayedBitChunk t)
        (tokenStrictPrefix delayedBitChunk t) P from
      shannonEntropyRVReal_pi_fin fun t ↦ aemeasurable_tokenAt hC t,
    Fin.sum_univ_two]
  have h0 : condEntropyRVReal (tokenAt delayedBitChunk 0) (tokenStrictPrefix delayedBitChunk 0) P =
      0 := by
    have htok0 : tokenAt delayedBitChunk 0 = fun _ : Bool ↦ false := rfl
    rw [htok0]
    exact condEntropyRVReal_const_left false (aemeasurable_tokenStrictPrefix hC 0)
  have h1 : condEntropyRVReal (tokenAt delayedBitChunk 1) (tokenStrictPrefix delayedBitChunk 1) P =
      Real.log 2 := by
    have hconst : tokenStrictPrefix delayedBitChunk 1 =
        fun _ : Bool ↦ (fun _ : Fin (1 : Fin 2).val ↦ false) := by
      ext ω s
      simp [tokenStrictPrefix, delayedBitChunk]
    have htok1 : tokenAt delayedBitChunk 1 = (id : Bool → Bool) := rfl
    rw [hconst, htok1, condEntropyRVReal_const_right _ aemeasurable_id,
      shannonEntropyRVReal_id_uniformBool]
  linarith

/-- Forward directed information from `earlyBitChunk` to `delayedBitChunk` equals $\log 2$:
$\mathrm{DI}_{\mathrm{early} \to \mathrm{delayed}} = \log 2 = H(\mathrm{delayedBitChunk})$. -/
theorem directedInfo_earlyBitChunk_delayedBitChunk :
    directedInfo earlyBitChunk delayedBitChunk (PMF.uniformFintype Bool).toMeasure =
      Real.log 2 := by
  set P := (PMF.uniformFintype Bool).toMeasure
  have h1 : AEMeasurable earlyBitChunk P := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable delayedBitChunk P := Measurable.of_discrete.aemeasurable
  rw [directedInfo_def, Fin.sum_univ_two]
  have ht0 : condMutualInfoRVReal (tokenCausalPrefix earlyBitChunk (0 : Fin 2).val)
      (tokenAt delayedBitChunk 0) (tokenStrictPrefix delayedBitChunk 0) P = 0 := by
    rw [condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix h1 (0 : Fin 2).val)
      (aemeasurable_tokenAt h2 0) (aemeasurable_tokenStrictPrefix h2 0),
      condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h2 0)
        (aemeasurable_tokenCausalPrefix h1 (0 : Fin 2).val) (aemeasurable_tokenStrictPrefix h2 0)]
    have htok0 : tokenAt delayedBitChunk 0 = fun _ : Bool ↦ false := rfl
    rw [htok0, condEntropyRVReal_const_left false (aemeasurable_tokenStrictPrefix h2 0),
      condEntropyRVReal_const_left false
        ((aemeasurable_tokenCausalPrefix h1 (0 : Fin 2).val).prodMk
          (aemeasurable_tokenStrictPrefix h2 0)),
      sub_self]
  have ht1 : condMutualInfoRVReal (tokenCausalPrefix earlyBitChunk (1 : Fin 2).val)
      (tokenAt delayedBitChunk 1) (tokenStrictPrefix delayedBitChunk 1) P = Real.log 2 := by
    rw [condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix h1 (1 : Fin 2).val)
      (aemeasurable_tokenAt h2 1) (aemeasurable_tokenStrictPrefix h2 1),
      condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h2 1)
        (aemeasurable_tokenCausalPrefix h1 (1 : Fin 2).val) (aemeasurable_tokenStrictPrefix h2 1)]
    have hconst : tokenStrictPrefix delayedBitChunk 1 =
        fun _ : Bool ↦ (fun _ : Fin (1 : Fin 2).val ↦ false) := by
      ext ω s
      simp [tokenStrictPrefix, delayedBitChunk]
    have htok1 : tokenAt delayedBitChunk 1 = (id : Bool → Bool) := rfl
    have hfirst : condEntropyRVReal (tokenAt delayedBitChunk 1)
        (tokenStrictPrefix delayedBitChunk 1) P = Real.log 2 := by
      rw [hconst, htok1, condEntropyRVReal_const_right _ aemeasurable_id,
        shannonEntropyRVReal_id_uniformBool]
    have hsecond : condEntropyRVReal (tokenAt delayedBitChunk 1)
        (fun ω ↦ (tokenCausalPrefix earlyBitChunk (1 : Fin 2).val ω,
          tokenStrictPrefix delayedBitChunk 1 ω)) P = 0 := by
      have hcomp : tokenAt delayedBitChunk 1 =
          (fun p : ({s : Fin 2 // s.val ≤ (1 : Fin 2).val} → Bool) ×
              (Fin (1 : Fin 2).val → Bool) ↦
            p.1 ⟨0, Nat.zero_le _⟩) ∘
          (fun ω ↦ (tokenCausalPrefix earlyBitChunk (1 : Fin 2).val ω,
            tokenStrictPrefix delayedBitChunk 1 ω)) := rfl
      rw [hcomp]
      exact condEntropyRVReal_comp_self Measurable.of_discrete
        ((aemeasurable_tokenCausalPrefix h1 (1 : Fin 2).val).prodMk
          (aemeasurable_tokenStrictPrefix h2 1))
    linarith
  linarith

/-- Reverse directed information from `delayedBitChunk` to `earlyBitChunk` vanishes:
$\mathrm{DI}_{\mathrm{delayed} \to \mathrm{early}} = 0$. -/
theorem directedInfo_delayedBitChunk_earlyBitChunk :
    directedInfo delayedBitChunk earlyBitChunk (PMF.uniformFintype Bool).toMeasure = 0 := by
  set P := (PMF.uniformFintype Bool).toMeasure
  have h1 : AEMeasurable delayedBitChunk P := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable earlyBitChunk P := Measurable.of_discrete.aemeasurable
  rw [directedInfo_def, Fin.sum_univ_two]
  have ht0 : condMutualInfoRVReal (tokenCausalPrefix delayedBitChunk (0 : Fin 2).val)
      (tokenAt earlyBitChunk 0) (tokenStrictPrefix earlyBitChunk 0) P = 0 := by
    rw [condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenCausalPrefix h1 (0 : Fin 2).val)
      (aemeasurable_tokenAt h2 0) (aemeasurable_tokenStrictPrefix h2 0)]
    have hconst : tokenCausalPrefix delayedBitChunk (0 : Fin 2).val =
        fun _ : Bool ↦ (fun _ : {s : Fin 2 // s.val ≤ (0 : Fin 2).val} ↦ false) := by
      ext ω ⟨s, hs⟩
      have hs0 : s.val = 0 := Nat.le_zero.1 hs
      simp [tokenCausalPrefix, delayedBitChunk, hs0]
    rw [hconst, condEntropyRVReal_const_left _ (aemeasurable_tokenStrictPrefix h2 0),
      condEntropyRVReal_const_left _
        ((aemeasurable_tokenAt h2 0).prodMk (aemeasurable_tokenStrictPrefix h2 0)),
      sub_self]
  have ht1 : condMutualInfoRVReal (tokenCausalPrefix delayedBitChunk (1 : Fin 2).val)
      (tokenAt earlyBitChunk 1) (tokenStrictPrefix earlyBitChunk 1) P = 0 := by
    rw [condMutualInfoRVReal_comm (aemeasurable_tokenCausalPrefix h1 (1 : Fin 2).val)
      (aemeasurable_tokenAt h2 1) (aemeasurable_tokenStrictPrefix h2 1),
      condMutualInfoRVReal_eq_cond_sub (aemeasurable_tokenAt h2 1)
        (aemeasurable_tokenCausalPrefix h1 (1 : Fin 2).val) (aemeasurable_tokenStrictPrefix h2 1)]
    have htok1 : tokenAt earlyBitChunk 1 = fun _ : Bool ↦ false := rfl
    rw [htok1, condEntropyRVReal_const_left false (aemeasurable_tokenStrictPrefix h2 1),
      condEntropyRVReal_const_left false
        ((aemeasurable_tokenCausalPrefix h1 (1 : Fin 2).val).prodMk
          (aemeasurable_tokenStrictPrefix h2 1)),
      sub_self]
  linarith

/-- **Directional asymmetry of directed information** (`main.tex` Section 3.3 Remark):
there exist equal-entropy 2-token chunks $C_1, C_2$ ($H(C_1) = H(C_2) = \log 2 > 0$) such that
$\mathrm{DI}_{1 \to 2} = \log 2 = H(C_2)$ while $\mathrm{DI}_{2 \to 1} = 0$. -/
theorem exists_directedInfo_asymmetric :
    ∃ (C₁ C₂ : Bool → (Fin 2 → Bool)),
      let P := (PMF.uniformFintype Bool).toMeasure
      shannonEntropyRVReal C₁ P = Real.log 2 ∧
      shannonEntropyRVReal C₂ P = Real.log 2 ∧
      directedInfo C₁ C₂ P = Real.log 2 ∧
      directedInfo C₂ C₁ P = 0 ∧
      directedInfo C₁ C₂ P ≠ directedInfo C₂ C₁ P := by
  refine ⟨earlyBitChunk, delayedBitChunk, shannonEntropyRVReal_earlyBitChunk,
    shannonEntropyRVReal_delayedBitChunk, directedInfo_earlyBitChunk_delayedBitChunk,
    directedInfo_delayedBitChunk_earlyBitChunk, ?_⟩
  rw [directedInfo_earlyBitChunk_delayedBitChunk, directedInfo_delayedBitChunk_earlyBitChunk]
  exact (Real.log_pos one_lt_two).ne'

/-- **Counterexample to unindexed Corollary 3.1.2 with swapped indices**
(`Papers/arxiv_2510_00079/README.md`, `## Formalization Notes`):
taking $C_i$ to be a constant chunk and $C_j = \mathrm{earlyBitChunk}$ under the uniform
distribution on `Bool` with query $Q = \mathrm{id}$, $\tau = \log 2$, and $\gamma = 0$ satisfies
$\mathrm{PMI}^\star(Q; C_j) = \log 2 \ge \tau$ and
$\mathrm{DI}_{j \to i} = 0 \ge H^\star(C_i) - \gamma$, while
$\mathrm{PMI}^\star(Q; C_i) = 0 < \log 2 = \tau - \gamma$. -/
theorem exists_counterexample_promote_swapped_indices :
    ∃ (C_i C_j : Bool → (Fin 2 → Bool)) (τ γ : ℝ),
      let P := (PMF.uniformFintype Bool).toMeasure
      0 ≤ γ ∧
      τ ≤ taskPMI (id : Bool → Bool) C_j P ∧
      shannonEntropyRVReal C_i P - γ ≤ directedInfo C_j C_i P ∧
      taskPMI (id : Bool → Bool) C_i P < τ - γ := by
  set P := (PMF.uniformFintype Bool).toMeasure
  let c₀ : Fin 2 → Bool := fun _ ↦ false
  let C_i : Bool → (Fin 2 → Bool) := fun _ ↦ c₀
  have hQ : AEMeasurable (id : Bool → Bool) P := aemeasurable_id
  have hi : AEMeasurable C_i P := aemeasurable_const
  have hj : AEMeasurable earlyBitChunk P := Measurable.of_discrete.aemeasurable
  have hPMIj : taskPMI (id : Bool → Bool) earlyBitChunk P = Real.log 2 := by
    rw [taskPMI_eq_sub_condEntropy hQ hj, shannonEntropyRVReal_id_uniformBool]
    have hcomp : (id : Bool → Bool) = (fun f : Fin 2 → Bool ↦ f 0) ∘ earlyBitChunk := rfl
    have hce0 : condEntropyRVReal (id : Bool → Bool) earlyBitChunk P = 0 := by
      rw [hcomp]
      exact condEntropyRVReal_comp_self Measurable.of_discrete hj
    linarith
  have hHi : shannonEntropyRVReal C_i P = 0 := shannonEntropyRVReal_const c₀ P
  have hDIji : 0 ≤ directedInfo earlyBitChunk C_i P := directedInfo_nonneg hj hi
  have hPMIi : taskPMI (id : Bool → Bool) C_i P = 0 := by
    let _ : Fintype Bool := inferInstance
    rw [taskPMI_eq_right_sub_condEntropy hQ hi, hHi, condEntropyRVReal_const_left c₀ hQ, sub_self]
  refine ⟨C_i, earlyBitChunk, Real.log 2, 0, le_rfl, hPMIj.ge, by linarith, ?_⟩
  rw [hPMIi, sub_zero]
  exact Real.log_pos one_lt_two

/-- **Joint non-vacuity of Lemma 3.1 and Corollaries 3.1.1–3.1.2**:
on the uniform `Bool` probability space with query $Q = \mathrm{id}$,
$C_1 = \mathrm{earlyBitChunk}$, and $C_2 = \mathrm{delayedBitChunk}$, we have
$\mathrm{PMI}^\star(Q; C_1) = \log 2 > 0$, $\mathrm{DI}_{1 \to 2} = H^\star(C_2) = \log 2$, and
both the pruning rule (Corollary 3.1.1) and promotion rule (Corollary 3.1.2) hold with
$\tau = \log 2$ and $\gamma = 0$. -/
theorem exists_nontrivial_coupling_and_pruning :
    let P := (PMF.uniformFintype Bool).toMeasure
    0 < taskPMI (id : Bool → Bool) earlyBitChunk P ∧
    shannonEntropyRVReal delayedBitChunk P - 0 ≤
      directedInfo earlyBitChunk delayedBitChunk P ∧
    taskPMI (id : Bool → Bool) delayedBitChunk P ≤ Real.log 2 + 0 := by
  set P := (PMF.uniformFintype Bool).toMeasure
  have hQ : AEMeasurable (id : Bool → Bool) P := aemeasurable_id
  have h1 : AEMeasurable earlyBitChunk P := Measurable.of_discrete.aemeasurable
  have h2 : AEMeasurable delayedBitChunk P := Measurable.of_discrete.aemeasurable
  have hPMI1 : taskPMI (id : Bool → Bool) earlyBitChunk P = Real.log 2 := by
    rw [taskPMI_eq_sub_condEntropy hQ h1, shannonEntropyRVReal_id_uniformBool]
    have hcomp : (id : Bool → Bool) = (fun f : Fin 2 → Bool ↦ f 0) ∘ earlyBitChunk := rfl
    have hce0 : condEntropyRVReal (id : Bool → Bool) earlyBitChunk P = 0 := by
      rw [hcomp]
      exact condEntropyRVReal_comp_self Measurable.of_discrete h1
    linarith
  have hDI : shannonEntropyRVReal delayedBitChunk P - 0 ≤
      directedInfo earlyBitChunk delayedBitChunk P := by
    rw [shannonEntropyRVReal_delayedBitChunk, directedInfo_earlyBitChunk_delayedBitChunk,
      sub_zero]
  refine ⟨by rw [hPMI1]; exact Real.log_pos one_lt_two, hDI, ?_⟩
  exact taskPMI_le_add_of_directedInfo_ge hQ h1 h2 hPMI1.le hDI

end NonVacuityWitnesses

end Papers.arxiv_2510_00079
