module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Lili Mou, "Cactus:
   Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative Sampling",
   arXiv:2604.04987 (v1), https://arxiv.org/abs/2604.04987. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04987.SpeculativeSampling
public import Papers.arxiv_2604_04987.ConstrainedOptimization
public import Papers.arxiv_2604_04987.DivergenceBound
public import Papers.arxiv_2604_04987.TasAndCactus

/-!
# Cactus: Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative Sampling

Umbrella formalization of the theoretical results of Yongchang Hao and Lili Mou, *Cactus:
Accelerating Auto-Regressive Decoding with Constrained Acceptance Speculative Sampling*
(`arXiv:2604.04987v1`), proved under standard Lean axioms.

## Scope

The formalization covers all theoretical statements in Sections 2.1–2.3 and Appendix A of
`arXiv:2604.04987v1`:
- Generalized speculative sampling, optimal acceptance rates, one-step target recovery, and
  autoregressive equivalence for the repaired bonus-token rule (`SpeculativeSampling.lean`).
- Constrained optimization over probability mass functions with an $f$-divergence budget,
  proportional reallocation optimality, and uniqueness (`ConstrainedOptimization.lean`).
- Worst-case overall divergence envelope $\Gamma$, monotonicity, continuity, vanishing at $0$, and
  KL specialization (`DivergenceBound.lean`).
- Typical acceptance sampling (TAS) cross-entropy decomposition and optimality, the quadratic
  Cactus threshold, low-probability conservativeness, and concrete $\mathrm{Fin}\,3$ witnesses
  (`TasAndCactus.lean`).

Sections 3–5, Appendices B–C, and empirical benchmark plots report experimental LLM evaluations and
qualitative case studies, which lie outside mathematical formalization.

## Main declarations

- `Papers.arxiv_2604_04987.cactus_end_to_end_pipeline`: unified pipeline theorem combining
  repaired multi-token target equivalence, constrained KL optimality of `propDist`, controlled
  overall KL divergence via `gammaBound`, TAS cross-entropy optimality, and Cactus low-probability
  conservativeness.

## Source correspondence

- `\label{thm:generalization}`, `\label{alg:generalization}` (`SpeculativeSampling`):
  `specOneStep_eq_target`, `specAcceptRate_le_of_specOneStep`,
  `expectedAcceptRate_le_of_specOneStep`, `repairedAlgGenerate_eq_autoregressiveLaw`,
  `literalAlgGenerate_counterexample`.
- `\label{lem:minimal-div}`, `\label{thm:general-solution}` (`ConstrainedOptimization`):
  `minimalDiv_subset_opt`, `minimalDiv_subset_unique`, `pmfFDiv_propDist_le`,
  `optGamma_eq_root_of_lt_one`, `optGamma_unique_root`, `general_solution_isOptimal`,
  `theorem2_kl_no_root_counterexample`, `theorem2_flat_convex_suboptimal_root`,
  `lemma1_flat_convex_nonunique_counterexample`.
- `\label{thm:hbound}` (`DivergenceBound`):
  `algOverallDist_between_of_propDist`, `pmfFDiv_algOverallDist_propDist_le`, `hbound_theorem`,
  `hbound_theorem_kl`, `hbound_fin_three_witness`, `theorem3_gamma_zero_flat_counterexample`.
- `\label{thm:tas}`, `\label{thm:conservative}`
  (`TasAndCactus`): `tas_crossEntropy_decomp`, `tas_two_point_opt`, `tas_feasible_isOptimal`,
  `tasOptGamma_eq_one_iff`, `tasOptGamma_eq_min_ratio`, `bernoulliKL_taylor2_eq`,
  `bernoulliKLTaylor2_cactusGammaRaw`, `cactus_conservative`, `tas_and_cactus_fin_three_witness`,
  `tas_ratio_mode_counterexample`, `tas_two_point_min_counterexample`.

## Formalization Notes

Compiled-source discrepancies verified with explicit finite-alphabet counterexamples are documented
in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Real Set

namespace Papers.arxiv_2604_04987

/-- End-to-end theoretical pipeline combining repaired multi-token speculative equivalence,
single-step constrained KL optimality of `propDist`, the global KL divergence bound `gammaBound`,
TAS optimality, and low-probability conservativeness of the quadratic Cactus approximation. -/
theorem cactus_end_to_end_pipeline {V : Type*} [Fintype V] [DecidableEq V]
    (m K : ℕ) (pSeq hSeq : List V → PMF V) (pfx : List V)
    (p q : PMF V) {δ : ℝ} (hδ : 0 ≤ δ) (n : V) :
    let fKL : ℝ → ℝ := fun t ↦ t * Real.log t
    let hOpt : V → PMF V := fun i ↦ propDist q i (optGamma q fKL δ i)
    let Γ : ℝ → ENNReal := gammaBound fKL p q
    (repairedAlgGenerate m K pSeq (fun ctx ↦ specAcceptRate (pSeq ctx) (hSeq ctx))
      (fun ctx x ↦ specAcceptRate_nonneg (pSeq ctx) (hSeq ctx) x)
      (fun ctx x ↦ specAcceptRate_le_one (pSeq ctx) (hSeq ctx) x)
      (fun ctx ↦ specRecoverDist (pSeq ctx) (hSeq ctx)) hSeq pfx =
      autoregressiveLaw hSeq K pfx) ∧
    (IsFeasibleDiv q fKL δ (hOpt n) ∧
      ∀ h : PMF V, IsFeasibleDiv q fKL δ h →
        acceptObjective p h n ≤ acceptObjective p (hOpt n) n) ∧
    (ContinuousOn Γ (Set.Ici 0) ∧ MonotoneOn Γ (Set.Ici 0) ∧ Γ 0 = 0 ∧
      @InformationTheory.klDiv V ⊤ (@PMF.toMeasure V ⊤ (algOverallDist p hOpt))
          (@PMF.toMeasure V ⊤ q) ≤
        min (Γ δ)
          (@InformationTheory.klDiv V ⊤ (@PMF.toMeasure V ⊤ p) (@PMF.toMeasure V ⊤ q))) ∧
    (∃ hTas : PMF V, (hTas n).toReal = tasOptGamma q δ n ∧ IsFeasibleCrossEntropy q δ hTas ∧
      ∀ h : PMF V, IsFeasibleCrossEntropy q δ h →
        acceptObjective p h n ≤ acceptObjective p hTas n) ∧
    (optGamma q fKL δ n ≤ 1 / 2 →
      IsFeasibleDiv q fKL δ (cactusDist q δ n) ∧ cactusGamma q δ n ≤ optGamma q fKL δ n) := by
  let fKL : ℝ → ℝ := fun t ↦ t * Real.log t
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) fKL := convexOn_mul_log
  have hcvxIoi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fKL :=
    hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hf1 : fKL 1 = 0 := by simp [fKL]
  obtain ⟨hcont, hmono, hzero, hbd⟩ := hbound_theorem_kl p q
  obtain ⟨hTas, hTas_n, hTas_feas, _, hTas_opt⟩ := tas_feasible_isOptimal p q δ n
  refine ⟨repairedAlgGenerate_eq_autoregressiveLaw m K pSeq hSeq pfx,
    general_solution_isOptimal hcvxIoi hf1 p q δ n,
    ⟨hcont, hmono, hzero, hbd δ hδ⟩,
    ⟨hTas, hTas_n, hTas_feas, hTas_opt⟩,
    fun hhalf ↦ ?_⟩
  obtain ⟨hc_feas, hc_le, _⟩ := cactus_conservative q n hδ hhalf
  exact ⟨hc_feas, hc_le⟩

end Papers.arxiv_2604_04987
