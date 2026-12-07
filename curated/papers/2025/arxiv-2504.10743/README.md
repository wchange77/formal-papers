# Robust Gittins for Stochastic Scheduling (`arXiv:2504.10743v1`)

Formalization in Lean 4 of *Robust Gittins for Stochastic Scheduling* (`arXiv:2504.10743v1`) by
Benjamin Moseley, Heather Newman, Kirk Pruhs, and Rudy Zhou. All definitions, examples,
intermediate lemmas, propositions, theorems, and corollaries compiled in the source LaTeX (plus a
formal counterexample and adjusted formulation for a minor integral identity discrepancy noted in
[Formalization Notes](#formalization-notes)) are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms or admitted goals.

## Formalization Notes

1. **Double-counted tail probability in proof of Claim `clm: term-wise-lower-bd` (`general-error-arxiv.tex:124,128`, `arXiv:2504.10743v1`) — repairable proof-step discrepancy**

   - **Compiled statement in source**: Within the proof of `\label{clm: term-wise-lower-bd}`, Equations `\eqref{eq: integrals-expectation}`–`\eqref{eq: term2-lower}` (`general-error-arxiv.tex:124-128`) rewrite
     $$\mathbb{E}\!\left[\min\{P - y, q\}\cdot \mathbf{1}_{\{P > y\}}\right] = \int_0^q \mathbb{P}(P > y + t)\,dt + q \cdot \mathbb{P}(P > y + q).$$
   - **Mathematical issue**: For any nonnegative random variable `P` and `q ≥ 0, y ∈ ℝ`, integrating the tail over `[0, q]` already yields the entire truncated expectation,
     $$\mathbb{E}\!\left[\min\{P - y, q\}\cdot \mathbf{1}_{\{P > y\}}\right] = \int_0^q \mathbb{P}(P > y + t)\,dt,$$
     because every realization with `P > y + q` satisfies `P > y + t` for all `t ∈ [0, q)` and thus already contributes `q` to the integral. Including the additional `+ q · ℙ(P > y + q)` term strictly double-counts the tail mass whenever `q > 0` and `ℙ(P > y + q) > 0`.
   - **Formal counterexample (standard Lean axioms)**: Proved in `Papers/arxiv_2504_10743/RobustGittins.lean`:
     - `Papers.arxiv_2504_10743.integral_add_tail_gt_workGain`: for every `y ≥ 0` and `q > 0`, `μ = Measure.dirac (y + q + 1)` satisfies `IsFiniteSupportNonnegDist μ` and `workGain μ q y < (∫ t in (0 : ℝ)..q, μ.real (Ioi (y + t))) + q * μ.real (Ioi (y + q))` (`q < 2 * q`).
     - `Papers.arxiv_2504_10743.integral_add_tail_gt_workGain_dirac_two`: concrete witness at `μ = Measure.dirac 2`, `y = 0`, `q = 1` (`workGain = 1 < 2`).
   - **Adjusted formulation & downstream impact**: Removing the redundant `+ q · ℙ(P > y + q)` terms in `general-error-arxiv.tex:124-128` yields the exact identity `Papers.arxiv_2504_10743.workGain_eq_intervalIntegral`:
     `workGain μ q y = ∫ t in (0 : ℝ)..q, μ.real (Ioi (y + t))` for all `0 ≤ q`.
     With this sharp identity, monotonicity under `α`-closeness and linear change of variables `u = α * t` preserve the statement of Claim `clm: term-wise-lower-bd` (`termwise_workGain_lower_bound`), Lemma `lem:clairvoyant_compare` (`rgCost_le_cube_gippCost`), and Theorem `thm:clairvoyant_main` (`rgCost_le_pow_six_gippCost`) unchanged.

## Source & Attribution

- **Title**: *Robust Gittins for Stochastic Scheduling*
- **Author(s)**: Benjamin Moseley, Heather Newman, Kirk Pruhs, Rudy Zhou
- **Copyright**: Copyright © 2025 Benjamin Moseley, Heather Newman, Kirk Pruhs, Rudy Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.10743 (`arXiv:2504.10743v1`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section in `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Error measure (`§2`)**: Multiplicative upper-tail `α`-closeness (`AlphaClose`,
  `AlphaCloseFamily`), symmetry (`alphaClose_symm`), monotonicity and `1`-closeness identity
  (`alphaClose_mono`, `alphaClose_one_iff`), multiplicative composition (`alphaClose_trans`),
  separation from the Lévy metric (`exists_levyClose_not_alphaClose`), discrete histogram shifts
  (`alphaClose_of_isCombinedShift`, discrete separation `exists_alphaClose_not_combinedShift`),
  exponential families (`alphaClose_expMeasure`), and Pareto scale/shape families
  (`alphaClose_paretoMeasure`, `not_alphaClose_paretoMeasure_of_lt_shape`).
- **Continuous-time scheduling & Gittins optimality (`§1`, `§3`)**: Finitely-supported nonnegative
  job-size instances (`IsFiniteSupportNonnegDist`, `jobMeasure`), nonanticipatory continuous-time
  policies (`NonanticipatoryPolicy`, `RandomizedPolicy`), quantum schedules (`quantumPolicy`),
  recursive Gittins quanta (`jobQuantumPairs`, `prop: gittins_support`), Weiss prefix-monotonicity
  (`weiss_rank_monotone`), instantaneous argmax equivalence (`gippOrder_instantaneous_argmax`), the
  Megow–Vredeveld closed-form cost (`gippCost_eq_sum_expectation`, `gippCost_eq_sum_investment`,
  `lem: closed-form-gipp`), and an unconditional proof of Gittins optimality over all deterministic
  and randomized nonanticipatory policies (`gippCost_le_expectedCost`, `gippCost_eq_iInf_expectedCost`,
  `gippCost_le_expectedCostRandomized`, `prop: gittins_opt`) via pathwise nonanticipatory
  coupling (`nonanticipatory_two_job_path`) and two-job interference (`twoJobDelay_le_phi`).
- **Non-robustness lower bound (`thm: lower`)**: For universal constant `c = 1 / 30 > 0`, every
  `n ≥ 2` admits a predicted instance `μ_pred` (depending only on `n`) and for every `α > 1` an
  `α`-close true instance `μ_true` with positive finite expected costs
  (`0 < gippCost μ_true μ_true < ⊤`, `gippCost μ_true μ_pred < ⊤`) satisfying
  `(1 / 30) * n * GIPP(μ_true, μ_true) ≤ GIPP(μ_true, μ_pred)` (`gipp_not_robust`, `thm_lower`).
- **Robust Gittins (`alg: clairvoyant-alg`, `thm:clairvoyant_main`)**: `α`-scaled Gittins policy
  (`rgPolicy`), finite-time completion under `α`-closeness (`rg_complete`, `lem:clairvoyant_complete`),
  sharp integral representation (`workGain_eq_intervalIntegral`) and term-wise investment bound
  (`termwise_workGain_lower_bound`, `clm: term-wise-lower-bd`), cubic comparison bound
  `rgCost α μ_true μ_pred ≤ α ^ 3 * gippCost μ_pred μ_pred` (`rgCost_le_cube_gippCost`,
  `lem:clairvoyant_compare`), main competitive bound
  `rgCost α μ_true μ_pred ≤ α ^ 6 * gippCost μ_true μ_true` (`rgCost_le_pow_six_gippCost`), and
  explicit non-vacuity (`robustGittins_nonvacuous`).
- **Formalization note (`## Formalization Notes`)**: In `general-error-arxiv.tex:124,128`, the proof of
  `clm: term-wise-lower-bd` includes a redundant `+ q · ℙ(P > y + q)` term alongside
  `∫_0^q ℙ(P > y + t) dt`; this is refuted under standard Lean axioms by
  `Papers.arxiv_2504_10743.integral_add_tail_gt_workGain` and repaired by
  `Papers.arxiv_2504_10743.workGain_eq_intervalIntegral`, leaving all claims intact.

## Module Map

Root umbrella: [`Papers/arxiv_2504_10743.lean`](Papers/arxiv_2504_10743/) (all declarations reside in
`namespace Papers.arxiv_2504_10743`).

| Module | Contents & Source Sections |
|:--- |:--- |
| [`AlphaClose.lean`](Papers/arxiv_2504_10743/AlphaClose.lean) | `AlphaClose`, `AlphaCloseFamily`, `lem: dist_sym`, `lem: dist_mono`, `lem: dist_comp`, Lévy metric separation (`§2.1`, `§2.3`) |
| [`DistributionExamples.lean`](Papers/arxiv_2504_10743/DistributionExamples.lean) | `discreteDist`, vertical/horizontal/combined shifts (`prop: shift`, `prop: shift_ex`), `expMeasure` & `paretoMeasure` bounds (`§2.2`) |
| [`NonanticipatorySchedule.lean`](Papers/arxiv_2504_10743/NonanticipatorySchedule.lean) | `IsFiniteSupportNonnegDist`, `jobMeasure`, `NonanticipatoryPolicy`, `RandomizedPolicy`, `completionTime`, `expectedCost`, `quantumPolicy` (`§1`, `§3`) |
| [`GittinsPolicy.lean`](Papers/arxiv_2504_10743/GittinsPolicy.lean) | `workGain`, `investment`, `rank`, `maxRank`, `weiss_rank_monotone`, `jobQuantumPairs` (`prop: gittins_support`), `gippOrder`, `gippPolicy`, `gippBlock` (`§3`) |
| [`GittinsClosedForm.lean`](Papers/arxiv_2504_10743/GittinsClosedForm.lean) | `scaledQuantumContrib`, `completionTime_scaledGipp_toReal`, `expectedCost_scaledGipp_eq`, `gippCost_eq_sum_expectation`, `gippCost_eq_sum_investment` (`lem: closed-form-gipp`) |
| [`NonanticipatoryCoupling.lean`](Papers/arxiv_2504_10743/NonanticipatoryCoupling.lean) | Hitting times and two-job pathwise nonanticipatory coupling (`nonanticipatory_eq_until`, `nonanticipatory_two_job_path`) |
| [`TwoJobGittinsDelay.lean`](Papers/arxiv_2504_10743/TwoJobGittinsDelay.lean) | Pairwise interference potential `phi`, recursive delay `twoJobDelay`, `twoJobDelay_le_phi` |
| [`GittinsOptimality.lean`](Papers/arxiv_2504_10743/GittinsOptimality.lean) | Unconditional optimality of Gittins (`gippCost_le_expectedCost`, `gippCost_eq_iInf_expectedCost`, `gippCost_le_expectedCostRandomized`, `prop: gittins_opt`) |
| [`LowerBound.lean`](Papers/arxiv_2504_10743/LowerBound.lean) | Two-point instance and `Ω(n)` competitive-ratio lower bound (`gipp_not_robust`, `thm_lower`, `thm: lower`) |
| [`RobustGittins.lean`](Papers/arxiv_2504_10743/RobustGittins.lean) | `rgPolicy`, `rg_complete`, `workGain_eq_intervalIntegral`, `integral_add_tail_gt_workGain`, `termwise_workGain_lower_bound`, `rgCost_le_cube_gippCost`, `rgCost_le_pow_six_gippCost`, `robustGittins_nonvacuous` (`§4`) |

## Canonical Upstream Carriers Reused

- `ProbabilityTheory.cdf` and `Measure.eq_of_cdf` (`Mathlib.Probability.CDF`)
- `ProbabilityTheory.levyDist` (`PaperLib.Probability.Cdf.LevyDistance`)
- `expMeasure` (`TauCeti.Probability.Distributions.Exponential.Basic`)
- `paretoMeasure` (`TauCeti.Probability.Distributions.Pareto.Basic`)
- `Measure.pi` (`Mathlib.MeasureTheory.Constructions.Pi`)
- `ProbabilityTheory.cond` (`Mathlib.Probability.ConditionalProbability`)
