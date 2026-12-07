# Limit Laws for Consensus Protocols on the Complete Graph

Lean 4 formalization of `arXiv:2605.19131v2` verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source of Julian
Becker and Konstantinos Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph*
(`arXiv:2605.19131v2`, `main.tex`), together with their public counterexample theorems under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and the corresponding amended
statements formalized in `namespace Papers.arxiv_2605_19131`.

1. **Direction of stochastic dominance in Lemma 1.12 (`\label{lem: lower and upper bound runtime}`,
   `main.tex:511–513`)**:
   - *Compiled statement*: For `x, x' ∈ [1/2, 1]` with `x ≤ x'`, `R_n(x n) ≲ R_n(x' n)` (where
     `Z₁ ≲ Z₂` is defined at line 510 by `P(Z₁ ≤ z) ≥ P(Z₂ ≤ z)`, equivalently
     `P(Z₁ ≥ z) ≤ P(Z₂ ≥ z)`, for every `z ∈ ℝ`).
   - *Analysis & counterexample*: Increasing the initial majority fraction `x' ≥ x` stochastically
     increases `M_t = max(X_t, n - X_t)` (`M_t(x n) ≲ M_t(x' n)` as proved in lines 986–1014), which
     decreases rather than increases the remaining consensus runtime. At `n = 2`, `x = 1/2`, and
     `x' = 1`, `P(R_2(1) ≥ 1) = 1 > 0 = P(R_2(2) ≥ 1)`, giving a counterexample to
     `R_n(x n) ≲ R_n(x' n)` for every majority-type update function
     (`Papers.arxiv_2605_19131.not_stochLe_consensusTime_unrepaired`,
     `Papers.arxiv_2605_19131.not_stochLe_consensusTime_unrepaired_kMajThree`, and
     `Papers.arxiv_2605_19131.not_stochLe_consensusTime_unrepaired_witness`).
   - *Repair*: Reversing the inequality to `R_n(x' n) ≲ R_n(x n)` holds for all `1 ≤ n` and
     `1/2 ≤ x ≤ x' ≤ 1` (`Papers.arxiv_2605_19131.stochLe_consensusTime_of_le` and
     `Papers.arxiv_2605_19131.stochLe_canonicalRuntime_of_le`) via folded-binomial monotonicity of
     `majorityCount` (`Papers.arxiv_2605_19131.IsConsensusProcess.stochLe_majorityCount`), and
     provides the exact direction needed in the proof of Theorem 1.3 at `main.tex:570–579`.

2. **Sub-macroscopic bias growth `d = o(√n)` and integer-boundary support in Corollary 1.7
   (`\label{cor: concentration for large d}`, `main.tex:326–336`)**:
   - *Compiled statement*: For `X_0 = n / 2 + d √n` with `d = ω(1)` and
     `0 < d ≤ (1/2 - ε) √n` for some `0 < ε < 1/2`, whp `D_n(X_0) = X` and
     `R_n(X_0) ∈ {s_{n, d} - 1, s_{n, d}}`, where
     `s_{n, d} = ⌈(1/2) log_γ(n / d^2) + log_m ln n + g((1/2) log_γ(n / d^2))⌉`.
   - *Analysis & counterexamples*: (a) When `d_n = (1/2 - ε) √n` grows linearly in `√n`, `n / d_n^2`
     remains bounded rather than tending to `∞`, so the linearization around `1/2` cannot take
     `a → ∞`; for every majority-type update function (including `m = 2` / `3`-majority), choosing
     sufficiently small `ε ∈ (0, 1/2)` makes both `P(R_n(X_0) ∈ {s_{n, d} - 1, s_{n, d}}) → 0` and
     `P(R_n(X_0) ∈ {s_{n, d} - 2, s_{n, d} - 1, s_{n, d}}) → 0` along `d_n = (1/2 - ε) √n`
     (`Papers.arxiv_2605_19131.not_largeBias_twoPoint_of_linear_sqrt`,
     `Papers.arxiv_2605_19131.not_largeBias_twoPoint_of_linear_sqrt_kMajUpdate_three`,
     `Papers.arxiv_2605_19131.not_largeBias_threePoint_of_linear_sqrt`, and
     `Papers.arxiv_2605_19131.not_largeBias_threePoint_of_linear_sqrt_kMajUpdate_three`).
     (b) Even for `1 ≪ d_n ≪ √n`, the proof at lines 742–746 gives
     `⌈W_n - 1 - o⋆(1)⌉ ≤ R_n(X_0) ≤ ⌈W_n - 1 + o⋆(1)⌉` (`W_n = largeBiasCenter f m γ n (d_n)`),
     so `tendsto_largeBias_dominatingOpinion_and_runtime_sandwich` (`δ = 1/4`) concentrates on the
     interval `[⌈W_n - 5/4⌉, ⌈W_n - 3/4⌉]` of at most two consecutive integers (matching the
     "at most two values" prose at lines 120 and 325). When `W_n` lies near an integer
     `s_{n, d} - 1` from above (`s_{n, d} = ⌈W_n⌉`), `⌈W_n - 1 - δ⌉ = s_{n, d} - 2`, while the
     uniform 3-point envelope `{s_{n, d} - 2, s_{n, d} - 1, s_{n, d}}` covers both cases.
   - *Repair*: Generalizing `X_0 = n / 2 + d √n + o(d √n)` and assuming `d_n → ∞` and
     `d_n = o(√n)` (with `W_n = largeBiasCenter f m γ n (d_n)` and
     `s_{n, d} = largeBiasCeil f m γ n (d_n)`), whp `D_n(X_0) = X` and `R_n(X_0)` lies in
     `[⌈W_n - 1 - δ⌉, ⌈W_n - 1 + δ⌉]` for every `δ > 0`
     (`Papers.arxiv_2605_19131.tendsto_largeBias_dominatingOpinion_and_runtime_sandwich`, giving
     at most two values for `0 < δ < 1/2`), lies unconditionally in the uniform 3-point envelope
     `{s_{n, d} - 2, s_{n, d} - 1, s_{n, d}}`
     (`Papers.arxiv_2605_19131.tendsto_largeBias_dominatingOpinion_and_threePoint_runtime`), and
     refines to the two-point set `{s_{n, d} - 1, s_{n, d}}` whenever `W_n` stays uniformly bounded
     away from integers from above
     (`Papers.arxiv_2605_19131.tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime`).

3. **Leading coefficient `β` for even sample sizes and convexity / `γ > 1` hypotheses in Section 3
   (`\label{sec:examples}`, `main.tex:102, 1581–1694`)**:
   - *Compiled statements*: Line 102 and lines 1597–1675 state `β = C(k, ⌊k/2⌋)` for `k-maj` and
     `β = P(K = k₁) C(k₁, ⌊k₁/2⌋)` for `rand-k-maj` (`k₁ = min supp(K)`), while lines 1590–1595 and
     1676–1694 state that `k-neighb-rand` is of majority type for any symmetric `Q` on
     `{2, …, k - 1}`.
   - *Analysis & counterexamples*: (a) For even `k` in `k-maj` (where `f_k = f_{k-1}` by uniform
     tie-breaking), the `x^{k/2}` term carries a factor `1/2`, giving `(1/2) C(k, k/2) = C(k - 1, k/2 - 1)`
     (`3` rather than `6` at `k = 4`:
     `Papers.arxiv_2605_19131.not_isMajorityTypeWith_kMajUpdate_four_unhalved`); similarly in
     `rand-k-maj`, when `k₁` is odd and `P(K = k₁ + 1) > 0`, both `K = k₁` and `K = k₁ + 1`
     contribute to `x^{⌈k₁/2⌉}`
     (`Papers.arxiv_2605_19131.not_isMajorityTypeWith_randKMajUpdate_three_four_naive`). Note that
     `m` and `γ` are unaffected, so the runtime and dominating-opinion limit laws for `k-maj` hold as
     stated. (b) In `k-neighb-rand`, for `k = 6` and `Q ~ Unif{2, 5}` (symmetric on `{2, 3, 4, 5}`),
     `γ = 15/16 < 1` and `f` fails convexity on `[0, 1/2]`
     (`Papers.arxiv_2605_19131.not_isMajorityType_kNeighbRandUpdate_six_two_five`).
   - *Repair*: `Papers.arxiv_2605_19131.isMajorityTypeWith_kMajUpdate` and
     `Papers.arxiv_2605_19131.isMajorityTypeWith_randKMajUpdate` establish the exact leading
     coefficients for all `k ≥ 3` and bounded `K ≥ 3`, while
     `Papers.arxiv_2605_19131.isMajorityTypeWith_kNeighbRandUpdate` proves `IsMajorityTypeWith`
     under explicit `ConvexOn ℝ (Icc 0 (1/2))` and `1 < γ` hypotheses (instantiated unconditionally
     on the sub-majority example `k = 5`, `Q ~ Unif{2, 4}` in
     `Papers.arxiv_2605_19131.isMajorityTypeWith_kNeighbRandUpdate_five_two_four`).

## Source & Attribution

- **Title**: *Limit Laws for Consensus Protocols on the Complete Graph*
- **Author(s)**: Julian Becker, Konstantinos Panagiotou
- **Copyright**: Copyright © 2026 Julian Becker, Konstantinos Panagiotou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19131 (`arXiv:2605.19131v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, multi-phase lemmas, limit theorems,
corollaries, and concrete majority-type protocol families in Julian Becker and Konstantinos
Panagiotou, *Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2605_19131` and re-exported via `Papers/arxiv_2605_19131.lean`.

Inline TikZ plots in `Figure 1` and `Figure 2` are
illustrative depictions of `f_k`, the limiting fluctuation density `h(-log_γ |Z|)`, and
`\overline{g}(x) = g(x) - 2 inf g + sup g` (`k = 3, 5, 7`), whose analytical definitions and
qualitative properties are proved in `Protocols.lean`, `SchroderLimit.lean`, `FluctuationProfile.lean`,
and `SubsequenceTailLaws.lean`. Statement discrepancies identified in the compiled TeX source,
together with counterexamples on genuine carriers and adjusted formulations, are documented in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2605_19131.lean`: Umbrella module re-exporting all 16 modules below.
- `Papers/arxiv_2605_19131/Defs.lean`: Core definitions (`Opinion`, `IsMajorityTypeWith`,
  `IsMajorityType`, `auxG`, `auxH`, `consensusLaw`, `IsConsensusProcess`, `minorityCount`,
  `majorityCount`, `consensusTimeENat`, `consensusTime`, `canonicalRuntime`, `dominatingOpinion`,
  `cltMean`, `cltVar`, `asympVar`, `middleConst`, `IsInitialConfig`, `StochasticallyBounded`,
  `IsLittleOStar`, `HoldsWithProbOneSubOStar`, `StochLe`).
- `Papers/arxiv_2605_19131/UpdateFunction.lean`: Smooth `[0, 1]` properties of majority-type
  update functions (`f(0) = 0`, `f(1/2) = 1/2`, `f(1) = 1`, strict monotonicity on `[0, 1]`, and
  iterated Taylor bounds near `0` and `1/2`).
- `Papers/arxiv_2605_19131/SchroderLimit.lean`: **Lemma 1.14**,
  double-limit existence via `iterLogLim`, `1`-periodicity, and continuity of `auxG`.
- `Papers/arxiv_2605_19131/FluctuationProfile.lean`: **Lemma 1.15**,
  Karlin–McGregor Schröder-coordinate convexity, strict monotonicity, injectivity of `auxH`, and
  boundedness of `auxG` (`sSup_auxG_sub_sInf_auxG_lt_one`, `auxG_bounded`).
- `Papers/arxiv_2605_19131/Protocols.lean`: Concrete protocol families in Section 3: `k`-majority (`kMajUpdate` and Stirling slope asymptotic), randomized
  `k`-majority (`randKMajUpdate`), and random-threshold `k`-neighbor (`kNeighbRandUpdate`), plus
  parameter counterexamples.
- `Papers/arxiv_2605_19131/MarkovChainAPI.lean`: Markov shift factorization, conditional binomial
  transition expectations and variances, and Hoeffding step concentration for `IsConsensusProcess`.
- `Papers/arxiv_2605_19131/MarkovCoupling.lean`: Opinion reversal symmetry `Y_t = n - X_t`,
  almost-sure finite consensus and `dominatingOpinion` dichotomy, folded-binomial monotonicity of
  `majorityCount`, and **Lemma 1.12** with a
  counterexample to the reversed inequality.
- `Papers/arxiv_2605_19131/EarlyPhaseCLT.lean`: **Lemma 1.8**, characteristic-
  function proof of early-round Gaussian convergence and uniform Pólya upper-tail convergence for
  `majorityCount`.
- `Papers/arxiv_2605_19131/MiddlePhases.lean`: **Lemma 1.9**,
  Hoeffding step concentration (`IsConsensusProcess.measureReal_abs_sub_ge_le`) and a telescoping
  union bound (`sum_two_mul_exp_neg_two_sq_le`) bounding rescaled fluctuations across `t ≥ 0`.
- `Papers/arxiv_2605_19131/MiddleTransition.lean`: **Lemma 1.10**,
  **Lemma 2.1**, and **Lemma 1.11**.
- `Papers/arxiv_2605_19131/EndingPhase.lean`: **Lemma 2.3** (`\label{lem: threshold sqrt(n)}` with
  `n^{(m-1)/m}` threshold), **Lemma 2.4**, and **Lemma 2.2**.
- `Papers/arxiv_2605_19131/EndingRuntime.lean`: **Lemma 1.13** across all majority-type orders `m ≥ 2`.
- `Papers/arxiv_2605_19131/DominatingLimit.lean`: Symmetry at `X_0 = n / 2`, explicit Gaussian
  density integral, multi-phase runtime/domination sandwich, and **Theorem 1.2**.
- `Papers/arxiv_2605_19131/RuntimeLimit.lean`: **Theorem 1.3**,
  **Corollary 1.4**, and unconditional `k`-majority witnesses.
- `Papers/arxiv_2605_19131/SubsequenceTailLaws.lean`: Constructive fractional-part subsequence
  realization, **Corollary 1.5**, full-`ℤ` support, and **Lemma 1.6**.
- `Papers/arxiv_2605_19131/LargeBiasConcentration.lean`: **Corollary 1.7**, non-integer 2-point refinement, linear-`√n`
  counterexamples, and explicit Section 1 `k`-majority (`k ≥ 3`) and `3`-majority limit theorems.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2605_19131`) |
| --- | --- |
| Definition 1.1 (`\label{def: majority-type}`, L152–166) | `IsMajorityTypeWith`, `IsMajorityType` |
| Theorem 1.2 (`\label{thm: X wins}`, L251–260) | `tendsto_measureReal_dominatingOpinion_X`, `tendsto_measureReal_dominatingOpinion_Y`, `runtimeLimit_kMajUpdate_three_witness`, `runtimeLimit_kMajUpdate_five_witness` |
| Theorem 1.3 (`\label{thm: main result}`, L272–288) | `tendsto_sSup_runtime_tail_sub_auxG`, `runtimeLimit_kMajUpdate_three_witness`, `runtimeLimit_kMajUpdate_five_witness` |
| Corollary 1.4 (`\label{cor: main 2}`, L291–296) | `stochasticallyBounded_consensusTime_sub` |
| Corollary 1.5 (`\label{cor: main 1}`, L304–315) | `tendstoInDistribution_runtime_sub_floor_along`, `exists_strictMono_fract_convergent`, `measureReal_limit_runtime_eq_pos`, `subsequenceTailLaws_kMajUpdate_three_witness`, `subsequenceTailLaws_kMajUpdate_five_witness` |
| Lemma 1.6 (`\label{lem: tails Z}`, L317–324) | `exists_limit_runtime_tail_bounds_auxH` |
| Corollary 1.7 (`\label{cor: concentration for large d}`, L326–336) | `tendsto_largeBias_dominatingOpinion_and_threePoint_runtime`, `tendsto_largeBias_dominatingOpinion_and_twoPoint_runtime`, `stochasticallyBounded_consensusTime_sub_largeBias`, `largeBiasConcentration_kMajUpdate_three_witness`, `largeBiasConcentration_kMajUpdate_five_witness` |
| Lemma 1.8 (`\label{lem: CLT}`, L371–384) | `tendstoInDistribution_cltNormalized`, `tendstoInDistribution_majorityCount_cltNormalized`, `tendsto_sSup_majorityCount_sub_gaussian` |
| Lemma 1.9 (`\label{lem: MiddlePhases}`, L413–419) | `measureReal_middlePhasePathEvent_ge`, `IsConsensusProcess.measureReal_middlePhases_ge`, `IsConsensusProcess.measureReal_leadProcess_middlePhases_ge` |
| Lemma 1.10 (`\label{lem: T_2}`, L435–450) | `exists_t2_iterate_bounds` |
| Lemma 1.11 (`\label{lem: T_2 consequence}`, L487–504) | `exists_t3_sandwich_holdsWithProbOneSubOStar` |
| Lemma 1.12 (`\label{lem: lower and upper bound runtime}`, L511–513) | `stochLe_consensusTime_of_le`, `stochLe_canonicalRuntime_of_le`, `not_stochLe_consensusTime_unrepaired_witness` |
| Lemma 1.13 (`\label{lem: lower and upper bound runtime 2}`, L516–523) | `exists_endingPhase_runtime_bounds_uniform`, `exists_endingPhase_runtime_bounds_x₀` |
| Lemma 1.14 (`\label{lem: prop of g}`, L533–539) | `IsMajorityTypeWith.tendsto_auxGInner_sub_uniform`, `IsMajorityTypeWith.auxG_add_int`, `IsMajorityTypeWith.continuous_auxG`, `IsMajorityTypeWith.auxG_bounded` |
| Lemma 1.15 (`\label{lem: prop of h}`, L541–547) | `IsMajorityTypeWith.strictMono_auxH`, `IsMajorityTypeWith.injective_auxH` |
| Lemma 2.1 (`\label{lem: l and u close}`, L580–585) | `exists_lowerFracVal_upperFracVal_close_uniform`, `l_and_u_close_holdsWithProbOneSubOStar` |
| Lemma 2.2 (`\label{lem: ending phase concentration}`, L1017–1023) | `endingPhase_concentration_uniform` |
| Lemma 2.3 (`\label{lem: threshold sqrt(n)}`, L1029–1038) | `endingCritThreshold`, `threshold_critical_zero_prob_le`, `threshold_critical_pos_prob_le` |
| Lemma 2.4 (`\label{lem: aux lem 2.5}`, L1101–1110) | `endingStepConc_prob_ge`, `tendsto_endingStepConc_uniform` |
| Section 3 (`\label{sec:examples}`, L1581–1694) | `isMajorityTypeWith_kMajUpdate`, `tendsto_kMajSlope_div_sqrt`, `isMajorityTypeWith_randKMajUpdate`, `isMajorityTypeWith_kNeighbRandUpdate`, `isMajorityTypeWith_kNeighbRandUpdate_five_two_four` |
