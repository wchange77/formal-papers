# Supermartingale Certificates for Quantitative Omega-regular Verification and Control (`arXiv:2505.18833`)

Lean 4 formalization of *Supermartingale Certificates for Quantitative Omega-regular Verification
and Control* by Thomas A. Henzinger, Kaushik Mallik, Pouya Sadeghi, and Đorđe Žikelić
(`arXiv:2505.18833`). All definitions, theorems, propositions, remarks, examples, and synthesis
soundness guarantees from the compiled source (`main.tex`) are formalized and proved unconditionally
under standard Lean axioms, with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Supermartingale Certificates for Quantitative Omega-regular Verification and Control*
- **Author(s)**: Thomas A. Henzinger, Kaushik Mallik, Pouya Sadeghi, Đorđe Žikelić
- **Copyright**: Copyright © 2025 Thomas A. Henzinger, Kaushik Mallik, Pouya Sadeghi, Đorđe Žikelić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18833 (`arXiv:2505.18833`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2505_18833` and are re-exported by
`Papers.arxiv_2505_18833`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §2.1 SDS, path measure, invariants, LTL specs | `Defs.lean` | `SDS`, `SDS.pathMeasure`, `SDS.pathMeasure_eq_markovChainLaw`, `SDS.IsReachable`, `SDS.IsInvariant`, `Spec`, `always`, `eventually`, `untilSpec`, `safe`, `reach`, `buchi` |
| §2.2 Atomic labeling, LDBA, rejecting states, product SDS | `Defs.lean` | `AtomicLabeling`, `LDBA`, `LDBA.rejectStates`, `LDBA.not_frequently_accept_of_mem_rejectStates`, `LDBA.AcceptsSpec`, `SDS.product`, `ProductController`, `productPathMeasure`, `finiteMemoryPathMeasure` |
| Proposition 1 (`thm:product`, §2.2) | `Product.lean` | `product_spec_prob_ge_buchi`, `product_spec_prob_ge_buchi_finiteMemory` |
| §2.2 Strict inequality witness (`F G a`) | `Product.lean` | `fgLDBA`, `fgLDBA_acceptsSpec`, `fgLDBA_strict_inequality` |
| §3.2 Eq. (`eq:eq1`): Repulsing supermartingale (Wang et al. 2021, Thm. 5.1) | `Supermartingale.lean` | `repulsing_supermartingale_safe_ge` |
| §3.2 Eq. (`eq:eq2`): Büchi liveness supermartingale (Chakarov et al. 2016) | `Supermartingale.lean` | `SDS.stopped`, `buchi_liveness_supermartingale_prob_eq_one` |
| Definition 1 (`def:certificate`, §3.2) | `Certificate.lean` | `SafetyCond`, `FiniteMemoryLDBSMCertificate`, `LDBSMCertificate`, `FiniteMemoryLDBSMCertificate.probBound` |
| Theorem 1 (`thm:soundness`, `eq:soundness`, §3.2) | `Certificate.lean` | `ldbsm_soundness`, `ldbsm_soundness_finiteMemory` |
| Remark 1 (`rem:incompleteness`, §3.2) | `Certificate.lean` | `ldbsm_threshold_strict_lt_one`, `heavyTailCountdownSDS`, `ranking_liveness_incomplete` |
| §4 Step 1–3 templates, moment projection, box-vertex bounds, Putinar/Farkas certificates | `Synthesis.lean` | `PutinarEntailmentCert`, `FarkasEntailmentCert`, `projectExpectedPoly`, `integral_mvPolynomial_eval_elim`, `affine_mem_Icc_of_boxVertices`, `prenex_universal_lifting_sound`, `PolySDS`, `PolyTemplate`, `PolyControllerTemplate`, `PolyQEntSolution`, `PolyQEntSolution.toCertificate` |
| Theorem 2 (`thm:alg:soundness`, §4) | `Synthesis.lean` | `verification_algorithm_soundness`, `control_algorithm_soundness` |
| Example 1 (`ex:random walk:1`) & Example 2 (`ex:random walk:2`, Fig. 1) | `Examples.lean` | `uniformIccMeasure`, `randomWalkSDS`, `randomWalkTargetSpec`, `targetLabeling`, `gfTargetLDBA`, `gfTargetLDBA_rejectStates_empty`, `gfTargetLDBA_acceptsSpec` |
| Example 3 (§3.2) & Theorem 1 witness | `Examples.lean` | `example3_unbounded_q1_counterexample`, `example3Certificate`, `example3_probBound_ge`, `example3_soundness_guarantee` |
| §5 Controlled random walk `𝒮^rw_c` & Theorem 2 witnesses | `Examples.lean` | `controlledRWPolySDS`, `controlledRWTemplate`, `controlledRWCtrlPoly`, `controlledRWSolution`, `controlledRW_verification_witness`, `controlledRW_control_witness` |

### Upstream Library Reuse

- **CSLib**: `LDBA` directly extends `Cslib.Automata.NA.Buchi` (`Cslib.Computability.Automata.NA.Basic`) and uses `Cslib.ωSequence` and `Cslib.Automata.ωAcceptor.Accepts` for infinite-word acceptance.
- **TauCeti**: `SDS.pathMeasure_eq_markovChainLaw` equates `SDS.pathMeasure` to `TauCeti.Probability.markovChainLaw` (`TauCeti.Probability.Process.MarkovChain`), and `uniformIccMeasure` pulls back `TauCeti.Probability.uniformMeasure` (`TauCeti.Probability.Distributions.Uniform.Basic`).
- **Mathlib**: Uses `MeasureTheory.Measure.infinitePi` for i.i.d. disturbance laws, `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` (Hoeffding's lemma) to prove `repulsing_supermartingale_safe_ge` unconditionally, and `MvPolynomial` for polynomial templates and Putinar/Farkas Positivstellensatz certificates.

## Formalization Notes

Two minor discrepancies in the compiled source (`arXiv:2505.18833`, `main.tex`) were identified and
repaired during formalization, each accompanied by a compiling counterexample and a sharp repair:

1. **Example 3 invariant in `q₁` (`main.tex:535-540`, `arXiv:2505.18833`)**:
   Example 3 states that the invariant `I` in `q₀` is `73 + (1/2) x` (i.e., `73 + (1/2) x ≥ 0`) and
   in `q₁` is the constant `0` (i.e., `0 ≥ 0`, all `x ∈ ℝ`), while setting
   `V^live(x, q₁) = 4747/128 - (1/256) x`. Because Condition (d) (`L1`) of Definition 1 requires
   `V^live(x, q) ≥ 0` on all of `I`, this literal specification fails at `(9495, q₁) ∈ I`, where
   `V^live(9495, q₁) = -1/256 < 0` (verified in `Papers.arxiv_2505_18833.example3_unbounded_q1_counterexample`).
   Tightening the `q₁`-slice of `I` to the inductive half-line `{x | 1 - x ≥ 0}` — which is
   preserved by every transition into `q₁` since transitions to `q₁` occur only from `x ≤ 0` with
   `w ∈ [-2, 1]` — satisfies all six conditions (a)–(f) of Definition 1 while keeping Example 3's
   exact `V^safe`, `V^live`, and all six constants (`η^S = -8`, `ε^S = 5/32`, `M^S = 1`,
   `β^S = -11/32`, `ε^L = 3/8`, `M^L = 260`), certifying `ℙ^{𝒮^rw}[G F (x ≤ 0)] ≥ 1 - e⁻¹⁰ ≥ 0.9999`
   (`Papers.arxiv_2505_18833.example3Certificate`, `Papers.arxiv_2505_18833.example3_soundness_guarantee`).

2. **Section 4, Step 2(A)(i) disturbance elimination (`main.tex:609-622`, `arXiv:2505.18833`)**:
   - Lines `616-621` expand `V^safe(g(x, u) + w)` as `V^safe(g(x, u)) + V^safe(w)`, which holds for
     homogeneous linear functions (`V^safe(0) = 0`) but omits the constant term for affine degree-1
     templates such as Example 3's `-9 + (5/16) x` (`Papers.arxiv_2505_18833.step2Ai_affine_constant_counterexample`).
     Evaluating `V^safe(g(x, u) + w, q')` directly at the box vertices avoids the constant-term
     mismatch.
   - When the disturbance dimension is `p ≥ 2`, checking only the two opposite box corners `w_min`
     and `w_max` does not bound an affine function over `∏ᵢ [w_min(i), w_max(i)]` (e.g.,
     `V(w₁, w₂) = w₁ - w₂` vanishes at `(0, 0)` and `(1, 1)` but equals `1` at `(1, 0)`; verified in
     `Papers.arxiv_2505_18833.step2Ai_multidim_two_corners_counterexample`). Checking all `2^p`
     box vertices (`Papers.arxiv_2505_18833.affine_mem_Icc_of_boxVertices`) is sharp for all `p`
     and specializes to the two endpoints `{w_min, w_max}` in dimension `p = 1`
     (`Papers.arxiv_2505_18833.affine_mem_Icc_of_endpoints_1d`).

## Building

```bash
lake build
```
