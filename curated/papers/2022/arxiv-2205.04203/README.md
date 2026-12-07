# Robust Parameter Identifiability Analysis via Column Subset Selection (`arXiv:2205.04203v1`)

## Source & Attribution

- **Title**: *Robust Parameter Identifiability Analysis via Column Subset Selection*
- **Author(s)**: Katherine J. Pearce, Ilse C. F. Ipsen, Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith
- **Copyright**: Copyright © 2022 Katherine J. Pearce, Ilse C. F. Ipsen, Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04203 (`arXiv:2205.04203v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This package formalizes all analytical results, algorithms, ODE compartment models, dynamical-system sensitivity realizations, and synthetic adversarial sensitivity matrix constructions of Pearce, Ipsen, Haider, Saibaba, and Smith (*Robust Parameter Identifiability Analysis via Column Subset Selection*, `arXiv:2205.04203v1`, dated 2022-05-09) in Lean 4 inside `namespace Papers.arxiv_2205_04203`, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.CompactSVD`, `Matrix.FullSVD`, `Matrix.spectralNorm`, `Matrix.singularValue`, `Matrix.pinv`, `Matrix.IsOrthonormalCols`, `Matrix.extractTrailingCols`, `Matrix.concatOrthonormalCols`, `Matrix.leverageScore`, `Matrix.numericalRank`, `Matrix.l2CondNumberRect`, `FloatingPoint.rnBinade`, and `Matrix.exists_cpqr_factorization`).

Every theorem, lemma, algorithm execution/termination proof, ODE well-posedness/conservation result, and counterexample witness is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Where the compiled LaTeX contains missing scaling factors, omitted invertibility hypotheses, missing column-permutation updates, or sign/transpose discrepancies, the formalization proves repaired theorem statements together with explicit compiling counterexample witnesses documented under [`## Formalization Notes`](#formalization-notes).

Empirical numerical timing and MATLAB/MacBook M1 Monte Carlo benchmarks reported in `Table 5.1`, `Table 5.2`, and `Figure 5.1` (`sec5.tex`), along with external domain calibration details for the `HGO`, `Wound`, and `Neuro` sensitivity matrices summarized from cited references (`sec2.tex`, `supp.tex`), are computational experiments rather than proved mathematical theorems; the mathematical criteria (`γ₁`, `γ₂`, `τ`) and all five explicit epidemiological ODE systems (`SIR`, `SEIR`, `SVIR`, `SEVIR`, `COVID-19`), nominal epidemiological rates, synthetic adversarial matrices (`Kahan`, `Gu–Eisenstat`, `Jolliffe`, `Sorensen–Embree`, and repaired `SHIPS`), and dynamical-system realizations (`supp3.tex`) are formalized in full.

For Algorithm 4 (`alg_srrqr`), Theorem `t_srrqr` explicitly includes the column-pivoted initialization rank condition `k ≤ S.rank` (explicitly required in `supp2.tex` so the leading `k × k` block `R₁₁` is invertible). Similarly, for the dynamical-system sensitivity realization in Appendix C (`supp3.tex`, eq. `e_dyn`), `exists_dynSystem_realizing` and `sensitivityMatrix_dynObs_eq` make explicit the full-column-rank domain condition `S.rank = p` (`σ_j > 0`) required for `ln σ_j` to be real-valued.

## Formalization Notes

During formalization of `arXiv:2205.04203v1` (dated 2022-05-09), eleven discrepancies between the printed LaTeX statements and the underlying mathematical derivations were identified, witnessed on concrete matrices or ODE trajectories, and resolved with sharp repaired statements proved under standard Lean axioms:

1. **Omitted vaccination outflow `-ν S` in printed SVIR `dS/dt` equation (`sec2.tex:41`, `arXiv:2205.04203v1`)**
   - *Printed statement*: `dS/dt = -β (I S) / N` and `dV/dt = ν S - α β (I V) / N` (`sec2.tex:41-42`).
   - *Discrepancy*: Unlike the compartment diagram in Figure `fig:SIRdiags`(c) (`ParameterId/EpiDiags.png`, which depicts a transition arrow of rate `ν` from `S` to `V`), the printed equation for `dS/dt` omits `-ν S`. Consequently, total population `S + V + I + R` is not conserved whenever `ν S ≠ 0`: `∑ d/dt (S, V, I, R) = ν S`.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec2_svir_conservation_witness` ([`ModelSensitivities.lean`](Papers/arxiv_2205_04203/ModelSensitivities.lean)) proves for `svirPaperField` at nominal rates `svirNominalRates` (`ν = 0.004`) that `sol(t) = ![1, 0.004 * t, 0, 0]` is a nonnegative global solution with total population increasing from `1` at `t = 0` to `1.004` at `t = 1`.
   - *Repaired formulation*: `svirField` includes `-ν S` in `dS/dt` consistently with Figure `fig:SIRdiags`(c), yielding `svirField_sum_eq_zero`, `svir_total_population_const`, and `svirField_isPicardLindelof` in [`ModelSensitivities.lean`](Papers/arxiv_2205_04203/ModelSensitivities.lean).

2. **Fourth permutation matrix in CSS non-uniqueness example (`sec3.tex:232`, `arXiv:2205.04203v1`)**
   - *Printed statement*: The four permutations listed in `sec3.tex:229-232` are claimed to produce the same leading `4 × 2` block `S₁ = [[1, 0], [0, 1], [0, 0], [0, 0]]` of `nonUniqMatrix`.
   - *Discrepancy*: The literally printed fourth matrix `P₄ = [[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1]]` selects columns `(1, 2)` of `S`, producing `[[0, 1], [1, 0], [0, 0], [0, 0]] ≠ S₁`. Swapping columns `0` and `1` of `P₄` (moving column `2` then column `1` to the front) recovers `S₁`.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec3_nonUniq_perm4` ([`SpectralAndQR.lean`](Papers/arxiv_2205_04203/SpectralAndQR.lean)) proves `colBlockLeft 2 _ (nonUniqMatrix * P₄_printed) ≠ colBlockLeft 2 _ (nonUniqMatrix * P₁)`.
   - *Repaired formulation*: `nonUniqPerm4` (`Equiv.swap 0 2`) satisfies `colBlockLeft_nonUniqMatrix_eq` and `nonUniqPerms_pairwise_ne` in [`SpectralAndQR.lean`](Papers/arxiv_2205_04203/SpectralAndQR.lean).

3. **Missing invertibility hypothesis on `R₁₁` in residual identity (`sec3.tex:411-415`, eq. `e_c2b`, `arXiv:2205.04203v1`)**
   - *Printed statement*: `σ_j((I - S₁ S₁†) S) = σ_j((I - S₁ S₁†) S₂) = σ_j(R₂₂)` for `1 ≤ j ≤ p - k`.
   - *Discrepancy*: When `R₁₁` is singular (`rank(S₁) < k`), `S₁ = Q₁ R₁₁` no longer has range equal to `range(Q₁)`, so `(I - S₁ S₁†) Q₁ ≠ 0` and `(I - S₁ S₁†) S₂` retains the uncancelled `Q₁ R₁₂` component.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec3_e_c2b_witness` ([`SpectralAndQR.lean`](Papers/arxiv_2205_04203/SpectralAndQR.lean)) verifies on `S = [[0, 1], [0, 1]]` (`n = p = 2`, `k = 1`, `Q = I₂`, `R = S`, `π = 1`) that `IsPivotedQR S Q R 1` and `IsNonnegDiag S` hold, while `σ₀((I - S₁ S₁†) S₂) = √2 ≠ 1 = σ₀(R₂₂)`.
   - *Repaired formulation*: `singularValue_cssResidual_colBlockRight_eq_block22` and `singularValue_cssResidual_eq_block22` in [`SpectralAndQR.lean`](Papers/arxiv_2205_04203/SpectralAndQR.lean) assume `IsUnit (block11 k hk R)`.

4. **Omitted `√(p(p - k)) ≤ p` factor in Theorem `t_PCAB1` (`sec4.tex:115`, `arXiv:2205.04203v1`)**
   - *Printed statement*: Theorem `t_PCAB1` writes `‖(I - S₁ S₁†) S₂‖₂ = ‖R₂₂‖₂ ≤ 2^{p-k-1} σ_{k+1}` (and also omits `IsUnit R₁₁` for the pseudoinverse equality).
   - *Discrepancy*: While Appendix Lemma `l_PCAB1tp` (`sec_appendix1.tex:214`) proves `‖R₂₂‖₂ ≤ p ‖W⁻¹‖₂ σ_{k+1}` (sharpenable to `√(p(p - k)) ‖W⁻¹‖₂ σ_{k+1}`), Theorem `t_PCAB1` drops the `p` factor.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec4_tPCAB1_witness` ([`PcaB1.lean`](Papers/arxiv_2205_04203/PcaB1.lean)) proves for `S = [[2, 2], [1, -1]]` and `k = 1` that `σ₁(S) = √2`, and for *every* valid execution trace of Algorithm 1, `R₁₁` is invertible yet `‖(I - S₁ S₁†) S₂‖₂ = ‖R₂₂‖₂ = 4 / √5 > √2 = 2⁰ σ₂`.
   - *Repaired formulation*: `l_PCAB1tp` and `t_PCAB1` in [`PcaB1.lean`](Papers/arxiv_2205_04203/PcaB1.lean) restore `√(p(p - k))` (and `p`), and guard the pseudoinverse residual equality with `IsUnit R₁₁`.

5. **Omitted `* P̃` in `R₁₂` update of Algorithm 2 (`alg_PCAB4`, `sec4.tex:202`, `arXiv:2205.04203v1`)**
   - *Printed statement*: Line 202 of `alg_PCAB4` updates `R := [[R₁₁, R₁₂], [0, R̃₂₂]]` without multiplying `R₁₂` on the right by `P̃`.
   - *Discrepancy*: Since column `P` is updated by `diag(I_{ℓ-1}, P̃)` while `R₁₂` sits in the trailing columns, omitting `R₁₂ * P̃` breaks the invariant `S P = Q R`.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec4_algPCAB4_R12_witness` ([`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean)) constructs an explicit `3 × 3` upper-triangular matrix and two printed `PcaB4PaperStepRel` steps where `S * P ≠ Q * R` at entry `(0, 1)`.
   - *Repaired formulation*: `PcaB4StepRel` updates `block12 t _ s.R * P'`, preserving `IsPivotedQR` unconditionally (`pcaB4Step_preserves_isPivotedQR` in [`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean)).

6. **Omitted `1 / √(kp)` (`≥ 1 / p`) factor in Theorem `t_PCAB4` (`sec4.tex:226`, `arXiv:2205.04203v1`)**
   - *Printed statement*: Theorem `t_PCAB4` claims `2^{-k+1} σ_k ≤ σ_k(R₁₁) = σ_k(S₁) ≤ σ_k`.
   - *Discrepancy*: Appendix Lemma `l_PCAB4tp` (`sec_appendix2.tex:187, 314-315`) establishes `σ_k(R₁₁) ≥ σ_k / (√(kp) ‖W⁻¹‖₂) ≥ σ_k / (p ‖W⁻¹‖₂)`, whereas Theorem `t_PCAB4` drops the `1 / √(kp)` / `1 / p` factor.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec4_tPCAB4_witness` ([`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean)) proves for `S = [[2, 2], [1, -1]]` and `k = 1` that `σ₀(S) = √8`, whereas every valid trace of Algorithm 2 yields `σ₀(R₁₁) = √5 < √8 = 2⁰ σ₁`.
   - *Repaired formulation*: `l_PCAB4tp` in [`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean) proves both the `1 / (√(kp) 2^{k-1})` and `1 / (p 2^{k-1})` lower bounds, and `t_PCAB4` in [`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean) proves the sharper `1 / (√(kp) 2^{k-1})` lower bound.

7. **Lower bound `σ_k(D) ≥ 1 / √(p - k + 1)` in proof of Lemma `l_PCAB4tp` (`sec_appendix2.tex:304`, `arXiv:2205.04203v1`)**
   - *Printed statement*: Line 304 bounds the smallest diagonal entry of `D = diag(v₁^{(1)}, ..., v₁^{(k)})` below by `1 / √(p - k + 1)`.
   - *Discrepancy*: Because `v^{(ℓ)}` has dimension `p - ℓ + 1`, the first component `v^{(1)}` has dimension `p` (not `p - k + 1`), so `|v₁^{(1)}|` is guaranteed only to satisfy `≥ 1 / √p` rather than `≥ 1 / √(p - k + 1)` when `k > 1`. (Note the final factor `√(kp) ≤ p` in `l_PCAB4tp` remains valid using `1 / √p`.)
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_appA2_d_min_witness` ([`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean)) proves on the rank-1 `3 × 3` matrix `![![1, 1, 1], [0, 0, 0], [0, 0, 0]]` (`p = 3`, `k = 2`) that every unit right singular vector for `σ₀` satisfies `|v_j| = 1 / √3 < 1 / √2 = 1 / √(3 - 2 + 1)`.
   - *Repaired formulation*: `l_PCAB4tp` in [`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean) uses the valid per-step bound `|v₁^{(ℓ)}| ≥ 1 / √p`, yielding `√(kp) ≤ p`.

8. **Omitted `* P̃` in `R₁₂` update of iterative Algorithm 3 (`alg_PCAB3`, `sec4.tex:394`, `arXiv:2205.04203v1`)**
   - *Printed statement*: Line 394 of `alg_PCAB3` updates `R := [[R₁₁, R₁₂], [0, R̃₂₂]]` without multiplying `R₁₂` on the right by `P̃`.
   - *Discrepancy*: Exactly as in `alg_PCAB4`, omitting `R₁₂ * P̃` breaks `S P = Q R`.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec4_algPCAB3_R12_witness` ([`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean)) constructs a `3 × 3` matrix and two `PcaB3PaperStepRel` steps violating `S * P = Q * R` at `(0, 1)`.
   - *Repaired formulation*: `PcaB3StepRel` updates `block12 t _ s.R * P'`, preserving `IsPivotedQR` (`pcaB3Step_preserves_isPivotedQR` in [`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean)).

9. **Omitted `√(kp) ≤ p` factor in Theorem `t_PCAB3` (`sec4.tex:350`, `arXiv:2205.04203v1`)**
   - *Printed statement*: Theorem `t_PCAB3` states `‖V₁₁⁻¹‖₂ ≤ 2^{k-1}` when applying Algorithm 2 to `V₁ᵀ`.
   - *Discrepancy*: Because Theorem `t_PCAB4` contributes a `√(kp)` (`≤ p`) factor, the bound on `‖V₁₁⁻¹‖₂` is `√(kp) 2^{k-1} ≤ p 2^{k-1}`.
   - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec4_tPCAB3_witness` ([`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean)) proves for `S = [[2, 2], [1, -1]]`, `k = 1` that *every* valid `IsGksIOutput` satisfies `‖V₁₁⁻¹‖₂ = √2 > 1 = 2⁰`, `σ₀(R₁₁) = √5 < √8`, and `σ₀(R₂₂) = 4 / √5 > √2`.
   - *Repaired formulation*: `exists_gksIOutput_repaired` and `t_PCAB3` in [`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean) prove `‖V₁₁⁻¹‖₂ ≤ √(kp) 2^{k-1} ≤ p 2^{k-1}` together with the correspondingly scaled singular-value bounds and the `IsUnit R₁₁`-guarded `e_c2b` residual identity.

10. **Non-equivalence of iterative `alg_PCAB3` (`sec4.tex:369-399`) and two-stage GKS-I (`sec_appendix3.tex:38-44`, `arXiv:2205.04203v1`)**
    - *Printed statement*: Section 4.3 (`sec4.tex:296-353, 369-399`) presents iterative `alg_PCAB3` as the algorithm proving Theorem `t_PCAB3`, where `t_PCAB3` assumes/proves `V₁₁ ∈ ℝ^{k × k}` is invertible (and Appendix A.3 constructs `P` by pivoted QR on `V₁ᵀ`).
    - *Discrepancy*: Iterative `alg_PCAB3` greedily picks the largest leverage-score row of the `(k - t)` dominant right singular subspace of the trailing `(p - t) × (p - t)` block `R₂₂` at each step `t`. On matrices whose leading `k` right singular vectors are decoupled across coordinates, greedy selection can leave an entire row of `V₁₁` zero, making `V₁₁` singular (`det V₁₁ = 0`).
    - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec4_algPCAB3_singular_V11_witness` ([`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean)) constructs a `4 × 4` rank-3 matrix `S = diag(10, 21/10, 2, 0) Vᵀ` (`k = 2`) and proves that *every* valid iterative execution trace `IsPcaB3Trace` selects columns `(0, 1)`, yielding `det V₁₁ = 0` for `V` and for every SVD of `(st 0).R`.
    - *Repaired formulation*: `IsGksIOutput` ([`Defs.lean`](Papers/arxiv_2205_04203/Defs.lean)) and `exists_gksIOutput_repaired` / `t_PCAB3` ([`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean)) formalize the two-stage GKS-I construction from Appendix A.3 (`sec_appendix3.tex`), while `exists_pcaB3Trace` ([`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean)) separately establishes QR invariance for the corrected iterative algorithm.

11. **Asymmetric `I - V₁₁ V₁₁` instead of `I - V₁₁ᵀ V₁₁` in SHIPS matrix (`sec5.tex:197`, `arXiv:2205.04203v1`)**
    - *Printed statement*: `V_k = [V₁₁; Ũ (I - V₁₁ V₁₁)^{1/2}]` where `V₁₁ = T / (2 ‖T‖₂)` is strictly upper-triangular off-diagonal.
    - *Discrepancy*: For `V_k` to have orthonormal columns (`V_kᵀ V_k = V₁₁ᵀ V₁₁ + Cᵀ Ũᵀ Ũ C = I_k`), the factor under the matrix square root must be `I - V₁₁ᵀ V₁₁`. For `k ≥ 2`, `I - V₁₁ V₁₁` is not symmetric (`(0, 1)` entry is `> 0` while `(1, 0)` entry is `0`), and `V₁₁ᵀ V₁₁ + (I - V₁₁ V₁₁) ≠ I_k`.
    - *Counterexample witness*: `Papers.arxiv_2205_04203.erratum_sec5_ships_witness` ([`AdversarialMatrices.lean`](Papers/arxiv_2205_04203/AdversarialMatrices.lean)) proves at `k = 2` that `(1 - shipsV11 2 * shipsV11 2) 0 1 > 0`, `(1 - shipsV11 2 * shipsV11 2) 1 0 = 0`, `¬ (1 - shipsV11 2 * shipsV11 2).IsSymm`, and `(shipsV11 2)ᵀ * shipsV11 2 + (1 - shipsV11 2 * shipsV11 2) ≠ 1`.
    - *Repaired formulation*: `shipsComplementFactor` and `shipsVk` in [`AdversarialMatrices.lean`](Papers/arxiv_2205_04203/AdversarialMatrices.lean) use `(I - V₁₁ᵀ V₁₁)^{1/2}`, proving `shipsVk_isOrthonormalCols` and constructing `shipsV ∈ orthogonalGroup (Fin p) ℝ`.

## Module Map

| Module | Paper Sections & Mathematical Content |
| :--- | :--- |
| [`Papers/arxiv-2205.04203.lean`](Papers/arxiv_2205_04203/) | Root module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2205_04203/Defs.lean) | Sensitivity-identifiability (`SensIdentifiable`), `sensitivityMatrix`, `Fin`-indexed block partitions (`colBlockLeft`, `colBlockRight` via `Matrix.extractTrailingCols`), QR/PQR predicates (`IsThinQR`, `IsPivotedQR`), `cssResidual`, singular pairs, leverage scores (`leverageScoreSq` and `trailingLeverageScoreSq` via `Matrix.leverageScore`), and Algorithm 1–4 transition relations (`PcaB1StepRel`, `PcaB4StepRel`, `PcaB3StepRel`, `IsGksIOutput`, `SrrqrStepRel`) |
| [`BlockAlgebra.lean`](Papers/arxiv_2205_04203/BlockAlgebra.lean) | Block-matrix multiplication/transpose identities, embedded permutations (`embedPermLeft`, `embedPermRight`), real thin QR existence (`exists_thin_qr_real`), singular-pair existence (`exists_singPair`) |
| [`MatrixBounds.lean`](Papers/arxiv_2205_04203/MatrixBounds.lean) | Weyl singular-value product bounds, orthogonal/permutation invariance, inverse spectral norm identity, diagonal singular values, block interlacing, and `‖V₂₂⁻¹‖₂ = ‖V₁₁⁻¹‖₂` for orthogonal matrices |
| [`TriangularBounds.lean`](Papers/arxiv_2205_04203/TriangularBounds.lean) | Higham's `2^(m - 1)` upper/lower triangular inverse spectral-norm bound, Frobenius column/row spectral bounds, unit-vector infinity-norm pivoting |
| [`SpectralAndQR.lean`](Papers/arxiv_2205_04203/SpectralAndQR.lean) | Rank characterization of identifiability, Fisher/SVD bridge (`e_fev`, `e_SVDS`), IEEE-754 binary64 rank collapse (`doublePrecRoundedFisher` via `FloatingPoint.rnBinade`), CSS criteria (`e_c1`, `e_c2`), `4×4` non-uniqueness caution (+ `P₄` discrepancy witness), numerical rank (`IsAbsNumericalRank`, `IsRelNumericalRank` via `Matrix.numericalRank`), thin/pivoted QR (`e_qr`, `e_pqr`, `r_CH`), block QR (`e_part`, `e_c1b`, repaired `e_c2b` + discrepancy witness), and `e_inter` |
| [`PcaB1.lean`](Papers/arxiv_2205_04203/PcaB1.lean) | Lemma `l_PCAB1` (`revealing_smallest_singularValue`), Algorithm 1 existence/invariants, Lemma `l_PCAB1b`, Lemma `l_PCAB1tp`, repaired Theorem `t_PCAB1` (`√(p(p-k)) ≤ p` factor, trace/existential/numerical-rank forms), and `erratum_sec4_tPCAB1_witness` |
| [`PcaB4.lean`](Papers/arxiv_2205_04203/PcaB4.lean) | Lemma `l_PCAB4` (`revealing_largest_singularValue`), corrected Algorithm 2 existence/invariants, Lemma `l_PCAB4b`, repaired `l_PCAB4tp`, repaired Theorem `t_PCAB4` (`√(kp) ≤ p` factor, trace and existential forms), and discrepancy witnesses (`erratum_sec4_algPCAB4_R12_witness`, `erratum_sec4_tPCAB4_witness`, `erratum_appA2_d_min_witness`) |
| [`PcaB3.lean`](Papers/arxiv_2205_04203/PcaB3.lean) | Appendix A.3 / GKS-I theorem (`gksI_block11_block22_bounds`), `exists_gksIOutput_repaired`, repaired Theorem `t_PCAB3` (including numerical-rank identifiability corollaries), leverage-score complement identity (`leverageScoreSq_add_trailingLeverageScoreSq`), corrected iterative Algorithm 3 existence/invariants, and all three Section 4.3 discrepancy witnesses (`erratum_sec4_algPCAB3_R12_witness`, `erratum_sec4_tPCAB3_witness`, `erratum_sec4_algPCAB3_singular_V11_witness`) |
| [`StrongRRQR.lean`](Papers/arxiv_2205_04203/StrongRRQR.lean) | Lemma `l_srrqr1` (`e_rhoij` determinant growth identity via `adjugate`), CPQR initialization (`exists_cpqr_nonsing_block11`), Algorithm 4 finite termination (`exists_srrqr_trace_terminated`), nullspace residual identity (`srrqr_nullspace_residual`), Lemma `l_srrqr`, Theorem `t_srrqr` (including numerical-rank identifiability corollary), and concrete non-vacuity checks (`srrqrStep_and_trace_nonvacuity`, `isRelNumericalRank_fin_two_witness`) |
| [`AdversarialMatrices.lean`](Papers/arxiv_2205_04203/AdversarialMatrices.lean) | Relative CSS criteria (`γ₁`, `γ₂`, `τ`, `rectCond` via `Matrix.l2CondNumberRect`), Kahan, Gu–Eisenstat, Jolliffe, Sorensen–Embree (`stackCols` via `Matrix.concatOrthonormalCols`), and repaired SHIPS matrices, `erratum_sec5_ships_witness`, and concrete Section 5.2 non-vacuity checks |
| [`ModelSensitivities.lean`](Papers/arxiv_2205_04203/ModelSensitivities.lean) | Diagram-consistent SVIR ODE, conservation, local Picard–Lindelöf well-posedness, and sensitivity; `erratum_sec2_svir_conservation_witness`; all five nested compartment models (`fig:SIRdiags`), model reductions, and sensitivity matrices (`svirSensitivityMatrix`, `sevirSensitivityMatrix`, `covidSensitivityMatrix`); nominal rates (`tab:epiTab`); and dynamical-system sensitivity realization and IVP uniqueness (`supp3.tex`, eq. `e_dyn`) |

## Main Results

- **Identifiability & QR Reduction (`SpectralAndQR.lean`)**: `sensIdentifiable_iff_rank_eq`, `doublePrecRoundedFisher_eq_ones` / `doublePrecRoundedFisher_rank`, `singularValue_colBlockLeft_perm_le` (`e_c1`), `singularValue_le_spectralNorm_cssResidual` (`e_c2`), `chanHansen_svd_of_pivotedQR` (`r_CH`), `singularValue_colBlockLeft_eq_block11` (`e_c1b`), `singularValue_cssResidual_eq_block22` (repaired `e_c2b`).
- **PCA Method B1 (`PcaB1.lean`)**: `revealing_smallest_singularValue` (`l_PCAB1`), `exists_pcaB1Trace`, `pcaB1Trace_diag_bounds` (`l_PCAB1b`), `l_PCAB1tp`, repaired `t_PCAB1` / `t_PCAB1_exists` / `t_PCAB1_of_isRelNumericalRank`.
- **PCA Method B4 (`PcaB4.lean`, `PcaB3.lean`)**: `revealing_largest_singularValue` (`l_PCAB4`), `exists_pcaB4Trace`, `pcaB4Trace_diag_bounds` (`l_PCAB4b`), repaired `l_PCAB4tp`, repaired `t_PCAB4` / `t_PCAB4_exists` / `t_PCAB4_of_isRelNumericalRank`.
- **PCA Method B3 / GKS-I (`PcaB3.lean`)**: `gksI_block11_block22_bounds`, `exists_gksIOutput_repaired`, repaired `t_PCAB3` / `t_PCAB3_of_isRelNumericalRank`, `leverageScoreSq_add_trailingLeverageScoreSq`, `exists_pcaB3Trace`.
- **Strong Rank-Revealing QR (`StrongRRQR.lean`)**: `det_block11_eq_mul_srrqrRho` (`l_srrqr1`), `exists_cpqr_nonsing_block11`, `exists_srrqr_trace_terminated`, `srrqr_nullspace_residual`, `l_srrqr`, `t_srrqr` / `t_srrqr_of_isRelNumericalRank`.
- **Adversarial Matrices & ODE Models (`AdversarialMatrices.lean`, `ModelSensitivities.lean`)**: `kahanMatrix_col_norm_eq_one`, `isUnit_guEisenstatMatrix`, `jolliffeLambda_posDef_of_nonneg`, `sorensenEmbreeL_rank`, `shipsVk_isOrthonormalCols`, `svirField_isPicardLindelof`, conservation and nesting for `SIR`/`SEIR`/`SVIR`/`SEVIR`/`COVID-19`, and `exists_dynSystem_realizing` / `dynState_unique` (`supp3.tex`).
