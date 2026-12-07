# Dual Quaternions and Dual Quaternion Vectors (`arXiv:2111.04491`)

Formalization in Lean 4 of Liqun Qi, Chen Ling, and Hong Yan, *Dual Quaternions and Dual Quaternion Vectors* (`arXiv:2111.04491`), conducted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) under `namespace Papers.arxiv_2111_04491`.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Dual Quaternions and Dual Quaternion Vectors*
- **Author(s)**: Liqun Qi, Chen Ling, Hong Yan
- **Copyright**: Copyright © 2021 Liqun Qi, Chen Ling, Hong Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04491 (`arXiv:2111.04491`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, and theorems from Sections 2–6 of `main.tex` are formalized without `sorry` and depend only on standard Lean axioms. Sections 1 (*Introduction*) and 7 (*Final Remarks*) consist of introductory context and open research directions without formal definitions or theorems.

Dual numbers are represented via Mathlib's `DualNumber R` (`TrivSqZeroExt R R`, abbreviated `R[ε]`), real quaternions via Mathlib's `ℍ[ℝ]`, dual quaternions via `ℍ[ℝ][ε]` alongside `Quaternion.dualNumberEquiv : ℍ[ℝ[ε]] ≃ₐ[ℝ] ℍ[ℝ][ε]`, and quaternion/dual-quaternion vectors via `Fin n → ℍ[ℝ]` and `Fin n → ℍ[ℝ][ε]` with `EuclideanSpace ℝ (Fin (4 * n))` for realification.

## Section-to-Module Map

| Source section (`main.tex`) | Lean module | Summary of formalized content |
|:--- |:--- |:--- |
| Sections 2–3 (lines 122–271) | `Papers/arxiv_2111_04491/DualNumberOrder.lean` | `IsAppreciable`, `IsInfinitesimal`; lexicographic total order and `IsOrderedRing` on `ℝ[ε]`; cones `nonnegCone` ($\mathbb{D}_+$) and `posCone` ($\mathbb{D}_{++}$); Theorem 2.1; dual intervals; invertibility & inverse formula; `sqrt`; lattice-group absolute value agreement `abs_eq_ite`; Theorem 3.1; dual distance triangle inequality; failure of the intermediate value property on `x ^ 2 - ε`. |
| Sections 4–5 (lines 274–442) | `Papers/arxiv_2111_04491/DualQuaternionMagnitude.lean` | Real quaternion norm/inverse/conjugation laws (Proposition 4.1); mixed product sum `p * star q + q * star p = star p * q + star q * p = 2 * ⟪p, q⟫` (Theorem 4.2); componentwise `StarRing` on `R[ε]` and compatibility with `Quaternion.dualNumberEquiv`; reduced norm `dualNormSq`; dual quaternion magnitude `dualMagnitude` and reductions to `|·|` on `ℝ[ε]` and `‖·‖` on `ℍ[ℝ]`; Theorem 5.1; `IsUnitDualQuaternion`, Study's quadric equivalence, closure under multiplication/conjugation/inversion, and a non-commuting witness. |
| Section 6 (lines 444–673) | `Papers/arxiv_2111_04491/DualQuaternionVectors.lean` | Linear realification `quatVecToReal : (Fin n → ℍ[ℝ]) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (4 * n))`, `quatVecTwoNorm`, and `quatVecInner`; Proposition 6.1; `IsDualQuatVecNorm`; `dualVecOneNorm`, `dualVecInftyNorm` (`[NeZero n]`), and Proposition 6.2; `dualVecTwoNorm`, Proposition 6.3, and Theorem 6.4; norm bounds `‖x‖_∞ ≤ ‖x‖_2 ≤ ‖x‖_1`; `dualVecInner`, `IsOrthogonal`, `IsUnitDualQuatVec`, `dualVecInner x x = 1 ↔ dualVecTwoNorm x = 1`, `IsOrthonormalBasis`, and concrete `n = 2` witnesses. |
| Umbrella export | `Papers/arxiv_2111_04491.lean` | Publicly exports all three section modules (`Papers.arxiv_2111_04491`). |
