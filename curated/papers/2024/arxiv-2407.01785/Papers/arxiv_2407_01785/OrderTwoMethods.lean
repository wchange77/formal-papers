module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Calvo, J. I. Montijano, L. Rández,
   "Modified Singly-Runge–Kutta-TASE Methods for the Numerical Solution of Stiff Differential
   Equations", arXiv:2407.01785 (v1), https://arxiv.org/abs/2407.01785, DOI:
   https://doi.org/10.1007/s10915-025-02813-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01785.OrderConditions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2407_01785.EquivalenceAndStability

/-!
# Second-Order $(s = 2, r = 2)$ Modified Singly-RKTASE Methods and Table 3 Bounds

Complete derivation, stability certification, third-order error-norm analysis, and Table 3
numerical bounds for two-stage, two-term ($s = 2$, $r = 2$) second-order Modified
Singly-Runge–Kutta-TASE schemes (`arXiv:2407.01785v1`, Section 4.1).

## Main declarations

- **Two-stage second-order explicit Runge–Kutta family**: `rkTwoStageOrderTwo`,
  `rkTwoStageOrderTwo_isExplicit`, `rkTwoStageOrderTwo_isNodeConsistent`,
  `rkTwoStageOrderTwo_isOrderTwo`, `not_rkTwoStageOrderTwo_zero_isOrderTwo`,
  `rkTwoStageOrderTwo_tallTree_eq_zero`, `rkTwoStageOrderTwo_bushyTree_eq_third_iff`,
  `rkTwoStageOrderTwo_two_thirds_hasQuadratureOrder_two`,
  `rkTwoStageOrderTwo_two_thirds_hasQuadratureOrder_three`,
  `rkTwoStage_literal_line448_weight_eq_iff`, `rkTwoStage_literal_line448_weight_ne`.
- **$(s = 2, r = 2)$ MSRKTASE family and order-2 characterization**: `msrktase2Raw`,
  `msrktase2Raw_isWellFormed`, `msrktase2Raw_isNormalizedBeta`,
  `msrktase2Raw_dotProduct_bHat_gammaMat_one`, `msrktase2Raw_isWOrderTwo_iff`,
  `msrktase2OrderTwo`, `msrktase2OrderTwo_isWOrderTwo`, `msrktase2OrderTwo_isRosenbrockOrderTwo`.
- **Asymptotic stability limit $\hat R(\infty)$ and $L$-stable root selection**:
  `msrktase2OrderTwo_stabilityLimitInf`, `msrktase2Beta12Plus`, `msrktase2Beta12Minus`,
  `ten_le_msrktase2Discriminant`, `msrktase2Beta12Minus_ne_plus`,
  `msrktase2OrderTwo_stabilityLimitInf_eq_zero_iff`, `msrktase2LFamily`,
  `msrktase2LFamily_stabilityLimitInf`.
- **Third-order error norms $C_3$, $D_3$, monotonicity in $\alpha$, and $D_3 = 0$ trade-off**:
  `SinglyWTableau.errorNormC3`, `SinglyWTableau.errorNormD3`, `msrktase2OrderTwo_errorNormC3_sq`,
  `msrktase2OrderTwo_errorNormD3`, `msrktase2LFamily_errorNormC3_lt_minus`,
  `msrktase2LFamily_errorNormC3_strictMonoOn`, `not_antitoneOn_msrktase2LFamily_errorNormC3`,
  `msrktase2OrderTwo_errorNormD3_eq_zero_iff`, `msrktase2OrderTwo_isRosenbrockOrderThree_of_beta12`,
  `msrktase2OrderTwo_d3Zero_alpha_gt_and_errorNormC3_gt_hundred`,
  `msrktase2OrderTwo_d3Zero_of_isAStable`.
- **Full $A$-, $L$-, and $L(\pi / 2)$-stability on $[0.3117, 3.257]$ and Table 3 methods**:
  `msrktase2LFamily_norm_stabilityFunction_imag_lt_one`, `msrktase2LFamily_isAStable`,
  `msrktase2LFamily_isLStable`, `msrktase2LFamily_isLThetaStable_pi_div_two`, `msrktase2`,
  `srktase2`, `msrktase2_isLThetaStable_pi_div_two`, `msrktase2_errorNormD3_approx`,
  `msrktase2_errorNormC3_approx`, `msrktase2_errorNormC3_ne_table3`,
  `msrktase2_reducedErrorNormC3_approx`, `srktase2_stabilityLimitInf`, `not_srktase2_isLStable`,
  `srktase2_isAStable`, `srktase2_isAThetaStable_pi_div_two`, `srktase2_errorNormC3`,
  `srktase2_errorNormC3_approx`, `srktase2_errorNormD3`, `srktase2_errorNormD3_approx`,
  `twelve_mul_msrktase2_errorNormC3_lt_srktase2`, `forty_mul_msrktase2_errorNormD3_lt_srktase2`.

## Source correspondence

- `Modified-SINGLY_TASE.tex` (`arXiv:2407.01785v1`, Section 4.1):
  - Two-stage second-order Runge–Kutta family and Ralston choice $c_2 = 2 / 3$ (`lines 444–451`):
    `rkTwoStageOrderTwo`, `rkTwoStageOrderTwo_isOrderTwo`, `rkTwoStageOrderTwo_tallTree_eq_zero`,
    `rkTwoStageOrderTwo_bushyTree_eq_third_iff`, `rkTwoStage_literal_line448_weight_ne`.
  - Second-order MSRKTASE condition $\hat b^T \Gamma \mathbf{1} = 0$ and
    $\beta_{22} = -(4 + \beta_{12}) / 3$ (`lines 453–458`): `msrktase2Raw`,
    `msrktase2Raw_dotProduct_bHat_gammaMat_one`, `msrktase2Raw_isWOrderTwo_iff`,
    `msrktase2OrderTwo`.
  - Limit $\lim_{z \to \infty} \hat R(z)$ and root $\beta_{12} = -3 + \sqrt{16 - 12 \alpha +
    6 \alpha^2}$ (`lines 459–468`): `msrktase2OrderTwo_stabilityLimitInf`, `msrktase2Beta12Plus`,
    `msrktase2Beta12Minus`, `msrktase2OrderTwo_stabilityLimitInf_eq_zero_iff`, `msrktase2LFamily`.
  - Error norms $C_3$ and $D_3$, $A$/$L$-stability on $\alpha \in [0.3117, 3.257]$, monotonicity,
    nullification of $D_3$, and Table 3 (`\label{tabla1}`, `lines 469–510`):
    `SinglyWTableau.errorNormC3`, `SinglyWTableau.errorNormD3`, `msrktase2LFamily_isAStable`,
    `msrktase2LFamily_isLStable`, `msrktase2LFamily_isLThetaStable_pi_div_two`,
    `msrktase2LFamily_errorNormC3_strictMonoOn`,
    `msrktase2OrderTwo_d3Zero_alpha_gt_and_errorNormC3_gt_hundred`, `msrktase2`, `srktase2`.

## Formalization Notes

- In `arXiv:2407.01785v1`, Section 4.1 (`line 448`), the second weight of the two-stage
  second-order Runge–Kutta family is printed as $b_2 = (2 - 3 c_3) / (6 c_2 (c_2 - c_3))$
  (matching the three-stage expression on `line 517`) rather than $b_2 = 1 / (2 c_2)$.
  `rkTwoStageOrderTwo` uses $b_2 = 1 / (2 c_2)$, while `rkTwoStage_literal_line448_weight_eq_iff`
  and `rkTwoStage_literal_line448_weight_ne` show that for $c_2 \ne 0$ and $c_2 \ne c_3$ the
  printed formula coincides with $1 / (2 c_2)$ only at $c_2 = 2 / 3$ (failing e.g. at
  $(c_2, c_3) = (1, 0)$ and $(1 / 2, 0)$).
- In `lines 480–481` of `arXiv:2407.01785v1`, $C_3$ for `msrktase2LFamily` is described as
  monotonically decreasing with $\alpha$ on $[0.3117, 3.257]$. Theorems
  `msrktase2LFamily_errorNormC3_strictMonoOn` and `not_antitoneOn_msrktase2LFamily_errorNormC3`
  establish that $C_3(\alpha)$ is strictly increasing on $(0, \infty)$, consistent with selecting
  $\alpha = 32 / 100$ near the lower stability threshold to keep $C_3$ small.
- In Table 3 (`\label{tabla1}`, `line 500` of `arXiv:2407.01785v1`), the $C_3$ entry for
  `MSRKTASE2` ($\alpha = 0.32$) is reported as $0.212866$. The four-term formula in `lines 471–473`
  evaluates to $0.32976588\ldots$ (`msrktase2_errorNormC3_approx`,
  `msrktase2_errorNormC3_ne_table3`), while $0.21286554\ldots$ is the value obtained when omitting
  $(\hat b^T \hat A \Gamma \mathbf{1})^2$ (`msrktase2_reducedErrorNormC3_approx`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2407_01785

open NumericalAnalysis

/-! ### 1. Two-Stage Second-Order Explicit Runge–Kutta Family -/

section TwoStageRK

/-- One-parameter family of two-stage explicit Runge–Kutta tableaus with $c = (0, c_2)$,
$a_{21} = c_2$, and weights $b = (1 - 1 / (2 c_2), 1 / (2 c_2))$. -/
noncomputable def rkTwoStageOrderTwo (c₂ : ℝ) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then c₂ else 0
  weights := ![1 - 1 / (2 * c₂), 1 / (2 * c₂)]
  nodes := ![0, c₂]

lemma rkTwoStageOrderTwo_def (c₂ : ℝ) :
    rkTwoStageOrderTwo c₂ =
      { matrix := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then c₂ else 0
        weights := ![1 - 1 / (2 * c₂), 1 / (2 * c₂)]
        nodes := ![0, c₂] } := rfl

@[simp, grind =] lemma rkTwoStageOrderTwo_matrix_apply (c₂ : ℝ) (i j : Fin 2) :
    (rkTwoStageOrderTwo c₂).matrix i j = if i = 1 ∧ j = 0 then c₂ else 0 := rfl
@[simp] lemma rkTwoStageOrderTwo_weights (c₂ : ℝ) :
    (rkTwoStageOrderTwo c₂).weights = ![1 - 1 / (2 * c₂), 1 / (2 * c₂)] := rfl
@[simp] lemma rkTwoStageOrderTwo_nodes (c₂ : ℝ) :
    (rkTwoStageOrderTwo c₂).nodes = ![0, c₂] := rfl

/-- `rkTwoStageOrderTwo c₂` is strictly lower triangular (`IsExplicit`) for every `c₂ : ℝ`. -/
theorem rkTwoStageOrderTwo_isExplicit (c₂ : ℝ) : (rkTwoStageOrderTwo c₂).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `rkTwoStageOrderTwo c₂` satisfies `c_i = ∑ j, a_{ij}` for every `c₂ : ℝ`. -/
theorem rkTwoStageOrderTwo_isNodeConsistent (c₂ : ℝ) :
    (rkTwoStageOrderTwo c₂).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> simp

/-- `rkTwoStageOrderTwo c₂` satisfies `∑ i, b_i = 1` for every `c₂ : ℝ`. -/
theorem rkTwoStageOrderTwo_isOrderOne (c₂ : ℝ) : (rkTwoStageOrderTwo c₂).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; simp

/-- For every nonzero abscissa `c₂ ≠ 0`, `rkTwoStageOrderTwo c₂` achieves classical Runge–Kutta
order 2 (`IsOrderTwo`). -/
theorem rkTwoStageOrderTwo_isOrderTwo {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    (rkTwoStageOrderTwo c₂).IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff]; refine ⟨rkTwoStageOrderTwo_isOrderOne c₂, ?_⟩
  rw [Fin.sum_univ_two]; simp; field_simp

/-- Sharpness of `c₂ ≠ 0`: at `c₂ = 0`, `rkTwoStageOrderTwo 0` does not satisfy `IsOrderTwo`. -/
theorem not_rkTwoStageOrderTwo_zero_isOrderTwo : ¬ (rkTwoStageOrderTwo 0).IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff]; rintro ⟨_, h2⟩; rw [Fin.sum_univ_two] at h2; norm_num at h2

/-- For every `c₂ ≠ 0`, `rkTwoStageOrderTwo c₂` has quadrature order `B(2)`. -/
theorem rkTwoStageOrderTwo_hasQuadratureOrder_two {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    (rkTwoStageOrderTwo c₂).HasQuadratureOrder 2 := by
  obtain ⟨h1, h2⟩ := ButcherTableau.isOrderTwo_iff.mp (rkTwoStageOrderTwo_isOrderTwo hc₂)
  rw [ButcherTableau.hasQuadratureOrder_iff]; intro k hk1 hk2; interval_cases k
  · simp
  · simpa [one_div] using h2

/-- The cubic tall-tree sum `∑ i, ∑ j, b_i a_{ij} c_j` vanishes identically on
`rkTwoStageOrderTwo c₂` for every `c₂ : ℝ`. -/
theorem rkTwoStageOrderTwo_tallTree_eq_zero (c₂ : ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2,
      (rkTwoStageOrderTwo c₂).weights i * (rkTwoStageOrderTwo c₂).matrix i j *
        (rkTwoStageOrderTwo c₂).nodes j) = 0 := by
  simp [Fin.sum_univ_two]

/-- For `c₂ ≠ 0`, the cubic bushy-tree equation `∑ i, b_i c_i^2 = 1 / 3` holds on
`rkTwoStageOrderTwo c₂` if and only if `c₂ = 2 / 3` (Ralston's nodes). -/
theorem rkTwoStageOrderTwo_bushyTree_eq_third_iff {c₂ : ℝ} (hc₂ : c₂ ≠ 0) :
    ((∑ i : Fin 2,
        (rkTwoStageOrderTwo c₂).weights i * (rkTwoStageOrderTwo c₂).nodes i ^ 2) = 1 / 3) ↔
      c₂ = 2 / 3 := by
  have heval : (∑ i : Fin 2,
      (rkTwoStageOrderTwo c₂).weights i * (rkTwoStageOrderTwo c₂).nodes i ^ 2) = c₂ / 2 := by
    rw [Fin.sum_univ_two]; simp; field_simp
  rw [heval]; constructor <;> intro h <;> linarith

/-- At Ralston's parameter `c₂ = 2 / 3`, the bushy-tree sum equals `1 / 3`. -/
theorem rkTwoStageOrderTwo_two_thirds_bushyTree :
    (∑ i : Fin 2,
      (rkTwoStageOrderTwo (2 / 3)).weights i * (rkTwoStageOrderTwo (2 / 3)).nodes i ^ 2) =
        1 / 3 :=
  (rkTwoStageOrderTwo_bushyTree_eq_third_iff (by norm_num)).mpr rfl

/-- At `c₂ = 2 / 3`, `rkTwoStageOrderTwo (2 / 3)` satisfies `HasQuadratureOrder 2`. -/
theorem rkTwoStageOrderTwo_two_thirds_hasQuadratureOrder_two :
    (rkTwoStageOrderTwo (2 / 3)).HasQuadratureOrder 2 :=
  rkTwoStageOrderTwo_hasQuadratureOrder_two (by norm_num)

/-- At `c₂ = 2 / 3`, `rkTwoStageOrderTwo (2 / 3)` achieves quadrature order `B(3)`. -/
theorem rkTwoStageOrderTwo_two_thirds_hasQuadratureOrder_three :
    (rkTwoStageOrderTwo (2 / 3)).HasQuadratureOrder 3 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]; intro k hk1 hk3; interval_cases k
  · exact rkTwoStageOrderTwo_two_thirds_hasQuadratureOrder_two 1 le_rfl (by omega)
  · exact rkTwoStageOrderTwo_two_thirds_hasQuadratureOrder_two 2 (by omega) le_rfl
  · simpa [one_div] using rkTwoStageOrderTwo_two_thirds_bushyTree

/-- For `c₂ ≠ 0` and `c₂ ≠ c₃`, the three-stage weight expression
`(2 - 3 c_3) / (6 c_2 (c_2 - c_3))` equals the two-stage weight `1 / (2 c_2)` if and only if
`c₂ = 2 / 3`. -/
theorem rkTwoStage_literal_line448_weight_eq_iff {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₂₃ : c₂ ≠ c₃) :
    (2 - 3 * c₃) / (6 * c₂ * (c₂ - c₃)) = 1 / (2 * c₂) ↔ c₂ = 2 / 3 := by
  have hsub : c₂ - c₃ ≠ 0 := sub_ne_zero.mpr hc₂₃
  have hden1 : 6 * c₂ * (c₂ - c₃) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc₂) hsub
  have hden2 : 2 * c₂ ≠ 0 := mul_ne_zero two_ne_zero hc₂
  rw [div_eq_div_iff hden1 hden2]
  constructor
  · intro h
    have hfac : c₂ * (3 * c₂ - 2) = 0 := by linear_combination -h / 2
    rcases mul_eq_zero.mp hfac with h0 | h23 <;> [exact absurd h0 hc₂; linarith]
  · rintro rfl; ring

/-- Concrete counterexamples `(c₂, c₃) = (1, 0)` and `(1 / 2, 0)` witnessing that
`(2 - 3 c_3) / (6 c_2 (c_2 - c_3))` differs from `1 / (2 c_2)`. -/
theorem rkTwoStage_literal_line448_weight_ne :
    ((2 - 3 * (0 : ℝ)) / (6 * (1 : ℝ) * ((1 : ℝ) - 0)) ≠ 1 / (2 * (1 : ℝ))) ∧
      ((2 - 3 * (0 : ℝ)) / (6 * (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 0)) ≠ 1 / (2 * (1 / 2 : ℝ))) := by
  constructor <;> norm_num

end TwoStageRK

/-! ### 2. $(s = 2, r = 2)$ MSRKTASE Family and Order-2 Characterization -/

section OrderTwoFamily

/-- General `β`-normalized `(s = 2, r = 2)` MSRKTASE family built on `rkTwoStageOrderTwo (2 / 3)`
with `β = ![![1 - β₁₂, β₁₂], ![1 - β₂₂, β₂₂]]` and shift parameter `α`. -/
noncomputable def msrktase2Raw (α β₁₂ β₂₂ : ℝ) : ModifiedSinglyRKTaseTableau 2 2 where
  rk := rkTwoStageOrderTwo (2 / 3)
  beta := Matrix.of ![![1 - β₁₂, β₁₂], ![1 - β₂₂, β₂₂]]
  alpha := α

lemma msrktase2Raw_def (α β₁₂ β₂₂ : ℝ) :
    msrktase2Raw α β₁₂ β₂₂ =
      { rk := rkTwoStageOrderTwo (2 / 3)
        beta := Matrix.of ![![1 - β₁₂, β₁₂], ![1 - β₂₂, β₂₂]]
        alpha := α } := rfl

@[simp] lemma msrktase2Raw_rk (α β₁₂ β₂₂ : ℝ) :
    (msrktase2Raw α β₁₂ β₂₂).rk = rkTwoStageOrderTwo (2 / 3) := rfl
@[simp, grind =] lemma msrktase2Raw_beta_apply (α β₁₂ β₂₂ : ℝ) (i l : Fin 2) :
    (msrktase2Raw α β₁₂ β₂₂).beta i l =
      (![![1 - β₁₂, β₁₂], ![1 - β₂₂, β₂₂]] : Fin 2 → Fin 2 → ℝ) i l := rfl
@[simp] lemma msrktase2Raw_alpha (α β₁₂ β₂₂ : ℝ) :
    (msrktase2Raw α β₁₂ β₂₂).alpha = α := rfl

/-- `msrktase2Raw α β₁₂ β₂₂` is well-formed whenever `0 < α`. -/
theorem msrktase2Raw_isWellFormed {α : ℝ} (hα : 0 < α) (β₁₂ β₂₂ : ℝ) :
    (msrktase2Raw α β₁₂ β₂₂).IsWellFormed :=
  ModifiedSinglyRKTaseTableau.isWellFormed_iff.mpr
    ⟨rkTwoStageOrderTwo_isExplicit (2 / 3), rkTwoStageOrderTwo_isNodeConsistent (2 / 3), hα⟩

/-- `msrktase2Raw α β₁₂ β₂₂` satisfies the stage-wise normalization `∑ l, β_{i,l} = 1`. -/
theorem msrktase2Raw_isNormalizedBeta (α β₁₂ β₂₂ : ℝ) :
    (msrktase2Raw α β₁₂ β₂₂).IsNormalizedBeta := by
  rw [ModifiedSinglyRKTaseTableau.isNormalizedBeta_iff]; intro i; fin_cases i <;> simp

/-- Exact evaluation `b̂ᵀ (Γ *ᵥ 1) = α * (β₁₂ + 3 * β₂₂ + 4) / 4` on `msrktase2Raw α β₁₂ β₂₂`. -/
theorem msrktase2Raw_dotProduct_bHat_gammaMat_one (α β₁₂ β₂₂ : ℝ) :
    dotProduct (msrktase2Raw α β₁₂ β₂₂).toSinglyWTableau.bHat
        ((msrktase2Raw α β₁₂ β₂₂).toSinglyWTableau.gammaMat *ᵥ 1) =
      α * (β₁₂ + 3 * β₂₂ + 4) / 4 := by
  rw [dotProduct, sum_fin_mul_eq]
  simp_rw [ModifiedSinglyRKTaseTableau.toSinglyWTableau_bHat_apply, stageBlockIdx_stageSubIndex,
    subStageIdx_stageSubIndex,
    (msrktase2Raw α β₁₂ β₂₂).toSinglyWTableau_gammaMat_mulVec_one_stageSubIndex]
  simp [Fin.sum_univ_two]; ring

/-- For `α ≠ 0`, `msrktase2Raw α β₁₂ β₂₂` satisfies `IsWOrderTwo` if and only if
`β₂₂ = -(4 + β₁₂) / 3`. -/
theorem msrktase2Raw_isWOrderTwo_iff {α β₁₂ β₂₂ : ℝ} (hα : α ≠ 0) :
    (msrktase2Raw α β₁₂ β₂₂).toSinglyWTableau.IsWOrderTwo ↔ β₂₂ = -(4 + β₁₂) / 3 := by
  have hrk := rkTwoStageOrderTwo_isExplicit (2 / 3)
  have hc := rkTwoStageOrderTwo_isNodeConsistent (2 / 3)
  have hnorm := msrktase2Raw_isNormalizedBeta α β₁₂ β₂₂
  obtain ⟨h1, h2⟩ := ButcherTableau.isOrderTwo_iff.mp
    (rkTwoStageOrderTwo_isOrderTwo (c₂ := 2 / 3) (by norm_num))
  rw [SinglyWTableau.isWOrderTwo_iff, SinglyWTableau.isWOrderOne_iff,
    (msrktase2Raw α β₁₂ β₂₂).dotProduct_toSinglyWTableau_bHat_one hnorm,
    (msrktase2Raw α β₁₂ β₂₂).dotProduct_toSinglyWTableau_bHat_cHat hrk hc hnorm,
    msrktase2Raw_dotProduct_bHat_gammaMat_one, msrktase2Raw_rk,
    ButcherTableau.isOrderOne_iff.mp h1, h2]
  simp only [true_and]; constructor
  · intro h0
    rcases mul_eq_zero.mp (show α * (β₁₂ + 3 * β₂₂ + 4) = 0 by linarith) with hα0 | hlin
    · exact absurd hα0 hα
    · linarith
  · rintro rfl; ring

/-- Two-parameter `(s = 2, r = 2)` second-order MSRKTASE family obtained by setting
`β₂₂ = -(4 + β₁₂) / 3`. -/
noncomputable def msrktase2OrderTwo (α β₁₂ : ℝ) : ModifiedSinglyRKTaseTableau 2 2 :=
  msrktase2Raw α β₁₂ (-(4 + β₁₂) / 3)

lemma msrktase2OrderTwo_def (α β₁₂ : ℝ) :
    msrktase2OrderTwo α β₁₂ = msrktase2Raw α β₁₂ (-(4 + β₁₂) / 3) := rfl

@[simp] lemma msrktase2OrderTwo_rk (α β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).rk = rkTwoStageOrderTwo (2 / 3) := rfl
@[simp] lemma msrktase2OrderTwo_alpha (α β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).alpha = α := rfl

/-- `msrktase2OrderTwo α β₁₂` is well-formed whenever `0 < α`. -/
theorem msrktase2OrderTwo_isWellFormed {α : ℝ} (hα : 0 < α) (β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).IsWellFormed := msrktase2Raw_isWellFormed hα β₁₂ _

/-- `msrktase2OrderTwo α β₁₂` satisfies `IsNormalizedBeta` for all `α β₁₂ : ℝ`. -/
theorem msrktase2OrderTwo_isNormalizedBeta (α β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).IsNormalizedBeta := msrktase2Raw_isNormalizedBeta α β₁₂ _

/-- `msrktase2OrderTwo α β₁₂` satisfies all order-2 $W$-method conditions (`IsWOrderTwo`)
unconditionally for all `α β₁₂ : ℝ`. -/
theorem msrktase2OrderTwo_isWOrderTwo (α β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau.IsWOrderTwo := by
  have hrk := rkTwoStageOrderTwo_isExplicit (2 / 3)
  have hc := rkTwoStageOrderTwo_isNodeConsistent (2 / 3)
  have hnorm := msrktase2OrderTwo_isNormalizedBeta α β₁₂
  obtain ⟨h1, h2⟩ := ButcherTableau.isOrderTwo_iff.mp
    (rkTwoStageOrderTwo_isOrderTwo (c₂ := 2 / 3) (by norm_num))
  rw [SinglyWTableau.isWOrderTwo_iff, SinglyWTableau.isWOrderOne_iff,
    (msrktase2OrderTwo α β₁₂).dotProduct_toSinglyWTableau_bHat_one hnorm,
    (msrktase2OrderTwo α β₁₂).dotProduct_toSinglyWTableau_bHat_cHat hrk hc hnorm,
    msrktase2OrderTwo_def, msrktase2Raw_dotProduct_bHat_gammaMat_one, msrktase2Raw_rk,
    ButcherTableau.isOrderOne_iff.mp h1, h2]
  exact ⟨rfl, rfl, by ring⟩

/-- `msrktase2OrderTwo α β₁₂` satisfies the exact-Jacobian Rosenbrock order-2 conditions
(`IsRosenbrockOrderTwo`) unconditionally for all `α β₁₂ : ℝ`. -/
theorem msrktase2OrderTwo_isRosenbrockOrderTwo (α β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau.IsRosenbrockOrderTwo :=
  (msrktase2OrderTwo_isWOrderTwo α β₁₂).isRosenbrockOrderTwo
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau_isExplicitSinglyW

end OrderTwoFamily

/-! ### 3. Nilpotent Moments, Asymptotic Stability Limit $\hat R(\infty)$, and Root Selection -/

section StabilityLimitAndRoots

private lemma sum_fin4_eq {M : Type*} [AddCommMonoid M] (g : Fin (2 * 2) → M) :
    (∑ m : Fin (2 * 2), g m) = g 0 + g 1 + g 2 + g 3 := by
  rw [sum_fin_mul_eq]; simp only [Fin.sum_univ_two]
  have h00 : stageSubIndex (0 : Fin 2) (0 : Fin 2) = 0 := by decide
  have h01 : stageSubIndex (0 : Fin 2) (1 : Fin 2) = 1 := by decide
  have h10 : stageSubIndex (1 : Fin 2) (0 : Fin 2) = 2 := by decide
  have h11 : stageSubIndex (1 : Fin 2) (1 : Fin 2) = 3 := by decide
  rw [h00, h01, h10, h11]; abel

private lemma fin4_idx :
    stageBlockIdx (0 : Fin (2 * 2)) = 0 ∧ stageBlockIdx (1 : Fin (2 * 2)) = 0 ∧
      stageBlockIdx (2 : Fin (2 * 2)) = 1 ∧ stageBlockIdx (3 : Fin (2 * 2)) = 1 ∧
      subStageIdx (0 : Fin (2 * 2)) = 0 ∧ subStageIdx (1 : Fin (2 * 2)) = 1 ∧
      subStageIdx (2 : Fin (2 * 2)) = 0 ∧ subStageIdx (3 : Fin (2 * 2)) = 1 := by decide

private lemma forall_fin4 {P : Fin (2 * 2) → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ m, P m := fun m ↦ by
  fin_cases m <;> assumption

private lemma msrktase2OrderTwo_bHat_vec (α β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau.bHat =
      ![(1 - β₁₂) / 4, β₁₂ / 4, (7 + β₁₂) / 4, -(4 + β₁₂) / 4] := by
  ext m; revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [msrktase2OrderTwo_def, fin4_idx] <;>
    ring

private lemma msrktase2OrderTwo_nilpotent_moments (α β₁₂ : ℝ) :
    let W := (msrktase2OrderTwo α β₁₂).toSinglyWTableau
    dotProduct W.bHat ((W.nilpotentPart ^ 0) *ᵥ 1) = 1 ∧
      dotProduct W.bHat ((W.nilpotentPart ^ 1) *ᵥ 1) = 1 / 2 - α ∧
      dotProduct W.bHat ((W.nilpotentPart ^ 2) *ᵥ 1) = α * (β₁₂ - 2) / 3 ∧
      dotProduct W.bHat ((W.nilpotentPart ^ 3) *ᵥ 1) = -α ^ 2 * β₁₂ * (β₁₂ + 4) / 6 := by
  intro W
  have hv0 : (W.nilpotentPart ^ 0) *ᵥ (1 : Fin (2 * 2) → ℝ) = ![1, 1, 1, 1] := by
    ext m; revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp
  have hv1 : W.nilpotentPart *ᵥ (1 : Fin (2 * 2) → ℝ) = ![0, α, 2 / 3, 2 / 3 + α] := by
    ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]; revert m
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [W, SinglyWTableau.nilpotentPart_apply, msrktase2OrderTwo_def, fin4_idx] <;> ring
  have hv2 : (W.nilpotentPart ^ 2) *ᵥ (1 : Fin (2 * 2) → ℝ) =
      ![0, 0, 2 * α * β₁₂ / 3, 2 * α * (β₁₂ + 1) / 3] := by
    rw [sq, ← Matrix.mulVec_mulVec, hv1]; ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]
    revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [W, SinglyWTableau.nilpotentPart_apply, msrktase2OrderTwo_def, fin4_idx] <;> ring
  have hv3 : (W.nilpotentPart ^ 3) *ᵥ (1 : Fin (2 * 2) → ℝ) =
      ![0, 0, 0, 2 * α ^ 2 * β₁₂ / 3] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv2]; ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]
    (revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [W, SinglyWTableau.nilpotentPart_apply, msrktase2OrderTwo_def, fin4_idx])
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv0, dotProduct, sum_fin4_eq, msrktase2OrderTwo_bHat_vec]; simp; ring
  · rw [pow_one, hv1, dotProduct, sum_fin4_eq, msrktase2OrderTwo_bHat_vec]; simp; ring
  · rw [hv2, dotProduct, sum_fin4_eq, msrktase2OrderTwo_bHat_vec]; simp; ring
  · rw [hv3, dotProduct, sum_fin4_eq, msrktase2OrderTwo_bHat_vec]; simp; ring

/-- Exact closed form of the asymptotic stability limit
`R̂(∞) = 1 - b̂ᵀ (Â + Γ)⁻¹ 1 = -(-7 + 12 α - 6 α^2 + 6 β₁₂ + β₁₂^2) / (6 α^2)` for
`msrktase2OrderTwo α β₁₂` whenever `α ≠ 0`. -/
theorem msrktase2OrderTwo_stabilityLimitInf {α : ℝ} (hα : α ≠ 0) (β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau.stabilityLimitInf =
      -(-7 + 12 * α - 6 * α ^ 2 + 6 * β₁₂ + β₁₂ ^ 2) / (6 * α ^ 2) := by
  let W := (msrktase2OrderTwo α β₁₂).toSinglyWTableau
  have hW : W.IsExplicitSinglyW := (msrktase2OrderTwo α β₁₂).toSinglyWTableau_isExplicitSinglyW
  have hdet : (W.aHat + W.gammaMat).det ≠ 0 := by
    rw [W.det_aHat_add_gammaMat hW]; exact pow_ne_zero _ (by simpa [W] using hα)
  have hN4 : W.nilpotentPart ^ 4 = 0 := W.nilpotentPart_pow_eq_zero hW
  let N := W.nilpotentPart
  let polyN : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
    (α ^ 3) • 1 - (α ^ 2) • N + α • N ^ 2 - N ^ 3
  let invM : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := (α ^ 4)⁻¹ • polyN
  have hsum_eq : W.aHat + W.gammaMat = α • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) + N := by
    ext i j; dsimp only [W, N]
    rw [Matrix.add_apply, Matrix.add_apply, SinglyWTableau.gammaMat_apply, Matrix.smul_apply,
      SinglyWTableau.nilpotentPart_apply, smul_eq_mul,
      ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha, msrktase2OrderTwo_alpha]
    ring
  have hinv : (W.aHat + W.gammaMat)⁻¹ = invM := by
    refine Matrix.inv_eq_right_inv ?_
    have hpoly : (α • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) + N) * polyN =
        (α ^ 4) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) := by
      have hraw : (α • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) + N) * polyN =
          (α ^ 4) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) - N ^ 4 := by
        dsimp only [polyN]; ext i j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, ← sq, ← pow_succ',
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hraw, hN4, sub_zero]
    rw [hsum_eq]; dsimp only [invM]
    rw [Matrix.mul_smul, hpoly, smul_smul, inv_mul_cancel₀ (pow_ne_zero 4 hα), one_smul]
  obtain ⟨hm0, hm1, hm2, hm3⟩ := msrktase2OrderTwo_nilpotent_moments α β₁₂
  have hm0' : dotProduct W.bHat 1 = 1 := by simpa [W] using hm0
  have hm1' : dotProduct W.bHat (W.nilpotentPart *ᵥ 1) = 1 / 2 - α := by simpa [W] using hm1
  change W.stabilityLimitInf = _
  rw [W.stabilityLimitInf_of_det_ne_zero hdet, hinv]
  dsimp only [invM, polyN, N]
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, dotProduct_sub, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, inv_eq_one_div]; rw [hm0', hm1', hm2, hm3]; field_simp [hα]; ring

/-- Selected root `β₁₂ = -3 + √(16 - 12 α + 6 α^2)` making `R̂(∞) = 0`. -/
noncomputable def msrktase2Beta12Plus (α : ℝ) : ℝ := -3 + √(16 - 12 * α + 6 * α ^ 2)

lemma msrktase2Beta12Plus_def (α : ℝ) :
    msrktase2Beta12Plus α = -3 + √(16 - 12 * α + 6 * α ^ 2) := rfl

/-- Companion root `β₁₂ = -3 - √(16 - 12 α + 6 α^2)` of `R̂(∞) = 0`. -/
noncomputable def msrktase2Beta12Minus (α : ℝ) : ℝ := -3 - √(16 - 12 * α + 6 * α ^ 2)

lemma msrktase2Beta12Minus_def (α : ℝ) :
    msrktase2Beta12Minus α = -3 - √(16 - 12 * α + 6 * α ^ 2) := rfl

/-- Uniform positivity bound `10 ≤ 16 - 12 α + 6 α^2` (`= 6 (α - 1)^2 + 10`) for all `α : ℝ`. -/
theorem ten_le_msrktase2Discriminant (α : ℝ) : 10 ≤ 16 - 12 * α + 6 * α ^ 2 := by
  linarith [sq_nonneg (α - 1)]

/-- The two real roots `msrktase2Beta12Minus α` and `msrktase2Beta12Plus α` are distinct. -/
theorem msrktase2Beta12Minus_ne_plus (α : ℝ) :
    msrktase2Beta12Minus α ≠ msrktase2Beta12Plus α := by
  have hpos : 0 < √(16 - 12 * α + 6 * α ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [ten_le_msrktase2Discriminant α])
  rw [msrktase2Beta12Minus_def, msrktase2Beta12Plus_def]; linarith

/-- For `α ≠ 0`, `R̂(∞) = 0` on `msrktase2OrderTwo α β₁₂` holds if and only if
`β₁₂ = msrktase2Beta12Plus α` or `β₁₂ = msrktase2Beta12Minus α`. -/
theorem msrktase2OrderTwo_stabilityLimitInf_eq_zero_iff {α β₁₂ : ℝ} (hα : α ≠ 0) :
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau.stabilityLimitInf = 0 ↔
      β₁₂ = msrktase2Beta12Plus α ∨ β₁₂ = msrktase2Beta12Minus α := by
  rw [msrktase2OrderTwo_stabilityLimitInf hα]
  have hden : 6 * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
  have hsq_S : √(16 - 12 * α + 6 * α ^ 2) ^ 2 = 16 - 12 * α + 6 * α ^ 2 :=
    Real.sq_sqrt (by linarith [ten_le_msrktase2Discriminant α])
  rw [div_eq_zero_iff, or_iff_left hden, neg_eq_zero]
  have hfac : -7 + 12 * α - 6 * α ^ 2 + 6 * β₁₂ + β₁₂ ^ 2 =
      (β₁₂ - msrktase2Beta12Plus α) * (β₁₂ - msrktase2Beta12Minus α) := by
    rw [msrktase2Beta12Plus_def, msrktase2Beta12Minus_def]; linear_combination hsq_S
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- One-parameter family of `(s = 2, r = 2)` second-order MSRKTASE methods satisfying `R̂(∞) = 0`
via `β₁₂ = -3 + √(16 - 12 α + 6 α^2)`. -/
noncomputable def msrktase2LFamily (α : ℝ) : ModifiedSinglyRKTaseTableau 2 2 :=
  msrktase2OrderTwo α (msrktase2Beta12Plus α)

lemma msrktase2LFamily_def (α : ℝ) :
    msrktase2LFamily α = msrktase2OrderTwo α (msrktase2Beta12Plus α) := rfl

@[simp] lemma msrktase2LFamily_rk (α : ℝ) :
    (msrktase2LFamily α).rk = rkTwoStageOrderTwo (2 / 3) := rfl
@[simp] lemma msrktase2LFamily_alpha (α : ℝ) : (msrktase2LFamily α).alpha = α := rfl

/-- `msrktase2LFamily α` is well-formed whenever `0 < α`. -/
theorem msrktase2LFamily_isWellFormed {α : ℝ} (hα : 0 < α) : (msrktase2LFamily α).IsWellFormed :=
  msrktase2OrderTwo_isWellFormed hα _

/-- `msrktase2LFamily α` satisfies `IsNormalizedBeta` for every `α : ℝ`. -/
theorem msrktase2LFamily_isNormalizedBeta (α : ℝ) : (msrktase2LFamily α).IsNormalizedBeta :=
  msrktase2OrderTwo_isNormalizedBeta α _

/-- `msrktase2LFamily α` satisfies `IsWOrderTwo` for every `α : ℝ`. -/
theorem msrktase2LFamily_isWOrderTwo (α : ℝ) :
    (msrktase2LFamily α).toSinglyWTableau.IsWOrderTwo := msrktase2OrderTwo_isWOrderTwo α _

/-- `msrktase2LFamily α` satisfies `IsRosenbrockOrderTwo` for every `α : ℝ`. -/
theorem msrktase2LFamily_isRosenbrockOrderTwo (α : ℝ) :
    (msrktase2LFamily α).toSinglyWTableau.IsRosenbrockOrderTwo :=
  msrktase2OrderTwo_isRosenbrockOrderTwo α _

/-- For every `α ≠ 0`, `msrktase2LFamily α` has `R̂(∞) = 0`. -/
theorem msrktase2LFamily_stabilityLimitInf {α : ℝ} (hα : α ≠ 0) :
    (msrktase2LFamily α).toSinglyWTableau.stabilityLimitInf = 0 :=
  (msrktase2OrderTwo_stabilityLimitInf_eq_zero_iff hα).mpr (Or.inl rfl)

end StabilityLimitAndRoots

/-! ### 4. Error Norms $C_3$, $D_3$, Strict Monotonicity in $\alpha$, and $D_3 = 0$ Trade-Off -/

namespace SinglyWTableau

section ErrorNorms
variable {sHat : ℕ}

/-- Euclidean norm `C_3` of the four non-bushy third-order $W$-method order residuals
`((b̂ᵀ Â ĉ - 1/6)^2 + (b̂ᵀ Γ^2 1)^2 + (b̂ᵀ Â Γ 1)^2 + (b̂ᵀ Γ Â 1)^2)^{1/2}`. -/
noncomputable def errorNormC3 (W : SinglyWTableau sHat) : ℝ :=
  √((dotProduct W.bHat (W.aHat *ᵥ W.cHat) - 1 / 6) ^ 2 +
    (dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ 1)) ^ 2 +
    (dotProduct W.bHat ((W.aHat * W.gammaMat) *ᵥ 1)) ^ 2 +
    (dotProduct W.bHat ((W.gammaMat * W.aHat) *ᵥ 1)) ^ 2)

lemma errorNormC3_def (W : SinglyWTableau sHat) :
    W.errorNormC3 =
      √((dotProduct W.bHat (W.aHat *ᵥ W.cHat) - 1 / 6) ^ 2 +
        (dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ 1)) ^ 2 +
        (dotProduct W.bHat ((W.aHat * W.gammaMat) *ᵥ 1)) ^ 2 +
        (dotProduct W.bHat ((W.gammaMat * W.aHat) *ᵥ 1)) ^ 2) := rfl

/-- Exact-Jacobian ($W = \partial f / \partial y$) third-order error residual
`D_3 = |b̂ᵀ (Γ + Â)^2 1 - 1 / 6|`. -/
noncomputable def errorNormD3 (W : SinglyWTableau sHat) : ℝ :=
  |dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 2) *ᵥ 1) - 1 / 6|

lemma errorNormD3_def (W : SinglyWTableau sHat) :
    W.errorNormD3 = |dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 2) *ᵥ 1) - 1 / 6| := rfl

@[simp] lemma errorNormC3_nonneg (W : SinglyWTableau sHat) : 0 ≤ W.errorNormC3 :=
  Real.sqrt_nonneg _
@[simp] lemma errorNormD3_nonneg (W : SinglyWTableau sHat) : 0 ≤ W.errorNormD3 := abs_nonneg _

/-- `W.errorNormD3 = 0` holds iff `b̂ᵀ (Γ + Â)^2 1 = 1 / 6`. -/
theorem errorNormD3_eq_zero_iff (W : SinglyWTableau sHat) :
    W.errorNormD3 = 0 ↔ dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 2) *ᵥ 1) = 1 / 6 := by
  rw [errorNormD3_def, abs_eq_zero, sub_eq_zero]

end ErrorNorms

end SinglyWTableau

section OrderTwoErrorNorms

private lemma msrktase2OrderTwo_orderThree_residuals (α β₁₂ : ℝ) :
    let W := (msrktase2OrderTwo α β₁₂).toSinglyWTableau
    dotProduct W.bHat (W.aHat *ᵥ W.cHat) = 0 ∧
      dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ 1) = -(α ^ 2) ∧
      dotProduct W.bHat ((W.aHat * W.gammaMat) *ᵥ 1) = α * (β₁₂ + 1) / 2 ∧
      dotProduct W.bHat ((W.gammaMat * W.aHat) *ᵥ 1) = -(α * (β₁₂ + 1) / 6) := by
  intro W
  have hac : dotProduct W.bHat (W.aHat *ᵥ W.cHat) = 0 := by
    rw [(msrktase2OrderTwo α β₁₂).dotProduct_toSinglyWTableau_bHat_aHat_cHat
      (rkTwoStageOrderTwo_isExplicit (2 / 3)) (rkTwoStageOrderTwo_isNodeConsistent (2 / 3))
      (msrktase2OrderTwo_isNormalizedBeta α β₁₂), msrktase2OrderTwo_rk,
      rkTwoStageOrderTwo_tallTree_eq_zero]
  have hg1 : W.gammaMat *ᵥ (1 : Fin (2 * 2) → ℝ) = ![α, 2 * α, α, 2 * α] := by
    ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]; revert m
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [W, SinglyWTableau.gammaMat_apply, fin4_idx] <;> ring
  have hg2 : (W.gammaMat ^ 2) *ᵥ (1 : Fin (2 * 2) → ℝ) = ![α ^ 2, 3 * α ^ 2, α ^ 2, 3 * α ^ 2] := by
    rw [sq, ← Matrix.mulVec_mulVec, hg1]; ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]
    revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [W, SinglyWTableau.gammaMat_apply, fin4_idx] <;> ring
  have hag : (W.aHat * W.gammaMat) *ᵥ (1 : Fin (2 * 2) → ℝ) =
      ![0, 0, 2 * α * (1 + β₁₂) / 3, 2 * α * (1 + β₁₂) / 3] := by
    rw [← Matrix.mulVec_mulVec, hg1]; ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]
    revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [W, msrktase2OrderTwo_def, fin4_idx] <;> ring
  have ha1 : W.aHat *ᵥ (1 : Fin (2 * 2) → ℝ) = ![0, 0, 2 / 3, 2 / 3] := by
    ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]
    revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp [W, msrktase2OrderTwo_def, fin4_idx] <;> ring
  have hga : (W.gammaMat * W.aHat) *ᵥ (1 : Fin (2 * 2) → ℝ) = ![0, 0, 2 * α / 3, 4 * α / 3] := by
    rw [← Matrix.mulVec_mulVec, ha1]; ext m; rw [Matrix.mulVec, dotProduct, sum_fin4_eq]
    revert m; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [W, SinglyWTableau.gammaMat_apply, fin4_idx] <;> ring
  refine ⟨hac, ?_, ?_, ?_⟩
  · rw [hg2, dotProduct, sum_fin4_eq, msrktase2OrderTwo_bHat_vec]; simp; ring
  · rw [hag, dotProduct, sum_fin4_eq, msrktase2OrderTwo_bHat_vec]; simp; ring
  · rw [hga, dotProduct, sum_fin4_eq, msrktase2OrderTwo_bHat_vec]; simp; ring

/-- Exact closed form of `C_3^2` on `msrktase2OrderTwo α β₁₂`:
`C_3^2 = 1 / 36 + α^4 + 5 α^2 (β₁₂ + 1)^2 / 18`. -/
theorem msrktase2OrderTwo_errorNormC3_sq (α β₁₂ : ℝ) :
    ((msrktase2OrderTwo α β₁₂).toSinglyWTableau.errorNormC3) ^ 2 =
      1 / 36 + α ^ 4 + 5 * α ^ 2 * (β₁₂ + 1) ^ 2 / 18 := by
  obtain ⟨hac, hg2, hag, hga⟩ := msrktase2OrderTwo_orderThree_residuals α β₁₂
  rw [SinglyWTableau.errorNormC3_def, Real.sq_sqrt (by positivity), hac, hg2, hag, hga]; ring

/-- Exact closed form of `D_3` on `msrktase2OrderTwo α β₁₂`:
`D_3 = |α^2 - α * (β₁₂ + 1) / 3 + 1 / 6|`. -/
theorem msrktase2OrderTwo_errorNormD3 (α β₁₂ : ℝ) :
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau.errorNormD3 =
      |α ^ 2 - α * (β₁₂ + 1) / 3 + 1 / 6| := by
  let W := (msrktase2OrderTwo α β₁₂).toSinglyWTableau
  have hW : W.IsExplicitSinglyW := (msrktase2OrderTwo α β₁₂).toSinglyWTableau_isExplicitSinglyW
  obtain ⟨hac, hg2, hag, hga⟩ := msrktase2OrderTwo_orderThree_residuals α β₁₂
  have ha2 : (W.aHat * W.aHat) *ᵥ (1 : Fin (2 * 2) → ℝ) = W.aHat *ᵥ W.cHat := by
    rw [← Matrix.mulVec_mulVec, ← hW.cHat_eq_aHat_mulVec_one]
  have hexp : ((W.gammaMat + W.aHat) ^ 2) *ᵥ (1 : Fin (2 * 2) → ℝ) =
      (W.gammaMat ^ 2) *ᵥ 1 + (W.gammaMat * W.aHat) *ᵥ 1 +
        (W.aHat * W.gammaMat) *ᵥ 1 + W.aHat *ᵥ W.cHat := by
    have hmat : (W.gammaMat + W.aHat) ^ 2 =
        W.gammaMat ^ 2 + W.gammaMat * W.aHat + W.aHat * W.gammaMat + W.aHat * W.aHat := by
      noncomm_ring
    rw [hmat, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, ha2]
  change W.errorNormD3 = _
  rw [SinglyWTableau.errorNormD3_def, hexp, dotProduct_add, dotProduct_add, dotProduct_add,
    hg2, hga, hag, hac, ← abs_neg]
  congr 1; ring

/-- For every `α ≠ 0`, the selected root `msrktase2Beta12Plus α` yields a strictly smaller
third-order error norm `C_3` than the companion root `msrktase2Beta12Minus α`. -/
theorem msrktase2LFamily_errorNormC3_lt_minus {α : ℝ} (hα : α ≠ 0) :
    (msrktase2LFamily α).toSinglyWTableau.errorNormC3 <
      (msrktase2OrderTwo α (msrktase2Beta12Minus α)).toSinglyWTableau.errorNormC3 := by
  have hS : 0 < √(16 - 12 * α + 6 * α ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [ten_le_msrktase2Discriminant α])
  have hdiff : ((msrktase2OrderTwo α (msrktase2Beta12Minus α)).toSinglyWTableau.errorNormC3) ^ 2 -
      ((msrktase2LFamily α).toSinglyWTableau.errorNormC3) ^ 2 =
        20 * α ^ 2 * √(16 - 12 * α + 6 * α ^ 2) / 9 := by
    rw [msrktase2LFamily_def, msrktase2OrderTwo_errorNormC3_sq, msrktase2OrderTwo_errorNormC3_sq,
      msrktase2Beta12Plus_def, msrktase2Beta12Minus_def]; ring
  have hpos : 0 < 20 * α ^ 2 * √(16 - 12 * α + 6 * α ^ 2) / 9 :=
    div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hα)) hS) (by norm_num)
  nlinarith [(msrktase2LFamily α).toSinglyWTableau.errorNormC3_nonneg,
    (msrktase2OrderTwo α (msrktase2Beta12Minus α)).toSinglyWTableau.errorNormC3_nonneg]

/-- The third-order error norm `C_3(α)` of `msrktase2LFamily α` is strictly increasing on
`(0, ∞)` (`Set.Ioi 0`). -/
theorem msrktase2LFamily_errorNormC3_strictMonoOn :
    StrictMonoOn (fun α ↦ (msrktase2LFamily α).toSinglyWTableau.errorNormC3) (Set.Ioi 0) := by
  let q : ℝ → ℝ := fun α ↦ 16 - 12 * α + 6 * α ^ 2
  let g : ℝ → ℝ := fun α ↦ α * (√(q α) - 2)
  have hq_pos : ∀ α : ℝ, 0 < q α := fun α ↦ by
    dsimp only [q]; linarith [ten_le_msrktase2Discriminant α]
  have hg_pos : ∀ α : ℝ, 0 < α → 0 < g α := fun α hα ↦ by
    have hgt2 : 2 < √(q α) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num)
        (by dsimp only [q]; linarith [ten_le_msrktase2Discriminant α])
    exact mul_pos hα (sub_pos.mpr hgt2)
  have hg_deriv : ∀ α : ℝ,
      HasDerivAt g ((12 * α ^ 2 - 18 * α + 16 - 2 * √(q α)) / √(q α)) α := fun α ↦ by
    have hq' : HasDerivAt q (-12 + 12 * α) α :=
      (((hasDerivAt_const α (16 : ℝ)).sub ((hasDerivAt_id α).const_mul 12)).add
          ((hasDerivAt_pow 2 α).const_mul 6)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hsub' := (hq'.sqrt (hq_pos α).ne').sub_const (2 : ℝ)
    refine ((hasDerivAt_id α).mul hsub').congr_deriv ?_
    have hne : √(q α) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos α)).ne'
    have hsq : √(q α) ^ 2 = q α := Real.sq_sqrt (hq_pos α).le
    dsimp only [id]; field_simp [hne]; linear_combination 2 * hsq
  have hg_mono : StrictMono g := by
    refine strictMono_of_deriv_pos fun α ↦ ?_
    rw [(hg_deriv α).deriv]
    have hS_pos : 0 < √(q α) := Real.sqrt_pos.mpr (hq_pos α)
    have hS_sq : √(q α) ^ 2 = 16 - 12 * α + 6 * α ^ 2 := Real.sq_sqrt (hq_pos α).le
    have hP_pos : 0 < 12 * α ^ 2 - 18 * α + 16 := by nlinarith [sq_nonneg (α - 3 / 4)]
    have hdiff_sq : (2 * √(q α)) ^ 2 < (12 * α ^ 2 - 18 * α + 16) ^ 2 := by
      have hid : (12 * α ^ 2 - 18 * α + 16) ^ 2 - (2 * √(q α)) ^ 2 =
          4 * (6 * α ^ 2 - 9 * α + 4) ^ 2 + 8 * (21 * (α - 5 / 7) ^ 2 + 37 / 7) := by
        linear_combination -4 * hS_sq
      nlinarith [sq_nonneg (6 * α ^ 2 - 9 * α + 4), sq_nonneg (α - 5 / 7)]
    exact div_pos (sub_pos.mpr (by nlinarith)) hS_pos
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hg_lt : g x < g y := hg_mono hxy
  have hg2_lt : g x ^ 2 < g y ^ 2 := by nlinarith [hg_pos x hx, hg_pos y hy]
  have hx4_lt : x ^ 4 < y ^ 4 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
  have hsq_eq : ∀ t : ℝ, ((msrktase2LFamily t).toSinglyWTableau.errorNormC3) ^ 2 =
      1 / 36 + t ^ 4 + 5 * g t ^ 2 / 18 := fun t ↦ by
    rw [msrktase2LFamily_def, msrktase2OrderTwo_errorNormC3_sq, msrktase2Beta12Plus_def]
    dsimp only [g, q]; ring
  have hc3_sq_lt : ((msrktase2LFamily x).toSinglyWTableau.errorNormC3) ^ 2 <
      ((msrktase2LFamily y).toSinglyWTableau.errorNormC3) ^ 2 := by
    rw [hsq_eq x, hsq_eq y]; linarith
  nlinarith [(msrktase2LFamily x).toSinglyWTableau.errorNormC3_nonneg,
    (msrktase2LFamily y).toSinglyWTableau.errorNormC3_nonneg]

/-- `C_3(α)` for `msrktase2LFamily` is not antitone on `[0.3117, 3.257]`. -/
theorem not_antitoneOn_msrktase2LFamily_errorNormC3 :
    ¬ AntitoneOn (fun α ↦ (msrktase2LFamily α).toSinglyWTableau.errorNormC3)
        (Set.Icc (3117 / 10000) (3257 / 1000)) := fun hant ↦ by
  have hlt := msrktase2LFamily_errorNormC3_strictMonoOn
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  have hle := hant (show (1 : ℝ) ∈ Set.Icc (3117 / 10000) (3257 / 1000) by norm_num)
    (show (2 : ℝ) ∈ Set.Icc (3117 / 10000) (3257 / 1000) by norm_num) (by norm_num)
  linarith

/-- For `α ≠ 0`, `D_3 = 0` on `msrktase2OrderTwo α β₁₂` holds if and only if
`β₁₂ = 3 * α - 1 + 1 / (2 * α)`. -/
theorem msrktase2OrderTwo_errorNormD3_eq_zero_iff {α β₁₂ : ℝ} (hα : α ≠ 0) :
    (msrktase2OrderTwo α β₁₂).toSinglyWTableau.errorNormD3 = 0 ↔
      β₁₂ = 3 * α - 1 + 1 / (2 * α) := by
  rw [msrktase2OrderTwo_errorNormD3, abs_eq_zero]; constructor
  · intro h
    have hmul : 2 * α * (α ^ 2 - α * (β₁₂ + 1) / 3 + 1 / 6) = 0 := by rw [h, mul_zero]
    field_simp [hα] at hmul ⊢; linarith
  · rintro rfl; field_simp [hα]; ring

/-- Setting `β₁₂ = 3 * α - 1 + 1 / (2 * α)` (`α ≠ 0`) promotes `msrktase2OrderTwo` to full
Rosenbrock order 3 (`IsRosenbrockOrderThree`, `W = ∂f / ∂y`). -/
theorem msrktase2OrderTwo_isRosenbrockOrderThree_of_beta12 {α : ℝ} (hα : α ≠ 0) :
    (msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.IsRosenbrockOrderThree := by
  let M := msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))
  rw [SinglyWTableau.isRosenbrockOrderThree_iff]
  refine ⟨msrktase2OrderTwo_isRosenbrockOrderTwo α _, ?_, ?_⟩
  · rw [M.dotProduct_toSinglyWTableau_bHat_cHat_pow (rkTwoStageOrderTwo_isExplicit (2 / 3))
      (rkTwoStageOrderTwo_isNodeConsistent (2 / 3)) (msrktase2OrderTwo_isNormalizedBeta α _) 2,
      msrktase2OrderTwo_rk, rkTwoStageOrderTwo_two_thirds_bushyTree]
  · exact (M.toSinglyWTableau.errorNormD3_eq_zero_iff).mp
      ((msrktase2OrderTwo_errorNormD3_eq_zero_iff hα).mpr rfl)

/-- Trade-off of nullifying `D_3`: for `0 < α` and `β₁₂ = 3 * α - 1 + 1 / (2 * α)`, even
`|R̂(∞)| ≤ 1` forces `76 / 10 < α` and `100 < C_3`. -/
theorem msrktase2OrderTwo_d3Zero_alpha_gt_and_errorNormC3_gt_hundred {α : ℝ} (hα : 0 < α)
    (hstab :
      |(msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.stabilityLimitInf| ≤ 1) :
    76 / 10 < α ∧
      100 < (msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.errorNormC3 := by
  have hne : α ≠ 0 := hα.ne'
  have hrinf : (msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.stabilityLimitInf =
      (-12 * α ^ 4 - 96 * α ^ 3 + 36 * α ^ 2 - 8 * α - 1) / (24 * α ^ 4) := by
    rw [msrktase2OrderTwo_stabilityLimitInf hne]; field_simp [hne]; ring
  have hpoly_nn : 0 ≤ 12 * α ^ 4 - 96 * α ^ 3 + 36 * α ^ 2 - 8 * α - 1 := by
    have := (le_div_iff₀ (show 0 < 24 * α ^ 4 by positivity)).mp (abs_le.mp (hrinf ▸ hstab)).1
    linarith
  have hgt : 76 / 10 < α := by
    by_contra hle; push Not at hle
    rcases le_or_gt α (2 / 5) with hsmall | hmid
    · have h1 : 12 * α ^ 3 * (α - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have h2 : 0 < 6 * α * (3 * (2 * α - 1 / 2) ^ 2 + 1 / 4) := by positivity
      have hsp : 12 * α ^ 4 - 96 * α ^ 3 + 36 * α ^ 2 - 8 * α - 1 =
          12 * α ^ 3 * (α - 2) - 6 * α * (3 * (2 * α - 1 / 2) ^ 2 + 1 / 4) - 2 * α - 1 := by ring
      linarith
    · have hsq : (α - 4) ^ 2 ≤ (18 / 5) ^ 2 := by nlinarith
      have h1 : 12 * α ^ 2 * ((α - 4) ^ 2 - 13) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      have hsp : 12 * α ^ 4 - 96 * α ^ 3 + 36 * α ^ 2 - 8 * α - 1 =
          12 * α ^ 2 * ((α - 4) ^ 2 - 13) - 8 * α - 1 := by ring
      linarith
  refine ⟨hgt, ?_⟩
  have hc3_sq :
      ((msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.errorNormC3) ^ 2 =
        7 * α ^ 4 / 2 + 5 * α ^ 2 / 6 + 7 / 72 := by
    rw [msrktase2OrderTwo_errorNormC3_sq]; field_simp [hne]; ring
  have ha4 : (76 / 10 : ℝ) ^ 4 < α ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
  have hsq_gt : 100 ^ 2 <
      ((msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.errorNormC3) ^ 2 := by
    rw [hc3_sq]; nlinarith [sq_nonneg α]
  nlinarith [(msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.errorNormC3_nonneg]

/-- Any $A$-stable member of the `D_3 = 0` subfamily (`0 < α`,
`β₁₂ = 3 * α - 1 + 1 / (2 * α)`) necessarily has `76 / 10 < α` and `100 < C_3`. -/
theorem msrktase2OrderTwo_d3Zero_of_isAStable {α : ℝ} (hα : 0 < α)
    (hA : (msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.IsAStable) :
    76 / 10 < α ∧
      100 < (msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau.errorNormC3 := by
  let W := (msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau
  have hW := (msrktase2OrderTwo α (3 * α - 1 + 1 / (2 * α))).toSinglyWTableau_isExplicitSinglyW
  have hdet : IsUnit (W.aHat + W.gammaMat).det := by
    rw [W.det_aHat_add_gammaMat hW]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by simpa [W] using hα.ne'))
  have hneg_cob : Filter.Tendsto (fun x : ℝ ↦ (-x : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact Filter.tendsto_atTop_mono
      (fun x : ℝ ↦ by simpa [norm_neg, Complex.norm_real] using le_abs_self x) Filter.tendsto_id
  have htend := ((W.tendsto_stabilityFunction_cobounded hdet).comp hneg_cob).norm
  have hev : ∀ᶠ x : ℝ in Filter.atTop, ‖W.stabilityFunction (-x : ℂ)‖ ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact (W.isAStable_iff.mp hA (-x : ℂ) (by simp [hx])).2
  have hlim : ‖(W.stabilityLimitInf : ℂ)‖ ≤ 1 := le_of_tendsto htend hev
  rw [Complex.norm_real, Real.norm_eq_abs] at hlim
  exact msrktase2OrderTwo_d3Zero_alpha_gt_and_errorNormC3_gt_hundred hα hlim

end OrderTwoErrorNorms

/-! ### 5. Full $A$/$L$/$L(\pi / 2)$-Stability on $[0.3117, 3.257]$ and Table 3 Methods -/

section StabilityAndTable3

private noncomputable def msrktase2ImagDefect (α β₁₂ y : ℝ) : ℝ :=
  y ^ 4 * (4 * α ^ 3 + α ^ 2 * β₁₂ ^ 2 / 3 - 2 * α ^ 2 * β₁₂ / 3 - α ^ 2 +
      2 * α * β₁₂ / 3 + 2 * α / 3 - 1 / 4) +
    y ^ 6 * (8 * α ^ 5 - 2 * α ^ 4 * β₁₂ ^ 2 - 28 * α ^ 4 * β₁₂ / 3 - 22 * α ^ 4 / 3 +
      4 * α ^ 3 * β₁₂ ^ 2 / 3 + 14 * α ^ 3 * β₁₂ / 3 + 16 * α ^ 3 / 3 -
      5 * α ^ 2 * β₁₂ ^ 2 / 18 + α ^ 2 * β₁₂ / 9 - 29 * α ^ 2 / 18) +
    y ^ 8 * (4 * α ^ 7 + α ^ 6 * β₁₂ ^ 2 / 3 + 2 * α ^ 6 * β₁₂ - 19 * α ^ 6 / 3 -
      2 * α ^ 5 * β₁₂ ^ 2 / 3 - 4 * α ^ 5 * β₁₂ + 14 * α ^ 5 / 3 -
      α ^ 4 * β₁₂ ^ 4 / 36 - α ^ 4 * β₁₂ ^ 3 / 3 - 11 * α ^ 4 * β₁₂ ^ 2 / 18 +
      7 * α ^ 4 * β₁₂ / 3 - 49 * α ^ 4 / 36)

private lemma msrktase2OrderTwo_norm_stabilityFunction_imag_lt_one_of_pos {α β₁₂ y : ℝ}
    (hdiff : 0 < msrktase2ImagDefect α β₁₂ y) :
    ‖(msrktase2OrderTwo α β₁₂).toSinglyWTableau.stabilityFunction (Complex.I * y)‖ < 1 := by
  let W := (msrktase2OrderTwo α β₁₂).toSinglyWTableau
  have hW : W.IsExplicitSinglyW := (msrktase2OrderTwo α β₁₂).toSinglyWTableau_isExplicitSinglyW
  let z : ℂ := Complex.I * y
  have hz_ne : 1 - z * (W.alpha : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp [z] at hre
  obtain ⟨hm0, hm1, hm2, hm3⟩ := msrktase2OrderTwo_nilpotent_moments α β₁₂
  change ‖W.stabilityFunction z‖ < 1
  rw [W.stabilityFunction_eq_nilpotent_sum hW hz_ne,
    show Finset.range (2 * 2) = Finset.range 4 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  dsimp only [W] at hm0 hm1 hm2 hm3 ⊢
  rw [hm0, hm1, hm2, hm3, ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha,
    msrktase2OrderTwo_alpha]
  set P : ℂ := ((1 - z * α) ^ (2 * 2) +
    (((z ^ (0 + 1) * (1 - z * α) ^ (2 * 2 - 1 - 0) * ((1 : ℝ) : ℂ) +
      z ^ (1 + 1) * (1 - z * α) ^ (2 * 2 - 1 - 1) * ((1 / 2 - α : ℝ) : ℂ)) +
      z ^ (2 + 1) * (1 - z * α) ^ (2 * 2 - 1 - 2) * ((α * (β₁₂ - 2) / 3 : ℝ) : ℂ)) +
      z ^ (3 + 1) * (1 - z * α) ^ (2 * 2 - 1 - 3) * ((-α ^ 2 * β₁₂ * (β₁₂ + 4) / 6 : ℝ) : ℂ)))
  set Q : ℂ := (1 - z * α) ^ (2 * 2)
  have hQ_norm_sq : ‖Q‖ ^ 2 = (1 + α ^ 2 * y ^ 2) ^ 4 := by
    have h1 : ‖(1 : ℂ) - z * α‖ ^ 2 = 1 + α ^ 2 * y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    dsimp only [Q]; rw [norm_pow, ← pow_mul, show (2 * 2) * 2 = 2 * 4 by decide, pow_mul, h1]
  have hQ_pos : 0 < ‖Q‖ := by
    dsimp only [Q]; rw [norm_pow]
    exact pow_pos (norm_pos_iff.mpr (by simpa [W] using hz_ne)) _
  rw [norm_div, div_lt_one hQ_pos]
  have hid : ‖Q‖ ^ 2 - ‖P‖ ^ 2 = msrktase2ImagDefect α β₁₂ y := by
    rw [hQ_norm_sq, Complex.sq_norm P, Complex.normSq_apply]
    dsimp only [P, z, msrktase2ImagDefect]; push_cast
    simp only [pow_zero, pow_succ, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  nlinarith [norm_nonneg P, hQ_pos]

private def msrktase2DiscA (α : ℝ) : ℝ :=
  -2 * (5508 * α ^ 8 - 38880 * α ^ 7 + 110700 * α ^ 6 - 187056 * α ^ 5 +
    207117 * α ^ 4 - 159804 * α ^ 3 + 85464 * α ^ 2 - 29376 * α + 5248)

private def msrktase2DiscB (α : ℝ) : ℝ :=
  4 * (1080 * α ^ 6 - 5886 * α ^ 5 + 11340 * α ^ 4 - 12249 * α ^ 3 +
    8124 * α ^ 2 - 3216 * α + 640)

private lemma sqrt_disc_ge_of_sq_le {α L : ℝ} (hL : 0 ≤ L)
    (hle : L ^ 2 ≤ 16 - 12 * α + 6 * α ^ 2) : L ≤ √(16 - 12 * α + 6 * α ^ 2) := by
  rw [← Real.sqrt_sq hL]; exact Real.sqrt_le_sqrt hle

private lemma msrktase2DiscB_pos_left {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    0 < msrktase2DiscB α := by
  have hw : 0 ≤ 1 / 2 - α := sub_nonneg.mpr h1
  have hid : msrktase2DiscB α = 163840 * (1 / 2 - α) ^ 6 + 571392 * α * (1 / 2 - α) ^ 5 +
      919296 * α ^ 2 * (1 / 2 - α) ^ 4 + 848096 * α ^ 3 * (1 / 2 - α) ^ 3 +
      466272 * α ^ 4 * (1 / 2 - α) ^ 2 + 144432 * α ^ 5 * (1 / 2 - α) + 18832 * α ^ 6 := by
    dsimp only [msrktase2DiscB]; ring
  rw [hid]; rcases eq_or_lt_of_le h0 with rfl | hpos <;> [norm_num; positivity]

private lemma msrktase2DiscB_pos_right {α : ℝ} (h0 : 3 ≤ α) (h1 : α ≤ 4) :
    0 < msrktase2DiscB α := by
  have ht : 0 ≤ α - 3 := sub_nonneg.mpr h0
  have hw : 0 ≤ 4 - α := sub_nonneg.mpr h1
  have hid : msrktase2DiscB α = 35788 * (4 - α) ^ 6 + 736068 * (α - 3) * (4 - α) ^ 5 +
      4076412 * (α - 3) ^ 2 * (4 - α) ^ 4 + 10369892 * (α - 3) ^ 3 * (4 - α) ^ 3 +
      13750464 * (α - 3) ^ 4 * (4 - α) ^ 2 + 9285504 * (α - 3) ^ 5 * (4 - α) +
      2533120 * (α - 3) ^ 6 := by dsimp only [msrktase2DiscB]; ring
  rw [hid]; rcases eq_or_lt_of_le ht with heq | hpos
  · rw [show α = 3 by linarith]; norm_num
  · positivity

private lemma msrktase2_disc_pos_3117_to_32 {α : ℝ} (h0 : 3117 / 10000 ≤ α) (h1 : α ≤ 8 / 25) :
    0 < msrktase2DiscA α + msrktase2DiscB α * √(16 - 12 * α + 6 * α ^ 2) := by
  let L0 : ℝ := 95083 / 24113 - 111267 * α / 96452
  have hS_ge : L0 ≤ √(16 - 12 * α + 6 * α ^ 2) := sqrt_disc_ge_of_sq_le
    (by dsimp only [L0]; linarith) <| by
      have hd : (16 - 12 * α + 6 * α ^ 2) - L0 ^ 2 =
          15 * (53813 * α - 16724) ^ 2 / 9302988304 := by dsimp only [L0]; ring
      nlinarith [sq_nonneg (53813 * α - 16724)]
  have hB_pos : 0 < msrktase2DiscB α := msrktase2DiscB_pos_left (by linarith) (by linarith)
  have ht : 0 ≤ α - 3117 / 10000 := sub_nonneg.mpr h0
  have hw : 0 ≤ 8 / 25 - α := sub_nonneg.mpr h1
  have hid : 54309522593568695633 * (msrktase2DiscA α + msrktase2DiscB α * L0) =
      821849305262114713348908729236472 * (8 / 25 - α) ^ 8 +
        434124601552948361146566067442889600 * (α - 3117 / 10000) * (8 / 25 - α) ^ 7 +
        2915745459934985480369955722314560000 * (α - 3117 / 10000) ^ 2 * (8 / 25 - α) ^ 6 +
        8428384914110537884324642820352000000 * (α - 3117 / 10000) ^ 3 * (8 / 25 - α) ^ 5 +
        13542454951230636412026973824000000000 * (α - 3117 / 10000) ^ 4 * (8 / 25 - α) ^ 4 +
        13052544966090396281575096320000000000 * (α - 3117 / 10000) ^ 5 * (8 / 25 - α) ^ 3 +
        7544177246890665849716736000000000000 * (α - 3117 / 10000) ^ 6 * (8 / 25 - α) ^ 2 +
        2420790173357828053401600000000000000 * (α - 3117 / 10000) ^ 7 * (8 / 25 - α) +
        332645147749562449920000000000000000 * (α - 3117 / 10000) ^ 8 := by
    dsimp only [msrktase2DiscA, msrktase2DiscB, L0]; ring
  have hmul : 0 < 54309522593568695633 * (msrktase2DiscA α + msrktase2DiscB α * L0) := by
    rw [hid]; rcases eq_or_lt_of_le ht with heq | hpos
    · rw [show α = 3117 / 10000 by linarith]; norm_num
    · positivity
  nlinarith

private lemma msrktase2_disc_pos_32_to_36 {α : ℝ} (h0 : 8 / 25 ≤ α) (h1 : α ≤ 9 / 25) :
    0 < msrktase2DiscA α + msrktase2DiscB α * √(16 - 12 * α + 6 * α ^ 2) := by
  let L1 : ℝ := 67 / 17 - 39 * α / 34
  have hS_ge : L1 ≤ √(16 - 12 * α + 6 * α ^ 2) := sqrt_disc_ge_of_sq_le
    (by dsimp only [L1]; linarith) <| by
      have hd : (16 - 12 * α + 6 * α ^ 2) - L1 ^ 2 = 15 * (19 * α - 6) ^ 2 / 1156 := by
        dsimp only [L1]; ring
      nlinarith [sq_nonneg (19 * α - 6)]
  have hB_pos : 0 < msrktase2DiscB α := msrktase2DiscB_pos_left (by linarith) (by linarith)
  have ht : 0 ≤ α - 8 / 25 := sub_nonneg.mpr h0
  have hw : 0 ≤ 9 / 25 - α := sub_nonneg.mpr h1
  have hid : 17 * (msrktase2DiscA α + msrktase2DiscB α * L1) =
      422418709248 * (9 / 25 - α) ^ 8 + 4999693655232 * (α - 8 / 25) * (9 / 25 - α) ^ 7 +
        20927346530976 * (α - 8 / 25) ^ 2 * (9 / 25 - α) ^ 6 +
        44720745908196 * (α - 8 / 25) ^ 3 * (9 / 25 - α) ^ 5 +
        55050939986760 * (α - 8 / 25) ^ 4 * (9 / 25 - α) ^ 4 +
        40216065544584 * (α - 8 / 25) ^ 5 * (9 / 25 - α) ^ 3 +
        16805173359516 * (α - 8 / 25) ^ 6 * (9 / 25 - α) ^ 2 +
        3507772721148 * (α - 8 / 25) ^ 7 * (9 / 25 - α) +
        238399055388 * (α - 8 / 25) ^ 8 := by dsimp only [msrktase2DiscA, msrktase2DiscB, L1]; ring
  have hmul : 0 < 17 * (msrktase2DiscA α + msrktase2DiscB α * L1) := by
    rw [hid]; rcases eq_or_lt_of_le ht with heq | hpos
    · rw [show α = 8 / 25 by linarith]; norm_num
    · positivity
  nlinarith

private lemma msrktase2_c4_c6_pos_36_to_2 {α : ℝ} (h0 : 9 / 25 ≤ α) (h1 : α ≤ 2) :
    let S := √(16 - 12 * α + 6 * α ^ 2)
    0 < 2 * α ^ 4 + 28 * α ^ 2 / 3 - 4 * α / 3 - 1 / 4 + (-8 * α ^ 2 / 3 + 2 * α / 3) * S ∧
      0 < -12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
        (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * S := by
  intro S
  have hS_le4 : S ≤ 4 := by
    dsimp only [S]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hc4B_neg : -8 * α ^ 2 / 3 + 2 * α / 3 < 0 := by nlinarith
  have hc4_pos :
      0 < 2 * α ^ 4 + 28 * α ^ 2 / 3 - 4 * α / 3 - 1 / 4 + (-8 * α ^ 2 / 3 + 2 * α / 3) * S := by
    have ht : 0 < α - 1 / 3 := by linarith
    have hw : 0 ≤ 2 - α := sub_nonneg.mpr h1
    have hid : 2 * α ^ 4 + 28 * α ^ 2 / 3 - 4 * α / 3 - 1 / 4 + 4 * (-8 * α ^ 2 / 3 + 2 * α / 3) =
        (23 / 2500) * (2 - α) ^ 4 + (123 / 625) * (α - 1 / 3) * (2 - α) ^ 3 +
          (669 / 1250) * (α - 1 / 3) ^ 2 * (2 - α) ^ 2 +
          (1323 / 625) * (α - 1 / 3) ^ 3 * (2 - α) + (9423 / 2500) * (α - 1 / 3) ^ 4 := by ring
    have h4 : 0 < 2 * α ^ 4 + 28 * α ^ 2 / 3 - 4 * α / 3 - 1 / 4 +
        4 * (-8 * α ^ 2 / 3 + 2 * α / 3) := by rw [hid]; positivity
    nlinarith
  have hc6B_pos : 0 < 8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9 := by nlinarith [sq_nonneg (α - 5 / 8)]
  refine ⟨hc4_pos, ?_⟩
  rcases le_or_gt α (1 / 2) with hhalf | hgt_half
  · let L2 : ℝ := 236 / 61 - 117 * α / 122
    have hS_ge : L2 ≤ S := sqrt_disc_ge_of_sq_le (by dsimp only [L2]; linarith) <| by
      have hd : (16 - 12 * α + 6 * α ^ 2) - L2 ^ 2 = 15 * (71 * α - 32) ^ 2 / 14884 := by
        dsimp only [L2]; ring
      nlinarith [sq_nonneg (71 * α - 32)]
    have ht : 0 ≤ α - 9 / 25 := sub_nonneg.mpr h0
    have hw : 0 ≤ 1 / 2 - α := sub_nonneg.mpr hhalf
    have hid : 439383 * (-12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
          (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * L2) =
        20835904 * (1 / 2 - α) ^ 4 + 340656000 * (α - 9 / 25) * (1 / 2 - α) ^ 3 +
          843610000 * (α - 9 / 25) ^ 2 * (1 / 2 - α) ^ 2 +
          811875000 * (α - 9 / 25) ^ 3 * (1 / 2 - α) + 282812500 * (α - 9 / 25) ^ 4 := by
      dsimp only [L2]; ring
    have hmul : 0 < 439383 * (-12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
        (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * L2) := by
      rw [hid]; rcases eq_or_lt_of_le ht with heq | hpos
      · rw [show α = 9 / 25 by linarith]; norm_num
      · positivity
    nlinarith
  · rcases le_or_gt α 1 with hone | hgt_one
    · let L3 : ℝ := 7 / 2 - 3 * α / 8
      have hS_ge : L3 ≤ S := sqrt_disc_ge_of_sq_le (by dsimp only [L3]; linarith) <| by
        have hd : (16 - 12 * α + 6 * α ^ 2) - L3 ^ 2 = 15 * (5 * α - 4) ^ 2 / 64 := by
          dsimp only [L3]; ring
        nlinarith [sq_nonneg (5 * α - 4)]
      have ht : 0 < α - 1 / 2 := sub_pos.mpr hgt_half
      have hw : 0 ≤ 1 - α := sub_nonneg.mpr hone
      have hid : -12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
            (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * L3 =
          3 * (1 - α) ^ 4 + 32 * (α - 1 / 2) * (1 - α) ^ 3 +
            (283 / 3) * (α - 1 / 2) ^ 2 * (1 - α) ^ 2 +
            (404 / 3) * (α - 1 / 2) ^ 3 * (1 - α) + (172 / 3) * (α - 1 / 2) ^ 4 := by
        dsimp only [L3]; ring
      have hlow : 0 < -12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
          (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * L3 := by rw [hid]; positivity
      nlinarith
    · let L4 : ℝ := 3 * α / 2 + 1
      have hS_ge : L4 ≤ S := sqrt_disc_ge_of_sq_le (by dsimp only [L4]; linarith) <| by
        have hd : (16 - 12 * α + 6 * α ^ 2) - L4 ^ 2 = 15 * (α - 2) ^ 2 / 4 := by
          dsimp only [L4]; ring
        nlinarith [sq_nonneg (α - 2)]
      have ht : 0 < α - 1 := sub_pos.mpr hgt_one
      have hw : 0 ≤ 2 - α := sub_nonneg.mpr h1
      have hid : -12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
            (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * L4 =
          (26 / 9) * (2 - α) ^ 4 + (218 / 9) * (α - 1) * (2 - α) ^ 3 +
            66 * (α - 1) ^ 2 * (2 - α) ^ 2 + (602 / 9) * (α - 1) ^ 3 * (2 - α) +
            (92 / 9) * (α - 1) ^ 4 := by dsimp only [L4]; ring
      have hlow : 0 < -12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
          (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * L4 := by rw [hid]; positivity
      nlinarith

private lemma msrktase2_disc_pos_2_to_3 {α : ℝ} (h0 : 2 ≤ α) (h1 : α ≤ 3) :
    0 < msrktase2DiscA α + msrktase2DiscB α * √(16 - 12 * α + 6 * α ^ 2) := by
  have ht : 0 ≤ α - 2 := sub_nonneg.mpr h0
  have hw : 0 ≤ 3 - α := sub_nonneg.mpr h1
  have hS_pos : 0 < √(16 - 12 * α + 6 * α ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [ten_le_msrktase2Discriminant α])
  rcases le_or_gt 0 (msrktase2DiscB α) with hB_nn | hB_neg
  · have hidA : msrktase2DiscA α = 287584 * (3 - α) ^ 8 + 3231776 * (α - 2) * (3 - α) ^ 7 +
        15682192 * (α - 2) ^ 2 * (3 - α) ^ 6 + 42681704 * (α - 2) ^ 3 * (3 - α) ^ 5 +
        70634686 * (α - 2) ^ 4 * (3 - α) ^ 4 + 71672072 * (α - 2) ^ 5 * (3 - α) ^ 3 +
        42240652 * (α - 2) ^ 6 * (3 - α) ^ 2 + 12268208 * (α - 2) ^ 7 * (3 - α) +
        997630 * (α - 2) ^ 8 := by dsimp only [msrktase2DiscA]; ring
    have hA_pos : 0 < msrktase2DiscA α := by
      rw [hidA]; rcases eq_or_lt_of_le ht with heq | hpos
      · rw [show α = 2 by linarith]; norm_num
      · positivity
    nlinarith
  · let Lup : ℝ := 11 * α / 6 + 1 / 3
    have hS_le : √(16 - 12 * α + 6 * α ^ 2) ≤ Lup := by
      rw [← Real.sqrt_sq (by dsimp only [Lup]; linarith : 0 ≤ Lup)]
      refine Real.sqrt_le_sqrt ?_
      have hd : Lup ^ 2 - (16 - 12 * α + 6 * α ^ 2) = (α - 2) * (286 - 95 * α) / 36 := by
        dsimp only [Lup]; ring
      nlinarith [show 0 ≤ 286 - 95 * α by linarith]
    have hid : msrktase2DiscA α + msrktase2DiscB α * Lup =
        142304 * (3 - α) ^ 8 + (5128144 / 3) * (α - 2) * (3 - α) ^ 7 +
          (26641432 / 3) * (α - 2) ^ 2 * (3 - α) ^ 6 + 25923460 * (α - 2) ^ 3 * (3 - α) ^ 5 +
          (138442640 / 3) * (α - 2) ^ 4 * (3 - α) ^ 4 +
          (151979096 / 3) * (α - 2) ^ 5 * (3 - α) ^ 3 + 32736356 * (α - 2) ^ 6 * (3 - α) ^ 2 +
          (32494660 / 3) * (α - 2) ^ 7 * (3 - α) + (3619180 / 3) * (α - 2) ^ 8 := by
      dsimp only [msrktase2DiscA, msrktase2DiscB, Lup]; ring
    have hlow : 0 < msrktase2DiscA α + msrktase2DiscB α * Lup := by
      rw [hid]; rcases eq_or_lt_of_le ht with heq | hpos
      · rw [show α = 2 by linarith]; norm_num
      · positivity
    nlinarith

private lemma msrktase2_disc_pos_3_to_3257 {α : ℝ} (h0 : 3 ≤ α) (h1 : α ≤ 3257 / 1000) :
    0 < msrktase2DiscA α + msrktase2DiscB α * √(16 - 12 * α + 6 * α ^ 2) := by
  let L5 : ℝ := (2241 * α - 586) / 1054
  have hS_ge : L5 ≤ √(16 - 12 * α + 6 * α ^ 2) := sqrt_disc_ge_of_sq_le
    (by dsimp only [L5]; linarith) <| by
      have hd : (16 - 12 * α + 6 * α ^ 2) - L5 ^ 2 = 15 * (331 * α - 1078) ^ 2 / 1110916 := by
        dsimp only [L5]; ring
      nlinarith [sq_nonneg (331 * α - 1078)]
  have hB_pos : 0 < msrktase2DiscB α := msrktase2DiscB_pos_right h0 (by linarith)
  have ht : 0 ≤ α - 3 := sub_nonneg.mpr h0
  have hw : 0 ≤ 3257 / 1000 - α := sub_nonneg.mpr h1
  have hid : 10029414995789780122127 * (msrktase2DiscA α + msrktase2DiscB α * L5) =
      635566488000000000000000000000000 * (3257 / 1000 - α) ^ 8 +
        4925319043956000000000000000000000 * (α - 3) * (3257 / 1000 - α) ^ 7 +
        16362432458680056000000000000000000 * (α - 3) ^ 2 * (3257 / 1000 - α) ^ 6 +
        30210447880806291732000000000000000 * (α - 3) ^ 3 * (3257 / 1000 - α) ^ 5 +
        33487992471055002286764000000000000 * (α - 3) ^ 4 * (3257 / 1000 - α) ^ 4 +
        22298938124002644479496312000000000 * (α - 3) ^ 5 * (3257 / 1000 - α) ^ 3 +
        8272503863688079211906400396000000 * (α - 3) ^ 6 * (3257 / 1000 - α) ^ 2 +
        1329810259399856945831923085616000 * (α - 3) ^ 7 * (3257 / 1000 - α) +
        6019916257620065037616864264968 * (α - 3) ^ 8 := by
    dsimp only [msrktase2DiscA, msrktase2DiscB, L5]; ring
  have hmul : 0 < 10029414995789780122127 * (msrktase2DiscA α + msrktase2DiscB α * L5) := by
    rw [hid]; rcases eq_or_lt_of_le ht with heq | hpos
    · rw [show α = 3 by linarith]; norm_num
    · positivity
  nlinarith

/-- Strict imaginary-axis contraction `‖R̂(i y)‖ < 1` (`y ≠ 0`) for every
`α ∈ [3117 / 10000, 3257 / 1000]` in `msrktase2LFamily α`. -/
theorem msrktase2LFamily_norm_stabilityFunction_imag_lt_one {α : ℝ}
    (hα : α ∈ Set.Icc (3117 / 10000) (3257 / 1000)) {y : ℝ} (hy : y ≠ 0) :
    ‖(msrktase2LFamily α).toSinglyWTableau.stabilityFunction (Complex.I * y)‖ < 1 := by
  rcases hα with ⟨hlow, hhigh⟩
  have hα_pos : 0 < α := by linarith
  let S : ℝ := √(16 - 12 * α + 6 * α ^ 2)
  have hS_sq : S ^ 2 = 16 - 12 * α + 6 * α ^ 2 :=
    Real.sq_sqrt (by linarith [ten_le_msrktase2Discriminant α])
  let c4 : ℝ := 2 * α ^ 4 + 28 * α ^ 2 / 3 - 4 * α / 3 - 1 / 4 +
    (-8 * α ^ 2 / 3 + 2 * α / 3) * S
  let c6 : ℝ := α ^ 2 * (-12 * α ^ 4 + 40 * α ^ 3 - 47 * α ^ 2 + 28 * α - 80 / 9 +
    (8 * α ^ 2 / 3 - 10 * α / 3 + 16 / 9) * S)
  rw [msrktase2LFamily_def]
  refine msrktase2OrderTwo_norm_stabilityFunction_imag_lt_one_of_pos ?_
  have hred : msrktase2ImagDefect α (msrktase2Beta12Plus α) y =
      y ^ 4 * (c4 + c6 * y ^ 2 + α ^ 8 * y ^ 4) := by
    dsimp only [msrktase2ImagDefect, msrktase2Beta12Plus, c4, c6, S] at hS_sq ⊢
    linear_combination
      (-√(16 - 12 * α + 6 * α ^ 2) ^ 2 * α ^ 4 * y ^ 8 / 36 + α ^ 6 * y ^ 8 / 6 -
        α ^ 5 * y ^ 8 / 3 + 4 * α ^ 4 * y ^ 8 / 9 - 2 * α ^ 4 * y ^ 6 +
        4 * α ^ 3 * y ^ 6 / 3 - 5 * α ^ 2 * y ^ 6 / 18 + α ^ 2 * y ^ 4 / 3) * hS_sq
  rw [hred]
  refine mul_pos (even_iff_two_dvd.mpr ⟨2, rfl⟩ |>.pow_pos hy) ?_
  have hdisc_id :
      4 * α ^ 8 * c4 - c6 ^ 2 = α ^ 4 * (msrktase2DiscA α + msrktase2DiscB α * S) / 81 := by
    dsimp only [c4, c6, msrktase2DiscA, msrktase2DiscB]
    linear_combination
      (-64 * α ^ 8 / 9 + 160 * α ^ 7 / 9 - 556 * α ^ 6 / 27 + 320 * α ^ 5 / 27 -
        256 * α ^ 4 / 81) * hS_sq
  have hquad_of_disc (hd : 0 < msrktase2DiscA α + msrktase2DiscB α * S) :
      0 < c4 + c6 * y ^ 2 + α ^ 8 * y ^ 4 := by
    have h4a8 : 0 < 4 * α ^ 8 := by positivity
    have hsq_compl : 4 * α ^ 8 * (c4 + c6 * y ^ 2 + α ^ 8 * y ^ 4) =
        (2 * α ^ 8 * y ^ 2 + c6) ^ 2 + (4 * α ^ 8 * c4 - c6 ^ 2) := by ring
    have hd_pos : 0 < 4 * α ^ 8 * c4 - c6 ^ 2 := by
      rw [hdisc_id]; exact div_pos (mul_pos (by positivity) hd) (by norm_num)
    exact pos_of_mul_pos_right
      (by rw [hsq_compl]; nlinarith [sq_nonneg (2 * α ^ 8 * y ^ 2 + c6)]) h4a8.le
  rcases le_or_gt α (8 / 25) with h32 | hgt32
  · exact hquad_of_disc (msrktase2_disc_pos_3117_to_32 hlow h32)
  · rcases le_or_gt α (9 / 25) with h36 | hgt36
    · exact hquad_of_disc (msrktase2_disc_pos_32_to_36 hgt32.le h36)
    · rcases le_or_gt α 2 with h2 | hgt2
      · obtain ⟨hc4_pos, hc6_pos⟩ := msrktase2_c4_c6_pos_36_to_2 hgt36.le h2
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg hc4_pos
            (mul_nonneg (mul_nonneg (sq_nonneg α) hc6_pos.le) (sq_nonneg y)))
          (by positivity)
      · rcases le_or_gt α 3 with h3 | hgt3
        · exact hquad_of_disc (msrktase2_disc_pos_2_to_3 hgt2.le h3)
        · exact hquad_of_disc (msrktase2_disc_pos_3_to_3257 hgt3.le hhigh)

/-- Every scheme in `msrktase2LFamily α` with `α ∈ [0.3117, 3.257]` is $A$-stable. -/
theorem msrktase2LFamily_isAStable {α : ℝ} (hα : α ∈ Set.Icc (3117 / 10000) (3257 / 1000)) :
    (msrktase2LFamily α).toSinglyWTableau.IsAStable := by
  rw [(msrktase2LFamily α).toSinglyWTableau.isAStable_iff_norm_imag_le_one
    (msrktase2LFamily α).toSinglyWTableau_isExplicitSinglyW (by simp; linarith [hα.1])]
  intro y; rcases eq_or_ne y 0 with rfl | hy <;>
    [simp; exact (msrktase2LFamily_norm_stabilityFunction_imag_lt_one hα hy).le]

/-- Every scheme in `msrktase2LFamily α` with `α ∈ [0.3117, 3.257]` is $L$-stable. -/
theorem msrktase2LFamily_isLStable {α : ℝ} (hα : α ∈ Set.Icc (3117 / 10000) (3257 / 1000)) :
    (msrktase2LFamily α).toSinglyWTableau.IsLStable := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hdet : IsUnit ((msrktase2LFamily α).toSinglyWTableau.aHat +
      (msrktase2LFamily α).toSinglyWTableau.gammaMat).det := by
    rw [(msrktase2LFamily α).toSinglyWTableau.det_aHat_add_gammaMat
      (msrktase2LFamily α).toSinglyWTableau_isExplicitSinglyW]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by simpa using hα_pos.ne'))
  rw [(msrktase2LFamily α).toSinglyWTableau.isLStable_iff_stabilityLimitInf_eq_zero hdet]
  exact ⟨msrktase2LFamily_isAStable hα, msrktase2LFamily_stabilityLimitInf hα_pos.ne'⟩

/-- Every scheme in `msrktase2LFamily α` with `α ∈ [0.3117, 3.257]` is strictly
$A(\pi / 2)$-stable (`A(90°)`-stable). -/
theorem msrktase2LFamily_isAThetaStable_pi_div_two {α : ℝ}
    (hα : α ∈ Set.Icc (3117 / 10000) (3257 / 1000)) :
    (msrktase2LFamily α).toSinglyWTableau.IsAThetaStable (Real.pi / 2) :=
  (msrktase2LFamily α).toSinglyWTableau.isAThetaStable_pi_div_two_of_norm_imag_lt_one
    (msrktase2LFamily α).toSinglyWTableau_isExplicitSinglyW (by simp; linarith [hα.1])
    (fun _ hy ↦ msrktase2LFamily_norm_stabilityFunction_imag_lt_one hα hy)

/-- Every scheme in `msrktase2LFamily α` with `α ∈ [0.3117, 3.257]` is $L(\pi / 2)$-stable
(`L(90°)`-stable). -/
theorem msrktase2LFamily_isLThetaStable_pi_div_two {α : ℝ}
    (hα : α ∈ Set.Icc (3117 / 10000) (3257 / 1000)) :
    (msrktase2LFamily α).toSinglyWTableau.IsLThetaStable (Real.pi / 2) := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hdet : IsUnit ((msrktase2LFamily α).toSinglyWTableau.aHat +
      (msrktase2LFamily α).toSinglyWTableau.gammaMat).det := by
    rw [(msrktase2LFamily α).toSinglyWTableau.det_aHat_add_gammaMat
      (msrktase2LFamily α).toSinglyWTableau_isExplicitSinglyW]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by simpa using hα_pos.ne'))
  rw [(msrktase2LFamily α).toSinglyWTableau.isLThetaStable_iff_stabilityLimitInf_eq_zero hdet]
  exact ⟨msrktase2LFamily_isAThetaStable_pi_div_two hα,
    msrktase2LFamily_stabilityLimitInf hα_pos.ne'⟩

/-- Proposed second-order $L$-stable scheme `MSRKTASE2` at `α = 32 / 100`. -/
noncomputable def msrktase2 : ModifiedSinglyRKTaseTableau 2 2 := msrktase2LFamily (32 / 100)

lemma msrktase2_def : msrktase2 = msrktase2LFamily (32 / 100) := rfl
@[simp] lemma msrktase2_alpha : msrktase2.alpha = 32 / 100 := rfl

/-- Baseline second-order Singly-RKTASE scheme `SRKTASE2` (`α = 2`, `β_i = (2, -1)`). -/
noncomputable def srktase2 : ModifiedSinglyRKTaseTableau 2 2 := msrktase2OrderTwo 2 (-1)

lemma srktase2_def : srktase2 = msrktase2OrderTwo 2 (-1) := rfl
@[simp] lemma srktase2_alpha : srktase2.alpha = 2 := rfl

/-- `srktase2` coincides with `srktaseTwoCounterexample` from `OrderConditions.lean`. -/
theorem srktase2_eq_srktaseTwoCounterexample : srktase2 = srktaseTwoCounterexample := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [srktase2_def, msrktase2OrderTwo_def]
  · fin_cases i <;> simp [srktase2_def, msrktase2OrderTwo_def] <;> norm_num
  · fin_cases i <;> simp [srktase2_def, msrktase2OrderTwo_def]
  · fin_cases i <;> fin_cases j <;> simp [srktase2_def, msrktase2OrderTwo_def] <;> norm_num
  · rfl

/-- `msrktase2` is well-formed (`IsExplicit`, `IsNodeConsistent`, `0 < α`). -/
theorem msrktase2_isWellFormed : msrktase2.IsWellFormed :=
  msrktase2LFamily_isWellFormed (by norm_num)

/-- `msrktase2` has normalized stage weights `∑ l, β_{i,l} = 1`. -/
theorem msrktase2_isNormalizedBeta : msrktase2.IsNormalizedBeta :=
  msrktase2LFamily_isNormalizedBeta (32 / 100)

/-- `msrktase2` satisfies all order-2 $W$-method conditions (`IsWOrderTwo`). -/
theorem msrktase2_isWOrderTwo : msrktase2.toSinglyWTableau.IsWOrderTwo :=
  msrktase2LFamily_isWOrderTwo (32 / 100)

/-- `msrktase2` satisfies the exact-Jacobian Rosenbrock order-2 conditions
(`IsRosenbrockOrderTwo`). -/
theorem msrktase2_isRosenbrockOrderTwo : msrktase2.toSinglyWTableau.IsRosenbrockOrderTwo :=
  msrktase2LFamily_isRosenbrockOrderTwo (32 / 100)

/-- `msrktase2` is $A$-stable. -/
theorem msrktase2_isAStable : msrktase2.toSinglyWTableau.IsAStable :=
  msrktase2LFamily_isAStable (by norm_num)

/-- `msrktase2` is $L$-stable. -/
theorem msrktase2_isLStable : msrktase2.toSinglyWTableau.IsLStable :=
  msrktase2LFamily_isLStable (by norm_num)

/-- `msrktase2` is $L(\pi / 2)$-stable (`L(90°)`-stable). -/
theorem msrktase2_isLThetaStable_pi_div_two :
    msrktase2.toSinglyWTableau.IsLThetaStable (Real.pi / 2) :=
  msrktase2LFamily_isLThetaStable_pi_div_two (by norm_num)

private lemma msrktase2_sqrt_disc_bounds :
    4 * (22338307 / 1000000 : ℝ) / 25 < √(16 - 12 * (32 / 100 : ℝ) + 6 * (32 / 100 : ℝ) ^ 2) ∧
      √(16 - 12 * (32 / 100 : ℝ) + 6 * (32 / 100 : ℝ) ^ 2) <
        4 * (22338308 / 1000000 : ℝ) / 25 := by
  rw [show 16 - 12 * (32 / 100 : ℝ) + 6 * (32 / 100 : ℝ) ^ 2 = 7984 / 625 by norm_num]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 * (22338307 / 1000000 : ℝ) / 25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 * (22338308 / 1000000 : ℝ) / 25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Exact-Jacobian error approximation for `msrktase2`: `|D_3(msrktase2) - 0.10116| < 10^{-5}`. -/
theorem msrktase2_errorNormD3_approx :
    |msrktase2.toSinglyWTableau.errorNormD3 - 0.10116| < 1 / 100000 := by
  obtain ⟨hlo, hhi⟩ := msrktase2_sqrt_disc_bounds
  rw [msrktase2_def, msrktase2LFamily_def, msrktase2OrderTwo_errorNormD3, msrktase2Beta12Plus_def]
  have hpos : 0 < (32 / 100 : ℝ) ^ 2 -
      (32 / 100 : ℝ) * (-3 + √(16 - 12 * (32 / 100 : ℝ) + 6 * (32 / 100 : ℝ) ^ 2) + 1) / 3 +
        1 / 6 := by linarith
  rw [abs_of_pos hpos, abs_lt]; constructor <;> linarith

/-- Four-term $C_3$ approximation for `msrktase2`: `|C_3(msrktase2) - 0.329766| < 10^{-5}`. -/
theorem msrktase2_errorNormC3_approx :
    |msrktase2.toSinglyWTableau.errorNormC3 - 0.329766| < 1 / 100000 := by
  obtain ⟨hlo, hhi⟩ := msrktase2_sqrt_disc_bounds
  have hc3_sq := msrktase2OrderTwo_errorNormC3_sq (32 / 100) (msrktase2Beta12Plus (32 / 100))
  rw [← msrktase2LFamily_def, ← msrktase2_def, msrktase2Beta12Plus_def] at hc3_sq
  have hsq_lo : (0.329766 - 1 / 100000 : ℝ) ^ 2 <
      (msrktase2.toSinglyWTableau.errorNormC3) ^ 2 := by rw [hc3_sq]; nlinarith
  have hsq_hi : (msrktase2.toSinglyWTableau.errorNormC3) ^ 2 <
      (0.329766 + 1 / 100000 : ℝ) ^ 2 := by rw [hc3_sq]; nlinarith
  have hnn := msrktase2.toSinglyWTableau.errorNormC3_nonneg
  rw [abs_lt]; constructor <;> nlinarith

/-- The four-term norm `C_3(msrktase2)` differs from `0.212866`. -/
theorem msrktase2_errorNormC3_ne_table3 : msrktase2.toSinglyWTableau.errorNormC3 ≠ 0.212866 := by
  linarith [abs_lt.mp msrktase2_errorNormC3_approx]

/-- Omitting the `(b̂ᵀ (Â * Γ) 1)^2` summand from `C_3(msrktase2)` yields `0.212866` within
`10^{-5}`. -/
theorem msrktase2_reducedErrorNormC3_approx :
    let W := msrktase2.toSinglyWTableau
    |√((dotProduct W.bHat (W.aHat *ᵥ W.cHat) - 1 / 6) ^ 2 +
        (dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ 1)) ^ 2 +
        (dotProduct W.bHat ((W.gammaMat * W.aHat) *ᵥ 1)) ^ 2) - 0.212866| < 1 / 100000 := by
  intro W
  obtain ⟨hlo, hhi⟩ := msrktase2_sqrt_disc_bounds
  obtain ⟨hac, hg2, _, hga⟩ :=
    msrktase2OrderTwo_orderThree_residuals (32 / 100) (msrktase2Beta12Plus (32 / 100))
  dsimp only [W, msrktase2_def, msrktase2LFamily_def] at hac hg2 hga ⊢
  rw [hac, hg2, hga, msrktase2Beta12Plus_def]
  set R : ℝ := √(((0 : ℝ) - 1 / 6) ^ 2 + (-(32 / 100 : ℝ) ^ 2) ^ 2 +
    (-((32 / 100 : ℝ) * (-3 + √(16 - 12 * (32 / 100 : ℝ) + 6 * (32 / 100 : ℝ) ^ 2) + 1) / 6)) ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = ((0 : ℝ) - 1 / 6) ^ 2 + (-(32 / 100 : ℝ) ^ 2) ^ 2 +
      (-((32 / 100 : ℝ) *
        (-3 + √(16 - 12 * (32 / 100 : ℝ) + 6 * (32 / 100 : ℝ) ^ 2) + 1) / 6)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq_lo : (0.212866 - 1 / 100000 : ℝ) ^ 2 < R ^ 2 := by rw [hR_sq]; nlinarith
  have hsq_hi : R ^ 2 < (0.212866 + 1 / 100000 : ℝ) ^ 2 := by rw [hR_sq]; nlinarith
  rw [abs_lt]; constructor <;> nlinarith

/-- `srktase2` is well-formed (`IsExplicit`, `IsNodeConsistent`, `0 < α`). -/
theorem srktase2_isWellFormed : srktase2.IsWellFormed :=
  msrktase2OrderTwo_isWellFormed (by norm_num) (-1)

/-- `srktase2` has normalized stage weights `∑ l, β_{i,l} = 1`. -/
theorem srktase2_isNormalizedBeta : srktase2.IsNormalizedBeta :=
  msrktase2OrderTwo_isNormalizedBeta 2 (-1)

/-- `srktase2` has stage-independent TASE weights (`β_i = (2, -1)`), i.e. `IsSinglyRKTase`. -/
theorem srktase2_isSinglyRKTase : srktase2.IsSinglyRKTase := by
  rw [ModifiedSinglyRKTaseTableau.isSinglyRKTase_iff]; intro i₁ i₂ l
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases l <;>
    simp [srktase2_def, msrktase2OrderTwo_def] <;> norm_num

/-- `srktase2` satisfies all order-2 $W$-method conditions (`IsWOrderTwo`). -/
theorem srktase2_isWOrderTwo : srktase2.toSinglyWTableau.IsWOrderTwo :=
  msrktase2OrderTwo_isWOrderTwo 2 (-1)

/-- `srktase2` satisfies the exact-Jacobian Rosenbrock order-2 conditions
(`IsRosenbrockOrderTwo`). -/
theorem srktase2_isRosenbrockOrderTwo : srktase2.toSinglyWTableau.IsRosenbrockOrderTwo :=
  msrktase2OrderTwo_isRosenbrockOrderTwo 2 (-1)

/-- `srktase2` has asymptotic stability limit `R̂(∞) = 1 / 2`. -/
theorem srktase2_stabilityLimitInf : srktase2.toSinglyWTableau.stabilityLimitInf = 1 / 2 := by
  rw [srktase2_def, msrktase2OrderTwo_stabilityLimitInf two_ne_zero]; norm_num

/-- `srktase2` is not $L$-stable since `R̂(∞) = 1 / 2 ≠ 0`. -/
theorem not_srktase2_isLStable : ¬ srktase2.toSinglyWTableau.IsLStable := by
  have hdet : IsUnit (srktase2.toSinglyWTableau.aHat + srktase2.toSinglyWTableau.gammaMat).det := by
    rw [srktase2.toSinglyWTableau.det_aHat_add_gammaMat
      srktase2.toSinglyWTableau_isExplicitSinglyW]; simp
  rw [srktase2.toSinglyWTableau.isLStable_iff_stabilityLimitInf_eq_zero hdet,
    srktase2_stabilityLimitInf]; norm_num

private lemma srktase2_norm_stabilityFunction_imag_lt_one {y : ℝ} (hy : y ≠ 0) :
    ‖srktase2.toSinglyWTableau.stabilityFunction (Complex.I * y)‖ < 1 := by
  rw [srktase2_def]
  refine msrktase2OrderTwo_norm_stabilityFunction_imag_lt_one_of_pos ?_
  have hid : msrktase2ImagDefect 2 (-1) y = y ^ 4 * (127 / 4 + 264 * y ^ 2 + 192 * y ^ 4) := by
    dsimp only [msrktase2ImagDefect]; ring
  rw [hid]
  exact mul_pos (even_iff_two_dvd.mpr ⟨2, rfl⟩ |>.pow_pos hy) (by nlinarith [sq_nonneg y])

/-- `srktase2` is strictly $A(\pi / 2)$-stable (`A(90°)`-stable). -/
theorem srktase2_isAThetaStable_pi_div_two :
    srktase2.toSinglyWTableau.IsAThetaStable (Real.pi / 2) :=
  srktase2.toSinglyWTableau.isAThetaStable_pi_div_two_of_norm_imag_lt_one
    srktase2.toSinglyWTableau_isExplicitSinglyW (by simp)
    (fun _ hy ↦ srktase2_norm_stabilityFunction_imag_lt_one hy)

/-- `srktase2` is $A$-stable. -/
theorem srktase2_isAStable : srktase2.toSinglyWTableau.IsAStable := by
  rw [srktase2.toSinglyWTableau.isAStable_iff_norm_imag_le_one
    srktase2.toSinglyWTableau_isExplicitSinglyW (by simp)]
  intro y; rcases eq_or_ne y 0 with rfl | hy <;>
    [simp; exact (srktase2_norm_stabilityFunction_imag_lt_one hy).le]

/-- Exact value `C_3(srktase2) = √577 / 6` for `SRKTASE2`. -/
theorem srktase2_errorNormC3 : srktase2.toSinglyWTableau.errorNormC3 = √577 / 6 := by
  have hsq := msrktase2OrderTwo_errorNormC3_sq 2 (-1)
  rw [← srktase2_def] at hsq
  have hval : srktase2.toSinglyWTableau.errorNormC3 ^ 2 = (√577 / 6) ^ 2 := by
    rw [hsq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [srktase2.toSinglyWTableau.errorNormC3_nonneg, show (0 : ℝ) ≤ √577 / 6 by positivity]

/-- Decimal approximation `|C_3(srktase2) - 4.00347| < 10^{-5}` for `SRKTASE2`. -/
theorem srktase2_errorNormC3_approx :
    |srktase2.toSinglyWTableau.errorNormC3 - 4.00347| < 1 / 100000 := by
  rw [srktase2_errorNormC3, abs_lt]
  have hlo : (6 * (4.00347 - 1 / 100000) : ℝ) < √577 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 * (4.00347 - 1 / 100000))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : √577 < (6 * (4.00347 + 1 / 100000) : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6 * (4.00347 + 1 / 100000))]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Exact value `D_3(srktase2) = 25 / 6` for `SRKTASE2`. -/
theorem srktase2_errorNormD3 : srktase2.toSinglyWTableau.errorNormD3 = 25 / 6 := by
  rw [srktase2_def, msrktase2OrderTwo_errorNormD3]; norm_num

/-- Decimal approximation `|D_3(srktase2) - 4.16667| < 10^{-5}` for `SRKTASE2`. -/
theorem srktase2_errorNormD3_approx :
    |srktase2.toSinglyWTableau.errorNormD3 - 4.16667| < 1 / 100000 := by
  rw [srktase2_errorNormD3]; norm_num

/-- Quantitative comparison: `C_3(srktase2)` is strictly more than 12 times larger than the
four-term norm `C_3(msrktase2)`. -/
theorem twelve_mul_msrktase2_errorNormC3_lt_srktase2 :
    12 * msrktase2.toSinglyWTableau.errorNormC3 < srktase2.toSinglyWTableau.errorNormC3 := by
  linarith [(abs_lt.mp msrktase2_errorNormC3_approx).2, (abs_lt.mp srktase2_errorNormC3_approx).1]

/-- Quantitative comparison: `D_3(srktase2)` is strictly more than 40 times larger than
`D_3(msrktase2)`. -/
theorem forty_mul_msrktase2_errorNormD3_lt_srktase2 :
    40 * msrktase2.toSinglyWTableau.errorNormD3 < srktase2.toSinglyWTableau.errorNormD3 := by
  rw [srktase2_errorNormD3]; linarith [(abs_lt.mp msrktase2_errorNormD3_approx).2]

end StabilityAndTable3

end Papers.arxiv_2407_01785
