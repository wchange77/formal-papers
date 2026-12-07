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

public import Papers.arxiv_2407_01785.EquivalenceAndStability
public import Papers.arxiv_2407_01785.OrderConditions

import Mathlib.Analysis.Complex.Norm

/-!
# Third-Order Three-Stage Modified Singly-RKTASE Methods and Table 3 Bounds

Construction, order-condition characterization, fourth-order local error residuals, asymptotic
stability limit $\hat R(\infty)$, and concrete Table 3 scheme verification (`SRKTASE3`,
`MSRKTASE3a`, `MSRKTASE3b`) for $(s = 3, r = 3)$ Modified Singly-Runge–Kutta-TASE schemes
(`arXiv:2407.01785v1`, Section 4.2).

## Main declarations

- `rkThreeStageOrderThree`, `rkThreeStageOrderThree_isExplicit`,
  `rkThreeStageOrderThree_isNodeConsistent`, `rkThreeStageOrderThree_isOrderThree`,
  `not_isOrderThree_of_explicit_nodes_one_eq_zero`,
  `not_isOrderThree_of_explicit_nodes_two_eq_zero`.
- `rk3WeightOneNumer`, `msrktase3Beta12`..`msrktase3Beta33`, `msrktase3Raw`, `msrktase3Family`,
  `msrktase3Family_isWOrderThree`, `msrktase3Raw_isWOrderThree_iff`,
  `msrktase3Raw_one_third_one_isWOrderThree`, `msrktase3Raw_one_half_one_not_unique`,
  `msrktase3Family_isSinglyRKTase_iff`, `msrktase3Family_beta_neg_three`.
- `SinglyWTableau.errorCoeffC41`..`SinglyWTableau.errorCoeffC47`, `SinglyWTableau.errorNormC4`,
  `msrktase3Family_errorCoeffC41`..`errorCoeffC47`, `msrktase3Family_c45_c46_eq_zero_iff`.
- `msrktase3Opt`, `msrktase3A0`, `msrktase3A1`, `msrktase3OptNilpotentMoment`,
  `msrktase3Opt_stabilityLimitInf`, `SinglyWTableau.errorCoeffD41`..`SinglyWTableau.errorCoeffD44`,
  `SinglyWTableau.errorNormD4`, `srktase3`, `msrktase3a`, `msrktase3aRounded`, `msrktase3b`,
  `msrktase3bLiteral`.

## Source correspondence

- `Modified-SINGLY_TASE.tex` (`arXiv:2407.01785v1`, Section 4.2):
  - Three-stage explicit RK3 family, third-order $\Gamma$-system,
    automatic order-4 identities and `\label{eqrest}`, and $\hat R(\infty)$,
    $D_4$, and `\label{figura1}`.

## Formalization Notes

- Beyond nonzero-denominator conditions ($c_2 \ne 0$, $c_3 \ne 0$, and
  $2 - 3 c_3 + c_2 (-3 + 6 c_3) \ne 0$), uniquely solving the four third-order $\Gamma$-equations
  and recovering $\beta_{22} = \beta_{32} = -3$ from $C_{45} = C_{46} = 0$ (`line 571`) require the
  non-denominator condition $c_3 \ne 1$, witnessed at $(c_2, c_3, \alpha) = (1 / 2, 1, 1)$
  (`msrktase3Raw_one_half_one_not_unique`, `msrktase3Family_one_half_one_c45_c46_zero`).
- On `line 616`, $D_4$ is printed with five summands $D_{41}^2 + \cdots + D_{45}^2$ rather than the
  four row-4 conditions of Table 2; and `line 624` repeats $(-6.1, -2.75034)$ from `MSRKTASE3a` in
  place of the $D_{41} = 0$, $\hat R(\infty) = 0$ parameters yielding the `MSRKTASE3b` row of
  Table 3 (`msrktase3bLiteral_discrepancy`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2407_01785

open NumericalAnalysis

/-! ### 1. Three-Stage Third-Order Explicit Runge–Kutta Family -/

section RK3Family

/-- Two-parameter three-stage explicit Runge–Kutta Butcher tableau family with abscissas
`(0, c₂, c₃)`, stage entry `a₃₂ = c₃ (c₂ - c₃) / (c₂ (3 c₂ - 2))`, `a₃₁ = c₃ - a₃₂`, and
quadrature weights `b₂ = (2 - 3 c₃) / (6 c₂ (c₂ - c₃))`,
`b₃ = (2 - 3 c₂) / (6 c₃ (c₃ - c₂))`, `b₁ = 1 - b₂ - b₃`. -/
noncomputable def rkThreeStageOrderThree (c₂ c₃ : ℝ) : ButcherTableau 3 :=
  let a₃₂ := c₃ * (c₂ - c₃) / (c₂ * (3 * c₂ - 2))
  let b₂ := (2 - 3 * c₃) / (6 * c₂ * (c₂ - c₃))
  let b₃ := (2 - 3 * c₂) / (6 * c₃ * (c₃ - c₂))
  { matrix := Matrix.of ![![0, 0, 0], ![c₂, 0, 0], ![c₃ - a₃₂, a₃₂, 0]]
    weights := ![1 - b₂ - b₃, b₂, b₃]
    nodes := ![0, c₂, c₃] }

@[simp] lemma rkThreeStageOrderThree_matrix (c₂ c₃ : ℝ) :
    (rkThreeStageOrderThree c₂ c₃).matrix =
      let a₃₂ := c₃ * (c₂ - c₃) / (c₂ * (3 * c₂ - 2))
      Matrix.of ![![0, 0, 0], ![c₂, 0, 0], ![c₃ - a₃₂, a₃₂, 0]] := rfl
@[simp] lemma rkThreeStageOrderThree_weights (c₂ c₃ : ℝ) :
    (rkThreeStageOrderThree c₂ c₃).weights =
      let b₂ := (2 - 3 * c₃) / (6 * c₂ * (c₂ - c₃))
      let b₃ := (2 - 3 * c₂) / (6 * c₃ * (c₃ - c₂))
      ![1 - b₂ - b₃, b₂, b₃] := rfl
@[simp] lemma rkThreeStageOrderThree_nodes (c₂ c₃ : ℝ) :
    (rkThreeStageOrderThree c₂ c₃).nodes = ![0, c₂, c₃] := rfl

/-- `rkThreeStageOrderThree c₂ c₃` is strictly lower triangular (`IsExplicit`) for all `c₂, c₃`. -/
theorem rkThreeStageOrderThree_isExplicit (c₂ c₃ : ℝ) :
    (rkThreeStageOrderThree c₂ c₃).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `rkThreeStageOrderThree c₂ c₃` satisfies the row-sum condition `c_i = ∑ j, a_{ij}` for all
`c₂, c₃`. -/
theorem rkThreeStageOrderThree_isNodeConsistent (c₂ c₃ : ℝ) :
    (rkThreeStageOrderThree c₂ c₃).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> simp [Fin.sum_univ_three]

/-- Under `c₂ ≠ 0`, `c₃ ≠ 0`, `c₂ ≠ c₃`, and `c₂ ≠ 2 / 3`, `rkThreeStageOrderThree c₂ c₃`
satisfies the classical third-order Runge–Kutta conditions (`IsOrderThree`). -/
theorem rkThreeStageOrderThree_isOrderThree {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3) :
    (rkThreeStageOrderThree c₂ c₃).IsOrderThree := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  have h3c2 : 3 * c₂ - 2 ≠ 0 := fun h ↦ hc₂_two_thirds (by linarith)
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, rkThreeStageOrderThree_weights, rkThreeStageOrderThree_matrix,
    rkThreeStageOrderThree_nodes, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨⟨by ring, by field_simp; ring⟩, by field_simp; ring, by field_simp; ring⟩

/-- Necessity of `c₂ ≠ 0`: no explicit three-stage Runge–Kutta tableau with `c₀ = 0` and `c₁ = 0`
can achieve order 3 (since `∑_{i,j} b_i a_{ij} c_j = 0 ≠ 1 / 6`). -/
theorem not_isOrderThree_of_explicit_nodes_one_eq_zero {T : ButcherTableau 3}
    (hExp : T.IsExplicit) (hc₀ : T.nodes 0 = 0) (hc₁ : T.nodes 1 = 0) : ¬ T.IsOrderThree := by
  intro h3; have hexp := ButcherTableau.isExplicit_iff.mp hExp
  have hcubic := (ButcherTableau.isOrderThree_iff.mp h3).2.2
  simp only [Fin.sum_univ_three, hc₀, hc₁, hexp 0 2 (by decide), hexp 1 2 (by decide),
    hexp 2 2 le_rfl] at hcubic; norm_num at hcubic

/-- Necessity of `c₃ ≠ 0` when `c₂ ≠ 2 / 3`: no explicit three-stage Runge–Kutta tableau with
`c₀ = 0`, `c₂ = 0`, and `c₁ ≠ 2 / 3` can achieve order 3 (since `b₁ c₁ = 1 / 2` and
`b₁ c₁^2 = 1 / 3` force `c₁ = 2 / 3`). -/
theorem not_isOrderThree_of_explicit_nodes_two_eq_zero {T : ButcherTableau 3}
    (hExp : T.IsExplicit) (hc₀ : T.nodes 0 = 0) (hc₂ : T.nodes 2 = 0)
    (hc₁ : T.nodes 1 ≠ 2 / 3) : ¬ T.IsOrderThree := by
  let _ := hExp; intro h3; obtain ⟨h2, hsq, _⟩ := ButcherTableau.isOrderThree_iff.mp h3
  have hlin := (ButcherTableau.isOrderTwo_iff.mp h2).2
  simp only [Fin.sum_univ_three, hc₀, hc₂] at hlin hsq; apply hc₁; nlinarith

/-- At `c₂ = 0`, `rkThreeStageOrderThree 0 c₃` fails `IsOrderThree` for every `c₃ : ℝ`. -/
theorem not_rkThreeStageOrderThree_isOrderThree_zero_left (c₃ : ℝ) :
    ¬ (rkThreeStageOrderThree 0 c₃).IsOrderThree :=
  not_isOrderThree_of_explicit_nodes_one_eq_zero (rkThreeStageOrderThree_isExplicit 0 c₃) rfl rfl

/-- At `c₃ = 0` with `c₂ ≠ 2 / 3`, `rkThreeStageOrderThree c₂ 0` fails `IsOrderThree`. -/
theorem not_rkThreeStageOrderThree_isOrderThree_zero_right {c₂ : ℝ} (hc₂ : c₂ ≠ 2 / 3) :
    ¬ (rkThreeStageOrderThree c₂ 0).IsOrderThree :=
  not_isOrderThree_of_explicit_nodes_two_eq_zero
    (rkThreeStageOrderThree_isExplicit c₂ 0) rfl rfl hc₂

end RK3Family

/-! ### 2. $(s = 3, r = 3)$ MSRKTASE Family and Solving the Four $\Gamma$-Equations -/

section BlockEvalHelpers

private def rowDot3 (M : ModifiedSinglyRKTaseTableau 3 3) (V : Fin 3 → Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  M.beta j 0 * V j 0 + M.beta j 1 * V j 1 + M.beta j 2 * V j 2

private def actA3 (M : ModifiedSinglyRKTaseTableau 3 3) (V : Fin 3 → Fin 3 → ℝ) (i _ : Fin 3) : ℝ :=
  M.rk.matrix i 0 * rowDot3 M V 0 + M.rk.matrix i 1 * rowDot3 M V 1 +
    M.rk.matrix i 2 * rowDot3 M V 2

private def actL3 (V : Fin 3 → Fin 3 → ℝ) (i l : Fin 3) : ℝ :=
  (![0, V i 0, V i 0 + V i 1] : Fin 3 → ℝ) l

private def actG3 (M : ModifiedSinglyRKTaseTableau 3 3) (V : Fin 3 → Fin 3 → ℝ)
    (i l : Fin 3) : ℝ := M.alpha * (V i l + actL3 V i l)

private def actN3 (M : ModifiedSinglyRKTaseTableau 3 3) (V : Fin 3 → Fin 3 → ℝ)
    (i l : Fin 3) : ℝ := actA3 M V i l + M.alpha * actL3 V i l

private def evalDot3 (M : ModifiedSinglyRKTaseTableau 3 3) (V : Fin 3 → Fin 3 → ℝ) : ℝ :=
  M.rk.weights 0 * rowDot3 M V 0 + M.rk.weights 1 * rowDot3 M V 1 + M.rk.weights 2 * rowDot3 M V 2

private lemma dotProduct_bHat_eq_evalDot3 (M : ModifiedSinglyRKTaseTableau 3 3)
    {v : Fin (3 * 3) → ℝ} {V : Fin 3 → Fin 3 → ℝ}
    (hv : ∀ i l : Fin 3, v (stageSubIndex i l) = V i l) :
    dotProduct M.toSinglyWTableau.bHat v = evalDot3 M V := by
  rw [dotProduct, sum_fin_mul_eq, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, ModifiedSinglyRKTaseTableau.toSinglyWTableau_bHat_apply,
    stageBlockIdx_stageSubIndex, subStageIdx_stageSubIndex, hv, evalDot3, rowDot3]; ring

private lemma aHat_mulVec_eq_actA3 {M : ModifiedSinglyRKTaseTableau 3 3} (hrk : M.rk.IsExplicit)
    {v : Fin (3 * 3) → ℝ} {V : Fin 3 → Fin 3 → ℝ}
    (hv : ∀ j l : Fin 3, v (stageSubIndex j l) = V j l) (i l : Fin 3) :
    (M.toSinglyWTableau.aHat *ᵥ v) (stageSubIndex i l) = actA3 M V i l := by
  have hsum : (M.toSinglyWTableau.aHat *ᵥ v) (stageSubIndex i l) =
      ∑ j : Fin 3, M.rk.matrix i j * rowDot3 M V j := by
    rw [Matrix.mulVec, dotProduct, sum_fin_mul_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j < i
    · rw [Fin.sum_univ_three]; simp only [ModifiedSinglyRKTaseTableau.toSinglyWTableau_aHat_apply,
        stageBlockIdx_stageSubIndex, subStageIdx_stageSubIndex, ite_eq_left hji, hv, rowDot3]; ring
    · rw [ButcherTableau.isExplicit_iff.mp hrk i j (le_of_not_gt hji), zero_mul]
      exact Finset.sum_eq_zero fun l' _ ↦ by rw [
        ModifiedSinglyRKTaseTableau.toSinglyWTableau_aHat_apply, stageBlockIdx_stageSubIndex,
        stageBlockIdx_stageSubIndex, ite_eq_right hji, zero_mul]
  rw [hsum, Fin.sum_univ_three, actA3]

private lemma lMat_mulVec_eq_actL3 (M : ModifiedSinglyRKTaseTableau 3 3)
    {v : Fin (3 * 3) → ℝ} {V : Fin 3 → Fin 3 → ℝ}
    (hv : ∀ j l : Fin 3, v (stageSubIndex j l) = V j l) (i l : Fin 3) :
    (M.toSinglyWTableau.lMat *ᵥ v) (stageSubIndex i l) = actL3 V i l := by
  rw [Matrix.mulVec, dotProduct, sum_fin_mul_eq, Finset.sum_eq_single i]
  · rw [Fin.sum_univ_three]; fin_cases l <;>
      simp [ModifiedSinglyRKTaseTableau.toSinglyWTableau_lMat_apply, lowerOnesMatrix_apply, hv,
        actL3]
  · intro j _ hji; exact Finset.sum_eq_zero fun l' _ ↦ by rw [
      ModifiedSinglyRKTaseTableau.toSinglyWTableau_lMat_apply, stageBlockIdx_stageSubIndex,
      stageBlockIdx_stageSubIndex, ite_eq_right hji.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma gammaMat_mulVec_eq_actG3 (M : ModifiedSinglyRKTaseTableau 3 3)
    {v : Fin (3 * 3) → ℝ} {V : Fin 3 → Fin 3 → ℝ}
    (hv : ∀ j l : Fin 3, v (stageSubIndex j l) = V j l) (i l : Fin 3) :
    (M.toSinglyWTableau.gammaMat *ᵥ v) (stageSubIndex i l) = actG3 M V i l := by
  have hg : M.toSinglyWTableau.gammaMat *ᵥ v = M.alpha • (v + M.toSinglyWTableau.lMat *ᵥ v) := by
    rw [SinglyWTableau.gammaMat_def, ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha,
      Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hg, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hv i l, lMat_mulVec_eq_actL3 M hv i l, actG3]

private lemma nilpotentPart_mulVec_eq_actN3 {M : ModifiedSinglyRKTaseTableau 3 3}
    (hrk : M.rk.IsExplicit) {v : Fin (3 * 3) → ℝ} {V : Fin 3 → Fin 3 → ℝ}
    (hv : ∀ j l : Fin 3, v (stageSubIndex j l) = V j l) (i l : Fin 3) :
    (M.toSinglyWTableau.nilpotentPart *ᵥ v) (stageSubIndex i l) = actN3 M V i l := by
  rw [SinglyWTableau.nilpotentPart_def, ModifiedSinglyRKTaseTableau.toSinglyWTableau_alpha,
    Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    aHat_mulVec_eq_actA3 hrk hv i l, lMat_mulVec_eq_actL3 M hv i l, actN3]

end BlockEvalHelpers

section MSRKTASE3Family

/-- Numerator polynomial `2 - 3 c₃ + c₂ (-3 + 6 c₃)` of the first quadrature weight
`b₁ = (rkThreeStageOrderThree c₂ c₃).weights 0` over `6 c₂ c₃`. -/
def rk3WeightOneNumer (c₂ c₃ : ℝ) : ℝ := 2 - 3 * c₃ + c₂ * (-3 + 6 * c₃)

/-- Closed-form expression `b₁ = rk3WeightOneNumer c₂ c₃ / (6 c₂ c₃)` for the first quadrature
weight of `rkThreeStageOrderThree c₂ c₃` whenever `c₂ ≠ 0`, `c₃ ≠ 0`, and `c₂ ≠ c₃`. -/
theorem rkThreeStageOrderThree_weights_zero {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) :
    (rkThreeStageOrderThree c₂ c₃).weights 0 = rk3WeightOneNumer c₂ c₃ / (6 * c₂ * c₃) := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  simp only [rkThreeStageOrderThree_weights, Matrix.cons_val_zero, rk3WeightOneNumer]; field_simp
  ring

/-- Solved parameter `β₁₂(c₂, c₃, β₂₂, β₃₂)` for `(s = 3, r = 3)`. -/
noncomputable def msrktase3Beta12 (c₂ c₃ β₂₂ β₃₂ : ℝ) : ℝ :=
  (c₃ * (-2 + 3 * c₃) * β₂₂ - 3 * c₂ ^ 2 * (6 * c₃ + β₃₂) + 2 * c₂ * (9 * c₃ ^ 2 + β₃₂)) /
    ((c₂ - c₃) * rk3WeightOneNumer c₂ c₃)

/-- Solved parameter `β₁₃(c₂, c₃, β₂₂, β₃₂)` for `(s = 3, r = 3)`. -/
noncomputable def msrktase3Beta13 (c₂ c₃ β₂₂ β₃₂ : ℝ) : ℝ :=
  -(c₃ * (-2 + 3 * c₃) * (1 + β₂₂) - 3 * c₂ ^ 2 * (1 + 4 * c₃ + β₃₂) +
      2 * c₂ * (1 + 6 * c₃ ^ 2 + β₃₂)) / (2 * (c₂ - c₃) * rk3WeightOneNumer c₂ c₃)

/-- Solved parameter `β₂₃(β₂₂) = -(1 + β₂₂) / 2`. -/
noncomputable def msrktase3Beta23 (β₂₂ : ℝ) : ℝ := -(1 + β₂₂) / 2

/-- Solved parameter `β₃₃(β₃₂) = -(1 + β₃₂) / 2`. -/
noncomputable def msrktase3Beta33 (β₃₂ : ℝ) : ℝ := -(1 + β₃₂) / 2

/-- Normalized `(s = 3, r = 3)` MSRKTASE tableau prior to solving the `Γ`-equations. -/
noncomputable def msrktase3Raw (c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ) :
    ModifiedSinglyRKTaseTableau 3 3 where
  rk := rkThreeStageOrderThree c₂ c₃
  beta := Matrix.of
    ![![1 - β₁₂ - β₁₃, β₁₂, β₁₃], ![1 - β₂₂ - β₂₃, β₂₂, β₂₃], ![1 - β₃₂ - β₃₃, β₃₂, β₃₃]]
  alpha := α

@[simp] lemma msrktase3Raw_rk (c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ) :
    (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃).rk = rkThreeStageOrderThree c₂ c₃ := rfl
@[simp] lemma msrktase3Raw_beta (c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ) :
    (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃).beta =
      Matrix.of ![![1 - β₁₂ - β₁₃, β₁₂, β₁₃],
        ![1 - β₂₂ - β₂₃, β₂₂, β₂₃], ![1 - β₃₂ - β₃₃, β₃₂, β₃₃]] := rfl
@[simp] lemma msrktase3Raw_alpha (c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ) :
    (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃).alpha = α := rfl

/-- Five-parameter `(s = 3, r = 3)` order-3 MSRKTASE family. -/
noncomputable def msrktase3Family (c₂ c₃ α β₂₂ β₃₂ : ℝ) : ModifiedSinglyRKTaseTableau 3 3 :=
  msrktase3Raw c₂ c₃ α (msrktase3Beta12 c₂ c₃ β₂₂ β₃₂) (msrktase3Beta13 c₂ c₃ β₂₂ β₃₂)
    β₂₂ (msrktase3Beta23 β₂₂) β₃₂ (msrktase3Beta33 β₃₂)

@[simp] lemma msrktase3Family_rk (c₂ c₃ α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).rk = rkThreeStageOrderThree c₂ c₃ := rfl
@[simp] lemma msrktase3Family_alpha (c₂ c₃ α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).alpha = α := rfl

/-- `msrktase3Raw` is well-formed (`IsExplicit`, `IsNodeConsistent`, `0 < α`) when `0 < α`. -/
theorem msrktase3Raw_isWellFormed {c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ} (hα : 0 < α) :
    (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃).IsWellFormed :=
  ⟨rkThreeStageOrderThree_isExplicit c₂ c₃, rkThreeStageOrderThree_isNodeConsistent c₂ c₃, hα⟩

/-- `msrktase3Family` is well-formed whenever `0 < α`. -/
theorem msrktase3Family_isWellFormed {c₂ c₃ α β₂₂ β₃₂ : ℝ} (hα : 0 < α) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).IsWellFormed := msrktase3Raw_isWellFormed hα

/-- Every row of `msrktase3Raw` sums to `1` (`IsNormalizedBeta`). -/
theorem msrktase3Raw_isNormalizedBeta (c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ) :
    (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃).IsNormalizedBeta := by
  rw [ModifiedSinglyRKTaseTableau.isNormalizedBeta_iff]
  intro i; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Every row of `msrktase3Family` sums to `1` (`IsNormalizedBeta`). -/
theorem msrktase3Family_isNormalizedBeta (c₂ c₃ α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).IsNormalizedBeta :=
  msrktase3Raw_isNormalizedBeta _ _ _ _ _ _ _ _ _

private lemma msrktase3Raw_isWOrderThree_iff_evalDot3
    {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3)
    (α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ) :
    (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃).toSinglyWTableau.IsWOrderThree ↔
      evalDot3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃)
        (actG3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃) fun _ _ ↦ 1) = 0 ∧
      evalDot3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃)
        (actG3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃)
          (actG3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃) fun _ _ ↦ 1)) = 0 ∧
      evalDot3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃)
        (actA3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃)
          (actG3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃) fun _ _ ↦ 1)) = 0 ∧
      evalDot3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃)
        (actG3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃)
          (actA3 (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃) fun _ _ ↦ 1)) = 0 := by
  let M := msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃
  have hrkExp := rkThreeStageOrderThree_isExplicit c₂ c₃
  have hrkCons := rkThreeStageOrderThree_isNodeConsistent c₂ c₃
  have hnorm := msrktase3Raw_isNormalizedBeta c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃
  obtain ⟨hrk2, hsq, hcub⟩ := ButcherTableau.isOrderThree_iff.mp
    (rkThreeStageOrderThree_isOrderThree hc₂ hc₃ h23 hc₂_two_thirds)
  obtain ⟨hrk1, hlin⟩ := ButcherTableau.isOrderTwo_iff.mp hrk2
  rw [SinglyWTableau.isWOrderThree_iff, SinglyWTableau.isWOrderTwo_iff,
    SinglyWTableau.isWOrderOne_iff]
  change ((dotProduct M.toSinglyWTableau.bHat 1 = 1 ∧
      dotProduct M.toSinglyWTableau.bHat M.toSinglyWTableau.cHat = 1 / 2 ∧ _) ∧
      dotProduct M.toSinglyWTableau.bHat (M.toSinglyWTableau.cHat ^ 2) = 1 / 3 ∧
      dotProduct M.toSinglyWTableau.bHat (M.toSinglyWTableau.aHat *ᵥ M.toSinglyWTableau.cHat) =
        1 / 6 ∧ _) ↔ _
  rw [M.dotProduct_toSinglyWTableau_bHat_one hnorm,
    M.dotProduct_toSinglyWTableau_bHat_cHat hrkExp hrkCons hnorm,
    M.dotProduct_toSinglyWTableau_bHat_cHat_pow hrkExp hrkCons hnorm 2,
    M.dotProduct_toSinglyWTableau_bHat_aHat_cHat hrkExp hrkCons hnorm,
    dotProduct_bHat_eq_evalDot3 M (gammaMat_mulVec_eq_actG3 M (fun _ _ ↦ rfl)),
    sq, ← Matrix.mulVec_mulVec, dotProduct_bHat_eq_evalDot3 M
      (gammaMat_mulVec_eq_actG3 M (gammaMat_mulVec_eq_actG3 M (fun _ _ ↦ rfl))),
    ← Matrix.mulVec_mulVec, dotProduct_bHat_eq_evalDot3 M
      (aHat_mulVec_eq_actA3 hrkExp (gammaMat_mulVec_eq_actG3 M (fun _ _ ↦ rfl))),
    ← Matrix.mulVec_mulVec, dotProduct_bHat_eq_evalDot3 M
      (gammaMat_mulVec_eq_actG3 M (aHat_mulVec_eq_actA3 hrkExp (fun _ _ ↦ rfl)))]
  dsimp only [M, msrktase3Raw_rk]
  rw [ButcherTableau.isOrderOne_iff.mp hrk1, hlin, hsq, hcub]; tauto

private lemma msrktase3Family_rowDot3_actG3_const {c₂ c₃ α β₂₂ β₃₂ : ℝ} (h23 : c₂ ≠ c₃)
    (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) (w : Fin 3 → ℝ) (j : Fin 3) :
    rowDot3 (msrktase3Family c₂ c₃ α β₂₂ β₃₂)
      (actG3 (msrktase3Family c₂ c₃ α β₂₂ β₃₂) (fun i _ ↦ w i)) j = 0 := by
  have hsub := sub_ne_zero.mpr h23
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rowDot3, actG3, actL3,
    msrktase3Family, msrktase3Raw_beta, msrktase3Raw_alpha, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, msrktase3Beta12, msrktase3Beta13, msrktase3Beta23,
    msrktase3Beta33]
  · field_simp; rw [rk3WeightOneNumer]; ring
  · ring
  · ring

private lemma msrktase3Family_dotProduct_gamma_of_blockConst {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0)
    {v : Fin (3 * 3) → ℝ} {w : Fin 3 → ℝ}
    (hv : ∀ j l : Fin 3, v (stageSubIndex j l) = w j) :
    dotProduct (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.bHat
      ((msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.gammaMat *ᵥ v) = 0 := by
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  rw [dotProduct_bHat_eq_evalDot3 M (gammaMat_mulVec_eq_actG3 M hv), evalDot3]
  simp only [M, msrktase3Family_rowDot3_actG3_const h23 hb₁ w, mul_zero, add_zero]

private lemma msrktase3Family_aHat_mulVec_gamma_of_blockConst {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0)
    {v : Fin (3 * 3) → ℝ} {w : Fin 3 → ℝ}
    (hv : ∀ j l : Fin 3, v (stageSubIndex j l) = w j) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.aHat *ᵥ
      ((msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.gammaMat *ᵥ v) = 0 := by
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  ext m; rw [← stageSubIndex_stageBlockIdx_subStageIdx m, Pi.zero_apply,
    aHat_mulVec_eq_actA3 (rkThreeStageOrderThree_isExplicit c₂ c₃) (gammaMat_mulVec_eq_actG3 M hv),
    actA3]
  simp only [M, msrktase3Family_rowDot3_actG3_const h23 hb₁ w, mul_zero, add_zero]

/-- Under `c₂ ≠ 0`, `c₃ ≠ 0`, `c₂ ≠ c₃`, `c₂ ≠ 2 / 3`, and `rk3WeightOneNumer c₂ c₃ ≠ 0`,
`msrktase3Family c₂ c₃ α β₂₂ β₃₂` satisfies all algebraic order-3 $W$-method conditions
(`IsWOrderThree`) for every `α, β₂₂, β₃₂ : ℝ`. -/
theorem msrktase3Family_isWOrderThree {c₂ c₃ α β₂₂ β₃₂ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.IsWOrderThree := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  rw [msrktase3Family, msrktase3Raw_isWOrderThree_iff_evalDot3 hc₂ hc₃ h23 hc₂_two_thirds]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← msrktase3Family]; simp only [evalDot3,
      msrktase3Family_rowDot3_actG3_const h23 hb₁ (fun _ ↦ 1), mul_zero, add_zero]
  · simp only [evalDot3, rowDot3, actG3, actL3, msrktase3Raw_rk, msrktase3Raw_beta,
      msrktase3Raw_alpha, rkThreeStageOrderThree_weights, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, msrktase3Beta12, msrktase3Beta13, msrktase3Beta23,
      msrktase3Beta33]; field_simp; rw [rk3WeightOneNumer]; ring
  · rw [← msrktase3Family]; change evalDot3 M (fun i l ↦ actA3 M (actG3 M fun _ _ ↦ 1) i l) = 0
    simp only [M, actA3, msrktase3Family_rowDot3_actG3_const h23 hb₁ (fun _ ↦ 1), mul_zero,
      add_zero]
    simp only [evalDot3, rowDot3, mul_zero, add_zero]
  · rw [← msrktase3Family]; change evalDot3 M (actG3 M fun i _ ↦ actA3 M (fun _ _ ↦ 1) i 0) = 0
    simp only [M, evalDot3, msrktase3Family_rowDot3_actG3_const h23 hb₁, mul_zero, add_zero]

/-- Under `c₂ ≠ 0`, `c₃ ≠ 0`, `c₂ ≠ c₃`, `c₂ ≠ 2 / 3`, and `rk3WeightOneNumer c₂ c₃ ≠ 0`,
`msrktase3Family c₂ c₃ α β₂₂ β₃₂` satisfies the exact-Jacobian third-order Rosenbrock conditions
(`IsRosenbrockOrderThree`). -/
theorem msrktase3Family_isRosenbrockOrderThree {c₂ c₃ α β₂₂ β₃₂ : ℝ} (hc₂ : c₂ ≠ 0)
    (hc₃ : c₃ ≠ 0) (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3)
    (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.IsRosenbrockOrderThree :=
  (msrktase3Family_isWOrderThree hc₂ hc₃ h23 hc₂_two_thirds hb₁).isRosenbrockOrderThree
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau_isExplicitSinglyW

/-- Complete third-order characterization: under `c₂ ≠ 0`, `c₃ ≠ 0`,
`c₂ ≠ c₃`, `c₂ ≠ 2 / 3`, `c₃ ≠ 1`, `rk3WeightOneNumer c₂ c₃ ≠ 0`, and `α ≠ 0`,
`msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃` achieves `IsWOrderThree` if and only if
`(β₁₂, β₁₃, β₂₃, β₃₃)` equals the closed-form solution `(msrktase3Beta12, msrktase3Beta13,
msrktase3Beta23, msrktase3Beta33)`. -/
theorem msrktase3Raw_isWOrderThree_iff {c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃ : ℝ}
    (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3)
    (hc₃_one : c₃ ≠ 1) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) (hα : α ≠ 0) :
    (msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃).toSinglyWTableau.IsWOrderThree ↔
      β₁₂ = msrktase3Beta12 c₂ c₃ β₂₂ β₃₂ ∧
      β₁₃ = msrktase3Beta13 c₂ c₃ β₂₂ β₃₂ ∧
      β₂₃ = msrktase3Beta23 β₂₂ ∧
      β₃₃ = msrktase3Beta33 β₃₂ := by
  refine ⟨fun hW3 ↦ ?_, fun ⟨h12, h13, h23', h33⟩ ↦ ?_⟩
  · obtain ⟨he₁, he₂, he₃, he₄⟩ :=
      (msrktase3Raw_isWOrderThree_iff_evalDot3 hc₂ hc₃ h23 hc₂_two_thirds _ _ _ _ _ _ _).mp hW3
    let M := msrktase3Raw c₂ c₃ α β₁₂ β₁₃ β₂₂ β₂₃ β₃₂ β₃₃
    have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
    have h3c2 : 3 * c₂ - 2 ≠ 0 := fun h ↦ hc₂_two_thirds (by linarith)
    have hc3m1 : c₃ - 1 ≠ 0 := sub_ne_zero.mpr hc₃_one
    let μ₁ := 1 + β₁₂ + 2 * β₁₃; let μ₂ := 1 + β₂₂ + 2 * β₂₃; let μ₃ := 1 + β₃₂ + 2 * β₃₃
    have hev : evalDot3 M (actG3 M fun _ _ ↦ 1) = α * ((c₂ - c₃) * rk3WeightOneNumer c₂ c₃ * μ₁ +
          c₃ * (2 - 3 * c₃) * μ₂ - c₂ * (2 - 3 * c₂) * μ₃) / (6 * c₂ * c₃ * (c₂ - c₃)) ∧
        evalDot3 M (actA3 M (actG3 M fun _ _ ↦ 1)) = α * ((3 * c₂ - 1) * μ₁ + μ₂) / (6 * c₂) ∧
        evalDot3 M (actG3 M (actA3 M fun _ _ ↦ 1)) =
          α * ((2 - 3 * c₃) * μ₂ + (3 * c₂ - 2) * μ₃) / (6 * (c₂ - c₃)) := by
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [M, μ₁, μ₂, μ₃, evalDot3, rowDot3, actA3, actG3, actL3,
        msrktase3Raw_rk, msrktase3Raw_beta, msrktase3Raw_alpha, rkThreeStageOrderThree_weights,
        rkThreeStageOrderThree_matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, rk3WeightOneNumer]; field_simp; ring)
    rw [hev.1, div_eq_zero_iff] at he₁; rw [hev.2.1, div_eq_zero_iff] at he₃
    rw [hev.2.2, div_eq_zero_iff] at he₄
    have hp₁ : (c₂ - c₃) * rk3WeightOneNumer c₂ c₃ * μ₁ +
        c₃ * (2 - 3 * c₃) * μ₂ - c₂ * (2 - 3 * c₂) * μ₃ = 0 :=
      (mul_eq_zero.mp (he₁.resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₂) hc₃) hsub1))).resolve_left hα
    have hp₃ : (3 * c₂ - 1) * μ₁ + μ₂ = 0 :=
      (mul_eq_zero.mp (he₃.resolve_right (mul_ne_zero (by norm_num) hc₂))).resolve_left hα
    have hp₄ : (2 - 3 * c₃) * μ₂ + (3 * c₂ - 2) * μ₃ = 0 :=
      (mul_eq_zero.mp (he₄.resolve_right (mul_ne_zero (by norm_num) hsub1))).resolve_left hα
    have hμ₁ : μ₁ = 0 := by
      have hcomb : -3 * c₂ * (c₂ - c₃) * (3 * c₂ - 2) * (c₃ - 1) * μ₁ = 0 := by
        rw [rk3WeightOneNumer] at hp₁; linear_combination (3 * c₂ - 2) * hp₁ +
          c₂ * (2 - 3 * c₂) * hp₄ -
          ((3 * c₂ - 2) * c₃ * (2 - 3 * c₃) + c₂ * (2 - 3 * c₂) * (2 - 3 * c₃)) * hp₃
      exact (mul_eq_zero.mp hcomb).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₂) hsub1) h3c2) hc3m1)
    have hμ₂ : μ₂ = 0 := by
      have h1 : (3 * c₂ - 1) * μ₁ = 0 := by rw [hμ₁, mul_zero]
      linarith
    have hμ₃ : μ₃ = 0 := by
      have h2 : (2 - 3 * c₃) * μ₂ = 0 := by rw [hμ₂, mul_zero]
      exact (mul_eq_zero.mp (show (3 * c₂ - 2) * μ₃ = 0 by linarith)).resolve_left h3c2
    have hβ₂₃ : β₂₃ = msrktase3Beta23 β₂₂ := by rw [msrktase3Beta23]; dsimp [μ₂] at hμ₂; linarith
    have hβ₃₃ : β₃₃ = msrktase3Beta33 β₃₂ := by rw [msrktase3Beta33]; dsimp [μ₃] at hμ₃; linarith
    have h12_rel : β₁₂ = -1 - 2 * β₁₃ := by dsimp only [μ₁] at hμ₁; linarith
    have hβ₁₃_eq : 2 * (c₂ - c₃) * rk3WeightOneNumer c₂ c₃ * β₁₃ +
        (c₃ * (-2 + 3 * c₃) * (1 + β₂₂) - 3 * c₂ ^ 2 * (1 + 4 * c₃ + β₃₂) +
          2 * c₂ * (1 + 6 * c₃ ^ 2 + β₃₂)) = 0 := by
      rw [show evalDot3 M (actG3 M (actG3 M fun _ _ ↦ 1)) =
          α ^ 2 * (2 * (c₂ - c₃) * rk3WeightOneNumer c₂ c₃ * β₁₃ +
            (c₃ * (-2 + 3 * c₃) * (1 + β₂₂) - 3 * c₂ ^ 2 * (1 + 4 * c₃ + β₃₂) +
              2 * c₂ * (1 + 6 * c₃ ^ 2 + β₃₂))) / (12 * c₂ * c₃ * (c₂ - c₃)) by
        simp only [M, evalDot3, rowDot3, actG3, actL3, msrktase3Raw_rk, msrktase3Raw_beta,
          msrktase3Raw_alpha, rkThreeStageOrderThree_weights, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h12_rel, hβ₂₃, hβ₃₃,
          msrktase3Beta23, msrktase3Beta33, rk3WeightOneNumer]; field_simp; ring,
        div_eq_zero_iff] at he₂
      exact (mul_eq_zero.mp (he₂.resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₂) hc₃) hsub1))).resolve_left
        (pow_ne_zero 2 hα)
    have hβ₁₃ : β₁₃ = msrktase3Beta13 c₂ c₃ β₂₂ β₃₂ := by
      rw [msrktase3Beta13, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hsub1) hb₁)]
      linarith [hβ₁₃_eq]
    have hβ₁₂ : β₁₂ = msrktase3Beta12 c₂ c₃ β₂₂ β₃₂ := by
      rw [h12_rel, hβ₁₃, msrktase3Beta13, msrktase3Beta12]; field_simp; rw [rk3WeightOneNumer]; ring
    exact ⟨hβ₁₂, hβ₁₃, hβ₂₃, hβ₃₃⟩
  · rw [h12, h13, h23', h33]; exact msrktase3Family_isWOrderThree hc₂ hc₃ h23 hc₂_two_thirds hb₁

/-- Vanishing of `b₁` (`rk3WeightOneNumer (1 / 3) 1 = 0`) at `(c₂, c₃) = (1 / 3, 1)` where
`c₂ ≠ 0`, `c₃ ≠ 0`, `c₂ ≠ c₃`, and `c₂ ≠ 2 / 3`. -/
theorem rk3WeightOneNumer_one_third_one : rk3WeightOneNumer (1 / 3) 1 = 0 := by
  norm_num [rk3WeightOneNumer]

/-- Degeneracy witness for `rk3WeightOneNumer c₂ c₃ ≠ 0`: at `(c₂, c₃) = (1 / 3, 1)`, choosing
`(β₂₂, β₂₃, β₃₂, β₃₃) = (-11 / 3, 4 / 3, -1, 0)` yields `IsWOrderThree` for **every** pair
`(β₁₂, β₁₃)` and every `α : ℝ`. -/
theorem msrktase3Raw_one_third_one_isWOrderThree (α β₁₂ β₁₃ : ℝ) :
    (msrktase3Raw (1 / 3) 1 α β₁₂ β₁₃ (-11 / 3) (4 / 3) (-1) 0).toSinglyWTableau.IsWOrderThree := by
  rw [msrktase3Raw_isWOrderThree_iff_evalDot3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  simp only [evalDot3, rowDot3, actA3, actG3, actL3, msrktase3Raw_rk, msrktase3Raw_beta,
    msrktase3Raw_alpha, rkThreeStageOrderThree_weights, rkThreeStageOrderThree_matrix,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Degeneracy witness for `c₃ ≠ 1` in `msrktase3Raw_isWOrderThree_iff`: at `(c₂, c₃) = (1 / 2, 1)`
(where `c₂ ≠ 0`, `c₃ ≠ 0`, `c₂ ≠ c₃`, `c₂ ≠ 2 / 3`, and `rk3WeightOneNumer (1 / 2) 1 = 1 / 2 ≠ 0`)
and `α = 1`, `(β₁₂, β₁₃, β₂₂, β₂₃, β₃₂, β₃₃) = (-18, 9, 0, -3 / 4, 0, 0)` satisfies
`IsWOrderThree` while `β₃₃ = 0 ≠ -1 / 2 = msrktase3Beta33 0`. -/
theorem msrktase3Raw_one_half_one_not_unique :
    rk3WeightOneNumer (1 / 2) 1 ≠ 0 ∧
      (msrktase3Raw (1 / 2) 1 1 (-18) 9 0 (-3 / 4) 0 0).toSinglyWTableau.IsWOrderThree ∧
      (0 : ℝ) ≠ msrktase3Beta33 0 := by
  refine ⟨by norm_num [rk3WeightOneNumer], ?_, by norm_num [msrktase3Beta33]⟩
  rw [msrktase3Raw_isWOrderThree_iff_evalDot3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]; norm_num [evalDot3, rowDot3, actA3, actG3, actL3]

/-- Imposing `β₃₂ = β₂₂ = msrktase3Beta12 c₂ c₃ β₂₂ β₃₂` under `c₂ ≠ 0`,
`c₃ ≠ 0`, `c₂ ≠ c₃`, and `rk3WeightOneNumer c₂ c₃ ≠ 0` uniquely forces `β₂₂ = -3` and
`β₃₂ = -3`. -/
theorem msrktase3Beta12_eq_iff {c₂ c₃ β₂₂ β₃₂ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    (β₃₂ = β₂₂ ∧ β₂₂ = msrktase3Beta12 c₂ c₃ β₂₂ β₃₂) ↔ β₂₂ = -3 ∧ β₃₂ = -3 := by
  have hsub : c₂ - c₃ ≠ 0 := sub_ne_zero.mpr h23
  have hden : (c₂ - c₃) * rk3WeightOneNumer c₂ c₃ ≠ 0 := mul_ne_zero hsub hb₁
  refine ⟨fun ⟨h32, h12⟩ ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · rw [h32, msrktase3Beta12, eq_div_iff hden, rk3WeightOneNumer] at h12
    have hfac : 6 * c₂ * c₃ * (c₂ - c₃) * (β₂₂ + 3) = 0 := by linear_combination h12
    have h0 : β₂₂ + 3 = 0 := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₂) hc₃) hsub)
    have hb2 : β₂₂ = -3 := by linarith
    exact ⟨hb2, h32.trans hb2⟩
  · rw [h2, h3]; refine ⟨rfl, ?_⟩; rw [msrktase3Beta12, eq_div_iff hden, rk3WeightOneNumer]; ring

/-- At `β₂₂ = -3` and `β₃₂ = -3`, every row of `(msrktase3Family c₂ c₃ α (-3) (-3)).beta` equals
the canonical Singly-TASE vector `canonicalSinglyTaseBeta 3 = ![3, -3, 1]`. -/
theorem msrktase3Family_beta_neg_three {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) (α : ℝ) (i : Fin 3) :
    (msrktase3Family c₂ c₃ α (-3) (-3)).beta i = canonicalSinglyTaseBeta 3 := by
  have hsub : c₂ - c₃ ≠ 0 := sub_ne_zero.mpr h23
  have hb12 : msrktase3Beta12 c₂ c₃ (-3) (-3) = -3 :=
    ((msrktase3Beta12_eq_iff hc₂ hc₃ h23 hb₁).mpr ⟨rfl, rfl⟩).2.symm
  have hb13 : msrktase3Beta13 c₂ c₃ (-3) (-3) = 1 := by
    rw [msrktase3Beta13, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hsub) hb₁),
      rk3WeightOneNumer]; ring
  ext l; fin_cases i <;> fin_cases l <;>
    norm_num [msrktase3Family, hb12, hb13, msrktase3Beta23, msrktase3Beta33,
      canonicalSinglyTaseBeta_apply]

/-- Characterization of stage-independent Singly-RKTASE schemes inside `msrktase3Family`: under
`c₂ ≠ 0`, `c₃ ≠ 0`, `c₂ ≠ c₃`, and `rk3WeightOneNumer c₂ c₃ ≠ 0`,
`(msrktase3Family c₂ c₃ α β₂₂ β₃₂).IsSinglyRKTase` holds iff `β₂₂ = -3` and `β₃₂ = -3`. -/
theorem msrktase3Family_isSinglyRKTase_iff {c₂ c₃ α β₂₂ β₃₂ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).IsSinglyRKTase ↔ β₂₂ = -3 ∧ β₃₂ = -3 := by
  rw [ModifiedSinglyRKTaseTableau.isSinglyRKTase_iff]
  refine ⟨fun hS ↦ (msrktase3Beta12_eq_iff hc₂ hc₃ h23 hb₁).mp ⟨?_, ?_⟩,
    fun ⟨h2, h3⟩ i₁ i₂ l ↦ ?_⟩
  · simpa [msrktase3Family] using hS 2 1 1
  · simpa [msrktase3Family] using hS 1 0 1
  · rw [h2, h3, congrFun (msrktase3Family_beta_neg_three hc₂ hc₃ h23 hb₁ α i₁) l,
      congrFun (msrktase3Family_beta_neg_three hc₂ hc₃ h23 hb₁ α i₂) l]

end MSRKTASE3Family

/-! ### 3. Automatic Order-4 Identities and Error Residuals $C_{41}$–$C_{47}$ -/

namespace SinglyWTableau

section OrderFourErrorCoeffs
variable {sHat : ℕ}

/-- Fourth-order tall-RK error coefficient `C_{41} = b̂ᵀ Â^2 ĉ - 1 / 24`. -/
noncomputable def errorCoeffC41 (W : SinglyWTableau sHat) : ℝ :=
  dotProduct W.bHat ((W.aHat ^ 2) *ᵥ W.cHat) - 1 / 24

/-- Fourth-order mixed-RK error coefficient `C_{42} = (8 b̂ᵀ ((Â ĉ) * ĉ) - 1) / 24`. -/
noncomputable def errorCoeffC42 (W : SinglyWTableau sHat) : ℝ :=
  (8 * dotProduct W.bHat ((W.aHat *ᵥ W.cHat) * W.cHat) - 1) / 24

/-- Fourth-order branched-RK error coefficient `C_{43} = (12 b̂ᵀ Â ĉ^2 - 1) / 24`. -/
noncomputable def errorCoeffC43 (W : SinglyWTableau sHat) : ℝ :=
  (12 * dotProduct W.bHat (W.aHat *ᵥ (W.cHat ^ 2)) - 1) / 24

/-- Fourth-order bushy-RK error coefficient `C_{44} = (4 b̂ᵀ ĉ^3 - 1) / 24`. -/
noncomputable def errorCoeffC44 (W : SinglyWTableau sHat) : ℝ :=
  (4 * dotProduct W.bHat (W.cHat ^ 3) - 1) / 24

/-- Fourth-order `W`-method error coefficient `C_{45} = b̂ᵀ Â Γ^2 1`. -/
def errorCoeffC45 (W : SinglyWTableau sHat) : ℝ :=
  dotProduct W.bHat ((W.aHat * W.gammaMat ^ 2) *ᵥ 1)

/-- Fourth-order `W`-method error coefficient `C_{46} = b̂ᵀ Γ^2 ĉ`. -/
def errorCoeffC46 (W : SinglyWTableau sHat) : ℝ := dotProduct W.bHat ((W.gammaMat ^ 2) *ᵥ W.cHat)

/-- Fourth-order tall-`Γ` error coefficient `C_{47} = b̂ᵀ Γ^3 1`. -/
def errorCoeffC47 (W : SinglyWTableau sHat) : ℝ := dotProduct W.bHat ((W.gammaMat ^ 3) *ᵥ 1)

/-- Euclidean 2-norm `C_4 = √(C_{41}^2 + ⋯ + C_{47}^2)` of the seven non-vanishing fourth-order
local error coefficients. -/
noncomputable def errorNormC4 (W : SinglyWTableau sHat) : ℝ :=
  Real.sqrt (W.errorCoeffC41 ^ 2 + W.errorCoeffC42 ^ 2 + W.errorCoeffC43 ^ 2 +
    W.errorCoeffC44 ^ 2 + W.errorCoeffC45 ^ 2 + W.errorCoeffC46 ^ 2 + W.errorCoeffC47 ^ 2)

end OrderFourErrorCoeffs
end SinglyWTableau

section OrderFourResiduals

/-- Automatic order-4 identity `b̂ᵀ ((Â * Γ * Â) *ᵥ 1) = 0` on `msrktase3Family`. -/
theorem msrktase3Family_dotProduct_aHat_gamma_aHat_one {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    let W := (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau
    dotProduct W.bHat ((W.aHat * W.gammaMat * W.aHat) *ᵥ 1) = 0 := by
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  have hc := M.toSinglyWTableau_cHat_stageSubIndex (rkThreeStageOrderThree_isExplicit c₂ c₃)
    (rkThreeStageOrderThree_isNodeConsistent c₂ c₃) (msrktase3Family_isNormalizedBeta _ _ _ _ _)
  dsimp only; rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← M.toSinglyWTableau_isExplicitSinglyW.cHat_eq_aHat_mulVec_one,
    msrktase3Family_aHat_mulVec_gamma_of_blockConst h23 hb₁ hc, dotProduct_zero]

/-- Automatic order-4 identity `b̂ᵀ ((Â ^ 2 * Γ) *ᵥ 1) = 0` on `msrktase3Family`. -/
theorem msrktase3Family_dotProduct_aHat_sq_gamma_one {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    let W := (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau
    dotProduct W.bHat ((W.aHat ^ 2 * W.gammaMat) *ᵥ 1) = 0 := by
  dsimp only; rw [sq, mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    msrktase3Family_aHat_mulVec_gamma_of_blockConst h23 hb₁ (fun _ _ ↦ rfl), Matrix.mulVec_zero,
    dotProduct_zero]

/-- Automatic order-4 identity `b̂ᵀ ((Γ * Â ^ 2) *ᵥ 1) = 0` on `msrktase3Family`. -/
theorem msrktase3Family_dotProduct_gamma_aHat_sq_one {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    let W := (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau
    dotProduct W.bHat ((W.gammaMat * W.aHat ^ 2) *ᵥ 1) = 0 := by
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂; have hrk := rkThreeStageOrderThree_isExplicit c₂ c₃
  dsimp only; rw [sq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact msrktase3Family_dotProduct_gamma_of_blockConst h23 hb₁
    (aHat_mulVec_eq_actA3 (M := M) hrk (aHat_mulVec_eq_actA3 (M := M) hrk (fun _ _ ↦ rfl)))

/-- Automatic order-4 identity `b̂ᵀ ((Γ * Â * Γ) *ᵥ 1) = 0` on `msrktase3Family`. -/
theorem msrktase3Family_dotProduct_gamma_aHat_gamma_one {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    let W := (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau
    dotProduct W.bHat ((W.gammaMat * W.aHat * W.gammaMat) *ᵥ 1) = 0 := by
  dsimp only; rw [mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    msrktase3Family_aHat_mulVec_gamma_of_blockConst h23 hb₁ (fun _ _ ↦ rfl), Matrix.mulVec_zero,
    dotProduct_zero]

/-- Automatic order-4 identity `b̂ᵀ (Γ *ᵥ (ĉ ^ 2)) = 0` on `msrktase3Family`. -/
theorem msrktase3Family_dotProduct_gamma_cHat_sq {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    let W := (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau
    dotProduct W.bHat (W.gammaMat *ᵥ (W.cHat ^ 2)) = 0 := by
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  have hc := M.toSinglyWTableau_cHat_stageSubIndex (rkThreeStageOrderThree_isExplicit c₂ c₃)
    (rkThreeStageOrderThree_isNodeConsistent c₂ c₃) (msrktase3Family_isNormalizedBeta _ _ _ _ _)
  exact msrktase3Family_dotProduct_gamma_of_blockConst h23 hb₁ fun j l ↦ by rw [Pi.pow_apply, hc]

/-- Automatic order-4 identity `b̂ᵀ (((Â * Γ) *ᵥ 1) * ĉ) = 0` on `msrktase3Family`. -/
theorem msrktase3Family_dotProduct_aHat_gamma_one_mul_cHat {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    let W := (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau
    dotProduct W.bHat (((W.aHat * W.gammaMat) *ᵥ 1) * W.cHat) = 0 := by
  dsimp only; rw [← Matrix.mulVec_mulVec,
    msrktase3Family_aHat_mulVec_gamma_of_blockConst h23 hb₁ (fun _ _ ↦ rfl), zero_mul,
    dotProduct_zero]

/-- Closed-form formula `C_{41} = -1 / 24`. -/
theorem msrktase3Family_errorCoeffC41 (c₂ c₃ α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC41 = -1 / 24 := by
  rw [SinglyWTableau.errorCoeffC41,
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).dotProduct_toSinglyWTableau_bHat_aHat_sq_cHat
      (rkThreeStageOrderThree_isExplicit c₂ c₃) (rkThreeStageOrderThree_isNodeConsistent c₂ c₃)
      (msrktase3Family_isNormalizedBeta _ _ _ _ _)]
  simp only [Fin.sum_univ_three, msrktase3Family_rk, rkThreeStageOrderThree_matrix,
    rkThreeStageOrderThree_nodes, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Closed-form formula `C_{42} = (4 c₃ - 3) / 72`. -/
theorem msrktase3Family_errorCoeffC42 {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3) (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC42 = (4 * c₃ - 3) / 72 := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  have h3c2 : 3 * c₂ - 2 ≠ 0 := fun h ↦ hc₂_two_thirds (by linarith)
  rw [SinglyWTableau.errorCoeffC42,
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).dotProduct_toSinglyWTableau_bHat_aHat_cHat_mul_cHat
      (rkThreeStageOrderThree_isExplicit c₂ c₃) (rkThreeStageOrderThree_isNodeConsistent c₂ c₃)
      (msrktase3Family_isNormalizedBeta _ _ _ _ _)]
  simp only [Fin.sum_univ_three, msrktase3Family_rk, rkThreeStageOrderThree_weights,
    rkThreeStageOrderThree_matrix, rkThreeStageOrderThree_nodes, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp; ring

/-- Closed-form formula `C_{43} = (2 c₂ - 1) / 24`. -/
theorem msrktase3Family_errorCoeffC43 {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3) (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC43 = (2 * c₂ - 1) / 24 := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  have h3c2 : 3 * c₂ - 2 ≠ 0 := fun h ↦ hc₂_two_thirds (by linarith)
  rw [SinglyWTableau.errorCoeffC43,
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).dotProduct_toSinglyWTableau_bHat_aHat_cHat_sq
      (rkThreeStageOrderThree_isExplicit c₂ c₃) (rkThreeStageOrderThree_isNodeConsistent c₂ c₃)
      (msrktase3Family_isNormalizedBeta _ _ _ _ _)]
  simp only [Fin.sum_univ_three, msrktase3Family_rk, rkThreeStageOrderThree_weights,
    rkThreeStageOrderThree_matrix, rkThreeStageOrderThree_nodes, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp; ring

/-- Closed-form formula `C_{44} = (2 (c₂ (2 - 3 c₃) + 2 c₃) - 3) / 72`. -/
theorem msrktase3Family_errorCoeffC44 {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC44 =
      (2 * (c₂ * (2 - 3 * c₃) + 2 * c₃) - 3) / 72 := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  rw [SinglyWTableau.errorCoeffC44,
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).dotProduct_toSinglyWTableau_bHat_cHat_pow
      (rkThreeStageOrderThree_isExplicit c₂ c₃) (rkThreeStageOrderThree_isNodeConsistent c₂ c₃)
      (msrktase3Family_isNormalizedBeta _ _ _ _ _) 3]
  simp only [Fin.sum_univ_three, msrktase3Family_rk, rkThreeStageOrderThree_weights,
    rkThreeStageOrderThree_nodes, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; field_simp; ring

private lemma actG3_two_one (M : ModifiedSinglyRKTaseTableau 3 3) :
    actG3 M (actG3 M fun _ _ ↦ 1) = fun _ l ↦ M.alpha ^ 2 * (![1, 3, 6] : Fin 3 → ℝ) l := by
  ext i l; fin_cases l <;> simp [actG3, actL3] <;> ring

private lemma actG3_three_one (M : ModifiedSinglyRKTaseTableau 3 3) :
    actG3 M (actG3 M (actG3 M fun _ _ ↦ 1)) =
      fun _ l ↦ M.alpha ^ 3 * (![1, 4, 10] : Fin 3 → ℝ) l := by
  rw [actG3_two_one]; ext i l; fin_cases l <;> simp [actG3, actL3] <;> ring

private lemma msrktase3Beta12_eq_sub {c₂ c₃ : ℝ} (h23 : c₂ ≠ c₃)
    (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) (β₂₂ β₃₂ : ℝ) :
    msrktase3Beta12 c₂ c₃ β₂₂ β₃₂ = -1 - 2 * msrktase3Beta13 c₂ c₃ β₂₂ β₃₂ := by
  have hsub := sub_ne_zero.mpr h23
  rw [msrktase3Beta12, msrktase3Beta13]; field_simp; rw [rk3WeightOneNumer]; ring

private lemma evalDot3_actA3_msrktase3Family (c₂ c₃ α β₂₂ β₃₂ : ℝ) (V : Fin 3 → Fin 3 → ℝ) :
    evalDot3 (msrktase3Family c₂ c₃ α β₂₂ β₃₂)
        (actA3 (msrktase3Family c₂ c₃ α β₂₂ β₃₂) V) =
      (rkThreeStageOrderThree c₂ c₃).weights 1 *
          (c₂ * rowDot3 (msrktase3Family c₂ c₃ α β₂₂ β₃₂) V 0) +
        (rkThreeStageOrderThree c₂ c₃).weights 2 *
          ((rkThreeStageOrderThree c₂ c₃).matrix 2 0 *
              rowDot3 (msrktase3Family c₂ c₃ α β₂₂ β₃₂) V 0 +
            (rkThreeStageOrderThree c₂ c₃).matrix 2 1 *
              rowDot3 (msrktase3Family c₂ c₃ α β₂₂ β₃₂) V 1) := by
  simp only [evalDot3, rowDot3, actA3, msrktase3Family, msrktase3Raw_rk, msrktase3Raw_beta,
    rkThreeStageOrderThree_matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Closed-form formula for `C_{45} = b̂ᵀ Â Γ^2 1`. -/
theorem msrktase3Family_errorCoeffC45 {c₂ c₃ α β₂₂ β₃₂ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC45 =
      α ^ 2 *
        (-2 * β₂₂ + 6 * c₃ * (3 + β₂₂) - 3 * c₃ ^ 2 * (3 + β₂₂) + 2 * β₃₂ +
          9 * c₂ ^ 2 * (3 + β₃₂) - 3 * c₂ * (6 - β₂₂ + 2 * c₃ * (3 + β₂₂) + 3 * β₃₂)) /
        (12 * (c₂ - c₃) * rk3WeightOneNumer c₂ c₃) := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  have h3c2 : 3 * c₂ - 2 ≠ 0 := fun h ↦ hc₂_two_thirds (by linarith)
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  rw [SinglyWTableau.errorCoeffC45, sq, ← mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_bHat_eq_evalDot3 M (aHat_mulVec_eq_actA3 (M := M)
      (rkThreeStageOrderThree_isExplicit c₂ c₃) (gammaMat_mulVec_eq_actG3 M
        (gammaMat_mulVec_eq_actG3 M (fun _ _ ↦ Pi.one_apply _)))), actG3_two_one]
  dsimp only [M]; rw [evalDot3_actA3_msrktase3Family]
  simp only [rowDot3, msrktase3Family, msrktase3Raw_beta, msrktase3Raw_alpha,
    rkThreeStageOrderThree_weights, rkThreeStageOrderThree_matrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, msrktase3Beta12_eq_sub h23 hb₁,
    msrktase3Beta13, msrktase3Beta23]; field_simp; rw [rk3WeightOneNumer]; ring

/-- Closed-form formula for `C_{46} = b̂ᵀ Γ^2 ĉ`. -/
theorem msrktase3Family_errorCoeffC46 {c₂ c₃ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC46 =
      α ^ 2 * (-2 * β₂₂ + 3 * c₃ * (3 + β₂₂) + 2 * β₃₂ - 3 * c₂ * (3 + β₃₂)) /
        (12 * (c₂ - c₃)) := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  have hc := M.toSinglyWTableau_cHat_stageSubIndex (rkThreeStageOrderThree_isExplicit c₂ c₃)
    (rkThreeStageOrderThree_isNodeConsistent c₂ c₃) (msrktase3Family_isNormalizedBeta _ _ _ _ _)
  rw [SinglyWTableau.errorCoeffC46, sq, ← Matrix.mulVec_mulVec,
    dotProduct_bHat_eq_evalDot3 M (gammaMat_mulVec_eq_actG3 M (gammaMat_mulVec_eq_actG3 M hc))]
  simp only [M, msrktase3Family, evalDot3, rowDot3, actG3, actL3, msrktase3Raw_rk,
    msrktase3Raw_beta, msrktase3Raw_alpha, rkThreeStageOrderThree_weights,
    rkThreeStageOrderThree_nodes, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, msrktase3Beta23, msrktase3Beta33]; field_simp; ring

/-- Closed-form formula `C_{47} = b̂ᵀ Γ^3 1 = α^3`. -/
theorem msrktase3Family_errorCoeffC47 {c₂ c₃ α β₂₂ β₃₂ : ℝ} (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (h23 : c₂ ≠ c₃) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) :
    (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC47 = α ^ 3 := by
  have hsub1 := sub_ne_zero.mpr h23; have hsub2 := sub_ne_zero.mpr h23.symm
  let M := msrktase3Family c₂ c₃ α β₂₂ β₃₂
  rw [SinglyWTableau.errorCoeffC47, pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_bHat_eq_evalDot3 M (gammaMat_mulVec_eq_actG3 M
      (gammaMat_mulVec_eq_actG3 M (gammaMat_mulVec_eq_actG3 M (fun _ _ ↦ Pi.one_apply _)))),
    actG3_three_one]
  dsimp only [M]; rw [evalDot3, msrktase3Family_rk, rkThreeStageOrderThree_weights_zero hc₂ hc₃ h23]
  simp only [rowDot3, msrktase3Family, msrktase3Raw_beta, msrktase3Raw_alpha,
    rkThreeStageOrderThree_weights, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, msrktase3Beta12_eq_sub h23 hb₁, msrktase3Beta13, msrktase3Beta23,
    msrktase3Beta33]; field_simp; rw [rk3WeightOneNumer]; ring

/-- Singly-RKTASE3 recovery from `C_{45} = 0` and `C_{46} = 0`: under `c₂ ≠ 0`,
`c₃ ≠ 0`, `c₂ ≠ c₃`, `c₂ ≠ 2 / 3`, `c₃ ≠ 1`, `rk3WeightOneNumer c₂ c₃ ≠ 0`, and `α ≠ 0`,
both `C_{45}` and `C_{46}` vanish if and only if `β₂₂ = -3` and `β₃₂ = -3` (independent of
`c₂, c₃`). -/
theorem msrktase3Family_c45_c46_eq_zero_iff {c₂ c₃ α β₂₂ β₃₂ : ℝ}
    (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (h23 : c₂ ≠ c₃) (hc₂_two_thirds : c₂ ≠ 2 / 3)
    (hc₃_one : c₃ ≠ 1) (hb₁ : rk3WeightOneNumer c₂ c₃ ≠ 0) (hα : α ≠ 0) :
    ((msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC45 = 0 ∧
      (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC46 = 0) ↔
      β₂₂ = -3 ∧ β₃₂ = -3 := by
  have hsub := sub_ne_zero.mpr h23; have hc3m1 := sub_ne_zero.mpr hc₃_one
  have h3c2 : 3 * c₂ - 2 ≠ 0 := fun h ↦ hc₂_two_thirds (by linarith)
  have hα2 := pow_ne_zero 2 hα
  rw [msrktase3Family_errorCoeffC45 hc₂ hc₃ h23 hc₂_two_thirds hb₁,
    msrktase3Family_errorCoeffC46 hc₂ hc₃ h23, div_eq_zero_iff, div_eq_zero_iff,
    or_iff_left (mul_ne_zero (mul_ne_zero (by norm_num) hsub) hb₁),
    or_iff_left (mul_ne_zero (by norm_num) hsub), mul_eq_zero, mul_eq_zero,
    or_iff_right hα2, or_iff_right hα2]
  refine ⟨fun ⟨he45, he46⟩ ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · have hdet : -3 * (c₂ - c₃) * (3 * c₂ - 2) * (c₃ - 1) ≠ 0 := by simp [hsub, h3c2, hc3m1]
    have hb2 : -3 * (c₂ - c₃) * (3 * c₂ - 2) * (c₃ - 1) * (β₂₂ + 3) = 0 := by
      linear_combination (2 - 3 * c₂) * he45 - (9 * c₂ ^ 2 - 9 * c₂ + 2) * he46
    have hb3 : -3 * (c₂ - c₃) * (3 * c₂ - 2) * (c₃ - 1) * (β₃₂ + 3) = 0 := by
      linear_combination
        (-6 * c₂ * c₃ + 3 * c₂ - 3 * c₃ ^ 2 + 6 * c₃ - 2) * he46 - (3 * c₃ - 2) * he45
    exact ⟨by linarith [(mul_eq_zero.mp hb2).resolve_left hdet],
      by linarith [(mul_eq_zero.mp hb3).resolve_left hdet]⟩
  · rw [h2, h3]; exact ⟨by ring, by ring⟩

/-- Necessity witness for `c₃ ≠ 1` in `msrktase3Family_c45_c46_eq_zero_iff`: at
`(c₂, c₃, α) = (1 / 2, 1, 1)` (where `rk3WeightOneNumer (1 / 2) 1 ≠ 0`), choosing
`(β₂₂, β₃₂) = (-4, -1) ≠ (-3, -3)` makes both `C_{45} = 0` and `C_{46} = 0` without recovering
a stage-independent Singly-RKTASE scheme. -/
theorem msrktase3Family_one_half_one_c45_c46_zero :
    let M := msrktase3Family (1 / 2) 1 1 (-4) (-1)
    M.toSinglyWTableau.errorCoeffC45 = 0 ∧ M.toSinglyWTableau.errorCoeffC46 = 0 ∧
      ¬ M.IsSinglyRKTase := by
  dsimp only; rw [msrktase3Family_errorCoeffC45 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [rk3WeightOneNumer]),
    msrktase3Family_errorCoeffC46 (by norm_num) (by norm_num) (by norm_num),
    msrktase3Family_isSinglyRKTase_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [rk3WeightOneNumer])]
  norm_num [rk3WeightOneNumer]

/-- Non-vanishing of `C_{41} = -1 / 24 ≠ 0`, confirming that the four parameter-independent
fourth-order residuals `(C_{41}, C_{42}, C_{43}, C_{44})` cannot vanish simultaneously. -/
theorem msrktase3Family_not_c41_to_c44_zero (c₂ c₃ α β₂₂ β₃₂ : ℝ) :
    ¬ ((msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC41 = 0 ∧
        (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC42 = 0 ∧
        (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC43 = 0 ∧
        (msrktase3Family c₂ c₃ α β₂₂ β₃₂).toSinglyWTableau.errorCoeffC44 = 0) := by
  rintro ⟨h1, _⟩; rw [msrktase3Family_errorCoeffC41] at h1; norm_num at h1

/-- At `(c₂, c₃) = (1 / 2, 3 / 4)`, the Euclidean 2-norm of `(C_{41}, C_{42}, C_{43}, C_{44})`
equals `√145 / 288` and lies within `10⁻⁶` of `0.041811`. -/
theorem msrktase3Family_half_three_quarters_c41_to_c44_norm (α β₂₂ β₃₂ : ℝ) :
    let W := (msrktase3Family (1 / 2) (3 / 4) α β₂₂ β₃₂).toSinglyWTableau
    Real.sqrt (W.errorCoeffC41 ^ 2 + W.errorCoeffC42 ^ 2 +
          W.errorCoeffC43 ^ 2 + W.errorCoeffC44 ^ 2) = Real.sqrt 145 / 288 ∧
      |Real.sqrt 145 / 288 - 41811 / 1000000| < 1 / 1000000 := by
  dsimp only; rw [msrktase3Family_errorCoeffC41,
    msrktase3Family_errorCoeffC42 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    msrktase3Family_errorCoeffC43 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    msrktase3Family_errorCoeffC44 (by norm_num) (by norm_num) (by norm_num)]
  have hlo : 12041594 / 1000000 < Real.sqrt 145 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 145 < 12041595 / 1000000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, by rw [abs_lt]; constructor <;> linarith⟩
  rw [show (-1 / 24 : ℝ) ^ 2 + ((4 * (3 / 4) - 3) / 72) ^ 2 + ((2 * (1 / 2) - 1) / 24) ^ 2 +
      ((2 * (1 / 2 * (2 - 3 * (3 / 4)) + 2 * (3 / 4)) - 3) / 72) ^ 2 = 145 / 288 ^ 2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Displayed Runge–Kutta norm identity at `(c₂, c₃) = (1 / 2, 3 / 4)`. -/
theorem rkThreeStageOrderThree_half_three_quarters_norm :
    let T := rkThreeStageOrderThree (1 / 2) (3 / 4)
    Real.sqrt
        ((24 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            T.weights i * T.matrix i j * T.matrix j k * T.nodes k) - 1) ^ 2 +
          (12 * (∑ i : Fin 3, ∑ j : Fin 3, T.weights i * T.matrix i j * T.nodes j ^ 2) - 1) ^ 2 +
          (8 * (∑ i : Fin 3, ∑ j : Fin 3,
            T.weights i * T.matrix i j * T.nodes j * T.nodes i) - 1) ^ 2 +
          (4 * (∑ i : Fin 3, T.weights i * T.nodes i ^ 3) - 1) ^ 2) / 24 =
      Real.sqrt 145 / 288 := by
  have hsq : ∀ x : ℝ, x = 145 / 144 → Real.sqrt x / 24 = Real.sqrt 145 / 288 := by
    rintro _ rfl; rw [Real.sqrt_div (by norm_num), show (144 : ℝ) = 12 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  apply hsq; simp only [Fin.sum_univ_three, rkThreeStageOrderThree_weights,
    rkThreeStageOrderThree_matrix, rkThreeStageOrderThree_nodes, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- At `(c₂, c₃) = (1 / 2, 3 / 4)`, `C_4^2 = 145 / 288^2 + C_{45}^2 + C_{46}^2 + C_{47}^2`, so
minimizing `C_4` is equivalent to minimizing `C_{45}^2 + C_{46}^2 + C_{47}^2`. -/
theorem msrktase3Family_half_three_quarters_errorNormC4_sq (α β₂₂ β₃₂ : ℝ) :
    let W := (msrktase3Family (1 / 2) (3 / 4) α β₂₂ β₃₂).toSinglyWTableau
    W.errorNormC4 ^ 2 =
      145 / 288 ^ 2 + W.errorCoeffC45 ^ 2 + W.errorCoeffC46 ^ 2 + W.errorCoeffC47 ^ 2 := by
  dsimp only; rw [SinglyWTableau.errorNormC4, Real.sq_sqrt (by positivity),
    msrktase3Family_errorCoeffC41,
    msrktase3Family_errorCoeffC42 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    msrktase3Family_errorCoeffC43 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    msrktase3Family_errorCoeffC44 (by norm_num) (by norm_num) (by norm_num)]; ring

end OrderFourResiduals

/-! ### 4. Asymptotic Limit $\hat R(\infty)$, Rosenbrock Norm $D_4$, and Table 3 Methods -/

section OptAndTable3

/-- Three-parameter `(s = 3, r = 3)` MSRKTASE subfamily at `(c₂, c₃) = (1 / 2, 3 / 4)`
parameterized by `(α, β₂₂, β₃₂)`. -/
noncomputable def msrktase3Opt (α β₂₂ β₃₂ : ℝ) : ModifiedSinglyRKTaseTableau 3 3 :=
  msrktase3Family (1 / 2) (3 / 4) α β₂₂ β₃₂

/-- TASE parameter `α` of `msrktase3Opt α β₂₂ β₃₂`. -/
@[simp] theorem msrktase3Opt_alpha (α β₂₂ β₃₂ : ℝ) : (msrktase3Opt α β₂₂ β₃₂).alpha = α := rfl

/-- Coefficient `a₀ = -(-3 + β₂₂)(-3 + β₃₂)(33 + 3 β₂₂ + 4 β₃₂)` in `R̂(∞)`. -/
def msrktase3A0 (β₂₂ β₃₂ : ℝ) : ℝ := -(-3 + β₂₂) * (-3 + β₃₂) * (33 + 3 * β₂₂ + 4 * β₃₂)

/-- Linear-in-`α` coefficient `a₁ = -6(-45 + 12 β₂₂ + β₂₂^2)` in `R̂(∞)`. -/
def msrktase3A1 (β₂₂ : ℝ) : ℝ := -6 * (-45 + 12 * β₂₂ + β₂₂ ^ 2)

/-- `msrktase3Opt α β₂₂ β₃₂` is well-formed whenever `0 < α`. -/
theorem msrktase3Opt_isWellFormed {α : ℝ} (hα : 0 < α) (β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).IsWellFormed := msrktase3Family_isWellFormed hα

/-- Every row of `(msrktase3Opt α β₂₂ β₃₂).beta` sums to `1`. -/
theorem msrktase3Opt_isNormalizedBeta (α β₂₂ β₃₂ : ℝ) : (msrktase3Opt α β₂₂ β₃₂).IsNormalizedBeta :=
  msrktase3Family_isNormalizedBeta (1 / 2) (3 / 4) α β₂₂ β₃₂

/-- `msrktase3Opt α β₂₂ β₃₂` satisfies all algebraic order-3 $W$-method conditions. -/
theorem msrktase3Opt_isWOrderThree (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.IsWOrderThree :=
  msrktase3Family_isWOrderThree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [rk3WeightOneNumer])

/-- `msrktase3Opt α β₂₂ β₃₂` satisfies all exact-Jacobian third-order Rosenbrock conditions
(`IsRosenbrockOrderThree`). -/
theorem msrktase3Opt_isRosenbrockOrderThree (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.IsRosenbrockOrderThree :=
  (msrktase3Opt_isWOrderThree α β₂₂ β₃₂).isRosenbrockOrderThree
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau_isExplicitSinglyW

private def actN3Pow (M : ModifiedSinglyRKTaseTableau 3 3) : ℕ → Fin 3 → Fin 3 → ℝ
  | 0 => fun _ _ ↦ 1
  | k + 1 => actN3 M (actN3Pow M k)

private lemma nilpotentPart_pow_mulVec_one_eq_actN3Pow {M : ModifiedSinglyRKTaseTableau 3 3}
    (hrk : M.rk.IsExplicit) (k : ℕ) (i l : Fin 3) :
    ((M.toSinglyWTableau.nilpotentPart ^ k) *ᵥ 1) (stageSubIndex i l) = actN3Pow M k i l := by
  induction k generalizing i l with
  | zero => simp [actN3Pow]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]; exact nilpotentPart_mulVec_eq_actN3 hrk ih i l

/-- Closed-form nilpotent moments `b̂ᵀ (N^k *ᵥ 1)` (`k : ℕ`, vanishing for `k ≥ 9`) on
`msrktase3Opt α β₂₂ β₃₂`. -/
noncomputable def msrktase3OptNilpotentMoment (α β₂₂ β₃₂ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2 - α
  | 2 => α ^ 2 - α + 1 / 6
  | 3 => -α ^ 2 * β₂₂ / 8 + 9 * α ^ 2 / 8 - α / 2
  | 4 => α ^ 3 * β₂₂ / 8 - 5 * α ^ 3 / 8 + α ^ 2 * β₂₂ / 24 + α ^ 2 * β₃₂ / 12 + 11 * α ^ 2 / 8
  | 5 => -α ^ 4 * β₂₂ ^ 2 / 16 - α ^ 4 * β₂₂ / 2 - 7 * α ^ 4 / 16 - α ^ 3 * β₂₂ / 12 -
      α ^ 3 * β₃₂ / 6 - 23 * α ^ 3 / 12
  | 6 => -α ^ 4 * β₂₂ ^ 2 / 16 - 5 * α ^ 4 * β₂₂ * β₃₂ / 48 - 9 * α ^ 4 * β₂₂ / 16 -
      α ^ 4 * β₃₂ ^ 2 / 12 - 9 * α ^ 4 * β₃₂ / 16 - α ^ 4 / 8
  | 7 => α ^ 5 * β₂₂ ^ 2 / 16 + 5 * α ^ 5 * β₂₂ * β₃₂ / 48 + 29 * α ^ 5 * β₂₂ / 48 +
      α ^ 5 * β₃₂ ^ 2 / 12 + 31 * α ^ 5 * β₃₂ / 48 + α ^ 5
  | 8 => α ^ 6 * β₂₂ ^ 2 * β₃₂ / 32 + α ^ 6 * β₂₂ ^ 2 / 32 + α ^ 6 * β₂₂ * β₃₂ ^ 2 / 24 +
      α ^ 6 * β₂₂ * β₃₂ / 3 + 7 * α ^ 6 * β₂₂ / 24 + α ^ 6 * β₃₂ ^ 2 / 24 +
      29 * α ^ 6 * β₃₂ / 96 + 25 * α ^ 6 / 96
  | _ + 9 => 0

/-- Explicit formula for `msrktase3OptNilpotentMoment α β₂₂ β₃₂ k`. -/
theorem msrktase3OptNilpotentMoment_apply (α β₂₂ β₃₂ : ℝ) (k : ℕ) :
    msrktase3OptNilpotentMoment α β₂₂ β₃₂ k = match k with
      | 0 => 1 | 1 => 1 / 2 - α | 2 => α ^ 2 - α + 1 / 6
      | 3 => -α ^ 2 * β₂₂ / 8 + 9 * α ^ 2 / 8 - α / 2
      | 4 => α ^ 3 * β₂₂ / 8 - 5 * α ^ 3 / 8 + α ^ 2 * β₂₂ / 24 + α ^ 2 * β₃₂ / 12 + 11 * α ^ 2 / 8
      | 5 => -α ^ 4 * β₂₂ ^ 2 / 16 - α ^ 4 * β₂₂ / 2 - 7 * α ^ 4 / 16 - α ^ 3 * β₂₂ / 12 -
          α ^ 3 * β₃₂ / 6 - 23 * α ^ 3 / 12
      | 6 => -α ^ 4 * β₂₂ ^ 2 / 16 - 5 * α ^ 4 * β₂₂ * β₃₂ / 48 - 9 * α ^ 4 * β₂₂ / 16 -
          α ^ 4 * β₃₂ ^ 2 / 12 - 9 * α ^ 4 * β₃₂ / 16 - α ^ 4 / 8
      | 7 => α ^ 5 * β₂₂ ^ 2 / 16 + 5 * α ^ 5 * β₂₂ * β₃₂ / 48 + 29 * α ^ 5 * β₂₂ / 48 +
          α ^ 5 * β₃₂ ^ 2 / 12 + 31 * α ^ 5 * β₃₂ / 48 + α ^ 5
      | 8 => α ^ 6 * β₂₂ ^ 2 * β₃₂ / 32 + α ^ 6 * β₂₂ ^ 2 / 32 + α ^ 6 * β₂₂ * β₃₂ ^ 2 / 24 +
          α ^ 6 * β₂₂ * β₃₂ / 3 + 7 * α ^ 6 * β₂₂ / 24 + α ^ 6 * β₃₂ ^ 2 / 24 +
          29 * α ^ 6 * β₃₂ / 96 + 25 * α ^ 6 / 96
      | _ + 9 => 0 := by rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

/-- Exact evaluation `b̂ᵀ (N^k *ᵥ 1) = msrktase3OptNilpotentMoment α β₂₂ β₃₂ k` for all `k : ℕ`. -/
theorem msrktase3Opt_dotProduct_nilpotentPart_pow (α β₂₂ β₃₂ : ℝ) (k : ℕ) :
    dotProduct (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.bHat
        (((msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.nilpotentPart ^ k) *ᵥ 1) =
      msrktase3OptNilpotentMoment α β₂₂ β₃₂ k := by
  let M := msrktase3Opt α β₂₂ β₃₂; have hrk := rkThreeStageOrderThree_isExplicit (1 / 2) (3 / 4)
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try
    rw [dotProduct_bHat_eq_evalDot3 M (nilpotentPart_pow_mulVec_one_eq_actN3Pow hrk _)]
    simp only [M, actN3Pow, evalDot3, rowDot3, actN3, actA3, actL3, msrktase3Opt, msrktase3Family,
      msrktase3Raw_rk, msrktase3Raw_beta, msrktase3Raw_alpha, rkThreeStageOrderThree_weights,
      rkThreeStageOrderThree_matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, msrktase3Beta12, msrktase3Beta13, msrktase3Beta23, msrktase3Beta33,
      rk3WeightOneNumer, msrktase3OptNilpotentMoment]; norm_num; ring
  change dotProduct M.toSinglyWTableau.bHat
      ((M.toSinglyWTableau.nilpotentPart ^ (k + 3 * 3)) *ᵥ 1) =
    msrktase3OptNilpotentMoment α β₂₂ β₃₂ (k + 9)
  rw [pow_add, M.toSinglyWTableau.nilpotentPart_pow_eq_zero M.toSinglyWTableau_isExplicitSinglyW,
    mul_zero]; simp [msrktase3OptNilpotentMoment]

/-- Degree-9 polynomial numerator of `R̂(z)` on `msrktase3Opt α β₂₂ β₃₂`. -/
noncomputable def msrktase3OptStabilityNumer (α β₂₂ β₃₂ : ℝ) (z : ℂ) : ℂ :=
  (1 - z * (α : ℂ)) ^ 9 + ∑ k ∈ Finset.range 9,
    z ^ (k + 1) * (1 - z * (α : ℂ)) ^ (8 - k) * ((msrktase3OptNilpotentMoment α β₂₂ β₃₂ k : ℝ) : ℂ)

/-- Explicit formula for `msrktase3OptStabilityNumer α β₂₂ β₃₂ z`. -/
theorem msrktase3OptStabilityNumer_def (α β₂₂ β₃₂ : ℝ) (z : ℂ) :
    msrktase3OptStabilityNumer α β₂₂ β₃₂ z = (1 - z * (α : ℂ)) ^ 9 + ∑ k ∈ Finset.range 9,
      z ^ (k + 1) * (1 - z * (α : ℂ)) ^ (8 - k) *
        ((msrktase3OptNilpotentMoment α β₂₂ β₃₂ k : ℝ) : ℂ) := rfl

/-- Closed-form rational stability function `R̂(z)` on `msrktase3Opt α β₂₂ β₃₂` away from
`1 - z α = 0`. -/
theorem msrktase3Opt_stabilityFunction (α β₂₂ β₃₂ : ℝ) {z : ℂ} (hz : 1 - z * (α : ℂ) ≠ 0) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.stabilityFunction z =
      msrktase3OptStabilityNumer α β₂₂ β₃₂ z / (1 - z * (α : ℂ)) ^ 9 := by
  let M := msrktase3Opt α β₂₂ β₃₂
  rw [M.toSinglyWTableau.stabilityFunction_eq_nilpotent_sum M.toSinglyWTableau_isExplicitSinglyW hz,
    msrktase3OptStabilityNumer]
  dsimp only [M]; simp_rw [msrktase3Opt_dotProduct_nilpotentPart_pow]; rfl

private lemma aHat_add_gammaMat_eq_smul_add_nilpotent {sHat : ℕ} (W : SinglyWTableau sHat) :
    W.aHat + W.gammaMat = W.alpha • (1 : Matrix (Fin sHat) (Fin sHat) ℝ) + W.nilpotentPart := by
  ext i j; simp only [Matrix.add_apply, W.gammaMat_apply, Matrix.smul_apply,
    W.nilpotentPart_apply, smul_eq_mul]; ring

/-- Asymptotic stability value `R̂(∞) = (a₀ + a₁ α - 288 α^2 + 96 α^3) / (96 α^3)` for `α ≠ 0`. -/
theorem msrktase3Opt_stabilityLimitInf {α : ℝ} (hα : α ≠ 0) (β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.stabilityLimitInf =
      (msrktase3A0 β₂₂ β₃₂ + msrktase3A1 β₂₂ * α - 288 * α ^ 2 + 96 * α ^ 3) / (96 * α ^ 3) := by
  let M := msrktase3Opt α β₂₂ β₃₂; let W := M.toSinglyWTableau
  have hW := M.toSinglyWTableau_isExplicitSinglyW; have hWα : W.alpha = α := rfl
  have hdet : (W.aHat + W.gammaMat).det ≠ 0 := by
    rw [W.det_aHat_add_gammaMat hW]; exact pow_ne_zero 9 hα
  let v := α⁻¹ • ∑ k ∈ Finset.range (3 * 3), (-α⁻¹) ^ k • (W.nilpotentPart ^ k *ᵥ 1)
  have hv : (W.aHat + W.gammaMat) *ᵥ v = 1 := by
    have hstep : ∀ m : ℕ, (W.aHat + W.gammaMat) *ᵥ
        (α⁻¹ • ∑ k ∈ Finset.range m, (-α⁻¹) ^ k • (W.nilpotentPart ^ k *ᵥ 1)) =
        1 - (-α⁻¹) ^ m • (W.nilpotentPart ^ m *ᵥ 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, smul_add, Matrix.mulVec_add, ih,
          aHat_add_gammaMat_eq_smul_add_nilpotent, hWα, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hα, one_smul, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', pow_succ' (-α⁻¹), mul_smul,
          neg_smul]; abel
    simpa [v, W.nilpotentPart_pow_eq_zero hW] using hstep (3 * 3)
  rw [W.stabilityLimitInf_of_det_ne_zero hdet, show (W.aHat + W.gammaMat)⁻¹ *ᵥ 1 = v by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]]
  dsimp only [v, W, M]; rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
  simp_rw [dotProduct_smul, smul_eq_mul, msrktase3Opt_dotProduct_nilpotentPart_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, msrktase3OptNilpotentMoment,
    msrktase3A0, msrktase3A1]; field_simp; ring

private lemma msrktase3Opt_stabilityLimitInf_eq_zero_imp_tendsto {α β₂₂ β₃₂ : ℝ} (hα : α ≠ 0)
    (hinf : (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.stabilityLimitInf = 0) :
    Filter.Tendsto (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.stabilityFunction
      (Bornology.cobounded ℂ) (𝓝 0) := by
  let M := msrktase3Opt α β₂₂ β₃₂
  have hdet : IsUnit (M.toSinglyWTableau.aHat + M.toSinglyWTableau.gammaMat).det := by
    rw [M.toSinglyWTableau.det_aHat_add_gammaMat M.toSinglyWTableau_isExplicitSinglyW]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 9 hα)
  simpa [M, hinf] using M.toSinglyWTableau.tendsto_stabilityFunction_cobounded hdet

end OptAndTable3

namespace SinglyWTableau

section RosenbrockOrderFourErrorCoeffs
variable {sHat : ℕ}

/-- Fourth-order Rosenbrock tall-tree residual `D_{41} = b̂ᵀ (Γ + Â)^3 1 - 1 / 24`. -/
noncomputable def errorCoeffD41 (W : SinglyWTableau sHat) : ℝ :=
  dotProduct W.bHat (((W.gammaMat + W.aHat) ^ 3) *ᵥ 1) - 1 / 24

/-- Fourth-order Rosenbrock mixed residual `D_{42} = (8 b̂ᵀ ((Â (Γ + Â) 1) * ĉ) - 1) / 24`. -/
noncomputable def errorCoeffD42 (W : SinglyWTableau sHat) : ℝ :=
  (8 * dotProduct W.bHat (((W.aHat * (W.gammaMat + W.aHat)) *ᵥ 1) * W.cHat) - 1) / 24

/-- Fourth-order Rosenbrock branched residual `D_{43} = (12 b̂ᵀ (Γ + Â) ĉ^2 - 1) / 24`. -/
noncomputable def errorCoeffD43 (W : SinglyWTableau sHat) : ℝ :=
  (12 * dotProduct W.bHat ((W.gammaMat + W.aHat) *ᵥ (W.cHat ^ 2)) - 1) / 24

/-- Fourth-order Rosenbrock bushy residual `D_{44} = (4 b̂ᵀ ĉ^3 - 1) / 24`. -/
noncomputable def errorCoeffD44 (W : SinglyWTableau sHat) : ℝ :=
  (4 * dotProduct W.bHat (W.cHat ^ 3) - 1) / 24

/-- Euclidean 2-norm `D_4 = √(D_{41}^2 + D_{42}^2 + D_{43}^2 + D_{44}^2)` of the four exact-Jacobian
fourth-order Rosenbrock residuals. -/
noncomputable def errorNormD4 (W : SinglyWTableau sHat) : ℝ :=
  Real.sqrt (W.errorCoeffD41 ^ 2 + W.errorCoeffD42 ^ 2 + W.errorCoeffD43 ^ 2 + W.errorCoeffD44 ^ 2)

end RosenbrockOrderFourErrorCoeffs
end SinglyWTableau

section RosenbrockAndTable3Methods

/-- Closed-form formula `D_{41} = (24 α^3 - 3 α^2 β₂₂ - 9 α^2 - 1) / 24` on `msrktase3Opt`. -/
theorem msrktase3Opt_errorCoeffD41 (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorCoeffD41 =
      (24 * α ^ 3 - 3 * α ^ 2 * β₂₂ - 9 * α ^ 2 - 1) / 24 := by
  let W := (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau; have hWα : W.alpha = α := rfl
  have hcube : (W.gammaMat + W.aHat) ^ 3 = (α ^ 3) • (1 : Matrix (Fin 9) (Fin 9) ℝ) +
      (3 * α ^ 2) • W.nilpotentPart + (3 * α) • W.nilpotentPart ^ 2 + W.nilpotentPart ^ 3 := by
    rw [add_comm W.gammaMat, aHat_add_gammaMat_eq_smul_add_nilpotent, hWα]; ext i j
    simp only [pow_three, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [SinglyWTableau.errorCoeffD41, show ((W.gammaMat + W.aHat) ^ 3) *ᵥ 1 =
      (α ^ 3) • (1 : Fin 9 → ℝ) + (3 * α ^ 2) • (W.nilpotentPart *ᵥ 1) +
        (3 * α) • ((W.nilpotentPart ^ 2) *ᵥ 1) + (W.nilpotentPart ^ 3) *ᵥ 1 by
      rw [hcube]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec],
    dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    (msrktase3Opt_isWOrderThree α β₂₂ β₃₂).isWOrderOne,
    show dotProduct W.bHat (W.nilpotentPart *ᵥ 1) = msrktase3OptNilpotentMoment α β₂₂ β₃₂ 1 by
      simpa [pow_one] using msrktase3Opt_dotProduct_nilpotentPart_pow α β₂₂ β₃₂ 1,
    msrktase3Opt_dotProduct_nilpotentPart_pow α β₂₂ β₃₂ 2,
    msrktase3Opt_dotProduct_nilpotentPart_pow α β₂₂ β₃₂ 3]
  simp only [msrktase3OptNilpotentMoment]; ring

/-- Closed-form formula `D_{42} = 0` on `msrktase3Opt`. -/
theorem msrktase3Opt_errorCoeffD42 (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorCoeffD42 = 0 := by
  let M := msrktase3Opt α β₂₂ β₃₂
  have hc42 := msrktase3Family_errorCoeffC42 (c₂ := 1 / 2) (c₃ := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) α β₂₂ β₃₂
  rw [SinglyWTableau.errorCoeffC42] at hc42; rw [SinglyWTableau.errorCoeffD42, mul_add,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← M.toSinglyWTableau_isExplicitSinglyW.cHat_eq_aHat_mulVec_one, add_mul, dotProduct_add]
  dsimp only [M, msrktase3Opt]; rw [Matrix.mulVec_mulVec,
    msrktase3Family_dotProduct_aHat_gamma_one_mul_cHat (α := α) (β₂₂ := β₂₂) (β₃₂ := β₃₂)
      (by norm_num) (by norm_num [rk3WeightOneNumer]), zero_add, hc42]; norm_num

/-- Closed-form formula `D_{43} = 0` on `msrktase3Opt`. -/
theorem msrktase3Opt_errorCoeffD43 (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorCoeffD43 = 0 := by
  have hc43 := msrktase3Family_errorCoeffC43 (c₂ := 1 / 2) (c₃ := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) α β₂₂ β₃₂
  rw [SinglyWTableau.errorCoeffC43] at hc43; dsimp only [msrktase3Opt]; rw [
    SinglyWTableau.errorCoeffD43, Matrix.add_mulVec, dotProduct_add,
    msrktase3Family_dotProduct_gamma_cHat_sq (α := α) (β₂₂ := β₂₂) (β₃₂ := β₃₂)
      (by norm_num) (by norm_num [rk3WeightOneNumer]), zero_add, hc43]; norm_num

/-- Closed-form formula `D_{44} = -1 / 288` on `msrktase3Opt`. -/
theorem msrktase3Opt_errorCoeffD44 (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorCoeffD44 = -1 / 288 := by
  rw [msrktase3Opt, SinglyWTableau.errorCoeffD44, ← SinglyWTableau.errorCoeffC44,
    msrktase3Family_errorCoeffC44 (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Squared Rosenbrock error norm `D_4^2 = D_{41}^2 + (1 / 288)^2` on `msrktase3Opt`. -/
theorem msrktase3Opt_errorNormD4_sq (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorNormD4 ^ 2 =
      (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorCoeffD41 ^ 2 + (1 / 288) ^ 2 := by
  rw [SinglyWTableau.errorNormD4, Real.sq_sqrt (by positivity), msrktase3Opt_errorCoeffD42,
    msrktase3Opt_errorCoeffD43, msrktase3Opt_errorCoeffD44]; ring

/-- Vanishing of `D_{41}`: for `α ≠ 0`, `D_{41} = 0` holds if and only if
`β₂₂ = -3 - 1 / (3 α^2) + 8 α`. -/
theorem msrktase3Opt_errorCoeffD41_eq_zero_iff {α : ℝ} (hα : α ≠ 0) (β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorCoeffD41 = 0 ↔
      β₂₂ = -3 - 1 / (3 * α ^ 2) + 8 * α := by
  have hα2 : 3 * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
  rw [msrktase3Opt_errorCoeffD41]; field_simp; constructor <;> intro h <;> linear_combination -h

/-- Whenever `D_{41} = 0` on `msrktase3Opt`, the fourth-order Rosenbrock error norm equals
`D_4 = 1 / 288` (within `10⁻⁴` of `0.0035`). -/
theorem msrktase3Opt_errorNormD4_of_errorCoeffD41_eq_zero {α β₂₂ β₃₂ : ℝ}
    (hd : (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorCoeffD41 = 0) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorNormD4 = 1 / 288 ∧
      |(msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorNormD4 - 35 / 10000| < 1 / 10000 := by
  have hsq : (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorNormD4 ^ 2 = (1 / 288) ^ 2 := by
    rw [msrktase3Opt_errorNormD4_sq, hd]; ring
  have hnn : 0 ≤ (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorNormD4 := Real.sqrt_nonneg _
  have hval : (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorNormD4 = 1 / 288 := by nlinarith
  exact ⟨hval, by rw [hval, abs_lt]; constructor <;> norm_num⟩

private theorem msrktase3Opt_errorNormC4_sq (α β₂₂ β₃₂ : ℝ) :
    (msrktase3Opt α β₂₂ β₃₂).toSinglyWTableau.errorNormC4 ^ 2 =
      145 / 288 ^ 2 + (-α ^ 2 * (β₂₂ - 4 * β₃₂ - 9) / 24) ^ 2 +
        (-α ^ 2 * (β₂₂ + 2 * β₃₂ + 9) / 12) ^ 2 + (α ^ 3) ^ 2 := by
  have h := msrktase3Family_half_three_quarters_errorNormC4_sq α β₂₂ β₃₂; dsimp only at h
  rw [msrktase3Opt, h, msrktase3Family_errorCoeffC45 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [rk3WeightOneNumer]),
    msrktase3Family_errorCoeffC46 (by norm_num) (by norm_num) (by norm_num),
    msrktase3Family_errorCoeffC47 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [rk3WeightOneNumer])]
  norm_num [rk3WeightOneNumer]; ring

private lemma abs_sub_lt_of_sq_bounds {y target eps : ℝ} (hy : 0 ≤ y) (hlo : 0 ≤ target - eps)
    (heps : 0 ≤ eps) (h1 : (target - eps) ^ 2 < y ^ 2) (h2 : y ^ 2 < (target + eps) ^ 2) :
    |y - target| < eps := by
  have hpos : 0 ≤ target + eps := by linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Benchmark Singly-RKTASE scheme `SRKTASE3` (`α = 1.8868`, `β₂₂ = β₃₂ = -3`). -/
noncomputable def srktase3 : ModifiedSinglyRKTaseTableau 3 3 :=
  msrktase3Opt (18868 / 10000) (-3) (-3)

/-- Definitional unfolding of `srktase3`. -/
theorem srktase3_def : srktase3 = msrktase3Opt (18868 / 10000) (-3) (-3) := rfl

/-- `srktase3` is well-formed, `β`-normalized, stage-independent (`IsSinglyRKTase`), and order 3
(`IsWOrderThree` and `IsRosenbrockOrderThree`). -/
theorem srktase3_order_and_singly :
    srktase3.IsWellFormed ∧ srktase3.IsNormalizedBeta ∧ srktase3.IsSinglyRKTase ∧
      srktase3.toSinglyWTableau.IsWOrderThree ∧
      srktase3.toSinglyWTableau.IsRosenbrockOrderThree := by
  refine ⟨msrktase3Opt_isWellFormed (by norm_num) _ _, msrktase3Opt_isNormalizedBeta _ _ _,
    (msrktase3Family_isSinglyRKTase_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [rk3WeightOneNumer])).mpr ⟨rfl, rfl⟩,
    msrktase3Opt_isWOrderThree _ _ _, msrktase3Opt_isRosenbrockOrderThree _ _ _⟩

/-- Error-norm approximations `C_4 ≈ 6.7171` and `D_4 ≈ 6.6753` for `srktase3`. -/
theorem srktase3_errorNorms :
    |srktase3.toSinglyWTableau.errorNormC4 - 67171 / 10000| < 1 / 10000 ∧
      |srktase3.toSinglyWTableau.errorNormD4 - 66753 / 10000| < 1 / 10000 := by
  have hc : srktase3.toSinglyWTableau.errorNormC4 ^ 2 =
      145 / 288 ^ 2 + (18868 / 10000 : ℝ) ^ 6 := by rw [srktase3, msrktase3Opt_errorNormC4_sq]; ring
  have hd : srktase3.toSinglyWTableau.errorNormD4 ^ 2 =
      ((18868 / 10000 : ℝ) ^ 3 - 1 / 24) ^ 2 + (1 / 288) ^ 2 := by
    rw [srktase3, msrktase3Opt_errorNormD4_sq, msrktase3Opt_errorCoeffD41]; ring
  exact ⟨abs_sub_lt_of_sq_bounds (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (by rw [hc]; norm_num) (by rw [hc]; norm_num),
    abs_sub_lt_of_sq_bounds (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (by rw [hd]; norm_num) (by rw [hd]; norm_num)⟩

/-- Exact root `β₃₂ = -27 / 80 - 3 √21426743065 / 182000` making `R̂(∞) = 0`. -/
noncomputable def msrktase3aBeta32 : ℝ := -27 / 80 - 3 * Real.sqrt 21426743065 / 182000

/-- Definitional unfolding of `msrktase3aBeta32`. -/
theorem msrktase3aBeta32_def :
    msrktase3aBeta32 = -27 / 80 - 3 * Real.sqrt 21426743065 / 182000 := rfl

/-- Exact `MSRKTASE3a` (`α = 0.54`, `β₂₂ = -6.1`, `β₃₂ = msrktase3aBeta32`, `R̂(∞) = 0`). -/
noncomputable def msrktase3a : ModifiedSinglyRKTaseTableau 3 3 :=
  msrktase3Opt (54 / 100) (-61 / 10) msrktase3aBeta32

/-- Definitional unfolding of `msrktase3a`. -/
theorem msrktase3a_def : msrktase3a = msrktase3Opt (54 / 100) (-61 / 10) msrktase3aBeta32 := rfl

/-- Printed 5-decimal `MSRKTASE3a` (`α = 0.54`, `β₂₂ = -6.1`, `β₃₂ = -2.75034`). -/
noncomputable def msrktase3aRounded : ModifiedSinglyRKTaseTableau 3 3 :=
  msrktase3Opt (54 / 100) (-61 / 10) (-275034 / 100000)

/-- Definitional unfolding of `msrktase3aRounded`. -/
theorem msrktase3aRounded_def :
    msrktase3aRounded = msrktase3Opt (54 / 100) (-61 / 10) (-275034 / 100000) := rfl

/-- Approximation `|msrktase3aBeta32 - (-2.75034)| < 10⁻⁵`. -/
theorem msrktase3aBeta32_approx : |msrktase3aBeta32 - (-275034 / 100000)| < 1 / 100000 := by
  have hlo : (14637876 / 100 : ℝ) < Real.sqrt 21426743065 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 21426743065 < (14637877 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [msrktase3aBeta32, abs_lt]; constructor <;> linarith

/-- `msrktase3a` is well-formed, `β`-normalized, order 3 (`IsWOrderThree` and
`IsRosenbrockOrderThree`), and $L$-asymptotically exact (`R̂(∞) = 0`). -/
theorem msrktase3a_order_and_stabilityLimitInf :
    msrktase3a.IsWellFormed ∧ msrktase3a.IsNormalizedBeta ∧
      msrktase3a.toSinglyWTableau.IsWOrderThree ∧
      msrktase3a.toSinglyWTableau.IsRosenbrockOrderThree ∧
      msrktase3a.toSinglyWTableau.stabilityLimitInf = 0 ∧
      Filter.Tendsto msrktase3a.toSinglyWTableau.stabilityFunction
        (Bornology.cobounded ℂ) (𝓝 0) := by
  have hsq : Real.sqrt 21426743065 ^ 2 = 21426743065 := Real.sq_sqrt (by norm_num)
  have hinf : msrktase3a.toSinglyWTableau.stabilityLimitInf = 0 := by
    rw [msrktase3a, msrktase3Opt_stabilityLimitInf (by norm_num), msrktase3A0, msrktase3A1,
      msrktase3aBeta32, div_eq_zero_iff]
    left; linear_combination (9 / 910000000 : ℝ) * hsq
  exact ⟨msrktase3Opt_isWellFormed (by norm_num) _ _, msrktase3Opt_isNormalizedBeta _ _ _,
    msrktase3Opt_isWOrderThree _ _ _, msrktase3Opt_isRosenbrockOrderThree _ _ _, hinf,
    msrktase3Opt_stabilityLimitInf_eq_zero_imp_tendsto (by norm_num) hinf⟩

/-- Error-norm approximations `C_4 ≈ 0.1817` and `D_4 ≈ 0.2288` for both `msrktase3a` and
`msrktase3aRounded`. -/
theorem msrktase3a_errorNorms :
    |msrktase3a.toSinglyWTableau.errorNormC4 - 1817 / 10000| < 1 / 10000 ∧
      |msrktase3aRounded.toSinglyWTableau.errorNormC4 - 1817 / 10000| < 1 / 10000 ∧
      |msrktase3a.toSinglyWTableau.errorNormD4 - 2288 / 10000| < 1 / 10000 ∧
      |msrktase3aRounded.toSinglyWTableau.errorNormD4 - 2288 / 10000| < 1 / 10000 := by
  have hb := abs_lt.mp msrktase3aBeta32_approx
  have hd_eq : ∀ b : ℝ,
      (msrktase3Opt (54 / 100) (-61 / 10) b).toSinglyWTableau.errorNormD4 ^ 2 =
        ((24 * (54 / 100 : ℝ) ^ 3 - 3 * (54 / 100) ^ 2 * (-61 / 10) -
          9 * (54 / 100) ^ 2 - 1) / 24) ^ 2 + (1 / 288) ^ 2 := fun b ↦ by
    rw [msrktase3Opt_errorNormD4_sq, msrktase3Opt_errorCoeffD41]
  exact ⟨abs_sub_lt_of_sq_bounds (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (by rw [msrktase3a, msrktase3Opt_errorNormC4_sq]; nlinarith [hb.1, hb.2])
      (by rw [msrktase3a, msrktase3Opt_errorNormC4_sq]; nlinarith [hb.1, hb.2]),
    abs_sub_lt_of_sq_bounds (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (by rw [msrktase3aRounded, msrktase3Opt_errorNormC4_sq]; norm_num)
      (by rw [msrktase3aRounded, msrktase3Opt_errorNormC4_sq]; norm_num),
    abs_sub_lt_of_sq_bounds (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (by rw [msrktase3a, hd_eq]; norm_num) (by rw [msrktase3a, hd_eq]; norm_num),
    abs_sub_lt_of_sq_bounds (Real.sqrt_nonneg _) (by norm_num) (by norm_num)
      (by rw [msrktase3aRounded, hd_eq]; norm_num) (by rw [msrktase3aRounded, hd_eq]; norm_num)⟩

/-- Parameter `β₂₂ = -3 - 1 / (3 (0.56)^2) + 8 (0.56)` annihilating `D_{41}`. -/
noncomputable def msrktase3bBeta22 : ℝ := -3 - 1 / (3 * (56 / 100) ^ 2) + 8 * (56 / 100)

/-- Definitional unfolding of `msrktase3bBeta22`. -/
theorem msrktase3bBeta22_def :
    msrktase3bBeta22 = -3 - 1 / (3 * (56 / 100) ^ 2) + 8 * (56 / 100) := rfl

/-- Exact root `β₃₂` making `R̂(∞) = 0` at `α = 0.56`, `β₂₂ = msrktase3bBeta22`. -/
noncomputable def msrktase3bBeta32 : ℝ :=
  -109031 / 39200 - Real.sqrt 2444280052086382841 / 297676960

/-- Definitional unfolding of `msrktase3bBeta32`. -/
theorem msrktase3bBeta32_def :
    msrktase3bBeta32 = -109031 / 39200 - Real.sqrt 2444280052086382841 / 297676960 := rfl

/-- `MSRKTASE3b` (`α = 0.56`, `β₂₂ = msrktase3bBeta22`, `β₃₂ = msrktase3bBeta32`). -/
noncomputable def msrktase3b : ModifiedSinglyRKTaseTableau 3 3 :=
  msrktase3Opt (56 / 100) msrktase3bBeta22 msrktase3bBeta32

/-- Definitional unfolding of `msrktase3b`. -/
theorem msrktase3b_def :
    msrktase3b = msrktase3Opt (56 / 100) msrktase3bBeta22 msrktase3bBeta32 := rfl

/-- Alternative parameter tuple `(α, β₂₂, β₃₂) = (0.56, -6.1, -2.75034)`. -/
noncomputable def msrktase3bLiteral : ModifiedSinglyRKTaseTableau 3 3 :=
  msrktase3Opt (56 / 100) (-61 / 10) (-275034 / 100000)

private lemma msrktase3bBeta32_bounds :
    -(1563419347 : ℝ) < -Real.sqrt 2444280052086382841 ∧
      -Real.sqrt 2444280052086382841 < -(1563419346 : ℝ) := by
  have hlo : (1563419346 : ℝ) < Real.sqrt 2444280052086382841 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 2444280052086382841 < (1563419347 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- `msrktase3b` is well-formed, `β`-normalized, order 3 (`IsWOrderThree` and
`IsRosenbrockOrderThree`), satisfies `D_{41} = 0` and `R̂(∞) = 0`, and achieves error norms
`D_4 = 1 / 288 ≈ 0.0035` and `C_4 ≈ 0.3968`. -/
theorem msrktase3b_properties :
    msrktase3b.IsWellFormed ∧ msrktase3b.IsNormalizedBeta ∧
      msrktase3b.toSinglyWTableau.IsWOrderThree ∧
      msrktase3b.toSinglyWTableau.IsRosenbrockOrderThree ∧
      msrktase3b.toSinglyWTableau.errorCoeffD41 = 0 ∧
      msrktase3b.toSinglyWTableau.stabilityLimitInf = 0 ∧
      Filter.Tendsto msrktase3b.toSinglyWTableau.stabilityFunction
        (Bornology.cobounded ℂ) (𝓝 0) ∧
      msrktase3b.toSinglyWTableau.errorNormD4 = 1 / 288 ∧
      |msrktase3b.toSinglyWTableau.errorNormD4 - 35 / 10000| < 1 / 10000 ∧
      |msrktase3b.toSinglyWTableau.errorNormC4 - 3968 / 10000| < 1 / 10000 := by
  have hsq : Real.sqrt 2444280052086382841 ^ 2 = 2444280052086382841 := Real.sq_sqrt (by norm_num)
  have hd41 : msrktase3b.toSinglyWTableau.errorCoeffD41 = 0 := by
    rw [msrktase3b, msrktase3Opt_errorCoeffD41_eq_zero_iff (by norm_num), msrktase3bBeta22]
  have hinf : msrktase3b.toSinglyWTableau.stabilityLimitInf = 0 := by
    rw [msrktase3b, msrktase3Opt_stabilityLimitInf (by norm_num), msrktase3A0, msrktase3A1,
      msrktase3bBeta22, msrktase3bBeta32, div_eq_zero_iff]
    left; linear_combination (1 / 8576668571520000 : ℝ) * hsq
  obtain ⟨hd4_eq, hd4_app⟩ := msrktase3Opt_errorNormD4_of_errorCoeffD41_eq_zero hd41
  obtain ⟨hb1, hb2⟩ := msrktase3bBeta32_bounds
  have hc4 : |msrktase3b.toSinglyWTableau.errorNormC4 - 3968 / 10000| < 1 / 10000 := by
    apply abs_sub_lt_of_sq_bounds (y := msrktase3b.toSinglyWTableau.errorNormC4)
      (Real.sqrt_nonneg _) (by norm_num) (by norm_num) <;>
      (rw [msrktase3b, msrktase3Opt_errorNormC4_sq, msrktase3bBeta22, msrktase3bBeta32]; nlinarith)
  exact ⟨msrktase3Opt_isWellFormed (by norm_num) _ _, msrktase3Opt_isNormalizedBeta _ _ _,
    msrktase3Opt_isWOrderThree _ _ _, msrktase3Opt_isRosenbrockOrderThree _ _ _, hd41, hinf,
    msrktase3Opt_stabilityLimitInf_eq_zero_imp_tendsto (by norm_num) hinf, hd4_eq, hd4_app, hc4⟩

/-- Discrepancy witness for the parameter tuple `(0.56, -6.1, -2.75034)`:
`D_{41} ≠ 0`, `R̂(∞) ≠ 0`, `|C_4 - 0.3968| > 1 / 10`, and `|D_4 - 0.0035| > 1 / 5`. -/
theorem msrktase3bLiteral_discrepancy :
    msrktase3bLiteral.toSinglyWTableau.errorCoeffD41 ≠ 0 ∧
      msrktase3bLiteral.toSinglyWTableau.stabilityLimitInf ≠ 0 ∧
      1 / 10 < |msrktase3bLiteral.toSinglyWTableau.errorNormC4 - 3968 / 10000| ∧
      1 / 5 < |msrktase3bLiteral.toSinglyWTableau.errorNormD4 - 35 / 10000| := by
  have hc4_nn : 0 ≤ msrktase3bLiteral.toSinglyWTableau.errorNormC4 := Real.sqrt_nonneg _
  have hc4_lt : msrktase3bLiteral.toSinglyWTableau.errorNormC4 < 25 / 100 := by
    have : msrktase3bLiteral.toSinglyWTableau.errorNormC4 ^ 2 < (25 / 100) ^ 2 := by
      rw [msrktase3bLiteral, msrktase3Opt_errorNormC4_sq]; norm_num
    nlinarith
  have hd4_nn : 0 ≤ msrktase3bLiteral.toSinglyWTableau.errorNormD4 := Real.sqrt_nonneg _
  have hd4_gt : 25 / 100 < msrktase3bLiteral.toSinglyWTableau.errorNormD4 := by
    have : (25 / 100 : ℝ) ^ 2 < msrktase3bLiteral.toSinglyWTableau.errorNormD4 ^ 2 := by
      rw [msrktase3bLiteral, msrktase3Opt_errorNormD4_sq, msrktase3Opt_errorCoeffD41]; norm_num
    nlinarith
  refine ⟨by rw [msrktase3bLiteral, msrktase3Opt_errorCoeffD41]; norm_num,
    by rw [msrktase3bLiteral, msrktase3Opt_stabilityLimitInf (by norm_num), msrktase3A0,
      msrktase3A1]; norm_num,
    lt_abs.mpr (Or.inr (by linarith)), lt_abs.mpr (Or.inl (by linarith))⟩

end RosenbrockAndTable3Methods

end Papers.arxiv_2407_01785
