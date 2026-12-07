module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Prabhat, Raktim Bhattacharya, "A
   Convex Optimization Framework for Computing Robustness Margins of Kalman Filters",
   arXiv:2403.02996 (v1), https://arxiv.org/abs/2403.02996v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02996.BlockSchur
public import Papers.arxiv_2403_02996.DiscreteDynamics

/-!
# Discrete-Time Kalman Filter Robustness Margins via Convex Linear Matrix Inequalities

This module formalizes Theorem 1, Corollary 1, Remark 1, and Remark 2 in Section II-A of Himanshu
Prabhat and Raktim Bhattacharya, *A Convex Optimization Framework for Computing Robustness Margins
of Kalman Filters* (`arXiv:2403.02996v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Fixed steady-state covariance LMI (`\thmlab{thm1}`, `\elab{thm1}`)**:
   the `4 × 4` block LMIs `discFixedCovInvLMIMatrix` and `discFixedCovLMIMatrix`, strict and
   boundary-inclusive ($\eta \in \mathbb{R}_+^m$, $\zeta \in \mathbb{R}_+^p$) Schur complement
   equivalences with the relaxed Joseph steady-state covariance inequality `discSteadyStateSlack`,
   automatic nonnegativity of precision variables, convexity of the feasible set in `(K, η, ζ)`,
   and convexity of the unweighted and weighted robustness objectives on the feasible set.
2. **Trace-budget steady-state covariance LMI (`\thmlab{Cor1}`, `\elab{cor1A}`–`\elab{cor1C}`)**:
   the congruence-transformed steady-state slack `discCongruentSlack` under `Z = Σ_∞⁻¹` and
   `W = Z K`, the `4 × 4` block LMI `discTraceBoundLMIMatrix`, strict and boundary-inclusive Schur
   complement equivalences, conditional and unconditional equivalences combining (6a)–(6c) with
   `tr(Σ_∞) ≤ θ`, the existential recovery bijection `(W, Z, X) ↔ (K, Σ_∞)`, and convexity of the
   joint feasible set and robustness objectives in `(W, η, ζ, Z, X)`.
3. **Sparse sensing and permissible sensor degradation (Remarks 1 and 2)**:
   proof that zero sensor precision `ζ_j = 0` in the LMI forces the `j`-th column of the Kalman
   gain `K` (and `W`) to vanish identically—leaving the discrete posterior state update invariant
   to perturbations of sensor `j`—plus the analogous process-channel vanishing for `η_i = 0` and
   Loewner monotonicity of LMI feasibility under precision upgrades `η_inst ≥ η`, `ζ_inst ≥ ζ`.

## Main declarations (in `Papers.arxiv_2403_02996`)

- **Theorem 1**: `discFixedCovInvLMIMatrix`, `discFixedCovLMIMatrix`,
  `posSemidef_discFixedCovInvLMIMatrix_iff`, `posSemidef_discFixedCovLMIMatrix_iff`,
  `posSemidef_discFixedCovLMIMatrix_iff_nonneg`,
  `nonneg_precision_of_posSemidef_discFixedCovLMIMatrix`, `convex_discFixedCovFeasibleSet`,
  `convexOn_discFixedCovFeasibleSet_robustnessCost`,
  `convexOn_discFixedCovFeasibleSet_weightedRobustnessCost`.
- **Corollary 1**: `discCongruentSlack`, `discTraceBoundLMIMatrix`,
  `posSemidef_discTraceBoundLMIMatrix_iff`, `posSemidef_discTraceBoundLMIMatrix_iff_nonneg`,
  `posSemidef_discTraceBoundLMIMatrix_iff_discSteadyStateSlack`,
  `nonneg_precision_of_posSemidef_discTraceBoundLMIMatrix`, `corollary1_feasible_iff`,
  `corollary1_feasible_iff_unconditional`, `corollary1_recovery_iff`,
  `convex_corollary1FeasibleSet`, `convexOn_corollary1FeasibleSet_robustnessCost`,
  `convexOn_corollary1FeasibleSet_weightedRobustnessCost`.
- **Remarks 1 and 2**: `col_gain_eq_zero_of_discFixedCovLMI_of_precision_eq_zero`,
  `col_process_eq_zero_of_discFixedCovLMI_of_precision_eq_zero`,
  `discPosteriorEstimate_update_eq_of_discFixedCovLMI_of_precision_eq_zero`,
  `col_recoveredGain_eq_zero_of_discTraceBoundLMI_of_precision_eq_zero`,
  `posSemidef_discFixedCovLMIMatrix_mono`, `posSemidef_discTraceBoundLMIMatrix_mono`.

## Source correspondence

- `root.tex`:
  - Section II-A, Theorem 1 (`\thmlab{thm1}`, `\elab{thm1}`, lines 80–131):
    `discFixedCovInvLMIMatrix`, `discFixedCovLMIMatrix`,
    `posSemidef_discFixedCovInvLMIMatrix_iff`, `posSemidef_discFixedCovLMIMatrix_iff`,
    `posSemidef_discFixedCovLMIMatrix_iff_nonneg`,
    `nonneg_precision_of_posSemidef_discFixedCovLMIMatrix`, `convex_discFixedCovFeasibleSet`,
    `convexOn_discFixedCovFeasibleSet_robustnessCost`,
    `convexOn_discFixedCovFeasibleSet_weightedRobustnessCost`.
  - Section II-A, Corollary 1 (`\thmlab{Cor1}`, `\elab{cor1A}`, `\elab{cor1B}`, `\elab{cor1C}`,
    `\elab{sscov3}`, lines 132–182): `discCongruentSlack`, `discTraceBoundLMIMatrix`,
    `posSemidef_discCongruentSlack_iff_posSemidef_discSteadyStateSlack`,
    `posSemidef_discTraceBoundLMIMatrix_iff`, `posSemidef_discTraceBoundLMIMatrix_iff_nonneg`,
    `corollary1_feasible_iff`, `corollary1_feasible_iff_unconditional`, `corollary1_recovery_iff`,
    `convex_corollary1FeasibleSet`, `convexOn_corollary1FeasibleSet_robustnessCost`,
    `convexOn_corollary1FeasibleSet_weightedRobustnessCost`.
  - Section II-A, Remark 1 & Remark 2 (lines 184–190):
    `col_gain_eq_zero_of_discFixedCovLMI_of_precision_eq_zero`,
    `col_process_eq_zero_of_discFixedCovLMI_of_precision_eq_zero`,
    `discPosteriorEstimate_update_eq_of_discFixedCovLMI_of_precision_eq_zero`,
    `col_recoveredGain_eq_zero_of_discTraceBoundLMI_of_precision_eq_zero`,
    `posSemidef_discFixedCovLMIMatrix_mono`, `posSemidef_discTraceBoundLMIMatrix_mono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02996

open Matrix Set
open scoped MatrixOrder

/-! ### 1. Fixed steady-state covariance LMI (`\thmlab{thm1}`, `\elab{thm1}`) -/

section Theorem1DiscreteFixedCov

variable {n m p : Type*} [Fintype n] [Fintype p] [DecidableEq n]

/-- The $4 \times 4$ block matrix in the proof of Theorem 1 with general precision blocks $Q^{-1}$
and $R^{-1}$:
$$\begin{bmatrix}
\Sigma_\infty & (I - K C) A \sqrt{\Sigma_\infty} & (I - K C) B & K \\
\ast & I & 0 & 0 \\
\ast & 0 & Q^{-1} & 0 \\
\ast & 0 & 0 & R^{-1}
\end{bmatrix}.$$ -/
noncomputable def discFixedCovInvLMIMatrix (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Pss : Matrix n n ℝ) (K : Matrix n p ℝ)
    (Qinv : Matrix m m ℝ) (Rinv : Matrix p p ℝ) :
    Matrix (n ⊕ (n ⊕ (m ⊕ p))) (n ⊕ (n ⊕ (m ⊕ p))) ℝ :=
  let L := fromCols ((1 - K * C) * A * CFC.sqrt Pss) (fromCols ((1 - K * C) * B) K)
  let D := fromBlocks (1 : Matrix n n ℝ) 0 0 (fromBlocks Qinv 0 0 Rinv)
  fromBlocks Pss L Lᵀ D

/-- Definitional unfolding of `discFixedCovInvLMIMatrix`. -/
theorem discFixedCovInvLMIMatrix_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Pss : Matrix n n ℝ) (K : Matrix n p ℝ)
    (Qinv : Matrix m m ℝ) (Rinv : Matrix p p ℝ) :
    discFixedCovInvLMIMatrix A B C Pss K Qinv Rinv =
      fromBlocks Pss
        (fromCols ((1 - K * C) * A * CFC.sqrt Pss) (fromCols ((1 - K * C) * B) K))
        (fromCols ((1 - K * C) * A * CFC.sqrt Pss) (fromCols ((1 - K * C) * B) K))ᵀ
        (fromBlocks (1 : Matrix n n ℝ) 0 0 (fromBlocks Qinv 0 0 Rinv)) := by
  rfl

/-- The $4 \times 4$ block LMI matrix of Theorem 1 with diagonal precision vectors
$\eta \in \mathbb{R}^m$ and $\zeta \in \mathbb{R}^p$:
$$\begin{bmatrix}
\Sigma_\infty & (I - K C) A \sqrt{\Sigma_\infty} & (I - K C) B & K \\
\ast & I & 0 & 0 \\
\ast & 0 & \mathrm{diag}(\eta) & 0 \\
\ast & 0 & 0 & \mathrm{diag}(\zeta)
\end{bmatrix}.$$ -/
noncomputable def discFixedCovLMIMatrix [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    Matrix (n ⊕ (n ⊕ (m ⊕ p))) (n ⊕ (n ⊕ (m ⊕ p))) ℝ :=
  discFixedCovInvLMIMatrix A B C Pss K (diagonal η) (diagonal ζ)

/-- Definitional unfolding of `discFixedCovLMIMatrix`. -/
theorem discFixedCovLMIMatrix_def [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    discFixedCovLMIMatrix A B C Pss K η ζ =
      discFixedCovInvLMIMatrix A B C Pss K (diagonal η) (diagonal ζ) := by
  rfl

private lemma mul_sqrt_mul_transpose_sqrt {Pss : Matrix n n ℝ} (hPss : Pss.PosSemidef)
    (M : Matrix n n ℝ) :
    (M * CFC.sqrt Pss) * (1 : Matrix n n ℝ)⁻¹ * (M * CFC.sqrt Pss)ᵀ =
      M * Pss * Mᵀ := by
  have hsqrt_psd : (CFC.sqrt Pss).PosSemidef := (CFC.sqrt_nonneg Pss).posSemidef
  have hsqrt_symm : (CFC.sqrt Pss)ᵀ = CFC.sqrt Pss :=
    isHermitian_iff_isSymm.mp hsqrt_psd.isHermitian
  have hsq : CFC.sqrt Pss * CFC.sqrt Pss = Pss := by
    simpa [sq] using CFC.sq_sqrt Pss
  rw [inv_one, Matrix.mul_one, transpose_mul, hsqrt_symm,
    Matrix.mul_assoc M (CFC.sqrt Pss) (CFC.sqrt Pss * Mᵀ),
    ← Matrix.mul_assoc (CFC.sqrt Pss) (CFC.sqrt Pss) Mᵀ, hsq, Matrix.mul_assoc]

/-- **Schur complement theorem for the general block matrix in the proof of Theorem 1**: for
$\Sigma_\infty \succeq 0$ and positive definite precisions $Q^{-1}, R^{-1}$,
`discFixedCovInvLMIMatrix A B C Pss K Qinv Rinv` is positive semidefinite if and only if
`discSteadyStateSlack A B C Qinv⁻¹ Rinv⁻¹ K Pss` is positive semidefinite. -/
theorem posSemidef_discFixedCovInvLMIMatrix_iff [Fintype m] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Pss : Matrix n n ℝ}
    (K : Matrix n p ℝ) {Qinv : Matrix m m ℝ} {Rinv : Matrix p p ℝ}
    (hPss : Pss.PosSemidef) (hQinv : Qinv.PosDef) (hRinv : Rinv.PosDef) :
    (discFixedCovInvLMIMatrix A B C Pss K Qinv Rinv).PosSemidef ↔
      (discSteadyStateSlack A B C Qinv⁻¹ Rinv⁻¹ K Pss).PosSemidef := by
  rw [discFixedCovInvLMIMatrix_def,
    posSemidef_fromBlocks_three_diag_iff Pss ((1 - K * C) * A * CFC.sqrt Pss)
      ((1 - K * C) * B) K PosDef.one hQinv hRinv,
    mul_sqrt_mul_transpose_sqrt hPss ((1 - K * C) * A)]
  simp only [discSteadyStateSlack_def, transpose_mul, Matrix.mul_assoc]

/-- **Theorem 1 Schur complement equivalence**: for $\Sigma_\infty \succeq 0$ and strictly positive
precision vectors $\eta \in \mathbb{R}_{>0}^m$ and $\zeta \in \mathbb{R}_{>0}^p$, the $4 \times 4$
block LMI `discFixedCovLMIMatrix A B C Pss K η ζ ⪰ 0` holds if and only if the relaxed discrete-time
steady-state Joseph covariance inequality holds with recovered noise covariances
$Q = (\mathrm{diag}(\eta))^{-1}$ and $R = (\mathrm{diag}(\zeta))^{-1}$. -/
theorem posSemidef_discFixedCovLMIMatrix_iff [Fintype m] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Pss : Matrix n n ℝ}
    (K : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ}
    (hPss : Pss.PosSemidef) (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef ↔
      (discSteadyStateSlack A B C (covFromPrecision η) (covFromPrecision ζ) K Pss).PosSemidef := by
  rw [discFixedCovLMIMatrix_def,
    posSemidef_discFixedCovInvLMIMatrix_iff A B C K hPss
      (PosDef.diagonal hη) (PosDef.diagonal hζ),
    inv_diagonal_eq_covFromPrecision hη, inv_diagonal_eq_covFromPrecision hζ]

/-- **Boundary-inclusive Theorem 1 Schur complement equivalence** on the full nonnegative orthant
$\eta \in \mathbb{R}_+^m$, $\zeta \in \mathbb{R}_+^p$: for $\Sigma_\infty \succeq 0$, the
$4 \times 4$ block LMI `discFixedCovLMIMatrix A B C Pss K η ζ ⪰ 0` holds if and only if
$\eta \ge 0$, $\zeta \ge 0$, every zero-precision process channel $i$ satisfies
$((I - K C) B)_{\cdot, i} = 0$, every zero-precision sensor channel $j$ satisfies
$K_{\cdot, j} = 0$, and the relaxed steady-state slack `discSteadyStateSlack` is positive
semidefinite. -/
theorem posSemidef_discFixedCovLMIMatrix_iff_nonneg [Fintype m] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Pss : Matrix n n ℝ}
    (K : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) (hPss : Pss.PosSemidef) :
    (discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) ∧
        (∀ i, η i = 0 → ∀ r, (((1 : Matrix n n ℝ) - K * C) * B) r i = 0) ∧
        (∀ j, ζ j = 0 → ∀ r, K r j = 0) ∧
        (discSteadyStateSlack A B C (covFromPrecision η) (covFromPrecision ζ)
          K Pss).PosSemidef := by
  rw [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def,
    posSemidef_fromBlocks_posDef_two_diag_nonneg_iff Pss ((1 - K * C) * A * CFC.sqrt Pss)
      ((1 - K * C) * B) K PosDef.one η ζ,
    mul_sqrt_mul_transpose_sqrt hPss ((1 - K * C) * A)]
  simp only [discSteadyStateSlack_def, transpose_mul, Matrix.mul_assoc]

/-- Positive semidefiniteness of `discFixedCovLMIMatrix A B C Pss K η ζ` forces componentwise
nonnegativity $\eta \in \mathbb{R}_+^m$ and $\zeta \in \mathbb{R}_+^p$. -/
theorem nonneg_precision_of_posSemidef_discFixedCovLMIMatrix
    [Finite m] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef) :
    (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) := by
  classical
  have := Fintype.ofFinite m
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hq := hLMI.dotProduct_mulVec_nonneg (Pi.single (Sum.inr (Sum.inr (Sum.inl i))) (1 : ℝ))
    simpa [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def] using hq
  · have hq := hLMI.dotProduct_mulVec_nonneg (Pi.single (Sum.inr (Sum.inr (Sum.inr j))) (1 : ℝ))
    simpa [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def] using hq

/-- Affine combination identity for `discFixedCovLMIMatrix` when $a + b = 1$. -/
theorem discFixedCovLMIMatrix_affine_comb [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    (K₁ K₂ : Matrix n p ℝ) (η₁ η₂ : m → ℝ) (ζ₁ ζ₂ : p → ℝ) {a b : ℝ} (hab : a + b = 1) :
    discFixedCovLMIMatrix A B C Pss (a • K₁ + b • K₂) (a • η₁ + b • η₂) (a • ζ₁ + b • ζ₂) =
      a • discFixedCovLMIMatrix A B C Pss K₁ η₁ ζ₁ +
        b • discFixedCovLMIMatrix A B C Pss K₂ η₂ ζ₂ := by
  have h1 : (1 : Matrix n n ℝ) - (a • K₁ + b • K₂) * C =
      a • (1 - K₁ * C) + b • (1 - K₂ * C) := by
    conv_lhs => rw [show (1 : Matrix n n ℝ) = a • 1 + b • 1 by rw [← add_smul, hab, one_smul]]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_sub, smul_sub]
    abel
  have hL : fromCols ((1 - (a • K₁ + b • K₂) * C) * A * CFC.sqrt Pss)
      (fromCols ((1 - (a • K₁ + b • K₂) * C) * B) (a • K₁ + b • K₂)) =
      a • fromCols ((1 - K₁ * C) * A * CFC.sqrt Pss) (fromCols ((1 - K₁ * C) * B) K₁) +
        b • fromCols ((1 - K₂ * C) * A * CFC.sqrt Pss) (fromCols ((1 - K₂ * C) * B) K₂) := by
    rw [h1, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      fromCols_linear_comb, fromCols_linear_comb]
  have hD : fromBlocks (1 : Matrix n n ℝ) 0 0
      (fromBlocks (diagonal (a • η₁ + b • η₂)) 0 0 (diagonal (a • ζ₁ + b • ζ₂))) =
      a • fromBlocks (1 : Matrix n n ℝ) 0 0 (fromBlocks (diagonal η₁) 0 0 (diagonal ζ₁)) +
        b • fromBlocks (1 : Matrix n n ℝ) 0 0 (fromBlocks (diagonal η₂) 0 0 (diagonal ζ₂)) := by
    have hI : (1 : Matrix n n ℝ) = a • 1 + b • 1 := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hI, diagonal_linear_comb, diagonal_linear_comb]
    have hD2 := fromBlocks_linear_comb (diagonal η₁) (diagonal η₂) (0 : Matrix m p ℝ) 0
      (0 : Matrix p m ℝ) 0 (diagonal ζ₁) (diagonal ζ₂) a b
    have hD1 := fromBlocks_linear_comb (1 : Matrix n n ℝ) 1 (0 : Matrix n (m ⊕ p) ℝ) 0
      (0 : Matrix (m ⊕ p) n ℝ) 0
      (fromBlocks (diagonal η₁) 0 0 (diagonal ζ₁))
      (fromBlocks (diagonal η₂) 0 0 (diagonal ζ₂)) a b
    simp only [smul_zero, add_zero] at hD2 hD1
    rw [hD2, hD1]
  have hP : Pss = a • Pss + b • Pss := by rw [← add_smul, hab, one_smul]
  rw [discFixedCovLMIMatrix_def, discFixedCovLMIMatrix_def, discFixedCovLMIMatrix_def,
    discFixedCovInvLMIMatrix_def, discFixedCovInvLMIMatrix_def, discFixedCovInvLMIMatrix_def]
  rw [hL, transpose_add, transpose_smul, transpose_smul, hD]
  conv_lhs => enter [1]; rw [hP]
  exact fromBlocks_linear_comb _ _ _ _ _ _ _ _ a b

/-- **Convexity of the Theorem 1 LMI feasible set**: the set of decision triples $(K, \eta, \zeta)$
satisfying `(discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef` is convex. -/
theorem convex_discFixedCovFeasibleSet [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ) :
    Convex ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) |
      (discFixedCovLMIMatrix A B C Pss x.1 x.2.1 x.2.2).PosSemidef} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hx hy ⊢
  rw [discFixedCovLMIMatrix_affine_comb A B C Pss x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2 hab]
  exact (hx.smul ha).add (hy.smul hb)

/-- **Theorem 1 convex optimization problem**: for $\gamma \ge 0$ and $\lambda \ge 1$, the
robustness objective $J(\eta, \zeta) = \|\eta\|_2 + \gamma \|\zeta\|_\lambda$ is convex on the
Theorem 1 LMI feasible set. -/
theorem convexOn_discFixedCovFeasibleSet_robustnessCost [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) |
        (discFixedCovLMIMatrix A B C Pss x.1 x.2.1 x.2.2).PosSemidef}
      (fun x ↦ robustnessCost γ lam x.2.1 x.2.2) := by
  refine ⟨convex_discFixedCovFeasibleSet A B C Pss, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [Prod.snd_add, Prod.smul_snd] using
    (convexOn_univ_robustnessCost hγ hlam).2 (mem_univ x.2) (mem_univ y.2) ha hb hab

/-- **Theorem 1 weighted convex optimization problem**: for $\gamma \ge 0$, $\lambda \ge 1$, and
internal weight matrices $W_q, W_r$, the weighted robustness objective
$J_{W_q, W_r}(\eta, \zeta) = \|W_q \eta\|_2 + \gamma \|W_r \zeta\|_\lambda$ is convex on the
Theorem 1 LMI feasible set. -/
theorem convexOn_discFixedCovFeasibleSet_weightedRobustnessCost [Fintype m]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Pss : Matrix n n ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam)
    (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) |
        (discFixedCovLMIMatrix A B C Pss x.1 x.2.1 x.2.2).PosSemidef}
      (fun x ↦ weightedRobustnessCost γ lam Wq Wr x.2.1 x.2.2) := by
  refine ⟨convex_discFixedCovFeasibleSet A B C Pss, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [Prod.snd_add, Prod.smul_snd] using
    (convexOn_univ_weightedRobustnessCost hγ hlam Wq Wr).2 (mem_univ x.2) (mem_univ y.2) ha hb hab

end Theorem1DiscreteFixedCov

/-! ### 2. Trace-budget discrete-time LMI (`\thmlab{Cor1}`, `\elab{cor1A}`–`\elab{cor1C}`) -/

section Corollary1DiscreteTraceBound

variable {n m p : Type*}

/-- The $4 \times 4$ block LMI matrix of Corollary 1:
$$\begin{bmatrix}
Z & (Z - W C) A & (Z - W C) B & W \\
\ast & Z & 0 & 0 \\
\ast & 0 & \mathrm{diag}(\eta) & 0 \\
\ast & 0 & 0 & \mathrm{diag}(\zeta)
\end{bmatrix}.$$ -/
def discTraceBoundLMIMatrix [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    Matrix (n ⊕ (n ⊕ (m ⊕ p))) (n ⊕ (n ⊕ (m ⊕ p))) ℝ :=
  let L := fromCols ((Z - W * C) * A) (fromCols ((Z - W * C) * B) W)
  let D := fromBlocks Z 0 0 (fromBlocks (diagonal η) 0 0 (diagonal ζ))
  fromBlocks Z L Lᵀ D

/-- Definitional unfolding of `discTraceBoundLMIMatrix`. -/
theorem discTraceBoundLMIMatrix_def [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) :
    discTraceBoundLMIMatrix A B C Z W η ζ =
      fromBlocks Z
        (fromCols ((Z - W * C) * A) (fromCols ((Z - W * C) * B) W))
        (fromCols ((Z - W * C) * A) (fromCols ((Z - W * C) * B) W))ᵀ
        (fromBlocks Z 0 0 (fromBlocks (diagonal η) 0 0 (diagonal ζ))) := by
  rfl

/-- Linearity of `discTraceBoundLMIMatrix` in $(Z, W, \eta, \zeta)$. -/
theorem discTraceBoundLMIMatrix_linear_comb [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Z₁ Z₂ : Matrix n n ℝ) (W₁ W₂ : Matrix n p ℝ) (η₁ η₂ : m → ℝ) (ζ₁ ζ₂ : p → ℝ)
    (a b : ℝ) :
    discTraceBoundLMIMatrix A B C (a • Z₁ + b • Z₂) (a • W₁ + b • W₂)
      (a • η₁ + b • η₂) (a • ζ₁ + b • ζ₂) =
      a • discTraceBoundLMIMatrix A B C Z₁ W₁ η₁ ζ₁ +
        b • discTraceBoundLMIMatrix A B C Z₂ W₂ η₂ ζ₂ := by
  have hZW : (a • Z₁ + b • Z₂) - (a • W₁ + b • W₂) * C =
      a • (Z₁ - W₁ * C) + b • (Z₂ - W₂ * C) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_sub, smul_sub]
    abel
  have hL : fromCols (((a • Z₁ + b • Z₂) - (a • W₁ + b • W₂) * C) * A)
      (fromCols (((a • Z₁ + b • Z₂) - (a • W₁ + b • W₂) * C) * B) (a • W₁ + b • W₂)) =
      a • fromCols ((Z₁ - W₁ * C) * A) (fromCols ((Z₁ - W₁ * C) * B) W₁) +
        b • fromCols ((Z₂ - W₂ * C) * A) (fromCols ((Z₂ - W₂ * C) * B) W₂) := by
    rw [hZW, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, fromCols_linear_comb, fromCols_linear_comb]
  have hD : fromBlocks (a • Z₁ + b • Z₂) 0 0
      (fromBlocks (diagonal (a • η₁ + b • η₂)) 0 0 (diagonal (a • ζ₁ + b • ζ₂))) =
      a • fromBlocks Z₁ 0 0 (fromBlocks (diagonal η₁) 0 0 (diagonal ζ₁)) +
        b • fromBlocks Z₂ 0 0 (fromBlocks (diagonal η₂) 0 0 (diagonal ζ₂)) := by
    rw [diagonal_linear_comb, diagonal_linear_comb]
    have hD2 := fromBlocks_linear_comb (diagonal η₁) (diagonal η₂) (0 : Matrix m p ℝ) 0
      (0 : Matrix p m ℝ) 0 (diagonal ζ₁) (diagonal ζ₂) a b
    have hD1 := fromBlocks_linear_comb Z₁ Z₂ (0 : Matrix n (m ⊕ p) ℝ) 0
      (0 : Matrix (m ⊕ p) n ℝ) 0
      (fromBlocks (diagonal η₁) 0 0 (diagonal ζ₁))
      (fromBlocks (diagonal η₂) 0 0 (diagonal ζ₂)) a b
    simp only [smul_zero, add_zero] at hD2 hD1
    rw [hD2, hD1]
  rw [discTraceBoundLMIMatrix_def, discTraceBoundLMIMatrix_def, discTraceBoundLMIMatrix_def]
  rw [hL, transpose_add, transpose_smul, transpose_smul, hD]
  exact fromBlocks_linear_comb _ _ _ _ _ _ _ _ a b

/-- Positive semidefiniteness of `discTraceBoundLMIMatrix A B C Z W η ζ` forces componentwise
nonnegativity $\eta \in \mathbb{R}_+^m$ and $\zeta \in \mathbb{R}_+^p$. -/
theorem nonneg_precision_of_posSemidef_discTraceBoundLMIMatrix
    [Fintype n] [Finite m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Z : Matrix n n ℝ}
    {W : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef) :
    (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) := by
  have := Fintype.ofFinite m
  classical
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hq := hLMI.dotProduct_mulVec_nonneg (Pi.single (Sum.inr (Sum.inr (Sum.inl i))) (1 : ℝ))
    simpa [discTraceBoundLMIMatrix_def] using hq
  · have hq := hLMI.dotProduct_mulVec_nonneg (Pi.single (Sum.inr (Sum.inr (Sum.inr j))) (1 : ℝ))
    simpa [discTraceBoundLMIMatrix_def] using hq

/-- **Convexity of the Corollary 1 feasible set**: the set of decision tuples
$(W, \eta, \zeta, Z, X)$ satisfying the three trace-budget LMI constraints is convex. -/
theorem convex_corollary1FeasibleSet [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ : ℝ) :
    Convex ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
      (discTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
        (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧ x.2.2.2.2.trace ≤ θ} := by
  intro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  refine ⟨?_, ?_, ?_⟩
  · rw [discTraceBoundLMIMatrix_linear_comb]
    exact (hx1.smul ha).add (hy1.smul hb)
  · rw [invBoundLMIMatrix_affine_comb _ _ _ _ hab]
    exact (hx2.smul ha).add (hy2.smul hb)
  · rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
    have habθ : a * θ + b * θ = θ := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb, habθ]

/-- **Corollary 1 convex optimization problem**: for $\gamma \ge 0$ and $\lambda \ge 1$, the
robustness objective $J(\eta, \zeta) = \|\eta\|_2 + \gamma \|\zeta\|_\lambda$ is convex on the
Corollary 1 LMI feasible set. -/
theorem convexOn_corollary1FeasibleSet_robustnessCost [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ : ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
        (discTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
          (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧ x.2.2.2.2.trace ≤ θ}
      (fun x ↦ robustnessCost γ lam x.2.1 x.2.2.1) := by
  refine ⟨convex_corollary1FeasibleSet A B C θ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_univ_robustnessCost hγ hlam).2
    (mem_univ (x.2.1, x.2.2.1)) (mem_univ (y.2.1, y.2.2.1)) ha hb hab
  simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using h

/-- **Corollary 1 weighted convex optimization problem**: for $\gamma \ge 0$, $\lambda \ge 1$, and
internal weight matrices $W_q, W_r$, the weighted robustness objective
$J_{W_q, W_r}(\eta, \zeta) = \|W_q \eta\|_2 + \gamma \|W_r \zeta\|_\lambda$ is convex on the
Corollary 1 LMI feasible set. -/
theorem convexOn_corollary1FeasibleSet_weightedRobustnessCost [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (θ : ℝ)
    {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 1 ≤ lam)
    (Wq : Matrix m m ℝ) (Wr : Matrix p p ℝ) :
    ConvexOn ℝ {x : Matrix n p ℝ × (m → ℝ) × (p → ℝ) × Matrix n n ℝ × Matrix n n ℝ |
        (discTraceBoundLMIMatrix A B C x.2.2.2.1 x.1 x.2.1 x.2.2.1).PosSemidef ∧
          (invBoundLMIMatrix x.2.2.2.2 x.2.2.2.1).PosSemidef ∧ x.2.2.2.2.trace ≤ θ}
      (fun x ↦ weightedRobustnessCost γ lam Wq Wr x.2.1 x.2.2.1) := by
  refine ⟨convex_corollary1FeasibleSet A B C θ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_univ_weightedRobustnessCost hγ hlam Wq Wr).2
    (mem_univ (x.2.1, x.2.2.1)) (mem_univ (y.2.1, y.2.2.1)) ha hb hab
  simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using h

variable [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]

/-- Congruence-transformed discrete-time steady-state slack matrix under
$Z = \Sigma_\infty^{-1}$ and $W = Z K$:
$$Z - (Z - W C)(A Z^{-1} A^\top)(Z - W C)^\top - (Z - W C)(B Q B^\top)(Z - W C)^\top -
W R W^\top.$$ -/
noncomputable def discCongruentSlack (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (Z : Matrix n n ℝ) (W : Matrix n p ℝ) :
    Matrix n n ℝ :=
  Z - (Z - W * C) * (A * Z⁻¹ * Aᵀ) * (Z - W * C)ᵀ -
    (Z - W * C) * (B * Q * Bᵀ) * (Z - W * C)ᵀ - W * R * Wᵀ

/-- Definitional unfolding of `discCongruentSlack`. -/
theorem discCongruentSlack_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (Q : Matrix m m ℝ) (R : Matrix p p ℝ) (Z : Matrix n n ℝ) (W : Matrix n p ℝ) :
    discCongruentSlack A B C Q R Z W =
      Z - (Z - W * C) * (A * Z⁻¹ * Aᵀ) * (Z - W * C)ᵀ -
        (Z - W * C) * (B * Q * Bᵀ) * (Z - W * C)ᵀ - W * R * Wᵀ := by
  rfl

/-- Exact congruence transform identity relating `discCongruentSlack` and `discSteadyStateSlack`
for $Z \succ 0$, $\Sigma_\infty = Z^{-1}$, and $K = Z^{-1} W$:
$$\mathrm{discCongruentSlack}(Z, W) = Z \cdot \mathrm{discSteadyStateSlack}(Z^{-1} W, Z^{-1})
\cdot Z^\top.$$ -/
theorem discCongruentSlack_eq_mul_discSteadyStateSlack (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (Q : Matrix m m ℝ) (R : Matrix p p ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) (hZ : Z.PosDef) :
    discCongruentSlack A B C Q R Z W =
      Z * discSteadyStateSlack A B C Q R (Z⁻¹ * W) Z⁻¹ * Zᵀ := by
  have hZdet : IsUnit Z.det := isUnit_iff_isUnit_det Z |>.mp hZ.isUnit
  have hZsymm : Zᵀ = Z := isHermitian_iff_isSymm.mp hZ.isHermitian
  have hZW : Z * (Z⁻¹ * W) = W := mul_nonsing_inv_cancel_left Z W hZdet
  have hZ1 : Z * (1 - Z⁻¹ * W * C) = Z - W * C := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Z (Z⁻¹ * W) C, hZW]
  have hZ1T : (1 - Z⁻¹ * W * C)ᵀ * Zᵀ = (Z - W * C)ᵀ := by
    rw [← transpose_mul, hZ1]
  have hWZT : (Z⁻¹ * W)ᵀ * Zᵀ = Wᵀ := by
    rw [← transpose_mul, hZW]
  have hZZinv : Z * Z⁻¹ * Zᵀ = Z := by
    rw [mul_nonsing_inv Z hZdet, Matrix.one_mul, hZsymm]
  have h1 : Z * ((1 - Z⁻¹ * W * C) * (A * Z⁻¹ * Aᵀ) * (1 - Z⁻¹ * W * C)ᵀ) * Zᵀ =
      (Z - W * C) * (A * Z⁻¹ * Aᵀ) * (Z - W * C)ᵀ := by
    rw [← Matrix.mul_assoc Z, ← Matrix.mul_assoc Z, hZ1, Matrix.mul_assoc, hZ1T]
  have h2 : Z * ((1 - Z⁻¹ * W * C) * (B * Q * Bᵀ) * (1 - Z⁻¹ * W * C)ᵀ) * Zᵀ =
      (Z - W * C) * (B * Q * Bᵀ) * (Z - W * C)ᵀ := by
    rw [← Matrix.mul_assoc Z, ← Matrix.mul_assoc Z, hZ1, Matrix.mul_assoc, hZ1T]
  have h3 : Z * (Z⁻¹ * W * R * (Z⁻¹ * W)ᵀ) * Zᵀ = W * R * Wᵀ := by
    rw [← Matrix.mul_assoc Z, ← Matrix.mul_assoc Z, hZW, Matrix.mul_assoc, hWZT]
  rw [discSteadyStateSlack_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, hZZinv, h1, h2, h3, discCongruentSlack_def]

/-- Congruence equivalence between `discCongruentSlack` and `discSteadyStateSlack` for
$Z \succ 0$. -/
theorem posSemidef_discCongruentSlack_iff_posSemidef_discSteadyStateSlack
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Q : Matrix m m ℝ)
    (R : Matrix p p ℝ) {Z : Matrix n n ℝ} (W : Matrix n p ℝ) (hZ : Z.PosDef) :
    (discCongruentSlack A B C Q R Z W).PosSemidef ↔
      (discSteadyStateSlack A B C Q R (Z⁻¹ * W) Z⁻¹).PosSemidef := by
  rw [discCongruentSlack_eq_mul_discSteadyStateSlack A B C Q R W hZ]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    hZ.isUnit.posSemidef_star_right_conjugate_iff

/-- **Schur complement theorem for Corollary 1**: for $Z \succ 0$, $\eta > 0$, and
$\zeta > 0$, `(discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef` holds if and only if
`discCongruentSlack` is positive semidefinite. -/
theorem posSemidef_discTraceBoundLMIMatrix_iff [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ}
    (hZ : Z.PosDef) (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ↔
      (discCongruentSlack A B C (covFromPrecision η) (covFromPrecision ζ) Z W).PosSemidef := by
  rw [discTraceBoundLMIMatrix_def,
    posSemidef_fromBlocks_three_diag_iff Z ((Z - W * C) * A) ((Z - W * C) * B) W
      hZ (PosDef.diagonal hη) (PosDef.diagonal hζ),
    inv_diagonal_eq_covFromPrecision hη, inv_diagonal_eq_covFromPrecision hζ]
  simp only [discCongruentSlack_def, transpose_mul, Matrix.mul_assoc]

/-- **Boundary-inclusive Schur complement theorem for Corollary 1** on the full nonnegative orthant
$\eta \in \mathbb{R}_+^m$, $\zeta \in \mathbb{R}_+^p$: for $Z \succ 0$,
`(discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef` holds if and only if $\eta \ge 0$,
$\zeta \ge 0$, every zero-precision process channel $i$ satisfies $((Z - W C) B)_{\cdot, i} = 0$,
every zero-precision sensor channel $j$ satisfies $W_{\cdot, j} = 0$, and `discCongruentSlack` is
positive semidefinite. -/
theorem posSemidef_discTraceBoundLMIMatrix_iff_nonneg [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) (η : m → ℝ) (ζ : p → ℝ) (hZ : Z.PosDef) :
    (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) ∧
        (∀ i, η i = 0 → ∀ r, ((Z - W * C) * B) r i = 0) ∧
        (∀ j, ζ j = 0 → ∀ r, W r j = 0) ∧
        (discCongruentSlack A B C (covFromPrecision η) (covFromPrecision ζ) Z W).PosSemidef := by
  rw [discTraceBoundLMIMatrix_def,
    posSemidef_fromBlocks_posDef_two_diag_nonneg_iff Z ((Z - W * C) * A)
      ((Z - W * C) * B) W hZ η ζ]
  simp only [discCongruentSlack_def, transpose_mul, Matrix.mul_assoc]

/-- Direct equivalence between `discTraceBoundLMIMatrix` and the recovered steady-state covariance
inequality `discSteadyStateSlack`. -/
theorem posSemidef_discTraceBoundLMIMatrix_iff_discSteadyStateSlack
    [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ}
    (hZ : Z.PosDef) (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ↔
      (discSteadyStateSlack A B C (covFromPrecision η) (covFromPrecision ζ)
        (Z⁻¹ * W) Z⁻¹).PosSemidef :=
  (posSemidef_discTraceBoundLMIMatrix_iff A B C W hZ hη hζ).trans
    (posSemidef_discCongruentSlack_iff_posSemidef_discSteadyStateSlack A B C _ _ W hZ)

/-- **Corollary 1 full equivalence**: for $Z \succ 0$, $\eta > 0$, and $\zeta > 0$, there exists an
auxiliary matrix $X$ satisfying the trace-budget LMI constraints if and only if the recovered
steady-state covariance $\Sigma_\infty = Z^{-1}$, Kalman gain $K = Z^{-1} W$, process noise
covariance $Q = (\mathrm{diag}(\eta))^{-1}$, and sensor noise covariance
$R = (\mathrm{diag}(\zeta))^{-1}$ satisfy the relaxed steady-state Joseph covariance inequality
and the trace budget $\mathrm{tr}(\Sigma_\infty) \le \theta$. -/
theorem corollary1_feasible_iff [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) {Z : Matrix n n ℝ}
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ} (θ : ℝ)
    (hZ : Z.PosDef) (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (∃ X : Matrix n n ℝ,
      (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ) ↔
      (discSteadyStateSlack A B C (covFromPrecision η) (covFromPrecision ζ)
        (Z⁻¹ * W) Z⁻¹).PosSemidef ∧ Z⁻¹.trace ≤ θ := by
  rw [exists_and_left, posSemidef_discTraceBoundLMIMatrix_iff_discSteadyStateSlack A B C W hZ hη hζ,
    trace_inv_le_iff_exists_invBoundLMI hZ θ]

/-- **Unconditional Corollary 1 feasibility equivalence** (dropping the a priori $Z \succ 0$
hypothesis): since `invBoundLMIMatrix X Z ⪰ 0` automatically forces $Z \succ 0$, existence of $X$
satisfying the Corollary 1 LMI constraints is equivalent to $Z \succ 0$ together with the recovered
steady-state covariance inequality and trace budget $\mathrm{tr}(Z^{-1}) \le \theta$. -/
theorem corollary1_feasible_iff_unconditional [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (Z : Matrix n n ℝ)
    (W : Matrix n p ℝ) {η : m → ℝ} {ζ : p → ℝ} (θ : ℝ)
    (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (∃ X : Matrix n n ℝ,
      (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ) ↔
      Z.PosDef ∧
        (discSteadyStateSlack A B C (covFromPrecision η) (covFromPrecision ζ)
          (Z⁻¹ * W) Z⁻¹).PosSemidef ∧ Z⁻¹.trace ≤ θ := by
  constructor
  · rintro ⟨X, hLMI, hInv, htr⟩
    have hZ : Z.PosDef := (posDef_of_posSemidef_invBoundLMIMatrix hInv).2
    have hfe := (corollary1_feasible_iff A B C W θ hZ hη hζ).mp ⟨X, hLMI, hInv, htr⟩
    exact ⟨hZ, hfe.1, hfe.2⟩
  · rintro ⟨hZ, hslack, htr⟩
    exact (corollary1_feasible_iff A B C W θ hZ hη hζ).mpr ⟨hslack, htr⟩

/-- **Corollary 1 existential recovery bijection**: for $\eta > 0$ and $\zeta > 0$, there exists a
feasible Corollary 1 triple $(W, Z, X)$ if and only if there exists a Kalman gain $K$ and positive
definite steady-state covariance $\Sigma_\infty \succ 0$ satisfying the relaxed steady-state Joseph
covariance inequality and $\mathrm{tr}(\Sigma_\infty) \le \theta$. -/
theorem corollary1_recovery_iff [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    {η : m → ℝ} {ζ : p → ℝ} (θ : ℝ)
    (hη : ∀ i, 0 < η i) (hζ : ∀ j, 0 < ζ j) :
    (∃ (W : Matrix n p ℝ) (Z X : Matrix n n ℝ),
      (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef ∧
        (invBoundLMIMatrix X Z).PosSemidef ∧ X.trace ≤ θ) ↔
      (∃ (K : Matrix n p ℝ) (Pss : Matrix n n ℝ),
        Pss.PosDef ∧
          (discSteadyStateSlack A B C (covFromPrecision η) (covFromPrecision ζ)
            K Pss).PosSemidef ∧ Pss.trace ≤ θ) := by
  constructor
  · rintro ⟨W, Z, X, hLMI, hInv, htr⟩
    obtain ⟨hZ, hslack, htr'⟩ :=
      (corollary1_feasible_iff_unconditional A B C Z W θ hη hζ).mp ⟨X, hLMI, hInv, htr⟩
    exact ⟨Z⁻¹ * W, Z⁻¹, hZ.inv, hslack, htr'⟩
  · rintro ⟨K, Pss, hPss, hslack, htr⟩
    have hPdet : IsUnit Pss.det := (isUnit_iff_isUnit_det Pss).mp hPss.isUnit
    have hZinv : (Pss⁻¹)⁻¹ = Pss := nonsing_inv_nonsing_inv Pss hPdet
    have hKrec : (Pss⁻¹)⁻¹ * (Pss⁻¹ * K) = K := by
      rw [hZinv]
      exact mul_nonsing_inv_cancel_left Pss K hPdet
    obtain ⟨X, hLMI, hInv, htr'⟩ :=
      (corollary1_feasible_iff_unconditional A B C Pss⁻¹ (Pss⁻¹ * K) θ hη hζ).mpr
        ⟨hPss.inv, by rwa [hKrec, hZinv], by rwa [hZinv]⟩
    exact ⟨Pss⁻¹ * K, Pss⁻¹, X, hLMI, hInv, htr'⟩

end Corollary1DiscreteTraceBound

/-! ### 3. Sparse sensing and permissible sensor degradation (Remarks 1 and 2) -/

section RemarksSparseSensingAndDegradation

variable {n m p : Type*}

/-- **Remark 1 (Sparse Sensing for Theorem 1)**: if $(K, \eta, \zeta)$ satisfies the LMI of
Theorem 1 and sensor $j$ has precision $\zeta_j = 0$, then the $j$-th column of the Kalman gain $K$
is identically zero. -/
theorem col_gain_eq_zero_of_discFixedCovLMI_of_precision_eq_zero
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef) {j : p} (hζ : ζ j = 0)
    (i : n) :
    K i j = 0 := by
  have hdiag : discFixedCovLMIMatrix A B C Pss K η ζ
      (Sum.inr (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr (Sum.inr j))) = 0 := by
    simp [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def, hζ]
  have hentry := entry_eq_zero_of_posSemidef_of_diag_eq_zero hLMI
    (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr j))) hdiag
  simpa [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def] using hentry

/-- **Remark 1 (Zero-Precision Process Channel for Theorem 1)**: if $(K, \eta, \zeta)$ satisfies
the LMI of Theorem 1 and process-noise channel $i$ has precision $\eta_i = 0$, then the $i$-th
column of $(I - K C) B$ is identically zero. -/
theorem col_process_eq_zero_of_discFixedCovLMI_of_precision_eq_zero
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef) {i : m} (hη : η i = 0)
    (r : n) :
    (((1 : Matrix n n ℝ) - K * C) * B) r i = 0 := by
  have hdiag : discFixedCovLMIMatrix A B C Pss K η ζ
      (Sum.inr (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inr (Sum.inl i))) = 0 := by
    simp [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def, hη]
  have hentry := entry_eq_zero_of_posSemidef_of_diag_eq_zero hLMI
    (Sum.inl r) (Sum.inr (Sum.inr (Sum.inl i))) hdiag
  simpa [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def] using hentry

/-- **Remark 1 (Direct Posterior Update Invariance)**: if $(K, \eta, \zeta)$ satisfies the LMI of
Theorem 1 and sensor $j$ has precision $\zeta_j = 0$, then changing the $j$-th sensor measurement
$y_j$ leaves the discrete-time posterior state update `discPosteriorEstimate` completely
unchanged. -/
theorem discPosteriorEstimate_update_eq_of_discFixedCovLMI_of_precision_eq_zero
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef) {j : p} (hζ : ζ j = 0)
    (xhatMinus : n → ℝ) (y : p → ℝ) (v : ℝ) :
    discPosteriorEstimate C K xhatMinus (Function.update y j v) =
      discPosteriorEstimate C K xhatMinus y :=
  discPosteriorEstimate_update_eq_of_col_eq_zero C K
    (col_gain_eq_zero_of_discFixedCovLMI_of_precision_eq_zero hLMI hζ) xhatMinus y v

/-- **Remark 1 (Sparse Sensing for Corollary 1)**: if $(W, \eta, \zeta, Z)$ satisfies the trace-
budget LMI of Corollary 1 and sensor $j$ has precision $\zeta_j = 0$, then both the $j$-th column
of $W$ and the $j$-th column of the recovered Kalman gain $K = Z^{-1} W$ are identically zero. -/
theorem col_recoveredGain_eq_zero_of_discTraceBoundLMI_of_precision_eq_zero
    [Fintype n] [Finite m] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Z : Matrix n n ℝ}
    {W : Matrix n p ℝ} {η : m → ℝ} {ζ : p → ℝ}
    (hLMI : (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef) {j : p} (hζ : ζ j = 0) :
    (∀ i : n, W i j = 0) ∧ (∀ i : n, (Z⁻¹ * W) i j = 0) := by
  have := Fintype.ofFinite m
  have hW (i : n) : W i j = 0 := by
    have hdiag : discTraceBoundLMIMatrix A B C Z W η ζ
        (Sum.inr (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr (Sum.inr j))) = 0 := by
      simp [discTraceBoundLMIMatrix_def, hζ]
    have hentry := entry_eq_zero_of_posSemidef_of_diag_eq_zero hLMI
      (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr j))) hdiag
    simpa [discTraceBoundLMIMatrix_def] using hentry
  refine ⟨hW, fun i ↦ ?_⟩
  simp [Matrix.mul_apply, hW]

/-- When column $j$ of the Kalman gain $K$ vanishes, a perturbation to the $j$-th sensor
measurement $y_j$ produces zero change in the measurement innovation term $K y$. -/
theorem mulVec_gain_update_eq_of_col_eq_zero [Fintype p] [DecidableEq p]
    (K : Matrix n p ℝ) {j : p} (hK : ∀ i : n, K i j = 0) (y : p → ℝ) (v : ℝ) :
    K *ᵥ Function.update y j v = K *ᵥ y := by
  have hdiff : Function.update y j v = y + Pi.single j (v - y j) := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  rw [hdiff, mulVec_add, mulVec_single, show K.col j = 0 from funext hK, smul_zero, add_zero]

/-- **Remark 2 (Permissible Sensor and Process Precision Degradation for Theorem 1)**: if
$(K, \eta, \zeta)$ is feasible for the LMI of Theorem 1 and the installed sensor and process
precisions satisfy $\eta_{\mathrm{inst}} \ge \eta$ and $\zeta_{\mathrm{inst}} \ge \zeta$ (so the
permissible precision degradation $\Delta \zeta = \zeta_{\mathrm{inst}} - \zeta$ is componentwise
nonnegative), then $(K, \eta_{\mathrm{inst}}, \zeta_{\mathrm{inst}})$ is also feasible for the
LMI of Theorem 1. -/
theorem posSemidef_discFixedCovLMIMatrix_mono
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Pss : Matrix n n ℝ}
    {K : Matrix n p ℝ} {η η_inst : m → ℝ} {ζ ζ_inst : p → ℝ}
    (hLMI : (discFixedCovLMIMatrix A B C Pss K η ζ).PosSemidef)
    (hη : ∀ i, η i ≤ η_inst i) (hζ : ∀ j, ζ j ≤ ζ_inst j) :
    (discFixedCovLMIMatrix A B C Pss K η_inst ζ_inst).PosSemidef := by
  let Δ : Matrix (n ⊕ (n ⊕ (m ⊕ p))) (n ⊕ (n ⊕ (m ⊕ p))) ℝ :=
    diagonal (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun i ↦ η_inst i - η i) (fun j ↦ ζ_inst j - ζ j))))
  have hΔ : Δ.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    rintro (i₁ | (i₂ | (i₃ | i₄)))
    · exact le_rfl
    · exact le_rfl
    · exact sub_nonneg.mpr (hη i₃)
    · exact sub_nonneg.mpr (hζ i₄)
  have hsplit : discFixedCovLMIMatrix A B C Pss K η_inst ζ_inst =
      discFixedCovLMIMatrix A B C Pss K η ζ + Δ := by
    ext (i₁ | (i₂ | (i₃ | i₄))) (j₁ | (j₂ | (j₃ | j₄))) <;>
      simp [discFixedCovLMIMatrix_def, discFixedCovInvLMIMatrix_def, Δ, diagonal_apply]
    · by_cases h : i₃ = j₃ <;> simp [h]
    · by_cases h : i₄ = j₄ <;> simp [h]
  rw [hsplit]
  exact hLMI.add hΔ

/-- **Remark 2 (Permissible Sensor and Process Precision Degradation for Corollary 1)**: if
$(W, \eta, \zeta, Z)$ satisfies the trace-budget LMI of Corollary 1 and
$\eta_{\mathrm{inst}} \ge \eta$, $\zeta_{\mathrm{inst}} \ge \zeta$, then
$(W, \eta_{\mathrm{inst}}, \zeta_{\mathrm{inst}}, Z)$ also satisfies the same LMI. -/
theorem posSemidef_discTraceBoundLMIMatrix_mono
    [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {Z : Matrix n n ℝ}
    {W : Matrix n p ℝ} {η η_inst : m → ℝ} {ζ ζ_inst : p → ℝ}
    (hLMI : (discTraceBoundLMIMatrix A B C Z W η ζ).PosSemidef)
    (hη : ∀ i, η i ≤ η_inst i) (hζ : ∀ j, ζ j ≤ ζ_inst j) :
    (discTraceBoundLMIMatrix A B C Z W η_inst ζ_inst).PosSemidef := by
  classical
  let Δ : Matrix (n ⊕ (n ⊕ (m ⊕ p))) (n ⊕ (n ⊕ (m ⊕ p))) ℝ :=
    diagonal (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0)
      (Sum.elim (fun i ↦ η_inst i - η i) (fun j ↦ ζ_inst j - ζ j))))
  have hΔ : Δ.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    rintro (i₁ | (i₂ | (i₃ | i₄)))
    · exact le_rfl
    · exact le_rfl
    · exact sub_nonneg.mpr (hη i₃)
    · exact sub_nonneg.mpr (hζ i₄)
  have hsplit : discTraceBoundLMIMatrix A B C Z W η_inst ζ_inst =
      discTraceBoundLMIMatrix A B C Z W η ζ + Δ := by
    ext (i₁ | (i₂ | (i₃ | i₄))) (j₁ | (j₂ | (j₃ | j₄))) <;>
      simp [discTraceBoundLMIMatrix_def, Δ, diagonal_apply]
    · by_cases h : i₃ = j₃ <;> simp [h]
    · by_cases h : i₄ = j₄ <;> simp [h]
  rw [hsplit]
  exact hLMI.add hΔ

end RemarksSparseSensingAndDegradation

end Papers.arxiv_2403_02996
