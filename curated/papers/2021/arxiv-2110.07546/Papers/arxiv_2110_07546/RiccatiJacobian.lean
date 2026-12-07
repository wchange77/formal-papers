module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Arash Asgharivaskasi, Nikolay
   Atanasov, "Active SLAM over Continuous Trajectory and Control: A Covariance-Feedback
   Approach", arXiv:2110.07546 (v1), https://arxiv.org/abs/2110.07546. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07546.DifferentialDriveFoV

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Jacobians of the Vectorized Riccati Update for Active SLAM

Formalization of the Appendix (``, lines 870–1031) of Shumon Koga,
Arash Asgharivaskasi, and Nikolay Atanasov, *Active SLAM over Continuous Trajectory and Control:
A Covariance-Feedback Approach*, `arXiv:2110.07546v1`, proved under standard Lean axioms, together
with an intended-domain joint non-vacuity witness for the active SLAM Riccati dynamics.

## Main declarations

- Closed-form $2 \times 2$ vectorized Riccati map and multi-landmark block update:
  `riccati2Denom`, `riccati2Vec`, `riccati2Denom_pos`, `riccati2Vec_eq_vec2Symm_inv_add`,
  `vecblRiccatiUpdate`, `vecblRiccatiUpdate_vecbl`.
- Exact gradients and $3 \times 3$ Jacobians of the $2 \times 2$ vectorized Riccati map:
  `riccati2DenomGradSigma`, `riccati2DenomGradM`, `riccati2NumGradSigma`, `riccati2NumGradM`,
  `riccati2JacSigma`, `riccati2JacM`, `hasFDerivAt_riccati2Vec_sigma`,
  `hasFDerivAt_riccati2Vec_m`.
- Matrix symmetrizer $D(A) = A + A^\top$ and spatial Fréchet derivative of the differentiable-FoV
  sensor information entries:
  `symmetrizeMat`, `fovBlockInfoEntryFDeriv`, `hasFDerivAt_fovBlockInfo_entry`,
  `fovBlockInfoVecStateJac`.
- Stacked vectorized Riccati Jacobians $F_k$ and $G_k$:
  `riccatiBlockJacSigma`, `riccatiBlockJacState`, `hasFDerivAt_vecblRiccatiUpdate_sigma`,
  `hasFDerivAt_vecblRiccatiUpdate_state`.
- Intended-domain joint non-vacuity witness for active SLAM:
  `intendedDomain_slam_joint_witness`.

## Source correspondence

Compiled source `root.tex` (`arXiv:2110.07546v1`), Appendix
(`Jacobian matrix of Riccati update`, lines 870–1031):
- Vectorized multi-landmark Riccati dynamics (lines 871–894): `vecblRiccatiUpdate`,
  `vecblRiccatiUpdate_vecbl`.
- Closed-form $2 \times 2$ Riccati denominator $f(\boldsymbol{\sigma}, \mathbf{m})$ and update
  $\bar{\mathbf{g}}(\boldsymbol{\sigma}, \mathbf{m})$ (lines 1001–1029): `riccati2Denom`,
  `riccati2Vec`, `riccati2Denom_pos`, `riccati2Vec_eq_vec2Symm_inv_add`.
- Proposition 2 (``, lines 897–998): `riccati2DenomGradSigma`,
  `riccati2DenomGradM`, `riccati2NumGradSigma`, `riccati2NumGradM`, `riccati2JacSigma`,
  `riccati2JacM`, `hasFDerivAt_riccati2Vec_sigma`, `hasFDerivAt_riccati2Vec_m`, `symmetrizeMat`,
  `fovBlockInfoEntryFDeriv`, `hasFDerivAt_fovBlockInfo_entry`, `riccatiBlockJacSigma`,
  `riccatiBlockJacState`, `hasFDerivAt_vecblRiccatiUpdate_sigma`,
  `hasFDerivAt_vecblRiccatiUpdate_state`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped Matrix

namespace Papers.arxiv_2110_07546

/-! ### Closed-form $2 \times 2$ vectorized Riccati update -/

section ClosedFormRiccati2

/-- Scalar denominator $f(\boldsymbol{\sigma}, \mathbf{m}) = \sigma_1^2 (m_1^2 - m_0 m_2) +
2 \sigma_1 m_1 + \sigma_2 m_2 + \sigma_0 (m_0 (\sigma_2 m_2 + 1) - \sigma_2 m_1^2) + 1$ of the
closed-form $2 \times 2$ covariance Riccati update. -/
def riccati2Denom (σ m : Fin 3 → ℝ) : ℝ :=
  σ 1 ^ 2 * (m 1 ^ 2 - m 0 * m 2) + 2 * σ 1 * m 1 + σ 2 * m 2 +
    σ 0 * (m 0 * (σ 2 * m 2 + 1) - σ 2 * m 1 ^ 2) + 1

/-- Definitional equation for `riccati2Denom`. -/
theorem riccati2Denom_def (σ m : Fin 3 → ℝ) :
    riccati2Denom σ m =
      σ 1 ^ 2 * (m 1 ^ 2 - m 0 * m 2) + 2 * σ 1 * m 1 + σ 2 * m 2 +
        σ 0 * (m 0 * (σ 2 * m 2 + 1) - σ 2 * m 1 ^ 2) + 1 := rfl

/-- Numerator vector of the closed-form $2 \times 2$ vectorized Riccati update before dividing
by `riccati2Denom σ m`. -/
def riccati2Num (σ m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-σ 1 ^ 2 * m 2 + σ 0 * σ 2 * m 2 + σ 0,
    σ 1 ^ 2 * m 1 - σ 0 * σ 2 * m 1 + σ 1,
    -σ 1 ^ 2 * m 0 + σ 0 * σ 2 * m 0 + σ 2]

/-- Closed-form $2 \times 2$ vectorized Riccati update
$\bar{\mathbf{g}}(\boldsymbol{\sigma}, \mathbf{m}) \in \mathbb{R}^3$. -/
noncomputable def riccati2Vec (σ m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let f := riccati2Denom σ m
  ![f⁻¹ * (-σ 1 ^ 2 * m 2 + σ 0 * σ 2 * m 2 + σ 0),
    f⁻¹ * (σ 1 ^ 2 * m 1 - σ 0 * σ 2 * m 1 + σ 1),
    f⁻¹ * (-σ 1 ^ 2 * m 0 + σ 0 * σ 2 * m 0 + σ 2)]

/-- Definitional equation for `riccati2Vec`. -/
theorem riccati2Vec_def (σ m : Fin 3 → ℝ) :
    riccati2Vec σ m =
      let f := riccati2Denom σ m
      ![f⁻¹ * (-σ 1 ^ 2 * m 2 + σ 0 * σ 2 * m 2 + σ 0),
        f⁻¹ * (σ 1 ^ 2 * m 1 - σ 0 * σ 2 * m 1 + σ 1),
        f⁻¹ * (-σ 1 ^ 2 * m 0 + σ 0 * σ 2 * m 0 + σ 2)] := rfl

/-- Componentwise expression `riccati2Vec σ m i = (riccati2Denom σ m)⁻¹ * riccati2Num σ m i`. -/
@[simp, grind =]
lemma riccati2Vec_apply (σ m : Fin 3 → ℝ) (i : Fin 3) :
    riccati2Vec σ m i = (riccati2Denom σ m)⁻¹ * riccati2Num σ m i := by
  fin_cases i <;> rfl

private lemma unvec2Symm_eq (v : Fin 3 → ℝ) :
    unvec2Symm v = !![v 0, v 1; v 1, v 2] := rfl

private lemma det_unvec2Symm (v : Fin 3 → ℝ) :
    (unvec2Symm v).det = v 0 * v 2 - v 1 ^ 2 := by
  rw [unvec2Symm_eq]
  simp [Matrix.det_fin_two_of, sq]

private lemma posDef_unvec2Symm_bounds {σ : Fin 3 → ℝ} (hσ : (unvec2Symm σ).PosDef) :
    0 < σ 0 ∧ 0 < σ 2 ∧ 0 < σ 0 * σ 2 - σ 1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hσ.diag_pos (i := (0 : Fin 2))
    rw [unvec2Symm_eq] at h0
    simpa using h0
  · have h1 := hσ.diag_pos (i := (1 : Fin 2))
    rw [unvec2Symm_eq] at h1
    simpa using h1
  · rw [← det_unvec2Symm]
    exact hσ.det_pos

private lemma posSemidef_unvec2Symm_bounds {m : Fin 3 → ℝ} (hm : (unvec2Symm m).PosSemidef) :
    0 ≤ m 0 ∧ 0 ≤ m 2 ∧ 0 ≤ m 0 * m 2 - m 1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hm.diag_nonneg (i := (0 : Fin 2))
    rw [unvec2Symm_eq] at h0
    simpa using h0
  · have h1 := hm.diag_nonneg (i := (1 : Fin 2))
    rw [unvec2Symm_eq] at h1
    simpa using h1
  · rw [← det_unvec2Symm]
    exact hm.det_nonneg

/-- Whenever $\Sigma = \mathrm{unvec2Symm}(\boldsymbol{\sigma}) \succ 0$ and
$M = \mathrm{unvec2Symm}(\mathbf{m}) \succeq 0$, the Riccati denominator satisfies
$f(\boldsymbol{\sigma}, \mathbf{m}) \ge 1 > 0$. -/
theorem riccati2Denom_pos {σ m : Fin 3 → ℝ}
    (hσ : (unvec2Symm σ).PosDef) (hm : (unvec2Symm m).PosSemidef) :
    0 < riccati2Denom σ m := by
  obtain ⟨hσ0, hσ2, hdσ⟩ := posDef_unvec2Symm_bounds hσ
  obtain ⟨hm0, hm2, hdm⟩ := posSemidef_unvec2Symm_bounds hm
  have hprod : 0 ≤ (σ 0 * σ 2 - σ 1 ^ 2) * (m 0 * m 2 - m 1 ^ 2) :=
    mul_nonneg hdσ.le hdm
  have hsq_tr : 4 * (σ 1 * m 1) ^ 2 ≤ (σ 0 * m 0 + σ 2 * m 2) ^ 2 := by
    have h1 : σ 1 ^ 2 ≤ σ 0 * σ 2 := by linarith
    have h2 : m 1 ^ 2 ≤ m 0 * m 2 := by linarith
    have h3 : (σ 1 * m 1) ^ 2 ≤ (σ 0 * m 0) * (σ 2 * m 2) := by
      calc (σ 1 * m 1) ^ 2 = σ 1 ^ 2 * m 1 ^ 2 := by ring
        _ ≤ (σ 0 * σ 2) * (m 0 * m 2) :=
          mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hσ0.le hσ2.le)
        _ = (σ 0 * m 0) * (σ 2 * m 2) := by ring
    nlinarith [sq_nonneg (σ 0 * m 0 - σ 2 * m 2)]
  have htr_nonneg : 0 ≤ σ 0 * m 0 + σ 2 * m 2 := by positivity
  have htr : 0 ≤ σ 0 * m 0 + 2 * σ 1 * m 1 + σ 2 * m 2 := by
    nlinarith [sq_nonneg (σ 0 * m 0 + σ 2 * m 2 + 2 * σ 1 * m 1)]
  have hid : riccati2Denom σ m =
      1 + (σ 0 * m 0 + 2 * σ 1 * m 1 + σ 2 * m 2) +
        (σ 0 * σ 2 - σ 1 ^ 2) * (m 0 * m 2 - m 1 ^ 2) := by
    rw [riccati2Denom_def]
    ring
  linarith

private noncomputable def inv_unvec2Symm_mat (σ : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := σ 0 * σ 2 - σ 1 ^ 2
  !![d⁻¹ * σ 2, -(d⁻¹ * σ 1);
     -(d⁻¹ * σ 1), d⁻¹ * σ 0]

private lemma inv_unvec2Symm {σ : Fin 3 → ℝ} (hσ : (unvec2Symm σ).PosDef) :
    (unvec2Symm σ)⁻¹ = inv_unvec2Symm_mat σ := by
  obtain ⟨_, _, hd⟩ := posDef_unvec2Symm_bounds hσ
  have hd0 : σ 0 * σ 2 - σ 1 ^ 2 ≠ 0 := hd.ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [unvec2Symm_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inv_unvec2Symm_mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- Exact equivalence between the closed-form 3-vector Riccati update
`riccati2Vec σ m` and the matrix inverse formula
$\mathrm{vec2Symm}((\mathrm{unvec2Symm}(\boldsymbol{\sigma})^{-1} +
\mathrm{unvec2Symm}(\mathbf{m}))^{-1})$. -/
theorem riccati2Vec_eq_vec2Symm_inv_add {σ m : Fin 3 → ℝ}
    (hσ : (unvec2Symm σ).PosDef) (hm : (unvec2Symm m).PosSemidef) :
    riccati2Vec σ m = vec2Symm (((unvec2Symm σ)⁻¹ + unvec2Symm m)⁻¹) := by
  obtain ⟨_, _, hd⟩ := posDef_unvec2Symm_bounds hσ
  have hd0 : σ 0 * σ 2 - σ 1 ^ 2 ≠ 0 := hd.ne'
  have hf0 : riccati2Denom σ m ≠ 0 := (riccati2Denom_pos hσ hm).ne'
  have hinv : ((unvec2Symm σ)⁻¹ + unvec2Symm m)⁻¹ = unvec2Symm (riccati2Vec σ m) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [inv_unvec2Symm hσ, unvec2Symm_eq, unvec2Symm_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inv_unvec2Symm_mat, riccati2Vec, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;>
      (rw [riccati2Denom_def]; ring)
  rw [hinv, vec2Symm_unvec2Symm]

/-- Stacked multi-landmark vectorized Riccati transition map
$\mathbf{g}(\boldsymbol{\sigma}, \mathbf{x}) =
[\bar{\mathbf{g}}(\boldsymbol{\sigma}^{(0)}, \mathbf{m}^{(0)}(\mathbf{x})), \dots,
\bar{\mathbf{g}}(\boldsymbol{\sigma}^{(n_l - 1)}, \mathbf{m}^{(n_l - 1)}(\mathbf{x}))]
\in \mathbb{R}^{n_l \times 3}$. -/
noncomputable def vecblRiccatiUpdate {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin n_l × Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ) :
    Fin n_l × Fin 3 → ℝ :=
  fun p ↦ riccati2Vec (fun r ↦ σ (p.1, r)) (vec2Symm (fovBlockInfo F κ Γ x (y p.1))) p.2

/-- Definitional equation for `vecblRiccatiUpdate`. -/
theorem vecblRiccatiUpdate_def {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin n_l × Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ) :
    vecblRiccatiUpdate F κ Γ σ x y =
      fun p ↦ riccati2Vec (fun r ↦ σ (p.1, r)) (vec2Symm (fovBlockInfo F κ Γ x (y p.1))) p.2 :=
  rfl

/-- Agreement between `vecblRiccatiUpdate` on `vecbl S_k` and blockwise `covRiccatiStep 1 0`. -/
theorem vecblRiccatiUpdate_vecbl {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (S_k : Fin n_l → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ j, (S_k j).PosDef) (hΓ : ∀ j, (Γ x (y j)).PosDef) :
    vecblRiccatiUpdate F κ Γ (vecbl S_k) x y =
      vecbl (fun j ↦ covRiccatiStep 1 0 (S_k j) (fovBlockInfo F κ Γ x (y j))) := by
  ext ⟨j, i⟩
  have hS_symm : (S_k j).IsSymm := (hS j).isHermitian.isSymm
  have hM_psd : (fovBlockInfo F κ Γ x (y j)).PosSemidef :=
    posSemidef_fovBlockInfo F κ Γ x (y j) (hΓ j)
  have hM_symm : (fovBlockInfo F κ Γ x (y j)).IsSymm := hM_psd.isHermitian.isSymm
  have hσ_pd : (unvec2Symm (vec2Symm (S_k j))).PosDef := by
    rw [unvec2Symm_vec2Symm hS_symm]
    exact hS j
  have hm_psd : (unvec2Symm (vec2Symm (fovBlockInfo F κ Γ x (y j)))).PosSemidef := by
    rw [unvec2Symm_vec2Symm hM_symm]
    exact hM_psd
  have hstep : covRiccatiStep 1 0 (S_k j) (fovBlockInfo F κ Γ x (y j)) =
      ((S_k j)⁻¹ + fovBlockInfo F κ Γ x (y j))⁻¹ := by
    simp [covRiccatiStep_def]
  rw [vecblRiccatiUpdate_def]
  dsimp only
  have hσ_eq : (fun r : Fin 3 ↦ vecbl S_k (j, r)) = vec2Symm (S_k j) := rfl
  rw [hσ_eq, riccati2Vec_eq_vec2Symm_inv_add hσ_pd hm_psd,
    unvec2Symm_vec2Symm hS_symm, unvec2Symm_vec2Symm hM_symm, ← hstep]
  rfl

end ClosedFormRiccati2

/-! ### Proposition 2: Exact Jacobians of the vectorized Riccati update -/

section Riccati2Jacobians

/-- Gradient row vector $\frac{\partial f}{\partial \boldsymbol{\sigma}}(\boldsymbol{\sigma},
\mathbf{m}) \in \mathbb{R}^3$ of the Riccati denominator with respect to $\boldsymbol{\sigma}$. -/
def riccati2DenomGradSigma (σ m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let detM := m 0 * m 2 - m 1 ^ 2
  ![m 0 + σ 2 * detM, 2 * m 1 - 2 * σ 1 * detM, m 2 + σ 0 * detM]

/-- Gradient row vector $\frac{\partial f}{\partial \mathbf{m}}(\boldsymbol{\sigma},
\mathbf{m}) \in \mathbb{R}^3$ of the Riccati denominator with respect to $\mathbf{m}$. -/
def riccati2DenomGradM (σ m : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let detS := σ 0 * σ 2 - σ 1 ^ 2
  ![σ 0 + detS * m 2, 2 * σ 1 - 2 * detS * m 1, σ 2 + detS * m 0]

/-- Numerator gradient row vectors $\mathbf{r}_1, \mathbf{r}_2, \mathbf{r}_3 \in \mathbb{R}^3$
of `riccati2Num` with respect to $\boldsymbol{\sigma}$. -/
def riccati2NumGradSigma (σ m : Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  match i with
  | 0 => ![1 + σ 2 * m 2, -2 * σ 1 * m 2, σ 0 * m 2]
  | 1 => ![-σ 2 * m 1, 1 + 2 * σ 1 * m 1, -σ 0 * m 1]
  | 2 => ![σ 2 * m 0, -2 * σ 1 * m 0, 1 + σ 0 * m 0]

/-- Basis-signed numerator direction vectors
$\widetilde{\mathbf{r}}_1 = \mathbf{e}_3$, $\widetilde{\mathbf{r}}_2 = -\mathbf{e}_2$,
$\widetilde{\mathbf{r}}_3 = \mathbf{e}_1$ (in 0-indexed coordinates). -/
def riccati2NumGradM (i : Fin 3) : Fin 3 → ℝ :=
  match i with
  | 0 => ![0, 0, 1]
  | 1 => ![0, -1, 0]
  | 2 => ![1, 0, 0]

/-- Analytic $3 \times 3$ Jacobian $\frac{\partial \bar{\mathbf{g}}}{\partial \boldsymbol{\sigma}}
(\boldsymbol{\sigma}, \mathbf{m})$ of the closed-form $2 \times 2$ vectorized Riccati map with
respect to $\boldsymbol{\sigma}$. -/
noncomputable def riccati2JacSigma (σ m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    (riccati2Denom σ m)⁻¹ *
      (riccati2NumGradSigma σ m i k - riccati2Vec σ m i * riccati2DenomGradSigma σ m k)

/-- Analytic $3 \times 3$ Jacobian $\frac{\partial \bar{\mathbf{g}}}{\partial \mathbf{m}}
(\boldsymbol{\sigma}, \mathbf{m})$ of the closed-form $2 \times 2$ vectorized Riccati map with
respect to $\mathbf{m}$. -/
noncomputable def riccati2JacM (σ m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k ↦
    (riccati2Denom σ m)⁻¹ *
      ((σ 0 * σ 2 - σ 1 ^ 2) * riccati2NumGradM i k -
        riccati2Vec σ m i * riccati2DenomGradM σ m k)

private noncomputable def dotCLM3 (v : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦ dotProduct v δ
      map_add' := fun δ₁ δ₂ ↦ dotProduct_add v δ₁ δ₂
      map_smul' := fun (c : ℝ) δ ↦ by rw [RingHom.id_apply, dotProduct_smul] }

private lemma hasFDerivAt_proj3' (i : Fin 3) (x : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ ↦ z i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt

private lemma hasFDerivAt_riccati2Denom_sigma (σ m : Fin 3 → ℝ) :
    HasFDerivAt (fun σ' ↦ riccati2Denom σ' m) (dotCLM3 (riccati2DenomGradSigma σ m)) σ := by
  have h0 := hasFDerivAt_proj3' 0 σ
  have h1 := hasFDerivAt_proj3' 1 σ
  have h2 := hasFDerivAt_proj3' 2 σ
  have hall :=
    (((h1.mul h1).mul_const (m 1 ^ 2 - m 0 * m 2)).add
      ((h1.const_mul 2).mul_const (m 1))).add
      ((h2.mul_const (m 2)).add
        ((h0.mul ((h2.mul_const (m 2)).add_const 1 |>.const_mul (m 0) |>.sub
          (h2.mul_const (m 1 ^ 2)))).add_const 1))
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)
  · simp [riccati2Denom_def, sq]; ring
  · simp [dotCLM3, riccati2DenomGradSigma, dotProduct, Fin.sum_univ_three]; ring

private lemma hasFDerivAt_riccati2Denom_m (σ m : Fin 3 → ℝ) :
    HasFDerivAt (fun m' ↦ riccati2Denom σ m') (dotCLM3 (riccati2DenomGradM σ m)) m := by
  have h0 := hasFDerivAt_proj3' 0 m
  have h1 := hasFDerivAt_proj3' 1 m
  have h2 := hasFDerivAt_proj3' 2 m
  have hall :=
    (((h1.mul h1).sub (h0.mul h2) |>.const_mul (σ 1 ^ 2)).add
      (h1.const_mul (2 * σ 1))).add
      ((h2.const_mul (σ 2)).add
        (((h0.mul ((h2.const_mul (σ 2)).add_const 1)).sub
          ((h1.mul h1).const_mul (σ 2))).const_mul (σ 0) |>.add_const 1))
  refine (hall.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)
  · simp [riccati2Denom_def, sq]; ring
  · simp [dotCLM3, riccati2DenomGradM, dotProduct, Fin.sum_univ_three]; ring

private lemma hasFDerivAt_riccati2Num_sigma (σ m : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun σ' ↦ riccati2Num σ' m i) (dotCLM3 (riccati2NumGradSigma σ m i)) σ := by
  have h0 := hasFDerivAt_proj3' 0 σ
  have h1 := hasFDerivAt_proj3' 1 σ
  have h2 := hasFDerivAt_proj3' 2 σ
  fin_cases i
  · have hd := ((((h1.mul h1).const_mul (-m 2)).add ((h0.mul h2).const_mul (m 2))).add h0)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    · simp [riccati2Num, sq]; ring
    · simp [dotCLM3, riccati2NumGradSigma, dotProduct, Fin.sum_univ_three]; ring
  · have hd := ((((h1.mul h1).const_mul (m 1)).sub ((h0.mul h2).const_mul (m 1))).add h1)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    · simp [riccati2Num, sq]; ring
    · simp [dotCLM3, riccati2NumGradSigma, dotProduct, Fin.sum_univ_three]; ring
  · have hd := ((((h1.mul h1).const_mul (-m 0)).add ((h0.mul h2).const_mul (m 0))).add h2)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    · simp [riccati2Num, sq]; ring
    · simp [dotCLM3, riccati2NumGradSigma, dotProduct, Fin.sum_univ_three]; ring

private lemma hasFDerivAt_riccati2Num_m (σ m : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun m' ↦ riccati2Num σ m' i)
      (dotCLM3 ((σ 0 * σ 2 - σ 1 ^ 2) • riccati2NumGradM i)) m := by
  have h0 := hasFDerivAt_proj3' 0 m
  have h1 := hasFDerivAt_proj3' 1 m
  have h2 := hasFDerivAt_proj3' 2 m
  fin_cases i
  · have hd := (h2.const_mul (σ 0 * σ 2 - σ 1 ^ 2)).add_const (σ 0)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    · simp [riccati2Num]; ring
    · simp [dotCLM3, riccati2NumGradM, dotProduct, Fin.sum_univ_three]
  · have hd := (h1.const_mul (-(σ 0 * σ 2 - σ 1 ^ 2))).add_const (σ 1)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    · simp [riccati2Num]; ring
    · simp [dotCLM3, riccati2NumGradM, dotProduct, Fin.sum_univ_three]
  · have hd := (h0.const_mul (σ 0 * σ 2 - σ 1 ^ 2)).add_const (σ 2)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    · simp [riccati2Num]; ring
    · simp [dotCLM3, riccati2NumGradM, dotProduct, Fin.sum_univ_three]

/-- Exact Fréchet derivative of $\boldsymbol{\sigma} \mapsto
\bar{\mathbf{g}}(\boldsymbol{\sigma}, \mathbf{m})$ whenever
$f(\boldsymbol{\sigma}, \mathbf{m}) \neq 0$. -/
theorem hasFDerivAt_riccati2Vec_sigma {σ m : Fin 3 → ℝ} (hf : riccati2Denom σ m ≠ 0) :
    HasFDerivAt (fun σ' ↦ riccati2Vec σ' m)
      (Matrix.mulVecLin (riccati2JacSigma σ m)).toContinuousLinearMap σ := by
  have hL : (Matrix.mulVecLin (riccati2JacSigma σ m)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).comp
          (Matrix.mulVecLin (riccati2JacSigma σ m)).toContinuousLinearMap := by
    ext δ i; rfl
  rw [hL, hasFDerivAt_pi]
  intro i
  have hinv := (hasDerivAt_inv hf).comp_hasFDerivAt σ (hasFDerivAt_riccati2Denom_sigma σ m)
  have hquot := hinv.mul (hasFDerivAt_riccati2Num_sigma σ m i)
  refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp [riccati2Vec_apply])).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, ContinuousLinearMap.proj_apply,
    dotCLM3, LinearMap.coe_mk, AddHom.coe_mk, riccati2JacSigma, Matrix.mulVec, Matrix.of_apply,
    dotProduct, riccati2Vec_apply, Fin.sum_univ_three, smul_eq_mul]
  field_simp
  ring

/-- Exact Fréchet derivative of $\mathbf{m} \mapsto
\bar{\mathbf{g}}(\boldsymbol{\sigma}, \mathbf{m})$ whenever
$f(\boldsymbol{\sigma}, \mathbf{m}) \neq 0$. -/
theorem hasFDerivAt_riccati2Vec_m {σ m : Fin 3 → ℝ} (hf : riccati2Denom σ m ≠ 0) :
    HasFDerivAt (fun m' ↦ riccati2Vec σ m')
      (Matrix.mulVecLin (riccati2JacM σ m)).toContinuousLinearMap m := by
  have hL : (Matrix.mulVecLin (riccati2JacM σ m)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).comp
          (Matrix.mulVecLin (riccati2JacM σ m)).toContinuousLinearMap := by
    ext δ i; rfl
  rw [hL, hasFDerivAt_pi]
  intro i
  have hinv := (hasDerivAt_inv hf).comp_hasFDerivAt m (hasFDerivAt_riccati2Denom_m σ m)
  have hquot := hinv.mul (hasFDerivAt_riccati2Num_m σ m i)
  refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp [riccati2Vec_apply])).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, ContinuousLinearMap.proj_apply,
    dotCLM3, LinearMap.coe_mk, AddHom.coe_mk, riccati2JacM, Matrix.mulVec, Matrix.of_apply,
    dotProduct, riccati2Vec_apply, Pi.smul_apply, Fin.sum_univ_three, smul_eq_mul]
  field_simp
  ring

end Riccati2Jacobians

/-! ### Spatial Fréchet derivative of the differentiable-FoV information matrix -/

section FoVInfoSpatialDeriv

/-- Matrix symmetrizer operator $D(A) = A + A^\top$. -/
def symmetrizeMat {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A + Aᵀ

/-- Definitional equation for `symmetrizeMat`. -/
theorem symmetrizeMat_def {n : Type*} (A : Matrix n n ℝ) :
    symmetrizeMat A = A + Aᵀ := rfl

/-- Entrywise evaluation of `symmetrizeMat`. -/
@[simp, grind =]
lemma symmetrizeMat_apply {n : Type*} (A : Matrix n n ℝ) (i j : n) :
    symmetrizeMat A i j = A i j + A j i := rfl

private lemma hasDerivAt_rotConjEntry (Γ : Matrix (Fin 2) (Fin 2) ℝ) (hΓ : Γ.IsSymm)
    (θ : ℝ) (i l : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ (rot2D t * Γ⁻¹ * (rot2D t)ᵀ) i l)
      (symmetrizeMat (rot2DDeriv θ * Γ⁻¹ * (rot2D θ)ᵀ) i l) θ := by
  have hsym : Γ⁻¹ 1 0 = Γ⁻¹ 0 1 := (congrFun (congrFun hΓ.inv.eq 1) 0).symm
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  fin_cases i <;> fin_cases l
  · have hd :=
      ((((hc.mul_const (Γ⁻¹ 0 0)).sub (hs.mul_const (Γ⁻¹ 1 0))).mul hc).sub
        (((hc.mul_const (Γ⁻¹ 0 1)).sub (hs.mul_const (Γ⁻¹ 1 1))).mul hs))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [rot2D_def]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    · rw [symmetrizeMat_def, rot2D_def, rot2DDeriv_def]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hsym]; ring
  · have hd :=
      ((((hc.mul_const (Γ⁻¹ 0 0)).sub (hs.mul_const (Γ⁻¹ 1 0))).mul hs).add
        (((hc.mul_const (Γ⁻¹ 0 1)).sub (hs.mul_const (Γ⁻¹ 1 1))).mul hc))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [rot2D_def]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    · rw [symmetrizeMat_def, rot2D_def, rot2DDeriv_def]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hsym]; ring
  · have hd :=
      ((((hs.mul_const (Γ⁻¹ 0 0)).add (hc.mul_const (Γ⁻¹ 1 0))).mul hc).sub
        (((hs.mul_const (Γ⁻¹ 0 1)).add (hc.mul_const (Γ⁻¹ 1 1))).mul hs))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [rot2D_def]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    · rw [symmetrizeMat_def, rot2D_def, rot2DDeriv_def]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hsym]; ring
  · have hd :=
      ((((hs.mul_const (Γ⁻¹ 0 0)).add (hc.mul_const (Γ⁻¹ 1 0))).mul hs).add
        (((hs.mul_const (Γ⁻¹ 0 1)).add (hc.mul_const (Γ⁻¹ 1 1))).mul hc))
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [rot2D_def]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · rw [symmetrizeMat_def, rot2D_def, rot2DDeriv_def]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hsym]; ring

/-- Exact spatial Fréchet derivative of $\mathbf{x} \mapsto
\mathbf{e}_i^\top \bar{M}(\mathbf{x}, \mathbf{y}) \mathbf{e}_l$ for constant $\Gamma$:
$$-\Phi_\kappa'(d(\mathbf{q}(\mathbf{x}, \mathbf{y}), \mathcal{F}))
\mathbf{e}_i^\top R(\theta) \Gamma^{-1} R(\theta)^\top \mathbf{e}_l
\frac{\partial d}{\partial \mathbf{q}} \frac{\partial \mathbf{q}}{\partial \mathbf{x}} +
(1 - \Phi_\kappa(d(\mathbf{q}(\mathbf{x}, \mathbf{y}), \mathcal{F})))
\mathbf{e}_i^\top D(R'(\theta) \Gamma^{-1} R(\theta)^\top) \mathbf{e}_l \mathbf{e}_3^\top.$$ -/
noncomputable def fovBlockInfoEntryFDeriv (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) (i l : Fin 2) :
    (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let q := bodyFrameCoord x y
  let d := signedDist F q
  let dΦ := (1 / 2 : ℝ) * ((2 / Real.sqrt Real.pi *
    Real.exp (-(d / (Real.sqrt 2 * κ) - 2) ^ 2)) * (Real.sqrt 2 * κ)⁻¹)
  let rotTerm := (rot2D (x 2) * Γ⁻¹ * (rot2D (x 2))ᵀ) i l
  let rotDerivTerm := symmetrizeMat (rot2DDeriv (x 2) * Γ⁻¹ * (rot2D (x 2))ᵀ) i l
  let dd_dx := (fderiv ℝ (signedDist F) q).comp
    (Matrix.mulVecLin (bodyFrameStateJac x y)).toContinuousLinearMap
  let e3 := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
  (-dΦ * rotTerm) • dd_dx + ((1 - gaussianCdf κ d) * rotDerivTerm) • e3

/-- Exact Fréchet differentiability of $\mathbf{x} \mapsto
\bar{M}(\mathbf{x}, \mathbf{y})_{i, l}$ for constant symmetric $\Gamma$ when $\kappa > 0$ and
$d(\cdot, \mathcal{F})$ is differentiable at $\mathbf{q}(\mathbf{x}, \mathbf{y})$. -/
theorem hasFDerivAt_fovBlockInfo_entry (F : Set (Fin 2 → ℝ)) {κ : ℝ} (hκ : 0 < κ)
    {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.IsSymm)
    (x : Fin 3 → ℝ) (y : Fin 2 → ℝ)
    (hd : DifferentiableAt ℝ (signedDist F) (bodyFrameCoord x y)) (i l : Fin 2) :
    HasFDerivAt (fun x' ↦ fovBlockInfo F κ (fun _ _ ↦ Γ) x' y i l)
      (fovBlockInfoEntryFDeriv F κ Γ x y i l) x := by
  have hd_x : HasFDerivAt (fun x' ↦ signedDist F (bodyFrameCoord x' y))
      ((fderiv ℝ (signedDist F) (bodyFrameCoord x y)).comp
        (Matrix.mulVecLin (bodyFrameStateJac x y)).toContinuousLinearMap) x :=
    (hd.hasFDerivAt.comp x (hasFDerivAt_bodyFrameCoord_state x y)).congr_of_eventuallyEq
      (Eventually.of_forall fun x' ↦ rfl)
  have hcdf_x := ((hasDerivAt_gaussianCdf hκ (signedDist F (bodyFrameCoord x y))).comp_hasFDerivAt
    x hd_x).const_sub 1
  have hrot_x := (hasDerivAt_rotConjEntry Γ hΓ (x 2) i l).comp_hasFDerivAt x
    (hasFDerivAt_proj3' 2 x)
  have hprod := hcdf_x.mul hrot_x
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun dx ↦ ?_)
  simp only [fovBlockInfoEntryFDeriv, Function.comp_apply, add_apply, smul_apply, neg_apply,
    smul_eq_mul]
  ring

/-- Index map from `Fin 3` to the upper-triangular coordinates `(0, 0), (0, 1), (1, 1)` of a
$2 \times 2$ symmetric matrix. -/
def symm2Idx : Fin 3 → Fin 2 × Fin 2
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)

private lemma vec2Symm_apply_symm2Idx (A : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 3) :
    vec2Symm A r = A (symm2Idx r).1 (symm2Idx r).2 := by
  fin_cases r <;> rfl

/-- Exact $3 \times 3$ spatial Jacobian $\frac{\partial \mathbf{m}^{(j)}}{\partial \mathbf{x}}
(\mathbf{x})$ of the vectorized single-landmark sensor information matrix. -/
noncomputable def fovBlockInfoVecStateJac (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) (yj : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r k ↦
    fovBlockInfoEntryFDeriv F κ Γ x yj (symm2Idx r).1 (symm2Idx r).2 (Pi.single k 1)

private lemma hasFDerivAt_vec2Symm_fovBlockInfo (F : Set (Fin 2 → ℝ)) {κ : ℝ} (hκ : 0 < κ)
    {Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.IsSymm)
    (x : Fin 3 → ℝ) (yj : Fin 2 → ℝ)
    (hd : DifferentiableAt ℝ (signedDist F) (bodyFrameCoord x yj)) :
    HasFDerivAt (fun x' ↦ vec2Symm (fovBlockInfo F κ (fun _ _ ↦ Γ) x' yj))
      (Matrix.mulVecLin (fovBlockInfoVecStateJac F κ Γ x yj)).toContinuousLinearMap x := by
  have hL : (Matrix.mulVecLin (fovBlockInfoVecStateJac F κ Γ x yj)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun r : Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) r).comp
          (Matrix.mulVecLin (fovBlockInfoVecStateJac F κ Γ x yj)).toContinuousLinearMap := by
    ext dx r; rfl
  rw [hL, hasFDerivAt_pi]
  intro r
  have hr := hasFDerivAt_fovBlockInfo_entry F hκ hΓ x yj hd (symm2Idx r).1 (symm2Idx r).2
  refine (hr.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦
    vec2Symm_apply_symm2Idx _ r)).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)
  have hdx : dx = ∑ k : Fin 3, dx k • Pi.single k 1 := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hdx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, ContinuousLinearMap.proj_apply,
    fovBlockInfoVecStateJac, Matrix.mulVec, Matrix.of_apply, dotProduct, mul_comm]

end FoVInfoSpatialDeriv

/-! ### Full stacked Jacobians $F_k$ and $G_k$ (`Proposition 2`) -/

section MultiLandmarkRiccatiJacobians

/-- Block-diagonal Jacobian matrix $F_k = \frac{\partial \mathbf{g}}{\partial \boldsymbol{\sigma}}
= \mathrm{diag}(F_k^{(0)}, \dots, F_k^{(n_l - 1)}) \in \mathbb{R}^{(n_l \times 3) \times
(n_l \times 3)}$ of the stacked vectorized Riccati update with respect to
$\boldsymbol{\sigma}$. -/
noncomputable def riccatiBlockJacSigma {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin n_l × Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ) :
    Matrix (Fin n_l × Fin 3) (Fin n_l × Fin 3) ℝ :=
  Matrix.of fun ⟨j, i⟩ ⟨j', i'⟩ ↦
    if j = j' then
      riccati2JacSigma (fun r ↦ σ (j, r)) (vec2Symm (fovBlockInfo F κ Γ x (y j))) i i'
    else 0

/-- Stacked state Jacobian matrix $G_k = \frac{\partial \mathbf{g}}{\partial \mathbf{x}}
\in \mathbb{R}^{(n_l \times 3) \times 3}$ of the vectorized Riccati update with respect to
robot pose $\mathbf{x}$. -/
noncomputable def riccatiBlockJacState {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin n_l × Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ) :
    Matrix (Fin n_l × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun ⟨j, i⟩ k ↦
    (riccati2JacM (fun r ↦ σ (j, r))
        (vec2Symm (fovBlockInfo F κ (fun _ _ ↦ Γ) x (y j))) *
      fovBlockInfoVecStateJac F κ Γ x (y j)) i k

/-- **Proposition 2 (covariance-state Jacobian $F_k$)**: exact Fréchet derivative of
$\boldsymbol{\sigma} \mapsto \mathbf{g}(\boldsymbol{\sigma}, \mathbf{x})$ at
$\boldsymbol{\sigma}$. -/
theorem hasFDerivAt_vecblRiccatiUpdate_sigma {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin n_l × Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (hf : ∀ j, riccati2Denom (fun r ↦ σ (j, r))
      (vec2Symm (fovBlockInfo F κ Γ x (y j))) ≠ 0) :
    HasFDerivAt (fun σ' ↦ vecblRiccatiUpdate F κ Γ σ' x y)
      (Matrix.mulVecLin (riccatiBlockJacSigma F κ Γ σ x y)).toContinuousLinearMap σ := by
  have hL : (Matrix.mulVecLin (riccatiBlockJacSigma F κ Γ σ x y)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun p : Fin n_l × Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_l × Fin 3) (φ := fun _ ↦ ℝ) p).comp
          (Matrix.mulVecLin (riccatiBlockJacSigma F κ Γ σ x y)).toContinuousLinearMap := by
    ext dσ p; rfl
  rw [hL, hasFDerivAt_pi]
  rintro ⟨j, i⟩
  let sliceCLM : (Fin n_l × Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun dσ r ↦ dσ (j, r)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hcomp := (hasFDerivAt_riccati2Vec_sigma (hf j)).comp σ sliceCLM.hasFDerivAt
  have hcoord :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp
      σ hcomp
  refine (hcoord.congr_of_eventuallyEq (Eventually.of_forall fun σ' ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun dσ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, ContinuousLinearMap.proj_apply, sliceCLM, LinearMap.coe_mk,
    AddHom.coe_mk, riccatiBlockJacSigma, Matrix.mulVec, Matrix.of_apply, dotProduct,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [Ne.symm hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- **Proposition 2 (robot-state Jacobian $G_k$)**: exact Fréchet derivative of
$\mathbf{x} \mapsto \mathbf{g}(\boldsymbol{\sigma}, \mathbf{x})$ at $\mathbf{x}$ for constant
symmetric sensor covariance $\Gamma$. -/
theorem hasFDerivAt_vecblRiccatiUpdate_state {n_l : ℕ} (F : Set (Fin 2 → ℝ)) (κ : ℝ)
    (Γ : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : Fin n_l × Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin n_l → Fin 2 → ℝ)
    (hκ : 0 < κ) (hΓ : Γ.IsSymm)
    (hd : ∀ j, DifferentiableAt ℝ (signedDist F) (bodyFrameCoord x (y j)))
    (hf : ∀ j, riccati2Denom (fun r ↦ σ (j, r))
      (vec2Symm (fovBlockInfo F κ (fun _ _ ↦ Γ) x (y j))) ≠ 0) :
    HasFDerivAt (fun x' ↦ vecblRiccatiUpdate F κ (fun _ _ ↦ Γ) σ x' y)
      (Matrix.mulVecLin (riccatiBlockJacState F κ Γ σ x y)).toContinuousLinearMap x := by
  have hL : (Matrix.mulVecLin (riccatiBlockJacState F κ Γ σ x y)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun p : Fin n_l × Fin 3 ↦
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_l × Fin 3) (φ := fun _ ↦ ℝ) p).comp
          (Matrix.mulVecLin (riccatiBlockJacState F κ Γ σ x y)).toContinuousLinearMap := by
    ext dx p; rfl
  rw [hL, hasFDerivAt_pi]
  rintro ⟨j, i⟩
  have hcomp := (hasFDerivAt_riccati2Vec_m (hf j)).comp x
    (hasFDerivAt_vec2Symm_fovBlockInfo F hκ hΓ x (y j) (hd j))
  have hcoord :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp
      x hcomp
  refine (hcoord.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun dx ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, ContinuousLinearMap.proj_apply, riccatiBlockJacState,
    Matrix.mulVec, Matrix.of_apply, Matrix.mul_apply, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

end MultiLandmarkRiccatiJacobians

/-! ### Intended-domain joint non-vacuity witness -/

section IntendedDomainWitness

private lemma witness_bodyFrameCoord_bounds :
    let x₁ := diffDriveStep 1 ![0, 0, 0] ![1, 1] 0
    let q₁ := bodyFrameCoord x₁ ![2, 0]
    |q₁ 0| < 1 ∧ -2 < q₁ 1 ∧ q₁ 1 < -1 := by
  dsimp only
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h1_pos : (0 : ℝ) < 1 := by norm_num
  have h1_ne : (1 : ℝ) ≠ 0 := by norm_num
  have hsin_half_lt : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt hhalf_pos
  have hsin_half_gt : 23 / 48 < Real.sin (1 / 2) := by
    have h := Real.sin_gt_sub_cube hhalf_pos
    linarith
  have hsinc_half_lt : Real.sinc (1 / 2) < 1 := by
    rw [Real.sinc_of_ne_zero hhalf_ne]
    linarith
  have hsinc_half_gt : 23 / 24 < Real.sinc (1 / 2) := by
    rw [Real.sinc_of_ne_zero hhalf_ne]
    linarith
  have hcos_half_gt : 7 / 8 < Real.cos (1 / 2) := by
    have h := Real.one_sub_sq_div_two_lt_cos hhalf_ne
    linarith
  have hcos_half_le : Real.cos (1 / 2) ≤ 1 := Real.cos_le_one _
  have hsin_1_lt : Real.sin 1 < 1 := Real.sin_lt h1_pos
  have hsin_1_gt : 5 / 6 < Real.sin 1 := by
    have h := Real.sin_gt_sub_cube h1_pos
    linarith
  have hcos_1_gt : 1 / 2 < Real.cos 1 := by
    have h := Real.one_sub_sq_div_two_lt_cos h1_ne
    linarith
  have hcos_1_le : Real.cos 1 ≤ 1 := Real.cos_le_one _
  have hx0_eval : diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 0 =
      Real.sinc (1 / 2) * Real.cos (1 / 2) := by
    simp
  have hx1_eval : diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 1 =
      Real.sinc (1 / 2) * Real.sin (1 / 2) := by
    simp
  have hx2_eval : diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 2 = 1 := by
    simp
  have hx0_lt : diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 0 < 1 := by
    rw [hx0_eval]; nlinarith
  have hx0_gt : 161 / 192 < diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 0 := by
    rw [hx0_eval]; nlinarith
  have hx1_lt : diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 1 < 1 / 2 := by
    rw [hx1_eval]; nlinarith
  have hx1_gt : 2 / 5 < diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 1 := by
    rw [hx1_eval]; nlinarith
  have hq0_eval : bodyFrameCoord (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0] 0 =
      Real.cos 1 * (2 - diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 0) -
        Real.sin 1 * diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 1 := by
    rw [bodyFrameCoord_def, rot2D_def]
    simp [hx2_eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hq1_eval : bodyFrameCoord (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0] 1 =
      -Real.sin 1 * (2 - diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 0) -
        Real.cos 1 * diffDriveStep 1 ![0, 0, 0] ![1, 1] 0 1 := by
    rw [bodyFrameCoord_def, rot2D_def]
    simp [hx2_eval, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hq0_eval]; nlinarith
  · rw [hq0_eval]; nlinarith
  · rw [hq1_eval]; nlinarith
  · rw [hq1_eval]; nlinarith

private lemma toEuclid2_ofLp (q : Fin 2 → ℝ) (i : Fin 2) :
    (toEuclid2 q).ofLp i = q i := rfl

private lemma signedDist_ball5_eq_of_box {q : Fin 2 → ℝ}
    (hq0 : |q 0| < 1) (hq1_lo : -2 < q 1) (hq1_hi : q 1 < -1) :
    signedDist (Metric.ball (0 : Fin 2 → ℝ) 5) q = -5 - q 1 := by
  classical
  have hq_mem : q ∈ Metric.ball (0 : Fin 2 → ℝ) 5 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using hq0.trans (by norm_num)
    · have hq1_eq : q ⟨1, by omega⟩ = q 1 := rfl
      rw [Real.norm_eq_abs, hq1_eq, abs_lt]
      constructor <;> linarith
  have himg : frontier (toEuclid2 '' Metric.ball (0 : Fin 2 → ℝ) 5) =
      toEuclid2 '' frontier (Metric.ball (0 : Fin 2 → ℝ) 5) :=
    (toEuclid2.toHomeomorph.image_frontier _).symm
  have hz_mem : (![q 0, -5] : Fin 2 → ℝ) ∈ frontier (Metric.ball (0 : Fin 2 → ℝ) 5) := by
    rw [frontier]
    refine ⟨?_, ?_⟩
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ ↦ ![q 0, -5 + 1 / ((n : ℝ) + 1)], fun n ↦ ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
        intro i
        fin_cases i
        · simpa [Real.norm_eq_abs] using hq0.trans (by norm_num)
        · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one hn1]; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hpos1 : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn1
          have hv1 : (![q 0, -5 + 1 / ((n : ℝ) + 1)] : Fin 2 → ℝ) ⟨1, by omega⟩ =
              -5 + 1 / ((n : ℝ) + 1) := rfl
          dsimp only
          rw [Real.norm_eq_abs, hv1, abs_lt]
          constructor <;> linarith
      · rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · exact tendsto_const_nhds
        · simpa using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_zero_right,
        pi_norm_lt_iff (by norm_num), not_forall]
      refine ⟨1, ?_⟩
      simp
  have hinf : Metric.infDist (toEuclid2 q)
      (frontier (toEuclid2 '' Metric.ball (0 : Fin 2 → ℝ) 5)) = 5 + q 1 := by
    rw [himg]
    refine le_antisymm ?_ ?_
    · have hle := Metric.infDist_le_dist_of_mem (x := toEuclid2 q)
        (Set.mem_image_of_mem toEuclid2 hz_mem)
      have hdist : dist (toEuclid2 q) (toEuclid2 ![q 0, -5]) = 5 + q 1 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hc0 : (toEuclid2 q - toEuclid2 ![q 0, -5]).ofLp 0 = 0 := by
          simp [toEuclid2_ofLp]
        have hc1 : (toEuclid2 q - toEuclid2 ![q 0, -5]).ofLp 1 = q 1 + 5 := by
          simp [toEuclid2_ofLp]
        simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_add]
        rw [Real.sqrt_sq (by linarith)]
        ring
      rwa [hdist] at hle
    · refine (Metric.le_infDist ⟨toEuclid2 ![q 0, -5],
        Set.mem_image_of_mem toEuclid2 hz_mem⟩).mpr ?_
      rintro _ ⟨z, hz, rfl⟩
      have hzs : z ∈ Metric.sphere (0 : Fin 2 → ℝ) 5 :=
        Metric.frontier_ball_subset_sphere hz
      rw [Metric.mem_sphere, dist_zero_right] at hzs
      have h0 : |z 0| ≤ 5 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm z 0).trans hzs.le
      have h1 : |z 1| ≤ 5 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm z 1).trans hzs.le
      have hmax : max |z 0| |z 1| = 5 := by
        by_contra hne
        have hlt : max |z 0| |z 1| < 5 := lt_of_le_of_ne (max_le h0 h1) hne
        have hlt' : ‖z‖ < 5 := by
          rw [pi_norm_lt_iff (by norm_num)]
          intro i
          fin_cases i
          · exact (le_max_left _ _).trans_lt hlt
          · exact (le_max_right _ _).trans_lt hlt
        linarith
      have hcoord_le : ∀ i : Fin 2, |q i - z i| ≤ dist (toEuclid2 q) (toEuclid2 z) := by
        intro i
        rw [dist_eq_norm]
        have hle := PiLp.norm_apply_le (toEuclid2 q - toEuclid2 z) i
        simpa [WithLp.ofLp_sub, toEuclid2_ofLp, Real.norm_eq_abs] using hle
      rcases max_eq_iff.mp hmax with ⟨hz0, _⟩ | ⟨hz1, _⟩
      · have h4 : 4 ≤ |q 0 - z 0| := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 5) |>.mp hz0 with h5 | hm5
          · rw [abs_of_nonpos (by linarith [abs_lt.mp hq0])]; linarith [abs_lt.mp hq0]
          · rw [abs_of_nonneg (by linarith [abs_lt.mp hq0])]; linarith [abs_lt.mp hq0]
        linarith [hcoord_le 0]
      · have h5 : 5 + q 1 ≤ |q 1 - z 1| := by
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 5) |>.mp hz1 with h5 | hm5
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        linarith [hcoord_le 1]
  rw [signedDist_def]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hq_mem), hinf]
  ring

private lemma differentiableAt_signedDist_ball5_witness :
    DifferentiableAt ℝ (signedDist (Metric.ball (0 : Fin 2 → ℝ) 5))
      (bodyFrameCoord (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0]) := by
  obtain ⟨hq0, hq1_lo, hq1_hi⟩ := witness_bodyFrameCoord_bounds
  let U : Set (Fin 2 → ℝ) := {q | |q 0| < 1 ∧ -2 < q 1 ∧ q 1 < -1}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const))
  have hq_U : bodyFrameCoord (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0] ∈ U :=
    ⟨hq0, hq1_lo, hq1_hi⟩
  have hev : signedDist (Metric.ball (0 : Fin 2 → ℝ) 5) =ᶠ[𝓝
      (bodyFrameCoord (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0])]
      fun q : Fin 2 → ℝ ↦ -5 - q 1 := by
    filter_upwards [hU_open.mem_nhds hq_U] with q ⟨h0, h1l, h1u⟩
    exact signedDist_ball5_eq_of_box h0 h1l h1u
  have hlin : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ -5 - q 1)
      (bodyFrameCoord (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0]) :=
    (differentiableAt_const (-5 : ℝ)).sub
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).differentiableAt)
  exact hlin.congr_of_eventuallyEq hev

private lemma posDef_one_two : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
  rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp)]
  have hinner : ∀ i : Fin 2,
      (v.sum fun j vj ↦ star (v i) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * vj) = v i ^ 2 := by
    intro i
    rw [Finsupp.sum_fintype v _ (fun _ ↦ by simp), Fin.sum_univ_two]
    fin_cases i <;> simp [Matrix.one_apply, sq]
  simp_rw [hinner, Fin.sum_univ_two]
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext i
    fin_cases i <;> simp [hall.1, hall.2]
  rcases hv01 with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
  · linarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1]

/-- Intended-domain joint non-vacuity witness for active SLAM (`n_l = 1`, `τ = 1`, `κ = 1`,
`x₀ = ![0, 0, 0]`, `u₀ = ![1, 1]`, `y₀ = fun _ ↦ ![2, 0]`, `F = Metric.ball 0 5`, `Γ = 1`,
`S₀ = fun _ ↦ 1`): simultaneously establishes positive definiteness of the prior covariance,
positivity of the Riccati denominator, exact matrix-inverse agreement of `riccati2Vec`,
differentiability of `signedDist F` at the propagated landmark body-frame coordinate, and both
Fréchet derivative identities of Proposition 2 (`F_k` and `G_k`). -/
theorem intendedDomain_slam_joint_witness :
    let F : Set (Fin 2 → ℝ) := Metric.ball 0 5
    let κ : ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₀ : Fin 3 → ℝ := ![0, 0, 0]
    let u₀ : Fin 2 → ℝ := ![1, 1]
    let y₀ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![2, 0]
    let S₀ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let x₁ := diffDriveStep 1 x₀ u₀ 0
    let σ₀ := vecbl S₀
    let m₁ := vec2Symm (fovBlockInfo F κ (fun _ _ ↦ Γ) x₁ (y₀ 0))
    (S₀ 0).PosDef ∧
      0 < riccati2Denom (vec2Symm (S₀ 0)) m₁ ∧
      riccati2Vec (vec2Symm (S₀ 0)) m₁ =
        vec2Symm (((unvec2Symm (vec2Symm (S₀ 0)))⁻¹ + unvec2Symm m₁)⁻¹) ∧
      DifferentiableAt ℝ (signedDist F) (bodyFrameCoord x₁ (y₀ 0)) ∧
      HasFDerivAt (fun σ' ↦ vecblRiccatiUpdate F κ (fun _ _ ↦ Γ) σ' x₁ y₀)
        (Matrix.mulVecLin (riccatiBlockJacSigma F κ (fun _ _ ↦ Γ) σ₀ x₁ y₀)).toContinuousLinearMap
        σ₀ ∧
      HasFDerivAt (fun x' ↦ vecblRiccatiUpdate F κ (fun _ _ ↦ Γ) σ₀ x' y₀)
        (Matrix.mulVecLin (riccatiBlockJacState F κ Γ σ₀ x₁ y₀)).toContinuousLinearMap
        x₁ := by
  dsimp only
  have hS₀ : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := posDef_one_two
  have hΓ : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := posDef_one_two
  have hΓ_symm : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := Matrix.isSymm_one
  have hσ_pd : (unvec2Symm (vec2Symm (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := by
    rw [unvec2Symm_vec2Symm hS₀.isHermitian.isSymm]
    exact hS₀
  have hM_psd : (fovBlockInfo (Metric.ball (0 : Fin 2 → ℝ) 5) 1
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0]).PosSemidef :=
    posSemidef_fovBlockInfo _ 1 _ _ _ hΓ
  have hm_psd : (unvec2Symm (vec2Symm (fovBlockInfo (Metric.ball (0 : Fin 2 → ℝ) 5) 1
      (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0]))).PosSemidef := by
    rw [unvec2Symm_vec2Symm hM_psd.isHermitian.isSymm]
    exact hM_psd
  have hdenom_pos : 0 < riccati2Denom (vec2Symm (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (vec2Symm (fovBlockInfo (Metric.ball (0 : Fin 2 → ℝ) 5) 1
        (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0) ![2, 0])) :=
    riccati2Denom_pos hσ_pd hm_psd
  have hd : ∀ j : Fin 1, DifferentiableAt ℝ (signedDist (Metric.ball (0 : Fin 2 → ℝ) 5))
      (bodyFrameCoord (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0)
        ((fun _ : Fin 1 ↦ ![2, 0]) j)) := by
    intro j; fin_cases j; exact differentiableAt_signedDist_ball5_witness
  have hf : ∀ j : Fin 1, riccati2Denom
      (fun r ↦ vecbl (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (j, r))
      (vec2Symm (fovBlockInfo (Metric.ball (0 : Fin 2 → ℝ) 5) 1
        (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (diffDriveStep 1 ![0, 0, 0] ![1, 1] 0)
        ((fun _ : Fin 1 ↦ ![2, 0]) j))) ≠ 0 := by
    intro j; fin_cases j; exact hdenom_pos.ne'
  refine ⟨hS₀, hdenom_pos, riccati2Vec_eq_vec2Symm_inv_add hσ_pd hm_psd, hd 0,
    hasFDerivAt_vecblRiccatiUpdate_sigma _ 1 _ _ _ _ hf,
    hasFDerivAt_vecblRiccatiUpdate_state _ 1 1 _ _ _ zero_lt_one hΓ_symm hd hf⟩

end IntendedDomainWitness

end Papers.arxiv_2110_07546
