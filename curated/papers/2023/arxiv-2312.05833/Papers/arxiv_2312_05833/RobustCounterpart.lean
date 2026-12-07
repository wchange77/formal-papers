module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Robust Covariance Control for Uncertain Linear Systems", arXiv:2312.05833 (v1),
   https://arxiv.org/abs/2312.05833. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.UncertainLMI
public import Papers.arxiv_2312_05833.DataDrivenSteering
public import Papers.arxiv_2312_05833.UncertaintyQuantification

/-!
# Robust Data-Driven Covariance Steering and Tractable LMI Robust Counterpart

This module formalizes Section 5 of Joshua Pilipovsky and Panagiotis
Tsiotras, *Data-Driven Robust Covariance Control for Uncertain Linear Systems*
(`arXiv:2312.05833v1`), proved under standard Lean axioms:

1. **Section 5 & Theorem 4 — Uncertain Linear Matrix Inequalities
   and Global Tractable LMI Robust Counterpart**:
   - Transparent paper-namespace instantiations (`l2UncertaintySet`, `uncertainLinearLMI`,
     `robustCounterpartLMI`) of the general theory in `PaperLib.Optimization.Conic.UncertainLMI`.
   - Exact worst-case Euclidean-norm characterization (`forall_posSemidef_uncertainLinearLMI_iff`),
     unconditional sufficiency (`posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI`),
     positive-multiplier Schur-complement and Loewner characterizations
     (`posSemidef_robustCounterpartLMI_iff_of_pos`,
     `posSemidef_robustCounterpartLMI_iff_loewner_of_pos`), and the exact global uniform-multiplier
     robust counterpart equivalence
     (`forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI`).
2. **Subsection 5.1 — Problem Formulation and Exact Robust
   DD-CS Equivalence**:
   - Nominal covariance LMI $\hat{G}_k^\Sigma$ (`nominalCovLMI`),
     perturbation covariance LMI $\Delta G_k^\Sigma(\Delta\Xi_{0,T})$ (`perturbationCovLMI`),
     and exact additive decomposition
     $C_k^{(2)}(\Xi_{0,T}) = \hat{G}_k^\Sigma(\hat{\Xi}_{0,T}) +
     \Delta G_k^\Sigma(\Delta\Xi_{0,T})$
     (`ddcsLMI₂_eq_nominalCovLMI_add_perturbationCovLMI`).
   - Linear uncertainty factorization
     $\Delta G_k^\Sigma = L(S_k)^\intercal \Delta\Xi_{0,T}^\intercal R +
     R^\intercal \Delta\Xi_{0,T} L(S_k)$
     (`perturbationCovLMI_eq_linear_factorization`) with
     $L(S_k) = [0_{T, n},\; -S_k]$ (`covPerturbL`) and $R = [I_n,\; 0_n]$ (`covPerturbR`,
     nonvanishing `covPerturbR_ne_zero`).
   - Step-$k$ tractable robust DD-CS LMI (`robustDDCSLMI`, equation (27)), exact global equivalence
     `forall_posSemidef_ddcsLMI₂_iff_exists_robustDDCSLMI`, finite-horizon feasibility and
     optimality (`IsRobustDDCSFeasible`, `IsRobustDDCSOptimal`), and convexity of the robust
     feasible set (`convex_setOf_isRobustDDCSFeasible`).
3. **End-to-End Deterministic, Closed-Loop, and Probabilistic Guarantees**:
   - Deterministic feasibility transfer
     (`IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet`), one-step and
     multi-step closed-loop covariance domination and cost bounds
     (`IsRobustDDCSFeasible.covNext_le_and_covCost_le_of_mem_spectralUncertaintySet`,
     `IsRobustDDCSFeasible.actualCovTraj_le_and_covCost_le_of_mem_spectralUncertaintySet`),
     Corollary 2 ellipsoidal-error robustness
     (`IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_ellipsoid`), and unconditional
     $(1 - \delta)$-probability satisfaction for all $\delta > 0$ under both nondegenerate
     `gaussianErrorMeasure S_Δ` (`IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_ge`) and the
     exact singular MLE error law `gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)`
     (`IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_mleErrorCov_ge`).
-/

public section

noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix MatrixOrder Kronecker RealInnerProductSpace

namespace Papers.arxiv_2312_05833

/-! ### Section 5: Uncertain LMIs and Tractable Robust Counterpart (Theorem 4) -/

section UncertainLMIRobustCounterpart

variable {p q d : Type*}

/-- The unstructured spectral-norm uncertainty set
$\mathcal{Z}(\rho) := \{\Pi \in \mathbb{R}^{p \times q} \mid \|\Pi\| \le \rho\}$ from Theorem 4,
delegating to `Matrix.l2UncertaintySet`. -/
abbrev l2UncertaintySet [Fintype p] [Fintype q] [DecidableEq q] (ρ : ℝ) : Set (Matrix p q ℝ) :=
  Matrix.l2UncertaintySet ρ

/-- Definitional expansion of `l2UncertaintySet`. -/
theorem l2UncertaintySet_def [Fintype p] [Fintype q] [DecidableEq q] (ρ : ℝ) :
    l2UncertaintySet (p := p) (q := q) ρ =
      (by open scoped Matrix.Norms.L2Operator in exact {Δ | ‖Δ‖ ≤ ρ}) :=
  Matrix.l2UncertaintySet_def ρ

/-- When $q = \mathrm{Fin}\ T$, `l2UncertaintySet ρ` coincides with `spectralUncertaintySet ρ`. -/
@[simp, grind =]
theorem l2UncertaintySet_eq_spectralUncertaintySet [Fintype p] (T : ℕ) (ρ : ℝ) :
    l2UncertaintySet (p := p) (q := Fin T) ρ = spectralUncertaintySet (n := p) (T := T) ρ := by
  rw [l2UncertaintySet_def, spectralUncertaintySet_def]

/-- For $\rho \ge 0$, the zero perturbation matrix belongs to `l2UncertaintySet ρ`. -/
theorem zero_mem_l2UncertaintySet [Fintype p] [Fintype q] [DecidableEq q] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Matrix p q ℝ) ∈ l2UncertaintySet (p := p) (q := q) ρ :=
  Matrix.zero_mem_l2UncertaintySet hρ

/-- Matrix transpose preserves membership in `l2UncertaintySet ρ`. -/
theorem transpose_mem_l2UncertaintySet_iff [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Δ : Matrix p q ℝ) (ρ : ℝ) :
    Δᵀ ∈ l2UncertaintySet (p := q) (q := p) ρ ↔ Δ ∈ l2UncertaintySet (p := p) (q := q) ρ :=
  Matrix.transpose_mem_l2UncertaintySet_iff

/-- Uncertain linear matrix inequality matrix
$\mathcal{A}(\hat{A}, L, R, \Pi) := \hat{A} + L^\intercal \Pi R + R^\intercal \Pi^\intercal L$
from equation (22), delegating to
`Matrix.uncertainLinearLMI`. -/
abbrev uncertainLinearLMI [Fintype p] [Fintype q] (A_hat : Matrix d d ℝ)
    (L : Matrix p d ℝ) (R : Matrix q d ℝ) (Δ : Matrix p q ℝ) : Matrix d d ℝ :=
  Matrix.uncertainLinearLMI A_hat L R Δ

/-- Definitional expansion of `uncertainLinearLMI`. -/
theorem uncertainLinearLMI_def [Fintype p] [Fintype q] (A_hat : Matrix d d ℝ)
    (L : Matrix p d ℝ) (R : Matrix q d ℝ) (Δ : Matrix p q ℝ) :
    uncertainLinearLMI A_hat L R Δ = A_hat + Lᵀ * Δ * R + Rᵀ * Δᵀ * L :=
  Matrix.uncertainLinearLMI_def A_hat L R Δ

/-- At $\Pi = 0$, `uncertainLinearLMI A_hat L R 0` reduces to the nominal matrix `A_hat`. -/
theorem uncertainLinearLMI_zero [Fintype p] [Fintype q] (A_hat : Matrix d d ℝ)
    (L : Matrix p d ℝ) (R : Matrix q d ℝ) :
    uncertainLinearLMI A_hat L R 0 = A_hat :=
  Matrix.uncertainLinearLMI_zero A_hat L R

/-- Whenever `A_hat` is symmetric, `uncertainLinearLMI A_hat L R Δ` is symmetric. -/
theorem isSymm_uncertainLinearLMI [Fintype p] [Fintype q] {A_hat : Matrix d d ℝ}
    (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (Δ : Matrix p q ℝ) :
    (uncertainLinearLMI A_hat L R Δ).IsSymm :=
  Matrix.isSymm_uncertainLinearLMI hA L R Δ

/-- Quadratic form expansion of `uncertainLinearLMI A_hat L R Δ` on a test vector
$z \in \mathbb{R}^d$:
$z^\intercal \mathcal{A}(\hat{A}, L, R, \Pi) z =
z^\intercal \hat{A} z + 2 (L z)^\intercal \Pi (R z)$. -/
theorem dotProduct_uncertainLinearLMI_mulVec [Fintype p] [Fintype q] [Fintype d]
    (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (Δ : Matrix p q ℝ) (z : d → ℝ) :
    z ⬝ᵥ uncertainLinearLMI A_hat L R Δ *ᵥ z =
      z ⬝ᵥ A_hat *ᵥ z + 2 * ((L *ᵥ z) ⬝ᵥ (Δ *ᵥ (R *ᵥ z))) :=
  Matrix.dotProduct_uncertainLinearLMI_mulVec A_hat L R Δ z

/-- Tractable LMI robust counterpart matrix
$$\begin{bmatrix} \lambda I_p & \rho L \\ \rho L^\intercal & \hat{A} - \lambda R^\intercal R
\end{bmatrix}$$
from Theorem 4, equation (23), delegating to
`Matrix.robustCounterpartLMI`. -/
abbrev robustCounterpartLMI [DecidableEq p] [Fintype q] (A_hat : Matrix d d ℝ)
    (L : Matrix p d ℝ) (R : Matrix q d ℝ) (ρ lam : ℝ) : Matrix (p ⊕ d) (p ⊕ d) ℝ :=
  Matrix.robustCounterpartLMI A_hat L R ρ lam

/-- Definitional expansion of `robustCounterpartLMI`. -/
theorem robustCounterpartLMI_def [DecidableEq p] [Fintype q] (A_hat : Matrix d d ℝ)
    (L : Matrix p d ℝ) (R : Matrix q d ℝ) (ρ lam : ℝ) :
    robustCounterpartLMI A_hat L R ρ lam =
      Matrix.fromBlocks (lam • (1 : Matrix p p ℝ)) (ρ • L) (ρ • Lᵀ) (A_hat - lam • (Rᵀ * R)) :=
  Matrix.robustCounterpartLMI_def A_hat L R ρ lam

/-- Whenever `A_hat` is symmetric, `robustCounterpartLMI A_hat L R ρ lam` is symmetric. -/
theorem isSymm_robustCounterpartLMI [DecidableEq p] [Fintype q] {A_hat : Matrix d d ℝ}
    (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ) (ρ lam : ℝ) :
    (robustCounterpartLMI A_hat L R ρ lam).IsSymm :=
  Matrix.isSymm_robustCounterpartLMI hA L R ρ lam

/-- Quadratic form expansion of `robustCounterpartLMI A_hat L R ρ lam` on `Sum.elim w z`:
$$\begin{bmatrix} w \\ z \end{bmatrix}^\intercal M_{\mathrm{RC}}
\begin{bmatrix} w \\ z \end{bmatrix} =
\lambda (w \cdot w) + 2 \rho (w \cdot (L z)) + z^\intercal \hat{A} z -
\lambda ((R z) \cdot (R z)).$$ -/
theorem sumElim_dotProduct_robustCounterpartLMI_mulVec [Fintype p] [DecidableEq p]
    [Fintype q] [Fintype d] (A_hat : Matrix d d ℝ) (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    (ρ lam : ℝ) (w : p → ℝ) (z : d → ℝ) :
    Sum.elim w z ⬝ᵥ robustCounterpartLMI A_hat L R ρ lam *ᵥ Sum.elim w z =
      lam * (w ⬝ᵥ w) + 2 * ρ * (w ⬝ᵥ (L *ᵥ z)) + z ⬝ᵥ A_hat *ᵥ z -
        lam * ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) :=
  Matrix.sumElim_dotProduct_robustCounterpartLMI_mulVec A_hat L R ρ lam w z

/-- **Exact worst-case norm characterization of the uncertain linear LMI**: for symmetric $\hat{A}$
and $\rho \ge 0$, $\mathcal{A}(\hat{A}, L, R, \Pi) \succeq 0$ holds for all $\Pi \in
\mathcal{Z}(\rho)$ if and only if
$2 \rho \sqrt{(L z) \cdot (L z)} \sqrt{(R z) \cdot (R z)} \le z^\intercal \hat{A} z$
for all $z \in \mathbb{R}^d$. -/
theorem forall_posSemidef_uncertainLinearLMI_iff [Fintype p] [Fintype q] [DecidableEq q] [Fintype d]
    {A_hat : Matrix d d ℝ} (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ Δ ∈ l2UncertaintySet (p := p) (q := q) ρ, (uncertainLinearLMI A_hat L R Δ).PosSemidef) ↔
      ∀ z : d → ℝ,
        2 * ρ * Real.sqrt ((L *ᵥ z) ⬝ᵥ (L *ᵥ z)) * Real.sqrt ((R *ᵥ z) ⬝ᵥ (R *ᵥ z)) ≤
          z ⬝ᵥ A_hat *ᵥ z :=
  Matrix.forall_posSemidef_uncertainLinearLMI_iff hA L R hρ

/-- **Theorem 4 (robust counterpart LMI sufficiency)**: if
$\lambda \ge 0$ and the tractable LMI robust counterpart (23) holds, then the uncertain linear LMI
(22) holds for every perturbation $\Pi \in \mathcal{Z}(\rho)$. -/
theorem posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Finite d]
    {A_hat : Matrix d d ℝ} {L : Matrix p d ℝ} {R : Matrix q d ℝ}
    {ρ lam : ℝ} (hlam : 0 ≤ lam)
    (hRC : (robustCounterpartLMI A_hat L R ρ lam).PosSemidef)
    {Δ : Matrix p q ℝ} (hΔ : Δ ∈ l2UncertaintySet (p := p) (q := q) ρ) :
    (uncertainLinearLMI A_hat L R Δ).PosSemidef :=
  Matrix.posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI hlam hRC hΔ

/-- **Schur-complement characterization of the tractable robust counterpart LMI**: for
$\lambda > 0$, the block LMI (23) holds if and only if
$\hat{A} - \lambda R^\intercal R - \frac{\rho^2}{\lambda} L^\intercal L \succeq 0$. -/
theorem posSemidef_robustCounterpartLMI_iff_of_pos
    [Fintype p] [DecidableEq p] [Fintype q] [Finite d]
    {A_hat : Matrix d d ℝ} (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    {ρ lam : ℝ} (hlam : 0 < lam) :
    (robustCounterpartLMI A_hat L R ρ lam).PosSemidef ↔
      (A_hat - lam • (Rᵀ * R) - (ρ ^ 2 / lam) • (Lᵀ * L)).PosSemidef :=
  Matrix.posSemidef_robustCounterpartLMI_iff_of_pos L R hlam

/-- **Loewner-order Schur-complement equivalence for the robust counterpart LMI**: for
$\lambda > 0$, `robustCounterpartLMI A_hat L R ρ lam` is positive semidefinite if and only if
$\lambda R^\intercal R + (\rho^2 / \lambda) L^\intercal L \le \hat{A}$. -/
theorem posSemidef_robustCounterpartLMI_iff_loewner_of_pos
    [Fintype p] [DecidableEq p] [Fintype q] [Finite d]
    {A_hat : Matrix d d ℝ} (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    {ρ lam : ℝ} (hlam : 0 < lam) :
    (robustCounterpartLMI A_hat L R ρ lam).PosSemidef ↔
      lam • (Rᵀ * R) + (ρ ^ 2 / lam) • (Lᵀ * L) ≤ A_hat :=
  Matrix.posSemidef_robustCounterpartLMI_iff_loewner_of_pos L R hlam

/-- **Theorem 4 — Exact Global Robust Counterpart Equivalence**:
for symmetric $\hat{A}$, radius $\rho \ge 0$, and under the sharp nondegeneracy condition
$\rho = 0 \lor R \ne 0$, the uncertain linear LMI $\mathcal{A}(\hat{A}, L, R, \Pi) \succeq 0$
holds for all $\Pi \in \mathcal{Z}(\rho)$ if and only if there exists a uniform scalar multiplier
$\lambda \ge 0$ such that the tractable LMI robust counterpart (23) is positive semidefinite. -/
theorem forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Finite d]
    {A_hat : Matrix d d ℝ} (hA : A_hat.IsSymm) (L : Matrix p d ℝ) (R : Matrix q d ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hR : ρ = 0 ∨ R ≠ 0) :
    (∀ Δ ∈ l2UncertaintySet (p := p) (q := q) ρ,
      (uncertainLinearLMI A_hat L R Δ).PosSemidef) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (robustCounterpartLMI A_hat L R ρ lam).PosSemidef :=
  Matrix.forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI hA L R hρ hR

end UncertainLMIRobustCounterpart

/-! ### Subsection 5.1: Problem Formulation and Robust DD-CS LMI Counterpart -/

section RobustDDCSFormulation

variable {n m d : Type*} {T : ℕ}

/-- Nominal covariance LMI matrix $\hat{G}_k^\Sigma$ from equation (24):
$$\hat{G}_k^\Sigma = \begin{bmatrix} \Sigma_{k+1} - \Sigma_\xi &
(X_{1,T} - \hat{\Xi}_{0,T}) S_k \\ S_k^\intercal (X_{1,T} - \hat{\Xi}_{0,T})^\intercal &
\Sigma_k \end{bmatrix}.$$ -/
def nominalCovLMI (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ_hat : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (Sig_next - Sig_ξ) ((X₁ - Ξ_hat) * S_k) (S_kᵀ * (X₁ - Ξ_hat)ᵀ) Sig_k

/-- Definitional expansion of `nominalCovLMI`. -/
theorem nominalCovLMI_def (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ_hat : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) :
    nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k =
      Matrix.fromBlocks (Sig_next - Sig_ξ) ((X₁ - Ξ_hat) * S_k) (S_kᵀ * (X₁ - Ξ_hat)ᵀ) Sig_k := by
  rfl

/-- `nominalCovLMI` coincides with `ddcsLMI₂` evaluated at the nominal noise estimate `Ξ_hat`. -/
@[simp, grind =]
theorem nominalCovLMI_eq_ddcsLMI₂ (Sig_next Sig_ξ : Matrix n n ℝ)
    (X₁ Ξ_hat : Matrix n (Fin T) ℝ) (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) :
    nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k =
      ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k := by
  rw [nominalCovLMI_def, ddcsLMI₂_def]

/-- Whenever `Sig_next`, `Sig_ξ`, and `Sig_k` are symmetric, `nominalCovLMI` is symmetric. -/
theorem isSymm_nominalCovLMI {Sig_next Sig_ξ : Matrix n n ℝ}
    (hSig_next : Sig_next.IsSymm) (hSig_ξ : Sig_ξ.IsSymm)
    (X₁ Ξ_hat : Matrix n (Fin T) ℝ) (S_k : Matrix (Fin T) n ℝ)
    {Sig_k : Matrix n n ℝ} (hSig_k : Sig_k.IsSymm) :
    (nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k).IsSymm := by
  rw [nominalCovLMI_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_sub,
    hSig_next.eq, hSig_ξ.eq, hSig_k.eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Perturbation covariance LMI matrix $\Delta G_k^\Sigma(\Delta\Xi_{0,T}, S_k)$ from equation (25):
$$\Delta G_k^\Sigma = \begin{bmatrix} 0_n & -\Delta\Xi_{0,T} S_k \\
-S_k^\intercal \Delta\Xi_{0,T}^\intercal & 0_n \end{bmatrix}.$$ -/
def perturbationCovLMI (ΔΞ : Matrix n (Fin T) ℝ) (S_k : Matrix (Fin T) n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 (-(ΔΞ * S_k)) (-(S_kᵀ * ΔΞᵀ)) 0

/-- Definitional expansion of `perturbationCovLMI`. -/
theorem perturbationCovLMI_def (ΔΞ : Matrix n (Fin T) ℝ) (S_k : Matrix (Fin T) n ℝ) :
    perturbationCovLMI ΔΞ S_k = Matrix.fromBlocks 0 (-(ΔΞ * S_k)) (-(S_kᵀ * ΔΞᵀ)) 0 := by
  rfl

/-- At $\Delta\Xi_{0,T} = 0$, `perturbationCovLMI 0 S_k` vanishes. -/
@[simp, grind =]
theorem perturbationCovLMI_zero (S_k : Matrix (Fin T) n ℝ) :
    perturbationCovLMI (0 : Matrix n (Fin T) ℝ) S_k = 0 := by
  ext (i | i) (j | j) <;> simp [perturbationCovLMI_def]

/-- **Additive decomposition of the covariance LMI $C_k^{(2)}$**: for any true noise realization
$\Xi_{0,T}$ and nominal estimate $\hat{\Xi}_{0,T}$ with error
$\Delta\Xi_{0,T} = \Xi_{0,T} - \hat{\Xi}_{0,T}$,
$C_k^{(2)}(\Xi_{0,T}) = \hat{G}_k^\Sigma(\hat{\Xi}_{0,T}) + \Delta G_k^\Sigma(\Delta\Xi_{0,T})$. -/
theorem ddcsLMI₂_eq_nominalCovLMI_add_perturbationCovLMI
    (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ₀ Ξ_hat : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) :
    ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k =
      nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k +
        perturbationCovLMI (Ξ₀ - Ξ_hat) S_k := by
  have hsub : X₁ - Ξ₀ = (X₁ - Ξ_hat) - (Ξ₀ - Ξ_hat) := by abel
  rw [ddcsLMI₂_def, nominalCovLMI_def, perturbationCovLMI_def, Matrix.fromBlocks_add,
    add_zero, add_zero, hsub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
  simp only [sub_eq_add_neg]

/-- Left factorization matrix $L(S_k) := \begin{bmatrix} 0_{T, n} & -S_k \end{bmatrix} \in
\mathbb{R}^{T \times (n \oplus n)}$ from equation (26),
satisfying $L(S_k)^\intercal = \begin{bmatrix} 0_{n, T} \\ -S_k^\intercal \end{bmatrix}$. -/
def covPerturbL (S_k : Matrix (Fin T) n ℝ) : Matrix (Fin T) (n ⊕ n) ℝ :=
  Matrix.fromCols 0 (-S_k)

/-- Definitional expansion of `covPerturbL`. -/
theorem covPerturbL_def (S_k : Matrix (Fin T) n ℝ) :
    covPerturbL S_k = Matrix.fromCols 0 (-S_k) := by
  rfl

/-- Right factorization matrix $R := \begin{bmatrix} I_n & 0_n \end{bmatrix} \in
\mathbb{R}^{n \times (n \oplus n)}$ from equation (26),
satisfying $R^\intercal = \begin{bmatrix} I_n \\ 0_n \end{bmatrix}$. -/
def covPerturbR [DecidableEq n] : Matrix n (n ⊕ n) ℝ :=
  Matrix.fromCols 1 0

/-- Definitional expansion of `covPerturbR`. -/
theorem covPerturbR_def [DecidableEq n] :
    covPerturbR (n := n) = Matrix.fromCols 1 0 := by
  rfl

/-- Whenever the state space index type `n` is nonempty, the factorization matrix
`covPerturbR = [I_n, 0_n]` is nonzero. -/
theorem covPerturbR_ne_zero [Nonempty n] [DecidableEq n] : covPerturbR (n := n) ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty n›
  have hi := congrFun (congrFun h i) (Sum.inl i)
  simp [covPerturbR_def] at hi

/-- Block form of $R^\intercal R = \begin{bmatrix} I_n & 0 \\ 0 & 0 \end{bmatrix}$. -/
theorem covPerturbR_transpose_mul_self [Fintype n] [DecidableEq n] :
    (covPerturbR (n := n))ᵀ * covPerturbR (n := n) =
      Matrix.fromBlocks (1 : Matrix n n ℝ) 0 0 0 := by
  ext (i | i) (j | j) <;>
    simp [covPerturbR_def, Matrix.mul_apply, Matrix.one_apply, eq_comm]

/-- **Equation (26)**: exact linear factorization of the
perturbation covariance matrix:
$$\Delta G_k^\Sigma(\Delta\Xi_{0,T}, S_k) =
L(S_k)^\intercal \Delta\Xi_{0,T}^\intercal R + R^\intercal \Delta\Xi_{0,T} L(S_k).$$ -/
theorem perturbationCovLMI_eq_linear_factorization [Fintype n] [DecidableEq n]
    (ΔΞ : Matrix n (Fin T) ℝ) (S_k : Matrix (Fin T) n ℝ) :
    perturbationCovLMI ΔΞ S_k =
      (covPerturbL S_k)ᵀ * ΔΞᵀ * covPerturbR +
        (covPerturbR (n := n))ᵀ * ΔΞ * covPerturbL S_k := by
  have hR1 : (covPerturbR (n := n))ᵀ * ΔΞ = Matrix.fromRows ΔΞ 0 := by
    ext (i | i) k <;> simp [covPerturbR_def, Matrix.mul_apply, Matrix.one_apply]
  rw [hR1]
  ext (i | i) (j | j) <;>
    simp [perturbationCovLMI_def, covPerturbL_def, covPerturbR_def, Matrix.mul_apply]

/-- The full covariance LMI $C_k^{(2)}(\Xi_{0,T})$ equals the uncertain linear LMI
`uncertainLinearLMI` with nominal matrix $\hat{G}_k^\Sigma(\hat{\Xi}_{0,T})$, factorization matrices
`covPerturbL S_k` and `covPerturbR`, and uncertainty
$\Pi = (\Xi_{0,T} - \hat{\Xi}_{0,T})^\intercal$. -/
theorem ddcsLMI₂_eq_uncertainLinearLMI [Fintype n] [DecidableEq n]
    (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ₀ Ξ_hat : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) :
    ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k =
      uncertainLinearLMI (nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k)
        (covPerturbL S_k) covPerturbR (Ξ₀ - Ξ_hat)ᵀ := by
  rw [ddcsLMI₂_eq_nominalCovLMI_add_perturbationCovLMI Sig_next Sig_ξ X₁ Ξ₀ Ξ_hat S_k Sig_k,
    perturbationCovLMI_eq_linear_factorization, uncertainLinearLMI_def,
    Matrix.transpose_transpose, add_assoc]

/-- Step-$k$ tractable robust DD-CS LMI matrix from equation (27):
$$\begin{bmatrix} \lambda I_T & \rho L(S_k) \\ \rho L(S_k)^\intercal &
\hat{G}_k^\Sigma(Z_k, S_k) - \lambda R^\intercal R \end{bmatrix}.$$ -/
def robustDDCSLMI [Fintype n] [DecidableEq n]
    (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ_hat : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) (ρ lam : ℝ) :
    Matrix (Fin T ⊕ (n ⊕ n)) (Fin T ⊕ (n ⊕ n)) ℝ :=
  robustCounterpartLMI (nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k)
    (covPerturbL S_k) covPerturbR ρ lam

/-- Definitional expansion of `robustDDCSLMI`. -/
theorem robustDDCSLMI_def [Fintype n] [DecidableEq n]
    (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ_hat : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) (ρ lam : ℝ) :
    robustDDCSLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k ρ lam =
      robustCounterpartLMI (nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k)
        (covPerturbL S_k) covPerturbR ρ lam := by
  rfl

/-- Explicit block representation of `robustDDCSLMI` matching equation (27). -/
theorem robustDDCSLMI_eq_fromBlocks [Fintype n] [DecidableEq n]
    (Sig_next Sig_ξ : Matrix n n ℝ) (X₁ Ξ_hat : Matrix n (Fin T) ℝ)
    (S_k : Matrix (Fin T) n ℝ) (Sig_k : Matrix n n ℝ) (ρ lam : ℝ) :
    robustDDCSLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k ρ lam =
      Matrix.fromBlocks (lam • (1 : Matrix (Fin T) (Fin T) ℝ)) (ρ • covPerturbL S_k)
        (ρ • (covPerturbL S_k)ᵀ)
        (nominalCovLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k -
          lam • ((covPerturbR (n := n))ᵀ * covPerturbR)) := by
  rw [robustDDCSLMI_def, robustCounterpartLMI_def]

/-- **Step-$k$ robust DD-CS LMI soundness**: if $\lambda_k \ge 0$ and `robustDDCSLMI` is positive
semidefinite, then the true covariance LMI `ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k` is positive
semidefinite for every true noise realization $\Xi_{0,T}$ satisfying
$\Xi_{0,T} - \hat{\Xi}_{0,T} \in \Delta(\rho)$. -/
theorem posSemidef_ddcsLMI₂_of_posSemidef_robustDDCSLMI [Fintype n] [DecidableEq n]
    {Sig_next Sig_ξ : Matrix n n ℝ} {X₁ Ξ₀ Ξ_hat : Matrix n (Fin T) ℝ}
    {S_k : Matrix (Fin T) n ℝ} {Sig_k : Matrix n n ℝ} {ρ lam : ℝ}
    (hlam : 0 ≤ lam)
    (hRC : (robustDDCSLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k ρ lam).PosSemidef)
    (hΔΞ : Ξ₀ - Ξ_hat ∈ spectralUncertaintySet (n := n) (T := T) ρ) :
    (ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k).PosSemidef := by
  rw [ddcsLMI₂_eq_uncertainLinearLMI Sig_next Sig_ξ X₁ Ξ₀ Ξ_hat S_k Sig_k]
  have hΔ : (Ξ₀ - Ξ_hat)ᵀ ∈ l2UncertaintySet (p := Fin T) (q := n) ρ :=
    (transpose_mem_l2UncertaintySet_iff (Ξ₀ - Ξ_hat) ρ).mpr
      (by simpa only [l2UncertaintySet_eq_spectralUncertaintySet] using hΔΞ)
  exact posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI hlam hRC hΔ

/-- **Subsection 5.1 Exact Robust Counterpart Equivalence**:
for nonempty state index type `n`, symmetric `Sig_next`, `Sig_ξ`, `Sig_k`, and radius $\rho \ge 0$,
the covariance LMI $C_k^{(2)}(\Xi_{0,T}) \succeq 0$ holds for every noise realization $\Xi_{0,T}$
with $\Xi_{0,T} - \hat{\Xi}_{0,T} \in \Delta(\rho)$ if and only if there exists $\lambda \ge 0$
such that the tractable block LMI `robustDDCSLMI` from equation (27) is positive semidefinite. -/
theorem forall_posSemidef_ddcsLMI₂_iff_exists_robustDDCSLMI
    [Fintype n] [DecidableEq n] [Nonempty n]
    {Sig_next Sig_ξ : Matrix n n ℝ} (hSig_next : Sig_next.IsSymm) (hSig_ξ : Sig_ξ.IsSymm)
    (X₁ Ξ_hat : Matrix n (Fin T) ℝ) (S_k : Matrix (Fin T) n ℝ)
    {Sig_k : Matrix n n ℝ} (hSig_k : Sig_k.IsSymm) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ Ξ₀ : Matrix n (Fin T) ℝ,
      Ξ₀ - Ξ_hat ∈ spectralUncertaintySet (n := n) (T := T) ρ →
        (ddcsLMI₂ Sig_next Sig_ξ X₁ Ξ₀ S_k Sig_k).PosSemidef) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧
        (robustDDCSLMI Sig_next Sig_ξ X₁ Ξ_hat S_k Sig_k ρ lam).PosSemidef := by
  have hSymm := isSymm_nominalCovLMI hSig_next hSig_ξ X₁ Ξ_hat S_k hSig_k
  simp_rw [robustDDCSLMI_def]
  rw [← forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI
      hSymm (covPerturbL S_k) covPerturbR hρ (Or.inr covPerturbR_ne_zero)]
  constructor
  · intro h Δ hΔ
    have hΔT : Δᵀ ∈ spectralUncertaintySet (n := n) (T := T) ρ := by
      rw [← l2UncertaintySet_eq_spectralUncertaintySet]
      exact (transpose_mem_l2UncertaintySet_iff Δ ρ).mpr hΔ
    have hΞ : (Ξ_hat + Δᵀ) - Ξ_hat ∈ spectralUncertaintySet (n := n) (T := T) ρ := by
      rwa [add_sub_cancel_left]
    have hpsd := h (Ξ_hat + Δᵀ) hΞ
    rw [ddcsLMI₂_eq_uncertainLinearLMI Sig_next Sig_ξ X₁ (Ξ_hat + Δᵀ) Ξ_hat S_k Sig_k,
      add_sub_cancel_left, Matrix.transpose_transpose] at hpsd
    exact hpsd
  · intro h Ξ₀ hΞ₀
    rw [ddcsLMI₂_eq_uncertainLinearLMI Sig_next Sig_ξ X₁ Ξ₀ Ξ_hat S_k Sig_k]
    have hΔ : (Ξ₀ - Ξ_hat)ᵀ ∈ l2UncertaintySet (p := Fin T) (q := n) ρ :=
      (transpose_mem_l2UncertaintySet_iff (Ξ₀ - Ξ_hat) ρ).mpr
        (by rwa [l2UncertaintySet_eq_spectralUncertaintySet])
    exact h (Ξ₀ - Ξ_hat)ᵀ hΔ

/-- Feasibility predicate for the finite-horizon Robust Data-Driven Covariance Steering (RDD-CS)
convex program from Section 5.1. -/
def IsRobustDDCSFeasible [Fintype n] [DecidableEq n] (N : ℕ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (X₀ X₁ Ξ_hat : Matrix n (Fin T) ℝ) (ρ : ℝ)
    (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) (lam : Fin N → ℝ) : Prop :=
  Sig 0 = Sig_i ∧ ddcsEq₂ (Sig N) Sig_f = 0 ∧
    ∀ k : Fin N,
      0 ≤ lam k ∧
        (ddcsLMI₁ (Sig k.1) (S k) (Y k)).PosSemidef ∧
        (robustDDCSLMI (Sig (k.1 + 1)) Sig_ξ X₁ Ξ_hat (S k) (Sig k.1) ρ (lam k)).PosSemidef ∧
        ddcsEq₁ (Sig k.1) X₀ (S k) = 0

/-- Definitional expansion of `IsRobustDDCSFeasible`. -/
theorem isRobustDDCSFeasible_def [Fintype n] [DecidableEq n] (N : ℕ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (X₀ X₁ Ξ_hat : Matrix n (Fin T) ℝ) (ρ : ℝ)
    (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) (lam : Fin N → ℝ) :
    IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat ρ Sig S Y lam ↔
      Sig 0 = Sig_i ∧ ddcsEq₂ (Sig N) Sig_f = 0 ∧
        ∀ k : Fin N,
          0 ≤ lam k ∧
            (ddcsLMI₁ (Sig k.1) (S k) (Y k)).PosSemidef ∧
            (robustDDCSLMI (Sig (k.1 + 1)) Sig_ξ X₁ Ξ_hat (S k) (Sig k.1) ρ (lam k)).PosSemidef ∧
            ddcsEq₁ (Sig k.1) X₀ (S k) = 0 := by
  rfl

/-- Optimality predicate for the finite-horizon Robust Data-Driven Covariance Steering SDP. -/
def IsRobustDDCSOptimal [Fintype n] [DecidableEq n] [Fintype m] (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ_hat : Matrix n (Fin T) ℝ) (ρ : ℝ)
    (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) (lam : Fin N → ℝ) : Prop :=
  IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat ρ Sig S Y lam ∧
    ∀ (Sig' : ℕ → Matrix n n ℝ) (S' : Fin N → Matrix (Fin T) n ℝ)
      (Y' : Fin N → Matrix (Fin T) (Fin T) ℝ) (lam' : Fin N → ℝ),
      IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat ρ Sig' S' Y' lam' →
        relaxedCovCost N Q R U₀ Sig Y ≤ relaxedCovCost N Q R U₀ Sig' Y'

/-- Definitional expansion of `IsRobustDDCSOptimal`. -/
theorem isRobustDDCSOptimal_def [Fintype n] [DecidableEq n] [Fintype m] (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ_hat : Matrix n (Fin T) ℝ) (ρ : ℝ)
    (Sig : ℕ → Matrix n n ℝ) (S : Fin N → Matrix (Fin T) n ℝ)
    (Y : Fin N → Matrix (Fin T) (Fin T) ℝ) (lam : Fin N → ℝ) :
    IsRobustDDCSOptimal N Q R Sig_i Sig_f Sig_ξ U₀ X₀ X₁ Ξ_hat ρ Sig S Y lam ↔
      IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat ρ Sig S Y lam ∧
        ∀ (Sig' : ℕ → Matrix n n ℝ) (S' : Fin N → Matrix (Fin T) n ℝ)
          (Y' : Fin N → Matrix (Fin T) (Fin T) ℝ) (lam' : Fin N → ℝ),
          IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat ρ Sig' S' Y' lam' →
            relaxedCovCost N Q R U₀ Sig Y ≤ relaxedCovCost N Q R U₀ Sig' Y' := by
  rfl

/-- Affine linearity of `robustDDCSLMI` in `(Sig_next, S_k, Sig_k, lam)` when `a + b = 1`. -/
theorem robustDDCSLMI_smul_add [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a + b = 1) (Sig_next₁ Sig_next₂ Sig_ξ : Matrix n n ℝ)
    (X₁ Ξ_hat : Matrix n (Fin T) ℝ) (S₁ S₂ : Matrix (Fin T) n ℝ)
    (Sig₁ Sig₂ : Matrix n n ℝ) (ρ lam₁ lam₂ : ℝ) :
    robustDDCSLMI (a • Sig_next₁ + b • Sig_next₂) Sig_ξ X₁ Ξ_hat
        (a • S₁ + b • S₂) (a • Sig₁ + b • Sig₂) ρ (a • lam₁ + b • lam₂) =
      a • robustDDCSLMI Sig_next₁ Sig_ξ X₁ Ξ_hat S₁ Sig₁ ρ lam₁ +
        b • robustDDCSLMI Sig_next₂ Sig_ξ X₁ Ξ_hat S₂ Sig₂ ρ lam₂ := by
  have hG := ddcsLMI₂_smul_add hab Sig_next₁ Sig_next₂ Sig_ξ X₁ Ξ_hat S₁ S₂ Sig₁ Sig₂
  have hL : covPerturbL (a • S₁ + b • S₂) = a • covPerturbL S₁ + b • covPerturbL S₂ := by
    ext i (j | j)
    · simp [covPerturbL_def]
    · simp [covPerturbL_def]; ring
  ext (i | (i | i)) (j | (j | j))
  · by_cases hij : i = j <;> simp [robustDDCSLMI_eq_fromBlocks, hij, smul_eq_mul]
  · simp [robustDDCSLMI_eq_fromBlocks, hL, covPerturbL_def]
  · simp [robustDDCSLMI_eq_fromBlocks, hL, covPerturbL_def]; ring
  · simp [robustDDCSLMI_eq_fromBlocks, hL, covPerturbL_def]
  · have h11 := congrFun (congrFun hG (Sum.inl i)) (Sum.inl j)
    simp only [ddcsLMI₂_def, Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at h11
    simp only [robustDDCSLMI_eq_fromBlocks, nominalCovLMI_def, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    linarith
  · have h12 := congrFun (congrFun hG (Sum.inl i)) (Sum.inr j)
    simpa only [robustDDCSLMI_eq_fromBlocks, nominalCovLMI_eq_ddcsLMI₂,
      covPerturbR_transpose_mul_self, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_zero, sub_zero,
      Matrix.add_apply] using h12
  · simp [robustDDCSLMI_eq_fromBlocks, hL, covPerturbL_def]; ring
  · have h21 := congrFun (congrFun hG (Sum.inr i)) (Sum.inl j)
    simpa only [robustDDCSLMI_eq_fromBlocks, nominalCovLMI_eq_ddcsLMI₂,
      covPerturbR_transpose_mul_self, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_zero, sub_zero,
      Matrix.add_apply] using h21
  · have h22 := congrFun (congrFun hG (Sum.inr i)) (Sum.inr j)
    simpa only [robustDDCSLMI_eq_fromBlocks, nominalCovLMI_eq_ddcsLMI₂,
      covPerturbR_transpose_mul_self, Matrix.fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_zero, sub_zero,
      Matrix.add_apply] using h22

/-- The feasible set of the finite-horizon Robust DD-CS program is convex. -/
theorem convex_setOf_isRobustDDCSFeasible [Fintype n] [DecidableEq n] (N : ℕ)
    (Sig_i Sig_f Sig_ξ : Matrix n n ℝ) (X₀ X₁ Ξ_hat : Matrix n (Fin T) ℝ) (ρ : ℝ) :
    Convex ℝ {p : (ℕ → Matrix n n ℝ) × (Fin N → Matrix (Fin T) n ℝ) ×
        (Fin N → Matrix (Fin T) (Fin T) ℝ) × (Fin N → ℝ) |
      IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat ρ p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rintro ⟨Sig₁, S₁, Y₁, lam₁⟩ ⟨h1_0, h1_N, h1_k⟩ ⟨Sig₂, S₂, Y₂, lam₂⟩ ⟨h2_0, h2_N, h2_k⟩
    a b ha hb hab
  dsimp only at h1_0 h1_N h1_k h2_0 h2_N h2_k
  refine ⟨?_, ?_, fun k ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · change a • Sig₁ 0 + b • Sig₂ 0 = Sig_i; rw [h1_0, h2_0, ← add_smul, hab, one_smul]
  · rw [ddcsEq₂_eq_zero_iff]; change a • Sig₁ N + b • Sig₂ N = Sig_f
    rw [ddcsEq₂_eq_zero_iff.mp h1_N, ddcsEq₂_eq_zero_iff.mp h2_N, ← add_smul, hab, one_smul]
  · exact add_nonneg (mul_nonneg ha (h1_k k).1) (mul_nonneg hb (h2_k k).1)
  · change (ddcsLMI₁ (a • Sig₁ k.1 + b • Sig₂ k.1) (a • S₁ k + b • S₂ k)
      (a • Y₁ k + b • Y₂ k)).PosSemidef
    rw [ddcsLMI₁_smul_add]; exact ((h1_k k).2.1.smul ha).add ((h2_k k).2.1.smul hb)
  · change (robustDDCSLMI (a • Sig₁ (k.1 + 1) + b • Sig₂ (k.1 + 1)) Sig_ξ X₁ Ξ_hat
      (a • S₁ k + b • S₂ k) (a • Sig₁ k.1 + b • Sig₂ k.1) ρ
      (a • lam₁ k + b • lam₂ k)).PosSemidef
    rw [robustDDCSLMI_smul_add hab]
    exact ((h1_k k).2.2.1.smul ha).add ((h2_k k).2.2.1.smul hb)
  · change ddcsEq₁ (a • Sig₁ k.1 + b • Sig₂ k.1) X₀ (a • S₁ k + b • S₂ k) = 0
    rw [ddcsEq₁_smul_add, (h1_k k).2.2.2, (h2_k k).2.2.2, smul_zero, smul_zero, add_zero]

/-- **End-to-End Deterministic Robustness**: any feasible point
`(Sig, S, Y, lam)` of `IsRobustDDCSFeasible` with radius $\rho$ and nominal noise estimate
$\hat{\Xi}_{0,T}$ is feasible for the true relaxed DD-CS program `IsRelaxedDDCSFeasible` for every
true noise realization $\Xi_{0,T}$ satisfying $\Xi_{0,T} - \hat{\Xi}_{0,T} \in \Delta(\rho)$. -/
theorem IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet
    [Fintype n] [DecidableEq n] {N : ℕ}
    {Sig_i Sig_f Sig_ξ : Matrix n n ℝ} {X₀ X₁ Ξ₀ Ξ_hat : Matrix n (Fin T) ℝ} {ρ : ℝ}
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ} {lam : Fin N → ℝ}
    (hRob : IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat ρ Sig S Y lam)
    (hΔΞ : Ξ₀ - Ξ_hat ∈ spectralUncertaintySet (n := n) (T := T) ρ) :
    IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ₀ Sig S Y := by
  refine ⟨hRob.1, hRob.2.1, fun k ↦ ⟨(hRob.2.2 k).2.1, ?_, (hRob.2.2 k).2.2.2⟩⟩
  exact posSemidef_ddcsLMI₂_of_posSemidef_robustDDCSLMI (hRob.2.2 k).1 (hRob.2.2 k).2.2.1 hΔΞ

/-- **End-to-End One-Step Covariance and Cost Guarantee under Spectral-Norm Uncertainty**:
for any feasible solution `(Sig, S, Y, lam)` of `IsRobustDDCSFeasible` with $\Sigma_k \succ 0$ and
$R_k \succeq 0$, whenever the true data satisfy $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$ with
$\Xi_{0,T} - \hat{\Xi}_{0,T} \in \Delta(\rho)$, the recovered feedback gains
$K_k = U_{0,T} S_k \Sigma_k^{-1}$ satisfy:
1. `IsGainParameterized U₀ X₀ (K k) (S k * (Sig k.1)⁻¹)` for all $k < N$,
2. one-step true covariance domination `covNext A B D (Sig k.1) (K k) ≤ Sig (k.1 + 1)` for all
   $k < N$,
3. exact terminal boundary $\Sigma_0 = \Sigma_i$ and $\Sigma_N = \Sigma_f$, and
4. true covariance cost upper bound `covCost N Q R Sig K ≤ relaxedCovCost N Q R U₀ Sig Y`. -/
theorem IsRobustDDCSFeasible.covNext_le_and_covCost_le_of_mem_spectralUncertaintySet
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype d]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    {Sig_i Sig_f : Matrix n n ℝ} {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ Ξ_hat : Matrix n (Fin T) ℝ} {ρ : ℝ}
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ} {lam : Fin N → ℝ}
    (hRob : IsRobustDDCSFeasible N Sig_i Sig_f (noiseCov D) X₀ X₁ Ξ_hat ρ Sig S Y lam)
    (hΔΞ : Ξ₀ - Ξ_hat ∈ spectralUncertaintySet (n := n) (T := T) ρ)
    (hSig : ∀ k : Fin N, (Sig k.1).PosDef) (hR : ∀ k : Fin N, (R k).PosSemidef) :
    let G : Fin N → Matrix (Fin T) n ℝ := fun k ↦ S k * (Sig k.1)⁻¹
    let K : Fin N → Matrix m n ℝ := fun k ↦ U₀ * G k
    Sig 0 = Sig_i ∧ Sig N = Sig_f ∧
      (∀ k : Fin N, IsGainParameterized U₀ X₀ (K k) (G k)) ∧
      (∀ k : Fin N, covNext A B D (Sig k.1) (K k) ≤ Sig (k.1 + 1)) ∧
      covCost N Q R Sig K ≤ relaxedCovCost N Q R U₀ Sig Y := by
  intro G K
  have hRel := hRob.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet hΔΞ
  have hCov := covCost_le_relaxedCovCost_of_feasible Q R hX₁ hRel hSig hR
  exact ⟨hRob.1, ddcsEq₂_eq_zero_iff.mp hRob.2.1, hCov.1, hCov.2.1, hCov.2.2⟩

/-- **End-to-End Multi-Step Closed-Loop Covariance Domination and Cost Guarantee**:
for any feasible solution `(Sig, S, Y, lam)` of `IsRobustDDCSFeasible` with $\Sigma_k \succ 0$,
positive semidefinite stage weights $Q_k, R_k \succeq 0$, true data
$X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$, and $\Xi_{0,T} - \hat{\Xi}_{0,T} \in \Delta(\rho)$,
the actual multi-step closed-loop covariance trajectory propagated under the recovered feedback
gains $K_k = U_{0,T} S_k \Sigma_k^{-1}$ satisfies:
1. `actualCovTraj A B D N Sig_i K k ≤ Sig k` for all $k \le N$,
2. terminal containment `actualCovTraj A B D N Sig_i K N ≤ Sig_f`, and
3. true closed-loop cost bound
   `covCost N Q R (actualCovTraj A B D N Sig_i K) K ≤ relaxedCovCost N Q R U₀ Sig Y`. -/
theorem IsRobustDDCSFeasible.actualCovTraj_le_and_covCost_le_of_mem_spectralUncertaintySet
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype d]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    {Sig_i Sig_f : Matrix n n ℝ} {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ Ξ_hat : Matrix n (Fin T) ℝ} {ρ : ℝ}
    (hX₁ : X₁ = A * X₀ + B * U₀ + Ξ₀)
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ} {lam : Fin N → ℝ}
    (hRob : IsRobustDDCSFeasible N Sig_i Sig_f (noiseCov D) X₀ X₁ Ξ_hat ρ Sig S Y lam)
    (hΔΞ : Ξ₀ - Ξ_hat ∈ spectralUncertaintySet (n := n) (T := T) ρ)
    (hSig : ∀ k : Fin N, (Sig k.1).PosDef)
    (hQ : ∀ k : Fin N, (Q k).PosSemidef) (hR : ∀ k : Fin N, (R k).PosSemidef) :
    let K : Fin N → Matrix m n ℝ := fun k ↦ U₀ * (S k * (Sig k.1)⁻¹)
    (∀ k ≤ N, actualCovTraj A B D N Sig_i K k ≤ Sig k) ∧
      actualCovTraj A B D N Sig_i K N ≤ Sig_f ∧
      covCost N Q R (actualCovTraj A B D N Sig_i K) K ≤ relaxedCovCost N Q R U₀ Sig Y := by
  intro K
  have hRel := hRob.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet hΔΞ
  exact ⟨hRel.actualCovTraj_le hX₁ hSig,
    hRel.actualCovTraj_terminal_le hX₁ hSig,
    hRel.actualCovCost_le_relaxedCovCost hX₁ hSig hQ hR⟩

/-- **End-to-End Corollary 2 Robustness under Ellipsoidal MLE Error**: if `(Sig, S, Y, lam)` is
feasible for `IsRobustDDCSFeasible` with radius $\rho = \mathrm{mleNoiseErrorBound}\ \Sigma_\xi\ T\
\delta$ ($\|\Sigma_\xi^{1/2}\| \chi_{nT, 1-\delta}$), then `(Sig, S, Y)` is feasible for the true
`IsRelaxedDDCSFeasible` for every consistent noise realization $\Xi_{0,T}$ satisfying the
$(1-\delta)$-chi-squared ellipsoidal bound
$\mathrm{vec}(\Xi_{0,T})^\intercal (I_T \otimes \Sigma_\xi^{-1}) \mathrm{vec}(\Xi_{0,T}) \le
\chi_{nT, 1-\delta}^2$. -/
theorem IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_ellipsoid
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] {N : ℕ}
    {Sig_i Sig_f S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ} {δ : ℝ}
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ} {lam : Fin N → ℝ}
    (hRob : IsRobustDDCSFeasible N Sig_i Sig_f S_ξ X₀ X₁ (mleNoiseEst U₀ X₀ X₁)
      (mleNoiseErrorBound S_ξ T δ) Sig S Y lam)
    (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀)
    (hellip : Ξ₀.vec ⬝ᵥ ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ S_ξ⁻¹) *ᵥ Ξ₀.vec ≤
      chiInvCdf ((Fintype.card n : ℝ) * (T : ℝ)) (1 - δ) ^ 2) :
    IsRelaxedDDCSFeasible N Sig_i Sig_f S_ξ X₀ X₁ Ξ₀ Sig S Y :=
  hRob.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet
    (norm_mleError_le_mleNoiseErrorBound hS hΞ δ hellip).2

/-- **End-to-End Unconditional $(1-\delta)$-Probability Robust Feasibility Guarantee
(`\label{sec:RDDCS}` + `\label{prop:ambiguity_sets}`)**: under `gaussianErrorMeasure S_Δ` with
$\Sigma_\Delta \succ 0$ and any risk level $\delta > 0$, any feasible solution of
`IsRobustDDCSFeasible` with radius $\rho = \mathrm{ambiguityRadius}\ hS_\Delta\ \delta$ satisfies
the true `IsRelaxedDDCSFeasible` constraints for $\Xi_{0,T} = \hat{\Xi}_{0,T} + \Delta\Xi_{0,T}$
with probability at least $1 - \delta$. -/
theorem IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_ge
    [Fintype n] [DecidableEq n] [Nonempty (Fin T)] [Nonempty n] {N : ℕ}
    {Sig_i Sig_f Sig_ξ : Matrix n n ℝ} {X₀ X₁ Ξ_hat : Matrix n (Fin T) ℝ}
    {S_Δ : Matrix (Fin T × n) (Fin T × n) ℝ} (hS_Δ : S_Δ.PosDef)
    {δ : ℝ} (hδ : 0 < δ)
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ} {lam : Fin N → ℝ}
    (hRob : IsRobustDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ Ξ_hat
      (ambiguityRadius hS_Δ δ) Sig S Y lam) :
    1 - δ ≤ (gaussianErrorMeasure S_Δ).real
      {ΔΞ : Matrix n (Fin T) ℝ |
        IsRelaxedDDCSFeasible N Sig_i Sig_f Sig_ξ X₀ X₁ (Ξ_hat + ΔΞ) Sig S Y} := by
  have hprob := gaussianErrorMeasure_spectralUncertaintySet_ge hS_Δ hδ
  refine hprob.trans (MeasureTheory.measureReal_mono fun ΔΞ hΔΞ ↦ ?_)
  have hsub : (Ξ_hat + ΔΞ) - Ξ_hat = ΔΞ := add_sub_cancel_left Ξ_hat ΔΞ
  exact hRob.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet (by rwa [hsub])

/-- **End-to-End Unconditional $(1-\delta)$-Probability Robust Feasibility Guarantee under the
Singular MLE Error Law (`\label{sec:RDDCS}` + `\label{cor:noise_error_bound}`)**: for any
$\Sigma_\xi \succ 0$ and any risk level $\delta > 0$, any feasible solution of
`IsRobustDDCSFeasible` with radius $\rho = \mathrm{mleNoiseErrorBound}\ \Sigma_\xi\ T\ \delta$
satisfies the true `IsRelaxedDDCSFeasible` constraints for
$\Xi_{0,T} = \hat{\Xi}_{0,T} + \Delta\Xi_{0,T}$ with probability at least $1 - \delta$ under
`gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)`. -/
theorem IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_mleErrorCov_ge
    [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n] {N : ℕ}
    {Sig_i Sig_f S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ_hat : Matrix n (Fin T) ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    {Sig : ℕ → Matrix n n ℝ} {S : Fin N → Matrix (Fin T) n ℝ}
    {Y : Fin N → Matrix (Fin T) (Fin T) ℝ} {lam : Fin N → ℝ}
    (hRob : IsRobustDDCSFeasible N Sig_i Sig_f S_ξ X₀ X₁ Ξ_hat
      (mleNoiseErrorBound S_ξ T δ) Sig S Y lam) :
    1 - δ ≤ (gaussianErrorMeasure (mleErrorCov U₀ X₀ S_ξ)).real
      {ΔΞ : Matrix n (Fin T) ℝ |
        IsRelaxedDDCSFeasible N Sig_i Sig_f S_ξ X₀ X₁ (Ξ_hat + ΔΞ) Sig S Y} := by
  have hprob := gaussianErrorMeasure_mleErrorCov_spectralUncertaintySet_ge U₀ X₀ hS hδ
  refine hprob.trans (MeasureTheory.measureReal_mono fun ΔΞ hΔΞ ↦ ?_)
  have hsub : (Ξ_hat + ΔΞ) - Ξ_hat = ΔΞ := add_sub_cancel_left Ξ_hat ΔΞ
  exact hRob.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet (by rwa [hsub])

end RobustDDCSFormulation

end Papers.arxiv_2312_05833

end
