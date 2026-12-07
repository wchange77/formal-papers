module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhong Mou, Yeyu Zhang, Xuewen Zhu, Qiao
   Zhuang, "PAS-Net: Physics-informed Adaptive Scale Deep Operator Network", arXiv:2511.14925
   (v1), https://arxiv.org/abs/2511.14925. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14925.NTKSemigroup
public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Empirical Matrix NTK Monotonicity and Finite-Sample Adaptive-Scale Spectrum

This module formalizes the finite-sample empirical Neural Tangent Kernel (NTK) matrix theory from
Section 2.3.1 of `arXiv:2511.14925v1`:

1. **Parameter-block empirical Jacobians and block NTK decomposition (Proposition 3)**:
   - Coordinatewise parameter Jacobian `paramJacobianMatrix F θ` of a parameterized predictor
     `F : (κ → ℝ) → ι → ℝ`, and block concatenation identity
     `paramBlockJacobian_sum_eq_augmentedJacobian` for disjoint baseline and adaptive-scale
     parameter blocks `κ₁ ⊕ κ₂`.
   - Positive semidefiniteness of $K = G_x G_x^\top$, additive decomposition
     $K_\varepsilon = [G_x \;\; G_\xi][G_x \;\; G_\xi]^\top = K + G_\xi G_\xi^\top$, and quadratic
     form identity $v^\top K_\varepsilon v = v^\top K v + \|G_\xi^\top v\|_2^2 \ge v^\top K v$.
2. **Courant–Fischer monotonicity, closed-form matrix-exponential error, and strict-gap criteria**:
   - Closed-form operator-exponential error `empirical_ntk_error_eq_exp` and exponential decay
     `empirical_ntk_error_decay` on `EuclideanSpace ℝ ι`.
   - Monotonicity $\lambda_{\min}(K_\varepsilon) \ge \lambda_{\min}(K)$ via Rayleigh-quotient
     minimization (`Matrix.IsHermitian.eigenvaluesInc`).
   - Exact necessary and sufficient characterization of strict improvement
     $\lambda_{\min}(K_\varepsilon) > \lambda_{\min}(K)$, together with the sharp rank-$(N-1)$
     sufficient condition from $\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$ and faster
     exponential decay `adaptiveScale_accelerated_empirical_ntk_decay`.
3. **Finite-sample radial kernel $\varepsilon \to 0^+$ diagonal-dominance regime for Eq. (2.19)**:
   - On any finite set of $N \ge 2$ pairwise distinct sample points $x_1, \dots, x_N$ with a
     radially vanishing kernel $K(z, z') = \kappa(\|z - z'\|)$ satisfying
     $\lim_{r \to \infty} \kappa(r) = 0$ and at least one nonzero off-diagonal baseline entry,
     there exists $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$,
     $\lambda_{\min}(K) < \lambda_{\min}(K_\varepsilon)$
     (`empirical_radial_inverseScale_minEigenvalue_lt`).

## Main declarations

- `Papers.arxiv_2511_14925.paramJacobianMatrix`,
  `Papers.arxiv_2511_14925.paramBlockJacobian_sum_eq_augmentedJacobian`.
- `Papers.arxiv_2511_14925.baselineNTKMatrix`,
  `Papers.arxiv_2511_14925.augmentedJacobian`,
  `Papers.arxiv_2511_14925.augmentedNTKMatrix`,
  `Papers.arxiv_2511_14925.adaptiveScaleNTKIncrement`,
  `Papers.arxiv_2511_14925.augmentedNTKMatrix_eq_add`,
  `Papers.arxiv_2511_14925.quadraticForm_augmentedNTKMatrix_eq`.
- `Papers.arxiv_2511_14925.minEigenvaluePSD`,
  `Papers.arxiv_2511_14925.empirical_ntk_error_eq_exp`,
  `Papers.arxiv_2511_14925.empirical_ntk_error_decay`,
  `Papers.arxiv_2511_14925.minEigenvalue_baselineNTKMatrix_le_augmented`,
  `Papers.arxiv_2511_14925.minEigenvalue_baselineNTKMatrix_lt_augmented_iff`,
  `Papers.arxiv_2511_14925.minEigenvalue_baselineNTKMatrix_lt_augmented_of_ker_disjoint`,
  `Papers.arxiv_2511_14925.minEigenvalue_baselineNTKMatrix_lt_augmented_of_finrank_ker_eq_one`,
  `Papers.arxiv_2511_14925.adaptiveScale_accelerated_empirical_ntk_decay`.
- `Papers.arxiv_2511_14925.empirical_radial_inverseScale_minEigenvalue_lt`.

## Source correspondence

From `main.tex` (`arXiv:2511.14925v1`):

- Section 2.3.1, Proposition 1 (`main.tex:343-359`) and Remark 1 (`main.tex:361-385`) specialized
  to finite-sample empirical NTK matrices: `empirical_ntk_error_eq_exp`,
  `empirical_ntk_error_decay`.
- Section 2.3.1, Proposition 2 (`main.tex:390-424`) finite-sample
  distinct-point radial-kernel regime: `empirical_radial_inverseScale_minEigenvalue_lt`.
- Section 2.3.1, Proposition 3 (`main.tex:428-463`):
  `paramJacobianMatrix`, `paramBlockJacobian_sum_eq_augmentedJacobian`, `baselineNTKMatrix`,
  `augmentedJacobian`, `augmentedNTKMatrix`, `adaptiveScaleNTKIncrement`,
  `augmentedNTKMatrix_eq_add`, `quadraticForm_augmentedNTKMatrix_eq`, `minEigenvaluePSD`,
  `minEigenvalue_baselineNTKMatrix_le_augmented`,
  `minEigenvalue_baselineNTKMatrix_lt_augmented_iff`,
  `minEigenvalue_baselineNTKMatrix_lt_augmented_of_ker_disjoint`,
  `minEigenvalue_baselineNTKMatrix_lt_augmented_of_finrank_ker_eq_one`,
  `adaptiveScale_accelerated_empirical_ntk_decay`.

## Formalization Notes

See `README.md#formalization-notes`: Proposition 3's strict inequality
$\lambda_{\min}(K_\varepsilon) > \lambda_{\min}(K)$ requires every minimal-eigenvalue eigenvector
of $K$ to lie outside $\ker(G_\xi^\top)$, while Proposition 2 holds on finite distinct-point
empirical Gram matrices (`empirical_radial_inverseScale_minEigenvalue_lt`) and additive feature
channels (`adaptiveScale_additive_ntkIntegralOp_convergence`) rather than continuous Lebesgue
integral operators.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2511_14925

/-! ### Parameter-Block Empirical Jacobians and Matrix NTK Definitions -/

section MatrixNTKDefs

/-- Coordinatewise empirical parameter Jacobian $G_{i,k} = \frac{\partial F_i}{\partial \theta_k}$
of a parameterized sample-evaluation map $F : (\kappa \to \mathbb{R}) \to \iota \to \mathbb{R}$ at
parameter vector $\theta : \kappa \to \mathbb{R}$. -/
noncomputable def paramJacobianMatrix {ι κ : Type*}
    (F : (κ → ℝ) → ι → ℝ) (θ : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i k ↦ by
    classical
    exact deriv (fun s : ℝ ↦ F (Function.update θ k s) i) (θ k)

lemma paramJacobianMatrix_def {ι κ : Type*}
    (F : (κ → ℝ) → ι → ℝ) (θ : κ → ℝ) :
    paramJacobianMatrix F θ = Matrix.of fun i k ↦ by
      classical
      exact deriv (fun s : ℝ ↦ F (Function.update θ k s) i) (θ k) := by
  unfold paramJacobianMatrix; rfl

@[simp]
lemma paramJacobianMatrix_apply {ι κ : Type*} [DecidableEq κ]
    (F : (κ → ℝ) → ι → ℝ) (θ : κ → ℝ) (i : ι) (k : κ) :
    paramJacobianMatrix F θ i k = deriv (fun s : ℝ ↦ F (Function.update θ k s) i) (θ k) := by
  rw [paramJacobianMatrix_def, Matrix.of_apply]
  convert rfl

/-- Baseline empirical NTK matrix $K = G_x G_x^\top \in \mathbb{R}^{N \times N}$ associated with
the input-coordinate parameter Jacobian $G_x$. -/
def baselineNTKMatrix {ι κ₁ : Type*} [Fintype κ₁] (G_x : Matrix ι κ₁ ℝ) : Matrix ι ι ℝ :=
  G_x * G_xᵀ

lemma baselineNTKMatrix_def {ι κ₁ : Type*} [Fintype κ₁] (G_x : Matrix ι κ₁ ℝ) :
    baselineNTKMatrix G_x = G_x * G_xᵀ := by
  unfold baselineNTKMatrix; rfl

/-- Column-concatenated Jacobian $G_\varepsilon = [G_x \;\; G_\xi]$ combining the baseline
parameter block $G_x$ and the disjoint adaptive-scale parameter block $G_\xi$. -/
def augmentedJacobian {ι κ₁ κ₂ : Type*}
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) : Matrix ι (κ₁ ⊕ κ₂) ℝ :=
  Matrix.fromCols G_x G_xi

lemma augmentedJacobian_def {ι κ₁ κ₂ : Type*}
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) :
    augmentedJacobian G_x G_xi = Matrix.fromCols G_x G_xi := by
  unfold augmentedJacobian; rfl

/-- For any predictor $F(\theta_x, \theta_\xi)$ parameterized by disjoint parameter blocks
$\theta_x : \kappa_1 \to \mathbb{R}$ and $\theta_\xi : \kappa_2 \to \mathbb{R}$ combined via
`Sum.elim θ_x θ_xi : κ₁ ⊕ κ₂ → ℝ`, the full parameter Jacobian equals the column concatenation
`augmentedJacobian` of the two block Jacobians $G_x$ and $G_\xi$. -/
theorem paramBlockJacobian_sum_eq_augmentedJacobian {ι κ₁ κ₂ : Type*}
    (F : (κ₁ → ℝ) → (κ₂ → ℝ) → ι → ℝ) (θ_x : κ₁ → ℝ) (θ_xi : κ₂ → ℝ) :
    paramJacobianMatrix (fun θ : κ₁ ⊕ κ₂ → ℝ ↦ F (θ ∘ Sum.inl) (θ ∘ Sum.inr))
        (Sum.elim θ_x θ_xi) =
      augmentedJacobian
        (paramJacobianMatrix (fun tx ↦ F tx θ_xi) θ_x)
        (paramJacobianMatrix (fun txi ↦ F θ_x txi) θ_xi) := by
  classical
  ext i k
  cases k with
  | inl k₁ =>
    simp only [paramJacobianMatrix_apply, augmentedJacobian_def, Matrix.fromCols_apply_inl,
      Sum.elim_inl]
    congr 1
    ext s
    have h1 : (Function.update (Sum.elim θ_x θ_xi) (Sum.inl k₁) s) ∘ Sum.inl =
        Function.update θ_x k₁ s := by
      ext j
      simp only [Function.comp_apply]
      by_cases hj : j = k₁
      · subst hj
        simp only [Function.update_self]
      · have hne : (Sum.inl j : κ₁ ⊕ κ₂) ≠ Sum.inl k₁ := Sum.inl_injective.ne hj
        simp only [Function.update_of_ne hne, Function.update_of_ne hj, Sum.elim_inl]
    have h2 : (Function.update (Sum.elim θ_x θ_xi) (Sum.inl k₁) s) ∘ Sum.inr = θ_xi := by
      ext j
      simp only [Function.comp_apply, Function.update_of_ne Sum.inr_ne_inl, Sum.elim_inr]
    rw [h1, h2]
  | inr k₂ =>
    simp only [paramJacobianMatrix_apply, augmentedJacobian_def, Matrix.fromCols_apply_inr,
      Sum.elim_inr]
    congr 1
    ext s
    have h1 : (Function.update (Sum.elim θ_x θ_xi) (Sum.inr k₂) s) ∘ Sum.inl = θ_x := by
      ext j
      simp only [Function.comp_apply, Function.update_of_ne Sum.inl_ne_inr, Sum.elim_inl]
    have h2 : (Function.update (Sum.elim θ_x θ_xi) (Sum.inr k₂) s) ∘ Sum.inr =
        Function.update θ_xi k₂ s := by
      ext j
      simp only [Function.comp_apply]
      by_cases hj : j = k₂
      · subst hj
        simp only [Function.update_self]
      · have hne : (Sum.inr j : κ₁ ⊕ κ₂) ≠ Sum.inr k₂ := Sum.inr_injective.ne hj
        simp only [Function.update_of_ne hne, Function.update_of_ne hj, Sum.elim_inr]
    rw [h1, h2]

/-- Adaptive-scale empirical NTK matrix $K_\varepsilon = G_\varepsilon G_\varepsilon^\top$. -/
def augmentedNTKMatrix {ι κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) : Matrix ι ι ℝ :=
  (augmentedJacobian G_x G_xi) * (augmentedJacobian G_x G_xi)ᵀ

lemma augmentedNTKMatrix_def {ι κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) :
    augmentedNTKMatrix G_x G_xi =
      (augmentedJacobian G_x G_xi) * (augmentedJacobian G_x G_xi)ᵀ := by
  unfold augmentedNTKMatrix; rfl

/-- Positive semidefinite NTK increment $\Delta = G_\xi G_\xi^\top$ contributed by the
adaptive-scale parameter block. -/
def adaptiveScaleNTKIncrement {ι κ₂ : Type*} [Fintype κ₂]
    (G_xi : Matrix ι κ₂ ℝ) : Matrix ι ι ℝ :=
  G_xi * G_xiᵀ

lemma adaptiveScaleNTKIncrement_def {ι κ₂ : Type*} [Fintype κ₂] (G_xi : Matrix ι κ₂ ℝ) :
    adaptiveScaleNTKIncrement G_xi = G_xi * G_xiᵀ := by
  unfold adaptiveScaleNTKIncrement; rfl

private lemma dotProduct_mul_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι κ ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (G * Gᵀ) *ᵥ v = (Gᵀ *ᵥ v) ⬝ᵥ (Gᵀ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  have hinner : ∀ i : ι,
      (∑ j : ι, ∑ k : κ, v i * (G i k * G j k * v j)) =
        ∑ k : κ, ∑ j : ι, v i * (G i k * G j k * v j) := fun i ↦
    Finset.sum_comm (f := fun (j : ι) (k : κ) ↦ v i * (G i k * G j k * v j))
  simp_rw [hinner]
  rw [Finset.sum_comm (f := fun (i : ι) (k : κ) ↦ ∑ j : ι, v i * (G i k * G j k * v j))]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetry of any Gram matrix $G G^\top$. -/
theorem isHermitian_mul_transpose_self {ι κ : Type*} [Fintype κ] (G : Matrix ι κ ℝ) :
    (G * Gᵀ).IsHermitian := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- Positive semidefiniteness of any Gram matrix $G G^\top$. -/
theorem posSemidef_mul_transpose_self {ι κ : Type*} [Finite ι] [Fintype κ]
    (G : Matrix ι κ ℝ) :
    (G * Gᵀ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_mul_transpose_self G) fun v ↦ ?_
  rw [star_trivial, dotProduct_mul_transpose_mulVec]
  exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((Gᵀ *ᵥ v) k)

theorem baselineNTKMatrix_isHermitian {ι κ₁ : Type*} [Fintype κ₁] (G_x : Matrix ι κ₁ ℝ) :
    (baselineNTKMatrix G_x).IsHermitian :=
  isHermitian_mul_transpose_self G_x

theorem baselineNTKMatrix_posSemidef {ι κ₁ : Type*} [Finite ι] [Fintype κ₁]
    (G_x : Matrix ι κ₁ ℝ) :
    (baselineNTKMatrix G_x).PosSemidef :=
  posSemidef_mul_transpose_self G_x

theorem augmentedNTKMatrix_isHermitian {ι κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) :
    (augmentedNTKMatrix G_x G_xi).IsHermitian :=
  isHermitian_mul_transpose_self (augmentedJacobian G_x G_xi)

theorem augmentedNTKMatrix_posSemidef {ι κ₁ κ₂ : Type*} [Finite ι] [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) :
    (augmentedNTKMatrix G_x G_xi).PosSemidef :=
  posSemidef_mul_transpose_self (augmentedJacobian G_x G_xi)

theorem adaptiveScaleNTKIncrement_posSemidef {ι κ₂ : Type*} [Finite ι] [Fintype κ₂]
    (G_xi : Matrix ι κ₂ ℝ) :
    (adaptiveScaleNTKIncrement G_xi).PosSemidef :=
  posSemidef_mul_transpose_self G_xi

/-- Block outer-product identity $K_\varepsilon = K + G_\xi G_\xi^\top$ for the column-concatenated
Jacobian $G_\varepsilon = [G_x \;\; G_\xi]$. -/
theorem augmentedNTKMatrix_eq_add {ι κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) :
    augmentedNTKMatrix G_x G_xi =
      baselineNTKMatrix G_x + adaptiveScaleNTKIncrement G_xi := by
  ext i j
  simp [augmentedNTKMatrix_def, augmentedJacobian_def, baselineNTKMatrix_def,
    adaptiveScaleNTKIncrement_def, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Quadratic-form decomposition $v^\top K_\varepsilon v = v^\top K v + \|G_\xi^\top v\|_2^2$. -/
theorem quadraticForm_augmentedNTKMatrix_eq {ι κ₁ κ₂ : Type*}
    [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (augmentedNTKMatrix G_x G_xi) *ᵥ v =
      v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v + (G_xiᵀ *ᵥ v) ⬝ᵥ (G_xiᵀ *ᵥ v) := by
  rw [augmentedNTKMatrix_eq_add, Matrix.add_mulVec, dotProduct_add,
    adaptiveScaleNTKIncrement_def, dotProduct_mul_transpose_mulVec]

/-- Monotonicity of quadratic forms: $v^\top K v \le v^\top K_\varepsilon v$. -/
theorem quadraticForm_baselineNTKMatrix_le_augmented {ι κ₁ κ₂ : Type*}
    [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v ≤ v ⬝ᵥ (augmentedNTKMatrix G_x G_xi) *ᵥ v := by
  rw [quadraticForm_augmentedNTKMatrix_eq]
  have hnonneg : 0 ≤ (G_xiᵀ *ᵥ v) ⬝ᵥ (G_xiᵀ *ᵥ v) :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((G_xiᵀ *ᵥ v) k)
  linarith

end MatrixNTKDefs

/-! ### Courant–Fischer Monotonicity and Strict-Inequality Characterizations -/

section MatrixNTKSpectrum

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Smallest eigenvalue $\lambda_{\min}(A)$ of a real symmetric matrix $A$, defined via the `0`-th
entry of `hA.eigenvaluesInc` (`PaperLib.Analysis.Matrix.Interlacing`), and `0` otherwise. -/
noncomputable def minEigenvaluePSD (A : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if hA : A.IsHermitian then hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ else 0

theorem minEigenvaluePSD_eq_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    minEigenvaluePSD A = hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  unfold minEigenvaluePSD
  split_ifs
  rfl

/-- Nonnegativity $\lambda_{\min}(A) \ge 0$ for any real positive semidefinite matrix $A$. -/
theorem minEigenvaluePSD_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ minEigenvaluePSD A := by
  rw [minEigenvaluePSD_eq_of_isHermitian hA.isHermitian]
  exact hA.eigenvaluesInc_nonneg ⟨0, Fintype.card_pos⟩

/-- Rayleigh-quotient lower bound $\lambda_{\min}(A) \le R_A(v)$ for every nonzero $v$. -/
theorem minEigenvaluePSD_le_rayleighQuotient {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {v : ι → ℝ} (hv : v ≠ 0) :
    minEigenvaluePSD A ≤ Matrix.rayleighQuotient A v := by
  rw [minEigenvaluePSD_eq_of_isHermitian hA]
  exact hA.eigenvaluesInc_zero_le_rayleighQuotient hv

/-- Quadratic-form lower bound $\lambda_{\min}(A)\,(v \cdot v) \le v \cdot (A v)$ for every
vector $v : \iota \to \mathbb{R}$. -/
theorem minEigenvaluePSD_mul_dotProduct_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) :
    minEigenvaluePSD A * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (Matrix.le_rayleighQuotient_iff hv).mp (minEigenvaluePSD_le_rayleighQuotient hA hv)

/-- Existence of a unit eigenvector attaining $\lambda_{\min}(A)$. -/
theorem exists_unit_eigenvector_minEigenvaluePSD {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ A *ᵥ v = minEigenvaluePSD A := by
  let i₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let idx : ι := Fintype.equivOfCardEq (Fintype.card_fin _) i₀.rev
  let u : EuclideanSpace ℝ ι := hA.eigenvectorBasis idx
  refine ⟨u.ofLp, ?_, ?_⟩
  · have hnorm : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 idx
    have hsq := EuclideanSpace.real_norm_sq_eq u
    rw [hnorm, one_pow] at hsq
    simpa [dotProduct, sq] using hsq.symm
  · have heig := hA.eigenvalues_eq idx
    rw [minEigenvaluePSD_eq_of_isHermitian hA, hA.eigenvaluesInc_def]
    have h0 : hA.eigenvalues₀ i₀.rev = hA.eigenvalues idx := by
      simp [Matrix.IsHermitian.eigenvalues, idx]
    rw [h0, heig]
    simp [u, dotProduct]

omit [Nonempty ι] in
/-- Closed-form matrix-exponential error formula for the finite-sample empirical NTK ODE
$\frac{d}{dt} e(t) = -\eta K e(t)$ on `EuclideanSpace ℝ ι`. -/
theorem empirical_ntk_error_eq_exp {κ₁ : Type*} [Fintype κ₁] (G_x : Matrix ι κ₁ ℝ)
    (η : ℝ) (e : ℝ → EuclideanSpace ℝ ι)
    (he : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt e ((-η) • (baselineNTKMatrix G_x).toEuclideanLin.toContinuousLinearMap (e t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    e t = NormedSpace.exp ((-η * t) •
      (baselineNTKMatrix G_x).toEuclideanLin.toContinuousLinearMap) (e 0) :=
  ntk_hilbert_error_eq_exp
    (baselineNTKMatrix G_x).toEuclideanLin.toContinuousLinearMap η e he ht

/-- Empirical NTK exponential decay bound for the finite-sample NTK $K = G_x G_x^\top$ on
`EuclideanSpace ℝ ι`. -/
theorem empirical_ntk_error_decay {κ₁ : Type*} [Fintype κ₁] (G_x : Matrix ι κ₁ ℝ)
    {η : ℝ} (hη : 0 ≤ η) (e : ℝ → EuclideanSpace ℝ ι)
    (he : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt e ((-η) • (baselineNTKMatrix G_x).toEuclideanLin.toContinuousLinearMap (e t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖e t‖ ^ 2 ≤ Real.exp (-2 * η * minEigenvaluePSD (baselineNTKMatrix G_x) * t) * ‖e 0‖ ^ 2 := by
  refine ntk_hilbert_error_norm_sq_decay
    (baselineNTKMatrix G_x).toEuclideanLin.toContinuousLinearMap hη ?_ e he ht
  intro v
  have hq := minEigenvaluePSD_mul_dotProduct_le (baselineNTKMatrix_isHermitian G_x) v.ofLp
  have hinner : ⟪(baselineNTKMatrix G_x).toEuclideanLin.toContinuousLinearMap v, v⟫_ℝ =
      v.ofLp ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v.ofLp := by
    change ⟪(baselineNTKMatrix G_x).toEuclideanLin v, v⟫_ℝ = _
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
  rw [hinner, ← hnorm]
  exact hq

/-- Matrix monotonicity of the smallest NTK eigenvalue under adaptive-scale feature augmentation:
$\lambda_{\min}(K) \le \lambda_{\min}(K_\varepsilon)$. -/
theorem minEigenvalue_baselineNTKMatrix_le_augmented {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) :
    minEigenvaluePSD (baselineNTKMatrix G_x) ≤
      minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) := by
  obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_minEigenvaluePSD
    (augmentedNTKMatrix_isHermitian G_x G_xi)
  calc minEigenvaluePSD (baselineNTKMatrix G_x)
      = minEigenvaluePSD (baselineNTKMatrix G_x) * (v ⬝ᵥ v) := by rw [hv1, mul_one]
    _ ≤ v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v :=
        minEigenvaluePSD_mul_dotProduct_le (baselineNTKMatrix_isHermitian G_x) v
    _ ≤ v ⬝ᵥ (augmentedNTKMatrix G_x G_xi) *ᵥ v :=
        quadraticForm_baselineNTKMatrix_le_augmented G_x G_xi v
    _ = minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) := hv_eig

private lemma dotProduct_self_eq_zero_iff {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    w ⬝ᵥ w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (w j)).mp h k
      (Finset.mem_univ k)
    exact mul_self_eq_zero.mp hk
  · rintro rfl; simp

private lemma dotProduct_self_pos_of_ne_zero {κ : Type*} [Fintype κ] {w : κ → ℝ} (hw : w ≠ 0) :
    0 < w ⬝ᵥ w :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i))
    (fun h ↦ hw ((dotProduct_self_eq_zero_iff w).mp h.symm))

/-- Exact necessary and sufficient condition for strict smallest-eigenvalue increase
$\lambda_{\min}(K) < \lambda_{\min}(K_\varepsilon)$: every nonzero vector $v$ attaining the
Rayleigh-quotient minimum $v^\top K v = \lambda_{\min}(K)\,\|v\|_2^2$ satisfies
$G_\xi^\top v \neq 0$. -/
theorem minEigenvalue_baselineNTKMatrix_lt_augmented_iff {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) :
    minEigenvaluePSD (baselineNTKMatrix G_x) <
        minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) ↔
      ∀ v : ι → ℝ, v ≠ 0 →
        v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v =
          minEigenvaluePSD (baselineNTKMatrix G_x) * (v ⬝ᵥ v) →
        G_xiᵀ *ᵥ v ≠ 0 := by
  set hK := baselineNTKMatrix_isHermitian G_x
  set hKε := augmentedNTKMatrix_isHermitian G_x G_xi
  constructor
  · intro hlt v hv hmin hzero
    have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
    have hquad_eq : v ⬝ᵥ (augmentedNTKMatrix G_x G_xi) *ᵥ v =
        minEigenvaluePSD (baselineNTKMatrix G_x) * (v ⬝ᵥ v) := by
      rw [quadraticForm_augmentedNTKMatrix_eq, hmin, hzero, dotProduct_zero, add_zero]
    have hle := minEigenvaluePSD_mul_dotProduct_le hKε v
    rw [hquad_eq] at hle
    exact not_lt_of_ge ((mul_le_mul_iff_left₀ hv_pos).mp hle) hlt
  · intro hnonker
    have hle : minEigenvaluePSD (baselineNTKMatrix G_x) ≤
        minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) :=
      minEigenvalue_baselineNTKMatrix_le_augmented G_x G_xi
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_minEigenvaluePSD hKε
    have hv_ne : v ≠ 0 := by
      rintro rfl; simp at hv1
    have hq_lower : minEigenvaluePSD (baselineNTKMatrix G_x) ≤
        v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v := by
      simpa [hv1] using minEigenvaluePSD_mul_dotProduct_le hK v
    have hq_decomp : v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v + (G_xiᵀ *ᵥ v) ⬝ᵥ (G_xiᵀ *ᵥ v) =
        minEigenvaluePSD (baselineNTKMatrix G_x) := by
      rw [← quadraticForm_augmentedNTKMatrix_eq, hv_eig, heq]
    have hxi_nonneg : 0 ≤ (G_xiᵀ *ᵥ v) ⬝ᵥ (G_xiᵀ *ᵥ v) :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((G_xiᵀ *ᵥ v) k)
    have hv_min : v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v =
        minEigenvaluePSD (baselineNTKMatrix G_x) * (v ⬝ᵥ v) := by
      rw [hv1, mul_one]; linarith
    have hxi_zero : G_xiᵀ *ᵥ v = 0 :=
      (dotProduct_self_eq_zero_iff (G_xiᵀ *ᵥ v)).mp (by linarith)
    exact hnonker v hv_ne hv_min hxi_zero

/-- Kernel-intersection criterion when $\lambda_{\min}(K) = 0$: if
$\ker(G_x^\top) \cap \ker(G_\xi^\top) = \{0\}$, then
$\lambda_{\min}(K) = 0 < \lambda_{\min}(K_\varepsilon)$. -/
theorem minEigenvalue_baselineNTKMatrix_lt_augmented_of_ker_disjoint
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ)
    (hbase : minEigenvaluePSD (baselineNTKMatrix G_x) = 0)
    (hdisj : ∀ v : ι → ℝ, G_xᵀ *ᵥ v = 0 → G_xiᵀ *ᵥ v = 0 → v = 0) :
    minEigenvaluePSD (baselineNTKMatrix G_x) <
      minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) := by
  rw [hbase]
  refine lt_of_le_of_ne
    (minEigenvaluePSD_nonneg (augmentedNTKMatrix_posSemidef G_x G_xi)) fun heq ↦ ?_
  obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_minEigenvaluePSD
    (augmentedNTKMatrix_isHermitian G_x G_xi)
  have hv_ne : v ≠ 0 := by rintro rfl; simp at hv1
  have hdecomp : v ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v + (G_xiᵀ *ᵥ v) ⬝ᵥ (G_xiᵀ *ᵥ v) = 0 := by
    rw [← quadraticForm_augmentedNTKMatrix_eq, hv_eig, ← heq]
  have hx_nonneg : 0 ≤ (G_xᵀ *ᵥ v) ⬝ᵥ (G_xᵀ *ᵥ v) :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((G_xᵀ *ᵥ v) k)
  have hxi_nonneg : 0 ≤ (G_xiᵀ *ᵥ v) ⬝ᵥ (G_xiᵀ *ᵥ v) :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg ((G_xiᵀ *ᵥ v) k)
  have hx0 : G_xᵀ *ᵥ v = 0 := by
    apply (dotProduct_self_eq_zero_iff (G_xᵀ *ᵥ v)).mp
    rw [baselineNTKMatrix_def, dotProduct_mul_transpose_mulVec] at hdecomp
    linarith
  have hxi0 : G_xiᵀ *ᵥ v = 0 := by
    apply (dotProduct_self_eq_zero_iff (G_xiᵀ *ᵥ v)).mp
    rw [baselineNTKMatrix_def, dotProduct_mul_transpose_mulVec] at hdecomp
    linarith
  exact hv_ne (hdisj v hx0 hxi0)

/-- Sharp rank-$(N-1)$ form of strict smallest-eigenvalue improvement: when
$\dim \ker(G_x^\top) = 1$ (i.e. $\mathrm{rank}(G_x) = N - 1$) and
$\mathrm{range}(G_\xi) \not\subseteq \mathrm{range}(G_x)$, we have
$\lambda_{\min}(K) = 0 < \lambda_{\min}(K_\varepsilon)$. -/
theorem minEigenvalue_baselineNTKMatrix_lt_augmented_of_finrank_ker_eq_one
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ)
    (hker1 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin G_xᵀ)) = 1)
    (hrange : ¬ (LinearMap.range (Matrix.mulVecLin G_xi) ≤
      LinearMap.range (Matrix.mulVecLin G_x))) :
    minEigenvaluePSD (baselineNTKMatrix G_x) <
      minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) := by
  have hker_nontriv : ∃ v₀ : ι → ℝ, v₀ ≠ 0 ∧ G_xᵀ *ᵥ v₀ = 0 := by
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin G_xᵀ)) := by omega
    have : Nontrivial (LinearMap.ker (Matrix.mulVecLin G_xᵀ)) :=
      Module.finrank_pos_iff.mp hpos
    obtain ⟨⟨v₀, hv₀_mem⟩, hv₀_ne⟩ :=
      exists_ne (0 : LinearMap.ker (Matrix.mulVecLin G_xᵀ))
    refine ⟨v₀, fun h0 ↦ hv₀_ne (Subtype.ext h0), ?_⟩
    rw [Matrix.mulVec_transpose]
    simpa [LinearMap.mem_ker] using hv₀_mem
  have hbase : minEigenvaluePSD (baselineNTKMatrix G_x) = 0 := by
    obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := hker_nontriv
    refine le_antisymm ?_ (minEigenvaluePSD_nonneg (baselineNTKMatrix_posSemidef G_x))
    have hray : Matrix.rayleighQuotient (baselineNTKMatrix G_x) v₀ = 0 := by
      have hnum : v₀ ⬝ᵥ (baselineNTKMatrix G_x) *ᵥ v₀ = 0 := by
        rw [baselineNTKMatrix_def, dotProduct_mul_transpose_mulVec, hv₀_ker, dotProduct_zero]
      simp [Matrix.rayleighQuotient_def, hnum]
    rw [← hray]
    exact minEigenvaluePSD_le_rayleighQuotient (baselineNTKMatrix_isHermitian G_x) hv₀_ne
  refine minEigenvalue_baselineNTKMatrix_lt_augmented_of_ker_disjoint
    G_x G_xi hbase fun v hvx hvxi ↦ ?_
  by_contra hv_ne
  have hker_eq : LinearMap.ker (Matrix.mulVecLin G_xᵀ) = Submodule.span ℝ {v} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hvx
    · rw [finrank_span_singleton hv_ne, hker1]
  have hker_le :
      LinearMap.ker (Matrix.mulVecLin G_xᵀ) ≤ LinearMap.ker (Matrix.mulVecLin G_xiᵀ) := by
    rw [hker_eq, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hvxi
  apply hrange
  rintro _ ⟨w, rfl⟩
  have horth : ∀ u : ι → ℝ, G_xᵀ *ᵥ u = 0 → u ⬝ᵥ (G_xi *ᵥ w) = 0 := by
    intro u hu
    have hu_xi : u ᵥ* G_xi = 0 := by
      have hmem : u ∈ LinearMap.ker (Matrix.mulVecLin G_xiᵀ) := hker_le hu
      simpa [LinearMap.mem_ker] using hmem
    calc u ⬝ᵥ (G_xi *ᵥ w) = (u ᵥ* G_xi) ⬝ᵥ w := Matrix.dotProduct_mulVec u G_xi w
      _ = 0 := by rw [hu_xi, zero_dotProduct]
  by_contra hnot_mem
  classical
  let Ksub := LinearMap.range (Matrix.mulVecLin G_x)
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (G_xi *ᵥ w)
  let KsubE : Submodule ℝ (EuclideanSpace ℝ ι) :=
    Ksub.map (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  let p : EuclideanSpace ℝ ι := KsubE.starProjection y
  let r : EuclideanSpace ℝ ι := y - p
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hyp : y = p := sub_eq_zero.mp hr0
    have hp_mem : p ∈ KsubE := Submodule.starProjection_apply_mem KsubE y
    rw [← hyp] at hp_mem
    rcases hp_mem with ⟨z, hz, hzy⟩
    have hz_eq : z = G_xi *ᵥ w := congrArg WithLp.ofLp hzy
    have hz' : z ∈ Ksub := hz
    rw [hz_eq] at hz'
    exact hnot_mem hz'
  have hr_orth : ∀ z ∈ Ksub, r.ofLp ⬝ᵥ z = 0 := by
    intro z hz
    have hzE : WithLp.toLp 2 z ∈ KsubE := ⟨z, hz, rfl⟩
    have horth_mem : r ∈ KsubEᗮ := Submodule.sub_starProjection_mem_orthogonal y
    have h0 : ⟪WithLp.toLp 2 z, r⟫_ℝ = 0 := horth_mem (WithLp.toLp 2 z) hzE
    rw [real_inner_comm] at h0
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using h0
  have hGx_r : G_xᵀ *ᵥ r.ofLp = 0 := by
    ext k
    have hcol : G_x *ᵥ Pi.single k 1 ∈ Ksub := ⟨Pi.single k 1, rfl⟩
    have hdot := hr_orth (G_x *ᵥ Pi.single k 1) hcol
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot
    simpa [Pi.single_apply] using hdot
  have hr_dot_y : r.ofLp ⬝ᵥ (G_xi *ᵥ w) = 0 := horth r.ofLp hGx_r
  have hp_orth_r : r.ofLp ⬝ᵥ p.ofLp = 0 := hr_orth p.ofLp (by
    rcases Submodule.starProjection_apply_mem KsubE y with ⟨z, hz, hzy⟩
    have hz_eq : z = p.ofLp := congrArg WithLp.ofLp hzy
    have hz' : z ∈ Ksub := hz
    rwa [hz_eq] at hz')
  have hr_sq : r.ofLp ⬝ᵥ r.ofLp = 0 := by
    have hr_eq : r.ofLp = (G_xi *ᵥ w) - p.ofLp := rfl
    calc r.ofLp ⬝ᵥ r.ofLp = r.ofLp ⬝ᵥ ((G_xi *ᵥ w) - p.ofLp) := by rw [← hr_eq]
      _ = r.ofLp ⬝ᵥ (G_xi *ᵥ w) - r.ofLp ⬝ᵥ p.ofLp := dotProduct_sub _ _ _
      _ = 0 := by rw [hr_dot_y, hp_orth_r, sub_zero]
  exact hr_ne (WithLp.ofLp_injective 2 ((dotProduct_self_eq_zero_iff r.ofLp).mp hr_sq))

/-- Accelerated empirical NTK convergence rate under adaptive scaling: for any $\eta \ge 0$ and
$t \ge 0$, the PAS-Net exponential decay factor satisfies
$e^{-2\eta\lambda_{\min}(K_\varepsilon)t} \le e^{-2\eta\lambda_{\min}(K)t}$, with strict
improvement whenever $\lambda_{\min}(K) < \lambda_{\min}(K_\varepsilon)$ and $\eta, t > 0$. -/
theorem adaptiveScale_accelerated_empirical_ntk_decay {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (G_x : Matrix ι κ₁ ℝ) (G_xi : Matrix ι κ₂ ℝ) {η t : ℝ} (hη : 0 ≤ η) (ht : 0 ≤ t) :
    Real.exp (-2 * η * minEigenvaluePSD (augmentedNTKMatrix G_x G_xi) * t) ≤
      Real.exp (-2 * η * minEigenvaluePSD (baselineNTKMatrix G_x) * t) := by
  refine Real.exp_le_exp.mpr ?_
  have hle := minEigenvalue_baselineNTKMatrix_le_augmented G_x G_xi
  have h2 : 0 ≤ 2 * η * t := by positivity
  nlinarith

/-! ### Finite-Sample Distinct-Point Radial Kernel Regime as $\varepsilon \to 0^+$ -/

/-- On any finite empirical sample of pairwise distinct points $x_i \in \mathbb{R}^d$ with a
radial kernel $K(z, z') = \kappa(\|z - z'\|)$ satisfying $\lim_{r \to \infty} \kappa(r) = 0$ and
at least one nonzero off-diagonal baseline entry $\kappa(\|x_{i_0} - x_{j_0}\|) \neq 0$, the
inverse-scale Gram matrix
$(K_\varepsilon)_{ij} = \kappa(\|\phi_\varepsilon(x_i) - \phi_\varepsilon(x_j)\|)$ converges to
$\kappa(0)\,I$ as $\varepsilon \to 0^+$, so there exists $\varepsilon_0 > 0$ such that
$\lambda_{\min}(K) < \lambda_{\min}(K_\varepsilon)$ for all $\varepsilon \in (0, \varepsilon_0)$. -/
theorem empirical_radial_inverseScale_minEigenvalue_lt {d : ℕ}
    (xs : ι → EuclideanSpace ℝ (Fin d)) (hinj : Function.Injective xs)
    (x_c : EuclideanSpace ℝ (Fin d))
    {κ : ℝ → ℝ} (hκ_lim : Filter.Tendsto κ Filter.atTop (nhds 0))
    {i₀ j₀ : ι} (hij₀ : i₀ ≠ j₀) (hκ_off : κ ‖xs i₀ - xs j₀‖ ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      minEigenvaluePSD (Matrix.of fun i j ↦ κ ‖xs i - xs j‖) <
        minEigenvaluePSD (Matrix.of fun i j ↦
          κ ‖inverseScaleFeatureMap x_c ε (xs i) - inverseScaleFeatureMap x_c ε (xs j)‖) := by
  let K0 : Matrix ι ι ℝ := Matrix.of fun i j ↦ κ ‖xs i - xs j‖
  have hK0_herm : K0.IsHermitian := by
    ext i j
    simp [K0, norm_sub_rev]
  have hbase_le : minEigenvaluePSD K0 ≤ κ 0 - |κ ‖xs i₀ - xs j₀‖| := by
    by_cases hsign : 0 ≤ κ ‖xs i₀ - xs j₀‖
    · let u : ι → ℝ := Pi.single i₀ 1 - Pi.single j₀ 1
      have hden : u ⬝ᵥ u = 2 := by
        simp only [dotProduct, u, Pi.sub_apply]
        rw [Finset.sum_eq_add_of_mem i₀ j₀ (Finset.mem_univ _) (Finset.mem_univ _) hij₀]
        · simp [Pi.single_eq_of_ne hij₀, Pi.single_eq_of_ne hij₀.symm]
          norm_num
        · rintro k _ ⟨hk₁, hk₂⟩
          simp [Pi.single_eq_of_ne hk₁, Pi.single_eq_of_ne hk₂]
      have hnum : u ⬝ᵥ K0 *ᵥ u = 2 * (κ 0 - κ ‖xs i₀ - xs j₀‖) := by
        have hmul : ∀ i : ι, (K0 *ᵥ u) i = K0 i i₀ - K0 i j₀ := by
          intro i
          simp only [Matrix.mulVec, dotProduct, u, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
          simp [Pi.single_apply]
        simp only [dotProduct]
        rw [Finset.sum_eq_add_of_mem i₀ j₀ (Finset.mem_univ _) (Finset.mem_univ _) hij₀]
        · rw [hmul i₀, hmul j₀]
          simp only [u, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij₀,
            Pi.single_eq_of_ne hij₀.symm, K0, Matrix.of_apply, sub_self, norm_zero]
          rw [norm_sub_rev (xs j₀) (xs i₀)]
          ring
        · rintro k _ ⟨hk₁, hk₂⟩
          simp [u, Pi.single_eq_of_ne hk₁, Pi.single_eq_of_ne hk₂]
      have hle := minEigenvaluePSD_mul_dotProduct_le hK0_herm u
      rw [hden, hnum] at hle
      rw [abs_of_nonneg hsign]
      linarith
    · have hlt_zero : κ ‖xs i₀ - xs j₀‖ < 0 := lt_of_not_ge hsign
      let u : ι → ℝ := Pi.single i₀ 1 + Pi.single j₀ 1
      have hden : u ⬝ᵥ u = 2 := by
        simp only [dotProduct, u, Pi.add_apply]
        rw [Finset.sum_eq_add_of_mem i₀ j₀ (Finset.mem_univ _) (Finset.mem_univ _) hij₀]
        · simp [Pi.single_eq_of_ne hij₀, Pi.single_eq_of_ne hij₀.symm]
          norm_num
        · rintro k _ ⟨hk₁, hk₂⟩
          simp [Pi.single_eq_of_ne hk₁, Pi.single_eq_of_ne hk₂]
      have hnum : u ⬝ᵥ K0 *ᵥ u = 2 * (κ 0 + κ ‖xs i₀ - xs j₀‖) := by
        have hmul : ∀ i : ι, (K0 *ᵥ u) i = K0 i i₀ + K0 i j₀ := by
          intro i
          simp only [Matrix.mulVec, dotProduct, u, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          simp [Pi.single_apply]
        simp only [dotProduct]
        rw [Finset.sum_eq_add_of_mem i₀ j₀ (Finset.mem_univ _) (Finset.mem_univ _) hij₀]
        · rw [hmul i₀, hmul j₀]
          simp only [u, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij₀,
            Pi.single_eq_of_ne hij₀.symm, K0, Matrix.of_apply, sub_self, norm_zero]
          rw [norm_sub_rev (xs j₀) (xs i₀)]
          ring
        · rintro k _ ⟨hk₁, hk₂⟩
          simp [u, Pi.single_eq_of_ne hk₁, Pi.single_eq_of_ne hk₂]
      have hle := minEigenvaluePSD_mul_dotProduct_le hK0_herm u
      rw [hden, hnum] at hle
      rw [abs_of_neg hlt_zero]
      linarith
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let η_tol : ℝ := |κ ‖xs i₀ - xs j₀‖| / (2 * N)
  have hη_pos : 0 < η_tol := div_pos (abs_pos.mpr hκ_off) (by positivity)
  rw [Metric.tendsto_atTop] at hκ_lim
  obtain ⟨R, hR⟩ := hκ_lim η_tol hη_pos
  have hex_dmin : ∃ dmin > 0, ∀ i j : ι, i ≠ j → dmin ≤ ‖xs i - xs j‖ := by
    let pairs : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hpairs : pairs.Nonempty := ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩⟩
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := pairs.exists_min_image (fun p ↦ ‖xs p.1 - xs p.2‖) hpairs
    have hp₀_ne : xs p₀.1 ≠ xs p₀.2 :=
      fun h ↦ (Finset.mem_filter.mp hp₀_mem).2 (hinj h)
    refine ⟨‖xs p₀.1 - xs p₀.2‖, norm_sub_pos_iff.mpr hp₀_ne, fun i j hij ↦ ?_⟩
    exact hp₀_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  obtain ⟨dmin, hdmin_pos, hdmin_le⟩ := hex_dmin
  let Rpos : ℝ := max R 1
  have hRpos : 0 < Rpos := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨dmin / Rpos, div_pos hdmin_pos hRpos, fun ε hε ↦ ?_⟩
  let Kε : Matrix ι ι ℝ := Matrix.of fun i j ↦
    κ ‖inverseScaleFeatureMap x_c ε (xs i) - inverseScaleFeatureMap x_c ε (xs j)‖
  have hKε_herm : Kε.IsHermitian := by
    ext i j
    simp [Kε, norm_sub_rev]
  have hoff_small : ∀ i j : ι, i ≠ j → |Kε i j| < η_tol := by
    intro i j hij
    have hd_le : dmin ≤ ‖xs i - xs j‖ := hdmin_le i j hij
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < dmin / Rpos := hε.2
    have hR_lt_inv : Rpos < dmin * ε⁻¹ := by
      have h1 : ε * Rpos < dmin := (lt_div_iff₀ hRpos).mp hε_lt
      calc Rpos = (ε * Rpos) * ε⁻¹ := by field_simp [hε_pos.ne']
        _ < dmin * ε⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hε_pos)
    have hnorm_ge : R ≤ ‖inverseScaleFeatureMap x_c ε (xs i) -
        inverseScaleFeatureMap x_c ε (xs j)‖ := by
      have hsq := inverseScaleFeatureMap_norm_sq_sub x_c ε (xs i) (xs j)
      have hlow : (dmin * ε⁻¹) ^ 2 ≤
          ‖inverseScaleFeatureMap x_c ε (xs i) - inverseScaleFeatureMap x_c ε (xs j)‖ ^ 2 := by
        rw [hsq]
        have hd_sq : dmin ^ 2 ≤ ‖xs i - xs j‖ ^ 2 :=
          pow_le_pow_left₀ hdmin_pos.le hd_le 2
        nlinarith [sq_nonneg ‖xs i - xs j‖, sq_nonneg ε⁻¹]
      have hlow1 : dmin * ε⁻¹ ≤
          ‖inverseScaleFeatureMap x_c ε (xs i) - inverseScaleFeatureMap x_c ε (xs j)‖ := by
        nlinarith [norm_nonneg (inverseScaleFeatureMap x_c ε (xs i) -
          inverseScaleFeatureMap x_c ε (xs j)), mul_pos hdmin_pos (inv_pos.mpr hε_pos)]
      exact le_trans (le_max_left R 1) (le_trans hR_lt_inv.le hlow1)
    simpa [Kε, Real.dist_eq] using hR _ hnorm_ge
  obtain ⟨v, hv1, hv_eig⟩ := exists_unit_eigenvector_minEigenvaluePSD hKε_herm
  have hquad_split : v ⬝ᵥ Kε *ᵥ v =
      κ 0 * (v ⬝ᵥ v) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, v i * Kε i j * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hrow : ∀ i : ι, (∑ j : ι, v i * (Kε i j * v j)) =
        κ 0 * (v i * v i) + ∑ j ∈ Finset.univ.erase i, v i * Kε i j * v j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : Kε i i = κ 0 := by simp [Kε]
      rw [hdiag]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hoff_bound : |∑ i : ι, ∑ j ∈ Finset.univ.erase i, v i * Kε i j * v j| ≤
      η_tol * N * (v ⬝ᵥ v) := by
    calc |∑ i : ι, ∑ j ∈ Finset.univ.erase i, v i * Kε i j * v j|
        ≤ ∑ i : ι, |∑ j ∈ Finset.univ.erase i, v i * Kε i j * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |v i * Kε i j * v j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, η_tol * ((v i ^ 2 + v j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          have hlt := (hoff_small i j hij).le
          have habs : |v i * Kε i j * v j| = |Kε i j| * (|v i| * |v j|) := by
            rw [abs_mul, abs_mul]; ring
          have hamgm : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
            nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
          rw [habs]
          exact mul_le_mul hlt hamgm (by positivity) hη_pos.le
      _ ≤ ∑ i : ι, ∑ j : ι, η_tol * ((v i ^ 2 + v j ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
      _ = η_tol * N * (v ⬝ᵥ v) := by
          simp only [dotProduct, ← Finset.mul_sum]
          have hsum2 : (∑ i : ι, ∑ j : ι, (v i ^ 2 + v j ^ 2) / 2) =
              N * ∑ i : ι, v i * v i := by
            have hinner_sum : ∀ i : ι,
                (∑ j : ι, (v i ^ 2 + v j ^ 2) / 2) =
                  (N * v i ^ 2 + ∑ j : ι, v j ^ 2) / 2 := by
              intro i
              rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]
            simp_rw [hinner_sum]
            rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            have hsq_eq : (∑ x : ι, v x ^ 2) = ∑ x : ι, v x * v x :=
              Finset.sum_congr rfl fun x _ ↦ sq (v x)
            rw [hsq_eq]
            dsimp only [N]
            ring
          rw [hsum2]
          ring
  have hKε_ge : κ 0 - |κ ‖xs i₀ - xs j₀‖| / 2 ≤ minEigenvaluePSD Kε := by
    rw [← hv_eig, hquad_split, hv1, mul_one]
    have hlow := neg_abs_le (∑ i : ι, ∑ j ∈ Finset.univ.erase i, v i * Kε i j * v j)
    have hprod : η_tol * N * 1 = |κ ‖xs i₀ - xs j₀‖| / 2 := by
      dsimp only [η_tol]
      field_simp [hN_pos.ne']
    rw [hv1, hprod] at hoff_bound
    linarith
  have hpos_abs : 0 < |κ ‖xs i₀ - xs j₀‖| := abs_pos.mpr hκ_off
  linarith

end MatrixNTKSpectrum

end Papers.arxiv_2511_14925
